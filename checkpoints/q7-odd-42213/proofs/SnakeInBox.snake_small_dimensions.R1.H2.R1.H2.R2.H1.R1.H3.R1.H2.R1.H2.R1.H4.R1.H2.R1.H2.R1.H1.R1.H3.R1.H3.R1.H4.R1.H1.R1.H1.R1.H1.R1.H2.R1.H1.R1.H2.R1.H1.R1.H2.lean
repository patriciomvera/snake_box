import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2742999 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 92369177608216) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 12101532526851584983048) (lf 140203907735783)) (node (node (lf 110512261177481) (lf 819235) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 62128917192777) (lf 141304358985967)) (node (node (lf 47832446984211) (lf 138551351017536) (lf 47832446984211) (lf 47832446984211)) (lf 1499305) (lf 12839492372788972978204) (lf 3178789)) (node (lf 846764701413228692) (lf 106115691307167) (lf 131407277777123) (lf 3293535))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (lf 22542605918217) (lf 1679555) (lf 13577312605488510992464)) (node (node (lf 927837191354310790) (lf 13087604776) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416572945) (lf 132506252353737) (lf 17249067233)) (node (node (lf 118208171532423) (lf 16913031292) (lf 118208171532423) (lf 118208171532423)) (lf 12819325107) (lf 140202833862875) (lf 3326251)) (node (lf 8191075032088930599054) (lf 175926223028284) (lf 62129454243913) (lf 3309933))) (node (node (node (lf 10134560903) (lf 10603487262) (lf 10134560903) (lf 10134560903)) (lf 876589) (lf 15906480325) (lf 2056403)) (node (node (lf 12013756563) (lf 117659824472116) (lf 12013756563) (lf 12013756563)) (lf 8855301943827497287824) (lf 14094467220) (lf 3187075)) (node (node (lf 10268893333) (lf 15772336214) (lf 10268893333) (lf 10268893333)) (lf 68723570810909) (lf 8265145767599913156766) (lf 3506497)) (node (lf 106113677893777) (lf 11953832472922519257092) (lf 909419) (lf 3219847))) (node (node (node (lf 40134925950981) (lf 11274616867) (lf 40134925950981) (lf 40134925950981)) (lf 12685025453) (lf 14027448463) (lf 9372081034554964132026)) (node (node (lf 86321931657349) (lf 126456051843126) (lf 86321931657349) (lf 86321931657349)) (lf 34638307581975) (lf 6241869851) (lf 3293455)) (node (node (lf 981871590655615122) (lf 17046683748) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356244535) (lf 140752589668560) (lf 3195211)) (node (lf 29140078370853) (lf 118211393167559) (lf 139104396091565) (lf 105562780467216)))) (node (node (node (node (lf 1597573) (lf 10201096216) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 128106595147973) (lf 140203907735727)) (node (node (lf 86321394720901) (lf 1335403) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 101553901283135817486237712) (lf 140204578824415)) (node (node (lf 87421443301523) (lf 14362001475) (lf 87421443301523) (lf 87421443301523)) (lf 1482905) (lf 53332690001999) (lf 3309863)) (node (lf 1302559) (lf 140200551866551) (lf 128108608413863) (lf 3440993))) (node (node (node (lf 13221601413) (lf 105563585773596) (lf 13221601413) (lf 13221601413)) (lf 57727112224777) (lf 1794243) (lf 132507192107241)) (node (node (lf 7674566190327676371080) (lf 11275108392) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 8855446076609906966728) (lf 141304358772929)) (node (node (lf 7895918115861830975622) (lf 123158724870216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9224227824150620029082) (lf 123710025162911) (lf 3522869)) (node (lf 8191210140077751713934) (lf 12953559201) (lf 62129454227497) (lf 3285391))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 5436465223) (lf 1728691)) (node (node (lf 15944596496403) (lf 12080472116) (lf 15944596496403) (lf 15944596496403)) (lf 12148170899) (lf 188022797295686) (lf 3252619)) (node (node (lf 10268876937) (lf 15033204832) (lf 10268876937) (lf 10268876937)) (lf 139100906021045) (lf 9371950412022486253726) (lf 3342661)) (node (lf 123708011454617) (lf 13758931077) (lf 2056427) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 12214255651) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 16040845519) (lf 140754468946156)) (node (node (lf 10537312389) (lf 138550679928886) (lf 10537312389) (lf 10537312389)) (lf 170427993604118) (lf 16846151899) (lf 3375385)) (node (node (lf 33537051025429) (lf 138553901154406) (lf 33537051025429) (lf 33537051025429)) (lf 35738356211743) (lf 1153045214564843680) (lf 3342667)) (node (lf 55528088969221) (lf 118210990497927) (lf 1135037413930401964) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 10201366552) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 128106595131529) (lf 131407143362735)) (node (node (lf 918828891648401540) (lf 16912449571) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622121) (lf 132506252353743) (lf 1153061709118423230)) (node (node (lf 100615985504407) (lf 819267) (lf 100615985504407) (lf 100615985504407)) (lf 864791196094234776) (lf 69825498701855) (lf 3457321)) (node (lf 122606352326811) (lf 140200551833759) (lf 1071984270166999206) (lf 3539297))) (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 10920940892388331929608) (lf 5436448837) (lf 132507057856721)) (node (node (lf 7674638256168252833928) (lf 131952670539816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 1794259) (lf 141304224686305)) (node (node (lf 1253401) (lf 15772221512) (lf 1253401) (lf 1253401)) (lf 68723839311931) (lf 140202699612375) (lf 3506487)) (node (lf 123705863954589) (lf 581699) (lf 132506789404873) (lf 3441009))) (node (node (node (lf 13356032135) (lf 109961766567966) (lf 13356032135) (lf 13356032135)) (lf 1532067) (lf 7449731143) (lf 827445)) (node (node (lf 29138736029701) (lf 139650057355316) (lf 29138736029701) (lf 29138736029701)) (lf 33538661720085) (lf 1540282755446259734) (lf 3350935)) (node (node (lf 32437673631771) (lf 131956428636256) (lf 32437673631771) (lf 32437673631771)) (lf 139101174472861) (lf 193520556818524) (lf 3342663)) (node (lf 8265006124671490523280) (lf 56630151028807) (lf 62129722662957) (lf 3506559))) (node (node (node (lf 110511187370119) (lf 1335363) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 1712209) (lf 140754468831420)) (node (node (lf 1237015) (lf 109964048269376) (lf 1237015) (lf 1237015)) (lf 12282388647) (lf 1126021967331868826) (lf 3490073)) (node (node (lf 10478020865789331144716) (lf 16912449643) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 34638576148511) (lf 6778560549) (lf 3424599)) (node (lf 1368103) (lf 127008023044231) (lf 62129856897071) (lf 9664552976)))) (node (node (node (node (lf 2483101701) (lf 131951596797976) (lf 2483101701) (lf 2483101701)) (lf 8486322024707362447522) (lf 1044949476249747592) (lf 9372022478413690945710)) (node (node (lf 96216999387271) (lf 98967321215016) (lf 96216999387271) (lf 96216999387271)) (lf 35737416605737) (lf 114912724066449) (lf 141304359002353)) (node (node (lf 100615985488019) (lf 1925187) (lf 100615985488019) (lf 100615985488019)) (lf 4228341787) (lf 69825364418591) (lf 3195179)) (node (lf 105014032031895) (lf 9371810785588751483038) (lf 1908841) (lf 3424615))) (node (node (node (lf 4764803079) (lf 10469859356) (lf 4764803079) (lf 4764803079)) (lf 11342766217) (lf 7315496973) (lf 9445818464107209818288)) (node (node (lf 10134659219) (lf 105565196386356) (lf 10134659219) (lf 10134659219)) (lf 132504104607889) (lf 14161584277) (lf 17248952513)) (node (node (lf 153933305790484) (lf 123159664394326) (lf 153933305790484) (lf 153933305790484)) (lf 35738221912093) (lf 122609976598687) (lf 3375425)) (node (lf 123705863954577) (lf 1859779) (lf 16175145129) (lf 3539313))) (node (node (node (lf 40133852209159) (lf 126454441230366) (lf 40133852209159) (lf 40133852209159)) (lf 4094042157) (lf 100949364644900102929432590) (lf 16980599003)) (node (node (lf 10268876947) (lf 109963377180726) (lf 10268876947) (lf 10268876947)) (lf 12685058197) (lf 122060220809366) (lf 3514795)) (node (node (lf 87421711769747) (lf 876644) (lf 87421711769747) (lf 87421711769747)) (lf 139100905906333) (lf 141302345490641) (lf 3457353)) (node (lf 1368227) (lf 56630687883271) (lf 68726792233005) (lf 10939924496))) (node (node (node (lf 110510650499205) (lf 14362001443) (lf 110510650499205) (lf 110510650499205)) (lf 7449485359) (lf 53331750412305) (lf 210015244632126)) (node (node (lf 47830836387863) (lf 126456722931776) (lf 47830836387863) (lf 47830836387863)) (lf 855784546461073558) (lf 68725987057741) (lf 3522845)) (node (node (lf 103914386186381) (lf 138554572243056) (lf 103914386186381) (lf 103914386186381)) (lf 106115691405471) (lf 1612349146718330950) (lf 3359067)) (node (lf 56628540153895) (lf 1646665) (lf 69826438291503) (lf 85772107743256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98966247473176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88858040197222780681601030) (lf 12101532530700077023240) (lf 132507192058063)) (node (node (lf 6198790635083801870468) (lf 1335396) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 53331750363153) (lf 141304358985951)) (node (node (lf 47832447049751) (lf 139650862661696) (lf 47832447049751) (lf 47832447049751)) (lf 1499289) (lf 1826911) (lf 3227941)) (node (lf 846764701413228684) (lf 140200686117039) (lf 128108608643271) (lf 3318163))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (lf 26940786663433) (lf 1794253) (lf 13577312605488510992432)) (node (node (lf 1187857) (lf 109962437656616) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 123709085524113) (lf 17249067201)) (node (node (lf 118209782210711) (lf 17046683715) (lf 118209782210711) (lf 118209782210711)) (lf 12819325083) (lf 123710025195679) (lf 3375413)) (node (lf 8191210140627843104918) (lf 1441187619047702576) (lf 62129454243881) (lf 3342701))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 13758931085) (lf 2056371)) (node (node (lf 14161240211) (lf 123157382692916) (lf 14161240211) (lf 14161240211)) (lf 8855301943827363070096) (lf 1605780) (lf 3195139)) (node (node (lf 10805780631) (lf 131955757547606) (lf 10805780631) (lf 10805780631)) (lf 95509714816837451367415836) (lf 9371954918371161194654) (lf 3522881)) (node (lf 123705863938193) (lf 11953940561512599404548) (lf 1941739) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 11275624488) (lf 22541666230281) (lf 22541666230281)) (lf 11879686285) (lf 14966972615) (lf 2072701)) (node (node (lf 10537345173) (lf 12214689846) (lf 10537345173) (lf 10537345173)) (lf 1396149973036613654) (lf 6376087579) (lf 3277077)) (node (node (lf 981886983818403986) (lf 15435915366) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738356244511) (lf 123709957996704) (lf 3244363)) (node (lf 55528357437477) (lf 127007486189767) (lf 132507057627309) (lf 9664225296)))) (node (node (node (node (lf 1204359) (lf 109961363914776) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 110514274869385) (lf 132507191861423)) (node (node (lf 95118293082253) (lf 1925283) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 123709085573321) (lf 140203773386943)) (node (node (lf 100615582834835) (lf 14362894422) (lf 100615582834835) (lf 100615582834835)) (lf 1581225) (lf 69825498701911) (lf 3375401)) (node (lf 10551960982613777399830) (lf 140200551866527) (lf 127008828350631) (lf 3473761))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (lf 10920688686960707141640) (lf 1925339) (lf 141303419363537)) (node (node (lf 7674638247921714299016) (lf 126455112319016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783057) (lf 8855378520966094717072) (lf 17249050865)) (node (node (lf 7896026205551489900690) (lf 13422592072) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1548349) (lf 140202833862863) (lf 3359031)) (node (lf 88521357631641) (lf 9445602264933595480224) (lf 57731139051561) (lf 3309935))) (node (node (node (lf 13355835527) (lf 105563719991326) (lf 13355835527) (lf 13355835527)) (lf 1433763) (lf 6376005711) (lf 137454121795762)) (node (node (lf 29138736029715) (lf 15772057652) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 188022797295638) (lf 3260675)) (node (node (lf 720660063086346376) (lf 126458870415456) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100906021021) (lf 1843297) (lf 3162439)) (node (lf 123708011454609) (lf 918844288368394372) (lf 1941613) (lf 3408255))) (node (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (lf 15906349229) (lf 14966972559) (lf 1153060609606910140)) (node (node (lf 12147990677) (lf 139650191573046) (lf 12147990677) (lf 12147990677)) (lf 1396149973036613654) (lf 14967070875) (lf 3408153)) (node (node (lf 51129237069845) (lf 139653412798566) (lf 51129237069845) (lf 51129237069845)) (lf 69823350956087) (lf 140752589553824) (lf 3359055)) (node (lf 55528894341157) (lf 127007083520135) (lf 1957999) (lf 123154966773776)))) (node (node (node (node (lf 1597587) (lf 126454038577176) (lf 1597587) (lf 1597587)) (lf 127005338427527) (lf 1044949476249747652) (lf 9372026984762366017710)) (node (node (lf 918828892453707908) (lf 16912769148) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695688745) (lf 123709085573265) (lf 1153061708313116862)) (node (node (lf 118208171548823) (lf 1597540) (lf 118208171548823) (lf 118208171548823)) (lf 1531963) (lf 69825364451415) (lf 3506473)) (node (lf 122606352326807) (lf 140200551768223) (lf 1044962122311188646) (lf 3391845))) (node (node (node (lf 1006706695) (lf 123155772080156) (lf 1006706695) (lf 1006706695)) (lf 10920940892388331913224) (lf 6241787981) (lf 132507057856689)) (node (node (lf 1543675923) (lf 138549740404776) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 1728659) (lf 141304224686273)) (node (node (lf 13745439023113) (lf 131954818023496) (lf 13745439023113) (lf 13745439023113)) (lf 35738221977645) (lf 122610245099679) (lf 3522871)) (node (lf 88521357598865) (lf 1614019) (lf 15638257865) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 117658348077086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430754) (lf 5302181903) (lf 2105577)) (node (node (lf 29139004465157) (lf 105565330604086) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136010772) (lf 122609976631495) (lf 3416479)) (node (node (lf 50029859676187) (lf 138553498501216) (lf 50029859676187) (lf 50029859676187)) (lf 103915996946589) (lf 1585320401457348688) (lf 3375433)) (node (lf 303139) (lf 56630687899719) (lf 68727060930637) (lf 3539327))) (node (node (node (lf 110512261111943) (lf 1597603) (lf 110512261111943) (lf 110512261111943)) (lf 3288719399) (lf 53331750412361) (lf 2089087)) (node (node (lf 30238247673875) (lf 117660629778496) (lf 30238247673875) (lf 30238247673875)) (lf 12819292327) (lf 68725987057755) (lf 3522841)) (node (node (lf 10478164998020038606868) (lf 16913358972) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 69823216705591) (lf 13134568226422339960868) (lf 3473751)) (node (lf 30239724216359) (lf 7896134315035445444742) (lf 69826572574799) (lf 131951059927056)))) (node (node (node (node (lf 4630618117) (lf 138548666662936) (lf 4630618117) (lf 4630618117)) (lf 8486285992611741450374) (lf 1044949476249731208) (lf 1974385)) (node (node (lf 113809185431687) (lf 100066832859176) (lf 113809185431687) (lf 113809185431687)) (lf 62125695672361) (lf 132506252353741) (lf 141304359002337)) (node (node (lf 118208171532435) (lf 16107044931) (lf 118208171532435) (lf 118208171532435)) (lf 12819341499) (lf 105784551419033653416149022) (lf 3244331)) (node (lf 122606218076311) (lf 1581121) (lf 62129454243941) (lf 3457383))) (node (node (node (lf 2617434119) (lf 131951865233436) (lf 2617434119) (lf 2617434119)) (lf 15637815465) (lf 14027432133) (lf 9445818464106941382832)) (node (node (lf 10403094675) (lf 12080144436) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 1720516) (lf 17248821441)) (node (node (lf 1261021641035644936) (lf 14362116182) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723839311917) (lf 140202699579551) (lf 3408193)) (node (lf 123708011454623) (lf 1613893) (lf 15638012073) (lf 3252619))) (node (node (node (lf 40134925950983) (lf 131951999451166) (lf 40134925950983) (lf 40134925950983)) (lf 7315267629) (lf 14027448519) (lf 16980598971)) (node (node (lf 99516339626131) (lf 117659958689846) (lf 99516339626131) (lf 99516339626131)) (lf 12148056213) (lf 118211594469526) (lf 3547567)) (node (node (lf 102815008792731) (lf 1925220) (lf 102815008792731) (lf 102815008792731)) (lf 7084401006900703232156) (lf 123710025113761) (lf 3490121)) (node (lf 1466531) (lf 98530627489893313900199942) (lf 110016824881924623630434348) (lf 92368640737296))) (node (node (node (lf 110511187370117) (lf 14362632278) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 53331750395977) (lf 210015244501054)) (node (node (lf 30238247673863) (lf 12885778496) (lf 30238247673863) (lf 30238247673863)) (lf 12282405017) (lf 53332555702301) (lf 3359007)) (node (node (lf 103914654638229) (lf 139654083887216) (lf 103914654638229) (lf 103914654638229)) (lf 140200686117051) (lf 1612349146718330918) (lf 3178845)) (node (lf 56627600613383) (lf 12101532530700077023300) (lf 110620845065368920025317422) (lf 86871619387416))))) (node (node (node (node (node (lf 1106053) (lf 100065759117336) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 12101532530700077006856) (lf 132507192058031)) (node (node (lf 7379454317793297612932) (lf 15435874339) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819226791) (lf 62127843385361) (lf 141304358887647)) (node (node (lf 47832446984199) (lf 13422362691) (lf 47832446984199) (lf 47832446984199)) (lf 1581237) (lf 53332690034775) (lf 3211559)) (node (lf 846763051944411276) (lf 140200686117023) (lf 131407277777095) (lf 3375457))) (node (node (node (lf 13221568645) (lf 98966515908636) (lf 13221568645) (lf 13221568645)) (lf 57727649128487) (lf 1794255) (lf 13577312605488242360368)) (node (node (lf 44533509398537) (lf 117659019165736) (lf 44533509398537) (lf 44533509398537)) (lf 62125695639569) (lf 132505178546321) (lf 141304358904033)) (node (node (lf 118209782145159) (lf 17047249022) (lf 118209782145159) (lf 118209782145159)) (lf 12550824091) (lf 123710025162959) (lf 3391797)) (node (lf 8191210140627843104910) (lf 175926223028272) (lf 57731273269289) (lf 3211631))) (node (node (node (lf 13355786375) (lf 92369580261406) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 15906480269) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 12080414772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 1761367) (lf 3219847)) (node (node (lf 10268893321) (lf 138552827412566) (lf 10268893321) (lf 10268893321)) (lf 139101174472891) (lf 9371954918371161129118) (lf 3547567)) (node (lf 123708011454621) (lf 13758963909) (lf 1958123) (lf 3416479))) (node (node (node (lf 40133852274697) (lf 12080021539) (lf 40133852274697) (lf 40133852274697)) (lf 15906250925) (lf 16040714439) (lf 1711436585126035516)) (node (node (lf 10268876933) (lf 15772074038) (lf 10268876933) (lf 10268876933)) (lf 170428463505446) (lf 1558297154291458074) (lf 3211543)) (node (node (lf 981886983952621714) (lf 15772467302) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823350956091) (lf 140752589668512) (lf 3260747)) (node (lf 29139809902597) (lf 113812943986823) (lf 139104127393965) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 117657945423896) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 128107132035269) (lf 140203773452495)) (node (node (lf 112710479126669) (lf 16107044899) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 132505178595529) (lf 1153061709118554334)) (node (node (lf 118207768879251) (lf 15033172035) (lf 118207768879251) (lf 118207768879251)) (lf 1581209) (lf 53332690001951) (lf 3408169)) (node (lf 10551960982613777367054) (lf 105015642808479) (lf 131407143297191) (lf 3490145))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929636) (lf 1053962173398220994) (lf 141303419363505)) (node (node (lf 7674638256168252850316) (lf 11275165736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132504104607919) (lf 8855446076609906966672) (lf 17249050849)) (node (node (lf 7896026202252887867526) (lf 126457259802696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35738222026805) (lf 123710025097375) (lf 3424567)) (node (lf 88521357631633) (lf 1597507) (lf 62129453998121) (lf 3342703))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 7449747535) (lf 1024101)) (node (node (lf 15944596496389) (lf 131953475846196) (lf 15944596496389) (lf 15944596496389)) (lf 6863008549520194945170) (lf 188022327394326) (lf 3293443)) (node (node (lf 1269787) (lf 15033262176) (lf 1269787) (lf 1269787)) (lf 139101174472885) (lf 53332690051153) (lf 3227975)) (node (lf 7084274890716363292816) (lf 1630279) (lf 68727060930661) (lf 3441023))) (node (node (node (lf 92918464454791) (lf 12885426211) (lf 92918464454791) (lf 92918464454791)) (lf 15906218125) (lf 16040714383) (lf 140754468946108)) (node (node (lf 12147925125) (lf 12885450816) (lf 12147925125) (lf 12147925125)) (lf 1396149973036613654) (lf 14698569883) (lf 3424537)) (node (node (lf 51131384569883) (lf 16107044971) (lf 51131384569883) (lf 51131384569883)) (lf 69823350956079) (lf 1053968771877191842) (lf 3178833)) (node (lf 88255274378863047984037892) (lf 127008023109831) (lf 69826572574823) (lf 9664495632)))) (node (node (node (node (lf 873787397950718084) (lf 10201423896) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298439) (lf 936859236700815496) (lf 8855513644349823500462)) (node (node (lf 9961593105863934074886) (lf 17046683683) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416622097) (lf 132505178595473) (lf 1148555359906676926)) (node (node (lf 100615582834823) (lf 15435874371) (lf 100615582834823) (lf 100615582834823)) (lf 4228358203) (lf 52232909938719) (lf 3522857)) (node (lf 122608365609119) (lf 7084410014100092207262) (lf 1071984270166769830) (lf 3539301))) (node (node (node (lf 1543577607) (lf 10469802012) (lf 1543577607) (lf 1543577607)) (lf 11342766245) (lf 6241755205) (lf 9445818464107210014896)) (node (node (lf 1812111379) (lf 139649252048936) (lf 1812111379) (lf 1812111379)) (lf 132503030833297) (lf 14698602707) (lf 141304224555201)) (node (node (lf 1261021641035644936) (lf 138551887888456) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738221977629) (lf 140202699612319) (lf 3277117)) (node (lf 106113677910169) (lf 1630403) (lf 15638257833) (lf 3482023))) (node (node (node (lf 1122313) (lf 123155906297886) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 7449862223) (lf 2097384)) (node (node (lf 10182836931262867980292) (lf 12214362166) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12685058227) (lf 122609976631447) (lf 3449251)) (node (node (lf 50029725442067) (lf 139653010145376) (lf 50029725442067) (lf 50029725442067)) (lf 139100905971885) (lf 193520556818512) (lf 3408201)) (node (lf 319523) (lf 47833655336967) (lf 68727060930605) (lf 83572547584016))) (node (node (node (lf 84122371432581) (lf 13422362659) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 62127843434569) (lf 69826438225983)) (node (node (lf 47830433718291) (lf 123158187999296) (lf 47830433718291) (lf 47830433718291)) (lf 12819292311) (lf 53332555816989) (lf 3326235)) (node (node (lf 10478164998020038557708) (lf 17046683755) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 69823216672815) (lf 1892455) (lf 3490135)) (node (lf 56628003282983) (lf 8486430125394151096454) (lf 69826572574767) (lf 138548129792016)))) (node (node (node (node (lf 2483200005) (lf 139648178307096) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 12175328519692063703106) (lf 62129856716849)) (node (node (lf 96217938927759) (lf 105564391079976) (lf 96217938927759) (lf 96217938927759)) (lf 35737416605713) (lf 123709085556881) (lf 141304359002305)) (node (node (lf 118209782145171) (lf 16107724912) (lf 118209782145171) (lf 118209782145171)) (lf 12685107379) (lf 105785658223678075989245982) (lf 3260715)) (node (lf 105014032031887) (lf 1441187619047702576) (lf 57731273498697) (lf 3506535))) (node (node (node (lf 4765048839) (lf 138548935098396) (lf 4765048839) (lf 4765048839)) (lf 8560081976655523119240) (lf 15906513101) (lf 9445818463007429755056)) (node (node (lf 12013707411) (lf 13087703092) (lf 12013707411) (lf 12013707411)) (lf 8855301943827497320616) (lf 1720468) (lf 9482770506746634698944)) (node (node (lf 153933305790472) (lf 126458199326806) (lf 153933305790472) (lf 153933305790472)) (lf 68723839311901) (lf 140202699514015) (lf 3440961)) (node (lf 88521223381137) (lf 55530505183301) (lf 1080992019110232232) (lf 3449251))) (node (node (node (lf 22541666164741) (lf 138549069316126) (lf 22541666164741) (lf 22541666164741)) (lf 7315365933) (lf 14966989007) (lf 17114816731)) (node (node (lf 10537312403) (lf 123157516910646) (lf 10537312403) (lf 10537312403)) (lf 846776247694688404) (lf 122060220711062) (lf 3383707)) (node (node (lf 120407194837147) (lf 16107044964) (lf 120407194837147) (lf 120407194837147)) (lf 9298023808194401632412) (lf 141302345490593) (lf 3539273)) (node (lf 1859747) (lf 98531217785703672605851654) (lf 110016824868412175078228012) (lf 98965710602256))) (node (node (node (lf 92919001391241) (lf 15033172003) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 62128917192781) (lf 1720444884026638398)) (node (node (lf 47830433718279) (lf 15772155968) (lf 47830433718279) (lf 47830433718279)) (lf 1499317) (lf 68725987057693) (lf 3490079)) (node (node (lf 6936696433977169445004) (lf 139654889193596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115691372703) (lf 1612345848116068390) (lf 3277149)) (node (lf 30239724199943) (lf 12101424440460528091144) (lf 110621361578709332567638062) (lf 10200834072))))) (node (node (node (node (node (lf 1335429) (lf 105563317338136) (lf 1335429) (lf 1335429)) (lf 88859811120685952352403462) (lf 114912455614661) (lf 140203907735759)) (node (node (lf 9887797121270329483268) (lf 15436374118) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419407) (lf 62128917192721) (lf 141304358887615)) (node (node (lf 84023517546408279781031942) (lf 13423370312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1482921) (lf 69825498701915) (lf 3227943)) (node (lf 846764701413179532) (lf 105015911309471) (lf 131407277777063) (lf 3408225))) (node (node (node (lf 11074117765) (lf 100066027552796) (lf 11074117765) (lf 11074117765)) (lf 26940786647049) (lf 1925327) (lf 13577312604388730732592)) (node (node (lf 6493974569610265067656) (lf 123156577386536) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 132506252353681) (lf 141304358904001)) (node (node (lf 6715326495144419672198) (lf 117661166649416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16845856923) (lf 140202833862871) (lf 3506485)) (node (lf 8191210140627843072142) (lf 175926223011888) (lf 62129454227529) (lf 3244399))) (node (node (node (lf 10134610055) (lf 98966650126366) (lf 10134610055) (lf 10134610055)) (lf 1417379) (lf 1695823) (lf 1859763)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 52232641372183) (lf 3227907)) (node (node (lf 10805780629) (lf 139652339056726) (lf 10805780629) (lf 10805780629)) (lf 103916399665309) (lf 9371954918370892693662) (lf 3178821)) (node (lf 123705863905425) (lf 13490495621) (lf 1925347) (lf 3359103))) (node (node (node (lf 40134926016521) (lf 12080930868) (lf 40134926016521) (lf 40134926016521)) (lf 11611185293) (lf 13893165199) (lf 141304224768189)) (node (node (lf 12147957909) (lf 131953610063926) (lf 12147957909) (lf 12147957909)) (lf 170428463505430) (lf 14967070931) (lf 3277079)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 35738356211759) (lf 1153045214564843680) (lf 3293515)) (node (lf 55528894308389) (lf 127008023060679) (lf 1080994218401956012) (lf 109960827043856)))) (node (node (node (node (lf 1597575) (lf 123155503644696) (lf 1597575) (lf 1597575)) (lf 100617059360903) (lf 114912455598217) (lf 140203773452463)) (node (node (lf 112711552966797) (lf 16107462768) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 114912858284177) (lf 1153061709118554302)) (node (node (lf 87421443301511) (lf 15033983072) (lf 87421443301511) (lf 87421443301511)) (lf 1384601) (lf 69825498701903) (lf 3424553)) (node (lf 105014166282395) (lf 140200551833775) (lf 1071984270166999238) (lf 3514795))) (node (node (node (lf 13221798021) (lf 109961632350236) (lf 13221798021) (lf 13221798021)) (lf 10920940888539839889416) (lf 1679437) (lf 141303419347177)) (node (node (lf 7674638256168252850312) (lf 15771959336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849681) (lf 1761491) (lf 17249050817)) (node (node (lf 7896026205551489900678) (lf 13422649416) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35738222026781) (lf 140202833862815) (lf 3473719)) (node (lf 106113677910173) (lf 565315) (lf 16175145191) (lf 3375473))) (node (node (node (lf 13355901063) (lf 13087522846) (lf 13355901063) (lf 13355901063)) (lf 1925295) (lf 6375989319) (lf 1024053)) (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 1540282755446259734) (lf 3326211)) (node (node (lf 17044376608787) (lf 15772418144) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472877) (lf 1585320401457348688) (lf 3293511)) (node (lf 8265006124671624773784) (lf 47834058006599) (lf 62129722662989) (lf 3473791))) (node (node (node (lf 110510650499207) (lf 12886237248) (lf 110510650499207) (lf 110510650499207)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 139105000063164)) (node (node (lf 6641530511650192507012) (lf 13087801408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819292339) (lf 16846119067) (lf 3473689)) (node (node (lf 51131384569877) (lf 16108052592) (lf 51131384569877) (lf 51131384569877)) (lf 69823350956063) (lf 59930162274341) (lf 3359063)) (node (lf 774711505958748292) (lf 127007486173319) (lf 62129856897103) (lf 126453501706256)))) (node (node (node (node (lf 1409359877) (lf 15771828248) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 1044945627757707400) (lf 9372026984762365821102)) (node (node (lf 87420906365063) (lf 17046986878) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446959) (lf 123709085556937) (lf 17249067261)) (node (node (lf 118207768879239) (lf 15436636262) (lf 118207768879239) (lf 118207768879239)) (lf 4094124059) (lf 69825364418639) (lf 3162411)) (node (lf 87421577519247) (lf 9371810785588751548590) (lf 1071983720075411622) (lf 3359079))) (node (node (node (lf 2617319431) (lf 126454307012636) (lf 2617319431) (lf 2617319431)) (lf 11879653543) (lf 7315628109) (lf 8892402629997261095088)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 14430134419) (lf 17248952545)) (node (node (lf 1261021641035644936) (lf 139651399532616) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723839311925) (lf 140202699579599) (lf 3350935)) (node (lf 123705863954585) (lf 1728707) (lf 16175145161) (lf 3506545))) (node (node (node (lf 22541666164743) (lf 10604019742) (lf 22541666164743) (lf 22541666164743)) (lf 3288703013) (lf 7449731087) (lf 17114833147)) (node (node (lf 86321931657363) (lf 13087719478) (lf 86321931657363) (lf 86321931657363)) (lf 12148170901) (lf 122060220809414) (lf 3482023)) (node (node (lf 10404369013426501148690) (lf 15435874404) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905971869) (lf 193520556802128) (lf 3424585)) (node (lf 1351843) (lf 56630687948871) (lf 68726792429613) (lf 85771570872336))) (node (node (node (lf 92918464454789) (lf 13423108168) (lf 92918464454789) (lf 92918464454789)) (lf 3288719375) (lf 62128917192783) (lf 210015244632158)) (node (node (lf 30238650343447) (lf 12885721152) (lf 30238650343447) (lf 30238650343447)) (lf 12282290327) (lf 68725718605853) (lf 3391773)) (node (node (lf 86322065875085) (lf 17047576702) (lf 86322065875085) (lf 86322065875085)) (lf 69823216672799) (lf 61029808136231) (lf 3539287)) (node (lf 30239321546759) (lf 8486466157489704943750) (lf 69826438291535) (lf 139647641436176)))) (node (node (node (node (lf 4630683653) (lf 86871887822876) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 1695949) (lf 62129454063665)) (node (node (lf 113810124972175) (lf 11274838056) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446957) (lf 132505178579089) (lf 17249067249)) (node (node (lf 100615985488007) (lf 16912449603) (lf 100615985488007) (lf 100615985488007)) (lf 12685107355) (lf 123710025195735) (lf 3309867)) (node (lf 7010483411371519295630) (lf 1441187619047702576) (lf 57731273498665) (lf 3539303))) (node (node (node (lf 9597689991) (lf 139648446742556) (lf 9597689991) (lf 9597689991)) (lf 385069) (lf 14027432077) (lf 2056419)) (node (node (lf 14161191059) (lf 109963242962996) (lf 14161191059) (lf 14161191059)) (lf 8855234388183685070992) (lf 14094467220) (lf 3162371)) (node (node (lf 153933305774088) (lf 14362173526) (lf 153933305774088) (lf 153933305774088)) (lf 33538661785629) (lf 9371954918371161194702) (lf 3473729)) (node (lf 123705863938201) (lf 55530236715013) (lf 893035) (lf 3187075))) (node (node (node (lf 40133852209157) (lf 139648580960286) (lf 40133852209157) (lf 40133852209157)) (lf 11879686309) (lf 16040730831) (lf 17114816699)) (node (node (lf 12147925139) (lf 12214632502) (lf 12147925139) (lf 12147925139)) (lf 1499191) (lf 6376104027) (lf 3178765)) (node (node (lf 837756402579759250) (lf 16912449636) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564735) (lf 141302345375905) (lf 3162443)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 139104396091597) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 15033720928) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 53331750395921) (lf 1720444884026638398)) (node (node (lf 47832447000599) (lf 131954281152576) (lf 47832447000599) (lf 47832447000599)) (lf 1581239) (lf 68725718491165) (lf 3522847)) (node (lf 720662262378037388) (lf 140200686117047) (lf 13208364209916567142438) (lf 3211615)) (node (lf 56628540203047) (lf 99135754491495030974873608) (lf 110621361574202983892762670) (lf 10939990040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13224bfc3690741 0x1d400a498187a6 0x13542a0498380d6 0x135632484e705f2) (w 0x139e37687bd0f11 0xddc33d49858aa2 0xdec1c18252930f 0x1aa6354856a86f7)) (q (w 0x133a3c9c7c50f25 0x4f437486dd0ede 0x2424c5c50d1313 0x143426740918886) (w 0x263e29b84d6931b 0x1d4c4c8c7c90edd 0x1b5c3cd857c9327 0x7e426786d78ee6))) (q (q (w 0x1caa4cac3d30b4a 0x266637489978f92 0x267609c899b85ce 0x1f0a4cfc511130d) (w 0x268e3c389a18f8a 0x269602b805d0005 0x90c1ba81f305c9 0x1b24380871b03da)) (q (w 0xc35f86c70d82 0x26a62f68678934f 0xf2a4d5c6410d19 0x26b625d84bd005a) (w 0x264437449af8962 0x4f44d9c4cb1363 0x19ea4dbc065136b 0x26e63b886d50f9a)))) (q (q (q (w 0x12f401680dd0029 0x190425e49bb8976 0xb9a4dfc669137b 0x195c33449c18206) (w 0x271608984d89387 0x13324e3c7c90f8d 0x26e426549c98206 0x14941f084dc9397)) (q (w 0x3b41e384be939b 0x263607c898c939f 0x270a4e8c30f1139 0x233c46889d38d2e) (w 0x1abc35688f493ab 0x254c35d890093af 0xe0412949d993ae 0x1f1437b437986f2))) (q (q (w 0x195c34e866c8703 0x27763e2873a93b7 0x24024e8c30d13a1 0x240a4efc6a30d2e) (w 0x27864ef897d0d5e 0x21524f1c7c10ec1 0x19b20dac1c9036a 0xd344ed49e58cae)) (q (w 0x279e3e48784869b 0x27ae2aa89e98f8e 0x19524f6c39304a5 0x254c2d989ef8d2e) (w 0x27c64a589551252 0x27ce3cd87b50ee5 0x13244fac9e70edd 0x27e63c7878c93ef))))) (q (q (q (q (w 0x27f62aa89fb8e82 0x277439243a38746 0x28061f384da93ff 0x2744400830b100d) (w 0x281629484d89407 0x12ea503c6d90fa1 0xc3c44c4a09878a 0x195c3354a0b8612)) (q (w 0x283e1f484dc941b 0xdac33d4a118a76 0x28563e487389427 0x1ce250bc69b13c9) (w 0xe941728a19932e 0x287607388249437 0x15aa50fc3c50985 0x172c3374a218942))) (q (q (w 0x289607388989447 0x1e5c513c7c90f5d 0x2342515c6251453 0x1e142aa4a2d81ce) (w 0x1c7c3c18766945f 0x52518c243083a 0x114c2644a3381be 0x90c368872088a7)) (q (w 0x28d625784bc8e43 0x94a51bc3570cd9 0xd7c1d24a398cb6 0x271629d89c49477) (w 0x106250ec0e31439 0x1c9251ec4170876 0x177c3384a3f8f8a 0x290e1f484da9483)))) (q (q (q (w 0x1f1a1c4c38904a5 0x291e1d28a45942a 0x1e5a4ffc9ff074d 0xc3c45a4a498f92) (w 0x293632c84f09497 0x1f1a38fc71f0485 0x289e33c87c7944e 0x132a527ca451351)) (q (w 0x1e14528c6dd0ede 0x5252ac55514a7 0x249a427c843109e 0xb3252bc3ed07c6) (w 0xc2c1828217049a 0x28641d04a5983b2 0x2976326892a94b7 0x297e36e872b05d1))) (q (q (w 0x22fc530c6511255 0x2e400a80ed14c7 0x12bc0ec84d9097a 0x28ce0768a3294cb) (w 0x79c15189ff05a5 0x8d4137825293ff 0x27fc4518209046e 0x199c4788933066a)) (q (w 0x24d435786ab0cb6 0x1104221892b0c9a 0x22fc32584e9085a 0xb400a80df017a) (w 0x20bc25e84bb018e 0x12bc32a8a651376 0x7641da893107e6 0x8d62c5858900a2)))))) (q (q (q (q (q (w 0xcd44a286af11e5 0x194449d46678682 0x10b2533c8c114cb 0x12f4534c4b1143e) (w 0x299c536ca3314d7 0x130a533c94103b2 0x10b400a83c501d2 0x29be4dd84b10966)) (q (w 0x29a60718a691375 0x1a542f486370d79 0x29ae1da8a6a94e3 0x29ce07280d90029) (w 0x286a535c3b514d6 0x250c1b58a758546 0x29de34b86ab128e 0x29e623880550835))) (q (q (w 0x12f253dc4af09b1 0x1a0c3304a7394e6 0x29f6127824d09d2 0xb8a53fc1591305) (w 0x193440842e39432 0x29ca541c81b1503 0x190434a4a73895e 0x2a1e17e8804950b)) (q (w 0xc2445b4a899006 0x29ca544ca890606 0x193c40d4a8b83b2 0x2a3e5448a8b151b) (w 0x286a548c5031425 0x27fc4084a9386d6 0x2a5e1b582e4952b 0x5254cc7390741)))) (q (q (q (w 0xb9206bc0e101ae 0x2a761b58a9b94b6 0x2a7440e86971519 0x1fe44028803066a) (w 0x20044dd820b060e 0x280c25781f103b2 0x1f0e4ee87c2953f 0x277639287c50e19)) (q (w 0x2a8638787bd0e79 0x118c551c4eb0a7d 0x29a2552c1a7033e 0x1b6c3bb4a6987c6) (w 0x29aa553c73309a2 0x29ae02881d907c6 0x2a72554c4b10859 0x7645364aab866a))) (q (q (w 0x2ab6328881094db 0xf8c5368aaf9006 0x2ac640b8051076a 0x1a5c4038a9d1039) (w 0x19545468ab38d5e 0x2064355881a956b 0xe9c2a882a309fa 0x1dbc36e87390f0a)) (q (w 0x1a5440e850b0992 0xc0417988071002 0x2ad44024ab785fe 0x19540f883cd156e) (w 0x201c357881a956b 0x26b21a0c3350682 0xfcc2318ab50c82 0xd0402883b5098a))))) (q (q (q (q (w 0x2e400a49ad8caa 0x12ec25e84d9005a 0x2ade25784e9156b 0xc4452c80bd0979) (w 0x2adc3258a5985e2 0x12bc54f842d043a 0xed44d6880d07da 0x162c2c6805103b2)) (q (w 0x162432a8ab1102e 0x12bc52c49ad9006 0x85c5598a7c94b3 0xd040f881d9100a) (w 0x1aac54a881894fb 0xb7c17f8807151e 0xd0425e80c714fa 0x29f610e84af0caa))) (q (q (w 0x2acc351824d0cc1 0xbdc4028311042e 0x29643258a7d09b2 0xfcc54f84af043a) (w 0xd044d6841f0846 0x1440f881d9076a 0x195455888170b16 0x26ea1a0c8030b12)) (q (w 0x1440ec83b50c82 0x200a4d6c3410ff2 0x12bc4dd4a59951a 0x1440ec83b507e6) (w 0xc443578a8c94fb 0x87440185890caa 0x1d4c1dd83fa951f 0x12042d686dd0986)))) (q (q (q (w 0x5440c876f01d2 0x12cc355850b0992 0x1a543258a59103a 0xed454782f305e2) (w 0x163402881d9079a 0x162432a880b0b16 0xfb44068463135a 0x2ac41a087f914fa)) (q (w 0x1b643ba84c894b3 0xdac28582e50e62 0xd7c19b8a9a951f 0x207434b86951036) (w 0x20041058805151e 0x118c4068a591406 0x1fe44d68a7d07da 0x7c41e688030682))) (q (q (w 0x162432a8ab10b1a 0x195434b8a828683 0x29660f88a92935b 0x1dc63e687bd0ee1) (w 0x1aac5414a958992 0x207452c82a31032 0x2a244038801135a 0xd041678305060e)) (q (w 0xe921a0c5890caa 0x1dbc26449ad86de 0x1d5a54fc6dd1537 0x2ace3c48ab18f7a) (w 0x2ae62aa8ab78806 0x1cb255dc6570d19 0x2afe3e68abd8f7a 0x1f52560c67b05ca))))))) (q (q (q (q (q (q (w 0x1eec3634ac380ce 0x2a6a562c0030e36 0xd541294a9b8a16 0x2b263de870e958f) (w 0x1caa563c349158d 0x1434176855513ce 0x142c26449e786d2 0x2b360ae84f09597)) (q (w 0x69a567c36b0749 0xd641294ad1835a 0x27a433d4ad38696 0xe5a56bc55515ab) (w 0xe5e0d381a10646 0x1dd2367c6d10d9d 0x1dd639886d18f1e 0x16a456cc1e70459))) (q (q (w 0x2b761b58ac095b7 0xe8256fc6590c95 0x1542570c55113f6 0x12042ab49f793ee) (w 0x2b962c4865495c7 0x192a573c2a30749 0x8dc10b43218642 0x197c129423784fe)) (q (w 0x2ba63ba82e88cbf 0x262a575c0ff099e 0x1e3c3ad498b81f2 0x100c577c71315db) (w 0x16b4578c4810462 0x2bac4694af38546 0x1bce36d86f295eb 0x3c409e4af7827e)))) (q (q (q (w 0x2bee243855495f3 0x2bf636486c70005 0x4fa57fc5cd1275 0x1a45794985930a) (w 0x22a447b895d1603 0x2c162d584009607 0x2b9a0d1c15b0345 0x23c446c893306d6)) (q (w 0x18c09e4b079146 0x2c2e0348b049613 0x20ba586c7210f59 0x1c52587c82300d2) (w 0x1b6c39947158db6 0x12042d684028e67 0x1ca2589c0691623 0x2b1412147298db6))) (q (q (w 0x2c565598556958b 0x90a58bc48107f5 0xd7c34a471b8e36 0x2c6e03484009633) (w 0x100458ec5ab12b9 0x107258fc0691622 0xd1c12947638ec6 0x1a44584b2186a6)) (q (w 0x1ed43d94b238902 0x189c592c78b0f67 0x2acc1fd4b278aae 0x257c34b89609653) (w 0x1a5c34f89789657 0x25f4355897a965b 0x1f143754b2f965a 0xa8c56d47c58e4a))))) (q (q (q (q (w 0x2cc657683fa95b7 0x1d0c31386db0f71 0x1d663da87588db7 0x3041664b338dde) (w 0x2cd6599813e8183 0x2a5a59bcab30aa9 0x2cee36e8b398e56 0xe9259ec5550f0a)) (q (w 0x1943ed4b3f8e7a 0x2cd45884b4180d2 0x139c2ab4b4380d2 0x1b1c4d24b45827e) (w 0x3dc1754b478d92 0x269e0f289a69693 0xa5a5c9990279 0x2d225a6c6c10d7e))) (q (q (w 0x79c4d34b4f86ee 0x1c463da8710934f 0x2ba42664b518dde 0x197a5a9c0ff15d3) (w 0x3ec09e465f8b92 0x1b1c4d2800316ab 0x79c47b46c78d92 0x26963de86ec8d93)) (q (w 0x2d6609c8b578e7a 0x2d6e07880c70271 0x2d764138a8f107d 0xbaa57cc05515f1) (w 0x195c3474b5f86d2 0x8de0ec823696c3 0x23cc5b1c2ff11b5 0x2d9e07c884896cb)))) (q (q (q (w 0x9f42fd83651619 0x20ba13ec6770cf6 0xdbc19a885115a2 0x1f9c15183a5074e) (w 0x119c1f184631146 0x2c3602f813e95a3 0x2cdc5884b6981a2 0x194442b4b378902)) (q (w 0xe9c50a876e96d7 0xdcc14d89a6942b 0x8c411780f301f6 0x1cac38982e905ca) (w 0x1d4c3ad86dd0db2 0x251c03485ad1622 0x229446d88c1124e 0x269e4848879127e))) (q (q (w 0x2ba5b6c16f0aa1 0x1ba40d6839715f2 0xa9c36e88310fd2 0x8243958667051e) (w 0x269c1728a9d1526 0x214c233845b06d6 0xfcc46088db1286 0x7c41e683b511e6)) (q (w 0x1444285850300a2 0xed42578ab48ccf 0x299a4d3c05103b2 0xed44d3866707c6) (w 0x1aac34b86af00a2 0x249a333c50b0a06 0x22945808a5714ce 0xf341da88f31286)))))) (q (q (q (q (q (w 0x29ec52bc05103e2 0x249a549c20b05ee 0x23cc4a188a51602 0x142c5498666956b) (w 0x199e35586af0a06 0x1e1454dc6dd1535 0x2dbe2408af98aaa 0x15541af848715a1)) (q (w 0x2a6c39c8785074a 0x22c0d6818695a3 0x120c41d87f315a6 0x4fc2aa80c7019e) (w 0x216c54d86e90f0a 0x2bdc3bb4b719316 0x56c41d8acb019e 0x216c0d48b7104a6))) (q (q (w 0x24cc46680691316 0x2b4445f41a99162 0x2b461e68b010546 0xf345688b6f1145) (w 0x2b461da84c507e6 0x22744788069166d 0x119c23181a915a2 0xed426283f3084e)) (q (w 0x2cd458f41a9879a 0x2ca42aa442780d2 0x109c45884810b4e 0x31c25d83bb1606) (w 0x118c2698235097a 0xf340d48a93156a 0x1abc02881f103b2 0xd0457286670d56)))) (q (q (q (w 0xbcc17b82110416 0x1964504842c8353 0x11c420d42358c96 0x130c3c280230aaa) (w 0x543b783c50dba 0x12c42598acb085a 0xf341da88af046a 0x4fc53c8554884f)) (q (w 0x1e1437484c3018e 0x8d6554823489a7 0x232c4b78adb12b5 0x134c1e2823511fa) (w 0x2a6c35586af0e16 0xf9c1f18a57084e 0xed410582f10352 0x1440f881d9079a))) (q (q (w 0x1aac357858b0b12 0x6a61a08ae50cce 0x237a11ac61d0aa9 0x134e45b84278ca2) (w 0x299c1e68af5151e 0x7c41da83e707c6 0x295e357866700a2 0x20ec533c4811679)) (q (w 0x29e64138829105e 0xcd44668481117d 0x2cf436e87390742 0x5c2549c36b1672) (w 0x1b940438107016e 0x1b04362842f0dbe 0x14cc38b8719085a 0xdb414f88490486))))) (q (q (q (q (w 0xd4032836f06ca 0x4fc1d083a70032 0x1bb43a082d30272 0x1b5436c86f70e4a) (w 0x1e1c3c4878d0da6 0xcd406784810aaa 0x236447383ed134e 0x21a447188e5116e)) (q (w 0x29e41da8a9311b6 0x7c435786ab0cce 0x21e32888f6806b 0x1abc01a86c19172) (w 0x23cc5338942806b 0x26ec257892711b6 0x7c40ec83b5006a 0x199c35586af00a2))) (q (q (w 0x2dbc473403594ae 0xd457a8a8f11b2 0x1aac0f883cd14ae 0x2b9435781a90cce) (w 0x1efc38040358682 0xa7c00181ed0d7e 0x6432880f301f6 0xb4c09c813f074e)) (q (w 0x1b6439286ed0e82 0x1e243c686d30daa 0x120458085550f0e 0x29f441f80cf066a) (w 0x251c1f383ed126e 0x22540f883cd15d6 0x2d4c4a341a99246 0x23ac0d48503134e)))) (q (q (q (w 0x234459781f1079a 0x198c01a89e10d2e 0x2caa0d4c34115ca 0x20fc19a80cf13fe) (w 0x2c0449b83e314de 0x25dc0d4820b116a 0xd44f08b2f11a2 0x7c40ec83cd076a)) (q (w 0x1a5c331834100a2 0xf8c536403595ca 0x22d458089370353 0x27845978977060e) (w 0x1a5c33181f1079a 0x6a2333c3b500a2 0xfca0d4c051076a 0x2c1a35fc3b5146a))) (q (q (w 0x1b7439c8753163e 0x130c1dd8acb0ede 0x7640288a3305fa 0x7c410e8ab5076a) (w 0x6a435f83ed079a 0x14451986ab0d5e 0xd433383b503b2 0x85a362c34115ca)) (q (w 0x1b1412786d385fa 0xd402881d9043a 0x2ad42858af88d8b 0x228c35f848107da) (w 0xf3445788b10352 0x7640288a3303e2 0x199c3628307076a 0x2b9435786ab006a)))))))) (q (q (q (q (q (q (q (w 0x193445440358682 0x18dc35e86548683 0xc144de86950bd2 0x764519858d0b12) (w 0xa14122854b006a 0x118c22d841f04fe 0x93c0d483b507e6 0x1dbc266466780a2)) (q (w 0x26ec182835c8d8b 0x7641da8667095e 0x934122803500a2 0x1445198a348ccf) (w 0x5236ac3b503b2 0x192425982dd005e 0x1b6651984bd0986 0x1af236ec64314e1))) (q (q (w 0x17a432086370d2a 0xb740f7802f097e 0x16342c486550dba 0xd418381d91466) (w 0x9fc14282450a96 0x118c22d841f0cce 0x6a41da86d507e6 0x17a61828051049e)) (q (w 0xe9c333cb570279 0x4f236ec0690dab 0x17a436946df80d2 0x17a602881d9060e) (w 0x4fa369c0ff0d89 0x16ac11746e581a2 0x3dc52f46ed83ce 0x1c060ac81808def)))) (q (q (q (w 0x155238bc64f1201 0x142c392c4cf13ea 0x1e1e599813c8edf 0x257a3c6c0f910a1) (w 0x27fc4af49a78ca2 0x27d601a89a69377 0x118c34184e90a7d 0x214403488448d07)) (q (w 0x299e288867a94af 0x29b6452850b1169 0xb2e25982cb0c95 0x2312537c1590189) (w 0x193c2f48a718c9a 0x29e44fa88ce94f3 0x230201ac0350bd2 0x1a5c4688a8f14e6))) (q (q (w 0xc2418688cf1172 0x7640f886551512 0x162402883b5079a 0x12a22f4c0350262) (w 0x6f405380af011a 0xe944fd855693eb 0x29f63e4875294f3 0x2bca549c0750151)) (q (w 0xc0c01a4aa980ce 0x29c21f84a8956b 0x1f243854ad1815e 0x2a2a57ac72b15d7) (w 0x2a2e01a8051076a 0x2bde44d8a8f1149 0x2be64a18a8f11cd 0xe8a580c30f0069))))) (q (q (q (q (w 0x2d74424833506de 0x1f7c05781bd0366 0x2bcc240805500ce 0x19cc2858a8f11b2) (w 0x29dc32a43a38546 0xf3457c83a311b6 0x18ea1d1c46708b6 0x9fc1d18a778d56)) (q (w 0x7c4580821715ee 0x16342c483cd03b2 0x116c55a85e9006a 0x1441da8a8b07e6) (w 0x1dbc081884a8747 0x12cc25e476f8366 0x2bc0a4898315ef 0x116c1da83cd0ede))) (q (q (w 0xa94578476f88ce 0x16b43b787e100ce 0x23c446988ff0902 0xf340f886af11e6) (w 0x85c13f83b507e6 0x195402881d9043a 0x87410b827f14ee 0xed41f9845b03b2)) (q (w 0x16241d189d100a2 0x2a2c55a80350b1a 0x217c08189e68747 0x19c3fb80af0366) (w 0x22d413f8af300aa 0x24dc2408b01042e 0x2784597894711d6 0xf340ec81f10d2e)))) (q (q (q (w 0x119c22d8ab5006a 0x195402883b507e6 0x9fe2c48a8b0746 0xc3c10b824f14d5) (w 0xd402881d904fe 0x29fc0a5424f956a 0x17ea13fc113033e 0x144433e8555089a)) (q (w 0x1f043d2827f10ba 0xcb43fa82430e32 0xe9454e82a10532 0x1441da81d901ae) (w 0x25141b589711122 0x1e1439c83cd151e 0x1ef43e6872b0f92 0x35e0f88a970e5a))) (q (q (w 0xe9413fc2a10fe9 0x2aac41e80d7037a 0x22cc1388287050a 0x1f2439c830f042e) (w 0xdac54b861b0e56 0x19cc18689010d7a 0x152c02881d903e2 0xda450d40d791d2)) (q (w 0x6ac3fa885d054e 0x27d43fa43a3837a 0xa1c579805500ce 0xc3c11b82171166) (w 0x7c41f383ed126a 0x152c02883cd03b2 0x27844be869f165e 0x93c2ba803501ae)))))) (q (q (q (q (q (w 0x29a2395c5e9156a 0x7641da805112e6 0x15405787f48e5b 0xfcc5798aa908b6) (w 0x22cc143872d126a 0x7c41878237042e 0x1441da83cd03b2 0xd406b89e1165e)) (q (w 0x1cac2f48ab50aea 0x23a40f883a3049e 0x93c06b8b2f13c2 0x15d401a85e9156a) (w 0x12f41428a848747 0x118c1878147042e 0x1441da81d907e6 0x25f44b9858d14d6))) (q (q (w 0x17a455a824f01ae 0x7645398575006a 0x1cae01a8051076a 0x2aa402a8ad10fe9) (w 0x85c459828715e6 0xfb449a830f046e 0xf340ec81f107ce 0x1a7c597854b00a2)) (q (w 0xd406b89e112fa 0x17a455a824f0aea 0x30c325472d8e56 0x1a0c29a80c102c6) (w 0x40c42e81a7033e 0x1ce43e486c501e2 0xa1c14282a3074e 0x76410b88b3049a)))) (q (q (q (w 0x25144748051079a 0xcd4395872d061e 0x278459783a3107a 0x162c2ba80d712fa) (w 0x17a416780350a96 0x162432a8ab5049e 0xc9432540c18c9e 0x278c3bf40d7864e)) (q (w 0xc9628e824f883a 0xe9a1d1c0891525 0x1dd4266458b8542 0xa425f45e985da) (w 0x2ac0a381bd0126 0x1f7402a8641015e 0x116c5548af30d2a 0xfcc45f841f08c6))) (q (q (w 0xed41e681f114d6 0x22e4465858d00a2 0x2a3c468869f119a 0x22e41228287050a) (w 0x282c11b88c1042e 0x2a24184830f061a 0xf340ec81f10606 0x30401a813100a2)) (q (w 0x1f1c31140359516 0xd432a40c18cee 0x193c46140358b12 0xa1e17183a4846f) (w 0x230c171c64f12a5 0x163629485628b13 0x1ab4341c64f12f9 0x1b16572803512aa))))) (q (q (q (q (w 0x1cf41d3832b0db1 0x16b4118870f0f7a 0x7c40d4893700d2 0x25dc02883b503b2) (w 0x22d41518309103a 0x25ec36288d1060e 0x255435d89030d6e 0x1622362cae5006a)) (q (w 0x1a8401a86970612 0x8da2c4cae50d8a 0x237434b895305fa 0x8c438587c90da6) (w 0x1a8c47a82a300d2 0x24a434f89510b5a 0x203c1f6893907c6 0xd40f883cd0b12))) (q (q (w 0x1b4e57286c50d42 0xfca36ccb59074d 0x1a5c17141a98352 0xd457286c50d42) (w 0x1441da81a885c7 0xb8c46186d3129e 0xd457286c50d42 0x1b4e25784be8353)) (q (w 0x1d6c20083bb1466 0x16b411887130f1e 0x6a41f3892900d2 0x203c15183b5079a) (w 0x254435188f50b12 0x1440ec81f10d3e 0x1b1435082e31186 0xe9a0d4c03515ca)))) (q (q (q (w 0xc1c11b42e3867a 0x6a4453869712a6 0xd457286c50d42 0x14641b7867a8353) (w 0x3dc5a58b48846f 0x8c45a8813e8b13 0x8c2362c0690b5a 0x1cae2d6870f80d2)) (q (w 0x4a2396ca270c45 0x133a3adc011001a 0x4da3b7c3d30a32 0x2740574137818e) (w 0x260e2f686768eff 0x28c24e8c4a30829 0x18920a9c15102a6 0x1ef43e649e38f8e))) (q (q (w 0x1bc4503867a93cf 0x914124839893eb 0x286e3078252940f 0x135a513c52509ad) (w 0x136a534c4b50a3e 0x136a535c11d096e 0x18c3f34a73895e 0x14bc3484a7780d2)) (q (w 0x2a16232861694ff 0x2a2e2fb85f91461 0x1002519c3b51465 0x1ef43d84a939326) (w 0x2aa63cc86230f63 0x15ea55ac7af0c49 0x14644c34aa99552 0xbb639782ec95cb))))))) (q (q (q (q (q (q (w 0x1e643de87cd0cfd 0xddc08182ec8cff 0x2bc633f857a85db 0x15aa57cc3770a32) (w 0x279c3cc4b01892e 0x2c0e33f857893cf 0x1e6a58fc7730991 0x12442b4479b8f6a)) (q (w 0x2cde29485688f6b 0x2ce624885250ad1 0x1e5a5acc51f0ac9 0x942614aeb95d6) (w 0x1d5e3d8875696bb 0x19c24284050c4e 0x2dbe04e828c8f63 0xca25b8c3cd0af9))) (q (q (w 0x1142c9432982b6 0x2dd621e856a96e7 0x1372367c6cf0005 0x17b457c4b778a4e) (w 0x17a61e985e895f3 0xe225bcc09d034d 0x9341ae4389871e 0xe3e522867c86bb)) (q (w 0x17b431287570805 0xfac20c4b7b890a 0x2dfe29384d896fb 0x2e063e886d109a1) (w 0x188a5c1c7570c49 0xa843f94b858bda 0x1d143a14b878546 0x2e2624286268e87)))) (q (q (q (w 0x20625c5c3d30af9 0x11ba5c6c7d5054a 0x197c347446f813e 0x1fd41528978971f) (w 0x4bc005812a9723 0x1e5c53e84008257 0x1e5e3de8798825f 0xd161a7834504a5)) (q (w 0x1f843ccc2a511fd 0x1bfe3a286fe8f7b 0x29f6474833d104d 0x1a4c34886090cbd) (w 0x2e563a183a49727 0x2e5e11b836f148d 0x23a24f6c9ed1725 0x1a425ccc85d0206))) (q (q (w 0x2e6e32f82530716 0x9e013826703dd 0x9a048c0290121 0x76410c402783ae) (w 0x99e0ed82cc8433 0x1862166c5c90cc1 0xed41fb46198b8a 0x18562e2861487ef)) (q (w 0xfd2309c5c50c25 0xee42b643f5876a 0xfce1da83f28adb 0x85a1e5c3b30795) (w 0x76410d421783b2 0x185e2e286168437 0x7ba2f3c5c30bcd 0x171454241ef83ae))))) (q (q (q (q (w 0x17762df85dc8cc3 0x80a2edc5bf0bb5 0x754103420383aa 0x8160ea8204840f) (w 0xf6a1e1c3af0785 0xec41ef43db8762 0xf761d883dc87bf 0xf022fec5c10bf9)) (q (w 0x17042ff43c1875e 0x17ee2e085fa8bff 0x28420f6c1d303d9 0x6f41d14a118242) (w 0x2a162ce8b8a8747 0x2d7a3b7c0f90edd 0x10a44d74b8b8206 0x114e28b8452935f))) (q (q (w 0x2a2a3d8c2a50f61 0x16845bd4a8b8b82 0x1b36366800296f7 0xa361c6c30005) (w 0x1c6412140038d96 0x90e38e82428d97 0x107238cc75f0839 0x1d9420e471d8ec2)) (q (w 0x1d863b3841c8ebf 0x116220ec7690839 0x1de427244598ed6 0x1bee3e486fa89cb) (w 0x139222cc7c908b1 0x1e3c37844e58f92 0x1bf63c786fc8de3 0x1d2a37cc7450df1)))) (q (q (q (w 0x1efc38c47458f7e 0x1b0e3e086c28e33 0x1c72365c7c10d95 0x1eec381471d8f82) (w 0x1c1e3dd87068e07 0xa3a5c7bb0e99 0x1ea412140038f52 0x1d363d4875e8487)) (q (w 0x1d3a370c7830dc1 0x1e0c3c0474f8f06 0x1b363c186cc8ebf 0x1bd23b0c7830ec1) (w 0xedc00a46f58e6e 0xece1d98014876f 0x521d6c3ad0029 0xee400a43b5876a))) (q (q (w 0x108621080148773 0x52214c4290029 0x244c00a47379142 0x1d9e48380148ecb) (w 0x523b4c8ef0029 0x249400a476b9242 0x1e0648e80148ef3 0x523c1c90b0029)) (q (w 0x245c00a478f91ae 0x1eee48780148f53 0x523dfc8bd0029 0x20b400a47c18fca) (w 0x4e009842c802b 0x10b23e4c8730859 0x3c21640098012 0x10b644587c8801f)))))) (q (q (q (q (q (w 0xeb22b6c1dd0ad9 0x7741dc43ad90e2 0x1cde43187368773 0x1d9a3b2c8830ec9) (w 0x21bc3b4476790ee 0x1dae449876a8ed3 0x1e023bcc8970ef1 0x21ec3c14781911e)) (q (w 0x1e3e435878e8f07 0x1eea3d4c8870f51 0x219c3df47bb90fe 0x1f063ec87c08f7f) (w 0x26ba00ac8210029 0x16b43d847c98846 0x270450c839c8f63 0xf1c1db47d986d2))) (q (q (w 0x12f426184b30fcb 0xcd419b883c905b 0x222e1b489c090e7 0x1f4c450c73305cd) (w 0x235e1bb8ae5117b 0x14ac00748ef8206 0x9ac33649078a42 0x1904487c5e71217)) (q (w 0x26fc25e84c30882 0x245e1bb89c09227 0x247606c80e50e6d 0x248615385cd1711) (w 0x249645f83d3118d 0x2aec348828b0729 0x17b446349af8cae 0xda44754ae5919a)))) (q (q (q (w 0x243c3344b8986de 0x2e762488560921f 0xda446c4b9f8a56 0x11044874ba190a2) (w 0xcd43ec4ba38976 0x45408587be8fb3 0x45607884da8217 0x10125d2c32b074d)) (q (w 0x2c542024ba78902 0x2ea613485e6962b 0x19c433682651471 0x2eae32b86909473) (w 0x15ea5d6c0f315f9 0x2ec62f68baf83f2 0xdcc11681e30e3d 0x19ea5d9c37505c2))) (q (q (w 0x11f420e4bb58a0e 0x173c20e4bb788ee 0x2edc2aa86270a1e 0x1b3c3668bb3176a) (w 0x4e402e805701e6 0x173c3104bb3827e 0x2eee32084da9773 0x18745db85070ced)) (q (w 0x2efe30e8678977b 0x189a5e0c0cd027d 0xb1c1944bc39446 0x4f417082308653) (w 0x17ac281868c85c3 0x189433a8554978b 0x2f2615183a6978f 0x2f2e2df85c10c45))))) (q (q (q (q (w 0x2f360ea81d30459 0xb825e7c6f30f71 0x2f1a170c7150de6 0x1b9a5e3c7910f72) (w 0x41e01d81070006 0x1b9e3b087a10bb9 0x2f4602e80570d9d 0x18942e785f30839)) (q (w 0x3cc1734bd38c4e 0x7a40fb86cf17ab 0x2f545e882330462 0x2f5e283855097a3) (w 0x215c5ecc53b1755 0x23ac1c2884897b7 0xdf41bf885e97bb 0x196c336437d97ba))) (q (q (w 0xd0c121873497bb 0x2ed45db8bd28487 0xe145d5434397a2 0xe00186e28e6b) (w 0x2f5400e80d501f6 0xb8409f813d0466 0x1b8e38a86f30e66 0x12bc5e9c0eb0979)) (q (w 0x2f8606384bc97bf 0x2edc5ebc4f517ad 0x1745d980c90d9e 0x110c0494be380ae) (w 0x32406681068127 0x1bcc09f813d0462 0xf9c26b41078e2a 0x2f9e281867a97cb)))) (q (q (q (w 0x4e25f4c0ed0ed1 0x1c6a5f5c0f30192 0xd841b382e1168e 0x1d0c1d38339074a) (w 0x1bcc5f58715179a 0x2fb60fc857c968f 0x2fbe1bb85110cf9 0x2fc6399871517a1)) (q (w 0x33409e80fb15f9 0x1bc45f58bb317c6 0x11dc3b18bd10e62 0x2edc5f887d308fa) (w 0x2f9c26b4be397ae 0x263e1f0898e97cf 0x12f23abc7570809 0x3243664beb81da))) (q (q (w 0x17b45158bb097e7 0x2fd62f685789457 0x2400780130ed1 0x8cc2b7862697ef) (w 0x2fe60348481080a 0x1de25fdc1f705d1 0x2ff64bb8009001e 0x2ffe04480790161)) (q (w 0x20da5d6c0fb1759 0x1c82600c82f07ce 0x2ef65de8bbf06e6 0x1cd25dfc1150279) (w 0x2d6c26c47358d3a 0x12bc2aa8503097a 0x301607b82e69807 0x54a507c121141d))))))))) (q (q (q (q (q (q (q (q (w 0x6340c58bef08ae 0x1cc455e86fd0f9a 0x1ba255ec51106ee 0x2af41734c07938e) (w 0x2af61bb80f709f6 0x1f4c604c6ff0315 0x11dc23e8bbd02a6 0x19ea5dec51106ee)) (q (w 0xa41e54c0b938e 0x3ac0c384c10886 0x12bc5e98828981b 0x290e0908a42981f) (w 0x9e613a82790cf1 0x304624487190ed9 0x2dba609cbd3107d 0x1a6455d4b6f871a))) (q (q (w 0x305e1c88baa982b 0x35260cc6991755 0x14ec48140038006 0x11542bc40d59096) (w 0x1a41e04c1b889e 0x1b3c0018749027e 0x4f405986ce983b 0x89e11381e9027e)) (q (w 0xf0260fc53b10b9 0x307c4be43c18862 0x30862398762983f 0x2bf43be80c90a01) (w 0x19da611c7630e9a 0xd9433d4c258b82 0x9d413b818c984f 0x30a619583a084ef)))) (q (q (q (w 0x1a42014c2b86be 0x15542268676985b 0xd941d04c2f8a1e 0x30ce05980029863) (w 0xe8261ac02f0765 0x20d21b1c33106c6 0x15c5aa4c3797be 0x4c007876496ab)) (q (w 0x1741194c398012 0x12bc5004c3b83d2 0x4fc01d8c32987b 0x30fe5e68231027a) (w 0x20fa620cbdf104d 0x3b43b54c4397be 0x1bbc3888230988b 0x4fc5a88232988f))) (q (q (w 0x30d60eb8c349893 0xbe261fcc3b187d 0x23f45fb4c4b8246 0x313607b82e897ef) (w 0x2832627c6071575 0x2792628c3550bc2 0x4c1da4c538d32 0x30c61988c3098ab)) (q (w 0x315e14882990e3d 0x1e0a62cc69918a1 0x25040098009001e 0x1554559840498b7) (w 0x317660587389567 0x317e1d28aa10461 0x136a630c1f306ce 0x12f2631c3e9024a))))) (q (q (q (q (w 0x1d0c1d04c6581be 0x2ade55b855698cf 0xd941b683390e3d 0x308a634c3a5074e) (w 0x4fc61d82310076 0x1cf44d28ac9027a 0x1d843bd850118d2 0x1dee03485ab0e32)) (q (w 0x2cd2613cc271461 0x2f543634b35818e 0xef439986f30ec6 0x155c58a8791077e) (w 0x284a363c0690b56 0x31ae3c28c69938e 0x19f2636cb57027d 0xe3c1d24c6f938e))) (q (q (w 0x31ce32d866e98e3 0x2eba63ac6cd18ad 0x265c173467f8cfe 0x31e64fc855698ef) (w 0x101263dcaeb0461 0x2e3a63ec6ef0eb2 0x1a9c15982ad06f6 0x31fe32084ba971f)) (q (w 0x2ebc3a58b5507bd 0x19d43b186f31492 0x1b1c1de87910f0a 0x16ac55b8b150aae) (w 0x19d6283850f00d2 0x4f2363c5e10ce1 0x266e1bb80f71336 0x15f258acb4b05d5)))) (q (q (q (w 0x7e42cf8baf08a2 0x1e7c3998c4c9697 0x7e437b86e8989b 0x2f962578be48def) (w 0x19da640c3e109ad 0x1d441ed4c838bd6 0x321e2578a08990b 0x32265a78abf133d)) (q (w 0x1bcc5f0cbe10269 0x19aa645c99f0fa6 0x18cc1298ac70cb6 0x125405582b5055e) (w 0x1aac35f8655013e 0x12fc014864d126a 0x3194093876701da 0x12bc26c84d7009e))) (q (q (w 0x24c649888771256 0x1ccc1d28223169d 0xa2c5cd42238e86 0x31466288bab1576) (w 0x24c2646c99917a9 0x1a453b80550262 0x1db421984889263 0x27e43a28c030aa2)) (q (w 0x2d2c39883db0de2 0x7e462682eb0afa 0x186c2cc85af125a 0x88c3e943db81ee) (w 0x195434f8937133e 0x18c02b806907b6 0x236410e8a571742 0x31d21edc50300d2)))))) (q (q (q (q (q (w 0x1ccc61883a517aa 0xdac33d87d30e86 0x13d427d8c108913 0x271c5b88be68e8b) (w 0x1d142a887851492 0x7e433f8b3d0bee 0x2c3c2cc85af125a 0x8742578bd30caa)) (q (w 0x1aac1b580630c36 0x24bc4828489126a 0x1a402e805710ea 0x140c1ed853b126e) (w 0x24ac17e88d91262 0x23621edc06911e2 0x1784335448985fa 0x49a2fbc253158e))) (q (q (w 0x319426c84d7009e 0xbf4098867f895e 0x12fc1dd84008e8b 0xed437780ed0eb2) (w 0x3c409083cd027a 0x12bc63284d909ae 0x21ac2d587450edb 0xf6c24482fd11be)) (q (w 0x267e00483ca9263 0xb643268a0d11d1 0x12ec4cf8441097a 0x237c34f85310a6e) (w 0x23a252bc4af11ca 0x2efa59ec8df0c9a 0x15143e984630de6 0x2dc628184e90cf6)))) (q (q (q (w 0x2dc432582d50cd9 0x1aac32a85af0ada 0x295c4758b89167a 0x2394469854b1092) (w 0x290400742d5895e 0x12f407682d90f1e 0x14cc29c8b3d0d56 0x23942578c6505aa)) (q (w 0xb561ed893105fa 0x7e449688870ed9 0x181c349835f05d6 0x19542cc85af07ea) (w 0x19fc09084d70d3e 0x1ba44cb813105be 0x12bc26c80f1027a 0x225c2d5876c9263))) (q (q (w 0xdac1734a57926e 0xb7c33f8a5716e3 0x4f437489970262 0x295e25784d901e2) (w 0xdac17582250749 0x220c49589610eda 0x4c416f867f14ae 0x269439e86e9132e)) (q (w 0x12bc26c80f1027a 0x18fc2c842259262 0x16bc34f86010d1a 0x1a3431f858e9263) (w 0x16bc4988601006a 0x1ccc3cf49318d3e 0x143c283876094af 0x2d54113822e977f))))) (q (q (q (q (w 0x89e379871517e2 0xbaa5aac29118c1 0x141c3b14bf19332 0x2eb45608c118a1e) (w 0xdac58a83bf077a 0x1d7439982e49863 0xdac2d5847b080a 0x97454e4c4d9862)) (q (w 0x7a43ca85730bb6 0x10743d08bad044e 0x141c6268bbf1822 0xdac58a85ab0a1e) (w 0x89e1b58ac11862 0x2eb457e8c8d0279 0x4fc5b68c1c84bb 0x1bcc4fc83a117aa))) (q (q (w 0x1f4c3e887430e66 0x11442398ab88bb7 0x176c5da867d0ec6 0xefc1de825d1822) (w 0x19e212ec36b0b56 0xf7c5858753138e 0x30443d5874b0bf6 0x176e287836b177e)) (q (w 0x1b8c3c9821f0ae5 0x13ec21b875d0eaa 0x176c23d8675080a 0x9740fc85ab16aa) (w 0x90a10fc22703ee 0xc4c4fc8a3117ae 0x181433e82530fa2 0x18f431d85e10bd6)))) (q (q (q (w 0xe841d28259051e 0x16ac3b6867e84b3 0x89447b886f11e2 0xb5416f83db0262) (w 0xc4e26f851c844b 0x2ff228ecaa10739 0x1e122edc9770026 0x12bc25d463d98de)) (q (w 0x24da371c3bb0ceb 0x307a3aacba10a76 0x12f416c8c530c9a 0xf345824795895e) (w 0x48437784db0eb2 0x3b421087a1827e 0x14e425e899f018e 0x225c4bb885f0a66))) (q (q (w 0x19d463287550f2a 0xb7c1b58369095e 0x2c2c59a84bc8843 0x1e5426d8937079a) (w 0x31c51a47ab895e 0x2cec374813f1543 0x2c5407880f70f56 0x452371c6e30842)) (q (w 0x14ec4284b05879a 0x14ec42b4b35926e 0x2db61b5836912c2 0x31c09f8b3b0dd1) (w 0x215c29d8961097a 0x12bc5b68b1501ee 0xeec21046e38dc6 0x1952210cb6d0cea))))))) (q (q (q (q (q (q (w 0x2e8634f8b6d8b5e 0x20da5d6c937125a 0x62c1d0855102da 0x1bec39e878901d6) (w 0x4f437489a5097a 0x1e5432a80f70b5e 0x1e5625785030d3e 0x217c0908beb0ef1)) (q (w 0xeec2578c650f56 0x1b8462b47ab8cea 0x6341d28363012a 0x1ba44d286fb0e7a) (w 0x2cbc3d580f7027a 0x25d44b585af0caa 0x2acc24184730f2a 0xeec210861b0b56))) (q (q (w 0x2565d685030cea 0x25821b1c69f0ca9 0x25604a89571742 0x1d4a370c64d1269) (w 0x1f4c33e47959816 0x4f437985fb0f57 0x136c3a580f10f4e 0x2c2a1efc3cd07be)) (q (w 0x2acc23983df0f2a 0x27d409f43df8b56 0x25425784bd018e 0x7dc0f981d50a06) (w 0x25637181f90842 0x4f42d786f711f1 0x35434f80f70caa 0xf3458540d59206)))) (q (q (q (w 0x1e845f444218eb2 0x266c42584bd018e 0x23c447b86750776 0x25406a84af18ca) (w 0x25611282d507b6 0x154206ac3690b11 0x14ec426422593f6 0x14e45fb42d59246)) (q (w 0x31ec2be43db8a66 0x4d22c4c59f03f2 0x2832371c7310de2 0x1a424446f78d2e) (w 0x223c3b6885a8f2b 0x4f437787591626 0x135c26c83cd01e2 0x16b458e476d895e))) (q (q (w 0x27d65a8813c8f43 0x6243a24a0d8462 0x1e5424487a10eda 0xeec5594745812a) (w 0x2d462408b1d8cea 0x1e845a882fd11cd 0x1d1428187950912 0x1e7c2be4745812a)) (q (w 0x2c3c4968b4703f2 0x3b435f8bdf07da 0x13641e6804f0ece 0x2414497821d09ae) (w 0x1a449585a90546 0x2eca35fc4af18ca 0x269456487b313f2 0x1cfc3a080c7138e))))) (q (q (q (q (w 0x2c1c25e87390e7a 0x21d416f821d166a 0x23c41518905125e 0x1a449589330b52) (w 0x2d40014795895e 0x62c09c855102d6 0x1d0437d89a513f2 0x3dc1d287390e7a)) (q (w 0x1afc281879506d2 0x21d402b805d059e 0x23c449982a3120a 0x3b451a416b80d2) (w 0x135c26c804f0ece 0x199a35fc4af18ca 0x1d5459a83a501ee 0x2f8c619475585be))) (q (q (w 0x241449788751806 0x4f409f85a91876 0x269456487b313f2 0x1cf439f874103ee) (w 0x1d541b58b0718be 0x24cc15185a90d7e 0x874167892b11e2 0x1db235fc16b05be)) (q (w 0x1e84098867f0312 0x2ac43d98bf88cff 0x1d5639e873f1592 0x19fa3b6c2e10749) (w 0x1d1435f816b05be 0x5b42a8467f812a 0x1cf43c4818b0742 0x20ec37489a50df6)))) (q (q (q (w 0xda407b80eb027a 0x140c29d885b097a 0x7e459d4795895e 0x4fc01886e907be) (w 0x12f41e480c70f02 0x216c2998539133e 0x1e544bd836b1336 0x1e845aa86750776)) (q (w 0x31944b7895d0a06 0x1afc0b588ff095e 0xf7e33f80950e8a 0x1e443b6c7430ed9) (w 0x2c723cac2a30aaa 0x19fc1ef84810a06 0x1d140b586bf0f42 0x11fc2ab4095812a))) (q (q (w 0xf7e27e855082d7 0xab615982ad04a5 0x4fc159c4e70aa9 0x19fe1f884da88ff) (w 0x5204ac3050129 0x315200ac0eb01da 0x217235fc3e107d2 0x2f9a3a2c6ab0c9a)) (q (w 0x2ec442c83e7095e 0xe9439c8a49138e 0x217434b885f06d6 0x216c2d482a30c9a) (w 0x212c42b88490e8a 0x1a7c621474585fa 0x1f4c1118c8a9337 0x12bc2888829130e)))))) (q (q (q (q (q (w 0x31045ef837701ee 0x2543a282fd1336 0x4c0078780930f 0x2f7c41e499b92de) (w 0x2c1c3268c36960f 0x2c1e2578c130d2e 0x17b44e38c0117cd 0xa8c1d28c710e72)) (q (w 0x20a4413883b06d2 0x12bc583851117a6 0x1d1417e898707f2 0x31dc39c4987812a) (w 0x25843268b2e960f 0x4d2587c69f0c36 0x1bfc111818b02d2 0x284a111c37701ee))) (q (q (w 0x1ce44bf82230fa6 0xddc111cc770dd2 0x240258ec51101ee 0x2cee47b8b358c9a) (w 0x1aac5878b3d163a 0x25743268b2c961f 0x2f943428594963b 0x19344ab4b4787ce)) (q (w 0x7e45a3896916a3 0x1ce44cb82eb03e2 0xda458e82a3074a 0x154a58ec0f70d2e) (w 0x2cea5d6c627164a 0x194c34b8b3d163a 0x2b125d9c2fd161e 0x5440a7805703c6)))) (q (q (q (w 0x7c40c58c5f045a 0x30ec26d859501e2 0x238437d8ac907ce 0x17b42fa87390e7a) (w 0xa8c63883a50bd6 0x21a45c485110b52 0x237c47388d511c6 0x88a562c8d311d6)) (q (w 0xda407b897b0a22 0x2f8e5db86248447 0xe9439c836918ed 0x3dc1b482230546) (w 0x2af45de855297cf 0xddc56a82930536 0x179a55ec0f70a22 0x16543378617048a))) (q (q (w 0x28ac5fb88f909d2 0x10640268471091e 0xfa403784d709b6 0x28d406f82d90ed2) (w 0x240c2578a09139e 0x2af447f88f70b52 0x23ec3f0890311fe 0x2b145f3886d11da)) (q (w 0x12bc5878bb30d7a 0x152c3a2865305fa 0x273a3a2c095130e 0x19343b24987895e) (w 0x46c55ec76b1457 0x1a5c587ca7b130e 0x25429d8a111767 0x14e426b4bbd8e8a))))) (q (q (q (q (w 0xf1435f4be787c2 0x12fc53d84db09d6 0xb2406f811b018a 0x1e3a062c987095e) (w 0x12bc4c380c51486 0x10625f4c86b11ca 0x2fa404a4bf980de 0x525fec74505fa)) (q (w 0x300651a801581be 0xcf43c086ab0ed5 0x1ce41d283a10546 0x1da43bc836b18ee) (w 0x300e26d80f10236 0x28d2605c64d0ed5 0x2af64c38abd01be 0x10b2608c4af1486))) (q (q (w 0xee41da81db15be 0x282460ecc651827 0x290c6008c031822 0x3006257898717ce) (w 0x85a601c36b18ed 0x307e2c9858f0512 0x2b5a59fc9a5167d 0x106256bc4d70a06)) (q (w 0x2ff2618c06f094a 0x2543a28bbd1802 0x2ef634b8b3c8e8b 0x2b125fec0410105) (w 0x12bc6208b3d0d56 0xbf404a8849177a 0x28f42564ac58ca6 0x162442c4bbd8832)))) (q (q (q (w 0x18c1508b1d10ae 0x2c761f383cd0d3e 0x23fc47c82a50b11 0xf341f38b1d11ee) (w 0x2ef258ec69f00c6 0x263c58e84db17fa 0x8742a581310d3e 0x2c764c384af0146)) (q (w 0x10ac274856d0c95 0x28d42a2859505ae 0x13420c848d0c56 0xfa426b84db0082) (w 0x12bc2a586ab157a 0x1062215c653163a 0x135c315cbbd08ba 0x2ef62e3856c957b))) (q (q (w 0x20c55e83e11839 0x20e2578a09130e 0xfa426d80411579 0x2c7421586bd0106) (w 0x8742a58131095e 0x3222041c0a30ca6 0x240c47c80a383f2 0x20c562442b9096)) (q (w 0x2eca041c745012a 0x2fa46008a430a76 0x1ce41d24745895e 0xe9255ec36b1806) (w 0x1e62562c36b18ba 0x1d1404147998542 0x31c2041c09505fa 0xa1a3a2cb890a22)))))))) (q (q (q (q (q (q (q (w 0x2e261b48b1d83f2 0x216a5d9c85d12d2 0x2e244b542238446 0x88c1518abd10be) (w 0x300606f84be97fb 0x243a5d6c4871759 0x30de32b8c1d9412 0x1b2a620c4af167a)) (q (w 0x140c3d2818b062e 0xa4414c84d70bfa 0x15f41d283a1079a 0x1bf439c8b4b175e) (w 0x1cbc39889970f36 0x3dc1b481f905d6 0x25b4446885b12ce 0x3dc5d945fd92ba))) (q (q (w 0x16dc61b4b4b90ba 0x3dc5c44bb38caa 0x2d2c326885712ae 0x16dc2cc85fd0546) (w 0x17f625786730b66 0x284629d8a11161d 0x105406f806f0ed1 0x2fdc1e28499097e)) (q (w 0x263c4c384d70a62 0x30041da4b0f895e 0x261c25783e90812 0x1f843cc8bac9713) (w 0x2e2426b8b0f0a06 0x23fc60785cd09fa 0x17f447b886f1202 0x16dc50884af0b32)))) (q (q (q (w 0xbf42578c411766 0x18522fec6550b6e 0x20c2fe47998516 0x28c42d45fd812a) (w 0x49a051c97b12ce 0x135c0278b890022 0x2582508c4af14f6 0x2d2c5628b0f8c9a)) (q (w 0x140c21580a30546 0x2cf40988c111422 0x195417e85b70b66 0x28e2fe80950106) (w 0x17b43a28be91091 0x239c47088eb0546 0x16cc2db82fd11a6 0x17f404a80830caa))) (q (q (w 0x31452187808857 0x25bc447883b0446 0x2ff2062c987095e 0x88e42f883f01ee) (w 0x31c407b85ed10b1 0x140c111836b157a 0x31415181311422 0x135c08d8c128447)) (q (w 0x290c5f38a0914f6 0x2e2408a4745895e 0x14cc2ed842d157a 0xa8c1118be70e8a) (w 0x28245e98987018a 0x2d3c42540c5895e 0x135c3cf83db0e66 0x23e45c481f91762))))) (q (q (q (q (w 0x314437890311fe 0x3162cc84af1412 0x10aa08aca5705d5 0x16cc2fe80a3018a) (w 0x20c32a82fd0b6e 0x27a433b4083812a 0xc1404140958aa2 0x28e326897c8107)) (q (w 0x19344a240c592c2 0x270a111c0831276 0xb843dc43db8bbe 0x1d542e683a50c4e) (w 0x251446d84810546 0x1a7c34b82fd1286 0x16ac03488f30caa 0x10ae041893b124e))) (q (q (w 0x17f6157809d0159 0x1d1630483930d1d 0xe2c37b86290d1d 0x214c3a285f7158e) (w 0xbf446d81f901aa 0x16bc49e82230cae 0x194c034887b1282 0x20c47989270856)) (q (w 0x19344f289448bef 0xa8c3aa83a70656 0x10ac32985f71286 0x24ec49385ab11e6) (w 0x193449d442b8106 0x1dea4f4c0830bef 0x2ed461385510532 0x1ce43a089c713f2)))) (q (q (q (w 0x11c4239847b04b2 0x7dc49e825d1566 0x250410f822703f2 0x24fc484887910f6) (w 0x1a45aa89450c36 0x236c1b5893b0b56 0x27a44a286ab05fa 0x10ac4a38927059e)) (q (w 0x236a10fc08311e6 0x89a12cc08305fa 0x24f412c81f90c9a 0x21e430d821f0b5e) (w 0x249c034893f1212 0x23cc21589471276 0x41c61f421f8106 0xdbc5e386f30e2a))) (q (q (w 0xa8c3aa83a506d6 0x251c10f89430902 0x249c03485ab0856 0x24ec4848879059e) (w 0x29a083c08311e6 0xdbc638421f812e 0x1e5c39e42278a22 0x9c32482dc84bb)) (q (w 0x10ae3558654804f 0x27bc11147558446 0x2b243d983428ef7 0x1cf439f8997138e) (w 0x251c1b583a50e72 0x250c2d482a30ef6 0x24fc48488790eaa 0x96404188f31276)))))) (q (q (q (q (q (w 0x1d0c5d286f68687 0x2ebc554879f0b96 0x32123aac1f90546 0x2924564857d17a2) (w 0x1ce439e8057132e 0x2d841af83a518be 0x1a5c3aa85eb0bde 0xe923aac1f90546)) (q (w 0x251c1b58bb104ba 0x250c49e82a30eaa 0xd0c2cc85b70b66 0x41c1fc82590446) (w 0x24ec484887911e6 0x3dc42940838106 0x88e1828082820f 0xb9a12cc45f0c2d))) (q (q (w 0xf2a12ec0f706d2 0x306c2aa43438882 0x3dc1b4818c8eab 0xd9c0ff82e4831b) (w 0x113422485788ef7 0xfec48247558eaa 0x2b24a0c3b1075e 0xe9a010c0af0042)) (q (w 0x14c426b429d853a 0x284607b8b5e93d3 0x6a62c781a90b21 0x2d2e2c2846507e9) (w 0x15a25aac4830aa9 0x1a3a5afc52d0916 0x118c1fb4b898c2a 0x1cb62e6872c975b)))) (q (q (q (w 0x18925d9c6b10cd1 0x1d5c4904bd18f66 0x18045c74757890a 0x2fa65a5868c971f) (w 0x2dca5bdc3d316f5 0x13f44594b738086 0x294e529855097fb 0x189a34ec69d16c1)) (q (w 0x1c41db4c01890e 0x136423183f4981f 0x12de25b8c1189b6 0xf462f783d10af1) (w 0x144460dc5ed0cf9 0x2c942ab4c3786de 0xbc0f74c3f8c4a 0x26045e285789883))) (q (q (w 0xd42c84bc587a6 0x14342aa40358b1e 0x46408f87369887 0x3b406f8736989b) (w 0x31764f3857a98ab 0x1b3a630c35113b5 0x107426580f501fa 0xf3c229845898df)) (q (w 0x15e2229c9910be6 0x104a22cc4cf13e6 0x1945bd4c7587ce 0x31ee4c884cc96f7) (w 0x260a0b6c16d0315 0x279c33c4c858ee2 0x322e0928a729913 0x3236279850514a5))))) (q (q (q (q (w 0x1332647c1d505c9 0x1943f14c9181fe 0x11c425383fd1927 0x4f264ac3af0762) (w 0x1aec2b24c939926 0x12ec01684bc992f 0x326e06781389933 0xc1c09e8069113d)) (q (w 0x327e3268910993b 0x326425e80bb0759 0xdac4dc44ed89da 0x2fb444f4ca18a16) (w 0x246c2d785b9122a 0xec42cc83fb0902 0x328e3cd8759075e 0x40c11b85191701))) (q (q (w 0x22843bb4b818762 0x329625085609143 0x3a4653c3c70985 0x32ae25089049953) (w 0xe9a4e4c3b11391 0x1a32656c29f0666 0x142c4dc4caf8c02 0x1dda658c3b11596)) (q (w 0x14340818c099812 0x12bc4e24cb39392 0x38403a814a938b 0x6fc0db816080eb) (w 0xec460484d0996b 0x4c00483ac9813 0x19c265cc491196f 0xec45f64cbb86a2)))) (q (q (q (w 0x32e624d8cb8997b 0x1a4a65fc52f0d25 0xeb2660c6070a7a 0x32aa661c0bb01d2) (w 0x32242bc4c95992a 0x3fc4504cab8bda 0x155430f8578998b 0x183c28183a7122a)) (q (w 0x1e6c3c2891b0bd6 0x1d145b086910e86 0xe4c3bb87731322 0xc7c5698c9102ca) (w 0x28d433689090656 0x246443883b11986 0x19b2663c6570d2e 0x195c34b8163063e))) (q (q (w 0x29fc663890c9993 0xc7c56981650726 0x1a5c32b8cc90cda 0x3262663c91910e2) (w 0x32c44848cc9895e 0x331c491836b075a 0x14b421e899e998f 0x15942b5882d0986)) (q (w 0x5940b181b11986 0x19043368669063e 0x246443886ad1932 0x194445d43ad875a) (w 0x330e4888309105b 0x24346638ccb9012 0x195c3a243ad875a 0x13b41d688d4998f))))))) (q (q (q (q (q (q (w 0x194448843ad91da 0x33364d8813889db 0xc14667c4ed1175 0x118c26d43ad875a) (w 0x16dc1b14cd189b2 0x2ec06184bc86c7 0x333666684d08187 0x13443bb87331381)) (q (w 0x335634b8baa99a7 0xeb266bc5b30ca9 0x327c48f40c38186 0x336632788ba875b) (w 0x227a061c0c30759 0x32f266dc915197a 0x2c1c1d04cdd8b4a 0x246443889ec99bf))) (q (q (w 0x338615083a493db 0x338e1f385b31479 0x32e2672c5eb0af1 0xc8c3484cb99232) (w 0xc2445d4ce7864e 0x1a8432a4ce98c9e 0xda40818cd299d7 0x149c426890919a7)) (q (w 0x33b628183b10a5e 0x32aa677c9e70af1 0x33bc4c14cab8762 0x3362677c3b10bda) (w 0x33c64768cd9860a 0x33ce3cd87cf1426 0x302267ac6b70ac1 0x247a67bc3770a32)))) (q (q (q (w 0x3fc2684cd999b2 0x1d0c573889e99f3 0x284c45d87d3060e 0x3364476836b0c9e) (w 0x1952573c503123e 0xec467c4cfb8d76 0x33fe1bb8c0499fb 0x247a680c6b70ca9)) (q (w 0x6e42b44d038c9e 0x341625784d68ad3 0x341e26b804f09b1 0x35c0b18bd31059) (w 0x13ac00589110ada 0x246406184af1a0e 0x15b622085e681af 0xc7c193866f0976))) (q (q (w 0x136c0cd81650492 0x13ac06b83f10b5e 0x30c00584af1a0e 0xda41d240d7875a) (w 0x20b62d0891a8337 0x32aa684c4af1a0d 0x1bf43984d0b8b46 0x343e1b4818b1a1b)) (q (w 0x2412688c0f71422 0xb545218cf319ba 0x33a44048d11109a 0x33a628181f9095e) (w 0x33ce07b8d0f04b9 0x343e32783071175 0x34240a68ce9113e 0x248c2d18cee99d3))))) (q (q (q (q (w 0x195435c86a31236 0x33a4476830b113e 0x2c0a674cd090a06 0x23b449185ed06d6) (w 0x1aac35786971236 0x34461d886551607 0x1aac48d859b1221 0x23542818d110caa)) (q (w 0x32ae1b58caa9a23 0x247a581c3b11605 0x23546848ce91a22 0x185a674c0d70186) (w 0x164c2c7821308d2 0x117425a800e9a23 0x106451e84db09ba 0x1512689c043009a))) (q (q (w 0x13ac2ca868508d2 0x136c6838121009a 0x345632283f10caa 0x1ab43508ae71245) (w 0x340432a8d071236 0x29ca573c6451a2a 0xfc45738593009a 0x235406b8ce9122a)) (q (w 0x13426d40d78186 0x33a60d8856495cf 0x1a84673800b02c6 0x1a440c7856482c7) (w 0x58e350816309de 0x159430781c50729 0x57c277868d0d22 0x2c673816302ca)))) (q (q (q (w 0x23b20b1c6a10186 0x40c0e28c0906d2 0x34561b4818a9813 0x23b41d5830b057d) (w 0x30242b5849d1a2a 0x1a3c3bb86010dfe 0xc7c193832309a2 0x5840818249049a)) (q (w 0x14bc483884d02ca 0x24641d8850309d6 0xafe350800b029a 0x66418fccd50759) (w 0x235415f81628333 0x58e06b89090186 0xa8c2408b830801 0x14c44f890500aa))) (q (q (w 0x16142cc85b50b66 0x2aec32a85eb0b0e 0x24c448d83af0762 0x6741c288ed075a) (w 0xeb20ccc199063e 0x32cc426419d8d2e 0x67418f819906be 0x2424061814d11aa)) (q (w 0x6660b1890d01ae 0x16cc4828ca3163d 0x67432a42bf8762 0x24340cc8503057e) (w 0x35c48488d502c6 0x6663578cd882c7 0x1f440cc8a1311d9 0xec4565850b0da2)))))) (q (q (w 0x10044c98c908333 0x20242d68069057f 0xec41838309113e 0x1ab41d6431f875e) (w 0x248c0cc890d09a3 0xc7e18f8cce8b0f 0x241418f8b6d1235 0x23540b1858719ae)) (w 0x32aa0b1c0d71212 0x248c48d88ed0b42 0xc7e35086b70d76 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163423802475829895813851561988),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,99515802632220),(16,7674638256168252850309),(19,7785372775352454250637),(26,1071984270166999137),(58,5903665252851260727429),(65,7084364929169107525657),(67,12885426229),(72,108313439240333),(73,887303695062114436),(74,572017632325910620),(81,139654889193573),(96,38387564232380474274332720),(97,100065961099331),(98,17047715966),(106,2398324448454548594696),(107,118209715068995),(131,7895918079571503816727),(133,6752319063033396625460),(138,1616826354777767958),(149,963870386419859607),(151,13245230659421577183240),(155,1261089810957910024),(169,17613853160286055090968586459025743899),(177,127005808091203),(181,1585320401323008017),(182,708130115659372115451963482134),(198,86441664383096057816621070),(204,9482198464371538550839),(205,1441187618577842207),(206,17249067075),(209,67102393593621030745907350),(212,1071984270166999166),(218,869283249036984350),(246,10773348923201055662084),(247,94569275629700),(257,10846928735012546469894),(258,10847144907794660253702),(259,10847144912193109417990),(267,819750800968704134),(268,1035927981531660455),(269,1035923583082487942),(271,53198639737299335484866695),(273,815204864639705113),(274,176478126587996),(275,4685968444011913281567),(282,12987016795678822875185),(283,1720444882482896927),(289,2515281252579394438835855339831324),(295,12950091770787864870978),(300,1144046262788169902),(302,1396151622303997977),(307,837769598330101906),(315,10551960975468025602070),(316,210015244132399),(318,63473212942080005791004769966870593570),(319,9297807599670038765609),(323,2398355982998929981462),(334,1441187618913361937),(342,8892384591956164354210),(345,154487894032464),(351,257517825001475639486164705288),(357,137454121574547),(358,1144052860663316666),(362,1004420922859872286),(368,1072087508416986776079123554312),(369,1441220604597764125),(374,15643410979490822930463),(393,105785658223679725256687646),(399,9482639820432616218679),(400,1126024165750988987),(402,2555846082063747991168796903096350),(404,75564874335441879479607453),(416,11275313192),(417,130305551278212),(418,9335106449725394895010),(422,140204712665269),(430,9298023808193663434908),(433,17114734793),(444,8633945526239057166495),(445,9408893426020367302818),(446,869299739899117598),(448,3416349),(452,9408893424920318804130),(455,1445725306757038142),(459,5152281742740121736583994464714894),(465,7674552683927042113669),(470,2064451),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(480,1459210814321369092),(481,1459221259950268420),(485,112163609419908),(488,13208377720715449327689),(493,1153061709319905485),(494,12027736546106405347334),(495,1585335794821480477),(505,963883583378350214),(506,1035941177416278150),(507,1035945575865442438),(526,15053020595190753755202),(528,128455710593099385316646937),(531,12214255669),(532,986377388634980484),(533,16980517096),(534,119860593524899),(553,1022576860013884418400430186569),(556,33249297426092078395867158),(567,71939277558301698171330705),(575,3579091732646768836616),(580,109963310071862),(603,8486470657787508711558),(616,17248821315),(617,12215287862),(618,554664542999747723825853546654),(626,1860038329325281306),(627,2892057),(630,548917),(654,1337604827618181168),(692,9445746397715199418513),(694,131957301747884),(708,31133566412661804285370376),(709,1441187618913329169),(710,1013428127618302111),(749,1144034165945630846),(750,13429788191944442740780),(755,131957301805228),(756,31133049917342388060471318),(763,14362320982),(765,13503521126143398363182),(766,72845455265533977341075596),(767,13503584176538181550126),(777,1144046262788341934),(778,1080995317645164718),(779,1144046262788145326),(780,1144045712428351662),(789,594281344819665938696702656648),(798,1589840494832894014),(815,1148555905367113890),(816,1144046262788087982),(819,176473294159880),(826,1761476),(831,1040449725516660871),(833,139654889193525),(846,1148557009173881022),(852,1148541613997826208),(863,579421832775745762476176982148),(864,12886376512),(865,14499438098204019703812),(866,34154847844943360432480276),(867,1153060609002537133),(868,864726316384329765),(869,14499618255385133416482),(870,14942159955973048942596),(871,15089733908562725355524),(872,3514711),(873,14430011540),(874,2398346971949840908296),(875,1544791853705510950),(876,2398346971949840908308),(877,11843318661460032880688),(878,22065294554938933353062422),(879,1261048030589820950),(880,138551887700040),(881,1400633229484130312),(882,1261037034399662085),(883,2515288693821595319438654726225964),(886,89464237222577360865640456),(888,3514649),(889,3547417),(890,3350811),(891,140204713017532),(892,3547421),(893,3383583),(894,3514655),(895,3547423),(896,6936696435076882399379),(897,3252517),(899,3252519),(903,89464347903039054343880729),(904,3481897),(906,3547433),(907,138551350526005),(908,14352044320389790793794),(909,14610298719827390726178),(910,14499618272979467206722),(911,14905446625006743552034),(912,15089914065743839068194),(914,3579091736498750930966),(916,3547445),(917,89464679944432381115809817),(918,314474553079809160784839688240),(921,3547447),(922,1148557008100139167),(923,756685010740740136),(929,3547457),(930,9445881521099398045855),(933,3252551),(934,14794766178158820032578),(935,3318087),(938,13209454081026391023695),(939,2535581006341135180018942040219656),(940,3481929),(941,963859941059395735),(943,3318111),(944,14942340130748496445506),(945,14610298737421724516418),(946,80273342496868),(947,900800198816596040),(948,864771401797632064),(949,1134987379439861884),(950,1072087508490773752373961760776),(951,103367843513964111937658905),(952,3137879),(954,2810167),(956,1143994578694602878),(957,1396172513696210991),(959,62870636662092569238446216),(960,1080944183911415920),(961,963850593599782998),(963,180871340670984),(966,7379409246058533036055),(967,819735405523927094),(969,3416421),(970,18777455051249496808386898365258080264),(971,3449191),(972,1080995317645164735),(973,3481959),(976,131948442361897),(980,1035908187637710950),(981,1945624865395163198),(984,4169450589554852831249),(985,3481969),(986,9445818456959444705440),(989,1008886589873487968),(990,8855301925678172479529),(991,810728206269186100),(992,657604719426961424),(993,3121473),(994,2531609),(995,3137905),(996,1794248),(1004,26296534901074886576562205),(1010,7785431330943300419718),(1046,1080921641842188355),(1063,711649014467035166),(1081,1134992872366907445),(1093,1396163717603188767),(1104,188570405363734),(1118,210560637919254),(1131,572004985123102742),(1143,69824827285535),(1155,9408893443614701092999),(1157,1153060609606918317),(1159,1153060609606942924),(1161,140754468864148),(1163,1396185709312139295),(1166,756688860038086696),(1168,911161652015335430037306875921),(1170,8486403092793753395252),(1184,1477290635920277571),(1215,1441187618913443871),(1216,1540287703718486089),(1217,1720444884228038750),(1218,3579091739243838603272),(1219,118210990350469),(1220,3468379737509561810952),(1221,3579060201952221798408),(1222,12618009843414641926169),(1223,1148536116574019785),(1224,3383639),(1225,2810185),(1226,31133308234815862091358230),(1227,3383607),(1228,2547993),(1229,8855419053362740494448),(1230,279253415144636436),(1231,8634058124478226432197),(1232,3416445),(1233,3121505),(1234,3449113),(1235,16912449589),(1236,1720444884228038718),(1237,1153061708313116883),(1238,1441221704109391903),(1239,633902378470167539338148495518),(1240,2810137),(1241,154487692648470),(1242,423386195406536712),(1243,3468379739158829252625),(1244,188574767759422),(1245,623959260669496639676618186772),(1246,2056340),(1247,140754468831380),(1248,1396163717401862175),(1249,140754603188460),(1250,140202162249881),(1251,3383679),(1252,1540278905813262367),(1253,572008835561537558),(1254,1013428127551529110),(1255,115462211281029),(1256,8301940165559205372040),(1257,17114833132),(1258,1062948476562669620),(1259,141304223498304),(1260,141295566454848),(1261,140204712665276),(1262,2531625),(1263,141304357945408),(1264,141295700901952),(1265,14130714927699528908848),(1266,140754603188412),(1267,3137895),(1268,1148538315932844230),(1269,210562987049040),(1270,633902378027445678269644660803),(1271,17114833128),(1272,8264708866751494619208),(1273,2941271),(1274,163279154626568),(1275,436900847076171846),(1276,3514721),(1277,2892097),(1278,176478126587984),(1279,34155880939183128199897108),(1280,1040449725517078678),(1281,4295295000),(1282,1013428127752511638),(1283,1144019871287582878),(1284,14094541001),(1285,10268082216),(1286,31433842382079911780335624),(1287,999917328266420359),(1288,11437274089914821238809),(1289,1720444882952658999),(1290,188570606731312),(1291,140204712927420),(1292,2629943),(1293,77077839598069161934553250),(1294,84122639171612),(1295,13758963860),(1296,1153054010859135136),(1297,139104999669869),(1298,756688860037414952),(1299,1013428127752904902),(1300,3023207),(1301,80273342496893),(1302,1143998427991883828),(1303,226505905651792),(1304,2150158270771006118241827568320546),(1305,896315842521899142),(1306,1761428),(1307,1153060609606459549),(1308,77380587561783242991714466),(1309,175934678769712),(1310,1044947826982305928),(1311,3416373),(1312,1153060609002676412),(1313,968389382095757447),(1314,3137857),(1315,210560839303216),(1316,3383655),(1317,139648245415976),(1318,1139532766213980314),(1319,1445725306958438462),(1320,227055460081686),(1321,436900847076171798),(1322,436900846740570134),(1323,2941239),(1324,752170961121763376),(1325,170978420703292),(1326,13422796872),(1327,227052842434582),(1328,13422362677),(1329,13423247432),(1330,14362001461),(1331,1720444883153960991),(1332,123709756727494),(1333,118210789040275),(1334,9371909852130196578344),(1335,63475173286816934754680979),(1336,12080619572),(1337,14430027926),(1338,4169256928722689531942),(1339,900799093062967305),(1340,3579082725450198794288),(1341,14899929238),(1342,9297978754048064987190),(1343,9445881521098324426911),(1344,10201571352),(1345,16912678936),(1346,13208332683068834390054),(1347,99516003303448),(1348,3624304664),(1349,2576140873485644109582156943425570),(1350,138548666081304),(1351,38386973832966430800666662),(1352,1720497661725384759),(1353,12654934849062871531528),(1354,210562785665094),(1355,1396185707835744294),(1356,226503757905980),(1357,1860056471602651206),(1358,571992890830938150),(1359,227055460081734),(1360,1761301),(1361,9371954918370892693659),(1362,5152286701149998147341654684778638),(1363,1400671166997774358),(1364,34156213174255431560069158),(1365,4685765758938132037661),(1366,10200981528),(1367,12080840728),(1368,3449161),(1369,31435650401713008532815880),(1370,15200626083974682902576),(1371,31435650392705809278091272),(1372,31435650401713008532832264),(1373,1153061709319880926),(1374,571992890495336470),(1375,3137847),(1376,572008833883758630),(1377,5608458756888971116553),(1378,572008834085085232),(1379,9335106447525834768546),(1380,3449129),(1381,1540300898059345990),(1382,9224371956382669463709),(1383,1441221704109449264),(1384,4868332964281059952614886513688712),(1385,9335106447525364908189),(1386,194072325898302),(1387,64987511328579827870072894),(1388,89464348029142593159110694),(1389,89464680070542517336350758),(1390,572008834085085222),(1391,1139534965237235890),(1392,3579091739246523301948),(1393,1585329197751697481),(1394,8855473082259450224692),(1395,968389381894496391),(1396,391851654179504150),(1397,2941225),(1398,3514697),(1399,2695465),(1400,38387453524891684802379814),(1401,279803768023161519357078847496),(1402,2548009),(1403,1212563),(1404,314470925970277389024216006687),(1405,1585329197751713809),(1406,14647012050793696116740),(1407,963839047318216790),(1408,1153045213423935648),(1409,77682818431172213912133687),(1410,118211593429015),(1411,176475777458198),(1412,1261030437330010129),(1413,99135643779503741924089881),(1414,1261048029516038149),(1415,17046683773),(1416,99136086609449551411879944),(1417,99136086609449551411879961),(1418,2287643984011888607240),(1419,99136086640987943144570948),(1420,1148555359906676799),(1421,99135754459968184181399577),(1422,31132238211059700178690070),(1424,8633927506343123763357),(1425,72541747719780215866728457),(1426,3023201),(1427,34156139369260889183748144),(1428,13023869734385554604100),(1429,141295700901988),(1430,141304357945456),(1431,141295700902000),(1432,15827774833589406449732),(1433,2695449),(1434,138551350829120),(1435,9445746393866908729503),(1436,9445818456958974943392),(1437,16913006656),(1438,16912924726),(1439,154485746286640),(1440,756683907134595081),(1441,34155733401264832295149588),(1442,3579082725447514095624),(1443,77682892794679637919211686),(1444,11437260579115939127321),(1445,1076488417469587590),(1446,14351864145614343290884),(1447,11437553313091718209561),(1448,15436062822),(1449,391851654179504153),(1450,1585320401457192977),(1451,2629913),(1452,1153045214363574432),(1453,153941762547737),(1454,9933234309),(1455,9445746389468392456351),(1456,1153061709319880894),(1457,117660696887350),(1458,117653516058678),(1459,6715326459403781218327),(1460,1261048031395127301),(1461,10603634718),(1462,17181843687),(1463,71937838568131166416920721),(1464,1396185707835744278),(1465,1044962122310688903),(1466,1153051811835912352),(1467,1148541614467629206),(1468,67102393539577835217404049),(1469,314470925933311835585707712529),(1470,8560329696077853819015),(1471,1148541614467727510),(1472,4685864844727809400863),(1474,111225861386506744800010288),(1475,1080943079768596521),(1476,633902378359568160581247025326),(1477,11437373174605322436639),(1478,8855121781692070961176),(1479,77077913385045457242562722),(1480,9298239956233342033961),(1481,77380661380303427791585442),(1482,238048629997616),(1483,572004985794330655),(1484,9297978755151536250903),(1485,633902377769191254640641196191),(1486,1153054010859307215),(1487,1153061708514468047),(1488,17114734823),(1489,9445872513900076703954),(1490,175934544551984),(1491,99136086640987943144554504),(1492,131957301805221),(1493,1153061709319749822),(1494,1035950524204638342),(1495,13208364209916567019561),(1496,108203546837467972772487209),(1497,1139548160853377249),(1498,1720444883154198590),(1499,123314603042287727034376258),(1500,111225344864159682825683021),(1501,138003139313814),(1502,1884387),(1503,122408425186410819356295234),(1504,1261023840260128773),(1505,911200342696349283335164002352),(1506,7261949466474830632652094374076489),(1507,1069618581506773910340428619824),(1508,1441214007528095785),(1509,1657386792460812336),(1510,1333122667527872547),(1511,3023129),(1512,15680241429891131244592),(1513,14094344349),(1514,1396149973036507155),(1515,1585336894333083677),(1516,9445881522746920779935),(1517,77380661434342775028744222),(1518,140754468438203),(1519,14429888669),(1520,1261123346062557192),(1521,67798091991572551582523688412303081520),(1522,127008492937417),(1523,968389382498754719),(1524,633902378359536630985406341254),(1525,14094344325),(1526,13208337187766832390185),(1527,14093884489946423025695),(1528,1265545583842869270),(1529,1002751380351690879196421210116),(1530,13208440776058102145094),(1531,981897982156210240),(1532,8560226109437932347527),(1533,1396146123806261255),(1534,9297915671219567656989),(1535,62871559003799854209179781),(1536,111225344855152483302244369),(1537,1860056469454905366),(1538,1396149973036556313),(1539,3137817),(1540,4563940824968082537446706472280090),(1541,1134987379439861861),(1542,7748533334249726804125),(1543,63778253305456582278062212),(1544,8486470663288422318214),(1545,626461136084909589234153734276),(1546,1148557009375576286),(1547,9445881522747390484639),(1548,1148557009375445182),(1549,14093884491596093440062),(1550,9445872513900076482761),(1551,70126220951332925597876358),(1552,980480551227314684194674253890),(1553,1382790497486574173689316830798016512346079236),(1554,210015244607582),(1555,4259615213975922570278424086425014243451830306),(1556,175934544551998),(1557,175934679785537),(1558,99135754491495030974652441),(1559,1720568580225638479),(1560,8892375589155761168519),(1561,163423802475829896913564516356),(1562,108312969494662),(1563,115457101755155197662339103),(1564,1053962173398220900),(1565,89464348029139843910148101),(1566,127008023060630),(1567,34156213156237184021954608),(1568,108313439436965),(1569,1585320400987488287),(1570,9297974246605583335548),(1571,10367538570177045381128),(1572,31433842382078812268691464),(1573,7932955736241568268447),(1574,6752265023136403062824),(1575,9445881522748665872591),(1576,5192928284428313647703888930029727),(1577,140204713058492),(1578,815243901531111464),(1579,122105418783587037975224354),(1580,1148557009375109293),(1581,981902380337037398),(1582,1724939137402593318),(1583,31434469665959508711882760),(1584,140204712665245),(1585,968389382095954055),(1586,14094344339),(1587,238048629997628),(1588,1860056471401144375),(1589,1589840493758914615),(1590,176473294143496),(1591,465523892125557326400555437714272176775172),(1592,4685968442362645954608),(1593,139104060145851),(1594,8560329699926614810820),(1595,227053312335894),(1596,235851754471504),(1597,227054990180374),(1598,10367538587771379154952),(1599,2056388),(1600,999917328870793417),(1601,210022760964190),(1602,1544804498760589406),(1603,14430085321),(1604,197370860912702),(1605,118210789040263),(1606,563003285842878486),(1607,170428463505443),(1608,1540278906014588953),(1609,10330825239760361168918),(1610,12102149603572746575897),(1611,123709957873824),(1612,1720453),(1613,1261037034668236822),(1614,10330991872946573877270),(1615,1024067),(1616,12655038445049581412407),(1617,15680781854697509642295),(1618,1153054010859307209),(1619,13490094213),(1620,13490167941),(1622,1441214007528038445),(1623,9445881521099398504670),(1624,572010484829020222),(1626,8302016706409154158738),(1627,8634058124478225891395),(1628,8892344073304956518467),(1629,1153060608667033757),(1630,13208337187766631063593),(1631,9445881514501254660255),(1632,9445881516149314142367),(1633,1253443),(1634,1544782505105088537),(1635,9445881522748665487519),(1636,1761413),(1637,548888),(1638,3468379737509561810964),(1639,1474627),(1640,118211594543254),(1641,3468379737512246435871),(1642,140204712902846),(1643,17181761737),(1645,13208904677056290775095),(1646,13208332667674329276457),(1647,292768064666525718),(1648,1441187619047546897),(1649,1040449725181534344),(1650,1612420065218322502),(1651,1153061707239088283),(1652,1153045214564442269),(1653,17114661089),(1654,9408852910108073009207),(1655,4685981958661636603971),(1656,8389156928),(1657,3468280650071825137689),(1658,132506252460240),(1659,38386604808004715443077142),(1660,12617996332615760011289),(1661,15571099841),(1662,12617996332615558684697),(1663,1396185707164459033),(1664,16175136993),(1665,16911982645),(1666,14899929286),(1667,122060220809351),(1668,14899929223),(1669,4685981958109464608809),(1670,2547999),(1671,11342422083),(1672,628946084066479763374172848263),(1673,70730720705090442044432519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742999,get4 s2742999 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742999 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2a2c3c5030ac1 0x126c00749318bbe 0x15942b584eb08ba 0x2e0e0dc8c92963f) (w 0x11c4416c82d07f5 0x1d645c1856b163e 0x32443bb87730de6 0xebc48c83b101fe)) (q (w 0x248c2d08cee9707 0x2c7c281852f1236 0x2e0c40481b70aca 0xc8c5c44b839232) (w 0x5942a4824d064e 0x15ac58f84eb08ba 0x248a193c00b0aca 0xc8c5c084ab1726))) (q (q (w 0x57c47685610492 0x71c212842309d6 0x21c465a81bf0392 0x30240b04323909a) (w 0x21340a6850309d6 0x11c464a882c82c3 0x1dcc3ac81610ac2 0xc9c19188091922)) (q (w 0xec41fc831f1706 0x243400583af1232 0x1a4218fc909122a 0x248a191c68d0f32) (w 0x3c277832319ee 0x158424b848b0942 0x53448c832702c2 0xc7c482890d0016)))) (q (q (q (w 0x536484884d0206 0x1aec4918b8111d9 0x2424426814d0d42 0xc1c44f414d921a) (w 0x193c1b588bb1a16 0x248c48f891b11da 0x1a8435686b70d76 0xc9e1b58d0a82c3)) (q (w 0x245448681610ca9 0x325a277c8d502c6 0x2d7c580800f09d6 0xc9c44f44eb8376) (w 0x13bc2db85bb1236 0x53448c84eb11da 0x243418f890502c2 0x30c06b8163122a))) (q (q (w 0x2d7c191432791aa 0x335432a818f0b6e 0x248c1d6852f0cae 0x24140a68161064e) (w 0x35c061890d063e 0x5360b1891511aa 0x586658836b19e1 0x202444f81f916a5)) (q (w 0xc7e1d8830d0616 0x22ea193c3b11921 0xc7c18488ed15b6 0x1b44193880903f2) (w 0x32f43cf879d0e2a 0x16ec488891b113e 0x242432a85990b6e 0x58c48a88d501ae))))) (q (q (q (q (w 0x339c13189ec863f 0x25c0d980a9015e 0x202449187e31236 0x120402a8503109a) (w 0xc9c56584710906 0xfec20089811392 0x33743ce8aed0da2 0x6ce1d783b10b4a)) (q (w 0x98e193830f1011 0x1f8c48d82b70c75 0x11c424184810bd6 0xebc1d883fb0af2) (w 0x13ac2ce891089d7 0x1dcc3ac879b1946 0x24140d9889f04c6 0x35c48480c3063e))) (q (q (w 0x5340b1891511aa 0x6ce2858a128187 0x1a7c35c892311da 0x1a7c4918acb0ee2) (w 0x142c4c142638762 0x13ae687891e863f 0x1dc418f44ef8d2e 0x246c27789231596)) (q (w 0x250218fc3b104c6 0x67449144ef8902 0x1e743688acb033b 0x98c48d85a3197a) (w 0x534061831f113e 0x35c4848163122a 0x12f2061c8d50762 0x53625780d781c6)))) (q (q (q (w 0x9720b1c6410cd9 0x1904683431f8e66 0x1e665ba86708ee3 0x283a416c33d0741) (w 0x3c65c49c98a52 0x283e293856093db 0x27b258fc00f196d 0x2c7a4f6c4911232)) (q (w 0x147c29289199232 0x40c5538916963f 0x12ec3208668922f 0x2932553c43b087a) (w 0x293655389190962 0x15225a9c4d10ac1 0x1ab46814b81836e 0x15240a38a349707))) (q (q (w 0x7240db88ed19da 0xc2445d8b830ad6 0x2e26211841f16a6 0x246c397879b17e9) (w 0x16d42dc8c05122a 0x14a432a884d0b32 0x248c1b58b830762 0x331467e4c0999da)) (q (w 0x242460483109927 0x33b4491836b1926 0x235440482cf0736 0x18c3714c098a06) (w 0x3dc185889f180a 0x248c1d48a168dc7 0x20ac06786e306ee 0x6ec0e287e3109a)))))) (q (q (q (q (q (w 0x15ac60488ed0396 0x2e0c5c488090ac2 0x24120e5cd0311aa 0x31c26183c5193a) (w 0x3fc3bb86f30272 0x1b8e5c4880919fa 0x1a409a8c071425 0x31c25d83c5120a)) (q (w 0xc1c44f8a35095e 0x149c426892301ee 0x23b437189090a52 0x140c5c48809060a) (w 0x241466e89148dc7 0x2d4a415c5b70b5e 0x23540e588bb0dc6 0x1b8e1838cce8397))) (q (q (w 0x15a25a9c0ff16e1 0x121431245698a5e 0x245c4264b83854e 0x148429189179246) (w 0x245a5c4c5030762 0x2e2448c852d0a56 0x2c7c48485030762 0x134446a81cb0ac2)) (q (w 0x245e25a8d068397 0x24542cb863f121d 0x29241188cdd03e2 0xffc3ae87530e2a) (w 0x24143f182a500ce 0x124c22f845b1236 0xec448c89ed0916 0xffe3568471075e)))) (q (q (q (w 0x16641ff84251499 0x72c06188d50caa 0xffe64f891f0d5a 0x11744848b891231) (w 0x72c46a83ff163e 0x1f8e2dc865487ff 0x1b8c44f49ed8d6e 0x2bb44a043ff87fe)) (q (w 0x1b8e2d085790f3a 0x72c1ff8aa70759 0xffe558873c8397 0x13ba0e5c4d10395) (w 0x16640e5890d07f2 0x16cc66d44d18eb2 0x1e6c26889050b76 0x88a268c59911aa))) (q (q (w 0x23541848809064e 0x22ec277c1cb121a 0x227c4888a4d8ca2 0x2c7e26887730b76) (w 0x333c268877309dd 0xb541af8c0489df 0x248c2f58abb16c2 0x29241d68bf50af2)) (q (w 0xc3c40489410ea6 0x134439785990762 0x243458f89050902 0x227c2da89150396) (w 0x2f1216ac8d509de 0x1d4c52483ad0cae 0x242456589411246 0x227c2da891505aa))))) (q (q (q (q (w 0x2c7c482848109de 0xec42cc84d10ee6 0xb5632a81cb121a 0x24321d6c2a30c49) (w 0x235416a81cb0332 0x24420ccc2d5033a 0x1ccc3d5419d8b4e 0x2af417385550c3a)) (q (w 0x280428180f115aa 0x72c48684af17ca 0x23b434b892306d6 0x242446a82d50d5e) (w 0x134664f891f0332 0xf9c60f8d130b25 0x187c2aa44ef8b66 0x140c6388b0315aa))) (q (q (w 0x24342f6836b09ae 0x134448a84af0396 0x1a5c49186af11da 0x235464f891f05aa) (w 0x2c0a30ec1991212 0x13c428189110b36 0x18741f089190cb2 0x134448a8c87095e)) (q (w 0x247c0cc89090186 0x30e46a82d5193e 0x24141d885ed0dc5 0x18761b5867889a3) (w 0x140c2aa461f91aa 0x16d401a864509b2 0x17ac3ac878b1212 0x25043a989c70c3e)))) (q (q (q (w 0x24540cc86af11da 0x30c482848109a2 0x327c48f86971246 0x6660e5890d05aa) (w 0x26440cc8a4d113d 0x12044a087531222 0x30c0e5890d120a 0x66407882e68333)) (q (w 0xdac4a0875d0e66 0x241424086af11da 0x235406181cb121a 0x327c48f86971246) (w 0x27ac33e419985aa 0x24140ce819885ab 0x88c44f40c38186 0x24341848809060e))) (q (q (w 0x340a0ccc4c50396 0x66445d86550d56 0x666061891b0b6e 0x1aac0cec5b70ca9) (w 0x247c061891b09a3 0x30c1b1891a8c3f 0x24340b088d48dc7 0x248c0cc89090396)) (q (w 0x29ea0b0c61f0dc6 0x7e454741998226 0x1b8e04680b08c3f 0xc9c3b98ca30ca9) (w 0x30c48d88d504c6 0x5844828cc31012 0xc42131c1cb121a 0x30c48d86b91986))))))) (q (q (q (q (q (q (w 0x243410e86550446 0x330c40482630396 0x1664097882a8397 0xebc1d880690396) (w 0x2024061891b11aa 0x4be0b089051986 0x16e432a86ab09d5 0x30c48d812f113e)) (q (w 0x4be34c8cc68187 0x24520b0c69918a1 0xf8c20c41cb8afa 0xc9e286855084c7) (w 0x2a62275c3f509ad 0x39c51a47ab866a 0x20ae25a84d89013 0x151246ac69b1385))) (q (q (w 0xd7c5ca49198846 0x29362f58b609283 0xbe2547c52b189d 0xcdc1d04a998722) (w 0x2c7e03c84149607 0x2e2646980ff1405 0x185a194c38b0651 0x9ec1014b958506)) (q (w 0x11ba101c5790afa 0x16841e8427b891e 0xd44359867087a3 0x94c5698c7288df) (w 0x122c24b800e8d67 0x30261c48b60978b 0x265c627c0ff05cd 0x9ac18d825298e7)))) (q (q (q (w 0x266a649c66d0cd2 0x27a24cdc96f0012 0x191450449e9896a 0x4145fd81ec992b) (w 0x1c7c38d86cd0e06 0x1c0e22483dc83db 0x16a454b8af51799 0x1a8444688950546)) (q (w 0x132a5fdc1d50d6e 0x19344484c9d8a16 0x1b4464e88950d2e 0x88c07f82e90e62) (w 0x21b40ea8bfb10fa 0x21a418487fd060a 0x2fee183886105fa 0x17ac43c853b0d25))) (q (q (w 0x2254420835f01fe 0x284464782e90af6 0x1c2c4cb8a49152e 0x223444282a3179a) (w 0x7542cc85b70b66 0x21b45fd865510f3 0x21a418487fd060a 0x2216183886105fa)) (q (w 0x2246448864d1101 0x2f3636887d1046d 0xf4c54289f3099d 0x2fee575857a93e7) (w 0x262e03483d31315 0x132a64fc481156d 0x18c09f4ca38a06 0x71c253856a9957))))) (q (q (q (q (w 0x1ab42cc86549963 0x32d635686549967 0x1ab4182887910d9 0x21a418487fd196a) (w 0xd7c647487985fa 0x210444a852f19aa 0x1c2c4cb8a11152e 0x21e443a8069045e)) (q (w 0x1ff40e981d51966 0x210617e88690612 0x2106420830510d9 0x2106420830710c1) (w 0x1a443a88851101 0xba43978711045e 0x21840e981d501fe 0x21a432a8599060e))) (q (q (w 0xc243fe41d385fa 0x20c3fe41d383a6 0x21840e98309060a 0x20e420887d060e) (w 0x15ea0e9c60116c1 0x17b462e41d58f2e 0x286464747fd9352 0xc1c43082a3074a)) (q (w 0xdac04186ab111a 0x210644a82fd10d2 0x2102430c6af0105 0x20c430886d0d2e) (w 0x13f42ab40839122 0x164423283f29083 0x21a62f5862090c3 0x21b6222826d0bcd)))) (q (q (q (w 0x219243ac6410981 0x3272041c0830ca2 0x21e607f88659942 0xd12041c0831101) (w 0xaa43bf487d8c12 0x221622e856a9103 0x260a280c4330a01 0x1a640e9488d93ce)) (q (w 0x22463528b9e83a7 0x2fd244ac5a31761 0x169c4904b9f8b36 0x12de00584b69243) (w 0x1d5a373c5bf0dcd 0x145c22947578b4e 0xb0412282c288a7 0x150c21285468583))) (q (q (w 0x150e2cf8bae8587 0x27922a3c4b318c9 0x11d422949e58d2e 0x20c0668bf288a7) (w 0x3ac4de8a36975f 0x29dc561880a937b 0x111622285e6946f 0x19c4561c86d030d)) (q (w 0x240c628884a9763 0x21bc281850b0a1a 0x11043384bf391fa 0xb64628c3cb17eb) (w 0x12bc25e84bb01da 0x11c42014c5d91e6 0x1e742818aed0ac2 0x7e407f8a85132a)))))) (q (q (q (q (q (w 0x234a632c06907a6 0x31966328c8f85fa 0x2624647c0ff191d 0x166463288f517e6) (w 0x1aac62e83d311ee 0x23c403485af11f2 0x201c2dc889d0b6e 0x2fce35586550612)) (q (w 0x13324d8c9b11921 0x31961e98c5d81ea 0x15e2659c31505c9 0x3fc09d4cb787a6) (w 0x30e64ad8c389973 0x19c265ec6570c95 0x132a661c5e106aa 0xf4c2664cc581ea))) (q (q (w 0x333e52b82e8998f 0xba266cca330979 0x19344b94cdb8202 0x251a673c95b19bb) (w 0x217a676c5110a1a 0x33b667688530a16 0x192a677c60f0b29 0x183c34a46818d02)) (q (w 0x40c28c84ca99e3 0x33f62f5828c99ef 0x286e2cb85c51435 0x340e24384831265) (w 0x2aea442c8850ac9 0x96c3734d0b8d2e 0x260a687c6210c4a 0x278c33e49eb93d6)))) (q (q (q (w 0x29a61f38a6893c7 0x19da58fc3c7163d 0x14542654d138a26 0x1d441ee451581f2) (w 0x127424980089a2b 0x346634d8c169a2f 0x154268dc0f90279 0x9f268ec5550866)) (q (w 0x20c0a9427d8106 0x2a2e0418a8a82a7 0x1b0a5a6c0831699 0x20c36746c38106) (w 0x2bf60418afc8d9f 0x1c7a366c0830d99 0x20c390471f8106 0x1c6e041871a8e43))) (q (q (w 0x309a365c0830d95 0x20c5184c278106 0x315e0418c569463 0x308a121c0830485) (w 0x20c0014c238106 0x30ce0418c328007 0x7b2637c08318dd 0xdbc1d040838106)) (q (w 0x347e06e873683db 0x812533c36f14cd 0x1df2690c6cd0e12 0x1e9a280c5010e9a) (w 0x11441ea85fb15fa 0x1652228c9811596 0x17ee61e83e705ee 0x1d3649d81e71149))))) (q (q (q (q (w 0x18da2fdc5b30bf5 0x319c3e946378c32 0x1e9e1b78a670efb 0x19f2533c4810c49) (w 0x3c3dd4c678a16 0x348e4a780130012 0x315a692c6cf0839 0x349e1d083a706c2)) (q (w 0x34a623983cf07f5 0x6460c28191030d 0x19a243ec87d0d39 0x9ac0c34d2b8c86) (w 0x9341ad426b84da 0x14143b1426d848a 0x28644bf4d2d8a12 0x130a697c36905ce))) (q (q (w 0x1052698c3c701ca 0x8e1e384c30046 0x34ce2c880510b1d 0xf763b1874b07b9) (w 0x2d223a5c1f905c9 0x12bc2754b4983f2 0x175451844eb9a12 0x17242e186688bab)) (q (w 0x1726351868e8b87 0x326a69ac6511195 0x3fc52f4d378de2 0x34ee03182309a73) (w 0x132a68ac6cf1a29 0x40c55e4d3d8202 0xb405d83b49a7f 0x350607f8abc8177)))) (q (q (q (w 0x350e2858ca1099d 0x1c826a2c3671461 0x26026a3c32d0666 0x1fc20c4d499322) (w 0x232c328895a80ff 0x17e62fc871a9a97 0x34d26a6c0f91311 0x2396472895b05fa)) (q (w 0x34d64ad83091a69 0x1eb2573c05115cd 0x17c451847ad8e42 0x353e16883a68be3) (w 0x232a5fdcbfb15b1 0x313a465c3050c9e 0x232c4b94a5b94b6 0x27aa465c6550d5e))) (q (q (w 0x19f24b9c50b0902 0x142c07f836b117a 0x25942f688e513d7 0x25bc2e385c5006a) (w 0x205c34b89770d56 0x253c46588fd1a6a 0x22ba2e2c6550d5a 0x1ab44a783070446)) (q (w 0x19542e28d35102e 0x331a2e2ccdd1a96 0x1b3438445c79322 0x15dc56042038406) (w 0xdac4f5850b1a86 0x17144ad481781fe 0x22be1e584ba8b8b 0x153e240850b0a9d)))))))) (q (q (q (q (q (q (q (w 0xe9a465ca29196d 0x173c5184225844a 0x35243d745cf8ba2 0xe945ab8d1a91cb) (w 0x253e5238a1291fb 0xe9a4adca451305 0x22f4509496598da 0x260a4b7c36b01fe)) (q (w 0x170a4bbc3d3152a 0x170e67385c50ca6 0x17164d48a45073d 0x33e2514c04b07e9) (w 0x144c2644a478a16 0x1b3462b4a9587a6 0x78c14c82329583 0x101421a855699bb))) (q (q (w 0x1a42024ce788f6 0x33e62518562880b 0x34d638d81f715f9 0x2eda6a5c2a3073d) (w 0x35462a8855509e6 0x354e07a80fd0d9d 0xba26aacbb70aa9 0x1c126abc0ff006e)) (q (w 0xd9438f46cb8d96 0x271c4c14d5986da 0x5ae27c816a9ab7 0x4ee02b80fd0275) (w 0x357622a844b0c49 0x1b3a68cc52f1a31 0xf642664d5f820a 0x13226b0cd530d9e)))) (q (q (q (w 0xe440e94d638e06 0x8cc13982069acb 0x18844b6422f845e 0x6bc0e2885484e7) (w 0xccc0f582d29acf 0x206c1a6881c83d7 0x8542c9434d9006 0x5c00e82329ad3)) (q (w 0x78419982d2803b 0x35b604b80529ad7 0x234a18ac3150cf5 0xe226b7c82706a2) (w 0xdfe2e1837f10de 0xa6e14d82930e35 0xe721bfc37f05f1 0x305c42d416982d2))) (q (q (w 0x78419f82d29ae3 0x15fe0fc857e867f 0xdea6b9c16f0741 0x170c129437b8b86) (w 0xde62e1837884a7 0x2c82569c5c315a5 0x170c1c44b218b86 0xd162e183448713)) (q (w 0x2e6a563c5c3158d 0x170c0044b9b8b86 0x28e62e18a388013 0x4a007c5c3001d) (w 0x170c48340138b86 0x5862e18160920f 0xab24cfc5c3133d 0x170c5c742ad8b86))))) (q (q (q (q (w 0x1afe2e186be971f 0x13ba649c5c31925 0x170c60444ef8b86 0x2f162e18bc49813) (w 0x345a359c5c30d65 0x170c43e4d178b86 0x22e439a88d08b87 0xa4c3134735908e)) (q (w 0x1fea149c6210bfe 0x6d60da880f0376 0x189a43ec0090f7d 0xd9c38f4d758546) (w 0x24009878e9aef 0x35ee009876a9af3 0x24009800f0f51 0x20cc0dd881e9afb))) (q (q (w 0x3c43e4d679ace 0x1ecc311487d8026 0x2400987369aff 0x360e3a28b9a9b03) (w 0x26ba6c2c39304a5 0x3c6bd42c7858e 0xccc38f4d7b8012 0xcf44114d87865a)) (q (w 0x362e3048ac69b13 0x19bc045808d0bcd 0xe4c6784d8d830e 0x363e1988a3099e3) (w 0x65c56982a9014d 0x65e044817f030e 0x22c6c8c15b04a5 0x60656981870302)))) (q (q (q (w 0x364e0d881c51095 0xe1e1c6838704a5 0x2eac5b084690a81 0x365e563866c9b2b) (w 0x366629a853d1a45 0x35e26c0c00f1b01 0x14b443e4d79801e 0x68c1294d9b8a46)) (q (w 0x2a4c26441a3870e 0xab41d54a9387a6 0x367617e8866855b 0x16d4430c8610b25) (w 0x368633085909b3f 0x260a312cb250c49 0x18142c84da38fa2 0x94c32f83289b4b))) (q (q (w 0x197e36b8c908653 0x159a36bc0ff0271 0x14bc4878669087a 0x54a2b3c6570d36) (w 0x4243c7415388ae 0x369e2818a9288af 0x10f42b58b810ac1 0x243c334841f0846)) (q (w 0x36a63a187b89703 0x36ae3dd80310d99 0x142423b83d70e49 0x174e2e985d49b5b) (w 0xe922eac1090f7d 0x11343114daf9b52 0x2cfc09e444d8c4e 0x36c603282a7167f)))))) (q (q (q (q (q (w 0x4f26d9c2970749 0x1d642014c7d98fa 0x171e2e386e89b6b 0xd7c450c8a1198d) (w 0x116c1fb4cc799aa 0x16521fbc4170836 0xf4c5cf4db78bd6 0x115e08784569b73)) (q (w 0x27ee2ab89fb074d 0x25922bdcc890af5 0xbe26ddc065054e 0x126c2b54dbd871a) (w 0x31b663683a09b7f 0x34926e0c52f19d1 0x36da6e1c3d907ae 0xa9c1d24db7879a))) (q (q (w 0x371e36d839e9b8b 0x37126e4c09f015d 0x35da6e5c48713fa 0xe4c5b04d7786c2) (w 0xdbc60d4dcd8c1e 0x115c07081969b9f 0x2bea03ec07d10d6 0x38624382a70c4a)) (q (w 0x4e20cbc30311c1 0x14f46bc445781f2 0x2b4c3364d798a6a 0x188459285549ba3) (w 0x320e6418034964b 0x163c0f883cd15d1 0x16bc4ab4dd38b22 0x1a3c2348baa9bab)))) (q (q (q (w 0x1ecc5334dd78cae 0x2bec2738caa9bb3 0x2c046cd8c969bb7 0x234264bc1bb0d5e) (w 0xbfc45b4ddd860a 0x11dc6114ddf860a 0x378e30185949bc3 0xe226f2c5e106f5)) (q (w 0x2fcc45c4de78bc2 0x74c6f286349bd3 0x164a5c7cb8f0c02 0x183c34e4de5809a) (w 0x36866d085929bd7 0xd141a7837b1bd5 0xab61bc82ac9bd7 0x4c004800f0ecd))) (q (q (w 0x1f163e282d29bdb 0x94a6f1c3e31bc5 0xd43028603085a 0x178431f86590cb6) (w 0x180c2ed46058bbe 0x178412946038c02 0x178413086349bdf 0x1dfe157877e8c6b)) (q (w 0x2b4c1ac86091811 0x37ce1b188be9be3 0x19ba6fac6291811 0x17846fa4df78cb2) (w 0xe2e1c58d849beb 0x24ca6c2c3d30c3d 0xc0c4734df999ae 0x320e31f8c829bf7))))) (q (q (q (q (w 0x30633885cb0181 0x2d826fec60f1811 0x2dd44874dff8c2a 0x305c4224b758cd2) (w 0x380e281850d1c03 0x122c702c52d0ac1 0x11e623c85549c0f 0x35c2704c0631891)) (q (w 0x305a6b8c5030a1a 0x2afc60d4d999b32 0x35523a5c74b1c17 0x1dd42654d558e42) (w 0x383e02b813c9c1b 0x366e2b28b011b35 0x35f2708c06908fd 0x10f44874d7d8a6a))) (q (q (w 0x38560df856a9c27 0xd6a6ffcdd71bfd 0x384c3344e178636 0x38662408e109c27) (w 0x259270dc2111b79 0x232c4b1496580d2 0x2f2a465c5c11796 0x2ad23e3cc250f8e)) (q (w 0x114e23a84530be6 0x1ba223ac2971b0d 0x2bbc5d34ab598e6 0x7600b801d15df) (w 0xe9a2f7c5ef0be1 0x131c36c45f193fa 0x12041518b431c22 0x387e30689aa9c3b)))) (q (q (q (w 0x378a049c0290125 0x1a6c5474de38b62 0x16360d8858c951f 0x34520b0c53b02c1) (w 0x2c841944d158762 0x1a9e3538b8e8653 0x37c2302c5af0c09 0x18bc6fa4b8f8d32)) (q (w 0x346668c8d988c5f 0xb1a1eec3b107b9 0x16fc2e942c5858a 0x173e2df85ce858f) (w 0x17ba2e9c3b11b85 0x167c5fd45ef8b82 0x1f60d6807c97f7 0x32da13ecc2504f9))) (q (q (w 0x44403e4d998b3a 0x4463568cd680fb 0x360a65cc0691971 0x17b45784d799af2) (w 0x25064a0879095e3 0x259a6e1cd851291 0x36026f8c5ad0b4a 0x196c6f74df58926)) (q (w 0x37be569866d0ce2 0x373a710c065027d 0x388e4e08abf0a32 0x388a712c7390739) (w 0x190c17c4e2386d6 0x17cc2f68d149c4f 0xe1c5bc81a29c53 0x7de0fb8d148347))))))) (q (q (q (q (q (q (w 0xe1e6298d8b1811 0x28c25bcc5a30459 0x362e1b083670672 0x17fa715ca5f0dd1) (w 0x45444a47ad8f5a 0x18c59f411583f2 0x7c462b822a9c5b 0x4cc07e82f90d9a)) (q (w 0x2e6c427422b81e2 0x10b40048013001e 0x1a5c55d86070c12 0x4bc56389e49c5f) (w 0x2bbc1194e3190a2 0x176c30881a895df 0x17a60fc85e88353 0x62a719c5f518e1))) (q (q (w 0x265c37e873902d2 0x31cc39c41698e62 0x4f271bc3a51c6b 0x265c4d28e399aae) (w 0x2db271dc7390e7a 0x179c3594e3d8d56 0xa7c14b87208d67 0x178431a866a9c7f)) (q (w 0x1a640e986010712 0x148c2b246358cae 0xbe41af867c8cd7 0x164c2ca86470bd6) (w 0x2b2c26583cd01e2 0x191e2858991138e 0x2f765638bdd04a5 0x77444b86010b21)))) (q (q (q (w 0x43c2ea460183b2 0x1c0e38185548bab 0x2584720c65111a1 0x22642d588c49c87) (w 0x9f64e3827c9c8b 0x219a723c6511291 0x4e2724c8830ca2 0x19444b049b39366)) (q (w 0x3564719871e9c97 0x393607a89b29c67 0x3a432382150ec9 0x20d40d68ac301ba) (w 0xcac19a88570cde 0x1d0464183a7135a 0x142c37486f1138e 0x38ca4d6c95d0546))) (q (q (w 0x2b2a196c32d0666 0x1d044c889f90e06 0x1d4419683a70e72 0x4ec02e86cd0d9e) (w 0x1fb472689ad027e 0x25644ae82a31bb6 0x392c28586511222 0x29ba09dc3f90aea)) (q (w 0x1cdc06e87038966 0x1d4662682f9042a 0xcb23a7c74f1ac5 0x3f4265432d88ea) (w 0x1944454474f8e9e 0x4ee34b813b135b 0x31c439c8e29153d 0x15ca537c50b074a))))) (q (q (q (q (w 0x1c543c98bc70782 0x17440f1822d0e1a 0x29bc1b68d59040e 0x1b345a687090e8e) (w 0x23242ba805700ba 0x233415185a91176 0x1d3c71943c191a2 0x1ecc64183151786)) (q (w 0x1bbc0f18991138e 0xf0409f8c490dd2 0x16a446485750656 0x23442858e4d0546) (w 0x345426441e3919a 0x27e461d855508ee 0x1d0407e89911592 0xe9c36c87390e7a))) (q (q (w 0x23442858e4d03c6 0x231434b85a90546 0x15d409d88cd1132 0x4ee71e865507f2) (w 0xa8c03481e71891 0x25ec49b89610b52 0x257470c892a83c7 0x257218ac50b0ca2)) (q (w 0xcac33643c18ca2 0x305c42b45d193fe 0x120470885030a1a 0x174632b85d11256) (w 0xc540f183c10d2e 0x1c266ac83a0862b 0x3f402f86cd065a 0x1ca409c813f03d6)))) (q (q (q (w 0x15543c887430de6 0x131445a8a6d1c9a 0x7ae24088ad113e 0x17ac31085cb1385) (w 0x115c42283910d1e 0x1e443c586f30f66 0x140c700474f8cae 0x1a5c3a785551886)) (q (w 0x12042d381eb83d6 0xc5445488a31162 0x1bbc2f58bd08e9f 0xf3409f81f10b2a) (w 0x2d0c03484810d8a 0x226445f8e450546 0x38f409d874f119a 0x1d3e65a89508277))) (q (q (w 0x2b0e3288cb51291 0x4ec5618cb51185 0xc562d983148277 0x16cc451848103d5) (w 0x166418a88a91162 0x234432b8bc283d7 0xcac377850b0f66 0x120470e813f1c22)) (q (w 0x16cc15188bf00d2 0x16640f588cd1132 0x373456989e483d7 0x21fc42a8833062b) (w 0x1e6461c4ac38d2e 0x20d40d8866b110a 0xdbc195833510ae 0x1bc43a083a5074e)))))) (q (q (q (q (q (w 0x2e9450b4799827e 0x1bc40f18bc38e82 0x1ab4034813f0f32 0xa8c32889491256) (w 0x26b40f585b30782 0x47c08c87be83c7 0x19b43208e271932 0xd7c1b7832b108e)) (q (w 0x1bc43a083a5074e 0xa8c362813f03e2 0x2f0c468479980d2 0x1a409f87990de2) (w 0x16cc15186ad117e 0x78c46688991186 0x4ee71e813b03d6 0x243a0f1c037040d))) (q (q (w 0x4ec55741eb8cb2 0x1ca46b5413b89a6 0x1b3433b8d590fa6 0xa8c2858e4d18e2) (w 0x3552103c05d00ae 0x271c3c88d6b1a26 0x1bac37486f3147e 0x31c409f836506da)) (q (w 0x81e151850b040e 0x140c2858cd51039 0x1e661d2855506be 0x304a312c6250aa9) (w 0x164c1658c9907d6 0x2fdc10886590962 0x27bc22f849904b2 0x16cc32a86af0d56)))) (q (q (q (w 0x2bde06e8af68423 0xfac08f806f1ad9 0xbfc2134bc3842a 0x22e2641c08717a3) (w 0x355645b8d1585fe 0x143439a4d639906 0x358a39ac5030a16 0x276432a413b8276)) (q (w 0x139c09c4d638cc6 0x143407c855509cf 0x226c17f889c9bb7 0x38461be8cd49c03) (w 0x130a70ecdeb13b5 0xaac51c4e298056 0x242c4e142ab8756 0x194444143ab8cae))) (q (q (w 0x391632887649217 0x2b2a727c3c11199 0x11d41d24e518762 0x394e6ac84758742) (w 0x22604480e9030d 0x2ba72ac09f034d 0x395e04f81a708ba 0x326472cc0ef0979)) (q (w 0x396e32c84b10596 0x2eda72ec1e71291 0xc0409d44e189c2 0x1816302866c8277) (w 0x165a09dc13b09a5 0x1bba72fc25908b6 0xa7c6ac4db59b6a 0x19245d18d2a9cc3))))) (q (q (q (q (w 0xce438f46438c86 0x39841d3471f865e 0x264464e4e618742 0x399621d83ca9cc7) (w 0x394c730823f1b0d 0xe92733c6cd1ca7 0x3743804e69852a 0x294607f8a508e03)) (q (w 0xff2651cca319a9 0x8142ab83d5086a 0x1c6c518870708f6 0xe9a735c5050a12) (w 0x95e19982d304ae 0x8146ab8e6b0995 0xb7c061871b0e0e 0x1b5c09d4d5781fe))) (q (q (w 0x81401e8c909cd7 0xba44ba871b0e0e 0xd9c1b080ff16e2 0xd7c12b8ca3189e) (w 0x265c4c88741189e 0x1bac37486f1147e 0x87407f85751cd6 0x142c528403d8276)) (q (w 0xf601e8086840b 0x1c1e39987d30cf5 0x11741468d910349 0x814374428d88be) (w 0xf6185803c94a3 0x23426c8c36914b5 0x4e4374820513de 0xf42da8cb51186)))) (q (q (q (w 0xc4201ec13b01fe 0x39ae01e813b05be 0x15ac4428aa71871 0x194442b81bb0cd6) (w 0x26447358cf70d5e 0x22d2736c13b0dd2 0x220c70e4e6f9c3a 0x39ac736865112c2)) (q (w 0x313a736c13b0dae 0x294436b47078e0e 0x218c4538e6f14a3 0x327465189609cdf) (w 0x1944627835f1292 0x32e437489971322 0x4ec01e80ff1cde 0x228a651ce6d1cd6))) (q (q (w 0x335c4944e6f99ae 0x39ce73186e89ce3 0x335c43b8e1d126d 0x39c45288e758d5e) (w 0x39ac357813b1946 0x2a9c43e4ca39cda 0x6ec335856b110a 0x38746ee8cf7108e)) (q (w 0x23326eec6af10ce 0x81446881d31c32 0x230c39a8c7306be 0x32e437489911bba) (w 0xe6c3578cd7117e 0xf465188991cd6 0x165201ecaaf0276 0xe4c649413b87d6))))))))) (q (q (q (q (q (q (q (q (w 0x140c2868cd50ff6 0x1cd634b86570ffe 0x1302651cd931051 0x244cf8013076e) (w 0x399a6c9c42d001e 0x377606580d100ae 0x191a72ece5d0465 0x194441a420b8416)) (q (w 0x34407e8e669cd7 0xf2c43a4e678196 0x13261d884c89cdb 0x39de02c83d51311) (w 0x114273cc1e7045d 0x31bc6898bb506da 0x383a228c50b08e6 0x3f473b4c6f81fa))) (q (q (w 0x19642588acc9c1f 0x39ee1e68c90959b 0x20a73ec0ff1939 0x31ca041c1e703c2) (w 0x82c4194e7f86be 0xc0446e420b904e 0x3274740c5b5196a 0x20446c4c9d9322)) (q (w 0x12040d681811102 0x2bec2aa87df08e2 0x399c285874113f2 0x234c46e88e71092) (w 0xc04061886b11c6 0x31c1058c9d01f2 0x16d465a830b019e 0x2bdc3f284c28417)))) (q (q (q (w 0x236401887e5897a 0x155472984810d9a 0x238c41388d311ce 0x142c18080c310d6) (w 0x82c39c87851d02 0x32c06880cf018e 0x82e71e830b007a 0x8ca57dc6ad1225)) (q (w 0x1c443a08c9d9a9e 0x353e09e86ef0de2 0x3a060638afb1c8d 0x397645385ad1cb9) (w 0x3a0671e8e810079 0x24aa741c2a31a9d 0x3a163d089330b52 0x228c733848113f9))) (q (q (w 0x142c44f889d1162 0x1e443a18e669d0f 0x12045598555075e 0x3372559c1330a16) (w 0x16b45594e899592 0x3a14744892a9567 0x399c3668d590e7a 0xa8c559890514de)) (q (w 0x271c61280cb01a2 0x2ace09980fd0a16 0x27e467384510aa9 0x11462858c2515da) (w 0x8bc16881e10e11 0x309422887410e26 0x1b0c38286cd0a16 0x24cc3d080d10196))))) (q (q (q (q (w 0x26442ba8ab31236 0xb4609980fd138e 0x1e4438a86c9045d 0x12042d687050aaa) (w 0x23b447f88f10d86 0x3442ba8e8705a2 0x142c4e38c250196 0xb46731813301fa)) (q (w 0x208c4228ca70ea1 0x2b240f0822a8d93 0x29bc39e83651ab2 0x34436682a31cce) (w 0x20ea0f0c0cb01fa 0x8ae06780c70fca 0x8ac0f087e51051 0x76410a86c91ca2))) (q (q (w 0x16cc32382f105e6 0x398c07c82d107f2 0x31c4c889c7184a 0x37720f0c50b019e) (w 0x856451892f120a 0x12cc258842d0769 0xf8c1f583c7078a 0x16cc20c841b097a)) (q (w 0x8ac10a89328457 0x155402a8b2308e2 0x1ba439c80c7027a 0x39e41e142158f0a) (w 0x2d3436187470e0a 0x2e9c2a783d5086a 0x1c2c03485ad1626 0x8aa168c7850ea6)))) (q (q (q (w 0xd41db821116e6 0x130c57b8645078e 0xb4447885b3097a 0x23fc44e8b090fc2) (w 0x854476886f1052 0x34406780c70aea 0x784374850b0196 0x24bc4828e668423)) (q (w 0x2dcc0ec83b6842b 0x102c32284b30b26 0x8ac25e84c3004a 0x120410a422b8b66) (w 0x386c32484bc842b 0x216c3f981ad0302 0x23c2178c88f1076 0x340c1788481042a))) (q (q (w 0x3e42aa84710456 0x1ce43c2821101e2 0x142c06780c703c2 0x3a04105803d0622) (w 0x79c2d5822e83c3 0x78671e81e08423 0x2bec10ac2ff11b9 0x237a178ce63045f)) (q (w 0x1c5417f889b0422 0x15d424085550f22 0xbfc46c42118a16 0x102e17f88e685e7) (w 0x1b0c38282f30422 0x394417880fd0266 0x335c06580d11322 0x846063822f0d5e)))))) (q (q (q (q (q (w 0xbfc06182d11135 0x844179840b0aea 0x32c06880c7045e 0x11ba108c6af19ae) (w 0x358c4138d6f0c0a 0x1abc10885af05fe 0xf406781e10736 0x1c046d541e18416)) (q (w 0x25341958d870112 0x6041388a5b035a 0x31c6d887eb035a 0xb7c06180cb01a2) (w 0x2154067883310fe 0x2dc439886d119ee 0x3fc18588f506d6 0x374c22f8d228417))) (q (q (w 0x12f42618645078a 0x2b3410589290456 0x33dc42a84cb0a06 0x23d45b887310da2) (w 0x3fc06385b50616 0x3972105c0cf1066 0x2dc4151872f0e22 0x242108c8a700d2)) (q (w 0x61c13583790556 0xd4443f88551ace 0x190426088d71066 0x27641a88cbb0cda) (w 0x31c331821111ea 0x82c067883301fe 0xc42048c03d03c2 0x82c0488e710d5e)))) (q (q (q (w 0x2bec0f082df12a2 0x1552048c03d018e 0x142c10287850902 0x82c43288fe8417) (w 0x962108c30b01fe 0xf142c78bf70c22 0x130c20386450962 0x8be478822b097a)) (q (w 0x31c2da830b0422 0x84607f88650ce6 0x4f2135c205145d 0x1a44da42d18dd2) (w 0x142c07f820b1162 0x16cc478420b8422 0x7dc523422f845e 0x7de07f899114be))) (q (q (w 0x2c243f381c11761 0x37b422381f70dd2 0x190432c84c117ea 0x39bc41783510cda) (w 0x82c11786af19ae 0x15d404888650422 0x3440678673018e 0x78407f803d0196)) (q (w 0x38f457d40919c7a 0x142c2408a5483c3 0x7c2d6840483ef 0x3f41808c331132) (w 0x15543c48ab103ee 0x82e28588bb0902 0xf1401a845f10f9 0x16cc11586450962))))) (q (q (q (q (w 0x230c45f84bd0986 0x230c105821183c2 0x38ca105c0c703c2 0x39841518339065e) (w 0xc045d788991a2a 0x1e143a18e6301fa 0x232424085550f22 0x230c105850b1176)) (q (w 0xeda105c0c703c2 0x191425984071ad2 0x130c25e822b078e 0x82c45f822f8b66) (w 0x842105c0c710ce 0x31c0f088c303ee 0x7de10588b701fe 0xe9c1d0836518ad))) (q (q (w 0x84671e88cc8417 0x246048803d03ee 0x2246c6808d1cd9 0x30c0414089830e) (w 0x37f46e8408385be 0x29020fbc6570756 0x16b474142f1971e 0x3fc5b3437980d2)) (q (w 0x347401c8de0886b 0x1454193813d0aaa 0x11be07c850d131a 0x347401c84491845) (w 0x1454193813d0aaa 0x33b442f80f9131a 0xe626289751246 0x11263a187151939)))) (q (q (q (w 0x1e4458984c70aa9 0xa8c1bc84490eba 0xde62d680690902 0x22d41bc82ff1205) (w 0x24dc0f089550602 0x8be0638897045e 0xf41178e3d12f5 0xa34254422f8122)) (q (w 0x29c52d808d06be 0xaa444082091b0e 0x60404e824504e2 0x19436687f7035a) (w 0x25d444b805500b2 0x355a104c3f91246 0xba41b08367195a 0x1d643a08791189e))) (q (q (w 0x1bc437989971322 0x82409e86e90dde 0x25ec07f89750aea 0x962104c955043a) (w 0x12c41e28dd30352 0x8ac25e84c30c8a 0xc2c4818209126e 0x6a607f81e10b6a)) (q (w 0x240c1a881af1761 0xc42104c66313c2 0x3440d482090736 0x33c41f80c70196) (w 0x24411788eb007a 0x1b444fc80388353 0x16b431340398de2 0x22d42e58afd0536))))))) (q (q (q (q (q (q (w 0xc2c65d84811cee 0xdc44f089031cea 0x1cc43db8c4f1116 0x6a4676885f0072) (w 0x23ac07f8e3d12f6 0x25d4491883f045e 0x24433184c512aa 0x78406580d1019e)) (q (w 0x20a201cc03d018e 0x20bc1bc89e51bd6 0x33c410883b1046 0x223c1bc88768353) (w 0x31840fb886310de 0x359456181a90413 0x31c0f080cf0312 0x6a634b830119ae))) (q (q (w 0x7de419887f03ed 0x1204117c2b30279 0x20bc07c850d00d2 0x9c641d881f1046) (w 0x18d2104c0cf0412 0x7dc10485af0c02 0x78406783010352 0x6a634b8cd7018e)) (q (w 0x7de419887f0629 0xd9c3c28d2114bd 0x140c52d8e770aaa 0xeac3368b9b0656) (w 0x342a104c0ff0cae 0xde4104429b8a7a 0x20bc2408e1d1052 0x15d4410883b104e)))) (q (q (q (w 0x30c06580d1019e 0xde443142099b9a 0x21bc44788771b3e 0xc5400681d903ba) (w 0x335c262820918c2 0x31c0f0869703ee 0x180464941f7819e 0x37340fb85af03a6)) (q (w 0x7de0d486970cae 0x1554414831f0f21 0x20ec13884810616 0x82640f850d105e) (w 0x1cc46c386fd04ed 0x20a44e08e3714b6 0x16bc0e986a706be 0x143473b86cd0412))) (q (q (w 0x20cc40f8827105e 0x10d406188211072 0x107c21185408413 0x9c471e890e84e3) (w 0x3184336834b135e 0x335c0d481f70412 0x78401c86570d2e 0x33c04880c7098a)) (q (w 0xe601e80cb01a2 0x324a0d4cbaf1aed 0x219c34c81d30e8a 0x169c31041f78cae) (w 0x15543c587b3118a 0x2e6c5b085030bd6 0x27541d58c930b96 0x234432b88670cc6))))) (q (q (q (q (w 0x7dc6e688cd0902 0x234434b8cd7117e 0xc0436f889883ef 0x22e4195897f116e) (w 0x195c4338e1d0cda 0x1e4437987430d2e 0x335c45f84810aaa 0x143407c88d10d2e)) (q (w 0x230c04881f7108e 0xe401e80c703c2 0x2a201ec0390422 0x602014c029004a) (w 0x2f5c6104181835a 0x2bca0fbcd1d0aaa 0xf5402d84cf0076 0x16b400f801c80b7))) (q (q (w 0xf601e8aae803b 0x19f40f88db71595 0x265c4c889c7152e 0xdac3d5836b0a16) (w 0x84627d8a308413 0x9de24082a30be1 0x1f6a18ac271135d 0x22c218fc2a3054e)) (q (w 0x2a21a5c31f170e 0x40c4e54371812e 0x117c00743d586ee 0x1b4426545158876) (w 0xedc1d984ba8a9f 0x24009842d0c0b 0x1f2424d8635801e 0x1ac4510856b110a)))) (q (q (q (w 0x196c2f082ac8c8f 0x22ba156c66d0ce2 0x15ac5c08aa70c82 0x1ab408880e5028e) (w 0xb4a353ce3d03c2 0x22e2361c23313ba 0x243a364c30d0612 0x12c425d470184e2)) (q (w 0x1c2671581388e0b 0x1c4e4e081031c19 0x1ffc304834513b5 0x21ac3ad837e868b) (w 0xdfe12381db03b2 0x3fc3a2c0cf1365 0x1d6e6a487528ea3 0x1ba23d5cd490f09))) (q (q (w 0x235e09f87e59a92 0xab21eac50b07a9 0x34dc39848ed835e 0x69a4c6c103189e) (w 0x27472b819f1546 0xd6c18e8cbc936b 0x270625883ab177a 0x222a4e5c0ff1611)) (q (w 0xdec2e1488b932e 0x12c4325434f869e 0x170e0ed81dd085a 0x195c2e1834f13b5) (w 0x178437b49db87b6 0xc821a7c34f06f6 0x2400789af076e 0x195c2e185410026)))))) (q (q (q (q (q (w 0x1c4c5b543219b2a 0x1f7c0338a928e27 0x26be470889b11b2 0x231c44c81030bd1) (w 0x26bc3898df3108e 0x130c1dd83430746 0x9b414080e30c72 0x16e42cc831b072a)) (q (w 0x38f418186550b6e 0xe8e685850306be 0x19b22f4c6511ba9 0x342c235845d0746) (w 0x2ef46ca83210c0e 0x38f418185b70f92 0x195c2a584c50caa 0x27046ca432187b6))) (q (q (w 0x9b464983a383a6 0x152c2628311171e 0x195c1ed85c30642 0xc7618e864a8e27) (w 0x195c33687e30e25 0x178413086388e27 0x18ec2dc83108bc3 0x2e3a140c3950502)) (q (w 0x17841ad82811216 0x11746eb83210636 0xa0638986071a16 0x18243368dd10745) (w 0x33ca18dc65716c2 0x1c0466a40b5816a 0xe8e32b854b098a 0x20841bf898d0ffd)))) (q (q (q (w 0x324a1bfc4c51086 0xc341af837f0cae 0xe8c1c1839b18c2 0xb4663982d086ff) (w 0xe0e08180ff0ff5 0xe5612282490729 0xc721d1ce1713c9 0x240078253076e)) (q (w 0x14d45de842d0026 0x195c66a81d31982 0x14f4717431d825e 0xc7464985c3084a) (w 0x62432b83ab0cda 0xa6a097c12f07b6 0x1d44735429b8c0e 0xbfc6308aad084e))) (q (q (w 0xe1466a8503061a 0x150c2a7879c863b 0x22622a7c8b701fe 0x231417f854f0616) (w 0xd344f28deb118e 0x140c2f5831d10ce 0xe141868cd50b92 0xc7632b86730cc6)) (q (w 0x19a464c83430975 0x25841ea8856869b 0x23621c2cbd10ca2 0x255a1eac8491316) (w 0x39cc09c454f8ca2 0x258441a80cf0b93 0x182655680ff0ca2 0x6bc1a8890b0559))))) (q (q (q (q (w 0x36d409f42ad8c12 0xe141568bd08c13 0x2bac37642ad861a 0x1f1409f4385950a) (w 0x1bb619a80cf0c77 0x2ba2380c7870805 0x2002389c3d303f2 0x4bc3fd47879416)) (q (w 0x265471e88128f8b 0x202c16787870206 0xc243e2850d033a 0xc2440e8309150e) (w 0x2d841af82e68f0f 0x11643bb85eb0e66 0x16741e980ff099e 0x360c42247c59152))) (q (q (w 0x1f1443185030a1a 0x3fc62c86570e26 0x54462b47c58f0e 0x1bf45d781690316) (w 0x1ba439880570272 0xda44458a11162a 0x20bc0fc8e310a1a 0x1f144518877125e)) (q (w 0x3fc5f989bd033a 0xb7c3c383050186 0x5a671e88aa82a3 0x74c6eb8d7d10b1) (w 0x1ba44458e7f19aa 0xf6c0b48069027a 0x5a618280ff17e6 0x6740b48e3d1259)))) (q (q (q (w 0x5463c3815102d3 0x226c4358d7907a9 0x74e62c865705fa 0x74c17e8e3d11c1) (w 0x1e1c1ed819d02a2 0x243c22084c282a3 0x150a0e9c6571386 0xd7c2f582eb14ae)) (q (w 0xf560fc8cd51a16 0x3ba37ec30517e5 0x72432347c58026 0x364c00487c48fc7) (w 0x15ac44287c90936 0x1f8c1a883a91442 0x1f8e2908cae8f8b 0xe1a4c6c1f91509))) (q (q (w 0x195c6618a8f0b86 0x177c6c9438787b6 0x22ba4cac7c9137e 0x7e432f49af9932) (w 0x7e41e9865e9383 0x29060e4888493bb 0x184410983ef0b2d 0x15840dd854894ab)) (q (w 0x29be245856094af 0x9b470b86150d25 0x2a1e05c80ee950b 0x230a549c4970ac1) (w 0x1ba468d4aa38ca2 0x7e44a54ab398e6 0x2b2e17e8aa29587 0x2524551c3091545)))))))) (q (q (q (q (q (q (q (w 0x37341388d0a95d3 0x19444618bdd0c1e 0x203c07f87131296 0x252443f84c515d2) (w 0x23725a6c8a70756 0x25245a68acb9596 0x265c1958e24969b 0x201c18188d296cf)) (q (w 0x51c32b8b7496d7 0x2aba353c9130d4e 0x26ba557c807060a 0x19b42ef8b758c82) (w 0x15aa3e2c7c50ce2 0x19b47098b818752 0x2a9c5c08bf49763 0x2ec432089af0976))) (q (q (w 0xd0c63f47c58f8a 0x3b45c0c6710cda 0x1e6c1764bb185b2 0x211c46881f9131a) (w 0x22fa176c6511132 0x1f62176c2ed0ca2 0x1fbc41b8bd18542 0xbb445588c710b2)) (q (w 0x6fc0a38995151e 0xc4432381b7038e 0xbb671e839b05be 0x1582317c62f11a9) (w 0x130c24883bb1b4e 0x28dc11948d5932a 0x12447024bf3970e 0x9423580aa9843)))) (q (q (q (w 0xd0c0498561039a 0x12444428c210c66 0x330c4ca89bf0986 0x1fb45e88834932b) (w 0x71c0df88df10ae 0x30ce3238303036e 0x315e2b085031301 0x26443ac8c2d08e2)) (q (w 0x31c09f86e90dde 0x30cc408806911aa 0xf4c46287c511ee 0x30ce49586551baa) (w 0xc241828bb11329 0x22a432a8c33137a 0x384c5538b749867 0x327621683b698b3))) (q (q (w 0x2ad61b48ab508ad 0x37c449985a31259 0x228c2d088aa994f 0x31fa656cca71162) (w 0x2c042b5890f081a 0x4561bb8114881b 0x32be23580ab0399 0x1ba42ca89911cf5)) (q (w 0x3fc58a813d03e2 0x33ce28c8d4c99db 0x133a67bc5a513b9 0x14f46be4d038a06) (w 0x23b61a888ec9a2b 0x155a68dc71f1a4d 0x353623d8d3789f6 0xd9c6abc2910749))))) (q (q (q (q (w 0x303a68dcd1b1ac7 0x34c425e814b0966 0x43c08483b2981f 0x38c6988c0f0986) (w 0x43e1b68d568213 0x94a607c88b0f09 0x3346114d57855e 0x359e07f88d89acb)) (q (w 0x35da63fcc7f0cd9 0x35a61d383a1053e 0x61a69bc47d1a6d 0x2e9a013cc0d004e) (w 0x354a606c061077e 0x34f46af4d6f80ba 0x1745e04d3d8992 0x1b9602e86e49783))) (q (q (w 0xe9a617c9c7185d 0xf0a6afc3390532 0x120458883fb00c2 0x17fc11f86e680c3) (w 0x1e9403083d30526 0x170438c871d0e8e 0x3602030c4811a1e 0x176a11fc499091e)) (q (w 0x422149c499091e 0xabc4da41098356 0x1b9e27d8c228bff 0x15542a884f5176d) (w 0x1c762f68d128e33 0x35a438f83671b65 0x2bf23d2c7610e8f 0x170413949b5806e)))) (q (q (q (w 0x12041e042738b7e 0x308e38f8d689623 0x195c67883ab1735 0x98e247826299e3) (w 0x343e3b08d871ad1 0x326a689cd370f49 0x32c3674c9b81fe 0x123c6e44d7981a2)) (q (w 0x360e01e88129afb 0xeda6c6c86512d5 0x26344084d938012 0x202c40088051026) (w 0x2c6e1e98b1a9b4f 0x1c7a6d5c6cd0e3d 0x381c42d4db5975e 0x28b440e4db79336))) (q (q (w 0x6c420f8a84945b 0xeac2b3852f121e 0x159e32b869b142e 0x2a1607e83d9099d) (w 0x308e09c8baf1845 0x80e1e98c650405 0x32da67cc1c319f1 0x38e46114cb793ce)) (q (w 0x3756128835a9b93 0x2ea63378ba905b9 0x2c365d78b0d0d99 0x37765d484410cdd) (w 0x1b026f0c2a31749 0x25dc47f46c1861a 0x37ae28588f911e2 0x198c4f089d70d5e)))))) (q (q (q (q (q (w 0x19446e14df38d56 0x37f6725854f1b87 0x22d2702cd8511a1 0x22ac53688b112ee) (w 0x2b6a706c4c5114e 0x2584597898d15d6 0x2b6e2a78dc303f2 0x2b6c4638e051185)) (q (w 0xdac3a54adb9c1a 0x228c49b89330a16 0x1aac56d892d1252 0x1b0433186550d2e) (w 0x1b0418184d28d83 0x2b6e04386c88d83 0xab40434dc3861a 0x381618688b8855b))) (q (q (w 0xc8270dc29b0641 0xc8672386ab025e 0xc844618e1b10f9 0x16f43e486ab07b6) (w 0xc866e1839b0d82 0x2342360cdfd1359 0x230c44c89250c3e 0xc846e186c1118e)) (q (w 0xc8618184d314c6 0x153c2d289dd1559 0x134e19089ad14c6 0x200c45f8cf71131) (w 0x134e19084d3118e 0x1ffc1a2834f16c1 0xdf46eb89da868b 0xd1633983451316)))) (q (q (q (w 0x201c097898b1095 0xc741bf4345868a 0x37cc1908345010e 0x23d218ec4d31c02) (w 0xbfc4704345842a 0xd1418e834f91f2 0x25cc475431d89a6 0x25cc47f434591ce)) (q (w 0xab41a282ff1206 0x391c18e84d31be6 0x23c2156c4d3069e 0x355426982ad05e6) (w 0x379c37b42ad89a6 0x131409782810636 0x2644524820285e7 0x155402c805f0f0a))) (q (q (w 0x120470183d31572 0x226c2ce82f31162 0x22a444f88631002 0xa0462942038736) (w 0x2ae2140c39b025e 0x1a42d283d31622 0xc6e1bc8b4285e7 0xc4455682f31ae2)) (q (w 0x80e1cd83d30406 0x238440983790ba1 0xa0410189671156 0x80e2698321055a) (w 0x2522140cb4d121d 0x134c10182f39596 0xf0c3a984008407 0x7946a987491a92))))) (q (q (q (q (w 0xc7603485a507a6 0x5e41078e270cd9 0x842fe819f010a 0xe3404e82af0efe) (w 0x20d4010c1ad1bde 0x3c43f6831d0dda 0x2624238847b0906 0x258442b850b1572)) (q (w 0x109c32889111106 0x169455680691316 0x5e64d6854f07a6 0x207418ec9731031) (w 0xdf618d83c0869f 0x38342a783d3069e 0x2bac119417982f2 0x16f43a782a31b72))) (q (q (w 0x80c0bc8e4686ff 0x5e62698321055a 0x80e34b86ab069d 0x1aac34b837d1c19) (w 0xc8415683d30406 0x25521a7c54f02f2 0x1a434b86ab06fe 0x229c40781e70b3e)) (q (w 0x5e41a7894b1292 0x5e65308321055a 0x27da097c6ab025d 0x3346a9841d09ea) (w 0x8441282ad91ae 0x11ec24180f10fba 0x2ae44c4847108e6 0x1aac09788d10a16)))) (q (q (q (w 0x167c45d88671192 0x22644c5884700d2 0x305a010c803117e 0x2ae446885030d2e) (w 0x84466848112e6 0x167c034898b108e 0x22fc44c8925116e 0x231c46288031186)) (q (w 0x8619084d302f2 0x26b42d286511865 0x16f465a41798d62 0x29842a7802102f2) (w 0x264424d8c5682f3 0x4fc61086e910fa 0x235467980c7108e 0x2a24317806911a2))) (q (q (w 0x16f417687c9116e 0x167c3e28cb51172 0x22fc44c89250d5a 0x5e446388c510ce) (w 0xc2440041798042 0x1e1c30f8a8885db 0xbb418486fd101e 0xc860bc83d3059e)) (q (w 0x350a1a7c1511169 0xbf444d437d81fe 0x229c1a7837d06ff 0x23aa1a7c6fd07a6) (w 0x16944e0815105fa 0xab441344d387a6 0x26244e080c311c6 0x142c55c847b08e6))))))) (q (q (q (q (q (w 0xbf403483d30b4a 0xab60bc89bd09a6 0xab4269c2fd11b9 0xd3c1e985a51382) (w 0x1e62156c1790642 0x1e7c3ce874313f2 0x201c6d384810546 0xc241768819101e)) (q (w 0xc860bc82fd060a 0x3fc3928503198d 0x22c4706889b0902 0x1b9a1a7c3d3114e) (w 0x2adc00e85090a0a 0x12045a181fb1572 0x239c41382a315e6 0x270446988dd11c6))) (q (q (w 0x30c190834f00d2 0xab4656830505fa 0xf4c0bc8663137a 0x203a156c6ab03f7) (w 0xbf41a242038406 0x270426983d31382 0x1a5c70683090406 0xf4c0fd82ad195a)) (q (w 0x5a46c641fb82f2 0x5a6184881301fe 0x2382101c473184d 0x1bf40b482ad85fa) (w 0x1d043d241699296 0x141437883bd0643 0x1e5409e8c7d0a12 0x120447c88e101fe)))) (q (q (q (w 0x5a44b3830505fa 0xc2441b881300d2 0x258c48a8179137a 0x22ac4ab85ab1296) (w 0x3504156416983f6 0x259c18482a31026 0x37cc34b86ab12d6 0x5e40fd88ab02d2)) (q (w 0x546339815082d3 0x12220fdc3651461 0x1bf40a88937102e 0x54649483091016) (w 0xd9c39c86e91845 0x27041ec8e3714be 0x236415181f901fe 0x24cc18282fd11e2))) (q (q (w 0xc24417880b02a2 0x24144978179137a 0x228c496892b0b3e 0x3504244415182d2) (w 0x24cc18482a31016 0x37cc34b86ab126e 0x5e40b488a302a2 0x244c4ca8cb482a3)) (q (w 0x26f418483051762 0x544356815102f2 0x5a6739813c82a3 0x173c0aa84f509c9) (w 0x16c6068d7515fa 0x264455887b30e36 0x1e2c2fa8339065e 0x189413b87850f12))))) (q (q (q (q (w 0x114c28584810aaa 0x189202dc5ab0546 0x1a3c5d585eb0a06 0x303c62141558cae) (w 0x78c19986ca82f3 0x8cc56c83a706ca 0x43c38a81e7074a 0xf3c13e41e38e86)) (q (w 0x16ac2aa8ab90f0a 0x9f43c242ad8a16 0x43c38f83a084fb 0x2f5c1488202868b) (w 0x8cc66e8d4d0aaa 0x1d044e38ac913f2 0x80e2d587390e7a 0x2f5c3b08d590689))) (q (q (w 0xab4239847b04fa 0x114213ecd5f0a16 0x80c4c889c703d2 0x142c2d587390e82) (w 0x238c413827d00d2 0x1a407a80ff11be 0x2db40a842038186 0x15bc119427d8d56)) (q (w 0x12041518ba71aea 0x1e844b0897b055b 0xd163d987590e22 0x1ecc3ac87110559) (w 0x216c6e68d96855b 0x1821a7c657111e 0xab42aa844f0a0a 0xd141a784811626)))) (q (q (w 0x1d643d9879119ce 0x1ba437786f31116 0x1e8433180ff027a 0x1cfc51d406180d2) (w 0x120415182ad02aa 0x18447388df11d6 0xbf403487a10186 0x15544a0815480c3)) (w 0x207424082a30e6a 0xf43d080611032 0xc3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,99515802632220),(14,34155733401252737667211269),(16,76473044601815481468649559),(17,114362699792517),(19,60453227771747075796213908),(20,7674732831760427630725),(26,1071984270166999137),(28,76473081297118850762317849),(30,1139537711398584407),(45,172882219891462712570772966526646963478557),(48,348491185430757963669357090102236674531369),(58,5903665252851260727429),(62,626448742861052901885496926262),(63,8560226109437932413073),(65,421967749017621098016838501415330152333316),(67,12885426229),(68,626470202807123691034673053841),(72,76473081297118853446950937),(73,108313439338637),(74,572017632325910620),(81,139654889193573),(90,28412155085388391460806675),(93,7342691439533838475398),(96,5192923313018905534799126735863856),(97,1491011),(98,17047715966),(106,2398324448454548594696),(107,14094147737),(112,34156213156237184156049425),(131,7895918079571503816727),(132,905312596214915225),(133,6752319063033396625460),(135,1441221704109383721),(136,139103724904649),(138,38387564200826135596228630),(149,963870386419859607),(151,140204713058463),(155,1261089810957910024),(157,8781695141206379774087),(166,14429692057),(168,1139537162985078871),(169,18445188565120529758305334745335291919),(170,5192928284426431534807938820079664),(176,77078356138419626764943519),(177,140754468626620),(180,4685909891716514758664),(181,1585335794821341201),(182,708130115659372115451963482134),(188,3579060207452061884447),(192,76470978287233507569860753),(198,86441664383096057816621070),(200,8228094621026117386380),(203,126454105686070),(204,122060220391577),(205,1441187618577842207),(206,17181843657),(209,4503148070054836992469201363058833),(212,17613609744135224044321812649938690054),(217,14093884482798926438455),(218,869283245211238424),(229,13208904641869636984870),(233,1153061709319897236),(234,1896075923242672166),(240,139103724904596),(241,589390163151691444604630527284091581497385),(245,1153060608935682252),(246,1441221704109490207),(247,94569275629700),(251,8032705751221024315005589015511069),(253,21103644591356310488466182758950354988),(257,2029580170367011687011187653406955666550235159),(258,15237582615368918556697),(259,1416251146015577951320248078331387962582048788),(260,4706090994732311217006447044239389),(261,122113314269300151913250857),(264,17614238568165740544017971682778382365),(266,123158255108150),(267,819750800968704134),(268,1035927981531660455),(269,1035923583082487942),(271,53198639737299335484866695),(273,815204864639705113),(274,3579091739246523285552),(275,4685968444011913281567),(277,127007553298580),(279,3579091732646768853000),(282,12987016795678822875185),(283,1720444882482896927),(287,8043721778971679006760),(289,307041168527758110209454997532),(295,12950091770787864870978),(297,102266259734690),(299,11807303351597028188180),(300,1144046262788169902),(302,1396151622303997977),(305,8560329695528098078856),(307,837769598330101906),(309,38386973864500975047729177),(310,864795044384989340),(312,1008928926440464542),(313,1657456611449176144),(315,34155733495842075348271145),(316,210015244132399),(317,71939277553794800009076881),(318,1139543210299031639),(319,9297807599670038765609),(320,42540468506039465706454319962960617545),(323,2398355982998929981462),(326,284510456374389121731173684360022534103182),(329,9371927889075674161278),(333,1148557009375322271),(334,1441187618913361937),(341,633901771793504325789705044113),(342,8620303887436636415292257262182408),(345,154487894032464),(351,257517825001475639486164705288),(352,1080969475564830864),(353,1144037465621446814),(354,633902378470167539337812926622),(355,309519165997544756919495245870),(357,137454121574547),(358,1144052860663316666),(360,3210012722240606617608),(362,4685968444013859700798),(368,1072087508416986776079123554312),(369,1441220604597764125),(374,99517076930584),(376,633902378470253114877692625053),(377,15033172022),(393,105785658223679725256687646),(394,42540468506031606729310577847688413342),(397,2292152471877090238220027570757657),(398,594257162724064806676216750104),(399,756683909819277361),(400,71115989949248703876587916558055432221),(401,77380661420845722727334094),(402,2555846082063747991168796903096350),(403,1585320401323089951),(404,77075699505508196780597405),(406,1000293939306801620495058313269),(415,11363433064927097757716),(416,11275313192),(417,130305551278212),(418,8620653027632115096630856232804360),(421,1080956279209861169),(422,1153060609606697160),(430,9298023808193663434908),(433,17114734793),(440,62870046294216368882516103),(444,2292152471877090215695431558701077),(445,1148524020670759074),(446,38386973832966430800666649),(447,99517077045288),(448,3416349),(449,711652309847171095),(450,255046176679795866753950859272),(451,77380661434357071029395637),(452,1148522920622260386),(453,1148522919883980959),(455,1445725306757038142),(458,864796144030818462),(459,5152281742740121736583994464714894),(465,77078355917730050817228956),(469,140754603188397),(470,111225344864159681416273961),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(480,16107044917),(481,1459221259950268420),(485,112163609419908),(488,1612350795918467145),(490,631425892784452860511542124566),(493,1153061709319905485),(494,262474119257666047147497807878),(495,1585335794821480477),(505,963883583378350214),(506,1035941177416278150),(507,70126184003803232857030790),(511,2695489),(514,99135754491495030840434713),(517,131954348261430),(518,77380587588829582989009056),(526,15053020595190753755202),(528,128455710593099385316646937),(531,12214255669),(532,986377388634980484),(533,16980517096),(534,119860593524899),(538,819741999438700567),(546,131957301543053),(548,1072087508490764745174706987016),(550,13577312604388730724400),(555,1261055726500126740),(556,33249297426092078395867158),(567,32156849829845669214598772023220833537783253606404),(570,122113314206249757130080309),(572,1585320401457242129),(575,3579091732646768836616),(603,1035946125218201747),(612,188022797295683),(616,16980517065),(617,123157449801782),(618,554664542999747723825853546654),(624,1010193228122421061514877747227),(627,194065480204308),(629,1035949974515990728),(630,548917),(631,8523413693780588937384),(640,2515281262251981717995589676318748),(650,1076480171736342663),(654,1337604827618181168),(673,13208364209366676987945),(675,1482899),(679,15435874357),(691,631425893449107672496678011039),(692,9445881507353287975057),(694,131957301747884),(701,4685968447862754230310),(703,108202919607636518030991401),(707,140752589553759),(708,31133566412661804285370376),(709,1441187618913329169),(710,1013428127618293917),(737,137452779569315),(738,38387564200831634563891248),(739,1265568125979009046),(740,4685909891716514758676),(743,279807395833728110513388732462),(745,262474421489161483201370275844),(746,6641544022998964535348),(749,1144034165945630846),(750,13429788191944442740780),(752,77380587593335930254500013),(755,131957301805228),(756,132506788347957),(759,279808000370424893023302664236),(760,3579091732649453518896),(763,14362320982),(764,119688342114800850189107244),(765,1071983719337238711),(767,345766932328836146454681658844254324269192),(768,1085495069048594558),(769,8892407130847169839230),(770,89070240841860),(772,31435023117833409453522952),(777,1144046262788341934),(778,1080995317645164718),(779,1144046262788145326),(780,1144045712428351662),(782,1720444884026400823),(786,34156213156237184156172336),(789,594281344819665938696702656648),(794,14631420108),(795,5152328797761643523430703074508974),(797,2213847999418284015624),(798,1589840494832894014),(801,140754468864179),(803,139104395993248),(815,31435871731111196889497625),(816,1144046262788087982),(819,176473294159880),(821,1153045214363123871),(826,1761476),(831,1040449725516660871),(832,9482775003198496850098),(833,139654889193525),(846,1148557009173881022),(851,77380587588828483477487769),(852,1148541613997826208),(857,76473413446610668924190877),(863,65894390187793823386845316),(865,257509664014224383754369138696),(866,34154847844943360432480276),(867,1153060609002537133),(868,10268180532),(870,1823994134176776196),(871,1842008532686258180),(872,3514711),(873,14430011540),(874,2398346971949840908296),(875,1261055728110739476),(876,2398346971949840908308),(877,11843318661460032880688),(878,22065294554938933353062422),(879,1261048030589820950),(880,138551887700040),(881,62871706577752443885592712),(882,1261037035473543173),(883,1382790498151249048521751127997607798269591556),(888,3514649),(889,3547417),(890,3350811),(891,140204713017532),(892,3547421),(893,3383583),(895,3547423),(896,31435023117833409453539336),(897,6567757048903082606739),(898,1794244),(899,4685896380920115945497),(900,247718871904206868),(903,89464347903039054343880729),(904,3481897),(905,3800421132487614603286),(906,3547433),(907,138551350526005),(908,1010265461698437987236542169117),(909,1783483730447679532),(910,14093884491596093415511),(911,14905446628856040898589),(912,1842030525603495980),(914,3579091736498750930966),(916,3547445),(917,89464679944432381115809817),(918,314474553079809160784839688240),(921,3547447),(923,756685010740740136),(929,3547457),(930,3468379728163981434902),(931,122113314206249757130022941),(933,38387564200847577482453033),(934,963862685005815845),(936,3468379729265103708185),(938,13209454081026391023695),(939,309519165702320285048851537928),(940,3481929),(941,1481740908562669641),(943,3318111),(944,14942340130748496445506),(945,14610298737421724516418),(946,80273342496868),(947,900800198816596040),(948,864771401797632064),(949,1134987379439861884),(950,1072087508490773752373961760776),(951,103367843513964111937658905),(952,138003609215111),(954,2810167),(956,1143994578694602878),(957,1396172513696210991),(958,210560839303228),(960,1080944183911415920),(961,963850593599782998),(966,7379409246058533036055),(967,819735405523927094),(969,3416421),(970,18777455051249496808386898365258080264),(971,3449191),(973,3481959),(976,131948442361897),(978,53171412006152339592386521244270780445),(979,572010483352567839),(980,1035908187637710950),(981,1589827299619561545),(982,311994441502579288907440308268),(984,4169450589554852831249),(985,3481969),(986,9445818456959444705440),(989,1008886589873487968),(990,8855301925678172479529),(991,810728206269186100),(992,657604719426961424),(993,3121473),(994,9445872500153496641716),(995,4685981960310971154480),(996,1794248),(1004,26296534901074886576562205),(1009,77380661420846272550281435),(1010,1265568126448885833),(1022,4685981958661636341798),(1028,14429888665),(1035,38387195238940657437827097),(1045,122060489285782),(1046,1441220604597878813),(1056,1585335794821365789),(1063,711649014467035166),(1072,70126220951341722898841734),(1074,4685909891719199383574),(1076,13577880060690827116624),(1078,16108069005),(1081,1134992872366907445),(1082,16845930644),(1084,4685909891719199383577),(1086,981897982156111924),(1088,62870599741582824055120008),(1090,140752589545632),(1093,1860034479222349855),(1094,1616862092798517342),(1096,140203907621071),(1098,13208440776058034642985),(1104,3800421132488084480022),(1111,115462412763268),(1118,210560637919254),(1125,69517404073944176476626992),(1138,1661884893657489481),(1142,77380587593311188155621533),(1143,69824827285535),(1150,26296534932597334048186376),(1155,1148541615004549255),(1157,1335349),(1159,1153060609606942924),(1161,140754468864148),(1163,122060489285767),(1164,9371954918370355814558),(1166,756688860038086696),(1168,111225787599526599590420497),(1170,8486403092793753395252),(1176,9335137999112780685444),(1191,4685896368825488039984),(1197,1445725306958438494),(1202,22065294554938933353062420),(1207,4685896380920317272089),(1209,4685981958111478079561),(1211,4685981958111276752969),(1215,1441187618913443871),(1216,1540287703718486089),(1217,1720444884228038750),(1218,3579091739243838603272),(1219,118210990350469),(1220,3468379737509561810952),(1221,31133418915280303409061913),(1222,108202661339699891323461673),(1223,1148536116574019785),(1224,3383639),(1225,2810185),(1227,3383607),(1228,2547993),(1229,1080983771162443888),(1230,279253415144636436),(1231,981897982156275909),(1232,3416445),(1233,3121505),(1234,3449113),(1235,16912449589),(1236,1720444884228038718),(1237,1153061708313116883),(1238,11274723368),(1239,14094532808),(1240,1265559328744988697),(1241,423386195406536724),(1242,14647012053542475210756),(1243,3468379739158829252625),(1244,188574767759422),(1245,623959260669496639676618186772),(1246,140754468380829),(1247,140754468831380),(1248,31435871731111196889522201),(1249,140754603188460),(1250,140202162249881),(1251,3383679),(1252,1013428127148531847),(1253,10330568524684251570193),(1254,1013428127551529110),(1255,115462211281029),(1256,8301940165559205372040),(1257,17114833132),(1258,1062948476562669620),(1259,141304223498304),(1260,141295566454848),(1262,31435871731112846156963865),(1263,141304357945408),(1264,141295700901952),(1265,314470926191642825358326612016),(1266,17114833084),(1267,3137895),(1268,140202431144134),(1269,38387453493357689371549721),(1270,16175079593),(1271,17114833128),(1272,8264708866751494619208),(1273,31133566520765789206003734),(1274,163279154626568),(1276,3514721),(1277,3579082725450198777904),(1278,176478126587984),(1279,34155880939183128199897108),(1280,1040449725517078678),(1281,4295295000),(1282,1013428127752511638),(1283,1144019871287582878),(1284,14094541001),(1285,10268082216),(1286,31433842382079911780335624),(1287,1153061707440644304),(1288,11437274089914821238809),(1289,1720444882952658999),(1290,188570606731312),(1291,140204712927420),(1292,2629943),(1293,631419243840446821342454792354),(1294,84122639171612),(1295,13758963860),(1296,1153054010859135136),(1297,139104999669869),(1298,756688860037414952),(1299,1013428127752904902),(1300,1035941177416278159),(1301,80273342496893),(1302,1143996227424518168),(1303,226505905651792),(1304,262470492037476332793191841836),(1305,896315842521899142),(1306,1761428),(1307,900803498021822473),(1308,9445872479810987868322),(1310,1044947826982305928),(1311,3416373),(1312,1153045213558087833),(1313,968389382095757447),(1314,3137857),(1315,103367843486942513972305945),(1316,3383655),(1317,139648245415976),(1318,1153061709319487599),(1319,1445725306958438462),(1320,4685909891718528049172),(1321,436900847076171798),(1322,1040455772629491847),(1323,5192925800084905699333856818634913),(1324,752170961121763376),(1325,3210026236890128506905),(1326,13422796872),(1327,227052842434582),(1328,13422362677),(1329,13423247432),(1330,14362001461),(1331,111225344864159682557190192),(1332,1040455223679312073),(1333,118210789040275),(1334,9371909852130196578344),(1335,1153045214564835529),(1336,12080619572),(1337,14430027926),(1338,4169256928722689531942),(1339,900799093062967305),(1340,3579082725450198794288),(1341,14899929238),(1342,9297978754048064987190),(1343,9445881521098324426911),(1344,10201571352),(1345,16912678936),(1346,12618036868861837647879),(1347,6641530511650326749316),(1348,3624304664),(1349,314470321470415540720478142508),(1350,138548666081304),(1351,1148557009375469775),(1352,1720497661725384759),(1353,1153045214564819145),(1354,12618144960200965808201),(1355,1396185707835744294),(1356,9408663734191356371094),(1357,1860056471602651206),(1358,571992890830938150),(1359,227055460081734),(1360,1761301),(1361,123155570794592),(1362,5152286701149998147341654684778638),(1363,140754468610253),(1364,34156213174255431560069158),(1365,4685765758938132037661),(1366,10200981528),(1367,10201071640),(1368,3449161),(1369,3210012722241009295368),(1370,3210026233039891406868),(1371,31435650392705809278091272),(1372,31435650401713008532832264),(1373,1153061709319880926),(1374,571992890495336470),(1375,3137847),(1376,2150098845719447346883892655210500),(1377,8486511133003174191143),(1378,572008834085085232),(1379,1139514621721690274),(1380,3449129),(1382,1139532766213562525),(1383,1441221704109449264),(1384,4868332964281059952614886513688712),(1385,1139514621251829917),(1386,194072325898302),(1387,64987511328579827870072894),(1389,12886155328),(1390,572008834085085222),(1391,1139534965237235890),(1392,3579091739246523301948),(1393,1585329197751697481),(1394,8855473082259450224692),(1395,118211594215559),(1396,15033639008),(1398,3514697),(1399,2292169806059954773563903186337800),(1400,38387564205356127059689510),(1401,279803768023161519357078847496),(1402,2548009),(1403,1286291),(1404,314470925970277389024216006687),(1405,139104328884372),(1406,1787965337157812228),(1407,963839047318216790),(1408,1153045213423935648),(1409,1441220604597878837),(1410,118211593429015),(1411,176475777458198),(1412,1261030437330010129),(1413,99135643779503741924089881),(1414,1002816059322052934992117514246),(1415,17046683773),(1417,99136086609449551411879961),(1418,2287643984011888607240),(1419,99136086640987943144570948),(1420,1148555359906676799),(1421,812120101642940573180854870041),(1422,31132238211059700178690070),(1423,936859236700397701),(1424,851279847053607069),(1425,72541747719780215866728457),(1426,34156213174255431157792848),(1427,34156139369260889183748144),(1428,13023869734385554604100),(1429,141295700901988),(1430,141304357945456),(1431,141295700902000),(1432,15827774833589406449732),(1433,2695449),(1434,138551350829120),(1435,9445746393866908729503),(1436,9445818456958974943392),(1437,16913006656),(1438,16912924726),(1439,2398355979149095649288),(1440,756683907134595081),(1441,34155733401264832295149588),(1442,3579082725447514095624),(1443,77682892794679637919211686),(1444,93695551328666361425813529),(1445,1076488417469587590),(1447,11437553313091718209561),(1448,15436062822),(1449,11437553330685716389913),(1450,1585320401457192977),(1451,2629913),(1452,1153045214363574432),(1453,153941762547737),(1454,9933234309),(1455,9445746389468392456351),(1456,1153061709319880894),(1457,117660696887350),(1458,117653516058678),(1459,1400723392323633200),(1460,1261048031395127301),(1461,105557411676184),(1462,17181843687),(1463,71937838568131166416920721),(1464,1396185707835744278),(1465,1044962122310688903),(1466,16845996232),(1467,1148541614467629206),(1468,89464680079540369936924708),(1469,314470925933311835585707712529),(1470,8560329696077853819015),(1471,1148541614467727510),(1472,1153060606251073668),(1473,111225344864159680946511889),(1474,111225861386506744800010288),(1475,1080943079768596521),(1476,7084369427269700354071),(1477,11437373174605322436639),(1478,8855121781692070961176),(1479,77078356138405333248000157),(1480,9298239956233342033961),(1481,77380661380303427791585442),(1482,1144046262788145329),(1483,572004985794330655),(1484,9297978755151536250903),(1485,77380661294708645384437919),(1486,1153054010859307215),(1487,13208440776058035019846),(1488,17114734823),(1489,9445872513900076703954),(1490,175934544551984),(1491,99136086640987943144554504),(1492,626473226597484326493185523860),(1493,1153061709319749822),(1494,1035950524204638342),(1495,14942159953224739758086),(1496,1153060606251016341),(1497,1139548160853377249),(1498,1720444883154198590),(1499,123314603042287727034376258),(1500,111225344864159682825683021),(1501,138003139313814),(1502,1884387),(1503,122408425186410819356295234),(1504,1261030437598470149),(1505,8523301086194899755143),(1506,1013429776953188487),(1507,1069618581506773910340428619824),(1508,1441214007528095785),(1509,1657386792460812336),(1510,1544804497015447583),(1511,3023129),(1512,215421213909605466986906886161),(1513,14094344349),(1514,1396149973036507155),(1515,1585336894333083677),(1516,9445881522746920779935),(1517,77380661434342775028744222),(1518,9445872475962495828130),(1519,14429888669),(1520,1261123346062557192),(1521,67798091991572551582523688412303081520),(1522,127008492937417),(1523,968389382498754719),(1524,633902378359536630985406341254),(1525,14094344325),(1526,13208337187766832390185),(1527,14093884489946423025695),(1528,1265545583842869270),(1529,6004187514351650867525729707696164),(1530,1153060606586691772),(1531,981897982156210240),(1532,8560226109437932347527),(1533,33249260523574189116170278),(1534,9297915671219567656989),(1535,62871559003799854209179781),(1536,111225344855152483302244369),(1537,1860056469454905366),(1538,1396149973036556313),(1539,3137817),(1540,77380661434355418943291554),(1541,1134987379439861861),(1542,812122821762991257833175326725),(1544,8486470663288422318214),(1545,626461136084909589234153734276),(1546,1148557009375576286),(1547,9445881522747390484639),(1548,1148557009375445182),(1549,14093884491596093440062),(1550,9445872513900076482761),(1551,70126220951332925597876358),(1552,1153054010859184287),(1554,210015244607582),(1556,175934544551998),(1557,175934679785537),(1558,99135754491495030974652441),(1559,1860180168674123855),(1560,8892375589155761168519),(1562,108312969494662),(1563,115457101755155197662339103),(1564,119860593524836),(1565,89464348029139843910148101),(1566,127008023060630),(1567,34156213156237184021954608),(1568,108313439436965),(1570,9297974246605583335548),(1571,10367538570177045381128),(1572,31433842382078812268691464),(1573,7932955736241568268447),(1574,6752265023136403062824),(1575,1396163717401862169),(1576,9445872486409399926916),(1577,140204713058492),(1578,815243901531111464),(1580,1153060608935600328),(1581,981902380337037398),(1582,1540278906014343187),(1583,31434469665959508711882760),(1584,140204712665245),(1585,968389382095954055),(1586,12618036865012607426579),(1587,14093884489946423287870),(1588,1860056471401144375),(1589,1589840493758914615),(1590,2398355985746165399560),(1591,1261055727171215367),(1592,4685968442362645954608),(1593,1860034479021023257),(1594,8560329699926614810820),(1595,227053312335894),(1596,235851754471504),(1597,227054990180374),(1598,31435023117832309941911560),(1599,140754468503740),(1600,999917328870793417),(1601,4295409717),(1602,1544804498760589406),(1603,14430085321),(1604,197370860912702),(1605,118210789040263),(1606,563003285842878486),(1607,7084364923670072860695),(1608,1540278906014588953),(1609,9445872513896787853474),(1610,15235391689),(1611,76472860030788104652841012),(1612,1720453),(1613,10330568524685056909337),(1614,65894242622850078675615876),(1615,34155991763780352061521928),(1616,12655038445049581412407),(1617,8301899612812734611484),(1618,1153054010859307209),(1619,1080990367828746281),(1620,13490167941),(1621,1261030437329993745),(1622,1080990367829262441),(1623,303566435420301727351683638885278209376392),(1624,1153054010858741905),(1625,1396149423549374502),(1626,16980443361),(1627,14130701413602044862537),(1628,84628017435285879810891796),(1629,1153060608667033757),(1630,1148557008368713906),(1631,9445881514501254660255),(1632,9445881516149314142367),(1633,1153060609002479789),(1634,1540282755445891091),(1635,631425892784452852816168804374),(1636,1761413),(1637,548888),(1638,3468379737509561810964),(1639,197366028484630),(1640,118211594543254),(1641,3468379737512246435871),(1642,140204712902846),(1643,17181761737),(1644,945865335302799494),(1645,1396163716931960851),(1646,89464348029149190027550728),(1647,292768064666525718),(1648,1441187619047546897),(1649,1040449725181534344),(1650,1612420065218322502),(1651,106397573658627413568462856),(1652,1153045214564442269),(1653,17114661089),(1654,589329584920166268654061821960),(1655,9408884439712303276198),(1656,77380661434351573269758111),(1657,4685864846374794895368),(1658,132506252460240),(1659,3800421132487614603289),(1660,1013431975439212689),(1661,15571099841),(1662,7010555477762455486575),(1663,1396185707164459033),(1664,16175136993),(1665,1540353673946251286),(1666,14899929286),(1667,122060220809351),(1668,14899929223),(1669,140204713033950),(1670,2547999),(1671,435580207154399965940830382033066233602094),(1672,628946084066479763374172848263),(1673,479170744036687511012086748975743252226077),(1674,9408875428115404546150),(1675,1013429776952729733),(1676,77380661434336727245512800),(1677,122113314174702019078856733),(1678,193520556818509),(1679,6198813155830516449320),(1680,252559716987521837668862312452),(1681,1008926177124515936),(1682,262470492037476332790507159556),(1683,122113314174702019414515753),(1684,99135754568063921825587268),(1685,140754468831411),(1686,119687567288493311217205314),(1687,292766964819157014),(1688,13490135173),(1689,1071984270166999175),(1690,17613609726801645310645872814238875652),(1691,1585329197751574557),(1692,1860034478551121945),(1693,89464347790445215167488017),(1694,123625283051928447866822660),(1695,4685864843627626627103),(1696,4685864843627626627097),(1697,38386973832966430800666646),(1698,17614096554156082120668585983862038572),(1699,15089914069593136472110),(1700,1860043277261791305),(1701,11806425149670295044137),(1702,1585320400316342301),(1703,2109531547004919005512493795811336),(1704,1010265462141191375150966882370),(1705,15089828501747556081668),(1707,8892168410377017901201),(1708,14905541226988472623148),(1709,1860056472676524126),(1710,13577312602189103489072),(1711,1441187617906696221),(1712,1012738319093439244299231444996),(1713,1441187618577834025),(1714,168797668150216573936684183444274720972806),(1715,7379517332449589927959),(1716,122113314206249757130063927),(1717,11363487112520941248532),(1718,59847953106111429574983815),(1719,123615875086324775648419849),(1721,11806335077677747380245),(1722,111225344855152482161532969),(1723,14905446628856175190060),(1724,15089733919008555704326),(1725,1135026966690889852),(1726,62569327548896197049720968),(1727,15680241429891399876656),(1728,981897982156013608),(1729,9334863232799689334808),(1730,314467903397401870129397424169),(1731,14905446628856040955950),(1732,6198808639032118452264),(1733,17614096554156082120668585984063365149),(1734,628943056955173708860022513686),(1735,20771337592410081520240230993746051116),(1736,3210026235790281138201),(1737,65894242622850079749456006),(1738,633902378470176560832933511326),(1740,13208364209366677250121),(1741,77379554395491928366112820),(1742,12282257460),(1743,69823804974946434319433862),(1744,76775645027646455489609894),(1745,1927610467087081566),(1746,8892375605650314879142),(1748,3023169),(1749,2150098845719558013830938960642052),(1750,4169428084752130891798),(1751,202864257908784),(1752,34154847921516098097430545),(1753,1441214007528112175),(1754,2150098845719558013830939430526982),(1755,633897843965308308550574800926),(1757,34154847921514998585786385),(1758,6752310067929776644246),(1759,1153054010859167904),(1760,1153061707440185501),(1761,1253440),(1762,1441214007528112145),(1763,279807093712908628154984661040),(1764,29233489743258859057703015209929316687933861994518),(1765,4169401061503622692881),(1766,9445881522747994398879),(1767,115457101755155197461012511),(1768,9445872513895646904477),(1769,71939646596776401702412310),(1770,7084401003601631404188),(1771,1153061709319626942),(1772,128452537793668148296753200),(1773,3579060207449779937300),(1774,626473226597452801295793930388),(1775,12952453172),(1776,1441255792191217705),(1777,1085494517682479270),(1778,8560329705973257265287),(1780,1139543209761308724),(1781,594280739471172763566899650624),(1782,981897982156275784),(1783,9445872508947844579485),(1784,1080990361453142057),(1786,68010121075103512023670824),(1787,139104060399804),(1788,1153053461505245256),(1789,131951663906870),(1791,77380661434356521609183406),(1794,98966314680372),(1795,1153045213558153375),(1796,31433842382078812268691473),(1797,11474446833129337110590),(1799,423386198627786759),(1800,77078356052839135525126174),(1801,1153060609606942929),(1802,1153045213624901785),(1803,7084410015749225414812),(1804,34155733495842073737371668),(1807,9445881510652762808527),(1808,1261048029516038161),(1809,38387564200843729393082399),(1811,1130507972356915350),(1812,13154689157),(1813,154485075001366),(1814,19647332181198187853430801),(1817,8194407950801318875095517500932140),(1818,1445703313302937625),(1821,11843201538727361036295),(1822,16980517095),(1823,15089945617330784911409),(1824,139650057355365),(1825,17047126142),(1826,80273342496821),(1827,15033172021),(1828,1474723),(1829,17046683701),(1830,423386195406520339),(1831,16107602032),(1832,1540300898059345987),(1833,122113314269304002955452469),(1834,67103020796430335752716433),(1836,7748443244663047078020),(1837,76472897005335547806449816),(1839,628946084029563747881694118054),(1840,122113314269304002955452476),(1841,1860056471602651158),(1842,114912388489348),(1844,1441187619047596049),(1845,10469416988),(1847,1153048509474734120),(1848,1153048513233027144),(1854,12618144956902162227225),(1858,131954817966121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742999 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2418a8dcd17b9 0x195c1d5890f0cda 0x218c45a831585fa 0xf41cd84c500c2) (w 0x21dc18a893680c3 0x9f41cd84c500c2 0x2552030c151007a 0xf4030887f062a)) (q (w 0x9f41cd8151098a 0x9f41408e7080c3 0x393a140c65702a2 0xc7c0aa431584ee) (w 0x55618a88b10902 0x228c45f89ff1bf1 0x140c1b881551256 0xedc1d18bab1b2a))) (q (q (w 0x39407181470292 0x108c19580c701b2 0x19b40e9834d088a 0x270c1d5890f1c26) (w 0xc2413e839b098a 0x195c0a886550b32 0x38c6ea41558502 0xeac33681d302aa)) (q (w 0xc2413e839b0cae 0xa06071891282ab 0x18418481551c85 0x26f4140803c80c3) (w 0xc5602d882482ab 0x332c32888c9117e 0xcd413b43498262 0x24ac462834f906a)))) (q (q (q (w 0xd26727850b0692 0x226c2408c6b0aa9 0xc0c1a48e6f1162 0x54413e8155007a) (w 0xdfa1a4c0610a16 0x15543c289911cfa 0x39bc45882ed0902 0x350446c42ed8a16)) (q (w 0x80c0b4437f9016 0x16c3fc420380d2 0x202c40c8811102a 0x238c02d8826877b) (w 0xa8c1bf8d4111be 0x80c499405b8186 0x16e06183bd00b6 0xd2418482fd05da))) (q (q (w 0x9f40aa80610aea 0x3fc59f415582a2 0x1a4269820386d6 0xa8c738803d101e) (w 0x252455188a712a2 0x9f40a8806102aa 0x2544151820282ab 0x203c26988a700d2)) (q (w 0x24a44aa8ae9007a 0x55434b827d02a2 0x3fc377813c85db 0xd1602d88eb068a) (w 0xd2645a836b1135 0x130c32086491bb9 0xdfe075835717a6 0x22d444d80ff02d1))))) (q (q (q (q (w 0xef440e4169868a 0x226a1a2c0c31002 0x2c8c45a8a6d04d6 0x13141a2816900d2) (w 0x228c02d893682d3 0xf41bf82fd02d2 0x16e34b81510aea 0x278c1b586511511)) (q (w 0x4c432980350bd6 0x278a0b4c4810a16 0xd446f85eb06d6 0x12040b486530606) (w 0xdfc727850b0c8a 0xa8c727416981ae 0x2caa0b4c37f02d2 0xdfc0b4826b9c82))) (q (q (w 0xd3a0b4c6970cc6 0x239a1a2c50b0ca2 0x20ec32983030412 0xc544664209868a) (w 0x9ac10488c51192 0x1a5c3318e8502d2 0x22620b4c1311996 0x5440b48209935a)) (q (w 0x9f4176805b0612 0x16c1848a6302aa 0x16e13e815505da 0x55602d86af15b5) (w 0x15543c28c8f1cc5 0x12040aa803d100e 0x278447888ff0a16 0x16c0a886630d5e)))) (q (q (q (w 0x240c678884a82ab 0x132c73185030a1a 0x3fc09e86e91322 0x201c03482fd11a6) (w 0xc1444e88f110de 0x5440aa805b007a 0xf20aac05b1b86 0x55447a8305061a)) (q (w 0x16e0a8805b1c7a 0x2db45d886a70079 0x54426286ad03c2 0x2fd42f3415180b6) (w 0x25b4240827282ab 0x786327897082d3 0x335a135c65112b1 0x9ce5f285fb0d0a))) (q (q (w 0xa8c49785bb1159 0x16644b68bcb02d2 0x9f6522867882d3 0x257a176c1f31a69) (w 0xd1632883158c9e 0xd3e4a986b712f1 0x23f21dec5230ac5 0x16a4311444586d2)) (q (w 0x1284709444f8b9a 0x11462b086590f92 0x114e0ed81dd0c95 0x752244c51f08a1) (w 0x39620eac7cd03e2 0x2ef2269c4af1992 0x149464044e58b06 0x12ae55384aa8a47)))))) (q (q (q (q (q (w 0x15be28785f30cf9 0x160e092811d0765 0x5e09e80170271 0xf6610083d90cbd) (w 0x1b3a2e8c36b19bd 0x265c4d28bd5002e 0x2e2a2fac7390e7a 0xcc01b818d1a1a)) (q (w 0x4f405285548067 0x3fc63986e90f0a 0x5c4da813c806f 0x1ccc3798bd505d6) (w 0x142420e816b0f22 0xa5438d8721006e 0xe841d2833b0662 0xde71a80ff191a))) (q (q (w 0x155c6ae84df0649 0x13cc20e40a58aaa 0x1c843d185dc852b 0x177623e8bb889e7) (w 0x1e9a2fdc3350f4d 0x147411945fd866e 0x4f228ec2a100ce 0x10ec31b461f8b8e)) (q (w 0x171c09c462f883e 0x229231bc0cf0b8f 0x7742c946798446 0x21ec1f386a783b2) (w 0x1b2e35b8b6c8d83 0x1efa376c64f1125 0x242c3df46fd9c8a 0x1c0088a2a8e6b)))) (q (q (q (w 0x12bc229474f801a 0x19443df477f8cae 0x4400680070612 0x1a5c6ff47879106) (w 0x1ffa376c6ed0f33 0xa8c39b47a38f0e 0xf4c24087248fff 0x764006886091ab)) (q (w 0x93c28d486183ba 0x14dc29c8398849f 0x94412583e109ba 0xeb43b687b88733) (w 0xc921d6c0690546 0x27946cc889309f2 0x137c19583691492 0x30fc1d383a50f5e))) (q (q (w 0x22244388a670c4a 0x1c00887650902 0xc4a28dc673001a 0xc4e1b48d770ebe) (w 0x279444984f91b1d 0x137c18983a10656 0x27e46cc8ae30aaa 0x21c43d787b71492)) (q (w 0x443b284811112 0xc4e339800d000e 0x224c3cc8c2b0ded 0xa5c18986210b9a) (w 0x186c125851b053e 0x443d487650902 0xc92189c00d000e 0x2b8c2aa84df04ba))))) (q (q (q (q (w 0x1ecc4fc8d990bba 0x1cfc3a089971492 0x19cc2f383130e72 0x1854309841f088e) (w 0x91c2da87650f52 0x92c00680070022 0x218c30d888910e2 0x16643d18481075a)) (q (w 0x279c2b743138bd6 0x1f3c4d4432587a2 0xc1c43343d186d6 0x10dc26f8d0f088f) (w 0x1d0c4fc8ae30aaa 0x18844d487d30fa2 0x222443883d10f66 0x17b41d6886306d6))) (q (q (w 0xeb62d087a30902 0xeb21e8cdaf14cd 0x17b41e88297064a 0x1e3a192c5a106d6) (w 0x4400680070602 0x2c4c1ff83a4875b 0x1dfc44b43ff8546 0x1ffc1e844378f06)) (q (w 0xc943c7830109bf 0x3400380110b42 0x218466387a8864b 0x305c3c7831301fe) (w 0x225c42186971a16 0x44262850b0a1a 0x1e8c1fc800d000e 0x1c00884370a06)))) (q (q (q (w 0x17b41924313801a 0x4400387a90626 0xffc39b4313801a 0x16442cb85b5079a) (w 0x76400680070022 0x137a192c7a303ba 0x1c00885990b6a 0x27bc33043ff801a)) (q (w 0xc942f583ff0d4e 0xc4e125861b0626 0xffc33e89ef112d 0x1e0a21bc3250bd6) (w 0x225c4c084df8efe 0x271c21b87a91836 0xc4c2aa87851322 0x120400680070022))) (q (q (w 0xc1c3ff83a48627 0x219c00680070022 0x224c3c887431606 0xeb443144378626) (w 0x265c62783d30636 0x224c3d18b030e72 0x2d6c51a451b8626 0x269428d878314f6)) (q (w 0x15542818b030e7a 0x224c3d184370902 0x3400880070626 0x15be4ee87368a37) (w 0x28d43c7830710f6 0x146c433801505fa 0x10dc57184fd0b42 0x1c18988930f46))))))) (q (q (q (q (q (q (w 0x198200ac00d0022 0x1a9c32a84af0d02 0xc942f583ff10c2 0x76c30d8015110e) (w 0x561fc824b03ba 0x76c01a86810ca9 0x219a189c4af03ba 0x16d439b864f0446)) (q (w 0x1e8c00680070022 0x1a9c1898660864b 0xc4e12581dd006a 0x225c1b581e3178d) (w 0xa8c111877f0f7e 0xc9439b87651126 0x186c18985990b6a 0x222400680070022))) (q (q (w 0x78e26288870f46 0xdbc3c78c4b1085 0x1c0ed801106d6 0xc4e1af81d9001a) (w 0x78e00a848103c5 0x7405980fd0005 0x4f4571816f06f2 0x1bbc3c583a7027e)) (q (w 0x1a415182ad0e7e 0x367c2cc87370eca 0x221c0f1887b10c2 0x76400680070022) (w 0x1e8c1fc887103ba 0xc1c2b7878e8167 0x34003801105fa 0x168432787a310ce)))) (q (q (q (w 0x25cc44b87991126 0x15d430d801506be 0x225a0b7c24b0166 0x5bc3c183130dda) (w 0xd7c0068011000e 0x2cc2ba861b002a 0xc9622381e38496 0x1e443dc8ce70149)) (q (w 0x1a415182e10eba 0x21c41b483250e6e 0x16843d184811112 0x5bc3c183130166) (w 0x540068011000e 0x5417e878e802b 0x1c00881e310ce 0x21a42cb4015801a))) (q (q (w 0x1abc1a88bf4814b 0x5be3a788928167 0x13ac22984250599 0x1cd20f1c4af04a2) (w 0x340038011060a 0x5600a886f05c3 0x218a192c5ed044d 0xffe1118379860e)) (q (w 0x1e3c39b82a31a81 0x27bc44b82fd060e 0x10de0068011000e 0x1c3400f87930ae5) (w 0x7a41518c3b1892 0x21dc2dd873700ba 0x1c0088765002a 0x219c1ff8437001a))))) (q (q (q (q (w 0x7e3a788931216 0x219c00f830510dd 0x1d045d2401f9216 0x5c44b86f10dee) (w 0x1e3a0f4c0ff0406 0x17415181e91b3a 0x7c2e583ff059e 0x1c00883050ed2)) (q (w 0x224a0f4c379001a 0x443b281e90b9a 0x7e00f800d000e 0x1bf20f4c2a31891) (w 0x340038011003e 0x16cc01e86c0803f 0x8f404087c08407 0x1c008828f054e))) (q (q (w 0x75e0ec81d7001a 0xde61738a190749 0xd7c1b58799112d 0x16ec0eb43ff8496) (w 0x5443b82a310c6 0x1b02223c37903af 0x21dc2d98203086e 0x2f8a21bc131002a)) (q (w 0x22244388bb50bda 0x14ec1cc83228a37 0x225c34b86570f32 0x1b3c42187830a36) (w 0x3fc07d89c70f66 0x1cfc07880f301ee 0xffc1d284470e72 0x5443b88710496)))) (q (q (q (w 0x1ea40eb861b003e 0xb843b4816f086e 0x3ee00680070022 0x2224438846f08ad) (w 0x1cf44d287391322 0x213c26f874113f2 0x4430d87990722 0x198c125800d000e)) (q (w 0x26a444b4399886e 0x10dc3d4801f0732 0x271c07d878f02de 0x1da40eb83a50e72) (w 0xb8400680070022 0x27c32085c2803f 0x2c405784bd011a 0x11c44108055035a))) (q (q (w 0x31c0678d4f0f82 0x142c10380e10c4a 0xc4c2f6887b0252 0x225c3df8737057a) (w 0x1e6417e830101e2 0x1e3c00f835f05f2 0x75c21b87a901f6 0x4c4170876902de)) (q (w 0x76c00882470c36 0x92c0ec800d000e 0x7e3d1888910e2 0xf3419b8a150999) (w 0x1b042c9889301fe 0x1d942cd88870406 0x1e8c09881dd03b2 0x1efc180878f03ae)))))) (q (q (q (q (q (w 0x21dc00f8599060e 0x44003800d002a 0x1cdc2d48882802b 0x340038011002a) (w 0xc2c4314015803e 0x5443787650b52 0x340038011003e 0x78c28f82cc802b)) (q (w 0x7e257845304a2 0x3bc2b5817b1701 0x31fa07dc91318b2 0x3922094c67102aa) (w 0x186c489812905b2 0x21fc0b786ad048e 0x1ccc5b84015802a 0x16ec4f741298fa6))) (q (q (w 0x541d9867482ab 0x75e45e8c1a82df 0x164c2c782890c2d 0x1ccc3e9898283b7) (w 0x78e45e867a83bb 0x307a101c52709ad 0x22c0be42078b66 0x94600a8604848f)) (q (w 0x341a15ec30f0079 0x147c68342e18a4a 0xe6634d84508627 0x37021ffc6a51b81) (w 0x2412844378d42 0x2f1400984479336 0x15ac2908453892e 0x11be3508565110a)))) (q (q (q (w 0x1992266c06f06e1 0x2f2226fc73b1342 0x146e19e86650f86 0x15be249849d0bb5) (w 0x1b641bc85091b15 0xde607f80c91c9a 0x1c4461d82ed05d1 0x1bbc1978339132e)) (q (w 0xa8c09c86d90dd2 0xd2176c0ff0b52 0x12c420382070a2a 0x12f4261822b0c8a) (w 0x23ac1bc82ed018e 0x20fc17e84f509f6 0x2784597837f0546 0x335c2d98e3d103a))) (q (q (w 0x258449189750612 0x25f42a5805b116a 0xde618488d085db 0x8ca203c30711a1) (w 0xf3c4c4423393ea 0x13e42ab45738a12 0x8be034822e8b87 0x24da2eec2231169)) (q (w 0x2db40ce896b13ba 0x24da302c6550b32 0xfe402d461399ee 0x14243d2405b8a96) (w 0x1e442a88d370a0a 0x188637886f30e82 0x27e42a88d371a59 0x2ebc57e8d1b0e82))))) (q (q (q (q (w 0x17431081390192 0x16a441f823300ae 0xa8c4b0837f05da 0x25d466b8e3d165e) (w 0x3fc45a81df1246 0x15e02d89370cc6 0xa8c1168d390e15 0x672116c1f90b46)) (q (w 0x25ac116897b165e 0x198c02d893700ae 0x240c47585dd018a 0x20740ef830505fa) (w 0x101c4688379116a 0x16e034823280af 0x181402d82a312f5 0x12f4257894701fe))) (q (q (w 0x28a02dc59903be 0x24dc4b085b71226 0xb6c32988eb00b6 0xc1448188b505fa) (w 0x16c65a80c480b7 0x101c02b8955103a 0x38a202bc8d106f2 0x1184053402f805e)) (q (w 0x29e0e0805b8162 0x2de2062c64f165d 0x11cc39241df8546 0x38ac09e422d8a12) (w 0x15e725805685db 0xde602c803b0279 0x289a203cde5183d 0x10c41e145dd87da)))) (q (q (q (w 0x16d425b80fa8787 0xc4435686550b72 0x1ad43e246059992 0xbe411c80848c43) (w 0x281c00580a10156 0x134c13681cd04c2 0x15ac32d817b06b6 0x12f433486711a56)) (q (w 0x10ec20f8cc90686 0x14a433a89af0886 0x12bc310860509b2 0x28628f882a810b) (w 0x130a302c49119e9 0x1944467466181c6 0xbd42c28b768cf7 0x1a0629386910d1a))) (q (q (w 0x80c5a582f50d25 0x1a04320877116fe 0x1a0629386a119ae 0x1a9e1f3803d1181) (w 0x22360c5a71189 0x31c21f0c6bf07c2 0xa9c46885eb06d6 0x8e43ee8b470b2a)) (q (w 0xc2c45c86550102 0x2061f38301116e 0x12f211cc2a30c49 0x233a35fc4fd143a) (w 0x32242a146ed8c9a 0x230469881508dfb 0x24846d48ce08e1b 0x1cd63508e1e8e4b)))))))) (q (q (q (q (q (q (q (w 0x22fc03385891511 0x16bc2db88c7124a 0xc3c44c88c50262 0x51c51a88c10caa) (w 0x32c43ee82a10c8e 0x233c3568a0b1c0a 0x196443e474f94e2 0x15ac4428e13154e)) (q (w 0x233c3568913028e 0x1efa3a7c74f14e2 0x1efa086c117021a 0x19142598407009e) (w 0x42e085830f097a 0x13c02687b30149 0x132c2e687bf0ee6 0x120446786450966))) (q (q (w 0x233445f8151097a 0x42c2cc85af0b66 0x143418780f1118a 0x1754423810d1182) (w 0x1bb2027c74f1186 0x13c4628a350e1a 0x1a5c489404f861e 0x17b41b586fc814b)) (q (w 0x2a2450586c90217 0x42403045d58262 0x93446089e506b6 0x1a5c3cc8bd9048a) (w 0xda4423864d119e 0x15d400a861b06be 0x2a24364830d061e 0x1754468874f0262)))) (q (q (q (w 0x29d436440618612 0x23321adca0b03f2 0xc3c010835b09a2 0xd6e46785750e9e) (w 0x18446883631199 0x1b24010835b06d6 0x233c2ba874f061e 0x234409788468043)) (q (w 0x542030c36b06d2 0x18445c830b033a 0x333c44a40618d56 0x333c2a1435b83f2) (w 0xd6c468869d0bd6 0x3fc185889903f2 0x200c03088cd06be 0x19521adc8cf0042))) (q (q (w 0x235445f869d8b76 0x1a5c66a88c30a06 0xda446888470ace 0xd6c45c831106d6) (w 0x15d41af8061119a 0x200c07f88cf05be 0x30a44f2435b8042 0x1a744928c7b0e72)) (q (w 0xd6c401831101fe 0x1a5c1cd82df0042 0x542010c575119e 0x231c15e856799ae) (w 0x231446786970042 0x5341ca83a28043 0xe564678303138a 0x195c18881550699))))) (q (q (q (q (w 0xe5425788cf0d2e 0x192c27284da82ab 0xdea177c2ef05ea 0x219c17781550756) (w 0x233c34b86550cae 0x321c1a64155895e 0x33546eb853110fa 0x1a5c32b84af02aa)) (q (w 0x18a42b64155919e 0x19cc4ea83ab0976 0xbbe46789ef0d2e 0x200c07f81f90e11) (w 0x16cc463830d1bbe 0x233c4f785bb1132 0xbe408f84d485eb 0x3a445b840d0f7e))) (q (q (w 0x22e4136802102f6 0x16cc30a828905ea 0x19b466a81551182 0xbbc25986490cae) (w 0x275431481d3018e 0x375c4f78b610ce6 0x22820e9c8cf0d2e 0x200c45b80ff06b6)) (q (w 0xaf41878301118e 0x23040e988bf02a2 0x74e46788c502aa 0xa266398785064d) (w 0xdec45b80211171 0x219c0e983ab0712 0x55446088cf0d2e 0x2f246d486228043)))) (q (q (q (w 0x300c17b88b682ab 0xe942f587390b2a 0x74e078836f044e 0x226407b8115118d) (w 0x200c1858ddf0b66 0x2344357830d0caa 0x233c26888cd0042 0xdbc13e83a4822b)) (q (w 0x1410d427d8546 0x64c077826d05f2 0x2a4c2598c7f032a 0x396c43e8a09078a) (w 0x244c70386430362 0x22fc46786ad1b36 0x256c5e44193977a 0xa8c2d180c10656))) (q (q (w 0x65646685030183 0x29ec460850b0181 0x8446888cf032a 0x2c7c3ee40c1919a) (w 0x8e407083cd08e2 0x2304128850b08b2 0x3c4091811f0232 0xfda08cc5a3117e)) (q (w 0x47e00283c700f2 0x65671381d51305 0xf1443e81ad1cb5 0x106420d83e5154a) (w 0x47c3df806f012e 0x8e407084710fba 0x23342d188d115ca 0x136a08fc8c3118e)))))) (q (q (q (q (q (w 0x321c53d853307c2 0xb2c08f41d5895e 0x142c638835f032a 0x30432981d51182) (w 0x2ef40c988c30232 0xc4445f88cf10ce 0xa8c01088d115ca 0x226446685a31172)) (q (w 0x48c0ea40c1918e 0x30404888c10233 0x134440188d110ce 0x8446788bf0622) (w 0x230c0e98c3c8123 0x4442d986a71182 0x8446888cf007a 0x2b9413e40c1917e))) (q (q (w 0xa8c04888470182 0x234446784d1119a 0x22e444c88bf0042 0x211c0cc88c08123) (w 0x2bc411385030a16 0x233457282a30b46 0x7e43a788c306d6 0x234446784d1118e)) (q (w 0x22e444c88bf0042 0x47e04881311512 0x253a0c9cc690e71 0x4c4544836b0a16) (w 0x84468874f1186 0x233c71e88cd0546 0x30f40a0804e832b 0x24408f81951182)))) (q (q (q (w 0x13e44c88bf1172 0x46c048cc9902dd 0x233442381d51486 0x219c25784d1022a) (w 0xba208ac8bf119e 0x291a08fc1f903ba 0x209406484f50ba6 0x5c2a88d1d1372)) (q (w 0x233403088ed0e12 0x34e43748785023e 0x219c64b88c30a16 0x7e401088d11192) (w 0x22fc3578cd7118e 0x230407f88cf1132 0xc344018ddf022a 0x23bc4234061809e))) (q (q (w 0x377c08a88c100c2 0x13e01088d1009e 0x3012030c88d1129 0xdac5f787d30e66) (w 0x32643df416f8bda 0x219c0ea8a430236 0x9a411e4195895e 0x10a46fb820d0bce)) (q (w 0xf1c51a85450172 0x1064147841708ba 0x2f9461e80c10102 0x219c0b788c70d4e) (w 0xcac26888cd190e 0x144460187390742 0xdac0ca884701ee 0x844688301116e))))) (q (q (q (q (w 0x32d4461830f1006 0x22fc02785bb119e 0x233a040c1151172 0x22fc02785bb196a) (w 0x200c40b88b88183 0x234408ac30f0616 0x231c18088b70042 0x233c04088c1057a)) (q (w 0x13e06088c3009e 0x233c02783f902a1 0x22dc08a88c68103 0x233c0408301057a) (w 0x10aa040c02111a2 0x32641da40c18b72 0x29ec26b88470236 0xb5428185111a0e))) (q (q (w 0x12bc01088d110ce 0x13c24080811182 0x43664c810c822b 0x844688ae50229) (w 0x233c06088cd0aea 0xdac18088b682df 0x234418588b902de 0x2ed4689416f8042)) (q (w 0x1d643a189c70f16 0xf341fd875d0ea6 0x17cc33a83bb15ae 0xc0445b836b022a) (w 0x232445d84af0d82 0xc2c45c802111a2 0x13c24080811182 0x90a08ac8cd104a)))) (q (q (q (w 0xe84659829f052e 0x6563a18733074a 0x211c06381ad0111 0x348402f8c05027e) (w 0xde43ee82970656 0x37141d283a117aa 0x1d0c39986f3032a 0x13c1fc88c91176)) (q (w 0x23341878803043a 0x22dc1b5811502ce 0x5bc18588b90602 0x22601088d1119e) (w 0x12bc57b8d090121 0x2243c885550a06 0x120404088c1022a 0x16d4215804f119a))) (q (q (w 0x226467816f118e 0x135c07883cd0e01 0x2ae2048c4af14f6 0x244281822f160a) (w 0x23342d684810123 0x2264257804f00d2 0x45604088c10112 0x12f40b7c00501dd)) (q (w 0x136c66884b707ea 0x33244604195895e 0x2a1c25e41998102 0x45471e81950332) (w 0xfe44678131095e 0x65604088c1009e 0x65440184af0219 0xf2a086c0811182))))))) (q (q (q (q (q (q (w 0x152c1fc85450846 0x2a720ccc04f0042 0x2a2419581d383f2 0x23320eac6ab17ea) (w 0x21f446281d50baa 0xfc446381990a66 0x12ec64c80d90f7e 0x29ec26d8cd1146a)) (q (w 0x22444c84af021a 0xc3445c802111a2 0x230446781951006 0x534401410d8102) (w 0x2044608115032b 0xd0c65d4115821a 0x1abc25784bb1932 0x44c09183108333))) (q (q (w 0x2eec21086ee8227 0x31c1dd8583027e 0x28d425d8c99069a 0x4c40348311095e) (w 0x22444c83f910ce 0x45435588c5009e 0xe6c46780811182 0x204460810d032a)) (q (w 0x2240cc88b88113 0x233c04088c1021a 0x1efa040c04f07f2 0x33241888125023a) (w 0x54446087c5010a 0x13c1fc8021043a 0x20446186ad0e9e 0x3745434089919e)))) (q (q (q (w 0x3324042891301f6 0x6e459b40858d5a 0xfe4060808481f7 0x204461874f119e) (w 0x22444c804f0042 0x31642c38976821b 0x230465a85b9119a 0x23440448899021a)) (q (w 0x1ab402783f90042 0x22604088c3119e 0xf44608e3d0109 0x230c3a78089118e) (w 0x8402783f90102 0x13e5388021919e 0x20658484870565 0x336a044c2a51a75))) (q (q (w 0x192a086c5d3132e 0x2e405e84d909d2 0x48e2738556822b 0x6564f4891707e9) (w 0x75602f805915f9 0x86e2d485cd1ae9 0x8e6212851f09d5 0x15a2121c5110aa9)) (q (w 0x107c48c42698946 0x181c29b8c1484fb 0xaf634c83da8567 0x1622165c0e516b9) (w 0x2e41da42ef8542 0xbd66828d0914f6 0x13c20b7c00b02dd 0xc8a05dc4bb0176))))) (q (q (q (q (w 0xa2c55d42f78cba 0xa2e32b86911926 0x326417ac2f51469 0x1a6414542f9895e) (w 0xc9e1b58ce08647 0x30f21a6c36b0ff9 0x2e7a1adc3c70b06 0x206a1bccdcf13ce)) (q (w 0x13321bdc8b3061e 0x1f644a243958932 0xfde12887808747 0x2b7a00ac015111d) (w 0x199c5e4440d896a 0x23fc2c587f28843 0x146463844d59162 0x13965c387bc89b3))) (q (q (w 0x105a273ca370462 0xed41d983f70b62 0x107c211853e89d7 0x2f046378afc8a7f) (w 0xfee1df83fa8ad3 0xe622c1c6010029 0x12d418943998a42 0x12d629587348627)) (q (w 0x13ca1c3c699070d 0x169458d44f38b7e 0x68e0d681a28b0f 0x18ba2c4c5ab1819) (w 0xf3c116458b8882 0x16c61508e08845b 0x1c222eac2a11c59 0x10cc28045f381fe)))) (q (q (q (w 0xa36230828c8a03 0xab2013c0eb004d 0x3fc6e942ad8b56 0x1a9432e87e288c3) (w 0xe261c48b928c03 0xd7214ec33b0539 0x193c4b4435d848a 0xe5604683948c0f)) (q (w 0x1856249849d1bd9 0x1872314c6b10ce1 0x237a317c36b0efa 0x75438d46438c9a) (w 0x26f42a788c68ccf 0xdbc26c46a78d5a 0x100c1e1840089b3 0x100e18480208787))) (q (q (w 0xc24360c9a7119d 0x20f425783a28d93 0x10ec5c886610976 0x34ba1d1c49b093a) (w 0x25140718b9910e6 0x35ec258851f097a 0xc344808565110a 0xc0c4748309119e)) (q (w 0x2f444a2466190ba 0x156c41e8a7b0fea 0x19840df8143038e 0xc0c474885d0746) (w 0xc34480813106f6 0xbe20a1c309119e 0x16dc68043a38a52 0x149c44982f88ab7)))))) (q (q (q (q (q (w 0x1bb6502885c8cc3 0x1b0237ec36b1141 0x2b3a360c8b3060e 0x1a45594709854e) (w 0x9fc3ec470d86d2 0x38542b5883d038e 0x1c3440d84030286 0x1b04350852f10ba)) (q (w 0x3fc03482d08287 0xdac364881b038f 0x50e360814312fa 0x127463e857117e5) (w 0x15842cc895f08e2 0x71a13fc6550d96 0x206c0e3c6c106d6 0x1bbc388827e85a3))) (q (q (w 0xb444be86a1027a 0x3fc67b806912d2 0x50c1fc86c11036 0xc2433d427f8612) (w 0x257c0e382d19036 0x15c60a3856a838f 0xd362d181f90699 0x3fc36082a31579)) (q (w 0x1bb239ac6c91036 0x1b2440d80f101ee 0xe9439c8c030ddb 0xa8c39a8945095e) (w 0x35ea39ac36b0d82 0x36fc59c855b0472 0x152c1a7897916da 0x71c51089348473)))) (q (q (q (w 0x25e41a78239128a 0x24d211cc54b0e6a 0x2e841b1896919ee 0x1a840a185648e9f) (w 0x8e44be8661128a 0x1d7c23789348ebf 0x25f433089450e9e 0x1b2440d86c10472)) (q (w 0x11be2ae82f88473 0xbac39886f117c1 0x25e45b6896903f2 0x12bc376846f0e6a) (w 0x224c1b581c7128a 0x206c36080690472 0x18346bd41c78d92 0xd7c34886930cba))) (q (q (w 0x25a4374899705ce 0x50c67b827f027a 0x19844a2831101fe 0x1a40e3897d0d42) (w 0x1b2440d86c1043a 0x35ea0a1c39b05be 0x381c53f8a930cba 0xd7c1b4885d0a5e)) (q (w 0x14841e28d7a838f 0x128c2b084150a56 0x15403183cd0fea 0x1c443cd82310afa) (w 0x7e40e382eb0e5e 0x33ac66b859912d2 0xa8c39a897d0d42 0x3fc0a189350d82))))) (q (q (q (q (w 0x6720e3c6c91036 0x152c0e38979069e 0x25e20e3c143126a 0x19842ad897d0e6a) (w 0x50c49a81c7128a 0x71e0318a0c8287 0x8e63958af505d5 0x194413fc3050041)) (q (w 0xd3e0a1890112be 0x19ec1a782fd11d1 0xbf4010434f92be 0xa604f80288043) (w 0x2e1204fc6a104d1 0x269c01042698b46 0x2fea237c8e90043 0x1e44617466183f2))) (q (q (w 0x47a33dc6e90de6 0x317a08fc0ff0a16 0x14d434846938542 0x25cc49a46c18cba) (w 0x34b438c46c992d2 0x19043248ba88ddb 0x3ac1ab84bd143e 0x1cae034898486af)) (q (w 0x1cbe09c8d6f027d 0xcec2eb84df074d 0x2edc2e144df8532 0x35442848505083a) (w 0x175e15382e28b87 0x31d239ac3eb17f1 0x7e42bd474f8b66 0x1d7e1988cde8af7)))) (q (q (q (w 0x17d64fc85f50b85 0xe94143874103fa 0x1d020fec0ff052e 0x38ea2fac0ff0bea) (w 0xf24261476d81fe 0x1524350856a8ee3 0x1df620f8423093a 0x355a242c4850e01)) (q (w 0x6c42b542b5856a 0x1e063298be88eff 0xc9e3e98743064d 0x1ce43a089f9185d) (w 0xcf427e89fa8f27 0x6ce19381b28f6f 0x2ae2193c36b0741 0x1a521e7c473079e))) (q (q (w 0x11cc2aa46959c4e 0x17ac0f886948f7b 0xbda34ac5790afa 0x119c51442f7884a) (w 0x1efe21683e088cf 0x13a3e1c64f009d 0x37c62247c58ca2 0xc4c170800e8f9f)) (q (w 0x41ee8c5c85c3 0xf7626282228003 0x1582117c50d045d 0x117461c47d18d62) (w 0x3fc21c824e8fb3 0xe042e881750cca 0x271c509873b1342 0xdac19e83a10e72))))))))) (q (q (q (q (q (q (q (q (w 0x3fc3af815682eb 0x13fc20e824f0dea 0x2f5450984e302ea 0xe8439c8997138e) (w 0x26ba0abc36b067a 0x19fc1fb4175895e 0x13fe32688f68873 0x287c25e84b117ed)) (q (w 0x13a3eec0eb0deb 0x1ff632887e38612 0x25723ffc64f12f1 0xc1402748038c9a) (w 0x3a406e83f69043 0x20ae1e08820904b 0x20ac421c6b90339 0x211e32789349057))) (q (q (w 0x20ae410882b14c1 0x25e40fc803912cd 0x1ba44cb864f05d2 0x206407f804f1936) (w 0x49408e83f6909f 0x29ac05083e090cf 0x2734007411d823a 0x147c65243138626)) (q (w 0x10b62578523085a 0x1f0a434c3091035 0x361c1054871860e 0xc0c403420b821e) (w 0x220e356848890fb 0x193c443c34f12a5 0x223e18387c49113 0x94244cc30111be)))) (q (q (q (w 0x15a2450cca915ee 0x26444d287630002 0x1cf43c984f509f6 0x142c1d382250e72) (w 0x30ec63786cc8003 0x264456489a5198a 0x15a245bc7390e7a 0x1bcc4c888b9998a)) (q (w 0x1c8438c87910f0a 0x38cc45b810f0e36 0x142c000832f0672 0xa8c1ab8223104e) (w 0x1abc47588d30622 0x44466b89ef11ba 0x30c2ba83f90b66 0x226444d85a911c6))) (q (q (w 0x23a409888df11ce 0xb645fa40018c86 0x1ab457d81750cea 0x1f1446d822311ba) (w 0x226444d800102a2 0x632188e911be 0x600084271511 0x135c26d81450c55)) (q (w 0x5d627783e70c8a 0x177426e8645080d 0x19fa1f6c3ed0a4a 0xcec39044078242) (w 0x18ae17e804e89bb 0x259245bc0010c9e 0x1a0404248bb8546 0xbf465a81110606))))) (q (q (q (q (w 0x54417e804f14ca 0x445b834f0222 0xbf472746819132 0x22f63268978916f) (w 0x2bdc64c88670871 0x22fe17e87c48873 0x155245bc8b70001 0xab411984c70f16)) (q (w 0x79c24080690636 0xa8c4af8945126a 0x190451142338c9e 0x2f2426086270656) (w 0x31c39f83bb0f72 0x7a41568aef0892 0x1d3449d848100d2 0xa8c119803d124e))) (q (q (w 0x22dc44c8087009e 0xbf402782ff0606 0x206a119ce850002 0x1306406864f007a) (w 0xbf402783030466 0x13c44c89ad0002 0x26b2119c00105fa 0x417e804f1132)) (q (w 0x31bc36785c28e9b 0x1cf43a089a513f2 0xe44af83371792 0xc0c45f89591276) (w 0xbf402780cb01a2 0x193c01c891e8197 0x2172460c04f1212 0x1cd45e184711bb6)))) (q (q (q (w 0x16c443987f51142 0x257c0f385a913fe 0xc0c02780390b66 0xbf4027864f05fa) (w 0x22dc46080cb14ca 0x417e804f0606 0x1c5a065c74d0466 0x13c1818b650072)) (q (w 0x32c00082ff05fa 0xbf402783030982 0x22fc40840cb8002 0x10e2119c0010606) (w 0x1cfc1d24439895e 0x1a422482ad178e 0x13062d482a30902 0x136c49583cd1685))) (q (q (w 0x17ec42b81130232 0x13c19a89ff12c2 0x226400a8e6b095e 0x32c17e804f116e) (w 0x44e119800105fe 0x20fc1ad84c1105d 0x31c06786d3106a 0x13c45b80150226)) (q (w 0x8cc065800105fa 0xbf40278899135a 0x44e00080cb0872 0x30f42818e1911e1) (w 0x3264433411994f6 0x20a4067811906b7 0x22dc44c8113113a 0x10e425782fd009e)))))) (q (q (q (q (q (w 0x8cc00082ff0196 0x12ec1a189c28227 0x44c34b8cd71932 0x22ca089c0cb095e) (w 0x211a08cc8a90c9a 0xbe406385031c32 0x46400a8273146a 0x13c06582330226)) (q (w 0x226400088b705fa 0x246034809084e7 0x166442384398902 0x22dc257865519ae) (w 0x8cc06582fd009e 0x44c34082730d7a 0x13c4d6800105fe 0x32e000889905fa))) (q (q (w 0x8ba089c223009d 0x193c4a2422f81f2 0xa8c24087b68467 0x9ce47b892b106a) (w 0x9ca260c4fd0a35 0x19344a442738c9a 0x1b4e3228a008b63 0x1a0406588bf1291)) (q (w 0x52418840018002 0x23a2065c0451466 0x52600086431c7a 0x522340cb6d0001) (w 0x434086ab0042 0x522000c2cf0f86 0x6000804f05fa 0x1de2010c64d1069)))) (q (q (q (w 0xa8c227414996e6 0x1a06447896085fb 0x1f123a6c7c312f9 0x1f0c4f048678a8e) (w 0x226666b839b060a 0x22de03182a10da9 0x1de2433c86712c1 0x35d2460c07900de)) (q (w 0x19bc2e586d7179e 0x13c51682d90446 0x18fc25e80c70ca2 0x12c44aa86bd0b52) (w 0xa4c251897b03b6 0x1cd46188471091e 0x16cc66b800107d6 0x240c34088b512c2))) (q (q (w 0x1c1414948c39132 0x230c27583c70836 0xa4e43385b3112e 0x34c426180ed0621) (w 0x11c43db89548837 0xfac20d84ea8f6f 0x71a461c897082e 0x12f43288a2d01fe)) (q (w 0x16544a3864503e2 0x117422f8be5006a 0x134459784ad0b52 0x22d415089610cc6) (w 0x13ac1f58419078a 0x335c34088c3078e 0x225c433800105be 0xa4c3fb89550b66))))) (q (q (q (q (w 0xc42256c8991206 0x20fc25e80e301d6 0x12342ed87b70962 0xa84256897d0d7a) (w 0xf1448188b50fee 0xf1c27583eb0832 0x1a0444c82931186 0x219c00082df19ae)) (q (w 0x50a149c5b3112e 0x414981110c9a 0x50e44c890312c2 0x106c3228b73076d) (w 0x16cc00082df0976 0x219c0a18897081e 0x22da149c8990d02 0xc4407f82dd0656))) (q (q (w 0x12fc03d8649103a 0x251c1f580cb0ef2 0x416f874f0826 0x22d42d98057112e) (w 0x1fdc44c89030d02 0xa4c43381431182 0x25542e58c0080f7 0x2cbc088866f0b52)) (q (w 0x1ecc3a082e312fa 0x4d441f86ef0de2 0x8ac06382d901d6 0x18fc61e894701fe) (w 0x2dcc020881d0622 0x1ec1e3877900e2 0x23043fb82a10526 0x2264481814300aa)))) (q (q (q (w 0x258434088b510ce 0x416f85b319ae 0x25ec7428ba680e3 0x2554038893700d2) (w 0x138c18c8a3080f7 0xe8414885570896 0xb8c27e83df02e6 0x186c5b68b2f067a)) (q (w 0x1e446af8d4d00f6 0x1bcc1c087590e82 0x4fc37586ef0de2 0x3ac516883f00d2) (w 0x25d416f80c3059e 0x31c4aa8071126e 0x32e72180011206 0x35a46c38d771b65))) (q (q (w 0x4e412b80f30d9a 0x1643a186f30e52 0x155423f879100be 0x12044a382f90a06) (w 0x21c44be8b2f0072 0xc3c32a804f103a 0x32c45a85b5060e 0x416f80c3018e)) (q (w 0x1c449b8975112e 0x1664aa89030776 0xedc1068b730479 0x1af431686030792) (w 0x12cc258803d08c2 0x12f418386550c8a 0x28d44a38057112e 0x16d4187881d00b2))))))) (q (q (q (q (q (q (w 0x940a440cb8002 0x32e06588b481e7 0x52c03a806b076d 0x251c0a8874c80d7) (w 0x8740388059146a 0x10bc3b040758196 0x323419586031a4e 0x12c459782dd006a)) (q (w 0x12f45b686490c8a 0x15cc4ba82df0186 0x1a409e86f10e82 0x207407f8071126e) (w 0x28d44a380570612 0x1ec2d7861b0002 0x3fc09e86ef0eb2 0x1d4184881d00d2))) (q (q (w 0x16451a89470196 0x1c449b800112aa 0x1b5202cc9030776 0xb7403480ff0656) (w 0xc244a38649103a 0x15c0008a35097a 0x22d41518071126e 0x1d6365897b060e)) (q (w 0x1d040a882e312f9 0xa8c0008cb90de2 0x22d4038893712f6 0xe740a78daa80f7) (w 0x1c443a0818b1876 0x1bbc37881f30df6 0x258409a82390dd2 0x140c42f80f106d2)))) (q (q (q (w 0x251c17c83a30cfe 0x20fc034803100f6 0xb40758a2d0ef2 0xa8c03a80c70972) (w 0xc1c2a388b50b5a 0x416f80c3059e 0x1c449b8975112e 0x164365897b1206)) (q (w 0x1ab42b88084805b 0x267c21d864f12fa 0x225c17c85dd0a3e 0x13c02c86cb00e2) (w 0x1a0a03ac4b9005a 0x32e10e807b82a2 0x13c0388075128e 0x32d43414075805a))) (q (q (w 0x16403a88b50b6a 0x185a03ac02d009e 0x6e42b188810a5a 0xa9c36a41438ade) (w 0x217c0a187f700ca 0x207407f8dd31b22 0x24dc2da830f01e6 0x251c000897b00e2)) (q (w 0x12c42598645146a 0xb40278337097a 0x240c03a8afb12fa 0x251c03d80590d96) (w 0xb40278075146a 0xc14721402d80e2 0x1f12016c02d00b3 0x54405140758446))))) (q (q (q (q (w 0x3ce328840280f7 0x1ea0a1ca4b1039 0x19d203dc961043a 0x1a4210402d805a) (w 0x1ec45a4149867a 0x1c401689470d02 0x61c0c7818480e3 0xd9c0fe407b811e)) (q (w 0xb7c06185c30e42 0x199412d83a6811f 0x1bac37889a10e82 0x268c6a6414f8676) (w 0x7543b185d90cca 0x13f4064814f027a 0x23a0a7c33b0482 0x1db42fa89f906c2))) (q (q (w 0x23e16f80c30e82 0x17c20c3c3610ebd 0x145420c418f854e 0x8e620b81fd8b2a) (w 0x8744388e3d06f5 0x2bdc07482508483 0x2a4453d425b946a 0x1ce4149c0f1138e)) (q (w 0xdac40683a119be 0x2afc5f742a78002 0x16543fd82e70bd6 0x2b9c1f8840701e2) (w 0xcd43fc825b0cfe 0x27bc016836b054e 0x13c01e880d095e 0x193c1bd402d8002)))) (q (q (q (w 0xc3c1208819005a 0x280c183804f0b6a 0x1ab4444402d843a 0x13c016880f0caa) (w 0xb62da830f060e 0x140c07881290cf9 0x17ac1b584d709b6 0xf600083e70b2a)) (q (w 0x1882094c30d1501 0xc344078111060a 0xc42094c129110e 0x1ab40888afb1762) (w 0x906365800105be 0x4a4407802d1506 0x175c6d489208253 0xb9e3268856854f))) (q (q (w 0x25241d1c64d110d 0x100e18487c287bf 0x2bea207cae90251 0x31642b54413828e) (w 0xe7e18f839e8843 0x444209c4130841 0x103c44486ad1c7a 0x4a609487e30252)) (q (w 0x50406c867f0765 0x12bc51a86751932 0x19140a284da8283 0xb7c27783e719c6) (w 0x370c55741458002 0x112e25884bc881f 0x2df2201c4031501 0x39c027446196e6)))))) (q (q (q (q (q (w 0x5e6240817881cf 0x416f86d309dd 0x371c2e58668895b 0xa8c32b89e50656) (w 0xd7c1b48bda897f 0x16644958481097e 0x22a459589ef19ae 0x103c094895f12ba)) (q (w 0x19cc2018001005a 0x2cac2b344bf9742 0xb425f895f1276 0x24ea25fc6730806) (w 0xb44af81510282 0x138e40884030f46 0x19141f18a091871 0x17ac0f880350b2a))) (q (q (w 0x20d419a8c71153a 0x142c69f88570212 0x1c4000836b0f46 0x2574151804f0252) (w 0x103c201895f1c7a 0x20442d983091152 0x13ae01684bf09c6 0x191403f87d909ad)) (q (w 0x13bc1f3814502ea 0x257c71e84eb1276 0x416f84e30b66 0x100c094854b005a) (w 0x1e8c0a0407f9022 0x7c409d41419022 0x31c454e84290bd6 0x20d425e833501b2)))) (q (q (q (w 0x1c14084804f078e 0x16cc18488570962 0x24ec28581511a7e 0x38f44ae82a30282) (w 0xb43d1895f1152 0x1c4000836b0806 0x2044094840f097e 0x84c50d407f80fe)) (q (w 0x50634b828a8277 0x5161b582a3129d 0x3ce03f840301e5 0xb7c18882d91469) (w 0x2034207839b0002 0xb4201881b02a2 0x140c0a2417581e6 0x420787a305f2))) (q (q (w 0x38f440c880d1002 0x100c40d802d02a2 0x5d44f2807101e6 0x3ce20180f31036) (w 0x140c2858be51019 0x4a44008819028a 0x1344000802d081e 0x3cc66b869700e2)) (q (w 0x100c168807f0ffa 0x2b5411a402d80fe 0x2741c981a480ff 0xca4590824681e7) (w 0x36e06d815901e6 0x3cc0be808b0651 0xb8400981268253 0x29a41f68c950a52))))) (q (q (q (q (w 0x13bc25784ad17ca 0xb4098800105be 0x3fc08341458b66 0x1f4c3798135020f) (w 0x10c2ca85eb0cee 0x3c20c83bd00aa 0x12f41fb80c707d6 0x140c2ac855d0a8e)) (q (w 0xa1a0bac9cf1412 0x13fc0bec36b0696 0x10c20c84a3020e 0x93430b859503e2) (w 0x57e1f5800b02be 0x12420c855f072d 0xfac02680430426 0x1c2417187d6834b))) (q (q (w 0xcf426a4235863e 0x1f4c3a182351076 0x8d625184ff0c3a 0x23dc3f082a5089d) (w 0x1ecc30e889d11fe 0x91e37486ef138e 0xdac5c385a90e59 0x23cc45289431276)) (q (w 0x154123813501fe 0x17ac11a87350832 0x3ac0af81a50b2a 0x18fc25e84f1018e) (w 0xb7c1f5800f03b6 0xc1c0a281751412 0x4441a78ceb00e2 0x16cc66b83050d96)))) (q (q (q (w 0x57e000802d009e 0x57c0bac54707ed 0x57e02789cf0d96 0x22a441a833d1a95) (w 0x6963e987430c9a 0x69441d833d0c5d 0x5d20d2c36b0c3a 0x69447941758d96)) (q (w 0x31c075813501fe 0x16542f58247097a 0x1540ba87350086 0x57c24583e30832) (w 0xd3c182802d139e 0x33ac03886cb0222 0xc1c0a280010b66 0x3b41db4111809e))) (q (q (w 0x19142d984610456 0x2f146c941458966 0x12cc0a284970916 0x1b2c00a81110962) (w 0x2464e4111809e 0x1e0c1be8582828b 0xf341da87690f76 0x3fc256893882bf)) (q (w 0x3624459417581e2 0xa8c04783a4834b 0x23e19e88391076 0x25c44b684c11071) (w 0x8144f042358b7e 0xb400086e90c9a 0x96427f89de848f 0x91c09e80550832)))))))) (q (q (q (q (q (w 0xb400080ff0b66 0x2b9c5a3424791ee 0x2e841fb8223114a 0x16cc66b8307005a) (w 0x2c640384259939e 0x29642ca42d1850e 0xa8c2f382450c2e 0x27bc32c89510cde)) (q (w 0x193444389f109a2 0xecc16c894907d6 0x12c438289cf097a 0x42ba84250846) (w 0x23d443f854707f2 0xc1c45385b3060a 0xb40ba80008613 0x19d402081fc82eb))) (q (q (w 0x16cc25784ad15ce 0x104026823883fb 0x1c426c8854809b 0x11b40e88b87072e) (w 0x11a46f186110c1a 0x1454075800f0e6a 0x17ac25d84bd078a 0xb7c2c985950c8a)) (q (w 0x23d401681310002 0x7f449c88a7060a 0x16cc184804d060e 0x2e1c31f82d0809b) (w 0x1174131858f02fa 0x105c0078515091a 0x7c40218419147a 0xc1447a8001009a)))) (q (q (q (w 0xc1c0ba88a70b66 0x19144e7404d8612 0xb7c02682070f76 0x1362a383070002) (w 0x1320bac3c70835 0x5d42a387bb07d6 0x416f8307060a 0x3fc2d48a0c809b)) (q (w 0x23dc0f882a500c6 0x23fc2ca87e111e6 0x123422f848f03fa 0x16cc0168001084a) (w 0x21044f041fd913a 0x1ba437982050f22 0x20a406382230dae 0x22740fe87dd0dea))) (q (q (w 0x335c183802d0002 0x2cba0fec471060a 0xb7c06184fd1a26 0x20ec10d88348473) (w 0x141411a8239107a 0x155c5d086970a12 0x1d043c880710aaa 0x1bc437982050f66)) (q (w 0x3ac09c86e90dde 0xb400080ff018e 0x12c428a858e8437 0x8e625e84c30c8a) (w 0x86e016821b0445 0x1c42ab869717f9 0x1ba437982050f22 0x98e01680010dae))))) (q (q (q (q (w 0x25fc3e986ff02d9 0x2b5439c867d0aa6 0x1c41a48c030bd6 0x3c428188450b2a) (w 0x2f945218ae704b2 0x98c45284af095a 0x31c075821b1046 0xb7c23881fd0472)) (q (w 0x151c66b83070002 0x2e84458416d8b66 0x98c4f5848700e2 0x43ed8823114a) (w 0xcf442e41fd805a 0x2e1c0d386d5103e 0x1a5c34286871116 0x4d403886e91742))) (q (q (w 0x7f411180ff13d6 0x17ac183802d0002 0x2e846778246834f 0x272c374820500e2) (w 0x69c44e87e111e6 0x3ac256859503a2 0x10401f8043018e 0x1cd420c822b00aa)) (q (w 0xb4098800102da 0x16cc1828cd7060e 0xee4103404d809a 0xc140ba8547009a) (w 0x13600082df060e 0x1341f383eb02bd 0xc14088854702ea 0xb400082df0b66)))) (q (q (q (w 0x2182026c04f060e 0xfdc1da85af07ba 0xc1c01687bb0e6e 0x1a42d582be8223) (w 0x229c49489391292 0x3fc6a18b3a82bf 0x1e0448980710cf2 0x57c01a85af0ca6)) (q (w 0xeec182846308ca 0x191425784c307e6 0x4445f580ed0c82 0xc1c0168001079a) (w 0xa1410b40358a8e 0x446306868f0b2e 0x142c2658ca11675 0x464111816d81fe))) (q (q (w 0x244c088807107be 0xc142d786530012 0x12c42618c1f0792 0x2fac07686410c8a) (w 0xc1c016800105be 0x16bc60f4009806a 0xd400483b907ee 0x151c183800105be)) (w 0xd652886788013 0x221c41980ff0291 0x229c494893912a2 0x11191ea)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1892406),(1,19949194611137382822494212),(4,1040454672648151174),(7,119860593524871),(9,119860593524883),(10,1966243),(11,153933305790469),(14,34155733401252737667211269),(15,76776087740493725991239843),(16,10470006812),(17,114362699792517),(19,7379544405730844213405),(20,62871780459304331032797317),(22,1892376),(23,1351813),(25,232759023920552554471440326663),(26,529893046906158338876071157780),(27,20771337609743961784390301034488209425),(28,76473081297118850762317849),(30,574474001627545010516947624001),(38,15503794228),(39,1474612),(43,17047003262),(44,17047232638),(45,7637744768020833730696),(48,4685981958111276490793),(53,4279989567306056674019465418129553),(56,17047543934),(58,454916894450065433),(61,61964495758257750625460372),(62,626448742861052901885496926262),(63,38387564236878025916399665),(64,34155733495824480477560849),(65,421967749017621098016838501415330152333316),(66,628950013370514388451721642136),(67,12885426229),(68,89464680084040121072164881),(71,2676301780791788485877566232521869517650206745),(72,532377689335602946719101558809),(73,108313439338637),(74,572017632325910620),(79,1148541613527785617),(80,123709756727446),(81,139654889193573),(82,140204713050260),(83,62569032400989367489888392),(89,1139523418888609949),(90,28412155085388391460806675),(93,619037123106298518987569537158),(96,16980517033),(97,1491011),(98,141295700803637),(101,9371846778644997775401),(106,2398324448454548594696),(107,14094147737),(109,5172564149018489470253818430251153),(112,34156213156237184156049425),(115,10268876852),(121,77077212143019243320066193),(125,9445746393866908721297),(131,963857185367072791),(132,905312596214915225),(133,38387564200851425974476841),(134,68623545472857121149529425114755809284),(135,1441221704109383721),(136,343044507239969168655432323371140831961113),(137,436896446344929305),(138,8338914727846705537171),(140,16912810024),(142,68010010372119423368839315),(143,314470925933356879279032705049),(145,3579082725447514112020),(148,347124904149781452896249896242654462771345),(149,963870386419859607),(151,140204713058463),(155,1261089810957910024),(157,5172586445540940360439039329058951),(160,140204712902818),(161,139646432772120),(162,8043730788922128744582),(164,309519164669266573278274854934),(166,14429692057),(167,1393928619421926431758389991817672460668682261),(168,139101644062807),(169,18445188565120529758305334745335291919),(170,279807698323500474450171002921),(171,11602063187184625969806798658113025200844150349844),(175,4543789650007277836846117956280345),(176,77078356138419626764943519),(177,140754468626620),(180,13577884630261084987457),(181,1585335794821341201),(182,76169410757456427303231513),(183,810733705035423879),(188,34155733464316877956636703),(190,594261999054640632495763406870),(192,76470978287233507569860753),(195,562985691509088278),(198,86441664383096057816621070),(199,34155733495845923638968337),(200,8228094621026117386380),(201,1445725305683058743),(202,77077507502626044510847176),(203,126454105686070),(204,1139528916648075421),(205,1441187618577842207),(206,17181843657),(209,549700692145365843257385468049),(210,9297915703653281800232),(212,17613609744135224044321812649938690054),(217,38386973832963681350393873),(218,869283245211238424),(227,31433842382079911780335633),(229,13208904641869636984870),(233,4685936901222000156713),(234,14647043593583743614985),(235,38387564200847577482453014),(237,76775645027646455489872070),(238,1400689310684733534),(239,89464680079549715785760804),(240,16912310325),(241,572008833883758614),(244,279805883348067319445595521032),(245,1153060608935682252),(246,1441221704109490207),(247,94569275629700),(251,8032705751221024315005589015511069),(253,21103644591356310488466182758950354988),(257,1148541614467727558),(258,15237582615368918556697),(260,12080971816),(261,122113314269300151913193513),(264,17614238568165740544017971682778382365),(266,123158255108150),(267,819750800968704134),(268,1035927981531660455),(271,53198639737299335484866695),(273,815204864639705113),(274,3579091739246523285552),(275,4685968444011913281567),(278,436896997912944662),(279,29319661219451688064376857),(281,138552827101237),(282,76171181775497390843240489),(283,1720444882482896927),(284,8560329696627408404615),(287,8043721778971679006760),(288,9335092956518900105368),(289,1585336894332993567),(295,2150173131189928875084353894891550),(296,80273342496881),(297,102266259734690),(299,11807303351597028188180),(301,118208037175409),(302,1396151622303997977),(307,837769598330101906),(308,111225861386506744732450857),(309,876597),(310,864795044384989340),(312,1008928926440464542),(313,60453375233086032133759017),(315,34155733495842075348271145),(316,210015244132399),(317,71939277553794800009076881),(318,1144037465621373086),(319,12953026612),(320,1153060608935174297),(323,2398355982998929981462),(324,29319845718411576177057817),(325,1153061709319749794),(326,34730280319139297086324912641604313245),(329,15237978948627325181975),(330,1010196854899879905402200621122),(333,1148557009375322271),(334,1441220604597739537),(339,37783101282021518969380881),(341,633901771793504325789705044113),(342,1052283189273656539128162230280),(345,1148557009375387855),(346,1085469776657268881),(350,140204713058509),(351,257517825001475639486164705288),(352,1080969475564830864),(353,1144037465621446814),(354,633902378470167539337812926622),(355,309519165997544756919495245870),(357,10268778629),(358,1144052860663316666),(362,4685968444013859700798),(368,1013428127752880263),(369,1441220604597764125),(371,10604224542),(374,247718871904206856),(375,255046176052570540550318596104),(376,633902378470253114877692625053),(377,15033172022),(378,122060220416132),(379,9445881515601102094555),(380,14899929250),(382,111225787599531549271793705),(393,8302003219252859027591),(394,16912252981),(397,2292152471877090238220027570757657),(398,594257162724064806676216750104),(399,756683909819277361),(400,71115989949248703876587916558055432221),(401,1148557009375445154),(402,38387564200849226951163935),(403,1441221704109490231),(404,77075699505508196780597405),(406,1000293939306801620495058313269),(415,11363433064927097757716),(416,11275313192),(417,130305551278212),(418,2064437),(420,9371765736939972976680),(422,4685981958109330333737),(423,16913277052),(427,1139542660610433181),(429,1080982122163265687),(430,1135012671898640540),(433,17114734793),(440,62870046294216368882516103),(444,314470925933374897526839713823),(445,138546786926616),(447,139104328523933),(448,3416349),(449,711652309847171095),(450,255046176679795866753950859272),(451,9408979020803848200373),(452,77380661380303427321823394),(453,1148522919883980959),(455,1445725306757038142),(458,61964864567030738534408327),(460,140204712927451),(463,96720264323759573496741948),(465,16912261216),(469,140754603188397),(470,11342733366),(473,887298196832829572),(478,1013430326641557663),(480,16107044917),(481,812186592599971412728172576772),(485,112163609419908),(487,31435650401716857226207240),(488,279807698175895001061485166640),(490,631425892784452860511542124566),(492,3837386685925652897799),(493,1153061709319905485),(495,16913268832),(496,8043748802220925706402),(506,1035941177416278150),(507,131951194325124),(509,99135754586074471641694213),(511,1148550411231420573),(513,1024024),(514,99135754491495030840434713),(515,1040449725516734599),(517,131954348261430),(518,1139534965237276850),(519,524312),(521,9445872508401511628953),(526,15053020595190753755202),(528,9445872508401511628960),(531,12214255669),(533,16980517096),(534,77380144799407922535276707),(538,819741999438700567),(539,140202833338525),(540,532377689667675874589113917465),(546,26296534901072136656592904),(547,8855419053362740609158),(548,1072087508490764745174706987016),(549,1794196),(550,13577312604388730724400),(552,1153060607929073883),(553,8855450585157538005193),(555,1261055726500126740),(556,33249297426092078395867158),(563,126457260597391),(567,16912449590),(570,122113314206249757130080309),(572,1585320401457242129),(575,3579091732646768836616),(578,279805883643345822966626787336),(580,1153060607929049303),(597,77380587588816387574399120),(602,1148544913673707727),(603,1035946125218201747),(608,37783101313559910500605981),(612,188022797295683),(614,62871558931741709610090631),(616,16980517065),(617,968372886401384594),(618,96722920871109211657732156),(620,4685968438514355142687),(622,123617277219031559224901678),(623,4612140932571649646633),(624,1010193228122421061514877747227),(626,1080969473349263401),(627,6004187514353126643102416340590630),(630,548917),(633,37480722248663321169739820),(639,12885925952),(640,307041169708493862060008423452),(653,37783101313557161721536541),(654,257513593465923049908695498769),(657,1013428127752904905),(671,1144037465621446861),(673,13208364209366676987945),(675,1482899),(679,15435874357),(685,16175079625),(692,983009019209995691254937231378),(694,131957301747884),(697,29319661214948087363190792),(701,38387453524891682654838825),(703,108202919607636518030991401),(705,127558852305022),(707,99135717629532080812924953),(708,99136086627477144262221829),(709,628946386297930151885222052014),(710,1013428127618293917),(728,15033409632),(738,38387564200831634563891248),(739,3800421132485601181716),(740,4685909891716514758676),(743,279807395833728110513388732462),(744,571992890830938134),(745,262474421489161483201370275844),(746,2398355975300804952081),(752,77380587593335930254500013),(756,132506788347957),(759,279808000370424893023302664236),(761,391843406701338644),(763,14362320982),(764,119688342114800850189107244),(765,4685909879623765975069),(766,4686035998006323879967),(767,345766932328836146454681658844254324269192),(768,1148550411634614491),(770,132506252460239),(771,138553900974133),(772,31435023117833409453522952),(777,628933990896997336276363714585),(778,8302016732800453058632),(779,1144046262788145326),(780,1144045712428351662),(782,1720444884026400823),(783,3800421132485601181704),(784,1139534414206214324),(786,34156213156237184156172336),(788,1139543212715417788),(789,1499188),(791,572017630178148407),(794,14631420108),(795,31133049917337438513209366),(797,2213847999418284015624),(798,1589840494832894014),(801,12214837302),(803,139104395993248),(815,31435871731111196889497625),(816,33249260523575288963399721),(819,2150116177182228783602249391816713),(821,1153045214363123871),(826,1761476),(828,7896021707445729148953),(829,154489907322959),(831,1040449725516660871),(833,139654889193525),(841,31434469665955660219686920),(842,7261734054629727131314445500604486),(846,17181515945),(851,1139537164662710374),(852,1148541613997826208),(857,76473413446610668924190877),(863,7748321630426986422324),(864,1153061707037786271),(865,257509664014224383754369138696),(866,34154847844943360432480276),(867,1153060609002537133),(868,623991300413729154540505931863),(869,16175128801),(870,1823994134176776196),(871,1842008532686258180),(872,3514711),(875,1261055728110739476),(876,2398346971949840908308),(877,11843318661460032880688),(878,22065294554938933353062422),(879,1261048030589820950),(880,138551887700040),(881,62871706577752443885592712),(882,1261037035473543173),(883,1382790498151249048521751127997607798269591556),(886,67798660490777699302040510613112242205),(888,3514649),(889,3547417),(891,140204713017532),(892,3547421),(893,3383583),(894,38387195193896964582727702),(895,3547423),(896,31435023117833409453539336),(897,6567757048903082606739),(898,1794244),(899,4685896380920115945497),(900,11806488226453558583313),(902,26296830094017161244958745),(903,89464347903039054343880729),(904,3481897),(905,3800421132487614603286),(906,3547433),(907,138551350526005),(908,1010265461698437987236542169117),(909,1783483730447679532),(910,14093884491596093415511),(911,14905446628856040898589),(912,1842030525603495980),(914,309519165702320283399382966289),(916,3547445),(917,29319919527911915526496276),(918,314474553079809160784839688240),(919,123622995624126564679229460),(921,3547447),(923,756685010740740136),(929,3547457),(930,3468379728163981434902),(931,122113314206249757130022941),(933,38387564200847577482453033),(936,3468379729265103708185),(938,13209454081026391023695),(939,309519165702320285048851537928),(940,3481929),(941,1481740908562669641),(944,14942340130748496445506),(945,14610298737421724516418),(946,80273342496868),(947,900800198816596040),(948,864771401797632064),(949,1134987379439861884),(950,1445703312832929799),(951,103367843513964111937658905),(952,13758529669),(954,2810167),(956,1143994578694602878),(957,1396172513696210991),(958,68010305565062796475089041),(959,1153045213624918173),(961,963850593599782998),(963,1335449),(966,7379409246058533036055),(967,819735405523927094),(969,176480139878479),(970,18777455051249496808386898365258080264),(971,3449191),(972,9408979020254427988142),(973,3481959),(976,131948442361897),(977,1335320),(978,53171412006152339592386521244270780445),(979,572010483352567839),(980,1035908187637710950),(981,1589827299619561545),(982,311994441502579288907440308268),(984,4169450589554852831249),(985,3481969),(986,9445818456959444705440),(989,1008886589873487968),(990,1585320401457242185),(991,8043748803320638677191),(992,657604719426961424),(995,4685981960310971154480),(996,1794248),(999,1135006621899997308),(1000,1139543211977195728),(1009,1253428),(1010,1265568126448885833),(1023,138554572144693),(1025,16107151472),(1028,14429888665),(1035,38387195238940657437827097),(1040,1581108),(1042,131951932645510),(1045,12952928328),(1046,1441220604597878813),(1057,16174883009),(1059,138551887462453),(1063,594265626127179839662857723933),(1074,4685909891719199383574),(1076,138550612819992),(1078,16108069005),(1080,1384573),(1081,1134992872366907445),(1082,16845930644),(1084,4685909891719199383577),(1086,105565397712920),(1089,139103322202327),(1090,140752589545632),(1091,16912449632),(1092,16912220213),(1093,1860034479222349855),(1094,1616862092798517342),(1095,1384549),(1096,140203907621071),(1098,13208440776058034642985),(1104,110511455780977),(1111,115462412763268),(1116,8052963448264860111174443603304473),(1117,34154847921514999659569172),(1118,138554572144741),(1119,1499237),(1125,69517404073944176476626992),(1130,34155954870293305093595158),(1138,1661884893657489481),(1143,69824827285535),(1155,1148541615004549255),(1159,1153060609606942924),(1161,140754468864148),(1166,756688860038086696),(1176,9335137999112780685444),(1202,22065294554938933353062420),(1207,4685896380920317272089),(1209,4685981958111478079561),(1211,4685981958111276752969),(1215,1441187618913443871),(1217,1720444884228038750),(1219,118210990350469),(1220,3468379737509561810952),(1221,31133418915280303409061913),(1222,108202661339699891323461673),(1223,1148536116574019785),(1224,3383639),(1225,2810185),(1227,3383607),(1228,2547993),(1230,279253415144636436),(1231,981897982156275909),(1234,3449113),(1235,16912449589),(1237,1153061708313116883),(1238,11274723368),(1239,14094532808),(1240,1265559328744988697),(1241,423386195406536724),(1243,3468379739158829252625),(1245,623959260669496639676618186772),(1246,140754468380829),(1247,140754468831380),(1248,31435871731111196889522201),(1251,3383679),(1252,1013428127148531847),(1253,10330568524684251570193),(1254,1013428127551529110),(1256,8301940165559205372040),(1257,17114833132),(1259,141304223498304),(1260,141295566454848),(1264,141295700901952),(1266,17114833084),(1267,3137895),(1268,140202431144134),(1269,38387453493357689371549721),(1270,16175079593),(1271,17114833128),(1273,31133566520765789206003734),(1276,3514721),(1278,176478126587984),(1279,34155880939183128199897108),(1281,4295295000),(1284,14094541001),(1285,10268082216),(1286,31433842382079911780335624),(1287,1153061707440644304),(1288,11437274089914821238809),(1289,1720444882952658999),(1291,140204712927420),(1292,2629943),(1293,631419243840446821342454792354),(1295,13758963860),(1298,756688860037414952),(1301,80273342496893),(1302,1143996227424518168),(1303,226505905651792),(1304,262470492037476332793191841836),(1306,1761428),(1307,900803498021822473),(1308,9445872479810987868322),(1310,1044947826982305928),(1311,3416373),(1312,1153045213558087833),(1313,968389382095757447),(1316,3383655),(1318,1153061709319487599),(1319,1445725306958438462),(1321,436900847076171798),(1322,1040455772629491847),(1323,5192925800084905699333856818634913),(1325,3210026236890128506905),(1326,13422796872),(1327,227052842434582),(1328,13422362677),(1330,14362001461),(1331,111225344864159682557190192),(1334,9371909852130196578344),(1335,1153045214564835529),(1337,14430027926),(1339,900799093062967305),(1340,3579082725450198794288),(1341,14899929238),(1342,9297978754048064987190),(1343,9445881521098324426911),(1344,10201571352),(1346,12618036868861837647879),(1347,6641530511650326749316),(1348,3624304664),(1349,314470321470415540720478142508),(1350,138548666081304),(1351,1148557009375469775),(1353,1153045214564819145),(1354,12618144960200965808201),(1355,1396185707835744294),(1356,9408663734191356371094),(1357,1860056471602651206),(1358,571992890830938150),(1359,227055460081734),(1360,1761301),(1363,140754468610253),(1364,34156213174255431560069158),(1365,4685765758938132037661),(1366,10200981528),(1368,3449161),(1370,3210026233039891406868),(1371,31435650392705809278091272),(1372,31435650401713008532832264),(1375,3137847),(1376,2150098845719447346883892655210500),(1377,8486511133003174191143),(1378,572008834085085232),(1379,1139514621721690274),(1380,3449129),(1382,1139532766213562525),(1384,4868332964281059952614886513688712),(1385,1139514621251829917),(1386,194072325898302),(1390,572008834085085222),(1392,3579091739246523301948),(1393,1585329197751697481),(1395,118211594215559),(1396,15033639008),(1398,3514697),(1401,279803768023161519357078847496),(1403,1286291),(1404,314470925970277389024216006687),(1405,139104328884372),(1406,1787965337157812228),(1407,963839047318216790),(1408,1153045213423935648),(1411,176475777458198),(1413,99135643779503741924089881),(1414,1002816059322052934992117514246),(1415,17046683773),(1418,2287643984011888607240),(1419,99136086640987943144570948),(1422,31132238211059700178690070),(1423,936859236700397701),(1424,851279847053607069),(1426,34156213174255431157792848),(1427,34156139369260889183748144),(1428,13023869734385554604100),(1430,141304357945456),(1432,15827774833589406449732),(1433,2695449),(1434,138551350829120),(1436,9445818456958974943392),(1438,16912924726),(1440,756683907134595081),(1441,34155733401264832295149588),(1442,3579082725447514095624),(1444,93695551328666361425813529),(1447,11437553313091718209561),(1448,15436062822),(1449,11437553330685716389913),(1450,1585320401457192977),(1451,2629913),(1452,1153045214363574432),(1455,9445746389468392456351),(1456,1153061709319880894),(1457,117660696887350),(1459,1400723392323633200),(1460,1261048031395127301),(1461,105557411676184),(1463,71937838568131166416920721),(1464,1396185707835744278),(1465,1044962122310688903),(1466,16845996232),(1469,314470925933311835585707712529),(1473,111225344864159680946511889),(1476,7084369427269700354071),(1477,11437373174605322436639),(1478,8855121781692070961176),(1479,77078356138405333248000157),(1482,1144046262788145329),(1483,572004985794330655),(1485,77380661294708645384437919),(1486,1153054010859307215),(1487,13208440776058035019846),(1488,17114734823),(1489,9445872513900076703954),(1494,1035950524204638342),(1495,14942159953224739758086),(1497,1139548160853377249),(1499,123314603042287727034376258),(1502,1884387),(1503,122408425186410819356295234),(1504,1261030437598470149),(1508,1441214007528095785),(1509,1657386792460812336),(1510,1544804497015447583),(1511,3023129),(1514,1396149973036507155),(1515,1585336894333083677),(1519,14429888669),(1523,968389382498754719),(1525,14094344325),(1526,13208337187766832390185),(1527,14093884489946423025695),(1528,1265545583842869270),(1530,1153060606586691772),(1535,62871559003799854209179781),(1537,1860056469454905366),(1539,3137817),(1540,77380661434355418943291554),(1541,1134987379439861861),(1544,8486470663288422318214),(1545,626461136084909589234153734276),(1547,9445881522747390484639),(1548,1148557009375445182),(1549,14093884491596093440062),(1550,9445872513900076482761),(1552,1153054010859184287),(1554,210015244607582),(1558,99135754491495030974652441),(1560,8892375589155761168519),(1562,108312969494662),(1563,115457101755155197662339103),(1566,127008023060630),(1568,108313439436965),(1571,10367538570177045381128),(1574,6752265023136403062824),(1576,9445872486409399926916),(1577,140204713058492),(1578,815243901531111464),(1580,1153060608935600328),(1581,981902380337037398),(1583,31434469665959508711882760),(1584,140204712665245),(1585,968389382095954055),(1586,12618036865012607426579),(1587,14093884489946423287870),(1590,2398355985746165399560),(1591,1261055727171215367),(1592,4685968442362645954608),(1593,1860034479021023257),(1595,227053312335894),(1596,235851754471504),(1598,31435023117832309941911560),(1599,140754468503740),(1601,4295409717),(1602,1544804498760589406),(1603,14430085321),(1605,118210789040263),(1606,563003285842878486),(1608,1540278906014588953),(1612,1720453),(1613,10330568524685056909337),(1615,34155991763780352061521928),(1617,8301899612812734611484),(1618,1153054010859307209),(1619,1080990367828746281),(1620,13490167941),(1621,1261030437329993745),(1622,1080990367829262441),(1623,303566435420301727351683638885278209376392),(1624,1153054010858741905),(1626,16980443361),(1627,14130701413602044862537),(1628,84628017435285879810891796),(1629,1153060608667033757),(1630,1148557008368713906),(1631,9445881514501254660255),(1632,9445881516149314142367),(1633,1153060609002479789),(1634,1540282755445891091),(1636,1761413),(1637,548888),(1638,3468379737509561810964),(1640,118211594543254),(1641,3468379737512246435871),(1642,140204712902846),(1643,17181761737),(1644,945865335302799494),(1645,1396163716931960851),(1646,89464348029149190027550728),(1647,292768064666525718),(1650,1612420065218322502),(1651,106397573658627413568462856),(1652,1153045214564442269),(1653,17114661089),(1654,589329584920166268654061821960),(1657,4685864846374794895368),(1659,3800421132487614603289),(1660,1013431975439212689),(1661,15571099841),(1662,7010555477762455486575),(1663,1396185707164459033),(1664,16175136993),(1665,1540353673946251286),(1666,14899929286),(1667,122060220809351),(1668,14899929223),(1669,140204713033950),(1672,628946084066479763374172848263),(1673,479170744036687511012086748975743252226077),(1674,9408875428115404546150),(1675,1013429776952729733),(1676,77380661434336727245512800),(1677,122113314174702019078856733),(1678,193520556818509),(1679,6198813155830516449320),(1681,1008926177124515936),(1682,262470492037476332790507159556),(1684,99135754568063921825587268),(1685,140754468831411),(1686,119687567288493311217205314),(1687,292766964819157014),(1688,13490135173),(1689,1071984270166999175),(1691,1585329197751574557),(1692,1860034478551121945),(1694,123625283051928447866822660),(1695,4685864843627626627103),(1696,4685864843627626627097),(1698,17614096554156082120668585983862038572),(1699,15089914069593136472110),(1700,1860043277261791305),(1702,1585320400316342301),(1705,15089828501747556081668),(1708,14905541226988472623148),(1709,1860056472676524126),(1711,1441187617906696221),(1712,1012738319093439244299231444996),(1713,1441187618577834025),(1714,168797668150216573936684183444274720972806),(1715,7379517332449589927959),(1717,11363487112520941248532),(1718,59847953106111429574983815),(1721,11806335077677747380245),(1723,14905446628856175190060),(1724,15089733919008555704326),(1726,62569327548896197049720968),(1727,15680241429891399876656),(1728,981897982156013608),(1729,9334863232799689334808),(1730,314467903397401870129397424169),(1734,628943056955173708860022513686),(1736,3210026235790281138201),(1740,13208364209366677250121),(1744,76775645027646455489609894),(1745,1927610467087081566),(1746,8892375605650314879142),(1750,4169428084752130891798),(1752,34154847921516098097430545),(1754,2150098845719558013830939430526982),(1755,633897843965308308550574800926),(1757,34154847921514998585786385),(1758,6752310067929776644246),(1759,1153054010859167904),(1762,1441214007528112145),(1764,29233489743258859057703015209929316687933861994518),(1765,4169401061503622692881),(1768,9445872513895646904477),(1771,1153061709319626942),(1772,128452537793668148296753200),(1773,3579060207449779937300),(1776,1441255792191217705),(1780,1139543209761308724),(1781,594280739471172763566899650624),(1782,981897982156275784),(1783,9445872508947844579485),(1784,1080990361453142057),(1786,68010121075103512023670824),(1789,131951663906870),(1791,77380661434356521609183406),(1795,1153045213558153375),(1797,11474446833129337110590),(1799,423386198627786759),(1800,77078356052839135525126174),(1801,1153060609606942929),(1803,7084410015749225414812),(1808,1261048029516038161),(1809,38387564200843729393082399),(1817,8194407950801318875095517500932140),(1822,16980517095),(1823,15089945617330784911409),(1826,80273342496821),(1827,15033172021),(1829,17046683701),(1830,423386195406520339),(1832,1540300898059345987),(1833,122113314269304002955452469),(1834,67103020796430335752716433),(1839,628946084029563747881694118054),(1840,122113314269304002955452476),(1841,1860056471602651158),(1842,114912388489348),(1844,1441187619047596049),(1845,10469416988),(1858,131954817966121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742999 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e44a481510745 0x88c0a8816c82eb 0xd24536870682db 0x5d40b6889d114a) (w 0xc1c01682df095e 0x5b60008071060a 0x165c573803502e9 0x2fd4166824d0c2e)) (q (w 0xf2c325841f0846 0x12ec06382d705b2 0x4038816d097a 0x240028307005a) (w 0x9cc48040358b5e 0x200a0bac89d11fe 0x31f20d3c34104e6 0x25e449a848100d2))) (q (q (w 0x7f60d388b303a3 0x7f60fe80ff0cf1 0x341457386890b2d 0x4460fe8110840f) (w 0xeec32589e5040e 0x12ec16b82d901d6 0xc1c0168001097a 0xc142d785990012)) (q (w 0x98450d41fd806a 0x2b4013804302b6 0x25c0d6837102fe 0x10ec22187570fd6) (w 0x3ac26183bb0796 0x524222883310aa 0x54407f82a3110e 0x24e44a4895100d2)))) (q (q (q (w 0x447a88a71252 0x140068307005a 0xd418285af0012 0x4ea013c1fd095e) (w 0x345908353068e 0x1ec0c886908087 0xb74620824902ca 0xf2c2218043030a)) (q (w 0x142a380eb0986 0x3fc0478cde8087 0x1a4156407b8446 0x257c4bc89350dde) (w 0x88c07f81a70272 0x1ec0d4883a811f 0x1ee16f80c304e6 0x24cc41d822d029d))) (q (q (w 0x7441398c8d00f6 0x3fc06384c30776 0x4641118235011e 0x1ee16f80c302ea) (w 0x1ee03d81510cf1 0x12c425780270086 0xd40fe86410c92 0xc1c0168001060a)) (q (w 0x16bc2cc80090062 0xf2c342827c804f 0x9e3298026806b 0x1faa021c2230231) (w 0x254447a88870e4a 0x10c45389291292 0x73c34780a906be 0x101c020804704fa))))) (q (q (q (q (w 0x4c42628d0509b6 0x12f40758307005a 0x19a41828111060a 0x10ec22084430ca6) (w 0x12ec07583bb0796 0x18fc3228581097a 0x42cc85af004e 0x240028307005a)) (q (w 0x164c0f88a0c804f 0x20cc07584bd0c8a 0x23d44a882a30292 0x24a44a485ab00d2) (w 0x110c5b983708087 0x130c11c86450796 0x1407581ad097a 0x33b42f5862e811f))) (q (q (w 0x1fac0478833067a 0x23bc1b588550baa 0x221c021869f00e2 0x23d4034815101fe) (w 0x445389291272 0xc140048307005a 0x23c2021c0270caa 0x81437486df10f2)) (q (w 0x3a1403d408f81fe 0x19e404780711742 0xb418283070002 0xb433c81510232) (w 0x351401b40a9860e 0x1f6c0c3822d191a 0x22b444e88a31166 0xde07f82df0186)))) (q (q (q (w 0x1bbc742871109cd 0x29dc038813d1742 0x9540558037011e 0x2c8416e81ef04be) (w 0x10bc0f882130092 0xf2c221859316e6 0x130c11c86490c8a 0x3fc05480eb097a)) (q (w 0x4021867902a2 0x34183802d0262 0xc140048031000a 0xd42ca4043804e) (w 0x341457384070cea 0x240028043095e 0xda013c0270caa 0x954055813d14ee))) (q (q (w 0x3fc16e81ef04be 0x369430786bc806b 0x164405480351642 0x12c018800d0caa) (w 0x10bc3228051008a 0xc1400784430876 0x54400286490972 0x19e464887770de6)) (q (w 0xfbc25883bb02be 0x9c1e6800907e2 0xde0168001060e 0x26ac1a9838b0a81) (w 0x1ec0b680350d1e 0x16642d785850ca6 0x32443bb86f3006e 0x57c33c830502a2)))))) (q (q (q (q (q (w 0xeec25c843b0886 0x34183802d0002 0x12c1e68031000a 0x192432083f1008a) (w 0xfbc258800f085e 0x32e201ac009004e 0x229c49489391362 0x130c06380eb0152)) (q (w 0xc1c0168001006a 0x9c1f883cd0062 0x2ccc58540358012 0x24a449c89491972) (w 0xb400080a9114e 0xfc41e68031060e 0x12ec1dd8009004e 0xd425e80eb018e))) (q (q (w 0x3a1453b82be8013 0x1352013c89d11e2 0xdac3e98743073e 0x9c47940358c3a) (w 0x7bc16e832b006a 0x17ac5ca82450156 0x12c02885911b42 0x194c5b981db079a)) (q (w 0x1c4182802d0002 0x1dfc2a44027800a 0x10ec22180270ac2 0x19141dd83cb083e) (w 0x12f4261844b0c92 0xc1c36580eb17be 0x1f82013c0050012 0x25bc01ac8f1136e)))) (q (q (q (w 0xa9c3f4403781fe 0x250c41888f30087 0x6e401b89271276 0x108c20f85030a92) (w 0xa3c56284fe806f 0x73402080470156 0x12bc1f8840709b6 0xde2818131006e)) (q (w 0x165c0f885f30bed 0x3c063846308d2 0x19d438284c30c8a 0x15ac01b83cb0976) (w 0x221c36580010ac2 0xc1c01681310482 0x13c02680090a96 0xe8a01bc00500e2))) (q (q (w 0x152c01681310482 0x20b4010404791ee 0x861b587d30e86 0x221c28180471426) (w 0x152c01681310482 0x33b2023c00100e2 0x22a4495893b00d2 0xcf431785eb0c9a)) (q (w 0x17ac676404986d6 0x1a43d082a30e5a 0x20ec41188351062 0x12e1b58049105e) (w 0x194c02382f509fe 0x1b2c00a8001006e 0x4c41828241110e 0x242a58307005a))))) (q (q (q (q (w 0x134013800500e2 0x110c1704037809e 0x12ea023c4af0cea 0x14b400786450886) (w 0x158c1de86531a22 0x212c3f081b90ad6 0xafc47787b1079a 0x3a1403485cd11e6)) (q (w 0x227447b88f111fe 0x90444386cb0002 0xc1c0168131060a 0x2402380710a96) (w 0x1584329804a80a3 0xb8a025c02d0002 0x20c43a1807b8546 0x25bc3e988a51286))) (q (q (w 0x14402585031426 0x1b2c0008037008e 0x4c41828241110e 0x242a58307005a) (w 0x13c026802700e2 0x15843298d32806f 0x284c30e85030bd6 0x12ec32284ff0042)) (q (w 0x1c400080370776 0x4c41828241110e 0x242a58307005a 0xde027804d004e) (w 0x5c427b801b1a49 0x265c1c08bd502e6 0x55c1d087390e76 0xdac16f80c3067a)))) (q (q (q (w 0x1f5c07f85d48037 0x62400d88231062 0x4c4217849d039a 0x20c200dc36b0a96) (w 0x249c49d89430086 0x124c0f8817d01fe 0x6c0078a551cbe 0x31c69986530aca)) (q (w 0x12ec38284c30c8a 0x17042f580310776 0x140c17a861d08aa 0x221c03880211426) (w 0x152c01681310482 0x1b2c00a80050002 0x139c07f88a48037 0x397c24981f102fa))) (q (q (w 0x1c14322800f14aa 0x1c400083cb0976 0x1b2c0168131000a 0x13dc36b824e8087) (w 0x7340c4815702e6 0x2694021842f093a 0x1cf42b283811592 0xe842cc86530e76)) (q (w 0xb7c061833d0092 0x187422a85c106d6 0x84509850305ea 0x4c4120888700e2) (w 0x14000854b005a 0x1012021c6cb002a 0x20c43d08cb91666 0x11c4021882f1046))))))) (q (q (q (q (q (q (w 0x84509850305ea 0x4c4120888700e2 0x14000854b005a 0x13fc00d86cb002a) (w 0xdc73284c3018e 0x9044438005004e 0xc1c0168131060a 0x13c02680090a96)) (q (w 0x328c28c80348037 0x59c08385f702fa 0x85c2b2835d0362 0x163c2cb865303e2) (w 0x345c22d845d08be 0xc1c026802d05be 0x221c02783050d96 0x8600080710a96))) (q (q (w 0x407f832b0ba1 0x152c44385f7005a 0x6e4014402780e2 0x23bc3d8884b0fc2) (w 0x23c447f88f30b9a 0x84013889d11ee 0x1dc416e83bb028a 0x191425884af0986)) (q (w 0x2fac076802f0c92 0x4038801b07ee 0x90444386cb0a8e 0xc1c0168131060a) (w 0x13c02680090a96 0x107c25a89ae8037 0x149c17a40218012 0x90427f8886804f)))) (q (q (q (w 0x152c183802d0262 0x54c41840298012 0x6340c58cdd05fa 0x1bec56487b30386) (w 0x1ce439e873f0efa 0x317c1d287e903e6 0x214c03483690e4a 0x10bc493893f020e)) (q (w 0x140c48385270a5e 0xb400082df0186 0xb8c418402f8546 0x130c3dc80eb0e86) (w 0x15842388e650c4e 0xbc49d403585ea 0x2bfc01a402f8a4e 0x54151802f05ea))) (q (q (w 0xfdc67585990d42 0x250c00486cb0a8e 0x540138307114a 0x215a017c0090d96) (w 0x14bc326892b0e1a 0x7341378b9a806b 0x127421f843d0582 0x3ac16d82d90c1e)) (q (w 0x1c1426189ab001e 0x15842b28e650976 0x54183802d0262 0xfdc01086a1060a) (w 0xde00486cb0a8e 0x25fc3be81c30349 0x31cc6d887390fb6 0xd4451884506d2))))) (q (q (q (q (w 0x3fc00a8027060e 0xb42a58887005e 0x151c1fb89070002 0x9e004852f0d96) (w 0x216c458870d1265 0xbc01b852f004e 0x90444386cb0002 0x152c183802d0262)) (q (w 0x2618280290012 0x12c42618771133d 0x840048beb01da 0x26027804d0036) (w 0x20c200dc1a51139 0x111a010c8f3067a 0x300c3744027801e 0xbe19e8a9c8053))) (q (q (w 0x4f2013c013004d 0xcf466f403581ee 0x3ac027403781fe 0x3e00781448087) (w 0xb7c0618d131161 0x1bc43a088ad113a 0x294a023c6f30f22 0x4e2024c50509ea)) (q (w 0x12e39c86e91ae6 0x15545eb850f0f49 0x30c39c87851a6e 0xd7c66a404d85be) (w 0x18f42a840518a06 0x2a63288008811f 0xb7c32a85b50621 0xb3c01681310002)))) (q (q (q (w 0x2b5412140eb8012 0x244422851106ee 0x1ccc67f41118902 0x1ab44a4413b8fa6) (w 0x18844a4414581d6 0xb3c0a286af19ae 0x12bc21c41458012 0x24ac4ae88a90b32)) (q (w 0x1abc66b86551276 0x2416780390616 0x51471e802d0262 0x134149899c8293) (w 0x41b58009019e 0x2672026c481005a 0x96c063867f01e2 0x25640268835146a))) (q (q (w 0x24ec2578e3d12ba 0x4c400482cf0072 0x23dc1b5802d028a 0x3ac34b80710002) (w 0xcd441a404d8292 0x3c41068cdf04b6 0x16cc61e803d0622 0x12bc1b5804d1256)) (q (w 0xb7c49d895d11ee 0x4c400482cf0072 0x1a5c0388e3d005a 0x2a4000814901d6) (w 0x2632780088003 0x400480a912bd 0x2641588f08003 0x33ac2dd888f1255)))))) (q (q (q (q (q (w 0xf6183804e805b 0x24ea026c871069d 0x17ba038c8570a52 0x2a631186270866) (w 0x2d4c4288529124d 0x19f43e9873319fe 0x236440588f106d6 0x17b4180830f0616)) (q (w 0x44968933126e 0x2d4a075c503005a 0x3aa0a2c36b1c16 0x27b402686ad0d3a) (w 0x24cc39c8708809b 0x1f9c5a98491132e 0x2a9c30a89271bda 0x1ab4228856105f2))) (q (q (w 0x23644788871110e 0x1342a583010616 0xb6016893710ee 0x202a075ca5d069d) (w 0x1142016c02d061e 0x19341a741498d5a 0xdbc52781ec829f 0x29bc652802682a7)) (q (w 0x221c35681491526 0xb4026854b10e2 0x46c0908768805b 0x55e0fc81de809b) (w 0x56e4538ceb1169 0x44558bcd0edd 0x2ec25e415f9146 0x138404740bb8cb2)))) (q (q (q (w 0x62c18b872105aa 0xa7c3a186ff03da 0x30dc11387d3052e 0x5962f6836f0a22) (w 0x1cda0b6c5311b01 0x108c0f541719932 0x429082f682eb 0x4ee09d8bee82fb)) (q (w 0x8220bfc5030ea1 0x1b5c4004185860a 0x1b8a0c4c0c7144a 0x39520c5c1c10572) (w 0x3a468f418d8a7a 0xc8c15e816c8323 0x37d20b6c8630566 0x28246c041a58896))) (q (q (w 0x69e4f484af131e 0x186c53984af06b5 0x226c1a481d68353 0x3c40d388b50352) (w 0x34144558a730a06 0x61444e83cd0002 0x7065ef804e8353 0x198c00d83370085)) (q (w 0x445541cf913a 0x74645a88b10bda 0x75e59c8dbf1b01 0x1f420edc5250c09) (w 0x14243de41df8936 0x1094298819483d7 0x7b62408b28832b 0x13a0f7c5391b01))))) (q (q (q (q (w 0x1a7c66041fd8592 0x81e2ef8628840b 0x1c4a104c3910d81 0x33c12b420d8206) (w 0x85e16782668427 0x13a077c2cf01dd 0xb6402740df81be 0x3b6076804e8437)) (q (w 0xc42111c2fb009d 0xd540274227859e 0x8e6590804e8457 0x13a120cac7009d) (w 0x3154027416182c2 0x91e404804e8487 0x13a127c987009d 0x336402742559986))) (q (q (w 0x9664de804e84af 0x13a12dc2cf04d9 0xca4027425f858a 0x98e1c3804e84c3) (w 0x385a01cc2cf0071 0xb3c3104267859e 0x9ce1678d8284db 0x134a142c2cf150d)) (q (w 0xdfc0274293859e 0x2161678084853f 0x13a0b7c2cf02dd 0xb3c42742a786ae) (w 0xae6434804e855b 0x13a15fc7cf009d 0x4a402740db81b6 0x4a65328820809f)))) (q (q (q (w 0x2792160c52b14dd 0x24f41518b4916ce 0xb161b480011286 0x9a164c5cd0a35) (w 0x287c350817d0582 0xb3624584528583 0x8e2167c33109b9 0x263a027c04f01e6)) (q (w 0x269445c40f3895e 0x8e639c873d1322 0x8e41d08d5f1ab1 0x13d428587610ec6) (w 0x2ebc726423989f6 0x356438d8c6f15fa 0x357c0878bc106ca 0x8e43c9867b0742))) (q (q (w 0x32472642398a16 0x44643811c85a3 0x19d421683b2823b 0xfdc326876b0d62) (w 0x12bc6318cc90eca 0x136a08ecc87023a 0xb8409380a10f7e 0x47425781278a46)) (q (w 0x28400942d5990e 0x4e64380b9139a 0x304c3b2864d057d 0x148c4e48c87049e) (w 0x2862948d05095e 0xb540508c9901dd 0xc4a009c4af0026 0x1e8c25d83b3022e)))))))) (q (q (q (q (q (q (q (w 0x12bc0988d3101b2 0x12842c640a1990e 0x374170812707ee 0x12bc05080131952) (w 0x12bc25e8c87023a 0x28641588fe8027 0x2e632e85310d19 0x476081850d13e5)) (q (w 0x18a466489310ce9 0xcd466f41278026 0xafe53287e2849f 0xe840878d5f03f5) (w 0x7f60fe870283f7 0x84216ac12911e5 0x40c143421189ea 0x41c46d42d783f2))) (q (q (w 0x12c40074107886a 0x301c09c400f8966 0x189c5e78caa85b3 0x4d2152c2a5090e) (w 0xb6e07f81f9188e 0x26942b480c90e5d 0x14241eb8a9e8193 0xb86390871885bb)) (q (w 0x7ba171c5ed0129 0x2ec26b41ef8a66 0x2f9c52181ef004e 0x12bc43184d11412) (w 0x48408d817085eb 0x2aa08dc4af09b6 0x2e0c53387db051e 0x17b45cf8a490f5e)))) (q (q (q (w 0x22ac2ce8185113a 0x194410d41718002 0x22c4355867105f7 0x10ec22088a902e2) (w 0x12f425d80450886 0x7bc45388b507ea 0x12bc294853b0a72 0x46c23383cd1146)) (q (w 0x218c17c82f50002 0x1cdc14284b68237 0x33240c88243123a 0x5c62578001097a) (w 0x22d40b685bd13dd 0x1a5c0ba83e082db 0x28242688863034e 0xde44544191895e))) (q (q (w 0x64445a8511034f 0x4c45888a70352 0x4455817109a2 0x46c4228185113a) (w 0x22d40d481a682e3 0x22ac26881911162 0x21140c2889d0002 0x5c468385030236)) (q (w 0x4444004191895e 0x136c64581171136 0xde465a83cd114e 0x22c465688a90b7a) (w 0x61444e80011156 0x341c281811b108a 0x64445184af02e2 0x152c13e88ae8223))))) (q (q (q (q (w 0x12bc0b88d07000a 0x45e0c8811b0ce6 0x86c0a3817b0525 0x45c453812703ae) (w 0x44435587c9097a 0x6440b8800b095e 0x464000819102da 0xff45998e208017)) (q (w 0x12ec25e83bb018e 0x1f6c5a0800f07a6 0x11c424d88a31002 0x158465281b70372) (w 0x445586050aca 0x44635b800b114a 0x2dec22f8d0b1169 0x20043ed8d811146))) (q (q (w 0x6e455382cd063e 0x15942b088b1036e 0xd3c35681490222 0x227400088ab0682) (w 0x44600588a5030a 0x124c1e98b410e01 0xb346c088a3195a 0x5242b08471154e)) (q (w 0x3e400088ab0d5a 0x444422800b114a 0x1f6c5a08484822f 0x226c1b480368237) (w 0x70c41186370c56 0x228c65683d30236 0x61444e80011156 0x22c400588a501f2)))) (q (q (q (w 0x1a8445a40379166 0x128c00d856102a6 0x227400088ab19f2 0xb342b0401b830a) (w 0x2e5c45a86a105ee 0x45c01b801b063e 0x61444e80011162 0x444422800b114a)) (q (w 0x1c042cc815a8037 0x129c1e98b4102be 0x32942b088a308e2 0x22ac07c801b0d6e) (w 0x22940c2889d0002 0x444422854b0016 0xda4081824e8037 0xdc181889a806f))) (q (q (w 0x200450581bf1046 0x22940c2889d0036 0x6e08888450016 0xc7c0e7849d0349) (w 0x1d0c1b784d90742 0x2c45282370fa6 0x22c40c2889d1166 0x1a8435b81d1116a)) (q (w 0x6c2b185650d5a 0xa2a00dc111108a 0x44608c869710c6 0x38ca08bc4d102a1) (w 0xce4197871f052e 0x155423b87611cc2 0x13d46ad87390f0a 0x45c45882e309f6)))))) (q (q (q (q (q (w 0x4455889f115a 0x227408c800b114a 0x229c0058a6d030a 0x44608888b50036) (w 0x388c45181091089 0x244c34b88b512e6 0x4455886301c6 0x45c458889b113a)) (q (w 0x229c08c81111046 0x61400588a50036 0x46c40b88008237 0x227400088ab1136) (w 0x22d400588a5030a 0x6c45381190282 0x5dc0d0411b90c6 0x6b46268097099a))) (q (q (w 0x211407c81648293 0x3843ed823f0292 0x22840ba89130b32 0x17b445186551952) (w 0x227c456861b12e6 0x61444e80011156 0x208c0a08a6d116a 0x200443181190222)) (q (w 0x2c452811b0606 0x22c2070c01b114e 0x2294070811b822e 0xa9a070c1190016) (w 0x25cc45188a90ca2 0x22ac07086ab1162 0x22d400588a50002 0x46408888230282)))) (q (q (q (w 0x6e431801b114e 0x11ac18f84110155 0x36042f68c71196a 0xd242b6886d04ca) (w 0x19c463f8bf5116a 0x51c113821b13ca 0x2bec0ba82cd0ad6 0x227400088ab0d5a)) (q (w 0x186c00d8503030a 0xe8419a87e281c3 0x1f4c08487431046 0x205c1618c1b1002) (w 0x22ac431867306d6 0x22940c2889d0002 0x226c00d85030016 0x244a00dc0e1114e))) (q (q (w 0x36b402480470312 0x964400882301fe 0x2c45281850fc6 0x226c00088ab0c36) (w 0x22d434b80e1114e 0x99c3cc40478036 0xeac48980e304b6 0x1a5c023822713ca)) (q (w 0x614000801b116a 0x26b4315401b8c36 0x2c45281510036 0x46400588a50236) (w 0x285c1d486a88017 0x20ac30d8399059a 0x9a00dc05907f2 0x2c04520864702ea))))) (q (q (q (q (w 0x9a023c6b50392 0x6d43358b5f1602 0x17b42bd83770ff6 0x20ac40985a30c36) (w 0x11c000802d030a 0x6c1fc86b50a96 0x166331827e808f 0x15aa016c3f90059)) (q (w 0x1ad40ba82cd14ae 0xddc3a5895681c3 0x194449d88570072 0x3845378e070a06) (w 0x1ad41cd88430142 0x4c400d867307f2 0x2c02c8013008e 0x208400dc26d005a))) (q (q (w 0x15842818ccc805b 0xf4c4898c59018e 0x23e45018b890b72 0x23cc00086ad0caa) (w 0x207201cc21d07f2 0x20643fd89770a5e 0x3fc66640478a06 0x140c1e98cd3008e)) (q (w 0x9cc07f89b2808f 0x31c2b08503008e 0x19542dc891318b2 0x11e1fc86ad061e) (w 0x299202cc1b70c8d 0xb401c803d008e 0x2fd45ba403985be 0x32ba023cc7f0cda)))) (q (q (q (w 0x942b585611842 0xd0c319863118b6 0x130c4df80930882 0x964115821b0f92) (w 0x195402382270b7a 0xb7c0a880010d5a 0x38601c83f9005a 0xfe40708151057d)) (q (w 0x3fc37e40398072 0x37fc12d866c81c3 0x22345cf41118cae 0x1b94366820a8233) (w 0x4941078dbc8237 0x56e03386928293 0x449e834d1285 0x16dc01c892682bf))) (q (q (w 0x22fc49d41658856 0x5960b288db02db 0x24e403ac0751275 0x59615f880d02ca) (w 0x346068805d0c75 0x5940b8c0c10015 0x5de0168b6282cb 0xafc40680750015)) (q (w 0x15dc6ec86ee830b 0x1a45a186c5027e 0x214a0c4c2a30b46 0x21ec0a0852f058a) (w 0x57c4a382bf101a 0x4a4479800b02ca 0x2032094c16d11b6 0x24e203ac2bf00ea))))))) (q (q (q (q (q (q (w 0x299401e8129030a 0x1160228a728253 0x2be20afc00116a1 0x15fa0b2c5a303f2) (w 0x17b42d1898313ce 0x6166ad87ae82db 0x348a0c8cba30cd1 0xf820d0c5390a66)) (q (w 0xfa42578c870176 0xd9414c87208177 0x43c6a383a1074e 0x696000893c821f) (w 0x69e2988537004d 0x2bdc035807d02a1 0x236c08480e301ae 0x1f60a681bd10d6))) (q (q (w 0x12bc20f83f50405 0x7e00083cb003e 0x7a0d4c6a5141d 0x7e00983b30cc6) (w 0x5ec3c382930435 0x1ac40238a351b7e 0x4c1e5801f1126 0xeb200fc3b307ee)) (q (w 0x1d9c60581510072 0xecc00f8783078a 0x1344449401f8eca 0x7c1fb83cb1456) (w 0xbec5fa401f8766 0x134435583cb097a 0x1d941fb8a2b1126 0x5463c183b3095e)))) (q (q (q (w 0x20aa0dac7a30765 0x21aa0dfc3f904a2 0x1de440b81c9917e 0x21bc00083630f52) (w 0x1d941d983f7037e 0x54400f87bb036a 0x1ea467b81c8837f 0x5443b283b30002)) (q (w 0x6fe0df8767036a 0x205c43b8363112d 0x21bc3e0878f00ca 0x8f418582b70602) (w 0x1eec0ec8c3500aa 0x16e40da8151003e 0x1ea40df800b07ee 0x187a0e4c3b30002))) (q (q (w 0xc043b3878f01fe 0x54444b869f033a 0x6fc00583f7036a 0x7241d980010f52) (w 0x1f043c58b54839f 0x162c20082b70eb2 0xeec3b383cb07a6 0x2c1fb85b90496)) (q (w 0xecc00087a9037e 0x1eec28586730392 0x21ba0e4c151003e 0x20ac0e8c78f102e) (w 0x9440e483f90602 0x6d40a8801f0f76 0x43d481bf0016 0x21da0dfc1cf0766))))) (q (q (q (q (w 0x160c3d4859d06c6 0x16643b283f7112e 0x2c18081d08393 0x1ea42ce859f1056) (w 0x7c3dd82510002 0x7240da81510eca 0x7e33a83b3037e 0x7c1fb81170f05)) (q (w 0x3041fb401f8ed6 0xb3200fc01f0ed6 0x1a840be40c18942 0x54629481a0822f) (w 0x62a0bec1ad0729 0x17043d6418b893e 0x45605f81148343 0x36a0dac509079d))) (q (q (w 0x6f403540db8022 0x63e243818e80d7 0x20a027c1ad009d 0x4c042408383ca) (w 0x6f6187800a810b 0x2a0dfc5b90015 0x16ec00541c98562 0x746180800a839f)) (q (w 0x2a0ebc30b0015 0x8ec00541d98552 0x1de03b800a83df 0x2a036c06d0015) (w 0xf4005407380e6 0x2e11e800a807b 0xaea101c21d0431 0x8742de4219843a)))) (q (q (q (w 0x87610e82268477 0x174a00fca2b003d 0x44b142279a3a 0x240426888f0847b) (w 0x19b211fc0a11056 0x23e2121c65906a2 0x92e0008813061a 0x2b2128c69905e1)) (q (w 0x202a01fc0b1007e 0xbfc40242938f1a 0x195411d81bc854f 0x391c41042a98002) (w 0xade2bb86948563 0x1dec0ab83610105 0x348a041c2e519b6 0x3cc25789e91412))) (q (q (w 0x3cc1f4825681e7 0x5b2079c4af10fe 0x48428184db079a 0x2c720abc4af1a12) (w 0x8740df416d8546 0x34ac0a442578856 0x11040b785451bde 0x12ec25e8cd10796)) (q (w 0x12bc00281251a12 0x7a002c6ab0f92 0x3a651a8af701d2 0x112092c4af1821) (w 0x1b410f40418082 0x1740f286c2808b 0xa8c6ac85c48293 0x1bc439d811a843f)))))) (q (q (q (q (q (w 0x87c6b58727147e 0xa8c2d181490d9a 0x87e2928b9c8293 0x18642f082190c71) (w 0xaee36383888433 0xb0e4b48cf711d1 0x18e2162c4910c69 0x18d2166c49b0bc6)) (q (w 0xb8e59c8b591b7e 0xb96335852d0c69 0x1072178c6cd08e9 0x2f5417842f59c7e) (w 0x9a178c2df0186 0xfc057808d0136 0x2362ef8634807f 0x44003800d003d))) (q (q (w 0x18d429882ba800f 0x1a641598251171e 0x462988634801b 0x16c137843d0951) (w 0x203a02dc08b0162 0x3042b5409b95d2 0xf6c05c8634815f 0x18d2058c2b30d32)) (q (w 0x57402740b98a6a 0xf6c008404f8a6a 0x4634c8c190566 0x364af800d1069) (w 0x32fa128c50908f1 0x3412137c5eb06be 0x5464381a70176 0x1b403b83f6802b)))) (q (q (q (w 0x1de072801e80db 0x1f6474807d0fbd 0x141c23d810f0839 0x23ac0e789ee8177) (w 0x6f440540e591b2 0x73c4f781428577 0x6f440242f78576 0x1e443cf875485f7)) (q (w 0x4e65f881388603 0x2c5a0dfc1bf0ca9 0x136c3c483cd1562 0x9f424081210aaa) (w 0x152c22089d3126e 0x19d41e583bb0a06 0x1c25782f91932 0x97450c819a860b))) (q (q (w 0x15c005885f051e 0x73c52182f701ca 0xc141fc801503a2 0x39602084af15ce) (w 0x155212ec1d11009 0x24aa0f6c48103da 0xf340f6892d0232 0x152c13e812109b6)) (q (w 0xeec28184af0002 0x1aca090c3cb0ce6 0x103410b8249049a 0x2ef420c845d004e) (w 0x7440e781ed87d2 0xf040728121190e 0x32640748af70082 0x425782f90cea))))) (q (q (q (q (w 0x2582072c00702e2 0x202a090c96b0b36 0xbc210bc8130b42 0x17c1b587430e66) (w 0x11fc4b188e10f22 0x92624085a10aaa 0x924496859b1255 0x85e281814d042e)) (q (w 0x48410b8c8703d9 0x74401880410782 0x27bc0748af7018e 0x3942cc82f9146a) (w 0xc6003800102e2 0x274c0a085310119 0x99a046c0070566 0x1a5c0d381110bca))) (q (q (w 0x44e9814113ca 0x452072c08d000e 0x33446438635177a 0xa140b780ef024a) (w 0x64c1934115895e 0x6f408a4121866a 0x42578a351932 0x3dc69740318062)) (q (w 0xc60188344824b 0x212406e8a431c89 0x204a06ec4af104e 0x20d20b8c83701c6) (w 0x46a0c9c81101c6 0x153a08dc7430de6 0x17a432a41ed8002 0x195c34b8190842f)))) (q (q (q (w 0x9367258249895e 0x19440c981891255 0x99c63180dc84cf 0x12bc151834d064a) (w 0x28d464c88250782 0x269c1268167095e 0x25e443989ba81bb 0x27fc4b0424d81ba)) (q (w 0x99e41f897b066a 0xa16328830311bd 0x326408a83c1069a 0x99c00084af146a) (w 0x374126839b01ca 0x7b432780311542 0x1944006896081bb 0x59c51a80e3043a))) (q (q (w 0x14074400d800e 0x1612b800709a2 0x34339854b12be 0xe6c018864f01ba) (w 0x452006c14d0ca2 0x42578a351932 0x25840fc8aaa81bb 0x39418188df106a)) (q (w 0x194406e895f0736 0x7b43278031001a 0xb8c0bd8126801b 0x1aac3288949146a) (w 0x456353894a8063 0x2522126c23b0ca9 0x5341248651010a 0x34444800d0062))))))))) (q (q (q (q (q (q (q (q (w 0x2160c282688063 0x16a0a6c7cb1305 0x564036801f0056 0x6b40c08183008a) (w 0x22c0e48359048a 0x1d0c6f0402b800e 0x124c24e8634808b 0x186415a82cc80b7)) (q (w 0x96c10c865b04a6 0x177c24d82071766 0x39400081db0c6a 0x1b600388830d5a) (w 0x104a072c03101b9 0xe6c03686ad0026 0x3940de8e471112 0xb8a006c00d0062))) (q (q (w 0x28d409386b102f6 0x122410f86348063 0x652036c6b103be 0x128424d86350c02) (w 0x12072c1a91122 0x19cc06e84d10332 0x1fb42418090800b 0xd12048c6511022)) (q (w 0x2cc46d14005800a 0x9f40268a73079a 0x19cc1fc84810796 0x166c47a83bb0a06) (w 0x4ec425404d91ee 0x23c46318a4311a6 0x23fc47c85ed009a 0xbe400088f5100e)))) (q (q (q (w 0x1c2578c990cea 0x153c16c8982809b 0x2e342f6866082b3 0x5644098811100a) (w 0x994078823f0156 0x11742358cd107f2 0x18d40cc886d0ada 0x32ec05981d70486)) (q (w 0x10402682ff0d5e 0x3740748503018e 0x12bc17c8675146a 0x198c0028001001a) (w 0x3438b404d800e 0x19440ab885681d3 0x153c2f68b3d0276 0x209400082ff0ffe))) (q (q (w 0x3a454680dd146a 0x1344448005009a 0x1602680e903ae 0x240a026c08d1c95) (w 0x318406e408d8492 0x3746308e4a81d3 0x23ac63088268277 0x13409d808c82af)) (q (w 0x62c048404d801a 0x19540ce85990796 0x19d430d86b91056 0x2bdc64c8e450082) (w 0x8ea046c4af01ba 0x1a8c0d38655078a 0xbe433a808d1c96 0x1c5c0eb80070002))))) (q (q (q (q (w 0x136002800d009a 0x23d44aa80e907bd 0x160068005009a 0x2d6431a843b0ce9) (w 0x3740e288850ad6 0xbe2002c0050d76 0x14043404d800e 0xc340434005801a)) (q (w 0x28c2002c00d000a 0x2dc333400d88fa 0x48c09f82750632 0xe841098173074e) (w 0x2b4a046c335019e 0x1c1204091800e 0x3760038a38816f 0x3022074c00702c1))) (q (q (w 0x1c130413b800e 0x5860038dee82b3 0x2e3a0b9c0070345 0x1c6e84183800e) (w 0x6060038180830b 0xaaa0c5c0070519 0x1c0844195800e 0x666003838a8213)) (q (w 0x1aa0d1c0070515 0x1c0a0406b800e 0x1e003804e8283 0x232027c65109e5) (w 0x8c2046c7290df2 0x2ea0d3c1f504f2 0x169c4ab40bb96ae 0xd3472541a98b42)))) (q (q (q (w 0x72619a8326838b 0x23620edc6970551 0xd342a741df8606 0x23d20face4b0782) (w 0x84e00982078562 0x1a439580bb027d 0x2ee0348b4508e6 0x20da10cc64f047d)) (q (w 0x1c6210fc8590bf6 0x7546a98d2d0f56 0x13ec07a860900be 0xf4c24080cf0c6e) (w 0x8c63d5855480bf 0x8fe16e8477145d 0x7da120c6db074d 0x1f9409f81d50f56))) (q (q (w 0x18dc07a80cf0a16 0x10746bc872a83ab 0x1dda0fbc47b0a02 0x3d40fb8a950236) (w 0x142c70789891572 0x1a42d281b507a6 0x60e0c18c528237 0x10520fbc3651581)) (q (w 0x6460c88e130972 0x9261e985a51571 0x482129c9fd0391 0x36403b42578a16) (w 0x19c241824880ef 0x2f5c0f5841c80cf 0x1ce43c2810f1a9a 0x43e1c685fe81b3)))))) (q (q (q (q (q (w 0x412580ff11c1 0x20fc4b9882e84b7 0x202a130c83b106e 0x99e4b98e631ace) (w 0x1fdc3f589730fcd 0x9d63f487f30fde 0x9e640c89731015 0x238c46c81d511c1)) (q (w 0x9f628580c30242 0x37ac13e82571009 0xa2e07f863684fb 0x20744b5893711d6) (w 0x237213ec26104fa 0x23d44a580e181c2 0x9f404d892912aa 0x9f600080050252))) (q (q (w 0x74213cc2791025 0xcd4000896704ee 0x246c4b681d484ef 0x9de285827712e6) (w 0x4fc38c80191ac1 0x28fc374878505a6 0xcd40a68c851ab6 0x142c3a280f5019e)) (q (w 0x2414497892d1266 0x37ac13c800104ee 0x1bcc04640198002 0x742046c7910e86) (w 0x23d40a6c3351176 0x9dc18e881284f3 0x1b244bc42778002 0x1411980010c9e)))) (q (q (q (w 0xbfc47c42338d06 0x1bcc64d88e104ee 0x120413985550f22 0x4a4285800112e6) (w 0x75440c4277800a 0x9dc4b3891b12da 0x98400281290002 0x75600080050252)) (q (w 0x99c46c86e91935 0x24cc17f82679016 0x99c00c8001125a 0x9840ea892d1266) (w 0x6600080050252 0x9f44758cf703ad 0x644b5881d126e 0x75600281290002))) (q (q (w 0x240c02f808d15c5 0x12042d081d505fe 0x248c4ba897b126e 0x98400c881d12d6) (w 0x6600281290002 0x9e202fc9b11935 0x33c02f88dd05fe 0x24a404d895107a6)) (q (w 0x1409480011296 0x75c67b821480bf 0x6402f8832811b 0x6444482330033) (w 0x120412981968033 0xafc285800112e6 0x95c6fd405f800a 0xc340008deb00be))))) (q (q (q (q (w 0x9847258005057e 0x17e00282bf0002 0xafa0eacdeb1205 0x24dc0ef800504ae) (w 0x98418681d500be 0x2ba40008005057e 0x140c11840198032 0x12040f6805f8282)) (q (w 0x8ce14588e6842b 0x410a89671032 0x44210ac0050252 0x376c42c82538722) (w 0x4a40008273019e 0x502130c697000a 0x17c13042678a06 0x14094848105fe))) (q (q (w 0x216a02fc019042a 0xbfc31b80f904a6 0x85402f89671032 0x4a400c86970002) (w 0x99c46a405f800a 0x207c17f8252842b 0x85407f80f9104e 0x20dc3fc883b0d2e)) (q (w 0x17c00281290002 0x5fc66a405f8032 0x33c07f899d06be 0x143460b885082ff) (w 0x94c14942618a06 0x236417f82610e8a 0x17c405882f02fe 0x4a400c86970002)))) (q (q (q (w 0x76c00c405f800a 0xa2c4a5401980be 0x33c0a6405f8002 0x53417f88f4829b) (w 0x24a4419805f11ba 0x4a400c809b12a2 0x299200cc345000a 0x142c725405f800a)) (q (w 0x3460f280d0829b 0x7220bfc751084d 0x50c2f6836b071e 0x23ea0e4c1ed1406) (w 0xb820edc815061a 0x1e141ba8373067e 0x94e6ad874b0e46 0x986481830d1039))) (q (q (w 0xba40698d3d0e31 0x77464282530f0a 0x30c0ed82611ab6 0x7b40e481c503f2) (w 0x5340bf8427029a 0x48447340d380be 0x53406980a112f6 0x34e02f801907f2)) (q (w 0x48640d830d1201 0x25a448081f903ad 0xd7c4cb8cd505d2 0x3fc64d899d0dd2) (w 0x234a0e4c0cf0002 0x14340e488e91c22 0x5fe0bf86730a06 0x1e4466a81e11a25))))))) (q (q (q (q (q (q (w 0x1bc4379835f0e82 0x140c19a8c9b14b6 0x73a0e4c5090a0a 0x76e34b8655043a) (w 0x7243a841dd91d2 0x30c0bf839b03ba 0x73c32a417f8262 0x2cb447382ad0393)) (q (w 0x23da0bfc13102fe 0x7763288811061a 0x7860e789ef06f5 0x5a44ab81f90105) (w 0x1ecc4af800113de 0x1cf439f89971592 0x7843288bc90e72 0x109c0ee83c1066a))) (q (q (w 0x17c00c80d302fe 0x20e16f8c828033 0x3d46a98afd0dd9 0x72a069cd3701fa) (w 0x8a45e580d30762 0x27e4169813f0442 0x292451f89a50f66 0x1cec39e873f0e82)) (q (w 0xa8c5e486d90e72 0xf0419a80d1019e 0x34e0e880010106 0x34c32883031021) (w 0x66327805f0032 0x1b3402e81e503d1 0x393407e8149065a 0x34e28585a30b92)))) (q (q (q (w 0x6672380191cd5 0x75c478803911a5 0x642a58887000a 0x524136821c8293) (w 0x642a588870262 0x8ec0e841498c9e 0x44ec81698caa 0x640a4864f0a96)) (q (w 0xc3400d82a68293 0x23fa0bfc54b110e 0x2a9c483826100c2 0x1dc2b2856b0a06) (w 0x5fc4698807028e 0x221c4ec8afb1406 0x2032030c24b0a96 0x193c0304077857e))) (q (q (w 0x2062030c0190292 0x21f20e5c8ff061a 0x1860a4806105fe 0x152c00281291111) (w 0x24b401c88e08293 0xb920f2c0050002 0x6e42b2856b154e 0x36ec07f81070fbe)) (q (w 0x1406783350c6e 0x44449b41e98d5a 0x3fc127835f06d6 0x1ab40f281e911b2) (w 0x5241cd854b110e 0x193c000801900c2 0x250c11989328223 0x4002811112ce))))) (q (q (q (q (w 0x221c35681688223 0x52632780010a96 0x2012088c0190222 0x9020b4c1bd0072) (w 0x18d427486690b96 0x15944428471154e 0x2bec10e81470ad6 0xa8c35683350736)) (q (w 0x221c0b481e5994e 0x5a6002854b0002 0x6dc335805b0ad5 0x64327816880b7) (w 0x6f20b4c11100c2 0x42a5888703ca 0x640b4880b0c9e 0x640a4811100c2))) (q (q (w 0x221402d84aa8293 0xdc0a3885b0ad6 0x1ab418188e715f6 0x2064327854b110e) (w 0x1408880770292 0x109a01bc01900c2 0x6e041821d0036 0x5d4060856b028e)) (q (w 0x1ab457d8655039e 0x16e00c854b110e 0x2ba030c6ad0391 0x2bec10e814702ea) (w 0x152c44380610d5a 0xdc02d839b0032 0x32f44c1896080c3 0x3bc4e380bd017e)))) (q (q (q (w 0x27fc011873912ae 0x15842818bad1792 0x5d4063816f0182 0x2ef4181800515f6) (w 0x640e880010d5a 0x642a5888700c2 0xf0401b805b066a 0x251200cce6b0c9e)) (q (w 0x75c04340238252 0xd7c0ca8274806f 0x238412d81e30102 0x216428581af05fe) (w 0x1abc630822f12d6 0x25a4125848106a2 0x64000894b125a 0x16e01b80050046))) (q (q (w 0x33dc46e897302ad 0x24dc08f88d880c3 0x318417f80611252 0xbfc161406182ce) (w 0x8c00c8061126a 0x16c0008037000a 0x25cc630826080c3 0x18404d880b0242)) (q (w 0x8c00c830d00b6 0x1d6c616405b800a 0xa04403406187a6 0x27840a0850300c2) (w 0x23e448081d50902 0x16c47a88f11bd6 0x8c00c8001194e 0x1f7a02dc037000a)))))) (q (q (q (q (q (w 0x391c2d182a5023e 0x18d41328e4b014e 0x10442b680c710da 0x244c32a85cb0166) (w 0x318417f867118fe 0x641a886af0486 0xdc02d81ed134e 0xc3455680050046)) (q (w 0x33dc205405b810e 0x28447f81cb03ae 0x8c000805b12ce 0x2da4366405b800a) (w 0x1bcc4c88e53198a 0x15543c887850e86 0x186240850b1c1e 0x2d842f581a91649))) (q (q (w 0x1e443a183a106be 0xcac28185cb0aaa 0x1a5c4f2814113a6 0x2454240806112d6) (w 0x3632030c00112c6 0x74447089ef01fe 0x4030892d039e 0x2060de881280c3)) (q (w 0x44a5896900c2 0x20e4b98a6080c3 0x20c49481d101c1 0x62c568408380c2) (w 0x267401f809706be 0x7bc48980c7104a 0x372015c02b035a 0x2a048c1d90122)))) (q (q (q (w 0x171a015c0910056 0x3fc0ec8181018e 0x25c329800a812f 0x19456682750056) (w 0x7c4281805700aa 0x235410a870110be 0x407f81790cbe 0x1842d083d30106)) (q (w 0x64002802300b6 0x2934592400b8902 0x140c2e581070726 0x5044e98215030a) (w 0x2c47586570d2e 0x20c03085a10902 0x16c00280230032 0x21b470980ac8017))) (q (q (w 0x1f9c0d68091013a 0x140c092818f10a2 0x5044e981850656 0x236432b869713ca) (w 0x64041800b126e 0x74402d80050046 0x1e6c6728b608017 0x133c42a87730332)) (q (w 0xcac28180ff1b22 0x27940a083ab11ba 0x7441e985a10d2e 0x20c005892912aa) (w 0x14011805b00c2 0x205c213400b934e 0x73c4f781d11c96 0x15e24786348057))))) (q (q (q (q (w 0xf343f58419147a 0x1b4439c8c910e12 0x140c3988997159a 0x388c0a28b5310aa) (w 0x1cc015895511ba 0x1401189ef1142 0x2c4d381d1039e 0x14011805b00c2)) (q (w 0x5040a1400b8032 0x2c15d402b8a06 0xac240823080cb 0x2afc633402b92e6) (w 0x20e2f6836b16e2 0x35b41e68b9f1021 0x371454b87d503e2 0x1f343a187330f2e))) (q (q (w 0x1fec63380f10fa6 0x17b4711836b0106 0x1cc17d81bd103a 0x1940f081d11142) (w 0x6401180610056 0x16c002800b0136 0xc6a005c00b06f6 0xccc027402b87a6)) (q (w 0xdb41b28bc904d2 0x31c439c87af08fa 0x17b42858e630c4a 0x7d2027c5a30546) (w 0xe6c00082df03b6 0xcac06386d880c3 0x392c34b89e51226 0x13e0f682a3009e)))) (q (q (q (w 0x11245db87d30e39 0x3f406981331af2 0x168c28585ed0c4a 0x321472840658546) (w 0xa8c28587c700ca 0x17ac0aa40658b46 0xe445b0832b0b96 0x236434b89e513a6)) (q (w 0x1ce15189370526 0x9c2041c0651c95 0x243c324820f1532 0x5040ed8c1d030a) (w 0x228404186570d2e 0x3c407f806500e6 0x7b42d1802b009e 0xe6c00280230032))) (q (q (w 0x269c02d81310016 0x21940cb402b9c8e 0x34fc470404f8002 0x4084830310b2) (w 0x23841b58dca80cb 0x3c4035830304ea 0x25ac2858065009e 0x35c4898af70d2e)) (q (w 0x59c000881302e2 0x64002809b0546 0x1960ef880a809f 0xd3403281091559) (w 0xc0c42440658032 0xd3419280650ff6 0x2c027809b0546 0xac002802300b6)))))))) (q (q (q (q (q (q (w 0x1ae07180a480cb 0x182039c80b126e 0x23aa030c1c500d6 0x64a035c81d0606) (w 0x244c19580c713fe 0x184035869713ca 0x640b3806500e6 0x16c005802b009e)) (q (w 0x189a030c0050046 0x274c28185cb11ca 0x25cc24080cb0282 0x13c2d1806107f2) (w 0x26c00582a30046 0x269c02d80050056 0x1cfc2f58d7e8017 0xd642e58bc90276))) (q (q (w 0xa8c4f289d30656 0x2c1e0402b8d2e 0x72401c88f08017 0x1ab40eb81d111a6) (w 0xd3c09880050036 0x5ec210401b8016 0x2bec35681c9008e 0xac0428e4a809f)) (q (w 0x140c0bd86710b96 0x5d406085610ad6 0x168c10e8cb50476 0x45400d839b0546) (w 0x4c435680010a96 0x2c1a7804f15f6 0x2ab200dc3c10032 0x6c1a78afb01c6)))) (q (q (q (w 0x2e32780190016 0x2a00cc61312d5 0x21e4443401b837e 0x6c355864f11d2) (w 0x31402f80370016 0x744005801b0c36 0xde67b84268057 0x19ac17287b50c69)) (q (w 0xdc0f6404f9b7e 0x87201bc02b00be 0x2c30d80371056 0x2ea01bc1310056) (w 0x16e06783350472 0xda030c1b1009d 0x46a032c08705fe 0x264c2c3405b80b6))) (q (q (w 0x3092035c3af1ca2 0x16a039c5c1196e 0x142c03580730c9e 0x10c43b0405b8b4a) (w 0x1d643a085870416 0x1c0409e86ef0de2 0x144c1e985a500d2 0x7dc636406b8a2e)) (q (w 0x33c19a896501a2 0x33a441a408380d2 0x3f4041894910ae 0x33cc281806b01ea) (w 0x19402d806907a6 0x1aac02f802b03da 0x18441a406b8016 0x3d4041894910ae))))) (q (q (q (q (w 0x33cc0358e0f1312 0x19402d806907a6 0x1aac02f802b03da 0x18d2030c6510016) (w 0x184444406b893e 0xac0f6806500b6 0x16e276826b00be 0x129458f8c31003d)) (q (w 0x2c268892a80c3 0x193c4d3805b0ca2 0x24ac2ad894880b7 0xf0c6b087488107) (w 0x1bbc4c8875918ca 0x1944068813f0dd2 0xf4c2d28069019e 0x21e0008956810b))) (q (q (w 0x2582042c3350109 0x214032409180b6 0x19602f802b03da 0x2c4af81831069) (w 0x2443278065006e 0x140c15b40658ca2 0x13242bc857d01e2 0x1bcc4c88a490dbe)) (q (w 0x161c1c8875d0ea6 0x1941d78923109a 0x7b42d283d31316 0x16c01b802b00be) (w 0x262407c885680cb 0xaf40d18d190a06 0xac03488890d3e 0x258402f81ed07a6)))) (q (q (q (w 0x2c01b805b00ca 0xd8c496402b8ca2 0x182032c00112d6 0x16c7254061879a) (w 0x18d415e884680b7 0x6741048391040a 0x2c01b805b0d3e 0x60c42340858056)) (q (w 0xa4c2868745105e 0x4c40ce808510a2 0x1a7c02f80370056 0x24da01bc00b00b6) (w 0x20a02dc9550ab6 0x2c015805f8ca2 0x1aac1bd802b806e 0x6e00d864f0016))) (q (q (w 0x77201bc1bd04b9 0x352406c40858056 0x332c54d80d88123 0x1403b83d3102a) (w 0x25e01580011026 0x27cc22c81f119f9 0x7c45b740a587a6 0x57431a83850c16)) (q (w 0x43c0cf853f00aa 0x27405280f102e6 0x584122838d055e 0x204404b87f9035a) (w 0x16942a5800b0d56 0x19c3ea8d85100a 0x1dc28580011026 0x6c546802b000a)))))) (w 0x4bc02b010a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,19949194611137382822494212),(2,1761333),(3,77077101390495557019115572),(4,109958679560256),(5,1966133),(6,18777495616067495222860172621615841324),(7,14161658060),(8,1148557009375387838),(9,15101255881),(10,1148557009308278985),(11,153933305790469),(12,628943060570866151695617171481),(13,434216),(14,34155733401252737667211269),(15,9798992004),(16,7896071240446439505981),(17,14362312790),(19,131956026753228),(20,1265581318641999894),(21,434201),(22,139103321989175),(23,4686035980413466624029),(24,1139543211977138333),(25,232759023920552554471440326663),(26,1261038134314082312),(27,3624206360),(28,1139534415144755255),(30,426024),(31,4868318109604165922084120947654791),(32,14429528199),(33,10537312308),(34,1950162550084083753),(35,140754468536508),(36,436899197472710678),(37,124522790807472577557241878),(38,1818839),(39,1153054010858799263),(40,140204711862335),(43,981899631423725713),(44,1139543211976679577),(45,1144046804959756360),(47,132497594187829),(48,8892375589152271507527),(50,132499607699528),(51,31133418946813199529615377),(53,1085487370991157393),(54,1139543211977195735),(56,1013432518416449566),(57,38387342844427242545274953),(58,117654254436393),(59,14362001432),(61,11806479219254303727645),(62,55011991564230329545179152),(63,38387564236878025916399665),(64,126450682626072),(65,132497862819912),(66,524341),(67,835684),(68,89464680084040121072164881),(70,67706966805555229686833177),(71,4685968444013859799102),(72,1416241616946047119617396872564378750106804253),(73,108313439338637),(74,572017632325910620),(75,76772656294761361090093109),(77,15033171992),(79,1148541613527785617),(80,131948912115776),(81,139654889193573),(84,500914421643819640010615308132436888911916),(88,1148557009375576279),(90,28412155085388391460806675),(91,139100905914420),(92,1148540514352070815),(96,123709689569481),(97,1491011),(100,1042469140390452431277776936985),(106,2398324448454548594696),(107,14094147737),(109,631416521322206814367086944308),(111,10000425012),(114,140203907621079),(115,10268876852),(116,9408979020803176914996),(117,138553566232648),(118,10000310324),(121,9408848402119391969332),(125,9445746393866908721297),(131,963870386418819095),(133,38387564200851425974476841),(134,68623545472857121149529425114755809284),(137,436896446344929305),(139,140203840512219),(140,4685981958111746572358),(142,255046177048793809618980880415),(143,314470925933356879279032705049),(145,3579082725447514112020),(146,292766964819157017),(147,1139543211977138364),(148,16980295766),(149,963870386419859607),(151,140204713058463),(155,1261089810957910024),(156,2287643984011888607252),(166,1143967638042107957),(167,16913277029),(168,1004420928095117408),(169,4685981958109330374687),(172,9408623198495705374772),(173,31434764827383183528214545),(175,1024102),(177,140754468626620),(178,38387564200843728721879071),(181,1585335794821341201),(182,34155954726160522683949078),(184,1035909834756816920),(186,140754468864219),(187,1139534415145738326),(190,7564070381167729320071),(191,1013416027352375320),(195,562985691509088278),(196,279805582297348167637781389332),(198,77076658808251026444042385),(200,633901773896658337323203862664),(204,140200551743647),(205,1441187618577842207),(206,17181843657),(208,38085258954455229361668140),(209,140754603188446),(210,14362132566),(211,945875655210623438293335089160),(217,38386973832963681350393873),(218,3837359664329499680776),(222,1253416),(223,17181843496),(224,14429691956),(227,31433842382079911780335633),(233,4685936901222000156713),(234,628946083992553156790731857984),(241,572008833883758614),(245,1585320400987480137),(246,835637),(253,435582533303392589543607963695422059651101),(254,5866771763054439981108),(257,1035927981531652137),(259,15033172032),(262,3800421132487614603295),(264,2150175606465101724096830399414301),(265,118210989654080),(267,140753662427189),(268,61577483518005),(269,12684795956),(271,569500176397105868537657303093),(273,12282175540),(274,3579091739246523285552),(275,58488182004999253497139698105057427460),(277,139100905906228),(278,436896997912944662),(282,76171181775497390843240489),(283,1720444882482896927),(284,172881056634404904272801227475779668123673),(285,1080992019110232105),(286,876646),(287,4169428084752600719439),(288,34156139369251541522808880),(291,14429659188),(292,255044968012293734397047545864),(294,1153053461438857257),(296,1585320400987480081),(298,1153060609002414132),(299,38386973832963681350492189),(300,140754468184116),(303,633902378470167539337678536756),(305,9408979020803848200244),(311,9445881507349999247423),(317,71939277553794800009076881),(319,12953026612),(322,10268098613),(323,2398355982998929981462),(324,29319845718411576177057817),(330,1010196854899879905402200621122),(333,1148557009375322271),(334,1441220604597739537),(335,139104328327220),(345,1148557009375387855),(348,138546787024920),(350,140204713058509),(352,1148549861475950740),(353,623991299749632836744430034969),(354,1085491219885859020),(355,309519165997544756919495245870),(356,37783101282031964329943069),(357,10268778629),(359,15089999660526313381934),(360,423386195674996755),(362,14362001472),(363,255041944627720937812699455519),(365,2109625640724032447088759733911560),(369,1153054010859249824),(370,9445746398264686805151),(371,10604224542),(374,247718871904206856),(375,255046176052570540550318596104),(377,15033172022),(378,2292174755704676234238833057022001),(382,111225787599531549271793705),(384,1945612220541706319),(394,16912252981),(400,71115989949248703876587916558055432221),(417,130305551278212),(418,2064437),(422,4685981958109330333737),(423,16913277052),(433,17114734793),(440,62870046294216368882516103),(449,711652309847171095),(460,140204712927451),(485,112163609419908),(488,279807698175895001061485166640),(490,631425892784452860511542124566),(492,3837386685925652897799),(493,1153061709319905485),(509,99135754586074471641694213),(511,1148550411231420573),(513,1024024),(518,1139534965237276850),(519,524312),(526,15053020595190753755202),(538,819741999438700567),(539,140202833338525),(549,1794196),(550,13577312604388730724400),(555,1261055726500126740),(567,16912449590),(580,1153060607929049303),(608,37783101313559910500605981),(616,16980517065),(623,4612140932571649646633),(626,1080969473349263401),(639,12885925952),(654,257513593465923049908695498769),(673,13208364209366676987945),(685,16175079625),(692,983009019209995691254937231378),(694,131957301747884),(697,29319661214948087363190792),(707,99135717629532080812924953),(708,99136086627477144262221829),(728,15033409632),(743,279807395833728110513388732462),(744,571992890830938134),(761,391843406701338644),(763,14362320982),(764,119688342114800850189107244),(765,4685909879623765975069),(766,4686035998006323879967),(771,138553900974133),(783,3800421132485601181704),(789,1499188),(794,14631420108),(801,12214837302),(815,31435871731111196889497625),(826,1761476),(863,7748321630426986422324),(864,1153061707037786271),(870,1823994134176776196),(871,1842008532686258180),(872,3514711),(875,1261055728110739476),(876,2398346971949840908308),(878,22065294554938933353062422),(879,1261048030589820950),(880,138551887700040),(883,1382790498151249048521751127997607798269591556),(888,3514649),(889,3547417),(891,140204713017532),(896,31435023117833409453539336),(903,89464347903039054343880729),(904,3481897),(905,3800421132487614603286),(906,3547433),(908,1010265461698437987236542169117),(909,1783483730447679532),(911,14905446628856040898589),(912,1842030525603495980),(921,3547447),(929,3547457),(931,122113314206249757130022941),(940,3481929),(944,14942340130748496445506),(950,1445703312832929799),(954,2810167),(970,18777455051249496808386898365258080264),(971,3449191),(978,53171412006152339592386521244270780445),(979,572010483352567839),(985,3481969),(990,1585320401457242185),(995,4685981960310971154480),(996,1794248),(1009,1253428),(1025,16107151472),(1035,38387195238940657437827097),(1040,1581108),(1045,12952928328),(1074,4685909891719199383574),(1082,16845930644),(1084,4685909891719199383577),(1089,139103322202327),(1091,16912449632),(1092,16912220213),(1093,1860034479222349855),(1098,13208440776058034642985),(1104,110511455780977),(1118,138554572144741),(1125,69517404073944176476626992),(1155,1148541615004549255),(1161,140754468864148),(1211,4685981958111276752969),(1222,108202661339699891323461673),(1228,2547993),(1234,3449113),(1237,1153061708313116883),(1239,14094532808),(1247,140754468831380),(1248,31435871731111196889522201),(1251,3383679),(1253,10330568524684251570193),(1256,8301940165559205372040),(1259,141304223498304),(1266,17114833084),(1269,38387453493357689371549721),(1271,17114833128),(1276,3514721),(1281,4295295000),(1284,14094541001),(1286,31433842382079911780335624),(1288,11437274089914821238809),(1289,1720444882952658999),(1291,140204712927420),(1295,13758963860),(1302,1143996227424518168),(1304,262470492037476332793191841836),(1306,1761428),(1307,900803498021822473),(1316,3383655),(1326,13422796872),(1327,227052842434582),(1328,13422362677),(1335,1153045214564835529),(1340,3579082725450198794288),(1341,14899929238),(1342,9297978754048064987190),(1343,9445881521098324426911),(1344,10201571352),(1346,12618036868861837647879),(1348,3624304664),(1349,314470321470415540720478142508),(1350,138548666081304),(1351,1148557009375469775),(1364,34156213174255431560069158),(1366,10200981528),(1368,3449161),(1370,3210026233039891406868),(1371,31435650392705809278091272),(1377,8486511133003174191143),(1390,572008834085085222),(1392,3579091739246523301948),(1398,3514697),(1401,279803768023161519357078847496),(1405,139104328884372),(1408,1153045213423935648),(1411,176475777458198),(1414,1002816059322052934992117514246),(1415,17046683773),(1418,2287643984011888607240),(1422,31132238211059700178690070),(1423,936859236700397701),(1427,34156139369260889183748144),(1434,138551350829120),(1447,11437553313091718209561),(1461,105557411676184),(1477,11437373174605322436639),(1495,14942159953224739758086),(1499,123314603042287727034376258),(1502,1884387),(1503,122408425186410819356295234),(1508,1441214007528095785),(1515,1585336894333083677),(1526,13208337187766832390185),(1530,1153060606586691772),(1535,62871559003799854209179781),(1576,9445872486409399926916),(1592,4685968442362645954608),(1593,1860034479021023257),(1595,227053312335894),(1596,235851754471504),(1599,140754468503740),(1606,563003285842878486),(1612,1720453),(1615,34155991763780352061521928),(1621,1261030437329993745),(1624,1153054010858741905),(1626,16980443361),(1637,548888),(1641,3468379737512246435871),(1646,89464348029149190027550728),(1647,292768064666525718),(1651,106397573658627413568462856),(1653,17114661089),(1659,3800421132487614603289),(1661,15571099841),(1664,16175136993),(1665,1540353673946251286),(1666,14899929286),(1674,9408875428115404546150),(1677,122113314174702019078856733),(1684,99135754568063921825587268),(1686,119687567288493311217205314),(1691,1585329197751574557),(1692,1860034478551121945),(1696,4685864843627626627097),(1702,1585320400316342301),(1705,15089828501747556081668),(1708,14905541226988472623148),(1713,1441187618577834025),(1714,168797668150216573936684183444274720972806),(1721,11806335077677747380245),(1723,14905446628856175190060),(1726,62569327548896197049720968),(1730,314467903397401870129397424169),(1740,13208364209366677250121),(1750,4169428084752130891798),(1754,2150098845719558013830939430526982),(1755,633897843965308308550574800926),(1764,29233489743258859057703015209929316687933861994518),(1771,1153061709319626942),(1780,1139543209761308724),(1784,1080990361453142057),(1795,1153045213558153375),(1799,423386198627786759),(1829,17046683701),(1844,1441187619047596049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742999 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x26fc26182cb0685 0x20dc0b881ab0296 0x2384432825701e2 0xfe400586ab0606) (w 0x140158077010a 0x43038001012e 0x1f40488826813b 0x1cc0338d851996)) (q (w 0xac03b850b0b4a 0x2743278303000a 0x19e04b80850036 0xcac25e86ab02c5) (w 0x17f43d380e312d2 0x44098859043e 0x2ab2039c02b0016 0x58c06b407d8056))) (q (q (w 0x17ec3d388270656 0x2c35583031092 0x1cc6c2807d068a 0x1dc042801b00ce) (w 0x19e72580050056 0x2e2039c0010101 0x140c66987fb0536 0xac03b82bd0346)) (q (w 0x2a34005869f000a 0x1dc03983d3006e 0x19c50181bd000a 0x1a7c10b40378056) (w 0x18d2039c00b00ce 0xc5415e87c90536 0xfe446f820d10ae 0xc0c002802b00ee)))) (q (q (q (w 0x19c01b807300fa 0x1da01bc6510016 0x19e002802b029a 0xac40584d11035) (w 0x186c10c40738016 0x2b744b040818016 0x7b4328801b03f2 0x6e01b80670102)) (q (w 0xdc00d828500e5 0xd8c530401b8c9e 0x6e01b800b0036 0x2c01bc6b7037d) (w 0x1472033c02b0136 0x1f7c46f836f03ce 0x16465883031092 0x16645b58e4b00fa))) (q (q (w 0x11c32a80390656 0x2c35b888702fe 0x14015809b07f2 0x1600d80670c9e) (w 0xaf454783990c69 0x26c00580051112 0x2a002c02b0036 0x16002801b00be)) (q (w 0x23ca005c19d1015 0x23aa00dc94502ee 0x2512015c02d05fe 0x14a403640598072) (w 0x19e24d82c480bf 0x2f5c5df87bd0ec1 0x4c499406d9a9a 0x15e24c805680e7))))) (q (q (q (q (w 0x1f62b28b0105c9 0x2ffc00f806f007d 0x20627c8294807f 0xfa03ec1bb00f9) (w 0x1c7c0fd403f80ae 0x143f1406d80da 0xce41978210810b 0x1b2048c241164e)) (q (w 0xc040d38bd71a9a 0x271c38887410f22 0x1ba437786f10de6 0x13ec190406d8b4a) (w 0x3fc36b81230de2 0x33401d86e6812f 0x2bcc64f87010a0a 0x12041e982490312))) (q (q (w 0xee03485ad036a 0x236201ec0050079 0x2764968929102e 0x239a014c0290dbd) (w 0x142c4bb8cf70c56 0x20840ea40a5800a 0x46f883f90f2a 0x29e002848100d2)) (q (w 0x259c053862b11c1 0x19cc000850b014a 0xcf40e940a5800a 0x2b600281fc814f) (w 0x88a039c0731285 0x140e040af800a 0x36143f1880a8167 0x1f8c40940b9800a)))) (q (q (q (w 0x2e600280010172 0x2f242a8833b0151 0x34e439c87850f5e 0xd9c16382a303f2) (w 0x2a607f8dad02da 0x153404082cf0481 0x2f652f87388177 0x743808d530101)) (q (w 0x62424081b5156e 0x168c151806907a6 0x206002862a803b 0x1a5c3608dd70c69) (w 0x1bc03c801e817f 0x9ec141815880df 0xdc431a808b07ca 0x6b406d806f02fa))) (q (q (w 0x144104079800a 0x10e00280428117 0x86a062c00501bd 0x1407640cb800a) (w 0x346002822a819f 0x2da069c0051511 0x1407440b7800a 0xe002800281af)) (q (w 0x91a06cc0050225 0x1412a40dd800a 0x386002825881bf 0x97a071c0051bd1) (w 0x1413140e9800a 0x3be0028a2c81db 0x1afa07ac005053d 0x1413f40f9800a)))))) (q (q (q (q (q (w 0x42600282b881fb 0x36a073c00501cd 0x1407940db800a 0x16002800681e7) (w 0x212a003c0d510a9 0x202a087c85d005a 0x22c47c4111810a 0x2ac24a806a8227)) (q (w 0x314067801e80d7 0x33e06c81108157 0x204c3fc80a71009 0x36408ac8070212) (w 0xf40408001010a 0x134406c88188237 0x2cc01e811b010a 0x33e01e80cf1056))) (q (q (w 0x19d464c80cb18a1 0x206435584af097a 0x46c04283f901b2 0x22c067803d0166) (w 0x177c0658670819f 0x12bc53d8151097a 0x1c58a80f10d56 0x254c268892900d2)) (q (w 0x25241b581f90c9a 0x203c000894b12a2 0xf406788f5010a 0x33e04580cf05e6) (w 0x201c408810b1025 0x34c000811b810a 0x36401e80cf0243 0x19340844123807a)))) (q (q (q (w 0x48e04581228267 0x33c01e810b05e5 0x4091894b1292 0xf2067c123040e) (w 0x1d6067893900ea 0x33e480881712d1 0x3e627e80f90ff1 0x892091c0851031)) (q (w 0x142c14c83390472 0x23c19785f88277 0xa44638408f95c2 0x13d41978a8b0e36) (w 0x23c28584fb0472 0x2042047c13b0a16 0x1aac005413d810a 0xfe4005c0851032))) (q (q (w 0x204c6c280d2827f 0x42409f8111010a 0x4fe000803d00ea 0x33e00084d1019d) (w 0x20406784d111d1 0x50604088e6819f 0x40678967102e 0x3fc014809c819f)) (q (w 0x23a014c07505be 0x1b458685691ab2 0x1a470782d10276 0x236447188e1104e) (w 0x384040850b0186 0x24ca036c0010d56 0xa4237806d014a 0xf403a813f019e))))) (q (q (q (q (w 0x38c48040298002 0x2fb2014c02911fe 0x167c02180ad00c2 0x204c08a87d50706) (w 0x42db80851022 0x1e5c09180f105be 0x284c1b587cd03c6 0x1d428580d30366)) (q (w 0x1860148663007a 0x18406980b900e9 0x21e43214061807a 0x184036c0750102) (w 0xa601484ff0052 0x1242f980cd044d 0x1863c280ff05a2 0x27aa014c08b0051))) (q (q (w 0x1d42858d4100fe 0xa203fc36b0052 0x23e01e80010236 0x23c03f811f11f1) (w 0x40148075007a 0x23e04088de80ff 0x142c09d82110129 0x2540408826812b)) (q (w 0x1f1c638836d06ca 0x186c07a850b0546 0x25404088d2812b 0x8fc04781190762) (w 0x25628585a30bda 0x404a808111c1 0x1fc237803d01a6 0x234a014c02900ea)))) (q (q (q (w 0xa403f80d300da 0x1b5a014c08b0102 0xf6437481ff1b6a 0x167463b865f19be) (w 0x24a2036c0ff07a6 0x25241b5806d033a 0x252c4a6890d0136 0x1aac07088330002)) (q (w 0xbcc014895300ea 0x234415406d8052 0x26c4a8806d11ea 0xa403a80011296) (w 0x2524085803c80db 0xa403680011296 0x23d2036c02905e6 0x1934014806d01fa))) (q (q (w 0x49a014c0291292 0x2574036ca350196 0x1d64af80291276 0x204403fccf70105) (w 0x204042803d11be 0x152c03a800112ae 0x20d203ac95d0052 0xf447b80a70166)) (q (w 0x1d4000808b12ae 0x6fa03ac08f1276 0xa435b854b00fe 0x1d409e800112ae) (w 0x193403ac08f12ba 0x20e009823a80ff 0x15aa036c06d0051 0x1fe2046c4a70386))))))) (q (q (q (q (q (q (w 0x56c3ea808d005e 0x7e41b5806d069e 0x6fc4098599100a 0x468080810222) (w 0x37440c855b0d6e 0xbe207802900ee 0x1aa036c3f900e5 0x7340208099055e)) (q (w 0x26bc05b84430156 0x49c33a8a3505c6 0xc43588489095e 0xe6c009854b110e) (w 0x221c02f80290262 0x38a018c0290a96 0x221c01780310116 0x221c09480290a96))) (q (q (w 0x1d432680290a96 0x32d4036823a805f 0x1d401e814f0002 0xa2017c02f0052) (w 0x156c0144031806e 0x201401c814e806f 0x1d401b8111010a 0x106014802f098a)) (q (w 0x11ac012806b0399 0x3c1e580930a5a 0x12f426185df0c66 0x32c2b58561137e) (w 0x11c32a80df00ce 0x3e35b80e10f92 0xa403a8037029e 0x961cd80410262)))) (q (q (q (w 0xfe441580e3029d 0xde014802500ea 0x17e0008cf70225 0x17c033c08b11a5) (w 0xc401780370012 0x9604080250082 0x36dc39987d3046d 0x11c07f836b05d6)) (q (w 0x12ec47381f917ea 0x20401e80cb02c6 0xbc3568afb02ea 0x2064014800112ce) (w 0xd3a017c025010a 0xbe014802f00fe 0x94017808b11fd 0xf40418cb4804b))) (q (q (w 0x4012861b069e 0xcf40a9402f8052 0x1934012883512ae 0xc601780010166) (w 0x29ec19e80f10ba1 0x2cc46f8071106a 0xc4017864d0052 0x237c1a68956805f)) (q (w 0x2040174031804a 0x24ec3268023005f 0xb446f402f805e 0xb64af88f705fe) (w 0x22408780fb0fc1 0x1e7c3998715169e 0x8ec44a81f90182 0x19544698113100e))))) (q (q (q (q (w 0x22c00080851106 0x186c2a5888713ae 0x9401e85a90036 0x204014802f005a) (w 0x193404588f68037 0xc200dc01b005e 0x221c326803d0002 0xe6c0908024805b)) (q (w 0x4ac029402f807a 0x9142358e070406 0x158401384090822 0x3041e286550ada) (w 0x5d4023867118fe 0x2bec35680cb0156 0x1314012861b0002 0xf4013c0290036))) (q (q (w 0x152c016802f0262 0x39c013402d8052 0xa42a5888715f6 0x9e01e80250c36) (w 0xbe013802d09fd 0x944ab816510ad 0x8ec03e864d0036 0x1aec012861b19f6)) (q (w 0x9c0008029005e 0x2040168067007a 0x18d4074840c8037 0x1a6415983db0d16) (w 0x4606b80b10022 0x222c55a87391ae5 0xa012c3690512 0x2ad437480b5002e)))) (q (q (q (w 0x3fc28680251116 0x2ebc23e80968007 0x337a00bc7470f4a 0xd9c73440258676) (w 0x15843688d02804f 0x1dd45c540298f3a 0xc2868201150a 0x1e245588d28805b)) (q (w 0x1e9436681eb077e 0x13ec08081050e8e 0xfec367402f89ea 0x7ac2aa841d098e) (w 0x1cf43a08ab113f2 0x120427d84f5005e 0xd2017c101020a 0xc44586e90066))) (q (q (w 0x31cc02540038a1a 0x1bcc6e4403181fe 0x3fc3c887430e66 0xd63b68d648067) (w 0xbd43d283390db2 0x155438c84770e42 0xc41b383610066 0xc627d80ff0092)) (q (w 0x14243d28035012d 0x12427d80310a9a 0xd9c639403181fe 0xd62a887850066) (w 0x155c53c82970065 0x11f458387a4806f 0x142407f8049006e 0x6c5874037806a)))))) (q (q (q (q (q (w 0x6c042881c8083 0x2e0058108808f 0x12e01e836905ad 0x2c08883631005) (w 0xa840e3400b808e 0x1541764053807a 0x14c3fb84a50832 0x167c0fc89c1079a)) (q (w 0x20ac2db896b1206 0x2c06c80ff0002 0x6c4bd893712c2 0x204475405f807a) (w 0x25ea02fc01b00be 0x16e00d805f00b6 0x28c202fc0d90079 0x5ac013829d04a2))) (q (q (w 0x1d0407f8c8d030e 0x9e37987910de2 0x7a033c36300b5 0x36c00fc03f00f2) (w 0x2c7c42d81ad0a7a 0x287c02b86350006 0x346a01fc0430896 0x1ae01e81f9017a)) (q (w 0x10bc1af80bf1179 0x1ac5d787610272 0x20ec001804910b6 0x14c1e687f3007e) (w 0x7e44e083d907ae 0x407f89670b3e 0x25b44ae80a111ce 0x16c005805f00ce)))) (q (q (q (w 0x254201fc03d0186 0x20402d803f06c6 0x14e1b180a0807f 0x2414097802d10a1) (w 0x2364370803d01b2 0x24a400580091256 0xfc499805b00ca 0x492016c0810036)) (q (w 0x18c16d403f867a 0xf427287f300cb 0x115c4cc8a1080d7 0x7e4035809f10b6) (w 0x33ac06389670b32 0x239c03982c10002 0x16c005839b00ce 0x16c029803d005a))) (q (q (w 0x3c07540538102 0x24cc00581310736 0x14c0048053005a 0x2e6b1803c8013) (w 0x11c06c80010031 0x6c475895507f2 0xb60048081007a 0x4ca029c4030211)) (q (w 0x7e408e80770022 0x1fec0008bbd1026 0x214408880f100a 0x132008c03d0736) (w 0x4bc029404d8a76 0x20401680090022 0xc67b88588023 0x2382029c03d01b2))))) (q (q (q (q (w 0x10d400080530c3e 0x30c004806901b2 0x45614053807a 0x1a402988dd000e) (w 0x28c2003c03d0012 0x1e4466e8ce70016 0x16ac38887590e82 0x255c37786f10de6)) (q (w 0x15cc0c38c8d047a 0x1a407f8cf70dbe 0x190c005c03d01b2 0x30c06c80010586) (w 0x1e003801080a7 0x24e2029c0530079 0x4026894b19ee 0x1c097805311ba))) (q (q (w 0xf4008802d0012 0x4620780078102 0xf44698cf711f1 0x17c016c0010116) (w 0x1c0048011040e 0x33dc06c40078102 0x1c0914011807a 0x440008966809b)) (q (w 0x1c4a88009009a 0x1da003c0070282 0x28dc177404d81ca 0x1fec02781b90faa) (w 0xf4c3cf87331716 0x440981f9131a 0x1340428811100a 0x241fc80470d4a)))) (q (q (q (w 0x2072026c03d000e 0x2a02029c01b015e 0x14c0768109015e 0x1362078007009a) (w 0x1cc451a86f1026d 0x7e442f8a1101ee 0x6c475800112d6 0xf341774053807a)) (q (w 0x14a40dc8d050fee 0x644a382e300a6 0x23ac00086b712d6 0xf44b0806907f2) (w 0x1c00480810036 0x1a406a4019809a 0xe72029c03d03f2 0x1cfc2a1805b84de))) (q (q (w 0x1c3c38587111492 0x840dc87e90542 0x14c4298437009e 0x24ec02c859d03f2) (w 0x1a941cd88db034a 0x57a010c03d01ca 0xe4443803d19ee 0x26ac25e40398a96)) (q (w 0x29fa029cd990bd6 0x161c1af83bb10ea 0x1e743a18aed073a 0x32ac06380530f3e) (w 0x14e01e82a10a5e 0x29243a0805b1b31 0xa8402986e90de2 0x13c53e81b90fbe)))))))) (q (q (q (q (q (q (w 0x238430f810707fe 0xe446f8001001e 0x4c41fc80e50042 0xf4352839b00d2) (w 0x1c00c804d0012 0xac051400f8102 0x1c481801b12c2 0xb5200cc01b001e)) (q (w 0x2400c80e5005a 0x204007804d000e 0x4350824c801f 0xfe44bd8019807a) (w 0x6c0038009001e 0x2edc064873c800f 0x155c00b8d371a5a 0xc40248033006a))) (q (q (w 0x186c4be80f5107e 0x16a41ec8dad12ea 0x25ac0b6836712c2 0xf406c80ff0002) (w 0x23ac023864d0036 0x30c003896112aa 0x3e416440098036 0x3cc08488110ff2)) (q (w 0x186c059801501ba 0x3e088803d095e 0x7cc17e844d0341 0x1cfc01282870f66) (w 0x40c0cd8369030e 0xf400d85cd0546 0xa8c02582e6802b 0x544ab4021807a)))) (q (q (q (w 0x228200ac02110b2 0x18d429e827b07ca 0x86021844b143e 0x1a3c0cc80d113c9) (w 0x1bda012c6970cae 0x150c2e5879f008a 0x42401285eb1552 0x7e402587fb1502)) (q (w 0x20442d480011026 0xf403b82a3010a 0x24003800f01a6 0x36c03c812c801f) (w 0x18d429e818d1afa 0x140d68a1f00ae 0x34dc08640058086 0x12400b80330e72))) (q (q (w 0x21743fa8005107a 0x131409880c312e2 0xd9c1af8dad03f2 0x36407f82a3163a) (w 0x6444894017807a 0x17400b86570d2e 0x71c50683cd00aa 0x186c0fc865f07b2)) (q (w 0xf406c80ff0546 0xd40288036802f 0x25a407a88370062 0x186c0008017047a) (w 0x5e01e80d90186 0xf406c80010029 0x137c0068b26802b 0x1fb43f8800d8176))))) (q (q (q (q (w 0x9601e82c70546 0x131409880050029 0x3fc1518b1d06be 0x20d2002c03d01b2) (w 0x940028235001a 0xd9c02a82c70982 0x2c7405481c7141a 0xa8c30d81f91b5a)) (q (w 0x32340c386630186 0x1601e80d901fe 0xf406c80271395 0x119458f801e801b) (w 0x6b4010805701b6 0x345431a800d0fde 0x20dc021844b143e 0x21644ab85cd0982))) (q (q (w 0x5c0008005047a 0x36400180090c36 0xf4061800f000e 0x140c01880348007) (w 0x24d407a83d5105e 0x24ac06c80ff0c36 0xf4000892d125e 0x30c001892b0c9a)) (q (w 0xe00780070012 0xf42d485a3010d 0x36040800e800b 0x25840778afb0265) (w 0x3e00d80070c36 0x285c00ac0cb1225 0x3c20181090d36 0x36003861b001a)))) (q (q (q (w 0x23a2004c0810011 0x254c00380050006 0x544f2400f8102 0x186c004800f0d2e) (w 0x173c0484009800e 0x140018642801f 0x242d880070012 0x381c42f40038102)) (q (w 0x25ac504804b0c6a 0x32c50b816311d6 0x8c3568afb02ea 0x186c0098001069e) (w 0x2601e801b0546 0x186c0048019126d 0xc00380810036 0x4e00985f68013))) (q (q (w 0x18c40f809f0fad 0x20dc41382db0096 0x1fb200ac03d0002 0x18c3268857013e) (w 0x190c07f803f026a 0x5403d873d134a 0x10416080c70086 0xa8c002861b0026)) (q (w 0x1c0048003001a 0x2452e8081007a 0x1e740178c788007 0x1204002898d0e26) (w 0x16243664009807a 0x29e43c48d771562 0xbc08081050aae 0xf424082a3000a)))))) (q (q (q (q (w 0xa1c0f981a0801b 0xf4151800507a2 0xd9c00740138036 0x3411680490026) (w 0xa8c002832f0672 0x2601e80090902 0x411d89ef008d 0xfe4003861b0212)) (q (w 0x25aa006c03d0006 0x6c4aa88eb0022 0x3644f78952801f 0x2441b4011807a) (w 0x3fc4a589570dba 0x1415188cb19ee 0xec4134009807a 0x3d400488dd11c2))) (q (q (w 0x3c00882c31196 0x30c00680010476 0x1c15180050c36 0x20401e800307f2) (w 0x2382006c4030013 0x364465800b003a 0xf406182a3000a 0x3404080010b62)) (q (w 0x2600180070012 0x2e2a58cb5110d 0x8ec0058019161d 0xf400d861b0002) (w 0x2400183f9000e 0x62004c40f0007 0x23cc02f88f50426 0xc003861b1206)))) (q (q (q (w 0x26045801b0012 0x23dc41480f51669 0x2e00180070c36 0xf40fc8d3900c1) (w 0x140c1ea8b34801b 0x3fc4e0800b001a 0x144698085100e 0x23e447d88f71206)) (q (w 0x1c00188f50002 0x20400d803d0012 0x139403287e08017 0x2400380050c36) (w 0xf4001800111f2 0xf340148bec801b 0x447c800513a2 0x2407f81170182))) (q (q (w 0x1a84063800d00de 0x31404088d3100e 0x240c04280190582 0x1c30d800b0006) (w 0x29ba000c01b007a 0x41e28635120e 0x45c00c82c10156 0x186c481800b0d42)) (w 0x22c00d8003000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h44 h58 h59 h64 h92 h106 h108 h110 h114 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742999 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3922,(R u1 Z9 1),(R u1 Z9 1)⟩,Z956,(R Z1842 u44 44),Z2837⟩,⟨⟨Z186,(R Z4001 u114 114),Z186,Z186⟩,(R u85 Z1157 85),Z2028,Z3239⟩,⟨⟨Z528,Z4077,Z528,Z528⟩,(R u124 (R u92 Z1429 92) 124),(R Z2354 u42 42),Z3488⟩,⟨(R Z720 u110 110),Z1587,Z2621,Z3755⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3942,(R u65 Z62 65),(R u65 Z62 65)⟩,Z992,(R u101 Z1890 101),(R Z2880 u64 64)⟩,⟨⟨(R Z352 u69 69),Z4021,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1199,Z2054,(R u124 Z3296 124)⟩,⟨⟨Z556,Z4100,Z556,Z556⟩,(R u85 Z1484 85),Z2411,Z3525⟩,⟨Z772,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2653,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3961,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1048 21),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z449 65),Z4040,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1233,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3318⟩,⟨⟨(R u92 Z594 92),Z4128,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1519,Z2430,Z3618⟩,⟨Z817,(R Z1734 u42 42),(R u37 (R u21 Z2716 21) 37),Z3868⟩⟩,⟨⟨⟨Z157,Z3981,Z157,Z157⟩,(R u85 Z1104 85),(R u101 Z1988 101),Z3155⟩,⟨⟨Z496,Z4058,Z496,Z496⟩,Z1358,(R u37 Z2285 37),Z3388⟩,⟨⟨(R Z666 u69 69),(R Z4147 u114 114),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1554,(R (R Z2482 u108 108) u110 110),Z3663⟩,⟨Z894,Z1796,Z2794,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3926,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,Z1847,Z2841⟩,⟨⟨Z284,Z4007,Z284,Z284⟩,(R u85 Z1168 85),Z2034,Z3251⟩,⟨⟨Z539,Z4083,Z539,Z539⟩,(R u124 (R u92 Z1436 92) 124),Z2387,Z3505⟩,⟨Z724,Z1592,Z2630,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3946,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1005,(R u101 Z1898 101),Z2886⟩,⟨⟨Z401,(R Z4026 u114 114),Z401,Z401⟩,Z1214,Z2058,Z3300⟩,⟨⟨Z560,Z4105,Z560,Z560⟩,Z1496,Z2415,Z3570⟩,⟨Z776,(R u92 Z1644 92),Z2660,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3965,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨⟨Z460,Z4044,Z460,Z460⟩,(R u121 Z1271 121),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3322⟩,⟨⟨(R u92 Z605 92),(R Z4133 u114 114),(R u92 Z605 92),(R u92 Z605 92)⟩,Z1533,Z2434,Z3641⟩,⟨Z822,(R u106 Z1756 106),(R u101 (R u85 Z2746 85) 101),Z3881⟩⟩,⟨⟨⟨Z161,Z3985,Z161,Z161⟩,(R u85 Z1109 85),(R u101 Z1998 101),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u106 Z503 106),Z4063,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2316 101),Z3432⟩,⟨⟨Z677,Z4152,Z677,Z677⟩,Z1559,(R Z2486 u108 108),Z3670⟩,⟨Z899,Z1800,(R Z2804 u114 114),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3932 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z980,Z1860,Z2851⟩,⟨⟨(R Z296 u69 69),Z4013,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1187,Z2045,(R Z3260 u123 123)⟩,⟨⟨Z544,(R Z4087 u114 114),Z544,Z544⟩,(R u92 Z1441 92),Z2392,Z3512⟩,⟨Z754,Z1598,(R Z2642 u123 123),Z3764⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,(R Z1014 u28 28),(R u37 Z1906 37),Z2897⟩,⟨⟨Z405,Z4030,Z405,Z405⟩,Z1220,(R u121 (R u106 Z2096 106) 121),Z3304⟩,⟨⟨Z565,Z4109,Z565,Z565⟩,Z1504,Z2420,Z3578⟩,⟨Z807,(R u37 (R u1 Z1672 1) 37),Z2679,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3969,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1069 85),(R u37 Z1970 37),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z473,Z4049,Z473,Z473⟩,Z1305,(R (R Z2196 u41 41) u59 59),Z3328⟩,⟨⟨Z621,Z4137,Z621,Z621⟩,Z1542,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3651⟩,⟨Z829,Z1771,Z2766,Z3885⟩⟩,⟨⟨⟨Z176,Z3991,Z176,Z176⟩,Z1129,Z2011,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z512,Z4067,Z512,Z512⟩,(R u92 Z1369 92),(R Z2325 u110 110),Z3437⟩,⟨⟨(R Z692 u16 16),Z4158,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1565,(R u58 Z2561 58),Z3719⟩,⟨Z936,Z1811,Z2813,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3936,(R u1 Z38 1),(R u1 Z38 1)⟩,Z984,(R Z1869 u108 108),Z2858⟩,⟨⟨Z332,Z4017,Z332,Z332⟩,Z1193,Z2050,Z3292⟩,⟨⟨Z550,Z4092,Z550,Z550⟩,(R u21 Z1461 21),Z2401,Z3519⟩,⟨Z762,Z1603,Z2647,Z3787⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3955,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1023 92),(R u37 Z1915 37),Z2909⟩,⟨⟨(R u65 Z434 65),Z4035,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1228,(R u106 Z2152 106),(R u124 Z3308 124)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4124,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1514,Z2426,Z3614⟩,⟨Z812,(R u101 (R u65 Z1704 65) 101),(R u124 Z2691 124),Z3832⟩⟩,⟨⟨⟨Z150,Z3974,Z150,Z150⟩,(R u21 Z1078 21),Z1983,(R u121 Z3137 121)⟩,⟨⟨(R u106 Z489 106),Z4053,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u92 Z1326 92),(R (R Z2219 u108 108) u123 123),Z3337⟩,⟨⟨Z645,(R Z4142 u114 114),Z645,Z645⟩,Z1546,Z2469,Z3656⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,Z2773,Z3899⟩⟩,⟨⟨⟨Z180,Z3997,Z180,Z180⟩,(R u21 Z1133 21),Z2020,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z519,Z4072,Z519,Z519⟩,(R Z1393 u123 123),Z2343,Z3458⟩,⟨⟨Z705,Z4163,Z705,Z705⟩,Z1582,(R (R Z2615 u49 49) u59 59),Z3733⟩,⟨Z945,Z1818,Z2824,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3923,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z957,(R Z1843 u44 44),Z2838⟩,⟨⟨Z188,(R Z4002 u114 114),Z188,Z188⟩,(R u85 Z1159 85),Z2029,Z3240⟩,⟨⟨Z531,Z4078,Z531,Z531⟩,(R u124 (R u92 Z1430 92) 124),Z2382,Z3491⟩,⟨(R Z721 u110 110),Z1588,Z2623,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,Z995,(R u101 Z1891 101),(R Z2881 u64 64)⟩,⟨⟨Z353,Z4022,Z353,Z353⟩,Z1200,Z2055,(R u124 Z3297 124)⟩,⟨⟨Z557,Z4101,Z557,Z557⟩,(R u85 Z1487 85),Z2412,Z3563⟩,⟨Z773,(R (R Z1630 u16 16) u64 64),Z2654,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3962,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z450 65),Z4041,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1234,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3319⟩,⟨⟨(R u92 Z597 92),Z4129,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1525,Z2431,Z3619⟩,⟨Z818,(R Z1737 u42 42),(R u101 (R u85 Z2736 85) 101),Z3874⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,(R u85 Z1105 85),(R u101 Z1995 101),Z3158⟩,⟨⟨(R u106 Z498 106),Z4059,(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R Z1362 u25 25) u28 28),(R u37 Z2291 37),Z3417⟩,⟨⟨(R Z669 u69 69),Z4148,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1556,(R (R Z2483 u108 108) u110 110),Z3665⟩,⟨Z896,Z1797,Z2795,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,Z971,Z1848,Z2842⟩,⟨⟨Z287,Z4008,Z287,Z287⟩,(R u85 Z1170 85),Z2042,Z3257⟩,⟨⟨Z541,Z4084,Z541,Z541⟩,(R u124 (R u92 Z1438 92) 124),Z2388,Z3508⟩,⟨(R Z747 u16 16),Z1595,Z2636,Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1010 u28 28),(R u101 Z1901 101),Z2893⟩,⟨⟨Z402,Z4027,Z402,Z402⟩,Z1216,Z2060,(R u124 Z3301 124)⟩,⟨⟨Z561,(R Z4106 u114 114),Z561,Z561⟩,Z1500,Z2416,Z3572⟩,⟨Z804,Z1656,Z2663,Z3824⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3966,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1065 85),(R u37 Z1960 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z462,Z4045,Z462,Z462⟩,(R u121 Z1277 121),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3323⟩,⟨⟨(R Z613 u108 108),Z4134,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1536,Z2435,Z3642⟩,⟨Z823,(R Z1761 u114 114),Z2753,Z3882⟩⟩,⟨⟨⟨Z172,Z3986,Z172,Z172⟩,(R u85 Z1111 85),(R u101 Z1999 101),(R Z3206 u122 122)⟩,⟨⟨(R u106 Z504 106),Z4064,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2317 101),Z3433⟩,⟨⟨Z678,Z4153,Z678,Z678⟩,Z1560,(R (R Z2487 u108 108) u110 110),Z3680⟩,⟨Z901,Z1801,Z2806,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3933,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,(R Z1865 u108 108),Z2854⟩,⟨⟨(R Z298 u69 69),Z4014,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1189,Z2046,(R Z3262 u123 123)⟩,⟨⟨Z545,(R Z4088 u114 114),Z545,Z545⟩,Z1447,Z2394,Z3514⟩,⟨Z757,Z1599,(R Z2644 u123 123),Z3776⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3952,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1015 u28 28),(R u37 Z1907 37),Z2898⟩,⟨⟨(R u1 Z408 1),Z4032,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,(R u121 (R u106 Z2100 106) 121),Z3305⟩,⟨⟨Z567,Z4110,Z567,Z567⟩,Z1511,Z2421,Z3579⟩,⟨Z808,(R u101 (R u65 Z1692 65) 101),(R u124 Z2681 124),Z3829⟩⟩,⟨⟨⟨Z139,Z3971,Z139,Z139⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨Z476,Z4050,Z476,Z476⟩,(R (R Z1309 u25 25) u28 28),Z2207,Z3331⟩,⟨⟨Z622,Z4139,Z622,Z622⟩,Z1543,(R (R Z2459 u16 16) u64 64),Z3652⟩,⟨(R u21 (R u1 Z836 1) 21),Z1773,Z2767,Z3886⟩⟩,⟨⟨⟨Z177,Z3992,Z177,Z177⟩,(R u21 Z1130 21),Z2016,Z3211⟩,⟨⟨Z515,Z4069,Z515,Z515⟩,(R u92 Z1372 92),Z2332,Z3439⟩,⟨⟨(R Z694 u16 16),Z4159,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1566,(R Z2564 u49 49),Z3721⟩,⟨Z941,Z1813,Z2814,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3938,(R u1 Z42 1),(R u1 Z42 1)⟩,Z985,(R Z1870 u108 108),Z2859⟩,⟨⟨Z333,Z4018,Z333,Z333⟩,Z1195,Z2051,Z3293⟩,⟨⟨Z551,Z4095,Z551,Z551⟩,(R u85 Z1475 85),Z2404,Z3521⟩,⟨Z763,Z1606,Z2648,Z3789⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3957,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u92 Z1033 92),(R u101 Z1932 101),Z2910⟩,⟨⟨(R u65 Z437 65),Z4036,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1229,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R u124 Z3309 124)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4125 u114 114),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1515,Z2427,Z3615⟩,⟨Z813,Z1712,(R u124 Z2693 124),Z3854⟩⟩,⟨⟨⟨Z151,Z3977,Z151,Z151⟩,(R u21 Z1080 21),(R u101 Z1985 101),(R u121 Z3138 121)⟩,⟨⟨Z491,Z4055,Z491,Z491⟩,(R u92 Z1328 92),(R (R Z2220 u108 108) u123 123),Z3339⟩,⟨⟨Z647,(R Z4143 u114 114),Z647,Z647⟩,Z1547,Z2470,Z3658⟩,⟨(R u85 (R u65 Z873 65) 85),Z1787,Z2777,Z3900⟩⟩,⟨⟨⟨Z182,Z3998,Z182,Z182⟩,(R u21 Z1142 21),Z2022,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z520,Z4073,Z520,Z520⟩,(R u92 Z1423 92),Z2344,Z3460⟩,⟨⟨Z709,Z4164,Z709,Z709⟩,Z1583,(R (R Z2616 u49 49) u59 59),Z3742⟩,⟨Z946,(R Z1839 u44 44),Z2829,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3924,(R u65 Z19 65),(R u65 Z19 65)⟩,Z959,(R Z1844 u44 44),Z2839⟩,⟨⟨Z191,Z4003,Z191,Z191⟩,(R u85 Z1166 85),Z2030,Z3245⟩,⟨⟨Z532,Z4079,Z532,Z532⟩,(R u124 (R u92 Z1433 92) 124),Z2383,Z3500⟩,⟨(R Z722 u110 110),Z1589,Z2626,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3944,(R u65 Z65 65),(R u65 Z65 65)⟩,Z996,(R u101 Z1895 101),(R Z2884 u64 64)⟩,⟨⟨Z372,Z4024,Z372,Z372⟩,Z1201,Z2056,Z3298⟩,⟨⟨Z558,Z4102,Z558,Z558⟩,(R u85 Z1490 85),Z2413,Z3564⟩,⟨Z774,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2657,Z3820⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3963,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨Z455,(R Z4042 u114 114),Z455,Z455⟩,(R u121 Z1265 121),Z2170,Z3320⟩,⟨⟨(R u92 Z599 92),Z4131,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1530,Z2432,Z3620⟩,⟨Z819,(R u106 Z1749 106),(R u101 (R u85 Z2742 85) 101),Z3875⟩⟩,⟨⟨⟨Z159,Z3983,Z159,Z159⟩,(R u85 Z1106 85),(R u101 Z1996 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u106 Z500 106),Z4060,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2299 u41 41) u61 61),Z3424⟩,⟨⟨(R Z670 u69 69),Z4149,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1557,(R (R Z2484 u108 108) u110 110),Z3666⟩,⟨Z897,Z1798,Z2799,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,Z972,Z1856,Z2849⟩,⟨⟨Z288,Z4009,Z288,Z288⟩,Z1180,Z2043,(R Z3258 u123 123)⟩,⟨⟨Z542,Z4085,Z542,Z542⟩,(R u124 (R u92 Z1439 92) 124),Z2389,Z3509⟩,⟨(R Z749 u16 16),Z1596,Z2639,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3948,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1011 u28 28),(R u101 (R Z1904 u69 69) 101),Z2894⟩,⟨⟨Z403,Z4028,Z403,Z403⟩,Z1217,Z2061,(R u124 Z3302 124)⟩,⟨⟨Z562,Z4107,Z562,Z562⟩,Z1501,Z2417,Z3575⟩,⟨Z805,Z1659,Z2666,Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3967,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R u37 Z1961 37),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z470,Z4046,Z470,Z470⟩,Z1282,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3325⟩,⟨⟨Z618,Z4135,Z618,Z618⟩,Z1539,Z2437,Z3645⟩,⟨Z824,Z1765,Z2764,Z3883⟩⟩,⟨⟨⟨Z173,Z3987,Z173,Z173⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u106 Z505 106),Z4065,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R Z1367 u25 25) u59 59),(R u101 Z2320 101),Z3434⟩,⟨⟨Z681,Z4154,Z681,Z681⟩,Z1562,(R Z2537 u114 114),Z3689⟩,⟨Z906,Z1808,Z2811,(R Z3910 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3934,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,(R Z1866 u108 108),Z2855⟩,⟨⟨(R Z323 u5 5),Z4015,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1190,Z2047,(R Z3263 u123 123)⟩,⟨⟨Z546,Z4089,Z546,Z546⟩,(R u21 Z1449 21),Z2395,Z3515⟩,⟨Z760,Z1600,(R Z2645 u123 123),Z3783⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3953 u114 114),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u92 Z1017 92),(R u37 Z1910 37),Z2907⟩,⟨⟨(R u1 Z411 1),Z4033,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1224,(R u121 Z2102 121),Z3306⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4112,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1512,Z2424,Z3602⟩,⟨Z809,(R u101 (R u65 Z1698 65) 101),(R u124 Z2682 124),Z3830⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,Z1076,(R u37 Z1972 37),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R Z484 u42 42),Z4051,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u92 Z1315 92),Z2209,Z3333⟩,⟨⟨Z625,Z4140,Z625,Z625⟩,Z1544,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3653⟩,⟨(R u21 (R u1 Z842 1) 21),Z1774,Z2768,Z3895⟩⟩,⟨⟨⟨Z178,Z3993,Z178,Z178⟩,(R u21 Z1131 21),Z2017,Z3231⟩,⟨⟨Z516,Z4070,Z516,Z516⟩,(R u92 Z1373 92),Z2333,Z3449⟩,⟨⟨(R Z697 u16 16),Z4160,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1571,Z2594,Z3722⟩,⟨Z943,Z1814,Z2815,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3939,(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,(R u37 (R Z1888 u5 5) 37),Z2869⟩,⟨⟨Z334,Z4019,Z334,Z334⟩,Z1196,Z2052,Z3294⟩,⟨⟨Z554,Z4096,Z554,Z554⟩,(R u85 Z1478 85),Z2408,Z3522⟩,⟨Z764,(R (R Z1627 u16 16) u28 28),Z2650,Z3791⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3959,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R u101 Z1934 101),Z2911⟩,⟨⟨(R u65 Z440 65),Z4037,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1230,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3314⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4126,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1516,Z2428,Z3616⟩,⟨Z814,Z1724,(R Z2696 u114 114),Z3861⟩⟩,⟨⟨⟨Z155,Z3979,Z155,Z155⟩,(R u21 Z1085 21),(R u101 Z1986 101),(R u121 Z3143 121)⟩,⟨⟨(R u106 Z492 106),Z4056,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1339 u122 122),(R (R Z2221 u108 108) u123 123),Z3341⟩,⟨⟨Z648,(R Z4144 u114 114),Z648,Z648⟩,Z1550,Z2471,Z3660⟩,⟨(R u85 (R u65 Z875 65) 85),Z1788,Z2778,Z3901⟩⟩,⟨⟨⟨Z184,Z3999,Z184,Z184⟩,(R u21 Z1144 21),Z2025,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z521,Z4074,Z521,Z521⟩,(R u124 (R u92 Z1424 92) 124),Z2345,Z3465⟩,⟨⟨Z718,Z4167,Z718,Z718⟩,Z1585,(R (R Z2618 u49 49) u59 59),Z3746⟩,⟨Z953,(R Z1840 u44 44),Z2830,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3925,(R u65 Z22 65),(R u65 Z22 65)⟩,Z962,Z1845,Z2840⟩,⟨⟨(R Z270 u5 5),Z4004,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1167 85),Z2031,Z3246⟩,⟨⟨Z538,Z4080,Z538,Z538⟩,(R u124 (R u92 Z1435 92) 124),Z2385,Z3501⟩,⟨(R Z723 u110 110),Z1591,Z2627,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3945,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1001,(R u101 Z1896 101),(R Z2885 u64 64)⟩,⟨⟨Z400,Z4025,Z400,Z400⟩,Z1202,Z2057,Z3299⟩,⟨⟨Z559,Z4104,Z559,Z559⟩,(R u85 Z1493 85),Z2414,Z3569⟩,⟨Z775,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2659,Z3821⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3964,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1061 85),Z1958,(R u121 Z2943 121)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,(R u121 Z1268 121),Z2188,Z3321⟩,⟨⟨(R u92 Z603 92),Z4132,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1532,Z2433,Z3632⟩,⟨Z821,(R u106 Z1753 106),(R u101 (R u85 Z2745 85) 101),Z3880⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,(R u85 Z1108 85),(R u101 Z1997 101),Z3188⟩,⟨⟨(R u106 Z501 106),Z4061,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2313 101),Z3427⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,Z1558,(R Z2485 u110 110),Z3668⟩,⟨Z898,Z1799,(R Z2802 u114 114),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,Z979,Z1857,Z2850⟩,⟨⟨Z293,Z4010,Z293,Z293⟩,Z1182,Z2044,(R Z3259 u123 123)⟩,⟨⟨Z543,Z4086,Z543,Z543⟩,(R u124 (R u92 Z1440 92) 124),Z2390,Z3510⟩,⟨Z753,Z1597,(R Z2641 u123 123),Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1013 u28 28),Z1905,Z2896⟩,⟨⟨Z404,Z4029,Z404,Z404⟩,Z1218,(R u121 (R u106 Z2093 106) 121),(R u124 Z3303 124)⟩,⟨⟨Z563,Z4108,Z563,Z563⟩,Z1503,Z2418,Z3577⟩,⟨Z806,(R u37 (R u1 Z1666 1) 37),(R u124 Z2678 124),Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3968,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1068 85),(R u37 Z1969 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z471,Z4048,Z471,Z471⟩,Z1288,(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨⟨Z619,Z4136,Z619,Z619⟩,Z1541,(R (R Z2456 u44 44) u64 64),Z3649⟩,⟨Z826,Z1770,Z2765,Z3884⟩⟩,⟨⟨⟨Z174,Z3988,Z174,Z174⟩,Z1128,Z2009,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z506,Z4066,Z506,Z506⟩,(R u92 Z1368 92),(R u101 Z2322 101),Z3436⟩,⟨⟨Z690,Z4155,Z690,Z690⟩,Z1563,Z2560,Z3716⟩,⟨(R Z932 u114 114),Z1810,Z2812,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3935,(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,(R Z1868 u108 108),Z2856⟩,⟨⟨Z331,Z4016,Z331,Z331⟩,Z1191,Z2048,(R u124 Z3291 124)⟩,⟨⟨Z547,Z4090,Z547,Z547⟩,(R u21 Z1455 21),Z2399,Z3517⟩,⟨Z761,Z1601,(R Z2646 u123 123),Z3784⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3954,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 Z1020 92),(R u37 Z1913 37),Z2908⟩,⟨⟨(R u1 Z417 1),Z4034,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,(R u121 Z2106 121),(R u124 Z3307 124)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4113,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1513,Z2425,Z3613⟩,⟨Z810,(R u101 (R u65 Z1703 65) 101),(R u124 Z2690 124),Z3831⟩⟩,⟨⟨⟨Z149,(R Z3973 u114 114),Z149,Z149⟩,(R u21 Z1077 21),(R u37 Z1974 37),(R u121 Z3132 121)⟩,⟨⟨Z486,Z4052,Z486,Z486⟩,(R u92 Z1317 92),(R (R Z2217 u108 108) u123 123),Z3335⟩,⟨⟨(R Z644 u5 5),(R Z4141 u114 114),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1545,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3654⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,Z2771,Z3896⟩⟩,⟨⟨⟨Z179,Z3994,Z179,Z179⟩,(R u21 Z1132 21),Z2019,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z518,(R Z4071 u114 114),Z518,Z518⟩,(R u92 Z1375 92),Z2339,Z3452⟩,⟨⟨Z702,Z4161,Z702,Z702⟩,Z1572,Z2613,Z3724⟩,⟨Z944,Z1817,Z2823,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3940,(R u1 Z44 1),(R u1 Z44 1)⟩,Z990,(R u101 Z1889 101),Z2878⟩,⟨⟨Z335,Z4020,Z335,Z335⟩,Z1197,Z2053,(R u124 Z3295 124)⟩,⟨⟨Z555,Z4099,Z555,Z555⟩,(R u85 Z1481 85),Z2409,Z3524⟩,⟨Z771,(R (R Z1628 u28 28) u64 64),Z2651,Z3792⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3960,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1044 21),(R u101 Z1935 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z441 65),Z4038,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1231,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3317⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4127,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1517,Z2429,Z3617⟩,⟨Z816,Z1728,(R u37 (R u21 Z2710 21) 37),Z3866⟩⟩,⟨⟨⟨Z156,Z3980,Z156,Z156⟩,(R u85 Z1103 85),(R u101 Z1987 101),(R u121 Z3144 121)⟩,⟨⟨(R u106 Z495 106),(R Z4057 u114 114),(R u106 Z495 106),(R u106 Z495 106)⟩,Z1341,(R u37 Z2278 37),Z3372⟩,⟨⟨(R Z665 u69 69),(R Z4146 u114 114),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1553,Z2481,Z3661⟩,⟨Z883,Z1791,Z2793,Z3902⟩⟩,⟨⟨⟨Z185,Z4000,Z185,Z185⟩,(R u85 Z1156 85),Z2026,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z522,Z4075,Z522,Z522⟩,(R u124 (R u92 Z1427 92) 124),Z2349,Z3467⟩,⟨(R Z719 u110 110),Z1586,(R Z2619 u59 59),Z3752⟩,⟨Z954,Z1841,Z2832,Z3921⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
