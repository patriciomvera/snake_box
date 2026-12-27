import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (lf 1044931881915957384) (lf 745551) (lf 16040714415)) (node (node (lf 774704907479523460) (lf 13087604776) (lf 774704907479523460) (lf 774704907479523460)) (lf 11879686313) (lf 14430150867) (lf 139105067180253)) (node (node (lf 100615985504407) (lf 15772221512) (lf 100615985504407) (lf 100615985504407)) (lf 35738222026805) (lf 68725718556749) (lf 3309863)) (node (lf 319523) (lf 1630403) (lf 9076870068535266394310) (lf 3490133))) (node (node (node (lf 2483200005) (lf 12886147136) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 7315497029) (lf 811091)) (node (node (lf 1543675923) (lf 125356405981236) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 990910679573217428) (lf 8389599297)) (node (node (lf 17044376608787) (lf 138552827412566) (lf 17044376608787) (lf 17044376608787)) (lf 139101174472891) (lf 1826911) (lf 3178801)) (node (lf 125905692598437) (lf 125907571875973) (lf 66527500509225) (lf 3318163))) (node (node (node (lf 4764803079) (lf 109961632350236) (lf 4764803079) (lf 4764803079)) (lf 8707709976289488437388) (lf 6375989319) (lf 16712130775)) (node (node (lf 46732801122309) (lf 136351656640566) (lf 46732801122309) (lf 46732801122309)) (lf 103366241058964) (lf 9076798002144061472918) (lf 3383707)) (node (node (lf 10478020865789331144716) (lf 1032299) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 35738356211743) (lf 1810649) (lf 3326269)) (node (lf 56627600613383) (lf 98530627489893313900199942) (lf 128108474212521) (lf 3539303))) (node (node (node (lf 9740061023700435124228) (lf 126454441230366) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452263) (lf 1513254010252525584) (lf 8389615675)) (node (node (lf 6641530511650192507012) (lf 14228676692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9076653868811560468630) (lf 119311307448473) (lf 3277083)) (node (lf 12819095707) (lf 105015642808479) (lf 128108474179749) (lf 3342663)) (node (lf 1035927981531652230) (lf 12101532530700077023300) (lf 16980484325) (lf 3408249)))) (node (node (node (node (lf 1106053) (lf 116557896908816) (lf 1106053) (lf 1106053)) (lf 876589) (lf 1695949) (lf 16040960209)) (node (node (lf 17043571204103) (lf 125355600674856) (lf 17043571204103) (lf 17043571204103)) (lf 11879653521) (lf 14430134419) (lf 139105000063196)) (node (node (lf 118209782161559) (lf 117661971955796) (lf 118209782161559) (lf 118209782161559)) (lf 68723570860061) (lf 14832853205) (lf 3424553)) (node (lf 29140078370853) (lf 46734412161093) (lf 9076870068535266164902) (lf 3424599))) (node (node (node (lf 10000343173) (lf 14228324436) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 14027432133) (lf 2056439)) (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (lf 29140480991253) (lf 1761367) (lf 3187075)) (node (node (lf 120409073901723) (lf 15772450916) (lf 120409073901723) (lf 120409073901723)) (lf 106115557138589) (lf 52232641437727) (lf 3391797)) (node (lf 125906229502117) (lf 125908377182341) (lf 128108608659625) (lf 3342691))) (node (node (node (lf 10134560903) (lf 136349911810076) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 7449731087) (lf 16577650871)) (node (node (lf 117108257235091) (lf 13087801408) (lf 117108257235091) (lf 117108257235091)) (lf 34638307581975) (lf 136903762043093) (lf 3211535)) (node (node (lf 12684861595) (lf 16912466044) (lf 12684861595) (lf 12684861595)) (lf 69823350956063) (lf 6913040483) (lf 3440961)) (node (lf 88859811084653856798556166) (lf 113812943986823) (lf 136904835670185) (lf 3342701))) (node (node (node (lf 110511187370119) (lf 10604232734) (lf 110511187370119) (lf 110511187370119)) (lf 1450033) (lf 14027432137) (lf 114248139091603012690067514)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 4228341811) (lf 16711884953) (lf 3359007)) (node (lf 12953313433) (lf 4362592305) (lf 1062975421309026468) (lf 3490121)) (node (lf 26940786663433) (lf 114912455614661) (lf 16980484269) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 136349106503696) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 1794255) (lf 130857723298000)) (node (node (lf 9961593105864873598982) (lf 138549740404776) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3959857203) (lf 12544200348022960848916) (lf 8523833407)) (node (node (lf 118209782145159) (lf 136353669906516) (lf 118209782145159) (lf 118209782145159)) (lf 35738221912093) (lf 14832804045) (lf 3195179)) (node (lf 55528088969221) (lf 55531042021381) (lf 57731273498697) (lf 3359067))) (node (node (node (lf 11074117765) (lf 1245291) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 15906480325) (lf 2056419)) (node (node (lf 14161207443) (lf 13087719478) (lf 14161207443) (lf 14161207443)) (lf 1387137825643986964) (lf 1540278906820018198) (lf 3260675)) (node (node (lf 981886983952629915) (lf 15435915366) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905971885) (lf 14967070879) (lf 3522869)) (node (lf 1026919682362613892) (lf 8412670172895966150788) (lf 136904835915977) (lf 3457381))) (node (node (node (lf 13355901063) (lf 98966650126366) (lf 13355901063) (lf 13355901063)) (lf 4228243471) (lf 14966972615) (lf 136905708339416)) (node (node (lf 99516339658901) (lf 125357211287616) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973036613654) (lf 14564384921) (lf 3490067)) (node (lf 34636696870935) (lf 34638307647519) (lf 55531981545509) (lf 3178821)) (node (lf 127005338443943) (lf 127008023109831) (lf 876643) (lf 3309935))) (node (node (node (lf 110512261111941) (lf 14362001443) (lf 110512261111941) (lf 110512261111941)) (lf 26941055115281) (lf 1712273) (lf 2072701)) (node (node (lf 30238650327047) (lf 16913031292) (lf 30238650327047) (lf 30238650327047)) (lf 94905178124558541550665754) (lf 6376087635) (lf 3178789)) (node (lf 12953297049) (lf 12953575601) (lf 61029808365607) (lf 3260747)) (node (lf 10920940892388331913224) (lf 7969930299079227113608) (lf 1957999) (lf 3309947)))) (node (node (node (node (lf 1409359877) (lf 1245219) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 5436448837) (lf 130857454665904)) (node (node (lf 10035389090457605750796) (lf 12080144436) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 92484965266054652776169490) (lf 1531274456545656852) (lf 14093884496544365527102)) (node (node (lf 10268893333) (lf 126458199326806) (lf 10268893333) (lf 10268893333)) (lf 68723570745373) (lf 16980353181) (lf 3326251)) (node (lf 88255274378863047984037892) (lf 125907840344261) (lf 57731273269289) (lf 3293533))) (node (node (node (lf 13221798021) (lf 1245310) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 1695823) (lf 1859763)) (node (node (lf 46731190509587) (lf 125356540198966) (lf 46731190509587) (lf 46731190509587)) (lf 103366241173668) (lf 9076798002144061571270) (lf 3350935)) (node (node (lf 51129237069845) (lf 15436071014) (lf 51129237069845) (lf 51129237069845)) (lf 1564735) (lf 1004422578034032798) (lf 3506487)) (node (lf 25841275035655) (lf 56630687899719) (lf 15638241481) (lf 3408231))) (node (node (node (lf 40134925950983) (lf 13087522846) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 8781650092566125265038) (lf 16712007896)) (node (node (lf 117110136316053) (lf 136352327729216) (lf 117110136316053) (lf 117110136316053)) (lf 1107989974220161190) (lf 14564368585) (lf 3227927)) (node (lf 10551960982613777399822) (lf 106115691405495) (lf 13134568226422340206628) (lf 3342661)) (node (lf 127005875364007) (lf 8486430125394151096454) (lf 1941613) (lf 3391859))) (node (node (node (lf 7379382255801213173892) (lf 98967321215016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702697) (lf 5704933395) (lf 8389501021)) (node (node (lf 10256632915856606773254) (lf 117661166649416) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16845873339) (lf 1810525) (lf 3326245)) (node (lf 1581209) (lf 581699) (lf 13208364209916567371814) (lf 3375445)) (node (lf 792726454291169416) (lf 8560262142083443753096) (lf 13503516619794991923246) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 3342721) (lf 155653) (lf 155653)) (lf 1044931881915941000) (lf 876623) (lf 131407143362735)) (node (node (lf 918828892453732493) (lf 109962437656616) (lf 918828892453732493) (lf 918828892453732493)) (lf 12953460909) (lf 14698586323) (lf 139105067180221)) (node (node (lf 118208171548823) (lf 136352864600136) (lf 118208171548823) (lf 118208171548823)) (lf 35738222026781) (lf 51132995575837) (lf 3326247)) (node (lf 417827) (lf 1728707) (lf 9076870068535266394278) (lf 3539285))) (node (node (node (lf 4630683653) (lf 1245251) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 5167947789) (lf 811059)) (node (node (lf 3422724115) (lf 126455917625396) (lf 3422724115) (lf 3422724115)) (lf 12282388627) (lf 972894631594852500) (lf 211114689265784)) (node (node (lf 32437673631771) (lf 14362329174) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021045) (lf 69825364451415) (lf 3277107)) (node (lf 99517145063557) (lf 125908377247941) (lf 15638257893) (lf 3514795))) (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 7449731143) (lf 16712130743)) (node (node (lf 10182836931262867980292) (lf 138550679928886) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1499191) (lf 9076798001593970114710) (lf 3178761)) (node (node (lf 10478164998020038606868) (lf 1925246) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 69823350956087) (lf 1810641) (lf 3350935)) (node (lf 56628540203047) (lf 98531217785703672605851654) (lf 16712016073) (lf 3178861))) (node (node (node (lf 9740205138888510980100) (lf 10604077086) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 16040583343) (lf 14027448521) (lf 8523833435)) (node (node (lf 7822122132367603810436) (lf 14362001475) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228358203) (lf 136903762026649) (lf 3375389)) (node (lf 12953313437) (lf 864796144299262110) (lf 1062977070778040516) (lf 3375433)) (node (lf 1384489) (lf 12101532526851584983048) (lf 15906676941) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (lf 483375) (lf 1679555) (lf 16040730801)) (node (node (lf 25840603766799) (lf 126455112319016) (lf 25840603766799) (lf 25840603766799)) (lf 7084346957107568115856) (lf 1744981) (lf 139105000063164)) (node (node (lf 118208171532435) (lf 125358553464916) (lf 118208171532435) (lf 118208171532435)) (lf 35738221977645) (lf 16980353243) (lf 3457321)) (node (lf 55528357437477) (lf 55531042054213) (lf 9076870067985174806694) (lf 3473751))) (node (node (node (lf 11074084997) (lf 14362542166) (lf 11074084997) (lf 11074084997)) (lf 4094009357) (lf 14832771277) (lf 2023651)) (node (node (lf 10403094675) (lf 12080627764) (lf 10403094675) (lf 10403094675)) (lf 33538661720085) (lf 52232641372183) (lf 3195139)) (node (node (lf 120409073868947) (lf 136354743648356) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472885) (lf 69825364418591) (lf 3424565)) (node (lf 125906229436549) (lf 8412670172896167502018) (lf 16712016103) (lf 3375461))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 14027448519) (lf 1117028512710705334)) (node (node (lf 117108525670547) (lf 109964048269376) (lf 117108525670547) (lf 117108525670547)) (lf 1396149973036711974) (lf 119311441764505) (lf 3326223)) (node (lf 12684861589) (lf 34638576148511) (lf 106993846205060452603936802) (lf 3473729)) (node (lf 88859811120685952352403462) (lf 127008023060679) (lf 9150634525732254580904) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 12214255651) (lf 110512261111943) (lf 110512261111943)) (lf 35737416622121) (lf 14027432137) (lf 16980599003)) (node (node (lf 30238650327059) (lf 15436636262) (lf 30238650327059) (lf 30238650327059)) (lf 8254906427) (lf 136903761928345) (lf 3440927)) (node (lf 1302681) (lf 4362575921) (lf 1062977070777794724) (lf 3162443)) (node (lf 10920940892388331929636) (lf 114912455614601) (lf 139104127590605) (lf 3539321)))) (node (node (node (node (lf 1597587) (lf 9664708624) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 1794243) (lf 130857723297968)) (node (node (lf 96216999387271) (lf 11275321384) (lf 96216999387271) (lf 96216999387271)) (lf 3557187603) (lf 1531274456545771540) (lf 8523735103)) (node (node (lf 6715326495144419672198) (lf 138552693194836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33538661785629) (lf 16980353237) (lf 3244331)) (node (lf 55528894341157) (lf 97926090784102505085681668) (lf 57731273498665) (lf 3178845))) (node (node (node (lf 13221601413) (lf 1925272) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 13758931085) (lf 2056403)) (node (node (lf 12013756563) (lf 109963377180726) (lf 12013756563) (lf 12013756563)) (lf 11363464594523139899412) (lf 1540282755446259734) (lf 3293443)) (node (node (lf 981886983952621714) (lf 15772467302) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905971869) (lf 14967038159) (lf 3359031)) (node (lf 1026919682631049348) (lf 1630279) (lf 136904835915945) (lf 3506533))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 16040714439) (lf 16712122600)) (node (node (lf 117108525703317) (lf 126456722931776) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579116744491030) (lf 136903762043081) (lf 3522835)) (node (lf 34636696838159) (lf 69823216672815) (lf 57731139018789) (lf 3227973)) (node (lf 100616656707719) (lf 118211393151111) (lf 1007723) (lf 3342703))) (node (node (node (lf 110512261177481) (lf 15435874339) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 1728595) (lf 8389615709)) (node (node (lf 47830836371463) (lf 1032259) (lf 47830836371463) (lf 47830836371463)) (lf 12819341499) (lf 8255135771) (lf 3195173)) (node (lf 1286297) (lf 12953559217) (lf 56631493189671) (lf 3293515)) (node (lf 92919941079177) (lf 8560226109437932765320) (lf 69826438291535) (lf 3342715)))) (node (node (node (node (lf 2483101701) (lf 11275534376) (lf 2483101701) (lf 2483101701)) (lf 128655344124076) (lf 6241787981) (lf 129757943038128)) (node (node (lf 11879456905) (lf 109963242962996) (lf 11879456905) (lf 11879456905)) (lf 12282405043) (lf 119311307415701) (lf 8523849849)) (node (node (lf 10268893321) (lf 14362173526) (lf 10268893321) (lf 10268893321)) (lf 95509714830349899919687708) (lf 139103053717709) (lf 3457325)) (node (lf 88255274414894044026257412) (lf 112713432342661) (lf 66527500738633) (lf 3342685))) (node (node (node (lf 7231862348606289805445) (lf 86871887822876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218149) (lf 5436465223) (lf 1728691)) (node (node (lf 46732801122323) (lf 126456051843126) (lf 46732801122323) (lf 46732801122323)) (lf 103366241173652) (lf 8191327264458147414166) (lf 3416479)) (node (node (lf 51131384569883) (lf 16643981419) (lf 51131384569883) (lf 51131384569883)) (lf 35738356244535) (lf 1827037) (lf 3522871)) (node (lf 56628003282983) (lf 47833655336967) (lf 15638241449) (lf 3424615))) (node (node (node (lf 40133315338245) (lf 109961766567966) (lf 40133315338245) (lf 40133315338245)) (lf 16040468655) (lf 1712209) (lf 2056315)) (node (node (lf 117108525670533) (lf 138551351017536) (lf 117108525670533) (lf 117108525670533)) (lf 1107989974220161174) (lf 16711885013) (lf 3277079)) (node (lf 10551960982613777367054) (lf 106115691372719) (lf 13134550210374361710628) (lf 3211591)) (node (lf 127005875298439) (lf 8486466157489704943750) (lf 68726792429645) (lf 3539315))) (node (node (node (lf 24740957921293) (lf 100066832859176) (lf 24740957921293) (lf 24740957921293)) (lf 12953460911) (lf 6107619411) (lf 8389500989)) (node (node (lf 10256777031044682629126) (lf 125357748158536) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16845889723) (lf 68725718605909) (lf 3211559)) (node (lf 1581201) (lf 680003) (lf 13208337187768711561254) (lf 3391829)) (node (lf 1044931881915957412) (lf 647245) (lf 13503584176538449985582) (lf 3359103))))) (node (node (node (node (node (lf 155655) (lf 10201726992) (lf 155655) (lf 155655)) (lf 385069) (lf 876635) (lf 1076488969238724782)) (node (node (lf 918828892453707908) (lf 116559507521576) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686289) (lf 14295916691) (lf 139105067049149)) (node (node (lf 100615582834823) (lf 138551887888456) (lf 100615582834823) (lf 100615582834823)) (lf 33539064504349) (lf 68725718556701) (lf 3375401)) (node (lf 811043) (lf 1859779) (lf 8781695141208057757862) (lf 3359063))) (node (node (node (lf 4630814725) (lf 1597592) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 7315628109) (lf 679987)) (node (node (lf 3422740499) (lf 12080472116) (lf 3422740499) (lf 3422740499)) (lf 837769598330101906) (lf 990909030104334484) (lf 211114689265728)) (node (node (lf 50029859676187) (lf 126459138850916) (lf 50029859676187) (lf 50029859676187)) (lf 139100906021021) (lf 52232909938719) (lf 3309875)) (node (lf 125906229469349) (lf 117111747289221) (lf 136904835916005) (lf 3162467))) (node (node (node (lf 4764917767) (lf 125354795368476) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 5302181903) (lf 16577781975)) (node (node (lf 10182981046450943836164) (lf 12214845494) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 34638307680279) (lf 14564384981) (lf 3211529)) (node (node (lf 10478164998020038606860) (lf 138555109113976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 35738356146207) (lf 122060556402896) (lf 3375425)) (node (lf 56628540137479) (lf 118211393167559) (lf 16712016041) (lf 3244397))) (node (node (node (lf 110510650499207) (lf 136350046027806) (lf 110510650499207) (lf 110510650499207)) (lf 16040452239) (lf 14027448521) (lf 8523833403)) (node (node (lf 7822230220957885309074) (lf 14362894422) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4094124083) (lf 16711885001) (lf 3490077)) (node (lf 1302685) (lf 1581121) (lf 1062977070778040484) (lf 3408201)) (node (lf 26940786663461) (lf 12101532530700077023240) (lf 15906676909) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 126453501706256) (lf 1597573) (lf 1597573)) (lf 876603) (lf 1794253) (lf 15906709713)) (node (node (lf 43432789811215) (lf 15771959336) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 51132995510293) (lf 139104999932092)) (node (node (lf 118209782145171) (lf 126458065109076) (lf 118209782145171) (lf 118209782145171)) (lf 35738221977629) (lf 139103053766869) (lf 3522857)) (node (lf 29139809902597) (lf 46734143692805) (lf 1908841) (lf 3490135))) (node (node (node (lf 13221568645) (lf 15302066276) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 15906513101) (lf 2023635)) (node (node (lf 14161191059) (lf 105565330604086) (lf 14161191059) (lf 14161191059)) (lf 1387141674136125476) (lf 1540282755446358086) (lf 3227907)) (node (node (lf 837756402579759250) (lf 138553766936676) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472877) (lf 12913288357382577569822) (lf 3473717)) (node (lf 810742502202318980) (lf 7822338331541218279556) (lf 15638257865) (lf 3391845))) (node (node (node (lf 10134610055) (lf 10470015004) (lf 10134610055) (lf 10134610055)) (lf 3154436111) (lf 14966989007) (lf 2039929)) (node (node (lf 117110136283283) (lf 116561118134336) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973036711958) (lf 14564384969) (lf 3522833)) (node (lf 8117414155484147122316) (lf 69823216705591) (lf 15504023779) (lf 3522881)) (node (lf 100617059377319) (lf 118210990497927) (lf 893035) (lf 3244399))) (node (node (node (lf 92919001325701) (lf 12885426211) (lf 92919001325701) (lf 92919001325701)) (lf 26941189333009) (lf 1712333) (lf 16980598971)) (node (node (lf 47830836371475) (lf 16643981379) (lf 47830836371475) (lf 47830836371475)) (lf 3959840795) (lf 6376104027) (lf 3490079)) (node (lf 1302673) (lf 1441187619047702576) (lf 1892455) (lf 3195211)) (node (lf 10920940888539839889416) (lf 114912455598217) (lf 139104127590573) (lf 3187075)))) (node (node (node (node (lf 106662426886276) (lf 10470227996) (lf 106662426886276) (lf 106662426886276)) (lf 1925293) (lf 1053962173398220994) (lf 1071986469257216176)) (node (node (lf 783713206245908614) (lf 100067638165556) (lf 783713206245908614) (lf 783713206245908614)) (lf 3959873587) (lf 1531270608053633044) (lf 69827243532351)) (node (node (lf 7895918115861830975622) (lf 14228111444) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570810925) (lf 14832803997) (lf 3260715)) (node (lf 55528894275589) (lf 97926681079912863791333380) (lf 66527500755017) (lf 3195229))) (node (node (node (lf 11074183301) (lf 16644243576) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 15906480269) (lf 2056371)) (node (node (lf 7748434236364146507923) (lf 116560447045686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136010772) (lf 12617996332616565440534) (lf 3318163)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 139100905906333) (lf 14967038111) (lf 3408183)) (node (lf 1368103) (lf 47834058006599) (lf 128108608430249) (lf 3539301))) (node (node (node (lf 1122313) (lf 105563719991326) (lf 1122313) (lf 1122313)) (lf 91277957943850287122137102) (lf 13893165199) (lf 16712122584)) (node (node (lf 99516071190661) (lf 12885778496) (lf 99516071190661) (lf 99516071190661)) (lf 105015642742935) (lf 119311441666201) (lf 3178773)) (node (lf 10551816850382935736334) (lf 69823216672799) (lf 59930162274341) (lf 3260741)) (node (lf 127005875314855) (lf 127008023044231) (lf 1941739) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 16643981347) (lf 110512261243017) (lf 110512261243017)) (lf 11215908654132681342992) (lf 5839167571) (lf 8389615677)) (node (node (lf 47832447049751) (lf 1597566) (lf 47832447049751) (lf 47832447049751)) (lf 12685107379) (lf 104576584825608357357961242) (lf 3227941)) (node (lf 1581213) (lf 106115624304816) (lf 61029808136231) (lf 3342667)) (node (lf 97318121808009) (lf 8560262138234951729288) (lf 69826438291503) (lf 3391869)))) (node (node (node (node (lf 4630585349) (lf 12080840756) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 7315529805) (lf 1007715)) (node (node (lf 7674638247921714299016) (lf 116560312827956) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550840499) (lf 121510330671253) (lf 8523849793)) (node (node (lf 10268876937) (lf 15772336214) (lf 10268876937) (lf 10268876937)) (lf 95509714830349899919622172) (lf 139103053717661) (lf 3457327)) (node (lf 99517413531813) (lf 125908377215173) (lf 66527500738601) (lf 3211615))) (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 6376005711) (lf 1126035161941164210)) (node (node (lf 46731190509573) (lf 12214689846) (lf 46731190509573) (lf 46731190509573)) (lf 99517749035156) (lf 9076798002144061571222) (lf 3514795)) (node (node (lf 51129237020685) (lf 16644923512) (lf 51129237020685) (lf 51129237020685)) (lf 35738356244511) (lf 1827033) (lf 3391803)) (node (lf 30239321546759) (lf 56630687948871) (lf 136904835899593) (lf 3457383))) (node (node (node (lf 40134925950981) (lf 116558836432926) (lf 40134925950981) (lf 40134925950981)) (lf 12819226791) (lf 44535523123217) (lf 8523849851)) (node (node (lf 117110136348821) (lf 12885934144) (lf 117110136348821) (lf 117110136348821)) (lf 1107986125593821334) (lf 14564368537) (lf 3293463)) (node (lf 10671579287) (lf 106115691372703) (lf 13134568226422339960868) (lf 3227975)) (node (lf 819750800968704134) (lf 1646665) (lf 68726792429613) (lf 3252619))) (node (node (node (lf 42333143965709) (lf 105564391079976) (lf 42333143965709) (lf 42333143965709)) (lf 11879702673) (lf 5839151123) (lf 8389369917)) (node (node (lf 100615582834835) (lf 126457259802696) (lf 100615582834835) (lf 100615582834835)) (lf 9224227824150620029082) (lf 51133398294557) (lf 3227943)) (node (lf 864778000343957648) (lf 811075) (lf 13208364209916567142438) (lf 3424597)) (node (lf 8560081976655523119240) (lf 745549) (lf 16040911055) (lf 3383707))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105562780467216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 12175328519692063703106) (lf 16040960233)) (node (node (lf 1171471) (lf 117659019165736) (lf 1171471) (lf 1171471)) (lf 12953460905) (lf 14698602707) (lf 139104127525053)) (node (node (lf 118207768879239) (lf 13422805064) (lf 118207768879239) (lf 118207768879239)) (lf 68723570860085) (lf 12839492372788972978204) (lf 3408169)) (node (lf 1351717) (lf 1613893) (lf 9076843046387410583718) (lf 3408215))) (node (node (node (lf 9463472261) (lf 13423018056) (lf 9463472261) (lf 9463472261)) (lf 3020201997) (lf 6241755149) (lf 1666398938913718322)) (node (node (lf 82814444134824463330082835) (lf 136351522422836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482805) (lf 990910679573102740) (lf 3162371)) (node (node (lf 10404369013426501148690) (lf 15301697636) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557138605) (lf 69825364418639) (lf 3375413)) (node (lf 125905424130181) (lf 125907840311429) (lf 128108608659657) (lf 3309923))) (node (node (node (lf 4765048839) (lf 126454307012636) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 7449862223) (lf 16577781943)) (node (node (lf 99516071190675) (lf 12885450816) (lf 99516071190675) (lf 99516071190675)) (lf 30239992635415) (lf 119311441764553) (lf 3244301)) (node (node (lf 10478164998020038557708) (lf 16644030584) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 69823350956079) (lf 1859683) (lf 3408193)) (node (lf 88858040197222780681601030) (lf 127007486189767) (lf 15638012073) (lf 3309933))) (node (node (node (lf 92919001325703) (lf 138549069316126) (lf 92919001325703) (lf 92919001325703)) (lf 8781505959783715618958) (lf 1712335) (lf 8255135803)) (node (node (lf 7822230220957885309060) (lf 15302418532) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8254890043) (lf 14564270233) (lf 3522845)) (node (lf 10671562897) (lf 4362592317) (lf 1044961022799544484) (lf 3457353)) (node (lf 22542605918217) (lf 12101532530700077006856) (lf 16980484301) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 15771762704) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 1695939) (lf 15906513073)) (node (node (lf 9961593105863934074886) (lf 136350717116456) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3691421747) (lf 1531274456545771588) (lf 139104060407996)) (node (node (lf 118208171532423) (lf 15772319828) (lf 118208171532423) (lf 118208171532423)) (lf 68723839311925) (lf 139103053766813) (lf 3162411)) (node (lf 55528894308389) (lf 55531042086981) (lf 66527500755045) (lf 3539287))) (node (node (node (lf 10000375941) (lf 15436284006) (lf 10000375941) (lf 10000375941)) (lf 90673421238059478307602444) (lf 14832738501) (lf 2023603)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125460) (lf 1540282755446358038) (lf 3252619)) (node (node (lf 981871590655615122) (lf 15301853284) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472861) (lf 14967070935) (lf 3506485)) (node (lf 1026915284316102788) (lf 8412634141899923931268) (lf 15638257833) (lf 3424613))) (node (node (node (lf 11208417415) (lf 92369580261406) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 16040730831) (lf 25233924200)) (node (node (lf 86321931657349) (lf 117660629778496) (lf 86321931657349) (lf 86321931657349)) (lf 1396146124410372118) (lf 16711885015) (lf 3391763)) (node (lf 1302559) (lf 69823216705567) (lf 1876069) (lf 3547567)) (node (lf 96218610196615) (lf 127007083520135) (lf 909419) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 13422362659) (lf 110511187370117) (lf 110511187370117)) (lf 35737416605737) (lf 1712329) (lf 16846119099)) (node (node (lf 47832446984211) (lf 16644595832) (lf 47832446984211) (lf 47832446984211)) (lf 8254873627) (lf 8255152219) (lf 3522847)) (node (lf 1581215) (lf 12953575613) (lf 57731273482279) (lf 3244363)) (node (lf 10920940892388331929608) (lf 8560262142083443769540) (lf 139104127393965) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 10604445726) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 1679437) (lf 130857723101360)) (node (node (lf 927837191354310790) (lf 105565196386356) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 12544200348022960848916) (lf 69826438225983)) (node (node (lf 7896026205551422750854) (lf 125358687682646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723570810909) (lf 16980353229) (lf 3309867)) (node (lf 88253503491431971867082756) (lf 117111747322053) (lf 66527500754985) (lf 3277149))) (node (node (node (lf 13221666949) (lf 16912679036) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 8707854109071898083468) (lf 1859795)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 135804653068439) (lf 3326211)) (node (node (lf 33537051025429) (lf 138553901154406) (lf 33537051025429) (lf 33537051025429)) (lf 7084401006900703232156) (lf 14966972575) (lf 3473719)) (node (lf 30239724216359) (lf 56630151028807) (lf 16712016101) (lf 3359079))) (node (node (node (lf 40133315338247) (lf 10603749406) (lf 40133315338247) (lf 40133315338247)) (lf 11879702695) (lf 16040845519) (lf 136905708339416)) (node (node (lf 117108257235077) (lf 15772155968) (lf 117108257235077) (lf 117108257235077)) (lf 855784546461073558) (lf 136903762043033) (lf 3211543)) (node (lf 10551960982613777399830) (lf 69823216607263) (lf 13134568226422340206660) (lf 3293509)) (node (lf 127004935774343) (lf 7896134315035445444742) (lf 1958123) (lf 3359091))) (node (node (node (lf 6198790635083801870468) (lf 1032227) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106114751783081) (lf 6107603027) (lf 68727732019293)) (node (node (lf 47832446984199) (lf 116561655005256) (lf 47832446984199) (lf 47832446984199)) (lf 12685107355) (lf 9224371956933029675162) (lf 3309861)) (node (lf 1253521) (lf 565315) (lf 13208364209916567371846) (lf 3342673)) (node (lf 128104447385737) (lf 8560262142083443769480) (lf 13503584176538450182222) (lf 3416479)))) (node (node (node (node (lf 4630618117) (lf 12215058486) (lf 4630618117) (lf 4630618117)) (lf 3288703013) (lf 6241755205) (lf 1007667)) (node (node (lf 1204243) (lf 117659824472116) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 990910679573217476) (lf 8523817025)) (node (node (lf 972861642219094152) (lf 136353804124246) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557187765) (lf 139103053652125) (lf 3522863)) (node (lf 95119098552453) (lf 117111478853765) (lf 57731139051561) (lf 3277151))) (node (node (node (lf 1543577607) (lf 105563585773596) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 7449747535) (lf 16712130791)) (node (node (lf 46732801187861) (lf 15772074038) (lf 46732801187861) (lf 46732801187861)) (lf 846776247694688404) (lf 9076770979996205891734) (lf 3547567)) (node (node (lf 51131384569877) (lf 16912449643) (lf 51131384569877) (lf 51131384569877)) (lf 35738356211759) (lf 1827025) (lf 3178813)) (node (lf 56628540153895) (lf 56630687883271) (lf 136904835899561) (lf 3506535))) (node (node (node (lf 40134926016521) (lf 125354929586206) (lf 40134926016521) (lf 40134926016521)) (lf 11745419407) (lf 44535388905489) (lf 8389615707)) (node (node (lf 117110136283269) (lf 13422362691) (lf 117110136283269) (lf 117110136283269)) (lf 1107989974220062870) (lf 136903762026697) (lf 3244315)) (node (lf 10671579279) (lf 105015911309471) (lf 130307766132933) (lf 3293511)) (node (lf 1035923583082487942) (lf 40136939708425) (lf 13429788191944845393964) (lf 3375481))) (node (node (node (lf 9887797121270329483268) (lf 11274838056) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751766697) (lf 6107586579) (lf 14020088513050138345532)) (node (node (lf 118207768879251) (lf 13422649416) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 68725718605853) (lf 3260711)) (node (lf 303139) (lf 1614019) (lf 131407143297191) (lf 3473749)) (node (lf 1044928033423917192) (lf 876621) (lf 16040911023) (lf 3441023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b2334c5d30cd1 0x18bc16f494b8772 0xa6c16d42d785ae 0x253623a84ae85bf) (w 0x1eb24a7c5b507e5 0xca415d49518fee 0x25563fe878492a7 0x1ff439947638ec6)) (q (w 0x1fd63fb87f492af 0x83c1a981b70595 0x1abc37887130332 0x1c35386ad0d52) (w 0x18bc31c858292b3 0x178401b83ae92b7 0x19ac344849f0942 0x1894257495d8906))) (q (q (w 0x1a2431984a092bf 0x258e14782cc92c3 0x11d4249496581ea 0x1fee3fe87fa92cf) (w 0x11d44b4c0f50961 0x12ec31684c092d7 0x130629983c50977 0x37c4b6c39f0945)) (q (w 0x1bfe3e786fe92df 0x25c645485e11141 0x219a4b9c6290d11 0x15da4bac8db02de) (w 0x139c48149778a92 0x1394413497989d2 0x12824bdc979106a 0x1ff43bc497d81b2)))) (q (q (q (w 0x12b4248897f8f0a 0x1fdc3a3449188ea 0x260e2e189069303 0x12524c2c46f0a89) (w 0x261e23a84ad12fe 0x1f5e36087d70c4d 0x1caa4c4c16b10c9 0x5ac42a472b8fca)) (q (w 0x1e2a4c6c1791317 0x1c9a4c7c7bd0faa 0x264e165899192ae 0x156a4cac5c90cb1) (w 0x1fdc3bd49978c42 0x20b42de88349333 0x17042b1499b904e 0xdb44c08728933b))) (q (q (w 0x13cc17781269303 0x13ce32482da85df 0x1df24cfc3cb097d 0x14d425e477d8fca) (w 0x268e1cb849e9343 0x241a4d2c4e71195 0xf3425d49a789ce 0x26ae3fe87449353)) (q (w 0x1d124d6c6d701f1 0x1cac15a49af92ae 0x1962395c36d0e92 0x18bc15d49b18b86) (w 0x9fe13f821a9367 0x26d644d84eb114d 0x946128824d0595 0xac2399c7330595))))) (q (q (q (q (w 0x190449149b7851e 0x26ee32186569373 0x1b724dec5e10d1d 0x1af437246b58d6a) (w 0x244c06c88a88d7b 0x22ac06c89148dbb 0x1c5c3d087728dcb 0x19524dfc20f080e)) (q (w 0x240c47c89c18c82 0x27160e982dc9387 0xdd24e3c6430ca9 0xf3400a49c9850e) (w 0x2736195868c9397 0x1c6610786b90e31 0x12824c9c993136d 0xa3c4c949cf8902))) (q (q (w 0x274602981fe9327 0x156a4e9c1d305ad 0xccc34649d58c46 0x2766336821a93af) (w 0x128236cc7dd0db1 0x8c410d49db8a3a 0x277e3fb872893bb 0x1a3a477c8ef0029)) (q (w 0x278e28f89e18bce 0x27963c087a30e5d 0x27a624a89e78562 0x13ac48f49eb851e) (w 0x135c47c49ed89aa 0x1dfa4f6c9ed1206 0x12544f7c7b10faa 0xa8c00a49f18ab6)))) (q (q (q (w 0x27d619982ba93e7 0x1e024fbc1cd05ad 0x5e444b47818f46 0x272e1c089ca93f3) (w 0x1a3a4fdc179119d 0x1f943f149fd8bb2 0x26643f047e38e92 0x26a2500c49513ff)) (q (w 0x14d425d49a98a5e 0x28163fe87b69407 0x17843084a078f56 0x18b431d82dc9413) (w 0x2836503857a9417 0x1512507c66b09ed 0x189424a4a118a2e 0x1c5e38b820e9427))) (q (q (w 0x28562da81d70401 0x181250bc51913ad 0x27cc16e4a1988a6 0x27ce0ea8647079e) (w 0x186a50dc5191029 0x1cd250ec5e90502 0xa3c39482cd0d76 0x216400a4a1f936e)) (q (w 0x27d614d89f490b3 0x288608280fd0029 0x288e2e382870401 0x288647a8a211189) (w 0xb2a512c7e50ff1 0x1fdc3834a278686 0x1f943a447298e52 0x1afc3c747098e12)))))) (q (q (q (q (q (w 0x159a3a4c73b096a 0x19bc31e4a29873a 0x28ae26f86568cdf 0x1942516c625055d) (w 0x17c4024a2f8c7e 0x28ce3ee86ac9463 0x86a51ac0070e26 0x1dba51bc3230662)) (q (w 0x28ce20380071466 0xab251cc02503d9 0x1f743b74a3b851e 0x28fe14d82bc947b) (w 0x1d92520c63f0ca5 0xb2a521c77b0fee 0xcd410d4a45851e 0x63c2ad4a47864a))) (q (q (w 0x1ade35c86b69493 0x155a35cc29f0169 0x1eb42478a4b8c42 0x86a35dc6bb0ef6) (w 0xaf415d835f046e 0x18f23d6c29b05be 0x1e8c3c64a4d8542 0x86a528c739149f)) (q (w 0xd0c5224a538542 0x23441c588ca94ab 0x29662f1856294af 0x194252dc4750959) (w 0x29442594a5d8992 0x298652882ce94bf 0x123a531c7a30ed1 0x1df43fc4a658716)))) (q (q (q (w 0x1abc35680068efb 0x1abe36087328d5b 0x1b0612e825706e9 0x1cce15886250925) (w 0x19ba3fcc45b0c21 0xe2c450466f890e 0xe2c4594a679136 0x294c16d4a699172)) (q (w 0xa6c15c4a5383b2 0x1c3635f870c94d7 0x86a39dc6bf0e75 0x1afc3984a6d83a2) (w 0x1cc651a820e8d7f 0xb2a389c713041d 0x1dbc2034a358c46 0xc7e18f821a8edf))) (q (q (w 0x1c1a537c5e10ac9 0x8dc15d4a7192a2 0x1d9e3ea876694e7 0x1592521ca430929) (w 0x1a9c0034a758bda 0x1f5438546a78d52 0x1c2e53084b08d53 0xb4217ec2a105f9)) (q (w 0x26ac3c24a778682 0x29e61d485669357 0x21f253dc3a9094d 0x194253ec8ad03aa) (w 0x1ff43824a7f89c6 0x15644f784929503 0x2a1624084bc9507 0x12c2543c0e90961))))) (q (q (q (q (w 0xc7a544c2d314a2 0x13a432c431f864e 0x2a364c882ae9517 0x128a547c70d03d5) (w 0x1ff43d54a918902 0xac431185589527 0xd5407a8a88952b 0x15dc30e8698952f)) (q (w 0x12c431085769533 0x2a7628289669537 0x270254fc5b70ca5 0x141424949c1899e) (w 0x48c09289be9543 0x2a9623783f09547 0x194a553c4db0ca9 0xd8a554c63f0b56))) (q (q (w 0x452555c2110426 0x1eba08ac00b0012 0x14cc25c47af944a 0x121c29784b8944b) (w 0x43424484be955b 0x14f425f4aaf8c92 0x14ac4a34ab18986 0x25344bf84929567)) (q (w 0x2ade52b8494956b 0x84c14e81af0571 0x2ae63fb87b88427 0x2aee028805305b9) (w 0xfe255ec6210af5 0x13944d84abf88de 0x2b0e2d586589583 0x160a562c76307c5)))) (q (q (q (w 0x25fc2584ac78a9a 0x2b2623a83b912ce 0x1e2c16986250969 0x1ef43ea8acb8e6e) (w 0x23441dc85490af6 0x16342e185b71196 0x1a6430f82d2959b 0x1f943ea87ff0e6e)) (q (w 0x2b32169c7bb0f7a 0x1eee1aa80f50a56 0x188c3d187bf0af5 0x1e362588a890f1a) (w 0xd5407a852b1595 0xb4e16985788fff 0x19fa565c12509e9 0x1ebc2ac477d8efa))) (q (q (w 0x17762ee818b0cfe 0x155a3d7c5c31201 0x1764345490193de 0x1e443fe86e2959b) (w 0x11ec0928acb0286 0x1b8e2db88b8824b 0x1dea3dec7d50f79 0x299c24a477b9572)) (q (w 0x177255cc3dd08ea 0x2a043db43198632 0x1ec63ea87b08bbb 0x1ede31f85a50ca1) (w 0xaea540c4e91585 0x2dc3468acb8c6a 0x2b3e247849509f2 0x61c31a8acd0ab9))))))) (q (q (q (q (q (q (w 0x161a568c2c10576 0xb62569c1b50766 0x2af42584ad583b2 0xa401582c0957b) (w 0x16842cb88fc95af 0x2b6e2f0868a95b3 0x2a4e2ad8a930f09 0x15241dc838b0962)) (q (w 0x277612c89dc95bb 0x1da63d1876907c9 0xae256fc0d90945 0x18e415e4ae18c72) (w 0x1ade35b800695c7 0x50c0a3807b1545 0x2b960df89348287 0x1e32573c52f0975))) (q (q (w 0xbcc1b14ae98772 0x2bae0d582bc86c7 0x123c576c13902ad 0x1f943bc86eb092a) (w 0x12bc3c287890ffa 0xb62375c4750716 0x97416e478584c2 0x86c3c4c29b05be)) (q (w 0x2a923f2c6290cda 0x15242bc4aa58766 0x2bc632382de95df 0xb7e16f878906c5) (w 0x45a1b1ca730579 0x12d208bc00b0012 0x290c1f14a73949e 0x1d363a7874c9487)))) (q (q (q (w 0x15ea579c25705ad 0x2bde1dc8af58a92 0xaec3c487ad05bd 0x8ec34742df8536) (w 0x11bc2d683f68f5b 0x2054375882c95f3 0x3c00480e295f7 0x2bfe28984a095fb)) (q (w 0x2c0619683210435 0x1602550c0bf1541 0x11d455a4b038a9a 0x1bbe3a786ee956b) (w 0x1d4a57cc3cf15f1 0x28f61ca8407147a 0x2c1643380f51185 0x1a24583c6310ad1))) (q (q (w 0x218407a88ba9613 0xc411c81ae9617 0x18162eb8604961b 0xf621edc38107b5) (w 0xe041eb43d98702 0xeae1bf83aa87af 0xeb21d8c37f0761 0xdfc1d743ad86fe)) (q (w 0x130626684c0875f 0x297250cc5d71431 0x190c3294a5d8c82 0x254e0688952961f) (w 0x71a2efc5cd0bbd 0x6040e541c78302 0x7260c081c88397 0xe5214cc1830531))))) (q (q (q (q (w 0xde41e0439586ee 0xf0e1bc83c28783 0x17ea0cbc17f032d 0xddc1c945fb8b9e) (w 0x17de2e785f68727 0x152a2fcc5cf0bf1 0x5fc0cc454b8ba2 0x66e0bf819a8333)) (q (w 0x2bda50ac06b1429 0x3d453b4af78b22 0x294e3238a5294ef 0x27ca4aec41312b9) (w 0x149409249f38702 0x5fe0bf8958824b 0x1a359c6b3000d 0x1ac400346ab8d56))) (q (q (w 0x1ac636780a6800f 0x29a367c6d1014d 0x1c3c10740a78da6 0x1b4e388820e8da3) (w 0x8ba107c715041d 0x1c7412a422f8e36 0x95638f82548e1f 0xa62388c7230531)) (q (w 0x1cf417842998e4a 0x1c563b5840685e3 0x101a38dc76d080d 0x1dcc203471d8ee2) (w 0x101e3ba84068e3f 0x152a27ac79109e9 0x1e9c2a547238f52 0x152e3d2854a8e4b)))) (q (q (q (w 0x189a39ec7d90c4d 0x1fcc33446278fb6 0x19a63f886688ed7 0x13d2374c7fd0dd1) (w 0x1fdc35844f58ffa 0xbc63fb82f08d63 0x8ba39ec7f70e79 0x1f54387422f8faa)) (q (w 0x1bb63d186ec8e1f 0x1b9a367c7a30d9d 0x1d3c36646e78e9e 0x29e3a780a68d9b) (w 0x1b4212ac74f04a9 0x1fb438a46d18fda 0x152e3f6854a8e2b 0x1e52379c7ef0de5))) (q (q (w 0x1fbc355474f8fde 0x1b4e3f786d28d57 0x1bd238dc7ef0e35 0x1f7437e46f58fba) (w 0x1d4e3ee87528dfb 0x1d523aec7dd0eb9 0x1f3c00347558f9e 0x83e3e7820e800f)) (q (w 0x1d5a38ec7cf0e39 0x1e843af47578f42 0x1db63d087988ebf 0x1c7a359c7a10d65) (w 0x1d0c365471f8f42 0x1be63a186f88d97 0x1d02381c7430e05 0x103c00a47418e86)))))) (q (q (q (q (q (w 0xe0e1c18014881f 0x521bfc37f0029 0xe1400a43818702 0x102e2058014870b) (w 0x52209c4130029 0x239c00a47439102 0x1dce47080148ee3 0x523bac8c90029)) (q (w 0x23d400a479191e2 0x1e6647280148f2b 0x523d0c8b10029 0x209400a47a391d6) (w 0x4e0098414802b 0x1052006c00d0829 0x61439140118022 0x1c8e0c28724882b))) (q (q (w 0xb5a2a5c1850a95 0x10344ae472594a6 0x1e9e2c88adc8f4b 0x1dd23d4c18f1529) (w 0xdb23e7c10501fa 0x1f561a08965135e 0xab23ecc18f0ab9 0x2be23edc18f13aa)) (q (w 0x167447d47dd80d2 0xa4439847ed8b42 0xad4157818d0526 0x16e41ce83f88fdf) (w 0x1eea3f9c46f0fe3 0x234c45688dd037e 0x6ba3ddc63f0c86 0x1fde15e83630056)))) (q (q (q (w 0x1f6e4ef89510fb5 0x34008801311dd 0xe841fc47fd927a 0x23ba412c5b908de) (w 0xb32440c10501fa 0x161a458c34101ea 0x23860ea88c98c8e 0xcda472c73b0599)) (q (w 0x1a2430d866d0502 0x239e2dd85e10d1e 0x193a475c35512c9 0x171c1fb48f19402) (w 0x10844df48f588de 0x15642ad85cd0446 0x14a4292871e92b3 0x24bc1c5890692bb))) (q (q (w 0xd241a088c493ab 0x294e0d182bc9403 0x166c4974a958536 0x1a7c4a44add920e) (w 0x1512588c6a115f3 0xc343ea4b1388ce 0xa3c54689648fab 0xe1c2524a8d8682)) (q (w 0x2c5e01a82b8962b 0xe4a109c213053a 0x11dc5194b198ea2 0x61c2ad4a3388f2) (w 0x123c05b86210582 0x2c6e4cc89510932 0x277c4cc8a13055d 0x1a3411a89d8963b))))) (q (q (q (q (w 0x132432a42358d1e 0x70439844c98c82 0x8ec0d749d98376 0x18d415c82bb006a) (w 0xaea58fc68f0d1a 0x12fa109c29d0426 0x6fc5774b218c66 0x2c9614b82cc9647)) (q (w 0x27f2593c0b70929 0xd744344b2989f2 0x19b43464b2b918a 0x2cbe2198084965b) (w 0x268a598c1bf0af5 0x4c3ba451b8a36 0xb3a599c00d0022 0x443ca4b35837a))) (q (q (w 0x128259bc943001a 0xddc2474b39816e 0x1f0c2ef4b3b86f6 0x7b259ec5cd0e2a) (w 0x1b443904b3f830e 0xd34165427584ea 0x19141e584b88e43 0x2d0e11185de9683)) (q (w 0xaea390c2950e41 0x17442ac4b458536 0x175c1308a36968f 0x2d2e311857a9693) (w 0x2d36123824505a1 0x176e2ed838f0d75 0x2bba5a7c0450af5 0xafa5a8c249048a)))) (q (q (q (w 0x1ec43f34b538656 0x1524327855916ab 0x12641c78a3296af 0x212a59dcb3b0926) (w 0x2d12194c32b0652 0x10c5a7484b8656 0x2d6631182cc969f 0x29aa5adc5490aad)) (q (w 0x10942ae4b5d8656 0x18d43464b5f883e 0x2d8e1958b61857e 0x155a5b2c6230aad) (w 0xf2c2c04b67884a 0x2dae2a48b4e96d3 0x1a225b6c3030281 0x17345a34b6f8bb2))) (q (q (w 0x2dc601c837e968f 0x6ba5b9c1d905c1 0xd43478b758bd2 0x2dde1958b5d1096) (w 0x1dc25bcc02103d9 0x1dc600680130022 0x2dee24084c7133d 0x5125bec27b0435)) (q (w 0x235c5994b7f80fe 0x2e060c3855c9667 0x1aee20c841d0d75 0x155a5c1c7e70c9d) (w 0xe025c2c5cd0ba2 0x9bc38b4b878026 0x7642c14b8984d6 0x443cc4b8b8bfe)))))))) (q (q (q (q (q (q (q (w 0x2e3648e8013001a 0x2725c7c35b06e9 0x44425f4097812e 0x13d25c8c649079a) (w 0x11dc2474b93826e 0x2b962c58ae4972b 0x7b22eec5dd03dd 0x15240df855b14e2)) (q (w 0x2e5e31a82b894e3 0x164c59184430af5 0x2d025ccc1bf0a92 0x86a5a0c4c70902) (w 0x19b42c3858104c2 0x1a3c34685e90c62 0x2e761e583f69737 0x2e7e232846b0ff9))) (q (q (w 0x1284251842f075d 0x2e8e00580cd1743 0x16225d2c66d0d15 0x17a43454ba78bfe) (w 0x2dc25d4c21b146e 0x341d74bab8022 0x2ebe39d87c0975b 0x266424a4bb18596)) (q (w 0x1abe35787049767 0x2cda384c70906d9 0x2e1259bc9430026 0x17742bd4bb592a2) (w 0x17762c98549037e 0xaf25bec28316f9 0x25442ab4bb78c6a 0xf141e68b869773)))) (q (q (q (w 0xfdc01683ee970f 0x2ef61d883ee9777 0xaea5dfc0cd0945 0x3a41684b17962e) (w 0xbfc5664bc18976 0x19042e18650959b 0x44425d44d389a6 0x12241c14bc3879a)) (q (w 0x2b561b08ad4978b 0xae2515c5c31455 0x18bc3458b1716ea 0x10c41d74b758c52) (w 0x1ecc3c0848e978f 0xcfc0e182ca9793 0x2f360e282ce9797 0x10fe21f843b0aed))) (q (q (w 0xb625e7c1870579 0x135c32a4bd1839a 0x137c4d844d78c82 0x2f5629d868c97a7) (w 0x129a5ebc4e9138d 0x17843444bd98a26 0x19525eec66b17b7 0x112c1eb4bdf89d2)) (q (w 0x2f8e1c583e297c3 0x268626881031341 0x1a3a5f2c1090979 0x16ac32b4be78bd2) (w 0x2fa603483828caf 0x25325f5c5b70cb1 0x16544454bed81ea 0x15840d74bef9106))))) (q (q (q (q (w 0x2b8c2b34bf18072 0x1a9c3a8839495c7 0x2fd61b181ae97e7 0x6a42b24bf7857a) (w 0x25544a64bf98bca 0x2ff62a6856497f7 0x12fa3c2c2630f09 0x281457b4bff8902)) (q (w 0x300e02781de9803 0x169631f85a50ca5 0x2a7a602c2291679 0x127a603c5e112e6) (w 0xd8c5f84c098902 0x30361c589f09817 0x127a607c5490b22 0x2a6a608c4d9073a))) (q (q (w 0x271a54dc955140a 0x144c3474c1389b6 0x305e237861a982b 0x125260cc13b02ad) (w 0xe2c24c4c1b9202 0x14cc2318544983b 0x13b42788492983f 0x308614782ae89e3)) (q (w 0x308e24f80370941 0x208a612c58d0ca5 0x27941574c2789d2 0x25f626e897c9853) (w 0x2554615c7df0c9d 0x11bc2668544985b 0x36c1cf84a6985f 0x231c34f88f29863)))) (q (q (q (w 0x20960378824918f 0x25a61bd837912d1 0xb02619c3c70b01 0x19145b44c35834a) (w 0x30de05f82ae96d3 0x2d563278b550ab5 0x12fa463c179118d 0x1f843274c398c8a)) (q (w 0x30f611d81ac9877 0x267a61fc32f0d1d 0xde4598499f8c8a 0xcbc3464c4186fa) (w 0x273e26589ce9887 0x2eea622c39d0945 0x2ef2623c3cb08de 0x231c4114bbd9776))) (q (q (w 0x2396472878e9893 0x4ca625ca8f0f69 0x1afc3da413382ca 0x313e31684a2989b) (w 0x314625e8451097d 0x314e3eb8727055d 0x128a62ac73d0e69 0x195262bc4a1085e)) (q (w 0x16646204c5989c6 0x316e147873c9883 0x12f262ec511094d 0x12ea62fc4b900a2) (w 0x19043294c6187a6 0x16c62d8865298c7 0x31962f085e7075d 0x215e411816b10ad)))))) (q (q (q (q (q (w 0x146a633c0670401 0x276a634c481098e 0x11941fc40d381a6 0x31b6319868c98d7) (w 0x1a32637c5a10c9d 0x317a638c12d05ee 0xfc2639c6290c66 0x26f263ac4690732)) (q (w 0xe742534c778656 0x122405a4c7981b2 0x31ee07f80c7053e 0x26a626089a90021) (w 0x193a42bc96910ad 0x121425049698b3a 0x2e962f08ba498fb 0x14cc63fc10718c1))) (q (q (w 0xf3463a89a89903 0x31124d4c069020e 0x14bc5074c75890a 0x27fe4ff864e941f) (w 0x125242bc85711c5 0x317c1c048e39852 0x127c31986889907 0x321e2e28658990b)) (q (w 0x215a644c3430599 0x31043df8a4f1382 0x2b042e288df10fe 0x22bc56188e90cb2) (w 0x23b46138c4911da 0x12244cf48579892 0x23a603a87f6915f 0x194a4cfc5c30ca5)))) (q (q (q (w 0xccc4de4c278b8a 0x186c22786129883 0x322e30086129893 0x31e2646c1e30b95) (w 0x3644e74c7989c2 0x30261ce8c08939f 0x158a647c4870979 0x30f631b8567187a)) (q (w 0x31d2648c1d503fd 0x190c54f4c758192 0x325627c8b6e9927 0xaa439e4c978aae) (w 0x326e5eb88569933 0x231e64d88c711d9 0xb7264dc513093d 0x36415e4c9d83aa))) (q (q (w 0xb401b811e993f 0x2a163248a849943 0x1942651c64318b1 0x9cc1b64ca58b6e) (w 0x69406382bc994f 0x23a6474811e9953 0xec2655c1a5147d 0x32b61f78bbb0862)) (q (w 0x4400680130ee5 0xf545e24773921e 0x243e32284bb097a 0xb3c19d80a10e61) (w 0xae25e2c2cb1796 0x9fa657c1a5053a 0x9e4309427f84ee 0x32c63478a470bfe))))) (q (q (q (q (w 0x32ce0e882790401 0xf6a65ac64705b1 0xfbc1fc84530096 0xdc24e83b0996f) (w 0x161432283d69973 0x79c1f14cbb8b06 0x32fe57b83b9197b 0x29325bdc64516f5)) (q (w 0xe40d64a4d8c8e 0x330e2b182371983 0xccc41f4cc58aca 0x15ec12781c6998f) (w 0x153447041c78aee 0x2ec06086b69993 0x4400980149997 0x283a666c833001a))) (q (q (w 0x42507c50b090e 0xb32667c46308d2 0xbcc10d4cd192be 0x334e3468689047a) (w 0x9e018802703f1 0x335608484d10975 0x268a664c5a91991 0x2cd40cc49a38a22)) (q (w 0x1c4c35986f501ee 0x11c2584b358e2e 0x1f7c39d8955059e 0xf0a66bc0f70fd6) (w 0x13a440c4cd98876 0x1ce4527894c99b7 0x25964b280f519bb 0x1e9a66fc71f0cd1)))) (q (q (q (w 0x263c25947a788ea 0x2baa259c3b915ee 0x8cc0fc4ce181aa 0x33963218c2699c7) (w 0x2062437c5c310dd 0xee42bd4ce797ae 0x294a0c2c1850302 0x4444e24a5381be)) (q (w 0x33a61c5855a938b 0x2e0a675c1791031 0x1a7c43b4b838d52 0x21b4673887519db) (w 0x35454a4ce799d6 0x68c01481fe952b 0x33b6676886c99df 0x1562563c1d9158d))) (q (q (w 0x27fc2494cf18bb2 0x273e28989ce99e7 0x60c0c08a2710ed 0x60e4ab8c2a8303) (w 0x6162c6818510dd 0x12ba437ccdb0cb1 0x6a453a487794c2 0x12042638c4494c3)) (q (w 0x33d621883ac99b7 0x21b4673818110d5 0x614439418199d6 0x1cdc3de886f0b56) (w 0x6064e088710302 0x61653f862f193d 0x32ea435c1d1174d 0x1962436c5850896))))))) (q (q (q (q (q (q (w 0xecc543486f89b6 0x21ce271865890e3 0x27f25d3c4e50cb1 0x14643464cbb85fe) (w 0x313e6278c5899cf 0x2bfa675c9df1875 0x31b626e851318da 0x1cf2676c17919d9)) (q (w 0x191c5634cf78cc6 0x33e64f28492958f 0x1812457c0ff115d 0x113e309861b089e) (w 0xeb267dc05503d9 0x11b430d4cfd8072 0x131457f4cff8bce 0xcbc4f14d018902))) (q (q (w 0x21d4676881893c7 0x231c41141818302 0x1c8e1be87229033 0x152a20ac37d0829) (w 0x10bc65c437d86fa 0x208e2638c088a97 0x22ba43ac4e118e9 0x13643f948af89aa)) (q (w 0x1f7627387dc8fe7 0x2bba463c58f15e9 0x163c5b54af58b1e 0x2b563238ad496d7) (w 0x2712412c4e71049 0x16bc65949c58c92 0x21ae2d7886a9813 0x2d5a3d2c50d0f49)))) (q (q (q (w 0x13544d44b578b1e 0x31d62668c1e9353 0x32c2538c59314e1 0x2c0734cb18b5e) (w 0x18ac2c440e581ca 0xa7c65440e78b0a 0x16262c98b228b0b 0x176a591c4851745)) (q (w 0x106c35d45db8a02 0x165c2ce89248d77 0x223c03588ee9747 0x32ce0ce8b5c9953) (w 0x3102524c5491491 0x4c5d54c418a32 0xccc56589d69757 0x2fba06ec51d01ba))) (q (q (w 0x28c4413451d95b2 0x2b6664c84949463 0x2fbe3278b1d0fc1 0xb8c0508b4f0e61) (w 0x7ac15882ad048e 0x1c3435f8a45059e 0x6040df828f0e76 0x7ac11082ac85c7)) (q (w 0xa3c38686bf05c6 0x1abc0f542e3837e 0x6fc2c98b5104a6 0x28435946af8b12) (w 0x156c1678023169e 0x277c4a889570562 0x215c14787070e0a 0x164c0c785490586))))) (q (q (q (q (w 0xac2398c181037e 0xa3c35f82e30032 0x189a171c2c310ae 0x1acc1c9865f08f2) (w 0x741ef84211686 0x1ed42ad855912b2 0x7b40f5804105c6 0x1b443ab87c30e62)) (q (w 0x2e6416188570e2e 0x15240df85930af6 0x173c0c7828f0d5e 0x189a357c1810b12) (w 0x189a23fc66708fe 0x1d4c33083931466 0x604210876f167a 0x1a9c23b8b188727))) (q (q (w 0xe4c333847f0c4e 0xf7c21082230d5e 0xb8c3da855b0ab2 0x173c5cc82c310ae) (w 0x7b402081eb0b12 0x15240df85930af6 0x10543eb42e38302 0x11fe0ca82b08727)) (q (w 0xad2313c18117e5 0x13e417f849313ca 0x4ca398c6890d16 0x2c340d7814d0016) (w 0x21f43dd898a8267 0x196432a88cf0b8a 0x20fa0a6c4e909ae 0x53441047538a32)))) (q (q (q (w 0x19ac28789d6829b 0x25663bd8af68f77 0x1d9c3d88cbf0ab5 0x29943bc877f140a) (w 0x1a3a4ebc54908ea 0x302c64f49e58862 0x1954316862f15be 0x33f2586c4e301b2)) (q (w 0x158c2b28b19885e 0x156a5f9c5e1180e 0x15e2605c2b1189a 0x9241238a35946a) (w 0xe42b083ae848f 0x32661dc85768ac3 0x24a43b84cb98a92 0x17a4198868e8ee3))) (q (q (w 0x11bc26c8544997f 0x19c0e981fe99db 0x34162d683f49a07 0x341e08380ff0f29) (w 0x14b2684c59d1125 0x2504685c71b0f3a 0xee42584d0d91e6 0x101c27d848e9a1f)) (q (w 0x3bc14b82ce9a23 0x1a9c36a80c29a27 0x87c0cd40c38302 0x345e616894c9a2b) (w 0x2fd606c8bf5193d 0x2cda259c0e90965 0xa1c0fc4d198d36 0x34762ff80e69a37)))))) (q (q (q (q (q (w 0x30a68fc2290bbd 0x326a690c0ef01ee 0x25443d44d23898a 0x12402584ba9a4b) (w 0x19141e58aac9a4f 0xd5407a82d09a53 0x34b63b083c29a57 0x50a551c1811545)) (q (w 0x6043f741438302 0x27660c089d88fdf 0x1a353c1810d4d 0x60435540078302) (w 0x28ce0c08a328d57 0x1ab235bc1810d6d 0x60435946ad8302 0x1c5e0c087168d67))) (q (q (w 0x1c4a38cc1810e31 0x60436847138302 0x1b4e0c086d28da3 0x2cea107c181041d) (w 0x6044df4b3b8302 0x2e260c08b88937f 0x2f1213ac18104e9 0x6046654bc58302)) (q (w 0x6060c08b349997 0x72259acce5103d 0x1c5a0e4c6b30e02 0x2c3c40f4d2f8d66) (w 0x34ce07984ae9a63 0x15340ea85a90b05 0x245c0c788869a6b 0x156421085de9a6f)))) (q (q (q (w 0x34e60c785491492 0x19b416e81cd0435 0x185269dc6290c6a 0x1b0a69ec23b0462) (w 0x1acc37b4d3f8d4e 0x2cec2778cde9a83 0x303259dc9990e7a 0x18fc49c4c0d8a92)) (q (w 0x179c235861099bf 0x351635b84069a87 0x281416786230af1 0x351e3f587df0e76) (w 0x1224324810d0979 0x352e2f0861a9a93 0x353634d883708de 0xac24f2c42f13c9))) (q (q (w 0xac0fd4d4f831e 0x18d43444d518402 0x355653680e69aa7 0x12ea542c1091509) (w 0x12b2487c90f07b2 0x10526abc527076a 0x35661dc83bb1996 0xcda4d6c6ab1359)) (q (w 0x161a6adc211042e 0x357632281d707aa 0x20a6afc0a10185 0xc3461b4083847e) (w 0x30de1c48d44847f 0x2a7424780bd0172 0x2a761dd83b508ea 0x129a64ec6471939))))) (q (q (q (q (w 0x35861cf80d709c2 0x1f8435f89990e65 0x191c69a47338fd6 0x358e02583d69a6b) (w 0xf0a6b2c18f03e1 0x1faa6b3c76f0eba 0xb72547c969151e 0x3d43c64d698212)) (q (w 0x35b60df8a449ad7 0x7ba5d3c5bd174d 0x5e44194d6f837e 0xd3411686ae9ae3) (w 0x277c1478d6d055a 0x15643828a0512ae 0x15240c7870712a2 0x300c16d46af8b26))) (q (q (w 0x312c2ac4c0385b2 0x35ce1c589d69897 0x7aa6bac4e91065 0x1adc6964d778d5e) (w 0x35e601b83ac9a5b 0x35ee2b28cc10ac5 0x2ae01b80ab0701 0x35c446b869f1285)) (q (w 0x2fd614d8bf49afb 0x30c27e85030edd 0x12046914d7f8d5a 0x144c2408c229a47) (w 0x282e50584bc9b03 0xb5a6c1c69f1279 0x3b435b4d858202 0x35f46ba893c9b0f)))) (q (q (q (w 0x35f449e86591aeb 0x6fc0c78d769afb 0xa4c4ec4d778b26 0x1adc3b04d898522) (w 0xe2c52443c18782 0x34fe69f80629b17 0x2af61df80f71579 0x28145a5cb4b0595)) (q (w 0x5dc4194d8d8e76 0x8646b882150516 0xae210acd7d0b8a 0x8546c142198c5e) (w 0x8564a18d7111ae 0x235a419c05307b1 0x16644eb48d78d3e 0x15640c381fa9b07))) (q (q (w 0x36460c382b49b1f 0x19526c9c5410ca9 0x1da43df4d759aea 0x6fc407857b00be) (w 0xee4446845b08e2 0x175c3d785c50c2e 0x35f42c682150baa 0x24cc45f891d0a92)) (q (w 0x35d431f86430c82 0x8542db8928842b 0x63c15642159afa 0x175e1c584948bab) (w 0x15ea3b4c0350359 0xe442ad47af93b2 0xefc463480f8322 0x6f4356488d8382))))))))) (q (q (q (q (q (q (q (q (w 0x1441eb48bf8e26 0x24a602386b6923b 0x85610a88d71279 0x29ea46bc519187d) (w 0x35c410a40db81b6 0x24ce03a88f4842b 0x15e210ac2151285 0x3dc356493d8c3a)) (q (w 0x92c12985789287 0x6d40c381f88497 0x1ab43e285de94f7 0x16ec0d947c58aae) (w 0x265e1c58996987f 0x7ba6b8c18b0e2d 0x35d61e18041008e 0x345c25680451abd))) (q (q (w 0x193c3ef895508ea 0x189c2474d7d9032 0xe3c5b3848e9b2b 0x83438887d696cf) (w 0x110c2fd420d8ba6 0x2d5c0f28aef118e 0x2d443e487d31686 0x1d641ca8d108e23)) (q (w 0x365e27787d69a23 0x141a6ccc69f1125 0xfca6cdc71d0f2e 0x100428343f388de) (w 0x367e2e8820c9b3b 0x35126d0c38f091d 0x6fc2c48d130b9e 0x331e1958cc69b47)))) (q (q (q (w 0x2cac49c8af11189 0xba414c4b2b91ba 0x16045a48b9a85d3 0xa6c32385ad05c2) (w 0x85452b88ad11a6 0x369e1958b1e9b4b 0xba43eb85471b4a 0x1fec15386990672)) (q (w 0x255423a84ad0766 0x16b40ec8d1c85d3 0x347610a868d146e 0x72a6d2c69b11b9) (w 0x36a60f681f1048a 0x212c5ae803501c5 0x36b629388dc9b57 0x14a425880e91655))) (q (q (w 0x7b2595c4410a4e 0x81c14c4daf808e 0x16e46a54db18336 0x36ce34d88da9a97) (w 0x72a6dacc41125d 0x34540cd81ef040a 0x36d44264db79b52 0x36e635089489b6b)) (q (w 0x23726ddc7031b51 0x5d44264dbd8d42 0x1bec37b8db69b7f 0x7b26e0c6ab0d66) (w 0x1bdc0df8d6f1a2a 0x25226e1c6b31a5a 0x34540f74db59b6a 0xf7c3134dc583da))))) (q (q (q (q (w 0x17845844dc7803a 0x63c18682b49b93 0x20fc34f884c9b97 0x373e34f88aa9b9b) (w 0x5bc4284dd1912e 0xad411685de9ba7 0xfce2d683f2845b 0x20fa6eac69f1041)) (q (w 0x375434f8dd782e6 0x3b44c54dd989fa 0xba432d8d1c9bb7 0x232c2a783b3115a) (w 0xef446984430716 0xba623a8955095a 0xba4221cbed1315 0x376c35986b7080e))) (q (q (w 0x114074881911b6 0xe4423a8955095a 0x1f7c20f84f90d3e 0x225a174cd170c9e) (w 0x1a6c1748d1d8d3e 0x12542498dd91baa 0x11d432787e11332 0x20e40b98dcc85d3)) (q (w 0xba441c4dcd89fa 0x2d5c0f2836c9bb3 0xbac2fd85df15de 0x2cec103820b0606) (w 0x141c2a488dd0fae 0x1f0c3e580a50786 0x1c6c35b875d0f26 0x2064203876f0e2a)))) (q (q (q (w 0x1f7c50287eb0e9a 0xe440228493083e 0x1f844cc84950716 0x2c7a3aec4750c9e) (w 0x24e43238789146e 0xfba3e5c215118a 0x2cee2d68aef88de 0x3b45abc16b10d1)) (q (w 0x3a43e589489bbb 0x377e2a78d1709f2 0xef46ef8bed16ad 0x124c6e68dd90eba) (w 0x345c17487e11332 0x193c3ef8955095a 0x1d7617488ab08ea 0x1adc05286730fad))) (q (q (w 0x1142a483bd080e 0x275459d89389bbf 0xe2c2a78387134e 0x206423a8ddf1bc3) (w 0xecc20f864f0fbe 0x1f7c4aa84ad0722 0x373468b84750c9e 0x124c1748dd90eba)) (q (w 0x193c3f08999092a 0x369c41b42e988ea 0x1d760bc854f103a 0x1a6c6e6c1791071) (w 0x124c27c82e90eba 0x11d432787e11332 0x8346d18d2c85d3 0x17443eb80a5000e)))))) (q (q (q (q (q (w 0xba42e98403080a 0x1cec40c83910716 0x125420f8a050fd6 0x1143f089990926) (w 0x193c3ef8955095a 0x36da106cd1708ea 0x1c543b786f10dfa 0x1adc0778db685d3)) (q (w 0x101620386f90e06 0x20da37cc69f1071 0x13e463b875d8d36 0x208441c882d103a) (w 0x1f844cc84930df2 0x189a6ecc4750c9e 0x3444fa4ddb9bb6 0x1f5c1638dc481a3))) (q (q (w 0x1acc20a86f713eb 0x34445680ef0d6e 0x11d427784fd107e 0xf7c1dc8405112e) (w 0x107c46d8ddb076a 0x1c0c6db4405808a 0xdf61be84150de2 0x345c40c869f0809)) (q (w 0x255425687eb0e1a 0x101623a864f0fbe 0xa6c16e862917b5 0x110c4564703836a) (w 0x225c46888db0e06 0x940f6869f01d2 0x1fac3868405003a 0x193c3ef895509f2)))) (q (q (q (w 0x189a202c69b1a2e 0x107c40c80451bba 0x1f5c27782e89bb7 0xba66e080a506fa) (w 0x105437b84ef13e9 0x3bc35b86b3080e 0xed41ef83b905d2 0x107c40c84751bb6)) (q (w 0x13f46da42e9808a 0x2a8c19e815886fb 0x1b2c28380f9011e 0x101c4df87930db2) (w 0x23e40c87150ede 0x7b42b98dbb0829 0xcf409181588ae7 0x1b4c35a850701f2))) (q (q (w 0x36a437d87010e9e 0xdf40478445077a 0x9cc0f68245008a 0x2cea047c1f104de) (w 0x6fc49c8907134e 0x7b446e88ab011e 0xc1c6801d004a 0x1bbc3868d1705d2)) (q (w 0xecc20f83870fd6 0x193c3ef8955095a 0x189a047c40508ea 0x371c1dc81bf1472) (w 0xe341da8d4485d3 0x10146de808e86fb 0x1f844cc8493092a 0x8346ec84750c9e))))) (q (q (q (q (w 0x252431489cc811f 0x22ac462829b05ba 0x1ad60b9884c880b 0x8346ec8179011d) (w 0x83634f8940811f 0x834365c17911a9 0x22b2047c08f1062 0x83646d883f01a2)) (q (w 0x1b4e1de81bb137d 0x1b6642680d11189 0x20823a7c2e70fad 0x8543f2420d841a) (w 0x27d60ed85868fcb 0xb6c1ac835b0435 0x17645c04a39842a 0x35125c0c68f16c2))) (q (q (w 0x36ee05e84fd0a06 0x234a5bcc01916f1 0xb7c6dd8647077a 0x2dc40c88ad041a) (w 0x110c10a867111aa 0x11404780a101d2 0x193c3ef8955095a 0x36cc4108d1708ea)) (q (w 0x1b6441c420d8d3e 0x18a6e3cb111b83 0x72c5c481ef0132 0xef40ac8345067a) (w 0x36ec21d8445076a 0x1c36286fb1b3e 0x4e44d686ab0d66 0x20646e380bd027a)))) (q (q (q (w 0x1b34377870d0142 0x255425680450fd6 0x345c23a864f0fbe 0x174c2e887d680c7) (w 0x62c1de84148273 0x7ac3eb8dbb0e26 0xb1416486690272 0x11d41b6833b067e)) (q (w 0x1adc28284fd027e 0x28405e86b30d5a 0x2d5c41c413d808a 0x1f7c4aa8bed027f) (w 0x237403181cb8c9e 0x2b3a031c08f041a 0x10ee23a820d8656 0x1a6c1948b451185))) (q (q (w 0xca6153808f016e 0xca45f6869b12e9 0xd94047848d0876 0x1f844cc82a700c6) (w 0xca632787df12aa 0x83623a848d0419 0x14141068179106d 0x18c3f089990652)) (q (w 0x836153808f0c9e 0x23a408f870319f5 0x234c1dc88cb134a 0xb7c15e8647030e) (w 0xca610a88ad0536 0x47c67080690ee9 0x1ae446589a511d2 0xc8c46981310772))))))) (q (q (q (q (q (q (w 0x142c15d862d0c8e 0x22b4194829b05be 0x3a44d6814f0d3e 0x20644aa84ad008a) (w 0x1a62194c215026a 0x10ee20086630bf2 0x357c6ea84430651 0x8c40c84ad008a)) (q (w 0x8343f08999091e 0x345c05087eb0e1a 0x11d4153808f016e 0x1a7c32787df12aa) (w 0xca634f8db2841b 0x5e440f420d841a 0x1c4a2e9c84b0887 0x5bc40b426d84da))) (q (q (w 0x8342e98bed0bf3 0x2554153808f016e 0x8340bc864f0fbe 0x1ae60bc875c8cd3) (w 0xad2106c20d0cd2 0x20b2334c1890616 0x3472362c2ff137a 0x88415a4703841a)) (q (w 0x61c5844cfb8312 0xf7c1dc85e11b52 0xe1c23a88cb156e 0x15411181f09a3b) (w 0x234c0c787a91a72 0x11bc59d839507e2 0x1a7c68e83dd09ce 0x25443f586bf0e1a)))) (q (q (q (w 0xe1c27c86710766 0x26642498495083e 0x1adc3e487590fc2 0x12b402286ab0df6) (w 0x11d432787df12aa 0x1a7c46a4d1d9a2e 0x347640c8d1c9a73 0xbfc34f89bd11a1)) (q (w 0xa4c15882af031e 0x13e43f586bf1a3a 0x1f844cc84750926 0xd3421d4d1d8c9e) (w 0xba40bf837d0416 0x63c0c487d30c4e 0xa3c07789b70d6e 0x1fac35f870d0e76))) (q (q (w 0x255425680450ff6 0x125420f8d170fbe 0x1f844cc84750926 0x34e440c8d1d0c9e) (w 0x234417f89bc8417 0x6341c8869f056a 0x124c24a84f90416 0x1f844cc87eb0d7e)) (q (w 0x375a105c64f08ea 0x82c34f843b817e 0xfba105cdd50e06 0x1c0e273846f0b72) (w 0x8343fdc9f91039 0x1ea2106c20b06ca 0x2052116c18f045a 0x26f41be832f09fa))))) (q (q (q (q (w 0x1f24116882d072a 0x1afc40c86b70eb2 0x12b402289510fd6 0x19c468b87df12aa) (w 0x125420f84f91062 0x1f844cc84750926 0x3b42fc47598c9e 0xe4436282b49a3b)) (q (w 0x1afc68e8759031a 0x13e424a8d170fd6 0x1f844cc84750926 0x5d440a46c58c9e) (w 0x1b1468ec0bf0eb3 0xf7c1dc8da88d8b 0x7c404c8d3e9a73 0x2064110822b1b67))) (q (q (w 0xa3c0c4817e8457 0x82c0bc86c49b8f 0x63c6e3420b841a 0xc7627e831c841b) (w 0x82e10586b90651 0x1ae640e884b103d 0x1c4c36986fd1b51 0x372449746c583da)) (q (w 0xdf427d8949070e 0x13e40c3818f0c4e 0x8b431346d3883e 0x1b4c15a8d390cfa) (w 0x1adc35587c90df6 0x1fac35f870d1032 0x124c24a841f12a2 0x12b402287e11332)))) (q (q (q (w 0x11d432787df12aa 0x26f449746d39a2e 0x63c17f867d1292 0x13e414982b1055e) (w 0x1b1439f831c9097 0x33ec122836b0da2 0x7b40f882910cfa 0x63400e82b1056a)) (q (w 0x11420f88190da6 0x1f7c4aa84ad1096 0x1f844cc8493092a 0x1fac38686bf08ea) (w 0xc764a08d170c9e 0x1c543aa83b50729 0x107c28387930f2e 0x82c18e808e8cfb))) (q (q (w 0x25245ed892e863b 0x20b40b988448d8b 0x1cfe35a88388da7 0xef43914755817e) (w 0x14043398d110fae 0xcbc456467388ea 0x5e446e484b907a 0x1a92688c83919f7)) (q (w 0x13ec3b746738ce6 0x371e35284fb8a02 0x2112136c27104d9 0x16e42b542718a32) (w 0x197c3524dc98bc2 0x35641c4876f0fae 0x37561548475076a 0x376610587550639)))))) (q (q (q (q (q (w 0x9b41228d3f03d9 0x91640c86ad0e26 0x22aa6edcd3f1b51 0x512031c20b00c6) (w 0x89c0a8c36d02a2 0x37760cd8d150622 0xdb4188830313b1 0x7ac69f809902a6)) (q (w 0x51204cc81903e2 0x2641b58b890246 0xfec20c84231a5a 0x367c6ee8d390c4e) (w 0x1acc00386fb0dee 0x8c6af89ad0d56 0x376440c8063091e 0x1d3418e80a106ca))) (q (q (w 0x1fac36686e70e1a 0x12b402287e11332 0x11d432787df12aa 0xd1438940999a2e) (w 0x34fc0f74153867a 0x1c4c0ac808b049a 0x54c1b68303026e 0x2dfa045c8190d5a)) (q (w 0xdac5c482730246 0x123c532838f0116 0x1c3638d9f00c6 0x357c4d686ad0d66) (w 0x376440c80210316 0x1d3418e80a106ca 0x1fac37386ef0e1a 0x12b402287e11332)))) (q (q (q (w 0x11d432787df12aa 0x18a010c0991a2e 0x5420a9c3651bb2 0x22c69f831100f6) (w 0x1ee050881903e2 0x1ec13987111bb5 0x26b435b86ab0df6 0x2994011838f1abe)) (q (w 0x845a38153091e 0x281425680450132 0x1b9c4cc895112aa 0x2843a6870d0dde) (w 0x345c3f587e10fbe 0x206423a86a10c9e 0x866ec831d0416 0x208446887031195))) (q (q (w 0x1adc40186a480f7 0x1984184867e8117 0x234c4d28b3a8133 0x34420a8c8211196) (w 0x3672010c0210416 0x9140f5415387f6 0x365a0acc81913b2 0x63c20f837d0e46)) (q (w 0x4e44db8493092a 0x9361dc8475051e 0x106c52281e707cd 0x13bc3b585070676) (w 0x11d40c78d590fae 0xc0e246879b051e 0xc260f581b70e25 0xab41b5830b0602))))) (q (q (q (q (w 0x94412a431d851e 0x6045c4833f036e 0x1f5c1c4837d0cce 0x9341818d59091e) (w 0x1cec1da83b90bee 0x1fa453187e11332 0x1acc23a87df0272 0x1afc11f86b70fa6)) (q (w 0x63c147864f0fd6 0x107c31342558312 0x2f12181c493092a 0x54c6ca433d837e) (w 0xc0c19e8d2d07f6 0xc740c7818904aa 0x1c3439d86a1047e 0x1f844cc87eb0d7e))) (q (q (w 0x193c3ef828f0272 0x1adc3cd86ad08ea 0x4e440c8dc684ab 0x11d432787df051e) (w 0x1c4a18ec3b51006 0x1f5c0db822105ce 0x1c8c0f681f1055a 0x123c53283df1baa)) (q (w 0x1c341dc824d063a 0x1f844cc87eb0d7e 0x193c3ef828f0272 0x200c35986ad08ea) (w 0x93640c82550d6e 0xb9e4db818f0605 0x1f7c14781390ce5 0x95435b88030d66)))) (q (q (q (w 0x193c3f08999049a 0xc760c784751032 0x22a1a2c6870ad1 0x94c0c044ef9032) (w 0x19fc30e86610af2 0x34b40df8d6d09de 0x123c31383fb0842 0x63c0c482ab063a)) (q (w 0x4e450287f50e76 0xb9c12a87df051e 0x1afc3f08999049a 0x3bc07b864f0fd6) (w 0x1c8a0c0c4751032 0xc1c18a87d702b2 0xa3c09c808b0cea 0xc22045c8190d66))) (q (q (w 0x8ac3528307048a 0xb8c6968cd9088a 0x9340c082ad0116 0x1ab43b0880304aa) (w 0x3dc07788190d6e 0x1fac36686bf0e1a 0x1f7c1478139140a 0x26da045c4750c9e)) (q (w 0x36ca0acc0c1031a 0x56404541819032 0x22e32787eb0d7e 0x24e456d854d0689) (w 0x196c362892f1292 0xf7c0f782c70fae 0x8246dd848f070e 0x11d40c3819b1a2a)))))))) (q (q (q (q (q (q (q (w 0x26643f5870d0fbe 0xed437b864f0fc2 0x3dc07786b30e46 0x4e46dd41598772) (w 0x7ac1ef82c7091e 0xbbc3eb420983e2 0x7b403f82c7028a 0x18c24783df0712)) (q (w 0x3d41b2836b04e6 0x1ab436f86c70dce 0x8241dc86b30e46 0x23c6be83b502b2) (w 0x2554256820b0116 0x1fac38687e11332 0x193c3ef80ef01ee 0x11d440c80211a2e))) (q (q (w 0x82c35b88030d4a 0x8468b80ef01ee 0x9bc352407f9032 0x1c340ac820900fe) (w 0x35f43f089990fd6 0x200c105808b011e 0x3bc40c80f70d6e 0x255425683b51a2e)) (q (w 0x11d4010864f0fbe 0x1f5c32f8a9c80ff 0xf7c6e282c70272 0x1c8c03f8505091e) (w 0x1f844cc87eb0e1a 0x82c045808f1afa 0x206407786b30dee 0x12b41dc8d1701ee)))) (q (q (q (w 0x8432787df12aa 0x2e146dd407f88ea 0xed403f838b14ca 0x266407b80ef1032) (w 0x23c6be87e112a2 0x1f7c4aa84ad0116 0x82c68b84750c9e 0x4f4352407f8042)) (q (w 0x34b41fd8627091e 0x11d40cd81eb037e 0x1acc37b86b71006 0x5120acc0f701de) (w 0x123c31383fd024e 0x3d43ef8475027a 0x1fac373870d0e9a 0x1b7c32787e11332))) (q (q (w 0x206407b80ef0d5a 0x200c11282270d4a 0x81c07780f70d6e 0x25542568d7d02b2) (w 0x1c343f0899908ea 0x193c3ef87eb0e9a 0x1f5a093c8191a2e 0x34b439184010ed6)) (q (w 0x49c0f581bf058e 0x1c343a68159040e 0x12b43f089990fd6 0x11d432787df12aa) (w 0x3bc35986b71afa 0x49e68b80f71032 0x18a0acc2730d49 0x12b4045806386ca))))) (q (q (q (q (w 0x11d432787df12aa 0x344410580211a2e 0x370c1fd8627091e 0x1c3409381591a7e) (w 0x23c3f089990fd6 0x1f7c4aa84ad0116 0x200c10584750c9e 0x3dc40c80ef0d6e)) (q (w 0x49e03f80211a2e 0x81433f85fb1279 0x9b40f5819b044a 0x370c04c81bf1a7e) (w 0xfec1ff84211a5a 0x49c282848f0c4e 0x1fd44cc87eb0e1a 0x23c6be8a050fc2))) (q (q (w 0x1f7c4aa84ad0116 0x1ab410584750c9e 0x1acc37b86b70fa6 0x345c07b881901de) (w 0xdb2093c07f0042 0xb1427a8137826e 0x101c352833d0c3e 0x173c5b3818b1b76)) (q (w 0x6fc2c48549151e 0x1adc4018a051a5a 0x378441c41599032 0x11d425683bd0766) (w 0x1fc09381590337 0x3bc07b873b12a2 0x1d34386813d091e 0x22c0478d7d0fd6)))) (q (q (q (w 0x345c3ef8955095a 0x1f844cc88190416 0x1a9423a80210c9e 0x3dc35b88030416) (w 0x8468b80ef1032 0x34b42fd8588827b 0x15720acc6b70fa6 0xa5416581e50336)) (q (w 0xfec2018b431712 0x1cec1b4826b02b2 0x28143f089510fd6 0x193c3ef8955095a) (w 0x1fc3e486b308ea 0x3dc35b813d024e 0x8468b80ef1032 0xbac3eb413d8416))) (q (q (w 0x4f4352419b8596 0x3dc35b88030416 0x8468b80ef1032 0x15545c9867e827b) (w 0x6fc6d18a8f0cbe 0x25542568a051a5a 0x6dc04c871283cb 0x7c40f7818b0aaa)) (q (w 0x209c1f9882e8133 0x54404c805502f2 0x1cec0f28403077a 0xecc3fa87eb0e1a) (w 0x1ab43ef8955095a 0x206468b80f701de 0x141424783870bb6 0x193c3f089991afa)))))) (q (q (q (q (q (w 0x2d440ac409988ea 0x37340a841599a5a 0xe1c04c8159077a 0x4f43508505091e) (w 0x1f844cc807f024e 0x23c6be83b3140a 0x1f7c4aa84ad0116 0x3bc10584750c9e)) (q (w 0x20640108d1701ee 0x8c031848e80ff 0x12b4045808f00fe 0x82c68b87df12aa) (w 0x8432787e11332 0x82c41c8cfb08ea 0x18e6e488ca8043 0xa4c35b87c90459))) (q (q (w 0x5c4426407f8722 0x23e6df88dc8117 0x26f417f8d911611 0x252449780998bc2) (w 0x124c24a84f9070e 0x1fac35f812788ea 0x4f632787e11332 0x5661c483bb06f9)) (q (w 0x54a09ec7550279 0x2cf418687c70eda 0x19a415a8b5f0bbe 0x11d424987a909e2) (w 0x5ac41d4171831e 0x8160208dae83cb 0x12c4021803f03d9 0x1d540b84205840a)))) (q (q (q (w 0x1afc0108819027a 0x1f844a889990fd6 0x5cc0f2413d8c9e 0x7960b2881682e3) (w 0x4f2103c171102a 0x2d7c6d0413d8d3e 0x5e44684209880e 0x89e04c820b905a)) (q (w 0x49c115c0bf011d 0xe1c1138974824f 0x89e249849509f2 0x89c103c0bf040d) (w 0x49e23a81270a56 0x12541588b5f00fd 0x8ac03fc18f0926 0x49c4aa818f040a))) (q (q (w 0x843ef870d027a 0x1afc3f0899912a2 0x11d440c864f0fd6 0x148c2938208844f) (w 0x81403f8ccb044e 0x4f4093818f168e 0x1c34010881908ea 0x25444cc87eb0d7e)) (q (w 0x193c3ef89550fc2 0x49e02c83e480ff 0x4f60c483130569 0x1a9a104c2930d6d) (w 0x19f43c984b101de 0x1b3a113c41f0a0e 0x6fc696422b81de 0x1a541c9422d859e))))) (q (q (q (q (w 0x93616782cd037e 0x2342116c4ab0459 0x1464423406380c6 0x1a8404742538d1a) (w 0x1f844cc8aa10d36 0x1fe03f84750c9e 0x110429480f90961 0x332c00384070db6)) (q (w 0x2ec060881908ea 0xeec02c83e2811f 0x9ae0df857c84ab 0x12c468783df1b6d) (w 0xe5435b80a50557 0x20e45108404858b 0x50428342e791ba 0xb9440c871d0f2e))) (q (q (w 0xc00f829905da 0x1bdc3808751058a 0x206438f8715080e 0x1fac373870d12aa) (w 0x124c24a841f09e2 0x11d432787e11332 0x7437f8da88283 0x3e44d686db004a)) (q (w 0x14a42588577014a 0x20640a08441088e 0x1c3450289550c46 0x1f844cc84950fd6) (w 0x36c20a0c4750c9e 0x10f409342998dee 0x1d5c38f83950882 0x1400082050532)))) (q (q (q (w 0x1254278841f0282 0x1c344cc8a630926 0x193c3f587e10fd2 0x844aa881908ea) (w 0x404431412780fe 0xcc4344852b0fca 0x5064de85e11282 0x1f844cc849309f2)) (q (w 0x20c449f88bd08ea 0x8445289270c9e 0x49c615429980fe 0x3b436741278532) (w 0x2a8c5b642998242 0x7c40dd826f1712 0x7400f8da903da 0x14b414c86b7004a))) (q (q (w 0x101c6cd87010f3a 0x7e20f871f0e36 0x32fc5ed87e51189 0x2524074892f0377) (w 0x7c22084b11156 0x2a1a00fc4f91032 0x2c240c387e51a72 0xe1c2f08cbf17b6)) (q (w 0x1fc34f801e858b 0x1fac373870d0fd2 0x49c3ef813912aa 0x124c24a802109e2) (w 0x11d432787e11332 0xe543ab86f6803f 0xfc02183e51b8a 0x4220843d0962))))))) (q (q (q (q (q (q (w 0x371402184b0807f 0x28f437b83bb00b2 0xfe000803f0e3e 0x740f681b505cd) (w 0xa6435b8017004a 0xb6a021c8190a5a 0xd740808d530c52 0x25c442888970d12)) (q (w 0x2342172c81d112a 0x5e46d542c5858a 0x31dc45642c5858a 0x27c17282c51172) (w 0x1c0424586b7147a 0x10c29581350e3e 0x101c6cd871b0f3a 0x4e4531841f007e))) (q (q (w 0x13e440c87df12aa 0x266424a84f10926 0x1fa43f5870d0fc2 0x273204fc4750c9e) (w 0x1ec17287d70cb6 0x3e425883b30ae6 0xc012838d003a 0x14ac36b8387013e)) (q (w 0x366c38d879d0086 0x298c20f803f080e 0x20643ef89550272 0x1254278849309f2) (w 0x1fac38687e11332 0x25d423a864f0fd2 0x366c3ce80430a56 0x7c27c871b080e)))) (q (q (q (w 0x13c4249841f007e 0x298c3f08999092a 0x255409381390fd2 0x193c3f5870d0fbe) (w 0x11d440c802100fe 0x15f40da84048087 0x22ac0748b2b1b5a 0x110422385270962)) (q (w 0x107c01f801f0086 0x124c24a84f109f2 0x2554502813914c6 0x1f7c3f4870d1332) (w 0x11d432787eb0fc2 0x49c03f80211032 0x12c41df8d74803f 0x81412a80f31a2a))) (q (q (w 0x1d6c05c80bd1b76 0x1c7c38d8d9b0dee 0x22f2021c48d08ea 0x10c41889270282) (w 0x13e440c8db50a06 0x2554386852909da 0x22ac3f48a630fbe 0x6ea021c64f0fd6)) (q (w 0x20e446288690202 0x13e44558043125e 0x14a401f8d448087 0x269c4c2407b8a4a) (w 0xe2441c809f920e 0x11d46da80b900f6 0x14844a080231032 0x1bdc38082aa81f3))))) (q (q (q (q (w 0x257401f8a3d0142 0x1494294802300f6 0x2cdc2298610824f 0x17842dc846f0e06) (w 0x20e449789070a16 0x3e409384170712 0x252440c84751282 0x1fac38688ab070e)) (q (w 0x1fa453187df12aa 0x26644a48043091e 0x4fc23a864f0fc2 0x3e60c382048087) (w 0x36ea093c6310ac5 0x1a7c02141398172 0x6ee4c588208283 0xaae05b87fb0ba6))) (q (q (w 0xaaa162cbcf0409 0x506021852b0282 0xaae41b816b10cd 0x84021852b0282) (w 0x359a00fc01f00fe 0x12c40df829706fa 0x3d42948a771162 0xa5c14c404388ea)) (q (w 0x1f5a03dca6300f6 0x373c4fc41418d2a 0xf0a172c81d0533 0x1d6c001838d05d2) (w 0xfc6cd871b00f6 0x14ac29484b11282 0x25543f5870d01ea 0x13c43f48a630fbe)))) (q (q (q (w 0x11d42498495083e 0x1ee32787e11332 0x1784173c5a30ac5 0x9ac49789390a9a) (w 0xba66868441088e 0xba2175c0ef1649 0xe1c3ef8a050d3e 0xa5c0a082ea85db)) (q (w 0x1a242f088d08283 0xb1c2584307939a 0xe3400e81ed0786 0x5043eb86b7004a) (w 0x149c4aa84750e46 0x9400e81ec8613 0xc1a18ecd130d6e 0xc740df83090cb6))) (q (q (w 0x1c7c38d84070eb6 0x255440c8475007e 0x5ac431403f8a4e 0xfc184c831060f) (w 0x1cec17282ed05d2 0x1f7c50287eb0e1a 0x13e427887e914c6 0x124c24a841f070e)) (q (w 0x193c3f0899908ea 0x1ec155881900f6 0x564696403f9032 0x641f3407b8046) (w 0x123c09c8db48557 0x6fc455894100f6 0xd0453b82eb037a 0x26643f5873b1032)))))) (q (q (q (q (q (w 0x255407a84b10fc2 0x344423a864f0fbe 0x1494294852b007e 0xba60208dc485cb) (w 0xba425842ed837a 0x1bcc35580f7037a 0xcf61c483c285d3 0x4fa1a2c50b166d)) (q (w 0x8403f801f05ca 0xb9a1b4c69f06bb 0x228c4b882e78a9a 0x85410d436b9142) (w 0xdf610a87248437 0xc7a1c9c215148d 0x8544ee431f842a 0xf9610a8b00872b))) (q (q (w 0xb7a1f9c215146d 0x85400642df842a 0x8d610a8234801b 0x4a008c2150021) (w 0x8545cd4013842a 0xffe10a8ba887fb 0x2df2200c2151759 0x8545c34403842a)) (q (w 0x108610a89a8880b 0x9fa222c21519a5 0x854658427f842a 0x13c610a8cce89df) (w 0x355227ac2151755 0x8545364555842a 0x85610a8d3a8ae7 0x2d34136821f04e9)))) (q (q (q (w 0xbb46ba82950dea 0x1ec0ac8cd7040a 0x1cec23a82e90eb6 0x1f7c4aa87eb0e1a) (w 0xcf438f407b8046 0x140a087230ebe 0x206423a830900f6 0x148c3f5873b0fbe)) (q (w 0xb9468884ab0a4e 0xd7203dc64f007e 0xaaa13ac1e30ce2 0x26f436942ab8836) (w 0xc246dd833d998e 0x12c405080f70ff6 0xb943ef89551032 0x149c03f803f06d2))) (q (q (w 0x123c27c802104ea 0x7c32787e11332 0xd7623a81e30ce2 0x4e46cd82ab0185) (w 0xcf2155c81904aa 0x87c389433d817a 0x35d414a86f5169a 0x1d6c66b820505da)) (q (w 0xaac19e82e91a5a 0x1fac386873b1032 0x1fa453187df12aa 0x13e413a85270a46) (w 0x193c3f08999091e 0xc241ae84ab08ea 0x7c01f82e506d2 0x78c010807f0ce2))))) (q (q (q (q (w 0x7a40f3822e840b 0x1d7c18d83c307ce 0x109420d87410e32 0x6dc1a68723084e) (w 0xbac0a08d9b049a 0x1405c80a31a26 0x1f7c40c8309040a 0x298c3f5873b0fce)) (q (w 0xfc1b482e50fd2 0x9d4293852300fe 0x193c3f08999091e 0x12ac23a8671003e) (w 0x1fec0f1802106ba 0x78c338836900fe 0x7a4390826c800b 0x28e40c86ad1a7e))) (q (q (w 0xbbc12282210289 0x371416387d70cca 0x1c3708d150146 0x50640c86a70de2) (w 0x6dc0f380910301 0x1cec3eb86950596 0x18a048c6cd0e1a 0xb1c0f5818716a6)) (q (w 0x8940a24181851a 0x199417781f102fe 0x5040c087d70122 0x101c20c83890846) (w 0x1b9c386873b0612 0x1adc2468387016e 0x8c05080070dc2 0x1b2420a836b1032)))) (q (q (q (w 0x3dc69082e90d6e 0x8c03d84b10142 0x206423a8005070e 0x1f7c4aa87eb0e1a) (w 0x7c172803f0c9e 0x148c338836900fe 0x78c01082750a4e 0xb2c34b826a800b)) (q (w 0xcac15f828d045a 0x28c0f5818700c6 0xb9418484070712 0x149c29180b706d2) (w 0x371418e838704ea 0x281455e86a70de2 0x344c40c87df12aa 0x8c00281bf0e76))) (w 0x1c34010807f007e 0x19c400f864f0fd6 0xda403f87fb03c6 0x11c1e30ce2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,626434233721827951106490802217),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,83572682702980),(15,3407751859117066822048974518009897),(16,50779349004306307181355049),(17,626434233721818936760276131881),(19,792726454290980997),(31,168800160675839940233240607665914479190036),(33,2096685879127920874375667229881918514696343459968632217606),(63,50779349004302458756177961),(65,1067465272343003277),(69,106113140768796),(71,465523892145839736004465362548655567052806),(75,4219251282054889266484086431613062),(76,93096623194273017586163732),(79,999920073823993928),(81,421971238626510478211339006128324262019076),(83,130869245464505973024653331),(85,896324638145159302),(97,19949194611137382822494212),(104,1139511323186667673),(105,9335025395928627650713),(109,8449599696438547423365),(110,139102516584605),(114,954862087519273109),(115,1071984270166769830),(124,846840453469745557109586862087),(138,963857191877664901),(139,963870386419851397),(146,302085178237183191116553625620),(147,1130533264413204676),(153,37887460549781589250162963966414004372),(155,96716463925149483340619797),(156,262471398990104467994314973190),(158,11363433064927097757716),(159,1032222),(161,3166850113202627131669033295454382120826470417),(166,16711680064),(168,7305793464275909017664),(169,1567320846287626268),(172,2150158273491421285300415744196626),(184,10267901980),(191,28318010464902690997973752619012672195767316824068),(193,20871848040),(194,9187523500931043066009),(203,10773132750418941878276),(204,10773348923201055662084),(205,1022632167816675406883517251622),(221,12885426206),(227,7261830578286269596025549368918022),(228,252559716987521837668862312452),(229,38085627898352700846940215),(242,10537336862),(259,46732801196053),(260,15089733919010300411908),(261,15301640256),(262,3456788386828252150479121295447848218536230916),(263,1806001728584532012),(265,1026924081684324520),(266,9335183005420361162902),(268,135802303979684),(269,12483674284),(275,255926110522955363009746592682512025111700657261297668),(277,1062178850868946647605405974547),(282,1139531664621707438),(287,11363577191111095369757),(291,886458763716739078921877053478),(293,13208337187768711503919),(296,1396146124410445839),(297,9335178527660330237980),(298,99135754523020228232028167),(309,108202919607636518030991401),(312,1139536064882180124),(314,626435745506300775098338680873),(319,106115355779241),(332,98966315147316),(354,56830500861235931342068418738655666183),(361,21103725755664602793293956060455157782),(363,104465886920854),(367,9076662876011016405140),(369,59488956659663841706005026728650768388),(370,168800160675839940233240607665914479190047),(371,129757876101316),(373,1396163717401862163),(376,126035017979635242799349786),(382,9224227824150620070042),(385,56494218272293882079899336603882012676),(387,10268532766),(388,876574),(396,2535603289261842429467073706270749),(399,106115557138606),(404,138551351042169),(418,1139532215585702014),(433,99517749108884),(436,3407751859117066822048974518100009),(446,1040435979809554582),(447,108311694327940),(448,109411205955716),(449,116008275722372),(450,124804368744580),(457,139100905914525),(458,105015844151461),(469,1026937276964864197),(470,954875284611965060),(471,1026932878649892996),(472,1026937276964839556),(480,212949263467218831024366600196),(491,963883583378350214),(492,1035941177416278150),(493,1035945575865442438),(498,139101174472878),(505,139100905971886),(510,76473634933671682308096188),(511,1139548157161939118),(512,8412697195593711812805),(513,12953534641),(514,8043748802220925706372),(515,15053020595190753755202),(517,112709740839044),(519,113809252466820),(521,120406322233476),(522,224307217989731),(528,1031442525657964679),(541,7084238821780995088405),(543,13208337187768711651407),(545,12953501750),(546,1139548159443722414),(551,1062977070844739758),(575,11363649242107861958661),(584,28413151353713249686683668),(601,45640750174646680762785830),(605,999917878962077846),(608,118211393167510),(612,16711868629),(617,16711868617),(619,16711868569),(631,9335115477817450897565),(632,119860794826887),(633,968378385771675798),(634,981897982156251301),(637,119688268305299409180672066),(653,9335025395928628043977),(654,1035937876733272169),(677,125359158239381),(682,71939646596761015184359593),(688,1049450876786745509),(697,1040433780048076967),(706,1031423831812808851),(708,13208364209366676987945),(722,16711999717),(728,136905708331209),(746,11363649245956354228265),(747,12544240880419607224340),(750,31133566412661804285370376),(764,12953255966),(765,1648386740299874350),(770,131407076245678),(787,247610980104290664207699984388),(811,136905708331224),(823,9076816018191838306482),(830,168797668292200872429664898447055129903108),(851,1751936540138848260),(852,3481897),(854,1787965337157812228),(855,89767428043307229095829545),(856,126033542186047456325828627),(857,1823994134176776196),(858,10268688412),(859,1842008532686258180),(860,9334921779597931888692),(861,15385052987366054699085),(862,3514653),(863,3547445),(864,106115489980583),(869,10268532800),(872,1751958533056086060),(876,9334867736950682861596),(878,9297848145814540156980),(881,1121524412534521910),(882,689132665060360244),(883,3547421),(884,3383583),(885,2048756128993477216217928327995414),(886,3514655),(887,3547423),(892,10201538625),(894,3252519),(900,1337604827618181168),(901,26297162157928486757777430),(902,3547433),(903,128452426897000134244352014),(905,1783483730447679532),(907,1819512527466643500),(911,14942340130748496445506),(916,2531625),(917,19647332235247981995261972),(920,626473226449374387265144651796),(921,13909259409475521249300),(925,3547447),(926,1878068121400131634),(927,1032220),(929,756685010740740136),(932,11474298200046573240342),(934,3547457),(935,15237452002731642806322),(937,1139532214645030940),(940,12953255964),(942,138548666687609),(945,2810185),(947,3481929),(948,810742502202318997),(951,14610298737421724516418),(952,1026940575633997924),(953,981901280825409620),(954,864771401797632064),(957,2941269),(958,12581242475300793319484),(960,3514709),(962,1108016912255041711),(964,1107986125795221654),(966,2109625640725028670359478737354774),(968,1134987379439861884),(970,80273342496894),(972,963850593599782998),(976,819735405523927094),(977,1035908187637710950),(978,1139531116745236680),(979,31133566489239492302766102),(980,881506399244266231986032812052),(982,1139531664621674661),(983,3991977687542609296293890848450006720660520964),(984,3481957),(987,136904701681880),(989,139102919237789),(990,3481959),(994,3969701442674456415904330652360672586038820868),(997,5132014196879385307510505269411894),(999,7084373967159050666048),(1002,26296534901074886576562205),(1004,107598382910851808959569961),(1005,126034354072493372836585513),(1006,127007083143303),(1009,3088705),(1010,9335183005420965167254),(1014,1026930674324283433),(1015,51177427936563469212387987541813526534),(1016,8449581680390435315848),(1017,125908377215112),(1019,8412530547011919970441),(1020,130857723297873),(1021,12080119860),(1022,1117012568181407864),(1023,128150822743997068924469279),(1031,107598235323386772274356229),(1036,67),(1041,1031445275377049801),(1042,125907571515525),(1049,1035941177416278183),(1061,9334903781686459678748),(1067,1491011),(1068,711649014467035166),(1077,1108012515215138985),(1078,589329584920792349826102902918),(1079,16712007893),(1080,1540340484101824594),(1081,136904768659609),(1082,1031441426146336915),(1083,28412966863738020437475350),(1088,9150409303414520447096),(1094,108203325431501441642864647),(1111,1040449724912705683),(1112,11437373174605322534943),(1119,17613609726801645310645872814238875652),(1123,13208413748962578186278),(1124,8560329705973257527462),(1131,139104060186781),(1136,8560329705973257527465),(1137,25692699239116721896177684),(1138,1544768760739938326),(1139,626466878999079603339101806748),(1140,564565947324798962360032346260),(1141,11437553330685045284895),(1143,1116972980930379896),(1144,4464580486933705687060),(1146,972888033719558280),(1152,12581165904211053658180),(1159,549710667369995835210221011076),(1166,963883583378350231),(1172,15089756444154457636868),(1177,972888033719558297),(1185,119989097627488584571437060),(1189,12618036868861838114889),(1190,1540282755446382614),(1191,69823140833611887920095368),(1192,3416421),(1193,869294245831483545),(1194,3383639),(1195,3383607),(1196,12581143384562709635110),(1197,1071984270166614182),(1198,122407650373614628820762655),(1199,1540282755446104086),(1200,9335115471769868869780),(1201,1396149973036736534),(1202,28412966877252667945951263),(1203,1531274456680013844),(1204,206716307021865),(1205,12617964806318856790047),(1206,7969952822025367224453),(1207,7969952822025367494789),(1208,1067452076055625780),(1209,139104798736604),(1210,138546787123230),(1211,13208364209916567396422),(1212,119307280253000),(1213,14563606600),(1214,990909030104211609),(1215,2810197),(1216,1391648023146627120),(1217,136904835055688),(1218,122060556402889),(1219,3468379745758919294996),(1220,136349710483486),(1221,105563384447006),(1222,10268180510),(1223,2941271),(1224,2548021),(1225,2287643992259098345492),(1226,136903694819497),(1227,107598235323379625314820132),(1228,3416405),(1229,1049422284114919496),(1230,8707894651363880632489),(1231,16712122569),(1232,1108003719927292057),(1233,972894631594926281),(1234,977386682523910208),(1235,119307280302152),(1237,2810177),(1238,19949268407121976427069444),(1239,2629943),(1240,16711876809),(1241,135802303979668),(1242,8006697660043565269044),(1243,1387138925356941332),(1244,136905774579798),(1245,136904768684215),(1246,139103590645948),(1247,262470492037476332793191841836),(1248,2040023),(1249,972887478728573000),(1250,968374537145360519),(1251,16711876791),(1252,106115624304809),(1253,968384434159108228),(1254,1139548159443738805),(1255,1139528917520392345),(1256,8560185559446818193543),(1257,855784545856962695),(1258,1026930674659663941),(1259,2109625644956638050465994297081897),(1260,2150190453584585897409895756611588),(1261,9335025395928627650708),(1263,3416373),(1264,139102986543292),(1265,139101979811997),(1266,139101979844796),(1267,1535756613347213332),(1268,25692699239112873404039188),(1269,25692699239113973116993556),(1270,977365239832690760),(1271,2924885),(1272,257522057164249056065618214932),(1273,69822882570179408582328452),(1274,74357498236005667501957255),(1275,855784546259771542),(1276,98966314680372),(1277,117658012532800),(1278,139102986403949),(1279,22885113960),(1280,100059920719903),(1281,972895730300870806),(1282,3383655),(1283,2941285),(1284,1139541563179573456),(1285,74357129233564150579642518),(1286,13171443699621292458022),(1287,139102919516314),(1288,1139532766012637389),(1289,1531270607113969684),(1290,1040442026653720711),(1291,139104999612573),(1292,131407076188334),(1293,139103053217820),(1294,1139538263033618601),(1295,2287643992258964013076),(1296,689133764974985270),(1297,905329639316308104),(1298,9076770979996205965510),(1299,11437553318590417354790),(1300,8560320698775009566884),(1301,136905708183753),(1302,1387154318989631508),(1303,136904768807128),(1304,900803498021822473),(1305,262468981064678267941168398340),(1306,886458763938104537795170590758),(1308,9076667379610442629270),(1309,1387141674270367780),(1311,100617461989524),(1312,16712007911),(1313,257517220870620737397615394824),(1314,1396149973036736550),(1316,107598235332395619655786537),(1317,13134568226422340083780),(1318,9224412492627606724791),(1319,3514711),(1320,2810167),(1321,959366238378991749),(1322,11437553318590417379366),(1323,8412616123095850721344),(1324,1044961022799618244),(1325,1540282755446382662),(1326,136904768676053),(1327,1400671166997774358),(1328,9335097462319832539309),(1329,3514697),(1330,12544240884268099321929),(1331,8412616116498780954676),(1332,8412616117598292582454),(1333,103366375415972),(1335,1139538264443338916),(1336,31133566403654604560826376),(1337,15827729801442027421718),(1338,9335097462319832473764),(1339,11437373174605322436639),(1340,8560320698775009263749),(1341,792726452276879397),(1342,8523260544995784310824),(1343,1121531562716471449),(1344,16711999641),(1345,2190757759251544686369216355663892),(1346,8191327264458348617881),(1348,215426352397781691466688806934),(1349,16712007833),(1350,26296534923593984560586772),(1352,972895731307806868),(1353,12654934864457913368612),(1354,824258248953766021),(1355,314463067140644518311135330335),(1356,7748766872050519959116362566647870),(1357,124825649627337670324174870),(1359,16712122597),(1360,12544348966810663952413),(1361,2150128559605231334346751075393563),(1362,972888033585070151),(1363,16712122581),(1364,2040039),(1365,105565935476894),(1366,1108005919353659590),(1367,972895730301067411),(1368,1108003719927611542),(1369,1116958684661604383),(1370,3468402264857574031380),(1371,841868142865338988141386137620),(1372,841868142126996347231526092820),(1373,1107994922022486151),(1374,886468435123296013547863326727),(1375,1044953874296242312),(1376,2040009),(1377,16711999704),(1378,12654934849062871531528),(1379,8781695141208258961583),(1380,31133234447846165530722324),(1381,138001327235220),(1382,139104999022653),(1383,102768029566521018336034884),(1384,881489779466072385641662685252),(1385,9076843046387409543207),(1386,1040432131183337631),(1387,103366240837765),(1388,8458606640825314068308624958464037),(1389,139105000005820),(1390,1026930674659958889),(1391,7969952822025031950489),(1392,124807187701924),(1393,8560320682280187363476),(1394,41211057931422660685249863994376003623),(1395,986407080079966358),(1396,2109625640725028683870277619466262),(1397,1031423832416747653),(1398,708130115659372098959154790421),(1399,1044953874296258756),(1400,1040435979809628310),(1401,855784546394038422),(1402,13208413752811003355174),(1403,13208332683068834390054),(1404,138546787590209),(1405,37886162312130456947977499274253688854),(1406,954848893111279751),(1407,1139529467276443796),(1409,9076870068535266418886),(1410,9297978755151536250903),(1411,1130533264211607716),(1412,9335115476717939490980),(1413,8486322015906839584791),(1414,9187528004530670469273),(1415,16712007863),(1416,16912425025),(1417,122060556402895),(1418,990909030103941189),(1419,103366241173637),(1420,995412079304810661),(1421,1032498818955718821412696924228),(1422,15384967400829514850324),(1423,9335079442970970595496),(1424,9261373529272213880982),(1425,8412688192242479177875),(1427,1531305792627163204),(1428,139100838273117),(1430,139102986404027),(1431,887303695062114436),(1432,108202698242201285109932073),(1433,981897982156210240),(1434,136900540301366),(1435,119860593524862),(1436,990910679573217301),(1437,1040450274668888260),(1439,10921215642751927107592),(1440,1040453574143418569),(1442,103366375415956),(1443,1603340298196131876),(1444,1139542110049312935),(1445,886458763716739087169086742566),(1447,13208337187768711176199),(1450,4464580495730872451108),(1451,10268688414),(1452,1396170314471628822),(1453,13134568226422474448964),(1454,1139516820879220900),(1455,13134550210374026240036),(1456,9335043396581295685780),(1457,9335043399330074755220),(1458,13134568226422339960883),(1459,881516070503235683983752314957),(1460,8781695141208057897161),(1461,13208413748962577801223),(1463,139104999932013),(1464,108312969494662),(1465,74357461157846294518423702),(1466,9335165015761937146024),(1467,76472970796820940031697064),(1468,10920940888539839766533),(1469,1040449725718405270),(1472,7221164283057729943153543209590852),(1473,19932323944),(1474,1603340298196131908),(1477,9076843046387410460847),(1478,981902380337037398),(1479,869298094457880751),(1480,7969961829224622252167),(1482,1531274456948449348),(1483,138001327235236),(1484,13208332683068297371689),(1486,70126220906306276918108296),(1487,1117012568382709880),(1488,68916741670855888258367620),(1489,1035953266741813289),(1490,139103590383803),(1491,16711983305),(1495,2941239),(1496,1616826354777866278),(1497,1878047779361161236),(1498,1878059875465732164),(1499,138000857333908),(1500,15385071003414905503812),(1501,8560262142083443769477),(1502,574473094970082798742581878982),(1503,7969952822025031950483),(1504,767589927709886204974876516390),(1505,8191327264457543311495),(1506,3456759802610970310560007358970267057571020804),(1507,1067478469435760772),(1508,1607835650211070020),(1509,11437445232199360462895),(1510,11437445226701466550279),(1512,9076653868811560542377),(1513,16711852233),(1514,139104999956668),(1515,16711606425),(1516,1139529467276329108),(1517,139105000005852),(1518,139103590645979),(1519,16712122521),(1520,963885232645791878),(1521,99135754586077220420763656),(1522,74357129233564152391721113),(1523,139102986404013),(1524,7785431306752970793092),(1525,16711983320),(1526,12617996332616766644255),(1527,36573843348953219870400532),(1528,1049447026616762533),(1529,76473745614135025456545992),(1530,68916630855267512113897604),(1531,8412530547011919970436),(1532,1044961022799421613),(1533,1860038328989687830),(1534,1062977070912282788),(1535,9076770979996407218326),(1536,15237474531176885067814),(1537,74357424264358147099312296),(1538,37480722203628425615786021),(1539,139104932896988),(1540,127005338443912),(1541,257522057164172478927826354196),(1542,257522661737839327822798422036),(1543,31133566480230643780583444),(1544,1031445275242807497),(1545,16711852215),(1546,139104060350652),(1547,129757942980784),(1548,708130115659372115451963482134),(1549,267426484283635822124312592404),(1550,12544240884268099248148),(1551,990910679707410633),(1552,1387141674270367764),(1553,990910679573217413),(1554,16712122473),(1555,16712122537),(1556,1535760461839351828),(1558,23019331688),(1559,122060556394697),(1560,8117540287063193264261),(1561,74357719601440902302261449),(1562,1031427680908943508),(1563,17614096571487847391846150224063021060),(1564,8523368657784919343254),(1565,27918278760),(1566,70126147096801536703266948),(1567,8596993480850920480900),(1568,139103590326429),(1569,1139548159443738781),(1570,8449581680390569533588),(1571,8560329700476840386693),(1572,129757943029936),(1573,267426484283635801780595769380),(1574,2924853),(1575,9187451443338011680916),(1576,9076770979996205965462),(1577,36875853429412795251048468),(1578,1400686560898859058),(1579,972894631594926228),(1580,136905708183705),(1581,15385134050509878386741),(1582,972894631259308180),(1583,9076798002144061571207),(1584,8191327264457945694343),(1585,16712007895),(1586,1139541011276013700),(1587,8560081976655523029127),(1588,1139528917520589001),(1589,8560262141533687939208),(1590,1139527816330813588),(1591,206716306792489),(1592,76473782453540939986329746),(1593,1130525566757953671),(1594,120960709157065),(1596,8449599694788474871961),(1597,968373436022988947),(1598,990910679572709523),(1599,8191327264457945718919),(1600,972895730904801415),(1601,609133602681357536394053042308),(1602,9335115471769868869828),(1603,16711876777),(1604,11437553318590417354774),(1605,1062977069301235887),(1606,9150634525732254580777),(1607,9076798003793396162710),(1608,8560329682331811217544),(1609,16711983287),(1610,139104999022685),(1611,881489781753121847771413585988),(1612,108202919607636519910301769),(1613,1139529467276443844),(1614,1040432131183288470),(1615,959366238378950809),(1616,972885831676248197),(1617,136903493345433),(1618,136905708314840),(1619,11806208975238779445265),(1620,74960817064825511073480744),(1621,1031424932129874068),(1622,586853704731496090487578239174),(1623,1031427681311695017),(1625,9334921796642577686697),(1626,1040435979809603750),(1627,591805464962424588981524570308),(1628,108202919607636520111628361),(1629,139102985756733),(1630,812120100536059364814025449509),(1631,139102986346669),(1632,887308094182588581),(1633,584377824689863841435209760933),(1634,71335183677961894706446504),(1635,1139514621720789020),(1636,1040457421293019305),(1637,15089819494550180372486),(1638,119860593524888),(1640,103374594981762692249214998),(1642,999917328065290393),(1643,13909236889828251287559),(1645,1031442526463664276),(1646,1400671166997897238),(1647,136905774579814),(1648,1031423832416788613),(1649,6973648475517619568776),(1650,16711606441),(1651,139104999669917),(1652,107598235323386772274618404),(1653,20737630312),(1654,122060556378313),(1655,8560104494653659848837),(1656,13135149190774271000612),(1657,4464580490782197825556),(1658,1067469673342738564),(1659,15385156568508619440178),(1660,1391662868097286164),(1661,10268688448),(1662,954875284611965093),(1663,139103791849648),(1664,139102651064468),(1665,8560113501852780404871),(1666,8523368650087532626056),(1667,968358042658701438),(1668,756674014751826021),(1669,311992929939422357805041467422),(1671,12618036865013211799574),(1672,1032256),(1673,1396163716931960851),(1675,4464580491881843695638),(1676,981897982155661433),(1677,869287647956467848),(1678,869278296670904341),(1679,1639378441399271461),(1680,215421516141055859897210675204),(1681,139102651064516),(1682,1032535084037082625523725967380),(1683,999917878961578119),(1684,1040451924943102153),(1685,11437553330685045162015),(1686,252563344724350999821138575364),(1687,262463237744553761983627837444),(1688,136904768159798),(1689,12617996332616565121031),(1690,1071983720276615337),(1691,8412679160296561352741),(1694,1071984268623061157),(1696,1319590975911280644),(1697,1139541563179376841),(1698,262470492037476332790507159556),(1699,113945317250806005604073494),(1700,999917878961954963),(1701,1139536613766406320),(1702,70126147051754543433900153),(1703,11363649242107862130708),(1704,1044931881915957381),(1705,139104060407987),(1707,12618144951404268740681),(1709,864795044384989340),(1710,8560329705974398263431),(1712,990909029500002437),(1713,963883583378350217),(1714,89464348029142593159110664),(1715,2150187984958800258232302042628102),(1716,9076766458802244731033),(1717,2109625640725028670359478737354783),(1718,11437445230550093045801),(1719,89464348038150891925479432),(1720,122105418945716624359235621),(1721,257522661737870855769774694441),(1723,38387195256937462955900969),(1724,954875284611965077),(1725,71335183677961894102401192),(1727,17614157418716658088526419101206233092),(1728,1139529467410686085),(1729,255046176864326375480163336233),(1730,855784545655709849),(1731,123615875086319277955923972),(1732,2150190453584401461496005454520324),(1733,881444743842984925567394422825),(1734,1072180899449401205105204060198),(1735,7221112276277194897570290918531170),(1737,16712122589),(1740,92367097438248),(1741,307041169708493860410606764060),(1745,32704555890997843541900107150508521062232009785348),(1746,105561505865792),(1747,9335079442971306139816),(1749,626461740068109465145184551058),(1756,138546921807937),(1757,2150165700526935801809428260470790),(1758,105561573007481),(1759,12953042972),(1760,1139510219983208476),(1764,1139536613296603300),(1765,93091014645392451370721300),(1766,1581182),(1768,105565196853300),(1769,106114952101918),(1771,105563384447004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de406183090271 0x344c55e8023091e 0x9d42938005037e 0x8423a803f05ca) (w 0x1c3439d881900fe 0x25543f089990fd6 0x7c32787df140a 0x66a002c1e30ce2)) (q (w 0xa543a74023852a 0x206405089ac807f 0x1ee0bc85f880c7 0x25d2048c69b1a21) (w 0x84048801f05ca 0x1600281e300fe 0x140f183690d42 0x7e3508090800b))) (q (q (w 0x3444295807b0375 0x1252048c1e30042 0x203c6d140a18272 0x15245cc888d16ce) (w 0x1fac39d881908ea 0x28143f089511332 0x30e00289690fbe 0x23a20a0c01f1291)) (q (w 0x2314434829b0202 0x3400987a0828b 0x20e427381448303 0x3e43564145920e) (w 0x370414d80b9057a 0x14a4292876f118a 0x153c0108819028a 0x1f7c4aa87eb0e1a)))) (q (q (q (w 0xe4424980b714ca 0x1f844cc848f071e 0x1423a81e30c9e 0x78c03f88ab0282) (w 0x1f2a07cc0910d3e 0x111c258897701d2 0x5162a781e30882 0x20646e085031a15)) (q (w 0xb1409c419b89da 0x1c3440c8475016e 0x193c3ef89550fd6 0x81655284b083d3) (w 0x78c47487f701d2 0x1ab40768204843f 0x3543ca803d00d2 0x269c483821f018e))) (q (q (w 0xe1c1c8838b0ede 0x1b6428181e9092a 0x231414d81450336 0x153c40c84750282) (w 0x25543f08999000a 0x13b432787df140a 0x8407c84f91072 0x78c03f88ab03c6)) (q (w 0x29da01ec0910d3e 0x30c6858d67037a 0xf43f5873b1032 0x2664247838f14ca) (w 0x11d4048864f0fc2 0x78c0108441000a 0x3e600987908187 0xcfc19d820f0f3d))))) (q (q (q (q (w 0x348445882cd0a5a 0x6440c584950c46 0x366c5af838f16ce 0x1440c807f08ea) (w 0x26643f5873b003e 0x24432787e112a2 0x78c01084ed007a 0x11a42318b36800b)) (q (w 0x4c00887a2803f 0x30c258407f801a 0x11d409f80f50a4a 0x193c3ef89550042) (w 0x1252061c03d03c6 0x6f42818dbb0086 0xd0453b800505d6 0x1cec40c84750a52))) (q (q (w 0x25543f089990fd6 0xf4048864f0fbe 0x78c01080c309da 0x16048869f027e) (w 0x14ac183403d9282 0x840028831007a 0x8640d800583c6 0x33ca01ec121014d)) (q (w 0xa3c66b4043816e 0x110421e83e08123 0x30e4bf8d0e814f 0x4fe03a85c7157d) (w 0x123c46589a5070e 0x21c408f414594ca 0x66e273807511ea 0x11bc55f854b0a89)))) (q (q (q (w 0x16ec57141e98b8e 0x144494205834a 0x340098742841f 0x8862a48558843f) (w 0x12c2116c5c707f1 0x3d453b82eb1252 0x8be68584070682 0x3e6006801101f1)) (q (w 0x15aa122c4e71265 0x12c2126c5bb0bc2 0x150c116426d8776 0x29a42738075130a) (w 0x14a45ab422d870e 0x8bc2928b5684eb 0x1f7c39d895504ea 0x11d4116864f0fd6))) (q (q (w 0x83c40c8d110a42 0x20e42a7838f0722 0x4fe273813e845b 0x7a213ac5490ab5) (w 0x27fc24741e989ce 0x24ba116c475045a 0x2dc1c38893040a 0x1f844cc8493091e)) (q (w 0x1423a822d0c9e 0x27544d388e8845b 0xaae497848f14ca 0x1ec42ad819b13a9) (w 0xaac3bc877f12aa 0x32ac0c3892f0a92 0x327449c8475057a 0x2884021819b8536)))))) (q (q (q (q (q (w 0x8b4161820f152a 0x2072021c4751072 0x9b2107c815017e 0x2fc35a422d81ee) (w 0x124c155c8391156 0x11d432787e11332 0x171c60b40438086 0xa242e38200858b)) (q (w 0x1d4273811e858f 0xba61d9824485cb 0x8bc09c838d0929 0x140c23a822d09da) (w 0xbb608289d2845f 0xbbe13c82810435 0x214a0fec5c703fa 0x5e46eb430782de))) (q (q (w 0x9b6079826c8613 0x1254157838d0411 0x101c23a826d011e 0x29aa047c8190a52) (w 0x14146df4209834a 0xd7c10d431b8086 0x15240e3431d86c2 0xc6e18d8dbc8677)) (q (w 0x1ad219eccc91271 0x9b4483433f8a0a 0x11d405b813905ca 0x7a4172426d91e6) (w 0x1dec24a41e980ea 0x7a448389d51932 0x24bc12185490bf6 0x8543468bdb07e6)))) (q (q (q (w 0x148423a826d197e 0x288464e893909f2 0x14449829b152a 0x25743e88529118a) (w 0x1b64281816b10d2 0x10c41c831b1292 0x27a0f4cc2d11e6 0x2134281830d011e)) (q (w 0x14840b5817310d2 0x1fac35f84ed09f2 0x1f7c4aa87e11332 0x33ec0f488ab0c9e) (w 0x24ca047c0431072 0x12c44d389070766 0x1cec4cc8955045e 0x193c3f587e10fbe))) (q (q (w 0x21a4426852901ea 0x5e40b5817311ba 0x14449804308ea 0x10e41c808f11e6) (w 0x18a047c1a50499 0x96c1f940638182 0x11ac6a1868b0c36 0x8dc347409f8bce)) (q (w 0x8140a288d083d3 0x7e20a2c48f070e 0xfcc15b81cf04f2 0x8161c3813e839f) (w 0x8be23785c70c31 0x11d41da81590141 0xa4c01e40a189fa 0x234c1518c9c807b))))) (q (q (q (q (w 0x91446541598eea 0xc6e20d846084db 0x60210fc011043d 0xd6410d41818022) (w 0xd7e1ba8b8f06bb 0xd86659832b050e 0x23821b4c3911a89 0xdae64e86390b5e)) (q (w 0xf741dc833d13a9 0xa6c64e433d8766 0xf9e0b588388787 0x66a0e5c0430395) (w 0x231454a8a21016e 0x72c41c80051126 0x25544a589068337 0x12342ad87ab05ca))) (q (q (w 0xf0c49c85490336 0xaf44978a21030e 0x231414d8cab152a 0x10c23a80b70396) (w 0x66e00288931072 0x224c20cca951441 0x12b2211c8c5000a 0x241c23a82e985d2)) (q (w 0x10c41c80051126 0x26641028494884f 0x11d448384270f0e 0x20e40cd80051126) (w 0x6941268b10884f 0xee44c3838713aa 0xf0c49c842707ba 0x66c0e588c50846)))) (q (q (q (w 0x344400288930086 0x72e155819b9072 0x16d464e863911c1 0x1412288928847) (w 0x255425683b31072 0x10c23a864f0fbe 0x61c2b34427920e 0x23142d4854d136e)) (q (w 0xee419e89d51272 0x12541c3842707ba 0x26644aa84ad0396 0x1fac3f087df0d7e) (w 0x224c0cd88ab0c9e 0x10e00284750086 0x840cdc17910f9 0x1ae441b41cb800a))) (q (q (w 0x1a6c021433d9042 0x10f603d8820884f 0xa1c2e38cb7045d 0x10c295807a8883) (w 0x2dc19e44479042 0x1b040358a2288c3 0x1bac10d8015104e 0xa7c416819d0346)) (q (w 0xd5407a8815053a 0x5d415d8c350582 0x118441b832b00f6 0x111c02180b7084e) (w 0x2b2c4e644618396 0x176454144ed8656 0x2734345854909f2 0x20b41e18215105e))))))) (q (q (q (q (q (q (w 0x36ac10481870152 0xcac0ba8b5d1966 0xcf42458837103e 0x118421381cb08ea) (w 0xda61b4882c867b 0x26f4090808d0112 0x13f40ab815b092a 0x1bbc4cc84f90a06)) (q (w 0x3d43c78787156a 0x201440a8bed06aa 0x5ec0ba832b00f6 0xcf41618857106e) (w 0x10c23a8461084e 0x22640e8821088e 0x23c52b412182f2 0x4844c5408f870e))) (q (q (w 0xcf6021852b0112 0x5121adc35b06b9 0x1e1c4cc868d09f2 0x18d40b5885517da) (w 0x11d45a282bb115a 0xce437588ca86bb 0x1f3c4fb88d105ca 0x23a223ca951956)) (q (w 0x1252047c387027e 0x26641aa814515da 0x1e3c3c388ad0dde 0x23c23a894d088e) (w 0x152454984ac828b 0x234446981870772 0xa6c65583c3057a 0x3d417288ad1196)))) (q (q (q (w 0x2154047814501d2 0xd7466383f302d6 0x234a0a2c04308ea 0x232c45683b90786) (w 0xecc4aa824517da 0x23c56789870ef2 0x1dd44c681cf08ea 0x31c06a811d0232)) (q (w 0x109c46d8145016e 0x48419e80890396 0x7e461f8200811f 0x22404789f8823b) (w 0x23e32387888113 0xcea090c38d186d 0x516416882f16d6 0x36120e5c3f31689))) (q (q (w 0x9640fc41cf863a 0x105467b42e587e6 0x10c34f80888677 0xcf60bc88548113) (w 0x26321aec16f11a5 0x111e021852b0d3e 0x79615381e5041d 0xecc1dc836b06b9)) (q (w 0x11860b7882086bb 0x10a292c16b109d 0x1a7c19e45298d3e 0x14ac294843c8a5b) (w 0xc22223c4470086 0x10c34f8089017e 0x191c43584448a53 0xca44698aab042a))))) (q (q (q (q (w 0x1a7c18445778d3e 0x15dc17681588ba7 0x1ab400b81790d3e 0x174c28184fd0ede) (w 0xed41dc833d01da 0x1a7c40c84f906ba 0x56602280e90766 0x5642bbc17904d9)) (q (w 0xecc4aa894d02b3 0x14a424a89870ef2 0x111c02184750d3e 0x1a7c0bc88ac8a53) (w 0x14a629480430bb7 0x177e10781751041 0x1a7c47885f7854e 0x14a4044804308ea))) (q (q (w 0x14b4080835c8a53 0xeec18480a1007a 0x1a7c246837708ea 0x1e3c3c389990aee) (w 0x5641d9869f129a 0x49a080c69f0766 0x5665ed85bb0bc2 0x5e434f8329156e)) (q (w 0x232a1aec38707ba 0xd740bc852d827e 0x40425687871332 0x22402184750d3e) (w 0x12341c384f9088e 0xef41b441018a52 0x305c41780ed0bc2 0xa1c1b585c7102e)))) (q (q (q (w 0xddc41b882708c2 0xd7602283b301d2 0xda641b81591059 0x12361c384f90716) (w 0x6d40ea8af5105d 0x35440d981fa8aef 0x35444f984228bf3 0x1e2c3de8577028a)) (q (w 0x1acc2f884ad0e02 0x8bc07680f306ba 0x205c27e854f0722 0x1d641b482870b8e) (w 0x1423a882708c2 0x2084074841f06ee 0x123427c83871a2e 0x14a408080430d3e))) (q (q (w 0x29a2080c447084e 0xe1c27c83dd02b2 0x109c08088c30a52 0x22cc1028528828b) (w 0x40440f8101028a 0x5161b588d28203 0x27fc24980bf0ba5 0x11d404481010086)) (q (w 0x15dc2a48d8e86bb 0x305c2f8882d0bb2 0x209c2e3822f1a9a 0xecc1b5882f0772) (w 0x255450287b1095a 0x2ad43bc877f01d2 0x208414385f70926 0x111c021835d0d3e)))))) (q (q (q (q (q (w 0x40623a80890202 0x10c08085db103d 0x8434f819a8203 0x1602180050202) (w 0xe2c09086b70675 0x5c42ef4021871a 0x942a886268203 0x66e24a82b1083e)) (q (w 0x792080c0bf0201 0x8424a81e582e2 0xa3c6ab83b90142 0xb0c42b84750122) (w 0x1cec47587e11332 0x255452d80430fd6 0x345c077864f0fbe 0x860028089088e))) (q (q (w 0x542050c2a70201 0x1c4c52281c300f6 0x1cf401f86ad0d22 0x66c1c38025044a) (w 0x28424a82b1055e 0xb0c42b828f08ea 0x24401083b31332 0x23ac35f87e108ea)) (q (w 0x10c34f87eb0e76 0x193c3ef895514b6 0x2242238d1701de 0x2842494021800a) (w 0x2664475869f0042 0x193c3f587e10e76 0x11d40218089000a 0x23540bc8830800b)))) (q (q (q (w 0x2504002869f0043 0xc5c3be4005800a 0x2bda01fcaa10a0a 0x226a021cd0f131e) (w 0x263c68740899582 0x28655d85868123 0xfc2080c4e51329 0xb7a0a8c4690736)) (q (w 0x66e14d83631472 0x8660ce8ce30431 0x1252112c2b705c9 0x358c10042e58242) (w 0xb964cc82e48677 0xd7645089591571 0x96465480a905ad 0x170467781fb03fe))) (q (q (w 0x7340d28cab03c6 0x107e2d98a4086d3 0x240c104836907e5 0x29d21b4c9451256) (w 0x1cc16344238342 0x109e2ff8582858f 0x1ff2223c16b1069 0xe3c6cd448d8a6e)) (q (w 0x1e9c53d80428a53 0x9e423a8c09126a 0x15545f086188aa3 0x7dc3d389350bfe) (w 0xa7c06382bd030e 0x1544036806711de 0x12a41f9832304f2 0x180430b45519206))))) (q (q (q (q (w 0xfcc34382790aef 0x8bc5a482008b67 0x154413c80750b8e 0x30c532455187e6) (w 0x16ec2b240c388ea 0x17b410d45d38bc2 0x177e53a821a8bb7 0x27422fbc42f0759)) (q (w 0x187603a82450b8e 0xec4228840d0a71 0x4fc122846f0a8a 0x189c28b83b08c4f) (w 0x2b842ef4627827e 0x80c12b83f3195e 0x13a464345df83fe 0x2b444f78ace8cbf))) (q (q (w 0x29c00c8d7e8cc3 0x1e0452d83e314ca 0x1eac3d9895514c6 0x1e9c2ad80ef01ee) (w 0x11d42a483b9181a 0x2f242ad40a78716 0x177e0d285de8ccf 0x1fe2334cb650599)) (q (w 0xee465c83e10be2 0x19d639a82cc8ce7 0x69415e862f184d 0x159401b8cf48cff) (w 0x18bc15e86918ace 0x7143c646958c56 0x67410d4697877e 0x1a9615d82c1053a)))) (q (q (q (w 0x1aae4e686290ca5 0x123a35ac901091d 0x180411746b9992e 0x179c177821b0ffa) (w 0x1a34347866d0cd6 0x1b162e3846f143a 0x11d4532897f0459 0x1cd45ac86b48d8f)) (q (w 0x1b3600e84948d93 0x1b3e11683bb1589 0x2122369c1a70759 0x1b6628286d782e6) (w 0x293c3de88011531 0x149c2f984ad0f16 0x48460d46df877a 0x3b407989031b76))) (q (q (w 0xec42a48551027e 0x2f6c2ec85e71256 0x21943f2868d0d12 0x251c36f816b197e) (w 0x220427e83c3126a 0x25140688a951092 0x11d424584f90db2 0x1a744a346d9800a)) (q (w 0x2362379c0050dc3 0x1437986f582f2 0x15241c586668def 0x32ac15e892b030e) (w 0xe2c24846fb8536 0x2194104852b1256 0xb7410c81cf044a 0x23bc17681d300ce)))))))) (q (q (q (q (q (q (q (w 0xee437d80b7018e 0xf0c49a829b08ea 0x73e0028a951102 0x5ac4bd854f0c4d) (w 0x251c0e783691206 0x1b6437b8945152a 0x12a424588c1106a 0x2cd20e7c819000a)) (q (w 0x31c0e542198cbe 0x2a5444088ef13ee 0xce417686f7128a 0x8644608835039e) (w 0x1b8446c41cb800a 0x89623385b2839f 0x16fc0d286950ca5 0xda633c8bb885db))) (q (q (w 0x152433985d90d69 0x1d9c3bc8a050716 0x124623a8a650efe 0x23642d9c1791069) (w 0x19e600286f30ce7 0x2b3c2a8c3310aa1 0x14ac4a687871332 0x1b6623a816b10ca)) (q (w 0x1b64379c0f51311 0x144a286f78716 0x1b403383848df7 0x16142dd85df0ba6) (w 0x1bec4a34585834a 0x144a285851256 0x177e0028903106a 0x1544362854b0cc1)))) (q (q (q (w 0xe1c495886501ea 0x11d409f858502d6 0x25142ef8835000a 0x45c6504551800a) (w 0x72c33c85508bbf 0x197c34e88368aa3 0xda61b487868cc3 0x198632f86611071)) (q (w 0x2eca33cc65f0aa1 0x343c34b87870272 0x20bc40a86df0922 0xe2c161885708ea) (w 0x2dbc60d46fb8686 0x15242488dbb09f2 0x3dc41788150dbe 0x11d41c586fb01de))) (q (q (w 0x209c1a182c310ae 0x18a450b85c5083e 0x1bee080882d184e 0x18ac37d81a50ba5) (w 0x15443308679184e 0x19e441c41cb8396 0x14143ac41cb8396 0x20bc24888371042)) (q (w 0x4041768827105a 0x197c2e2841f0916 0x1aaa330c1cb0aa2 0x1714643814d0a82) (w 0x72e2a881cb0cc2 0x229c2e28a8b1039 0x343a0e5c1cb000a 0x11d42a480c306d2))))) (q (q (q (q (w 0x86c2b9842686d3 0x2b622a8c6310cda 0x343c3d387871332 0x19862a4838b08ea) (w 0x1cf424a82a90ab5 0xcea154c99912a2 0xa844ad845305de 0xa860ea8c9d06d6)) (q (w 0xf6a0cac19513d5 0xcee1fa83f90896 0x17040d383a10ad5 0x15ae05f86d68ab7) (w 0x24d233cc62b0acd 0x1aae0da81d515ee 0x78236bcabb0701 0x16fc32846fb84ae))) (q (q (w 0x1c0634e89448dff 0x19dc2ab4703800a 0x15241c586610186 0x11d4687878712a2) (w 0x236438189468187 0xdac49a4677800a 0xdae25683b30772 0x19dc381c0050b65)) (q (w 0x1c46235861a8cef 0x208438ac69d1071 0x231238cc6770cbe 0xce41b6471b8d3a) (w 0x19dc32f88368673 0x1c864ef823e8e3b 0x1c72391c28f1161 0x294445847198e32)))) (q (q (q (w 0x197c417472592d6 0x14142e284908e83 0x1d0e5eb8175102a 0x1d023a7c97b190d) (w 0x1d3c3a18741883e 0x141440a4743800a 0x171424881630ea3 0x5e440f80f5102e)) (q (w 0x30e3a080c30e86 0x30c4bd8c870ced 0x19dc38c81cb000a 0x58e20f89388187) (w 0x20b23a0cd510365 0x61c15947438cbe 0x1e0c2ec86bf0aca 0x20545508317007e))) (q (q (w 0x207c1478175041e 0x339415384750cbe 0xfe2e286530c56 0xfc32e8a8b1071) (w 0x1c640e585c50e86 0x20b201fc0c30cee 0xfc38e40c39516 0xefc1de8d44807f)) (q (w 0x5fc00d83e2877b 0xc2c180873b0ece 0x125447187830efe 0x1cd20bfc28f13d6) (w 0x9424a43018e42 0x277c4cc82b10606 0x125429484928607 0xc2e4ef8999047e)))))) (q (q (q (q (q (w 0x124c25880250cf9 0x293c11f82b1092a 0x1cd439c89df1332 0x14a61478475059a) (w 0x25320cac3910329 0x2acc432467791ca 0x19f6002883502d6 0x148c1a1830b0ce9)) (q (w 0x19d614784750a4e 0x1441a856b0395 0x142c28b87fc8e33 0x1c86002856a8e3b) (w 0x1d0e0e283bf0e15 0x240a3aac28f1911 0x12541c3838b027e 0x11d44a687871332))) (q (q (w 0x19f441a8719000a 0x15ac41a4757800a 0x1de44aa836a8ad7 0xdae23a838b092a) (w 0x12543bc895505d1 0x240c102c20508ea 0x14074836b05d3 0x3d422388648eb7)) (q (w 0x19f441a875b1182 0x1c6638c8757000a 0x1a3c3abc5e90435 0x148c1a185288eb7) (w 0xe1c27c81588a53 0x266424a84930ebf 0x14ac4c447618f0e 0x2f6c31885d28ed7)))) (q (q (q (w 0x2ad43af84948edb 0x25343c389990e42 0x1c86002883508ea 0x1a243b681a10429) (w 0xee448141a18bc2 0x25541228935095a 0x18443bc84530bfa 0x1ff405f84670926)) (q (w 0x146428585171092 0x16ec2f081a109f2 0x1c84074800508ea 0x68600288351182) (w 0xa3c33b8343128d 0x2fc67c823e842b 0x1c8627c85191092 0x19f40d086f30429))) (q (q (w 0x1c6449588350396 0x20d437a8005007e 0xbbc64541a1800a 0x312210ac3250726) (w 0x178410a8ba505de 0x109c10d42158b76 0x119c23684f4864b 0x1db447381590cd6)) (q (w 0x49c344467d97b6 0xd7a093c5eb0732 0x14a21afc2870bd2 0x197c40f45298cea) (w 0x72c29582068ceb 0x1bd65eb88ba840f 0xd0c33b80f503c9 0x6846728675051e))))) (q (q (q (q (w 0x79610381cb017e 0xf8c1f0845f00c1 0x1adc3b286c3080e 0x5fc0ca830b0d4e) (w 0x18614788190242 0x14a407b80ef0956 0x78c23a85270a46 0x79401f86710396)) (q (w 0x15c452a417f9032 0x1cec400873d0d32 0x1e3c3c38a4f0cc6 0xee436f8a5b00c2) (w 0xc2e32f81a0840f 0x684672817f0ce9 0x117e27c809882ff 0xff2255cce510ad))) (q (q (w 0x238c17f830d1436 0x19c403081210766 0x1adc20a4061851e 0x238c629838d0716) (w 0xc340b28814882b 0x1e4a20ac663082a 0x124c28380250d4e 0x266411f82b1092a)) (q (w 0x296c3c787870d7e 0x105403083fb076a 0x78c23a882f0c7e 0x17140f2803f0ce2) (w 0x19dc07780f70342 0xd0c4b28817051e 0x3dc07782070396 0x19d414783430cee)))) (q (q (q (w 0x72c0f1847519ca 0x68425581e50ce2 0x960bf830b007e 0x940d080050e9d) (w 0x26644a886b8804b 0x19843c3865b007f 0x15241c584751a1e 0xaa432d86b880c3)) (q (w 0x21320bfc99912a2 0x197c41c41e5817e 0x5fa012c1a1004a 0x1d3a0bfc5490716) (w 0xf417242078c9a 0x1b7c3c7878709fa 0xd544b58ac90d2e 0x83c0b7881701ea))) (q (q (w 0x72c1538475102a 0x107c41783b91032 0x81c41081751072 0x26c201ec65f0432) (w 0x281417141cb89d6 0x302c39383910433 0x63c2a486af0562 0x63410642a9851e)) (q (w 0xb8c5d780a2841b 0x63c6bb86af03da 0x220a172c1bf051e 0x5e44cd430b9582) (w 0x1d0a20ac2a907f7 0xb941fd44ab81ee 0x105406080bb0956 0x11d44bd86590616))))))) (q (q (q (q (q (q (w 0xb96147803d0c9a 0x1ea1fdc1791035 0xee41fd81bf152e 0xa3c01e847505ca) (w 0x222c540881a85cb 0x63c1c589e8882b 0x20b42d2882e8a0f 0xa3c23a850702f2)) (q (w 0xcbc6734415882a 0x2f7c314863f108e 0x2aa44174529817e 0xb9401e84150a52) (w 0x14a64f38492882b 0x195431f8ac111f9 0xb9420a864d12f6 0x6f41dd870a85cb))) (q (q (w 0x28c3c086cc8777 0xac40f581ed0e5e 0x1c1c6b6834d041a 0xa3c40c83030e6a) (w 0x234a051c2a9037e 0x10ec410420d9502 0x4ec11342b185ca 0x293c1578493092a)) (q (w 0x148c4ef89990d62 0x344c43b87350e72 0xa3c23a800301de 0xee454b898a8007) (w 0xac415480030146 0x21f410684ab037e 0x11d414782e51042 0xe40c803d0ce2)))) (q (q (q (w 0x190c32985ab105d 0x8360c78c0c8147 0x25ec1068a9f1059 0x190c32a80a31a3a) (w 0x193423a881b103e 0x290432188ba8147 0x16dc49242278ca6 0x16ac37a42a98b56)) (q (w 0xf400180a3044e 0x20f44258ce68563 0x2fc5ef86290c86 0xb9601e80030146) (w 0x190c20acac11165 0x10ee326897b0caa 0x21ec10686e31515 0xb945eb843b08ea))) (q (q (w 0xc01e80a30562 0xac65eb88ac8147 0xe00180a31042 0x1ed43d5870d0431) (w 0xa3c2a4818f0ab2 0x86600188388147 0xb9632a84eb120d 0x22a21dca9f125d)) (q (w 0x1764051408b817e 0x63c4f887310722 0x19642de892f0a92 0x224c48388c509d6) (w 0xb94314864319be 0x83421d42e588ea 0x11d444985ab1272 0xf4045865305ca))))) (q (q (q (q (w 0x3d40b48868841b 0xa3c0df870b02d3 0x337c44988c50772 0x22c172820d0c86) (w 0xc01e84750432 0x8e4ab80228117 0xe001808b11b9 0x22e32689790ca9)) (q (w 0x83644d89b51361 0x267c41342198656 0x18a456d8b7485cb 0x207419582e50877) (w 0x19345ba820c8ab3 0x13ac2de8658841b 0x18a456d820c89d7 0x19342ac82190116))) (q (q (w 0x364a045c003007a 0x207419584ed1366 0x228453389d6841b 0x25c46bd421987ba) (w 0x8322acc5b70a9e 0x150458f420d82f2 0x195454f85a58656 0x10ee40e832b0876)) (q (w 0x299c43c89d71145 0x2b6c1ee8b751142 0x18fc314868d09f2 0x15641ae465b97be) (w 0x21e44518895037e 0x190c32d832d0656 0x10ec5ef862b0c7e 0x19c4045820d016e)))) (q (q (q (w 0xe0a68003007a 0x27c201ec0a905b9 0xe2c283808b8c46 0x5bc42f414d831e) (w 0x4861bb8120841b 0x19da21dc32b16e9 0x1ea2283c52b06aa 0x1e0c3bf86bf0f62)) (q (w 0x25442ec87a88ab3 0x1e3c3c3868f0d7e 0x11d455a84af09f2 0x198635f82b48cb7) (w 0x196c4a682ff0f1e 0x32ec3d4465b831e 0xe2c60d4675856a 0xa361c9270d63))) (q (q (w 0x17f407340038042 0x1c6661280028d9b 0x19623a1ca8b105d 0x1d0c2c8875f92f6) (w 0x18fc001858d0c9a 0xcac66047438e32 0x1dee2b18565065a 0x19644bd83dd17e5)) (q (w 0x193424587430186 0x1c6431580030b1a 0x30e2fe86188007 0x1c661f1876314b5) (w 0x141a3a1c5fd0c21 0xcb44f2450781ea 0x159401c8cc1075a 0x15342f085a30ac6)))))) (q (q (q (q (q (w 0x1df60ed88ee8ec7 0x141a381c0030e05 0x95c0734793851e 0x1e7600185b28f2f) (w 0x159a3cfc06911dd 0xeb21d0c3a10356 0x1e9e0d587a393ca 0x184c33585fd09e9)) (q (w 0x3304196828315b6 0x17842b285630732 0x206c2ce882d0a9a 0x1e4c40f42838b1a) (w 0x8bc2ff83e506be 0x1634143807b182e 0xa9c41788270506 0xa0e41c87030f3a))) (q (q (w 0xe6427a84650c35 0x15942b1866b0806 0x1f262ff83e48f8f 0xa82141c1790505) (w 0x75410080750236 0x1f4613f82008f97 0x2b6c5d286310f8d 0x342449747c78bc2)) (q (w 0x1f1c2ce882c8fa7 0x1f5e2c688271036 0x1fd6450859d10f1 0x1e7438181790fad) (w 0x100c2ff86128faf 0xcac3fa83e50bc2 0x1c0c2c687d70642 0x27323ebc2830f3a)))) (q (q (q (w 0x86c666866d0a16 0x8bc50e85fd0bfe 0xa1c413846f19fe 0x1c0c2c687fb02f2) (w 0x20ba141c7d70506 0xa0e14187d782f2 0x15942b1832b0f4d 0x22242a685e10ec6)) (q (w 0x158a3d3c58d0a3a 0x174c2f081a70f46 0x5e441647a38a9a 0x1f5c2c6848b0f46) (w 0xf742d0859b0f4e 0x319c1eb47d78916 0x15542f0844b105a 0xf942ff86190c26))) (q (q (w 0xc841968573050e 0xb5c45d45738952 0x24e43e887930236 0x2184309826104c6) (w 0xa1c0b583e50bc2 0x15cc41789251146 0x1e9c3eb83210656 0xa0c1ee85a10b36)) (q (w 0x1e74381858d0916 0xabc09d822a8507 0x11d405f84930606 0xb8a09dc999051e) (w 0x254435487bd101e 0x63c2a487350e6e 0x1f1c416422b851e 0x142c68179104e))))) (q (q (q (q (w 0xa0c3ce80050b1e 0x20b413f8d4c85af 0x142c688271036 0x165c16b832102f2) (w 0xa0c3ce80050b1e 0x51c03e814285af 0x50e16b8dcc80fb 0x50c3ce85950009)) (q (w 0x19b417e41438506 0x124c59487a8828f 0xa0e4ef899912a2 0x352a16bc5b90f8d) (w 0x12403c42fd88de 0x15ce2c789388607 0x1faa381c5ff045d 0x7342fc46618cc2))) (q (q (w 0x1e7617e89068bf3 0x2e023d3c59f0299 0x26644a88a6509f2 0x2e9420147a98716) (w 0x6a41ad83750f8f 0x2cca3e8cb5d0656 0x2b6c309866b0bfa 0x158c11b823113ca)) (q (w 0x17842a685651af6 0x16742cb88d111a6 0x6ea3ebc58d03c6 0x1fd60a188970f26) (w 0xa040d980390a59 0x234c0ea8c910402 0x142c6854f0b1e 0xbf2296c8cb00ea)))) (q (q (q (w 0x14b44688ba505de 0x22b441088cb10fa 0x236400287d70fea 0x1b32296c1430006) (w 0x1e8c46946cd878e 0xf742cd859511a2 0x21f42c6848b0a5a 0xc46c80050fae)) (q (w 0xbcc65a452d8286 0x8043d1c2ef05ea 0x1d43fa88ad14fa 0x1f5c43e858d1042) (w 0x163c46988cb0a5a 0x50c00188d9000a 0x2c742a982b48ff3 0x154e3c787870d7e))) (q (q (w 0x51646989f30289 0xcd413c81cd0239 0x286430847fb8726 0x356c465826d08de) (w 0x1f3c0a2856d0ff6 0x17842ad87f5115a 0x1fe4468852d0b1a 0x1f5c43e882100ea)) (q (w 0x232c00188d9000a 0x13bc47341458286 0x69c1d68429085e 0x17842a685d30ac6) (w 0x166c2ca88d111a6 0x1f5c43e858d07ba 0x9b40a288dc84db 0x122c00188d9000a))))))))) (q (q (q (q (q (q (q (q (w 0x152c4a741458286 0x2854073860b046a 0x31c3ba83cf03ae 0x1d460486a501aa) (w 0x30a0ebc87d1042 0x153c0eb40c388ca 0x16342ce858f11a6 0x142cd88cb028a)) (q (w 0x75e0a1800311b2 0xfcc2ff8279045d 0x167443e814503ae 0x163c469859b1196) (w 0x50c00188d9000a 0x17fc232861083af 0x2e94335821b1666 0x1e5a136c5e115b6))) (q (q (w 0x17fc308861307d2 0x158c1cc826d07e6 0x232c469854d14c2 0x17842c685a10b2e) (w 0x2d241f681fc84db 0x9e446586130c36 0x234c1f983230b2a 0x1594318854d15b6)) (q (w 0x9b443e81a5049a 0x16340eb88d10bc2 0xc0a188d9000a 0xecc6564003828a) (w 0x9a43c3861b095a 0x2fc186872b0506 0x2194424852b0692 0x111c0c7817308de)))) (q (q (q (w 0x25ec51788a7106a 0x50e00184750916 0x1a043fe83c707f9 0x29044a341458cd6) (w 0x16c20a1c14303af 0x18a40a241fd8c7e 0xecc656861a828b 0x154c39584ad04d2)) (q (w 0x14ac1a480bf061a 0x11bc0b988651092 0x20d40c7897b088e 0x11d424581fd114e) (w 0x50e0eb81430006 0x2cda0ebc5ff0435 0x2e2c3ad424d8bfa 0x9b634686310cda))) (q (q (w 0x50e0a18a411205 0xfb62d585ad1205 0x50c1feca411255 0xfb4520414387da) (w 0x9cc0bb88108a5b 0xd2405f872b0a97 0x111c0b988651092 0x251c41a88a705fe)) (q (w 0xc29688a7031e 0x50e1f6814307fa 0x30ca1f6c06f0f3d 0x95c30943fd8bfa) (w 0x241a296c5ff084e 0x179c59b455389ca 0x16c656089068ab7 0x182e321897b0ca1))))) (q (q (q (q (w 0x182c2e18bd7104d 0x184e1158d6c8c17 0x20bc340c3430b26 0x164c45d46a5903e) (w 0x124c2948559051e 0xd0c3094529831e 0x23f434088b28eb7 0x5cc41e468191f6)) (q (w 0x94c2c980a30f2f 0x14a405f80c10d4a 0x1a2c34685d909f2 0x8fc4c88d6c8a53) (w 0x22e4138828f0686 0x18a43468529124a 0x182c34085c30ca6 0x16c40a1800308ea))) (q (q (w 0x164c11042718112 0x1cb42ec87b10443 0x14a60c782b50e62 0x7aa3cfc6010c21) (w 0x2f14396826f0d52 0x8ac06084ab055a 0x2314294828f037e 0x11d432886291282)) (q (w 0x164c0c788570006 0x260c49c892f0aa6 0x5ac352422b85fe 0xc45d879310c2) (w 0x1a943ad87968aa7 0x154c2c98529017e 0x4ea294c00308ea 0x1cd439c884513be)))) (q (q (q (w 0x20b42558d6d02e6 0x249445c828f0686 0x170c32986290a52 0x182c42b822b0d02) (w 0xbfc0a1800308ea 0x251c09dc08904e2 0x13f433181248457 0x196c25680ed077a)) (q (w 0x2194424852b061a 0xe3c41a844702e6 0xa0c4f887870722 0xc476893b08ea) (w 0x15ac2a48593031e 0x2044139872a824b 0x111c43281770692 0xbfc0c78003106a))) (q (q (w 0x50c49a822b024a 0x15ac09d88a71256 0x186a092c13b114e 0x331456d413b8462) (w 0x16dc2f086290c56 0x494115ca9f0287 0x35ec09d856484e3 0x1a2c2878631173e)) (q (w 0x4ee2dc85e10d1e 0xa0e6bd82310ac9 0x8cc19b82f31805 0x15345ed8adb0a32) (w 0xa0c31586310c72 0xbf4237861104b6 0xd9448185b90bc2 0xe3e09282710006)))))) (q (q (q (q (q (w 0x143c5cf879f0ff9 0x35ec3188bdb0a3e 0x178409d83350726 0x2a34432413b8b72) (w 0x212405f830d088e 0xc1c788c10276 0x9c44538903024a 0x494185888e824b)) (q (w 0x211c6b98844824b 0x9c65eb88388277 0x18a19ac6f5105d 0x1e1c12a84ad0a56) (w 0xee4030817f0eca 0xe2c58785ab066a 0xb0c23a859f029a 0x18e5c5821a80c3))) (q (q (w 0x20b20bfc6310cda 0x186138806117ae 0xf840a9805f0635 0x54e1dc89d707c6) (w 0x1242138ca410d49 0x18a4346825309f2 0x9c42748a2f0ca2 0x167c0a680bf0e7e)) (q (w 0x4ea129c4750006 0x20f209dc4f90a32 0x1a940b881730f26 0x18439f82530b56) (w 0xc2cf814d017e 0x19c4351417188ea 0x1d9412a8ccb1006 0xe2c0b882ff0fb6)))) (q (q (q (w 0x167c0a6806110ae 0x1e5a129c475024a 0x1ed435f82ad051e 0x18a434485d90fb2) (w 0x13a451786510276 0xe2c05f818f04e2 0x11d4001859f029a 0x54c0b988468277)) (q (w 0x94c09d85ab0d4a 0x95466587770f36 0x5c417f87db0eca 0x167c0a6838b017e) (w 0x215c001867108ea 0x217a09dc12500c2 0x1e4c416814d82d6 0x18409d88b9125e))) (q (q (w 0x2f5c40e4061824a 0x140c4a887c48277 0x34843dc80f701de 0x6441ae8af70086) (w 0x29c2a481bf0316 0x225455488a30432 0x2284533859f0276 0x11d403088a51132)) (q (w 0x18609283dd0ce2 0x158c2b289e519f9 0x16dc2f08adb0c62 0x1861158060814f) (w 0x149209dcbd71035 0x2aa444583b90e4a 0x4ec43d828f1036 0x49403088790006))))) (q (q (q (q (w 0x11d42b587a680c3 0x1fbc2fa8c9882a7 0x16342d18255126a 0x61c2b48565070e) (w 0x28143b3813d056a 0x1e0c3bc877f0d7e 0x212405f830d0926 0x1c8428c89470c46)) (q (w 0x2b6c4de863109f2 0xc476893b08ea 0x5c60a9892b0bc2 0x86603081731069) (w 0x1eba115c5a317f9 0x8ac49a85990772 0x61c0c4818d140a 0xa4c14887310ef2))) (q (q (w 0x1c8434284930c46 0x23b449d847509f2 0x54c49585e10006 0x1744ec425382e2) (w 0xa4c148857b1486 0x238c1dc87b90c46 0xe1c49a858d163a 0x8dc584822b0aca)) (q (w 0x18c43368337043a 0xd9423a825317b6 0x178400188ed1276 0x5c417f81531256) (w 0x8644538849017e 0x1860928061111e 0x49623185370a89 0x1a220a9c66d0bb5)))) (q (q (q (w 0x12ba0b8c5eb0a3e 0x54c347421994a2 0xcda0a9c3930d1a 0x7a453a421d85e6) (w 0xa3c11f41e98bda 0x1e1c311803e84a7 0xe2c23a894d0cee 0x54e28c8152807f)) (q (w 0xeea0c4c1890559 0xcc597425581ee 0x20e21a80828067 0x2a12138c4cd1a51) (w 0xa6c67042918996 0xab62628d808527 0x292218dc5ad0d99 0x191c5c5435d8b26))) (q (q (w 0xeee2d683fc871f 0x35ba1bdc37b1465 0x167c6c543bd8b2e 0x10d63248a0a87fb) (w 0x1a5a1bcc3791a59 0x16dc5f9449181ee 0x91e0e182468957 0xa82051c5930145)) (q (w 0x63c17142a18b5e 0x143e273862685c7 0x157c6118bd3075d 0x18b424f84310cb2) (w 0x18a4289868909b6 0x164465c4431954e 0x14961c58d828a3f 0x290c3bc81e71801))))))) (q (q (q (q (q (q (w 0x24bc4ea85d7181e 0x16641dc83dd08ea 0xe1c1d983ee8a53 0x2a7c31584aa8aa7) (w 0x16c41ee85290957 0x14a624589391126 0x157e23a89590bad 0x14a22edc3411ad5)) (q (w 0x146458f45299552 0x142c2a245ed8666 0x170c3af46278a62 0x14ac66e8a768c73) (w 0x6fc0b5885b01ea 0xc20a8aa911fa 0x14a43058639104e 0x29a4521430b8616))) (q (q (w 0x79c2af460b87ba 0x290a32dc475181e 0xcd41c5865b0772 0x122c2558aa9105a) (w 0x2c3c2c683dd08ea 0x196c305466397ae 0x11d424584ab0dc6 0x22ec1dc858d07ba)) (q (w 0x2f7c274863f0cb2 0x289a305c663103e 0x1ac42ae862303ce 0x17435b8407083a) (w 0x167c1c58a4307c2 0x1ec43b387830e76 0x157a02ec5d70efe 0x79e417882d037e)))) (q (q (q (w 0x2c2a20ec36d0005 0x157e4a584af02d6 0x5dc02e83b91019 0x9cc2af85230a4e) (w 0xbac1168b85083a 0x1d3439d89550f62 0x175c3c187790efe 0xd0c16184750716)) (q (w 0x53202ec2ff0006 0xaa40df83b90bb6 0x2dd432c858d00ba 0x11d40f38bdf09d2) (w 0x182c55480031032 0x1761ee848b0956 0x4ee02e813b10f5 0x8a41758d41032d))) (q (q (w 0x1e0c00d86b10e76 0x175c60785491486 0x11d424883b90716 0x6c25588888037) (w 0x206c27486590b1a 0x4ec1a18aa91116 0xc2c1ee805d10fe 0x122c03082a70a52)) (q (w 0x23fc012401b8006 0x1d5a02ec58d0b92 0x4ee346868f0cda 0x1d3c00d414d8726) (w 0x17342e886c2832f 0x2e1401241e7804a 0x58c2c880248453 0x6c0cb80031282))))) (q (q (q (q (w 0x122c255892e82c7 0x58e0b1819707ba 0x79a113c591044d 0x79e23a858d0b7e) (w 0x22e2113c003044e 0xf7424584ab19ca 0x339445e4227844e 0x89e0018227004a)) (q (w 0x205412185190299 0x654077823f0392 0x1d5452a822d051e 0x1cec35f8955103a) (w 0x16443c187791516 0x79c0f184750bae 0x53611388190006 0x1e040ac84f912cd))) (q (q (w 0xabc471872f070e 0x20b414780a705fe 0xf7423a848b103a 0x2a2c4188025029a) (w 0x65c0f38163044e 0x20ba0a6c0030036 0x1dfc3d882290b22 0xc23a838b0bae)) (q (w 0xbb4545841f105a 0x65c1ee81e7029a 0x6e24580030036 0x53648385bd125d) (w 0x58e50286a905c5 0x18420cac74506d9 0x333409286010d0e 0x209a0cbc46f0c4e)))) (q (q (q (w 0x14c424641c98202 0x89e00d883483cf 0x3a45fd422982d6 0x11d42eb836b0ef2) (w 0x18411388c105d2 0x8a443289470a56 0x114c48e422d8036 0xa8669a8cc90542)) (q (w 0xa8449a87611295 0x11d425482051206 0x18411388c10a56 0x251c3c9822d1256) (w 0x6c453822910ca 0xecc03483f68453 0x31c06a84ad11de 0x3a43bc88e912aa))) (q (q (w 0x8b623a8ab50926 0x266425685530929 0xdb43a2874712aa 0x5dc17f881104e6) (w 0x11d411684f9163e 0x139c23782290006 0x8b6102801b111e 0x1ad433384171a3d)) (q (w 0x1f0c1f883870762 0x23bc1d986a700d2 0x31c06a84ad101e 0x1dfc47489550f62) (w 0x3a407680f30ef2 0x11d42458ab50926 0x361a076c54f11da 0x254469984af101e)))))) (q (q (q (q (q (w 0xdb43a2874712aa 0x5dc17f881104e6 0x140c27e8b1f080e 0x152436f80ed09f2) (w 0x8b42c685ad126a 0x14ac1a48205111e 0x139c223884910ca 0x19c42a7822701a2)) (q (w 0xc476893b08ea 0x6c460829b128e 0x2982068c46f0452 0x2e9456d821b0c62) (w 0x16e4308825b07e6 0x34449582fd0bc2 0x346114801b08de 0xb7458b80c70ef9))) (q (q (w 0x23c32383f305be 0x12bc4a580e9126a 0x20d43b5808f8536 0x11d42eb877912aa) (w 0x251c114800306ca 0x6c06889031182 0xae40d487e481db 0x2bca116c29b15b6)) (q (w 0x119c3008617072a 0x142c1d687fd0ad2 0x1f943158bdb0a2e 0xfcc19183310f12) (w 0x89c1498881045a 0x344076892b0bc2 0x6c46082290916 0x11241378aa281a3)))) (q (q (q (w 0x306434c81b706da 0x2004695815702b6 0x140c3a6873b0dde 0x2ad430f878f149e) (w 0x14ac07a8507095e 0x5cc424844710ca 0x23b449d8475111e 0x251c00180d10686)) (q (w 0x812076c01b044e 0x6c07689470ed6 0x118c00640ed844e 0x17fc1f9426f88d2) (w 0xeb423689e50c22 0x153411585630356 0x1de2150c5e10b46 0x12ba171c7831b1a))) (q (q (w 0x1de44aa82270de6 0x240c23a85d701a2 0x89c3b5801b01da 0x482174c01b128e) (w 0x3bc24a849309fa 0x124436f878d05c6 0x24d41dc8599037e 0x3104150888f1092)) (q (w 0x122c174892b0b0a 0xd0c114893b08ea 0x240c4a3800301a2 0x6e00d822701da) (w 0x24aa068cbaf0af5 0x2822076c5850dee 0x26ac25a42278b72 0xfc413983b306da))))) (q (q (q (q (w 0xbfc0bb80391022 0x1bc06a8b17057a 0x2122114c29b111e 0x177c28742e9861a) (w 0xc8c10942eb827e 0xb9632182e48617 0xcd417280431059 0xc7456a82d9036a)) (q (w 0x6bc074821b022a 0x28fc0cd830b06c6 0x11d425486430536 0x10e030801b016e) (w 0x2d84336823b0265 0x285c19987bb0d1e 0x10c40f41338a32 0x6bc0b581168087))) (q (q (w 0x1fdc15e8363023e 0x13a45eb86550c5e 0x13e42ec86c885cb 0xe2c346868b0f52) (w 0xcce341852c8617 0x2e0219ac5410d19 0x29943bf87b10a82 0x340d7436b8716)) (q (w 0x1a3c65f84390bce 0xafc1b584f90272 0x215c19a86350cd6 0x20544188ac30586) (w 0x4cc0fe8827105a 0x35c43334335816e 0x199a1b5c623052a 0x39c2a383b3197a)))) (q (q (q (w 0xdac16581b5084e 0x1e0c3bf873b0ece 0x90c1c5859f14ca 0x5b4518436b8bfe) (w 0x4e41da85270e32 0x1acc19a83f306d6 0xb0c42b847501ee 0x16ac31f80030686)) (q (w 0x20b41c5859f1062 0x209c40a80b9017a 0x2dc172813303fa 0x2b4c25840f78952) (w 0x1cd43c3863105a2 0xc2e23a87a90616 0x11d436386b306d5 0x1b3a19ac2c310ae))) (q (q (w 0x18c4199436b80b2 0xdac09c8527007e 0x3dc18583f3066a 0x167c1c580bd0172) (w 0x16ac418882d102a 0xd0c161885708ea 0x7f4413863f0006 0x2dc09984a905ca)) (q (w 0x14ac07a8afa807f 0x7f4413803f102e 0xb9440d80030686 0xfe05b81330952) (w 0x1a2c0c385d91895 0x3de3178629057e 0x9cc07b819707e5 0x18a404f816d100a)))))))) (q (q (q (q (q (q (w 0x34aa04fc5c30ca2 0x3de29580f50432 0x25ec07b809f102d 0x1b7c09c8525104e) (w 0x164c2a481bf0922 0x20c44168815105e 0x20e41a1881b007e 0xb9402182c310ae)) (q (w 0x2dc23a84a90266 0xfe03080030036 0x2ba2021cc93103d 0x209a04fc1bf0b32) (w 0xf742554139974e 0x4e601f848b0272 0xfc09c84eb0955 0x794455403f8916))) (q (q (w 0x5b605f88468273 0x65e44b80bf107d 0x18400d80b70265 0x7f601f84468267) (w 0x254435c85491269 0x1e1c31486471332 0x3d4460808f0336 0x14ac1a486eb01d2)) (q (w 0x167c1c581fd10ca 0x223c05b847512f2 0x20d442480611256 0xc1b2801b0266) (w 0x8a2047c03f128e 0xd8c47481af01d2 0xdb210cc29b057a 0x1ab43a687130622)))) (q (q (q (w 0x12bc0de81b70f1e 0x141c07a80f7052a 0x14ac1a482191182 0x111c237854b10ca) (w 0x24ec05b84751206 0x20d4030888f11da 0x4cc42480b9017a 0xfc4a380030036)) (q (w 0x1fdc08f4219811e 0x3a407a88c10536 0x219429583490dd6 0x2dc047821902d6) (w 0x20d442480611256 0x251c001801b0266 0x4dc0ab408f807e 0x1ce44ab86ed0e8a))) (q (q (w 0x12d404683788267 0x1ba44aa881102b6 0xc441b6874502ee 0x6dc14a86ad0e26) (w 0x34ac45881bd037e 0x23b449d854b0266 0xd5407a852b111e 0x4ce01f8834811b)) (q (w 0x1e2c39d87bd1695 0xfcc11641378f1e 0x2304308888104b6 0x16e417e882508de) (w 0x21242f08903011a 0x185a046c9471882 0x2f6c134871d08ce 0x220417f87e506da))))) (q (q (q (q (w 0xa6c14983630576 0x6fc07b41578bc2 0x2a642f881571182 0x293c3a687bd1002) (w 0xee44a5878f0f16 0xf7415089350b32 0x251c2958349011a 0x310442480bd0172)) (q (w 0x6c05b84750916 0x2194099808f111e 0xc030803f03fa 0x20e43c98816807f) (w 0x207c40e820f02ca 0x20c4012858d161e 0x197c00d803f0006 0x2a2c0e44061807e))) (q (q (w 0x17601f800300ba 0x20b42c888310049 0xbb40018a8b105e 0x18420f81010916) (w 0x1ee2046c05d007e 0x249c28f838b176a 0x163401285cf1262 0xbb420f805d011a)) (q (w 0x18424580030202 0x7341004025807e 0x2d1419183f305de 0x942b5801a80bb) (w 0xbaa030c025114e 0x5ac4bd807500ba 0xf0a02ec5851206 0x3b436c88c101d2)))) (q (q (q (w 0x164449a838b128e 0x122c05b858d00ba 0x24ac49d81a10952 0x6c41a803f0b0a) (w 0x220a00dc02500c2 0x166c44440258fda 0x24e2012c7ed004a 0x1f4a01fc8930b2e)) (q (w 0x16843ce405d8d3e 0x142c682831126 0x1862f0854d0036 0x18a433583bb166d) (w 0xfa421483ac811b 0xc02e8004811f 0x186030805d8036 0x1844344850b0499))) (q (q (w 0xa841cc846f011a 0xfc2a680610ac6 0x6c002858d0916 0x8aa01fc05d0bc2) (w 0xfa02ec54d1986 0xfe00d80030d3e 0xd12030c2051071 0x143c2a283c70736)) (q (w 0x20e42738245027e 0xaac1f380610a42 0x122c2548add08de 0x18600d803f000a) (w 0x184046c573125d 0xc34f801b000a 0x146427740618036 0x11bc3a140b98bc2)))))) (q (q (q (w 0x142c28b83ad09ea 0x158c0d380b90cfa 0x1634245854d0456 0x6c0018365000a) (w 0x2e603085e1007e 0x9e450c82451071 0x241c23782fd0c22 0x2e449c85950bc2)) (q (w 0x142c6803f00c2 0x6c001869f0036 0x2e6161841880c3 0x2f6416858f105d) (w 0x5fc18e8a1702f9 0x2b7423782c7143a 0x163432381d5196a 0x6c0018365000a))) (w 0x234030829b007e 0xf0c05c801b000a 0xfc00d8005011a 0xb980c2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139094060081216),(2,66527433515093),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,83572682702980),(13,139096274690133),(15,119860794826878),(16,876608),(17,15237452002731508555814),(18,1026930677478531177),(19,792726454290980997),(25,108313439338637),(30,9076622340864584360083),(31,139099495915605),(33,136904566833206),(46,71335183686970743228629160),(48,139100301221973),(49,74357498236005666696650924),(61,1581086),(62,386578382959305066761281567924922548912145),(63,1035947774888738918),(65,130302598054029),(68,136901277843508),(69,257522056684620191652565516308),(70,1035953267077488745),(71,954878033323925636),(72,13245226163519336554518),(75,4219251282054889266484086431613062),(76,93096623194273017586163732),(79,255041945254959779763485745174),(80,609136625549358419929361334407),(81,32644797613767974375989252),(83,9335174023512558469308),(85,896324638145159302),(92,9335079422625843961941),(94,1035953268822319209),(97,1044962121036144816),(104,11474343244840013709350),(105,9335025395928627650713),(109,8449599696438547423365),(110,139102516584605),(114,954862087519273109),(115,1071984270166769830),(124,1135026966690889852),(138,963857191877664901),(139,963870386419851397),(142,54408155911284314405404804),(144,262470492295739760873408970758),(146,990910679170490527),(147,9335097462319430082761),(155,103669226418631032005124134),(156,810733703290069013),(157,139102986404014),(158,11363433064927097757716),(160,16912466041),(161,9335174033409303806120),(162,42041926865598377950549786048836632696),(163,9334908288592877379738),(166,1121524408776425544),(168,7969916788280344510597),(169,139103590269085),(172,1139536614571671721),(177,8621046651157975999391358970568708),(180,7121132332469946081303),(182,8486204891529061244949),(184,1139548160047816861),(191,76473819464163364680687788),(192,981897982156128310),(193,20871848040),(194,9187523500931043066009),(196,11363464594523139973161),(202,1855518784765788208),(203,7084360458005006254101),(204,10773348923201055662084),(205,1107986125795016852),(221,12885426206),(227,7261830578286269596025549368918022),(229,16711753881),(231,136352327770232),(235,131407143190700),(242,702630816807034901),(243,1117015316825890936),(244,9335097462319832858797),(259,16711491656),(260,1031427681043259561),(261,15301640256),(262,125357278396446),(263,810733705034899477),(265,1026924081684324520),(266,1139536613699035293),(269,12483674284),(270,7084410015749225414812),(271,981897982156013608),(272,13134568225872583925796),(274,9335047910626820530345),(275,1139541562978074825),(277,129757876101284),(279,130855374028969),(282,1139531664621707438),(287,11363577191111095369757),(290,110514207531161),(291,108210298305266000844955695),(293,13208337187768711503919),(294,1076487319165960318),(296,1396146124410445839),(297,11363577191111229612061),(298,26297162171439285639913479),(309,108202919607636518030991401),(310,76473634933671682308014263),(311,119860794826885),(312,127008291610825),(314,13134550211474074664996),(319,106115355779241),(328,999917329071923353),(329,1031424932129742981),(332,98966315147316),(336,9335092958719265800373),(340,136904834859108),(342,139102651064453),(344,1121501870599700534),(354,129755862401193),(355,110512261349521),(361,21103725755664602793293956060455157782),(363,1139536613296578748),(367,9076662876011016405140),(369,103064763508823717417771046),(371,129757876101316),(372,9150287688076867641397),(373,42041460290942379386398030516779729049),(375,12483698857),(376,126035017979635242799349786),(382,139103590490288),(384,11474257655553352679453),(385,7379382259649973657732),(387,106115086336030),(388,10268180508),(396,2535603289261842429467073706270749),(397,127007486189734),(399,106115557138606),(402,74357498236005666696560806),(404,138551351042169),(412,1441256888481579056),(413,574473699433001609407595872390),(414,86871686774814),(415,689120020609605717),(429,106115691372716),(430,13134545706772720951337),(431,9335119960524209971369),(432,1139516820879220905),(436,2535558723118196651330077731618838),(445,32039670540121858879045636),(446,1040435979809554582),(447,108311694327940),(448,109411205955716),(449,116008275722372),(450,124804368744580),(455,1044962122311065775),(457,139100905914525),(464,8560320698774204096645),(469,1026937276964864197),(470,954875284611965060),(471,1026932878649892996),(472,1026937276964839556),(477,1108012517094449353),(478,89464975227449398050234376),(480,212949263467218831024366600196),(491,963883583378350214),(492,1035941177416278150),(493,1035945575865442438),(498,139101174472878),(502,9150490368207477612664),(505,139100905971886),(509,12953387048),(510,107598198429891477224464425),(511,1139548157161939118),(512,8412697195593711812805),(513,12953534641),(514,8043748802220925706372),(517,112709740839044),(519,113809252466820),(521,120406322233476),(522,136901412061238),(528,1031442525657964679),(529,9335097462319832473769),(531,9076843046387410395302),(536,16980582613),(538,8191327264456335212694),(541,9335165015762272690344),(542,10201071646),(543,13208337187768711651407),(544,569517707961677439213285941417),(545,12953501750),(546,1139548159443722414),(551,1062977070844739758),(559,93096623194259816534417428),(560,10671554624),(575,11363649242107861958661),(597,1139547610292060360),(601,45640750174646680762785830),(605,999917878962077846),(608,118211393167510),(612,16711868629),(617,16711868617),(619,16711868569),(630,1139531664957284500),(632,119860794826887),(633,968378385771675798),(634,981897982156251301),(637,119688268305299409180672066),(653,9335025395928628043977),(654,1035937876733272169),(655,13208364209366677250121),(658,31133566511758590756855849),(680,76473819464163364680597673),(682,71939646596761015184359593),(684,103064911087296948547690516),(685,1139541012484046974),(688,1049450876786745509),(699,1062963875161702575),(708,13208364209366676987945),(722,9335079441322038698152),(728,16711139400),(729,16644579448),(745,1139536614974103716),(746,11363649245956354228265),(747,12544240880419607224340),(750,31133566412661804285370376),(758,1139536062198382749),(763,995412079304810628),(764,574473093752453557095543177385),(765,1648386740299874350),(770,131407076245678),(777,257522661737839316826474324009),(782,905316444841123975),(787,1139531116745195679),(796,136902687522888),(811,136905708331224),(815,16711491737),(816,1697890048424574996),(820,7221305374369186113958928139608086),(823,9076816018191838306482),(825,16643981376),(826,59156893421050835694568873673198174228),(828,1112516666678870180),(831,1121522213444722836),(840,70126147164364328548991125),(842,74659729681894429093699748),(851,1751936540138848260),(852,3481897),(853,7261716711681375559422779744510025),(854,1787965337157812228),(855,89767428043307229095829545),(857,1823994134176776196),(861,15385052987366054699085),(862,3514653),(863,3547445),(864,106115489980583),(866,76473708666588286795718776),(869,10268532800),(872,1751958533056086060),(873,69218825511269061470003365),(875,9076694401208206639236),(878,9297848145814540156980),(880,136347831435329),(882,689132665060360244),(883,3547421),(887,3547423),(892,10201538625),(893,1035927981732978822),(894,3252519),(895,1121531562515169449),(896,1135043454063018049),(897,1040442026653769897),(900,1337604827618181168),(901,26297162157928486757777430),(902,3547433),(903,128452426897000134244352014),(904,1062977069167222960),(905,1783483730447679532),(906,10201571393),(907,1819512527466643500),(909,100063947268150),(910,1139547059999326328),(911,14942340130748496445506),(913,11437373174605322559519),(916,2531625),(917,19647332235247981995261972),(921,13909259409475521249300),(925,3547447),(926,1878068121400131634),(928,574473093641755076055350427813),(932,11474298200046573240342),(934,3547457),(936,702645113142878293),(937,1139532214645030940),(938,11437553318590417379350),(940,12953255964),(942,138548666687609),(945,626467483794048822777889587368),(948,810742502202318997),(950,1139536614571450532),(951,14610298737421724516418),(952,1026940575633997924),(953,981901280825409620),(954,864771401797632064),(957,626468995062080380993931813032),(960,3514709),(962,1108016912255041711),(964,1107986125795221654),(968,1134987379439861884),(970,80273342496894),(972,963850593599782998),(975,1062977069368598703),(976,819735405523927094),(977,8523247043000579465382),(978,1139531116745236680),(982,1139531664621674661),(984,3481957),(987,136904701681880),(990,3481959),(995,1139536612759666865),(996,1139542112867983549),(997,70126220897281483329577113),(1000,1139536612759625909),(1001,1026913082473914473),(1002,26296534901074886576562205),(1003,76471642451064060195110953),(1004,107598382910851808959569961),(1005,126034354072493372836585513),(1006,127007083143303),(1009,3088705),(1016,8449581680390435315848),(1017,125908377215112),(1022,1117012568181407864),(1023,128150822743997068924469279),(1031,107598235323386772274356229),(1036,67),(1041,1031445275377049801),(1042,125907571515525),(1049,1035941177416278183),(1067,1491011),(1068,711649014467035166),(1077,1108012515215138985),(1078,589329584920792349826102902918),(1079,16712007893),(1081,136904768659609),(1082,1031441426146336915),(1111,1040449724912705683),(1112,11437373174605322534943),(1119,17613609726801645310645872814238875652),(1123,13208413748962578186278),(1124,8560329705973257527462),(1131,139104060186781),(1143,1116972980930379896),(1159,549710667369995835210221011076),(1185,119989097627488584571437060),(1189,12618036868861838114889),(1192,3416421),(1193,869294245831483545),(1194,3383639),(1195,3383607),(1199,1540282755446104086),(1200,9335115471769868869780),(1201,1396149973036736534),(1204,206716307021865),(1206,7969952822025367224453),(1207,7969952822025367494789),(1209,139104798736604),(1210,138546787123230),(1211,13208364209916567396422),(1213,14563606600),(1214,990909030104211609),(1216,1391648023146627120),(1218,122060556402889),(1223,2941271),(1224,2548021),(1225,2287643992259098345492),(1226,136903694819497),(1227,107598235323379625314820132),(1228,3416405),(1230,8707894651363880632489),(1232,1108003719927292057),(1233,972894631594926281),(1239,2629943),(1241,135802303979668),(1243,1387138925356941332),(1244,136905774579798),(1245,136904768684215),(1246,139103590645948),(1247,262470492037476332793191841836),(1248,2040023),(1249,972887478728573000),(1250,968374537145360519),(1251,16711876791),(1252,106115624304809),(1253,968384434159108228),(1254,1139548159443738805),(1255,1139528917520392345),(1258,1026930674659663941),(1261,9335025395928627650708),(1263,3416373),(1264,139102986543292),(1265,139101979811997),(1266,139101979844796),(1268,25692699239112873404039188),(1270,977365239832690760),(1271,2924885),(1272,257522057164249056065618214932),(1274,74357498236005667501957255),(1275,855784546259771542),(1277,117658012532800),(1278,139102986403949),(1280,100059920719903),(1281,972895730300870806),(1282,3383655),(1283,2941285),(1284,1139541563179573456),(1286,13171443699621292458022),(1287,139102919516314),(1288,1139532766012637389),(1289,1531270607113969684),(1292,131407076188334),(1294,1139538263033618601),(1295,2287643992258964013076),(1298,9076770979996205965510),(1299,11437553318590417354790),(1300,8560320698775009566884),(1301,136905708183753),(1302,1387154318989631508),(1306,886458763938104537795170590758),(1308,9076667379610442629270),(1309,1387141674270367780),(1314,1396149973036736550),(1317,13134568226422340083780),(1318,9224412492627606724791),(1319,3514711),(1321,959366238378991749),(1323,8412616123095850721344),(1324,1044961022799618244),(1326,136904768676053),(1327,1400671166997774358),(1328,9335097462319832539309),(1329,3514697),(1335,1139538264443338916),(1336,31133566403654604560826376),(1337,15827729801442027421718),(1340,8560320698775009263749),(1343,1121531562716471449),(1344,16711999641),(1348,215426352397781691466688806934),(1349,16712007833),(1350,26296534923593984560586772),(1352,972895731307806868),(1356,7748766872050519959116362566647870),(1357,124825649627337670324174870),(1360,12544348966810663952413),(1361,2150128559605231334346751075393563),(1363,16712122581),(1364,2040039),(1365,105565935476894),(1366,1108005919353659590),(1367,972895730301067411),(1368,1108003719927611542),(1376,2040009),(1377,16711999704),(1379,8781695141208258961583),(1382,139104999022653),(1383,102768029566521018336034884),(1387,103366240837765),(1389,139105000005820),(1390,1026930674659958889),(1391,7969952822025031950489),(1392,124807187701924),(1394,41211057931422660685249863994376003623),(1395,986407080079966358),(1397,1031423832416747653),(1399,1044953874296258756),(1400,1040435979809628310),(1403,13208332683068834390054),(1404,138546787590209),(1406,954848893111279751),(1407,1139529467276443796),(1409,9076870068535266418886),(1410,9297978755151536250903),(1411,1130533264211607716),(1412,9335115476717939490980),(1414,9187528004530670469273),(1415,16712007863),(1416,16912425025),(1417,122060556402895),(1418,990909030103941189),(1419,103366241173637),(1420,995412079304810661),(1421,1032498818955718821412696924228),(1422,15384967400829514850324),(1424,9261373529272213880982),(1425,8412688192242479177875),(1427,1531305792627163204),(1430,139102986404027),(1432,108202698242201285109932073),(1433,981897982156210240),(1435,119860593524862),(1436,990910679573217301),(1437,1040450274668888260),(1439,10921215642751927107592),(1440,1040453574143418569),(1442,103366375415956),(1443,1603340298196131876),(1444,1139542110049312935),(1447,13208337187768711176199),(1450,4464580495730872451108),(1451,10268688414),(1453,13134568226422474448964),(1457,9335043399330074755220),(1460,8781695141208057897161),(1464,108312969494662),(1465,74357461157846294518423702),(1466,9335165015761937146024),(1467,76472970796820940031697064),(1468,10920940888539839766533),(1469,1040449725718405270),(1473,19932323944),(1478,981902380337037398),(1479,869298094457880751),(1480,7969961829224622252167),(1482,1531274456948449348),(1483,138001327235236),(1484,13208332683068297371689),(1486,70126220906306276918108296),(1487,1117012568382709880),(1488,68916741670855888258367620),(1489,1035953266741813289),(1490,139103590383803),(1491,16711983305),(1495,2941239),(1496,1616826354777866278),(1499,138000857333908),(1501,8560262142083443769477),(1502,574473094970082798742581878982),(1503,7969952822025031950483),(1504,767589927709886204974876516390),(1505,8191327264457543311495),(1507,1067478469435760772),(1509,11437445232199360462895),(1510,11437445226701466550279),(1512,9076653868811560542377),(1513,16711852233),(1514,139104999956668),(1515,16711606425),(1516,1139529467276329108),(1517,139105000005852),(1518,139103590645979),(1519,16712122521),(1520,963885232645791878),(1521,99135754586077220420763656),(1522,74357129233564152391721113),(1523,139102986404013),(1524,7785431306752970793092),(1525,16711983320),(1526,12617996332616766644255),(1527,36573843348953219870400532),(1528,1049447026616762533),(1530,68916630855267512113897604),(1531,8412530547011919970436),(1532,1044961022799421613),(1535,9076770979996407218326),(1538,37480722203628425615786021),(1539,139104932896988),(1540,127005338443912),(1541,257522057164172478927826354196),(1544,1031445275242807497),(1545,16711852215),(1546,139104060350652),(1547,129757942980784),(1550,12544240884268099248148),(1551,990910679707410633),(1552,1387141674270367764),(1553,990910679573217413),(1556,1535760461839351828),(1559,122060556394697),(1560,8117540287063193264261),(1564,8523368657784919343254),(1565,27918278760),(1566,70126147096801536703266948),(1569,1139548159443738781),(1570,8449581680390569533588),(1571,8560329700476840386693),(1574,2924853),(1575,9187451443338011680916),(1576,9076770979996205965462),(1578,1400686560898859058),(1579,972894631594926228),(1580,136905708183705),(1581,15385134050509878386741),(1582,972894631259308180),(1583,9076798002144061571207),(1584,8191327264457945694343),(1585,16712007895),(1586,1139541011276013700),(1588,1139528917520589001),(1589,8560262141533687939208),(1590,1139527816330813588),(1591,206716306792489),(1592,76473782453540939986329746),(1593,1130525566757953671),(1594,120960709157065),(1596,8449599694788474871961),(1597,968373436022988947),(1598,990910679572709523),(1599,8191327264457945718919),(1600,972895730904801415),(1601,609133602681357536394053042308),(1602,9335115471769868869828),(1603,16711876777),(1605,1062977069301235887),(1606,9150634525732254580777),(1607,9076798003793396162710),(1609,16711983287),(1610,139104999022685),(1613,1139529467276443844),(1615,959366238378950809),(1617,136903493345433),(1618,136905708314840),(1619,11806208975238779445265),(1622,586853704731496090487578239174),(1625,9334921796642577686697),(1626,1040435979809603750),(1631,139102986346669),(1638,119860593524888),(1640,103374594981762692249214998),(1642,999917328065290393),(1645,1031442526463664276),(1647,136905774579814),(1652,107598235323386772274618404),(1653,20737630312),(1654,122060556378313),(1656,13135149190774271000612),(1661,10268688448),(1662,954875284611965093),(1663,139103791849648),(1664,139102651064468),(1665,8560113501852780404871),(1666,8523368650087532626056),(1667,968358042658701438),(1672,1032256),(1673,1396163716931960851),(1676,981897982155661433),(1677,869287647956467848),(1680,215421516141055859897210675204),(1681,139102651064516),(1682,1032535084037082625523725967380),(1683,999917878961578119),(1685,11437553330685045162015),(1687,262463237744553761983627837444),(1688,136904768159798),(1691,8412679160296561352741),(1694,1071984268623061157),(1699,113945317250806005604073494),(1700,999917878961954963),(1703,11363649242107862130708),(1704,1044931881915957381),(1705,139104060407987),(1709,864795044384989340),(1710,8560329705974398263431),(1712,990909029500002437),(1714,89464348029142593159110664),(1716,9076766458802244731033),(1718,11437445230550093045801),(1724,954875284611965077),(1732,2150190453584401461496005454520324),(1740,92367097438248),(1746,105561505865792),(1747,9335079442971306139816),(1749,626461740068109465145184551058),(1756,138546921807937),(1764,1139536613296603300),(1765,93091014645392451370721300),(1766,1581182),(1768,105565196853300),(1769,106114952101918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b61f98b2d0435 0x6c001869f0171 0x166c2c788fc8173 0x23ec2ca892481ef) (w 0x1be400140f781ee 0xf1c12241018036 0x142c28b8add166e 0x40401f801b000a)) (q (w 0x18640338be08267 0x17fc6048555045e 0x32fc076821704f2 0x142c684a90266) (w 0x18401f81010036 0xe00d80030d3e 0x4ce273816b05d5 0x404099800301ed))) (q (q (w 0x1424584a90172 0xe12001c03f0036 0x8940088013001a 0x142c28b863115b6) (w 0xc0d2876d0ba6 0x1a32001c03f00c2 0x19c1bf401b8c62 0x277c4a88674807f)) (q (w 0x277c6924061831e 0x40633586888173 0x168c2f0805d1379 0x32c24289da80bb) (w 0x4fe01a84a68267 0x2e20abc3a914f2 0x145c3b940b98b3a 0x169c514415b8a16)))) (q (q (q (w 0xe8c2b441a18a9a 0x8ec0d941bd8bd6 0x86a0e4c1fb1aa2 0x146c3fe41fd84b2) (w 0x2e7a102c6330cd6 0x1c461183f90906 0xc4c38b4219873e 0x10a41d74225860a)) (q (w 0x8b619084028453 0xe8c008801306fd 0xe0c25242838752 0x4400684010026) (w 0x1a9c36a80c48557 0x14ac42a40c59032 0x1f2a172c17911ba 0x16bc0ea826d0f46))) (q (q (w 0x2c52136c6470a26 0xbae03087db016e 0xad2176c3af1935 0xa3c2ea430b8e52) (w 0x1a1c1b985768623 0x2c3432c431d87ca 0x1434241849e8667 0x474064803e866b)) (q (w 0xfe24f8c230942 0x12bc15784731671 0x297c458434592be 0x33421b1c28f01ea) (w 0x1fac3ef873b12aa 0x351c327436b8c9e 0x6760ce82b886f3 0xe562f482330c2d))))) (q (q (q (q (w 0x12921d4c0f5102d 0x34008838301c2 0xed62f582830026 0x1c3435f8b791a9d) (w 0x63c05182210f6a 0x28e0df828f0b26 0xb6416d81b50965 0x28c56685d48787)) (q (w 0xd9c2ea43e7851e 0xa3c39d86bf1ada 0xfa62718c8686cf 0x2f6c0ac866b0505) (w 0xb3c31080d0880f 0x138c19940d18e16 0x12941c387d88667 0x1a2220cc6330bb2))) (q (q (w 0x1754319862319e2 0x63c4a8851305d6 0x305420c868c85d7 0x18405b82eb05fe) (w 0x30ea175c9510a26 0x1afc175406180c2 0xad220cc7eb0fc2 0x176405b87d9189a)) (q (w 0xcd43448aff070e 0x63c289866b0906 0x106620c864e866b 0x20d40bc882d0b3a) (w 0x207220ec17907f6 0x26220ec41d02f2 0x129204cc4a5016e 0x15da20fc5690ed2)))) (q (q (q (w 0x10a619083e50806 0x19ac20f828308ce 0x1a2419686310c66 0x10742f08513182a) (w 0x60e0c18a44883b 0x1f4c4498419125d 0x23443eb8418888f 0x111c34f841990fa)) (q (w 0x112620e8dd1083a 0xcd4246c4dd1069 0x13c0548384866b 0xbd41be8cb5149a) (w 0x2a3419b821d1182 0x189c05b814b10ca 0x13642378aff1846 0x167c2c98903126a))) (q (q (w 0xbfc2898483066a 0x229c20e88d9111e 0xbaa17ac5e90d06 0xd2465342eb93be) (w 0x5ac0bb88651022 0xbac3a38835066b 0xdf6453888f05fe 0x26c145438591b2)) (q (w 0xf1c06183f704ae 0x240c49a84d90636 0xe142c6859f0b26 0x17a417a87fd08ce) (w 0x30e447841d0bce 0x251c46c837d1255 0x13641dd820485eb 0x167c2c98903126a)))))) (q (q (q (q (q (w 0x1a24314863105ea 0x223c49589470186 0x30e289841d0892 0x225a17ac4471155) (w 0xbd617a869f0832 0x137406982e90669 0x34e4478747106a 0x167c49a81451205)) (q (w 0x254417582210b1a 0x23644a3818f01a6 0xbd444788a71256 0x1a342ec85e70c66) (w 0x144c20e80c3182a 0x20e40bb88128187 0x2641c383e300be 0x1fac3f486bf14c6))) (q (q (w 0x24e448383b90c9e 0x17428e88ab1126 0x144c5ed86331822 0x20840bb880681a7) (w 0x2641c383e300be 0x1fac3f486bf14c6 0x234c46583b90c9e 0x34c34f889710fa)) (q (w 0x18cc608805d0a3a 0x35b204cc51317b6 0xd24460836d135e 0x95c12c886505b2) (w 0x119c30b816504d2 0x107c10d82830c02 0x229c44782ff066e 0x12342a240d391b2)))) (q (q (q (w 0x119c1ca8457028b 0x34c11b81bd0ffa 0x19ac04c8947126a 0x18a431886330cda) (w 0x2f6c4de805d1aa6 0x107428980c30bc2 0x2660df8af680bb 0x14ac07a835506d5)) (q (w 0x369a069c07b0187 0x5bc42c42598a26 0xba6008800d0026 0x19a212cc25900b9) (w 0x1d343a287b512ae 0x9cc07a834106da 0x24bc3e9881310d2 0xe1c17f85d911ba))) (q (q (w 0x31b44b0817702d6 0x144c06c84dd17b2 0x2152175c8931072 0x20842ce816b0186) (w 0xbac34f887d11a2 0x327a175c25900ba 0xc6e5fa82f58072 0x25f45ec863b118a)) (q (w 0x20e428980d909ba 0x2fd417a8bd88683 0x22b406c84dd0536 0xbac1a0869f1042) (w 0x2b92175c25900ba 0xbd607a82d1036a 0x114417a831b1181 0x119c30089570a8a))))) (q (q (q (q (w 0xd2419a87fd0e8a 0x120c17f85e7128e 0x2194316863b0c6e 0x25f4636896117b2) (w 0x223c06c84dd02d6 0xbd62898cbf01da 0x9f403280930139 0xcc28d81e702fa)) (q (w 0x33b42378513093e 0x20d2019c51309b2 0x96417588d905ea 0x2fc415e406580ba) (w 0xa0c23386010c22 0x20e2049c633094a 0x2f6c319825992fa 0x9f40be42eb8a26))) (q (q (w 0x18042a286170a6e 0x2c24599849b08ce 0x3b404982b7037a 0x32fc06e82eb0d3e) (w 0x19ac31885e11aa6 0x18cc4be89bd0656 0x144c02e806517b6 0x2f6c319897d106a)) (q (w 0x17602e851300ca 0x86a032c3e50275 0x19b421182ef1916 0x24e2dd85e10c62) (w 0x192c2d781d101cd 0x151c15283d70c7a 0xebc2ab800b0012 0xabc05b84a5070e)))) (q (q (q (w 0x1a2434685d905fe 0x144c206866b0906 0x11b430b413b842e 0x8bc09d82e90bce) (w 0x181c0e4413b850e 0x6f6289866b0d12 0x171c417851f104d 0x9840de82e919fe)) (q (w 0x281409d85f10bfe 0x1f843ef86bf12a2 0x30c147864f0fd6 0x1940bc82870952) (w 0x374a09dc2c30a26 0x4ec10641bd8186 0x47209dc1bd0186 0x27dc2e381150606))) (q (q (w 0x5ec1ad85f9039a 0x456108828702de 0x19408a813b0885 0x4ee25481790a26) (w 0x166c05e8703104d 0x5e4416828702f2 0x373428980650276 0x21ac07b413b80ba)) (q (w 0xba411783810186 0x33406f81810022 0x18a433585e704c6 0x30544e48b8f09da) (w 0xa1c09d832b139a 0x1746e6851300ca 0x18642c680d281bf 0x194300828708ce))))))) (q (q (q (q (q (q (w 0x12a408a881f0a26 0x5e428980651b9a 0x2e3c069881e8277 0x18642c6813b0656) (w 0x373406f84670c02 0x174143851300ca 0x34e0bc883502f2 0xaaa06fc55b1829)) (q (w 0x4ee3d289610bce 0x277c3f08add0c9d 0xbfc09d80b71842 0x144c26e87a501be) (w 0xd8c43440df9072 0x5ac12283b311ba 0x20e42898ced0a42 0x151206fc8ab01be))) (q (q (w 0x6f629c818188da 0x13740b587a5166e 0x340c1ed41c98a26 0x28740d988c504da) (w 0x11bc2e382451ac2 0x12a406f88390392 0x36409d40df8a26 0x20e409dc51309ba)) (q (w 0x2cdc24182588393 0x9e40e485c719fe 0x37c2898cbf01da 0x1e940de8b3281bf) (w 0x208428984dd02d6 0x18741c041bd8952 0x6cc24184a10192 0x5ac1228d610a72)))) (q (q (q (w 0x287441081c989b2 0x6f423785c719da 0x20820dec5130952 0x5f209dc1bd0276) (w 0x120c313897d058e 0x8bc67f82611666 0x4ec26c846f0b8e 0x37465f80ed04f2)) (q (w 0x144c06f869f037a 0x17ec37e87cc81bb 0x147c57b81c7049e 0x9b449c85490772) (w 0xd1407a80f3118a 0x1f7c35f8955140a 0x1484186864f0fd6 0x23744838add1156))) (q (q (w 0x1514434884d125e 0x12a426e816b02e6 0x119c21c851303c6 0x294c1d740df9072) (w 0x25f406c8bd90c76 0x20e4079c51309ba 0x5f206fc40901be 0xa2411a813b8726)) (q (w 0x1144117824504f2 0x1364676812508ae 0x37e28980df037b 0x7343468633007d) (w 0xfe10882791ab6 0x71e2898c2305d9 0x18cc31d84450785 0x234c01f81c70c5a))))) (q (q (q (q (w 0xb9406188ad04da 0x13740b5817310aa 0x232c2cd85130952 0x37c204882111a2) (w 0xfc0798820807f 0x37406f869f0812 0xfe28980dd037a 0x1e9429c81810ff9)) (q (w 0x20d428984dd02d6 0x34c02e803f0952 0xa2403980968187 0x356c070817d001e) (w 0x1ce0a5846f0392 0x25f4066803311dd 0x52c042807301da 0x1ff40f384830942))) (q (q (w 0x86450e86890bce 0x1b142e38ced040a 0x12a406184d908de 0x174069803f0a26) (w 0x3a453987be8067 0x230416c82db0d56 0x24d43ea83b900e7 0x21630c858104d2)) (q (w 0x1cc07a87490ea9 0x2142d789350772 0x1a2434685e9043a 0x18cc31d84730c6e) (w 0x5cc0e388490c5a 0x2364495851309ba 0x219441a88a71206 0x148429b845708a2)))) (q (q (q (w 0x5144a384670812 0xfc01984670a26 0x20d2039c05d01a6 0x17401f807301e6) (w 0x1ce019840901a6 0x91413c82890275 0x49422b8451045e 0x1cc26c86c519da)) (q (w 0x174069803f0066 0x24c20340338a26 0x144c019803f97b6 0x6945cb403380ba) (w 0x38202ec32b139a 0x1f0404c40738152 0x1ef43ff408586ce 0xa0c1da8c848127))) (q (q (w 0x441c140978a26 0x4cc06d863302e2 0x144c14180971936 0xce2188032812f) (w 0x2643e086bf07cd 0x10ec45a890d113a 0x242c31486430c7e 0xcc00188851222)) (q (w 0x34e0bc88288187 0x245206ec0330006 0x37406fc8cd0d3e 0xcc001891101bb) (w 0x496554890c81e7 0x2f7c01980031051 0x492061c64d0186 0xc4668885010a)))))) (q (q (q (q (q (w 0xbfc65341338066 0x21740b38b751012 0x20a43a687ff17be 0x2640df87c10f7a) (w 0x22741a188850772 0x242c06188cd0266 0x3b2061c0030066 0x30c0924133997e)) (q (w 0xc07988f7122a 0x2f5c41440c38066 0xcc06188b5024b 0x20a2061c0f30006) (w 0x30c00180330cbe 0x12ac48840c381e6 0x59e1508762828b 0xfcc0a185410ca1))) (q (q (w 0x119c30d861104b6 0x16dc60380a702b6 0xc07980c30bc2 0x4043b940a78066) (w 0x33fc30d846702b6 0xc2f085bb050e 0x37c01980a70186 0x30c0a280330006)) (q (w 0xbf2053c0330006 0x372061c2d7045a 0x244206ec0030066 0xcc05380dd1582) (w 0x34c46640338006 0x26f4318877a814f 0x86a06ec5e117b6 0x3bc4a140df84fa)))) (q (q (q (w 0x234c2c788d081e7 0x24e42ca89068203 0x51606b8c3c8287 0xfba0adc3871611) (w 0x20e20b8c3f90096 0xdbc5e841818dca 0x6f631d862d07ca 0x15f201fc513007d)) (q (w 0x7265028a9b0592 0x3b2048c0910af5 0x4ca0f3c3f30f5a 0x4c1c04205842e) (w 0x302c31289f0841b 0x8660c7859f0716 0xe2c60e89ef16b5 0x120426284b8845b))) (q (q (w 0x24ec34f86ca846b 0x1e1430b424589ae 0x1a3c6a983e506e6 0x17f4581424f8bce) (w 0x2504122883084b3 0x28b424942459236 0x25dc5038b4684db 0x9f62e78593031e)) (q (w 0x3120dbc1b7117d 0x1ab43b784fb09fe 0x51424f40c59032 0x4241704145894e) (w 0xc34330864e8543 0x160402981dc854b 0x14ac5f641dd8b06 0x2fc6148aa08557))))) (q (q (q (q (w 0x6341c689e8858f 0xbdc0a4812c8593 0x1e92172c15d015e 0x142c4c242e988de) (w 0x20cc133821a85d7 0x104464784bb0c8a 0xbac30786091056 0x4a40ae816102be)) (q (w 0x8f42a2816b0066 0x19ac28586890d1a 0x4a4507882a8253 0xf62094c16b0066) (w 0xb9409684bb001e 0xa920aec68d05ee 0x213409c88ab15ba 0xd544c9413991ba))) (q (q (w 0x21540cb88ad112e 0x6d40c381390d3e 0x1824209886d0076 0x1a3c10280830c1a) (w 0x46408d812d0036 0x317c05782e50212 0x283c0ae8645191e 0x5cc0bc8129090e)) (q (w 0x15140bb8bdb0756 0x1034285866b0822 0x248a00dc2eb0916 0x6c01dc8cf0d3e) (w 0x1a3200dc00302f2 0x142c3358a0f0292 0x4e6001882a8107 0x6c094817d0106)))) (q (q (q (w 0x526285854508e2 0x176440d80b90ec9 0xecc347835f07c2 0x317c05782e50226) (w 0x5743228c8f0972 0x121c507859b0716 0x209c415882d103a 0x4a42a2845b0822)) (q (w 0x83c5ed82eb0006 0x5240ba866b139a 0xdd200dc01b0a16 0x4b434783590c1e) (w 0x317c05782e50226 0x283c0ae8645191e 0x15143358411090e 0x5f428581750252))) (q (q (w 0x4a4285854508e2 0x183432c40838106 0x19ac285812d8d12 0x142c2a28083123e) (w 0x1514237801b0006 0x4b448f41498a16 0xa3c1808754825b 0xb94346415f9182)) (q (w 0x5760ae8645191e 0x5cc175812d141e 0x1044001801b0292 0x4a428585450cd6) (w 0x20c0b9815c8037 0x142c3358411141e 0xcc48440838252 0x142c2a282e90253)))))))) (q (q (q (q (q (q (q (w 0x151423780830036 0x19ac638401b8a16 0xd6c5b9821a8107 0x5261968be6825b) (w 0x2cc26183d9025a 0x20c00780af0256 0x142c208816f02ea 0x13342438649141e)) (q (w 0x1a3a041c52f0036 0x5e441540af865a 0x20e01980830167 0x144c1b0811500c9) (w 0x4ae6a48daa822b 0x1694289853b1212 0xcc3e885ed1b4e 0x30545bd8bc6825b))) (q (q (w 0xcb40ef88291a46 0x43451c82dd0422 0xa8c007800b0c92 0x12e20aec0331056) (w 0x38457f4161878a 0x65e24084c5055a 0x57441481751056 0x320a0aec12d0066)) (q (w 0x25c29982351a92 0x192424084c5055a 0x57441480831056 0xfc096c033025a) (w 0x57408a812c82bb 0xdbc4f28012822b 0x4346a482db0a66 0xd840ba81970546)))) (q (q (q (w 0x45432484c51a46 0x28e208ac12d0106 0xa6c6598dab021a 0x45608a8828825b) (w 0x4c2096c6490259 0x43416d80b506b2 0x2d632482a30912 0x5761b789f707c9)) (q (w 0x3422a845304cd 0x14ec2a084b90702 0xe2c5ad41978a2e 0x9fc1b9814683bf) (w 0x150421a414786e2 0x57431a8bd50d1a 0x44608889c503a6 0x67c013835f0481))) (q (q (w 0x12ec2298616804f 0x14ec2a08543199a 0x51c1af868f0a2e 0x4b407280b5025e) (w 0xd9423081150916 0xb540418759026a 0x51c1ba835b004e 0x2d40888015025e)) (q (w 0x454245812d01ca 0x1d6409a836508c2 0xd3c0aa40278106 0x140c27e8aa3137e) (w 0x1b9c159807d0326 0x21c3da86ef0d7e 0x333413381df0872 0x181c413882d105e))))) (q (q (q (q (w 0x171c2dd85af0bce 0x354c146858d0bb2 0x65c07482d91aa2 0x6f40ae8243039a) (w 0x9c17f836f07ca 0x20643248003048a 0x201410788171072 0x4bc0a3881d02f6)) (q (w 0x39405a8111002a 0x118408a848b025a 0x20c3ac813506ca 0x9e08a80031056) (w 0x582043c1390229 0x1a3a05ac533099a 0x2eec1c140e586e6 0xf1405a8bc31a92))) (q (q (w 0x14cc32484cd08c6 0x4b64e088348223 0x1694095412f810e 0x21c01381150916) (w 0x63c399864e8257 0x2074107881b105a 0x454299812b004a 0x13e40978087004e)) (q (w 0x20c28b8ccd0a32 0x20b4030881c8257 0x9408a820f1036 0x9c0958b77025e) (w 0x10a44de406182ea 0x4ae03084670bc2 0xad458e818702b5 0x1f8434786bf05fe)))) (q (q (q (w 0x333463785eb0fd6 0x4ac107881b104e 0x1f440ba812f0106 0x207408a802700c2) (w 0x2072095c0610fa2 0x147209ac0610fa2 0x59c417414782ce 0x6e40f782490af2)) (q (w 0xabc38f8059044a 0x1894310847706f6 0x63424c84930712 0x1ccc35f8999140a) (w 0x193c3f587e10fbe 0x209c66688150872 0x51c5c188191036 0x146410781350916))) (q (q (w 0x1f4409584f90a2e 0xc122808300c2 0x18608a812f004e 0x1fc1bf84051675) (w 0x13340088013001a 0x179c0728cfe8257 0x165c09580e58a2e 0x39410f41358b1a)) (q (w 0x20c2c68111026a 0x21c030812f004e 0x145c234824e81cb 0x4d604380610c92) (w 0x353c02a8d8903d9 0xe1c35f83f1027a 0x88438384970f6a 0x20bc2ec80b90ab2)))))) (q (q (q (q (q (w 0x63c18e85ad0d16 0x20b205cc4f91032 0x83c40e80b90b72 0xe0c6d58815002e) (w 0x352428c863308e6 0xf1405a81111786 0x33342998c1f08c6 0x1334072881b026a)) (q (w 0x21c324812f00c2 0x122c0018245004e 0x5e0bc8083022a 0x9e5c680030ee5) (w 0x191425c86370b15 0x20e31b84b880c3 0x21e225801107b1 0x6a05cc37f1a45))) (q (q (w 0x5e400a401b8a5e 0x44629a811281cb 0xfc41fb85b90761 0x307c29985131a4e) (w 0x101407284f10022 0x287a072c4cd0036 0x20744168355031e 0x83c40f807b1036)) (q (w 0x20e44148175002e 0xcac1b981b303f2 0xfc44f28399065a 0x5e40748049009e) (w 0xf34266846918d2 0x4be3148b20822b 0x4542f381358d12 0x102c2668517079a)))) (q (q (q (w 0x2408940e581ca 0x127a072c0e5022b 0xc540c4413d8a22 0x5562d78550828f) (w 0x56e317863b0971 0x5761c083830971 0x7c20b0c69f0f29 0x59e139805f0e12)) (q (w 0x62623d85231295 0x62c110822303d5 0x1f844a887eb0e1a 0x10405283c0831b) (w 0x92c1de82d10596 0x1c3439d81bf048e 0x2965d780988083 0x178411541939ada))) (q (q (w 0x67e34f8774832f 0x6ce21f83b707c1 0x193a0dcc5eb0ad1 0x58c39641bd8b2e) (w 0x155a0b1c28f0e4e 0x74e31084f913fa 0x7ae2eb82ff0932 0x40e26881031405)) (q (w 0x317a0f8c4df093d 0x14bc62f421f8a66 0x88e01989448443 0x1e62112c0d70945) (w 0x1e6211ac0c701aa 0x284a082c0fd020a 0x26644ef823f017e 0x315c2b084a28483))))) (q (q (q (q (w 0x92618b82c6848b 0x26644a88997091d 0x24541f483328497 0xf4412c424f9156) (w 0x8c411d844e84b3 0x337c32b42318422 0x16dc52e42679272 0x251c1278838851b)) (q (w 0x4fe01c813e849f 0x8c2151c39d1879 0x5a406842318b6e 0x53414781bf0772) (w 0x21cc4dc88c50b1a 0x153c4498c591946 0x6c427187b71272 0xe4627414d854e))) (q (q (w 0x536271814d01ae 0x8c20b4c2a31889 0x6b40d884e30f6e 0xee40684231854e) (w 0x4fc11842a3837e 0x2d5a09fc4e30a26 0x28ec39389571162 0xa3c09f8949061e)) (q (w 0x8c60a688dd030e 0x99a152cca31189 0x1c9c50089571ada 0x12044d08a3b10d2) (w 0x252449189b9061e 0xa94161813f0462 0x20e4271814d11ba 0x4fe4a381871126)))) (q (q (q (w 0x1e520a6c4db190d 0x251a085c10b021e 0x2454127813f029a 0x19240248112821f) (w 0x2d41f8810b0152 0x101459b801f0982 0x131c24089a30a12 0x15346ae8892803f)) (q (w 0x241c2c681430b42 0xa0c09e8b36827f 0x4f624085330a5e 0x4fc44981a70f29) (w 0x130209fc9070b42 0x7c2848b371a0e 0xd426384811346 0x245466d839d1046))) (q (q (w 0x132c09e8290803f 0x53667589b6827b 0x1b9409f813d118a 0x245405b88390192) (w 0x7e00f810f030e 0x132c0878aff1b71 0x33ec48a8481003e 0x114c22b84ba803f)) (q (w 0x7e00f8838827b 0x4fe01c80350945 0x28920d3c0351521 0x20e2118c64507a2) (w 0x131409f824f9a0e 0x13140d3413f8902 0x1e542998c60834f 0x144428480cd166e))))))) (q (q (q (q (q (q (w 0x69c0d8849f0946 0x6020d3c4c50902 0x69c01c81b1054e 0x6c648a801f027e) (w 0x2e8428484c109e9 0xe40d884a118ae 0x120409f84c5034e 0x2d5209fc01f122a)) (q (w 0xe45d041a78a92 0x24e404681a68363 0x99e4978187034f 0x115c1fb81f301cd) (w 0x99c5a085b5089a 0x1284284840509ea 0xe1c24081b1072e 0x20e2073c4c50072))) (q (q (w 0x12fc1ea87950192 0x126c01c84810c8a 0x24bc0c381a701ce 0x43c00f813f070e) (w 0x7e01c824f122a 0x39e08786a11a21 0x7c0738d231291 0x2c4446e401f922a)) (q (w 0x4fe2428bbe81cf 0x7c49180331621 0x7e41c8cfb021e 0xb9a087c2130805) (w 0x117a0d3c1970da6 0x6c624a8493070e 0x2cea0f9c52f191d 0xe7c11242138796)))) (q (q (q (w 0x121406684a0844b 0x24542188948819b 0x99e4e388c2849f 0x24dc44881931241) (w 0x321c2648905125a 0x10c45e98beb1586 0x13a4245824f0686 0x64e21884e904ce)) (q (w 0x2b7c5298995075d 0x2f7c316862f18ae 0x1b7445484e90cfe 0x93e24584310326) (w 0x93c0c983331151 0x5e446d41938862 0x320c9c4310326 0x3172127c405078a))) (q (q (w 0x16dc54542678746 0x34ac05280888523 0x271c44a88ab037e 0x2a0445184d7113e) (w 0x21e414888a109d2 0x2260b588510cbe 0xa5c689847d18a9 0xa9612784be814b)) (q (w 0x3292159c00901c1 0x6da15ac4cf0c82 0xf943e341b7852a 0x191412c427b84f6) (w 0xb1e2f182e684b3 0x2f3216ac64917c9 0x93c25d42dd969e 0xba60378be885cb))))) (q (q (q (q (w 0x962175ccff049d 0xf5461c42598b46 0xa6404488a685db 0xa6600782b28113) (w 0x2ae24f80ab09ed 0x7f2159ca4b0bad 0x27d20fec2f30466 0xb82119c647079e)) (q (w 0x191c0ec8ac704c6 0xa6c17982ba84c7 0xbbc0588af085df 0x2a457840ad815a) (w 0x18f417c82fb168a 0xa6c2a68647015a 0x7645fc821a815b 0xf2058c0ad0a9a))) (q (q (w 0xf632380b10536 0x6a42b2823d057d 0x2c401e8325047b 0xa6c2a68647015a) (w 0xe843488aea807b 0xca44a440ad8356 0x1a342fb85628163 0x98c1f985e102fe)) (q (w 0x8cc0ed88c900a2 0x1534530829b0c8e 0x17841bf856284c7 0xa6c2a680ad04c6) (w 0x1a744834263807a 0x1a44119837e85df 0x6a411e8567006e 0xde01e829b0a9a)))) (q (q (q (w 0x153432381db0141 0x1a6c47740a18536 0xbce3c88b0f047b 0x98c01e80a10f2a) (w 0x28614d854d015a 0x120c1418a590021 0x14417082fb0c7a 0x86c14d857f07ae)) (q (w 0x2842a6838f17f2 0x1e42028c5fd0c8e 0x76c0d5801f047a 0x159c53c837e815b) (w 0x178458780ac847b 0x161c0ed823d0916 0x2842a6803d00a2 0x8f45b885630c8e))) (q (q (w 0x1534028858703b6 0x14632380a1007a 0x76c1c081ab0479 0xf42a685830b02) (w 0xfba056c6470142 0xe042b1860909b2 0x14411983a1073a 0xf42a680a1015a)) (q (w 0x1604179824c80a3 0xe04205841302fe 0xf411e81ab0352 0xa6c02884810c7a) (w 0x27d2050c6470a9a 0x32056c64707aa 0x76e1bf83a70bfa 0x102c12685e105e5)))))) (q (q (q (q (q (w 0x76c2b385630356 0x76401b821b0cde 0xa6c32385870b02 0x14405680a1007a) (w 0x19bc03141d98a9a 0x6ac2b383a7001a 0xa6c32380370702 0x153405680a1007a)) (q (w 0xde02881d907a2 0x6ac00683a70371 0xde2d18036807b 0x1460d48331057d) (w 0x130a031c2ef1209 0x4e441440a18a6a 0x4e623a8248815b 0x6a64888003123d))) (q (q (w 0x6e61c0837f1a09 0x65a057c5ef015d 0x7662f082e71632 0x76e28485110ff9) (w 0x672082c1090209 0x13644d1419d864e 0x8f632482a08467 0x84a110c4870441)) (q (w 0x166c5f14213899a 0x55631481548493 0x6320bfc62902fd 0x17840d3418d8b26) (w 0x92e1c5824a834f 0xb22131c5990545 0xca407342a18182 0xc0bc832881cf)))) (q (q (q (w 0xc0a080030eba 0x20dc34d88388283 0x160c12b81dc8547 0x119c22c41dd8c2a) (w 0x9614380248593 0x96413883990255 0xb62095c56d0426 0x504467427186b6)) (q (w 0x2b6a16cc8d9119a 0x302a170c5e1160e 0x7b40b1801d0032 0xa3c0df86af1476) (w 0x210200cc18f0a92 0x254c38b84fb0632 0xefc46586b30d5a 0x203c14a857b00c6))) (q (q (w 0x17d44a8873d0f7a 0xb4c39a87370be6 0xd5407a852b1a56 0x19740b580a510b6) (w 0x15240018475120a 0x6fc47b862f0b1a 0x19544e1865911f6 0x321c5f588830666)) (q (w 0x13a432688df11fe 0x22cc31f88fd120e 0x226c27489c70caa 0x2960658c7c80c7) (w 0x6ac0d2808f03b9 0x8ac2a686450b02 0x2c4a047c5a305ce 0x11a41ec41ab8a66))))) (q (q (q (q (w 0x10242a28c730972 0x24da0eec6330c52 0x197c448422b9586 0xbce23a85d685a7) (w 0x8aa169c2d3106d 0x359204fc475013e 0xecc1f1422b8b3e 0x2c141aa809e85eb)) (q (w 0x24845eb88671186 0x5ac4a482d31382 0x241427481931226 0x10bc5de409f9582) (w 0x27c41b419387de 0x22e04589e8813f 0xb4e24185091821 0x2512058c1790161))) (q (q (w 0x251217bc09f0282 0xfc2058c09f0162 0x31c36b42fb84de 0x482180c29b01aa) (w 0x1264249847708f2 0x175c212837a8607 0x129a18ac38b0932 0xa1406f4317874a)) (q (w 0x30f40158a2881bf 0x14cc66a42858c6e 0x20e0418b688633 0x43a044c0891039) (w 0x43e143832b04f6 0x22218dc0bf1841 0x142c5ee431d863e 0xc962378440863f)))) (q (q (q (w 0xa3c1868981055d 0x145c5c642af817e 0x2cc01d43298a16 0xcae19580888077) (w 0x42058c0b1106d 0x2fe210fc221043e 0xde2196c54d0b46 0xd341784331837e)) (q (w 0x20a14ac665052a 0x20e32283cb099a 0xbb2178c511062d 0xa5c0db42ed820e) (w 0x248417b8912836f 0x193431c8826852f 0x78612e81e0862f 0x28c2c9867b0031))) (q (q (w 0xcd60bc831684bb 0x17d40e182470e1d 0xfba0e1c35304a2 0xf2c5dd42478792) (w 0x14cc22c42518b5a 0x5e41514341878a 0x346407c4345802e 0x2abc0f9824e81f3)) (q (w 0x43632484cd021a 0x2ca1a7c3ff0111 0xa420743598066 0xd7e019891686b7) (w 0x24521b0c3a70019 0x146434743638d3a 0x864310808a86cf 0x86634e809e8117))))))))) (q (q (q (q (q (q (q (q (w 0xe2c2cf818f0115 0x74413b81fa8117 0xb340db82d086d7 0x2220dbc2c310ae) (w 0xd7c49642bb8576 0x9be1378bba859b 0xdbe008800d0705 0x232a1b8c9990605)) (q (w 0x1d041b54375866a 0x9de10881d104ee 0x127a1b5c6411559 0x120405a43798506) (w 0xccc044437d8c82 0xe1658b80888667 0x516270839d0289 0xcc448869d1125))) (q (q (w 0xe261fd887d110e 0xe261c484d71035 0x223a1c6c46d1421 0x21f21c4c3891b32) (w 0x2221c4c38907f6 0x35c178429f853e 0x3d413142f189ba 0xae615c808881eb)) (q (w 0x22215ec2bd0111 0x3640444327864e 0xafe15f808881b3 0x382160c2c10111) (w 0x31c04440e1854e 0x35606a8088818f 0x2220d1c1a30111 0xa9c19b429b8536)))) (q (q (q (w 0xa7614e8088866f 0x222191c3230111 0xa9c0d641a5834a 0xade15b8088835b) (w 0x2221c7cad70111 0xfcc0444393959e 0xe8e3c48088873f 0x2221d2cae10111)) (q (w 0x2c8c04443a79636 0xebe4b780888757 0x2221d8cb630111 0x2dd404443b59692) (w 0xefe63c8088876f 0x2221e0c9cd0111 0x273c04443c398f6 0xf3e1538c3c8793))) (q (q (w 0x2221eac9b30111 0xa4c0444185830a 0xf5e1538d5a8527 0x83a0cdc19b0111) (w 0xa9c08e420f854e 0x8261048088823b 0x2221f2c4ed0111 0xe8404443e78d2a)) (q (w 0x17602e80888743 0x872076c0ed0111 0x674044421d854e 0x25e1538096833b) (w 0x2220f3c1e70111 0x4cc0444205840a 0x1ce15380728267 0x222066c0cd0111))))) (q (q (q (q (w 0x4fc04443e997ee 0xde01b8088827f 0x22216fc2df0111 0x144044403d807a) (w 0xa66153829880a3 0x222047c08f0111 0xa9c14243f3976e 0xc061808088850b)) (q (w 0x22211ac2350111 0xa9c0b4410f821e 0x226196808882d3 0x51213bc2a704ed) (w 0x284c23f4145854e 0xec48f42a78722 0xd2c1a88716865b 0x1c35986db01f6))) (q (q (w 0x6fc5d88588800f 0xd2e2668b9c81f7 0xd46262848106f1 0xe5c0f88da511b1) (w 0xde62408c6911b6 0x23ba119c4810465 0x12045c883451846 0x4321a2cc13099a)) (q (w 0x251a1a2c3450466 0x7c458883fb8e02 0x434634839706f2 0x2be2086c3450902) (w 0x1a841a2837918d2 0x7c41fd834506f2 0x1204634839706f2 0x14bc4c241f1868a)))) (q (q (q (w 0x192405a84cd001a 0x1e4205ac1f10902 0x23bc34d80b98172 0x2e4405a879509a6) (w 0x2d608684cd0902 0x130425d80ab0025 0x18a4611807301c2 0x2ae1198481099a)) (q (w 0x87c08981f30549 0x2b9c008410d899a 0x7c61e684cd0982 0x7ce0f884b719d9) (w 0x434611849f06fe 0x8cc05a8481099a 0x14bc0558c8e854b 0x33405484c10026))) (q (q (w 0x3e11984cd001e 0x3c152853519d9 0xdfc08381f0801f 0x13346b080c9093e) (w 0x7ca055c2330902 0x5d40cf40cd8466 0x190406688ef0f2a 0x3c06584cd1862)) (q (w 0x59408640cd8156 0x2ac00780cb019a 0x128411980b50902 0x20d2007c481099a) (w 0xa1c16240ab8546 0x3fc1be80aa816b 0x144428480130982 0x24da065c00f0a26)))))) (q (q (q (q (q (w 0x349c1ad40cd8d3a 0x2aa0b2c49d07e2 0x2ae269800f0a26 0x12040b2896d081d) (w 0x14cc0558c7f078a 0x11bc065800f099a 0x2ac07c81da8157 0x144c284851109a6)) (q (w 0x145c127400f801e 0x135c09440ab8a16 0x188c59840cb9222 0x1cec07cca050596) (w 0x392094c7eb0fbe 0x5e411884c10912 0x35e415f40e5899a 0xb5c170842f0c6a))) (q (q (w 0x59619589bd15b6 0x18bc31d829f0219 0xab46328d22821b 0xbda0cfc00f182a) (w 0x5c18340038006 0xd5c1a981bb12ea 0x56c15e41bb868e 0xecc2ba8bc083e3)) (q (w 0x8ce31782bc83e7 0xb3c16582dd000d 0x4a2003c62508f2 0x26641364129837e) (w 0x16e42b1426d93be 0x6b2152c3990bc6 0x158c25180350476 0xd6315862d0cf2)))) (q (q (q (w 0x45a119c2330ca9 0x13a408f816b17ae 0x210c1b38920822f 0xb1617f830d061e) (w 0x1ec41fe8ac111f1 0xa4448b8dcb0e5a 0x35c11a88431212 0x221c08b80b7019e)) (q (w 0x2aa448c89fb0cbe 0xe2c53840cf8012 0x313c11989091a6e 0x2aa448c8bd7116e) (w 0xac014805509d2 0x23e40368887005a 0x33c148891700de 0x7b400e835c805b))) (q (q (w 0x1cb40b186a90f62 0x28c2ec82c50622 0x22da00ec593037e 0x34dc00e805597ae) (w 0x245c5548919110e 0x195200ec91f0cbe 0x77a051c4e90c5e 0x26644a88497192a)) (q (w 0x1a743dc86251242 0x164c1a1858901f6 0x9a41b640cf8716 0x119c3c186170e9a) (w 0x1a2427c8329092e 0x202c3a68ca681af 0x17640ef81770f6a 0x65207dc2ff0b26))))) (q (q (q (q (w 0x289c30b895704d2 0x35c194862508ce 0xedc17f80fb0d12 0x17c41c581bf0686) (w 0x245c4438629019e 0x33c34e8920819f 0x2dc32a8ac111f2 0xccc48480a307d2)) (q (w 0x13a455489190cbe 0x7402a8923005a 0x247c14889fb123e 0x8cc3168244803b) (w 0x15601d801c805b 0x1fc2051c29f0575 0x33e43a82e909c2 0xdba06bc5b90289))) (q (q (w 0x33c07dc42b08ca 0x35e06b88750906 0xfd4216844b06dd 0x13841ce85c1133a) (w 0x21d417484830c6e 0xefa06bc0d7019e 0x120c06780d701f6 0x1a41c040cf90ea)) (q (w 0x16e423783f907de 0x21d427080cf044a 0xe745774069873a 0x114c30c40cf8b72) (w 0x3840d6801303ea 0x158c622802b0476 0xe74315862d0cf2 0xb4c23785b900d2)))) (q (q (q (w 0x1da06bc7f30a22 0xa140bd8c450052 0x16e4034839d064a 0xac10640778fe6) (w 0xae2a681a10776 0x35c015807701cd 0x1fcc16985110a26 0xa14622402b819e)) (q (w 0xa61ce80710052 0x8ba015c00f0055 0x114c69e81ad03ea 0xcec1ed83eb0052) (w 0x3c06785b9073a 0xa41e381da8053 0x73a014c02b019e 0x6846e4894500ee))) (q (q (w 0x3c015839d0052 0x81c01a8a2a8053 0xa42dc839d07ba 0x5a403587f28053) (w 0x1a401480090532 0x55c07040298b72 0x127c2538637090a 0x16e4034839d0052)) (q (w 0x1ac63580108053 0x120c1e78383054a 0x127c06d80a50c6e 0xae01485b9073a) (w 0xd60088465048d 0xa601485150055 0x4fc2dc838115dd 0x5c2015c39d0052))))))) (q (q (q (q (q (q (w 0xeba01ac03508d6 0xaa035c3a10c6e 0xa4035839d006a 0xa626c82d30b72) (w 0xe7a015c0330075 0xcc48f40358f3e 0x1c60ac80dc80d7 0xb5203bc6431455)) (q (w 0x8841ec40a589a2 0x33e32084cf06d6 0x2fc11f86250361 0x15140ee808681af) (w 0xa043c6330972 0x104406740db8d3a 0x30415340cf9552 0x1140758d2e81bb))) (q (q (w 0xb4402080070046 0x15245cc8129031a 0x20b41aa81bf0722 0x2814418881f105e) (w 0x193c3f587df0e76 0xf7406182131746 0x12a41bb83870712 0xf7c59f4007802e)) (q (w 0x6fc6b6812902ca 0x1cec38682e7105e 0x193c41687eb0bc2 0x209c1aa85a10716) (w 0x8e2458387103e 0x1ec00b80070712 0x10628b89e0800f 0x2d414382eb1959)))) (q (q (q (w 0x133400d800f0b8e 0x2782022c0c308de 0x133400d824f0156 0x18cc29d84b8816b) (w 0x386345868f0c52 0x2c05481af057d 0x13041a0804d0226 0x32b4666810d0c0e)) (q (w 0x2d407085e90bce 0x1141c486130656 0x30c41a882d017a 0xb0c2b684d308de) (w 0x133400d800f1052 0x5e403d835502de 0x2792022cdcd06b2 0x84c2f38c1706e6))) (q (q (w 0x20bc0728ccd0b5a 0x133400d816f008a 0x116161835902f2 0x12ea026c00b0229) (w 0x1514250844b00e6 0xab424084c502ea 0x5e4019882b0a66 0x7141b840738a26)) (q (w 0x1ee1aa807a816b 0x5d410780070929 0xf44261400788e6 0x1c6b6882f0c8a) (w 0x20a403d896301d2 0x1cec03980ad0a66 0xe243f089990fd6 0x1e0bc883902f2))))) (q (q (q (q (w 0x176418a88d7041d 0x152406e81df05ba 0x140c4df407b851e 0x664000830309fa) (w 0xc1418986d10de2 0x2054107831b029a 0x1afc41882c310ae 0x193c3f089990fd6)) (q (w 0x1ec41682150003 0x20c421c828f0386 0x26643f586bf0e76 0x1f7c50287e112a2) (w 0x20e400381e30fce 0x209c03988290c9e 0x203dc179008a 0x6d40a982cb0376))) (q (q (w 0x16a42c085870c06 0xa3c338882d0a9a 0x193c3f5873b0872 0x7ac18d400183c6) (w 0x2f61c58815041e 0x19141e8800102ea 0x1c41c807b105e 0x1f8435f899912a2)) (q (w 0x114413864f0fd6 0x1cc0bc80ad1052 0x20b412c882e8003 0x2b4000859b0b2a) (w 0x1cc0228179104e 0x1cc09680ac8003 0x24aa000c1790002 0x9467f40079382)))) (q (q (q (w 0x1140bc8826804b 0x19613b806480e7 0x33fc2cd87710a16 0x1cc2d08389050e) (w 0x1140d380010b1a 0x16841c4828719fe 0x1fa03dc0730b1a 0x33fc03d80f7063e)) (q (w 0x16340008045050e 0x1cc2d083890b2a 0xfe01f835e80f7 0x6c04b80250801) (w 0xfc0bc8d23098a 0x16842cd838900f6 0x1cc2c68001008a 0x24d40aa8388804b))) (q (q (w 0x2bc2c8859f0d12 0x25c3fe892b178e 0xab42628a5d0036 0x5e42c685131a46) (w 0x1ff4554807e807f 0x33c032893480f7 0x942c8807b0a16 0x33fc022800100e6)) (q (w 0x24aa032c58d050e 0x1941c4407b98c6 0x1cc2c6807b0b3e 0xd841d64065804a) (w 0x9ec038866b19fe 0xad42f0871d0d12 0x9401f858d00ca 0xfe022800100e6)))))) (q (q (q (q (q (w 0x163454584310159 0x9401f806b007e 0x7600e882a804b 0x14bc3fe403f8066) (w 0x1c64e085b280cb 0x1f242e5403f807e 0x11b41b98cff0c2e 0x1ce28b85e70d1e)) (q (w 0xbfc610820f1051 0x145c2f389e30d1e 0x9432787eb0d7e 0x310c05e407b807e) (w 0x142c3358bdb105a 0x40228827199a 0x25444cc87eb0d7e 0xfc012864f0fc2))) (q (q (w 0x960bc807b1052 0x1e430b82610239 0x1cc1148bc70436 0xcbc1b98299038e) (w 0x6c04b817b0642 0x1204262819f15fe 0x5e40598d23055a 0x9428980330292)) (q (w 0x4022803f0c9a 0xcac0cf83588003 0x21a012c0d30002 0x18cc31485330462) (w 0x574088812e807f 0x87c00680130702 0x18a4319803f0bce 0x11416183c10d1e)))) (q (q (q (w 0x6c00081790656 0x243a03dc53b00e7 0x4400680130226 0xa7c19582ba80ff) (w 0x18a456d83b6810f 0x20ba04bc32b097a 0x1634413882d045a 0x176404b82870c32)) (q (w 0x4f43148adb0d16 0x21c05b80a9097a 0x419584890462 0x1fc23384f9004a) (w 0x6c039851700f6 0x21e161804502f2 0x103c1e9815b0575 0x4195808701c6))) (q (q (w 0x1fc28c80250916 0x6c039851700f6 0x21e161804502f2 0x68c1c781e11a35) (w 0x185c2f085cb1392 0x4f41e8810f0c32 0x21c004804d0976 0xb0c03d807f08ce)) (q (w 0x27040bc832b008a 0x1cc28b801b0002 0x11741bd404d82de 0x175c02b805b0836) (w 0x1e0412483e10932 0xe2c2ae87b314c6 0x209c4188805105a 0x130c2c683b3106a))))) (q (q (q (q (w 0x61c36080a90402 0x9fc076807901c6 0x17640ce83850572 0x18a431986350cda) (w 0x1a3c02e80b715fa 0x150429e83e50782 0x122c195817502f6 0x5e401280011382)) (q (w 0x13202bc04d008a 0x1884593404d8a82 0xe2c0d785570762 0x5242f38771001a) (w 0x17641e0866b137a 0x4026832b0d1e 0x193c3f089511332 0x15c1c485a1004a))) (q (q (w 0xf44558405b80e2 0x5bc30c81130b96 0x100c300800b0012 0x178411d81af08ce) (w 0xb0c05b83b103ce 0x1a3c4e08179008a 0x19b431986290656 0x15c000804d0782)) (q (w 0x8c159400980b6 0x5bc40b8839105a 0x26644a88009137a 0xb0c2d0864f0fc2) (w 0x15c1c4804502f2 0x1a3c2ec802500e2 0x209c000832b009a 0x122c0568179008a)))) (q (q (q (w 0xe4a000c179004a 0x26641c583a703a6 0xac0d4400992a2 0x8e1dc826a8017) (w 0xe2c4a8835d0011 0x962d680828013 0x77a015c2090711 0x50445b40458b22)) (q (w 0x193400e404d916a 0x11e02383e280af 0xcb202dc26d0fc1 0x80c1c4405d80ae) (w 0x1e6143838880e7 0xaf203dc1a50711 0xfc203fc0c7053e 0x3fc26a81f116e2))) (q (q (w 0x31c0514083820e 0x25e08483a2810f 0x28e07f810711dd 0x12054c6ff0711) (w 0x19c1c440058b2e 0x2be2e2838880cf 0x2a62059c65f0711 0x1ef440085710ade)) (q (w 0x1e1c3c58a4f18b6 0x63c185822a817b 0x24e0498af68187 0x6e2067c1ff0711) (w 0x89a069c4d5115e 0x5843ba40dd88de 0x5c00087a081c3 0x396019879081c7)))))))) (q (q (q (q (q (q (w 0x2e607280b90f31 0xe22070c0e301c1 0x3843c840e38b8e 0x1ff426b801481c3) (w 0x104c05c802701c2 0x9e207840b0f22 0x9c205cc03300ad 0xee404940e18536)) (q (w 0x662c980188127 0xda201ac6870069 0x3961c580030b22 0xe22076c2810711) (w 0x16ec1c440f78b7e 0x4362e0838881f7 0xe22087c5af0711 0x9e41c441118512))) (q (q (w 0x1d603a83888227 0xe22036c06d0711 0x7341c441158346 0x4760e88388822f) (w 0xe2209fc1d50711 0x7ec1c4414583ee 0x5360fc83888293 0x6b20aac1e3035d)) (q (w 0x78c145415783c6 0x262c8800882b3 0x234446580691199 0x2bdc5038ce880d3) (w 0x1a74013415d8a92 0x543ca81790eea 0x9e0578658802b 0x35a20b1c46f0695)))) (q (q (q (w 0x5e446941658c92 0x86a0b4caa9105e 0x7b20b8c0ed0226 0x1d943838059008e) (w 0x240c4f682e4808f 0x16620884090952 0x1d603a80e307ed 0x55a032c53300c9)) (q (w 0x15a421b82390062 0x5920bdc46d0bc6 0xb432c413f827e 0xb02016c65501b2) (w 0x2ffa06ac0d5022a 0x33a025c0490096 0x194a0c6c0730df6 0x6cc06240f781ee))) (q (q (w 0x6565028a63018b 0x1b40a2807f0029 0x45c070414580ce 0x592070c327063a) (w 0x16c0de4199836a 0x9d40d98c0480b7 0x109a0cec549008a 0x1c4208ec10f023a)) (q (w 0x6fc51a41a181c6 0x1f7c50287eb0e76 0x4400980148347 0x145c285800d801a) (w 0x29bc67f8cfc8023 0xbe431881710ac6 0x3ec2f089bd17b6 0x7640a1864e8027))))) (q (q (q (q (w 0xbfc0f2826d0fc2 0x186c0b88ba50646 0x13e428c801108ce 0x178434f89150026) (w 0x42c0be414381f6 0x54c260826f00ea 0x44408986051432 0x4ac17e801b1412)) (q (w 0x3ec0a184cd08de 0x1a7c1b280330076 0x17c13983bc8223 0xecc05088688287) (w 0xcc41358a0101d2 0x37c30b85f10346 0xec46281431026 0x1c342d0869f0066))) (q (q (w 0x2863ef8a050fd6 0x20cc13983390479 0x4240bb84bf1026 0x11b4050883909a2) (w 0x1d34019803b166e 0x241c49c81bd0fd6 0x2866a989730d3e 0xfc06fc4d11071)) (q (w 0xbe4319866b0142 0xec4de8bdb05fe 0x28634f85e10066 0x6d4324829b1ad1) (w 0x9cc0a181ef118a 0x1a7c0bb881300be 0x213406b88390b42 0x1afc4cc80a10a32)))) (q (q (q (w 0x6f43f587e10e1a 0x241c019803b1272 0x17fc04740a18d3e 0x2f6c0bf8157073e) (w 0x7640f48039137a 0x168c2a6819705ce 0x2454019803b0142 0x28608885e10d3e)) (q (w 0x42c683809b02f9 0x54c26083f704de 0x282412d86051432 0x4ac2dc82fd0036) (w 0xec05084cd08de 0x28634f83650066 0x298c0ce84fd1729 0x1fa44cc8951140a))) (q (q (w 0x193c06bc7e10fbe 0x105c0b9884d0217 0x19c4268801b166e 0x24e447980330076) (w 0x20e426881ab0d3e 0x44634f80330076 0xf8405b83b303e1 0x298c35d8499030e)) (q (w 0x35c4cc824b0482 0x134432787e10fd2 0x13e449c88f30ce2 0x14cc34f8519109a) (w 0x20e4019803b0022 0x275449781110d3e 0x2de34f890715ba 0x1d1c1b6813f1401)))))) (q (q (q (q (q (w 0x21a4191884d0482 0x14d4134817102e6 0xe3467f82ff1aa6 0x6c59b80410bce) (w 0x1a7c019803b09a2 0x20e426881ab021e 0x35e019803b0d3e 0xdb2061c1e50185)) (q (w 0x8f450089690fc6 0x17fc30b81fd04ae 0x5cc43480c30266 0xe3417f8d530a6a) (w 0x9cc020846d0bce 0x6c4098b3700be 0xcc01d84d102ee 0x1a7c48388390d3e))) (q (q (w 0x119c06f85448187 0xec06b80c30a66 0x252061c69f0066 0x31fc081806104be) (w 0xf4416484d102ee 0x93441c80618a66 0x30c28b850b0022 0xcc01d89d5016e)) (q (w 0x181204ac69f125e 0x38c0d086110226 0xe540ac8616816f 0xc41f940c38c0a) (w 0x4d2017c081005e 0x10dc1cd89cb1a0e 0x4c41e18689005e 0x30c108821707ae)))) (q (q (q (w 0x14d41b2817302ee 0x179c05b8041185e 0x31d4266801b166e 0x245404a883908de) (w 0x1a7c05080330076 0x28043098082805f 0x335408c811b118a 0x2ef4071883916ae)) (q (w 0x44055853b0982 0x24e4046802f0a2e 0x25423784cd125e 0xec34f89150142) (w 0x46c09d402f8066 0xe3409a85ff0a6a 0x64c04d868f0c22 0x58c656861b177a))) (q (q (w 0x11bc01785ad0796 0x24540508095099a 0xcc01d83650d3e 0x400b88b4805f) (w 0xbd409a4031919a 0x1dd421b8107070e 0x4c401e83c30102 0x298c1088173066e)) (q (w 0x6f423687e90186 0xfc02f89a11666 0x25cc31886330cda 0x17845ed89bd0026) (w 0x13440bb88070036 0x5e446588d30b2a 0xf601780330076 0x6ac59984170215))))) (q (q (q (w 0xf44688a570612 0x6c46588d30b2a 0x19c426881791032 0xbc01880330076) (w 0x185c6468170807b 0xbc410403f8c22 0x5c40f408d807a 0x23404ac001002f)) (q (w 0x2d40c1403d807a 0x165432783550fc2 0xbfc02d80fa811b 0xbc0188adb1412) (w 0x16e008846709f2 0x28144688199118d 0xecc249877900b6 0x18cc31d8473027a))) (q (w 0x22b4052810919aa 0x10e427c80bf011a 0x1d4c46a88dd0a66 0x13440b588550062) (w 0xbc019803b0022 0xb7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980123703),(1,8322211925),(2,544992185599828009),(3,125358754955364),(4,1032518464258537472568622391337),(5,139104865665236),(6,14631420108),(7,14430150857),(8,16980353230),(9,9335083946572208734248),(10,9798992004),(11,139101174169654),(12,38387195256940211869229097),(13,139102919524567),(14,14362280022),(15,11073994836),(16,876608),(17,886398317425758365056938467369),(18,1071983719807115465),(19,16711876648),(20,15369674953),(21,1031427681042202664),(22,9187451443338280116276),(23,139102448984129),(24,139102448681024),(25,2072663),(26,76473118375285377283366964),(27,127008962437172),(29,14362288214),(30,9335088450171836104825),(31,614090199279714842849350058170),(32,16980222140),(33,136904566833206),(34,13134568225872584286281),(35,125732122491488924701327367),(37,9076770979996406718599),(38,963886880704634934),(40,9335083923479846879284),(42,14362550358),(43,16711860310),(44,614085362801569509209841533000),(45,5131996863301389433757081069494325),(46,1753174),(48,1071983719337287833),(49,1121506268646277172),(50,1117015317564457080),(51,84121834545192),(52,7084238830028674629696),(53,139104865665144),(54,84121834528808),(56,14429986936),(57,1044931881580167208),(58,7969930299079226761256),(59,136903493492919),(60,12953460776),(61,125905154768936),(62,386578382959305066761281567924922548912145),(63,90170222338100),(65,36890438116140012752975411010901966900),(66,255046176679795873351960272937),(67,103364361871412),(68,127008962355252),(69,3726625148993387438100),(71,589330793846625478553500041268),(72,2109625644049759195789689912344598),(73,314467903544975822718402609183),(74,16980123800),(75,9076766458802043297844),(76,108202661339699891323461673),(79,16913473660),(81,9150553418602596302968),(83,14227767360),(84,1121531562515169320),(85,1139532216189657287),(86,139102583947416),(87,16712015912),(88,2064508),(89,16711360552),(91,71335109796399013651095592),(92,16980582614),(94,466888511384669673117611231649598252949543),(97,42041622584879716089621190415668609065),(98,2194779064678083270399406005850651511393993870391449272324),(99,84122639949876),(101,1139527264225919060),(102,1135033558458220609),(103,1044926384022028328),(104,257522661221262924919569956886),(105,69823399088004176815374468),(106,846760851511083048),(108,117108257234996),(109,69824827531329),(110,139104194699465),(112,9076667382909312073768),(114,3800484190580992712726),(115,16913006713),(118,11879686184),(121,14647106643980540108804),(122,31133049917338539434254367),(123,136905708314664),(124,8377402720568368475406257415856166),(125,15638241320),(128,8486529200182671515712),(130,824242854582845526),(134,128108474212392),(135,15638257704),(137,11879702568),(138,90718635196456),(139,100617059360808),(142,1108012517094187048),(144,262470492295739760873408970758),(146,136903426236500),(147,9335097462319430082761),(148,113945095885355379990126633),(150,14429651064),(151,1130522268155822230),(153,139102986289204),(154,76473265944738765915865238),(155,103669226418631032005124134),(156,4612077878327770497053),(160,8120885333),(162,1049422835011190824),(163,11363757328498919055401),(164,1044931881714614312),(166,792724804889280552),(168,7969916788280344510597),(170,1026915284114505769),(171,774709854475821097),(173,999917878962077875),(174,257522661737848336671320621092),(175,5030488230267736517742854200860694),(176,657599221734514753),(177,1044962121573015688),(178,968374537145335961),(179,257513593465923049908695498769),(180,16710942784),(182,8486204891529061244949),(184,12483698728),(189,69219342092163468086386729),(192,81922072674356),(194,9187523500929902125108),(196,12618144960200965808201),(198,70126183859667699789512744),(202,2630071402835252347068176785925259132178731207275862605828),(203,139103724937380),(205,1107986123714625588),(207,139102651064508),(209,113945317250806006073974825),(213,120960776331471),(219,767554863178799545422083964932),(222,206716307038249),(227,76472970778817538450620616),(228,1022571721747150195295640870967),(229,16711753881),(231,136352327770232),(235,131407143190700),(244,9335097462319832858797),(248,67103352950434544265363508),(249,6288096687799387399363561903341623),(258,139102986395700),(261,15301640256),(268,138555176247361),(269,12483674284),(270,7084410015748688412725),(273,136347764326487),(276,1026935627428962436),(281,1121515065478119476),(292,99136381775375726545518600),(296,8523368657784785150085),(297,11363577191111229612061),(298,26297162171439285639913479),(302,38388006922709194332610601),(305,31133049917338539434254358),(307,1031443076219510932),(318,3948067158065498464297),(321,1031444175731146949),(326,136904567349461),(328,16711983257),(329,1031424930250530868),(330,15385156547615750807578),(331,138552828133500),(333,12282388532),(334,12550823988),(335,12013690932),(336,25692699261630871540932613),(337,16912679033),(340,136904834859108),(341,12618144951404469870623),(342,139102651064453),(343,25692072022793869228113949),(344,1121501870599700534),(346,16711983319),(347,103914923008052),(350,97867541938228),(355,127008962617540),(358,125358687879268),(364,1117010369560707136),(367,9076662876008936013876),(369,103064763508823717417771046),(374,8523368657784918974599),(375,109959551975489),(376,117111746928773),(377,12544240881519320178708),(381,65894427067769522454855813),(382,139103590490288),(384,9076694401206528942132),(388,10268180508),(392,11363649245956488470569),(395,16711352392),(396,968387732627185817),(398,106115557081140),(401,139100906020916),(406,16644751446),(410,16711688264),(414,86871686774814),(415,689120020609605717),(423,1139548157161881652),(424,8449599697538193727694),(432,1031444175261311109),(433,116556621840449),(442,136902620020800),(454,139103120851149),(463,139100905914420),(466,124807187562548),(468,711652309847171095),(469,8412688192242478899252),(471,7969952822025367101492),(474,1139542110049198132),(481,968358592548855860),(484,1139528917520162868),(490,135802303709236),(491,864795044049289269),(499,74659729681894429093560372),(502,9150490368207477612664),(509,138555109081153),(510,107598198429891477224464425),(522,136901412061238),(528,1031442525657964679),(536,16980582613),(538,8191327264456335212694),(542,10201071646),(545,12953501750),(560,10671554624),(605,999917878962077846),(608,118211393167510),(619,16711868569),(633,968378385771675798),(637,119688268305299409180672066),(658,31133566511758590756855849),(699,1062963875161702575),(728,16711139400),(729,16644579448),(750,31133566412661804285370376),(770,131407076245678),(777,257522661737839316826474324009),(825,16643981376),(840,70126147164364328548991125),(852,3481897),(854,1787965337157812228),(857,1823994134176776196),(862,3514653),(875,9076694401208206639236),(880,136347831435329),(896,1135043454063018049),(905,1783483730447679532),(906,10201571393),(907,1819512527466643500),(909,100063947268150),(910,1139547059999326328),(913,11437373174605322559519),(917,19647332235247981995261972),(925,3547447),(936,702645113142878293),(954,864771401797632064),(1005,126034354072493372836585513),(1006,127007083143303),(1036,67),(1042,125907571515525),(1067,1491011),(1079,16712007893),(1111,1040449724912705683),(1189,12618036868861838114889),(1195,3383607),(1209,139104798736604),(1213,14563606600),(1223,2941271),(1224,2548021),(1228,3416405),(1245,136904768684215),(1248,2040023),(1253,968384434159108228),(1277,117658012532800),(1282,3383655),(1286,13171443699621292458022),(1323,8412616123095850721344),(1329,3514697),(1335,1139538264443338916),(1336,31133566403654604560826376),(1343,1121531562716471449),(1348,215426352397781691466688806934),(1363,16712122581),(1364,2040039),(1365,105565935476894),(1368,1108003719927611542),(1376,2040009),(1389,139105000005820),(1415,16712007863),(1432,108202698242201285109932073),(1433,981897982156210240),(1451,10268688414),(1490,139103590383803),(1491,16711983305),(1507,1067478469435760772),(1509,11437445232199360462895),(1515,16711606425),(1517,139105000005852),(1525,16711983320),(1527,36573843348953219870400532),(1545,16711852215),(1559,122060556394697),(1571,8560329700476840386693),(1576,9076770979996205965462),(1585,16712007895),(1594,120960709157065),(1599,8191327264457945718919),(1600,972895730904801415),(1609,16711983287),(1617,136903493345433),(1642,999917328065290393),(1663,139103791849648),(1664,139102651064468),(1672,1032256),(1680,215421516141055859897210675204),(1681,139102651064516),(1688,136904768159798),(1700,999917878961954963),(1705,139104060407987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1ec01a83a514dd 0x7cc0d1403581f6 0x1fac39d83550252 0x35241498774811b) (w 0xd40de808d115a 0x13442998c7f08ce 0x21c3ba408d8022 0x180401f409b81aa)) (q (w 0x2863438323073e 0x26c0de80090fc1 0x16c04688d10142 0x134463f816b10aa) (w 0x4423385330c9a 0x2374019803b007a 0x232c46985950062 0x260178821005e))) (q (q (w 0x60008179002d 0x7a40ab40098012 0x168c2a6819706c2 0x2fba009c013058e) (w 0x4c4688a570b36 0xc44658009017e 0x2ccc02082ff0612 0x134400d802f0356)) (q (w 0x922009c0330076 0x193c1d987e914c6 0x95c02f88d10b16 0x185c08e858d0b46) (w 0x1a242ff86310c22 0x11b42f380130266 0x6c0d588071666 0x2432284d102ee)))) (q (q (q (w 0xc446580330076 0x40178821005e 0x18404a88208027 0x2400980110bfa) (w 0x2601780330076 0x30a009c5b9024d 0x11bc0b9817707ae 0x10423780b71042)) (q (w 0x6c63a8b330bce 0x24019803b099a 0x3fc4104017805e 0x94409a80490eea) (w 0x11bc2d683cb02c6 0x6c63a8b330bce 0x3a409a403d899a 0x6fc59882d10766))) (q (q (w 0x28143f5873b06aa 0x25c456864f0fbe 0x4044b988dd10aa 0x4c46888d30a92) (w 0x14d4099846f016e 0x179c01e8017185e 0x6c63a802f1666 0xcc01d8009099a)) (q (w 0x4e000802f1042 0xd54412861311a1 0x165c45687750106 0x3fc08d811910aa) (w 0x5ac03a8c7f19aa 0x1304299846f099a 0x4405580311042 0x2374019803b0012))))) (q (q (q (q (w 0x9200bc013005e 0x234a012c5330bfa 0x44012802f002e 0xcc01d80090026) (w 0x12c04e40098002 0xf241d5817d002a 0x181413283d704b6 0x14d40a5866d007e)) (q (w 0xe3421989730d12 0xa0c0e38bc70452 0x1204326819f0356 0xab400785131a02) (w 0x24262801b1a46 0x582009c0330076 0x131424082ed0192 0x4c680869f1072))) (q (q (w 0xcc01d8009055a 0xbb40648014802f 0x4c00b8821004b 0xab42628d010902) (w 0x4019803b0012 0x1794076861a8003 0x108400a400981f6 0x5ec0044013904a)) (q (w 0x10dc06c86370102 0xa0c13385e3093e 0x5cc23682f102ee 0x4073400989ba) (w 0x20bc0118826802f 0x5e400082a28047 0x31c16f4001802e 0x14c0c6401781fa)))) (q (q (q (w 0x42421a402f819e 0x110c456403189a2 0xf614781468077 0x24aa012c4810049) (w 0x5cc0964049832e 0x14e555821c8097 0xe3400d81ab0019 0x19b4302803e80b7)) (q (w 0xab40048689004a 0x14cc488800f1a02 0x1942f3853f0a5e 0x122004c4d100b6) (w 0x30c3958187031e 0x96408836504e6 0x230430b8269055d 0x230201fc4f30c0a))) (q (q (w 0x9a42bf82af02ca 0xfc087861b0c22 0xfe2f38d53026a 0x126074810902bd) (w 0x12401f80bf0049 0xd241eb80530012 0x14fc43285e70082 0x14cc29a806502ee)) (q (w 0x2124186836500b6 0x12c27c800989a2 0x270438089c1025a 0xd42012c9c1128e) (w 0x20a201fc52f0a66 0x1c446c404b8ea2 0x9609684d7004a 0x1314289803f00b5)))))) (q (q (q (q (q (w 0x144c0048946807f 0x1d61fd8071906a 0x5ac408807d10c9 0x2438e843902ee) (w 0x23b449d8025128e 0xfec41a8849061a 0x1cbc4ab86bd1796 0x244405f82530e4e)) (q (w 0x19cc147884900ea 0x28340224025926a 0x24ac2ec85490b22 0xb6c0298adb0d16) (w 0x18cc31d83b3036a 0x314466a803102d6 0x2444004871d0a66 0xd944818071128e))) (q (q (w 0x42432489350ce6 0x20d401288c109a2 0x22012c67307f6 0x17f403040318e3a) (w 0x251c004871d008b 0x2601288350ce6 0x244a2869d0ce5 0x13040184009928e)) (q (w 0x244442488350092 0x23643808009001e 0x1ab2004c9470b66 0x3202007c0f101d6) (w 0x5cc004402589a2 0x33449c4009906a 0x264e080088063 0x1b840048223123d)))) (q (q (q (w 0xa3c0df80d08093 0x126024867280a7 0x4dc24781890241 0x1861dc847505c6) (w 0x1c641381791195 0xea203ac28f01e9 0xa3c1318075067a 0x5e4609881e80fb)) (q (w 0x12426d80268103 0x12400480b88107 0x2f6c3188a6e811b 0x2405c809e812b) (w 0x23410c409b8092 0x10c456088f6811b 0x24ba04ec003013e 0xc2014c9070052))) (q (q (w 0x1182018c0491552 0x740b4807d02d6 0x20b203ec0490012 0x2d5a050c04917d6) (w 0x21403a80a10d3a 0x2400e807d0062 0x1d6338804909b6 0x1f64568ca31041)) (q (w 0x21602480810e2a 0x1f40428bd70e35 0x12404d80750102 0x264439140758106) (w 0x2084046883880fb 0x20602483350166 0x124004809d0039 0x21618b80488107))))) (q (q (q (q (w 0x5a4688825d00d1 0x1a60428049066a 0x21a2014c69d0051 0xa400c831100fa) (w 0x5ac0348031061e 0x2040418671010a 0x6603a8009003a 0xa64138077103d)) (q (w 0x640148bd70829 0x27a00cc04900ea 0x29c41480cb06c6 0x2a2200cc0490032) (w 0x14ac1aa82ab017a 0x197440b83a9051e 0x324c688816f103e 0xee400c84750006))) (q (q (w 0x208400e8aa9105e 0xa602480090166 0x394698816f0751 0x744108029105a) (w 0x2cc41780af0032 0xa60248aa90012 0x12405980db1071 0x2400e80190052)) (q (w 0x252c4c780228053 0x16641ee85270be6 0x1c9c34981c88047 0xd341a98717007a) (w 0x2aa401184fb00c2 0x3cc0df80210006 0xee402980ef0d66 0xa8402481690b32)))) (q (q (q (w 0x11d414782551032 0xa4004801d0032 0xa3c09c83091a22 0x2400e80190006) (w 0x10c0bc82b08047 0x652011c0490046 0x5743d587b30382 0x152428080bb0182)) (q (w 0x22c1c5818f07fa 0x1664011820b0a4a 0xc024802102d2 0x24014801d0032) (w 0x64001869d0043 0x20e4011c009003a 0x22c0b9816c8063 0xa455486590552))) (q (q (w 0x12401884e90032 0x8c148892e807b 0x312011c0490062 0x11c28087650f72) (w 0x9f405d80c10fb6 0xe2c0c785490a4a 0xee42cc80230116 0xa4010830f007a)) (q (w 0x2400e80190006 0x8e02483170043 0x12401081cb00e1 0x8417740298046) (w 0x7400c80030052 0x12401181cb0012 0x22bc00a40098002 0x311c069401980de))))))) (q (q (q (q (q (q (w 0xf2200cc7dd0032 0xa344a240218012 0x252011c03f0002 0xa6004807b01f6) (w 0x44a2802300d5 0x2e9201ec09f0063 0x2e201fc0090646 0x1a7401e80310046)) (q (w 0xc600088348047 0x446c403d82f2 0x8e01e80230087 0x251a023c95701f1) (w 0x8e01180498002 0x8e01185b710dd 0x98c31186250121 0x632029c3b9037e))) (q (q (w 0x12fa030c01500da 0x1a600a89cb020e 0x15a035c9fb1055 0xa4441440578006) (w 0x4488406d8046 0x1b6011806d00df 0xa400884670069 0x2415e40298012)) (q (w 0x1c600480c6806b 0xa6a03ac009053d 0x2414e40778012 0x20600482b680fb) (w 0xe7a041c0090639 0x241a740858012 0x23600483ae8117 0xf0a048c0090769)))) (q (q (q (w 0x240c240958012 0x2760048d208137 0x66a04fc0090525 0x241ea40a18012) (w 0x2d600483e6814b 0x81205bc0090301 0x2409940b98012 0x14600480508177)) (q (w 0x18a01bc009006d 0x2404740638012 0x2f60048300811f 0x362044c0090111) (w 0x2411940bf8012 0x30e00481f08183 0x21a03dc00900f5 0x2408a40878012))) (q (q (w 0xb6004802c818b 0x1fa04bc009012d 0x240a2407f8012 0xae004802a818f) (w 0x5a064c00901a9 0x2407040178012 0x43421080608013 0x2c2065c07b00fe)) (q (w 0x14410d40298052 0xfc12d807500e2 0x4e17e80dd0026 0x2cc456d83b3025d) (w 0xdb4074862305fe 0x28143a582d10596 0x7bc38286a912ae 0x5dc408827300be))))) (q (q (q (q (w 0x134400089030b32 0x135c0df83430026 0x2c4036800300aa 0x15426b80430052) (w 0x4e036800302f2 0x2b4028c2b50061 0x4e05880230026 0xc02a84d70091)) (q (w 0x4e009806d1072 0x2d434886371561 0x13c01780230196 0x1fc0308067019e) (w 0x504370402f80f6 0x2cc017805d05b2 0x1cc0b8807d006a 0x5e403f806100ce))) (q (q (w 0x3ec03d856d0046 0x3ec6318030805f 0x13e0368013005e 0x20d407b8ba70169) (w 0xbc027882b0282 0x1b4011807b01f6 0x40e7402f8026 0x251a027c4d702f2)) (q (w 0x13a44a3405597d6 0x6fc023405580aa 0x434e8054808f 0xa4416c40558026) (w 0x8c0bc804f00aa 0x146028804f8026 0x1560a08beb1069 0x20e4030c69d08c1)))) (q (q (q (w 0x25ec2cc80530752 0x144415814100aa 0x4c036802f009e 0x2240eb808e8027) (w 0x449a402f8046 0x17401f82b5005e 0x1a7405880030bc2 0xa44009894700da)) (q (w 0x414888d90002 0x2aa4018402f82f2 0x4e009802f105e 0x3da007c00f036d) (w 0x3ec03d8023016a 0x133c054402f9582 0x446040318c82 0x207a027c013056a))) (q (q (w 0x13c02688c10522 0x240a009c0130046 0xa52026c82700c6 0x1b84014404f8246) (w 0x522014c02f0002 0x14603c8083022e 0x192400480310085 0x2601480130056)) (q (w 0x3ec017805105b1 0x4c015807b0046 0x22a004c0090052 0x134404b86d7025e) (w 0x1dc04f8105002e 0xfc00986490952 0xd940008945106a 0xad400089470d3a)))))) (q (q (q (q (q (w 0x24e40028946802f 0x1bc0048013006e 0x2c14b40058046 0x2634e80170046) (w 0x5c00480050659 0x10a002c0131926 0x4c6498005007a 0x2634e80b0800b)) (q (w 0x29fa005c1090141 0x2340aa4013814a 0x26c009862d046e 0x1405f84df14fe) (w 0x1416640138b86 0x245c0008006802f 0x2f418c8010800f 0x192404b800b0176))) (q (q (w 0x1e00280068017 0x1e00384a9002d 0x5e26885ad0031 0x1c002869d0415) (w 0x340128014800f 0x6c02080c9010e 0x3c389400d89a2 0x1a1c2338576801f)) (q (w 0x47a00ac0850022 0x53406280810146 0x33fc30b80c70122 0x16c032853f0bce) (w 0x340428113002a 0xd2006c4d11382 0x46408d82fb0072 0x2ac02c815b0146)))) (q (q (q (w 0xf7400d805b0022 0x54200ac4d709a2 0x1a41f680470766 0xdb431980950e8a) (w 0xbfc34489730262 0x14ec02085e70172 0x5c49a801500ca 0x9cc268801b02e6)) (q (w 0x5626b81771022 0xecc06181190975 0x24d453885dd030e 0x134402d8011008a) (w 0x13c007401989ae 0x6443a2874712ae 0x90c0b3836d0316 0x4402080bb05fe))) (q (q (w 0x17c00c853300ca 0x9cc00a89030716 0x24ec48888111092 0x8426b817702e6) (w 0x24d2007c14f0686 0x167c2c9804d002e 0x2c43288c1001e 0x2c400689c102d6)) (q (w 0x4b434e8819000e 0x2362005c001003a 0x4096817909ae 0x22005c00b00d6) (w 0x3600580098066 0x20d40bc800911b1 0xea2004c0010016 0x207c072800300c2))))) (q (q (q (q (w 0x1c4178829009a 0x2cc3268aa90016 0x2c3c01384db1582 0x2082007c009015e) (w 0x461ee8013066a 0x13401680930879 0x2c00384db0022 0x240b481bf0c9a)) (q (w 0x2741794011801e 0x1ee428281911332 0x264072852502ba 0xc560804d0027) (w 0x164c0df8011014e 0x1c00681690076 0x3c004864d0016 0x5d4025401190ae))) (q (q (w 0xc41788210a4a 0x2a9c092800d06ea 0x443218bd71582 0x1c0048aa9001e) (w 0x1e02480038016 0x2600188390166 0x24ba005c5b1000d 0x251a002c003000a)) (q (w 0x2dc26e80010182 0xc48a801f1072 0x364dd88c48003 0x248c007c9c1000d) (w 0xcfc29240118006 0x1c007805700c6 0x5600480010006 0x6fc16188570025)))) (q (q (w 0x2c00480010b26 0x3c02b8011000a 0x24e40018001000e 0x600180071552) (w 0x1c27285c30019 0x5441c40098006 0x4400280010012 0x1c55489390006)) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h58 h59 h64 h80 h81 h92 h112 h120 h122 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u92 92),(R u37 Z1879 37),(R u120 Z2842 120)⟩,⟨⟨(R Z294 u69 69),Z4021,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u120 Z1221 120),(R u121 Z2093 121),Z3192⟩,⟨⟨Z544,Z4109,Z544,Z544⟩,Z1501,Z2346,Z3505⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2641,Z3713⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3925 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z408 1),Z4042,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1274 121),(R Z2166 u122 122),(R u64 Z3277 64)⟩,⟨⟨Z619,Z4131,Z619,Z619⟩,Z1530,Z2382,Z3545⟩,⟨Z922,Z1754,Z2667,Z3756⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3949,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1128,(R u37 Z1969 37),(R u121 Z3028 121)⟩,⟨⟨Z479,Z4062,Z479,Z479⟩,(R (R Z1340 u92 92) u122 122),Z2221,Z3341⟩,⟨⟨(R Z692 u16 16),(R Z4160 u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,Z1559,(R u112 (R u80 Z2474 80) 112),Z3604⟩,⟨Z946,Z1787,Z2689,Z3792⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3974,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1168 85),(R (R Z2035 u48 48) u56 56),(R u57 Z3112 57)⟩,⟨⟨Z506,Z4082,Z506,Z506⟩,Z1393,Z2264,Z3446⟩,⟨(R u80 Z753 80),Z1596,Z2583,Z3651⟩,⟨(R Z988 u81 81),(R Z1839 u44 44),(R u120 Z2790 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3907,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1048 21),(R u101 Z1889 101),(R u120 Z2888 120)⟩,⟨⟨Z305,Z4026,Z305,Z305⟩,(R u120 Z1227 120),(R u121 Z2106 121),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z548,Z4114,Z548,Z548⟩,Z1510,(R u112 Z2356 112),Z3510⟩,⟨Z894,Z1723,Z2645,Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3929 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u101 Z1932 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1296,Z2170,Z3318⟩,⟨⟨Z660,Z4143,Z660,Z660⟩,Z1538,Z2400,Z3564⟩,⟨Z927,Z1758,Z2677,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3958,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),(R u37 Z1974 37),(R u121 Z3041 121)⟩,⟨⟨Z489,Z4066,Z489,Z489⟩,Z1358,Z2252,Z3384⟩,⟨⟨(R u80 Z700 80),(R Z4167 u127 127),(R u80 Z700 80),(R u80 Z700 80)⟩,Z1563,(R u57 Z2490 57),Z3616⟩,⟨Z959,Z1798,Z2693,Z3817⟩⟩,⟨⟨⟨Z176,(R Z3980 u127 127),Z176,Z176⟩,Z1182,(R u112 Z2048 112),Z3129⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,(R u21 Z1458 21),(R u112 Z2268 112),Z3460⟩,⟨(R u80 Z809 80),(R u64 Z1615 64),(R Z2592 u122 122),Z3658⟩,⟨Z995,Z1845,(R u120 Z2794 120),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R u101 Z1895 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z326 u5 5),Z4032,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1242 57),(R Z2139 u44 44),(R u64 Z3215 64)⟩,⟨⟨Z558,Z4121,Z558,Z558⟩,Z1514,(R u112 Z2366 112),Z3519⟩,⟨Z899,Z1732,Z2650,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3934 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z447 65),Z4052,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3323⟩,⟨⟨(R Z668 u69 69),Z4148,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1544,(R u112 Z2412 112),Z3570⟩,⟨(R Z933 u81 81),Z1763,Z2681,Z3780⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3964,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1143 21),(R u101 Z1995 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,(R (R Z1366 u28 28) u59 59),(R u112 Z2256 112),Z3408⟩,⟨Z736,Z1570,Z2551,Z3632⟩,⟨Z969,Z1808,(R u37 (R u21 Z2719 21) 37),Z3824⟩⟩,⟨⟨⟨Z183,Z3997,Z183,Z183⟩,Z1194,(R u120 (R u112 Z2057 112) 120),Z3158⟩,⟨⟨Z529,Z4100,Z529,Z529⟩,Z1470,(R u37 Z2287 37),Z3488⟩,⟨(R u80 Z815 80),(R u80 Z1640 80),Z2607,Z3666⟩,⟨(R Z1015 u28 28),Z1866,Z2806,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3920 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),(R u37 Z1906 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z377 u16 16),Z4036,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1256,(R (R Z2143 u44 44) u58 58),(R Z3237 u59 59)⟩,⟨⟨(R u80 Z592 80),Z4126,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1520,(R u112 Z2371 112),Z3525⟩,⟨Z906,Z1750,Z2657,Z3747⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3939 u12 12) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),Z1958,(R u121 Z2943 121)⟩,⟨⟨Z466,Z4057,Z466,Z466⟩,(R (R Z1336 u92 92) u122 122),Z2217,Z3328⟩,⟨⟨Z678,(R Z4153 u127 127),Z678,Z678⟩,Z1553,(R Z2434 u127 127),Z3578⟩,⟨Z942,Z1773,(R u120 Z2685 120),Z3786⟩⟩,⟨⟨⟨Z151,Z3968,Z151,Z151⟩,(R u85 Z1157 85),Z2009,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z501,Z4076,Z501,Z501⟩,(R Z1389 u92 92),(R u112 Z2260 112),Z3425⟩,⟨(R Z748 u16 16),Z1580,(R Z2563 u58 58),Z3641⟩,⟨Z980,Z1814,Z2753,Z3835⟩⟩,⟨⟨⟨Z189,Z4017,Z189,Z189⟩,(R u120 Z1215 120),(R u57 Z2074 57),(R u64 Z3172 64)⟩,⟨⟨(R Z533 u12 12),Z4104,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u85 Z1482 85),Z2329,Z3496⟩,⟨(R u112 (R u80 Z822 80) 112),(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),Z3707⟩,⟨(R Z1036 u92 92),Z1870,(R Z2829 u56 56),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3892,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u92 92),(R u37 Z1880 37),Z2851⟩,⟨⟨(R Z297 u69 69),Z4022,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u120 Z1223 120),(R u121 Z2096 121),Z3193⟩,⟨⟨Z545,Z4111,Z545,Z545⟩,Z1503,Z2347,Z3506⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),Z2642,Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3926 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u37 Z1912 37),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z414 1),Z4043,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1277 121),(R Z2167 u122 122),(R u64 (R (R Z3285 u48 48) u56 56) 64)⟩,⟨⟨Z621,(R Z4132 u127 127),Z621,Z621⟩,Z1533,Z2394,Z3559⟩,⟨Z923,Z1755,(R u120 Z2674 120),Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u37 Z1970 37),(R u121 Z3029 121)⟩,⟨⟨(R Z480 u12 12),Z4063,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1341,Z2222,Z3351⟩,⟨⟨(R Z694 u16 16),(R Z4161 u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1560,(R u112 (R u80 Z2476 80) 112),Z3613⟩,⟨Z954,Z1788,(R u120 Z2690 120),Z3810⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3975,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1170 85),(R u112 Z2042 112),(R u57 Z3117 57)⟩,⟨⟨Z507,Z4083,Z507,Z507⟩,(R u21 Z1449 21),Z2265,Z3451⟩,⟨(R u80 Z806 80),(R Z1603 u127 127),(R Z2588 u122 122),Z3652⟩,⟨Z989,(R Z1842 u44 44),(R u120 Z2791 120),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1050 21),(R u101 Z1890 101),(R u120 Z2895 120)⟩,⟨⟨Z308,Z4027,Z308,Z308⟩,Z1229,Z2117,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z551,Z4116,Z551,Z551⟩,Z1511,(R u112 Z2358 112),Z3512⟩,⟨Z896,Z1726,Z2646,Z3721⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3930 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1084 21),(R u101 Z1933 101),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z437 65),(R Z4049 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1305,Z2188,Z3319⟩,⟨⟨Z663,Z4145,Z663,Z663⟩,Z1539,Z2401,Z3566⟩,⟨Z929,Z1759,(R u120 Z2678 120),Z3775⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),(R u101 Z1985 101),(R Z3050 u127 127)⟩,⟨⟨Z492,Z4067,Z492,Z492⟩,(R (R Z1363 u28 28) u59 59),Z2253,Z3390⟩,⟨(R u80 Z709 80),Z1565,Z2511,Z3617⟩,⟨Z962,Z1799,Z2697,Z3820⟩⟩,⟨⟨⟨Z177,Z3985,Z177,Z177⟩,Z1187,(R u120 Z2049 120),(R u121 Z3137 121)⟩,⟨⟨Z524,Z4090,Z524,Z524⟩,(R u21 Z1462 21),Z2269,Z3463⟩,⟨(R u112 (R u80 Z810 80) 112),(R u64 Z1621 64),(R Z2593 u122 122),Z3661⟩,⟨(R Z1011 u28 28),Z1851,Z2796,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3917 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u101 Z1898 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z332,(R Z4033 u127 127),Z332,Z332⟩,(R u57 Z1245 57),(R (R Z2140 u44 44) u58 58),(R u64 Z3220 64)⟩,⟨⟨Z559,Z4122,Z559,Z559⟩,Z1517,(R u112 Z2367 112),Z3521⟩,⟨Z901,Z1734,Z2651,Z3742⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3935 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z449 65),Z4053,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1313 u58 58),(R (R Z2195 u44 44) u59 59),Z3325⟩,⟨⟨(R Z670 u69 69),Z4149,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1545,(R u112 Z2413 112),Z3572⟩,⟨(R Z934 u81 81),Z1765,Z2682,Z3782⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3965,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨Z498,Z4072,Z498,Z498⟩,(R Z1367 u59 59),Z2257,Z3410⟩,⟨Z741,Z1571,Z2557,Z3635⟩,⟨Z970,Z1809,(R u37 (R u21 Z2720 21) 37),Z3825⟩⟩,⟨⟨⟨Z186,Z4003,Z186,Z186⟩,Z1199,Z2064,(R u64 Z3161 64)⟩,⟨⟨Z530,(R Z4101 u127 127),Z530,Z530⟩,(R u85 Z1475 85),(R u37 Z2296 37),Z3489⟩,⟨(R u112 (R u80 Z816 80) 112),(R u80 Z1646 80),Z2610,Z3668⟩,⟨Z1018,Z1867,Z2823,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3922 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1907 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u80 Z396 80),Z4038,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u121 Z1265 121),Z2158,(R u64 Z3265 64)⟩,⟨⟨(R u80 Z596 80),Z4127,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1523,Z2372,Z3531⟩,⟨Z908,Z1751,Z2661,Z3749⟩⟩,⟨⟨⟨Z87,Z3940,Z87,Z87⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨⟨Z469,Z4058,Z469,Z469⟩,(R (R Z1337 u92 92) u122 122),Z2218,Z3331⟩,⟨⟨Z681,Z4156,Z681,Z681⟩,Z1554,(R u112 (R u80 Z2465 80) 112),Z3579⟩,⟨Z943,Z1774,(R u120 Z2686 120),Z3787⟩⟩,⟨⟨⟨Z154,Z3969,Z154,Z154⟩,(R u85 Z1159 85),Z2011,Z3105⟩,⟨⟨Z503,Z4077,Z503,Z503⟩,(R Z1390 u92 92),(R u112 Z2261 112),Z3427⟩,⟨(R Z749 u16 16),Z1584,(R Z2565 u58 58),Z3644⟩,⟨Z982,Z1817,Z2770,Z3841⟩⟩,⟨⟨⟨Z261,Z4018,Z261,Z261⟩,(R u120 Z1217 120),(R u57 Z2076 57),(R u64 Z3173 64)⟩,⟨⟨(R Z534 u12 12),Z4106,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u85 Z1488 85),Z2335,Z3500⟩,⟨(R u112 (R u80 Z823 80) 112),(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59),Z3708⟩,⟨(R Z1037 u92 92),(R u37 Z1873 37),(R Z2830 u56 56),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3895 u12 12),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u37 Z1885 37),(R Z2858 u127 127)⟩,⟨⟨(R Z298 u69 69),Z4023,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1224 120),(R u121 Z2100 121),Z3194⟩,⟨⟨Z546,Z4112,Z546,Z546⟩,Z1506,Z2348,Z3508⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2643,Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3927 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z420 1),Z4044,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1282 u81 81),(R Z2168 u122 122),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨Z622,Z4141,Z622,Z622⟩,Z1536,Z2395,Z3560⟩,⟨Z924,Z1756,Z2675,Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3953,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R u37 Z1971 37),(R u121 Z3039 121)⟩,⟨⟨(R Z481 u12 12),(R Z4064 u127 127),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1353,(R u112 Z2250 112),Z3352⟩,⟨⟨(R Z695 u16 16),Z4165,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1561,(R (R u112 Z2482 112) u128 128),Z3614⟩,⟨Z956,Z1796,(R u120 Z2691 120),Z3813⟩⟩,⟨⟨⟨Z174,Z3978,Z174,Z174⟩,(R u85 Z1171 85),(R u120 Z2043 120),(R u57 Z3118 57)⟩,⟨⟨Z508,Z4084,Z508,Z508⟩,(R u21 Z1452 21),(R u112 Z2266 112),Z3456⟩,⟨(R u112 (R u80 Z807 80) 112),Z1606,(R Z2589 u122 122),Z3653⟩,⟨Z990,(R Z1843 u44 44),(R u120 Z2792 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3911,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1057 21),(R u101 Z1891 101),(R u120 Z2897 120)⟩,⟨⟨Z309,Z4029,Z309,Z309⟩,Z1235,Z2135,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z554,Z4117,Z554,Z554⟩,Z1512,Z2361,Z3515⟩,⟨Z897,Z1727,Z2647,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3932 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z441 65),Z4050,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3321⟩,⟨⟨(R Z665 u69 69),Z4146,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1541,(R Z2406 u48 48),Z3568⟩,⟨(R Z930 u81 81),Z1760,(R u120 Z2679 120),Z3776⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3960 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1141 21),(R u101 Z1986 101),Z3052⟩,⟨⟨Z495,Z4068,Z495,Z495⟩,(R (R Z1364 u28 28) u59 59),(R u112 Z2254 112),Z3399⟩,⟨Z722,Z1566,(R u121 Z2516 121),Z3619⟩,⟨Z967,Z1800,(R u37 (R u21 Z2710 21) 37),Z3821⟩⟩,⟨⟨⟨Z181,Z3987,Z181,Z181⟩,Z1188,(R u120 (R u112 Z2051 112) 120),(R u121 Z3138 121)⟩,⟨⟨Z525,Z4097,Z525,Z525⟩,(R u21 Z1464 21),(R u37 Z2278 37),Z3465⟩,⟨(R u112 (R u80 Z812 80) 112),(R (R Z1627 u16 16) u28 28),Z2594,Z3663⟩,⟨(R Z1013 u28 28),Z1857,Z2797,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3918 u12 12),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2908 120)⟩,⟨⟨(R Z347 u69 69),Z4034,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u57 Z1248 57),(R (R Z2141 u44 44) u58 58),Z3227⟩,⟨⟨Z560,(R Z4123 u127 127),Z560,Z560⟩,Z1518,(R u112 Z2368 112),Z3522⟩,⟨Z903,Z1735,Z2655,Z3743⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3937 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨⟨Z455,Z4054,Z455,Z455⟩,(R (R Z1314 u28 28) u58 58),(R Z2196 u59 59),Z3326⟩,⟨⟨Z671,Z4151,Z671,Z671⟩,Z1546,(R u112 Z2415 112),Z3574⟩,⟨Z936,Z1770,Z2683,Z3783⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,Z1154,(R u101 Z1997 101),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z499,Z4073,Z499,Z499⟩,Z1384,Z2258,Z3412⟩,⟨(R Z745 u16 16),Z1572,Z2560,Z3637⟩,⟨Z971,Z1811,(R u101 (R u85 Z2736 85) 101),Z3830⟩⟩,⟨⟨⟨Z187,Z4011,Z187,Z187⟩,(R Z1206 u56 56),(R u57 Z2067 57),(R u64 Z3162 64)⟩,⟨⟨Z531,(R Z4102 u127 127),Z531,Z531⟩,(R u85 Z1478 85),Z2299,Z3491⟩,⟨(R u112 (R u80 Z819 80) 112),(R (R Z1654 u92 92) u128 128),Z2613,Z3670⟩,⟨Z1027,Z1868,Z2824,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3923 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨⟨Z402,Z4039,Z402,Z402⟩,(R u121 Z1268 121),Z2161,(R u64 Z3268 64)⟩,⟨⟨(R u80 Z602 80),Z4128,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1524,Z2374,Z3540⟩,⟨Z920,Z1752,Z2662,Z3752⟩⟩,⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R u85 Z1111 85),(R u37 Z1960 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z477,Z4059,Z477,Z477⟩,(R (R Z1338 u92 92) u122 122),Z2219,Z3337⟩,⟨⟨Z689,Z4157,Z689,Z689⟩,Z1556,(R u112 (R u80 Z2468 80) 112),Z3591⟩,⟨Z944,Z1782,Z2687,Z3789⟩⟩,⟨⟨⟨Z157,Z3970,Z157,Z157⟩,(R u85 Z1166 85),Z2018,(R u57 Z3106 57)⟩,⟨⟨Z504,(R Z4078 u127 127),Z504,Z504⟩,(R Z1391 u92 92),(R u112 Z2262 112),Z3428⟩,⟨(R u80 Z751 80),Z1585,(R Z2567 u58 58),Z3645⟩,⟨(R Z983 u81 81),Z1818,Z2771,Z3854⟩⟩,⟨⟨⟨Z262,Z4019,Z262,Z262⟩,(R u120 Z1218 120),(R u57 Z2080 57),(R u64 Z3174 64)⟩,⟨⟨Z541,Z4107,Z541,Z541⟩,Z1496,Z2336,Z3501⟩,⟨(R u80 Z824 80),(R u37 (R u1 Z1678 1) 37),(R Z2619 u59 59),Z3710⟩,⟨Z1038,(R u37 Z1875 37),(R u120 Z2838 120),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2886 120)⟩,⟨⟨Z300,Z4024,Z300,Z300⟩,(R u120 Z1226 120),(R u121 Z2102 121),Z3204⟩,⟨⟨Z547,(R Z4113 u127 127),Z547,Z547⟩,Z1507,(R Z2353 u48 48),Z3509⟩,⟨Z883,Z1712,Z2644,Z3718⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3928 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1082 21),(R u37 Z1914 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z429,Z4047,Z429,Z429⟩,Z1288,(R Z2169 u122 122),Z3317⟩,⟨⟨(R Z644 u5 5),Z4142,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1537,Z2399,Z3563⟩,⟨Z925,Z1757,Z2676,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R u121 Z3040 121)⟩,⟨⟨Z488,Z4065,Z488,Z488⟩,Z1355,Z2251,Z3375⟩,⟨⟨(R Z697 u16 16),(R Z4166 u127 127),(R Z697 u16 16),(R Z697 u16 16)⟩,Z1562,Z2488,Z3615⟩,⟨Z957,Z1797,(R u120 Z2692 120),Z3816⟩⟩,⟨⟨⟨Z175,Z3979,Z175,Z175⟩,Z1180,(R u120 (R u112 Z2045 112) 120),(R u57 Z3124 57)⟩,⟨⟨Z511,Z4088,Z511,Z511⟩,(R u21 Z1456 21),(R u112 Z2267 112),Z3458⟩,⟨(R u80 Z808 80),(R u64 Z1610 64),(R Z2591 u122 122),Z3656⟩,⟨Z992,(R Z1844 u44 44),(R u120 Z2793 120),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1894 101),(R u120 Z2901 120)⟩,⟨⟨(R Z323 u5 5),Z4031,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1239 57),(R (R Z2138 u44 44) u58 58),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z556,Z4119,Z556,Z556⟩,Z1513,Z2365,Z3517⟩,⟨Z898,Z1729,Z2649,Z3724⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3933 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1102,(R u101 Z1936 101),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z443 65),Z4051,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3322⟩,⟨⟨(R Z666 u69 69),(R Z4147 u127 127),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1542,(R u112 Z2409 112),Z3569⟩,⟨(R Z932 u81 81),Z1761,(R u120 Z2680 120),Z3778⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3963,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z496,Z4069,Z496,Z496⟩,(R (R Z1365 u28 28) u59 59),(R u112 Z2255 112),Z3403⟩,⟨Z724,Z1569,Z2541,Z3620⟩,⟨Z968,Z1801,(R u37 (R u21 Z2716 21) 37),Z3823⟩⟩,⟨⟨⟨Z182,Z3993,Z182,Z182⟩,Z1193,(R u120 (R u112 Z2054 112) 120),(R u121 Z3150 121)⟩,⟨⟨Z528,Z4098,Z528,Z528⟩,(R u21 Z1467 21),(R u37 Z2284 37),Z3467⟩,⟨(R u112 (R u80 Z813 80) 112),(R u80 Z1635 80),Z2598,Z3665⟩,⟨(R Z1014 u28 28),Z1865,Z2799,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3919 u12 12),Z35,Z35⟩,(R u85 Z1066 85),Z1905,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z352 u69 69),Z4035,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),(R Z2142 u58 58),Z3231⟩,⟨⟨Z564,Z4125,Z564,Z564⟩,Z1519,(R u112 Z2369 112),Z3524⟩,⟨Z904,Z1749,Z2656,Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3938 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),Z1957,(R u121 Z2942 121)⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,Z1331,Z2215,Z3327⟩,⟨⟨Z677,Z4152,Z677,Z677⟩,Z1547,(R u112 Z2417 112),Z3577⟩,⟨Z941,Z1771,(R u120 Z2684 120),Z3784⟩⟩,⟨⟨⟨Z148,Z3967,Z148,Z148⟩,(R u85 Z1156 85),(R u101 Z1998 101),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z500,Z4074,Z500,Z500⟩,(R Z1388 u92 92),Z2259,Z3424⟩,⟨(R Z747 u16 16),Z1573,(R Z2562 u58 58),Z3639⟩,⟨Z972,Z1813,(R u101 (R u85 Z2742 85) 101),Z3833⟩⟩,⟨⟨⟨Z188,(R Z4015 u127 127),Z188,Z188⟩,Z1213,(R u57 Z2070 57),Z3166⟩,⟨⟨Z532,Z4103,Z532,Z532⟩,(R u85 Z1481 85),Z2325,Z3495⟩,⟨(R u112 (R u80 Z821 80) 112),(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59),Z3696⟩,⟨Z1031,Z1869,(R Z2827 u56 56),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3924 u12 12),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1077 21),(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨⟨Z406,Z4040,Z406,Z406⟩,(R u121 Z1271 121),(R Z2164 u122 122),(R u64 Z3271 64)⟩,⟨⟨(R Z615 u92 92),Z4130,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1527,Z2375,Z3543⟩,⟨Z921,Z1753,Z2663,Z3754⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3946,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),(R u37 Z1961 37),(R u121 Z3027 121)⟩,⟨⟨Z478,Z4060,Z478,Z478⟩,(R Z1339 u122 122),Z2220,Z3339⟩,⟨⟨Z690,Z4158,Z690,Z690⟩,Z1558,(R u112 (R u80 Z2470 80) 112),Z3598⟩,⟨Z945,Z1785,Z2688,Z3791⟩⟩,⟨⟨⟨Z160,Z3973,Z160,Z160⟩,(R u85 Z1167 85),Z2024,(R u57 Z3111 57)⟩,⟨⟨Z505,Z4079,Z505,Z505⟩,(R Z1392 u92 92),Z2263,Z3445⟩,⟨(R u80 Z752 80),Z1591,Z2579,Z3649⟩,⟨(R Z985 u81 81),Z1822,(R Z2777 u56 56),Z3858⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4020,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1219,(R u57 Z2083 57),(R Z3183 u58 58)⟩,⟨⟨Z542,Z4108,Z542,Z542⟩,Z1500,Z2339,Z3503⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),Z2639,Z3712⟩,⟨(R Z1039 u92 92),(R u37 Z1876 37),(R u120 Z2839 120),Z3883⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
