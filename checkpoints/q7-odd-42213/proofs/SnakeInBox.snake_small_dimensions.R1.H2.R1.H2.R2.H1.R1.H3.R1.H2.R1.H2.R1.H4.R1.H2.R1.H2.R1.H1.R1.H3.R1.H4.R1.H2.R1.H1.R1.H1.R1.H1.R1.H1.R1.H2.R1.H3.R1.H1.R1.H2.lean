import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2695589 : Store4 := (node (node (node (node (node (lf 57349) (lf 103366442524836) (lf 123710025195735) (lf 3227975)) (node (lf 5704425491) (lf 4362592315) (lf 13429734148748914294828) (lf 3342703)) (node (lf 29139809902597) (lf 6241755205) (lf 1007675) (lf 100067638165556)) (node (lf 4094009381) (lf 47834326425623) (lf 3408153) (lf 4094009381))) (node (node (lf 11074084997) (lf 106115288719541) (lf 9445746397715736690848) (lf 3375445)) (node (lf 2080563219) (lf 105015911309471) (lf 7584211023) (lf 3473785)) (node (lf 1026919682631049348) (lf 7449862223) (lf 7449862207) (lf 136351656640566)) (node (lf 11879702695) (lf 8255152219) (lf 3309863) (lf 11879702695))) (node (node (lf 13356032135) (lf 4228341811) (lf 129757943210148) (lf 3375457)) (node (lf 100615985488007) (lf 9445602264933595545776) (lf 141303419347121) (lf 3473791)) (node (lf 100616656707719) (lf 62128917192721) (lf 1157563659344281824) (lf 1966192)) (node (lf 62126769446953) (lf 68725987057741) (lf 3309873) (lf 62126769446953))) (node (node (lf 44531361882121) (lf 68723839311917) (lf 132506789388457) (lf 3539301)) (node (lf 1279072873453092876) (lf 56630687948871) (lf 2039991) (lf 117658348077086)) (node (lf 8560118009301034123428) (lf 1744981) (lf 3547567) (lf 125359358771296)) (node (lf 132504104607889) (lf 53332690034775) (lf 3277119) (lf 132504104607889)))) (node (node (node (lf 1106053) (lf 846777897163456660) (lf 123710025097375) (lf 3195211)) (node (lf 696341) (lf 4362592287) (lf 132507057823949) (lf 3457393)) (node (lf 55528357404677) (lf 14027432133) (lf 1711436586065690716) (lf 125356405981236)) (node (lf 15906218149) (lf 1540278906820018198) (lf 3522841) (lf 15906218149))) (node (node (lf 1543577607) (lf 136902151184567) (lf 1876069) (lf 3539285)) (node (lf 3691241495) (lf 35738356260913) (lf 13503521126143398363182) (lf 3219847)) (node (lf 30239321546759) (lf 14966989007) (lf 210014103650366) (lf 117660629778496)) (node (lf 8781505959783715618958) (lf 6107586587) (lf 3424553) (lf 8781505959783715618958))) (node (node (lf 1140924421) (lf 104466222637210) (lf 61029808365639) (lf 3490145)) (node (lf 153933104447496) (lf 9445602263833815416992) (lf 9445818464107209818288) (lf 1179664)) (node (lf 1384489) (lf 123709085573265) (lf 3187075) (lf 123159530176596)) (node (lf 91882494582086001678942224) (lf 6241820749) (lf 3375413) (lf 91882494582086001678942224))) (node (node (lf 7674638256168252850316) (lf 8389107765) (lf 1080992019110461608) (lf 3457383)) (node (lf 10551960982613777399830) (lf 127008023109831) (lf 2039929) (lf 131951999451166)) (node (lf 385069) (lf 1531274456545771540) (lf 3326217) (lf 126459138850916)) (node (lf 3959873587) (lf 6510338135) (lf 3375425) (lf 3959873587)))) (node (node (node (lf 1409359877) (lf 34638307581975) (lf 1585320401457348688) (lf 3342667)) (node (lf 3556941829) (lf 4228309023) (lf 139104127590573) (lf 3391859)) (node (lf 99517413531813) (lf 15906611405) (lf 141304224653501) (lf 105565330604086)) (node (lf 4228259887) (lf 123709622509781) (lf 3522847) (lf 4228259887))) (node (node (lf 2617434119) (lf 136901614280873) (lf 1603340847750594628) (lf 3473751)) (node (lf 5838921751) (lf 175926223028272) (lf 62129856946225) (lf 3441021)) (node (lf 56628540203047) (lf 13893165199) (lf 141304224751809) (lf 131954281152576)) (node (lf 62126769446959) (lf 68725987057755) (lf 3195179) (lf 62126769446959))) (node (node (lf 79174032212100) (lf 68723839311931) (lf 1612349146651181094) (lf 3195235)) (node (lf 18790662152) (lf 55531042021381) (lf 1007699) (lf 136349106503696)) (node (lf 26940786647049) (lf 1080978823360118928) (lf 3260675) (lf 136353669906516)) (node (lf 106114751783057) (lf 123709890978005) (lf 3522869) (lf 106114751783057))) (node (node (lf 5570207763) (lf 139100906021045) (lf 68727060930661) (lf 3244397)) (node (lf 8191210140627843072142) (lf 745551) (lf 3080313) (lf 100066832859176)) (node (lf 1433773) (lf 121510599237781) (lf 3211535) (lf 136354877866086)) (node (lf 33538661834789) (lf 6510338079) (lf 3522881) (lf 33538661834789)))) (node (node (node (lf 4630683653) (lf 1396149973036613654) (lf 123709890961569) (lf 3293521)) (node (lf 117110136283269) (lf 106115691405471) (lf 1957999) (lf 3375481)) (node (lf 125905424130181) (lf 7449747535) (lf 139104060407996) (lf 123157516910646)) (node (lf 7449468967) (lf 123159866687700) (lf 3326245) (lf 7449468967))) (node (node (lf 11208302727) (lf 1116998273120780456) (lf 130307766132933) (lf 3211615)) (node (lf 47832446984199) (lf 106115557105825) (lf 1657386792662171696) (lf 3359103)) (node (lf 10847144912193109417990) (lf 62128917192783) (lf 141303956250849) (lf 1753174)) (node (lf 62125695672361) (lf 8389369947) (lf 3326251) (lf 62125695672361))) (node (node (lf 9961593105864873598982) (lf 35738221977645) (lf 132506789404901) (lf 3391845)) (node (lf 102265185853586) (lf 125908377182341) (lf 679987) (lf 100066161770526)) (node (lf 1333091880732491784) (lf 6107619411) (lf 3350935) (lf 126458199326806)) (node (lf 106114751766673) (lf 139103322218709) (lf 3473719) (lf 106114751766673))) (node (node (lf 10403111059) (lf 139100905971885) (lf 68727060930605) (lf 3211631)) (node (lf 123708011454609) (lf 14631420108) (lf 1024123) (lf 125355600674856)) (node (lf 1417261) (lf 118761551593620) (lf 3277079) (lf 138555109113976)) (node (lf 1387141674136125460) (lf 6376054863) (lf 3227973) (lf 1387141674136125460))))) (node (node (node (node (lf 155653) (lf 103366442524820) (lf 123710025195679) (lf 3293511)) (node (lf 3556941843) (lf 35738356211759) (lf 13429788193594314162220) (lf 3375473)) (node (lf 55528894308389) (lf 7315497029) (lf 8255135803) (lf 105565196386356)) (node (lf 7315234853) (lf 52232641372183) (lf 3424537) (lf 7315234853))) (node (node (lf 11074183301) (lf 101717107974313) (lf 9445746396616225063072) (lf 3391829)) (node (lf 3691175955) (lf 105015642808479) (lf 7584210991) (lf 3506553)) (node (lf 1368103) (lf 7449731087) (lf 210014909087838) (lf 138550679928886)) (node (lf 12819226791) (lf 6376087635) (lf 3326247) (lf 12819226791))) (node (node (lf 1122313) (lf 4228341787) (lf 127558718357668) (lf 3408225)) (node (lf 819742003734659206) (lf 9445602264933595545760) (lf 132507057660081) (lf 3506559)) (node (lf 127005875314855) (lf 12396644407632502292496) (lf 1157563659344281792) (lf 2031736)) (node (lf 62125695639569) (lf 6510321741) (lf 3326257) (lf 62125695639569))) (node (node (lf 44533509398537) (lf 8389140541) (lf 136904835899561) (lf 3359079)) (node (lf 1279072875734843412) (lf 56630687883271) (lf 1892567) (lf 123155906297886)) (node (lf 8560118005452542083208) (lf 51132995624981) (lf 3383707) (lf 126458870415456)) (node (lf 3691421747) (lf 6510338139) (lf 3309887) (lf 3691421747)))) (node (node (node (lf 1204357) (lf 1499191) (lf 122609976598687) (lf 3244363)) (node (lf 3556941829) (lf 4228341815) (lf 139104396091597) (lf 3482023)) (node (lf 55528894275589) (lf 14832771277) (lf 1711436586065690684) (lf 126455917625396)) (node (lf 15906349229) (lf 1540282755446259734) (lf 3244315) (lf 15906349229))) (node (node (lf 2617319431) (lf 136901614297257) (lf 59930162520133) (lf 3359063)) (node (lf 5838725143) (lf 1441187619047702576) (lf 132507192058063) (lf 3375485)) (node (lf 56628540153895) (lf 16040730831) (lf 1720442135247568958) (lf 123158187999296)) (node (lf 1450033) (lf 122060556427418) (lf 3457321) (lf 1450033))) (node (node (lf 2751537157) (lf 1548349) (lf 56631493189671) (lf 3514795)) (node (lf 153933104447496) (lf 1613893) (lf 9445818464106941382832) (lf 117657408552976)) (node (lf 26940786663461) (lf 132505178595473) (lf 3195139) (lf 125358553464916)) (node (lf 91882494649641645491191824) (lf 8389369941) (lf 3391797) (lf 91882494649641645491191824))) (node (node (lf 7674638256168252850312) (lf 8389107757) (lf 1117020816129425576) (lf 3539303)) (node (lf 88521357615255) (lf 126457663250566) (lf 3080313) (lf 136350046027806)) (node (lf 483373) (lf 1531270608053633044) (lf 3195149) (lf 131956697071716)) (node (lf 3691405331) (lf 53332690001951) (lf 3408193) (lf 3691405331)))) (node (node (node (lf 2483101701) (lf 1396149973036711974) (lf 193520556818524) (lf 3359055)) (node (lf 5704687637) (lf 4228243487) (lf 1080994217999302828) (lf 3424627)) (node (lf 125905692598437) (lf 1695823) (lf 140754468831452) (lf 1490998)) (node (lf 7449485359) (lf 136903762043093) (lf 3178789) (lf 7449485359))) (node (node (lf 4764917767) (lf 136902151184553) (lf 1603340847750594596) (lf 3490135)) (node (lf 47830836371475) (lf 175926223011888) (lf 62129856716849) (lf 3473789)) (node (lf 56628540137479) (lf 16040845519) (lf 141304224686305) (lf 136352327729216)) (node (lf 62125695688721) (lf 6510321755) (lf 3244331) (lf 62125695688721))) (node (node (lf 5167521805) (lf 4094124085) (lf 1612345298024710182) (lf 3309923)) (node (lf 18790645768) (lf 1459212463857246212) (lf 1007667) (lf 138548129792016)) (node (lf 1333091880732508196) (lf 5839167571) (lf 3293443) (lf 138552693194836)) (node (lf 132504104607919) (lf 139103322218715) (lf 3359031) (lf 132504104607919))) (node (node (lf 1812127763) (lf 106115557138605) (lf 62129722662989) (lf 3309933)) (node (lf 106113677910161) (lf 181425459019852) (lf 3080313) (lf 105564391079976)) (node (lf 1532077) (lf 119311307415701) (lf 3522833) (lf 138553901154406)) (node (lf 29140480991253) (lf 6376087639) (lf 3547567) (lf 29140480991253)))) (node (node (node (lf 4630814725) (lf 11437260579116744491030) (lf 9445746397716005191888) (lf 3342673)) (node (lf 98966046916740) (lf 106115691372719) (lf 7584211047) (lf 3408249)) (node (lf 125906229502117) (lf 6375989319) (lf 1153060608667254972) (lf 125356540198966)) (node (lf 4228243471) (lf 136354006221012) (lf 3211559) (lf 4228243471))) (node (node (lf 13355786375) (lf 4228358203) (lf 130307766132901) (lf 3293535)) (node (lf 84023517546408279781031942) (lf 141300197728433) (lf 1657386792661942320) (lf 3383707)) (node (lf 100617059377319) (lf 53331750412305) (lf 141303956250817) (lf 1835104)) (node (lf 35737416605713) (lf 53332555767885) (lf 3457327) (lf 35737416605713))) (node (node (lf 96217938927759) (lf 4362575925) (lf 128108608659625) (lf 3424613)) (node (lf 6241624091) (lf 116561924366468) (lf 1666398938913718322) (lf 105563719991326)) (node (lf 128104984289445) (lf 5839151123) (lf 3416479) (lf 131955757547606)) (node (lf 132504104607917) (lf 139103322218701) (lf 3506487) (lf 132504104607917))) (node (node (lf 1220629) (lf 1135012671898730668) (lf 62129722466349) (lf 3244399)) (node (lf 1351717) (lf 5436448837) (lf 8389615707) (lf 126455112319016)) (node (lf 3288703013) (lf 120960574849172) (lf 3293463) (lf 3288703013)) (node (lf 1387137825643986964) (lf 6376054815) (lf 3293509) (lf 1387137825643986964))))) (node (node (node (node (lf 155655) (lf 101167217803412) (lf 123710025162959) (lf 3342663)) (node (lf 172037) (lf 4362592311) (lf 13429788191944442740780) (lf 3408241)) (node (lf 55528088969221) (lf 5167947789) (lf 2072701) (lf 1474612)) (node (lf 7315365933) (lf 1540282755446358086) (lf 3473689) (lf 7315365933))) (node (node (lf 13221666949) (lf 136901614297269) (lf 6913040483) (lf 3424597)) (node (lf 5838659603) (lf 860289795624386718) (lf 7449927759) (lf 3539321)) (node (lf 30239724216359) (lf 100949364644900102929432590) (lf 210014909087806) (lf 1572928)) (node (lf 16040452263) (lf 8255168603) (lf 3375401) (lf 16040452263))) (node (node (lf 1140924423) (lf 8254906427) (lf 1062977070777794724) (lf 3440993)) (node (lf 963857191810515078) (lf 9445602264933595480224) (lf 9445818464107210014896) (lf 3539327)) (node (lf 127004935774343) (lf 12396716465226540220432) (lf 1157561459784024256) (lf 2064508)) (node (lf 62126769446929) (lf 8389402717) (lf 3227955) (lf 62126769446929))) (node (node (lf 10035244958226898321416) (lf 4094074925) (lf 136905372803241) (lf 3408231)) (node (lf 1279072875734843404) (lf 1468220762757849094) (lf 1892535) (lf 125354929586206)) (node (lf 8560118009301034123400) (lf 51132995510293) (lf 3178761) (lf 136354475212896)) (node (lf 3959857203) (lf 53332690034719) (lf 3326271) (lf 3959857203)))) (node (node (node (lf 1204359) (lf 34638307680295) (lf 1843297) (lf 3260747)) (node (lf 5704425477) (lf 4228341791) (lf 139104396091565) (lf 3539313)) (node (lf 10773348923201055662084) (lf 15906513101) (lf 1711436586065559612) (lf 131953475846196)) (node (lf 1433647) (lf 14564384919) (lf 3277083) (lf 1433647))) (node (node (lf 4764803079) (lf 106115288703145) (lf 59930162520101) (lf 3408215)) (node (lf 3691175943) (lf 175926223028284) (lf 132507192058031) (lf 3391869)) (node (lf 56627600613383) (lf 14027448463) (lf 141304224751857) (lf 125357211287616)) (node (lf 35737416622121) (lf 1810525) (lf 3522857) (lf 35737416622121))) (node (node (lf 2751602697) (lf 35738222026805) (lf 61029808136231) (lf 3539297)) (node (lf 18790662164) (lf 55531042086981) (lf 9445818463007429755056) (lf 123154966773776)) (node (lf 22542605918217) (lf 132506252353741) (lf 3227907) (lf 126458065109076)) (node (lf 106114751783081) (lf 8389369933) (lf 3424565) (lf 106114751783081))) (node (node (lf 1204243) (lf 106115557187765) (lf 1117024664621449384) (lf 3178861)) (node (lf 88521357615247) (lf 647245) (lf 3080313) (lf 138549069316126)) (node (lf 483375) (lf 1531274456545656852) (lf 3293453) (lf 136354743648356)) (node (lf 11289668611578937106450) (lf 6510338127) (lf 3440961) (lf 11289668611578937106450)))) (node (node (node (lf 4630585349) (lf 1396149973036711958) (lf 193520556818512) (lf 3211601)) (node (lf 46732801122309) (lf 96111964126363120197550110) (lf 1135039063399170220) (lf 3539315)) (node (lf 99517145063557) (lf 5436465223) (lf 140754468831420) (lf 116560447045686)) (node (lf 4228243495) (lf 136904298930391) (lf 3227941) (lf 4228243495))) (node (node (lf 4765048839) (lf 864792845495992488) (lf 1603336999258325028) (lf 3539287)) (node (lf 47832446984211) (lf 106115691421857) (lf 62129722499121) (lf 3506557)) (node (lf 10846928735012546469894) (lf 8781650092566125265038) (lf 141304224686273) (lf 138551351017536)) (node (lf 35737416605737) (lf 68725718605909) (lf 3260715) (lf 35737416605737))) (node (node (lf 9887797121270329483268) (lf 68723570860085) (lf 1612349146650951718) (lf 3342691)) (node (lf 10404369013426501148690) (lf 1459221259950268420) (lf 811091) (lf 92369580261406)) (node (lf 1333088032240467976) (lf 6107603027) (lf 3318163) (lf 123159664394326)) (node (lf 132503030849681) (lf 139103053766869) (lf 3408183) (lf 132503030849681))) (node (node (lf 10134659219) (lf 139101174472885) (lf 62129722662957) (lf 3342701)) (node (lf 123705863954577) (lf 1794253) (lf 16711884985) (lf 1376296)) (node (lf 1532079) (lf 120960776315076) (lf 3162391) (lf 136355548954736)) (node (lf 33538661720085) (lf 52232909938719) (lf 3178821) (lf 33538661720085)))) (node (node (node (lf 9463472261) (lf 12282290327) (lf 9445746397716005191840) (lf 3162451)) (node (lf 116558232961156) (lf 106115691372703) (lf 62129856897103) (lf 3424633)) (node (lf 125906229436549) (lf 7449731143) (lf 8255299647) (lf 126456051843126)) (node (lf 7449600047) (lf 6376104027) (lf 3227943) (lf 7449600047))) (node (node (lf 13355835527) (lf 4094124083) (lf 130307497435301) (lf 3318163)) (node (lf 100615985488019) (lf 106115288670369) (lf 1657386792527724592) (lf 3408255)) (node (lf 96218610196615) (lf 62128917192781) (lf 141303956119745) (lf 1867876)) (node (lf 62126769446957) (lf 68725987057749) (lf 3178801) (lf 62126769446957))) (node (node (lf 113810124972175) (lf 68723839311925) (lf 132506789404841) (lf 3457381)) (node (lf 4093812749) (lf 125358017388676) (lf 2040039) (lf 1294366)) (node (lf 128105521160357) (lf 6107586579) (lf 3449251) (lf 136353804124246)) (node (lf 106114751733905) (lf 139103053717709) (lf 3522871) (lf 106114751733905))) (node (node (lf 172051) (lf 1564735) (lf 68726792429645) (lf 3285391)) (node (lf 29140078370853) (lf 6241787981) (lf 8389615675) (lf 131952670539816)) (node (lf 4094042157) (lf 1761367) (lf 3326231) (lf 4094042157)) (node (lf 1387141674136010772) (lf 6375989279) (lf 3342661) (lf 1387141674136010772))))) (node (node (node (node (lf 141838207991812) (lf 103366241058964) (lf 123710025162911) (lf 3162443)) (node (lf 434197) (lf 4362592303) (lf 139104396091621) (lf 3441009)) (node (lf 55528894341157) (lf 7315628109) (lf 68727732019293) (lf 123157382692916)) (node (lf 15906250925) (lf 1540282755446358038) (lf 3490073) (lf 15906250925))) (node (node (lf 1105927) (lf 106115288719529) (lf 194620404039779) (lf 3490133)) (node (lf 2080563207) (lf 1581121) (lf 7449927727) (lf 3187075)) (node (lf 56628003282983) (lf 14027448519) (lf 210014908956734) (lf 116561118134336)) (node (lf 16040583343) (lf 6376087579) (lf 3408169) (lf 16040583343))) (node (node (lf 2751537159) (lf 12685107355) (lf 1892455) (lf 3473761)) (node (lf 1543675913) (lf 9445602264933327044768) (lf 8892402629997261095088) (lf 100065222246416)) (node (lf 1035927981531652230) (lf 132506252353743) (lf 3162371) (lf 117661971955796)) (node (lf 91880723694654925561987088) (lf 68725718556749) (lf 3309875) (lf 91880723694654925561987088))) (node (node (lf 10035389073414974177288) (lf 68723570810925) (lf 1117024664621465828) (lf 3424615)) (node (lf 10478164998019837231116) (lf 1468229558850871302) (lf 1761463) (lf 126454441230366)) (node (lf 8560118009301034107016) (lf 1531274456545771588) (lf 3211529) (lf 138553498501216)) (node (lf 3557187603) (lf 53332690001999) (lf 3350935) (lf 3557187603)))) (node (node (node (lf 9798992004) (lf 34638307680279) (lf 53332690051153) (lf 3293515)) (node (lf 5704687637) (lf 4228309039) (lf 139104127590605) (lf 3359091)) (node (lf 10773348927599370608644) (lf 15906480325) (lf 1711436585126035516) (lf 138550545711156)) (node (lf 3288719399) (lf 999917878962077846) (lf 3522845) (lf 3288719399))) (node (node (lf 1543626759) (lf 136902151184565) (lf 59930162274341) (lf 3424599)) (node (lf 5838659591) (lf 1441187619047702576) (lf 1974385) (lf 3416479)) (node (lf 30239724199943) (lf 16040714439) (lf 141304224751841) (lf 126456722931776)) (node (lf 62125695688745) (lf 53332555817045) (lf 3162411) (lf 62125695688745))) (node (node (lf 9740061023700435124228) (lf 4362575931) (lf 1612349146651181126) (lf 3162467)) (node (lf 153933104447496) (lf 46734412128261) (lf 1007715) (lf 125353990062096)) (node (lf 26940786663433) (lf 132506252353681) (lf 3252619) (lf 131955623329876)) (node (lf 132503030849705) (lf 105181121531399715726983244) (lf 3506485) (lf 132503030849705))) (node (node (lf 1543675923) (lf 139101174472891) (lf 1941613) (lf 3195245)) (node (lf 105014166282395) (lf 745549) (lf 3080313) (lf 98967321215016)) (node (lf 163831125229612) (lf 121510599237829) (lf 3326221) (lf 138553766936676)) (node (lf 1482805) (lf 53332689936415) (lf 3506497) (lf 1482805)))) (node (node (node (lf 2483200005) (lf 1396146124410372118) (lf 193520556802128) (lf 3244369)) (node (lf 117110136283283) (lf 106115691405495) (lf 1135037413527748780) (lf 3252619)) (node (lf 125906229469349) (lf 6376005711) (lf 140754468700348) (lf 117659958689846)) (node (lf 3154436111) (lf 136904298930389) (lf 3309861) (lf 3154436111))) (node (node (lf 10134560903) (lf 1116994424628740264) (lf 1603340847750348836) (lf 3342685)) (node (lf 47832447049751) (lf 106115557171361) (lf 1657386792662171728) (lf 3539325)) (node (lf 10847144907794660253702) (lf 1712209) (lf 141304224555201) (lf 1736788)) (node (lf 26941055115281) (lf 6241869909) (lf 3309867) (lf 26941055115281))) (node (node (lf 112161729912964) (lf 8389107771) (lf 1071984270166769830) (lf 3375461)) (node (lf 120409073901723) (lf 125908377247941) (lf 811059) (lf 98966650126366)) (node (lf 1333091880732508168) (lf 5704933395) (lf 3326211) (lf 125358687682646)) (node (lf 106114751766697) (lf 123709890928845) (lf 3424567) (lf 106114751766697))) (node (node (lf 10403094675) (lf 139101174472877) (lf 68727060930637) (lf 3162479)) (node (lf 123708011454623) (lf 1794255) (lf 1153058409375531192) (lf 123156577386536)) (node (lf 12483674284) (lf 120960776315028) (lf 3211543) (lf 138554572243056)) (node (lf 1387141674136125476) (lf 6376087583) (lf 3195205) (lf 1387141674136125476)))) (node (node (node (lf 10000343173) (lf 855785096552431766) (lf 9445746397716005126304) (lf 3277139)) (node (lf 1237015) (lf 106115691307167) (lf 62129856897071) (lf 3449251)) (node (lf 1026915284316102788) (lf 5302181903) (lf 8255168575) (lf 131953610063926)) (node (lf 91277957943850287122137102) (lf 6241869907) (lf 3260711) (lf 91277957943850287122137102))) (node (node (lf 11208417415) (lf 8254890043) (lf 129757943210180) (lf 3342687)) (node (lf 118208171532435) (lf 7121298999747529801888) (lf 132507192107217) (lf 3441023)) (node (lf 127005338443943) (lf 53331750395921) (lf 141303419248833) (lf 1884262)) (node (lf 35737416572945) (lf 6510321749) (lf 3211569) (lf 35737416572945))) (node (node (lf 26939175837705) (lf 4362575917) (lf 136905372803301) (lf 3506533)) (node (lf 6241296397) (lf 1630279) (lf 2040023) (lf 116558836432926)) (node (lf 6789194545579406164104) (lf 12470404365078758055954) (lf 3514795) (lf 138552827412566)) (node (lf 132504104607913) (lf 1826911) (lf 3211583) (lf 132504104607913))) (node (node (lf 3556941843) (lf 35738356244535) (lf 68726792429613) (lf 3309935)) (node (lf 55528357437477) (lf 7315529805) (lf 1007707) (lf 138549740404776)) (node (lf 7315267629) (lf 52232641470535) (lf 3375385) (lf 7315267629)) (node (lf 103916265447573) (lf 105784551419033653416149022) (lf 3211591) (lf 103916265447573))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x160c3bdc69f0c89 0x1dfe27c85268efb 0xd4c1c347818522 0x1e1626885268f07) (w 0xe2a3c3c6af0cb1 0x1e262bf85630c56 0x78c3c5c08f03f1 0x1e3e35d862a8f1b)) (q (w 0x15fc3c8c6bb0ba5 0x78c06682150f27 0x1e023cbc08f0f2b 0x1abc356479987e2) (w 0x14243cec6430f37 0x11f41e0879f8826 0x11c02580068f43 0xa3c09282128f47))) (q (q (w 0x164c2d9810d02de 0x151c2a685490a9e 0x2c406647a5800e 0x1ea624d85248f4f) (w 0xddc243802505b9 0x3623d5c51306ea 0x1e3c2bf47ad80ee 0x8523d8c3870f5f)) (q (w 0x1ed629387b389a6 0x15742af86bf0bb6 0xe1a3dbc62f0c66 0x78c10a47b989b2) (w 0x1ef61a983688f77 0x1aac3dfc6bb0d71 0xfec3db83868f83 0x3223e1c353016e)))) (q (q (q (w 0x1e6c34247c58112 0x1f2625b85090f8f 0x96c3e5c08703f1 0x19f42cf47cd89b2) (w 0x14c4297872a8b3f 0x1d9c29e87348f9f 0x3dc37647cf8f9e 0x5da3e8c7670e6a)) (q (w 0x113a14cc299053e 0x1aec34c429f884a 0x13c23e9c4ef0d72 0x19143eac55d0d3a) (w 0x18ac35d86208c8b 0x1bac07b87328faf 0x1abc2f547d98eca 0x1f7635486088fb7))) (q (q (w 0x1f7e35c86bb0c81 0x1a3e2b1868f09b5 0x1f862b186b90a4d 0x1a7c2e647e38bd2) (w 0x19a434586308b9b 0x158c35c85228fcb 0x1fa635786228fcf 0x192c32447eb8c86)) (q (w 0x172a3f6c5ef0c93 0x13e429147ef8fb6 0x1fce00881fa8fe3 0x148a312c69f0c49) (w 0x1fde1c287f589a2 0x13c22afc55f0d85 0x1fee2ad87f98d36 0x1ff61a9836b0c46))))) (q (q (q (q (w 0x149a3ffc4f90a49 0x200e27c8801850a 0x17b2402c6bb0bd1 0x201e15887d58faa) (w 0x1ae42b185e90561 0x202e35d86aa9013 0x5da406c7910bd1 0x1fec2e5480f83ae)) (q (w 0x443fdc1e303f6 0x65c10948118026 0xa1415841978336 0x204e0ef82c88337) (w 0x7ea40ac5d30425 0x1aec341481783c6 0x206e26985249033 0x15ea40ec4870a35))) (q (q (w 0x18f430745558aaa 0x15ee0b782f30b6e 0x1d0c40fc4df0e71 0x208e04b82029043) (w 0x1fda412c097001d 0x145a18fc31f0646 0x92c28b432384ea 0x16e2413c3ad0fef)) (q (w 0x1a6a2dcc16f0ab2 0x87a414c5cb0d5e 0x10d2415c29d0282 0x126c294482d89ae) (w 0x15742f6819a905f 0x15642be455d8d3a 0x20c635785ca8afb 0x20ce313864b0b9d)))) (q (q (q (w 0x1ae241ac13b043d 0x20242944805900a 0x189e32586269013 0x146a41bc1df02cd) (w 0x1a7c34e483988de 0x1fa434d483b8bda 0x20fe35d8662907b 0x149a420c4ff0a4d)) (q (w 0xf6c20d484389a6 0x211e26c836a908b 0x1ae22dbc5b702dd 0x206629286b99032) (w 0xe1a424c53f0995 0x2034156484b8f0a 0x7e42e686b0909b 0x21c1e282690a1a))) (q (q (w 0x1ac22e6c1e309f2 0xa14156484f8d3e 0x214e1e2850c90a3 0x142a42ac4f90a19) (w 0xeb4286485789f2 0x216e142821290b3 0x1ab242ec5e90559 0x1abc2d3485f8fb6)) (q (w 0xfa41c248618b96 0xbcc3ee867890c7 0x1a7c31748658952 0x219e1c2862f8d7e) (w 0x175a434c2890561 0x84c2ebc6bf0d3e 0x1a5c2a6486b8a4e 0x21be13c817690db)))))) (q (q (q (q (q (w 0x21ba438c69f0b51 0x21b4305427184e2 0x1432436c2f3000e 0x21ce20b886f8f3a) (w 0x142a43ac1e303ed 0x1a5c30548778d5a 0x20562b1881490f3 0x84a43dc3bf082d)) (q (w 0x78c109487d89ae 0x2206081843490ff 0x155a441c7df0a4d 0x135421845578ab2) (w 0x156c311865906ce 0x196625485248ab3 0x176c442c64b0c65 0x158c3208412910f))) (q (q (w 0x13e4284462b8c56 0x222e26a836a9113 0xefc446c09306d1 0x1e763ce8416911f) (w 0x1c7a448c7eb0825 0xab2449c71b08e2 0x104a3f7c1f90fde 0x704158486f90de)) (q (w 0x217e42f850a912b 0x104a44bc887042d 0x226e3208899878a 0x160243bc55b10ed) (w 0x15842c4489d8f36 0x227e1a084148b13 0x5ba450c6250d61 0x15342a785b38b66)))) (q (q (q (w 0x153400348a3800e 0x92c3c648a58a9e 0x132c1868496914f 0x11c43a048a9898a) (w 0xa1444a48ab8e7a 0x22b602680d0912b 0x22be1f483f10dc1 0x1c12458c5b90d01)) (q (w 0xc0c28448b38462 0x50e0a186f4916b 0x16a245bc2630559 0x15842d645a98ef6) (w 0x1dee2b085dc8b5b 0x12c415f827d0a49 0x23c40b48b98356 0x15862b085d09177))) (q (q (w 0x14222e8c08901a5 0xc3c16d48bd88de 0x1424450836885b7 0xda42688508917f) (w 0x230e26784309183 0x5da305c60b05e5 0x134428648c584da 0x1a263458688918f)) (q (w 0x1abc2c046478c8e 0x211c0fd45cb8b96 0x232e04483689193 0x1e5a466c08f03f5) (w 0x13a467c0a90522 0x1c2a385490aca 0x200626988008acb 0x15362a7854d0f45))))) (q (q (q (q (w 0x8622a7c4910881 0xefc20947a38152 0x234e3f4858091a3 0x151e2a48547000d) (w 0x1e8a2a4c3bf06d9 0xefc1b448d58522 0x16ae34585aa91af 0x1ebc1c448d98b0a)) (q (w 0x236e1a980b10f4e 0x157e319855f0a45 0x18ce1b488d30199 0x17ac2ad86ad10a9) (w 0x342356c8510ab7 0x1a7c2c148dd815a 0x237e06685ed0b07 0x188a470c07b0199))) (q (q (w 0x2ac36c47db8fb6 0x12a414088b091c7 0x22c62918527033a 0x85a472c08701a5) (w 0x14c439248e783c6 0x23ae259841491d3 0x23b61c484d9042d 0x1422477c2d90885)) (q (w 0x22c06948f1878a 0x158c2e9821691e7 0x174e05586dc8ac7 0x23d61e282630d59) (w 0x85a3e1c2910f85 0x9a443748f7813e 0x142a47cc4f9078a 0x18e247dc47904ce)))) (q (q (q (w 0xe223eec2f30fba 0x9cc46248fd910e 0x5c40ba827a918b 0x148c35c84b882eb) (w 0xac4406821884f7 0x23fe3c980cc901b 0xaca480c08911b5 0x98c15948df91be)) (q (w 0xfec14485269207 0x241e26b8432920b 0x2284286490983f6 0x24c1e587bd1143) (w 0x206425c490b84d2 0xe2426a844e9033 0xb0c0e888c4921b 0xf2c3de490f858e))) (q (q (w 0x802488c0890f7b 0x10ee27b85150876 0xda20c3c1870a29 0x13e4450c3cb1142) (w 0x245624d85229227 0x1afa48bc3cb06d1 0x2406249198d3e 0x213c32d40c58016)) (q (w 0x10c426785089237 0x247e0448912923b 0x1f5e3c187d706d1 0x198a490c04d0d91) (w 0x11c4228850b1016 0x1aa42fb4663884a 0x802405c6150bef 0x15ea491c173023e))))))) (q (q (q (q (q (q (w 0x1a1a492c4a5094e 0x114433384b90d3e 0x126c331468788e2 0x126c343466389f2) (w 0xfec3c04687884a 0x14ac269821a8f03 0x1a7c34586bf0bb2 0x113a295c6670cd2)) (q (w 0x126c25c49278936 0x24ae267844e9253 0x17cc26b85dd0435 0x1e0429586c508a2) (w 0x86e14880b707f6 0x196a295c52b08a1 0x246433345dd8d3e 0xb240ed82988cb7))) (q (q (w 0x1a2c33449198586 0x24b620384208cd3 0x24be1a384050841 0x1972498c4710a15) (w 0x684163465d8d16 0x24ce13988c50532 0xb0c16481d90531 0x74402d81a8926b)) (q (w 0x9cc46289330532 0x76c0bb4933926a 0xb0c16482970536 0x1434427869c926f) (w 0x213e27c869d89d6 0x213a49cc78f0d31 0x24e41c3493b8796 0x24fe1a9893d89d6)))) (q (q (q (w 0x1e0a4a0c29702ed 0x1f4c3bf49438c5e 0x7c0108208928b 0x13ac41e83688043) (w 0x121c28a483d86a6 0x1d341a98758928f 0xfec4a187809293 0x188c48b4943816e)) (q (w 0xd4c275869b0d5e 0x24e649c84ea8c47 0x108a4a5c3fb127d 0x155c003494d861a) (w 0x92c13e82c28aaf 0x25460e988c4929f 0xb24163829b1189 0x86e24d821a92a7))) (q (q (w 0x8124aac3cb0a19 0x10942284957823a 0x256e34c84ea92b3 0x2576091827d043d) (w 0xabc2f8c5f30be1 0x6860d0821e855f 0x244a4afc42508a5 0x1b22489c08906a6)) (q (w 0xb1a4b0c7410386 0x199a4b1c0f70532 0xf641bb46678d3e 0x9dc137817692cb) (w 0x25a6049891692cf 0x68614d81a1058d 0x87a3ebc3530fad 0x13e4485496b853a))))) (q (q (q (q (w 0x16462f985909217 0x201a482c4f91209 0x98c391496d8512 0x25c6131877292df) (w 0x17e24b9c2630e89 0x21e616a82f310f2 0x24de4a98951126d 0x254e13981db0591)) (q (w 0x20aa4bac2750405 0x9e40c3482b8182 0x24d60798934830f 0x24ca18fc3f9063d) (w 0x154c003493381e6 0x152e2a580068aa7 0x5ba003c551000d 0x16c40b745518b5e))) (q (q (w 0x5be2da816e8b5f 0x7b20cfc5bb033d 0x171c0f645b18b8a 0x16d630382f283db) (w 0xbca2ddc60905e5 0x183c17945c58c1a 0xbce30882f28b8f 0xd7a192c6130649)) (q (w 0x18741af46078c3e 0x182632a842686bf 0x109a306c651084d 0x193c213460f8ca6) (w 0x184634884da884f 0x136a309c69309b5 0x1aec19244db8d2a 0x18463578610864b)))) (q (q (q (w 0x184a0cfc68b033d 0x192c2c346138d3e 0x163e2f9858e8b0f 0x15d22b9c5f30ae5) (w 0x1a9c33b45758d4e 0x154635385508be7 0xd7a2dac6a70b69 0x1a9c213435f8d4e)) (q (w 0x15ae354856a884f 0x152a30ec6a90cdd 0x1aa42d7454b8d52 0x16ee35485ba8b5f) (w 0x1652306c6a90c19 0x1a5c2ce45958d2e 0x17e634b85f88b3b 0x16c2300c6970c01))) (q (q (w 0x19f400345b18d2e 0x5be33e816e800f 0x15b22e2c67d0b89 0x18f42fd456d8c7a) (w 0x180e31e86028bf7 0x18ea30cc63d0c31 0x18f42a9461f8c7a 0x171e31e85c68aa7)) (q (w 0x16622f2c5e70bc9 0x179c2d145998bce 0x15a62f385688b47 0x170a2b7c5e70add) (w 0x89c41545c38bce 0x18ee17a87aa8bcf 0xaca31ec1031211 0x20b40fb464b8faa)))))) (q (q (q (q (q (w 0x794451464f8206 0x7e4080865183ce 0x1e1c327465383fa 0x1e1c219464f9062) (w 0x19be3bd82148cab 0x62c28b46778d8a 0x36c284467d8926 0x16443cd80e91262)) (q (w 0xa443c086c50d7a 0x36e23884f907f6 0x3a6276882903f1 0x45c102459183c6) (w 0x13bc41d82ac8d17 0x5fc181857a8d23 0x201a349c433086a 0x4541024695838a))) (q (q (w 0x19f633e85128d2f 0x250234fc3470835 0xb2416181d103b2 0x1aa614d82c68d4f) (w 0x1abe353896703a2 0xdea35dc3ad0825 0x8c10042cb8596 0xb4a3c0c92306f7)) (q (w 0x16d408287ab8bea 0x21b2414c4330862 0x1c92415c35706aa 0x234c1b6482d84ea) (w 0x6260c484929077 0x622484c0471055 0x145428b82010622 0x49c09688a28313)))) (q (q (q (w 0x1e063c082028623 0x7460ec81d102ed 0x16e20ecc0a31149 0x12cc1798529051a) (w 0x10541e183b30672 0x1b7c491c3f10826 0x126c09584509283 0x3fc2db4977884a)) (q (w 0xa3c108828b02a6 0x21061f1884092f3 0x25ee19c833d05e5 0x12f41f6847305e5) (w 0x25e4420897b082a 0x11c05185570aa6 0x25f606980cd0096 0x12da4bfc4ff0a45))) (q (q (w 0xf8c4bf498188e6 0xbca4bfc4b312f6 0xfb41f185211302 0xa2c2dc897f082a) (w 0x149428085b89307 0x261642084b312f6 0x22944c3c08501a5 0x2b4051814f1313)) (q (w 0x16dc0f482150426 0x262e1e185c70c16 0x104a4c6c12b12b1 0x8440ab43e587ca) (w 0x28c436498f81a2 0xa4405487b49323 0x4140f488a29327 0x1d324cac1550426))))) (q (q (q (q (w 0x10ca4cbc12b09c6 0x28c26b899502a2 0x265c10c8213015a 0x6e40d7874b0962) (w 0x12ec2908414932b 0x26660e082b2932f 0x263e2d68589131d 0x11c051855312f1)) (q (w 0x16244c780cd0096 0x2ec003857892f3 0x15e60258908800f 0x24262e386730909) (w 0x2044cdc0ad0aad 0x267606980d1011a 0x267e05180810199 0x268602580470aad))) (q (q (w 0xbca4cec99f133a 0x105c20a83bb07da 0x268e4ce899f92f6 0x21044d2c7df0825) (w 0x8524d3c3af07c6 0x16e42ab81e90146 0x41407f8129024a 0x8524d4c15902ae)) (q (w 0x26b605189ab83d6 0x26864d689a11351 0x104a4d4c5ab0d41 0x26c61d789af87c6) (w 0x3321f2c3af07c9 0x8024d9c0810142 0x1e141b449b58442 0x190c32087e90f7e)))) (q (q (q (w 0x136410a49b78826 0x1fa43c883691373 0x2a406685810afe 0x10ae215868e9377) (w 0x26ba4cfc9b1133d 0x26f64bd89af8766 0x12c4be807d0aae 0x16b42c4873d008e)) (q (w 0x1a8c32486990f7e 0x1a944c786a10d12 0x19243508689132e 0x268439e497d8d46) (w 0x16b43bd884112f6 0x265e34c87bf0d4a 0x155a4dfc0a901a1 0x54c0ac81290096))) (q (q (w 0xbcc4d089090306 0x10541d983c30642 0x265c25e84bb082e 0x1dec282897d135a) (w 0x192435086890b5a 0x25f627986a50d46 0x10c4219810505a5 0x26861f886dc932f)) (q (w 0x1c4a4e0c4cf132d 0x3824bec4e712fa 0x1f406649c380fa 0x15342d949c58146) (w 0xac413f8283131e 0x27142f882b304be 0xfc4294454d8b12 0x25f439c49c78522)))))))) (q (q (q (q (q (q (q (w 0x1f42a9497d8e86 0x249e21289269393 0x85a4e5c4d30425 0x140414a49cd8252) (w 0xafa4e8c5e5139f 0x139c38949d38442 0x274e14e89d293ab 0xda419c833d0af1)) (q (w 0x15e6044841701a6 0x19243528589077e 0x13cc34d87e90d46 0x276619e841693af) (w 0xa3429349db877e 0x11c05380d093bb 0x3cc27386c693bf 0x1a942c489a293c3))) (q (q (w 0x13cc35186491362 0x76605681d89347 0x278e0d589d30e25 0xfc44f184e70db1) (w 0x278e3518649082a 0x38c072808500a9 0x8ec1218523081e 0x15bc2dc89850a02)) (q (w 0x278c19e84b312fe 0x163c0dc81af0386 0x13cc34c87bf0d4a 0x148c12285b881cb) (w 0x1054259897f130a 0x15be0e08724848b 0x84c0a781291311 0xbcc30585b903d2)))) (q (q (q (w 0x260c4c549898786 0x16243bd81b9035e 0x1a2434c87bf0d4a 0xfb420b839d0d42) (w 0x13cc3518649082a 0xa2c2dc498b8e7a 0x262c4f1c97f130a 0x1a643df81b9035e)) (q (w 0x15bc072898b89e6 0x260c4c4841681cb 0x274c38b89c513c6 0x26bc1f683f10dc2) (w 0x6e40d781ab048a 0x1efc35285890ef6 0x1a2435186490d32 0x70439484f30d42))) (q (q (w 0x3964be80e50eae 0x38a4c4c9a10829 0x8ec121820300f6 0x25fc4c282210b72) (w 0x9141f8840f0db2 0x70c2b789e11312 0x1efc2c781b9035e 0x1a9435186490d32)) (q (w 0x852121c98b09e6 0x248c37042458152 0x90c39486cb01e6 0x6bc0e081c301ca) (w 0x1a643df897d0372 0x39627986a30c92 0x25f407282750add 0x344042899a81cb))))) (q (q (q (q (w 0x1ed2121c0d3138a 0x1934320877b0f7e 0x39607287428adf 0x224c3dac3bd1111) (w 0x10c2449c7150e46 0x261443d492388e2 0xb044f0827d1282 0x12bc44982210592)) (q (w 0x265425b487b8356 0x1d2c2388983130a 0x1dec43d89a30ea6 0x1efc3cd86a50b5a) (w 0x1a2435186490d32 0x13cc34d87870d42 0x15040dc81af0386 0x24c22a0c40d095e))) (q (q (w 0x1d4c3a5887b89f2 0x1e6c2a0824b13ae 0x1ed22a0c4f30d36 0x1cd4396872708e2) (w 0x13cc34d879b0a82 0x16e44bd45418382 0x105c27d823f0f6b 0x150211fc50f0a12)) (q (w 0x139c391454181ca 0x224c4ce899e9127 0x1a9435186490b12 0xef42bc489389e6) (w 0x19243f485891126 0x1a94072869b0d46 0x13ec414457989e6 0xce419e88f1099e)))) (q (q (q (w 0x1d2c414c471097a 0x1e1c3cd85790ea6 0x1a242a080e50d36 0x105a2a0c4f30d42) (w 0x8fe1e2823f096a 0x1e6c0d781b90e8a 0x13cc34d86a30c92 0x12c16944b581ca)) (q (w 0x20a22bcc159086e 0x1a2434d879b0f0e 0x1432414c4f30d42 0x23c612b889389fa) (w 0x12d43a288290e79 0x12d6072854106c2 0x8fe0d781b9047d 0xef428484d11195))) (q (q (w 0x1d7c238823f1052 0x1e6c32484b50eae 0x13cc34d86a30fd2 0x1e6c44440e581ca) (w 0x3960728742847f 0x149225ac4711111 0x14a22a0c1910326 0x151a414c1910326)) (q (w 0x10bc06881550062 0xd9c026808d0102 0x18641aa834506d2 0x120c33686730b6a) (w 0x105c20982ff062e 0x1a942d6858902fe 0x1a8c324869b0fd2 0x16ec30a48cb89e6)))))) (q (q (q (q (q (w 0x34401881549283 0x25f62d68589008e 0xd122e8c04d0ba1 0x16242e8897f9282) (w 0x104c18b89b10d4a 0xb343518649082e 0x1a6c07288cb0ab2 0x18742df45d189e6)) (q (w 0x5fc17f81cb0906 0x16d433684828c3b 0x232e0bf82ff0b6b 0xb124c1c04b02a9) (w 0x5fc2da49858532 0x63c4e585409313 0x12a4291498b8322 0x1a4c4cac4cf084a))) (q (q (w 0x19e40e5816b02f6 0x16f24cdc5bb0b7e 0x267e0e5899d8aa2 0x14524d0c019086d) (w 0x14d41628299091a 0xa2c10942c58e3e 0x135c0bd814b133e 0x25fc17d8431086e)) (q (w 0x1e1c4d1c6a50ef6 0x52c10949b18d36 0x1dec218843709ae 0x271634d87870d4a) (w 0xb144c5861d1361 0x1efc352877b0356 0x268a4d8c2a70d32 0x26c44f0898b0c3a)))) (q (q (q (w 0x1e1c352877b09ce 0xa9c34c87bf0d36 0x5fc24149a384ea 0xb4c2ab85fc9363) (w 0x21b24ebc0191397 0x16d44eb8437020a 0x1bc34d8787015a 0x278e110820293af)) (q (w 0x85a4ebc3e313ad 0x16243bd80d1029e 0x279600c80d2829f 0x9d436c89e10589) (w 0xc5c4d186dc858b 0x268e27983f107c6 0x34c06889d70e25 0x268c02681b7067e))) (q (q (w 0x13cc352858909ce 0x19242098417062e 0xbca4d1c4f30d46 0x1a944be80bb0afa) (w 0xa1417d89c493af 0x2754392897f1196 0xf8c18b84f301ca 0x27860df8724938b)) (q (w 0x16c612085b10b65 0x3944d189e11389 0x192420b84130ba2 0x19622e8c4f30d46) (w 0x135c22949a38a02 0x17462e88744938b 0x8624f0c5c305e5 0x84a4f3c191031e))))) (q (q (q (q (w 0x95c2bd49e98322 0x1a8c3248417062e 0x1a643df854107c6 0x142423e884f02fa) (w 0x13cc34d879b09f2 0x27b60be850e93d7 0x270a449c2511125 0x18542b5854b00aa)) (q (w 0x15ae0258047068a 0x247623e82fb1239 0x1742405c80b0689 0x1a8c324841313d6) (w 0xcc22945d189e6 0x64c0c789589387 0x12c04680d293d7 0x197632e86a093df))) (q (q (w 0x27c621284f10866 0xda41b682cd1055 0x884462820893e7 0x27de190844e93eb) (w 0x12c4f249f98636 0x344037855693cb 0x27ee0a8810501a6 0x270a4f1c27513c5)) (q (w 0x162435249c38062 0x27fe27880d113fb 0x54426b861d0865 0x1dec068814f13ce) (w 0xbec1694a018b12 0x281617f89b09407 0x19c42fe8a03086e 0x10c2338c8a50aae)))) (q (q (q (w 0x4144d04a07884a 0x151c4fd89829343 0x81a4c1c66d0cea 0x27d64fa873504e2) (w 0x884504c2750401 0x34c03d89f49417 0x1c4429a871e93eb 0xf0c2dd4a0d8e46)) (q (w 0x27d40c681cb0b7e 0x27d607d817b02a2 0x283e1808307086d 0x2846305807d1149) (w 0x12a40b582950a49 0x170c33f85410396 0xbcc2e384cf0bc2 0x26244f884330b8a))) (q (q (w 0x1a942c489f5141e 0x1a643df869b0f0e 0x5ae1f6839d09e6 0xbc033c0df00cd) (w 0xbe0378105000e 0x1bc0178a0f13ad 0x5ac02680d101a6 0x103c1ce83f107da)) (q (w 0x1e1c35285730b12 0xd7a017c4f30d36 0x1c61b1839f00e2 0xc6434784250951) (w 0x1c429385230b62 0x16f4280806f0be6 0x72c4cf80d101a6 0x20a40f7817b02a2))))))) (q (q (q (q (q (q (w 0x17dc50140718f7e 0x12a44cd8679075e 0x133c4f285230632 0x1c44f88433086e) (w 0x1e1c35285890c3a 0x1a643df88290d36 0x1a8c324841505fa 0x139c506407189e6)) (q (w 0x28c2a540df81ca 0x72c06885bf015a 0x5ae0bd8151020a 0x135c4f28991029d) (w 0x283c4c48433086e 0x19a0a7c58912fa 0x28c2a5857100b2 0x5ac06880d3015a))) (q (q (w 0xfb40a78151020a 0x1624207839d07e2 0x8440aa40678ae6 0x19ec18c84a88397) (w 0x133c4f288a50a46 0x10cc21b897d0146 0x18740b58a0113e2 0x262c34d87870b12)) (q (w 0x1a943bd86990f7e 0xd94218416b89e6 0x28144ca8363932e 0x27ec4c185fd0d02) (w 0x1a942d685890296 0x1a643df869b0f0e 0x2102207c2fd09e6 0x103c0aa814f0422)))) (q (q (q (w 0x34c05680a3029f 0x5ac026833b01a2 0x37c4c58067082a 0x16243bd85d101ca) (w 0x1a6c3c386a50b5a 0x1a8c32486990f7e 0x262c03340df89e6 0xc8c38840678ef6)) (q (w 0xeb4033802f0e46 0x1efc34d87870d4a 0x1c2017c4f30d32 0x1a8c324841502d6) (w 0x9d4103406789e6 0x1ec27387230e22 0x19c2038c04d01a6 0x5ae4d0843706ca))) (q (q (w 0x15d42a8828d0175 0x2814465866d1082 0x1c407d897d02d6 0x34c037833b036e) (w 0x1c62c4804d01a2 0x1bc03880ad029d 0x13419d80d101a6 0xbc414841500ce)) (q (w 0x16b42c485d101ca 0x1efc34d87870d4a 0x13cc35186490d32 0xc1c4c4402f81be) (w 0xa041e1857a80cf 0x1ec103824b055a 0x6b407d815101a6 0x1c61f6839d036a))))) (q (q (q (q (w 0x16ec14086790cb1 0x10cc4f884cf0af6 0x1efc34d8787141e 0x19c03884f30d32) (w 0x1744072839d07da 0x13cc35285890be2 0x1c601781b5035a 0x26c406fc5b90ce9)) (q (w 0xd8c2678522829f 0x17f41d9857b0632 0xab4140814f0b72 0x34c03d82070496) (w 0x16242f880fb02a2 0x6b434d87870d4a 0x192420a82fd036a 0x13cc34c87bf0d46))) (q (q (w 0x19c140884082a3 0x133c4584067829e 0x1e1c033843313e2 0x13cc34c87bf0d36) (w 0x133c0a7843280cf 0xc6429485230502 0x1efc34d878700ce 0x54417e84f30d32)) (q (w 0x17440728071082a 0x6b427986a30c92 0x149a017c02f036a 0x1c614080678a02) (w 0x13ca0a8c3070861 0x10944e1416b93fa 0xcee2378512836f 0xfb420a83190a45)))) (q (q (q (w 0x11fc0be850a86c7 0x15d614082ac881f 0xbe2e883c5005d 0x23722d8c48d023d) (w 0xbc39e45c3808e 0x174600b8154805f 0x27b22f9c04b0aa5 0x27041b145f782fe)) (q (w 0xecc1e185c70906 0x15442db85f50cda 0x1a643df869b0f0e 0xacc11d86a30c92) (w 0x13cc35285f10562 0x4e42d185fc8c3b 0x283c4be89f10af2 0x187407f818502a6))) (q (q (w 0x17c4159869b0f0e 0x15e627986a50b5a 0x1876082804b02b1 0x17c432cc2870561) (w 0xf142bc84f30d4a 0x1a942f882b1050a 0xbc07283bf09e6 0x19c61f889448af3)) (q (w 0x33233cc5870199 0x16ac0ab416b82d6 0x26a40ac45858b0a 0x14d428b467f89e6) (w 0x1c943a282750e82 0x15e41d680e5078a 0x1a942a689d48af3 0xe3a2a6c72509e6)))))) (q (q (q (q (q (w 0xbc2a648b187be 0x232e1f185ba8a9b 0x156617d82ff0ab1 0x13445286170689) (w 0xda40698357008e 0x104c18b85590112 0x1fa432489ef082e 0x1a9434d86a30b12)) (q (w 0x22c230bc0e509e6 0x15e430b48b185be 0x16602c80648c2f 0x16ec13583a70ad5) (w 0x1854352858f109e 0x1e6c48e804d068a 0x104c18b869b0f0e 0x13cc3518649082e))) (q (q (w 0x280c17d880a80cb 0xd1409280588ad7 0x15c42bb86150176 0x1bc42780dd0a96) (w 0x34406981570062 0x18742b9858900ca 0x104c18b86a50b5a 0x1a8c3248417123a)) (q (w 0x13cc34d87870f36 0x1a8c324841307e2 0x232c30a405989e6 0x25e2032c317068a) (w 0x53410b8213018e 0xbfc218843709ae 0x15ac3c3877b00ca 0x16b430e8317009a)))) (q (q (q (w 0x1b1c0f082c480cb 0x13403287230e3e 0x13cc35284e70d36 0x376280852480cb) (w 0x229434089a30b65 0x344069806f0486 0x1c4c4c7812b024a 0x187434c87bf09ce)) (q (w 0x16240ab80d10062 0x1a942d6815901fe 0xfc418b806509e6 0x192420b841300b2) (w 0x3942a684f30d46 0xbe30b8579005e 0xd2c25582e90669 0x21b202cc40b00ba))) (q (q (w 0x27bc1f289df1366 0x171c339848080cb 0xf8c0c282ff01cb 0x105c209884f0a12) (w 0xb1634084a88487 0xbe39c802f0e79 0x16da19ac2510ae9 0x21ba1a5c1ad036a)) (q (w 0xbc3a143e584c6 0x93c3f182ac805f 0x1c42bd440b8a02 0x160c2f682ac886f) (w 0x153604489b68957 0x1e443df88010429 0x15c615885e90ad7 0xbec284891b0861))))) (q (q (q (q (w 0x15ce0f482148863 0x114a218c47d0861 0x4ac212898d063a 0x3443c988d48aeb) (w 0x175c3cc45778152 0x26943bf457991aa 0xbe26f802e8c2f 0x21ba339c8d902a9)) (q (w 0x217c156479389f2 0xfb41f185c68fc7 0xfb41f1860a9003 0x15361df854c9017) (w 0x104a40ac8150b49 0x138438947ed8fda 0x55c46c80d090bf 0x69e0d388c49197))) (q (q (w 0x3cc49a8933121e 0x237619f841691b3 0x74c0bb491b8776 0x236436441db83b6) (w 0x2364367491d8dba 0x17a43c882148d9f 0x15ae142856a9267 0xda22b8c2850ae1)) (q (w 0x24d620987eb8fd6 0x12e21bdc37b0405 0x25e621989590296 0x1f7c291497d8d12) (w 0x260e24d87df8826 0x1b82017c02f0e71 0x16c410049898152 0x25e24c7c51506f6)))) (q (q (q (w 0x1c6a4bcc4250936 0x245a37cc6f90446 0x27ac15849918112 0x265e18782dc932b) (w 0xb924cdc9f90829 0x4cc10b499f806a 0x16dc2d9855303b2 0xc6418a844e8267)) (q (w 0xaca4cdc99b1343 0xfbc20a41bb8376 0xb44046836c87df 0x269632284129347) (w 0xf5c4d4c3d105f1 0x26de33684809367 0x15a3cfc3c50f3d 0x76034806b003a))) (q (q (w 0x15e24d84f90f91 0x1a624d84f904f5 0x206206dc0b701b5 0x1f5a13dc47109f2) (w 0x121c28947c987f6 0x216612588589033 0x2706320878f070d 0x104a4ebc4d1070d)) (q (w 0xf144d249c19382 0x263e4c7818893bf 0x21bc4f2c4d11381 0x151c2fa82d493db) (w 0x17d63ce850e85ab 0x1e7605e80c1001d 0x148a441c8830825 0xc7c19249f58942))))))))) (q (q (q (q (q (q (q (q (w 0xe2c3f2844e863f 0x1f962128922864b 0x243235cc6b9096d 0x252a486c78f107e) (w 0xf6428d49238156 0x27e632d85249297 0x10ca357c0f90d5d 0xd644e049fb884a)) (q (w 0x9842fb82b29403 0x13e43e985248bef 0xe741d183689407 0x283e0588388940b) (w 0x204a32ec65d09d5 0x1e4434c4813845a 0x85450ac4ef1427 0x28660f181f8942f))) (q (q (w 0x173a50dc2850429 0x287604381f90cf2 0x287e1ba802506ed 0x2241df883b0199) (w 0x98c1e586ac9077 0x288604380cc8d5b 0x1eda2a4c0890a91 0x2342511c3e9050a)) (q (w 0x2243d34a2587d2 0xc8a514c589144f 0x20cc0fc4a2b8a62 0x28be12587ca945b) (w 0x2142518c7e90a91 0x214627786a50be2 0xd3c20f4a338496 0x21c0744a358a66)))) (q (q (q (w 0x28e61318850946f 0x1082337c66f0c69 0x158433043498692 0x28ee11782028843) (w 0x17aa51ec1e30489 0x28c614282ad1462 0xab251fc39712c9 0x1fa448849339266)) (q (w 0x28f61488a3c9483 0x26a521c4870881 0xb72522c009001a 0x216a523c4870916) (w 0x285a335c66b0ef6 0x5741034a1789a6 0x253428d415d8406 0x1a942f888b6929b))) (q (q (w 0xa444a248b789de 0x292e24d8a029493 0xc8a526c4010755 0xa141554a4f8a6e) (w 0x2c40f18a1a94a3 0x29560c5849494a7 0x12ea52bc263123d 0x78c51b4a598382)) (q (w 0x296e3248898946f 0xdd252ec5331039 0x2243fe4a5f87b2 0x298611182028ffb) (w 0x110a345c2230d15 0x1ee410b437386e6 0x299608b820094c7 0x223a407c1cd101d))))) (q (q (q (q (w 0x15ea447c3bf1122 0x2932448c28b051e 0x1ee410a4a4d87a6 0x299e3c787910162) (w 0x29a6011801f02bd 0x214a328c65103f1 0x24f2429c4f904d2 0xb9a49ec3530156)) (q (w 0x1f4c3c24a6b862a 0xfec1448939070e 0x1e3c3208a249273 0x29be1f4878314db) (w 0x3321f2c3c507c9 0x296c36144ab8956 0x26434b4a5b8efe 0x27f64fe80d294e3))) (q (q (w 0x2ac49c4a7389de 0x1fd63fa83869273 0x216a53ac04d01a5 0x284c10b4a77942a) (w 0x124c28a4a7989e2 0x225c1c3449387b6 0x29ee058838a912f 0x148a2ebc5d70a49)) (q (w 0x105a53ec4f907d2 0x9b45324a7f878a 0x92c41c4a65845a 0xca619484229073) (w 0x218a540c2890559 0x218e1b1831509a2 0x1332541ca1510fd 0x2532542c48b069a)))) (q (q (q (w 0x196c48a494d87b6 0x2a1e11186968cb7 0x18ea544c52d1031 0x88449b463b87aa) (w 0x10c617e8430926f 0x1562357c5370d5d 0x444505455985fa 0xebc1dd82f29517)) (q (w 0x220621288808777 0x22024e4c0851391 0x270c451465d8cba 0x7dc0c8823b00de) (w 0x21fc10b815303f6 0x78c3bd85ad0ac2 0x5f40fb48818256 0x16b42b0888102a6))) (q (q (w 0x54a440c12b03c6 0x4ac4f5819d102a 0x1bc2a94815931a 0x10d410b80191386) (w 0x20c43c3879103f6 0x10940f185a70b4a 0x2202037c12b0206 0x1fce0f185610fe6)) (q (w 0xb4c27d835709b5 0xc0c25889b10aa6 0x10d42198693002a 0x54c01687f30cc2) (w 0x17ec336806f02aa 0x114c2ba85b70aa2 0x78c40a84250256 0x136a037c98d0206)))))) (q (q (q (q (q (w 0x136a1aec50306ba 0x17e427e82d31056 0x16d6181860b0b6a 0x136c2a383550f55) (w 0x1bc2da850306ba 0x10cc18184b102fe 0x15d43f98661086a 0x5540168153131a)) (q (w 0xd76212812b08a6 0x7ea258c6090d1d 0x20cc0fe44db8216 0x14541d6824b06d2) (w 0x2c43eb45038a26 0x1e443c78a628aeb 0xd6c05283888b6b 0x7ec21084348bf3))) (q (q (w 0x19b61cd841c8843 0x1eae06687af0f05 0x6443d7c87d08a1 0x2c406748158326) (w 0x21f61f483869067 0x220624682790a35 0x21b24c6c0a5070d 0x1e0c1c280a505c2)) (q (w 0xbcc1da83669363 0x85a4e1c55705aa 0xd9a546c0b503d6 0x1e6c3f483c7116a) (w 0x43e0bd810e951f 0x2dc1fd82911095 0xca6194841c9523 0x2a4e14e8227043d)))) (q (q (q (w 0x2a561cf83a30821 0x2a5e0c781990975 0x297a4fac4d113e9 0x1e1c31e4a998722) (w 0x13c4352869b0ac2 0x181a54ec08f1537 0x1041c746078746 0xec1c7403f807e)) (q (w 0x11d42bd403b806e 0x2a7e21a84330606 0x2a8614880b70431 0x2a8e27f83f30a45) (w 0x2a9605583fb0fe9 0xfd605583f5070d 0xb9a553ca170a49 0xb3c1b546058c0a))) (q (q (w 0xfcc1fc857a859f 0xabe15786b69553 0x104a3c5c1e50f15 0x4da555c41505fa) (w 0x5da556c5530b42 0x154c2cb4aaf8276 0x167409a4ab1821a 0xfe42944ab38b66)) (q (w 0x2ade05887aa956b 0x9fc1a54ab98112 0x114255dc2ad0566 0x2af641f821709ae) (w 0x1a9434c8abf8ef6 0xa3c2eb887e9583 0x7ea2ebc131094e 0x5c5584ac38206))))) (q (q (q (q (w 0x12da562c1f703f2 0x12842918ac7862e 0x1a8434486990f7e 0x1eae05587aa9593) (w 0x182a565c2230401 0x29c2566c3e707c2 0x2c410a4a718446 0x2ac1c34acf83c6)) (q (w 0x2c40b54ad187f6 0x182c30082e695a7 0x1a6c3f4888c95ab 0x21fa56bc4f106a6) (w 0x4ac3d14ad98256 0x2b6e27c87a88f47 0x126c13d4add8f7e 0x25064a0834284f7))) (q (q (w 0x1ba56fc4790af5 0x2b640fb828b030a 0x20fc3c8883103c6 0x169c3c384330b4a) (w 0x862037c4250206 0x161c51045a78a42 0x2b8601a88a495b3 0x115a571c0f90845)) (q (w 0x2c42da42df85be 0x2b96026815688af 0x1842302c5570c09 0x2c42b84ae786b6) (w 0x288c1c5457187d2 0xc5c4364ae987d2 0xedc1e4860a95d7 0x2bbe26c885a95db)))) (q (q (q (w 0x1dec3df88430425 0x13bc578c6a50d32 0x26e64dc8a0e95e7 0x1e3c352877b0162) (w 0xf6450f4af58d32 0x2be61c1821895ef 0x2bee0c081850865 0x216a57ec19d0af5)) (q (w 0x1a943bd812b138a 0x22da4e2c699107e 0x285410c4aff84fa 0x2c0657a84ee942b) (w 0x2714578877b15f1 0x13cc09582850d4a 0x10602082ea938b 0x332578c84d159d))) (q (q (w 0x14a257cc90d0afe 0xa1451187b90cee 0x1682581c3e90162 0x11344354b058aa6) (w 0xfa45118ae90f72 0x21ae05882851606 0x199c4fd814b08a1 0x17744be4ae98f0e)) (q (w 0x1aac35886b3107e 0x9f456d45dd884a 0x1ea2359c6570f7e 0x1b0449884b90552) (w 0x20fc334879b0d06 0x13e424d84710cca 0x1fb63f682b28d83 0x25f623a84730af5))))))) (q (q (q (q (q (q (w 0x1edc33bc7b90ced 0xa140588803160f 0x219e43389149007 0x24c2584c6c1124d) (w 0xf417542af855e 0x2c2e0ec85b2807b 0x214a53dc3e914f5 0x214e275869b0f36)) (q (w 0x2c3605680a30f49 0x2c3e1f684a50a45 0x104a588c04b11e5 0xb4421a43b18762) (w 0xb8c4af4105820a 0xfe4305412d825a 0x2c5614080dc9627 0x156623985590979))) (q (q (w 0x2c5e18a89f50709 0x2c6618b84a10975 0x55a2f9c5f301a5 0x4a44524b1b832a) (w 0xe742844b1d8b66 0x2bc2ab4b1f89f6 0x5f42bd4b21814a 0x2c9627c89149647)) (q (w 0x1a92593c227058d 0x23b2514c4f31452 0x23b6058802d0056 0x29062798a410d35) (w 0x2bc00a88a51625 0x16bc2cd4b13814a 0x2cae0dd804e9653 0x11dc28482fd096d)))) (q (q (q (w 0x1a84344869b0f36 0x2ca6594813685fb 0x2cb614382810b6d 0x1ea2593c29d164d) (w 0xd4c547492b9256 0x7f407e8652965f 0x2cce18e82f29663 0x132259ac1230431)) (q (w 0x133c2284b37869e 0x2cee24d89151673 0x105259ec3190af5 0xf0446e4b3f937a) (w 0x6540ce845091bb 0x10943f981549683 0xc7425d47f38206 0x17fc53582e71687))) (q (q (w 0xe1405280af0a96 0x33a5a2c3530f06 0x55a5a3c047015e 0x2d26173802d006a) (w 0x2d242ff83b70b75 0xe225a5c353070a 0xbcc2ff8b211692 0xc545a14b498b76)) (q (w 0x2d0e1a983851696 0x2d0c5028b191691 0xda41b583010382 0x97c5964b4986a6) (w 0x5aa5a6c64b1697 0x98c4aa4b4f8156 0x2d462a98b2c92ab 0x2c842ab82e30711))))) (q (q (q (q (w 0xb340a8836696a7 0x2d561d0868e82a3 0x27de4d882e113ed 0xedc0b58b2105e6) (w 0x20fc3c78425025a 0xb441b483010d32 0x1a6c3f4835306d6 0xc743f84b5789e2)) (q (w 0x2d6e1fc838516b3 0xd4c45289f70c15 0x201a4fbc83f0f1e 0xc6c5ac4b4d969a) (w 0xd3c07a842296bb 0x1d144fe85331242 0x1fa41a98369075a 0xe6c311873b0d36))) (q (q (w 0x1b741b084e906fa 0x1d021cdc4f1169e 0x16b45ab839b1692 0x1a2434c878f0d4a) (w 0xd4c1b582d10d42 0xe6e278869b0fd2 0x1a6c3f4835311ad 0xe6e1cd862389e2)) (q (w 0x5ac05280af13ed 0xdac1808699076e 0x1a6c3f4835306d2 0x1bd25a4c42509e2) (w 0xebc305439b8736 0xe145558413062a 0xe6a1d7c353082a 0x11fc285439b8112)))) (q (q (q (w 0x4ac546886c96af 0xc0416888ed15aa 0xda41b58833140a 0x1fa435285890ef6) (w 0xd4c507831b0d36 0x1a643c780b10f06 0x904421486d89e2 0xda41d0868f03da)) (q (w 0x24fc05287bf03de 0x1a6c3f484250d32 0x27dc044835309e2 0x109408281510aa6) (w 0x1e1c3f4869906a6 0x2bc05284f10d36 0x9040f64b5f927e 0x145c299873083db))) (q (q (w 0x6344148271168a 0x1efc3958529052a 0x1a643c786a10d12 0x1d8c2728718968b) (w 0x1f9c2808b45149e 0xeb4055839b077e 0xc742a585df06d2 0x1fa41b582d10c0a)) (q (w 0x24fc05280af0d36 0x1e3c1a9838516be 0x1c8a3f3c4f10d32 0x1fc45a2c77309ca) (w 0xb44302831d0fce 0x1efc34d87e906d6 0x1a643c78353070a 0x24fc05780a509e2)))))) (q (q (q (q (q (w 0x63c09c47e796be 0x1f9a0c7c15502b2 0x8c04e47e78112 0x5aa011c9e31416) (w 0x28144fb8b5f814a 0x1a6441f812d0fce 0x1e1c2128151020a 0xd4c278869b0fd2)) (q (w 0x2041f989f696c3 0x4b4082815116c2 0x1e1c3f48353084a 0x13c434c883f0d36) (w 0x2c841dd4b618fce 0xd4c1b483e702d6 0x2d8e278869b0fd2 0x155c5b2c047019d))) (q (q (w 0x141734b679642 0x2c845b385ff0712 0xfe45b3c2f30b76 0x1a643c786a50b12) (w 0xda41b58301140a 0x13c434d87e906a6 0x1fa41a9836b05a2 0x2d8404484f10d36)) (q (w 0x22443647e78fce 0x293c37f47e78fce 0x27dc1dd83b50dee 0xdac1d682d11642) (w 0x2bc052835306d2 0x1bc427286fb084a 0x109417081510112 0x24fc1c284e50df6)))) (q (q (q (w 0x1fa41cd86f306a6 0x1a643c7869b0f0e 0xeee3f386f109e2 0x1bdc52787bd0dfd) (w 0xdac1d682d116c6 0x1a6c3f4835306d2 0xe6c3f386f309e2 0x162451380890776)) (q (w 0xb521cdc4f10d4a 0x13f428543bb814a 0xb2429b86e289fb 0x1ef613a822113a6) (w 0x1c8c376822112d5 0x21b614285248fcf 0x43e0aa810f02ad 0x55e069801505a9))) (q (q (w 0xe6c49f80a5015e 0xdac18086a50b12 0x1a6c3f4835306d2 0x5443c496b89e2) (w 0x27de1c480cf0636 0x34a513c01501a5 0x25ac50289f71626 0x1e3c35285890736)) (q (w 0xda41b583010d32 0x13c434d87e906a6 0x1e0c50289f68737 0xd4c1b4836b0602) (w 0xe6e044839a92d7 0x2c4e553844d0431 0x2d325accb5905e5 0x26c45a14b4d8696))))) (q (q (q (q (w 0x120c2db83b7035e 0x23340fe818503ca 0x16b43828a9d0206 0x1a8434486a50ac2) (w 0x2942a98b210cea 0x24fc05786990f1e 0xd4c1b4836b0602 0x55c278869b0fd2)) (q (w 0x2bc05286a50b12 0xda41b58301127e 0x13c434d87e906a6 0xed41808b588907) (w 0x1fa41b4836b0906 0x24fc59087bf0d36 0x1a643c78353070a 0x16244f7808909e2))) (q (q (w 0xe6e1cd84f10d4a 0x16241fc8b4916cd 0x281434c878f0d4a 0xd4c1b583690602) (w 0x120e278869b0fd2 0x2d1c3c783bb13ed 0x1a942c486990906 0xda41b58301140a)) (q (w 0x13c434d87e906a6 0x16244f780890736 0xeba1cdc4f10d4a 0x2bc311808d114a) (w 0x1e3c3518649014a 0xfa449f84f10d32 0x96408381fc875f 0x14a41d08b328777)))) (q (q (q (w 0xe862a98b2d0a4e 0x23c16883bb1642 0x120e05780a50602 0x5aa311c39b0de9) (w 0xfe417988cd9642 0xb4450283690602 0x1fa41a9808f06d6 0x23ca4d8c4f10d36)) (q (w 0x2d5a4fbcb21002a 0x52c4ac4a9d84c2 0x9d429b82c88297 0xe862ab83a09667) (w 0x2d0e17081270af5 0x257659d895d105d 0x2d2614b829b02ed 0x5622e8c0110ba1))) (q (q (w 0x12da5abc011002e 0x7f25acc315063a 0x27725b0c0fd04b2 0x13fc17949dd8a02) (w 0x19e145806696c7 0x148c0f6831d0b8d 0x149a0f6c4d31086 0xb525b3c5010476)) (q (w 0x2da61b4836b0602 0x2dae29985350e55 0x2db607e826503f9 0x854095851f0961) (w 0x282c38344b1842e 0x2dbe3b387190e56 0x10fa5b8c51f0d1d 0x2d44d5445988b2)))))))) (q (q (q (q (q (q (q (w 0x26ae0f58b71016b 0x1a3a5b9c12b05cd 0x14fc49b4b75841a 0x2de6060821e96ef) (w 0x16da5bdc12702a5 0x141c2154b7d8506 0xe6e0a4839a8857 0x258a283c1df164d)) (q (w 0x2dfe29f81df12a6 0x124a5c0c26f101d 0x61c407851714ca 0x61e13a8b331026) (w 0xb241618297101d 0x259c40786a8852f 0x188a249c29704de 0x116c22146a98446))) (q (q (w 0x93412c85b69667 0x2e0e05e800e849b 0x1a425c2c4250869 0x45c5994b8784a2) (w 0x2e260558a209667 0x1bb439a85e7001d 0x3dc36c46ff8dfe 0x2e3608b8aca9717)) (q (w 0xa8615182a102ed 0x1c42593cb81164d 0x1c0a354c6a9045a 0x1aa63548701044e) (w 0x7da5c0c0b1127d 0x201a5c7c259020e 0x1c625c8c2830362 0x2e4e5698b8b9716)))) (q (q (q (w 0x1bfa0c3c537030d 0x4ec3f380bd0d2e 0x9d446286ed0e46 0x16243d340bd8406) (w 0x2b4c05e46978d4a 0x92455740bd8736 0x1dc36e82991526 0xd84545802300ea)) (q (w 0x8e3e88b9304ea 0x3c40780770491 0xa743de8275022a 0x1c643b38b6f0bce) (w 0x61c39147678dc6 0x1b41bd809c8f7b 0x2c8406580450aae 0xdac2ac82d105e6))) (q (q (w 0x1b4c2c487e90d12 0x774352869b0d42 0x1ddc4e984eb0356 0x61c5bb86ed0ede) (w 0xfcc1fd835306c2 0x1bfa036cb8d07f2 0x4ec3f38a6900ea 0x1b413688c5101e)) (q (w 0xe6c3b387bd030e 0x290404480bd0046 0x2b4c31183af07f6 0x1e7410f406d8112) (w 0x2984138813b0546 0x5045bc40cb950e 0x1b6036872483bb 0x1c0414bcb27052d))))) (q (q (q (q (w 0x14dc07b808915a6 0x1c1c381870f0dae 0xfec1d7862300da 0x28a4354406d9482) (w 0x183a036c62300da 0x904215868f0892 0x1efc2918b6709fa 0x112456a424189f2)) (q (w 0x2cc0f6842b8d1e 0x178c0ce8033052a 0x1efc291831d0b8e 0x2ce1a9878f070a) (w 0x904059820f0855 0x148c019831d0b8e 0x1e3c3df836b070a 0xf1c1da87e90f36))) (q (q (w 0x20f449f869b0d32 0xd4c27c894509d6 0x2a4c0918b3a8167 0x27c41f87bf168a) (w 0x1bb4275893f0d32 0x1ef45bb81870eee 0xebc05e80230ece 0x2240598623045a)) (q (w 0x2e04036893d00da 0x9240bb402380da 0x87c007813b00ee 0xdec08882a103ba) (w 0x20d203bc0cb1596 0x1dc13c82710542 0x1b6a03bc93f013e 0x2cc39a8077127a)))) (q (q (q (w 0x2e0435487110112 0x8e03686230046 0x1de29b80f7052d 0x1c3c03b89230dad) (w 0x1aa438080890166 0x8c38387031702 0x8e31183af00da 0x258a036c1d70531)) (q (w 0x2ce13b826f101e 0x57c0b284610241 0x168430182e6817b 0x2342ab40cb826e) (w 0x289c46641218102 0x20f41b5830105e6 0x1a942c483530112 0xfcc275869b0fd2))) (q (q (w 0x128c29241ed87f2 0x2b2c08882a0841f 0x2cac4fe424184e2 0x152c1d0856704be) (w 0xcc3df86a50be2 0x1a643c78353070a 0x92400a89fc8493 0x24fc044883d0602)) (q (w 0xe6c01184eb03da 0x7b449f80a50ffa 0x14fc29987348047 0xa5e2a082aa8493) (w 0x25aa1cdc4a30971 0xd9401189b113ee 0xfe41f9830105e6 0x1a6c3f486a50b12)))))) (q (q (q (q (q (w 0x1ff427886990f1e 0xebe4b382c28743 0xd9424180a502ad 0x162401180330602) (w 0xe143df86a50ac2 0xd4c27586990f1e 0x1cba0abc1ed127e 0x924283436589ca)) (q (w 0x10343bb86ed0fa2 0x92403b86dc8493 0x92639282270156 0x2454179819513a1) (w 0x2ac41782e11676 0x24fc3fe830106ca 0x1e3c1c287bf107e 0x7b41a984eb0d32))) (q (q (w 0x177c055829486cb 0x20a40bf85010b5e 0x2d6425d85230a52 0x257456a8315063a) (w 0xedc1248365044e 0x1a241c2803302ae 0x27c3c7883f0f7e 0x13ac49f86990d42)) (q (w 0xc0452081ed06a6 0x4340fd40338ffa 0xcc1df873a82af 0x188c0118ad70e26) (w 0xcc1d08b808067 0x1a6c3f48353111a 0x12ea011c02309d6 0xefc3f540338c8e)))) (q (q (q (w 0x22820f6c353144a 0x1d0a124c4f904c6 0xd4c12443658046 0xe8627083648493) (w 0x221433486c31675 0xefc3eb442b8c62 0x44e089854e8893 0x295a241c7c71261)) (q (w 0x22445f44fd86a6 0x27022acc3cb0a9f 0x178e1a983e9077a 0x2dfc3ba84710a9d) (w 0x178a2a7c3cb01ee 0x1ccc2a787650162 0x13e44a186eb09fa 0xe84011872106a6))) (q (q (w 0x178e46987a68a9f 0x2702307c35306d6 0x178c48b462387d6 0x107a2f1c3530112) (w 0x2b8410c4647861a 0x182c3c88285016a 0x33418d82d10afe 0x2244808ab90c1e)) (q (w 0x2c41dbc3c9076e 0x18ca354c0230e42 0x1aa405886d38112 0x1aa6011872106a6) (w 0x1b5e1f48a230f05 0x1bfe12580890955 0x2dc52783ad0f91 0x1d940c387d90112))))) (q (q (q (q (w 0x2c43bc8a6f0e66 0x8c390854f0d52 0x22144b5454f8742 0x17542ed87e90b0e) (w 0x143412582008d53 0x245c31386b509f2 0x45c1a980890796 0x1c3e2a780230eda)) (q (w 0x8023b3c5331031 0x1cca3bbc2850dfe 0x45c39087771412 0x2c401187790eda) (w 0x8c390854f0e1e 0x14e427b454f8742 0x2b74355470f88ca 0x1ef62a0839a8eef))) (q (q (w 0x183a33cc0b10cf1 0x26ac2ab460f8112 0x15fc17182f30f22 0x236c319839d07f2) (w 0x2c41a98ab70f4e 0x109430782cd05a2 0x1c4c04484dd0e7e 0x1f1e39e854f0742)) (q (w 0x110c220802505b5 0x45c16dc205004b 0xd843e387c988c6 0x11dc56f454f8a9e) (w 0x1f46125891e8f8f 0x14922a7c54f0e09 0xedc39947e78332 0xe8439080b1045a)))) (q (q (q (w 0x153c11880230eda 0x1c8405883530da6 0x8c2a782310742 0x8c42f18720876f) (w 0x1ec55b47eb8046 0xab412582070ffb 0x2c43c186350be2 0x22360d882b0907b)) (q (w 0x29742f785b90eea 0xbcc2c3824f04be 0x33425586ff0636 0x2c41ce89010792) (w 0x8c3bc87650112 0xd4c41e86d3075a 0x1b5c14281170162 0x1c8405883b70fd6))) (q (q (w 0xe8411682310e66 0x1b4a1dbc0230a9e 0xedc382454f8796 0x8c611887c8876f) (w 0x1b4e1e983db05f1 0x145416184910531 0x1bfe48583b68daf 0xe241fc802d15a9)) (q (w 0x160431680cf0f06 0xa1c14b462d86a6 0x1f260d8839a852f 0xc9237fc6ff0e89) (w 0x1e5a192c3f905c2 0x25aa3cbc2850162 0x173c3c785870c4e 0x27e44ac47eb8b92))))))) (q (q (q (q (q (q (w 0x228604981ec907b 0x105a06fc0df0901 0x1b0c4ae44818682 0x18c631888850cd2) (w 0x1f5a45fc34d0845 0x233605583fb0796 0x1e0a447c353111d 0x128c404466f8cde)) (q (w 0x234e13f8b7c9013 0xbe23d5c3fb0f55 0x242e1a388db869a 0x2ada48bc01303f9) (w 0x2ac2244923811e 0xe843cb87188893 0x14bc28287cf076e 0xfa41d0c3650dfe))) (q (q (w 0xe861db83a1111e 0xd941db879710bd 0x2bc1718af88dff 0x1f3e0de8ab28f2f) (w 0xb0a447c281050e 0x1584453406d80da 0xe1c1d686350a2e 0x1f5e04783530fae)) (q (w 0x2cc036c06d0591 0xfec39d86dd01ee 0x248c45087250742 0x3dc03640b3876e) (w 0x2ce059885e80db 0x2ce05982330e49 0x1724168883f06b9 0x109403781fb0842)))) (q (q (q (w 0x2572037c1e30206 0x20fc3df8387013e 0x6841d7435d8f1e 0xe8605887d68343) (w 0xebe44f877d14e9 0x189c31682cd06d5 0x40c45d85cf1062 0x20c408188ba876f)) (q (w 0x2c456785d50d52 0xd4c1db4421811e 0x33a1dbc0b1011e 0x18d445d8589029a) (w 0x78c3c187eb112e 0x18b604783530162 0x16e406784b10afd 0x85c45d80fd029a))) (q (q (w 0x1aa43f5828b051e 0xd4c05881e30842 0xeda210c62d011e 0x1c4a037c08f00de) (w 0x9bc0e843b78842 0xa7407986a7058e 0xa7407b81a083a3 0x161406741a18dba)) (q (w 0xebc46c86c68963 0x11242ba871f0db2 0x263c1d6807b128e 0x8bc13a83231476) (w 0xfa427085310e0a 0x28ea1d7c8a10166 0x1bbc37882750ffa 0x2cc1f488a1075e))))) (q (q (q (q (w 0xfcc03743af89c2 0xda2037c4210742 0x158431381fd104e 0x11bc21986610cbe) (w 0x1c6c08184250a06 0x23c1a9806f0e3a 0x1bc21483b680df 0x1bd427084dd0a62)) (q (w 0x9d44c7406f8166 0x1c141d0c531045e 0x13433987a6876f 0xfec37188d90d9a) (w 0xeb403d80fb0aea 0x9d41918a3b0402 0x1d8c383812b045e 0xa4433744218a62))) (q (q (w 0xfec36e444987f6 0x106403d85750dae 0xc8c51d843b075a 0x1084382822f04ea) (w 0xede26e8531076e 0x10ec20c86d70db1 0xc8c1d080890f56 0x1c0438c822f04ea)) (q (w 0x138429880b3076e 0x1b521dbc06f075e 0x106403d86d70f56 0xc8c51d83a10876) (w 0x1bbc37b822f04ea 0x2cc1d7806f076e 0x15840fe406f8a62 0x7f441c863c8167)))) (q (q (q (w 0x1be0378724875f 0x2cea1dbc0b70891 0x1efc59d44218d8a 0x1bc1b24449907e) (w 0x1de113807680df 0x219a1b2ca8b1691 0x142281c4cf0896 0xefc49a4575806e)) (q (w 0x18b60c68b308b0b 0x242231ec8051085 0x221c1c3465f85fe 0x19be02380d08cc3) (w 0x19f22c2c3530b09 0x932339c513061a 0x18f43f746a78362 0x1b1e1c88af68c7b))) (q (q (w 0x53a366c5331509 0xd641fa414f82fe 0x61e116818687eb 0x2052249c2270925) (w 0x21c5a746d78262 0x68629b81a08e03 0x270a3bec317162d 0x287c16e47ab9056)) (q (w 0xdd418784f70872 0x14bc1ec8513072e 0x4a41808ad48873 0x86430786330256) (w 0xc6c2bf83f30f22 0x2c448087a7156e 0x1bc389828506a6 0x12ea307c6f509c2)))))) (q (q (q (q (q (w 0x1bfc037465f8cbe 0x7b43b2406f8c1e 0x128424d86048c1f 0x1be03787428dff) (w 0xab22b1c5630afd 0x224037463d8c7a 0x1f5e0f485b280df 0xfec05b86611541)) (q (w 0x1fae59c87a88cc3 0x1ba3f7c2710405 0x9c428b47fd8046 0x20c43c383ae900b) (w 0x1ec406643af8206 0x2cb440485b68f63 0xd6c05287b09013 0xb43c480cc8f63))) (q (q (w 0x42c3284789815e 0xe1240ac3bb03fa 0x180c2e38a6b073e 0xe7c0578386904f) (w 0x209e19c85c7104e 0x4e241ccb2d0559 0x16bc2cd81398056 0xcc20a486782b2)) (q (w 0x221e11484388067 0x259a44bc4390e75 0x1052316c24b0c5a 0xc7430248a190c6) (w 0x229e18e8afc8c0b 0xac2480c25b1029 0x1a9e59682ad0d4e 0x3c20c7c101031d)))) (q (q (q (w 0x145a491c40900ba 0x24fe29b893d87b2 0x1c4a2afc55f0709 0xeb44d2494389ca) (w 0x26ae0de8b2c92d7 0x16da08cc11911dd 0xaca4d8c24f04be 0x16da4d5c2ad1356)) (q (w 0xb724e1c25304ca 0x2ac0d043098612 0x68611380cd013e 0x9324e8c0150869) (w 0x1a9e35389ab02d2 0x7940fc49d38aa6 0x126416f8af493ef 0x2c43df8aa709de))) (q (q (w 0xb7e0588791166a 0x1a5c4a149f992b6 0x8ec594469789de 0x28640ca88ed0302) (w 0x1e3c56782171066 0x1a643bd85890ac2 0x78c3fd84ef0d4a 0x5ec15949fd8162)) (q (w 0x250a12cc25903fa 0x1a5c3a14a098f4e 0x7143254a2589ba 0x28a616b82f8944f) (w 0x1a942f888270d4d 0xfa455586990f1e 0x104c20a86a30c92 0x209e1f486a30c92))))) (q (q (q (q (w 0x1fc04580af13a5 0x344016838a93a7 0x1fc04589d30aa6 0x17c4353878f0b12) (w 0x1a9e27786990d4a 0x1c144e9c0871449 0x1fd40238604944b 0x19ba302c0d10716)) (q (w 0xd644bf466f815e 0x22b41c387f5063a 0x2022520c3e90716 0x26ac0e0825f049e) (w 0xab4140834a9013 0x2c44714a578566 0xfcc1ac838691c7 0x2e605c89cc94d3))) (q (q (w 0xebc327807b0595 0xb162dc82c48597 0x20e04180910aa5 0x7f216ec2dd14bd) (w 0x270a1d7c15910c2 0x24426d40838106 0x4ac2b180cc8123 0x2862327c0b103c6)) (q (w 0x29e22e5c0cd0b96 0x2872430c1e30256 0x7e24e1c1e30162 0x15fc418878f0f72) (w 0x21c4e6ca210b02 0xe12535c0ab143b 0x2bc5984a6f89aa 0x1584043816b010e)))) (q (q (q (w 0x176a53cc4f10d4a 0x21c3274a8595b2 0x218605888608c9f 0x2a1e0ef822d0581) (w 0x22b2545cac109e1 0x44410048ad8162 0x5cc1524a93845a 0x265c1ba417382e2)) (q (w 0xbe2152c513143e 0x131626684c50656 0x121c544836f087d 0xa9627a82a486df) (w 0x9d4117843b0741 0x145c1b88a3a8743 0xb2a21dc3a104ea 0xb2e1ec87f707b2))) (q (q (w 0x10fe278869b0e7a 0x108c194863b11b5 0x29aa266c3d9056e 0x258c36a84f587f6) (w 0x92c13b826f03b6 0x1a6a36ac3d90a2e 0x1fde27882cb8596 0x258c3fb84f50dc9)) (q (w 0x9bc13b824b03b6 0x1b543a183d90a2e 0x8841bd811e8dab 0xc8a08fc2751416) (w 0x259c28b47f787b2 0x28ee0438a1891b7 0x158428b8a6b8496 0xf6438284f10d4a)))))))))) (q (q (q (w 0x3142ba80bc9513 0x1abc5a4813b106a 0x5c40ef822700ee 0x3145448712818b) (w 0x3161be83d911b6 0xb722bac59d0cf5 0x29e216ec3d9143e 0x1dc374467b831a)) (q (w 0x1abe386871f0e02 0x145a04dc0750135 0x108a266c3d9099a 0x133428b8673056e) (w 0xf6433944cd87b2 0x236e5148a5e8ce7 0x1fce2d6812b0fe5 0x25fa4e9c9d30e7d))) (q (w 0x26bc20a899b14ea 0x162425783e9010e 0x192434c883f0d4a 0xc0c27784250d46) (w 0x1bd432e810313e2 0x197639e873b13a6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25993897505195122300600324),(14,62871669684270893737582734),(16,846777897163235461),(17,8120885333),(18,1044961021859758229),(23,1026920227353051177),(25,4169459609949992255536),(29,999917878961578119),(30,126457663250575),(31,999917878961823879),(32,126457663250599),(43,4612194984565821636688),(44,8892371093253319286929),(50,871594416043331936725246484511),(51,210013029621815),(52,4612194984565821653040),(54,77379554359467531004354719),(55,139096274690133),(56,210013029670971),(59,9335065917328345866399),(65,274748717414916102),(72,1387164214124494853),(77,98966181159044),(89,1950091627557322772),(90,1396163717401862163),(92,11437373169107428777991),(94,4888516330822665503396764843049092),(98,42540427911502140677627969071741870167),(101,30830486412029407640477702),(109,4612194980716456894495),(110,210014103388219),(111,33853944789819433645621292),(114,33853944789827131569438764),(116,544968543817842708),(130,13134536697925339521029),(135,732948758531360015135107252228),(137,1139538264442904745),(140,1044961021926908037),(143,76472970675218252400263336),(144,224855832305670),(150,13208332683068834127879),(153,6287802010311564371225781291073540),(156,10847144912193109417993),(161,127005875298344),(165,108202919603131817482592293),(167,37480832969660160073408558),(168,107606942186589563183054925),(171,6247705145132758223098010373619716),(174,1049442079418425492),(181,8120352788),(183,220455974060076),(185,105015575683230),(186,138551351550127),(195,9335065917328211648672),(196,77380587588826831726772405),(199,6004321182253595136336352428212229),(203,1396146124410445839),(205,175926222970928),(207,128452426897000134244352014),(208,693322894859807707752846516244),(211,1076466426632970421),(219,1612345298225651719),(221,1441187618913361937),(229,89462835188956368241614856),(232,77380587377133459648798865),(236,218256749289476),(237,132504104681649),(238,7010591510957722427527),(246,53332153114644),(263,1720442135448633391),(269,37783101291036414134501407),(280,1121522215525195945),(287,229256563884124),(288,76471605571119701638324383),(289,63145469517485875874379903688447328334),(290,1396149973036711967),(292,562997787881906196),(294,1819489987679658030),(300,11807303351597028188180),(312,139100905971886),(317,4612194981816908103728),(331,14094753691269427855407),(332,106115691282591),(335,1612349146651205702),(336,105015642783903),(338,77380587629359230520828089),(343,309521886228262374873621823536),(354,33854018585804027250196524),(357,933484170208697991859079127081),(359,12544168821175965876229),(362,3689691126247949647876),(365,8560320691076481851556),(366,9335079445721628975308),(367,124830151204858703735406647),(377,224306412503116),(382,13909408048608216727629),(388,125358352932996),(392,31131979875570177766735876),(399,8377581055865370199753447348756550),(401,1153060607593291957),(402,4058747620859629395990),(404,9445746396616225054880),(410,175930249584699),(413,140754468700269),(420,77379554490087314904318097),(421,1819489987478298665),(430,1022594089789443674375459627090),(431,14351972260597132320786),(433,1720568579890094159),(434,9334921801040758481065),(439,76473745654669071571689685),(441,8560320693827206938773),(445,103366442524805),(461,1657386792527462447),(464,77380587629352631638859944),(471,18135842865286575351300104),(472,1585335794821480539),(475,391859900516810783),(477,11363649248705133256724),(498,563017030140936257),(503,1585320400517718047),(506,188022595969055),(517,51681409089595),(519,14020088513049668231213),(528,15939599230480971186214),(531,213861857525859),(533,1544796801508032550),(536,4612235513113841639501),(539,945814603091556729632995000364),(540,1139547610023633080),(541,77380587629350982371418280),(543,633901773084934050677474631721),(548,1860048775423967270),(555,1860038328989442086),(556,1085497268072390852),(576,1585329197751697425),(577,13614260143428863828028),(585,9445872482560169549984),(597,292768064666255380),(600,1771072099553036632072),(602,1711436585461653596),(610,77380144848956865224736944),(614,633901773084934052332917235897),(621,11363649242107861958661),(634,47832782774303),(638,68725315903553),(641,34155954879300504348409895),(643,77380144655275139924230303),(661,272377942098623948079652716566),(672,210014908588079),(675,213856219611140),(676,186923486978116),(677,216055242866692),(678,53332622876734),(679,68725181661206),(680,213858904293420),(681,222652312633348),(682,3318039),(683,224851335888900),(684,563017030879060050),(685,176480005619772),(686,207262304362544),(687,4501501001627026997318),(688,3547445),(689,1265541735216627734),(690,1475820599486753849348),(692,3350793),(693,1860038327513047062),(694,3318029),(695,1589822349669490710),(696,436896996973273136),(697,1396149973305188374),(698,3006759),(699,30239120154632),(700,563003283426557983),(701,3320765255823988736044),(702,3350807),(705,3449113),(706,436900846740611092),(707,3514649),(708,3547417),(711,3547421),(712,544968543952085012),(714,3252517),(716,3350821),(718,3252519),(719,3285287),(721,3350823),(723,11437481277489053745174),(724,2892073),(725,3481897),(726,3547433),(727,216057927548972),(728,76473450488747290592059524),(729,217707194990636),(730,15237433991081509568534),(731,222105241501740),(732,224854020571180),(733,216060075294796),(737,153935319212039),(738,220458121805900),(739,222657145061452),(741,270246217768943636),(742,68725986746421),(744,1333088032240345093),(745,10603913239),(747,549495783079452719),(750,115154353777909426801123369),(753,68725315903543),(754,3350847),(755,869295344739147911),(760,3547457),(761,14943123730141731241990),(762,4612172460519632535612),(763,14020966716625669070893),(764,188022327394323),(765,3318085),(768,3252551),(769,3318087),(770,63477574076091434879034625642232692740),(771,14757823148216879308818),(772,224307217989731),(773,217709342736460),(774,216060880781411),(775,9150593932853005426708),(776,1878068121400131634),(777,1896082519909613618),(779,563003286044246078),(780,3318097),(782,1333121018260430853),(783,3318111),(785,3579082729299630088214),(786,3449173),(787,3514709),(789,188572754493532),(790,762647535879179296554430398470),(791,3137879),(792,103672178258014779611078750),(793,414377900465373204),(797,9445872508950864920789),(798,3468280653922062213140),(802,2891897),(803,77379997225459182223335584),(804,3514721),(805,66524816048176),(807,463918594066391081),(808,762589200042650530362150666244),(809,762589200042650530363560067078),(810,1878060425020194852),(812,175926222913583),(813,1616859344019447902),(814,72846193355977702960193589),(815,61147003104704681321083656176239247404),(816,391858251249270815),(817,4612194981816908087334),(819,3449191),(820,3481959),(821,1616828004045307942),(822,633900261816965561004399952032),(823,153937466695687),(824,563016480384860191),(825,77380587588826834210037969),(827,115767265224433358701256726),(828,235851083079700),(829,6456905409186037669929),(830,9445872508401713119436),(831,544961945942654984),(835,4612194981816907989030),(836,3481969),(837,1031424932129874068),(839,1860053722890649650),(840,66524816064572),(841,7220787912409933663545093641322532),(842,544997681681383441),(843,127001713893396),(846,563017031751532604),(847,77380144799411771899838671),(851,36574175430889388984672277),(852,11474325221644538396692),(854,68725181521975),(855,42041703702134195872291216584394596406),(857,1607890078721253479),(860,1724940787072729168),(861,193528878342238),(864,13245325257006199382081),(867,1139534415213011077),(870,9335137996365679403184),(871,633894216007104708911106392080),(873,139103322218702),(874,2854839792378200246457136837260900918220218421),(875,13209264929289064030255),(892,8412548563055132721192),(895,4169464099250867585028),(896,66526292385823),(903,9187564039927108141225),(947,1139543212245655772),(955,1715940185089040446),(957,3547447),(958,14094852765514904248399),(959,210015110283326),(960,8412562077158187901096),(961,1540282755446382614),(962,210013029818430),(963,3416421),(964,423386195070885895),(965,1387155418501308469),(966,1387155418501275701),(967,3383639),(968,3383607),(969,563003286044246076),(970,279253417023684628),(971,495452589698220039),(972,1720443783642275871),(973,3416445),(974,100615985488004),(975,563017030879158366),(976,4612235513113774637133),(977,11437445230550092947487),(978,51509613221243524374061317447175159812),(979,153937466810388),(980,1720442135448969278),(981,6896328780477671077391603794493444),(982,102265185853589),(983,108210298332287599078989862),(984,51682885140499),(985,1396183508611162134),(986,34155733477832074415423532),(987,1544786353395785750),(988,1540282755446104086),(989,1396149973036736534),(990,14094969864054763257903),(991,3383679),(992,3137917),(993,47834460512287),(994,153937332322312),(995,37783101318059662709833774),(996,1657386792527601711),(997,169328817643570),(998,169330361245749),(999,2292073234949162710815533139550214),(1000,103912238129234),(1001,3137657),(1002,2629753),(1003,1783455692431409196),(1004,9150310206077084893214),(1005,2793793),(1006,192970331111500),(1007,549499634189058140),(1008,227057339187262),(1009,4612235516959917588540),(1010,13134644792563942072388),(1011,1720442132025958439),(1012,3416405),(1013,115465624150921100168511526),(1014,3579091739246523285552),(1015,1139511872942620820),(1016,210015110414430),(1017,130879428305966674848686121),(1018,14094852763866106617878),(1019,9445872500154369056949),(1020,3407993),(1021,544965795038658580),(1022,16979255381),(1023,210015110414398),(1024,222657614962764),(1025,563001636306821175),(1026,1153060607593193646),(1027,66524816064560),(1028,14906410425566791999529),(1029,217709812637772),(1030,2398355982998929981462),(1031,106115355779241),(1032,544965795038437381),(1033,77380144655277889508679840),(1034,762601591975086493424551100422),(1035,1387138925356941332),(1036,1153060609002873052),(1037,210014103388211),(1038,9445872508951536042172),(1039,2039894),(1040,983126),(1041,959370087072440467),(1042,959366236432547972),(1043,113945427922259952219463733),(1044,210013029539887),(1045,3136320334185749331972),(1046,139100905971776),(1047,1720437186975481918),(1048,3416373),(1049,1261055728110698504),(1050,7010591510958125162646),(1051,72846340790327503502999688),(1052,1819630175680692268),(1053,53332018757654),(1054,4501501006575768682534),(1055,3383655),(1056,210013231210558),(1057,210013029646387),(1058,77380587521269540660576461),(1059,1531270607113969684),(1060,72846562326919316090921136),(1061,14094852755069543628822),(1062,170978420703292),(1063,68727597662268),(1064,66524816048183),(1065,68727597703221),(1066,208915598639164),(1067,208915598770236),(1068,1711489367120257146),(1069,1396151622304153638),(1070,226503757905980),(1071,2039862),(1072,4464575984431777882153),(1073,115465403821309382422569039),(1074,33854018585810625662386222),(1075,49183504793438826594587634083144458276),(1076,175926222913567),(1077,4501469478078902706231),(1078,1720442135247331383),(1079,4612235510914550038588),(1080,3449129),(1081,4612235510914415722556),(1082,1387141674270367780),(1083,1878069772278399036),(1084,3689754181594427990020),(1085,1711436585461653564),(1086,1540284404713799702),(1087,1396149973036736550),(1088,9445872508950931742893),(1089,549492487162134590),(1090,3514711),(1091,9335174021313602265271),(1092,208915598770268),(1093,1531278304836354068),(1094,1441214007528112175),(1095,279794096247597654459292114950),(1096,3320765255824324354092),(1097,1711436584052072507),(1098,1441214007528054825),(1099,1139547609218089056),(1100,193522435891294),(1101,226507784724574),(1102,3121433),(1103,1585329197751713809),(1104,115465403821309382892380239),(1105,2140029502323630850052),(1106,218254266122244),(1107,33551012250551835888664620),(1108,633901471333153050184327233708),(1109,131956697178221),(1110,1261055728110870545),(1111,117658348167263),(1112,972895727079120967),(1113,136901614182452),(1114,14020088513049064480837),(1115,68727597441086),(1116,7748358370276404903083675552161841),(1117,1387155418165714980),(1118,1711498158918287452),(1119,77380144799410672119685280),(1120,114860497212369227316109332),(1121,1603349094557589572),(1122,106115557138606),(1123,1711436584052219964),(1124,102770058244436240212721684),(1125,216195324652470280),(1126,562997787881627668),(1127,46732935602207),(1128,193520556818517),(1129,1819489987813892140),(1130,170427993604127),(1131,1531277205324840980),(1132,9445602261634590695569),(1133,76473007712840831697854670),(1134,1585335794821341201),(1135,292766964349321236),(1136,18791702550),(1137,100066162040855),(1138,18790916104),(1139,1396146124611698710),(1140,141304224751680),(1141,12987016795678822875185),(1142,12618969110134265028615),(1143,1044961021926867077),(1144,208915598639163),(1145,153935184723973),(1146,68725986828343),(1147,1396198901304148006),(1148,68725987065909),(1149,14020088513050473570349),(1150,1400667318371532822),(1151,20871036948),(1152,93091014645392451706191878),(1153,175930249584688),(1154,1720443782971269151),(1155,1603340847750209572),(1156,37480722248671019093557292),(1157,132506252427473),(1158,15237506057473788264470),(1159,77378373754333815486283921),(1160,186925366042709),(1161,68725315903548),(1162,1720442135448969310),(1163,11363464594521126412293),(1164,77380144655277889709932703),(1165,1585320400853245969),(1166,9445602261634589638672),(1167,68725181661244),(1168,9664012297),(1169,68009715161141307633746065),(1170,4095641104608263618604),(1171,1612350795918647366),(1172,1657386792527913008),(1173,115465624150921100168577086),(1174,77379554463065167451390111),(1175,77380144799408473029337248),(1176,14020088513050473963580),(1177,2398355985748178911254),(1178,3579091739247865643028),(1179,9445818439364641202336),(1180,66526292484127),(1181,68727597604924),(1182,1153060607929000124),(1183,1139534415078629564),(1184,3542180230654153293840),(1185,1892406),(1186,68727597678654),(1187,1153060609002873020),(1188,1035945576267300947),(1189,9445872506202488479932),(1190,77380587521266241387331744),(1191,9445602261633180622909),(1192,1085473625753428145),(1193,77380144655275690485457056),(1194,1711436586065502273),(1195,1031425481885515909),(1196,1612349146651205670),(1197,3375225),(1198,945894395664112099661947134046),(1199,1612345298226036774),(1200,131951059410985),(1201,77379554359465331444252831),(1202,1139534415280119956),(1203,139101174472878),(1204,1531292598487629877),(1205,121504155836510),(1206,66524815949855),(1207,1135007166018068534),(1208,1135033556780195901),(1209,16911966269),(1210,1139516820946329748),(1211,13208377720165559099433),(1212,911232080909486138256526188585),(1213,1837530776884428881),(1214,34156176249234388490338350),(1215,4132476041012858945552),(1216,13577312605488041033805),(1217,4501514517374382620764),(1218,77378373745322217581052063),(1219,18790547461),(1220,963857187447693335),(1221,1720545485649223727),(1222,1540282755446358035),(1223,77380587534761645697310888),(1224,186925366026322),(1225,1720545488266518559),(1226,108210667235642776568184879),(1227,130307430326404),(1228,1441214007528095785),(1229,13209454080476299665487),(1230,167679415926828),(1231,1468220762757849127),(1232,1612345298024800335),(1233,1531279404817883141),(1234,66526963810396),(1235,53332421550142),(1236,1013431426489106636),(1237,1819630178901958716),(1238,170428463505427),(1239,23623114843),(1240,222105711386670),(1241,123709890928846),(1242,869298094457921700),(1243,14315177864286972772396),(1244,103374594950228149008785430),(1245,3394583749619435692052),(1246,1837662169597747281),(1247,153935319130120),(1248,3579091739247999860758),(1249,47832782790709),(1250,4464575984432448987177),(1251,1720435537305067551),(1252,27179261958),(1253,3099395315889243996164),(1254,3468379732013882720276),(1255,96114140846670166331080734),(1256,13134536697922050924549),(1258,1761334),(1259,1540298698834763798),(1260,1585329197751697485),(1261,1585329197751640141),(1262,210013029621791),(1263,68727597703262),(1264,167681563672652),(1265,1139516820879220884),(1266,4538335942979625869334),(1267,1396146124343336982),(1268,11437229051170506792998),(1269,1612345298225864751),(1270,37782510954696409709248534),(1271,153937332477957),(1272,544994935452770340),(1273,841829755485587614731245502468),(1274,1720437186371412047),(1275,1387141674538803220),(1276,8560329648241446993975),(1277,1603340847884836900),(1278,36573769570976976991485972),(1279,8120352776),(1280,3579091739248268337174),(1281,68727597809726),(1282,1531276106215890964),(1283,1603340847884836932),(1284,153947130748948),(1285,1139516820879220900),(1286,9482446177196128600118),(1287,1540278906820018231),(1288,3320765255821505380356),(1289,3088695),(1290,544969643463589910),(1291,554009278781251606),(1292,1387141674270367764),(1293,1396151622304153622),(1294,423386197755600918),(1296,18790916118),(1297,12654903331561725681686),(1298,15503622231),(1299,544997681681367057),(1300,1031444175731146949),(1301,1139547609687924917),(1302,1535760461839351828),(1303,169337474687026),(1304,3579051193655737417783),(1305,103911969529911),(1306,76473450434700800018350225),(1307,66524480462901),(1308,68727597441079),(1309,169328817659957),(1310,170427993727007),(1311,1139547610023633044),(1312,63477574076094457304264148651283390486),(1313,1139543212447015076),(1314,12080816263),(1315,1139543212782297220),(1316,563016480183476255),(1317,563016481458937918),(1318,1139534415481462938),(1319,1139534415548391605),(1320,1441187618913443888),(1321,1396163717603188789),(1322,1135039063399170237),(1323,1819630175680692265),(1324,13577312605486631624745),(1325,68725987065918),(1326,9335137994716412084412),(1328,846777347407683732),(1329,103374594981762691779313686),(1330,1031430430090764457),(1331,1860038328989499447),(1332,188022595969046),(1333,169337474703413),(1334,188572754436181),(1335,1540285504695230534),(1336,959367338091946117),(1337,8120336392),(1338,153934379515921),(1339,544971292731129894),(1341,1540284404713701431),(1342,1720443784515035223),(1343,193522435891280),(1344,175926223011871),(1345,544969643463712806),(1346,20871290902),(1347,77380144655278989490167977),(1349,4464607518425262374934),(1350,1396163716931960851),(1351,15385147574503101579341),(1352,1720563079982800927),(1353,869298094323638441),(1354,1585320401255948368),(1355,1657386790648406055),(1356,1139534415213011140),(1357,4464598510126361813012),(1358,14020088513049668362285),(1359,7220817623877866079342033702862884),(1361,210014103625815),(1362,1720563081526566943),(1363,14093857468346309992470),(1364,3505273228957730586668),(1365,193520556818509),(1366,30829305680793252013326340),(1368,30224768984008543076139012),(1369,17531416839961858464342022),(1370,1720435536634175550),(1373,14906410399176231149609),(1374,124833028351988749761298454),(1375,130881457479341079802462230),(1377,11363649242107862130708),(1378,6247229764068414440926157362839558),(1379,13577312605488510918735),(1380,1697924137312157775),(1381,846777347407683748),(1382,1783478785128718412),(1383,1396163717401862197),(1384,188022327492639),(1386,3763541157889266212870),(1389,1720443784716410942),(1390,1860055373164896318),(1393,77379554481080115716956305),(1394,1333091880732508177),(1395,15385134050510213890067),(1396,8539926918379562255679575762018345),(1397,28715308994614063085436932),(1398,217709544120398),(1399,1396161518579933222),(1400,3210026236890128506933),(1401,544987236119535654),(1402,1697904892972613687),(1405,1603336999258267693),(1407,105011750051905),(1408,544983388365766711),(1409,495449291163705399),(1410,162179173105668),(1411,14130629346659406372886),(1412,4612194981816908169281),(1413,2140070035821533782020),(1414,6287794582671328658943031914979332),(1415,1720442134777831503),(1416,153935184994309),(1417,945879886229626639420125274134),(1418,210014103412795),(1420,1657386791655301168),(1421,10920756244804012417032),(1422,143617668984422448746939432964),(1423,1711436585126060123),(1424,224855966539780),(1425,27203708975711765798461486),(1426,1720443784716410974),(1428,30829748429675369062522886),(1430,222105711403052),(1431,15385147574503235821645),(1433,1040457421158785193),(1435,77380144857966263972266129),(1436,1612356293946564646),(1437,14094924823110016024614),(1438,33551012273072582468943916),(1439,1837662169597747294),(1440,1612345298024652847),(1441,2089311044680134223620899460161575),(1443,1261055727171174407),(1444,106115691372716),(1445,222105711403069),(1446,1819520774273712169),(1447,66526292205588),(1448,2398360480549229871108),(1449,123625283092460846325055492),(1450,15237452008780970213426),(1451,1333091880732368901),(1453,14094852772111974023247),(1454,210015110160455),(1455,66526292115475),(1456,11363487112520941248532),(1457,224308627095628),(1458,1261030437128667143),(1460,841829452995864751357164568580),(1461,1157564208629153856),(1462,1387137825308483604),(1464,15237452009879877705778),(1465,98530332310453589293457414),(1466,124826092322162295106363431),(1468,7010591510957521100935),(1469,10920936388789107236900),(1473,824246153117745284),(1474,1603338098971279396),(1475,563016478237376571),(1476,153937466794015),(1477,7121262956101197283358),(1478,1031427681043259561),(1479,11363649248705133297709),(1480,544997681681326127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695589,get4 s2695589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13644e9cb8f1565 0x2140664a1f836e 0x5c40ea801c94bf 0x1c9435d8322803b) (w 0x13b435186490e0a 0x5c639d865d07d2 0x105a0eac9b11575 0x6b4158465d8786)) (q (w 0x7560ea8283035b 0x2d3253ccaab15a9 0x2c82544c9af0b8e 0x218c5444aa1810a) (w 0x2a260388aab082a 0x1efc3c786f507d2 0x13bc35186490d32 0x192a0b8c73b02e2))) (q (q (w 0x1242ab4aaf9362 0x1ec43c482f312fe 0x2aac4d7808701a6 0x29d23c4c3e9082a) (w 0x19dc4254a759542 0x2de14880b70f6e 0x20540a781f313e1 0x13bc35285610c96)) (q (w 0x7ce12f81ba829f 0x26bc431897f0af6 0x17c432484151556 0x1c43c786a50d46) (w 0x17ca33bc3e90f7e 0x2aba2f9c9c90f62 0x2bc30248158696 0x17cc0028001025a)))) (q (q (q (w 0x1a942c48071102a 0x1a643df883f0f1e 0x52c34945f389de 0x192c15682810a42) (w 0x1a6c3c386a50be2 0x10942778699107e 0xe0c0a6895e8297 0x11bc0b580d313e2)) (q (w 0x92c4d8851b1392 0x1a942c4812d0296 0xfe42778699107e 0x6b2096c5f307e6) (w 0x9d4382414b850e 0x192435d8818835b 0x5c41f484f30d46 0x4e40a941718e76))) (q (q (w 0x1a6c3c389788273 0x1a843448699107e 0x181605887128be7 0x26ac2598aa30b8d) (w 0xeb428b44b38566 0x1a8c32484130d27 0x26bc2e346bb89e6 0x259a404caab1012)) (q (w 0x245233dc24b0cf6 0x1c1240ac82f139e 0x19ee13a86f50cf6 0xd7648a84d106b9) (w 0x1e2233dc67b0e49 0x1efc324841510c6 0x1a6435185890f1e 0x1aea425c4ef0d4a))))) (q (q (q (q (w 0x19ee33d86bb87d2 0x2a2a4afc12b0891 0x18641a249798256 0x10545558b2d10c6) (w 0x1e3c3df8649055a 0x1a8c0da81bf0be2 0x13bc32586a50d32 0x5c437e824b07d2)) (q (w 0x1dec09943458cf6 0x1fc141827f037a 0x1bec32586a50116 0x13bc2e581e315e2) (w 0x9fe05886ef144a 0x2aca30cc1c10c95 0x20fc3df8b3b0502 0x18f43cb81b1037a))) (q (q (w 0x1a9c32586990936 0x1bbc13f84ef104e 0x1ed213fc61907d2 0x1c420a89af037a) (w 0x17c43df86490566 0x13cc35286990d46 0xfa413f8271031a 0x9fe1a2824b0cf6)) (q (w 0x1e3c35186491511 0xfa427986990f7e 0x5be0b785e0868b 0x24a213fc27f0d75) (w 0x186635086890676 0x2da13fc27f0e75 0x126c4bc40b787f6 0x4d42cf85e08c7b)))) (q (q (q (w 0xb8c0ca80b1102a 0x25644178aa50fea 0x234a2f0c49b124e 0x19ee15982ad037a) (w 0x1a9e3258b4b0561 0x25fa35dc33d0cb9 0x218c1798a4114ea 0xfa44d78aab082a)) (q (w 0x1bee0258b208ddf 0x5ac06880471421 0x12c4c346fd9642 0xce44bd86fd0f2f) (w 0xb8414f46fd8766 0x1e3c450449d893a 0x192434c87b58f7e 0x16c00e48638d46))) (q (q (w 0xfa443184ee803b 0x97c0da82b280b7 0x20bc0ca88149143 0x12a240ac7bf0892) (w 0x1e14469c523033a 0x1bf4377478589a2 0x1a942c48413082a 0x192434c87bf0f1e)) (q (w 0x1bd41f484f30d46 0x1bbc1f48aaa8ddf 0x1bbe27986a30c92 0x1bf61f083b30825) (w 0x14a24bcc49b1545 0xa0c44649878526 0x171c141c67b1362 0x223634587128cf7)))))) (q (q (q (q (q (w 0x1a424d5c6bb0cf5 0x2c451049cf84b6 0x22c03f85569483 0xc541d98a1094eb) (w 0x10542098aab0716 0x2b3419f865c9423 0x152c2b3804f1422 0x46008807d114a)) (q (w 0x11343c28575026d 0x1bbc0a487f5063a 0x2c41c58035070e 0x27d448a80ca867f) (w 0x65401a84d1067e 0x299c2da838b070e 0x1e3c05886ef0292 0xfa427986990f7e))) (q (q (w 0x13541bf844e8197 0x177c55185ba867f 0xce43df88150936 0x105455587011096) (w 0x13c434c86a30c92 0x1efc1ae437f8196 0x1c122b3c95b06bb 0x289439f437f86fe)) (q (w 0xb4008437f86fe 0x4606880cd0716 0x15d6479810b13a1 0x19dc2e388290d4d) (w 0x1efc35285f10dfa 0x1a8c3248aab0d32 0x186232ec05b09e6 0x12cc41785450552)))) (q (q (q (w 0x13a402d865d095e 0x1a942f882a7081a 0x2aac20a86990f7e 0x1a8c3248413075a) (w 0x12ce1bf82a989e6 0x1c2c02d88270f11 0x1a8c2c486490966 0x28941bf84f30d4a)) (q (w 0x25ac191405b87d2 0x32c2828711141a 0x14d4543437f80b6 0x421b2c27506ca) (w 0x1a9434c85890f1e 0xd94392401189e6 0x19521b2c6ef00b6 0x13ac28c869b08de))) (q (q (w 0x2e3407d876b084a 0xd9439882751416 0xdfc3778413075a 0x20521b2c64500b6) (w 0x1a643c787bf154a 0x126c59f85e509d6 0xd961b280cb0c8a 0x9c21bfc35d0d31)) (q (w 0x92c348827d106a 0xaa41b244b38446 0xd9615081dc8553 0x1c4a154c3e90551) (w 0xfd453c40cb8196 0x2ac3c786490716 0x1b9c34c86a310c6 0x3c01385e709d6))))) (q (q (q (q (w 0x29c439789e3012e 0x1394377805b0552 0x27c25985168553 0x197425785450022) (w 0x1a8c3248413075a 0x13a415482a709e6 0x16c0658149081a 0x2e0a008c3e90dde)) (q (w 0x20943f7405b83ba 0x29c4111813b0282 0x79c0578ab08197 0x7e4066825903fa) (w 0x16242f8825b010e 0xaa627786a50ac2 0x21c154891701a5 0x1a942b0858904b6))) (q (q (w 0x1b5438242a989de 0x8dc0088b6b02e2 0xb2c381423789d2 0x13cc11b86f30e5a) (w 0x8de0088b6b02e2 0x5c411b87f70e49 0x1c1a0b8c01116d6 0x1bdc38c87610fe6)) (q (w 0x294c37842378ec6 0x1c6a259c6a50ef6 0x12cc165876910c2 0x20fc11b85330e0a) (w 0x4427686a50d32 0xb2e008873a846f 0x214438e812d0e35 0xf6428b824b0dea)))) (q (q (q (w 0x20140c682cb0a66 0x8dc16583d90a66 0x271438c417182e2 0x2dac00887630dee) (w 0x5c211bc01104fe 0x5c611b83d90ece 0x27242a980a50199 0x1a4415982810696)) (q (w 0x13cc35285890be2 0x14cc21f8704846f 0x1d9a13fc2cb0dea 0xb2c13f834b87b2) (w 0x220408f872484ff 0x5c413f83d90a66 0x20b452e411f8596 0xb2c1ec827f023e))) (q (q (w 0x20140c6812c823f 0xf6437a873f0e7a 0xb2c13f8533023e 0x47e16583d90ece) (w 0x49c28081b902dd 0x112448a8619102a 0x12da096c6990f7e 0xf7c20f83370676)) (q (w 0x1b7443080f7025a 0x1d0424d8aa50e0a 0x1a843c787bf0d12 0x1c941ec84f30d32) (w 0x1bd4165811f0e7e 0x4b429b8724825b 0xf64527412d8596 0x4b6165812d02df))))))) (q (q (q (q (q (q (w 0x1c920b8c0f5083d 0x2c545a1412d825a 0x11cc49384511546 0x17cc41f87bf08ea) (w 0x109424d84ed0d32 0x47c37a87410e7a 0x614159427f825a 0x296417f877d1212)) (q (w 0x1efc3448aa31252 0x1a6435085f10f1e 0x126c0e084f30d4a 0x9fc21486f50e82) (w 0x47e096811f0a0a 0x1cfa096c9c91361 0x1a541a1411f823e 0x171c2dd8b2d0c2a))) (q (q (w 0x12e425d847508e6 0x3160f780c484ff 0xf6419dca4f0e09 0x2dac165811f018a) (w 0x2dc2062c7250022 0x1d0424d85e1067e 0x1efc41f878f084a 0x78c56784eb0d32)) (q (w 0x13ac352877b0292 0x1c4c04381a0887f 0x10fc27586a50b12 0x10fe19187048343) (w 0x68419d44b387b2 0x68639e82cb07b2 0x28822a2c51f16e9 0x178627586a50b12)))) (q (q (q (w 0x15163df8545154d 0x18442cd81e70a95 0x147e5a0851f026a 0x1c9406281a1023d) (w 0x25f40de8928818b 0x256455182e31566 0x1efc3448927093a 0x126c34c86a1107e)) (q (w 0x2bd20d0c2870502 0x1dec05882851626 0x179e34c87bf0d4a 0x148c17184d313a5) (w 0xa1c1408959053e 0xe2c50f83848c33 0x1e3c3528561089a 0xeea1c2c699107e))) (q (q (w 0xb8c28f8ab30116 0x14844ac829f067e 0xa7e1438281084a 0x3c41a80970fdd) (w 0x88c53881dd0f3a 0xb8c04389008777 0xa7c30c838508a6 0xa0414383bb0e0e)) (q (w 0x158434d814904fa 0x1a643df883f0d4a 0x1c6449c86e3084a 0x147e00884f30bce) (w 0xeec120c2a30481 0xa8c4e787068547 0x1b8c2f387190a3e 0x13cc00887611272))))) (q (q (q (q (w 0xd6c5c78b508547 0x53a1ddc3870f72 0x41c21a89f10606 0x154c3478b2d049a) (w 0xb8c1dd80a50702 0x186428e838508a6 0x1a6c3c386a50ac2 0x1a643df883f0f1e)) (q (w 0xa0421284f30bce 0x162414f8575050e 0x1a6c3c386a50ac2 0x13cc2f38699107e) (w 0x273c2578107884a 0x2e0c41a414f8a0a 0x88c538880503ba 0x1b7415087130dba))) (q (q (w 0x1c14440829f8e26 0x5240a783d90a66 0xa8c49c84f30bce 0x53e39e811f018a) (w 0x41a151c35b1319 0x273c27985e70342 0x1d02083c5050292 0x13cc2f381490342)) (q (w 0x4441b2800e8343 0x92c5308acb012e 0x1ba41118a710d22 0x1f3a1b2c71f0e1a) (w 0x374171827f13d6 0x12744938aa312b2 0x41c0d083650936 0x1a243df81490022)))) (q (q (q (w 0x20fc2f389390d42 0x2432008c4f30d32 0xaa2083c0af05c6 0x47c00881a18292) (w 0x87a13fc14f018a 0x29c4065824100b6 0x1c6c13f87090df2 0x24e42f380110dca)) (q (w 0x524062814f09e6 0x84422a4011823e 0x24a202dc83f121a 0x166c0de85bb08f6) (w 0x682062c1351566 0xd2c3a040cb8852 0x112c19f8544826b 0x4d424d805b0fea))) (q (q (w 0x2c40f18acf042e 0x20fc3c786a50ef6 0xb2c27886990f7e 0x4d6357873080b7) (w 0x1c9438980770db9 0x16c09a849b154a 0x13c434c878f0f7e 0x16e165834b03de)) (q (w 0xf6402d833b0e49 0x16e08f80110596 0x5a40d8865f0f91 0x4d614380c480ef) (w 0x16c08f80cb0021 0x53e44687048197 0x1a2c04b81dd001d 0x1c3413e8a710446)))))) (q (q (q (q (q (w 0x6861b2871f0dd2 0x1dc22480710189 0x126c55182e10706 0xa0409a40718f7e) (w 0x135428187a907f2 0x1c422a844f099e 0x41c551814f11c2 0x24e42f381a10936)) (q (w 0x20fc3df86890196 0x1a9434c86a10b12 0x10a40a4850509e6 0x47c00882cb0696) (w 0x2894008c73f00b6 0x1c614282de80b7 0x16c165816f0e49 0xf64519851680ef))) (q (q (w 0x31603b82cb0a66 0x31438984e50021 0x1a640388010818b 0x13a4062846d09e6) (w 0x26643a040cb80ee 0x1a942f8824b023f 0x219c0a9413589e6 0x70412f824f0296)) (q (w 0x16b42f88741023e 0x81c07d84f30d4a 0x111c06586f5026a 0x1dc062805b0022) (w 0x31403d8a08818b 0x13cc35285890022 0x32e3f08698818b 0x16bc34081bd0951)))) (q (q (q (w 0x92c2cd85a314a2 0x7a40cc815d026e 0x85455383f9006a 0xa142b58b010432) (w 0x4422380b100e2 0x17c4062814900b6 0x1a643df86a50ef6 0x444a1807709e6)) (q (w 0x31403d8696818b 0x1c42bf40c58022 0x10f410341358f4e 0x2c44ff415d8a32) (w 0x1d9c3ea811e82df 0x157208fc6f50496 0x1d040d0c4f30382 0x1bd41ec811f14ba))) (q (q (w 0x31400880771286 0x92c42e40778596 0x53c0ae828500e2 0xf6452781ef0e4a) (w 0x16c599845b0596 0x47e00880c500ee 0x58405881ab11bd 0x92c28881ff053e)) (q (w 0x4d4389414f80f6 0x3c0a2814f171a 0x24e408f807b012e 0x45c52784410e4a) (w 0x116c08c811300b6 0x31416583d900ee 0x23a43a140118022 0x1bd4327873e80b7))))) (q (q (q (q (w 0x217c3a140778e0a 0x72203bc0770022 0xa9421c40c5933a 0x21ac51189d68227) (w 0x1c4c08cc3e90162 0x10ec2708725023f 0x1cec008874300ee 0x190440441358e7e)) (q (w 0x89419c835d0bd2 0x7042b887130066 0x14b43a083e90936 0x1cec37a813500b6) (w 0x1dc00887430e7e 0x16e00887428067 0x1de01983d90226 0xcc03b852f0e85))) (q (q (w 0x155c59f40338022 0x16c26e803280ef 0x44e04c89568067 0x2c7209ac7d30fe1) (w 0xc5c5374145824a 0x14fc283414f9342 0xa3c098883c82bb 0x24644a8896283bb)) (q (w 0x28b44b4421192a6 0x91c06c40938126 0xd4203cc0eb00f2 0x1cdc17a82f70c76) (w 0x106c3a1881f00de 0x1be1e9841d01ea 0x1ff4120c0110e6d 0xa7e513875a84ff)))) (q (q (q (w 0x138c02081a902ed 0x12fc39c82f7071e 0x3bc07683510986 0xbd417b80d701d6) (w 0x107407a806f04fe 0x144c28b818b0836 0x293439c404187a6 0x106037827f0082)) (q (w 0xbaa037c0a902d5 0x1e406c838f001a 0x1ce2006c517048e 0x138c00640798ffa) (w 0x107417b8079149a 0x1ca2006c04107a6 0x1eb206bc7270022 0xf4c4b283ab048e))) (q (q (w 0x1041e985170e6e 0x89c41a400d801a 0x36613f87388083 0x3406c83910e6d) (w 0x3ae04f85e081b3 0x19b2076c04d14e5 0x3b437a40ef81ea 0x146a076c0890d92)) (q (w 0x1ce20c5c48d04ee 0x10e43a1424789ce 0xa961cb874284ff 0x91c39b888700b5) (w 0xb2e3c38a068553 0x89c15a883512cd 0xbae59c852485bf 0xaa627380790551)))))))) (q (q (q (q (q (q (q (w 0x1bd217bc4df0e85 0xa4450a434b9242 0xd26202834886a3 0x30a1b2c4010019) (w 0x128429440c38012 0x541b6438187da 0x19342c4808d01a6 0x28ea1c2c6430fd2)) (q (w 0x42421943ab84d2 0x9841288aa88213 0x34c01489f28777 0x1aa21dc9a3019a) (w 0x2ba435f406b81f2 0x2c9424d80690d7a 0x23ba034c471084a 0x54415411d823a))) (q (q (w 0x34c1b683690052 0xb4229443d819a 0xb60db80d10056 0x201c2778a1313cd) (w 0x7a401588a2836f 0x85410c8a5f01a2 0x1dec4d68589036e 0x262a0dbc4ef0d4a)) (q (w 0x13e415744498fa6 0x1ff438a42af850a 0x8c39444538e2e 0x36620180d888db) (w 0x11ee2dc86750909 0x24da242c33d1301 0x3dc0ae44a98a76 0x1ff4008874882bb)))) (q (q (q (w 0x140e2328836897f 0x77c4078a6508cd 0x58e116815f02c6 0x3fc4fd817f02a5) (w 0x1a6c3c386a50b5a 0x141e3ee83fe88cf 0x13ac34d879b10ad 0x144e1ab83688a23)) (q (w 0x37228ccadd0bd1 0xa3c3e3451d8516 0x113a290c28b0a3f 0x1a6a2a2c451133e) (w 0x230211fc4f3047e 0x13bc34d87e90f36 0x1e1c48384da8abb 0x24b22d1c10b1062))) (q (q (w 0xc2c20e45e781ee 0x13e424184b88617 0x1072241c4710936 0x186620083d187a2) (w 0x33a31dc2910489 0x1f4c417402b8056 0x1dec33484208c87 0x11c454d44218bb2)) (q (w 0x9ac3de857a8c8b 0x24c41e683b904ae 0x2c6425087f08c9f 0x1f1c135850a8cab) (w 0xd3c571465d8b72 0x2b24327465f8a7e 0x1e6c23884f91112 0x1a2434c87bf0d36))))) (q (q (q (q (w 0x2d044ca464f8d42 0x9a40494669884a 0xcbc199838e8127 0xcce1eb88be865f) (w 0xf5e0c2817f0c95 0x19b6043826903f9 0x133233ac31b15a9 0xd4c31144cd8a6e)) (q (w 0xfa43c946238156 0x1a2e4f287de8cef 0x1a3e241894f04f5 0x92c13e87770a15) (w 0x1a3c0d582c9058e 0xaba0d5c4f908e2 0x13fc48a468f84c6 0x17fc30085bb1016))) (q (q (w 0x10ac2108a628b77 0x2fc00744218256 0x1dec33387ae817f 0x108c200890a8857) (w 0xa3432e441d883a 0x13e417985070526 0xf6198803c8ccf 0x107449783331351)) (q (w 0x5ec4fd43318722 0x1aaa20ec4751252 0x51223ac6b7157e 0x70c572414583d2) (w 0x1b1421586be8d2b 0xef4311442b8a4a 0x2c4583877e8c47 0x5e40a2469787d2)))) (q (q (q (w 0x9f414c82150432 0x74c4b389468d4f 0x28a4244845883a7 0x20fc3df892a88b3) (w 0x285c06546af8936 0x32e14880a909de 0xefc46883ed0875 0xfc414485288877)) (q (w 0x74e29a81d28d7f 0xda417d801910f1 0x3ec5bd401986ce 0x1b563d9886c86cf) (w 0x149a065c3f10195 0x1144ff46e39186 0x1bbe46985268dd3 0x1bc60f0853f166d))) (q (q (w 0xcca165c2cb0d09 0x193c27643338a7e 0xb7e16f82c08c9f 0x2144342c17d0561) (w 0x1a942f88285036e 0xb2c25c46f389e6 0xb445142cb8936 0x3a37bc42513d6)) (q (w 0xde03a801f006e 0x1ed20a7c315029d 0x2044479431587d2 0xd2e1a580ce8df3) (w 0x2292381c01505a5 0x1c9a050c0a1014e 0x8c39c40a784c6 0x231408d89b48e0f)))))) (q (q (q (q (q (w 0x4439c411b9692 0x1a942c487c48e13 0x1c3638387368e17 0x1c7e3a887fd0eb9) (w 0x143c0c882ff0af5 0x17dc44982b3055a 0xd2607c83488567 0x143e3cb866f1149)) (q (w 0x142a2fbc4d314ed 0x1cc613082ab02fe 0x1d9e3bf819d0fe1 0xa14131855b0555) (w 0x2c447e82188ab7 0xa6c020476b86a6 0x1dde1398a928083 0x24f23bec0f51245))) (q (q (w 0x8cc28147858a5e 0x46e14d811a8a07 0x206214dc4a50649 0x14fc10843258a6a) (w 0x6ee13081ba8423 0x1a0417983f30ddd 0x60c43a468196c6 0x1a942b0826710ae)) (q (w 0x1972377c69b0f36 0x143232ec2f309f2 0x1d2a27dc4fb073a 0x260a3c4c7570ffa) (w 0x5ec219479387d2 0x66c0de81b682f7 0x11b439347a9850a 0x27a40a9446d8e66)))) (q (q (q (w 0x1eb629f881282a7 0x8523d7c2690f95 0x252a11ec23d0476 0x4ac33a47b38a66) (w 0x283c1c383c7076a 0x1e3c1b480b9042e 0x16042bf87e90f22 0x23c0f180b106a6)) (q (w 0x160626e873e8173 0x1e4433ac2170256 0x2a323dac0b103c6 0x2b0c5b4814d0d52) (w 0x1ed42e486211176 0x2e45a380cf0096 0x2c41a981e3011e 0x19d205cc7fd0e8a))) (q (q (w 0x172601187430162 0xd4c43e8a6d0e75 0x1b233ac0b10e76 0x8cc1db86dd0fa2) (w 0x19d414287250a7a 0x172437a80230e86 0x1ff43a28353042a 0x234067406d8162)) (q (w 0x2241a543b78096 0x1b721a5c22f121e 0x14f4330834b01ee 0x83433a80230e86) (w 0x1624058835304fa 0x1dec03681e30e0a 0x2d4353406d8e4a 0x162403683b70696))))) (q (q (q (q (w 0x1c1429e80b10ef6 0x1bd401187430172 0x12e2036c72501ee 0x1cfc56d849b0a42) (w 0xe1c5ad83f309ba 0x1b431a868d0d8a 0x84446c874112c2 0x14f4058835301ee)) (q (w 0x1bd405c8705045e 0x1d1401187430e4a 0x2dc36e406d8ffa 0xc2c496406d80da) (w 0x443a6430b880e 0xc5c3f8434b8ffa 0x1bbc27745218632 0x6540ce84548b93))) (q (q (w 0xf4620183d08c6b 0x1986095849b0855 0x45c532880f02c1 0xc5233ac461045a) (w 0x1a362bf85890c9a 0x108605883e90841 0x20e43a8083102d 0x22942ab8acd167d)) (q (w 0x1a9e1df87528aaf 0x5aa377c55303a9 0x7542a989c90146 0x1a942c487970be2) (w 0xe044d541d589e6 0x16f453980490392 0x26c42a885531392 0x19240cd88410892)))) (q (q (q (w 0x28c2f8877b0f7e 0x1a8c127825f015a 0x214437986a50d32 0x2b40ea828509e6) (w 0x1bec06941d58de6 0x2bec42b4449819a 0x11fe3cd878708fe 0x1142379c3e90ecd)) (q (w 0x200a24fc49f024e 0x1e3c4dc46fb87d2 0xf2c2ad47b58f22 0x17bc32483148ab7) (w 0xfa41f247bd8bd2 0xf5c42b47c589f2 0x1e5c337823687af 0x13bc352858904c6))) (q (q (w 0xace15984168f93 0x14223e5c9dd0af5 0x10461e0841105fe 0x1f1a3e7c0ab0715) (w 0xe40a347d187c6 0x1a642d384568fa7 0x115e05886a50ef6 0x14ec1618951058d)) (q (w 0x74c3c081da8587 0x2cf20edc1df04ea 0x2774555841502fa 0x2a0435f88291082) (w 0x1a8c2f887bf0c92 0xa2440386a50d32 0x1dec2d68152858f 0x23143824153824a))))))) (q (q (q (q (q (q (w 0x1afe18d844e8b4f 0x10aa3c0c3011169 0x17de142812b0bee 0x1f5627884571515) (w 0x82230cc3910c31 0xdc428b437386e6 0x1a9a1b8c27512ea 0x8c3a546a7878a)) (q (w 0x21123f0c0110fbb 0x1ee449947ef8a66 0x3923dcca2307d2 0x1494190857b041e) (w 0x6c407247f38efe 0x116417c40e58af6 0x5160f581448363 0xe620f5c4a90e81))) (q (q (w 0x69c454445989be 0x77c23282310f5a 0x137c39c87fd00da 0x254c153873708b2) (w 0x1b611782c30a76 0x1cec4578a5b0e89 0x1b41cb839306e2 0x254c161829904fa)) (q (w 0x812036c22f0a76 0x55406480fb00f6 0xccc24b86f11242 0x1cec24c87830e6e) (w 0x14ac2d58587110a 0x10942ec85db0af2 0x1cf43d1812b0e8a 0x117c1fd86f50742)))) (q (q (q (w 0x1b427b882108ca 0x1c4c39f86dd0152 0xa6413e84dd09d2 0x8bc29d89530586) (w 0x3262268a7a80db 0x1c140f5806d0e81 0x5561de836880db 0x2c42da857f1159)) (q (w 0x173438941a787d2 0x1ce20f5c06d09c2 0xb2426f824b1386 0x8c629d823303be) (w 0x121c1ea83dd0989 0xcc22f832503a6 0x1bd429d80b90e6e 0x202a05cc81f0067))) (q (q (w 0x8c405c41d383b2 0x138438981eb0e8a 0x1c3a0f5c06d0e82 0x24c3a242318466) (w 0x1cdc39c87fd06a6 0x24e0f18397072a 0x85c2ea88310f5d 0x1cfc3a282c38256)) (q (w 0x78c05884dd0066 0x1cec04982310dea 0x207c036874103d6 0x68c0a3403390be) (w 0x584160803900db 0x7e407d824b0a06 0x137438981e303f6 0x77c119853b09c2))))) (q (q (q (q (w 0x1ce2049c08708ca 0x138438984df1482 0x24e04985cf0b0e 0x217c0f180b10585) (w 0x137c26e87390e7e 0x1d120a3c0930dea 0x24e04981470172 0x217a05cc4d90c65)) (q (w 0x19e42e740938126 0x51e0f180870f5e 0x220a0d1c4991151 0x1a4c1f489c109a2) (w 0x9d40ed82c104fa 0x1bd20f5c22f0a76 0x2474456824b150e 0x9f4148858910de))) (q (q (w 0xf1444c88830c9a 0x2c40f5874509f2 0x1cec1f4822f0a76 0x1cea0f5c85f072e) (w 0x1b7448e80f7034e 0x1cec07c8920834f 0x1d140d385790aee 0x119437a83a10256)) (q (w 0x1cfc27084f70e26 0x69e117853b09ba 0x3dc04488cd0db9 0x1cdc1cc87fd0e8a) (w 0x1c141be81a703d6 0xce40f80330126 0x1b5c0cf40938e82 0xa3c0cb84a70262)))) (q (q (q (w 0x7ae37c81d8834f 0x94c37c8b0d0199 0x1a942c4877b03c6 0x7d60fa818109de) (w 0xe2a0cfc98b033d 0xa3c43f423196ba 0xfa444c412f825e 0x9d627786a30c92)) (q (w 0x5417d80ad15d5 0x105c069835706aa 0x235c2a488d1019a 0x1a942c483bf0112) (w 0x1a8c324869b0fd2 0xc1c4db42c389de 0x2db442b81030a8e 0x9a43368b4710aa))) (q (q (w 0x1c12081c705010e 0x40408142218442 0x40e3d7866d03ce 0x1d32164c1e715cd) (w 0x1aa183c7590046 0x24844ff406b83c2 0x11fc2bd41e18dea 0xdc613484f4864b)) (q (w 0x2d2454343938e0a 0xdc43828777118a 0xee419240418082 0xa6c146869b079a) (w 0x10944a284eb109e 0x6341fd86750e7a 0xb0412588c5043a 0x89c39f87771692)))))) (q (q (q (q (q (w 0x784020839303be 0x2ac15487450a7e 0x3dc07c86dd09ca 0x40c37a40418e72) (w 0x1e6c5c486dd02ba 0x1a9434d85890ac2 0x1ce4154874509de 0x14fc02089370e0a)) (q (w 0x1b72020c4e70e82 0x40e13e829d0ce2 0x123413b896b0a35 0xfc408187450a6a) (w 0x40e5a4829d0dba 0x192420983e9048d 0x57639d84ef0d46 0x146c39e846f1535))) (q (q (w 0x1bd431686f5103a 0xb7c249418d8a6a 0xa40c6822703be 0x158406680d3013e) (w 0x14d427786a50b12 0x14d419141038206 0x1c140438102831b 0x1cec0ae83ad031a)) (q (w 0x215c0c181fc8207 0xfa439c415d84ce 0x1a8c32484e71132 0x1cec081874509de) (w 0x15ea081c0410e82 0x1d620c1c28d0526 0x12fc3aa418d8696 0x87605d80ce83c3)))) (q (q (q (w 0x1c0a133c7e10ead 0x9de4f88b850606 0xa362d785df0529 0x9360a5824d14ad) (w 0xa6e0fc807f1589 0xd9216fca250e71 0xe2a191c52f072a 0xa8c28743258c56)) (q (w 0x98613085b88547 0x2de2017c02f0e09 0xc74162429d853a 0x8540a282188697) (w 0xf643398422828b 0xe2e0e0855a86e3 0x23aa1c9c0b70db5 0x2c44c443998ade))) (q (q (w 0xf5627e87448743 0x1f8a1eec0790e6d 0x1e43a2445984c6 0xf563fe83d4891b) (w 0x2802249c9ad1149 0x14921f0c3e10766 0x1ad436185090a3e 0x1efc313851d09f2)) (q (w 0x2343d544978c42 0x28ac38240818102 0x7bc16f408d875a 0x12a607b830a85bf) (w 0x12fe05488ff1479 0x2ca2262c0930e49 0x15fc3c88217032a 0x1403f8795019a))))) (q (q (q (q (w 0x1f0443d400583c6 0x1d5a27acb25032b 0x3227ec6e5080e 0x1464540400d8a5e) (w 0x96c57842898512 0xb8c4474503850a 0x13e41de87928a33 0x8be11787048a3f)) (q (w 0xdd2019c4af0065 0xbd433e43759452 0x14ee26887de8a57 0x156e1f480b10d15) (w 0x19721bdc37b0e09 0x147417e83f9051e 0x13e455187f11406 0x1a643df869b0f36))) (q (q (w 0x284510457789de 0xb1e1f882c68143 0x13ca1ebc3d71659 0x1efc36a42c7858e) (w 0xa1435286990ef6 0x16ae1a687ee8af3 0x173619e84770be9 0x176625185410975)) (q (w 0x9540f2887b0535 0x62a14dc4f911f6 0x4ac3ea418b8a6a 0x96604382588bb7) (w 0x1c12088c1110e09 0x81438242018402 0x80e1018704840b 0x1c12112c2250e09)))) (q (q (q (w 0x9cc382426d84da 0x81e103870484e7 0x1c12104c2090e09 0x7fc3824097812e) (w 0x26604c870483ff 0x1c12116c22d0e09 0x88c3824115822a 0x45e08b87048447)) (q (w 0x1c1211ac1ef0469 0x84382427984f2 0x9c613887048043 0x1c122efc9570e09) (w 0x26d438241898312 0x189e36787048beb 0x1c12315c98f0e09 0x7bc05e462d923a))) (q (q (w 0x18ce5c68704817b 0x1c120c3c1870e09 0x2a1c38242db85b6 0x47608e87048cbb) (w 0x1c120b1c1630e09 0x7bc04d42118422 0x19c641187048137 0x291208dc11b0e09)) (q (w 0x44c38241ef83de 0xdce1b987048227 0x136a0edc1db0e09 0x2322339c2d1108e) (w 0x2d9233ac0150026 0xfdc0c14679815a 0xc84283418387fa 0x19f627c85250efe))))))))) (q (q (q (q (q (q (q (q (w 0x1a2434c87bf0ca9 0x6c0e546558d42 0x141a0e5c3b70096 0x1504591468b940a) (w 0x2b2425c8b1f0476 0x1a2434d879b0a22 0x1efc3f88a030d42 0x13e427682fd0d32)) (q (w 0xfdc1fe86668a23 0x253419482f88ccf 0x1ff436f46938a6e 0xe441ba46b58022) (w 0x946128826086eb 0xa8a130c3c10b99 0x17a42f6878f0b06 0x171c3058a570547))) (q (q (w 0xece1e183b307d2 0x19bc45289c90f61 0x1e5c1408b2d0b66 0x1a3415688a10296) (w 0xece1f483b30f7a 0x26bc21bcaab086d 0x162434687bf0c9a 0x17360a588a10afe)) (q (w 0x143a346c07d0f61 0xa8e34682a30b9a 0x173624d857909d9 0x17c415380a70559) (w 0x5ea053c4ef0d4a 0x4ac1a8417b82fe 0x29e14280a686a3 0x1ecc3638a471531)))) (q (q (q (w 0x1b563fe87448d9f 0x1cec36bc2a90e25 0xa1c14787250e8a 0x1c0e1fe82c48de3) (w 0x2b6a382c0470cfd 0x19ac59c4195832a 0xa14215466b89a6 0x674541470f8256)) (q (w 0x99458547778332 0x7d440b426584a6 0x15840438ac31432 0x7d60f184ef0d4a) (w 0x1c5a108c0f70421 0x176a3c1c8e30742 0x48c2b145db8162 0x4ac2584123819a))) (q (q (w 0x88410f44b18162 0x1f4224411b8236 0x126c3fa44498a1e 0x1e4e3c787bf07d2) (w 0x1efc3c783e90fe9 0x1a6c3cd83d68f2b 0x13bc35285f1055a 0xe1c058829487af)) (q (w 0x219434083590bca 0xd661f183b0852b 0x2aca1d8c5bb05c9 0x61415545bb806a) (w 0x5c20dec1bd0972 0x1a143484171869e 0x133c2ff85448bcb 0x37606e85250b5e))))) (q (q (q (q (w 0xc643f80310f75 0x10f61b682fb0879 0x1c4a04ac0950ce5 0x14522a2c2a900de) (w 0x12460d682990922 0x172a005c00b0185 0x3dc10587830496 0xf6419484050a2e)) (q (w 0x48c0d440c38a6e 0x24fc15a82b912ce 0x3dc0f1820b0f06 0x1b1c04d838e8247) (w 0xcb419583270246 0xf6419480c30836 0xf641bb807b0a6e 0xe4438482a50137))) (q (q (w 0xbdc1ee809b8136 0x1e9457689f28187 0xa433a80a303b2 0x1fa41298a730bc2) (w 0x1a6c0c0877b0ac2 0x13c407487fb0d4a 0x23c061831303c6 0x1d4204dc09b0e6e)) (q (w 0x24c3a140c3919e 0x259a091c4af01d3 0x1b34264846b095a 0x146c1a684230572) (w 0x6a61ed85370916 0xf6c2458a6b0a35 0x13c435285610a6e 0x28f436f42a58246)))) (q (q (q (w 0x1b7206cc2f901b2 0x23e047806f80de 0xf4c17c42b58246 0x107c26189848653) (w 0x101c194818b0a36 0x1e3412582b501ee 0x1a942b0809b0a6e 0x36403c812309e2)) (q (w 0x13c4352877b054a 0xa96091809b0a6e 0xe4430c833305f1 0x69405e42b58a6e) (w 0x265c0bb80510992 0x7bc16e81a90612 0x197c13782b70572 0xad44b2836511b6))) (q (q (w 0x2a6436383910d9e 0xf64008818b0e72 0x14dc09184e9054a 0x28bc28b40bd8136) (w 0x14dc27686a50ac2 0xdc2091c3d903c6 0x62e3a1839711b6 0x62c3ec82b70871)) (q (w 0x14dc153840d016e 0xbd409180bd0136 0x1d0a0c5c739127e 0xe844e641a98246) (w 0x1ec15b83d107be 0x28fc21c8397001a 0xbe428b824b0352 0x26c29b87390316)))))) (q (q (q (q (q (w 0x133413f400d87b2 0x341c8836511b6 0x3604d85370246 0x137c00680c30dd5) (w 0xc8c25482f88187 0x30c3a18537072a 0x1be43d240c38136 0xbe41e985168247)) (q (w 0x1e34125809b0a6e 0x30c27886a50ac2 0x1b9407b841e8317 0x123c1868a3d09fa) (w 0x14dc0c583db0a36 0x1e34125877b06fa 0x30c27886a50ac2 0xf6c323851a8317))) (q (q (w 0xbe41e9852a8353 0x14dc07b84070352 0x92c0c58429011e 0x158405e809b0f1a) (w 0x23e06184f10d4a 0x101c0d4824b146d 0x36451e86df01ee 0x13c4352877b011e)) (q (w 0x3404d85370186 0x1e6006873700f2 0x1e429b84b30e6d 0x1d0c044806e811f) (w 0x23c34980f700df 0xd9426f8079035a 0x1014369409b8a6e 0x251c23540c38136)))) (q (q (q (w 0x145206cc32f0996 0x81c11689470b62 0x6a60d6818b8406 0x251c06c82bd0c55) (w 0x26ec36e40d9835a 0x1d406c865d04fa 0x6b427181a900f6 0xeb4047807909be)) (q (w 0xf6c17c892f068e 0x1d629b83650136 0x6b403a809d0315 0x14dc047836100f2) (w 0x27615e81da80eb 0x454010806d02c5 0x121c235822d0cba 0xba404e84cb0992))) (q (q (w 0x24005838f065e 0xbe41a3892f00ea 0x137c0d6820b0186 0xf6c29b836500f2) (w 0x24bc36940098136 0x26c29b800901ee 0x248438584f08013 0x8627187708017)) (q (w 0x1b440e188cb0256 0x248404f800b0eea 0x61c19386f5071e 0x1e426f80f70bce) (w 0xbe41a48405011e 0x26c1ed83650012 0x23c26f806f0a6e 0x61c20c843e8013))))) (q (q (q (q (w 0x2e00480790a6e 0x27ca036c1ad0a29 0x1cf404489a30cf2 0x1a9434d85890fd2) (w 0xbdc00586f509e2 0x1be18983ad011e 0x3b4248838d0ef9 0x14dc04485450dba)) (q (w 0x24047807900de 0xf4c17c82f70016 0x1ce403c833b07b6 0x272a004c08f0ffa) (w 0x10d4219801508e6 0x1be32d89268017 0x1e443df87e710fd 0x154c1264075851e))) (q (q (w 0xfe418f40799622 0x1efc3c78521094a 0x20fc3df87ea811f 0x18cc37a409b8936) (w 0x28c0568546813b 0x1c5401187168187 0xb3416881d281b3 0xaa438b40ed8956)) (q (w 0x14ec49a41638012 0x62e35c8524830f 0x2ee05d8003009d 0x1e6c35285f10565) (w 0x6a635186490d36 0xf5c12885410cb1 0x23741ac85c705e6 0x1efc35285f109f2)))) (q (q (q (w 0x13bc35186490d32 0x59e0b386f483b7 0x21da08bc1170de9 0xab449985eb09a6) (w 0x1d241f586de83df 0x86e095821a840f 0x158440b424d8dca 0x21b419082c484a3)) (q (w 0x83a137c4d31086 0x4e433f42a58de2 0x9640c886508273 0xa42f88561055a) (w 0x29cc0b5864b0d4a 0x966043825b09de 0xace38b801108a5 0x1b5215ac44905e5))) (q (q (w 0xd3c03542b79222 0xae648986d480d7 0x77215ecb2f0da9 0xa143dc41dd894e) (w 0xa5e27c829685bb 0x392047c2e1011d 0x109401640e582fe 0x5fe23286f4805b)) (q (w 0x1bd20ebc1d70de9 0x73437a41118222 0x77e0ef86f4839b 0x1bd2174c4630de9) (w 0x116c37a42f588c2 0xc3622e86f48613 0x1bd2115c22b0de9 0x89c37a42338466))))))) (q (q (q (q (q (q (w 0x8b611686f4844f 0x1bd20e7c1cf0de9 0x45437a415b82b6 0x88e11186f4822b) (w 0x1bd209dc13b0de9 0x4fc37a413d827a 0x5060a086f4827f 0x1bd2189c8b30de9)) (q (w 0x57c37a416182c2 0x5960b286f482bf 0x11a211cc1490471 0x52411a431f8292) (w 0x8d6044843a8293 0x6da002c0a30009 0x21a4540832382fa 0x110a193c2850152))) (q (q (w 0x89c10f4329822e 0x6ec41c41438286 0x89e0ae828c8377 0x9ba062c5410189) (w 0x85410c81e90332 0x1e6c27d81a8842b 0x192420b83170d36 0xc7414a41a98d46)) (q (w 0x29f453d841100ce 0xfa437d86970de6 0x852137ca9109f2 0x13e4142886d153a) (w 0xa56287860a842b 0x22c067801303f5 0x1a9400980b28117 0x96c277825914e6)))) (q (q (q (w 0xea406a40b3810e 0x96611682c0819f 0xc7624482d70889 0x2c4507844b11cd) (w 0xf34444432b89aa 0x2c9417e8666865b 0x1a6c3cd849b1496 0x13e427686990f7e)) (q (w 0x1fc0f381fa865f 0xb6616c83788667 0xcee1bb88590405 0x1dec3df881b0489) (w 0x13b414886a50d32 0xe3c01e80f0868f 0x20bc45886ae807b 0x1efc10a40f18f7e))) (q (q (w 0x1a6c34c877b0f36 0x45c10242158d4a 0x95612a89f68693 0xd361c4831b070d) (w 0x4060258101075d 0x1efc04d8b150621 0x70459682ab0bd2 0x17ac03c43118936)) (q (w 0x2d842e788310b0e 0x70408085530622 0x5dc088816680f3 0x802080c13d0072) (w 0x1a7a0bbc1ad045a 0x2436b4311880a 0x24154871486b3 0x45c52143718e4e))))) (q (q (q (q (w 0x4f4028437985ea 0x4060808160870f 0xc2c1e8892f05f1 0x512185c39101ee) (w 0x44410040ff81fe 0x2d520a2c22304f2 0xce41f74279873e 0x16240f5816a8713)) (q (w 0x24ea0f5c4ef0d4a 0x11bc220438d84c6 0x1e6c4638154871f 0x1d520aac3bd0fd2) (w 0x4fc0b243958046 0x105209fc30d039e 0x1aec33d833907ce 0xc3c52a41658dfa))) (q (q (w 0x5360a687fa839f 0x1964ed838900c9 0x43a1c4c3c113b1 0x174406180c70b26) (w 0x19242f881648187 0x31e27786a50d46 0x43e0258b571065 0x142206fc30301bd)) (q (w 0x142a0b2c69d030a 0xf140d440e581ca 0x1a8c32482631132 0x6a60ec88e6830b) (w 0x98e14787770a51 0xc0e49289870af5 0x11020cec19d0519 0x1af44ae439f8612)))) (q (q (q (w 0xc4417c43a18cca 0xbe629985ab06ca 0x1920c5c49b0315 0x1b1436185890c92) (w 0x6ce0d984ba80cb 0xc4600482a90e41 0xd96200840506e9 0xa3c0cb8a97033d)) (q (w 0xf641b282f8832f 0x2b4172419f8722 0xce019872485cb 0xd960b087d302cd) (w 0x13e417083f900dd 0x2b443178b2480df 0xa321bac35307f6 0x1efc1fa877f0ece))) (q (q (w 0x28721d4c3f30f1e 0xb2409943af84b6 0xf0602485528267 0xc463bc83110e65) (w 0x1e4a0ebc1d70929 0x21c25f43d18c0a 0xd742bf8a2087a7 0x137439f87410ba6)) (q (w 0x2cfc0098b5287af 0x19040fe87cd01a6 0x18c41ae88310afe 0x27c043825b0742) (w 0x8ac1f483af014a 0x2bc39f874100f2 0x137404383af014a 0x1e6392825b07d2)))))) (q (q (q (q (q (w 0x1ce41f488f90e89 0x15fc52041fd85ee 0xf5a115c3d10e26 0x190444f86c903a2) (w 0xfa4298822906ba 0x137439f87410456 0x1cfc3a0822b00f2 0x1d0c26e82f70e72)) (q (w 0x1e639d81fd0e76 0xdc421c82330e49 0x1e43a288210daa 0x3438941d18e86) (w 0xdc421c81d10292 0x1e43a288210daa 0x2e2c0d5400d8e86 0x1c4a0a4c3fb00f3))) (q (q (w 0x36410800d028e 0x340a3c4e10e85 0x20842818712801b 0x16d2006c147001a) (w 0xfa43c787950192 0x1d0c019800c8193 0x345428a52801b 0x138438988210162)) (q (w 0x10e438a400d8e86 0x51e38c86d50e8a 0x1b543a288970e6d 0x7f614b865283a3) (w 0xfe425282e10abd 0x8ae1b784f68453 0x6a62d98b290351 0x2c641cd84730a0d)))) (q (q (q (w 0xa94131898b074a 0x1a643df82530352 0x1dec51e86a10d12 0x60400684ef0d4a) (w 0x78c3bb81968353 0x1a643df86a50ef6 0x3427786a10d12 0x184454a835e832f)) (q (w 0x8ce0868593084e 0x96e25083ed0a45 0x3214bc8530019 0x2c6c10740b38166) (w 0x6343b942e1835e 0x58e0b18728831b 0x11421afc3710ea5 0x1d7a1b7c44f0b76))) (q (q (w 0x63c452416382c6 0x18d4146418f8b3a 0x3412a8a4b02ba 0xe8617a8a4286e3) (w 0xbe61c883d905f1 0xa4e25382931405 0x1cd2159c2b30e45 0x60412840d781ae)) (q (w 0x3427685910d4a 0x94613c84128303 0x227c0e389bd0979 0x1a8c324847b1002) (w 0x3427986a10d12 0x16bc2df85b90b6e 0x13cc35186490d76 0x20041284279801a))))) (q (q (q (q (w 0x166419e842712f6 0x43411985930b2e 0x7dc0fc801700fe 0x14040f285610f16) (w 0x1a6c352827904a6 0x13cc35186490d32 0x21c0f54017801a 0x1d8a03fc5b3001a)) (q (w 0x1c4c27287730552 0x1fe00b807f021b 0x18441ff83550c0d 0x16842cf860d0c3e) (w 0x2a0c01881370b36 0x147451e8321135a 0x1dec34d80670516 0x13cc34c87bf0d4a))) (q (q (w 0x43428081e5001a 0x242200bc01700fe 0x13fc1f684b9067a 0x1d4131898b032e) (w 0x1a643df86a50ef6 0x3427986a10d12 0x139439f40318946 0xfc44c340678e26)) (q (w 0x5c018806680ff 0x2c6417f85068063 0x262c51e81970972 0x1a643df86a50ef6) (w 0x3427986a10d12 0x14a408681378946 0xc415286f109fe 0x1a643df80170946)))) (q (q (q (w 0x164200bc00d09e6 0x21c2f0809104ca 0x1842018c1e3001a 0x94c0fc410d885a) (w 0x200459f419783ca 0x1aec0cb85b90b6e 0x1a8c32481e5810e 0x3427986a50ac2)) (q (w 0x2b401588e683ef 0x2443fd85910352 0x15842c4877b010e 0x78c00684f30d4a) (w 0x2c1fb821c8057 0x25426b884312fa 0x426d85a30216 0x1a942b085890006))) (q (q (w 0x1efc34d87870fd2 0x600684f30d32 0x178407080731149 0x12f40e388e5008a) (w 0x1624180830505f6 0x1a8434486a50b1e 0x1b8c043800d09e6 0x1e1c2bd897d07fe)) (q (w 0x18fc34c87bf0d36 0x2842d785bf0b72 0x158404381970b66 0x3427986a50b12) (w 0x2e0148a728007 0x256043800d0bc2 0x158434d810d03f5 0x7c421a410b8d4a)))))))) (q (q (q (q (q (q (q (w 0x12f4073810b09ae 0x163c1a181c700aa 0x1a2434d87870d4a 0x42c25e40558d42) (w 0x229402f806103ce 0x154472804501c2 0xe8c1ce83a705a6 0xbbc27f8527140a)) (q (w 0x163c2c480010006 0x1a643df869b0fd2 0x17f42d986a10d12 0x15542b685b90c36) (w 0x65c2d785bf0b6e 0x13cc3528561010e 0x135c26d4001801a 0x414680a10aea))) (q (q (w 0x162404381970b66 0x1a6c3c386a50ac2 0x332000c00d09e6 0x13cc35285890016) (w 0x2e0b187548007 0x5c01584a10001 0x1cc070405583ee 0x17841b588a5079e)) (q (w 0x2394217804500be 0x2440fd81c7096e 0x134c2688b19062e 0x15842c485250a52) (w 0x1a6c3f486a50b1e 0x1a8434486990f7e 0xbc4176800d09e6 0x148c2678574808b)))) (q (q (q (w 0x11414681830142 0x16bc2d986370b7e 0x40cb82ed0b72 0x1e1c35285610b12) (w 0x13cc34c87bf0d36 0xd7c3a44001801a 0x1540438000808b 0x600b81f70056)) (q (w 0x4bc26d84931015 0x1dec0f18263051e 0x1a643df86a50ac2 0x6ca015c00d09e6) (w 0x136c02740558682 0x83c17984d30ad2 0x1efc35285610702 0x15f405d404f8d32))) (q (q (w 0x64425d897b0ad2 0x26bc5398095009e 0x1fc35186490bc2 0xac02a86990f7e) (w 0x1a8434484a3090a 0xae043800d09e6 0x14a409b89d50015 0xac15286f109fe)) (q (w 0x1efc00b80010946 0x600684f30d32 0x162453986f90ac9 0x5e00684f30d4a) (w 0x605980010e49 0x25437c80050f49 0x16243bd8031032e 0x78c27986a50ac2))))) (q (q (q (q (w 0x382002c00d0ff6 0x202c06a83c300a6 0x163c0f580170b16 0x13cc352877b147a) (w 0x4bc27f89ad001a 0x5b403a8263051e 0x1dec34c87bf000a 0x21c00684f30d4a)) (q (w 0x1ca40818716800b 0x4006800513aa 0x1c9405e873a800b 0x1400589d50e8a) (w 0x605980010e82 0xdf4002c2df0319 0x602000c00d0002 0x3ac0a14017810e))) (q (q (w 0x3438987251692 0x1cfc00b81790166 0x7d400640018002 0x2b0c48440178002) (w 0x12ec003833903ce 0x6bc251839b00fe 0x1aec04a89af1622 0x15842c48a2103ca)) (q (w 0x192434c87bf0d4a 0x13bc35086890d46 0x34081837d001a 0x21c38982a90e76) (w 0x1c92015c0170002 0xae015804f8166 0x4e4382804b1609 0x5a400681b902b2)))) (q (q (q (w 0x40c027405381fa 0xccc2d6871300a6 0x3427786a50ac2 0xac00b800101fa) (w 0x53441940018e8a 0x1dec05888e70b12 0x5e00684ef0d4a 0x600080050019)) (q (w 0x20c0c080a30245 0xc45108095032e 0x1a840f181a7010e 0x1a942b085890ef6) (w 0x342778699107e 0x6000873913aa 0x3400086d50481 0x1c9408187128003))) (q (q (w 0xae36a8736800b 0xd6439d40318e72 0x441af404f8e4a 0x2e0f0800b0046) (w 0x129c09386f105d5 0x14a426786be80a7 0x156142886d01ba 0x34c00180a50781)) (q (w 0x43a24003819a 0x89a02fc2970003 0x53c20a406184aa 0x15840ae407387ce) (w 0x1d634d879b0d4a 0x19b40f38013000d 0x29cc01483ab0f5e 0x13bc352856102d6)))))) (q (q (q (q (q (w 0x1ce2003c00d0002 0x21c003401393aa 0x1b7429f830a800f 0x19a014c7250e6e) (w 0x1c4a033c00d13fa 0x19a03fc7250082 0x4ca033c007010e 0x175c2e4828b0116)) (q (w 0x78c56780b10656 0x15842c4877b0d36 0x13bc34c878f0d4a 0x55a041c4f9001a) (w 0x2d041c184d70116 0x165453a85b906e2 0x11c430582f30536 0x23ec28882fd020e))) (q (q (w 0x2b6c4bc849b164a 0x1e6c35285610b12 0x13e43df883f0d36 0x342778699011e) (w 0x11f4503408b8106 0x1fc39d40918f02 0x22c041800d012b 0x17c000800700ce)) (q (w 0x17e0ef8848800f 0x4e00383d30025 0x1c00987010019 0x164438940078166) (w 0x1cfa009c00d09ce 0x9a4009406789c6 0x4e0008739010e 0x7f2041c8530e75)))) (q (q (q (w 0x12c0c7408b84ba 0x2b6c30482c90aa6 0x1842db85b90b66 0x2d1c04582550b5a) (w 0x1a6c3cd88fb0b12 0x158434c87bf09f2 0x3427786a50be2 0x13417e894080c3)) (q (w 0xb8425185d907f2 0x22c1d480610ece 0x16242f88b4704aa 0x1efc35285610b5a) (w 0x23ec35086890d32 0x34277869b0f36 0x1d4045406189f2 0x15842c485f1168e))) (q (q (w 0x13bc34c87bf0d4a 0x19140304075801a 0x27d45ad4061801a 0x1d403f408b87f2) (w 0x4c043800d002e 0x18203ac001000e 0x1d4043840d002e 0x1c0400080070026)) (q (w 0x34041800d0026 0xe0c35740018002 0xed433e40078c86 0xf24345400d878e) (w 0xc8c16e401386d2 0x5e0588571050a 0x26b410c80350dfd 0x2c4142857915ea))))) (q (q (q (q (w 0x7042d6810f0ef6 0x18627986a50b12 0x1a642bc809f01e1 0x1c9203ac49b050a) (w 0x1cec0ea807f82ee 0x43a28117033e 0x21e0ea873a8107 0x138c39f807509e5)) (q (w 0x1d04043809f8722 0x45c3a2808300fe 0x1d1438489d50002 0x1c9429a806c80ff) (w 0x67c243873b03aa 0x74c4af406d8002 0x1aec3cb80670c7a 0x162435186490d32))) (q (q (w 0x1b43a084f30d4a 0x1cec04f804e8107 0x1d1403680830e82 0x1d12036c9d500fe) (w 0x5da036c06d0e12 0x26416c407f8002 0x21e03682f68107 0x8aa036c06d0e85)) (q (w 0x417483130a5a 0x10e40ff8784813f 0x1c92050c001147e 0x1c4c08c855b011a) (w 0x1d0439f873b0936 0x27c270800109ba 0x1b405080870e72 0x47c39d408d8e8a)))) (q (q (q (w 0x8bc392809f8e7e 0x14b422f822b09c2 0x2ce00080a109ba 0x1da05dc4210e81) (w 0x190434687970cde 0x8943a0835d0afe 0x41f480bb0e26 0x28439d84dd0e7e)) (q (w 0x21c39c808d0166 0x802036c74500da 0xe1a03bc001035a 0x5841b2816701f2) (w 0x77c29f8331023a 0x8b408b84e305ea 0x126c38740878002 0x102420181b0811b))) (q (q (w 0x2ce24d85768143 0xc241cf81cf0885 0x408b806d0a0a 0x57c0e685a68177) (w 0x401d803f0402 0x76c5c380c48077 0xfe14288070e62 0x14419b80f30039)) (q (w 0xd940b3813d14fe 0x8b40ef811d02c2 0x45c17a831d00da 0xfc392401d8002) (w 0x1cfc36e8b0f003a 0x1cec27184f90f32 0x1a942f8820b0e72 0x1a643df869b0f36))))))) (q (q (q (q (w 0x1b427786a30c92 0x96c3e8401d8e82 0xa3c27c873b0a22 0x292c24d8b250516) (w 0x19c39c403f80da 0x13bc34c87bf007e 0x25c102401d803a 0x1e6c064826e807f)) (q (w 0x1a643df878f0d36 0x2c427786a30c92 0x2f6036873b012f 0x10c419807b0409) (w 0x45c17a81df02ce 0x7206ac001045a 0x23b42ab40bd817a 0x1e9c04289ff00fa))) (q (q (w 0x1a942c4877b0d76 0x1a8c32486990f1e 0x2f400e80b109de 0x28e4036401d8e76) (w 0x1ce4043872480fb 0x216105874100fa 0x72041c0010105 0x113439f4085810a)) (q (w 0x21b403887b50432 0x1dec05884f9050a 0x13bc34c87bf0d4a 0xbd406a8725010f) (w 0x1b427786a50b12 0x2fa042c0850e82 0x3dc203803d0076 0xcbc52586dd04fa)))) (q (w 0x1c9411684e30e7e 0x1ce41c880831472 0x4206806d022e 0x21c184873e8077) (w 0x1b401d80b10b9a 0x107 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,14943123774126692663313),(2,66527970197558),(3,124826055496239688580579351),(4,139103321989175),(5,9335016339795132284992),(6,945823972488087231386924597278),(8,139102516093015),(9,6896256978444272175834020549214228),(11,544988887064780855),(12,841829453254155232924540739662),(14,8449617709181614612520),(16,136353871233126),(17,8120885333),(18,1044961021859758229),(20,8892344071647299895326),(21,14228095063),(22,1612442605139566599),(23,1026874047126208553),(24,14363033724),(25,16712081472),(27,10134659209),(29,567044547928915461878235717672),(30,569519521424225356599547650198),(31,959367886706729012),(32,1013416031312355440),(34,954831297166606400),(39,16979329088),(41,115465624200456847309004841),(42,7748766866912326890251470009385004),(43,4612194984565821636688),(44,8892371093253319286929),(45,139104865656919),(47,72846562326919316090921000),(48,4464621020428722692137),(50,14130714920551427940383),(51,1761382),(52,4612194981816908365865),(53,8892344059556766269576),(54,15369674876),(55,4612194981816908308559),(56,124830151204858703735431223),(57,108211848903624906580353103),(58,113949228460454691446726711),(59,139101174431908),(60,348481215084853312711237929825930897178654),(62,1031441420776906807),(63,139101174267944),(64,841837009335653207689404784646),(65,567044547928915461876826431528),(66,8449568119007574679592),(69,14094852772113718894671),(70,4501514517372234817577),(71,1860055372493676623),(72,114861087508187283341484109),(73,16711688304),(74,544997134005960758),(75,4612231015561461162039),(76,117107988668468),(77,1860048775423705126),(78,1031427681042202664),(79,1035951071812051009),(80,72846304058991486281883807),(83,7821982503732362354743),(89,4612231016111619629111),(90,1396163717401862163),(91,5838921759),(92,414377898384998420),(93,8855477612802884476968),(97,732890728431811546300861833237),(98,945823066383860684443074494480),(99,4464621025927757307959),(100,15237474528977861664790),(101,66526963490847),(103,10404337488229109555218),(107,7896071222853985009728),(108,963886880704634934),(109,4612194980716456894495),(111,33853944789815585354924076),(114,517249969381962190631913368772113999544369),(116,12952993904),(118,16783471075750416791274200356794851348),(119,5192910944804581875748044407038097),(127,767553352021525025486079705092),(128,574460400068223070638363279400),(129,106115153993840),(130,13134536697925339521029),(132,13134568224772871004165),(136,95118829191208),(137,1031441425005322292),(138,90718635196456),(139,125905154768936),(141,8449478081103512387636),(142,1044961021926613044),(144,224855832305670),(150,292767513970909190),(154,68727597809758),(157,100617059360808),(159,8892371076208741384232),(160,100616522227752),(162,1139511322648936488),(163,75262421492553099585970230),(164,2854758113975118337730461121134025912439463990),(165,175926222905385),(168,107606942186589563183054925),(169,15975128093302922223652),(170,15385147560759206051860),(173,128104984256552),(175,6789194543930004275240),(176,8560118009300832780328),(178,14020088513051010760749),(179,8560118009300698333224),(183,66526292402184),(184,77380144799411771899371665),(185,105015575683230),(186,138551351550127),(189,1603336999258169389),(191,136905372803112),(194,207266331238465),(195,4058720597063177510932),(196,77380587588826831726772276),(197,4501514520123564228670),(198,1035945570361876582),(202,4612194981816908103740),(205,175926222970928),(206,33550052961306060406489118),(208,544997681681326121),(209,633901471333126026384050061423),(213,633883637574033570398586331237),(214,139101174472756),(219,4464404833902042382358),(221,14906410432161915568145),(222,111232981829720293580980269),(229,732945131200575422325730910213),(230,106114751782952),(232,1121497470607294551),(234,66526963572791),(235,76171182140342293417566248),(236,218256749289476),(238,549495786166476847),(239,132504104607784),(246,53332153114644),(247,37782916652445147639242774),(249,175926222888977),(255,103916265185332),(256,103366442385460),(257,103366442254388),(258,101166076821556),(259,8265096195010676318292),(260,846777896022474804),(264,8892344059559383654452),(266,933444572685569779638280314902),(269,37783101291036414134525983),(272,106115288719412),(273,101717106917416),(276,549495785227173967),(278,106115287646248),(279,136902151184436),(280,115465033909145139824680982),(282,12988039205703236984917),(283,36573216069578321876271108),(284,1116998273120780329),(286,1396149423549374486),(287,68727597793372),(289,63145469517485875874379903688447328334),(290,1396149973036711967),(291,1499222),(292,562997787881906196),(294,4624780616468096327870404524171305),(300,77378373754336014173110312),(301,1720442135448920143),(304,563012082338471996),(307,1139536064412590180),(310,106115557187636),(311,63478344985992275992593129074552660023),(312,139100905914420),(313,106115557072948),(314,68727597703255),(315,881511235427155532821632942089),(317,4612194981816908103728),(319,1139534415078555768),(321,1819630178901958711),(324,4612194981814492168223),(329,563016480787390495),(330,84628128178813363584049170),(332,106115691282591),(334,7121271975399778410631),(335,72543444928324136444854289),(336,105015642783903),(337,14647151695372124430377),(343,37783101282017120587538480),(345,963870384137904182),(346,119996218178805023392759849),(347,22817726549),(348,5839167548),(350,1878068120661958733),(353,66526963736631),(354,33854018585804027250196524),(355,66526963572767),(357,4169450606049742061616),(359,12544168821175965876229),(362,3689691126247949647876),(365,8560320691076481712180),(366,3579060199205389131798),(370,12027664488512300179479),(372,136904835899432),(378,132506789388328),(379,1761400),(380,9335137992517187461333),(382,13909408048608216727629),(385,7748135512656108416484088805163039),(387,1035945576267456614),(388,128108608659496),(390,132506789404712),(392,1117016410968490048),(393,136901613223976),(394,1860180166660776015),(399,1080992019110461481),(402,3579091739247999762454),(403,1441218405574565919),(404,1044961020785098792),(406,208915598770253),(410,175930249584699),(413,940899719710289918002723766324),(415,13208364209366274596947),(418,544988887064780841),(419,66527835906079),(420,1031425479670136872),(421,33854018585800178959499308),(422,1540278906820091926),(424,4464575966838652133398),(430,124828380101250448532160599),(433,1720568579890094159),(434,574473698252265859756737200168),(435,10921215642202641129513),(439,7261375016049396473587210377330728),(441,574473397238435683150463270964),(442,4612194981815968768031),(444,1139543212244238376),(445,103366442131508),(447,113948047724718785959805015),(450,194069977014277),(452,1585335795895246925),(453,4612194971918887477289),(454,68727597604929),(455,127558718095469),(457,864777995712725047),(458,1008923972396122197),(460,279808000149081970839977861142),(463,1062976521021718568),(464,1139543212245155880),(472,7748160274177235508669432103231494),(473,3579087232898116845609),(475,1261054627659563013),(477,37782437136186119910039598),(490,5839167553),(496,53332421566486),(498,563017030140936257),(506,188022595969055),(517,51681409089595),(519,14020088513049668231213),(526,13578406981846893895725),(533,4501501006573151379494),(536,4612235513113841639501),(539,7748752007702514528568845636321324),(540,1139547610023633080),(542,102769025258302657597653012),(555,1697918088252940326),(556,563017030878896190),(563,13909308957866978517030),(566,1117010369560707136),(570,14056914436754229215254),(575,1878069770869030957),(576,1585329197751697425),(577,4612194981816908087344),(582,14362312789),(587,844312889893951911843857023031),(590,13208377720165559361615),(591,13208377720165357707305),(600,31133049836269897246736392),(602,1711436585461653596),(610,16711024704),(634,4612194981816908365884),(643,29017724957496355706208286),(648,563016481458995308),(649,1531274456545263635),(652,18777434744074140494134754842509639719),(654,210014103363639),(655,4612194981816639873109),(676,186923486978116),(677,216055242866692),(678,53332622876734),(679,68725181661206),(680,213858904293420),(681,222652312633348),(684,563017030879060050),(686,4612231013362102345748),(689,1265541735216627734),(690,1475820599486753849348),(691,55617339755601603964158039),(693,1860038327513047062),(695,1589822349669490710),(696,436896996973273136),(697,1396149973305188374),(700,1697917537020731414),(701,3320765255823988736044),(704,2039910),(705,3449113),(706,436900846740611092),(707,3514649),(708,3547417),(711,3547421),(723,106115557081140),(724,2892073),(726,3547433),(727,216057927548972),(729,217707194990636),(731,222105241501740),(737,153935319212039),(738,220458121805900),(739,222657145061452),(749,544992185599582249),(750,115154353777909426801123369),(751,1031425479670800436),(753,68725315903543),(754,1441218405574623277),(760,3547457),(761,13909353997715435724841),(762,869298094457782324),(763,4464607518425933602857),(764,188022327394323),(765,3318085),(768,3252551),(769,3318087),(773,217709342736460),(775,9150593932853005426708),(777,1896082519909613618),(779,563003286044246078),(782,1333121018260430853),(785,563003285574426655),(786,3449173),(787,633894216007104696812518670352),(790,9445602261625932595216),(797,170427993702431),(804,3514721),(805,66524816048176),(807,68727597834341),(810,1697925786579361840),(816,4501514517372033490985),(817,4612194981816908087334),(820,13209309965288424874031),(821,4538394494720771809318),(823,153937466695687),(824,959370087072161844),(827,563003285909987388),(828,1261038134985129991),(829,96718234938697844852793399),(835,4612194981816907989030),(836,3481969),(837,6896256978444272175831821391740948),(838,6308945939),(839,4612194980714980499504),(840,66524816064572),(842,1333127614860410897),(851,138552692973661),(852,11474325221644538396692),(854,68725181521975),(857,1607890078721253479),(858,1139497575264215070),(861,193521630584909),(864,13245325257006199382081),(873,139103322218702),(874,8322211925),(884,66521930014727),(887,96716463893620436919959556),(891,7261795915662864183342369423376388),(894,193520556793943),(897,277332120254983152427275223071),(899,14362288213),(902,14363033721),(911,1139547059529613432),(947,210015110283311),(949,3210116313280856645670),(957,3547447),(960,1711436586065436741),(963,3416421),(964,1139536064413335652),(967,3383639),(968,3383607),(969,15237519568273341603862),(971,18790817797),(973,3416445),(974,100615985488004),(975,563017030879158366),(976,4612235513113774637133),(977,11437445230550092947487),(980,11806461204855794360342),(981,6896328780477671077391603794493444),(986,15237402456538739040278),(987,1544786353395785750),(990,176478126530639),(991,3383679),(992,3137917),(993,47834460512287),(994,68725987008577),(995,37783101318059662709833774),(996,563016479713796137),(997,945814603091556729631719915551),(999,1540282755446259743),(1003,1783455692431409196),(1005,2793793),(1006,1026937271394009175),(1007,549499634189058140),(1010,13134644792563942072388),(1012,3416405),(1014,3579091739246523285552),(1016,210015110414430),(1017,63473172402020505893931246749171007532),(1020,3407993),(1023,210015110414398),(1025,563001636306821175),(1028,871606505891877945367455080489),(1030,2398355982998929981462),(1039,2039894),(1047,1720437186975481918),(1053,53332018757654),(1055,3383655),(1056,210013231210558),(1062,170978420703292),(1063,68727597662268),(1069,1396151622304153638),(1071,2039862),(1078,1720442135247331383),(1079,4612235510914550038588),(1080,3449129),(1081,4612235510914415722556),(1085,1711436585461653564),(1092,208915598770268),(1093,1531278304836354068),(1096,3320765255824324354092),(1098,1441214007528054825),(1101,226507784724574),(1102,3121433),(1104,175926222889001),(1106,218254266122244),(1107,33551012250551835888664620),(1109,131956697178221),(1115,68727597441086),(1116,7748358370276404903083675552161841),(1118,1711498158918287452),(1130,170427993604127),(1137,100066162040855),(1144,208915598639163),(1146,68725986828343),(1147,1396198901304148006),(1153,175930249584688),(1154,1720443782971269151),(1165,1585320400853245969),(1167,68725181661244),(1168,9664012297),(1171,1612350795918647366),(1180,66526292484127),(1181,68727597604924),(1182,1153060607929000124),(1186,68727597678654),(1188,1035945576267300947),(1194,1711436586065502273),(1206,66524815949855),(1207,1135007166018068534),(1208,1135033556780195901),(1209,16911966269),(1211,13208377720165559099433),(1212,1720437186975457367),(1214,34156176249234388490338350),(1215,4132476041012858945552),(1221,1720545485649223727),(1224,186925366026322),(1225,1720545488266518559),(1229,13209454080476299665487),(1234,66526963810396),(1235,53332421550142),(1238,170428463505427),(1239,23623114843),(1240,222105711386670),(1241,123709890928846),(1247,153935319130120),(1251,1720435537305067551),(1252,27179261958),(1258,1761334),(1261,1585329197751640141),(1262,210013029621791),(1263,68727597703262),(1264,167681563672652),(1270,37782510954696409709248534),(1271,153937332477957),(1276,8560329648241446993975),(1277,1603340847884836900),(1279,8120352776),(1281,68727597809726),(1293,1396151622304153622),(1304,3579051193655737417783),(1306,76473450434700800018350225),(1308,68727597441079),(1311,1139547610023633044),(1316,563016480183476255),(1317,563016481458937918),(1322,1135039063399170237),(1332,188022595969046),(1337,8120336392),(1343,193522435891280),(1344,175926223011871),(1350,1396163716931960851),(1351,15385147574503101579341),(1358,14020088513049668362285),(1359,7220817623877866079342033702862884),(1362,1720563081526566943),(1363,14093857468346309992470),(1364,3505273228957730586668),(1365,193520556818509),(1366,30829305680793252013326340),(1370,1720435536634175550),(1374,124833028351988749761298454),(1379,13577312605488510918735),(1384,188022327492639),(1389,1720443784716410942),(1399,1396161518579933222),(1401,544987236119535654),(1402,1697904892972613687),(1407,105011750051905),(1409,495449291163705399),(1412,4612194981816908169281),(1418,210014103412795),(1423,1711436585126060123),(1426,1720443784716410974),(1428,30829748429675369062522886),(1430,222105711403052),(1447,66526292205588),(1454,210015110160455),(1455,66526292115475),(1465,98530332310453589293457414),(1480,544997681681326127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xc3c13e81d7057d 0xe7c4fc80bb0652 0x3dc059873f0612 0x141439286dd045a) (w 0x2dc04184af022e 0x214000803b00da 0xfa00ec743003a 0xd345b9403b8002)) (q (w 0x22941ad8a8d0bf2 0x1cfa01fc0b10c02 0xf14121408386a2 0x2354014873b06c6) (w 0xd84214873f0256 0x1e6c352877b09f2 0x192434c87bf0d36 0x1b43a084ef0d46))) (q (q (w 0x1fca042c73909c6 0x22240b288f11122 0xd8c1c483c5135e 0x1efc34d879b0852) (w 0x13c435186490d32 0x21e042806d09f2 0x23da041c0a90105 0x9f4228803d09ae)) (q (w 0x292c24d840701ee 0xe4439f86dd0256 0x1c9404380830e76 0x1a6441f86a50ef6) (w 0xf6036808509e2 0x16bc10b85ff05c9 0x114423c8b5d09ae 0xa2c147851108aa)))) (q (q (q (w 0x1d640958a4b0936 0x1efc41f86a50ef6 0x21401e84f10d32 0x1f439c84e300da) (w 0x1744d9403d803a 0x10c490806b02e2 0x1cec05089ff0a7e 0x1c9439f86dd04de)) (q (w 0x1a6c3cd80b10e82 0x192434c87bf0f1e 0x176c03684ef0d46 0x11dc196405d816e) (w 0x12c01f860b00d7 0x1a943bd816f008e 0x2c4534869b0f36 0x1efc3c7805d0116))) (q (q (w 0x7403684ef0d32 0x1c4c3a1803d00fa 0x87c57f8724803b 0x2d3c36e80c1053a) (w 0x5041a4807b0e72 0xec007806d09ce 0x408b82230226 0x176123801c807b)) (q (w 0x1f601e87c900d9 0x20e25781030e49 0x25e4042c2b50c15 0x1394045806b0e7e) (w 0x1e6c3528589007a 0x1d043df878f0d36 0x13b434c807d0106 0x1d0c00e805d00da))))) (q (q (q (q (w 0xd9201ec4df003b 0xb5c0ba8a550982 0x80427b84430882 0x141408b831305d2) (w 0x400e84dd00da 0xf601e873880bb 0x80415d826d0201 0x1f6000831309ee)) (q (w 0x9b42d381cd0201 0xf426e809e8107 0x74153805d072e 0x25cc4268218810f) (w 0x22e39f80b10256 0x21c26e803d0a0a 0x21e00e828500da 0x1c4a050c7911579))) (q (q (w 0x32444d4087810e 0xcc00e40b387d2 0x2c4059806c8067 0x1f402e40b3807a) (w 0x47408b803b001e 0x400e82e90626 0x1374059873e80bb 0x20c395407d803a)) (q (w 0xdcc08e8397001e 0xc4c174805d0076 0xee000801d022e 0x1340e1807b0961) (w 0x86c23a862d0676 0xe5c29e84f90936 0x1d04392822f0e76 0xcc00e806d0256)))) (q (q (q (w 0x1f401d803d0162 0x137439f8001010e 0x742708713003a 0xce1c78888803b) (w 0x126c046812b0cd5 0xf600e87368077 0x1102026c7130586 0x158a02ec79b117a)) (q (w 0x19ea036c0cd0172 0x544ed85490fb6 0x28c0568565070a 0x561df80cd01a6) (w 0x17bc32689db0cf5 0x5600a85870b12 0x822026c04d0e85 0x1b5440f4025804a))) (q (q (w 0x131203ec04d007a 0x1c4c026807d11ea 0x400e802480fb 0x408b831305d2) (w 0x12042d48694804b 0xc4c17482da8107 0x400e804d022e 0x1342c0807d0076)) (q (w 0xd5c06740878e26 0x171400c80e30b1a 0x163c13088730112 0x143435886250d6e) (w 0x147412d83e309f2 0x1aac3df8b25138e 0x1a9c3a284f90a1a 0x10a424d872500ee)))))) (q (q (q (q (q (w 0x45c012824b007a 0x1cfc0008313003a 0x13403e808709ba 0x9603289c68033) (w 0x142402b889d0879 0xfb41f187c7092e 0x224145828f030e 0xef4095849b0856)) (q (w 0x14c4316405789f2 0x20c000822f0e8a 0x1c9424d8025077e 0xf402b812b007a) (w 0x13400c84dd0e7e 0x66389808700fa 0x812012c0010401 0x4101404d8002))) (q (q (w 0x196000822e80af 0x9ca03bc0010441 0x4104407d8002 0x21e00081fe8107) (w 0x6b2046c0010131 0x42d340998002 0x2ce00082708147 0x62205cc0010bbd)) (q (w 0x42fa40bb8002 0xbe000802e817b 0x18b205fc0010c4d 0x41bd40c18002) (w 0x33600082da8193 0x842067c0010ce1 0x408d40d58002 0x386000831281bb)))) (q (q (q (w 0x8b2071c001022d 0x408a40e78002 0x3c6000822281d7 0x272079c0010221) (w 0x41a4409d8002 0x3f6000825881f3 0xde2080c0010289 0x406141078002)) (q (w 0x30e00c873a8003 0x42e07183a10e89 0x1efc193800d0065 0x1a6c34c85f10f36) (w 0x7405384ef0d4a 0x1d42006c2850032 0x7400680338d5a 0xbd407184df06fa))) (q (q (w 0x4c39b400d8216 0x86442d800109b2 0x1dec2d687e90f46 0x2bcc27986a50d36) (w 0x7421485f7094a 0x4ac142837d0032 0x3403384df0e86 0x4e00e870c801b)) (q (w 0x4a053ca8f0d15 0x74018410b801a 0x1fa415e8080821b 0x86417185d50d52) (w 0x332040c0b10ed6 0x38c00e80cd81c2 0x74019810f85ea 0x446006810b021a))))) (q (q (q (q (w 0xd4c114812b0101 0x7421487370e72 0x137439f84f9050a 0x43400e81110066) (w 0x582006c00d0216 0x77c02f8365034a 0x10c4df403381ce 0x3540b386df00bf)) (q (w 0x7439380e703be 0x1bb2040c2f501c6 0x77c06a816700be 0xbd4071873501ce) (w 0x17627c805c80bf 0x172085c0e701a9 0x1a6c17a80e30796 0x1a942c4805f0102))) (q (q (w 0x30c006810709de 0x14400f80b880bb 0x59c0198039069e 0x39c0ef844702c2) (w 0xbd402e87330042 0x30c26f800d01c6 0xdb40b280de803f 0x8604483cb0aba)) (q (w 0xce39280090e89 0x29a01cc00d0186 0x84c252800109b2 0x16b450189450432) (w 0x235427c869b0fd2 0x13bc352877b0256 0xa2c14780208003 0x64214803d0002)))) (q (q (q (w 0x1a6c3cd87e906fa 0xe427c801f09de 0x626f874300ce 0x4ac04483cb00d9) (w 0x1ca424680b1021e 0x7e00e872708da 0x24c3ae85e30ea1 0x7400487450026)) (q (w 0x30c0068001003e 0x1cbc26e846c803f 0x4c00e801f01d2 0x1c4c3a0800d0002) (w 0x36577836a8003 0x15200fc1a10001 0xa1404d81bd0262 0x1efc41f86a50be2))) (q (q (w 0x13cc35086890d32 0xb3a010c0010936 0x18e431f854b0242 0x113c18d850707fe) (w 0x2b426784d109fe 0x2a9c29289ad105e 0x1a6c3f486a50ef6 0x13cc34c87bf107e)) (q (w 0x1d1201cc49b068e 0x8400c804f809e 0x22e432a405186fa 0x22449d868b0496) (w 0x1c9436e80e701ee 0xd1c34d87e90a22 0x126c27c82fd0fe2 0xf427986990f7e))))))) (q (q (q (q (q (q (w 0x30c00c802100a2 0x1d0c39f800106fa 0x7c010c4e309be 0x401d873e803f) (w 0xce06180330042 0xcc26e801f0e85 0x1a2a00fc019009e 0xce50189450942)) (q (w 0x144c1b681cb05a9 0x4a454787aa80a3 0x26b41fe83b709b2 0x2924054824511aa) (w 0x1563f484f90522 0x64044806b0065 0x1543cd87e906fa 0x1dec2c4801d0e6e))) (q (q (w 0x7c278869b0d4a 0x6600084290042 0xf2c035867900a1 0x10a439b80190112) (w 0x1a942d68589003a 0x13c434d879b0fd2 0x1d0c0008021003e 0x4e009801989be)) (q (w 0x6424685e30eb9 0x33200fc013007a 0x74071801f05d2 0x14f403284f6803f) (w 0xf41c5848c8043 0xce00c8001003e 0x14605085a50d29 0x1f0c095849b0182)))) (q (q (q (w 0x2c429e80650e7e 0x1ce43a1872509ba 0x7c009803d0066 0x600c80c30002) (w 0x1d741a9854f0919 0x600087128027 0x743a783a10ea5 0x139c000401981c6)) (q (w 0x64019c48d003f 0x23c19a80e48033 0x1a6c34c85f10f36 0x192c1e683b90d4a) (w 0x10a427c884f09de 0x139400e874d0e8e 0x13843a840558002 0x92c00e801f00aa))) (q (q (w 0x15600c8001013a 0x1dd202ec019071a 0x183c3ae405f89c2 0x1ec124875c80d7) (w 0x6400080f101f2 0x17602a805d003e 0x17408782490eb5 0x1ec00c8055003e)) (q (w 0x6600080f101f2 0x77c051813b02c1 0x1d3c39382f500ab 0x27407880e3003a) (w 0x15202ec0190002 0xbd4087846d01e2 0x404e80e3003a 0x17a00cc01f0032))))) (q (q (q (q (w 0x7c00c875b0046 0xf200cc00100ba 0x5543fc40338066 0x1ec04e824b072a) (w 0x7c00080f101f2 0x1ec035803d0066 0x7c00080f101f2 0xf7c0774055807a)) (q (w 0x1b2c09a83ad0dc2 0xa7c24d884f0512 0x7401183070a86 0x12bc04e824b09ca) (w 0x7c00082a70032 0x1540198505007a 0x1d741ea803c8033 0x42708019003e))) (q (q (w 0x57c01b80dc8033 0x1c9c05181cd0276 0x3e404e80e3003a 0x6600c800101e2) (w 0xce011851f0ec9 0x92c38382b90eb9 0x6400f8001013a 0x105a00cc00109c2)) (q (w 0x15fc3108641087a 0x1ec1258056806f 0x7e00f873880ab 0xfa418a86fd086d) (w 0x15443740578f7e 0x13e41f481ed077a 0xf5400f40558daa 0xdfc081403d807a)))) (q (q (q (w 0x1c9c103807709e6 0x4272801d0e9a 0x1d9202ec023007a 0x1d44375848d0c46) (w 0x7c1be801d00ba 0xfec1ae804080bb 0x8c27786df0d32 0x403b84e5060e)) (q (w 0x4a02fc01d06fa 0x17c3a886eb0156 0x7c1be805d08da 0x11b2009c03d003a) (w 0x7c1be803d003a 0x17e000810300bb 0x11427c82fd0109 0xd744bc83e907f2))) (q (q (w 0x16243df805f0936 0x1d3427986a50d32 0x17403b803d09ca 0x7c00e80190002) (w 0x1d9201ec01f0046 0x7c00980d500aa 0x1d44000805d00ee 0xd9a02ac01d007a)) (q (w 0xd7405e8aa91172 0x9ac23b85ad0f7e 0x18a4310824b04ae 0x3dc15b891f0ab2) (w 0x13e402a87750066 0x17403b80130032 0x123400084e50ee2 0xf43a8835306fa)))))) (q (q (q (q (q (w 0x4270801f003a 0x72402480d28003 0x2b40ec85bd025a 0x93c0db85b30aa2) (w 0x66c156898b02fa 0x17c43bd85890f7e 0x4e14286a50d32 0x663a181d50e25)) (q (w 0x1c92009c01309dd 0x3a00cc73b0032 0x13200ec0cf0192 0x6200fc08d01d6) (w 0x2cc00e403389ce 0xa8410f813b0282 0x1d7a00ec0f10202 0x1b843ce801d030a))) (q (q (w 0x3c400f82c709de 0xcc3a3875d005e 0x7639d80010032 0x6400e84e70e51) (w 0xb0c11a871a8033 0x1a6c3f486a50b12 0x427786a30c92 0x740098718803b)) (q (w 0x170c377401f8032 0x1a942c485f113de 0x1dec4d6801f09de 0x1a9400e8719050a) (w 0x3200fc01909de 0x93c2a98b2905a2 0xab43b080890506 0x17940568001050a)))) (q (q (q (w 0x1fa43bd8b910f52 0x1a942f882850d36 0x1dec4d6889509de 0x1a942f88719050a) (w 0x1c64142803909de 0x3600c801f003a 0x1054158806301a1 0x15ac2b785e90afe)) (q (w 0xe1448d401d850a 0x93c4d8857b0aa6 0x3b4518401f877e 0x20ea019c2850a9a) (w 0x7c2bd80ad059a 0x8d200fc25f049e 0x1fa42c1803d8c92 0x1262f585ed0bde))) (q (q (w 0x7c2de80150391 0x124158898b0aa2 0x26b4019824f04be 0xfb401b87910f7e) (w 0x269c04483bf0a9a 0x1db43b28285005e 0x400c800d0e42 0x1ccc161872a801b)) (q (w 0x139c00c800d0e22 0x16243f4803c801b 0x13bc352869b0d46 0x343ae87570eaa) (w 0x3f2006c0010032 0x5604c81df0a6a 0x1fc00a80f30531 0x660758082802b))))) (q (q (q (q (w 0x139c38980cb0db9 0x249c4cd83b0803f 0x1d040138067084a 0x62013c0010e7a) (w 0x1aec013800f011a 0x20fc3df86490e82 0x33c27986990d46 0x39c3a28099002a)) (q (w 0x3e39b800d003e 0x129c263830d0e7d 0x15ec0ef85250932 0xcdc17f88ab1122) (w 0x11bc3df864914fe 0x1a64351826b04ae 0x213c11f83e307da 0xf1427c89a509de))) (q (q (w 0x3c27387130002 0x4017873b001a 0x1cec4ea82c30e76 0x10bc0a985b6801b) (w 0x412007c4d90aa6 0x1ce200ac2d11116 0x1ce426f8743001a 0x66000873c801b)) (q (w 0x35a00fc4710f3d 0x5e36a837d002e 0x2aac534831913c1 0x15bc3db84150392) (w 0xb7400e817d0326 0x1ccc2b88b03050a 0x5a00ec0b107d2 0x5e006801d012e)))) (q (q (q (w 0x1bf402b81f312fd 0x1cc3348aab082a 0x17c43c7883f0c92 0x13ac35286990d46) (w 0x4439a876f003b 0x1c9a013c00107d2 0x9c3a28789003a 0x436a83e906fa)) (q (w 0x9e272818c803b 0x1d0c1be82b3003a 0x3200bc00d002e 0x1cca00ec01704ea) (w 0x5c27c801d07ca 0x27a00bc00d07d2 0x3426e872509c2 0x1f140064017802e))) (q (q (w 0xbe5558294803b 0x6d412f83b30fd9 0xa042d9403387d2 0x21040174037850e) (w 0x1ef43df85830c92 0x52c2f485ed0bde 0xfa4346840b0b66 0xa8c01980370066)) (q (w 0xce006802f87d2 0x4639980110e69 0xce00b800d0066 0xcc3a883450e4d) (w 0x5e00680170daa 0xfa400e89df0e65 0x5e00b801d801a 0x217c006820b013d)))))))) (q (q (q (q (q (q (q (w 0x5e392801709ba 0x1d12019c2b30e41 0x229a01bc00d00b6 0x1f7c192823b04d6) (w 0xf844f687a10c2e 0xf627c83e9078a 0x12605880970eda 0x1360008037001a)) (q (w 0x1560068275006d 0x2ac11d826b0339 0xf433b87df0c2e 0x13402a876d078a) (w 0xa9c1f4803709f2 0xf6000800d002e 0xf4026c02b0019 0x126000804880ab))) (q (q (w 0x15e1be810301b1 0x15c3a880890b09 0xfa401e80550092 0x5c0498017001a) (w 0x15c41cc8b02802f 0x5c00683e90162 0x34008803d850a 0x1c9c06387508093)) (q (w 0x3436a80170092 0x1db4133876e8093 0x159c01340558002 0x3c41be8779004f) (w 0xcc00b83e900b6 0xbc006837d0092 0x9a008c00d0022 0xc54404837d01e2)))) (q (q (q (w 0x1a6435185f10c92 0x1c9c3a884f30d4a 0x1b5402480330022 0x5c00683e906fa) (w 0x1f743b64011803a 0xf4392401d8002 0x2ea008c01110be 0x1943a280990a62)) (q (w 0x4400b84af006e 0x9d43b640278002 0x341f4801f0002 0xbe01384f9002e) (w 0xfa43b487931135 0xfa400f800109ba 0x226a019c0b109f2 0xfa438d876906ba))) (q (q (w 0x194019801f0002 0x9c27c802f09ba 0x4400b800d07d2 0x72013c04d0023) (w 0x9c27c83e9003e 0x7600680170022 0x43a5851f0ed1 0x13e400e84dd003e)) (q (w 0xfa400b8011004e 0xb9a006c73b001a 0x2941ad85f9069a 0x5fc27b40118cde) (w 0x1b4c51a401781c2 0x15ea00ec0f500b2 0x5cc07e401f8122 0x8f4381402780fa))))) (q (q (q (q (w 0x2a044c9814b036a 0x17c4054896d068e 0x1a643df86a50ef6 0x1dec14287a309da) (w 0x1b72017c4ed0d4a 0x343a282f9080e 0x119c0ec87d68067 0x14c082885b0432)) (q (w 0x3420684250256 0x1e1c352877b050a 0x1a643df883f0d36 0x6fc0cd403789da) (w 0x1b24203801c807b 0x1cfc01e87450dba 0xbc0198737006e 0x4c27686a50be2))) (q (q (w 0x275451c8019001a 0xdb40b2800e8027 0x19e400a855d0a26 0x2241e5899111e2) (w 0x56206804e801f 0xb1200ec013001a 0x135c0f4847f003e 0x18ec1fe83f70332)) (q (w 0x1dec1a38a4911aa 0x1a6c3cd87870d4a 0x7e27c801909da 0x74009800d0052) (w 0x1c9408586dc8053 0xa4007801f001a 0x1e1c3cd801d09f2 0x1a9434d85890fd2)))) (q (q (q (w 0x3e009801909da 0x1ce400780130009 0x1639c82f70e82 0xdf436c89050565) (w 0x8542268af4801f 0x3c2bc828508ae 0x6427786990f7e 0x1c42007c00511c6)) (q (w 0x1ad437640138726 0x140098939001e 0x6341868070801f 0x2a9c10c8af5089a) (w 0xdf415980b1050a 0x1a643df86a50ef6 0x272405786e88027 0xa0459680c50006))) (q (q (w 0x16242f888b71206 0x2a7434c87bf0d4a 0x13bc34d879b09f2 0x4c00ec019000a) (w 0x1c94078800509de 0x3ec13b401f81ce 0x4b401285fb14e6 0x722014c24b1362)) (q (w 0x16dc2df89c90006 0x192c140817b0b5e 0x1e1c35285890d22 0x6400284ef0d36) (w 0x1a6c3c380230052 0x19a42c4802d084a 0x1a6441f86a50be2 0x63400c800509de)))))) (q (q (q (q (q (w 0x13bc1be801309ca 0x1d12001c01d000a 0xdf4206800b8016 0x15ec44885728027) (w 0x1f2a00ec01903ba 0x7436c83fb0526 0x1094048808f08fe 0x1e6c3c386a50ef6)) (q (w 0x29a427c87bf0d36 0x6427786990f1e 0x28c160401d800a 0x27e4021827d027e) (w 0x2dc373816f061a 0x8e0ef800d0a7e 0x1c74552830d0345 0x1e3c00e80230db2))) (q (q (w 0x141427786990f7e 0x14fc013800511c6 0x400781df001a 0xfd44ee8302801f) (w 0x10436d401d87f6 0x1efc3c7800d003a 0x11fc00284ef0d32 0x1e1c2128091011e)) (q (w 0x1a6427c869b0f36 0x76002801909de 0x1f3c4ee87670695 0x8e00283fb154a) (w 0x11fa013c4e50dcd 0x9c568802309aa 0x1efc3c7869b003a 0x6400284ef0d32)))) (q (q (q (w 0x1c92007c003001e 0xc006800f01aa 0x3400f80030026 0x1ffa001c743000a) (w 0x1efc3da8219089a 0x6ec0e4400f8f22 0xeec2e382ab0b82 0x188432b8a9d02a2)) (q (w 0x77400785e90d56 0xa140588019084a 0xfcc1fc835309f2 0x1bda007c0051006) (w 0x1e5c127812d16be 0x17c434885e50562 0x16243378699107e 0x2d7a00ec4ed0d4a))) (q (q (w 0x1e5c59685531392 0x1624337801d1142 0x13b435285f10296 0x154a00ec0050032) (w 0x8dc4d886030022 0x1a643c7801d0f2e 0x17c40a585890cde 0xc00284ed0d4a)) (q (w 0x14009800c8023 0x11f4196401d8022 0x182c1fc8230803f 0x7c023804b007e) (w 0x1dec0588a6902de 0x1e3c34d879b0d4a 0x6427686990f7e 0x342068095000a))))) (q (q (q (q (w 0x1d0c0018011003a 0x38420681d08007 0x1c4c007873e8023 0x5c1cb873709ba) (w 0xc008853909c2 0xc262800d000a 0x24f40438376801f 0xe5c29c843907b2)) (q (w 0x5e26e808a8023 0x1c4c142800d0022 0x460078003000a 0x141400780170005) (w 0x440188285000a 0x16389800506fa 0x1600284c50005 0x1d0400284e10005))) (q (q (w 0x16043893c8007 0xaba007c03b0005 0xc0e0800f12e2 0x2b6c3e08954801f) (w 0x1c6c3b4874b050a 0x4600084f90006 0x341c880750e7d 0xe439f40178006)) (q (w 0x3420680170e6e 0x13b42718003050a 0xdba00bc7430e26 0x1094334841d162a) (w 0x20fc34d87870936 0x1a8434486990f7e 0x5a00ec00309da 0x5439c84df09ce)))) (q (q (q (w 0x193c0014015801a 0xbdc00a80178032 0xf345638890802b 0x20fc25a840f0d06) (w 0x25dc2ee8687163e 0x126c330812b00d2 0x7e001847109f2 0x1a6200ac0150e71)) (q (w 0x13b42bc8285000e 0x2c001849b002a 0x541be800d081a 0x2c544be85f2800f) (w 0x19a400e849d12f2 0x1a642f8883f0f7e 0x13a402a84ed0d4a 0xdf400380030936))) (q (q (w 0x540068013002a 0xc2508ab4800f 0x25f40844013802a 0x135c0f48b29155a) (w 0x286c10c80350946 0x2c457a8a690af2 0x1e3c34d8787000e 0x4c352877b016a)) (q (w 0xc27686990f7e 0x13a400a837d00aa 0xc00a8061050a 0x34206837d0016) (w 0x1394159400b802a 0xdf4003818d0016 0xa003c017002a 0x1d0a005c01501b6))))))) (q (q (q (q (q (w 0x3413f800701c2 0x6c2a54017800e 0x2d43f284330c2a 0x10c43bd87870686) (w 0x62c36286bd038a 0x1034142886d04f6 0x1bc23884f9001a 0x2c2417184250936)) (q (w 0x116200dc0150006 0x11c427c8721050a 0xc00380170e8a 0x25c40f7401d8032) (w 0x5414280b10036 0x6e001874508e2 0x120c58485190329 0x6c4b7871d0cc6))) (q (q (w 0x5c3a2801d09ba 0x5e00c80150006 0x8e451f852f0009 0x3fc54f4005801a) (w 0xfcc30e84d703d2 0x1e1c4388a1b0026 0x4943c887bf0ad6 0x20342f485eb0bda)) (q (w 0x1c8414280b10336 0x1c00a80050872 0x70400c800d054e 0x1d12009c003002e) (w 0xeea007c4dd001e 0x120c2ee849f0f02 0x109436082cb00d2 0x1374007871d0936)))) (q (q (q (w 0x1d1400c847109f2 0x5400181c10026 0x1a3c390400f802e 0x7040098745001e) (w 0x1c0018019002e 0x1d443568744801f 0x541be871f0e42 0x52009c00f000e)) (q (w 0xf5438a40178056 0x5c28280110036 0x3c00a801309ba 0x1140708438801f) (w 0x103436a87450622 0x460038015001a 0x83441f833f0c25 0x13d433186ab0d62))) (q (q (w 0x1d0a009c87b032a 0xd4c2ac4017800e 0x13e400980148037 0x4e21280030936) (w 0xb0200ec00f0e49 0x3ec0ad89fb0d66 0x11c4009824b004a 0x7429e80210032)) (q (w 0xe5c07080110006 0x1cfc0078017001a 0x4e389801709ba 0x1cb439384710035) (w 0x400184f9002a 0x3dc00586dc803b 0xc00680190356 0x3400e853d0e7e))))) (q (q (q (q (w 0x6607084dd0022 0x1c7429e837500f1 0x6438887150e36 0x5c26e80e10026) (w 0xc006840d0022 0x46000800f002a 0x11400480050871 0x103436a87450622)) (q (w 0x3c0038015001a 0x7c39740058022 0x14008800f0e5a 0x26000801709ba) (w 0x54001824d0ed1 0xc7c01040138002 0x4400184af072e 0x3400b800909ba))) (q (q (w 0x14405f40198002 0x1da4009849b0256 0x400a80b10006 0x2c00d86de8027) (w 0x11c400c84f9002a 0x194006853d0026 0x4400b84dd0012 0x1562005c0050006)) (q (w 0x3dc0d5874d1292 0xdf400984710016 0x1427c8011002a 0x14f403284dd0006) (w 0x6400680170012 0x51c0a48068800b 0x1374032853d0e3a 0x1439087110e36)))) (q (w 0x34206800f0022 0x400380150006 0x427080168003 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h28 h36 h44 h52 h58 h59 h63 h64 h100 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2695589 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1336 u89 89) u122 122),Z2409,Z3645⟩,⟨(R u12 Z463 12),(R u63 Z1557 63),(R Z2776 u53 53),Z3825⟩,⟨Z897,(R u37 Z1910 37),(R u63 (R u57 Z3118 57) 63),Z4034⟩,⟨(R u21 Z1081 21),Z2185,Z3433,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1421,Z2486,Z3707⟩,⟨(R u12 Z513 12),Z1591,(R u63 Z2814 63),Z3862⟩,⟨(R Z934 u81 81),(R u37 Z1972 37),(R u63 Z3231 63),Z4062⟩,⟨(R u85 Z1156 85),(R u37 Z2284 37),Z3505,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1458 21),(R (R Z2589 u113 113) u122 122),Z3758⟩,⟨Z555,Z1654,Z2900,Z3884⟩,⟨Z970,Z2031,(R Z3311 u127 127),(R (R Z4110 u36 36) u100 100)⟩,⟨Z1200,Z2343,Z3550,Z1200⟩⟩,⟨⟨Z366,Z1515,Z2686,Z3783⟩,⟨(R (R u14 Z693 14) u16 16),Z1782,(R u123 (R u121 Z3029 121) 123),Z3971⟩,⟨Z1037,Z2117,Z3339,Z4133⟩,⟨Z1228,Z2383,Z3610,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1340 u122 122),Z2417,Z3663⟩,⟨(R u14 (R u12 Z472 12) 14),(R u63 Z1563 63),Z2791,Z3829⟩,⟨Z902,(R u101 Z1932 101),(R (R Z3179 u58 58) u64 64),Z4042⟩,⟨(R u85 Z1109 85),(R (R Z2194 u44 44) u59 59),Z3439,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1427,Z2541,Z3715⟩,⟨(R u12 Z518 12),Z1608,(R Z2829 u53 53),Z3868⟩,⟨Z944,(R u101 Z1986 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4069⟩,⟨Z1180,(R u37 Z2294 37),Z3510,Z1180⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1496 u89 89) u125 125),Z2606,Z3762⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1658,Z2909,(R (R Z3906 u36 36) u100 100)⟩,⟨Z989,Z2046,Z3318,Z4115⟩,⟨Z1205,(R u14 Z2347 14),Z3563,Z1205⟩⟩,⟨⟨Z403,(R u14 Z1519 14),(R Z2696 u100 100),Z3789⟩,⟨(R Z747 u16 16),Z1808,Z3052,Z3977⟩,⟨(R u21 Z1044 21),(R (R Z2140 u44 44) u58 58),Z3359,Z4141⟩,⟨(R u57 Z1248 57),(R u63 Z2388 63),Z3614,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1358,(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨(R u14 Z476 14),(R u63 Z1572 63),Z2797,Z3835⟩,⟨Z920,(R u101 Z1939 101),Z3199,Z4050⟩,⟨(R u21 Z1131 21),Z2250,Z3467,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1435,(R (R Z2562 u52 52) u58 58),Z3721⟩,⟨(R u12 Z522 12),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2863,Z3876⟩,⟨Z954,(R u101 Z1997 101),Z3303,Z4075⟩,⟨Z1191,Z2332,Z3519,Z1191⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1504,(R (R Z2616 u52 52) u59 59),Z3767⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1732,(R u57 Z2924 57),Z3915⟩,⟨Z1001,(R Z2060 u100 100),Z3323,Z4121⟩,⟨Z1216,Z2356,Z3570,Z1216⟩⟩,⟨⟨(R u1 Z415 1),Z1533,Z2764,Z3813⟩,⟨Z775,(R u37 Z1879 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4018⟩,⟨(R u85 Z1060 85),Z2156,Z3384,Z4151⟩,⟨Z1293,(R u63 Z2392 63),Z3619,Z1293⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1366 u28 28) u59 59),Z2474,Z3694⟩,⟨Z505,Z1582,Z2806,Z3858⟩,⟨Z925,(R u37 Z1961 37),(R (R Z3209 u122 122) u125 125),Z4056⟩,⟨(R u21 Z1142 21),(R (R Z2271 u76 76) u100 100),Z3496,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1445 u76 76),Z2579,Z3752⟩,⟨Z532,Z1646,(R (R Z2881 u52 52) u64 64),Z3880⟩,⟨(R Z962 u17 17),Z2019,Z3307,(R (R Z4104 u36 36) u100 100)⟩,⟨Z1195,(R u14 Z2339 14),Z3525,Z1195⟩⟩,⟨⟨(R Z326 u5 5),Z1511,Z2674,Z3776⟩,⟨(R (R Z665 u69 69) u78 78),Z1758,(R u57 Z2928 57),Z3965⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2076 57),Z3328,Z4126⟩,⟨Z1222,Z2367,Z3577,Z1222⟩⟩,⟨⟨(R u65 Z443 65),Z1544,Z2768,Z3820⟩,⟨Z823,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u63 (R u57 Z3106 57) 63),Z4026⟩,⟨Z1076,(R (R Z2167 u105 105) u122 122),Z3427,Z4165⟩,⟨(R (R Z1311 u28 28) u58 58),(R u63 Z2399 63),Z3635,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1337 u89 89) u122 122),Z2412,Z3649⟩,⟨(R u14 Z465 14),Z1558,(R Z2777 u53 53),Z3826⟩,⟨Z898,(R u37 Z1911 37),(R u57 Z3124 57),Z4035⟩,⟨(R u21 Z1083 21),Z2188,Z3434,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1422,Z2487,Z3708⟩,⟨(R u12 Z515 12),Z1596,(R u63 Z2815 63),Z3863⟩,⟨Z936,(R u37 Z1974 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4063⟩,⟨(R u85 Z1166 85),(R u37 Z2287 37),Z3506,(R u85 Z1166 85)⟩⟩,⟨⟨Z141,(R u21 Z1461 21),(R (R Z2591 u113 113) u122 122),Z3759⟩,⟨(R Z559 u76 76),Z1655,Z2901,Z3885⟩,⟨Z971,(R Z2033 u36 36),(R Z3312 u127 127),(R (R Z4111 u36 36) u100 100)⟩,⟨Z1201,(R u14 Z2344 14),Z3551,Z1201⟩⟩,⟨⟨Z372,(R u14 Z1516 14),Z2688,Z3784⟩,⟨(R (R u14 Z694 14) u16 16),Z1785,(R u123 (R u121 Z3039 121) 123),Z3972⟩,⟨Z1039,Z2124,Z3341,Z4134⟩,⟨(R u57 Z1239 57),(R u63 Z2385 63),Z3611,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1341,Z2426,Z3665⟩,⟨(R u12 Z473 12),(R u63 Z1566 63),Z2793,Z3830⟩,⟨Z903,(R u101 Z1933 101),(R (R Z3180 u58 58) u64 64),Z4043⟩,⟨(R u85 Z1111 85),(R (R Z2195 u44 44) u59 59),Z3445,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1429,Z2547,Z3716⟩,⟨(R u12 Z519 12),(R (R Z1628 u28 28) u64 64),Z2838,Z3873⟩,⟨Z945,(R u101 Z1987 101),(R u63 (R Z3237 u59 59) 63),Z4070⟩,⟨Z1182,(R (R Z2325 u105 105) u125 125),Z3512,Z1182⟩⟩,⟨⟨(R u12 Z155 12),Z1500,Z2610,Z3763⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z1712,Z2910,Z3908⟩,⟨Z990,Z2047,Z3319,Z4116⟩,⟨Z1206,(R u14 Z2348 14),Z3564,Z1206⟩⟩,⟨⟨Z404,(R u14 Z1520 14),(R Z2697 u100 100),Z3792⟩,⟨Z751,(R (R Z1814 u97 97) u100 100),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3978⟩,⟨(R u21 Z1046 21),(R (R Z2141 u44 44) u58 58),Z3373,Z4144⟩,⟨(R u57 Z1251 57),Z2389,Z3615,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1363 u28 28) u59 59),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3680⟩,⟨(R u14 Z478 14),(R u63 Z1573 63),(R Z2802 u117 117),Z3837⟩,⟨Z922,Z1958,(R (R Z3205 u122 122) u125 125),(R (R Z4053 u36 36) u100 100)⟩,⟨(R u21 Z1133 21),Z2252,Z3488,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1438,(R (R Z2563 u52 52) u58 58),Z3722⟩,⟨Z525,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2869,Z3877⟩,⟨Z956,(R u101 Z1998 101),Z3304,Z4076⟩,⟨Z1192,(R u14 Z2333 14),Z3521,Z1192⟩⟩,⟨⟨(R u14 Z262 14),(R u14 Z1506 14),(R (R Z2618 u52 52) u59 59),Z3773⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z1734 u33 33) u36 36),(R u57 Z2925 57),Z3916⟩,⟨(R (R Z1011 u28 28) u52 52),(R u57 Z2067 57),Z3325,Z4122⟩,⟨Z1217,Z2358,Z3572,Z1217⟩⟩,⟨⟨(R u1 Z417 1),Z1537,Z2765,Z3816⟩,⟨Z811,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4019⟩,⟨(R u85 Z1062 85),Z2158,Z3399,Z4152⟩,⟨Z1296,(R u63 Z2394 63),Z3620,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1367 u59 59),Z2482,Z3696⟩,⟨(R (R Z506 u76 76) u78 78),Z1584,(R u63 Z2811 63),Z3859⟩,⟨Z927,(R u37 Z1969 37),(R Z3210 u122 122),Z4057⟩,⟨(R u21 Z1143 21),(R (R Z2273 u76 76) u100 100),Z3500,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),Z2580,Z3755⟩,⟨Z538,Z1647,(R (R Z2884 u52 52) u64 64),Z3881⟩,⟨Z967,Z2020,Z3308,(R (R Z4105 u36 36) u100 100)⟩,⟨Z1196,Z2340,Z3540,Z1196⟩⟩,⟨⟨Z334,(R u14 Z1512 14),Z2677,Z3778⟩,⟨(R u14 Z681 14),(R (R Z1760 u97 97) u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3966⟩,⟨Z1028,(R u57 Z2080 57),Z3331,Z4129⟩,⟨Z1223,Z2369,Z3578,Z1223⟩⟩,⟨⟨Z459,(R Z1550 u78 78),Z2769,Z3821⟩,⟨Z883,(R u37 Z1906 37),(R u57 Z3111 57),Z4027⟩,⟨(R u21 Z1077 21),(R (R Z2168 u105 105) u122 122),Z3428,(R u21 Z1077 21)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u63 Z2401 63),Z3639,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1338 u89 89) u122 122),Z2413,Z3651⟩,⟨(R u14 (R u12 Z470 12) 14),(R u63 Z1560 63),(R Z2778 u53 53),Z3827⟩,⟨Z899,(R u37 Z1912 37),Z3158,(R (R Z4038 u36 36) u100 100)⟩,⟨(R u21 Z1085 21),(R (R Z2191 u44 44) u59 59),Z3436,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1424,(R u57 Z2490 57),Z3710⟩,⟨(R u12 Z516 12),(R Z1605 u127 127),(R u63 Z2823 63),Z3864⟩,⟨Z941,Z1983,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R (R Z4067 u36 36) u100 100)⟩,⟨(R u85 Z1168 85),(R u37 Z2290 37),Z3508,(R u85 Z1168 85)⟩⟩,⟨⟨(R u12 Z146 12),(R u21 Z1462 21),(R Z2593 u122 122),Z3760⟩,⟨(R Z560 u76 76),Z1656,Z2907,Z3886⟩,⟨Z972,(R Z2034 u36 36),(R Z3315 u127 127),(R (R Z4112 u36 36) u100 100)⟩,⟨Z1202,(R u14 Z2345 14),Z3557,Z1202⟩⟩,⟨⟨(R Z374 u16 16),(R u14 Z1517 14),Z2691,Z3786⟩,⟨(R (R u14 Z695 14) u16 16),(R (R Z1787 u33 33) u36 36),(R u123 (R u121 Z3040 121) 123),Z3973⟩,⟨Z1040,Z2135,Z3351,Z4138⟩,⟨(R u57 Z1242 57),Z2386,Z3612,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1352,Z2435,Z3666⟩,⟨(R u12 Z474 12),(R u63 Z1569 63),Z2794,Z3832⟩,⟨(R Z906 u17 17),(R u101 Z1934 101),(R (R Z3181 u58 58) u64 64),Z4046⟩,⟨Z1129,(R u123 Z2206 123),Z3446,Z1129⟩⟩,⟨⟨(R u1 Z92 1),Z1431,Z2548,Z3718⟩,⟨(R u12 Z520 12),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2839,Z3874⟩,⟨Z946,(R u101 Z1988 101),Z3301,Z4071⟩,⟨Z1187,Z2329,Z3515,Z1187⟩⟩,⟨⟨(R u12 Z158 12),Z1501,Z2613,Z3764⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1729,Z2911,Z3909⟩,⟨Z992,Z2051,Z3321,Z4117⟩,⟨Z1213,(R u14 Z2349 14),Z3566,Z1213⟩⟩,⟨⟨Z406,Z1527,(R Z2699 u100 100),Z3810⟩,⟨Z752,(R u37 Z1873 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3979⟩,⟨(R u21 Z1050 21),(R (R Z2143 u44 44) u58 58),Z3378,Z4145⟩,⟨(R Z1256 u17 17),(R u63 Z2390 63),Z3616,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1364 u28 28) u59 59),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3690⟩,⟨Z479,Z1574,(R Z2803 u117 117),Z3841⟩,⟨Z923,(R u37 Z1959 37),(R (R Z3206 u122 122) u125 125),Z4054⟩,⟨(R u21 Z1140 21),Z2255,Z3491,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1441 u76 76),(R (R Z2565 u52 52) u58 58),Z3724⟩,⟨Z528,Z1635,Z2875,Z3878⟩,⟨(R Z957 u17 17),Z2009,Z3305,Z4077⟩,⟨Z1193,Z2335,Z3522,Z1193⟩⟩,⟨⟨(R Z270 u5 5),Z1507,(R (R Z2619 u52 52) u59 59),Z3774⟩,⟨(R Z644 u5 5),(R (R Z1735 u33 33) u36 36),(R u57 Z2926 57),Z3963⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 Z2070 57),Z3326,Z4124⟩,⟨Z1218,Z2361,Z3574,Z1218⟩⟩,⟨⟨(R u65 Z434 65),Z1539,Z2766,Z3817⟩,⟨Z812,(R u101 Z1891 101),(R u123 Z3088 123),(R (R Z4022 u36 36) u100 100)⟩,⟨(R u85 Z1066 85),(R (R Z2164 u105 105) u122 122),Z3422,Z4162⟩,⟨Z1305,Z2395,Z3632,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u123 Z1387 123),Z2484,Z3697⟩,⟨(R (R Z507 u76 76) u78 78),Z1585,Z2812,Z3860⟩,⟨Z929,(R u37 Z1970 37),(R u63 Z3226 63),Z4058⟩,⟨(R u21 Z1144 21),(R u37 Z2278 37),Z3501,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1452 21),Z2586,Z3756⟩,⟨Z550,Z1649,(R (R Z2885 u52 52) u64 64),Z3882⟩,⟨Z968,Z2025,Z3309,(R (R Z4106 u36 36) u100 100)⟩,⟨Z1197,Z2341,Z3545,Z1197⟩⟩,⟨⟨Z335,Z1513,Z2680,Z3780⟩,⟨(R u14 Z688 14),(R (R Z1761 u97 97) u100 100),(R u123 (R u121 Z3027 121) 123),(R (R Z3969 u36 36) u100 100)⟩,⟨Z1030,(R u57 Z2083 57),Z3333,Z4130⟩,⟨Z1225,Z2372,Z3579,Z1225⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z1553,Z2770,Z3823⟩,⟨Z894,(R u37 Z1907 37),(R u57 Z3112 57),Z4030⟩,⟨(R u21 Z1078 21),Z2170,Z3430,(R u21 Z1078 21)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u63 Z2402 63),Z3641,(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1339 u89 89) u122 122),Z2415,Z3661⟩,⟨(R u14 (R u12 Z471 12) 14),(R u63 Z1562 63),Z2790,Z3828⟩,⟨Z901,(R u37 Z1913 37),Z3166,Z4041⟩,⟨(R u85 Z1106 85),(R (R Z2193 u44 44) u59 59),Z3437,(R u85 Z1106 85)⟩⟩,⟨⟨Z88,Z1425,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3713⟩,⟨(R u12 Z517 12),Z1606,(R u63 Z2824 63),Z3866⟩,⟨Z943,(R u101 Z1985 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4068⟩,⟨(R u85 Z1170 85),(R u37 Z2291 37),Z3509,(R u85 Z1170 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1481 85),Z2594,Z3761⟩,⟨(R u12 Z567 12),Z1657,Z2908,Z3902⟩,⟨(R Z988 u81 81),Z2045,Z3317,Z4114⟩,⟨Z1203,Z2346,Z3560,Z1203⟩⟩,⟨⟨(R Z375 u16 16),Z1518,(R Z2694 u100 100),Z3787⟩,⟨(R u14 Z696 14),(R (R Z1788 u33 33) u36 36),(R u123 (R u121 Z3041 121) 123),Z3974⟩,⟨Z1041,(R (R Z2138 u44 44) u58 58),Z3352,Z4139⟩,⟨(R u57 Z1245 57),Z2387,Z3613,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1353,Z2437,Z3668⟩,⟨(R u12 Z475 12),(R u63 Z1571 63),Z2796,Z3833⟩,⟨(R Z908 u17 17),(R u101 Z1937 101),(R (R Z3184 u58 58) u64 64),Z4048⟩,⟨(R u21 Z1130 21),(R Z2218 u105 105),Z3458,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z99 1),Z1433,Z2560,Z3719⟩,⟨(R u12 Z521 12),(R (R Z1630 u16 16) u64 64),Z2859,Z3875⟩,⟨Z953,(R u101 Z1996 101),Z3302,Z4072⟩,⟨Z1189,Z2330,Z3517,Z1189⟩⟩,⟨⟨(R Z164 u36 36),(R u14 Z1503 14),(R (R Z2615 u52 52) u59 59),Z3765⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1730,(R u57 Z2923 57),Z3910⟩,⟨Z995,Z2057,Z3322,Z4120⟩,⟨Z1215,Z2350,Z3569,Z1215⟩⟩,⟨⟨(R u1 Z408 1),Z1530,Z2753,Z3811⟩,⟨Z753,(R u37 Z1875 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4017⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2154,Z3380,Z4146⟩,⟨Z1288,Z2391,Z3618,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1365 u28 28) u59 59),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3691⟩,⟨Z495,Z1580,(R Z2804 u117 117),Z3854⟩,⟨Z924,(R u37 Z1960 37),(R (R Z3207 u122 122) u125 125),Z4055⟩,⟨(R u21 Z1141 21),Z2261,Z3495,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1444 u76 76),(R (R Z2567 u52 52) u58 58),Z3749⟩,⟨Z531,Z1644,(R (R Z2880 u52 52) u64 64),Z3879⟩,⟨(R Z959 u17 17),Z2011,Z3306,(R (R Z4103 u36 36) u100 100)⟩,⟨Z1194,(R u14 Z2336 14),Z3524,Z1194⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u14 Z1510 14),(R Z2643 u113 113),Z3775⟩,⟨Z660,Z1755,(R u57 Z2927 57),Z3964⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 Z2074 57),Z3327,Z4125⟩,⟨Z1219,Z2366,Z3575,Z1219⟩⟩,⟨⟨(R u65 Z437 65),Z1541,Z2767,Z3818⟩,⟨Z813,(R u101 Z1895 101),(R Z3104 u122 122),Z4025⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2166 u105 105) u122 122),Z3424,Z4163⟩,⟨(R (R Z1310 u28 28) u58 58),(R u63 Z2398 63),Z3633,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1388 u89 89),Z2485,Z3703⟩,⟨Z512,Z1587,Z2813,Z3861⟩,⟨(R Z932 u81 81),(R u37 Z1971 37),(R u63 Z3227 63),Z4061⟩,⟨Z1154,(R u37 Z2281 37),Z3503,Z1154⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1456 21),(R (R Z2588 u113 113) u122 122),Z3757⟩,⟨Z551,Z1653,Z2888,Z3883⟩,⟨Z969,Z2026,Z3310,(R (R Z4107 u36 36) u100 100)⟩,⟨Z1199,(R u14 Z2342 14),Z3546,Z1199⟩⟩,⟨⟨Z365,(R u14 Z1514 14),Z2684,Z3782⟩,⟨(R u14 Z689 14),Z1765,(R u123 (R u121 Z3028 121) 123),Z3970⟩,⟨Z1036,(R Z2086 u33 33),Z3337,Z4131⟩,⟨Z1226,Z2382,Z3608,Z1226⟩⟩,⟨⟨(R u12 Z462 12),Z1554,Z2771,Z3824⟩,⟨Z896,(R u37 Z1908 37),(R u63 (R u57 Z3117 57) 63),Z4032⟩,⟨(R u21 Z1080 21),Z2181,Z3432,(R u21 Z1080 21)⟩,⟨Z1326,Z2404,Z3644,Z1326⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
