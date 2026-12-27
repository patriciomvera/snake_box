import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424613) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 12101532530700077023240) (lf 108807751488355205487820872)) (node (node (lf 110511187370119) (lf 109961363914776) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 14966972559) (lf 9445818464107209818288)) (node (node (lf 86321931657349) (lf 16107044899) (lf 86321931657349) (lf 86321931657349)) (lf 846776247694688404) (lf 1794139) (lf 3260675)) (node (node (lf 121506572181645) (lf 15772221512) (lf 121506572181645) (lf 121506572181645)) (lf 69823216607263) (lf 123710025162911) (lf 3473717))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (lf 1384489) (lf 876635) (lf 110016382146554406048989228)) (node (node (lf 9887797121271134789636) (lf 98966515908636) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819226791) (lf 101553901283135817486237712) (lf 2039929)) (node (node (lf 47830433718291) (lf 126455112319016) (lf 47830433718291) (lf 47830433718291)) (lf 136901614280857) (lf 53332555816989) (lf 3326221)) (node (node (lf 122606352326799) (lf 125358687682646) (lf 122606352326799) (lf 122606352326799)) (lf 1630403) (lf 141302345490593) (lf 3522881))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 828755251310133384) (lf 5167947789) (lf 69826572574823)) (node (node (lf 96217938927759) (lf 109961766567966) (lf 96217938927759) (lf 96217938927759)) (lf 62125695639569) (lf 132505178546321) (lf 1711436585126035516)) (node (node (lf 101165808427156) (lf 15772057652) (lf 101165808427156) (lf 101165808427156)) (lf 16845856923) (lf 123709890978005) (lf 3244315)) (node (node (lf 123705863938201) (lf 126459138850916) (lf 123705863938201) (lf 123705863938201)) (lf 117111747289221) (lf 129757741859012) (lf 3244363))) (node (node (node (lf 13745036271623) (lf 123154966773776) (lf 13745036271623) (lf 13745036271623)) (lf 1053944579064430754) (lf 6376005711) (lf 1076488969238724782)) (node (node (lf 7674638256168252850316) (lf 1335363) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466515) (lf 22817710148) (lf 1720444884026638398)) (node (node (lf 981886983952629915) (lf 876611) (lf 981886983952629915) (lf 981886983952629915)) (lf 95509714816837451367415836) (lf 9298167940976811278492) (lf 3408169)) (node (node (lf 55528894308389) (lf 16644923512) (lf 55528894308389) (lf 55528894308389)) (lf 118210990497927) (lf 57731273498665) (lf 3359063)))) (node (node (node (node (lf 9518817198302440767492) (lf 3228009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526037914533249156) (lf 114362699792580) (lf 1941739)) (node (node (lf 110510650499205) (lf 125354526933016) (lf 110510650499205) (lf 110510650499205)) (lf 3288719399) (lf 53331750412361) (lf 2056403)) (node (node (lf 117108257235077) (lf 16912449571) (lf 117108257235077) (lf 117108257235077)) (lf 12819259559) (lf 14967087323) (lf 3350935)) (node (node (lf 8117414157133615939732) (lf 13422805064) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015844126878) (lf 1008928926708973774) (lf 3178813))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (lf 10920940892388331929636) (lf 1794253) (lf 132507057823949)) (node (node (lf 95118293082253) (lf 116558702215196) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 114912858284177) (lf 17181909176)) (node (node (lf 10256777027746147745798) (lf 136350717116456) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 4228358203) (lf 68725987057749) (lf 3457297)) (node (node (lf 855771900802187406) (lf 131955757547606) (lf 855771900802187406) (lf 855771900802187406)) (lf 55530505183301) (lf 9445746397716005126304) (lf 3227973))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (lf 483373) (lf 14832771277) (lf 69826572574767)) (node (node (lf 927837190414786694) (lf 125354929586206) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030849705) (lf 8855446076609906966672) (lf 141304224768221)) (node (node (lf 1269787) (lf 12080627764) (lf 1269787) (lf 1269787)) (lf 4094124061) (lf 121510733455517) (lf 3490077)) (node (node (lf 1008894837821505680) (lf 136354743648356) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8412634141899923931268) (lf 129757741613220) (lf 3359055))) (node (node (node (lf 13745036271621) (lf 131951059927056) (lf 13745036271621) (lf 13745036271621)) (lf 3288702989) (lf 7449731143) (lf 13577312605488510795824)) (node (node (lf 1812127763) (lf 14227767331) (lf 1812127763) (lf 1812127763)) (lf 169328817643556) (lf 120960574963860) (lf 141303956250849)) (node (node (lf 51131384569869) (lf 16643981379) (lf 51131384569869) (lf 51131384569869)) (lf 103915996946589) (lf 53332690034719) (lf 3522857)) (node (node (lf 55528894275589) (lf 1925246) (lf 55528894275589) (lf 55528894275589)) (lf 127008023044231) (lf 66527500754985) (lf 3342685)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (lf 11745435815) (lf 114362699792520) (lf 1941613)) (node (node (lf 92919001391241) (lf 131951596797976) (lf 92919001391241) (lf 92919001391241)) (lf 4228243495) (lf 53331750395977) (lf 1728691)) (node (node (lf 117110136348821) (lf 98967321215016) (lf 117110136348821) (lf 117110136348821)) (lf 12752191654) (lf 16846151899) (lf 3514795)) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (lf 21475344444) (lf 1585320401457348688) (lf 3211583))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (lf 101716168335525) (lf 1053962173398220994) (lf 132507057627309)) (node (node (lf 112711552966797) (lf 126454307012636) (lf 112711552966797) (lf 112711552966797)) (lf 3288719401) (lf 123709085556937) (lf 16980598971)) (node (node (lf 18790686742) (lf 13087703092) (lf 18790686742) (lf 18790686742)) (lf 12819341499) (lf 68725987057693) (lf 3293463)) (node (node (lf 999903581552459918) (lf 125359358771296) (lf 999903581552459918) (lf 999903581552459918)) (lf 97926681079912863791333380) (lf 8634112179769926238370) (lf 3293511))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (lf 10994736881380318609442) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 44533509398537) (lf 136350046027806) (lf 44533509398537) (lf 44533509398537)) (lf 132503030833297) (lf 14295916691) (lf 141304224653501)) (node (node (lf 10404369013426501148690) (lf 14228676692) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4094074909) (lf 123709890928797) (lf 3178789)) (node (node (lf 319523) (lf 15772467302) (lf 319523) (lf 319523)) (lf 56630687899719) (lf 131407143297191) (lf 3293521))) (node (node (node (lf 40133852274697) (lf 85772107743256) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 14027448519) (lf 132507192107217)) (node (node (lf 14161240211) (lf 15033172003) (lf 14161240211) (lf 14161240211)) (lf 169328817643556) (lf 1761367) (lf 141303889133792)) (node (node (lf 1279072875734867980) (lf 1032259) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 851282596235411612) (lf 69825498701903) (lf 3260715)) (node (node (lf 95119098552453) (lf 138555109113976) (lf 95119098552453) (lf 95119098552453)) (lf 1646665) (lf 62129454227497) (lf 3375457)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (lf 127004935774343) (lf 745549) (lf 68727060930637)) (node (node (lf 6198790635083801870468) (lf 86871887822876) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 53331750363153) (lf 991319)) (node (node (lf 7822230218758660702340) (lf 116559507521576) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16711622837) (lf 9224371956933029675162) (lf 3293449)) (node (node (lf 52231030431767) (lf 136353669906516) (lf 52231030431767) (lf 52231030431767)) (lf 1597507) (lf 193520556802128) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 101716168319113) (lf 7315529805) (lf 139104127393965)) (node (node (lf 9961593105864873598982) (lf 138548935098396) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3288702993) (lf 123709085556881) (lf 68726792364093)) (node (node (lf 101715631349909) (lf 123157382692916) (lf 101715631349909) (lf 101715631349909)) (lf 12819325107) (lf 105181121531399715726983196) (lf 3424537)) (node (node (lf 88521357598865) (lf 131956428636256) (lf 88521357598865) (lf 88521357598865)) (lf 125908377215173) (lf 1603340847951945796) (lf 3490121))) (node (node (node (lf 13355835527) (lf 98965710602256) (lf 13355835527) (lf 13355835527)) (lf 1433763) (lf 15906480269) (lf 131407143362735)) (node (node (lf 114908697043081) (lf 11275624488) (lf 114908697043081) (lf 114908697043081)) (lf 1482931) (lf 8043744303020015894674) (lf 1153060609606779068)) (node (node (lf 102814874558611) (lf 15301640259) (lf 102814874558611) (lf 102814874558611)) (lf 8389107741) (lf 139103053717709) (lf 3227943)) (node (node (lf 1859747) (lf 15436071014) (lf 1859747) (lf 1859747)) (lf 118211393167559) (lf 130857387475110) (lf 3424597))) (node (node (node (lf 84122371432583) (lf 92369177608216) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 14966972615) (lf 141303419347121)) (node (node (lf 117108257235091) (lf 15435874339) (lf 117108257235091) (lf 117108257235091)) (lf 101716973625493) (lf 14899929298) (lf 3195139)) (node (node (lf 103914386186381) (lf 123158724870216) (lf 103914386186381) (lf 103914386186381)) (lf 8523341883) (lf 105785658223678075989245982) (lf 3211569)) (node (lf 125905424130181) (lf 57729796874249) (lf 66528037642313) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (lf 6641602578041397330052) (lf 12101532530700077006856) (lf 108807751488355205487591464)) (node (node (lf 110512261111943) (lf 116558433779736) (lf 110512261111943) (lf 110512261111943)) (lf 15906218125) (lf 16040714383) (lf 1153054011731607728)) (node (node (lf 99516339658901) (lf 16107462768) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163456660) (lf 6376104027) (lf 3293443)) (node (node (lf 121508719730829) (lf 131954818023496) (lf 121508719730829) (lf 121508719730829)) (lf 11732696719070832476190) (lf 123710025097375) (lf 3506485))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 12175328519692063703106) (lf 110016824881924623630434348)) (node (node (lf 86321394720901) (lf 10469531676) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 101553901350691461298487312) (lf 25233924200)) (node (node (lf 17044108140551) (lf 11275165736) (lf 17044108140551) (lf 17044108140551)) (lf 136901614182553) (lf 68725718605909) (lf 3211535)) (node (node (lf 122608365609119) (lf 126458199326806) (lf 122608365609119) (lf 122608365609119)) (lf 1728707) (lf 1153045214564942032) (lf 3547567))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (lf 828759099802173576) (lf 7315628109) (lf 62129856897103)) (node (node (lf 113810124972175) (lf 116558836432926) (lf 113810124972175) (lf 113810124972175)) (lf 7583703057) (lf 132506252353681) (lf 1711436585126035516)) (node (node (lf 101165338624136) (lf 131953475846196) (lf 101165338624136) (lf 101165338624136)) (lf 9224227824150620029082) (lf 139103322218715) (lf 3277083)) (node (node (lf 123705863938193) (lf 15301697636) (lf 123705863938193) (lf 123705863938193)) (lf 125907840311429) (lf 129757741858980) (lf 3260747))) (node (node (node (lf 22541666164743) (lf 125353990062096) (lf 22541666164743) (lf 22541666164743)) (lf 1417261) (lf 7449747535) (lf 1974385)) (node (node (lf 7674638256168252850312) (lf 1597603) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824083) (lf 186923151433796) (lf 141304224751857)) (node (node (lf 981886983818403986) (lf 1597547) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399665309) (lf 1826911) (lf 3424553)) (node (node (lf 55528088969221) (lf 16912449643) (lf 55528088969221) (lf 55528088969221)) (lf 127007083520135) (lf 62129454243913) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 936859236700815496) (lf 1958123)) (node (node (lf 92919001325701) (lf 126454038577176) (lf 92919001325701) (lf 92919001325701)) (lf 4228259887) (lf 62127843434569) (lf 2056371)) (node (node (lf 117110136316053) (lf 16912769148) (lf 117110136316053) (lf 117110136316053)) (lf 104465954128038) (lf 16846135515) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 117661971955796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4228358193) (lf 1008928926708908190) (lf 3277117))) (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (lf 10920940888539839889416) (lf 1695939) (lf 132507057823917)) (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 132506252353743) (lf 2039992)) (node (node (lf 10256777031044682629126) (lf 138549740404776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4094124059) (lf 53332555767837) (lf 3522833)) (node (node (lf 999887088878043278) (lf 136353804124246) (lf 999887088878043278) (lf 999887088878043278)) (lf 55531042054213) (lf 1153045214564843680) (lf 3342661))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (lf 876589) (lf 15906513101) (lf 69826438291535)) (node (node (lf 927837191354310790) (lf 126454441230366) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030849681) (lf 8855446076609906933904) (lf 141304224768189)) (node (node (lf 32437673631771) (lf 13422362691) (lf 32437673631771) (lf 32437673631771)) (lf 8389107771) (lf 139103053766813) (lf 3522845)) (node (node (lf 1008894837687255184) (lf 138553766936676) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8412670170696942895236) (lf 1892455) (lf 3178833))) (node (node (node (lf 22541666164741) (lf 136349106503696) (lf 22541666164741) (lf 22541666164741)) (lf 7315267629) (lf 7449862223) (lf 13577312605488242360368)) (node (node (lf 10403094675) (lf 14228414548) (lf 10403094675) (lf 10403094675)) (lf 20670021685) (lf 117112082825364) (lf 141304157634800)) (node (node (lf 1279055281468424204) (lf 16644595832) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 139100905971885) (lf 53332690001999) (lf 3162411)) (node (node (lf 88255274378863047984037892) (lf 136355548954736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7896134315035445444742) (lf 57731273269289) (lf 3162463)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 114362699776136) (lf 68727060930661)) (node (node (lf 110511187435657) (lf 136349643374616) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 62128917192781) (lf 137454121795762)) (node (node (lf 117110136283269) (lf 11274838056) (lf 117110136283269) (lf 117110136283269)) (lf 12752142502) (lf 14967070875) (lf 3547567)) (node (node (lf 34636696870935) (lf 14227955796) (lf 34636696870935) (lf 34636696870935)) (lf 175926021685296) (lf 193520556818524) (lf 3277119))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 1679437) (lf 139104127590605)) (node (node (lf 918828892453707908) (lf 10469859356) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719377) (lf 132505178579145) (lf 16846119099)) (node (node (lf 153933305790472) (lf 109963242962996) (lf 153933305790472) (lf 153933305790472)) (lf 12685107379) (lf 68725718556749) (lf 3326231)) (node (node (lf 88521357631641) (lf 126458870415456) (lf 88521357631641) (lf 88521357631641)) (lf 117111747322053) (lf 1876069) (lf 3408201))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 13758931085) (lf 110621361574202983892762670)) (node (node (lf 10035389090457605750792) (lf 138549069316126) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132503030800529) (lf 14698602707) (lf 139104127525053)) (node (node (lf 87421711769747) (lf 14362001475) (lf 87421711769747) (lf 87421711769747)) (lf 8389107765) (lf 139103322218701) (lf 3227941)) (node (node (lf 1351843) (lf 131956831289446) (lf 1351843) (lf 1351843)) (lf 47834057990151) (lf 130857387704518) (lf 3342673))) (node (node (node (lf 40134926016521) (lf 86871619387416) (lf 40134926016521) (lf 40134926016521)) (lf 11879686309) (lf 14966989007) (lf 132507192107185)) (node (node (lf 945853788618653843) (lf 15033720928) (lf 945853788618653843) (lf 945853788618653843)) (lf 101716973740197) (lf 1540282755446259734) (lf 1157563659344281824)) (node (node (lf 88521223397525) (lf 1597566) (lf 88521223397525) (lf 88521223397525)) (lf 1135011022429913260) (lf 53332689936415) (lf 3309867)) (node (node (lf 125905692598437) (lf 16644030584) (lf 125905692598437) (lf 125905692598437)) (lf 44535120453701) (lf 66527500738633) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 15503581351) (lf 876621) (lf 68727060930605)) (node (node (lf 7379454317793297612932) (lf 10469269532) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819243183) (lf 62127843385361) (lf 1040487)) (node (node (lf 7822230220957683957892) (lf 117659019165736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12416524441) (lf 1810525) (lf 3326217)) (node (node (lf 10551960982613777399830) (lf 138552693194836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 565315) (lf 141302345490653) (lf 3440961))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 5436448781) (lf 8855504637150434525356)) (node (node (lf 87420906365063) (lf 10470015004) (lf 87420906365063) (lf 87420906365063)) (lf 7583703085) (lf 132505178579089) (lf 208915598770268)) (node (node (lf 101715094446217) (lf 125356405981236) (lf 101715094446217) (lf 101715094446217)) (lf 12819325083) (lf 105181121531399715726917660) (lf 3473689)) (node (node (lf 123705863954585) (lf 136354475212896) (lf 123705863954585) (lf 123705863954585)) (lf 117111478853765) (lf 1603340847951945764) (lf 3539273))) (node (node (node (lf 13356032135) (lf 109960827043856) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 8707854109071898083468) (lf 1080995317913796814)) (node (node (lf 6493974569610265067656) (lf 12080021539) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550840499) (lf 1744981) (lf 1139548160517701820)) (node (node (lf 120407060603027) (lf 15302418532) (lf 120407060603027) (lf 120407060603027)) (lf 33538661785629) (lf 121510330736797) (lf 3260711)) (node (node (lf 1351717) (lf 16107044971) (lf 1351717) (lf 1351717)) (lf 127007486189767) (lf 1071983720075411622) (lf 3473749))) (node (node (node (lf 92918464454791) (lf 98966247473176) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 16040714439) (lf 1153054011731837136)) (node (node (lf 99516339626131) (lf 15436374118) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571364) (lf 14430126278) (lf 3219847)) (node (node (lf 121506572230797) (lf 125357748158536) (lf 121506572230797) (lf 121506572230797)) (lf 4228243487) (lf 123710025195735) (lf 3375413)) (node (lf 99517413499013) (lf 12101532530700077023300) (lf 66528037642281) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 286725) (lf 286725)) (lf 8412526040113757855906) (lf 114912455614661) (lf 893035)) (node (node (lf 84122371432581) (lf 117657945423896) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 1153054011597390000)) (node (node (lf 117108525703317) (lf 16643981347) (lf 117108525703317) (lf 117108525703317)) (lf 12416606375) (lf 6241869851) (lf 3318163)) (node (node (lf 6936696433977169445004) (lf 136352864600136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819325087) (lf 122610245099679) (lf 3522869))) (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (lf 57727649128485) (lf 1695949) (lf 110016824868412175078228012)) (node (node (lf 95117487743109) (lf 13087506460) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 123709085573321) (lf 2097401)) (node (node (lf 47830836387863) (lf 15771959336) (lf 47830836387863) (lf 47830836387863)) (lf 1116994424494424216) (lf 51133398294557) (lf 3293455)) (node (node (lf 122606218076303) (lf 14362173526) (lf 122606218076303) (lf 122606218076303)) (lf 1859779) (lf 1013431976714698912) (lf 3178821))) (node (node (node (lf 1543577607) (lf 3506557) (lf 1543577607) (lf 1543577607)) (lf 828759099802157192) (lf 7315496973) (lf 62129856897071)) (node (node (lf 113810124955783) (lf 117658348077086) (lf 113810124955783) (lf 113810124955783)) (lf 91882494582086001678942224) (lf 8855446076609906966728) (lf 1711436585126035516)) (node (node (lf 101165808427144) (lf 136351522422836) (lf 101165808427144) (lf 101165808427144)) (lf 1548349) (lf 123709890977949) (lf 3326235)) (node (node (lf 123705863905425) (lf 15772450916) (lf 123705863905425) (lf 123705863905425)) (lf 125908377182341) (lf 125909249589412) (lf 3293515))) (node (node (node (lf 40133852209159) (lf 126453501706256) (lf 40133852209159) (lf 40133852209159)) (lf 3288703013) (lf 5436465167) (lf 13577312605488510992464)) (node (node (lf 7674638256168252833928) (lf 13422362659) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 186923151433796) (lf 141304224751841)) (node (node (lf 981886983952621714) (lf 16107044931) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021045) (lf 53332690034775) (lf 3457321)) (node (node (lf 29140078338053) (lf 16913358972) (lf 29140078338053) (lf 29140078338053)) (lf 127008023109831) (lf 62129454243881) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 936859236700815496) (lf 1925347)) (node (node (lf 110511187370117) (lf 10201423896) (lf 110511187370117) (lf 110511187370117)) (lf 3288719375) (lf 62128917192783) (lf 1859795)) (node (node (lf 99516339626117) (lf 1032227) (lf 99516339626117) (lf 99516339626117)) (lf 12752191666) (lf 14832853147) (lf 3449251)) (node (node (lf 8117414155484147122316) (lf 123159530176596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 175926021685296) (lf 1843297) (lf 3326269))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331929608) (lf 1794255) (lf 139104396091597)) (node (node (lf 112711552868493) (lf 123155772080156) (lf 112711552868493) (lf 112711552868493)) (lf 8781505959783715618958) (lf 123709085573265) (lf 17181909176)) (node (node (lf 1253401) (lf 11275321384) (lf 1253401) (lf 1253401)) (lf 4228341787) (lf 68725987057741) (lf 3211543)) (node (node (lf 999903581619609754) (lf 138552827412566) (lf 999903581619609754) (lf 999903581619609754)) (lf 55531042086981) (lf 1153045214430625952) (lf 3211591))) (node (node (node (lf 2617434119) (lf 3408255) (lf 2617434119) (lf 2617434119)) (lf 483375) (lf 14027432077) (lf 69826438291503)) (node (node (lf 1187857) (lf 10604077086) (lf 1187857) (lf 1187857)) (lf 97318390276241) (lf 14430150867) (lf 139105067180221)) (node (node (lf 50031738724379) (lf 13423370312) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860085) (lf 123709890928845) (lf 3359007)) (node (node (lf 1335331) (lf 15301853284) (lf 1335331) (lf 1335331)) (lf 8412670172895966150788) (lf 61029808136231) (lf 3211601))) (node (node (node (lf 40133852209157) (lf 138548129792016) (lf 40133852209157) (lf 40133852209157)) (lf 4094009381) (lf 7449731087) (lf 13577312604388730732592)) (node (node (lf 12013707411) (lf 14362001443) (lf 12013707411) (lf 12013707411)) (lf 20669964324) (lf 990909030104334484) (lf 141304157634784)) (node (node (lf 1279072873654468620) (lf 16912449603) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 139100905971869) (lf 69825498701911) (lf 3195179)) (node (node (lf 88255274414894044026257412) (lf 138554572243056) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8486430125394151096454) (lf 66528037642341) (lf 3211615)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (lf 11342766215) (lf 647245) (lf 62129722662989)) (node (node (lf 110512261177481) (lf 138548666662936) (lf 110512261177481) (lf 110512261177481)) (lf 4228243471) (lf 53331750395921) (lf 1040505)) (node (node (lf 6641530511650192507012) (lf 13087604776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12416622761) (lf 14698569883) (lf 3383707)) (node (node (lf 34636696838159) (lf 15772319828) (lf 34636696838159) (lf 34636696838159)) (lf 21475344432) (lf 1585320401457348688) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (lf 101716705222823) (lf 5436448837) (lf 139104127590573)) (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (lf 7583703087) (lf 114912724066449) (lf 1135045110511911098)) (node (node (lf 153933305790472) (lf 116560312827956) (lf 153933305790472) (lf 153933305790472)) (lf 12685107355) (lf 51132995575837) (lf 3375385)) (node (node (lf 88521357631633) (lf 15033262176) (lf 88521357631633) (lf 88521357631633)) (lf 125907840344261) (lf 59930430971941) (lf 3424585))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 15906611405) (lf 132507192058063)) (node (node (lf 10035389090457605734408) (lf 10604232734) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1080961229026328744) (lf 14430134419) (lf 1153060609606910172)) (node (node (lf 102815008792731) (lf 14362894422) (lf 102815008792731) (lf 102815008792731)) (lf 4094009373) (lf 123709890863261) (lf 3309861)) (node (node (lf 1368227) (lf 136354877866086) (lf 1368227) (lf 1368227)) (lf 98531217785703672605851654) (lf 130857387704486) (lf 3375445))) (node (node (node (lf 40134926082057) (lf 10200834072) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 16040730831) (lf 141303419363537)) (node (node (lf 86321931657363) (lf 15301640227) (lf 86321931657363) (lf 86321931657363)) (lf 99517816152213) (lf 122609976631495) (lf 3162371)) (node (node (lf 86322065875085) (lf 116561655005256) (lf 86322065875085) (lf 86322065875085)) (lf 1564735) (lf 69825498701855) (lf 3326251)) (node (node (lf 99517145063557) (lf 16912466044) (lf 99517145063557) (lf 99517145063557)) (lf 44535120437257) (lf 66527500738601) (lf 3440993)))) (node (node (node (node (lf 873787397950718084) (lf 3408241) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503515783) (lf 745551) (lf 68726792429645)) (node (node (lf 1155085) (lf 10940022812) (lf 1155085) (lf 1155085)) (lf 11879702671) (lf 62128917192721) (lf 1040471)) (node (node (lf 7822230220957885309060) (lf 123156577386536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16711622825) (lf 53332555817045) (lf 3178765)) (node (node (lf 10551960982613777399822) (lf 14228111444) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 581699) (lf 123710025212065) (lf 3473729))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (lf 828759099802173604) (lf 6241755205) (lf 9298240007368015970476)) (node (node (lf 96216999387271) (lf 92369580261406) (lf 96216999387271) (lf 96216999387271)) (lf 3288670225) (lf 132506252353737) (lf 208915598770236)) (node (node (lf 828750302635262088) (lf 126455917625396) (lf 828750302635262088) (lf 828750302635262088)) (lf 16845889723) (lf 105181121517887267174711324) (lf 3490073)) (node (node (lf 123705863954577) (lf 138553498501216) (lf 123705863954577) (lf 123705863954577)) (lf 125907571875973) (lf 1603338648727093284) (lf 3162443))) (node (node (node (lf 891803995215036551) (lf 116557896908816) (lf 891803995215036551) (lf 891803995215036551)) (lf 1925295) (lf 1695823) (lf 1080995317913796782)) (node (node (lf 7674566190327676371080) (lf 12080930868) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170899) (lf 186923151433796) (lf 1153060608667254972)) (node (node (lf 102815008776339) (lf 15435874371) (lf 102815008776339) (lf 102815008776339)) (lf 68723570810925) (lf 139103053717661) (lf 3326247)) (node (node (lf 29140078370853) (lf 16108052592) (lf 29140078370853) (lf 29140078370853)) (lf 113812943986823) (lf 62129454243941) (lf 3490133))) (node (node (node (lf 110510650499207) (lf 10201096216) (lf 110510650499207) (lf 110510650499207)) (lf 11611185293) (lf 13893165199) (lf 1153054011731837104)) (node (node (lf 117108525670547) (lf 1335403) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571348) (lf 14899929286) (lf 3227907)) (node (node (lf 103914654638229) (lf 126457259802696) (lf 103914654638229) (lf 103914654638229)) (lf 8523341871) (lf 123710025195679) (lf 3391797)) (node (lf 125906229502117) (lf 12101424440460528091144) (lf 62129453998121) (lf 3539297))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (lf 8412490009117514285188) (lf 114912455614601) (lf 909419)) (node (node (lf 92918464454789) (lf 123155503644696) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 1712209) (lf 2056419)) (node (node (lf 99516071190661) (lf 16644333688) (lf 99516071190661) (lf 99516071190661)) (lf 12819308711) (lf 6376087579) (lf 3326211)) (node (node (lf 8117288054694580748428) (lf 138551887888456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819226783) (lf 122609976598687) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3539313) (lf 2483134469) (lf 2483134469)) (lf 10920688686960707141640) (lf 1679555) (lf 139104396091621)) (node (node (lf 112709673787525) (lf 109961632350236) (lf 112709673787525) (lf 112709673787525)) (lf 12819226767) (lf 132505178595529) (lf 17181909176)) (node (node (lf 47830433718279) (lf 131952670539816) (lf 47830433718279) (lf 47830433718279)) (lf 1531963) (lf 53332555767885) (lf 3440913)) (node (node (lf 122608365592719) (lf 15772336214) (lf 122608365592719) (lf 122608365592719)) (lf 1613893) (lf 1153045214564941984) (lf 3195205))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (lf 385069) (lf 14027432133) (lf 69826572574799)) (node (node (lf 783713206245908614) (lf 123155906297886) (lf 783713206245908614) (lf 783713206245908614)) (lf 97318524493969) (lf 8855378520966094717072) (lf 141304224768237)) (node (node (lf 828750302635262088) (lf 138550545711156) (lf 828750302635262088) (lf 828750302635262088)) (lf 4094124085) (lf 139103053766869) (lf 3440925)) (node (node (lf 725166411895472272) (lf 131956697071716) (lf 725166411895472272) (lf 725166411895472272)) (lf 7822338331541218279556) (lf 1062975421309026468) (lf 3342667))) (node (node (node (lf 40134925950983) (lf 9664552976) (lf 40134925950983) (lf 40134925950983)) (lf 4094042157) (lf 6375989319) (lf 13577312605488510992432)) (node (node (lf 1204243) (lf 13423108168) (lf 1204243) (lf 1204243)) (lf 169328817643556) (lf 120960574963908) (lf 141304224686305)) (node (node (lf 1286173) (lf 16107724912) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 69825498701915) (lf 3506473)) (node (node (lf 55528894341157) (lf 1032299) (lf 55528894341157) (lf 55528894341157)) (lf 118211393151111) (lf 66527500755017) (lf 3293533)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (lf 10847144907794593103878) (lf 110514207752328) (lf 2056427)) (node (node (lf 110512261111941) (lf 15771828248) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 53331750412305) (lf 1859763)) (node (node (lf 117108525670533) (lf 1335422) (lf 117108525670533) (lf 117108525670533)) (lf 12349489318) (lf 14967070931) (lf 3482023)) (node (node (lf 8117414157133615890572) (lf 125358553464916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 175926021685296) (lf 53332690051153) (lf 3162431))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331913224) (lf 1794243) (lf 139104396091565)) (node (node (lf 112710479093893) (lf 125354795368476) (lf 112710479093893) (lf 112710479093893)) (lf 1450033) (lf 132505178595473) (lf 16980599003)) (node (node (lf 153933305790472) (lf 12080144436) (lf 153933305790472) (lf 153933305790472)) (lf 1414164371881811994) (lf 53332555702301) (lf 3277079)) (node (node (lf 999903581619609742) (lf 14362329174) (lf 999903581619609742) (lf 999903581619609742)) (lf 97926090784102505085681668) (lf 15504023779) (lf 3227975))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (lf 876591) (lf 14832738501) (lf 69826438094895)) (node (node (lf 26939175837705) (lf 131951999451166) (lf 26939175837705) (lf 26939175837705)) (lf 132503030833321) (lf 14698586323) (lf 141304224653533)) (node (node (lf 10404369013426366930962) (lf 14227767363) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094074925) (lf 139103322218709) (lf 3522847)) (node (node (lf 303139) (lf 15435915366) (lf 303139) (lf 303139)) (lf 1630279) (lf 127008828350631) (lf 3260753))) (node (node (node (lf 22541666230281) (lf 9664708624) (lf 22541666230281) (lf 22541666230281)) (lf 4094009357) (lf 100949364644900102929432590) (lf 141303419363565)) (node (node (lf 14161191059) (lf 14362632278) (lf 14161191059) (lf 14161191059)) (lf 169328817643556) (lf 120960574849172) (lf 141304157569248)) (node (node (lf 1279072875734867994) (lf 16913031292) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 139100905906333) (lf 53332690001951) (lf 3244331)) (node (node (lf 99517413531813) (lf 16107159664) (lf 99517413531813) (lf 99517413531813)) (lf 8486466157489704943750) (lf 62129454227529) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 15503532199) (lf 630851) (lf 62129722662957)) (node (node (lf 110512261243017) (lf 10201579544) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 62128917192777) (lf 991335)) (node (node (lf 7822230220957885309074) (lf 109962437656616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12416622745) (lf 16846119067) (lf 3178761)) (node (node (lf 52228882882575) (lf 131955623329876) (lf 52228882882575) (lf 52228882882575)) (lf 21475328048) (lf 193520556818512) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 101716168335497) (lf 6241787981) (lf 130307497500845)) (node (node (lf 9961593105863934074886) (lf 136349911810076) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288703017) (lf 132506252353741) (lf 2072701)) (node (node (lf 18790686728) (lf 117659824472116) (lf 18790686728) (lf 18790686728)) (lf 16845873339) (lf 68725718556701) (lf 3408153)) (node (node (lf 123705863954589) (lf 15772418144) (lf 123705863954589) (lf 123705863954589)) (lf 112713432342661) (lf 59930162274341) (lf 3457353))) (node (node (node (lf 11208351879) (lf 92368640737296) (lf 11208351879) (lf 11208351879)) (lf 1925293) (lf 14832738445) (lf 132507192058031)) (node (node (lf 114910844559503) (lf 11274616867) (lf 114910844559503) (lf 114910844559503)) (lf 1080961229026328720) (lf 14698569875) (lf 1153060609606910140)) (node (node (lf 120407194837147) (lf 15033983072) (lf 120407194837147) (lf 120407194837147)) (lf 8389107757) (lf 139103322218653) (lf 3211559)) (node (node (lf 1466531) (lf 138553901154406) (lf 1466531) (lf 1466531)) (lf 98531217821735768159698950) (lf 127008761233574) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 10939990040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686285) (lf 14027448463) (lf 141303419347153)) (node (node (lf 99516071190675) (lf 15302156388) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447589) (lf 122060220809414) (lf 3187075)) (node (node (lf 103914386186389) (lf 117661166649416) (lf 103914386186389) (lf 103914386186389)) (lf 4228341791) (lf 69825364353055) (lf 3178801)) (node (lf 125906229469349) (lf 57729259970569) (lf 57731139051561) (lf 3473761)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 876623) (lf 68726792429613)) (node (node (lf 9887797121270329483268) (lf 92369446043676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040468655) (lf 101553310987325458780586000) (lf 843863)) (node (node (lf 17044108140563) (lf 125355600674856) (lf 17044108140563) (lf 17044108140563)) (lf 16711622809) (lf 68725987057755) (lf 3293453)) (node (node (lf 10551960982613777367054) (lf 123159664394326) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1614019) (lf 123710025113761) (lf 3506497))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 7315497029) (lf 1957999)) (node (node (lf 113809185431687) (lf 98966650126366) (lf 113809185431687) (lf 113809185431687)) (lf 7583703081) (lf 123709085524113) (lf 208915598639164)) (node (node (lf 87971199090824) (lf 12080472116) (lf 87971199090824) (lf 87971199090824)) (lf 12550824091) (lf 105181121531399715324264476) (lf 3522841)) (node (node (lf 88521223381137) (lf 15033417824) (lf 88521223381137) (lf 88521223381137)) (lf 125908377247941) (lf 13134568226422339960868) (lf 3195211))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (lf 1532067) (lf 5436465223) (lf 1080995317913600174)) (node (node (lf 7674638247921714299016) (lf 1597475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532083) (lf 22817767509) (lf 69826438225983)) (node (node (lf 837756402579759250) (lf 15436636262) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570810909) (lf 139103053652125) (lf 3375401)) (node (node (lf 55528357437477) (lf 16643981419) (lf 55528357437477) (lf 55528357437477)) (lf 127008023060679) (lf 57731273498697) (lf 3539285))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (lf 15906218149) (lf 16040845519) (lf 1085498367919390896)) (node (node (lf 117110136283283) (lf 1925283) (lf 117110136283283) (lf 117110136283283)) (lf 828761849185206420) (lf 122060220809414) (lf 3252619)) (node (node (lf 103914386137229) (lf 13422649416) (lf 103914386137229) (lf 103914386137229)) (lf 8523341855) (lf 123710025162959) (lf 3424565)) (node (lf 125905692565637) (lf 12101532526851584983048) (lf 66527500509225) (lf 3391845))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4436d855d116d 0x20bc3fa49f7868a 0x27ee2c989f98e72 0x4340fd83690605) (w 0x27f616c830c83f7 0x20744ffc83f0ffd 0x1c543f084f29403 0x15bc501c1350e6a)) (q (w 0x281e2b784f2940b 0x20f2504c84b0fc1 0x28363f98a0b907e 0x28462c98a0f8d76) (w 0x284e031806b0011 0xf2250ac68f0ba9 0x139c2748627007a 0x285e26786af0daa))) (q (q (w 0x57e0b980eb02bd 0x61c0c7833502c9 0xf407e801c82e7 0x212250cc4e709d2) (w 0xf6427e4a1b9096 0xeec2754a1d8afe 0xbaa510c113143f 0x4945034a2386a2)) (q (w 0x1d6e40b875a940f 0x250c4a386271275 0x1dfc4178746944b 0x289e41f87988e8f) (w 0x1c8c514c8390f7d 0x1c00080b90846 0x2e642587f0800f 0x1dfa391c5971092)))) (q (q (q (w 0x20fc3eb4a2b905e 0x1f82517c7f3145b 0x85c2eb40b98172 0x28ce1ef85d69463) (w 0x1e7c51ac7fb0ff1 0x1df251cc597146f 0xb9c1c68a3b944e 0x28f63f9859485cf)) (q (w 0x1c2c51fc77d05d9 0x290e1ef84fa9483 0x13e2522c82f0fb1 0xecc2734a478b02) (w 0x292e1f084fc9493 0xbc2526c84b0f2d 0x13ba527c79b1456 0x189c36e4a518766))) (q (q (w 0x1c16382873094a7 0x1d22398c68b0dad 0x42c4ce47498e22 0x1fbc3e24a559292) (w 0x295e12884230ee6 0xbf252cc215061d 0x3fc00e4a5b85ba 0x297e1f0801c94bb)) (q (w 0x1dd612887090ee9 0xc32530c4cd09d1 0x1a744f94a6385c2 0x299e358826094cb) (w 0x13a2534c3750729 0x156c2184a6b8aba 0x6cc4684a6d8a92 0x29c651b839494df))))) (q (q (q (q (w 0x6560cb81950b2e 0x65e20784470821 0x982399c7090e65 0x20fc3be4a7384e6) (w 0x241c4b5801c94eb 0x157c31686dc92d7 0x29e63fd878294ef 0x29f61768a7b8fba)) (q (w 0x208c3ed4a7f89c2 0x28bc2cc4a819006 0x2a161f084fa9507 0xc42543c36d05f9) (w 0x1f5c2704a898422 0x29344244a8b8e16 0x293651d83969093 0x1f72546ca8309c9))) (q (q (w 0xe8452f4a8f8ff6 0x2a462d086d894bf 0x2a4e0e981d50481 0x20b254ac6110db9) (w 0x13f254bc79b105e 0x1a441874a998b02 0x2a762a985a29537 0x94254fc54b0861)) (q (w 0x113c21847738ee6 0x16ac2d684790a12 0x135c0ad85189543 0x7540eb830e9547) (w 0x2a1e16c8a86954b 0x2a9e1f283db12ed 0x2102554c4cd09f1 0x2aae1758a2b9456)))) (q (q (q (w 0x2abe1af8aad8d7e 0x29b450c4ab18a62 0x2ace51586be94db 0x44c52e4ab585e2) (w 0x261c2758ab11266 0x14242188559089e 0x26042668a6d114e 0x29341784a5d83aa)) (q (w 0x2ae60f082bf156f 0x8d4118828504c1 0xd4455c89170426 0x1b8c35886cb1306) (w 0x114c4bd8ab1130e 0x144421883bf08a2 0x3fc07689330d26 0x13a4273803d003a))) (q (q (w 0x2aa453688a714ba 0x25d426686ab0d4a 0x7541d0898107d6 0x1afa11ac5cf00b6) (w 0x1b8c4d686cb8a62 0x297455c89a894bb 0xbc43bf870d1082 0x297610b891b03c2)) (q (w 0x13bc26784550861 0x9fc101803b09d6 0xee42e085c50462 0x24dc1a88a5d1342) (w 0x1a9435589a703aa 0x2aee285869294bb 0x2976355831914b9 0x156c1d9810f09dd)))))) (q (q (q (q (q (w 0x133c2688431003a 0x29744558abd94da 0x2afe2ad8a5094bb 0x4fa560ca3b05d5) (w 0xd4c55a40938126 0x2b1615783969587 0x97412d85110d69 0x2b1e2e1898e84bb)) (q (w 0x2b2618f831910f5 0x78433f86291111 0x165417882af090e 0x1e643f9877f072e) (w 0x20f4420870b0e1a 0x144435f86ef0862 0x13e434985310ac6 0x29b41a9830510e2))) (q (q (w 0x133418f888f112a 0x2b2e56481d50b1a 0x2222566c6c90d25 0x2b3e2738ab9077e) (w 0x21e2568c5c31111 0x289c41e4ad3842e 0x1d8256bc39115ab 0x8a43be8ad9907e)) (q (w 0x78415f85f105d2 0x28ae51582e895b7 0x2b763b1882f0f35 0x6a423c85130b11) (w 0x2b041cb4adf835e 0x2b8e1dc85c495c3 0x1a4a572c4cf0861 0x14c455a4ae78d66)))) (q (q (q (w 0xc643554ae986be 0x2bb634e889695d7 0x2bc61ef8aef910a 0x1c2c0ed877d05e1) (w 0x133428884f895e7 0x2bd4182869295eb 0x22141f284cd0862 0x223c2e783a115da)) (q (w 0x2b3c4484af78d56 0x1aac56586e30ab2 0x133421286a506a2 0x2bdc21283eb15a6) (w 0x173c2e8805b0742 0x164a565c87b15e2 0x1c2c3f988970ada 0x22541a986bf107a))) (q (q (w 0xf9428d855d110a 0xe843448a6d1432 0x21ec447805b03aa 0x2bba565cacb10e2) (w 0x2b3e1828693099a 0xe841f584cd14d9 0x2b3a536c05b03aa 0x2b2e56586ab0b9e)) (q (w 0x1aac56582e51591 0x2b3e1a883969597 0x2bbe0d781b510e2 0x21cc57bc37f0729) (w 0x18445684aef95de 0x8a433681db03c2 0x1c3438787631042 0x1ed2568c79b0f3a))))) (q (q (q (q (w 0x2bee3fa8af9905e 0x2bfe2cb8afd8802 0x1cc4294b0180e6 0x2c162e088889607) (w 0x17042e2827f0c79 0x9e413f8244960f 0xdac1304b098c7a 0x2c3641787629617)) (q (w 0x2212585c3651615 0x184435e4b0f8d3a 0x2c4e51a85969623 0x1afa507ca0f0b21) (w 0xd6458ac70b107a 0x2c6650686be962f 0xf145834b1b8b32 0x2c7e1a982e8963b))) (q (q (w 0xbfa590c8290f81 0xd4c35f4b2385b2 0xeac3088b04964b 0x2b445774b05874e) (w 0x82c18482d910f6 0x125c2e78ad3057e 0x14640ab887095a3 0x1fd42cc851b0a56)) (q (w 0x15d43da88730e1a 0x21e40398b010802 0xf3c5688853042e 0x125c44b8acb1106) (w 0x1abc34986e31122 0x223c1f2843109a6 0x173c57688850742 0x55c2a5851895a3)))) (q (q (q (w 0x2b442fe8ad295df 0x19b2568c6e31122 0x17f415f83fb160a 0x2084569c21710f2) (w 0x1fdc386870f0f6a 0x125c2e783cf0fea 0x18cc2e04b059122 0xe9c1d58889164f)) (q (w 0x2cae31985c29653 0x2cb617186b10d25 0xe54597c6df0b2d 0x1fd440f866b1663) (w 0xfec3da870d0f36 0x85c43c85fd057e 0x173c1e78ad11652 0x125c44b8acb1106))) (q (q (w 0x982568c6e31122 0x1eca599c36706de 0x2a2e2f783fb1516 0x112c59485c11112) (w 0xfc42c684c5088e 0x2a7a59ac891092e 0xf422d4a9f8abe 0x10c4130801d0c72)) (q (w 0x62c0ab815501d6 0x2cde54f8b33031e 0x10c400e86af1545 0x2a7c59b80ab0146) (w 0x14ac58285989673 0x2ce2582c891092e 0x2c144388b3b836a 0xa8c06480cb166a))))))) (q (q (q (q (q (q (w 0x7541e783a115a2 0x220c44785cf00b6 0x2bb444283e51596 0xec1424ad18dc6) (w 0x3ac130801d160b 0x1b6c0c7818b0d62 0x1314225844d01ae 0x3240658b331672)) (q (w 0x35e54f81d50546 0x21e459ac1e10b79 0x21ec38582cd0ffe 0xec08687b3050a) (w 0x17bc130801d07f6 0x62c44486b101d6 0x2ca42e086db031e 0x1314223844b089a))) (q (q (w 0x22441f883cf0996 0x223c59983a1153e 0x1c1e38487068997 0x1bba384c2dd01e5) (w 0x1f5c26e47ff8b1a 0x2ce63d98b298e16 0xbf41c2827b04c1 0x2cf616c89fd05fe)) (q (w 0x43459fc0fb0039 0x2b2443882d905fa 0xd141a9835910f6 0x2d0e16f86929683) (w 0x9845a2c4d30d66 0x1704314862b0862 0x223c1d383ab1112 0x210438687d909ba)))) (q (q (q (w 0xe845a3cb410d7e 0xf942e7805b03aa 0x2b2c4418529110a 0x86c568889515da) (w 0x296a3ffcad10ffe 0x3ec5434a5b81f6 0x2d260f0822895a3 0xb7c1304b4b8be2)) (q (w 0x2d3e0868a86969b 0x1ffc578caf11101 0x220410d8b468fff 0x14a434e888507be) (w 0xe843718897112a 0x220c2e7805b03aa 0x2d1e3ff84791596 0x220c2e783cf15a5))) (q (q (w 0x1fd438687b51596 0x16443fb870f1042 0x158c5a38891092e 0x2cda569caf10ffe) (w 0x214c05581b50996 0x1abc58084310b16 0xc1443c86930bfa 0x1aac24b82170436)) (q (w 0xe841ef84f51102 0x223c02d81d5079e 0x2d1c44884790ac6 0x14a444a852b10e2) (w 0x16342e787ff15a6 0x225c5878acb1106 0x1ffe35786928997 0x982565c52b09bd))))) (q (q (q (q (w 0x1abc35884310c72 0x2a7c59986dd0db2 0x2bc6506859895a7 0x1372265c4cb0d49) (w 0x2c06420870d0fb2 0x17dc2de4b478d7e 0xd4c1754b5183c2 0x28be517859296a7)) (q (w 0x1f74388878316a5 0x2d5e2948b5589be 0xe4256bcad70d7d 0x166251dc2eb1476) (w 0x2c642c94b59892e 0x281c05c859296b7 0x2d7656a86bc8173 0x8b25afc353072e))) (q (q (w 0x1ee43888767057e 0x2d862fe84970802 0x4945024b6380ea 0x1b145058736940b) (w 0x1fec3dc4b65826e 0x10043b3c7670f73 0x1cfe389873e96cf 0x12742cb4b69826e)) (q (w 0x17dc5b3822a96d7 0x2db61d584dc96cf 0x1aea522ca451081 0x18441d38b019602) (w 0x137a5b7c5c30b8a 0x225b8c845151e 0x2dd637f8b738dfa 0x1f5a5bbc3531559)))) (q (q (q (w 0x17dc272822b15b2 0x27ec09b4ad98756 0x247c5b189c693f7 0x2dee2fb83fe96f3) (w 0x6b259ccb3907fd 0x1a7449b4b7d82aa 0xfc22383c696ff 0x2b9a5c0c5c30cfe)) (q (w 0x9842188ae789a6 0x2e0e304862b0c52 0x2e0c5c0cb810b81 0x136c0ea821b060a) (w 0x9cc01f8202970b 0x19e42e185c10632 0x1adc37781d5170a 0x1d45bd4b858b1a))) (q (q (w 0x2444499893b16f7 0x1ecc42086bf06a6 0x1f5c3ec870b0e1a 0xeac49d47d989ba) (w 0xf3c3ec8b879266 0x2e1418c852916aa 0xf7c2e785d10742 0x85c35284cb07ca)) (q (w 0x2e1621f86ba8fb3 0x75410d8b4d0619 0x2d341848b82969b 0x182431581d50436) (w 0x2e2601f83ca8613 0x1da25c5c2d905f5 0x1f6435547698e26 0x125c2fe84008fb3)))))) (q (q (q (q (q (w 0x9825c7c075171b 0x1c4c3c24b9182aa 0x2e4e57d85988e27 0x2d8603a8b611285) (w 0x13940ed83a70b89 0x24425cac7d7147e 0x1f5c26f4b9796aa 0x2e6e3f98b998e16)) (q (w 0x125c1fd4b9d8b32 0x1dbe3b78250973f 0x1aea5cec4971739 0x271a5b8c52916e2) (w 0x2e341ff8ba18bee 0x1f042114ba380ea 0xda41b18260974b 0x2e9e56a86c486c7))) (q (q (w 0x1fdc410c8231041 0x2eae2cc866d1753 0x16645d6cafb07f5 0x2ebe24b83ab0bde) (w 0x17bc1fd4bb1923e 0x1b8c4f74bb38756 0x2ebc4c44bb593ea 0xf3c35289cd176a)) (q (w 0x1c3c39d8136976f 0x17dc1ff8bb98f6e 0x2b4c109892d00ea 0x27a44e688bb0756) (w 0x7541e783a113ea 0x55c28c4bbb8a56 0xf7c5dd8988977b 0x17c09b4bbb87ca)))) (q (q (q (w 0x2f061d584e0977f 0xf3c1d584971515 0x2eec4e68989176a 0x2cb2545c3df176e) (w 0x7cc00e826109aa 0x14ac5464b2d83f2 0x1a4c19f818d1176 0xf1c269803d0072)) (q (w 0x18cc1d382610862 0x1b4436786c70c6a 0x84c59685c30b8a 0x262424b8b63125a) (w 0xf3c1d08bb513d2 0x173c02d820b03aa 0x2a2c4fa83e507be 0x20fc39b418d89b6))) (q (q (w 0x6343524a8b8efa 0x2cb64ff87b2831b 0x2ede17b827b0409 0x25ec5ddc2bf1695) (w 0x2f0e48b89831266 0xeac5d98ba3124d 0x1d8c3da8bc316f2 0x2f162cb87f50e1a)) (q (w 0x17dc3dd87690455 0x121c5e24bc79746 0xf3c1d08b8908b6 0x290439b4b8989b6) (w 0x2d845e5c1371793 0x29043f94b6180ea 0x249c48884970b2e 0x6d40724b6196c2))))) (q (q (q (q (w 0x1bc1a8885b114e 0x1cdc3cc8137072e 0x24cc15f8a3f0e16 0x111c5b089171306) (w 0x2e240ff85c10136 0x9cc13e85630b16 0x86c18c826109f2 0x173c02d81d50b1a)) (q (w 0x82c1ef81db0462 0xf9421884cb079e 0x1b2435786b10742 0xc142e786930c1e) (w 0x245a5b0c6a50dc6 0x2e643b04b899762 0xafc4bd85f10452 0x146c1e78b8916c6))) (q (q (w 0x271c03a8ad89763 0x146c5d88983124e 0xfc2e08bb70db6 0x2d8434484d5003a) (w 0x173c02d81d50742 0x76c35286e30462 0x2b6610584cb07be 0x10c431983190409)) (q (w 0x1b1c13f869309a6 0x8c41828ad90c12 0xf942e781d50742 0xec17e42058d4a) (w 0x2b66018809a8463 0xbf2513ca27147d 0xeac5e34b6184f6 0x1aaa5dbc07516f2)))) (q (q (q (w 0x1b8c3524205840a 0x2f3641187b6978f 0xce40d84bcf8e76 0xce63588693067e) (w 0x215a5e8cafb0b2d 0x2ca242bc1af036a 0x17143f98bd3874e 0x227c2958b890b32)) (q (w 0x2e2a5c4c49716c6 0x55445e4bd58632 0x2f1413085750686 0x1b6c2188b2b0c72) (w 0x198c1e7868909a6 0x249459983a1153e 0x1b1c2e18bc4953f 0x2a7c27c86930ac6))) (q (q (w 0x2b4c18c8307060a 0x7541d0821b0d56 0x2e2424b866307ca 0x2d8c49285cf07be) (w 0x1f640c683cf0416 0x2a7e10b82050996 0x2b4e03a8bb91719 0x4dc5c4c9f90b31)) (q (w 0x2f6618c89fc97af 0x1d825edc6350b85 0x25ec5e181e11482 0x9845ec893317b6) (w 0x82c0ea83390436 0xce648b89810cc6 0x1b6c45386391721 0x2ae45d8834506a2)))))))) (q (q (q (q (q (q (q (w 0x7545ec893303c2 0x25ec48b89810416 0x134c2188b2b0436 0xe840d883390d12) (w 0x260410283e50b9e 0x2a7c1ef84cb042e 0x3240da80d68673 0x20fc5ca40d78546)) (q (w 0x2ae41cb897b0f32 0x35c453852b06a2 0xe8419c8bd91266 0xf942e7805b0b1a) (w 0x245c15f89810cc6 0x35e10b83df153e 0x2cda19cc3070d55 0x216c05688a7036a))) (q (q (w 0x121c24e826106a2 0x25ec5e286b11572 0x2f6459586931266 0x1aac21883050436) (w 0x35c2b184f50b0a 0x7541e783a10672 0xf942e7805b0416 0x132c4c08663040a)) (q (w 0x85c1ef8a9f122e 0xce61d384e081af 0x2f524c0cbc30b8a 0x14ac453898106da) (w 0x1f5c3b187f90b26 0x1e7c385870d0e22 0x15d41ca87990f36 0xafc06b88c106fe)))) (q (q (q (w 0x82c3318a9f122e 0x1f640c683df0b9e 0x35e10b82050996 0x6361ef8bc71305) (w 0x1c465bc81e1176d 0x249c4a184311656 0x1aac371831913ba 0xf3c1d084d30d4a)) (q (w 0x1b1c2e187109303 0xc1449389430d26 0x1a9435586e30632 0x82c1e789810416) (w 0x35c0c683e50b9e 0x35e2658205042e 0x13840c6ca2d0e6d 0x1bdc37a8008840b))) (q (q (w 0x26060f08bca8e23 0x272c0ed8b830b85 0xf3c1d08b7b147e 0x272c5c185c0953f) (w 0x1edc54f83a70756 0x1cdc39d870b0e1e 0xc641828947026e 0x1aac03a81d50742)) (q (w 0x173c10b821b1256 0x27b41ef898707ca 0x85c5b1892a8f6f 0x1f6406b89870f6e) (w 0x132c10583cf07be 0x1ede5cc873681af 0x1e641cb47d9826e 0xbf401d8b3e953f))))) (q (q (q (q (w 0xb6418c836317aa 0x2ec634e89f4967f 0xafc2f887610451 0x1a743eb8bb50e16) (w 0x2ec44d64bb789be 0x1d925e2c0d71787 0x2f7639d8bcb9046 0xec45efc1e105d9)) (q (w 0x2437a86f70f4a 0x1384031806b0242 0x1dec3ea81370262 0x272a37ac5270e6a) (w 0x1dee0ed81e10b8a 0x2f625f0c52b0b25 0x1e641c88be386ea 0x2f9626f87d70e16))) (q (q (w 0x1e6205cc56f0171 0xd645f24be7962a 0x86c59f88bb17cb 0x7541d089e91292) (w 0x4c25f4c52900b6 0x2fa25f5c4df031a 0x73c1764be98d3a 0x2fa65ab8be897db)) (q (w 0x86c59f8be51155 0x14a402d81d50742 0x2fa45ab8937134e 0x2cfa5e2c0d7178a) (w 0x2cfe45581d50436 0x2e5451f81e11341 0x217c59d88aa947f 0xd442b18487118a)))) (q (q (q (w 0x164c2cc819900de 0x4c409b8397072a 0x1c2c39b87990fe6 0xafc5b18aa7147e) (w 0xe8410b821b1236 0x16c10581d5079e 0x1b8c4d489a70b9e 0x2cec45d4a3f8d3a)) (q (w 0x158c24383db10de 0x16644c4806f06a2 0x2d8c09b83970b26 0x1cdc3cc87f3057e) (w 0x85c10d870b125a 0x2e426f88d50fae 0x28fc4d78bb513d2 0x82c0ea83cf0742))) (q (q (w 0x11ba51fc6b700b6 0x108c14b856b091a 0x1e443e080b50706 0x6d437d86ff15be) (w 0x284c43786f90dfa 0x484037834706ea 0x4c409b8397072a 0x16341e787370f32)) (q (w 0xafc4b8890d13ce 0x17144e64b3b91aa 0xe9c17681db03c2 0x1c2c3be87d709c2) (w 0x1f243f08a071676 0x24b45b186f50e2a 0x24344b888bb042e 0x1adc2e7820b176a)))))) (q (q (q (q (q (w 0x28fc28e85270a56 0x138237ac69d079e 0x1dac37b87a50762 0xde41be834f04a2) (w 0x1f545dd8395072e 0x1ac15f875f0f2e 0x12d40ab84308def 0x2ccc0da8b370316)) (q (w 0x1f5641787388ebf 0x2cee0988b378f36 0xdfc08f8b95872a 0x74051875f118a) (w 0x4aa3afc9a701ce 0x1c3439c8131032a 0x123423785970fea 0x1f0421185710c8e))) (q (q (w 0x1bf437d86ff0e5a 0x1f243af8a130df2 0x1bc42f86f70e2a 0x23b44d283a100c6) (w 0x2d8c4bb82bf12a6 0xb7c1a14195879e 0x1b1c218826102ae 0x23142e18b2b17b6)) (q (w 0xdd41bf81db1342 0x1d941ca82271776 0x1cec386870f0f36 0x2a9c0ca81370e72) (w 0x246c5998b63057e 0x26a445582170436 0x147437a89a7135e 0x28fc28d852b0a4e)))) (q (q (q (w 0x82c0ea83cf0742 0x65637185cf00b6 0x24dc237c69d1291 0x2b445a7801c8deb) (w 0x1bee34e88ba8def 0x7541d083190dee 0x2f140ca86f500b6 0x273237bc4cb01ae)) (q (w 0x2f540ed81fd176e 0x2f641c2826106d6 0x235410b821b125a 0x14ac05c869d13d2) (w 0x82c0ea83cf0dee 0x2f140ca86f50d6e 0x1e6205cc4cb01ae 0xafc1ca86f79732))) (q (q (w 0x85c5ec891b06ea 0x2e44d481950dea 0x14ac5e286e301ae 0x2e44d38b3f0996) (w 0x16c1d081950dea 0x2e626580d7178a 0x26a406bc69d13dd 0x26bc50388d4832b)) (q (w 0x1bfe0f08a408dfb 0x22ea05cc0b90d49 0xa041b8472d9596 0x125c5e88b8c8e73) (w 0x1f2634e88d48ebf 0x2672503c69d1259 0x7845b34a138d3a 0x2b4634e898a947f))))) (q (q (q (q (w 0x24645b1897507be 0x267410583cf042e 0x2e435286e3132e 0x29744bb4b2b8996) (w 0x26a448d8b63154e 0x7541e783a1134e 0x29762e7805b0416 0x25da59fc2171552)) (q (w 0x2d3e4d4891b16c6 0x1b8c2b1856d167d 0x1d45dc8ba296cf 0x17bc5d68596971b) (w 0x2de45c68927092e 0x10c427383a7077e 0x1a4c30786af0d92 0x2d3c23c84f5046a))) (q (q (w 0xf3c1d0869d167e 0x1b8c05c85cf0416 0x132c3528b2b16ce 0x13d63558305042e) (w 0x1abc3648a490861 0x2b9657286c98d26 0x13d41ef869d14b9 0x1a9459586e3042e)) (q (w 0x20dc3a844f58996 0x1c2c3be82ea8ea3 0x273401d8ae294bb 0xecc55c801d09de) (w 0x2b941a884d10ab2 0x2af418288bb0d92 0x2d8c4c483db0d56 0x25244f48217125a)))) (q (q (q (w 0xf3c1d084f5176a 0x173c02d820b03aa 0x2cac35286b70996 0x281c48d44f595d6) (w 0x2b961e285c48d93 0x2b1a595c4971635 0xd4c35e4ac783b6 0x2d3e15f8b5e967f)) (q (w 0x2d8a5b3c0b91425 0x263a5bcc975079e 0x19fc5c08487147e 0x28fe4ba83cf0742) (w 0x2e060f085f70455 0x263c18483051705 0x20f438587611702 0x82c0ea86110d7a))) (q (q (w 0xc2610d835300ea 0x1d8c5c08ac7044d 0xabc1cb879b0e1a 0x265c1a98309147e) (w 0x82c1d0807516f2 0x24d426585cf0ba2 0xf9427a899b15d6 0x2d9c4c583df12ea)) (q (w 0x85c48c43098172 0x26b2184c0b90612 0x2af41f54a3f8d3a 0x2af602d81d50742) (w 0x382563c1530311 0xdd451d4b678152 0x2af41ef8a6c96f3 0x29e653c82ea94db))))))) (q (q (q (q (q (q (w 0xb440704b838e7a 0x2e8e1e284ee971b 0x261c5b18a3f1769 0x132c10583cf07b6) (w 0x28fe27a82171256 0x2b8a5b1c69d1769 0xe5c4e5879915e6 0xd445b182bf1572)) (q (w 0x28fc53683eb1172 0x173c02d83a1135a 0x85c49589e50612 0xefc4e54a3f89ea) (w 0x1d941788b810ef6 0x10c4385870f0efa 0x4dc57a87370e76 0x22e418283510d26))) (q (q (w 0x261c53686ab00ea 0x28fc1ef83e5099a 0x82c1d089e51256 0x85c18484f50b9e) (w 0x2f745c0470f8996 0xefc03a88af026e 0x146c29884e7113e 0x2bd4536843116b6)) (q (w 0x13e434985630c1e 0x133411a86ab060a 0x82c1d083df07ca 0x85c18480b90b9e) (w 0x1d9638783530996 0x162623c85110b11 0x2af437dc6fb1155 0x6c444c477b8c1e)))) (q (q (q (w 0x1d400e8a0501d6 0x22ac453889f007a 0xf3c1d08a1909d2 0x22f2502c05b03aa) (w 0x664068822310ae 0xe441cb859905e2 0x1fcc3bf8131026e 0x1c2c38687370f32)) (q (w 0x1afc5ad883d1082 0xd4c2c6851b0ac2 0x1dfc50284e68eff 0x162434486ab060e) (w 0x11f421684250b1a 0x1c3c3b2877b07b6 0x132c27a8309042e 0x76c2e289a08b13))) (q (q (w 0x1df43b182e91702 0x1e643cd870b0e1a 0x231403a837f0722 0x173c1058aa71236) (w 0x1f8437e869d06a6 0x19fa385c217079e 0x20ec1cb82af1622 0x1c2c38a870d8f2e)) (q (w 0x1c2e23883530ba2 0x21ba386c3530e19 0xdd415e81af036a 0x170238ac391072e) (w 0x1d8c5c089cd1622 0x1e6c41f882f107a 0x1dee03a83530f32 0x1c5445d853116c9))))) (q (q (q (q (w 0xe5c157867f0c22 0x262437e80750ef6 0x1f841a9820b125a 0x6ba37ec70d1096) (w 0x1c2c42f88ab036a 0x11f423c82bd1562 0x13d437784cb07ca 0x1a7448d870f0b1a)) (q (w 0xd4c1c8839706ea 0x163427a86ef0dfa 0x11c423e83e507b6 0x173c2e884cb08f2) (w 0x246a385c70f079e 0x1d45c0470d8d3a 0x1c3434e89771342 0x1d8c35e86110b82))) (q (q (w 0x1e6c41f882f107a 0x1bbc37e870b0f32 0x17442e783cf0416 0x11c423c84f50b1a) (w 0x132c1ed83e508fa 0x24b237ec70f06a6 0x2622385c91b0ada 0x1c361ed8aa70ada)) (q (w 0x1d41ff822505d1 0x1e8c3c2870b0e1a 0x19fc30886c5108e 0xe5c2c982af0dde) (w 0xf3c3cc87b30fe6 0x11c427a858d0ba2 0x1c3c1a984cb07ca 0xd4c58a86fd074e)))) (q (q (q (w 0xb8434942258e1e 0x1d9c5c0470b89a2 0x2dca386c07516f6 0x280c4148121024e) (w 0x2684211856d0f82 0x273447a89591386 0x2622386c0750e1a 0xf6c55387158d3a)) (q (w 0x1d9c38686c88ecf 0x1c2c00e83c5003e 0x14c4296851f0b12 0x1c3c37e83a7044a) (w 0xe841e781d50416 0x117418485cf00b6 0x3ca112c4cb07ca 0x1b2607e858982a6))) (q (q (w 0xf9457582250de9 0x1ff2112c6a5042e 0x158c4fd46fd96d2 0xc7448884f900ea) (w 0x16c1d083eb099a 0x250453688a10a62 0x1aac11a8765128e 0x13d426583a107d6)) (q (w 0x89435280b915d6 0x252205cc05b0612 0x184436042358ada 0x21644a184c10cfe) (w 0xe5c15782bd057e 0x1fe43fd879f108a 0x14c41ac82350b26 0x25044888a6d1142)))))) (q (q (q (q (q (w 0x89457585d1126e 0x2e4355831d07be 0x1e0c17542358612 0x1bec55882348997) (w 0x2e411283df14da 0x1a744f442258612 0x2e41ef8225134e 0x2e438789468173)) (q (w 0x2e627a8aeb0d4a 0x2b22112ca370b31 0xc7c3554235825a 0x268205cc0b90613) (w 0x1b064e684f58d3a 0x38c06d844d0989 0x1bee0ab8188889b 0x14ac386ca831595))) (q (q (w 0x1d9630986ba8e1f 0x1a4a3b3c3230d55 0x1f7219fc341067e 0x28a43f6434194f2) (w 0xdca3bdc5790846 0xa8c064477d866a 0x1f061a084de8eff 0x2b6a3eec2bd072d)) (q (w 0xc8435547e186a6 0x1fb611a86aa8643 0x184c1a98aab0d79 0x20ee18c86a68ff3) (w 0xe5a41ec5810b49 0x8b43b1882f0f36 0xd4c4c480750bfa 0x27bc4fa892d057e)))) (q (q (q (w 0x18dc10147638416 0x104c2e085c50062 0x2a7a31bc4b1076a 0x267427087d7107e) (w 0x18dc58383a70772 0xafc3f089cd0ec6 0x173c0ea820b125a 0xb9437489ef13d2)) (q (w 0x26fc37289f506a6 0x173e10b86a50172 0x18de2e284510b85 0x173c3b1c309112d) (w 0x1f5e23885a48b9f 0x173c3f0caeb1291 0x215e59d83968b9f 0xe5a502c4cd09d5))) (q (q (w 0x14dc5574a1986b2 0x184c1d58b009453 0x29b630986bc947f 0x5761c2815d0361) (w 0x211c3d1878505d9 0x29e615180ca8f0b 0x8b4541cbdd026d 0x8b254fc0750bfa)) (q (w 0x2af62fe8aaf80ea 0x1a9a56dc53709bd 0x9541c446a78dd2 0x16bc2eb4af384a6) (w 0x2cee2bf84f69623 0x8c616c823117a9 0x9440f687510ed5 0x134c2bd84f683db))))) (q (q (q (q (w 0x2d8e26a84fa8ea3 0x2d9603a806f10b5 0x1f343d3c8390f4d 0xb6c10382fa96e7) (w 0x4344b54bad84aa 0x16c1874bb781f6 0x2f4623d865e978b 0x295a5f2c27d031d)) (q (w 0x17525f4c64b0c9a 0x20bc40f4bef8b5e 0x2fce029814497e3 0x1b0a5fac35f05dd) (w 0x20bc40046c3948a 0x20be54085b89003 0x2916255857f0b55 0x2a062bd85450b4d))) (q (q (w 0x2fd25fbc3cf0bb5 0x208c4014bf98f02 0x514017814097f7 0x1ed65f887b497fb) (w 0xc32156c0c10559 0x200c5a84bff86ea 0x7841d58bf91046 0x2fe61d3845a9007)) (q (w 0x1042600c1550685 0x17a44be4c038132 0x189c36b4c058bfe 0x29ce14d8a72980f) (w 0x13aa604c0550bad 0xcc2e24c0b8216 0x303e34782fa981b 0x22608c49b0805)))) (q (q (q (w 0x1cc20147078e0e 0x305610e830e9827 0x305e4f782c110dd 0x38a60cc0c1035d) (w 0xcc41c44c1b8176 0x307e10082fe983b 0xb644fe82a1061d 0xe4e3cc83929843)) (q (w 0x308e3588c2104c1 0x30764fe8c211839 0xbfa612c3e30821 0x2fc44164b6196c2) (w 0x2fc63208666905b 0x309e15f82bd10d1 0x1e82614c61316b9 0xa8c0d747a18f46))) (q (q (w 0x19b2615c3870622 0x130c0724c2d8936 0x30c601b818e985f 0xbf46108b3d1839) (w 0x30c2424b3d85b2 0x30ce25e8410983b 0x30d6029805701b5 0x170261bc54f09d1)) (q (w 0x174a61cc629076a 0x1e8c3a74c3b8b5e 0x30f634c8a648e9f 0xe5261fc3e31865) (w 0x2c843d44c41952e 0xe523d4c3b10846 0x17ec4c14b218f42 0x1a1c2e34c438bfe))))))))) (q (q (q (q (q (q (q (q (w 0x311e53386d8988b 0x312601b827d040d 0x1dfa53cc05714f1 0x74c624477f80ae) (w 0x183e30786b49893 0x196a330c60b0cc1 0xe841f7465b8c16 0x1976305865c87df)) (q (w 0x16c21f6c3a107d9 0xe841f545b1874a 0x13661d184d887d7 0xf1a1e6c39f0799) (w 0xe7c1e443c7873e 0xf2e1cf83ca8793 0x197a10fc1d5043d 0x182431d465f8c16))) (q (q (w 0x18f6304863c8c77 0x80a103c1d3040d 0x74c104420383a6 0x1ad60e98a728413) (w 0x1892539c60b17a1 0x181431146258c0a 0x188630286208c47 0xec2107c1d1041d)) (q (w 0xe741eb43b18736 0xf561ce83d487af 0x194a1d7c39b075d 0x181c32846538c0e) (w 0x7ae0e781ea8ca3 0x1aaa118c3190461 0xe7c5504bd1863a 0x2c263048b089543)))) (q (q (q (w 0x285a5d6c25f1759 0x181c5f44a17885e 0x2d0643f8b4097d3 0x22381c7030011) (w 0x1c0400446f98df2 0x1c063b582508013 0x9423b5c76d04a1 0x1e1c19742518ee2)) (q (w 0x1db63de8422865f 0x108a3b8c7bf0845 0x1f1421147878f86 0x108e3e384228f7b) (w 0xcba3a6c84b0e99 0x208c394432f907e 0x1cf63fd873c8e53 0x1caa3a5c7a30e95))) (q (q (w 0x20dc3c7472b8f46 0x1e8e41b87ea8f1f 0x1db2380c8370e01 0x20e4407476d906e) (w 0x1be641c86f88f7f 0x1dc23b5c8390ed5 0x20a43a947719072 0x1d6641487588ea7)) (q (w 0x20223d7c8290f5d 0x205c3e747c39052 0x2640b80088f8b 0x1e1a128c81704a1) (w 0x1fbc38c4787902e 0x1c7e3f7871e8e33 0x1ec2392c7ef0e49 0x1fbc3e847b18fde))))) (q (q (q (q (w 0x1f3e3f787e68f8f 0x1ef2381c7ef0e05 0x1e543a247bd8fde 0x1d763ca875c8e8b) (w 0x1e3238dc7950e35 0x1e54390478d8f2a 0x10ae215801c8e43 0x721d1c3a30039)) (q (w 0x237c00e439f873e 0x1f464b1801c8f2b 0x721ccc3990039 0xe9400e43a18742) (w 0x109e213801c874b 0x72217c42f0039 0x256c00e47e7922a 0x1fbe4a6801c8fd7))) (q (q (w 0x723fdc9510039 0x25cc00e480992de 0x205e4b3801c901f 0x72411c9550039) (w 0x21fc00e482992be 0x20e64ab801c906f 0x7241fc9310039 0x6c218401d914a)) (q (w 0x212e47184308037 0x10c2008c0110861 0x23fc4254017802e 0x16c60ec85b08863) (w 0x1f420e6c1cd0f29 0x23841cc479591fa 0xe960ec83a48733 0x1faa3e8c8d90fcd)))) (q (q (q (w 0x239c3f747e791ee 0x1fbe47587fa8fd7 0x203a3fdc90b1011 0x240c40b4809921e) (w 0x205e4778822901f 0x20da411c8fb1051 0x23cc41c482990ee 0x20e646e883e906f)) (q (w 0xc4200ec89d0039 0x10a450b483f969a 0x21fe43b8b409097 0x30fa44ec1e105d1) (w 0x17d44bd48a58102 0xee420948df8bfe 0x2272471c4bd11c3 0x6c4b548ff94ea))) (q (q (w 0x24564f08011002e 0x1af2498c35115c1 0x784309894d9456 0x18ec14086d892a3) (w 0xb5e14d82d692ab 0x30b24abca970721 0x295a4adc2c30c26 0x16f4302826b087e)) (q (w 0xeac4c4443f8b76 0x7d417f495f939a 0x27342f689ee92c7 0x26242f989cc92cf) (w 0xd4c1ac88a08be7 0x25564aa86d492df 0x29b24b9c4ab0b45 0x146c2c94a179416)))))) (q (q (q (q (q (w 0x2d061d384ec9457 0xf3c1ef8b8f1309 0x30b601d82fa969b 0xe5a5d6cbad05b6) (w 0x100a614c2bf1852 0x6342724c3f892e 0x100a626c1371897 0x124c5d54b939726)) (q (w 0x9e453346158c2a 0x199a627c6dd0db2 0x1a544ce4c518c7e 0xb6c5d682fc98a7) (w 0x315602f80e4975b 0x8840ed8c49045e 0x3166629899898af 0x316e24684930845))) (q (q (w 0x13ea62ec68b0db5 0x15a42c94c5f8d12 0xd841c185210ad3 0x1dac62d87890f22) (w 0x318619487750e02 0x318e30b81df0b75 0xe5a597cb2f0cd5 0x181c3334c65857e)) (q (w 0x73c1144c678c0a 0x1abc1a14c6983a2 0x2454130815305ba 0x2ec06180c112d6) (w 0x38c05180ab0152 0x31ae4f0890701ca 0x1abc2c284d315dd 0x12a425a891495df)))) (q (q (q (w 0x17c03a8c6b130a 0x31be39f882698db 0x54c16e84d501e5 0x1f44b54c7181f6) (w 0x125c63589850112 0x199a635cc71090e 0x209c5974c73904e 0x243974b2f8ffa)) (q (w 0x2f4404472f8256 0x243c16d82dd04c2 0x2fc00b4c7593d2 0x3ec36d88090d5e) (w 0x18ec63a83010302 0x38c05180ab0152 0x2fe4f48c5701ca 0x315e3de88110c49))) (q (q (w 0x165c29385710845 0x20c263acc5b0b32 0x241463486a31796 0x319c41686a298ef) (w 0x17c44e4482d93be 0x159c2c94c798bf6 0x2a5263ec51d18f7 0x31fe2cc866d0a36)) (q (w 0x4c2640c51d0ad1 0x2e6c2c94c83823e 0x321e34b820e990b 0x1ac0318c8316e9) (w 0x1cfc6408ba516d2 0x1382644c493091a 0x146c26f4c8b8736 0xc4a647cc4f191b))))) (q (q (q (q (w 0xdd405f8c8f0532 0x23541ca81b505b2 0x243c4f4886f1176 0x32245b4805f0d2a) (w 0x121c24e8c8b1596 0x28d441086f118fe 0x20c43d08769145a 0x20b441a882b1066)) (q (w 0x198c2c686a318ee 0x1b6205fcc5918f2 0x146c623482d8d62 0x1b7c4ea85930436) (w 0x31cc4f089070c82 0x31d43ba82630c2e 0x277c48287fd18fa 0x31f463a461792d2))) (q (q (w 0x31ce5168aca988f 0x311c3c487f306c2 0x8a40ef87750e02 0x185c3d08769072e) (w 0xde41be83130416 0x241435b82e506ea 0x185e16c896913be 0xc4c6358299191d)) (q (w 0xb644f08907036a 0x2eda623c49d10d6 0x76c2ed8301043a 0x18fc4ea85bb169a) (w 0x184434386670d36 0xb6451586dd0db2 0x245406180e09457 0x1b6436b855f04f2)))) (q (q (q (w 0x27525dbc0a9036a 0x13fc635c69b07be 0xe1c1308bb70d12 0x23445778c47070a) (w 0x22dc51585630aea 0x12744c2886b1596 0x28d463f8487092e 0x28b44ff8af91042)) (q (w 0x1e643cd879d0f3e 0x1bc44f98617072a 0x278448386630b1a 0x9443c546179356) (w 0x149c30a4a2b86c2 0x2ede3ea81368c2b 0x316405f86171391 0x148463d40bf98f2))) (q (q (w 0x164c2b184f88c2f 0x28d426684e90a36 0x78c1d74c479066 0x1dd262cc5b90b76) (w 0x27c0b5832906fa 0xd541cb4c758e42 0x1c1c09880e918ea 0x1e845b4806b00c6)) (q (w 0x1da4634874b0e7e 0x316c249849d106a 0x319c4198a350c2e 0xe5435188311042) (w 0x13a230bc8350f42 0x31de2ae8c758222 0x1a5445d4c7b899a 0x185e30b86a29913))))))) (q (q (q (q (q (q (w 0xf7c1f08287043d 0xd5427d831318c2 0xe541cb82d906ea 0x31ec64486171312) (w 0x16343788c7f092e 0x1adc331822105ca 0x31a44198a350f42 0x208463388350ed2)) (q (w 0x133463c86a31062 0x9c45154617817e 0x44c542839898c3 0x76c16c830101fe) (w 0x25645c7894b0b7a 0x133430b839d0736 0x1ee441589ff017e 0xe6663c86a31066))) (q (q (w 0xe6430bc695135d 0x32261ee840a8733 0x2922647c44f1229 0x161c48a4c918ab2) (w 0x234462d850109f2 0xd541be837f0eea 0x1e841cb83950652 0x324e4b489df120a)) (q (w 0x13ea64ac11309d1 0x13344f085b1169a 0x24541ec84fa969b 0x1eec5a686930d5e) (w 0x31dc64888b71926 0xb642668497130a 0x161c2c28914969b 0x2bda649c4f918ef)))) (q (q (q (w 0x15d42cb87fd0f42 0x13346488c92992f 0x1ff44138c7e9927 0x324c4c2807516d2) (w 0x2d3464b88d10de2 0x198c63c858d13e6 0x2fe1cc80bf1356 0x19b21ccc69b13a9)) (q (w 0x125c201822f0b6e 0x1e841cb45b780ea 0x31e45a6c6a3106a 0x13ea63fc0bf068a) (w 0x266426689f318d6 0x31e42db89851596 0x2c3457c88211392 0x1e643cd879d145a))) (q (q (w 0x31fc4d588b7072e 0x2fe05f834506da 0x31fe03a83ab0805 0x27a400880171011) (w 0x28c04480e49933 0x306e03e8c1a9937 0x4da64ec4930b31 0x48c09a4c5598aa)) (q (w 0xafc05f4c9f80c6 0x328630985b8817f 0x328e1cd895912da 0x278a652c5290b31) (w 0x165a653c6050d7a 0x316c211866b08d6 0x318c1b04ca998ce 0x137c28e8ca90f1a))))) (q (q (q (q (w 0xca4565861505ca 0x1e844e58397072a 0x328c4198a35145a 0x208441a882b13fe) (w 0x1d9230ac6a31062 0x137a3c6c5291416 0x28b430a8c638a52 0x32a230ac6a31056)) (q (w 0xa5c3ba86bb0a3e 0x199c1a583570926 0x184c1cb83950cda 0x319c30a899b131e) (w 0x1da43d082bf18d2 0x20cc51a8a0b106a 0x27fc65188311042 0x31e405f86a31056))) (q (q (w 0x32a634b89d68c2b 0x4444574cab87be 0x32b628d853109d2 0x1fea655ccab09ed) (w 0x13a407f8113150a 0x32ac2b185930a36 0x1da44e585b7130e 0x20cc51a87b9106a)) (q (w 0x133435188311042 0x16fc03583ae9957 0x1e9462c4caf845e 0x124c35d851f0eda) (w 0x184c2db866d091a 0x1ee44158a0b13fe 0x319c41a87691066 0x16de35188311042)))) (q (q (q (w 0x1a8a658c58709f9 0x311e4578111188e 0x311c3518b171055 0xafc65584db0b6e) (w 0x20ac4ff8ca30c2a 0x32b463c80bf0d46 0x133415f8cab0b6e 0x27fc651861509b6)) (q (w 0x31e405f86a31056 0xafc3c685b68c2b 0x328c30a89a1135a 0x31e4351882b13fe) (w 0x306c4b545b7817e 0x1d944f846159936 0xe5436f89f28f1b 0x208451a86670b26))) (q (q (w 0x211c42188450f42 0x31e44f886130f1a 0xafc05f85b71392 0x2c5e2668c748f1b) (w 0x14a42988999116e 0x27c43c68c1b8a36 0x2fe05f85b71356 0x16de3518b991055)) (q (w 0xc02111c223026d 0x134115478d85b2 0x1da439f8063026a 0x1db44068622809b) (w 0x18141358439188f 0x311e3028c4698eb 0x128464dc76d0f95 0x1f343d38c589947)))))) (q (q (q (q (q (w 0xf7c27b47a78942 0x32b613586229957 0x12843e687bf0f4e 0x230c1c382ac8f4f) (w 0x264413086570436 0x21744cb88eb132a 0x10e42dc42ad9552 0x20ac4ff87a7086a)) (q (w 0x118415e83f10d46 0x164c2cc85b7017e 0x1e9e3518833146a 0x2624475c075026d) (w 0x1a5435188350e7e 0x1a544fa47a78f4e 0x32d630286ba9967 0x32de0e881cf0455))) (q (q (w 0x187c133c2670d89 0xeb61d68b289973 0x1dcc1d587c70941 0x32d435f834b09ba) (w 0xd2c35f4b2988c2 0x243459485989977 0x282c65c8a2d0562 0x20ac1d68833146a)) (q (w 0x1aea594c2bd0d46 0x23ac2504cbd8c3a 0x20d439f87730f8e 0x166465e8461196a) (w 0x282c65d8833146a 0x128265fc6a31056 0x1d41d78b7396e6 0x140e78cb70b7a)))) (q (q (q (w 0x20d43b482b1197e 0x166465e84611972 0x27fc5058833146a 0x2ca415e86a31056) (w 0x164c3d380bf0d2a 0x163518833146a 0xeba3d3c06b026d 0x53c0ce4b29886a)) (q (w 0x32e603a822a996f 0x32fe20e84190941 0x16ec1248443188d 0x110c2df4249887e) (w 0x1dd4409443f887a 0x33063028cad188f 0x330e145828d033d 0x174a662c4430b71))) (q (q (w 0x13342764cc787be 0xe44195819c9993 0x327c5ba876f06ee 0x20d439f82228657) (w 0x140c12442238d46 0x20d439f81308493 0x32b42dd4ccb8d46 0x10fc25087cd0f7e)) (q (w 0x1032124c2490b2e 0x276443783df0982 0x1efe1d389ef1312 0xd240b54ccd89c2) (w 0x1f3c04f8ccd0a7a 0x330440988110e42 0x1efc2df416b995a 0x1a5c0b5c43f02d6))))) (q (q (q (q (w 0x1d2c2b9872f01d2 0x20ac4ff8a2d106a 0x1cba409c41d0d46 0x3a40b54cad8656) (w 0x165c2328697195a 0x92420e841f1026 0xadc09b805f00ea 0x1d2c3a7873f0f42)) (q (w 0x1344198a35145a 0x1a8c41589ff106a 0x1e9c15e82b11996 0x1a5400280bf0446) (w 0x25c435188350e7e 0x10020b5c695121a 0x18142dd424980ea 0x32b61bc83909027))) (q (q (w 0x228e4a78b171145 0x2d0626681111681 0x73c474889b0b7a 0xab61b482ac9983) (w 0x1e321b4caa91151 0x1a12667c369055a 0x165c24389ef0dda 0x11942cb4cd18ac6)) (q (w 0x1cbc21185730656 0x6d442e4cd38e0e 0x31240c78cc91186 0xab61b482ad199e) (w 0xe7a624c05b09f9 0x333c1568cd5807e 0xb641898c4903aa 0x44408687ee855b)))) (q (q (q (w 0xdd41898c49055a 0xda4193834b0722 0x1ae42df42ad85b2 0x1e941c183af0722) (w 0x204c3b587010f22 0x163466882ac864f 0x1af430886970d6e 0x39c08f83270696)) (q (w 0x14b405f822119a6 0x1d3c39f87a10a3e 0x20cc4518a351416 0x146c29485311982) (w 0x13441589ff1026 0x1e9c47586a3106a 0xab635188350e7e 0xc9e1a583770721))) (q (q (w 0x20d439f82ad0261 0xaf415882b70d46 0x5ac1118695055e 0xa3465b4005800a) (w 0x88e34a89cc82d7 0xab639f8063026d 0x1f9a002c0050445 0xda6008801b002e)) (q (w 0xe0a133c26b04cd 0x31621d7c5710332 0x1e441d785970912 0x295c380876b0f4a) (w 0x20cc51a882b13fe 0xe54194876918d2 0x1a8c41a87a1072e 0x2674088878c875f)))))))) (q (q (q (q (q (q (q (w 0xa4411481db1176 0x1da41d78c5986fa 0x1e841ca8397068a 0x1cfc09886a3106a) (w 0x20d43d0839706ae 0x2d042dc43af8d46 0x1ae41d789931166 0x146c296851f0a62)) (q (w 0x1e841cb882b13fe 0x321a1d7c6a3106a 0x1d6c0ef8229009a 0x31a43c887930ed6) (w 0x1a541c1404d8ed2 0xe5c194804d0d73 0x1a8c41a87a1072a 0x83c3ae87aa809b))) (q (q (w 0x1ac117475b995e 0x228c1d7479183c6 0x1c0a1d7c51b0a62 0x1d6a3d5c7731906) (w 0x8bc21f869700ea 0x1eac0ef82710452 0x27fc39f804d193e 0xe541948c691056)) (q (w 0x1da43c887a1072e 0x139a026c6a3106a 0x16e4266843f874e 0x290a3adc6051326) (w 0x27644c487ab899a 0x8b403a8697133a 0xe543b4837d0522 0x2d0635188350f42)))) (q (q (q (w 0x16e41aa8c470c45 0x1341cd84171146 0x146c1d7875b1682 0x1da4634882b13fe) (w 0x1e841cb83950652 0x16ea026c6a3106a 0x27fc51581df04e2 0x1da41948c691056)) (q (w 0x14ac29486a3106a 0x4c408f86b8875f 0x1e24156878f0e22 0xb941d7824b06c2) (w 0x1e441948c690e7e 0x14a435188350ed2 0x1bc666424b8a56 0x2da434b805f00ea))) (q (q (w 0x28b4645824b06fa 0x1e841cb83951056 0x1402686a3106a 0x1cf4098404d817e) (w 0x4dc5ee822e8497 0xebe3dc8832855b 0x1a8a2ddc1d319a9 0x158c27e4623952e)) (q (w 0x1a8c5b488348d73 0x1daa3c7c0750eb7 0x32ec1a2835718b2 0x31a43d08b4d072a) (w 0x282c65a88350ed2 0x1f3400286a31056 0x20ac5058cbd0942 0x28d42cc859308c2))))) (q (q (q (q (w 0x2fc02686a31066 0x1f341ac8b4c8f9b 0xe523e6c06f000a 0x1d43e648a386f6) (w 0x10d45b947cd8eb6 0xa446304a979652 0x27fc11488130b7e 0x20d43b48c691056)) (q (w 0xdf451548138652 0x32fc25085790836 0x1e243c587a30f8a 0x31a440981df06c2) (w 0xca423088350ed2 0x128439087d28af3 0x1282390c43b013e 0x1d0c3e28009082e))) (q (q (w 0x5b4074850702a2 0x15e41aa81310e42 0x2da4031806f152e 0xb945a683950652) (w 0x31a43a5873f0f42 0x118441a87690f22 0x20cc51a85990b26 0x66409844178d46)) (q (w 0x20d439f87a1072a 0x1405f84170d46 0x1a8c4198a350b26 0x1cfc47587cd009a) (w 0x16e220bc6a3106a 0x113c2b045078c0a 0x1342db457989d6 0xf94242404d882e)))) (q (q (q (w 0x161c06184af0caa 0x1c8600d83a0882f 0x82c114826d03d9 0xb645b4831300d6) (w 0xdd419489cd06fa 0x20d43d08769072a 0x141728b4d0d46 0x1602688f51386)) (q (w 0x1942026c4390d75 0x17d411141ed9036 0x1a5c4d14005800a 0x8a61a58cac8447) (w 0xca615882b70ee5 0xe541ab837d14ad 0x195c10d85d48f17 0x1600286168f47))) (q (q (w 0x6c0088017102d 0x2bec20147c5934e 0x1a6c32847cd8b2e 0x1e5c50d87d38dc2) (w 0x1460d89aa9027 0x31c40da8614934f 0x2e4257dc8d1152f 0x18540d682d10596)) (q (w 0x1bc43584c1036a 0x241c4688b6918e2 0xe541ba89ab13c2 0x1e841cb8359116e) (w 0x1e4c1c14b298ffa 0x6b41688b908707 0x278448381b50c2a 0x2d0600289f28f27)))))) (q (q (q (q (q (w 0xeb45b9c22914ad 0x2e463fe87f30f42 0x328c30e84351601 0x2aa44cc8b910b32) (w 0x18764b489df120a 0x1ff41d487a116e5 0x159c2b885991726 0x32ec56a82289603)) (q (w 0x1d42488b0096e7 0xac415b861d14ae 0x25a44ef8905057a 0x159c2b8856316e6) (w 0xe5456e822c9603 0x328c03787d89723 0xd5c1be861c9727 0xeb43cc8397072a))) (q (q (w 0x16644cc8b93092a 0x277c4c28b291552 0x15c42b189eb12d2 0x26ac2ba8b010ace) (w 0x187603a8bd6875b 0xe5a5c9cbb70f35 0x12445c9878b8f16 0x2c041d680750c3a)) (q (w 0x277c48285710ace 0xeb65b989ab12d2 0x11a426082491309 0x18fc328868108c6) (w 0x1dd4370881b0d36 0xaf4158838b10d6 0x27ac4ef8905055e 0x4340c2424986ae)))) (q (q (q (w 0x37405d81a512d6 0x13040da8c770156 0x1bc4c2886b1652 0x2da4638805f00ea) (w 0x9241ca837f11a2 0x2be445b86bb0c22 0xd643d08a0b1436 0x1fcc3f887f5068a)) (q (w 0xeb42c98b5b0ffa 0x269c5a086ed16e6 0x2fc4f589ab0b1a 0x61600289c90d6e) (w 0x1e343cc83451629 0xca4018802f0f16 0x12cc1db87bd081a 0x87448a896b0866))) (q (q (w 0x134c2e985d70caa 0x159c27f868d09aa 0x158c4f98b730ae2 0xf7c4b489df120a) (w 0x130443541a59836 0x92615782bd0d0a 0x103463b844f031d 0x13040518793036a)) (q (w 0x17c037810d10d6 0x86c10e822712d6 0x234463883130416 0x9241ca837506fe) (w 0xd6430885b5116e 0x1afc37686bb068a 0x1e843b48a0b13e6 0x6942c987fd0fe6))))) (q (q (q (q (w 0xf7c35b858d05b2 0x261460d85e113aa 0x26ac0c289c90bee 0x61600280bf13d6) (w 0x13ac28983d9191d 0x3fc0798b6309d2 0xb6427c8a8512d6 0x13fa0d2c4cd1442)) (q (w 0xf3c4cc8249899a 0x2da43dd840118fe 0x1d44e485f70b1e 0x16621c5c563130a) (w 0x2e4c1c843ad95fa 0x31ec45b834908d3 0xeb42488a5706f2 0x241426684ff079e))) (q (q (w 0x27242fb896913be 0xeb615b82b100ea 0xeac27e83cf1671 0x1dca2dac9851332) (w 0xe5c1bc837d06aa 0x22dc340cb93072a 0x187424887bd18f6 0x159c1c585b5075a)) (q (w 0x24142b189f30ae2 0x6144f8896913be 0x261403a89c90bee 0xe421c5c0051356) (w 0xde429e83491026 0x1db452b88150fc6 0x31ec45b43ad8ee2 0x12241d685b58a42)))) (q (q (q (w 0x1bf42cb43ad886e 0x241426d83ad0c3b 0xadc4f8896913be 0x261403a89f30562) (w 0x2da440385b8875b 0xeac3e6848918ea 0x25a41d689990a3a 0x261403a89c90bee)) (q (w 0x1f8c340853c875b 0x16d403a876d0f7a 0x25a44ef890509b6 0x9c42df45b593e2) (w 0xe5c1bc836103be 0x1e245db879b072a 0x14ac28e83ab0eda 0x10dc24485b51332))) (q (q (w 0x2da43fe88070b2e 0x25a44ef82e5075a 0x261403a89c90bee 0xde43e9427193e6) (w 0xd863b88a57102a 0x26ac1c5827113f5 0x261403a8185017e 0xe141304271800a)) (q (w 0x185416882cb0f26 0x278448384c1036a 0x9bc00380a08717 0xe5c06a80d306fa) (w 0x2edc3cd8727072a 0xe2c435806f057a 0x1db445b871d18e2 0x277c2c785270a56))))))) (q (q (q (w 0x159c2b8856312d2 0x15d44688c931332 0x31c41c5400793e2 0x3a421d816c8143) (w 0x4c42cc872f1946 0x28b439f874b0fe6 0x28445b84df0fbe 0x1ac031806f10d6)) (q (w 0x26ac4b489df120a 0x5b646883f113d6 0x27c464987d91331 0x324c4cc800702da) (w 0x15c42b3857511a2 0x27c44f589ab0ac6 0xcac23686e0800f 0x1cfc3d0837f1906))) (q (q (w 0x1fc450d87fd0e9e 0xabc57d82b70562 0x22dc4b489df120a 0x9be53386da82db) (w 0x31b4316838b8596 0x2bbc0da826318ee 0xdf44688a2b0142 0xe5c1ba837f06f2)) (q (w 0x1ff43d0816d072a 0x277c482890705ca 0x21ac260806b13c2 0x27c445b836d00de) (w 0x1e843a7832a875b 0x1ac64186e110a2 0x11b61bf82b70562 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,614087174935532993782779027481),(3,2765566021717161281773840655455568965732212761),(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(38,1711436584052203597),(73,905311496300560529),(80,41210956479757236734509675115107721336),(92,1121523314164293729),(95,614087174935496964985760063513),(107,16107044951),(174,999901932284960910),(175,837758051981418645),(181,389329884951174371177439045442866040242194),(182,17728055697209627438962136765999629281190176248113752195670020),(185,544759509646406076895413289100),(194,614087174935551008181288509465),(198,2793753),(202,16107880560),(203,112713432350856),(210,9150553451591300980856),(230,80273342496803),(245,10773348923201055662084),(246,15053047628335000698926),(253,828761848849604741),(257,810742502202318980),(258,18858287172),(259,1026915284316102788),(260,1026919682362613892),(263,1324114368627269638),(271,1035923583082487942),(273,126458199482454),(274,176478126571600),(276,175930384293947),(280,136901815607429),(282,136901614051380),(292,122060220833990),(293,28789907478),(296,14794766160564486242338),(302,138555311251631),(307,1711436584051941421),(311,626468995135826804000127549602),(312,614087175636779484561384218649),(342,3837138962656105013256),(363,1080968925809049744),(371,279256165802967076),(388,2039961),(400,16711590041),(403,175930249535519),(404,14905446625006944854050),(405,1961808328493556098218262814658686733748954581699464904708),(407,1878035133500973082),(412,22818627669),(415,124258908332187),(416,22884614197),(432,4259615214973086965939501976721855833262358562),(433,8633927506343123763357),(436,8634103167071704154212),(449,14757962747159198941214),(453,42041724011790873353716181608504246417),(457,228702579818544),(460,136354877923448),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(470,17728055716666233517471559550909762549261284610270600353751049),(471,3088713),(472,11953940561512800755716),(483,954875284611965060),(484,1026932878649892996),(485,1026937276696404100),(486,1026937276964839556),(490,12027736546106405347334),(491,12027736550504854511622),(501,963883583378350214),(502,1035941177416278150),(503,1035945575865442438),(523,8892371093253319286929),(529,15053020595190753755202),(531,923326993851793540),(533,932334193106534532),(535,986377388634980484),(536,119860593524899),(543,120960574963781),(550,4868332964281059952614886513688712),(564,34088887197704),(566,25577694900352763386000971789142835208472494194697),(567,12080308276),(613,28723085365),(620,981902380739747986),(634,125358687903844),(643,1603340298196131908),(692,1585320401323122719),(700,623989487800172860193413234836),(708,7748434239113395339411),(728,128658297356515),(731,66527433556053),(733,108312969494662),(743,1121523314164293758),(761,1026930674659958889),(775,138555311210682),(779,14362288214),(782,436900846270357512),(784,13429734148748914294828),(785,21542936680),(786,13429788191944442740780),(795,125909249663140),(797,1080994217999302828),(798,1135039063399170220),(808,13503521126143398363182),(809,13503584176538181550126),(813,131957436235982),(814,131957436235950),(815,131957436039342),(816,131407076245678),(851,136905372737720),(858,1053947328648847525),(860,14430027871),(864,15302574180),(865,1535796199658586172),(868,7859258829189223260307),(869,1711436584387575837),(890,14362771508),(891,21542699093),(892,14499438098204019703812),(893,66499000599473590939918484),(894,23689633800),(895,229254952820777),(896,14352044302795457003554),(897,14942159955973048942596),(898,3318039),(899,15089733908562725355524),(900,945855437886095507),(901,137454121820307),(902,436899747094724637),(903,53332018855965),(904,14351864145614343290884),(905,3547445),(906,13422485576),(908,3318025),(909,3350793),(911,3318029),(912,579421832443704368047410167940),(913,210562987049040),(914,3318031),(916,3481873),(917,3547409),(918,1531309643669446741),(919,212945635287622766310694371332),(920,1153060608666992819),(921,3350807),(924,1067457028019355804),(926,3514649),(927,3547417),(930,3350811),(931,2531613),(932,3514653),(933,3547421),(934,3383583),(935,3547423),(936,123709756727494),(937,3252517),(940,3252519),(941,66527433007112),(942,3350823),(943,34155733495842075683659784),(945,16711139352),(946,1711436585461653596),(947,16711491737),(948,3547433),(949,14499618255385133416482),(950,14352044320389790793794),(951,14610298719827390726178),(952,14499618272979467206722),(953,14905446625006743552034),(954,15089914065743839068194),(957,2555846082063747991168796903096350),(958,1135011022027194523),(959,113260906021007),(962,25568911396),(963,14794766178158820032578),(967,544992734415757337),(968,89464348029139843910148101),(970,80273342496875),(976,3547457),(977,132506655146159),(979,153934379556869),(980,2150183033198643116711202311913476),(981,127008023158985),(983,3252551),(984,3318087),(986,3023177),(987,18858344533),(988,3514697),(990,14942340130748496445506),(991,532355325019664381411561349136),(992,50583239622709),(993,3252585),(994,981902380337037398),(995,3318097),(996,10603913246),(998,31435650401713008532815880),(999,3318109),(1000,756685010740740136),(1002,3449113),(1003,8302034753246746697888),(1004,50583239335944),(1006,175925887311889),(1008,16711139380),(1011,1026900988382969956),(1013,900800198816596040),(1014,16711360564),(1015,954843394345042004),(1020,68727060865077),(1021,1134987379439861884),(1023,1139534965237235890),(1024,3449189),(1025,37782658488106155097006109),(1028,80273342496894),(1031,1080944183911415920),(1035,963850593599782998),(1040,3481969),(1041,1035908187637710950),(1044,684627416702812184),(1046,1153060607593251003),(1047,1535786853541388356),(1051,1008886589873487968),(1052,810728206269186100),(1053,17181909173),(1054,8302025743298779676831),(1055,1053969319149895852),(1060,3137857),(1061,77380587593326035388244168),(1067,32988570263574),(1087,9187163169526385188888),(1102,1387164214594281513),(1105,175925082054687),(1106,8892371098750474723463),(1135,1026930674324283433),(1136,1031441426616492168),(1137,8892362091552025682056),(1141,153936527171609),(1151,1878056573977665577),(1162,1117012568181407864),(1176,3557163037),(1190,563009331076177956),(1192,4612194980714644938793),(1194,77380587633869427754893516),(1195,25300549692),(1197,111225787599528250736975889),(1199,1026930674659663941),(1201,6789217068525546537093),(1203,1080989263351193705),(1205,1116972980930379896),(1207,98966516506685),(1209,9445818456959444811983),(1216,454892702174224392),(1275,626473226892776360600414953525),(1276,2892057),(1277,436900847075663880),(1278,12752191669),(1279,3416421),(1280,3023205),(1281,3468379737509561810952),(1282,118211795779732),(1283,11275001896),(1284,3383639),(1285,3416445),(1286,3121505),(1287,4612172460519766851664),(1288,563009333559541852),(1289,14227791956),(1290,130857387319462),(1291,1878069771674361916),(1292,175930249445405),(1293,3383679),(1294,123709488226505),(1295,959382182840926341),(1296,959382182841196677),(1297,20669964317),(1298,8744567407048492089396),(1299,21542379556),(1300,68725181423645),(1301,2515281252579394438835855339831324),(1302,3416405),(1303,187473242865756),(1304,127008761233577),(1305,1040455773166575782),(1306,3514721),(1307,2892097),(1308,176478126587984),(1309,4161241141),(1310,1873550777609060432),(1311,4612194980716792684617),(1312,27984830500),(1313,127008023134409),(1314,9445818456958974943392),(1315,123709488251039),(1316,990909030104408265),(1317,122060220735623),(1318,20737130544),(1319,176475643224100),(1320,990909029768831124),(1321,9445872508951536042172),(1322,689132665060360244),(1323,2150158270771006118241827568320546),(1324,101167016517767),(1325,846777897163399315),(1326,27984887861),(1327,7933005284632488460420),(1328,120960709206164),(1329,12752191635),(1330,16643981399),(1332,21476401200),(1333,1139527817807241364),(1334,1711436585461653564),(1335,9150310226421875671070),(1336,23689936944),(1337,131957435981998),(1338,3416373),(1339,9445872508949925167261),(1340,113260906135695),(1341,2793781),(1342,22884556836),(1343,46733808017444),(1344,9445746396066401747101),(1345,19931537416),(1346,118211594494087),(1347,1139511872942481556),(1348,104465954103465),(1349,2531609),(1350,436899747094724676),(1351,3514709),(1352,76473782476094676546322593),(1353,101166412488840),(1354,1153060607593250925),(1355,41210429102440988712827072640768417912),(1356,123709488152735),(1357,14161477798),(1358,9445872500154973159629),(1359,4169292949822187552793),(1360,77379886544987041975279776),(1361,9224371956933029240979),(1362,1507491),(1363,1040445326731427912),(1364,14899929301),(1365,25568968757),(1366,68725651243061),(1367,89464347903039054343880729),(1368,68725986730013),(1369,169882935853116),(1370,563000534983155748),(1371,32988905996324),(1372,508962287257034793),(1373,1017935026519163058),(1374,89464679944432381115809817),(1375,959379434061930644),(1376,21542436917),(1377,68725651185700),(1378,21476286524),(1379,66497856775239681491239059),(1380,136901613223960),(1381,186923486978077),(1382,9482765988852080984242),(1383,175925417607197),(1384,117661972291668),(1385,4169401049959085973529),(1386,3121473),(1387,68725651259452),(1388,7379454324941129851014),(1389,186925366026269),(1390,2629929),(1391,67707742001203571661725838),(1392,4026966064),(1393,1031448573777617060),(1394,1031448573777313925),(1395,1017933926738911410),(1396,563003283292323869),(1397,2039989),(1398,10201260056),(1399,1139531116677685405),(1400,209463475404880),(1401,12819210398),(1402,138003407888597),(1403,175930383663135),(1404,3449161),(1405,41210429102440988712827071540451278878),(1407,31435650401713008532832264),(1409,5608458756888971116553),(1410,71333560125763488272449669),(1411,76171182126845240645615812),(1412,76171182140342292813521032),(1413,9335106447525834768546),(1414,3449129),(1415,117657945759768),(1416,127008962560166),(1417,235851754487888),(1418,229256563753020),(1419,990910129817165981),(1420,194072191664188),(1421,563003285909930044),(1422,623994323983116211369488777349),(1423,169333179719716),(1424,29058646064),(1425,101167217803412),(1426,208915598639157),(1427,1139536614974398660),(1429,4612194978517769330748),(1430,2924873),(1431,1069618581506773910340428619824),(1432,106397278614312723568787504),(1433,9335106447525364908189),(1434,13134550210372348321833),(1435,2629913),(1437,1013428127752904902),(1438,1053943480022483092),(1439,208915598770229),(1441,137454121795771),(1442,124259512541371),(1443,563000536661000252),(1444,89464348029142593159110694),(1445,89464680070535919931039782),(1446,66527433293872),(1447,563012083076472873),(1448,13134536684180303421481),(1449,20670554165),(1450,68725651447861),(1451,68725986992181),(1452,1585329197751697481),(1453,563003286044246076),(1454,176480005750844),(1455,68726724927536),(1456,828761849185280148),(1457,14430027923),(1458,900799093062967305),(1459,62870636653085369849487502),(1460,29058342920),(1461,1585329197751713809),(1462,1531279404817883209),(1463,8449626689443103211605),(1464,68726725288021),(1466,14647012050793696116740),(1467,8389361717),(1468,12818284597),(1469,99135643779503741924089881),(1470,8191210155471317229725),(1471,117659824807988),(1472,89464237222577360865640456),(1473,18858082357),(1474,1711436584052170821),(1475,8412616116498780954676),(1476,154487894016080),(1477,103366442524836),(1478,72845455256526777146785932),(1479,99136086609449551411879961),(1480,3837202016899514548232),(1481,21542150152),(1482,34088081891350),(1483,6641584539998488272936),(1484,27985150037),(1485,23690182741),(1486,508960090381525065),(1487,99136086640987943144570948),(1488,8855464037675323433001),(1489,1031445275242299525),(1490,14610298737421724516418),(1491,1445724207111176252),(1492,3023201),(1493,34156139369260889183748144),(1494,8412562077158187901096),(1495,34155881083315910609543238),(1496,16912449623),(1497,99136086627470547662479430),(1498,1157562001888608368),(1499,28253036552),(1500,22079021064),(1501,10920981453922841731110),(1502,75566055071195379098968221),(1503,18791604249),(1504,186923755413577),(1505,16913186940),(1506,109413756452999),(1507,16980582641),(1508,18858024996),(1509,3481897),(1510,3481929),(1511,2695449),(1512,2039977),(1513,229261395591253),(1514,136901815607460),(1515,436899746758729736),(1516,16711663797),(1517,1139536614974136484),(1519,169331569106985),(1520,1585320401457291293),(1521,16711589951),(1522,66497856833789775383339156),(1523,176480005619772),(1524,2576140873485644109582156943425570),(1525,50583239335958),(1526,20669964323),(1527,130857387729062),(1528,111225861386506744800010288),(1529,828754151395762311),(1530,1387177408263913501),(1531,1071983720075149383),(1532,8707854109071897624645),(1533,3481957),(1534,101165808427141),(1535,12349489215),(1536,75564874335441879278280861),(1537,515043812170821170972993831044),(1538,1035937873579024425),(1539,9445872513900143747260),(1540,1040455769877717127),(1541,959382182505652377),(1542,1031448570488758405),(1543,1022420481855627428),(1544,99136086640974748669059080),(1545,99135754491495030840434705),(1546,127005942497415),(1547,1080943083862237225),(1548,8191210148874247463057),(1550,71939277558301698171330705),(1551,8449437547608159715461),(1552,12349513903),(1553,76473819410093777517641890),(1554,1040445876621869191),(1555,131951059410985),(1556,563012082606768169),(1557,999900284091367583),(1558,6936804533563976491141),(1559,72846082459336082153635976),(1560,66497856797758229383905413),(1561,1085491218744918152),(1562,6494006103054195196039),(1563,1139534415078768788),(1564,1085493419445952713),(1565,130857387729094),(1566,2031703),(1567,99136086640987943144554504),(1568,25300549680),(1569,1080973869852729385),(1570,1130533264211607716),(1572,122060220457095),(1573,154487558414404),(1574,414377899525873672),(1575,633901773306272447823716139170),(1576,13577880060690827116592),(1577,14228070484),(1578,84632482011280210482266137),(1579,2515288693821595319438654726225964),(1581,123314603042287727034376258),(1582,1139540462862303411),(1583,16846086342),(1585,186925366124629),(1586,175929444237353),(1587,1657386792460812336),(1588,1333122667527872547),(1589,9150553444994096554104),(1590,1551071082903259888737418970335720977511855695181927096329),(1591,3023129),(1592,968373436358566035),(1593,229254684647453),(1595,9150589481488032718968),(1596,1117018059497611305),(1598,1585336894333083733),(1599,812120101569144593535388164121),(1600,1585320401255964703),(1601,153933708468243),(1602,53332622934101),(1604,7674777890300112208007),(1605,22817710147),(1606,22818824277),(1608,1139527817807634633),(1609,76473708644076886600966264),(1610,990909030104211589),(1611,572010484359102495),(1612,981897982155833470),(1613,12433582936723997425730),(1614,1585329197751697485),(1615,1261030437732687879),(1616,13134644792564009181252),(1617,2271892346101135253292025345753104),(1618,1585335794821406800),(1619,208924121587772),(1620,138553901154425),(1621,1040453574143393993),(1624,118211393142943),(1625,16912449657),(1626,208915598762076),(1628,89464347903035205851840537),(1629,208915598639163),(1633,10551960975468025602070),(1634,13134550210374026240068),(1635,1071983720075550921),(1636,990910129817288852),(1637,66527433007126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cd42daca1b0dc1 0xabc57d837f08da 0x21ac4b489df120a 0x2124370446d80de) (w 0xb441c545bf872a 0x6d463b8c6d0c5a 0xdfc46880a115de 0x21ac4f0890706ea)) (q (w 0x16fa050c36d00de 0x165c231846508da 0x1bc43584c1075a 0x266429588b70142) (w 0xe2e4f8851b034a 0xe5415882b706c1 0x1ff43f887a11436 0x2841c58ca30b2e))) (q (q (w 0x1474293852b116e 0x25a44ef89050a36 0x26641f889f113d6 0x2452050c06f034a) (w 0x32121c5c55f0a96 0x6144f980070142 0x9c40d28999017e 0x1e9a050c0051356)) (q (w 0x1ff40b683ad8e7e 0xcaa0b6c2bd10d6 0x1cfc3a787a71906 0xdfc37088510f42) (w 0x118c2328a9711a2 0x21ac260816d0b2e 0xabc15e82b1056e 0x22dc4b489df120a)))) (q (q (q (w 0x82c0ef822682db 0xde41be83131456 0x1da41ca839706ea 0x1ac436d432b8f42) (w 0x313c33c826e88db 0x234454b82d10596 0x123c2df886b06fe 0x1ff42cb848708c6)) (q (w 0x22dc1b6816d0656 0x241c172851b0a56 0x27c44f089df120a 0x27ec0d2899905b2) (w 0x328c391836082db 0x9be15e82b1056e 0x82c0ef8a83044d 0xde41be83130eea))) (q (q (w 0x1e6c1ca842306ea 0x1474293826f176e 0xb644b489df120a 0x2664050816d13f6) (w 0x27cc4e48007034a 0x26ac05f89eb030a 0x1613883f1000a 0x32aa003cc7709f9)) (q (w 0xf7c20840a1899a 0x129c2598914817f 0x183c19b8bac82db 0x13ac22783c8830b) (w 0x2bac00241a589d2 0x234c2ba89f4800b 0x2e2c118820684df 0x2e4c1ca42718632))))) (q (q (q (q (w 0xd8634d89cc8657 0x327c64187a716e9 0x19e61d383fe8c2b 0xf22340c0170b75) (w 0x13ac22787278022 0xd6456b478989d2 0x2d741c8478b8a62 0x15c42b387bc8f1b)) (q (w 0x15c42b38ba48f27 0x195455385d88fa7 0x27a400d8c988fc7 0x16d62da87f09027) (w 0x29da40aca370b25 0x2e82424c6e306da 0x14a42c949a78bfa 0x28de1e784fe9457))) (q (q (w 0x299e27f868d0bad 0x72541c3e909f5 0x1c8254bc1110226 0x203a390c3d907c2) (w 0x2a9e4ee801b002e 0x288257dc0ff0741 0xedc2094afd899a 0xe5a594c4b51603)) (q (w 0x186e1ab861b174e 0x13f259ccad5072d 0x161c27b4b4187be 0x1f42084b7387b2) (w 0x2a5e07f8a969743 0x1042594c0891651 0x16c25d3c07d0982 0xcc20445b18c1a)))) (q (q (q (w 0xf342044bad8822 0x2f7607f84ea879b 0x22c260dc69b1339 0x30b417e4c478d36) (w 0xedc25a840a985b 0x1a6c4e04c598112 0x31b6285860e98c3 0x63a63ac4d50745)) (q (w 0x3040704c7b8156 0x268a647c2cb190f 0x2ec06d4c998d36 0x32ae1bf85be993f) (w 0x11d432f4cad8aea 0xfec2338596995f 0xacc4514cb78912 0x32f622883c89147))) (q (q (w 0x165a65fc2b9072d 0x173c2ea4cc18ae6 0x333619e860e8b9f 0x81a667ca351065) (w 0x12642cb4cd18772 0x335625285aa99a7 0x6b40d582a70191 0xa9e37286a8835b)) (q (w 0xd422b81810165 0xd606e80e304ee 0x2a42059c3df16c5 0x1b9c36a41818b3a) (w 0x115e2a784ee84ef 0x2d1a548c6270da9 0x20843354b478756 0x336654784e299af)))))) (q (q (q (q (q (w 0x172266dc05507d9 0x14c6044cdd8c22 0x337e31485c89813 0x1652670c6290d09) (w 0xd7c5ad4a0d941a 0x333c2cb4ce38a62 0x339e5168ada99cb 0x16c15285d1043d)) (q (w 0x33ae042814699d3 0xe8a676ca9b09f5 0x12745d54cef8102 0xf3c57f4cf18586) (w 0x11e41f64cf389f6 0x1e40dc814499eb 0x33e632086e099ef 0x33ee3358ba90b31))) (q (q (w 0xec2668c3bb19a1 0x1b121d8c7110f4a 0x2d8410347a595e2 0x1b6a578c2ff040f) (w 0x3240d74b618c6a 0x18ac0fe85c28193 0x174c05c85d499fb 0x34062b7859699ff)) (q (w 0x33aa681c5af0b85 0x16bc2e04d058202 0x342626684fa9a0f 0x13ba685c0fb0fa1) (w 0x8745884cd199a2 0x343e2d78cfe9a1b 0x139a688c3df0811 0xee42734d13899a)))) (q (q (q (w 0x30460388c109a2b 0x1a1268bc54f0db9 0x4346854d19897a 0xd5c13383969a17) (w 0x346e28184de84cf 0x1e0a68ec5af0d25 0xd4c4a8424b8496 0x139c01e84e89a3f)) (q (w 0x348e62581309a43 0x132a692c52b09c9 0x12f42d14cd999b2 0x43c1dd84ee9a4f) (w 0xe742fc8b9e9a53 0x130c2d44d2b8736 0x14dc56b4d2d8dce 0xf6c2e94d2f86b2))) (q (q (w 0x1f5e2bf87d69a63 0x1692699c0af02e5 0xffa69ac57f094a 0x17fc1ff4d37875e) (w 0x80a69cc39b073a 0xebc3514d3b84fe 0x1d42ff8d39075f 0x34f61dc84ea9a73)) (q (w 0xf3269fc3df081d 0x12f431683cd975a 0xb409f4d419a32 0x201a016c101031e) (w 0x11e427d4d438e26 0x1d1c0b74d4589f2 0x11e42c5474785d6 0x138a6a3c4f909f6))))) (q (q (q (q (w 0x113c27544e38a36 0x15e42744d4989d2 0x352e42386be8af3 0x13ba6a6c2bd0729) (w 0xe745cf4d4f8a9a 0xf9c27e439d8736 0x2d4e3898b529aa3 0x170a6a9c6e90d49)) (q (w 0xf1c2e24d558c4e 0x16e450086649aaf 0x35660db85a69403 0x356e313862d0791) (w 0x34ae69585f9075d 0x2d61ba80b5035d 0x29aa6aec4cd1921 0x35862668d5f820a))) (q (q (w 0x65a6b1c4a70825 0xf8c2074d6587c2 0x35a634484f89acf 0x16926b5c5811495) (w 0x8140984d6d8962 0xee427742058736 0x35be26884e88737 0x18f26b8c57f1aa1)) (q (w 0x134469e4d738506 0x35de046840a9aeb 0x19aa6bcc3df0bb1 0x18f26bdc2c30936) (w 0xafc3354d7d8502 0x36061a986c49aff 0x2982391c7230dc1 0x2ac0724d83820a)))) (q (q (q (w 0x4ca6c3c4bb1b0b 0xee42044133831a 0x102a6c4c3d9094e 0x362e27e808108e6) (w 0x344a6c6c10b14c1 0xdd41894d8f8772 0x364e26984f89b23 0x25a46cac69512e1)) (q (w 0x366634685c09b2f 0xc3a6cdc6290b81 0xb841874d9d85b2 0x171469d85c09b3f) (w 0x35d26d0c68d1a77 0x2040a24da381f2 0x369e0e081409b4b 0x365a6d4c6ab1b2d))) (q (q (w 0xc4a6d4cda9063e 0x121c2d44a6994d2 0x36b641586a29b57 0x139a6d7c69b12b9) (w 0x85c1874db18a9e 0x36d608582fe9b67 0x36de029805519d9 0x1b6a6dcc4290b15)) (q (w 0x1d641074dbb8a36 0x36fe13e82029b7b 0x56e26b815b01e5 0x2c8e18a81f71645) (w 0x34e66d48d3910f9 0x102a6e0c3530721 0x1a7c4e04dc38112 0x6c3f74dc59342))))))) (q (q (q (q (q (q (w 0x26564ca80170022 0x13f427c83e918e9 0x7dc16d82fa98eb 0xbee2948a1085b7) (w 0x9ec6e3c03f0405 0x1b5434385c30b82 0x3726371862714a6 0x28c26e5c31d0d59)) (q (w 0x12a460e4dcd8b5e 0xc6408882fe983b 0x2ccc2364dcf85b2 0x17e4351446d84c2) (w 0x5c00d88289ba3 0x58a414c88f0022 0x12c400b41638676 0x44553488f894a))) (q (q (w 0x58c0d54aa793ba 0x1b2e1af86ca9ba7 0xdca6eac54d1491 0x2c7a1b9c25304b6) (w 0x29c45b54dd7839e 0x1a744864a718586 0x14c41ac8b5a9bb3 0x1bc15e832a9bb7)) (q (w 0x37762ba85928657 0x32e60e781d11971 0x24124b1c11312c5 0x377e4868aeb0d2a) (w 0x241648286951219 0x4da486c21b17dd 0x1a4417f4bef80de 0x378e0fe8bda9bc3)))) (q (q (q (w 0x331a6f2c4cd1a79 0x11441e34de78b5e 0x37ae24c85989bd3 0x37b62ea847b07d5) (w 0x377c46d8a751bad 0x37c61dc84ec9bdf 0x32726f9c44b0b81 0x2fb446d4c9d8a4e)) (q (w 0x1c6c62d4bed9bbe 0xc7c153471b80ee 0x37de16f8c009beb 0x34626fcc3a71a0d) (w 0xc7c3544ac5958a 0xd4c2948d4a9a33 0x2fb448488f10e26 0x236c35286e30dd2))) (q (q (w 0x17ac65c4d4b9bbe 0x2a141f488e511f2 0x3f443a81cd1a12 0x146c5308d21020a) (w 0x2ba4423889b0d7e 0x375c6f787130ec2 0x1ba448488f106a6 0x23a426681cf0dc6)) (q (w 0x236c6ec88ed1a96 0x235a43ac6a51bbe 0x21d643a889b97a2 0x235e5e5878105d1) (w 0x2d8c20783bd0399 0x239447c83df1a1a 0x23d42fe85e500be 0xafc5dd8c69044e))))) (q (q (q (q (w 0x377c46d81cf03a2 0x21d44808dd911da 0x2ab20e6c7811796 0x73444d41cf8a52) (w 0xf1a0e6c90517da 0x12dc34241d1807e 0x29d46d642278c5a 0x16aa44dc2ed10eb)) (q (w 0x30da2d5c1c50986 0x36dc21348db899a 0x21f66d4887c91cb 0x212a22cc4591ae5) (w 0x17bc4ad484b8a8e 0x23b62fb8c7e91d3 0x21f2478c60518ad 0xaec30d4205840a))) (q (q (w 0x23d63738d408c37 0x45e08b800d0239 0x270208ec5330099 0x21aa47cc5e90bea) (w 0x25aa04ac929012a 0x108a480c9290106 0x1a02482c51d0a4e 0x2c0c44046818036)) (q (w 0x7a4176490996ca 0xec60e683b092b7 0x2042581c5b10d25 0x114436e47c78f8e) (w 0x2d9622781d09023 0x16f61768d430b79 0x2fb634c869f13a9 0x1b721b4c9c506d1)))) (q (q (q (w 0x46a62bc62f06d6 0x2bea634c0130016 0x2e1426e4afb8226 0x2e165058a2d0a66) (w 0x50263fc10719d5 0x81c6da4cb981ee 0x15bc4d742078216 0x15b446a4ceb8aea)) (q (w 0x1b6a675cceb118a 0x9ac4784d418aae 0x13f26a5c6650cd6 0xf7c3a84d7380aa) (w 0x36b61dd8dc29b53 0xe3a6e1c1bd0355 0x426ebc8470f42 0x13b26ecc4b9095a))) (q (q (w 0x10dc2c94ddf8d1a 0x7345f44def8b2e 0x1c460e6871097d3 0x1be2004c1cd0011) (w 0x73438346f9839a 0x2dd60e68b748e0f 0x1dca381c1cd0e05 0x7343ba4773839a)) (q (w 0x1dbe0e6876e8eeb 0x1daa380c1cd0e01 0x734128476b839a 0x1cbe0e6872e84a3) (w 0xca252bc1cd14ad 0x73430a4329839a 0x18562448a56839b 0x274a6fdc37f0721)))))) (q (q (q (q (q (w 0x372a6fec6470c96 0x4044b54dcb8dc6 0x1e1c3f24dff81ea 0x66c025819c9c03) (w 0x380e284858a8097 0xae665182b914ad 0xc3a05bc0b70339 0xdfc51d4e05942a)) (q (w 0x382618488889c0f 0x382e2d782170ba9 0x38364d081e11235 0x383e13f82730cfd) (w 0x1c5e03b87110e2d 0x2dd43b9874102d5 0x125c335416b8e06 0x159428e8c848e83))) (q (q (w 0x4400b88369c23 0x13e2709c9b70036 0x113c4084e1589aa 0x385e34586d49023) (w 0x386634a869713b1 0xa0e1418281031d 0x4fa70dc3171841 0xfb427e4d739ae6)) (q (w 0x7fc2e44e1d98ea 0x94c12d83709c3f 0x388e18a8b8a9c43 0x389610c83e90bad) (w 0x389e2b585651749 0x1692328c28f0ca1 0x13ba714c4550896 0x258a715c3bb0212)))) (q (q (q (w 0x82c5fb4963862a 0x175402d85d297ef 0x2e943d783d49c5b 0x1ebe1f484fe87ab) (w 0xf1a46bc8d7045d 0x371c2e04e2f807a 0x182412b8dc78b86 0x1a544f442578c1a)) (q (w 0x3ac1d0460993c2 0x310435149e1807a 0xb6418b82069883 0x38c62668db0840f) (w 0x153c719c4cd1a41 0x38de54d84f89c6b 0x1dd271cc2d90615 0x241471dc347069e))) (q (q (w 0x274634d89d09c7b 0x2e4255bc1e1156d 0x148c35d4e3f80ea 0x390603a822e8d77) (w 0x336e27d8cdb027d 0x206a721c05b09f5 0x16c1f6481b8eea 0x391e3228a569c8b)) (q (w 0x27a44e8ccff13a1 0x183430586e5136e 0x182c4e84e498d4a 0x2492305c9e90c1a) (w 0x25041a98951063a 0x39244f286ab15d6 0x182c4db86e913ba 0xc7412b460b8d4a))))) (q (q (q (q (w 0x1aac30589c515d6 0x16e459683fa84af 0x183640a83968c17 0xe5a138c34504e1) (w 0x2ff463a48159726 0x158c67949258376 0x1bf637e8b589283 0xfb24dbc7a1165d)) (q (w 0x76c2e349c580b2 0x77c15b822e93a3 0x128e64d84a293bb 0x1b2212bc2570c11) (w 0x1662304c4d105c2 0xea624883a9198a 0x1b403286f90ef1 0x1d420146c9858a))) (q (q (w 0x279625f85a48df3 0x316a4f4c2bf0cd9 0x2cb62c985970a3e 0x1c1e09081270e0d) (w 0x1662597c2bb071d 0x11ac3bd4c9b8a4e 0x33ce21b866c998b 0x39261be83790ee5)) (q (w 0x43c5d14e4b8f26 0x188e311838e9747 0x50a4abc9570d45 0xeac5a84e4d8212) (w 0x393e2478a5696a3 0x121c2054e519146 0x162617085889ca7 0x19aa72ac0590355)))) (q (q (q (w 0x14ea235c46b08c2 0x1af23c3c7870fca 0xa24107461f8c3e 0x8ba3f2c22b045e) (w 0x19944ed4e5780de 0xd3c0f382f09cb3 0x187e1ab861e9cb7 0x1a1272ec4bd0811)) (q (w 0xc5c5434e5f8c4e 0x36f43b74a878206 0x398634783129b7b 0x308a543ca871175) (w 0x8742eb4c2384ae 0x2a1e54388969cc7 0x39960ee834f05e1 0x229a733c0bb00b9))) (q (q (w 0xba2734c9790aae 0xdec3b7434d869a 0x1d741074e6b86ee 0x138421e83b08ebb) (w 0x110c67943b189be 0xdc6df4cf38f0e 0x11ac2818cf29b7f 0x7741ad82f099e7)) (q (w 0xd6e34385c083bb 0x341a736c6350405 0x39be49d893d144a 0x2a82130c25704c1) (w 0x95c58e4aa184ae 0x20fe12b883e963b 0xd8a599c2571665 0x95c583436384ae)))))))) (q (q (q (q (q (q (q (w 0x1ad612b86b4960f 0x2cf2585c2571615 0x95c0084b3d84ae 0x313e12b8c4e8023) (w 0x6a00bc257002d 0x95c3c4401b84ae 0x1c9e12b87268f13 0x223a390c2570e41)) (q (w 0x95c236488f84ae 0x376612b8dd888db 0x20e212bc2570d01 0xa446de46818022) (w 0x12c425288129ce3 0x6c00b88229ce7 0x5c3404e758022 0x74c17f46818036))) (q (q (w 0x6c3e84e7783ae 0x112c36a4e798022 0xd1c1a787729cf7 0x51e04881469cfb) (w 0x98273fc34f14ad 0x63c0c480a902aa 0xdec52b4e819666 0x388e0fb8e229d07)) (q (w 0xe161c3838504c1 0x4dc2cb805f1ca5 0x3a16225840c9ca7 0x21560e081c510a9) (w 0x22ea73cc0171cf1 0xb646d94e878a56 0xe9451888229b67 0x2a261c38a889463)))) (q (q (q (w 0x37366e68a731c15 0x2df61c28b7d04c1 0x7aa744c6490ccd 0xd7c361426d84da) (w 0x175a361cadb0a6e 0x29cc2ea4adb9bda 0x3a2e34f88229bdb 0x19aa746c69b1279)) (q (w 0x1a744044e8f9752 0x3a4e34f89d89d23 0x175274ac1f317b5 0x151448a4e978cae) (w 0x4ce09984e09d33 0x3a6e25684b91229 0x3a7637384c30b59 0x98274fc63504c1))) (q (q (w 0x2c2c16d8c0f17b6 0x91612082450532 0xa662e28de90b85 0x209a16dcb751c4d) (w 0x2a4c1224c0f8f42 0xf46f4424583ee 0x2faa549c5c50b86 0x155400d4de98a52)) (q (w 0x303c1ca4ea18a8a 0x19b423186669d47 0x9601284e09d4b 0x1002753c3c7160d) (w 0x155c6ac4ea9979a 0x3a662aa8e989ab3 0x3aae31483b50b91 0xfba744c2b51d11))))) (q (q (q (q (w 0x3ab6207841308e2 0x3372757c69d1399 0x172266ecb3f074e 0x2452758c1f9077a) (w 0x2f4461e4eb38962 0x3ade34e89be9d6b 0xe8275cc56f0b25 0x29ec5114ebb978a)) (q (w 0xbb275ecacb14f7 0x191c52b4ebf83b6 0x14cc2918a569d83 0x3b1624e85989d87) (w 0x28be565852b145d 0x2052565cb751cd5 0x3b260388ec78586 0xe1c1894ecb90d6))) (q (q (w 0x3b3e25b85ac9d9b 0x1f7a768c4b30d09 0x29d45114ed396d2 0x3b5e0ab81869dab) (w 0xc4276cc69d1d25 0x85c7058dcd0552 0xec401584e09c17 0xae53a8a2d05da)) (q (w 0xb6a1d8c2c30729 0x15b44f942db993a 0x150c2a989149db7 0x3b7e1bf8cf89dbb) (w 0x1a3c16f8e9704c1 0x1b52770c3850626 0xd6e31983b506b6 0x13cc2cb848d07a9)))) (q (q (q (w 0x1cd439f8a090ffa 0x26ca1eac1310d3e 0x49409844f39bea 0x19945d485969413) (w 0x3b8e1d58a7e8ccb 0x29f426f4ee583c2 0x2c42773c1e114fb 0x1d0256fc2ab15be)) (q (w 0x27e45f74ee99042 0x82c5884eeb96d6 0x1c4c5ef4eed879e 0x1372778c7df1ddf) (w 0x37e628d86cf1bf2 0x2b7a779c47f16f9 0x3bcc32f4adf8436 0x295a56fc38515be))) (q (q (w 0x39b42e24ef38c92 0x17bc4f54e6d8b82 0x8042e24ef59392 0x17244e44ef7877a) (w 0x3bee14f890c9df3 0x37277ecded0bad 0x12f472f4eff8186 0x4400b87ea9cbf)) (q (w 0x2a2c1784f018036 0x2c9e1da8b269517 0x2612781c6551025 0x19546984f058d4a) (w 0x37de6fb82609a63 0x3c1e6e382730b85 0x3c26357854b0db5 0x121c30883cf0c15)))))) (q (q (q (q (q (w 0x170c40881d09e17 0x1b8c60386870b82 0xe140d748118c4e 0x3c365e38c3c980f) (w 0x199a787c4a901b9 0x7844e64f11903a 0xafc5674a7d94fa 0x1e8477889c7115e)) (q (w 0x30c4094acf8fbe 0x9e40c580db02ae 0x18ee0da863b0152 0x39406e829d05a9) (w 0x18ec25a80ab0c72 0x2a477f429d836a 0x6d465782610cbe 0x38c25a88128c77))) (q (q (w 0x18ec155829f0cb2 0x1b6c34386b119fe 0x243c0da829d1e12 0x33ac09283d4853b) (w 0x279c4b884f111aa 0xa7c14e8e92853f 0x21bc53e851b0a4e 0xd1402f806300de)) (q (w 0x26247088ab9055a 0x1d8c0f085f1057e 0x1adc5da89cd137e 0xe1441f463b8dca) (w 0x369407a882294fb 0x369618f814117fa 0xab2778c7691775 0x1a7431d4eff80de)))) (q (q (q (w 0x2b3c39689be8c77 0x1b94786863b0d3a 0x1924760463b8d4a 0x2b3e47f83928e5b) (w 0xb6a31dc63b140d 0x48439f87f30f4e 0x2fac3ef8a2d024e 0x1ac474f42db89be)) (q (w 0xac39b8bee97d7 0x343c56f81b510de 0x25c44df85b309e2 0xae0908127121e) (w 0x4cc334845f0f51 0x403188211406 0x18fc09883d50e76 0x25c42d98d0f0056))) (q (q (w 0x28bc45d8e1113ce 0x184431a8e93137e 0x149c28d82bf0db6 0x1ea2015c9bf190a) (w 0x18c501813307a6 0x235414f81250002 0x670889e712e2 0x4963d387070261)) (q (w 0x11743ef89050e7e 0xe9c1da825709c2 0x1abc36385c10b86 0x149c000802b0d0e) (w 0x26244f38971190a 0x1b944df8ae1068a 0x16cc35b8bb5057e 0x18d41c28df68003))))) (q (q (q (q (w 0xa5c334402b8db6 0x1f6c3d08821072a 0x17041d384e10fbe 0xa1c01586870d8e) (w 0x149c2c7877511e2 0xb6c45d89050a36 0x41a8856b19d6 0x2b841a2834f068e)) (q (w 0x26fc2d984f11c22 0x279c4b8890f0dca 0x635b8bb5057e 0x1d8a099c6110cd1) (w 0x18ec78686a50002 0x18cc2af86d48003 0x6000892c853f 0x216dc7bd1c91))) (q (q (w 0x18c09a40018d3a 0x1a740008948826b 0xf4e03a861c8003 0x1b721eac44b12a9) (w 0x117e59986d917d6 0x1b5231dc33106e1 0x18444f443d587aa 0x1f6e10d8ecc8f53)) (q (w 0x2052501c3c71cd9 0x2c444ec481580ea 0x2a7c1e783d10416 0x30c21e8c2bf15a6) (w 0x17140d986d10202 0xe9c46a8d071cda 0x28d42708df91a02 0x35fc40e8825145a)))) (q (q (q (w 0x2ed42d78d0f0c7e 0x3a4c37289bf0d6e 0x3b944e683d1112e 0x125c38788bb0bfa) (w 0x1b944df86b7176a 0x39f21e8c6a50d3a 0xf44503470f856a 0x634e80011292)) (q (w 0x116a1e8c6431c8d 0xed42af84b50156 0x28e41cb4a2f8c66 0x59628981649473) (w 0x3c6078851509b1 0xd0a28acac1071d 0x3c616f8b4301e2 0x36ca1a1c2d912c5))) (q (q (w 0x178459a4963862a 0x89e373822695bf 0x39ba570c6e71cbd 0x16044924b358d6e) (w 0xf4630383d0924b 0x23d259ece771679 0x319c67948f595c2 0xae599802a95c3)) (q (w 0x1a92000caeb0001 0x17ac4e94beb8dca 0x2f440004c678bfa 0x1ac474a82608003) (w 0x4da679c02b0d0e 0x461e4d0180e2 0x36ce34583128003 0x2df26fbce490729))))))) (q (q (q (q (q (q (w 0x29a260cc3851832 0x12940084a698416 0xce42e04df98962 0x194e40d86528673) (w 0xec240dc05f0819 0x4fa708c49d044a 0x30c7874e47810a 0x39be32485be9cbf)) (q (w 0x1dd2305c3ab0c15 0xf1a73bc2bb056a 0x982749c405088e 0xe92416cb0b105a) (w 0x3a5600b801b0022 0x1a9274fc6870db1 0x1a744f98ec1976a 0x2602766c6630d6e))) (q (q (w 0x17dc49d4f0d80ea 0x45094f0f9222 0x23545e48a089e27 0x21bc45d855d053a) (w 0x3bfc1a2835100be 0xafc55c81e1055a 0xa764f789cd0be2 0x92e090824b05d9)) (q (w 0x28267248e6f0ee5 0xa725e4c347069e 0x1c3c5e4429d8d3a 0xa7614e8a069793) (w 0x1d841ca82911695 0x1c0c73e86ff0f32 0x92c156806300d6 0x78463c82bf1572)))) (q (q (q (w 0x25a449489c913d6 0x3c4c237829d13be 0x784156424b9d9a 0x27342f882bf00ea) (w 0x281c34e89ef1312 0x1cec31f8cd6853b 0xf3c09b820b0bb2 0x2b4c03a8497153e)) (q (w 0x24444998f0f057e 0x3b34125829d1286 0xa7637f87988497 0x2d2e2f886ff1e21) (w 0x335e5328beb1d6d 0x2664737cbeb1319 0x27ac5f589b89d6f 0x25e43728f049d9b))) (q (q (w 0x3c3e5f589389e0b 0x83a125c24b19ad 0x2eec1178047808e 0x1dac3ab8046841f) (w 0x335e1a3834f0522 0x2bb24aac6af12a9 0xec668424b8496 0x1704736827f0d9e)) (q (w 0x33461dc8ae30d4a 0x284e2d780011426 0x2a7a16dc48905b5 0x1c5415f8ad31dda) (w 0x1c565098bc701ae 0x284e2d78cd11d6d 0x171433cc3cf0cf1 0x82c0ed8bcd1622))))) (q (q (q (q (w 0x4dc54f82ad0e76 0xafc2fe80750b5e 0x284c7828bc71d9a 0x30f412580010e2a) (w 0x151c2ac8e788497 0x2bb41258a068e2b 0x281e74785968497 0x284e07e84d114d5)) (q (w 0x1dca73cc9f90261 0x125c30e471f8e3e 0xec2774e8f80ea 0x3b361e28ae51d6f) (w 0x3c1603a85ff0eb5 0x92a788c3470651 0x1b9c4df424b8d32 0xe4438783949e27))) (q (q (w 0x29f278ace490e1f 0x30c0d74a7d954a 0x3c662d78ae29e2f 0x92a128c2510705) (w 0x156448a424b9d6a 0xa6c13043838a8e 0x126c754873a8537 0x3922754cd0100e2)) (q (w 0x155c4544eb58576 0x3ad41cb48a98a9e 0x111c1e44eb58722 0x3ad41238e7c9e37) (w 0x3f441c4eb59e2a 0x2b1e07e8ac69e2b 0xe5a78ec0fd12d5 0x9961a782f104ca)))) (q (q (q (w 0xe7a696c1c31a59 0xefc21880170036 0xe8c2764f1f878a 0x5c00887270036) (w 0x125c67247278862 0x49c09a4ce59ba2 0x260c2f8897a824f 0x1ff42cb4135934e)) (q (w 0xe441bc8328934f 0x18e41304f21872e 0x37446678b589e47 0x3a060da8e809e4b) (w 0x3c9e24b82bf1471 0x1b6436a82df0e71 0xb5a39ccdb30626 0x2ec06e42d795e6))) (q (q (w 0x7b63ba81ec9e53 0xc4a795c3c91b61 0x366469e4f2d85c2 0x139a6ccc6270772) (w 0x7aa797c547099e 0x1c44c24027804e 0x2a2c09b4f3190d6 0xbc2799c3511517)) (q (w 0x1bc0974d439a86 0x153c6908f2a825f 0x3cd625285a29e57 0x8ba79bc1e11e65) (w 0xe8a484cc271212 0x17944be4f398862 0x20b2633cc671306 0x14bc2cc482d98ae)))))) (q (q (q (q (q (w 0xac41ca4c578922 0xb2c1304f3b86fa 0xafc2fd8b4c9e7b 0x3d0634d89b29e7f) (w 0x14f27a1c3dd081d 0xadc1cb4e019c02 0x76c2e44f4586aa 0x19b411783a70c22)) (q (w 0x304e16080731826 0x3d1e25a84a91025 0x26227a4c68d0b8d 0xe043704f4b8d2a) (w 0x18143038e588703 0x333e66786a29cb3 0x10327a6c68d164d 0x39f45a64f4f8772))) (q (q (w 0x3d4e2fc89889ea3 0x3d5622584470b81 0x3d4c4f74f57898a 0x27642f389889ea7) (w 0x3d6607581148bcf 0x3d6e0e981d915c5 0x3d7620980550811 0xe4252aca55112d)) (q (w 0x1a6c44b4f5f86a2 0x129c25980109ec3 0x27960e189e49ec7 0x395a7b2c2390825) (w 0x14456c4e578582 0x1b6a56cc0e501c2 0x8741894f6788a2 0x97c12d882c9ed3)))) (q (q (q (w 0x85c18a8e389ed7 0x3db634a89be9c73 0x1dda7b7c69b1259 0x26fa7b8c2c50e02) (w 0x3dd64d98f738d36 0x26227bbc69b13e5 0xd4455b4f798d36 0x1e7c5348abc9ef7)) (q (w 0xafc39d873d1796 0x3df618a823c94d3 0x39664ed84971cb1 0xc427bfc3530f19) (w 0x44c60f4e459c8a 0x4400d87949f03 0x2cfc49f4f83802e 0x3e1e1a9893e9f0b))) (q (q (w 0x277a7c4c69b139d 0x3e361848f8b8d2a 0x279a7c7c4cd14d5 0xeac2834f918d2a) (w 0x3e4e32a8c3a8a0f 0x1a6c4e783e509f9 0x248a7cac9a513ce 0x2be41d58b7b17a2)) (q (w 0x3e661ef8f889f2f 0xf3c7cb8f9b92fe 0x1a9c4ed4f979082 0x141c49185ef063a) (w 0xeac57c880116f6 0xd141188f868a0f 0x21042838f9a8463 0x278c1e78231194e))))) (q (q (q (q (w 0x8c41bf878c8a0f 0x13f2400c9e30c0a 0x3e5c7c245078a0e 0x312427e8e370632) (w 0x385430285070f2a 0x31d47c4450793c6 0x76c2e2484191fa 0x1c4c18c893f05e2)) (q (w 0x24fc59f8353108e 0x3e0c1e186ab0632 0x23345238d930d1a 0x141c4e188411002) (w 0x278c3028aa91326 0x279c7c6888d1f16 0x3e0a283cf95134a 0x3e0a400c5430aa6))) (q (q (w 0x13e46c986891cf6 0x3e444ef86e50b46 0x26947ca85071002 0x1bfc6e489c28a0f) (w 0x1b8415f884d13b6 0x248c49f837f0b7e 0x181c153831d0632 0x2006400869513be)) (q (w 0x20ec49f837f1efd 0x210640089e30c0a 0xb6452d8a590f29 0xd64118893f1166) (w 0xc746fd8b3f068a 0x213449187a11416 0x16fc37082bf10a2 0x181437489db06fe)))) (q (q (q (w 0x20044f188410c0e 0x16042bf88cd1f16 0x26944f385070ac6 0x141e15f8cac8463) (w 0x1e5634a8aeb13bd 0x3722400c37f0dc1 0x276c1f98a2d09c6 0x3a3c30e89e30e6e)) (q (w 0x1d430282fb026e 0x24fc4918ee51386 0x32346e443f393be 0x1cdc4ed84e3945a) (w 0x2d5c09b8a6913c6 0xfcc2b184ff0d22 0x34244c98ee51386 0x277c49f892300ea))) (q (q (w 0x278a1f9c9df17a2 0x137c28d85291b92 0x28b45e68b8f13b6 0x270c09b87370e76) (w 0x1d468489931dca 0x24fc1f98bd11246 0x138c39b43f393be 0x1d477281371386)) (q (w 0x264c4bf8dcb1246 0x37344e744e3927e 0x248c2f1831d1512 0x2be44108b8f1a96) (w 0x2ebc3fa87f71386 0x108420d841f16b2 0x276c24b89610c0e 0x18142f7860a8837))))))))) (q (q (q (q (q (q (q (q (w 0xc745448cf2883f 0x108456989228843 0x14ac459841f1386 0x276c24b841b0a36) (w 0x264c5ab89e309c6 0x158c2ba88cd1552 0xf3c4bf893f11fa 0x1d43af89da8837)) (q (w 0x276a20fc9231b92 0x1fd457c8b8f178e 0x248c20f851b0b26 0x3e2220fc3cf17a2) (w 0x139c07e839f07d2 0x22cc2668a611a42 0xbec298851b1326 0x107c4f182fb9422))) (q (q (w 0xbea20fc8fd0c0a 0x396217dc8fd0c0a 0x125c2f785971752 0xbec4f18bc713b6) (w 0x25fc20d841f1386 0xbee4ef897f07e6 0x379c27e847f1f05 0x23344e18aef145e)) (q (w 0x3bac6568b4b10ce 0x2f1c45989db057e 0x2d5c64289e30a56 0x1a6c4e787ab1326) (w 0x3e645e889230d72 0x24fc7c889df05f6 0x223411889b50f2a 0x181c4d289e71f1a)))) (q (q (q (w 0x38541f742318c0a 0xbc2168509085e 0x1024209856100aa 0x1a3433b8d3d09ce) (w 0x2b8c75585c903b2 0x15821f9c3b91e32 0x1a3426785c10c52 0x106e1dc8d3d09de)) (q (w 0x109425986611c1d 0x72c0d6441f84a6 0x14243308e0f0982 0x2bcc20f8561085a) (w 0x18ac683821f0626 0xb8407584e704a6 0x4546d082030026 0x106c1dc83f30076))) (q (q (w 0x2aa468e83ee8397 0x158421685090a16 0xe8426880ed09ce 0x1024209808f00aa) (w 0x106c1dc86770c52 0x13e21f9cf5b0dd2 0x12cc00d83ef0a12 0x4c207841308e2)) (q (w 0x1d9c27381150472 0x172434681f70d56 0xfcc7588d070b82 0xfce374841b0772) (w 0x1aac17c831f0395 0x1ba420d83b90b92 0x52c19741cb87e6 0x26f437489ec8297))))) (q (q (q (q (w 0xfce15f8f7a865f 0xfb220dc445013d 0x108627c84fb0b0e 0x111630985f10ccd) (w 0x10a4216884b098d 0x12f468a83d489c7 0x133c2a186af09c6 0x26aa271c99907ab)) (q (w 0x168c27180011b26 0x138e2a185a7037a 0x138a2f7cc0f0cd1 0x364c30b44e38d4a) (w 0x185a271c4e30d32 0x26aa302cd930002 0x18140008d930d4a 0x182e34c898a8c0b))) (q (q (w 0x169c0e283d587aa 0x364c30285430b46 0x14641b2815e8ebf 0x1a642678c37126e) (w 0x1b6462985430d5e 0x150c2d384e30d5e 0x14623b3c6051b26 0x133c61b8d211eb2)) (q (w 0x70c3b382e50c16 0x168c357875f07aa 0x364c30285430b4e 0x146419a815e87ab) (w 0x150c35784cf186e 0x57c352899882bf 0x169c35783d50db2 0x57e30284e30a86)))) (q (q (q (w 0x20cc3dc8a370801 0xf5634c8616866b 0x1a4a271c71f013d 0xc4a302c1d703b2) (w 0x449b460b80b6 0xf6427b471f926a 0x38d408a8c368ebf 0x15fc79a4767899a)) (q (w 0x21061d585b88f2b 0x9f62e1827d1b8d 0xe8a3afc57f0ebd 0x1d7c5258e15175a) (w 0x212e2bf84a507b2 0x3972433c57f19a9 0x44553839f0e42 0x2652446c0170036))) (q (q (w 0x176a459c7c50002 0x13da466c4f70d1a 0x5c1f648fd8d1a 0xe7c718492388e2) (w 0x265400b801b0862 0x57a4b0c4b91bb2 0x317c36a415f8af6 0x13ec287858a934b)) (q (w 0xee42e4450f89fa 0x284637886dc936b 0x28de78f854d09cd 0x328a52cc6911a91) (w 0x3ca52dc2b3056a 0x13da534c4d505c2 0x126c6094a898d22 0x2e3e1a88e0696f7)))))) (q (q (q (q (q (w 0x38124a8c35f12a1 0x94c10d883f0552 0x2ea61a98e06907f 0xe3a607c99d1186) (w 0x27441784c1386a6 0x7540ec85d693a3 0x23be47783df1893 0x2a96483831f1549)) (q (w 0x21da651cded1621 0x189c6814aa5954a 0x335634a890e994f 0x2b6a679c6951011) (w 0x2b6e0ec81d5002a 0x352e0ec81d30b85 0x13345548cf509f5 0x35b62aa8d6c99eb))) (q (q (w 0x2a926e6c49114ad 0x11f40d54aa599aa 0x183a0d6c4fd035a 0x74c31b4af595ea) (w 0x3a8c3a0463783b2 0x7540eb83128e83 0x2a5c1804ded86ea 0x10b43074a9791ba)) (q (w 0x335666a896a9c0b 0x243a71bc6971045 0xab273dc8230d36 0x198c77e4e8f857e) (w 0x76612c81d903aa 0x39212cc57f09f9 0x3a8e1e38453088e 0xd141a98359152d)))) (q (q (q (w 0x75e0e9801503ae 0x3c00c81d91cf5 0x15042d341d9802a 0x1a644b54a978af6) (w 0x3ac616183969cf7 0x2c5a5e9cbd30b8d 0x1a544b54b178aa2 0x3d66679896a9e6b)) (q (w 0x385c36e87db1665 0x3e0e1d084fa9eff 0x3e1e0ec8f858746 0x175c2e982a50cbd) (w 0x3e1c34c87c49f13 0x76421784270856 0x2c1c68f87e69f17 0xe9433188b30ff6))) (q (q (w 0x109c2158f87073e 0x1d927c6c1d9085e 0x2c1c3f381e10f0a 0x109c1d286630d6e) (w 0xe7c1d184e70a36 0xda23c2cf8d03b2 0x157400e83f31cda 0x3e3427387850ff6)) (q (w 0xb941d1839f074a 0x10bc213842b0442 0x1a7c3e2401d83b2 0x109c215842f1f0e) (w 0x7641d08a3103b2 0x7600e87d10f0b 0xc6416c81850d25 0x198c7c58915160e))))) (q (q (q (q (w 0x10bc1d1839f074a 0x20e40ec84270856 0x61635b8785003a 0x208c3c2c69b1011) (w 0xb64566883a9463 0x1a64459891509ce 0xe7c1d281850ff6 0x10bc7c387c50746)) (q (w 0x20e40ec84270856 0x6345e0401d803a 0x171c13d8be4830b 0x15fc27c418d8506) (w 0xa0e53289aa84f7 0x3d9a41ccdf3160d 0x13aa459c687089e 0x1f47944a658212))) (q (q (w 0x276434f89ae959b 0x153440983db07b2 0x2b546324be58a82 0xf326f9c3590d8a) (w 0x12e44094f6787b6 0x14a44fa4f8b895a 0x3e4629685989f1b 0xf947c94f958922)) (q (w 0x1f863f089f29f2f 0xafc2fe835311ad 0x1ba437289ef13ea 0x24b40ed86a500ea) (w 0xe6c01f820891af 0x368468a439b89de 0xe6c01d82090772 0x2eb41dc82088737)))) (q (q (q (w 0x15047398be50812 0x225c46b89890736 0x31945da48d785ca 0x82400f841a97cb) (w 0xcb438081cb0e3a 0x1adc30882b113de 0xe5c7a28c650722 0x1a945f28d810fba)) (q (w 0x1e6449682e513ce 0x5bc389884714ea 0xbc43c1874902e2 0x72e45d835103b6) (w 0x23542b181b51e2d 0x82220dceb90b26 0x26bc1ec8d891b5a 0x27bc43784c10836))) (q (q (w 0x370463287dd06ea 0xd4c58a87990fe6 0x15242ad89f51026 0x24b417281cb0aba) (w 0x72e28d88d7137e 0x15744fa83531629 0x76c28d8f331176 0x72c4c4892d00ea)) (q (w 0x4da20dc9f3112e 0x1d420d88d78e6e 0x225c0e58989125a 0x76c74741cb93e6) (w 0x225c49685fd00ea 0x2c5601f8eb68837 0x2a2a5f2c3b91b41 0x37244fa8dad86a6))))))) (q (q (q (q (q (q (w 0x262403a841b13de 0x72c58a82090736 0x225c49682e503b6 0x11dc06d41cb93e6) (w 0x2f9469e439b81ca 0x11de2c28d928837 0x89624c82250fb9 0x72a5f2c2bf1825)) (q (w 0x1f845e889f30612 0x13aa0e5c99d13e6 0x1f86266803f0076 0x1a92589cb131009) (w 0x1d7c4094c138dde 0x37262668dd50a82 0x24b2739c7ab1c31 0x179c2ff85af1c4a))) (q (q (w 0x2a0c70c4e259312 0x24b40fc88089d6f 0x38964c485ff1c4a 0x85c130833d0625) (w 0x7cc3d182e10e16 0x38942ff85af125a 0x243c4c485e71ea6 0x72c4ce86a31ce6)) (q (w 0x394e35c8e529c4b 0x37940ed82ed14a9 0xf847294a55933a 0xbb44a480ff1012) (w 0x28d452a8dc9137e 0x20d4419873f0e26 0x363c1dc81db1c4a 0x29564ce8de50076)))) (q (q (q (w 0x29544c48f050395 0x252252ac1f7125a 0x20d438981db05da 0x295644b8a551c4a) (w 0x3e440484cd1d6d 0x72c4ce803b14aa 0x142423c8f1e94ab 0x37262668c7509f6)) (q (w 0x13de2e9847f09ed 0x389623d847f09f9 0x13a401f8dc91c31 0x2674266890f09d6) (w 0x4252ac1cb14aa 0x2cea729c55b0a92 0x15040084b3b87ca 0x225a75ccb150a9a))) (q (q (w 0x13c41048005040e 0x1f844ce8a55125a 0x9ec75c4207933a 0x35c4404427b899a) (w 0x15342a080ff1026 0x9ec10484e709d6 0x3adc404427b899a 0xfc10484cd01fe)) (q (w 0x72c10389bf04f6 0x95a3f0c99d14aa 0x35240d28541143a 0x9ec01f87e109d2) (w 0x26742668207137e 0x39cc0d2420794aa 0x39212bc03f099a 0x255a0d0c0df0342))))) (q (q (q (q (w 0x85c189837506a2 0x252407e80ed1176 0x17cc1f48afb1012 0x243c70c87ab09f6) (w 0x81c12b803f099a 0x95e4ce81cb14aa 0x22ec4df8ae913e9 0x204c07e854d0ab2)) (q (w 0x25241f285091012 0x258c27d84f91d6e 0x76c27584e70076 0x3b3a13dce19099a) (w 0x95c13d47e18a9a 0x81e4ce81cb040e 0x26ba12bc4d117b9 0x72c103827b8d32))) (q (q (w 0x61c3be818e8397 0x16f60f085bc840f 0x37c18982370135 0x9d457980130196) (w 0xdc43b38e21038e 0x385c55086b102fa 0x30dc2a786d50dba 0x111c2128e35197a)) (q (w 0x13ec7188f2b08a6 0x8de26684f90b02 0x168a1b8c57b1b25 0x17122d1c4ab0dd2) (w 0x2d4c41a46d58b5e 0x1df62c28f1e8ecf 0x2992409c3df1cb9 0x41445d490f8776)))) (q (q (q (w 0x29962a484e894ab 0x173e2d785cf1875 0x2a8601d80ed0741 0xe525eec5811c39) (w 0x1a544a44e1d9cd6 0x1dca75cc9451ce7 0x1582767cf3b0f26 0x252278bc425085a)) (q (w 0xf640084f458d36 0x38947c447218e42 0x3e6e68785af1f33 0x11d47b34f9d87be) (w 0x3d9e2e98f89084a 0x24f21dfc3bf1a9d 0x15546994d4f9e8a 0x40409f4d338852))) (q (q (w 0x3e7e1bf8ad69e8b 0x3d46d34fa186b2 0x125c58988409f47 0x1a3427d48418bba) (w 0xf7c7d2cf671627 0x2f1c2d98d4f1f4f 0x251c49984db0e3e 0x24ec7ce8e8c9f53)) (q (w 0x136c38f8bc71f52 0x3c3c4a489471266 0x1c8427d4f9d928e 0x13346ae8aa90b0a) (w 0x92c3d589369f53 0x3e7449a8933128e 0x1aac11a89491d1a 0x3e762b18aa8846b)))))) (q (q (q (q (q (w 0x2db27d5c4bb191d 0x28945c385df105e 0xfc44a386110c4e 0x3884330482f9286) (w 0x2db41d38b348cc3 0x251c769852b1a4a 0x2f44488823500ea 0x244403a8ed2944b)) (q (w 0x198259ac23517a2 0xabc33e868508ea 0x20442e481db055a 0x2cd469283a7170e) (w 0x28942e585eb105e 0xfc44a386630dc6 0x2f44488823500ea 0x1986450852b09b6))) (q (q (w 0x14ac33086fd1285 0x2f44488823500ea 0x250455446619142 0x1d44a185fd092e) (w 0x2f4448884cd046a 0x452417c46f126e 0x2f1c41749418016 0x19864a38661126a)) (q (w 0x19843f6c7ed10f5 0x28965b6893a8cc3 0x24d44178d6110f5 0x28b46878a25105f) (w 0x166467d87f30c7e 0x19842378937128e 0x125c5e889110bfa 0x250c15f82351286)))) (q (q (q (w 0x21ea512cbd11222 0x209c39f891111d6 0x125c2fe8d7f0612 0x2cd65e88911046a) (w 0x2ecc61f806707ad 0x2cc2033c4970bfa 0x1eec5e687a10fee 0x1dc43d680668f77)) (q (w 0x24bc28e8527170e 0x20bc49d83f1127e 0x18fc3238d0f0f76 0x25244a38a25166a) (w 0x172c330846f126e 0x250c15f8235092e 0x251c5e38bd11222 0x1b9411b40679a9e))) (q (q (w 0x78c1564235854e 0x251c0338f0e83c7 0x8de29b8df280cf 0x22844b78b5d1431) (w 0x19863da89e8855b 0x13346ea875f0d01 0x16bc4258f888ee3 0x1a3452147ad87be)) (q (w 0x1dc43d68fa48f6b 0x198c46e8da907be 0x146c6d547719266 0x1eee1f48d088f5b) (w 0x20be30985dd0b71 0x251e2948b190b21 0x3ca512c48f0b21 0x28dc3404b1985c6))))) (q (q (q (q (w 0x13e428886929663 0x37242754b3581da 0x16bc2668b3509d2 0x2ece3148d0696bb) (w 0x39e42cc4c3f9e3e 0x2cec1b88b309a4b 0x345ae4b31899a 0x1b40328b7496bb)) (q (w 0x333e66785989b57 0x1b626e4c6951289 0x1a246eac6db0cde 0x2002710c68d198e) (w 0x1c8420448018aea 0x165a73ccd5d0772 0xa942eb4ed38aea 0x196c32f83df0b5e))) (q (q (w 0x3c3e040840a8cb7 0x3072677c08d19dd 0x10946dc4c1d9c4a 0xedc057845a9b73) (w 0x3e960338eb8815f 0xf5a794c0791e51 0x1261fd84030092 0x16421ebc1b51831)) (q (w 0x3d3a1fdc5710912 0x13ea201c08307ba 0x2bfa2c8c4cd00aa 0x13ec27c83cf0ac6) (w 0x39cc184894495ff 0x23a402180b69833 0x20847c381490e4a 0x19240c58a090e9a)))) (q (q (q (w 0x1e5c3ce80fd0c8e 0x16fc1a283570696 0xafc3c68af7055a 0x184c3b8893f1222) (w 0xdfc0338b311276 0x3484273845317a2 0x16843408789117e 0x158c2bd85810b36)) (q (w 0x1dc41f884cd1676 0x1adc35286ef1662 0x3a3455480671286 0x2de0878f148087) (w 0x1d40a4cbd11221 0x164c3fe873f026e 0x228429887ab1266 0x306443d87bb016e))) (q (q (w 0x1a94374893900ce 0x2aa42b180431d1a 0x14246a286808087 0x10c6a484e91552) (w 0x2ef2021cdc9099a 0x4c4a040b78a92 0x139c4f08518855b 0x1c962a48ed68b37)) (q (w 0x295a450c3c51991 0x10c4a4446588ca 0x25060e185a491d3 0x1fca504c4891981) (w 0xaa432f4b3198e6 0x340808d329677 0x114c1e34bbd8382 0x28b45e040398072)))))))) (q (q (q (q (q (q (q (w 0xcc413a829a9833 0x12d625a8acc8537 0x185a566c5ff0d45 0x29c22d4c3d987a) (w 0x48c56540a78782 0x48c5ba4acb823e 0xddc3804c73823e 0x1a644d64d3386f6)) (q (w 0x14fc20c85389b93 0x14e61f18e628833 0x331a29fc4d71575 0x20c44d6882118a2) (w 0xafc2fd86a30d32 0x2f544f6892b13e2 0x1844140862b1c46 0x2aee2d781fd0b86))) (q (q (w 0xbf41838b3b0ba9 0xa62628c2d901e2 0xa662d781fd1576 0x86c48682a90625) (w 0xfac61c8c509577 0xc4c23d83310036 0x4c16c85af0bae 0x3bc26a84d10d12)) (q (w 0xc1c17e4c5189ae 0x6a183c2d90662 0xf1c198c63d1a62 0xbdc2e285c308a2) (w 0x16bc07889fd06ca 0x13443448255001a 0x1752078c4d709aa 0x3bc078830718a2)))) (q (q (q (w 0x114419840f18b5e 0xbe454985c50b86 0xcf438480ff13fa 0x1a4c19f86b10d66) (w 0xb642d7825501e2 0x24a411b89ea81e3 0x379c61e8999116e 0xa643498e050cbe)) (q (w 0x3ec07f80ef1526 0xa04315830117aa 0x7f46f185c30c22 0x16bc10b821b04c2) (w 0x3c400c800d05b2 0x170c3158b3a8533 0xc4c187826105f2 0x3c400c82d91576))) (q (q (w 0xa642ea85d708f6 0xa0418042998b5e 0x267a17bc1fd0b86 0xcc64df83078d3a) (w 0x98219fcc3d0505 0x3c414c82f71576 0x3c616c85af0032 0x80477b8a93183d)) (q (w 0x1c2674888168533 0x74c0ec8ca71205 0x185e30b89aa983f 0x242a61ece7b102d) (w 0x14e41cf4c51983e 0xbdc2e2803d1526 0x3c416c85af03fa 0xcfe18c833e85ef))))) (q (q (q (q (w 0x16bc10e85d7178a 0x1c26078870905b2 0x16bc384833f0531 0x3d6c56d429985b2) (w 0x3c7c6cd8016867f 0xc4c19e8693099e 0x98416c85d107d6 0xcfc2d787a319fa)) (q (w 0x30f219ec6550532 0xe7a2e8c21d0402 0x1742384c5c515ca 0x874384866f1076) (w 0x16bc078833d0bae 0x16ec2e08299067e 0xcf42eb821d0e12 0xa6419f80f10b5e))) (q (q (w 0xe841008708867b 0x16bc2ea85d3043a 0x174614c833f01e2 0x80456dc01d101d) (w 0x2aec5394ae58e12 0x16bc572821d0bae 0xa6419f80f105b2 0x20ec73d433f8ba2)) (q (w 0xee440b85c10cde 0xcfc19e85391dee 0x3c42d782990ba2 0x3cd219ec7ab0533) (w 0xcfe781866f1076 0x109c21785c10ba6 0x2b9410085bb0742 0x17462d780f10e12)))) (q (q (q (w 0x1d42ff8d371599 0x1c247be87d08e13 0x363441d8877120e 0x19bc33983cf074e) (w 0x239c2e285d518da 0x240c6a58c49183e 0x74c0ea825f03b2 0x1a4c07885d1001e)) (q (w 0x16bc16c8299099a 0xfa473141d5867a 0xd9432a863c867b 0xf0c18085c30022) (w 0x16bc1cf803d0b76 0x109c19f880e86cb 0x17142e082011f0e 0xbdc1308ae706ca))) (q (q (w 0x175c2e98c490436 0xcf40ea80f105b2 0x18f219fc5af0532 0x1a4c10d8e970d9a) (w 0x4457384d304c2 0x170c54983c30602 0xbdc1d082010b8a 0xcf40ea80f105b2)) (q (w 0xcfc1f283df0b5e 0x18dc6ab40f18532 0xf7c078800f03a6 0xa6419e81d5067e) (w 0x76448140f18b5e 0x76634a89ee83ab 0x225a14cc4d30ffd 0x1a5449642f78d2a)))))) (q (q (q (q (q (w 0xd9615f8814867f 0x197a2e8c47f1675 0x94231bc60f085a 0xc5c59e46738562) (w 0x176c59d83128d9b 0x3ec0868ada8fff 0x220c0008884901f 0x2464000891a90ef)) (q (w 0x2f1678f85c09207 0xab243ac87505d5 0x1a4452c84e70ab6 0x139c2a482ac987b) (w 0x1ad2624c4cf09d6 0xaf450c46b585be 0xe841cf840e98db 0x34de259841299fb))) (q (q (w 0x10e452b4d4b8766 0xe5c1c886c50516 0x2dd26abc2671976 0x329a093c7a7024e) (w 0x2d963138d0716ca 0x164c2cb851f0c29 0x1a5446a46159bde 0x366e1b88dd89b1b)) (q (w 0x37662a0854d1229 0x2a826f1c5811551 0x155c69641d383a6 0x2de26780b69543) (w 0x13da4b0c4ad12c1 0x3adc1ea44f787ca 0x7b630381ec9a5b 0x2232651c5af1945)))) (q (q (q (w 0x17842de44318862 0x223615e8efe8b7b 0x336a127c24f14b5 0x1ac0f14a5b9a8a) (w 0x93e12782b883c7 0x294215cccb51aad 0xed45d94a5181fa 0x56e170815a9767)) (q (w 0x206a65ac357197d 0x12ac242481b874e 0x355e0088ada99b7 0x3e5c6d483b50861) (w 0x1afa409c6631026 0x32bc2044e058a06 0x196667f83db0cb2 0x171264dc4911935))) (q (q (w 0x16bc5194e23877a 0x12d605584b49467 0x345a731c69b12f9 0x3f46b74d178dce) (w 0x51402a8bdc9adf 0x2f7654c81bb17fa 0x155c2d68a8112c1 0x1a544ec49618386)) (q (w 0x3ade70c89d49d1b 0x197276bcdab0edd 0xf9c0d784850552 0x370e0a98dc28cbb) (w 0x12b6256857f0b49 0x3ada77fc37f0a29 0x1a6c4fa4eb797d6 0x7140a34f0393ae))))) (q (q (q (q (w 0x3c565e8892a828f 0x3d12330c66111d9 0x113c1e64f45811a 0x1a4418943cd8812) (w 0x234c1ba8a47089f 0x1cf43cf8af7072a 0x27d454f81370416 0x261c78a82bf00ea)) (q (w 0x3e227a7c309112a 0x3d3c5e143eb87d6 0x3df619786a49e9f 0x3df27a7c58d1e9e) (w 0x17945f84f7d8b1a 0x212c5898f8897e3 0x198c7a7890b07be 0x212e5e18f031efa))) (q (q (w 0x14660ab85450a31 0x3c0e26785411a29 0xeb638383ad0fbd 0x1702383c2bd1721) (w 0x3aea7bec3b51d0a 0x3e1e16c810701ee 0xc86659832113e1 0x61603a8185026d)) (q (w 0x3eb64d1869b135d 0x128e29185330945 0x210e5fd884314d9 0x37a24fdc07513f5) (w 0x15ac21184df075a 0x13465243ad8aca 0x28b454787f3108a 0x32945c287f2809b)))) (q (q (q (w 0x2ec402684dd086a 0x13649a89370e3e 0x28aa536c4df1269 0x29b451687f3075a) (w 0x24d438f8bb1009a 0x13649b892f127e 0x15942118c5b1f21 0x24d21d6cb2d0ad6)) (q (w 0x375c35e456591d2 0x1bd22b5c34b06f2 0x2e8238fc93511d2 0x23b43f64a6d87c6) (w 0x17c4336881f15f2 0x13723f6cfa50c26 0x210c547834b1d86 0x111414985b9100a))) (q (q (w 0x1d8440e8aaf13ba 0x1d415f86130be2 0x122c184887b1832 0x24fc4998b870fda) (w 0xafc7d285b3125e 0x27fc6508fa48917 0x344437a45b98be2 0x121c24585b9074e)) (q (w 0x32d46fb89488b73 0x1ef43b687cb093e 0x24fc29485230a66 0x118c3cc83f1125e) (w 0x122c2dc881d088a 0x24f473989450e3e 0x2dfa24fc2bf1f4a 0xfc4291c9490ee2))))))) (q (q (q (q (q (q (w 0x39cc4a2871f0916 0x158c47e4533927a 0x1345158cff07be 0x18fc24f85331272) (w 0x16e43f9881d088a 0x136c15f8fa510f6 0x39cc4a2871f0916 0x39cc4a28309127a)) (q (w 0x7360e68e1c809b 0x28d465285231271 0xfc4026866d104a 0x39cc4a2871f0916) (w 0x3e9430985f1057e 0x1592026c69b127a 0x1344a444458a52 0x122e1e084ee809b))) (q (q (w 0x76c58886790da9 0x2c341168e410416 0x2b6224fc07515f2 0x170c783827d0386) (w 0x19ac3088859090e 0x24ec15f86671af6 0x148e48885fd009a 0x21ec033896f1029)) (q (w 0x15961688f3c8a67 0x1a040ff83c30da9 0x24341b883e516fa 0x16040db8c751876) (w 0x2bdc29188bf0c7e 0x127c2d7879b103e 0xafc2fe85331a9e 0x354c4a188dd1222)))) (q (q (q (w 0x11bc49b89491266 0x148e5e8830910f6 0x148c49d804d0291 0x353a026cd531286) (w 0x354c4a183f10ee2 0x136026846f126e 0x19a0a4c3df1a9d 0x11160268939088a)) (q (w 0x11140268c851271 0x252402189350ac6 0x10c0a484fc8087 0x52676789488087) (w 0x522237cd1d07d9 0x28ac64d8cbb04ce 0x2a3c3d087f3108a 0x24d422287df145a))) (q (q (w 0x24e4497893f11d2 0x10c4998067009a 0x24d426f8bd11222 0x10e37a844511d2) (w 0x2b8a026c1271c4d 0x19e3468da10062 0xd5c15b8b390c3d 0x35fc24f881e824f)) (q (w 0xafc24b8d0f0c7e 0x2a45c641498bfa 0x10e0218eb8888b 0x387a24fc3e504b1) (w 0x115458345238066 0x36ac09b45338b82 0x326c5048c83174a 0x40472345b99902))))) (q (q (q (q (w 0xae615c85988c3f 0xe44145819904a1 0x99e65d8267072e 0x271233cc8fd198d) (w 0xd4428a468188fa 0x16e02d840e8deb 0x2a7233cc3df0cf1 0xccc079471f8dce)) (q (w 0xda413087e7099e 0x6a406180c10176 0x2a4051817f11ee 0x5fe0558179036a) (w 0xcce2be858306d1 0x160e2c3858506d1 0x2a447b838502fd 0x17406c848482ff))) (q (q (w 0x6bc1f382a10552 0x6243f38157002e 0x5fc05181b5158e 0x36605585830182) (w 0x160c06c817b0355 0x1b0406080ab036a 0x5ee2a486fa81b3 0x13d2150c1550355)) (q (w 0x9844e682a10b06 0x30c05488f701b2 0x6d40bf817b06d2 0x6d40d440d98156) (w 0x3f43f380bb02ea 0x23dc1c280a301b2 0x38e413840d98152 0x1a646e286bf1392)))) (q (q (q (w 0x10c3f98a0b1342 0x23dc1c28b571456 0x272c29485630152 0x26c42c189a10002) (w 0x3644c780ab0666 0xb8c0c18c0081b3 0x9843f386b31546 0x30c06080bb06d2)) (q (w 0x28c05580a911ee 0x3640da81af01b2 0x36647b80a9070a 0x5d625d862d08b5) (w 0x2b6a0bdca8315b5 0x133461b8e3501f2 0x60e2a6848a82ff 0x9c616c83171b69))) (q (q (w 0xa8657880f715b5 0xb8e08780fd15b5 0x3212199c10f143d 0x15f428c43e78aea) (w 0xf7c7878ada89eb 0x20456d45198166 0x10222becf45027e 0x1a64111458387ba)) (q (w 0x1ace1ed8e5c8447 0x1b0610e8ce91805 0x1bee5b183710e41 0x18823b6c6991345) (w 0x10e621c84a10f8e 0x267a190c3211129 0x1c8427f44a18d32 0x1dc637b8c648c43)))))) (q (q (q (q (q (w 0xf4a2f7c5ef072d 0x3cec7678a570912 0x1f2e1a382ea8f8f 0x399464d8c7d0f8e) (w 0x1cfc53a879f0ffa 0x1d409b87370e7a 0x3cec73e8f208f8f 0x2f0c059839e8fdb)) (q (w 0x201662885af0a72 0x16ec34e833d1359 0x266c5e285491ade 0x1d479987c71172) (w 0x27d44f1896d0caa 0xfc402898703b6 0x1a9433785c10b86 0x3c402185af19fe))) (q (q (w 0xc2444a8bd11256 0x20561848882900b 0x18242dd833d161d 0x14a4298888310e2) (w 0x225c5d488731586 0x170c0ed80f10086 0x1d4545481d8b5e 0x246c1dc8977103f)) (q (w 0x20962e181db1316 0x13e4421c5110c1d 0x16ec17084d51a3a 0x72c34e8825067a) (w 0x371c12a881d16ae 0x1a9433785c10b86 0x20141a98bd10612 0x16bc67f80f10086)))) (q (q (q (w 0x20160a4891a8cdf 0x2c741e284551a0d 0x1c2c56d85af1d9a 0x1634609481d8b5e) (w 0xc2444a466f8cde 0x216631e8dc6904b 0x21ee4f68b57132d 0x23141a881b51155)) (q (w 0xaac65685ef01b6 0x196424384c91df6 0x104c2078a73135e 0x18fc2c680f10086) (w 0x16bc3378b2719fe 0x36e69f8d070c22 0x12745f78c6f0cd1 0xafc06d45ef857e))) (q (q (w 0x36fc0188d3f1206 0x19bc12583bd1c46 0x22aa06dc0f10b5e 0x38402f81b51e66) (w 0x110c478465981be 0x12742f78567151a 0x9cc32c885f1dd6 0x98c5ed81db1b7e)) (q (w 0x11fc241815d04c2 0x1f6c32f8caf08ba 0x26bc15f8cad118a 0x240c43b898b12a6) (w 0x1adc31f85af0b66 0x3c4021824b183e 0x2b6c1d380b305c2 0x33fc07880db1cda))))) (q (q (q (q (w 0x36e2d785390cde 0x36e06d831d1c15 0x245c4c485071181 0x24b440088bc82bb) (w 0x286c4108669057e 0x125c2cb87f10fee 0x364c23b856302ba 0x18443198a030022)) (q (w 0xf9453982531b8e 0x16bc67f863f1f36 0x5760788bd10cde 0x240c43b814912ed) (w 0x92c06d8bd102ba 0x249a06dc0f10cde 0x25945e889830f8e 0x196a0a4c0f10086))) (q (q (w 0x265c4f781491c4a 0x8c406d89a91122 0x16bc67f80f10496 0x25da06dc3090cde) (w 0x33420a4cbd1100a 0x3b3456d415d97a2 0x371c36386cf0e16 0x133427b865f04a6)) (q (w 0x3c45e886a5067a 0x5244d444f78b5e 0x3c4337824b110a 0x36c184815d09ee) (w 0x19bc2d78cff01e2 0x347206dc66f178e 0xcf42dd82e109aa 0x2c1f541498b5e)))) (q (q (q (w 0x2c1c13f8203084a 0x5762d78d070daa 0x1bbc7a783531299 0x76c30880430d4a) (w 0x9fc10180311a7e 0xfae36a80f11a0e 0x218227bc6e502bd 0x17f406f85079d52)) (q (w 0x26e444389791eae 0x243415584f7123a 0x134c5a182611df6 0x16bc31980110d5e) (w 0x34fc6df830903aa 0x341c13f82030062 0xf941e786d501e2 0x3e642e942ab87d6))) (q (q (w 0x1bba155c5af0556 0x4214cc29906e2 0x68428343c38786 0x221c4bc858b0bfa) (w 0x183c372891d1372 0x1a4c7838dc704aa 0x3a4c63a84d508a2 0xf0c56d83c70136)) (q (w 0xc1414c8f1f0072 0xcf40ea86a50d56 0x331c15580f10612 0x174c1f283cf0baa) (w 0x29cc62f42998b5e 0x170c6e3814904a6 0x231a1f5c0f10b5e 0x26fc2b184f79956)))))))))) (q (w 0xafc7098d9308ee 0x29ca283c91d1372 0x1b9442c8f8904a6 0x38941f584510a0e) (w 0xaac14c863f0d4a 0xa6606d80f10b5e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,8412530502476195242009),(3,9150553446643297149048),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496881),(18,186922681049093),(19,10773348923201055662093),(21,626473226191728006767756697757),(22,8117414157133615931525),(26,66800826099900788803485832),(28,116561655931021),(33,1474612),(35,1324114368627269641),(36,6653437518339196800118881595760708),(37,10551960982613777399815),(38,46525130028079125448353584975555272722),(45,905331288449286279),(51,567040921078029975302104744073),(73,905311496300560529),(74,9150490359409638965264),(80,1040453574143418569),(83,71334740884036637108084869),(87,71334740861516989435453573),(89,127008023060627),(90,999887088877297679),(91,9224371956382870790301),(92,1121523314164293729),(95,1040449725382860936),(100,549707644132965457774102315142),(107,16107044951),(108,8412431456273702166628),(109,136904701681761),(120,15504023733),(139,954862087519273109),(142,1711436583582441549),(146,15090697708023262289945),(147,68726255099945),(151,1261030437330010129),(153,13577871053491706396720),(154,1080989268317118505),(163,8301863588419735814289),(164,9224412494277209792677),(165,15384863813639971528733),(173,120407060545683),(174,5111761501162993584777537292501160),(175,1153060607929049303),(177,981889732597473426),(178,1004404982089474194),(181,214020291254243630300654520572190951052600703864324100),(182,9150670547930928717944),(185,544759509646406076895413289100),(186,76473450412173454421926028),(189,8855477605106101403780),(191,76473413541208803838730374),(192,9335178524913900683425),(193,1013427027905249413),(194,454910296507883545),(198,567044850418962585529831628948),(202,16107880560),(203,112713432350856),(208,67405289081771194986889352),(210,8412674679794329354372),(214,67103315809226976193020038),(229,11073994836),(230,6491064351629503754819440832929817),(231,563003285440004149),(232,954875284611965093),(233,896314743211597958),(234,1966243),(235,117108928127037),(236,16107118704),(238,1387137825308483613),(241,3837377657284981891077),(245,10773348923201055662084),(246,33854018585804027250196524),(253,828761848849604741),(257,810742502202318980),(258,5704802326),(259,623988277361513036796581281932),(260,1026919682362613892),(263,402943173855406043971109748305002179665956),(271,1035923583082487942),(273,15436791929),(274,3579082721601572380689),(275,1139543211977056432),(276,175930384293947),(280,876630),(282,5132066192780510457893617891967128),(283,4612194984564613259293),(290,9335083926778918805640),(292,122060220833990),(293,1139537711398584407),(295,18611342099260499994968271632409772081),(296,38085074311363110877102110),(299,117111143178387),(300,123709488226502),(302,138555311251631),(304,102266259734690),(306,175942530408493),(307,7708107969098552885788930797436951),(310,10773348932546904498180),(311,1134993975838253151),(312,117110136406169),(315,9335178533710866424028),(317,14362329209),(318,8707894651362471116941),(321,16644751480),(332,9187559539626888323240),(333,105016045478050),(334,176478394687529),(335,9445872513899338244253),(336,4868342861151581260513422120894596),(339,139104932864184),(342,810733705035423879),(348,63145470000283397004509128841547497532),(363,1080968925808935056),(365,21103644608691098000432831626679410732),(369,1080981019094589574),(371,279256165802967076),(379,10201538584),(381,532374669825094139331352469529),(387,123159664648288),(388,2039961),(400,138550612819992),(403,175930249535519),(404,1819512527466668073),(405,34087612129297),(407,9482761497890326970464),(408,15034138720),(409,959382182841000069),(410,933473892937211103989964808200),(412,1531353631047827541),(414,127008761372807),(415,11275280424),(416,22884614197),(417,117110136447109),(422,1387177408666705956),(429,9445872502353862172873),(432,15301664868),(433,851279847053607069),(434,508946894094147609),(436,1026940575633997924),(440,15101288663),(441,138551150149807),(448,14093884489946221633567),(449,9335169515514951745656),(450,105014904504479),(453,9335169515514481582200),(457,228702579818544),(460,136354877923448),(461,7637744768020833730696),(462,12101573076292473528387),(463,887298196832829572),(464,896305396087570564),(465,950348591616016516),(466,124804368744580),(468,107607384921959781167112265),(470,1010265462141191375150966825026),(471,22079807592),(472,175929444253713),(479,1031448024021835924),(481,1031444175261311109),(483,954875284611965060),(484,1026932878649892996),(485,1026937276696404100),(486,8412710709691397251270),(488,279808000370424893023302664236),(489,3579091732649990234137),(490,1753209),(491,8191129076934062088337),(499,572010485164711967),(502,1035941177416278150),(503,1035945575865442438),(505,508962286787174429),(509,12987079838376689000521),(513,69218862422775455957721223),(523,8892371093253319286929),(524,12839492374438441811996),(525,69218862391235412944388228),(527,8892366584155731239077),(528,8486470663288422391942),(529,15053020595190753755202),(531,923326993851793540),(533,932334193106534532),(535,986377388634980484),(536,68010121102126211715899504),(540,277331515718223329419927584784),(543,120960574963781),(546,72845455256526777952116878),(550,4868332964281059952614886513688712),(551,14161526950),(555,1139534415078654100),(556,138554573168781),(559,77380587539282836839481501),(562,2150158271677700482952799449350159),(564,34088887197704),(565,13577312602189103489072),(566,76473265944715673285705885),(567,619039238394423437415582941318),(571,14698602655),(581,990909029768396933),(591,127008694264015),(592,123159664599136),(593,20771459326487225480858085001590751248),(598,8302025743298712567953),(602,61964864567030738534408327),(613,28723085365),(620,981902380739747986),(625,262466260059102798556430442500),(633,9335174024058354057312),(634,9224385467181551575197),(635,67705675641564158260658224),(647,1008924527857025182),(650,34088887427120),(652,594281042256102087718092349572),(657,1062975417751773317),(665,9298240002969432727748),(668,127008761258119),(671,1017935026518900883),(690,1085469776657268881),(692,1585320401323122719),(693,572025879401029680),(700,76170591758968490734878868),(702,72542965488657644033048722),(705,936862535437025415),(708,945843343459516563),(712,118211795296391),(717,41542878107970445532528149560772698246),(721,9187564039927511089359),(725,9445818456959444263057),(728,15436906723),(730,1589840494832894014),(731,66527433556053),(732,7140101458947501073167453675315225),(733,108312969494662),(734,463926291520200745),(735,572017632124321840),(743,1121527164602982526),(744,131957436178623),(755,1035937873914699881),(761,1026930674659958889),(770,16778936483),(772,117108659953811),(773,109414159106183),(774,436900847075950640),(778,58488567378209363114513462012817031212),(779,16644751446),(781,68727060791341),(782,436900846270357512),(783,720662262310903941),(784,67103426737417438858125474),(785,544992733677715504),(786,13429788191944442740780),(795,9298289548613519884462),(797,860291444757594268),(798,1135039063399170220),(808,13503521126143398363185),(809,311994441502579288907440308268),(813,8855513641600037798089),(814,39881505377466680951602715807198593159),(815,131957436039342),(816,2292179711696922335178619168825369),(818,34156213174255431157792848),(825,311992928758686605954488016926),(828,1071983719807115465),(832,126457260597391),(851,136905372737720),(857,8892371098750877769924),(858,105015374389413),(860,14430027871),(861,1711436585126027349),(864,4848067886442458044785301598109828),(865,563009332753899549),(868,152458630924802334858062705820768063848457),(869,1711436584387518493),(870,12147957908),(874,127008962543780),(890,34088417624093),(891,21542699093),(892,99135754491495030840434713),(893,8302003219252859125907),(894,4169401060404647632904),(895,229254952820777),(896,1751958533056086060),(897,1823994134176776196),(898,3318039),(899,3837202013051022352392),(900,4464440867097980248089),(901,137454121820307),(902,436899747094724637),(903,14906410425567597281333),(904,1751936540138848260),(905,3547445),(906,9335047913926496157736),(907,178283314408939000453610389508),(908,3318025),(909,1260136399559269751729759626670037723579990020),(911,9335137992517187403981),(912,8043748802220925706402),(913,4685968444013859700798),(914,66196547657539709675143308),(915,564567156877952006079993413780),(916,3481873),(917,3547409),(918,2576145827664243249198766473297964),(919,25994340227052891329839108),(920,1153060608666992819),(921,3350807),(924,77380587498733947921416348),(926,3514649),(927,3547417),(928,34156213156237182746738736),(930,3350811),(931,414364154623926298),(932,3514653),(933,3547421),(934,3383583),(935,3547423),(936,123709756727494),(937,3252517),(940,3252519),(941,66527433007112),(942,1842028325774876678),(943,1013428127752904905),(945,16711139352),(946,1711436585461653596),(947,25301065781),(948,3547433),(949,1769972931565568044),(950,126458199482470),(951,1783483730447679532),(952,508957341132488745),(953,1819512527466643500),(954,1842030525603495980),(957,2555846082063747991168796903096350),(958,69219231389185426411004063),(959,113260906021007),(962,80273342496871),(963,2515281263158786803703400460992540),(964,68916815457832183499653268),(965,68725986803741),(966,68726725001276),(967,544992734415757337),(968,89464348029139843910148101),(969,122408425186410819356295234),(970,9445746396616157946057),(976,3547457),(977,132506655146159),(978,4612172460519632535612),(979,153934379556869),(980,13577871053491303743529),(981,127008023158985),(982,9445746397711977652305),(983,1040453574143393927),(984,3318087),(986,127008828481737),(987,18858344533),(988,3514697),(989,127008023158919),(990,14942340130748496445506),(991,532355325019664381411561349136),(992,50583239622709),(993,3252585),(994,981902380337037398),(995,2576128492271678045405927876927513),(996,10603913246),(997,20670013493),(998,31435650401713008532815880),(999,3318109),(1000,756685010740740136),(1001,119688342092277903713206338),(1002,3449113),(1003,8302025743298712887456),(1004,50583239335944),(1005,127005539819679),(1006,175925887311889),(1008,9445818456958840709280),(1009,8892371088852520714312),(1010,732949363142068955020605325318),(1011,1026900988382969956),(1013,900800198816596040),(1014,14906410433264178602025),(1015,954843394345042004),(1020,68727060865077),(1021,1134987379439861884),(1023,72544072590566583067623590),(1024,1720444884026662943),(1025,37782658488106155097006109),(1028,80273342496894),(1031,1080963426908545158),(1032,76473745654667421163258044),(1033,8892371100951109099721),(1034,136903425425432),(1035,963850593599782998),(1037,936859236699774985),(1038,76171551088749412313899142),(1039,2693494879879046660121),(1040,3481969),(1041,1035908187637710950),(1042,138555176222744),(1044,981897982155882520),(1046,77380587593326032837787810),(1047,13134644792563942072388),(1051,1008886589873487968),(1052,9298240002969432629444),(1053,17181909173),(1054,8302025743298779676831),(1055,15503655087),(1056,279807093676109733194074071113),(1057,138555311251642),(1060,9335174030109158318237),(1061,138555177050236),(1066,1013398437112283152),(1067,32988570263574),(1068,623994323798635247736668389544),(1075,9445746393866841956512),(1082,66527433293877),(1085,9298239993615932465205),(1086,548888),(1087,9187163169526385188888),(1094,468396903651024913),(1095,1013429776953188487),(1101,66527433236516),(1102,1387164214594281513),(1104,8449599695888791535749),(1105,175925014814737),(1106,8892371098750474723463),(1108,1139534415614607388),(1113,1139535514053419196),(1126,8781690632659889864870),(1131,27917492232),(1133,1139534415213011092),(1135,1026930674324283433),(1136,1031441426616492168),(1137,8892362091552025682056),(1138,64987326798107940733657220),(1141,153936527171609),(1143,127007083225174),(1144,307042076661112988414421516332),(1146,76473450434695301185454256),(1148,1035953266741813289),(1151,1878056573977665577),(1152,74960817064825511073480744),(1154,123314344747336099095494722),(1156,732933046185504256289761730596),(1159,959382182840967301),(1162,1117012568181407864),(1169,8486484173537817460935),(1170,69823768085953089964859545),(1176,3557163037),(1184,8302034753246813462673),(1187,4612122919273994256444),(1192,4612194980714175078429),(1194,77380587588826833874542796),(1195,66527433310268),(1197,169331569106949),(1199,1026930674659663941),(1200,77380587521265688409940052),(1201,15503630505),(1203,1080989263351193705),(1205,1116972980930379896),(1209,9445818456959444811983),(1216,454892702174224392),(1226,981901280825409620),(1234,9445872506202152952006),(1235,237501021929552),(1242,1062975420436652196),(1243,794795892785419489312823042096),(1256,93095996004977809996349493),(1264,7342691439533838475398),(1266,8302034753246343700625),(1268,13577312604388730732585),(1275,626473226892776360600414953525),(1276,2892057),(1277,3579091739247060000793),(1278,12752191669),(1279,3416421),(1280,34156213174255431426113604),(1282,118211795779732),(1283,34156213156237184156172336),(1284,1585320400450560031),(1285,3416445),(1286,1715924790651093072),(1287,4612172460519766851664),(1288,76473708756679523212951740),(1289,139102516387987),(1290,130857387319462),(1291,1878069771674361916),(1292,175930249445405),(1293,3383679),(1294,123709488226505),(1296,959382182841196677),(1297,20669964317),(1298,12986944728738600443921),(1299,21542379556),(1300,68725181423645),(1302,3416405),(1303,9335083938325132976273),(1304,126453636186244),(1305,1040457422434017446),(1306,3514721),(1307,69219305189672520399831245),(1308,436900846270644272),(1309,4161241141),(1310,1873550777609060432),(1311,4612194980716792684617),(1312,27984830500),(1313,127008023134409),(1314,9445818456958974943392),(1315,123709488251039),(1316,990909030104408265),(1317,122060220735623),(1318,20737130544),(1319,176475643224100),(1320,8117526771866264641683),(1321,9445872508951536042172),(1322,959350843269693468),(1323,262470492037476332793191841836),(1324,117111747141780),(1325,69521167673658756302053524),(1326,27984887861),(1327,7933005284632488460420),(1328,120960709206164),(1329,12752191635),(1330,986405430476644500),(1331,1040453574143295654),(1332,118207835963539),(1333,1139527817807241364),(1334,1040445876621942919),(1335,9150310226421875671070),(1336,508960090515554321),(1337,131957435981998),(1338,3416373),(1339,9445872508949925167261),(1340,113260906135695),(1341,22884556829),(1342,127005942448287),(1343,46733808017444),(1344,9445746396066401747101),(1345,127008023134343),(1346,118211594494087),(1347,1139510219982995480),(1348,122060220711091),(1349,270245117116489736),(1350,436899747094724676),(1351,3514709),(1352,9445872513900143747292),(1353,8449626715836416032917),(1354,1153060607593250925),(1355,9445746396066402181280),(1356,123709488152735),(1357,14161477798),(1359,4169292949822187552793),(1360,9335137992517186986129),(1362,1335320),(1363,1080983771162443888),(1364,14899929301),(1365,25568968757),(1366,68725651243061),(1368,68725986730013),(1369,169882935853116),(1370,563000534983155748),(1371,454896551270416425),(1372,508962287257034793),(1373,127008962396335),(1374,89464679944432381115809817),(1375,959379434061930644),(1376,21542436917),(1377,68725651185700),(1378,96723511387633340936429628),(1380,136901613223960),(1381,262463237929012188375112933380),(1382,206716306792489),(1383,3726521559055132393513),(1384,117661972291668),(1385,4169401049959085973529),(1386,3121473),(1387,68725651259452),(1389,131951194325124),(1390,2629929),(1391,13134545706772720951337),(1392,61147003104702867452716371966354128924),(1393,1031448573777617060),(1394,594280438199043157025853948038),(1395,1017933926738911410),(1396,563003283292323869),(1397,2039989),(1398,10201260056),(1399,1139531116677685405),(1401,12819210398),(1402,1135045109236801722),(1403,175930383663135),(1404,3449161),(1405,7859209291242790887558),(1406,968391031363379333),(1407,64987510905224969081921544),(1408,936861435924906117),(1409,1126026365982359730),(1410,71333560125763488272449669),(1411,9298240002969432588484),(1412,76171182140342292813521032),(1413,1139514621721690274),(1414,3449129),(1416,127008962560166),(1417,15235473606),(1418,120960574595205),(1419,1013428127954018461),(1420,945858736420978835),(1421,563003285909930044),(1423,169333179719716),(1424,29058646064),(1425,125906229469332),(1426,208915598639157),(1428,112713431916677),(1429,4612194978517769330748),(1431,1441214007326769197),(1432,194070312558621),(1433,1139514621251829917),(1434,8338914727846705537171),(1435,2629913),(1437,131957436039359),(1438,12349513876),(1439,208915598770229),(1440,127008492937417),(1442,124259512541371),(1443,4612140932572992053308),(1444,89464348029142593159110694),(1445,34156213174253778937184297),(1446,66527433293872),(1447,563012083076472873),(1448,13134536690777708732457),(1449,29059162165),(1450,68725651447861),(1451,68725986992181),(1452,1585329197751697481),(1453,563003286044246076),(1454,69823915677937124003561619),(1455,68726724927536),(1456,9335178527112722612397),(1457,14430027923),(1458,76473450461726246140805320),(1459,62870636653085369849487502),(1460,29058342920),(1461,1585329197751713809),(1462,1531279404817883209),(1463,8449626689443103211605),(1464,68726725288021),(1465,968389382498754719),(1466,1787965337157812228),(1467,8389361717),(1468,12818284597),(1469,7464738912278545694705177598435345),(1472,89464237222577360865640456),(1473,18858082357),(1476,154487894016080),(1477,103366442524836),(1479,69822545387549),(1480,3837202016899514548232),(1481,21542150152),(1482,34088081891350),(1483,6641584539998488272936),(1484,27985150037),(1485,23690182741),(1486,508960090381525065),(1487,99136086640987943144570948),(1489,1031445275242373253),(1490,14610298737421724516418),(1491,1085478024403624071),(1492,69827377405983),(1493,34156139369260889183748144),(1494,114362699792517),(1495,34155881083315910609543238),(1497,1085494519158907081),(1498,1157562001888608368),(1499,28253036552),(1500,22079021064),(1501,10920981453922841731110),(1502,8301958157964865118341),(1503,18791604249),(1504,186923755413577),(1505,16913186940),(1506,8707894651365021622478),(1507,16980582641),(1508,122106193763037307189305397),(1509,3481897),(1510,3481929),(1511,2695449),(1512,2039977),(1513,126039224589476452859871317),(1514,136901815607460),(1515,436899746758729736),(1516,16711663797),(1517,1139536614974136484),(1518,557138005042184789482498416793),(1519,169331569106985),(1520,1585320401457291293),(1521,16711589951),(1522,11806479219254102499369),(1523,176480005619772),(1524,314470321470415540720478142508),(1525,16980582625),(1526,16644882519),(1527,153934379556881),(1528,111225861386506744732450857),(1529,828754151395762311),(1530,1387177408263913501),(1531,1071983720074371111),(1532,8707854109071897624645),(1533,3481957),(1534,101165808427141),(1535,12349489215),(1538,1035937873579024425),(1539,8191129076934129213582),(1540,127008760733831),(1541,959382182505652377),(1542,1031448570488758405),(1543,954849990810435637),(1544,99136086640974748669124625),(1545,138555177173216),(1546,127005942497415),(1547,1080943083862237225),(1548,229254953082953),(1549,14227923028),(1550,67103316020919251376529553),(1552,12349513903),(1553,9335183005970720981154),(1554,1040445876621869191),(1555,131951059410985),(1556,563012082606768169),(1557,999900284091367583),(1558,846777897163571333),(1559,72846082459336082153635976),(1560,66497856797758229383905413),(1561,1085491218744918152),(1562,6494006103054195196039),(1564,1085493419445952713),(1566,64382863942353719494115463),(1567,72846304058987637320040653),(1568,66527433310256),(1569,1080973869852729385),(1570,1130533264211607716),(1571,126454307217436),(1572,8080633278769633886343),(1573,154487558414404),(1574,414377899525873672),(1575,77380587498732848208527522),(1577,14228070484),(1578,84632482011280210482266137),(1579,1585320400316342301),(1580,923348437818286213),(1581,123314603042287727034376258),(1582,1139540462862303411),(1583,16846086342),(1584,126459139055716),(1585,186925366124629),(1586,175929444237353),(1587,1080990367828746281),(1588,954862087519248519),(1589,9150553444994096554104),(1590,1441220602986995729),(1591,3023129),(1592,968373436358566035),(1593,14647012049144898576388),(1594,1040453574143000708),(1595,9150589481488032718968),(1596,1117018059497611305),(1597,66498484090639526938181777),(1598,1585336894333083733),(1599,6789217058628868120709),(1600,1585320401255964703),(1601,153933708468243),(1602,53332622934101),(1603,62870636662092569238446220),(1604,7674777890300112208007),(1605,22817710147),(1606,22818824277),(1607,72845455265533977341075596),(1608,1139527817807634633),(1609,76473708644076886600966264),(1610,990909030104211589),(1611,572010484359102495),(1612,126458199531606),(1613,1585320400853246025),(1614,1585329197751640141),(1615,53198639737299335484866695),(1617,1080990919531282598),(1618,1585335794821406800),(1619,1139543212379906212),(1620,138553901154425),(1622,572017632325533727),(1623,131957436063918),(1624,118211393142943),(1625,16912449657),(1627,106397573658627413702680644),(1628,828761847977156755),(1630,1067478469435760772),(1631,175925887344657),(1632,1585320400517718047),(1633,10551960975468025602070),(1634,2555858464788871334371309776289822),(1635,1071983720075550921),(1636,990910129817288852),(1637,66527433007126),(1638,138555311210687),(1639,544992736026787920),(1641,1585320401457192977),(1642,1116982327584538756),(1643,32040297639339025064321033),(1644,414377899526160437),(1645,72846562295392469364818062),(1646,14020556910502269722677),(1647,1085493418036592804),(1648,9445818459157528420528),(1649,563003286043926557),(1650,544997683829129289),(1651,229256563695645),(1653,117658348167263),(1654,118210789048486),(1655,7785431311701242953865),(1656,4169450606599229636625),(1657,80273342496889),(1658,1035946126091026566),(1659,828749752879423623),(1660,14093884491596093440062),(1661,34156213156237184021954608),(1662,7416320781044350500996),(1663,1121527164602957921),(1664,153936527040529),(1665,129757876101284),(1666,6789122481387425898629),(1667,129757876101316),(1668,14430150854),(1669,6678478045741919027240),(1670,127008962560135),(1672,1040449725382860996),(1673,120960709206212),(1674,1031445275242807497),(1675,9335137998564702724284),(1676,17181909145),(1677,186923352809557),(1678,1126026915805282482),(1679,563012082606710825),(1680,120960574963845),(1681,414377899525873686),(1682,436899746758729750),(1683,9445818456959444811977),(1684,990909029500035205),(1685,544997683828957251),(1686,14093967481),(1687,68725181497373),(1688,1085494518957596873),(1689,1751958533391613983),(1690,8302025743298712903840),(1691,1085480223628624008),(1692,66525352976425),(1693,8449626707038980866180),(1694,1031441426750709908),(1696,9335178530961348853917),(1697,196266852524068),(1698,14430126287),(1699,1008926177728544926),(1700,117112082899092),(1701,1085484621943611528),(1702,175926021529617),(1704,122060220784775),(1705,16712081633),(1706,1139543212245663908),(1707,8855419053362740609158),(1708,9445872500154972758173),(1709,9335137999112780685444),(1710,1139528917520589001),(1711,1139527817807241369),(1712,1139528917520195737),(1713,1085481323140251784),(1714,968386633316499591),(1715,1040442027995627655),(1716,16846143703),(1717,1013428127148531847),(1718,8302034745000006516893),(1719,120960574529683),(1720,123709488226439),(1721,8191322730618124664967),(1722,1031441426146295955),(1723,7674750867053080682629),(1724,1071983719337238694),(1725,13577312605488242302993),(1726,1135039063399170237),(1727,13577312605488242360361),(1728,1711436585126035509),(1729,990910129816969369),(1730,62871706577752443885592712),(1731,72845344589573134576918664),(1732,8892362086054467592393),(1733,64987400661665223802036359),(1734,10604191774),(1735,1031445275377049801),(1736,11946737727),(1737,14899962071),(1738,991299),(1739,2031683),(1740,9335137994715606622356),(1741,1013428127685288069),(1742,12349513894),(1743,12349390995),(1744,8449559153044570308740),(1745,1031441426146336915),(1746,75264118678596069088239718),(1747,1013411081765462164),(1748,1040455223679312073),(1749,14647043593583743614985),(1750,562979092895571976),(1751,15436079171),(1752,1139534415078768836),(1753,16845881510),(1755,118209849139335),(1756,123160269267102),(1757,1139548160517439581),(1758,32040297616812779986280454),(1760,175930249560117),(1761,68010268423850280399020174),(1763,8707894651362471149736),(1764,138552827412601),(1765,139104932995241),(1766,17614238560735380225243086713983975468),(1767,1121513417351659677),(1768,206716307120201),(1769,549711270947254738864305225870),(1770,9335178533711067709628),(1772,9150598491986426708088),(1773,68725987065885),(1774,1585336894333091871),(1775,1022438075987951764),(1776,950360688592978068),(1777,123709488275615),(1778,1031442526463664276),(1779,1071983720276877513),(1781,1585320401322975249),(1782,1335359),(1783,193520556818509),(1784,8449599694789079015572),(1785,4612194984565083021341),(1786,139104932864153),(1787,14906410433264178561068),(1788,1013429776953188485),(1789,175930383761439),(1790,1080990362929848399),(1791,9150292209824074612856),(1792,2515281262251981731506388558430236),(1793,1008928926910234782),(1794,1711436584253612092),(1795,69823015329823),(1796,136904499298328),(1798,8412679160296561352741),(1799,1085498366040055973),(1800,508960090381336593),(1801,1008926177124515936),(1802,14899929235),(1803,1153060608667254963),(1804,1884281),(1805,12148138137),(1808,626470506182420872690228863164),(1812,1067476821644779680),(1813,990909029500002437),(1814,130857387704455),(1815,954875284611965077),(1816,1139534415213011140),(1817,120960709206149),(1818,1139534415213011077),(1819,1035908187637710969),(1821,1842030525804879918),(1822,2150175606465360032561456914800686),(1823,31434764813864688064708633),(1824,89464347903039054343864345),(1825,118211594215559),(1826,8486430125394151063736),(1828,1819524075560099884),(1829,314468810091802611547632033836),(1830,959367885968441477),(1831,17614238560735380151424580822902341649),(1832,435579043897361968613270922093486078681105),(1833,995412629462950021),(1834,8191250673024489439367),(1835,89464680084040120937947153),(1836,13577884560991651110985),(1837,169331569106989),(1839,62569327476838052316414088),(1840,15235268774),(1841,126457260007496),(1842,169328347815977),(1843,7305658338148032249991),(1844,9335047906772287815708),(1845,1783483730783207455),(1846,76473007717332334281031812),(1847,1139547609150259284),(1848,32040297639337375192899590),(1850,1035947774888738918),(1851,1842034377115516977),(1852,626466878925324163788406595746),(1853,1116972980930379863),(1854,1819512527668027438),(1855,2150158270771006118243477641142318),(1856,626464157218677831915835392145),(1857,2150158270771006118244577152696351),(1858,8744680039376146169992),(1859,702630817612669013),(1860,13577375657532561621039),(1861,1035908187637710935),(1862,15436030054),(1863,4169432557562009690120),(1864,80273342496855),(1865,954878033323925636),(1866,124809201172684),(1867,1085494518957334694),(1868,9150598491985956544632),(1869,9150598490336890331256),(1870,9335137992517052792977),(1871,1153060608063275196),(1872,1013431426018943123),(1873,524947030216791854562606645380),(1874,13577312604388730724400),(1875,623994323798635252136325742724),(1876,4169432575156477435921),(1877,1085493418036633764),(1878,8486466154740724072582),(1879,15301640279),(1880,175929444237329),(1881,74961702832839809687953528),(1882,14906410433264648798261),(1883,139103657795686),(1885,7342632901535245418628),(1886,53332018634781),(1887,20670881845),(1888,136897654390896),(1889,2535563671855448907461402672087084),(1890,1585329197751697425),(1891,508939744919560200),(1892,508946894094016529),(1893,74958714018894319773515801),(1894,1031448574247477381),(1896,9445818463005617758384),(1897,1585336894332993567),(1898,27984830493),(1899,2150116177182228783602249391816713),(1900,1884247),(1901,1116958684795887703),(1902,9335169517714511872120),(1903,14093884491596093440031),(1904,8892371069611067850911),(1905,454910296507981860),(1906,454910296507981865),(1907,454914145603985449),(1908,128452537793668148296753200),(1909,4169401061502011777041),(1910,127008961519655),(1911,238051045842985),(1912,15975389330119258873894),(1913,21103786620225480697445307646606786604),(1914,9150666049822886010953),(1915,1031448572972146821),(1916,9150648017835143397476),(1917,127008962388143),(1918,1080990919329956006),(1919,571990141582049311),(1920,981897982156275784),(1921,1031448024424554697),(1922,66525352763417),(1923,8707894651362471190696),(1924,1139540462795194525),(1925,71636566447463096423882820),(1926,454903698095939609),(1928,14905446626656480796713),(1929,1157564208629399648),(1930,138555176222760),(1931,1135030266232430748),(1932,1040457422299799716),(1933,1026935627428962436),(1934,74961259836229473207877752),(1935,1031444175731146949),(1937,9335119967121145446562),(1938,544997683829112905),(1939,4169401061504159547433),(1940,62870046294220767264604295),(1941,76472970819349935096955080),(1942,12752044179),(1943,139102919499972),(1944,9150485859658302169097),(1946,1116972980930379903),(1947,3726481016211514793992),(1948,65894242622850078675615876),(1949,175930383654953),(1951,66528037273641),(1952,126458870620256),(1953,932355636938735751),(1954,905311496569036933),(1955,981899631221940350),(1956,1062975420302393508),(1957,13422764104),(1958,1139536613967765705),(1960,122105972370582123019894830),(1961,1080973870188404841),(1962,125909249695949),(1964,136349240836228),(1965,125908377215139),(1966,114362699776135),(1967,175926021627933),(1968,10201391128),(1969,1085487370991116421),(1970,7674750865952830988453),(1971,72544072599584778378354886),(1972,127006345150599),(1973,9445872508950931792053),(1974,15033376864),(1975,11275132968),(1976,277330607474187983474303238160),(1977,15033229408),(1978,15436873824),(1979,16643981415),(1980,13422616648),(1981,454892702644117533),(1982,8449626711988192723080),(1983,633901773380108981305634709661),(1984,8449568153646822473861),(1985,7933045796687095840900),(1986,968362990125498500),(1987,7342632903184512917653),(1989,1013429776952729726),(1990,1134976381840236629),(1991,1139528917520195732),(1993,1085494519158923462),(1994,1585335794821341257),(1995,1085494519158989007),(1998,14430150751),(1999,572025878327296031),(2000,572025878327058461),(2001,1013411081765462163),(2003,8855477612253263069385),(2004,9335020892328396341407),(2005,72845344585069535083765900),(2006,15436791894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaae48c86c3113d 0x2d3c4cb86c31169 0x3840e180430556 0x13640068ea70d82) (w 0x10b4241881d0d26 0x32bc31b8d0d060a 0x9e45398ca30cbe 0x116442c825304aa)) (q (w 0x1aac2d786e51096 0x184435280f10612 0x267c12586ee8557 0xaae22882aa87d7) (w 0x13665768dad0085 0x22ac283c2bf1261 0x70c26c89a91236 0x1044360805f01c2))) (q (q (w 0x1094241881d1d4e 0x197c65786371a1a 0x94c12a8a731946 0x371c13e81db007e) (w 0x212c1558f070b86 0x1a942d783eb0dca 0x9f607880430612 0x2c1c225841302b9)) (q (w 0x9fc10180310b5e 0x57636a80f11a0e 0xaae12586e5133d 0x25dc55e8a5d0ec1) (w 0xc2444280f10086 0x120e4d4891b057e 0xdfc2e181db05cd 0x6dc5af88c50c22)))) (q (q (q (w 0x144407985a5022e 0x135c29f8d1d0a2e 0xf6c20287c50742 0x120c1dc83b5077a) (w 0x26a448d8353057e 0x10c18481d50b5e 0x1a74425815d01e2 0x82c10e830507d6)) (q (w 0x9f42ea85d30b9e 0x1a9435582ab02ba 0x3ce07885af0612 0x3ca08bc84b1379) (w 0x31d2079c0db0532 0x170c01f81491086 0x16bc12a862b0b82 0xb7c5738e128293))) (q (q (w 0x5246e382610c52 0x16bc3d180f11f2e 0xc1c6a988f3178e 0x36c0798d53137e) (w 0x1e4c75a40db97a2 0x3cc60c879881e7 0xeac24b8a8d0a4e 0x165c60c87f28293)) (q (w 0x720a4c4970292 0x16b20aecd291ade 0x17c4330427d8972 0x347c18488788533) (w 0xaae5e88aeb0086 0x2f0454788450d79 0xc161ab877485cf 0xaae06d82ab1c11))))) (q (q (q (q (w 0x72173c61305cd 0xf7c5368bad16c6 0x366c2d24307897e 0xd944bd43578b02) (w 0xd4c75789a1060e 0xd960378ec6860f 0xd4c1b2830710c5 0x2f4406d87f9123e)) (q (w 0x2bac02142ab8556 0x3562155c2ab060f 0x2fac42543658b02 0x2392155c2ab07b7) (w 0x22d468281451f46 0x1f747af8c2710aa 0xdfc47f8799071e 0x27bc18f81d506a6))) (q (q (w 0x233c1b88aa7124e 0xc7c0ea849f124a 0x784771898287d7 0x101649389c70086) (w 0x35c241cfa71351 0x2fd206bc997080a 0x1afc45a88470e26 0x10161a9851b0aa2)) (q (w 0x1eac25fc69d1351 0x13340ca44d793de 0x27bc1f584be832b 0x39405d809a87d7) (w 0x6f4223845301c2 0x139c69088cf0792 0x1e641a984051bf6 0x1d8472082af1212)))) (q (q (q (w 0x260c4e381e11122 0x6544f78927026a 0x212c06b84d707d6 0x23fc4e3804317d6) (w 0x10c5f5884b06a6 0xaac5758927138e 0x2cf206bcbd101b6 0xb6460a82a1020e)) (q (w 0x26e209ac8910632 0x1a7409a8927000a 0x14a45b6413593de 0x5ea0cac783151e) (w 0xa862ae8a131a42 0x3b9412584831305 0x10c4e3899710f6 0x351472942ab863e))) (q (q (w 0x260c03a8f37116a 0x13344e38d210f56 0x3f479b88b48793 0x290c4c181a500ea) (w 0x271c26683c902f6 0xfae47f88d68793 0xd4c47f440580ea 0x120e1258c12888f)) (q (w 0x224415583c91352 0x4d402186ab063e 0x2f4406d89b9124e 0x92c44a413581ae) (w 0xaae44488851a3e 0x35c5e884831235 0x2f0a1e4c319063e 0x92c4b644838496)))))) (q (q (q (q (q (w 0x10c4ac89531a3e 0xc6418f8482897f 0x28d409283ac8907 0x31943cd879f0faa) (w 0x120c68f83531386 0xc7c18c84bf0086 0x2f2c7388bba824b 0xa741ca82ed0f02)) (q (w 0xd3c1a38231057e 0x17c474780631572 0xeb63088b4a80c7 0x49470680631341) (w 0x4d45e880db0b96 0xaac1e483190086 0xc7c09a80db0792 0x8ba031c3190086))) (q (q (w 0x31941ca8bbb19ae 0x17c40f087990ec2 0xf7c7b34125857e 0xf2677288808557) (w 0x120e44488150556 0xa8225fc3f310e1 0x1ed41e442a1899a 0x12fc15088150906)) (q (w 0x21e44448d1f112a 0xc7c09a8bd101b6 0xf2603183190086 0x172c092c6ff0249) (w 0x13c411883190086 0x25ea241c13500c6 0x25644e682ab0f8e 0x290c4bd44bf931e)))) (q (q (q (w 0x273425f87c70d1a 0x36c2418959131e 0x13c411883190086 0x245a241c3c900c6) (w 0x24b448981491486 0x52448b44bf8d1a 0x246425f892d0556 0x36c2418913123e)) (q (w 0xc64021813517a2 0x52603184f10462 0x13ec4bd83cf15a5 0x27345c788c91f52) (w 0x133402183511572 0xaac09288ae8557 0x4d40ea80db0b96 0x13c411883190086))) (q (q (w 0xaae1e480630292 0x34841ba8f2d0fa1 0x2a0c05c87151476 0x227c1a884fb1a8a) (w 0xc640218bd10556 0x18c0a482a1099a 0x52603a8afe80c7 0x18e03180d71825)) (q (w 0x1aaa155c0b909f5 0x87454d406380c6 0x10a1e4c17b003a 0xde45674483800a) (w 0x121c5d644bf868e 0x13662988df289af 0x144615f8ab70085 0x26347728fa712f1))))) (q (q (q (q (w 0x14441a888ad0542 0x347c4de824b133e 0x1aac18f83190086 0x4d403189b1123a) (w 0x18e06d8bd101ae 0x2e9c2608bad106d 0x29d43cc87dd10c2 0x45c5b1835305e2)) (q (w 0x3b944bc8bc707be 0xbc04d40d783c2 0x2b605684bb0342 0x2aa45418e130f12) (w 0x82c23b84171dc2 0x8ac43088c7055e 0x1d843ee8dfb1c82 0x17dc03a88ff0f32))) (q (q (w 0x8840f088f307e2 0x26fc1848887099a 0x198c352832f06a6 0x26c406b898d178e) (w 0x25e209ac06301b6 0x35c4c681350f56 0x35e06d89b100c6 0xcc209aca4f0fb9)) (q (w 0x2f4448e40d781ae 0x18a06bc30701ae 0x2b1206bc0d71aa6 0x1e644238b3f0c22) (w 0x6861a98a750e26 0x2272150c2ab01ad 0x394c6904195832a 0x19541f285d88557)))) (q (q (q (w 0xcc61db8d10865f 0x34a43468d311ca5 0x2d5c24143b78666 0x10c1a981948a23) (w 0x305443f8b46832b 0x14440ca831905b2 0x65606b852901b6 0x227a28bcbe315ad)) (q (w 0xd141ac82fd1a16 0xc6416c8c150a2e 0x35c2948195172e 0x247c2888888832b) (w 0x35c1848bd1032a 0x144448b419581b6 0xc245e881951102 0x29a0cac0d701b6))) (q (q (w 0x216c28d87eb0cea 0x1f7435f82e1142a 0xdd43cc88470626 0xbc451d8a750e26) (w 0x3b8423b8f010c62 0x2ea41a981e11182 0x1eec02189170fc6 0x1aac18c831d0542)) (q (w 0x25dc4738975099a 0x1a9403180db12f6 0xd4c20240a7832a 0x28ec28f82da8a23) (w 0x98c2198b5b07a6 0x13e477083690ac6 0x133415084771a8a 0x256447b898f1192))))))) (q (q (q (q (q (q (w 0x10c5d483530a22 0x8c403180db000a 0xe8216dc0d7032a 0x376c44f8609021e) (w 0x2aa427d87890ac6 0xcbc5d488bd08ee 0xc6415087bb0086 0x236448c86ab099a)) (q (w 0x35c03180db05b6 0xb4405642db832a 0x2aa4414878910a6 0x1e6423b8ee10fba) (w 0xcbc5d488ff10e6 0x133443f82a11592 0x21e440a87bb0d56 0x36c16d8aa51112))) (q (q (w 0x2b6053819500c6 0x221448d85110905 0x35c06d80ad1342 0x29e5e88309014e) (w 0xaac0d280fd0ff5 0x133415087bb065e 0x3cdc77288b91336 0x272c00280750086)) (q (w 0x26b4184889501b6 0x18c35286e3130e 0x1b8c0538f1501ae 0x1634e80630d4a) (w 0x29e5e18b5715a1 0x21b2056cb5701ad 0x17c03780bf0982 0x272c412892b1302)))) (q (q (q (w 0x1a9437180db015a 0x10c0028bd100c6 0xcc41d140ad95d6 0x33fc19e89950cea) (w 0x11dc27e868d0b0e 0x266c5d488c31486 0xf7c4778b63015a 0x1b8c06b80a709e2)) (q (w 0x10c00280630d4a 0xaf456740a795d6 0xdd41f18ba710be 0x205c29c868f1ed2) (w 0x2ba44558609076e 0x38345d48353118a 0x36c4d689a11236 0x10c35286e301ae))) (q (q (w 0x18c355831d15d6 0x1a7400280a70f56 0xdd405c8f2c800b 0x29b46e084111012) (w 0x111c43787990982 0x784545805f00de 0x24b41a984051312 0x10c3318bb517a2)) (q (w 0x273406b86ab0632 0x1403186a501b6 0x4c41338592814f 0x1e6439b87f3108e) (w 0x14c45fa88ff0e26 0x2622056c1e106a6 0x2b445d83b7103e 0x29c5e8892d03c2))))) (q (q (q (q (w 0x273406b8b57133a 0x10c1a989e701b6 0x143318bb515d6 0x143b180630d4a) (w 0x18e08e8a56800b 0xc02053c35305cd 0x2022056c2dd01fe 0xe8a05cc08900fa)) (q (w 0x35e09f861f00f2 0x36e0088e530915 0x7208ec2c31471 0x767c78a13021e) (w 0x29920cac34f0e59 0x6e479441a5899e 0x99e6048c248373 0x38020b9c55f02e5))) (q (q (w 0x2eb2150c5970a06 0x4479c42ab9bf2 0x44c58a8de085b7 0x5c6ab42dd992a) (w 0x1554750854505cf 0xb9e00d82e68663 0x250213ec1c304f9 0x191c39143698972)) (q (w 0xb6e00b82da876f 0x1d02202c5b50b25 0xb9a144c2890526 0x1c8a223c54b0abe) (w 0x1446244848b8c9e 0xb9a28bc3471475 0x68229cc5470ab2 0x12c417341a18dd2)))) (q (q (q (w 0x2fbc4fc8ec48a8b 0x16d639b8d008ab3 0x26242e7c0051cc5 0x17c67bc897c8bdf) (w 0x22ea307c69b13dd 0x3d8444546298d36 0x1434d89d28c6f 0xed47b28eaa8cb3)) (q (w 0x161c60e465f8966 0x155413e46618e42 0x151c2cd84e884fb 0x3dbc490459b8d5e) (w 0x39541f7466f800a 0x1af6266875e8ceb 0x1b062a3842912a9 0x2942361cf1f1a25))) (q (q (w 0x30b402146c78ab6 0x1b561ec8cb08d9f 0xaaa38ac3d91b15 0x1c94393472d9b52) (w 0x28c66488a10782 0x10a392c1b51ca6 0x4440214727962e 0x168e2bf85a28223)) (q (w 0x10a38fc4b70e3d 0x2f6402141038206 0x60e08481828ebf 0x1ed60558c8f1665) (w 0x1f1e11f82f90485 0x10a0f7c1ef0085 0x7ec02142ff85fe 0x1f464fe804283f7)))))) (q (q (q (q (q (w 0x10a17ec2fd0085 0x42c02143198632 0xc0618080428217 0x452181c3030085) (w 0xb9408c411585ca 0x43608680428233 0x10a08dc2e50235 0x3dc02140fb81f6)) (q (w 0x3fe07f804281ef 0x10a083c1070085 0xbe402141138226 0x7d60fa804285f3) (w 0x10a18ac3150085 0xb640214317862e 0xbce179804285b3 0x10a17ac2f50085))) (q (q (w 0x7f402141f783ee 0x806100804283fb 0x80a192c2e50649 0xb94104420385ca) (w 0xdb61b680428413 0x10a1b5c36b0085 0x2f5402147e39716 0xd8e1b180428fe3)) (q (w 0x10a3fccc0b0085 0x2cf402148059616 0x207e6108042903b 0x10a412cc710085) (w 0x288402148299092 0xdce17283729087 0x10a424c2e51b41 0x2c8c021484b95fa)))) (q (q (q (w 0x21566e7804290a7 0x10a42cccb90085 0x2bec021485f98fe 0x218e1728c6890c3) (w 0x10a1a1c3430085 0x2a1c02148719c36 0x21e6611804290ef 0x39b243dc9630085)) (q (w 0x3bdc021487f85ca 0x92e172824a9103 0x18ea39cc2e50e71 0x914021463b85ca) (w 0x22167b58042848b 0x10a416c82d0085 0xb9469d483b9076 0xbee17282fa910f))) (q (q (w 0x10a103c2e5040d 0xb9411a425784ae 0x22561728c3c846b 0x312244ecae50085) (w 0x203c021489f85ca 0xab617282ac901f 0x10a456cf810085 0x367402140f181e2)) (q (w 0x19e1728066917b 0x10a45fcf870085 0xc84021427184e2 0x1b3636680428643) (w 0x106a056c0ad0085 0xb7402142e585ca 0x10e3e3804285bb 0x106e4cc80051321))))) (q (q (q (q (w 0x1f1e1168bf70801 0x235e2a4855b05cd 0x26aa46cc7a101e5 0x2b0463248dd97da) (w 0x1296252854491cb 0x16b22a2c35311c9 0x219c74c8a811d66 0x10241f1889c90cf)) (q (w 0x3d22473c2570b5e 0x44c02084eb08b2 0x10612b896b0402 0xc1222cc8eb1309) (w 0x35dc28c43058696 0x2d41ca434b87be 0x283436540b581a6 0x34a478e44eb8a62))) (q (q (w 0x1b2e18b87d08a33 0x27cc3e8ce0711a1 0x6452486fa91d3 0x3ddc4ea46fb899a) (w 0x23b65528f8491d7 0x2b6c4048d531e69 0x13345428e3311e7 0x198c17346fb8df6)) (q (w 0x15042a686bd0862 0x154c39044318df6 0x356c71845418a86 0x1af62188d171c6a) (w 0x38c46a283711e3d 0x3c424146fb899a 0x23f632d8de691ef 0x217a3ffc68d0ffd)))) (q (q (q (w 0x3b742d6485f838a 0x20409f4903948a 0x40407a84269213 0x24460028fac921b) (w 0x185a30ac7930c29 0x244e34d89a3000a 0x104a48bc1f70b91 0x24444d549199ec6)) (q (w 0x247616187409237 0x247e4d580051931 0x34f2490c913135d 0x33bc4704927820a) (w 0x1582470cf5b1b46 0xd7c52e492b8892 0x112c23882da925b 0x1a341dc85c1081e))) (q (q (w 0x368c7ad8cef099e 0x322417348e191c2 0xee4781854d111e 0x368c56d80811a2a) (w 0x3222447c8e1121e 0x1424495492f8952 0x1c5427e840b0a72 0x88c38ac08107c2)) (q (w 0x2b6c44780811ace 0x249c68a890f1b46 0x13aa499c3b911c2 0x26ec45b89f119d6) (w 0x15bc51e44eb8d4a 0x22dc4f888d1125a 0x6ac18f856f9376 0x13aa496c91b0272)))))))) (q (q (q (q (q (q (q (w 0x24b43558cf70de6 0x132417385090a1a 0x1fe423880590a72 0x223c38a851b1a7a) (w 0x249c4878da315b6 0x112424389330772 0x20420788e11a2a 0x23844878da315b6)) (q (w 0x2b6c04084130772 0x238448783b91b46 0x102404083a088e3 0x25c44344c98826) (w 0x3d6c1d083a5081e 0x243c1dc87f91b46 0x19d42b744eb91c2 0x1e2a09cc91b0272))) (q (q (w 0x5140e481b106ea 0x27c445b89bb0272 0x151c1f080590612 0x359c20785090a1a) (w 0x1fe42758081002e 0x121c28d8d3d124e 0x130425e8d150892 0x238448784c9094e)) (q (w 0x11c47ad83b91b46 0x103c1f082228273 0xee409c80811ace 0x158404b887e8273) (w 0xe8421783a5081e 0x132422484bd0272 0x249c68a890f08e2 0x3d6c6d188e10ff2)))) (q (q (q (w 0x189c5e241398772 0x26b20d8c5611d2a 0x338a0e4c8ab1562 0x27cc4f888b70ada) (w 0xc3a238c6770d4a 0x11c44da82390466 0x11c45e889ba88e3 0x16bc11184bd1236)) (q (w 0x26407684fd0d26 0x142c69e802f022a 0x6c426785090a8e 0x112425e84c1094e) (w 0x4e41dc840f0812 0x34f40e98d1c8893 0x2ecc2b084cf0a16 0x11c678b83ef1e32))) (q (q (w 0x6c2264c6971161 0x36241dc8d5d1e5e 0x13245588ca909d7 0x88a264c58d07be) (w 0x13240e486271a0e 0x72622483b90d32 0x1122250c54f0941 0x11c60e484a108e2)) (q (w 0xee43e286b30445 0x11c42a686991e06 0xbc0338d3c88e3 0x26ca033c3b9011e) (w 0x11c421883df0d2e 0x2ba20e4c4490392 0x14242b08eab03b6 0x80a238c43109d6))))) (q (q (q (q (w 0x3aac355841f0cbe 0x22dc23889ba8943 0x104c01884a113e2 0x14242b0892b1d56) (w 0x10c41ef84eb1552 0x11c60e484490772 0x72623881c90505 0x3c5c31386e30cf5)) (q (w 0xfbc203847b1aa6 0x11c40e480051d5a 0x15820e4c3b90892 0x1a340418c3911c6) (w 0x227c69e8d9905ca 0xee40e4800b055a 0x3b3408a41c98272 0x139c277868d09a2))) (q (q (w 0x72609c83b90392 0x30e40418d63002d 0x1a3426788490746 0x3d6c2738ba31ade) (w 0x100a172c1c90772 0xb6c42483a3094e 0xfbe1dc8f5b09a2 0x100e00b84a70b05)) (q (w 0x1ab42ec8e3712d5 0x19dc04c82390466 0x2b8c2e084c10ce2 0xe841d2840f0812) (w 0x3d6c1f78d3d01fa 0x156c2a484030272 0x2661dc81c905ca 0x152404c80671231)))) (q (q (q (w 0x19e1dc81c905ca 0xb6c20188810855 0x2afc69e81a50d1a 0x19c12b8f5b0222) (w 0x12f40d840998772 0x10ac1d1840909ce 0x95c7ad83a1084e 0x26604c83b900ce)) (q (w 0x69620184b31eb9 0x6c6440868d1085 0x6c41dc81a50131 0xbe475d409980ce) (w 0x6c43478d3d0b92 0xee403382571eb6 0x283a0d2c099099e 0x27c44dd89f30ada))) (q (q (w 0x69430882231236 0x121c28d8f2f1e06 0x10bc27c85af1eba 0x142412b8f5b0362) (w 0x133c1dc806709ce 0xbe42e441a58132 0x72635286ab0cee 0x6c42178f5d034a)) (q (w 0x133c69e82571eb6 0x6961dc80670132 0x26ec4358b8917dd 0x103c11189011126) (w 0x16bc27c81c9034a 0x146c69e8f030272 0x121c26784e70a12 0x2642178f5d0982)))))) (q (q (q (q (q (w 0x19c12b8f5b0362 0xbd434941a58772 0x139c28581a515c6 0x19c04c84cf1a7a) (w 0x133c16d40678772 0x3c645f6409989a2 0x6c634f89aa834b 0x214c1a180ff12d5)) (q (w 0x88e07e8d748393 0x1574119c54513e1 0x88c19984e71202 0x19c4f583b90d1a) (w 0x156c2ae8b068447 0x88e11180670772 0x20c0298325061d 0x88c273815d0d22))) (q (q (w 0x4e403389eb0772 0x88e3468b0682bb 0x13bc69e8abf0aba 0x19c1dc815d0222) (w 0xb6e478866c82bb 0xd446328eb10129 0x17c09b873d0f3e 0x4e4449815d116e)) (q (w 0x722172c06713d6 0x2fba0e4c9290106 0x35217ac79b0faa 0x156439d81690e52) (w 0x127417a8eb1026e 0x17947474169857e 0x2b40ed80f113aa 0x2e4c63242f59126)))) (q (q (q (w 0x1f44b582f5068a 0x7240b4886b0112 0x224c0ae88b700be 0xb9403389eb0272) (w 0x31b41ac8be682d3 0x22dc28d854f13e2 0x7260b489bb02ba 0x1e744108bf113e5)) (q (w 0xdd42e38d4d0c22 0x1a3454d831305f2 0xb0416c81c91a2a 0x1f402989d510d6) (w 0x4544808adb11ce 0x27ac1dc8f5b005e 0x3c0c252815d0272 0x1f60b489bb00ce))) (q (q (w 0xefc22b82231a79 0x26ec03383b900fa 0xb0c50c407d82d2 0x19c4f58a5d0f32) (w 0x13446d889f106be 0x1f412b815d116e 0x7260b489bb0772 0x27ac0e488e50129)) (q (w 0x36c44f8835f00ce 0x95c0ae88b709a2 0x5a44dd83b900fa 0x212c07f8ada80fb) (w 0x14ca0aec0671bca 0x1020b4c9d50b5e 0x102c2a78dd907ba 0xee40338f03094a))))) (q (q (q (q (w 0x1a4475d404180fa 0x95c2058d1505ba 0x3d6c78184a50082 0x10603e80670772) (w 0x4c00582d91d75 0x2184277400b9eb6 0x103c1dc8f5b0016 0x2fb2005c07d0772)) (q (w 0x22b44b589ab1ace 0xee434884d1099a 0x3b6c306401380fa 0x146c16c82fd068a) (w 0x19c4f582bf0016 0x1320e4c0411376 0x1e6c30c81210faa 0x286426c860d10ae))) (q (q (w 0x24bc29c89f106b2 0x156445b896b10d6 0x724088811301fe 0x1f44ef89690772) (w 0x2c28d80411376 0x27ac15f81391126 0x2a140ae404180ce 0x4e00980411356)) (q (w 0x245c12284551611 0xee400580131252 0x25aa005c07d00ce 0x2b4021811300b6) (w 0x18f46be82790602 0x3d0c4b5401388aa 0xc0405681130083 0x4c021c6d30706)))) (q (q (q (w 0x7dc48b8ae30d1e 0x4e03e80670772 0xc040888df3116d 0xee402189f11afa) (w 0x146c03e806713d6 0x115430880131252 0xe0c12b80408027 0x4c10081fd0c7a)) (q (w 0x115403e80670772 0x1a3c1798ae28027 0x27546f281b08083 0x17042e485af05f2) (w 0x2c1dc80410026 0x2c17c81a48027 0x2e0098d8f1356 0x1060098d8f11b9))) (q (q (w 0x10347be84750131 0x3d6c44e83e31c5a 0x10426880670772 0xee40058df11bbe) (w 0x5a2005c01300fa 0x19c1dc89f30d36 0x4c6c782828027 0x2c1258bec8027)) (q (w 0x13f2005c1390026 0xe0c1ec840b08e6 0x4c03e83b91b1e 0x4c00589aa8027) (w 0x4e14981ec8017 0xd4c1cb826b167d 0x10e2ad8c7a8083 0x13619f866f1251))))))) (q (q (q (q (q (q (w 0xdb202dc4970e45 0x385a03ec34505d6 0x284459987db0de2 0x1b9c6934099800a) (w 0x4466378d7a815b 0x39d203ec71300f9 0x2452090c915000a 0xc6c0a341398af6)) (q (w 0xafc161804d10d6 0x5760878724828f 0x224a0b4c0730e0d 0x44d741a58d2a) (w 0x2d5c4ce4001933a 0x211c66e84e08363 0xbac3c18713151e 0x1a1c36b41c986a6))) (q (q (w 0x281c46c882683ef 0x1cea0fec2bf1afe 0x2a7c09b85cd1dd2 0xafc2f2807515a6) (w 0x4ac00180768403 0x20d43d082b88447 0x20cc51a882b1416 0x95e2b88a24848b)) (q (w 0x3a12135cf630815 0x2c44602427988a2 0x23bc67e42b991be 0x1a243578d468583) (w 0x14742938cc485bb 0xb9648e8e1114e2 0x132179c8151331 0x28dc090407f80fe)))) (q (q (q (w 0xd7c29886c485eb 0x906120804c85f3 0xb0627880b30581 0x384a17ec6571af1) (w 0x1c8219fc5870b0a 0xf842668d5d0b36 0xde415b87748687 0x3cec71d8391072e)) (q (w 0x27cc02d89ea8743 0x178c2fc89d4877f 0xf8e1f282e687bb 0xfbe465869b11a9) (w 0xa12201c005188d 0x2762203ca1105a2 0x27d44f789cd105e 0xc6434a88d0881f))) (q (q (w 0x3634468444991aa 0x11264698449054e 0x13c447b887b0099 0x112622488c707de) (w 0x112622487c91189 0x3302228cd391295 0xd3c71d8a5718b6 0x115e62286da88ab)) (q (w 0x5ca238c1bf0c3d 0x23bc71b41738852 0x11ee34b896a8853 0xe7a250c0051461) (w 0x12844b583cb0852 0x75c17843cb9d22 0x2b7c0f088070e26 0xe9c5e8804d0906))))) (q (q (q (q (w 0x208c3f388f3106e 0x33cc48383cb000a 0x2f1c48541d7873e 0x33cc4838adb03ae) (w 0x75e1cf8aa5073e 0x1474542f18d32 0xe7c17889070797 0x14a45b741d783ae)) (q (w 0x1fec47988370fde 0xe942dd81d71aaa 0x2bd430242f195b6 0x205a12fc25f099a) (w 0x355412f83cb8796 0xe7c0eb83a50b76 0xe7c66a82f115b6 0x23ec0028f3483af))) (q (q (w 0x3e1412fc7851012 0x1a645e3891485e3 0x10ac56d82f1102e 0x1fec12f8427085e) (w 0xfd61fa8596873f 0x1292214cdcb0099 0x6412f44a5897a 0x97e2c38d508033)) (q (w 0x13ca19fc581067d 0x6d425a44a7800a 0x36e08780da8967 0xda225ac425187d) (w 0xc5c45f43698aaa 0x7560ea8c748993 0x23d2267c6070ca5 0x146d244d18862)))) (q (q (q (w 0x3be0778b3489b3 0x128a275cf5b1cf1 0x6fc06b44a38a52 0x47624e811c81af) (w 0x8d2144c2910511 0x31432e42358862 0x13be1af8cd8818b 0x132191c3230099)) (q (w 0xb3c02642cd859a 0x7c60f8804c859f 0x1320f7c1ef0099 0xb4c026431d863a) (w 0xb26164804c85a7 0x132163c2c70099 0x25c02640918122 0x22e045804c812f))) (q (q (w 0x132043c0870099 0x20c026407b80f6 0x7d60fa804c8107 0x13218dc31b0099) (w 0x8440264315862a 0x84e109804c8423 0x13210cc2190099 0x7cc0264217842e)) (q (w 0x7e60fc804c83e7 0x132047c08f0099 0x85402642398472 0x8f611e804c842b) (w 0x13211dc23b0099 0x8fc02642438486 0x87e110821e809b 0x822101c2210405)))))) (q (q (q (q (q (w 0x88416a42098442 0x26e110809a847f 0x15a2110c2210649 0x129420442d58a3e) (w 0x1a6c34a8120864b 0x10ac21784271012 0x171413f82028243 0x47c6d5427f8b82)) (q (w 0x109e19186aa8813 0x482215c2170bad 0x20da090c12d154a 0x2b6c1cf8b570342) (w 0x3b9458f847b0fd6 0x1f9a0d0c39f03c2 0xe940eb81a104fe 0x208c0028f588343))) (q (q (w 0x7842fa889a84ff 0x6860d0827e874b 0x1ab213fcb57073d 0x20dc374842f863a) (w 0x25ac56d81a104fe 0x37b47c141a199e6 0xe7c1a9839f15ae 0x13340eb8d130a36)) (q (w 0xf2c0d0c1a10fde 0x6860d088171cf6 0x33cc0ebc4a112d5 0x282c702824484ff) (w 0x28d42cc84611056 0x70c61742459066 0x8e01182ec873f 0xb4c1e5c2170099)))) (q (q (q (w 0x12866cf827e88f7 0x128211cc0310472 0xc3a250c31b0116 0x21c07244f38636) (w 0x2a32052c0a5059a 0x149c0b8843b0882 0x9a41cb443b868a 0xbac40282870ee6)) (q (w 0x1e8448389df029a 0x5c401087030e26 0xd143a5816f01d2 0x4dc02288b70a56) (w 0x53639f807d0262 0x1e840a8832d0721 0x5c401080090e86 0xd143a5816f01d2))) (q (q (w 0x4dc02288b70a56 0x53439f807d0262 0x27c067838c8013 0xe3204fc021068a) (w 0x64c21d809f04d2 0x3a4388871d0012 0x14ac0b8816f0042 0x22dc09b8131008a)) (q (w 0x1e8439f874b00fa 0x15c44824009868a 0x982010c5990b2e 0x2d4203ec2cf0592) (w 0x784174878117f6 0x284424b87a8813f 0x33b2067c9bb13d6 0x50c6ff83e1042a))))) (q (q (q (q (w 0x23a20a6c31b012e 0x4e20a8c9f106a6 0x2a1428c41398afe 0x64e266855d14d6) (w 0x4c4091811f02d5 0x64c4cc895b18fa 0x1d3c3898a3515ee 0x214442787a10e7e)) (q (w 0x27c41bf896913be 0x381c1a783471752 0x11920b5cb8f116e 0x32045ca85971986) (w 0x12347414269833e 0x1cd43a6859704d2 0x4c439f87fd1902 0xf0408784ec84d3))) (q (q (w 0xe2c4cc82e9899a 0x2ec10f438d884a 0x10ee1638c868783 0x146072805101c1) (w 0x26a01bc0370405 0x3d413f40e1805e 0x13b610a831088cb 0x13346848d451c89)) (q (w 0x142e1a78b2e8a13 0x1192286c0910289 0x5060a281411b6e 0x2eb413f446597fa) (w 0x16bc32d847504ce 0x34a2133c3df1bce 0x56458c44759ca6 0x1466525821e82b3)))) (q (q (q (w 0x342228fcb53100d 0x22c726453394be 0x352415683ec8a8f 0xd6461443ed884a) (w 0xf161e28a048a93 0x2a6a20fc41f0405 0x158618d8a43042e 0x13cc12182df00f9)) (q (w 0xed469b45698636 0x15b60598266876b 0x75a2b7c31d0d55 0x160e7c78a13021e) (w 0x1112250c2170941 0x90a0d3c385034e 0x166e188830f0d6a 0x3dd22e6c21104c1))) (q (q (w 0x85c5884605800a 0x183603d8c9e8c0f 0x8f2120c59b0481 0x6211ec30b0536) (w 0x3a5a007c00f002a 0x6c13f40158426 0x150c00cc011002e 0x89c0e8429b8aa6)) (q (w 0x1a1c03e85c11aaa 0x3c5298a91066e 0x15fc4b9430b8c4e 0x19f47858682866f) (w 0x84c32b82c90bb2 0x233415180c68a87 0x336c2d58d511532 0x682063c57f07ca))))))))) (q (q (q (q (q (q (q (q (w 0x46008801b002e 0x6e170811514b1 0xf022a9c7e10031 0x2a5c2a943c18182) (w 0x18ac6814553948a 0xb34142459b83e6 0x170a2d5c1f30152 0x186631a85c383e6)) (q (w 0x1fe03f808b0341 0x2072045c1ef0fc5 0x1c0c38740f781ee 0x25fa30fcacb03df) (w 0x85445e463d9cb2 0xdac0454653862a 0x39dc211408b862a 0x28c04380dc86d7))) (q (q (w 0x14a41228b5a8147 0x1622122c6a306a6 0xc6c0a2458989aa 0xaec0368aca8cbb) (w 0x197e06180188577 0x28d441a873f0b71 0x18f42dc466f9066 0x19d62468cc08ce3)) (q (w 0xddc22a836b072d 0x19d43de870f06f6 0x322c41a87a1193a 0x28d4640882b145a) (w 0x228c3b744559066 0x320c0918c730e2e 0x9943e58c8b004a 0x19de252883c8ceb)))) (q (q (q (w 0x19b22d5c6350b55 0x18e35d8ea500c6 0xe6c142844b0989 0x9021cdc0a901ca) (w 0xcf410b831b0942 0x12dc00c444b8b5e 0x2a416680e4898b 0x84c12140e5836a)) (q (w 0x1ec73342438592 0x374210cc3e90432 0x3c444ab42c98ece 0xca47a8467b9882) (w 0x1ef433d837706f6 0x260c6408c9b1412 0x20cc51a845108aa 0xa8c10f467d8d46))) (q (q (w 0x1a4e0df8c7a8d07 0x28b4631469f921a 0x1aae2fd86a31056 0x732356cf230db5) (w 0x19f2359c2bf1cca 0x39ac33d467d9886 0x1c4c5ba870304ca 0x47c091806b0f42)) (q (w 0x1a8c665875b106a 0x1e9c565839480d7 0x1e8415f82651996 0x1a8c41a87130e7e) (w 0x30c418046b58bf6 0x15c34146bb821a 0x326c50487bc80af 0x28b464546839902))))) (q (q (q (q (w 0x8bc14880468d8b 0x188a023c1e11692 0x1a0c3b9422f86a6 0x1a0c33d462386ee) (w 0x28b46458833146a 0x1b2233dc6a31056 0x21c56d46c980e2 0xc6c28446d380f6)) (q (w 0x332c08f861e8a13 0x20d438987a104ca 0x48c036861f8d46 0x20d439f8ccb026e) (w 0x2ac30646e38d46 0x1bce0ae801904fe 0x3f46644707836a 0xfa45cf827f074e))) (q (q (w 0x1c4626684ff079e 0x20cc51a82a1199d 0x117400c42a18d46 0x1c5e08788a08e2b) (w 0x2d341ca837b0609 0x282421187bd0652 0x1e842ff82d5064e 0x20cc51a8f95106a)) (q (w 0x42409042d5959a 0x142410b83108243 0x298c0d043058636 0x1ddc68082c48343) (w 0x282c1cb80411a66 0x20ac1bd87a10e7e 0xd4c3518957106a 0x15d422a899c864f)))) (q (q (q (w 0x142664e80f288ab 0x27d238ec8d51186 0x1c74577899b0a12 0x20d43d08ce508aa) (w 0x39640ec8833146a 0x115635188311042 0x115622a824518a5 0x67c0ce80e9029d)) (q (w 0x1c4c51188ba829f 0x3a1c4ce419d906a 0x2a34225895e833f 0x125c34a899d033e) (w 0xbdc22a81d91c32 0x404404445590fa 0x11fc2ed450981ea 0x13cc54d868f09fe))) (q (q (w 0x38641f2831b042e 0x3d2c22a801905ee 0x117457782e688ab 0x147446a877b13ea) (w 0x33943388c9d194a 0x25c44ce849716b2 0x20d439f84f113de 0x208431e8833146a)) (q (w 0xbb2338c6a31062 0x1f4c5e0875304da 0x1a54338426d804a 0x252c079467188aa) (w 0x165a38ec9831312 0x11438e8b6b0e36 0x327463e875b004a 0x252c4c489830262)))))) (q (q (q (q (q (w 0x20d439f87a112ea 0x20cc51a882b145a 0x1a8c41888210c7a 0x27bc0cf8b588e37) (w 0x1c6c338871d8d2a 0x11543518833146a 0xf3c1d78b9e88ab 0x112c54d895f09fe)) (q (w 0x158c70c831b042e 0x1a544ce889719ca 0x16bc30c43af83b2 0x18cc060868108da) (w 0xabc4af81b5089a 0x13f42358cb710de 0x1dec4fa805f00e2 0x19bc652875b11aa))) (q (q (w 0x10cc21284f1133a 0x18f43dc858d08aa 0x34ac24b88311042 0x2d64281851b0ac6) (w 0x33943518833146a 0x3394079800f075e 0x1e8422a84331a56 0x20c4410863d106a)) (q (w 0xebe7a581d90d46 0x1a8c4198a350e39 0x1fa1d7cf4b075e 0x109610b85691b3e) (w 0x225c0078e190636 0xc6c09e444d875e 0x115632f80e2827b 0x27d2226c6950899)))) (q (q (q (w 0x122400c8ca515de 0x1dec1fa456988ba 0x15a426f851d09c2 0xb4c46a81b51b0e) (w 0x13c44f3886f0cde 0x326c4158a2d1916 0x1c402f8833146a 0xfd6351875b0d2a)) (q (w 0x11560da8d8708a9 0xebc22683f518a5 0xfd61698454875f 0x137a1d7c3af1e95) (w 0x20ac5168695033e 0xebe62983af0d46 0x361c22a84af0031 0x40409e444d85a6))) (q (q (w 0xc34170807f04fe 0x1fa2b4c31b09da 0x1220c4c18902a6 0xd3c175463d8f62) (w 0x189c30c846c8cbf 0x27d42d787a316ca 0x3c2f38f530be6 0xebe1d78b570d2a)) (q (w 0xebc34a8ebd1175 0x161c1eb43af98a6 0x19be61a821e8bcf 0x18d457785e705cd) (w 0x2622f3c00f0c66 0x27a446a8611191a 0x20ac516858d0cfa 0x125c35188311042))))) (q (q (q (q (w 0x8c4007898913de 0x1aac4fa409989e2 0xebc04c89ef075e 0x1b5a04cc6951c32) (w 0x3dfa338c68906de 0x1a540ce467d801e 0x26604c819d8d46 0x346c233829514ad)) (q (w 0x34c1a3834f0802 0x1cc24c8cd31936 0x34e15e87dd1a9a 0xddc1948e7d072d) (w 0x1e8433d868306f6 0x1a8c4198a35106a 0x5e47d58018852b 0x3041eb81a90b0e))) (q (q (w 0x6d4599836f070e 0x301a0bcc00f15de 0x12bc06184450b0e 0x14220d4c00f036a) (w 0x2ac25d86930372 0x2bbc0bc80190abe 0x2d5c4fa467b8352 0x235478288970cf6)) (q (w 0x1e84069886f052a 0x20ac51688350e56 0x1a8c4198a350f72 0xebc22884f10462) (w 0x241204cc6950132 0x108a069c5710742 0xa562b384910742 0xe40c6803708ad)))) (q (q (q (w 0xde36d818f0d0e 0xa8c3408a890625 0x63a0c6c387035e 0xcf401c8b33121a) (w 0x18b42d78d070f46 0x7446834039801e 0x2d9465386270072 0x6e42af869e8073)) (q (w 0x5e457780d90032 0x3c01c88c90352 0x2fa41c08a5681b3 0x7462af80188373) (w 0x2660ce80991e95 0x224a0cec76313e5 0x9a2151c31d0636 0x1dbc2b9861d0812))) (q (q (w 0x149c28e82b506d6 0x28d42dc4381892e 0x1e6c3cf87d50743 0xe5428583808813) (w 0x99431143818812 0x1cdc53a837b0812 0x4c4102873f0ffa 0xe0628b8380840b)) (q (w 0x62c0758b050231 0xe145998e810c72 0x3c05581b5070e 0x84459986ac8847) (w 0xc34188868b05be 0xdac22e82e70846 0x197a173c00f055e 0xe541e8879914ea))))))) (q (q (q (q (q (q (w 0x2bbc43782e70e82 0x145c1c088d505ca 0x147428d84db09e2 0x4b44f789710a4e) (w 0x2104321877a85cb 0x257c36d86111402 0x8440158b33139a 0x235418683110d16)) (q (w 0x149c28e851b09e2 0xae007849712e2 0xc4413182df0b99 0xac1028acb061a) (w 0xdd427681a1003e 0xc744ec819d05ca 0x27cc4b889ef000a 0x27d42788231001e))) (q (q (w 0x191c02d401f8a52 0x197c52b402b8ae2 0x1d043cc864914ea 0xac3de836b1d6a) (w 0x199202dcdaf0a2e 0x295c3c9819d8c8e 0x1b6c13186111c92 0xb7c1088b3304c2)) (q (w 0xdd418683110d16 0x686007837d06f2 0x125c0028daf00b6 0x1d041318ef2840b) (w 0xac02d836b14fa 0x25a446881a10a2e 0x125c2788231040a 0x6862b883b680b7)))) (q (q (q (w 0x149c28e851b00b5 0x21aa02dc3f1003e 0x2724680867d0bce 0x190460c87d513aa) (w 0x3ad43a087990f36 0xac28b87bd06d6 0x1bc44b484f10462 0x158c4d342058b1a)) (q (w 0x1a4436c84f90012 0x275410b83131b66 0x1bc410283750d36 0xc74151896911a2) (w 0x14742c6851b00b6 0x125c1f8801f0a4e 0xdac57c839c80b7 0x165c0d083470fea))) (q (q (w 0x15d41bf8e07192e 0x149c28e849700b6 0xfc400f84f10462 0x295c31c871480b7) (w 0x98459982630db6 0xc4434582df0422 0xdd41bc837d061a 0x19644f541a1801e)) (q (w 0xfc400f805b040b 0x16e2b789f2803f 0x1c4c51686750261 0x1ff43f987a10e7e) (w 0x4da172c5970c3a 0x31cc51687d5004a 0x1c3c5ca87990f36 0x145c3de8ba506d6))))) (q (q (q (q (w 0x29d40f282ee804b 0xe5c42b879918e6 0x2e941b58a571c76 0xdaa0f2c48d18b6) (w 0x65439185bf091a 0x27520cac5171476 0x19ac30886410cfa 0xdac3ce88210cda)) (q (w 0x6542b8858f01e6 0x15bc4b486f111a2 0x14742c6851b0a2e 0x16c27882310a4e) (w 0xc7457781a085cf 0x8c44c2894b1182 0x18440ce41a189e2 0x2475a86dd0f7a))) (q (q (w 0x25a42cb87fd0f42 0x396c51789c8833b 0x1e641eb8a7518ee 0x295c4358eb504c6) (w 0x8c4246849d0f7a 0xbbe007896909e2 0x15c4079836b136d 0x1bc446882ef033a)) (q (w 0xdf40d0856f12d2 0x163428d82e706f2 0x13c411885270a3a 0x25a20d0c05b003e) (w 0x15d41bf81950ade 0x8c4293851d0342 0x224a0d0c05b09e2 0x26120a6c56f029a)))) (q (q (q (w 0x16c0d0814d0b9e 0x15bc4f5401f803e 0x2b0475a401f803e 0x16e48287bd1c76) (w 0x6863d0871304c9 0xb9e02f81b50899 0x21aa1c0c5710a21 0xb9e680813705ce)) (q (w 0x295c3ba84890041 0x29d43cf87fd04ca 0xb9c39b873d0e7e 0xde41bf88d115de) (w 0x2c82010c96913be 0x165c03887fd058a 0x1e4c24487790c3a 0xd3c73e8a570ed6))) (q (q (w 0x198c01085171476 0x1002010c96913be 0x29d45168bcd04da 0x13f439b873b079e) (w 0x15d42c788d105ce 0x25a44ef85270ac6 0x29d475f828484db 0x1cdc16780b18162)) (q (w 0xcbc48a82e71dc2 0xe82142c00f042e 0x1b84428884f0e7e 0x10241cec3950ca2) (w 0x2454316828511a2 0x1a6c4ea8217065e 0xa1c599866304da 0x27cc010837d1476)))))) (q (q (q (q (q (w 0x277c4b487bd1032 0x1474293801f0852 0x1a6c1ce426d801e 0x2bbc46885750812) (w 0x198c3de881904da 0x841be896913be 0x149c00f842913e6 0x841be83810a3a)) (q (w 0x7c214898513e6 0x15a2136c51d0a4e 0xa161ba837f14de 0x2144146874f029d) (w 0x91c32681b90b7e 0x6e60078424829f 0x15c4244864b0e45 0x27cc0dc8398848f))) (q (q (w 0x4f2146c01f0852 0x13cc10a8dff0312 0xe14599862f18ba 0x3c0d98569070e) (w 0x189c2d5846c827b 0x224a0c4c00f1392 0x10a413682a3051a 0x1154435426d803e)) (q (w 0x32fc157828d812a 0x38ec52e8799072e 0x149c28e890514ae 0xe060b6896913be) (w 0x25443580e51dc1 0x165c4ea848f042e 0x3c2b887fd0d36 0xe76073827e870f)))) (q (q (q (w 0x1c140958215842a 0x317472480450626 0x240d081370262 0x18b405783870e7e) (w 0x5b41c0845d122a 0xdfc1be88d115de 0x277c278837506f2 0x9b40a689f312d2)) (q (w 0xe8600f851b0852 0xede4828e3b1475 0x19fc247863f0e45 0x1e841ca82af058a) (w 0x5b448a83870c5a 0x15c422e866315de 0xb14656438793e6 0x23441728463091e))) (q (q (w 0xd3c3b58779070e 0x198c1db85711476 0xfc44f9896913be 0x9b40a683a10a2e) (w 0xa32162c01f0852 0xa360b682af0566 0x1c8452f862d015d 0x39c27083a7081a)) (q (w 0x4dc02f80450256 0x1e643cd8a2d0faa 0x5b41468395172a 0x3c278819115de) (w 0x85c31f8d788567 0x53c12789d5195a 0xacc468857505ca 0x146c48287450e66))))) (q (q (q (q (w 0x198c293851d02ce 0xfc44f9896913be 0xa32159c14d0a2e 0x5ae0b588d115de) (w 0x16fc247886b0312 0x15c432787230dc2 0xb141438b330566 0x27cc136814d0742)) (q (w 0x3c00f851b0852 0x91c71e8e06803f 0x4f414289d511a2 0x8415188930372) (w 0x25a44ef85270a3a 0x2412010c9f30a36 0x91c2ba814f0e8a 0x6e409e89d511a2))) (q (q (w 0x14740b382a31126 0x146c4b489df0a4e 0x27cc010837d049a 0x11b43438618827b) (w 0x2ccc4e486270db6 0x2c439b414f801e 0xb9c48a82cf0c5e 0x85c1978aef1dc2)) (q (w 0xfe45b440b1801e 0xa3c400872310a2 0x23442ba840915ee 0x25a44ef813d0162) (w 0x275459989f306fa 0x84143814f0bbe 0x86007801f0a36 0x16fc247834f1ee1)))) (q (q (q (w 0x15c432587231476 0x21aa058c517076e 0x4f60b6809507ea 0x317439782150625) (w 0x1a439f80090262 0x165c30e87fd00c2 0x18b4057813d091e 0xe0422e8571122a)) (q (w 0xdfc4688aef02da 0x25a4278837506f2 0x26140a689f30a36 0x38ec40540098042) (w 0x2405886031476 0x7c331896913be 0x16fa004c02113e6 0x15c432786e102d6))) (q (q (w 0xa1c1be82b3029e 0x26140a689f30012 0xa7a004c51b0042 0x234457789151b66) (w 0x1bc41df85750043 0xdfc01040618b1a 0xf9431f8b3b00c2 0x117c10985d70baa)) (q (w 0x163428d89f30de2 0x26141ee8ef50b5e 0x3c00489eb003e 0x186378845e8043) (w 0x2a543344069801e 0xa1c32488211666 0x3cc1db836b0f3a 0x65428b85710b1e)))))))) (q (q (q (q (q (q (w 0x3c293851d0a36 0x31dc22786208163 0x2bbc22f835b0422 0x3984215414d801e) (w 0x17744ea83df042e 0xdfc468814d1392 0x27cc37880b106ea 0x277c00f858d0a36)) (q (w 0x8400489eb12d2 0x149c28e805a8013 0x262b78008803f 0x31dc48a83e509fd) (w 0x98c770402195de 0x381c1c888d11c92 0x122a02dc00f13be 0x16c1a78e3b1c92))) (q (q (w 0x1e8434d89d5042e 0x1fa43e785970ffa 0x380429e85710912 0x1c1a02dc96913be) (w 0x53630482d30352 0x21ac79884990c39 0xe246d9414f930a 0x27dc33f86b10cae)) (q (w 0xcbc48a862d0976 0x381c34d89d5042e 0x53c169814d11a2 0x224c4f985010ace) (w 0x7b20b5c9991ac2 0xd3c1a38189851e 0xdfc7038c970e46 0x275401088d10aea)))) (q (q (q (w 0x105421984911eee 0x1adc4c2816b00b6 0x27cc33184cd02ce 0x26640c980091332) (w 0x47c381405b8012 0x5ae387804b0336 0x381c57c863d1cf9 0xefc46887f50c92)) (q (w 0x13c42b18c771bde 0x10cc4f5849713be 0x1ec457c804883db 0x381c7698bc90fea) (w 0x13fa10ac4970aea 0x2344577824787c6 0x10cc21e81ed042a 0x59c278802b1c02))) (q (q (w 0x2614266896913be 0x26644f583990b96 0x8640a7402b8d6e 0xe34700827f0ae2) (w 0x277c0b386b70866 0x26646b0889312d2 0x7b463b824683db 0xdfc4688aef0c12)) (q (w 0x266426683990056 0xae4f9805b0012 0x1c4402e84810b15 0x43c1f4821900f6) (w 0x85c1d38cc905c6 0x2be475a87b10092 0x1ff43fa89d50f42 0x159c2cb814f0d36))))) (q (q (q (q (w 0x125c015841d0a02 0x163428d84f1130a 0x26646b0889313be 0x27cc02d89eb0012) (w 0xfa417184e88057 0x16bc03482130bae 0x26140158ef507ba 0x133402d89eb0326)) (q (w 0x242c6851b1332 0xae34d841a8013 0x15bc0044049933a 0x85c5bc83128013) (w 0xc140d1865c80b7 0x133407c807f09f2 0x1a02ecb8f11a2 0x288a034cc770686))) (q (q (w 0x2a0c1cc41a38e26 0x357463b8a4a83db 0x234407c805d03ae 0x16c210405d971e) (w 0x2e3c46884cd06a2 0x16c6ae806880b7 0x17408a82ad01da 0x2e3c4688d2109d2)) (q (w 0x3c26688b713e6 0x3e454181d680b7 0x16c4cc405d899a 0x2428d88b70a56) (w 0x142958c4680b7 0x240cf802b033e 0x16c4077402b80b6 0x35746c780698032)))) (q (q (q (w 0xab408a8cf51a8a 0x348421380ed899a 0x1401584cd14c2 0x2628d800900b6) (w 0xae449810509d1 0x3cc430e405b899a 0x18c434284870976 0x3322077c56318ee)) (q (w 0x43c0f883cb0066 0xb3c07787af03ae 0x16c10b86091dc2 0x2ea446884cd0732) (w 0x18240eb4033801e 0x23440198d29150a 0x146c4f98ba90dda 0x133429888b70b1a))) (q (q (w 0x244f885291332 0x3be17489148067 0xd4c087ce0713e5 0x21ac10c81d683e3) (w 0x158c63b811d05d2 0xf94077827e842b 0x85427f87af016e 0x85c30484cd1b66)) (q (w 0x27242d785c2816f 0xe143c686110c26 0xe6400780b706ea 0xd4c0f888d113e6) (w 0x22dc01989eb1332 0x146c4f885290a62 0x1bbc21740098012 0x15bc00440338b1a)))))) (q (q (q (q (q (w 0x98416f830c8013 0x245205bc00f070a 0x2eda077cf97096a 0xadc30a421580ea) (w 0x8a41cb87ed1e76 0x27cc10a879b0fea 0x26144b489df06a6 0x14ca015c4cd0056)) (q (w 0x34a408788d10c12 0xd4c4cc88b70056 0x350c56f402b801e 0x2e0c09b410f83c2) (w 0x141a985f100ea 0x14a4298852d0056 0x9fa10ac51b0012 0x2ea445d80fd150a))) (q (q (w 0x161400c4229899a 0xecc11483ef16e6 0x2aa46898a611a42 0x8540248005099a) (w 0x14a4298852d0056 0x222a10ac51b0012 0x22ba114c8b1020a 0x225a123c889020a)) (q (w 0x161c3be424d94aa 0x21cc082889884c7 0x91c1268ba904c6 0x29841d38229021e) (w 0x141a98aa91a26 0x14b4015821505e6 0x2428d85290a62 0x1f3c1948c968057)))) (q (q (q (w 0x856700853d0912 0x1c8c64b85fd0311 0x105421e84910f9a 0x3a7c2e9424786fe) (w 0x4c71f426d8de2 0x1f92009c37f195a 0x21443b4874f0096 0x1dac40082858eae)) (q (w 0x198c00982b10312 0x27242fb81e104da 0x1d44ea89df0b1a 0xd3c1a2837f130a) (w 0x9b64f98e07068e 0x1bc42ed821b08bd 0x163413680ef0b5e 0x11fc1f2800f13aa))) (q (q (w 0x107428085050b16 0xd3c1a38247042a 0x277c2c681911c0e 0x275445b84db12d2) (w 0xac4f8856313e6 0x244c280750a36 0x3bc1f589c88437 0x261403a8f2713d6)) (q (w 0x3bc4f5426d95de 0xa1e2fb85fd1392 0x139c54189e11a11 0x6d405580430316) (w 0x31dc1368345029e 0x22dc266821b11a2 0xac4f8856313aa 0x64c007851b0012))))) (q (q (q (w 0x10e45b802b13e2 0x86e15f8497192d 0x1dac40081e10509 0x3bc15881891392) (w 0xa1c10d89eb0026 0x85420e85010a0a 0xdfc1a78347048e 0xac4f985751c0e)) (q (w 0x1d426d896913be 0x275402180a1130a 0x2ee437c40138012 0xb8c24b8cc9074e) (w 0x31d20c4c07513d6 0x6240a7841702ba 0x13343d78aef050e 0x28600780a1130a))) (q (w 0x15c470084330041 0x23444f980a10ace 0x146c4ea80430026 0x136c4b489df0012) (w 0x22dc01589f1099a 0x27 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102583947390),(2,2040039),(3,9150553446643297149048),(4,7932640436982947160104),(5,1117018615965098104),(7,163),(8,119860593524789),(9,41210429114795905442892294841436438553),(10,1085494518957334568),(11,119860593524871),(12,14631420108),(13,64382863865779329877180469),(14,9335020892325443321969),(15,21103786607843360332209362721132945454),(17,169328347521029),(18,153825243944835673332947835660829995556889),(19,10773348923201055662093),(21,7932662967625736495157),(22,8117414157133615931525),(25,1135044011401945128),(26,66800826099900788803485832),(27,2821365532222111227716827901162580808235917353),(28,42041723999409961619228518870584369305),(32,1711543788650274861),(35,6004321182859829149759622894452777),(36,14228062292),(37,10551960982613777399815),(38,792724804889280552),(40,7674638256168252833927),(43,126455045546025),(45,74961518351890469444583448),(46,69823399142047373216219256),(48,5132063720527356960465788486303901),(49,34714767393885434938667962935482419152891448508460),(51,132506520821961),(52,69521647311525972374888595),(53,299613529878501848245520818201),(61,79723788034088),(62,1085469776657268776),(63,689131016530862120),(65,110510113611816),(67,79723788017704),(69,139099831173160),(71,110510113595432),(72,84122371432488),(73,905311496300560529),(74,9150490359409638965264),(75,110511187370024),(76,532378297340395715772730220597),(77,7379382251952721133609),(79,3726625148993857298473),(81,62870046285209169761968168),(82,7674624745369370665000),(83,4612194980716322824245),(86,9335137992517187502281),(87,71334740861516989435453573),(88,2854839777255919314946723633685727680114704437),(89,127008023060627),(90,6491044579651192445364496226197512),(91,101166748106911),(92,905303799182205054),(95,1040449725382860936),(98,4868347824397788202099940894433415),(99,633898146676437116465285030041),(100,549707644132965457774102315142),(103,500937685973619976815002565263087681216553),(105,53171695959888906963222652252062130217),(107,63776814436900834930475153),(108,23112682194547959671904060808312000513054734057502),(109,981901830580838533),(112,7379382258549992243241),(114,62870525909568882736169000),(118,42041500865665409272167633937939595317),(119,614091105789607603987419930744),(120,15504023604),(121,6490685544094578573011241157541941),(123,101165338615860),(125,86321663205428),(127,117107988783156),(129,86321931657268),(131,84122639835188),(133,117108257234996),(134,86321663090740),(135,3800484180133954363433),(136,10367579136662780321809),(137,117107988668468),(138,5756068780064155664437),(139,138555176222816),(140,7822104116319625445429),(141,7822122130718134927413),(142,508960090515537937),(144,959350843269857414),(146,4169441598300731383849),(147,68726255099945),(151,1261030437330010129),(153,13577871053491706396720),(154,270245117452124177),(156,9150598493086072537208),(158,5030634334698423294705001426124816),(160,7932928701998010933380),(163,74961702540072293032140849),(164,532377689335602946719101558809),(165,15384863813639971528733),(166,4888600521324803016040209173323816),(168,1135043456143392821),(172,945858736622305427),(173,120407060545683),(175,1153060607929049303),(177,981889732597473426),(178,1004404982089474194),(180,3837251564191997018129),(181,3568508533570152864880517755315958945715265540),(182,9150670547930928717944),(185,626459623230327427493937692812),(186,76473450412173454421926028),(188,76473450389646657709121681),(189,8855477605106101403780),(191,76473413541208803838730374),(192,9335178524913900683425),(193,1013427027905290373),(194,454910296507883545),(198,69521425950593787379318943),(201,76473708644076886600949880),(202,21103786607843360369125367767177347125),(203,112713432350856),(206,105324998042869821025182176568847698077748842852890923676989825049),(207,954848891366023261),(208,29058572333),(209,29058572317),(210,136349643431960),(211,4888612898608763857641877938610321),(212,8892299031258013606033),(214,67103315809226976193020038),(216,954832398624497717),(220,8892371076207264309288),(228,1031414483010625589),(229,11073994836),(230,6491064351629503754819440832929817),(231,563003285440004149),(232,1139532216391024797),(233,896314743211597958),(234,1080990919061856388),(235,80273342496888),(236,16107118704),(238,1387137825308483613),(241,3837377657284981891077),(242,1260136399559269751730968552570737489495711769),(245,10773348923201055662084),(246,9150553449937603911800),(247,6490650879656382500862965567242244),(248,1116961435118116895),(249,125905692565544),(250,90718635196456),(251,1153060608667312316),(252,125905155432488),(253,828757449729155124),(254,172882219972604732501761652762955223572521),(256,4169428084751191056409),(257,774709854475821097),(258,131949919142000),(259,623988277066311086771828523061),(260,1026911433608568873),(263,402943173855406043971109748305002179665956),(264,11745419304),(265,127005338427432),(267,15503515688),(268,8523364123394603802664),(269,4685981954811332206623),(271,1035923583015108649),(272,1116994422614433833),(273,46196027622608639522112334557918339078),(274,3579082721601572380689),(275,1139543211977056432),(276,8486461622547485261848),(279,4612231011161065562160),(280,876630),(281,9298275971835483299881),(282,626472923923402155504591634485),(283,4612194984564613259293),(284,747688257047805992),(285,6789194543930004275240),(286,57128534180342357764096040),(287,1080961229026328617),(288,101166210940968),(289,8892371076208741384232),(290,37783396443450692686331957),(292,122060220833990),(293,1139537709519003701),(294,959348642702131224),(295,18611342099260499994968271632409772081),(296,38085074311363110877102110),(299,12987079838376689000465),(300,123709488226502),(302,138555311251631),(303,118211392823431),(304,102266259734690),(305,8449613206687674048671),(306,175942530408493),(307,8855477612803018793106),(308,1260136399559350891272903473535470528884842518),(309,72845824317529935047622789),(311,1134993975838253151),(312,117108995465268),(315,9335178533710866424028),(316,1067465825119158408),(317,14362329209),(318,1153045213423575185),(319,9798992004),(321,16644751480),(324,4169432588350818476071),(330,435582533303409925842277213869775713116201),(332,279807093602250689957939453977),(333,139103322218702),(334,176478394687529),(336,168800160716414663565210438393528362483740),(337,101712878960664),(339,139104932864184),(341,1013429776416292997),(342,702645114753835061),(348,7379589433477626142761),(349,18777495556639119118030821365003771913),(352,8523364146483743998084),(355,97318524297256),(356,563016481458692149),(358,97318390079528),(359,132503030833192),(361,132503030603816),(362,309521583738535044184199733279),(363,1080968925808935056),(364,1466420),(365,4103505915361082502196378114310708401317216300),(366,1139548709468168350),(372,8117535783463834329221),(375,12706374308899642952578853690134301257911685446150043797463086),(376,118207298977924),(378,567044548113797287115416862822),(379,10201538584),(380,14020088505352818434077),(381,532374667869707735173251375129),(382,8892371093252916764838),(383,828760198978109492),(384,846774597487591476),(385,846777896022474804),(387,2039860),(388,2039961),(389,5192923329040936284947638702899240),(394,12415565864),(395,12416393268),(396,16711622708),(397,12416393256),(398,16711622696),(400,138546787024920),(401,136901614051368),(402,1013429776416293060),(403,20771641883031961537639811428947058713),(404,1819512527466668073),(405,34087612129297),(407,1085494518219399334),(408,1080987620459790493),(409,959382182841000069),(410,933473892937211103989964808200),(411,9445818456959310553295),(412,1531353631047827541),(414,127008761372807),(415,1004420928095117408),(416,22884614197),(421,72544072541028086879649945),(422,1387177408666705956),(427,68010194889077214766309509),(432,15301664868),(433,851275997957562420),(434,9445872500154502996125),(436,1013431975707648145),(438,139100905775156),(440,15101288663),(441,138551150108725),(449,9335169515514951745656),(450,105014904504479),(453,9335169515514481582200),(457,228702579818544),(460,136354877923448),(461,326708294684930341953505692676495208751240),(462,8993669139),(463,72846082459334432886194312),(465,950348591616016516),(466,66527231909929),(468,107607384921959781167112265),(470,71633024271778924865126441),(471,64987585124560023427915816),(472,175929444253713),(474,1085493418036633736),(480,8486254462465070981161),(481,1031444175261311109),(482,1031442526463230085),(483,954875284611965060),(484,72544072541014889048604785),(485,1040428281952796712),(486,8412710709691397251270),(488,279808000370424893023302664236),(489,3579091732649990234137),(490,1753209),(491,8191129076934062088337),(493,16711950460),(494,1117019159009239113),(499,572010485164711967),(502,4665481634772789365172564762230837),(505,508962286787174429),(509,12987079838376689000521),(513,136899667681308),(514,4685968444013859799102),(515,42041865988655076600860110466766217356),(519,107603696185705515870830660),(523,8892371093253319286929),(524,12839492374438441811996),(525,116556286443604),(527,596756619734251518143509209129),(533,127008761233448),(536,123709488275657),(540,277331515718223329419927584784),(541,62870599701049876713406504),(543,120960574963781),(546,72845455256526777952116878),(547,1139542661952815261),(548,711636914335367193),(549,1040457422433624104),(550,596752991296396552040602468392),(556,10331293683944152965145),(562,968375085693116569),(564,34088887197704),(565,13577312602189103489072),(566,76473265944715673285705885),(567,619039238394423437415582941318),(568,86321931624581),(570,959379983817744517),(571,14698602655),(573,8892371065211611840552),(577,8412152194057900466201),(591,127008694264015),(592,1040415635757121576),(593,2535578531065224425210870703341584),(594,123709689569481),(595,1139547605190885472),(598,8302025743298712567953),(601,7564070381167729320071),(607,4685927890723740713001),(610,1085491219885859022),(612,896305396557455412),(613,28723085365),(615,38085258954455229361668140),(616,76473450434696950452895920),(619,110514207236177),(620,9187383860203925741670),(625,262466260059102798556430442500),(629,76473007681313984837451977),(631,4612100396326914007069),(634,9224385467181551575197),(635,67705675641564158260658224),(643,62125964075037),(644,707149264137011326),(646,828750302635237416),(647,1008924527857025182),(650,34088887427120),(652,69521425950594337068081193),(655,23958888501),(657,1062975417751773317),(668,1139542661952872654),(671,1017935026518900883),(672,76472860120872193237770402),(673,5192893615455686093423522372681768),(674,68727060471849),(675,959367885968416808),(676,563012082606612509),(681,9445818456958974992544),(684,4169401060402500149265),(688,1040449724912705576),(690,1085469776657268881),(693,572025879401029680),(694,1080990919531618505),(695,2039848),(700,76170591758968490734878868),(702,72542965488657644033048722),(705,9335020892325443321976),(708,968361341596369043),(712,118211795296391),(717,1085494519158644776),(721,9187564039927376830671),(725,76473007546182902513541160),(728,15436906723),(730,228703317729297),(731,66527433556053),(733,108312969494662),(734,463926291520200745),(735,572017632124321840),(743,136902620471368),(744,131957436178623),(755,626470204172367430310606119057),(759,16711745608),(761,1026930674659958889),(770,16711942240),(771,127008962560040),(772,117108659953811),(773,109414159106183),(774,53198639737299335484858408),(775,16107044967),(779,16644751446),(781,68727060791341),(782,436900846270357512),(783,20106865611006788051447512017311678468),(786,13429788191944442740780),(788,10469826588),(795,15436283928),(797,860291444220592181),(809,9060122664),(812,136905304825968),(813,8855513641600037798089),(814,87971198992424),(816,539806844529100977525688098961),(823,569505617227557096896641204265),(824,9445872506201548628125),(825,311992928758686605954488016926),(827,68010194902618253036880031),(828,1071983719807115465),(830,77380587570814084632010909),(832,126457260597391),(841,66498484090637877402304657),(851,136905372737720),(857,53175367506835137695866935723946139673),(858,299615645572473150141414760473),(860,14430027871),(861,66497856856305024539598900),(862,9335137992516717682876),(864,9445872508401713111253),(865,8449599697538193727694),(866,27985092675),(867,959379434061930643),(868,18610672720312785016853357644136726537),(869,12751937588),(870,10268868660),(871,846777896961876020),(873,1080944184649654312),(874,118211393167519),(881,2454451368531102088593809562918937),(889,2431073904870263988886923507941674731149860904),(890,34088417624093),(891,21542699093),(893,1139536614907371733),(894,4169401060404647632904),(895,229254952820777),(896,1751958533056086060),(897,1823994134176776196),(898,3318039),(900,4464440867097980248089),(901,137454121820307),(902,436899747094724637),(904,3657636670356596687874914780905686194046378057),(905,3547445),(906,14631403599),(907,8449599695888791609477),(908,3318025),(911,1139543211977195725),(912,8043748802220925706402),(915,1013428127953821748),(916,3481873),(917,3547409),(918,8523409190180961697925),(919,25994340227052891329839108),(920,1153060608666992819),(924,77380587498733946981810229),(926,3514649),(927,3547417),(931,414364154623926298),(932,3514653),(933,3547421),(934,3383583),(935,3547423),(936,123709756727494),(937,3252517),(940,3252519),(941,66527433007112),(942,1842028325774876678),(943,16711663668),(946,1711436585461653596),(947,25301065781),(948,3547433),(949,1769972931565568044),(950,126458199482470),(951,1783483730447679532),(952,508957341132488745),(953,1819512527466643500),(957,2555846082063747991168796903096350),(959,113260906021007),(963,2515281263158786803703400460992540),(964,68916815457832183499653268),(966,68726725001276),(967,544992734415757337),(968,89464348029139843910148101),(969,122408425186410819356295234),(970,9445746396616157946057),(976,3547457),(977,132506655146159),(978,4612172460519632535612),(981,127008023158985),(982,9445746397711977652305),(986,42041723942457465297727444645611544721),(987,18858344533),(988,3514697),(989,127008023158919),(990,14942340130748496445506),(991,532355325019664381411561349136),(992,50583239622709),(993,3252585),(995,446499651663900788226638423720145010892808),(997,20670013493),(999,3318109),(1000,9150296699128104058933),(1002,3449113),(1003,8302025743298712887456),(1004,50583239335944),(1005,127005539819679),(1006,175925887311889),(1016,136901815468084),(1023,72544072523012588657066150),(1024,1720444884026662943),(1025,37782658488106155097006109),(1026,1139514621251829812),(1031,1080950232232017972),(1032,76473745654667421163258044),(1033,8892371100951109099721),(1037,936859236699774985),(1038,12349243444),(1039,12349464628),(1040,3481969),(1042,968361341596360756),(1044,9335174030109158121524),(1046,77380587593326032367927348),(1052,9298240002969432629444),(1053,17181909044),(1054,8302025743298779676831),(1055,15503655087),(1066,1121513416210751540),(1067,32988570263574),(1068,828750302635253812),(1071,8301863579623105798196),(1073,954848892909838389),(1075,633900261816934025358023565432),(1080,11745304628),(1082,66527433293877),(1083,1139479978447175704),(1084,9335183005970116919348),(1086,548888),(1090,9445872508950931791924),(1094,468396903651024913),(1098,64382863942353167926222901),(1106,8892371098750474723463),(1108,1139534415614607388),(1113,1139535514053419196),(1118,12349390900),(1131,1080985420899664029),(1133,1139534415213011092),(1135,1026930674324283433),(1138,62126433935401),(1140,1116979577060032565),(1141,16644882552),(1142,968354193227153432),(1144,307042076661112988414421516332),(1148,1035953266741813289),(1150,8855477612803018834121),(1151,1878056573977665577),(1153,5192923331156999191128259740041336),(1154,123314344747336099095494722),(1156,905311496300560519),(1160,16711860310),(1161,14362337366),(1162,1117012568181407864),(1165,14362280022),(1167,117656267980886),(1168,1753174),(1169,8486484173537817460935),(1170,69823768085953089964859545),(1176,3557163037),(1187,4612122919273994256444),(1192,4612194980714175078429),(1199,1026930674659663941),(1200,77380587521265688409940052),(1203,1080989263351193705),(1205,1116972980930379896),(1216,454892702174224392),(1234,9445872506202152952006),(1256,93095996004977809996349493),(1264,7342691439533838475398),(1266,8302034753246343700625),(1277,3579091739247060000793),(1279,3416421),(1283,34156213156237184156172336),(1285,3416445),(1289,139102516387987),(1291,1878069771674361916),(1292,175930249445405),(1293,3383679),(1294,123709488226505),(1297,20669964317),(1299,21542379556),(1300,68725181423645),(1302,3416405),(1303,9335083938325132976273),(1305,1040457422434017446),(1306,3514721),(1309,4161241141),(1311,4612194980716792684617),(1312,27984830500),(1313,127008023134409),(1314,9445818456958974943392),(1315,123709488251039),(1317,122060220735623),(1318,20737130544),(1325,69521167673658756302053524),(1326,27984887861),(1327,7933005284632488460420),(1328,120960709206164),(1331,1040453574143295654),(1332,118207835963539),(1338,3416373),(1339,9445872508949925167261),(1340,113260906135695),(1341,22884556829),(1342,127005942448287),(1343,46733808017444),(1345,127008023134343),(1346,118211594494087),(1348,122060220711091),(1349,270245117116489736),(1351,3514709),(1353,8449626715836416032917),(1356,123709488152735),(1357,14161477798),(1359,4169292949822187552793),(1360,9335137992517186986129),(1364,14899929301),(1365,25568968757),(1366,68725651243061),(1368,68725986730013),(1369,169882935853116),(1370,563000534983155748),(1371,454896551270416425),(1372,508962287257034793),(1373,127008962396335),(1376,21542436917),(1377,68725651185700),(1381,262463237929012188375112933380),(1382,206716306792489),(1385,4169401049959085973529),(1386,3121473),(1387,68725651259452),(1390,2629929),(1392,61147003104702867452716371966354128924),(1396,563003283292323869),(1399,1139531116677685405),(1401,12819210398),(1403,175930383663135),(1404,3449161),(1408,936861435924906117),(1409,1126026365982359730),(1414,3449129),(1417,15235473606),(1421,563003285909930044),(1426,208915598639157),(1428,112713431916677),(1429,4612194978517769330748),(1432,194070312558621),(1433,1139514621251829917),(1435,2629913),(1440,127008492937417),(1442,124259512541371),(1445,34156213174253778937184297),(1446,66527433293872),(1450,68725651447861),(1451,68725986992181),(1452,1585329197751697481),(1453,563003286044246076),(1454,69823915677937124003561619),(1456,9335178527112722612397),(1457,14430027923),(1458,76473450461726246140805320),(1459,62870636653085369849487502),(1462,1531279404817883209),(1464,68726725288021),(1465,968389382498754719),(1467,8389361717),(1469,7464738912278545694705177598435345),(1472,89464237222577360865640456),(1473,18858082357),(1479,69822545387549),(1480,3837202016899514548232),(1484,27985150037),(1485,23690182741),(1486,508960090381525065),(1487,99136086640987943144570948),(1490,14610298737421724516418),(1492,69827377405983),(1493,34156139369260889183748144),(1495,34155881083315910609543238),(1497,1085494519158907081),(1501,10920981453922841731110),(1502,8301958157964865118341),(1503,18791604249),(1504,186923755413577),(1507,16980582641),(1508,122106193763037307189305397),(1509,3481897),(1510,3481929),(1511,2695449),(1513,126039224589476452859871317),(1515,436899746758729736),(1517,1139536614974136484),(1518,557138005042184789482498416793),(1519,169331569106985),(1520,1585320401457291293),(1522,11806479219254102499369),(1525,16980582625),(1527,153934379556881),(1529,828754151395762311),(1530,1387177408263913501),(1532,8707854109071897624645),(1534,101165808427141),(1535,12349489215),(1538,1035937873579024425),(1542,1031448570488758405),(1543,954849990810435637),(1544,99136086640974748669124625),(1545,138555177173216),(1546,127005942497415),(1547,1080943083862237225),(1548,229254953082953),(1549,14227923028),(1557,999900284091367583),(1561,1085491218744918152),(1568,66527433310256),(1569,1080973869852729385),(1573,154487558414404),(1574,414377899525873672),(1575,77380587498732848208527522),(1578,84632482011280210482266137),(1579,1585320400316342301),(1580,923348437818286213),(1582,1139540462862303411),(1583,16846086342),(1584,126459139055716),(1586,175929444237353),(1587,1080990367828746281),(1589,9150553444994096554104),(1590,1441220602986995729),(1593,14647012049144898576388),(1594,1040453574143000708),(1595,9150589481488032718968),(1596,1117018059497611305),(1598,1585336894333083733),(1600,1585320401255964703),(1601,153933708468243),(1602,53332622934101),(1607,72845455265533977341075596),(1608,1139527817807634633),(1609,76473708644076886600966264),(1614,1585329197751640141),(1618,1585335794821406800),(1619,1139543212379906212),(1622,572017632325533727),(1625,16912449657),(1630,1067478469435760772),(1631,175925887344657),(1635,1071983720075550921),(1638,138555311210687),(1641,1585320401457192977),(1647,1085493418036592804),(1648,9445818459157528420528),(1649,563003286043926557),(1650,544997683829129289),(1651,229256563695645),(1654,118210789048486),(1655,7785431311701242953865),(1656,4169450606599229636625),(1658,1035946126091026566),(1660,14093884491596093440062),(1661,34156213156237184021954608),(1664,153936527040529),(1667,129757876101316),(1668,14430150854),(1673,120960709206212),(1676,17181909145),(1679,563012082606710825),(1680,120960574963845),(1681,414377899525873686),(1682,436899746758729750),(1683,9445818456959444811977),(1686,14093967481),(1687,68725181497373),(1688,1085494518957596873),(1690,8302025743298712903840),(1696,9335178530961348853917),(1698,14430126287),(1700,117112082899092),(1701,1085484621943611528),(1702,175926021529617),(1705,16712081633),(1711,1139527817807241369),(1712,1139528917520195737),(1714,968386633316499591),(1716,16846143703),(1717,1013428127148531847),(1718,8302034745000006516893),(1719,120960574529683),(1720,123709488226439),(1721,8191322730618124664967),(1724,1071983719337238694),(1725,13577312605488242302993),(1727,13577312605488242360361),(1728,1711436585126035509),(1729,990910129816969369),(1730,62871706577752443885592712),(1731,72845344589573134576918664),(1735,1031445275377049801),(1736,11946737727),(1737,14899962071),(1738,991299),(1739,2031683),(1743,12349390995),(1747,1013411081765462164),(1748,1040455223679312073),(1753,16845881510),(1756,123160269267102),(1757,1139548160517439581),(1758,32040297616812779986280454),(1760,175930249560117),(1761,68010268423850280399020174),(1764,138552827412601),(1766,17614238560735380225243086713983975468),(1768,206716307120201),(1769,549711270947254738864305225870),(1770,9335178533711067709628),(1774,1585336894333091871),(1777,123709488275615),(1779,1071983720276877513),(1781,1585320401322975249),(1783,193520556818509),(1786,139104932864153),(1787,14906410433264178561068),(1789,175930383761439),(1790,1080990362929848399),(1791,9150292209824074612856),(1793,1008928926910234782),(1795,69823015329823),(1799,1085498366040055973),(1802,14899929235),(1804,1884281),(1808,626470506182420872690228863164),(1812,1067476821644779680),(1813,990909029500002437),(1815,954875284611965077),(1816,1139534415213011140),(1818,1139534415213011077),(1825,118211594215559),(1829,314468810091802611547632033836),(1831,17614238560735380151424580822902341649),(1832,435579043897361968613270922093486078681105),(1835,89464680084040120937947153),(1837,169331569106989),(1839,62569327476838052316414088),(1842,169328347815977),(1844,9335047906772287815708),(1847,1139547609150259284),(1854,1819512527668027438),(1855,2150158270771006118243477641142318),(1856,626464157218677831915835392145),(1860,13577375657532561621039),(1862,15436030054),(1865,954878033323925636),(1868,9150598491985956544632),(1869,9150598490336890331256),(1870,9335137992517052792977),(1872,1013431426018943123),(1873,524947030216791854562606645380),(1874,13577312604388730724400),(1876,4169432575156477435921),(1877,1085493418036633764),(1880,175929444237329),(1882,14906410433264648798261),(1883,139103657795686),(1886,53332018634781),(1888,136897654390896),(1889,2535563671855448907461402672087084),(1890,1585329197751697425),(1892,508946894094016529),(1893,74958714018894319773515801),(1896,9445818463005617758384),(1898,27984830493),(1899,2150116177182228783602249391816713),(1900,1884247),(1902,9335169517714511872120),(1903,14093884491596093440031),(1904,8892371069611067850911),(1906,454910296507981865),(1907,454914145603985449),(1909,4169401061502011777041),(1910,127008961519655),(1911,238051045842985),(1912,15975389330119258873894),(1913,21103786620225480697445307646606786604),(1914,9150666049822886010953),(1916,9150648017835143397476),(1917,127008962388143),(1918,1080990919329956006),(1919,571990141582049311),(1922,66525352763417),(1924,1139540462795194525),(1926,454903698095939609),(1929,1157564208629399648),(1933,1026935627428962436),(1935,1031444175731146949),(1938,544997683829112905),(1939,4169401061504159547433),(1941,76472970819349935096955080),(1943,139102919499972),(1944,9150485859658302169097),(1947,3726481016211514793992),(1951,66528037273641),(1952,126458870620256),(1954,905311496569036933),(1955,981899631221940350),(1957,13422764104),(1958,1139536613967765705),(1961,1080973870188404841),(1962,125909249695949),(1974,15033376864),(1977,15033229408),(1979,16643981415),(1981,454892702644117533),(1989,1013429776952729726),(1990,1134976381840236629),(1993,1085494519158923462),(1995,1085494519158989007),(1998,14430150751),(1999,572025878327296031),(2000,572025878327058461),(2004,9335020892328396341407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749552 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ccc2368209080d 0x4e7bb80128043 0x329c3cf8c6513d5 0x4dc0ed89c90e7a) (w 0x261403a8a8b1e6e 0x4c47587ab06a2 0x4e01589f10012 0x10e2d786270671)) (q (w 0x17f46328345019d 0x20843cf804313d6 0x1cec39e89c9145a 0x261422c8ee50e6e) (w 0xbbc46840a18b1a 0x6741bc837f06fa 0x146c4f986f1032a 0x27c44b489df0b1a))) (q (q (w 0x22dc293851d0056 0x27ac00989990a56 0x27c400989990142 0x244ea851b0056) (w 0x66473e8856829f 0x15cc3de802506f6 0x2c436f81fc82bb 0x277c2c689f30de2)) (q (w 0x14ac45b852712d2 0x26640a7858f13d6 0x2401589f10026 0x28cc15280608163) (w 0x27ac0588c791bce 0x28429588b70b1a 0x27c4009899913aa 0x3c28d80090056)))) (q (q (q (w 0x29fc40d898080c3 0x3c2448a40b183c2 0x2c44e48f930c4e 0xd14195886b0982) (w 0x644703837f1b72 0x53e4f983df0b1a 0x381c1a28e2109fd 0x820c4c0a107be)) (q (w 0x18b405580af191e 0x21ac0da8417122a 0x5b42d981e1111a 0x62010c00f15de) (w 0x844e48bb31f26 0x622010c3df15de 0x163401088d1029e 0x75a010c0a113e6))) (q (q (w 0x12cc057818b02a6 0x6d448a862d0156 0x62057c4c115de 0x53e3138bb31e12) (w 0x130405889c91f26 0xdfc1a2832b10d6 0x2c64f983df1c0e 0xd3c30e837d1c9d)) (q (w 0x4d4037832b097e 0x620c4c1e1057a 0x105c05781b50f6a 0x6460078aef02da) (w 0x180424787c31749 0x21ac03781890c3a 0x277c05888d10322 0x27cc33183f112d2))))) (q (q (q (q (w 0x864ea80210142 0x1f540c88bef10d5 0x34c2ba879b11a2 0x277c03089f30042) (w 0x22dc293851d12d2 0x26644ea80a10a56 0x2401589f10026 0x123401240138a36)) (q (w 0x9a41e88acb140e 0x2ae40f1834f068e 0x4a010c5e5057e 0x190c47840139eee) (w 0x20840ee866d1afe 0x31943cc879d14ea 0x17ac1a882bf092e 0x234413184f880c3))) (q (q (w 0x272426689f3171e 0x22dc1a883a7021e 0x1744ea89f11ac2 0x13342748d2109ce) (w 0xac004851b1332 0x33a050c0131126 0x165c1a287f71042 0x125c2fe858d1e4e)) (q (w 0x399416d40b193d6 0x1e643ce8a751042 0x34c2b880cf857e 0x14744b489df13e6) (w 0x3b9405889eb0a4e 0x146c4c285fd092e 0x28401589f10012 0x99c4e440b193d6)))) (q (q (q (w 0x6244ef81248313 0x2c44f589d50166 0x388452140b18012 0x3620c8ce07068a) (w 0x18fc4358801037e 0x3d5470780d319a6 0x80c3cc87f3109a 0x27cc01f8a41078e)) (q (w 0x329c3138d0703b6 0x261477289c90b5e 0x27c44b489df0012 0x136c00988930056) (w 0xfe050852b116e 0x5b45218cef017d 0x27cc0c888d115de 0x146c058803f0166))) (q (q (w 0x4c449802b13e2 0x2754050852b116e 0x24a009cf77001e 0xf44503403f837e) (w 0x127408e834f068e 0x1b6c1e883ac8143 0x2ae41a2834f068e 0x190c6bf40b1857e)) (q (w 0x17943ce80cf1042 0x2e3c13188ca81a7 0xd4455b89d91382 0x29842b183d30452) (w 0xafc0028aa91a26 0x1d7448240d9892e 0xf4c2338289009e 0x125c15f8ad3153e)))))) (q (q (q (q (q (w 0x47618f8464809f 0x276410d88cb0366 0x14ac458804f1116 0x25f463380d90836) (w 0x25744e780090a36 0x13e009800513a6 0x3662668a850039 0x270406c8f7b1161)) (q (w 0x144e982bf1b1e 0xd1c6fe8ef281b3 0x273c7038cad069e 0x1c520c8c9d312ba) (w 0xdf4432801f145e 0x22c429381951dd6 0x147409289c10a56 0x1c8200fc9cf12ba))) (q (q (w 0x158c27e84f91e9a 0x273c09289c1003e 0x1429588b115de 0x6cc26c401f801e) (w 0x644465801f1116 0x14ac29388b113b2 0x13c06c841b0a3a 0x2428d89d3057e)) (q (w 0x4c002802b13ae 0x1401589d7178e 0x198400c401f8026 0x13e0078aef145e) (w 0x26246c785bd1399 0x27bc1d3824d0402 0x59c4ce8d1314c2 0x262206cc51b0d36)))) (q (q (q (w 0x2ae403089cd0772 0x14bc29083511a26 0x22ec0cf897113de 0x2406c869b0a36) (w 0x82030c01f0056 0x62a010c2bf02ba 0x2ac0c7845b13c2 0x2a147a386110e42)) (q (w 0x1abc5a581b509f6 0x2c41e888d50d12 0x25c44c4886f0042 0x2ae41a2834f068e) (w 0x7842f282bf111a 0x3c77284f10462 0xb740584021912e 0x4b443e811d0366))) (q (q (w 0x163428d89f50042 0x792010c5270a3a 0x1234012837b06ee 0x190c1bb8e7e804b) (w 0x281c1ca8c650c8a 0xafc0ae802501a6 0x208423540b18bca 0x2fbc050873b0ef6)) (q (w 0x273446a804f10de 0xafc10080b11312 0x225c27882310bca 0x844fa830912e2) (w 0x1a6c4f7851d0a4e 0x1d402789828043 0x2865f7813710d2 0x18429580210c51))))) (q (q (q (q (w 0x7c009802b0012 0x1a6c3318ec08013 0xac009801f0012 0x4e75b89b28013) (w 0x98c15f864109ed 0x158c37289b11372 0x344c35286e5137e 0x39bc00280131552)) (q (w 0x16cc11a8f72803f 0x3ad2010c0050026 0x217472b899d15ba 0x263444186e512c2) (w 0x17840108993132e 0x14009801f03c2 0xc74153401f8612 0x2f1c00f856e8043))) (q (q (w 0x146c35b84190f9e 0x231a00fc1670012 0xd4c4d88e0704c6 0x354c4df402b9aa6) (w 0x354c4d9402b8056 0x344c1d3802b021e 0xae1a980051552 0x15bc0158d531319)) (q (w 0x1861a98efe8057 0x232a058c10f1399 0xd4c069c69b1c0e 0x36428f840e81b3) (w 0x15fc2bd85811e3e 0x2aa468983a70c0a 0xac0248117000a 0x146c00f802b822e)))) (q (q (q (w 0x3dcc009401f8012 0x4446804013800a 0x43e1b785aa81b3 0x1b4c13f803b0735) (w 0x3a040c5860d02a6 0xb341b78253036a 0x4a01dc00f0152 0x1f72009cbeb0012)) (q (w 0x4766808111966e 0x385417081a70625 0x12cc647821f04fe 0x6d400c80ab1652) (w 0x57600784c10352 0x572088c11117dd 0x18120aec00508ee 0x3d5449141918012))) (q (q (w 0xdc427e868d094a 0x16042d28005148e 0x260c4f28868832b 0x78468f809f026a) (w 0x654630409f86a6 0x6544e64135800a 0x16040db809f026a 0xd4c00280d2813f)) (q (w 0x23944f740d3813e 0x146c6a980d306a6 0x7c0048013022e 0x1fc0a240138322) (w 0x4e009856e803f 0x35146c783b300d1 0x3484156811519ea 0x142668d1314c2))))))) (q (q (q (q (q (q (w 0x45a069c04900d3 0x100a09ac60517d6 0x4d429b88bb0a6e 0x4c004851b01a6) (w 0x4d63748d1881a7 0x15fc2bd8f1f1381 0x274c5548d131a3e 0x45c09a869b1322)) (q (w 0x4d6302800517d6 0x15ec1d38f1f0161 0xd445548d130afe 0x4d445d899d13b2) (w 0x7a058c605000a 0x298435480f90b42 0x2c402483231552 0x129c08b401f8c0a))) (q (q (w 0x1434d88b10a6e 0x14dc6fa81168093 0x7c30280491176 0x2428d801301a6) (w 0x1b9c0be85528027 0x5ec00fc8db0d7a 0x26642668e351426 0xe6400480131376)) (q (w 0x1f42024c01313e6 0x26ec4cc83531bc6 0x1244f880090026 0x12600989f30026) (w 0xd1443582bd0a29 0x24541bf8a7704fa 0xd940af833711a2 0x30642da40b18dce)))) (q (q (q (w 0x338476889c9130a 0x9f41b3886b00fa 0x245453b862d096e 0x3c373815f066e) (w 0x4e45df8d8681a7 0x21ac55081c305a6 0x34a09ac8931a02 0xc4a058c8930162)) (q (w 0x2a7c1ba8a890416 0x17f4754832b079e 0x129474d898510d6 0x16040db8aef0b4a) (w 0x3b7a0a2c2bf1126 0x5f615f85e515c2 0xf7c5b18bdf0311 0x208422c817d13aa))) (q (q (w 0x1e7450d8a750faa 0x2bdc3cb87990f36 0x59c4b4814511a2 0x27ac15f86b71126) (w 0x244dd80490162 0x19ba0c4c0130a36 0x1a1c549830f04e6 0x2a45b08e8118ba)) (q (w 0x179c1eb8c2b06de 0x172c32080d910d6 0x27244f585fd09b6 0x64600789851dca) (w 0x21ac0ff82731d45 0xdd41958bdb0b82 0xdc60a830d01c2 0x29f41b7863518ba))))) (q (q (q (q (w 0x16bc0db82211126 0xe5459b845881c3 0x64407089d4832b 0x88426d8581036e) (w 0x261477289c90162 0xdfc0ca40e19126 0x2d2070c0e111a2 0x1cec39e87290f3e)) (q (w 0x3cc41618d01016b 0x129474d898510d6 0x6dc57785a5090e 0x1cfc62a41918b02) (w 0x33e42df8851055e 0x24542d280ab0ac6 0x70c25683711d36 0x19042f180d910d6))) (q (q (w 0x2aec77e4199930a 0x85c31985af18ba 0x1e843a7816a833b 0x2f0453f87df03d2) (w 0x14140ce89c90756 0xd145e487cf0a76 0x158c09c8a3b0866 0x277c00489bb0a36)) (q (w 0xdfc4f586b712d2 0x1320b5c013130a 0x75c77d81f9181a 0x85c2d7833d1dfa) (w 0x6761b88018809b 0x2f3c60841a786d2 0x12b40d341bf9a02 0xeac0df886b0386)))) (q (q (q (w 0x385402689c91dea 0x26140cc89d502d6 0x23441bf818902ce 0x12405889eb0322) (w 0x146c00489bb1126 0x70c6c2404d8026 0xabc161809510d6 0x15ec09c85bf094a)) (q (w 0x110c33440958ac6 0x15dc4108787086e 0x2bdc2df879d0a06 0x2544f2886b0586) (w 0x25a44ef89bb0a36 0x22ca0b5c37f02ce 0x331c09c82131666 0x36a433c85d9064a))) (q (q (w 0x18fc32089d507be 0x644468804d02d6 0x2c44f586b71126 0x146c00489bb0092) (w 0x13600781890026 0x28e0518dc304fd 0x3160e180c3018a 0x55408c80a504c1)) (q (w 0x2ccc740818b02a6 0x31400c80ab0876 0x3c0e18aef1d36 0x4660098398818b) (w 0x28e0db85810145 0x55436980e504c1 0x64055818b02a6 0x28c06080c31666)))))) (q (q (q (q (q (w 0x2bbc0db82191d36 0x126c05a40a3801e 0x21ac79882c31a02 0x27ac2c081b70146) (w 0x12f441e40a3930a 0xe7c291809a816b 0xb44054862b0176 0x21ac26183d7088a)) (q (w 0x2614772811d1392 0x146c2c081b7016a 0x12444980091376 0x4c02689f106a6) (w 0x27c41a988e9001e 0x20e204dc013009a 0x55c34381871c5e 0x2a425c84d309ea))) (q (q (w 0x2dc08e886b1d36 0x16a44338c2b130a 0xd4c26d8581036e 0x27c44f58d1f1392) (w 0x6543ca88fc816f 0x2dc46888eb06fe 0x1bac15f8d1f1392 0x146c110809b13d6)) (q (w 0x224c02480091376 0x26e009804d13e2 0x340203dc07b04fd 0x26141a9886b1706) (w 0x1b8423084a2816f 0x29743d9884d07fa 0xeac77c40bb86a6 0x19fc31f80bb074e)))) (q (q (q (w 0xc4c0c583750502 0x9fc1e782e102a6 0x2a4533823900be 0xf5c10b80e5014a) (w 0x26142c0896913be 0x86416984c3019a 0x6dc05a80b70232 0x198c28d80091376)) (q (w 0x224c024804d13e2 0x23a4007809b0026 0x4c02689f106a6 0x1a1c5498186814b) (w 0x13d40ab80a903e6 0x21ac74d83d709a6 0x26140538ec91392 0x16040db88670b52))) (q (q (w 0x136c00489bb0a36 0x27c41a988930092 0x29437589eb0136 0x1f440078013009a) (w 0x4c02689f106a6 0x4c415d81368093 0x1e6439b8391072e 0x4c02489f2809b)) (q (w 0x2ccc3ed818c8093 0x1a2434886eb0db6 0x12dc714800f09f2 0x1f5c1b884a50032) (w 0x160454c85a70b4a 0x12dc09c409b8382 0x29637389030b4e 0x27c41a9809b11d1))))) (q (q (q (q (w 0x124053c1c1014a 0x4c28d80091376 0x27cc77f88d0816b 0x244dd851b0136) (w 0x2d44f582bf0092 0x8fc02840b78026 0x5946ff825504b6 0xd140c5818f01d6)) (q (w 0x12404d81c1016e 0x15ec74d80b50a36 0x244dd81390156 0x24432e40b78026) (w 0x244dd81c1016e 0x3502048c0130092 0x18cc0bd80b78d12 0x2eec09489c901ce))) (q (q (w 0xd1c5e48dbd0e0a 0x12c28a8345069e 0x1adc3c385050336 0x59c4b489df09e2) (w 0x4e45de8433025a 0x2c343a686470c92 0x16fc32089d50f36 0x21ac6a687970586)) (q (w 0x26c468837f0122 0x2d44f5851b0092 0x244dd89f30ac6 0x1844f8404b8026) (w 0x26c46889f30096 0x146c00489bb0092 0x27ac048886b0586 0x502025c013016a)))) (q (q (q (w 0x12c030c12d0546 0x26c0e08139177a 0x146c00489bb0092 0x364c74d404b8026) (w 0x127c5a084c68123 0x5f44ea81d5177a 0x1e5c3ce8a1b1042 0x1adc048886b1a9a)) (q (w 0x59c4b4837f0dd6 0x2d44f5809b11a2 0x70402585a70b4a 0x2400989bb0092) (w 0x12e00989f30a36 0x4b41518bfd00c1 0x26ec0e0804b00c3 0x12600980490012))) (q (q (w 0x23a2025caf30c75 0x24645b83510b02 0x26ec29b8de31331 0x4c02488b70012) (w 0x57c19b8018816b 0x54205dc6e70e3e 0x24405d89f1016a 0x4c00489bb0092)) (q (w 0x3b2c4c240b58a36 0x3062d286771d36 0x1f546808c6b1309 0x6f44358eb10f36) (w 0xd4427e83710182 0x30604888b71126 0x12445b83510fa2 0x27ac28d80091376)))))))) (q (q (q (q (q (q (q (w 0x4c4f98013016a 0x1a1415786f4816b 0x167c468837f0c5a 0x29437385810272) (w 0x1432052c8b70176 0x2e3c46840cd838a 0x7b40bf40e58b02 0x3ae0528999099a)) (q (w 0x33c41086471af5 0x319455c85fd0f3a 0x26145ee886b0636 0x19dc3eb84871d36) (w 0x3c4b481bb0b4a 0x27ac1b883510fa2 0x3ac292853509fa 0x146c35b80a501ca))) (q (q (w 0x26ec05a8049116e 0x1f4205ac0090026 0xd4400489bb0b02 0x2aa40098049116e) (w 0x2d44f885371332 0x260098049116e 0x272450b81470725 0x1a6c4ea82f500ba)) (q (w 0x4e4468818306fe 0xd442bf857b0b02 0x27ca024c9eb099a 0x2672004c0130012) (w 0x1eac07640139f1a 0x2d62668a611a42 0x1c82067c8210265 0x15fc36140eb82b6)))) (q (q (q (w 0x2f343e340ed8af6 0x2cac4c241199796 0x184c55582f8823b 0x2408e800b1392) (w 0x12645eb411d86be 0x4a64c2886b1e62 0xeec21683d904d5 0x3b5a099c475011e)) (q (w 0x4dc145832d01d2 0x9940b783971a4a 0x313a0a3c3510722 0x161c37982c71666) (w 0x1574577803b07ae 0x27c201dc00f036a 0x47c468803b164a 0x3ad4378870301ce))) (q (q (w 0x1ff43d0896913be 0x26145ac87f31416 0x27cc00489bb13d6 0x349409b804500da) (w 0x1d2c0a388b70252 0x1ff43d0873f0e26 0x26144f5849716b2 0x244ef89691376)) (q (w 0xec26f89988077 0x26145ac87f3145a 0xee4dd89eb0012 0x39e649811d13e1) (w 0x234408ecb8f13e5 0x2662073c9eb01ce 0xd4407381518f82 0x3cc4f940e78012))))) (q (q (q (q (w 0x124c3d08a350b26 0x36043d28847108a 0x27c44e483530c26 0x277c00481930016) (w 0x3ce4dd89eb12d2 0x3ad464e87930b25 0x1cf439f879f0ffa 0x28b43f98ec482a7)) (q (w 0x4ac00184df00ee 0xe02287190e0a 0x4c400186f71d69 0xe1f38153026e) (w 0x32742cc8c810049 0x266400189f2804b 0xfc407388b701e6 0x2427889eb0076))) (q (q (w 0x26ec449896913be 0x164c62b8e4a8007 0x1e7c3fe82650722 0x1cdc39e873f14ea) (w 0x3a43a3403b86a2 0x4dc022806d0e5e 0xd445c7803b0262 0x277c00484f113e6)) (q (w 0x26ec44988b712d2 0x2bbc0a64077930a 0xa3c08f86c881cf 0x1cfc1ca8131026e) (w 0xd3c20287fd0f42 0x381c1bf85751bba 0x159c2b88dcc81d3 0x2c6c1be83790342)))) (q (q (q (w 0x1afc56b884716b6 0x234407389f106a6 0x277c004812901d2 0x26ec4c2866312d2) (w 0xe9c0ba40e793e6 0x245402f80ab189a 0x6d40d4844d0716 0x27cc07488d108ee)) (q (w 0x26645ab812913e2 0x26ec4b4800901ce 0xc03b89850cc6 0x158c67140779126) (w 0x23446498aa913e2 0x240a889f3171e 0x1b1c07540e786a2 0x2a1413f84fb01fa))) (q (q (w 0x39c45b84cd0266 0x93c6fb40e9801e 0x31f412b84350f26 0x1f2c27285930b32) (w 0x28b43cf87fd04ca 0x1cdc39e873f14ea 0x6843c98df681d7 0x1f7c24a80d10f42)) (q (w 0x2e6c26f85930b32 0x2bbc09e80eb026e 0x198c4b489df0012 0x3465ab89f107e2) (w 0x344079c3e711a1 0x24074899913e6 0xc03b80e7116e 0x1bf2001c9bb1126)))))) (q (q (q (q (q (w 0x3464c2807780ea 0x27c405a8d450a71 0x34400589c912a2 0x26ec4498009116e) (w 0x2d626689eb0006 0x64c4e48d1f13e1 0x34405a89eb0016 0x224c4dd800313d6)) (q (w 0xd443b840b58012 0x2a4154823e81d3 0x121472f81af01c6 0x31dc39080c30952) (w 0x38e00781b5122a 0x3f65178ee71391 0x17c07e8aef01c5 0x21ac06887b7026e))) (q (q (w 0x27ac07488b70ab2 0x2d5c4f880030012 0x26ec44980b51332 0x1cfc38986b281a3) (w 0x234401287fd0f42 0x27ac05a899901a2 0x224c4b489df0012 0x27ca05ac0031376)) (q (w 0x261403a81370076 0xc4b489df0012 0x234201dc8931376 0xec4f98b8f1926) (w 0x2acc5fa40d1916e 0x78406889f106be 0x22dc01d800b1392 0x9fa005c0030012)))) (q (q (q (w 0x18245428b7308ea 0xa544f9403b899a 0x1e7c3fe85990912 0x27ec09b873d0e7e) (w 0x277c004898500ea 0x64c4f840d192d2 0x27cc01d88d11752 0xc4dd889301a2)) (q (w 0x1e8414a400b8016 0x2c6c5ad88470912 0x1162068c3530d7e 0x2407380e38f6e) (w 0x2c4cc89bb0006 0x11dc00c40e79126 0x6a41c580ae81fb 0x4444358179015f))) (q (q (w 0x4ae0048b988253 0x1cdc5f780af10d5 0x240718129068a 0x3cc0958b5713e2) (w 0x266407388b713e6 0x224c00480b50016 0xc4a001c0031376 0x1a0427f869100ae)) (q (w 0x28741b889148017 0x2be50e819c80af 0x2cca05ac00f04c1 0x3c1b140e7801e) (w 0x4a6007880481e7 0x1c82095c00f0745 0x3c63a4133801e 0x536007846c827b))))) (q (q (q (q (w 0x24920a9c00f10f1 0x3c1c24155801e 0x56e0078ee082af 0x20b20b2c00f07ad) (w 0x3c5ae4167801e 0x5d60078cee82d7 0x13220bec00f0ac9 0x3c7d44183801e)) (q (w 0x35e00780d6830f 0x297a0c4c00f0a81 0x3c03e418b801e 0x3e007823c80fb) (w 0xc00486fb02a1 0x2ad20a8c8b706a2 0xcb43b78753004e 0x5c450c8391056a))) (q (q (w 0x186c3a4879902de 0x5444f884cb14ba 0x27ac4ef80090b66 0x13e2013c8b706a2) (w 0x26640c6c4cd0122 0xd045b641938006 0xd444c280090326 0x9e01389c9116e)) (q (w 0x266426680ed09f1 0x5920cac0030aae 0x21ac468810f0b02 0x245cc8ec9009a) (w 0x224c001896913be 0x190406c886a809b 0x28c4ea83dd018a 0x155c4c288930b02)))) (q (q (q (w 0x27ac26d8003004e 0x3ad40f58a268147 0x19403687030eaa 0x1edc1a781371906) (w 0x2402680a311a2 0x16cc4f5896913be 0x261401381951126 0x5ec475404d93e6)) (q (w 0xc2668e351426 0x47c03681ee818b 0x348c62687a10246 0x139446887df06fe) (w 0x3144cc83ab0146 0x224c4b489df0012 0x272401389eb130a 0x2662013c9f3009a))) (q (q (w 0x24556404d96aa 0x9c051c9f106a6 0x153c07680ba804f 0x1a14169886a81b3) (w 0x3b7439b84ab1a02 0x189c06c830b14ba 0x261444980030dce 0x378c468410f804e)) (q (w 0xc00481999f3e 0x1344f988b706a2 0xd44004810f13e2 0x29ec5b6410f916e) (w 0x43c4e48193130a 0xc2a087c009116e 0x28c2ab801f0dce 0x64e08780270006))))))) (q (q (q (q (q (q (w 0x26641d58c4b0269 0x4d60018009003e 0xc004819913e5 0x4d44f8804d06a6) (w 0x9c08781931392 0x2662013c9850012 0x634001404d81c6 0x224c0138009009a)) (q (w 0x65407089f2809b 0xc02685571126 0x38601389eb057e 0x272477280c51331) (w 0x134013898501c2 0x266405889f2804f 0xc2ab8027003e 0x3b72013c0a3009a))) (q (q (w 0x381c46880c1143a 0x22dc1a88003004e 0x1342026c9f313d6 0x1b9c0af82270266) (w 0x3160c483cc8183 0xb4c0e38581015a 0x12f448181510182 0x9c218804d0dce)) (q (w 0x1104271404d8006 0x5bc0b8832d0052 0xad43cc87490722 0x13bc67384cb0586) (w 0x277c4f5861b1262 0x27c2014c9f106a2 0x266445b804d1452 0x13601380030862)))) (q (q (q (w 0x17243ce8487019d 0xef40fc83950826 0x21ac13f82c3011e 0x2544f28a4b1c2a) (w 0x196c6f389d50c82 0x644468837f143a 0x155c4f9889313d6 0x33e0138003009a)) (q (w 0x17743358c6b09ad 0xf7c39640e18c82 0x208407089d501c7 0x9fc16183950f3a) (w 0x27945258e1510d6 0xf7c10b85d881c3 0x25431f864113aa 0xdfc06789c901c2))) (q (q (w 0x155c4f9819111a2 0x13400180271126 0x1bac433409593d6 0x1e64758886b0386) (w 0x2544f8835314ba 0x134001802713d6 0x224c2ab80d2812b 0xc01384311332)) (q (w 0x27c2026c095009a 0x24026809596ee 0x319476a8798809b 0x22dc4f58351009a) (w 0x3b7404880ac819f 0x33c0018027143a 0x10c451489988123 0x27c445b8003004e))))) (q (q (q (q (w 0x379c1cc40918122 0x9c4f98a1d0cb6 0x8cc02640cf8006 0xa7457b40d393d6) (w 0x27244f9814511a2 0xafc0698557019e 0x244026800313d6 0x26642ab80b0809b)) (q (w 0x24402689f30862 0x2404a8003004e 0x9e0b581d68007 0x1363c48d2100b9) (w 0xf12005c00b035d 0x151c4cc405d8212 0xf3c1f48baf04fe 0x13fc2e885da8123))) (q (q (w 0xc3c54d868f0122 0x85c4e48d9f0622 0xc004831b0896 0x23ac4c289bb13d6) (w 0x1741f989c88123 0x28d42ca856303aa 0xe5c386879f1332 0x125c4758091057e)) (q (w 0x27ac0018009130a 0x2564dd88b706a2 0x27cc5c7800711a1 0xf7c0018097032e) (w 0x22dc04a88eb0a0e 0x74c11d400793d6 0x1fc16b83e90286 0x367c188830f19da)))) (q (q (q (w 0xc6c10b8155019a 0x1c00188eb00ff 0x6ec6e9800a812b 0x13f43408e1506e2) (w 0x1240bf89f08017 0x1260018aa90f76 0x29d431983c313a1 0xe5c55c87991392)) (q (w 0x39427c81d50d1a 0x644f582bf06a2 0x26640148371093e 0x23ac4f980090092) (w 0x1e00388b7012a 0xa626683830099 0x2a0c077805d004d 0x1e6414a4027899a))) (q (q (w 0x2e64386859307f6 0xc6c0dc40499662 0x1c02ec003009b 0x11e4014409591d6) (w 0x2aa40138d0908ee 0x381c02488d11332 0x277c4b4800913e6 0x22dc1a88985000e)) (q (w 0xc04a88eb1376 0x25a400480d0804f 0x26ec04a898513be 0x9e4f9802713e2) (w 0x9a014c05d11d5 0x19540634049831a 0x1b9c4f980a51dba 0x23ac0018027000e)))))) (q (q (q (q (q (w 0xe9c0ed8cde80bb 0x200c2778ab51392 0x127c1b88999122a 0x261400380090092) (w 0x25401388b706a2 0x9e02e89f111d6 0xed4755808d083d 0x5b40ba80be8093)) (q (w 0x17605984771486 0x290c287868d1a61 0x47445b409587be 0x9c475805d11a2) (w 0x35a003c003000e 0x2692013ca5b09aa 0x245407a818b04f2 0x2bbc09f8f450716))) (q (q (w 0x3c2204bc1b30daa 0x15a052c9c90c4e 0x15e0e085811ada 0x235a014c0290121) (w 0x1334096805b1a8a 0x13fc338816480b7 0x19f422383e50b0e 0x18fc08c40918bce)) (q (w 0x1cc6f58cfb0fee 0x1ce15f85fd092e 0x19f477285e71391 0x11c409e8c770abe) (w 0x1c475805b1332 0x18440fb40b18006 0x8946788073068a 0x27ac2fe80b110d6)))) (q (q (q (w 0x4f2039c00911d6 0x251c435856308e2 0x1cc4f88353044a 0x2402d89990de2) (w 0x125c47580070006 0x189202dc9bb13d6 0x1d5c4068415008e 0xd3c3b58701099e)) (q (w 0x31941bb837b06a6 0x1ff43d08769072a 0x86c2cc8cfb1756 0x234415f85fd092e) (w 0x277c00489eb00b6 0x26ec4c288eb0b96 0xe44e440478052 0x35840d9804711d6))) (q (q (w 0xa201cc003000e 0xe4014c9851dca 0x1c0018d611332 0x7c44f840398146) (w 0x234400380031ac2 0x3a4c707405b8072 0x1e8c683814d0786 0x329c31380a50ba6)) (q (w 0x27c41a2863f16ca 0xdfc5d48e07080a 0x27cc4e485af0aea 0x266401489c91f2e) (w 0x23ac003800900b6 0xe446880471376 0xe61f28e988053 0x1c4cc85511b05))))) (q (q (q (q (w 0x182023c0030052 0x1c00180290382 0x5ec1a280b680b7 0x1e62030c0f50a2a) (w 0xdbc1c7820317a6 0x18cc0308037068a 0x127c1b88915177a 0x70400489c90b5e)) (q (w 0x16c15f804709b6 0x23ac4f9837f13d6 0xc2ab809b11a2 0x11c77280070052) (w 0x2a6201bc05b130a 0x1c001809b0072 0x2b545f2403991d6 0x11e1a9837f0d7e))) (q (q (w 0x27c401c88d113e6 0xa4004805b006e 0x1a443ff403793d6 0x37fc0bd83e9043a) (w 0x127c74c403981ea 0xc0148037014e 0xa014c8eb000e 0xde47580290ac2)) (q (w 0x2cc04b81751485 0x2c343ac820e80b7 0xd3c324879b0ede 0x23447038cad15ee) (w 0x347c25f89f100b6 0x1bc44e48c7903c2 0x1c4ef89f30ada 0x23ac01480030b96)))) (q (q (q (w 0x26ec01b89eb057e 0x114c01c8172806f 0x155c69a8915177a 0x219c02b80b30dd6) (w 0x12941a580070382 0xc47580371b52 0x17404a40078052 0xc01488eb000e)) (q (w 0x2294155896a806f 0xf7c00380371b52 0xc47580290166 0x1e75e88a68007) (w 0x1224014cb370529 0x265a01bc9fb026e 0x1f6201cc9910402 0x1401c805780ea))) (q (q (w 0x390c18e82408073 0x22c4266801d0b22 0x1cfc4ae87a1028e 0x1ff4389874b092e) (w 0x144e789d316b2 0x274c5ce89911826 0x2e7a00ec58d000a 0x35141e78539087e)) (q (w 0x2d643fa8af91a12 0x2460d85e3099a 0x2e740048003003a 0xc00e860f0012) (w 0x18dc00180330012 0x164a00ec003000a 0xce52e87f31f3a 0x259403a80370291))))))))) (q (q (q (q (q (q (q (q (w 0x319c4f784cd13b6 0xde03b8039000a 0xe6689855b07d9 0x2400e80370c6d) (w 0xa00ec003000a 0x232200ec01d0bde 0x15bc00140379bc6 0x1765aa899080b7)) (q (w 0x17434d8b551339 0x263202ec117000a 0x153400c406196aa 0x232a039c57f01da) (w 0x2aa2023c9d9008e 0x18141b8807380e6 0xd8203bc003003a 0x3e7a04ac0471a3e))) (q (q (w 0x2544f788cf06a6 0x18145f581171bc6 0x16c00e800900ee 0x181203bc003000a) (w 0x174001801d17d6 0x1dc001801d0012 0x233a00ec0030612 0x92202ec8b5171e)) (q (w 0x14e4275813308e6 0x32441dc8d8f1e5e 0xf9c4654077899a 0x3a443288b1009e) (w 0x1444589910ab2 0x1a9437780770d36 0x4944e040958b1a 0x1a6c2788231000a)))) (q (q (q (w 0x3ac4344095812a 0x3af445a804f0142 0x1dc4cb896507e2 0x25c1f388ce812f) (w 0x1a943778077132e 0x22442c684f10462 0x160c02e4097812a 0x742668a85030e)) (q (w 0x233c01d88b480bb 0x1744f68ba915d2 0x3b9c4cb405d803a 0x25c4e381e100ba) (w 0x7402d8009012a 0x6840e6405d8006 0x943fe87a10e7e 0x21bc45d804f11aa))) (q (q (w 0x1dc4ce855901d2 0x13c411886a50dde 0xafc44b89710b1a 0x834128402593de) (w 0x1d841ca81cd1776 0xd3c1a387990e6e 0x944e68ab90dfe 0x27644b889ef057e)) (q (w 0x14004805d112e 0xc00e805b0462 0x1b947a0402589e2 0x27a027c6a5000a) (w 0x11c4c888b10662 0x1e8450c869b000a 0x10c450e86bf108e 0x13c08b86ef06a6))))) (q (q (q (q (w 0x16c00482bf0d4a 0x19640128003003a 0x15144fa401d8006 0x744df89ef17d6) (w 0xc2402d8003004a 0x3b944c6401d8006 0x3444eb40259362 0x4da023c95d13b2)) (q (w 0x122403a89fb0052 0x8c44b689f50053 0xd4c019404f89e2 0x17ac0a4804f0067) (w 0x2f1c2668005008e 0x62027c4f10462 0x3514131860b112a 0x2aa46848cf508ee))) (q (q (w 0xd4c4608ad706ea 0x13c4c489871752 0x15bc5e384cd000a 0xcfc1318038809f) (w 0x37ec4638aa91a12 0xd4c35f88470f42 0x2f1c02789bf022e 0xe66a98005099a)) (q (w 0xa603a802917ad 0xa439b86c5129d 0x2672014c075026e 0x15bc03a80290fb2) (w 0xa627880390462 0x444460817910b5 0x261c40883451c0e 0x26244ba800716ae)))) (q (q (q (w 0x1e01c856f0052 0x354c4c6805712f1 0x18dc2b78039000e 0x2f1c00e4007800a) (w 0x1a6c02340298006 0xc002800905f6 0x261c0f08ac28073 0x1c014803912f6)) (q (w 0x24001801d0ade 0x262478689cc8073 0x742b780070072 0x273201cc0090006) (w 0x11e4c4899d1dca 0x13e4d98de31195 0x37ec5ef80371361 0x1afc42387a10e26))) (q (q (w 0x24014811706a6 0x742b780070006 0xa601c80090006 0x136c00185510055) (w 0x1a42ce8aa88057 0x1ba42a98beb0056 0xc00e8029137e 0x354c01240298072)) (q (w 0x11c2e7856f000e 0x15bc00380390052 0x18dc0048003003a 0x275a003c003000a) (w 0x3212012c99116ae 0x303a014c99b04de 0xc4a014c02916ae 0x1c2c666825d043e)))))) (q (q (q (q (q (w 0x352c01781150036 0x2aa423b80190af2 0x16c45e38b730076 0x1334542800500ce) (w 0xb8429f858a8037 0x9fc5548d451ade 0x234c5c788b90666 0x1334542858d13ea)) (q (w 0x19c2d8801b0066 0x16342b78bc7000a 0x21b40758bee8057 0x27d475e88b902ba) (w 0xfc4331896d1336 0x2f1c27882310ade 0x2d5c60d40338056 0x2f1c00280250066))) (q (q (w 0x2f1c01580290056 0x26fc7cf88c6804b 0x45c1a984310036 0x354c030401b978e) (w 0x15bc01281170036 0x740038bc70012 0xc00286370006 0x6ba001c0030612)) (q (w 0xc14140078782 0x6e10b815a8013 0x7603c80850255 0x32a012c0f90241) (w 0x9d40548b6700a2 0xa60c7820706e6 0xc48880051db1 0x20c13f40038012)))) (q (q (q (w 0x21c03d4005811e 0xae25d80188013 0xce66985630669 0xa8201bc6950005) (w 0x1b041d4801908ba 0x1c4438b82e9139a 0x92c4d783af09b6 0x125c4b889e713ea)) (q (w 0x28d43dc882b13fe 0xfc47a986a31066 0x33942b188bb0a36 0x288c16489ef0006) (w 0x20d438986f11e4a 0x3d4c4f789d90d46 0xc1f886a1006e 0xc7b680030d2e))) (q (q (w 0xc04c899c8073 0x11e78280028077 0xe60018f050071 0xa02bc6970005) (w 0xe601c805b85ee 0xe7202ec6990005 0x1b4027872f07d2 0x4dc09886e300ca)) (q (w 0x1cfc2fc858d1c6a 0x13e0018dd1106a 0x38d40278b6304fd 0x1a5470c89f50f76) (w 0x171a01cc0390006 0x257c46a85af0bce 0x22ec43781db074e 0x340417684e10dc6))))) (q (q (q (q (w 0x38644fa899d1446 0x1cfc2fc83f10d2a 0x20ac51688350e26 0x365c01c80031ba2) (w 0xc1ea80030d42 0x1c241e78d088073 0xe2027ce31074e 0xc6e887670462)) (q (w 0xe6001869900ae 0xe402bc1d90005 0xca01cc00305ee 0xebc4c540338932) (w 0x26ba030c003131a 0xc4ce89bf0132 0x153c025873880cb 0xe4373801f0d7a))) (q (q (w 0x17c23d404b9bc6 0x72c680813710de 0xc35188350e7e 0xfc44ec806509b6) (w 0x267460c89cc80d3 0x1b9c025829b0616 0x85c4d789f5065e 0xfc401b806913b2)) (q (w 0xc351882b0072 0x1a14358807c8097 0x36465e8f1b04ee 0x1b9c718854f1c6a) (w 0xc2a034c3f11242 0x329a036c6e716ca 0x26fa03bc5f30396 0x1dc26d8001075e)))) (q (q (q (w 0x600183f113ea 0x27d4034806d0be5 0xfc400189d90002 0xc01c804b0d2a) (w 0x1c22000c0030d32 0x76c1d3822b1dda 0x17fc3138ca71a0e 0x2b3441a876900ea)) (q (w 0x2b3477788348097 0xe402589cd0006 0x401b89f513b2 0x166c00d40018006) (w 0x28d403880328097 0x2443740339066 0x1a8c16780330796 0x72c2f9801b0c12))) (q (q (w 0x26bc1f884cd1176 0x2ac45ab80610096 0x26fc00189d907e2 0xce0f981c88013) (w 0x6c01985f310e9 0x244d78de3133a 0xc4ec835307e2 0x2d45a28f1e8013)) (q (w 0x26740e5859b0b8a 0x562d780151f2e 0x76c54583f714fd 0xc9c2f980150392) (w 0x2446a89af13ce 0xc4ec866307e2 0x401c804706a6 0x60018699006e))))))) (q (q (q (q (q (q (w 0x2004c54f0175 0x9fa000c0030d2e 0x417b4015867a 0x1143ad40018006) (w 0x1a8c41a873f0262 0x4c43ad82230037 0xec435188350e7e 0x1a8c41a87a104a2)) (q (w 0xce3b987050e32 0x6c01980230c3d 0x20d438987cb0eb6 0x6e01b80030d46) (w 0xc4c30886f10e61 0xa5c1a28667042e 0x16341ca8b4d06ea 0x20d43d086630d42))) (q (q (w 0xc35188311042 0xf7c4cf4023856a 0x39a426f85d71152 0x1a3c30886db0a36) (w 0xa5c6d983130cce 0xe5c1ca834506ea 0x20844158a2d0f42 0x85c0d182b51062)) (q (w 0x8c00186a3106a 0x6c01b89d913ea 0x152c0e8401b8002 0x1a1c45d80e71baa) (w 0x288c19782fd1af2 0x26241ef82170856 0x276435188350e26 0x27d44f789af0006)))) (q (q (q (w 0x8c400d8001006e 0x8e6ca80028037 0xce1a2851b1ba9 0xe4201cc2eb190a) (w 0x2a3c3cc84df0066 0xdd401c878314ea 0x267453383130ac6 0x259c343868f0f56)) (q (w 0x85c303842b0bb2 0xf7c4fa80230036 0xdc4ec80011312 0x2d8c002401b8006) (w 0x26fc6d484a5017e 0x27644c483df0036 0x26ba002c001006e 0x1a64002801b806e))) (q (q (w 0x386400140058006 0xce7a580028047 0x55c18940398002 0x32fc3df8a7e808b) (w 0x17c35187990bda 0x396c545883514ea 0xd3c3d5899d0342 0xdc30389cd03ce)) (q (w 0x8c001803907be 0x6a002c001000a 0x1401cc76d0496 0xc0028dc90006) (w 0x11e7cb814e800b 0x27ba025cc59015d 0x17d42fd89cd0086 0x1cf451688330d46))))) (q (q (q (q (w 0x2732021c0030e6e 0x20d412882911de2 0x31041a388d50122 0x3cfc35a86f10d46) (w 0x1a8433185fb057e 0x16340218bef10de 0x8c44b88ebd1176 0x2732030c00309e2)) (q (w 0x20fc0738047074a 0x3af445d806113de 0x27644c487ab133a 0x12c1e440478006) (w 0x2d8c05c8c3313de 0x2fbc4378047137e 0x8843d5899d0086 0xdc4ec898907be))) (q (q (w 0xc00280010d42 0xadc5268e648087 0x32cc0028043069e 0xc01c80058006) (w 0x1a5c00180051b92 0x35b405740058006 0x10e21889ae8073 0x10aa023ca291339)) (q (w 0x26bc70c83df1626 0x402e80371312 0x204c4e6405d8006 0x1d9c3518e190bea) (w 0x262400189ef04f6 0x401b805d000a 0x1e841a98c6480c3 0x1842fd86a3106a)))) (q (q (q (w 0x186001805d000a 0x37045a680410ce5 0x20ac50587a106a6 0x1a8c41a8713069a) (w 0x27340f080030bea 0x1064f789e700ce 0x6c2034c3a50005 0xa020c9890082)) (q (w 0x19c4e685f500d6 0x27bc4c4897113ce 0x10e2033c0410006 0x32145f78ca50ae6) (w 0xd745cc87370fe6 0x4c0e78b7100d2 0x1adc0208067133a 0x403089bf0a8a))) (q (q (w 0x16c01b805d000a 0x8c02b804d0003 0x276403f8000800b 0x6c00280370cc6) (w 0xc34c80031eda 0xc6c2508142800b 0xdc4d787bb004a 0x6e00186990002)) (q (w 0x3f2011c3d50005 0x15841d740418daa 0x172c002801b0046 0x16b2002c0010006) (w 0x3c4c0af8a45098a 0xc0028e188037 0xc341088388800b 0xb8426a8d9f02b2)))))) (q (q (q (q (q (w 0x38ac534818a809b 0x2aa42c58e030a26 0x182406d88ec80af 0x24242c482f080b7) (w 0x16a02ec1b31e8a 0x11dc26685911a8a 0x15c16a898880b7 0x34246af8d4513ea)) (q (w 0x14096887d099a 0x13c446a82310002 0x394202bc003137e 0x4b443e85971bde) (w 0x10cc09940618002 0x15cc27e8d930f7a 0x39f464080610ac6 0x28d41bd8377069e))) (q (q (w 0x20cc6208b4d0f42 0x21bc35182bd106a 0x15c01d899d007e 0x4002812d10fa) (w 0x26fc27888d50462 0x380c274403f8006 0x15e2668aa91a8a 0x1864ce819f0b6d)) (q (w 0xc4df803f00ae 0x143c2398410807f 0x62c0408a4b00af 0x41407a81010076) (w 0xfc4df80010a12 0x1334696802480cf 0x184012c0010006 0x26fc01f806700d3)))) (q (q (q (w 0x16c032403f8006 0x4b40d9805d027e 0xdc278803f0002 0x35146a4801880b7) (w 0x26fc02d8061099a 0xdc001803f08ee 0xd146dd89f480b7 0xaf45a68245190a)) (q (w 0x9e4259856310de 0x6409d8a4b18be 0x50401d899d0316 0x41407a810104be) (w 0x4b443e85090366 0x423b8003000a 0x26fc01f805b00d2 0x4201dc003006e))) (q (q (w 0x40e084ad0d26 0x155c26f899a807f 0xd141a9802d0a36 0x1baa016c0010382) (w 0x169c2d28011096e 0x2a6400186a10fae 0x2cc70c405b8b02 0x704001857d00c3)) (q (w 0x1cac06a40658002 0x2624566849b106a 0x305c04e886f00ca 0x6c0c7803f13de) (w 0xd141a989f50aae 0x17c1b8858d000a 0xc00081c1027e 0x3d1403088ec80cb))))) (q (q (q (q (w 0x70409f812d0102 0x18601d80010006 0xa41ff86d117f1 0x2ac13e83cf007e) (w 0x23b40088b631d42 0x11c40138079093e 0x1ee43ee886f1f16 0x2b3441a88330f42)) (q (w 0x4b403280611312 0x17c1b88003000a 0x401d81c1027e 0x36441c74011806e) (w 0x28b4116802d0416 0x20ac15e87a10ed2 0x35c566886f106a 0x3854348898904fe))) (q (q (w 0x1604523805d00aa 0xdc0088a991bc6 0xc002813f00be 0x46000803b0382) (w 0x9e0028ac10fb9 0x5f411782df1b21 0x1443758a79055e 0x3e2c055827d01ba)) (q (w 0x27d41a9802710de 0x4ec00180370d42 0xdc400b81c10282 0x40413f803b1ae2) (w 0xa6000801101ea 0x62c62f82791a81 0x1ee44108b7a805b 0x20cc41889cd0ed2)))) (q (q (q (w 0x26245668ee5106a 0x140138345005a 0x7042c6801b13de 0x35c41b880170aaa) (w 0xb6001827f0002 0x39c11f86391a81 0x14402c80bd18be 0x21bc7c580ab01ba)) (q (w 0x1554014801b005a 0x5041b8813b002e 0x16340028037133a 0xec6b881050382) (w 0x4407a810104fe 0x350402d401b8002 0x6ac2aa8e2902ee 0xdc402c8d69002e))) (q (q (w 0x35c400d8a990b02 0x4407a810104fe 0x46000803b0382 0xb8426a857f08dd) (w 0x58200bcb631c2a 0x9a00bc0170d62 0x2e0200dc8bb06a2 0xc4c47f820b0ec2)) (q (w 0x1cc0b0833b139a 0x9fc4ce82e114d2 0x17c03c80851452 0x14049813f1312) (w 0x40e283711176 0xa401280468053 0x22ec1a8801b10de 0x273400b8a688037)))))))) (q (q (q (w 0x1e40428ee504fe 0x24c09f899d1312 0x7141b8800511b6 0x3a744f740178002) (w 0x1e845cc8c650a36 0x267435188351056 0x21bc0e28017004a 0xd4400d89f5004e)) (q (w 0xc00280371176 0x5e00880010076 0x58c24f87db0191 0x740ba81ad0016) (w 0x6ec002813f1ae6 0x13e434883711c2a 0x1dfa005c0010b02 0x58c0d7831308fa))) (q (w 0x27d200dce15035a 0xd4061829b1452 0x6c01783571f16 0x267434888630236) (w 0x385427c800b06e2 0x160401b88bb1bc6 0x4400b8a990376 0x5c0010076)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,983093),(2,434216),(3,569519520464778475491795542057),(4,9335137992517187461333),(5,14429257781),(7,6973698020061322969128),(9,1135023662786420829),(10,1040455773166125188),(12,14631420108),(15,9335137992516717682845),(16,139104932864040),(17,1753141),(21,1085487370991157393),(25,13422362677),(28,8302034750497564655773),(32,118211191840927),(33,1013427027636633686),(34,97868078956703),(36,596756620619713267872695754793),(37,8302003217603390218373),(38,64986551917760505976086568),(39,626465669888815026931123953689),(43,67708074114660542335664264),(49,34714767393885434938667962935482419152891448508460),(62,132503634845736),(69,139099831173160),(86,9335137992517187502281),(87,123709488201929),(89,127008023060627),(96,9335137992516717584560),(98,626466576952150699860590985417),(113,1040455223410761861),(120,15504023604),(121,103915527053364),(123,101165338615860),(125,86321663205428),(127,117107988783156),(129,86321931657268),(131,84122639835188),(133,117108257234996),(134,86321663090740),(137,117107988668468),(139,138555176222816),(147,68726255099945),(148,139100905914420),(151,1261030437330010129),(156,9150598493086072537208),(165,15384863813639971528733),(169,1139548706783461428),(171,12819202207),(175,1153060607929049303),(179,9445872508950931685428),(180,3837251564191997018129),(192,9335178524913900683425),(193,109411675840564),(194,454910296507883545),(203,112713432350856),(207,954848891366023261),(210,136349643431960),(229,11073994836),(250,90718635196456),(253,828757449729155124),(258,131949919142000),(264,11745419304),(267,15503515688),(280,876630),(283,4612194984564613259293),(284,747688257047805992),(289,8892371076208741384232),(300,123709488226502),(312,117108995465268),(317,14362329209),(319,9798992004),(332,279807093602250689957939453977),(333,139103322218702),(348,7379589433477626142761),(352,8523364146483743998084),(364,1466420),(383,828760198978109492),(384,846774597487591476),(385,846777896022474804),(387,2039860),(388,2039961),(394,12415565864),(395,12416393268),(396,16711622708),(400,138546787024920),(404,1819512527466668073),(438,139100905775156),(440,15101288663),(460,136354877923448),(493,16711950460),(536,123709488275657),(548,711636914335367193),(556,10331293683944152965145),(564,34088887197704),(577,8412152194057900466201),(594,123709689569481),(647,1008924527857025182),(652,69521425950594337068081193),(673,5192893615455686093423522372681768),(676,563012082606612509),(681,9445818456958974992544),(693,572025879401029680),(695,2039848),(712,118211795296391),(721,9187564039927376830671),(733,108312969494662),(735,572017632124321840),(779,16644751446),(809,9060122664),(851,136905372737720),(860,14430027871),(861,66497856856305024539598900),(862,9335137992516717682876),(869,12751937588),(870,10268868660),(871,846777896961876020),(897,1823994134176776196),(915,1013428127953821748),(927,3547417),(936,123709756727494),(943,16711663668),(946,1711436585461653596),(951,1783483730447679532),(966,68726725001276),(967,544992734415757337),(968,89464348029139843910148101),(976,3547457),(982,9445746397711977652305),(989,127008023158919),(1002,3449113),(1016,136901815468084),(1023,72544072523012588657066150),(1031,1080950232232017972),(1038,12349243444),(1039,12349464628),(1040,3481969),(1042,968361341596360756),(1044,9335174030109158121524),(1053,17181909044),(1066,1121513416210751540),(1068,828750302635253812),(1071,8301863579623105798196),(1080,11745304628),(1083,1139479978447175704),(1090,9445872508950931791924),(1118,12349390900),(1133,1139534415213011092),(1135,1026930674324283433),(1148,1035953266741813289),(1153,5192923331156999191128259740041336),(1161,14362337366),(1165,14362280022),(1167,117656267980886),(1199,1026930674659663941),(1285,3416445),(1294,123709488226505),(1302,3416405),(1306,3514721),(1311,4612194980716792684617),(1313,127008023134409),(1339,9445872508949925167261),(1346,118211594494087),(1356,123709488152735),(1359,4169292949822187552793),(1387,68725651259452),(1403,175930383663135),(1408,936861435924906117),(1409,1126026365982359730),(1414,3449129),(1440,127008492937417),(1457,14430027923),(1480,3837202016899514548232),(1520,1585320401457291293),(1529,828754151395762311),(1535,12349489215),(1538,1035937873579024425),(1569,1080973869852729385),(1574,414377899525873672),(1583,16846086342),(1586,175929444237353),(1589,9150553444994096554104),(1590,1441220602986995729),(1593,14647012049144898576388),(1596,1117018059497611305),(1602,53332622934101),(1683,9445818456959444811977),(1687,68725181497373),(1705,16712081633),(1714,968386633316499591),(1717,1013428127148531847),(1743,12349390995),(1747,1013411081765462164),(1777,123709488275615),(1786,139104932864153),(1789,175930383761439),(1802,14899929235),(1804,1884281),(1816,1139534415213011140),(1835,89464680084040120937947153),(1860,13577375657532561621039),(1862,15436030054),(1874,13577312604388730724400),(1889,2535563671855448907461402672087084),(1922,66525352763417),(1941,76472970819349935096955080),(1995,1085494519158989007),(2000,572025878327058461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749552 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x15404080530571 0x4600280010006 0x441f0805709f9 0xfa47cb850e802f) (w 0x5c6218c0511be 0xa00bc003000a 0x9fc059801b9d1a 0xc2f48001011a)) (q (w 0x2cc13f401d800a 0x38c1604025811a 0x17a400d4027804a 0x2d0200dc0050006) (w 0x7400d83df00ae 0x446b24017802e 0x23e402489d28023 0x2bc00880270037))) (q (q (w 0x1400185e90bf6 0x6c000401d8002 0x1400185e90bf6 0x941ef81968037) (w 0x5c02080110036 0xca000c001003a 0x1400180010bfe 0x1b32000c0230016)) (q (w 0xc1a001c0010216 0x3c41cc40058002 0x40788e188017 0x27cc000800b0023) (w 0x2e00083070022 0x7ea008c00105fd 0x418040178002 0x7600083028037)))) (q (q (q (w 0x41a011c00101fd 0x408940258002 0xa600082d8804f 0x1fc2016c00106d9) (w 0x43af40338002 0xde00080f2806b 0x207a01dc0010251 0x4412403f8002)) (q (w 0x11e00088288083 0x1b3a024c0010905 0x442a40518002 0x156000885880a7) (w 0x54a02bc00110ed 0x440e40598002 0x176000888480b7 0x1c9a02fc00102cd))) (q (q (w 0x441d40618002 0x19e00088bc80cb 0x9c2034c0010305 0x4190406b8002) (w 0x1c600086cc80db 0xc5a039c00101f5 0x418c40778002 0x1ee000810280f3)) (q (w 0x43203fc001101d 0x442f40818002 0x21600084488107 0xc52043c00103e9) (w 0x4438408d8002 0x24600080f6811f 0x194a045c0010115 0x435d40938002))))) (q (q (q (q (w 0x600086ca812b 0x27c2040c08104fd 0xafc57b4097822e 0x1e0de80068133) (w 0xaa04dcd2f116d 0xd2015c0df095e 0x9c13f403586ea 0x21c008409d8046)) (q (w 0x8c02d4011804e 0x234049801104fe 0xc44980490023 0x2c01486951332) (w 0x4601480108047 0x8e01186951375 0x23c5a0851900cd 0x1a427e402780ee))) (q (q (w 0x55a04fc07700b6 0x104186827f002e 0x5e049808d0052 0x224c020c07b00e1) (w 0x27c2b18c8480e3 0x224c03888b70a56 0x27e0148bfe80e3 0x23403382170731)) (q (w 0x1a544dd80710092 0x8e30b800b0046 0x1fc13f80870039 0x1ce039808080e3) (w 0x8e34e80050045 0x1b9c25e80c51a4d 0x17203fc00b0012 0x1fc03e857f0536)))) (q (q (q (w 0x96414d405d8182 0x23c02d805f00d2 0x1f601186e700ee 0x8c34a8d531391) (w 0x9fa040c00b138e 0x1f44f540a197e6 0x1f6011806d1bea 0x266404d807b1b4d)) (q (w 0x8c0018077013e 0x1ee03e83090007 0x155c02385a30031 0x354c449401986e2) (w 0x1a5448d807b1122 0x85c58140478046 0x9fc26a8d9f00b2 0x234049808b00a2))) (q (q (w 0xea028c00b0052 0x21402880450422 0x172022c0290116 0x1a3400a40598dce) (w 0x38c1ef8a4316c6 0x29dc09c80ac802b 0x1763738557005a 0x164405e82cb0055)) (q (w 0xec229809d038e 0x38c446d85531e56 0x1b9c0af84cd0d7a 0x6144c2402b8016) (w 0xeac2a1839880f7 0x144008803b1332 0x2040108059130a 0x8c2c680970dce)))))) (q (q (q (q (q (w 0x17c16580c08023 0x863738a1d0536 0x71a01ec03d0035 0x12f4481805d0042) (w 0x163404b86e71aa6 0x842c0807e8043 0x2662010c58d012e 0x7c00c805980f6)) (q (w 0x19402c80808033 0x20400c802b003f 0x442c680970dce 0x66011812d0042) (w 0x642c08009003d 0x1b9c09680110042 0x11c011858d012e 0x8e400740098d2a))) (q (q (w 0x275401d8243042e 0x177c028808d0126 0x844c280290bee 0x25c48d80091aa6) (w 0x4b404080230b1a 0x3132004c695008e 0x13413f400f8756 0x460498073011a)) (q (w 0x21c00e803f006d 0x23404980730022 0x8c00a83988033 0x1a5403d8046803b) (w 0xa4c2df401f8102 0x1c0c3b783291722 0x861bf812318e6 0x266400c801d003d)))) (q (q (q (w 0x6634a802300c2 0x13a404e87bb0731 0x146c29b8999099a 0x14dc007401d9f42) (w 0x22da007c8b71332 0x1a544688019003a 0x660118d530012 0x7e0db85810071)) (q (w 0x7c00b8de300b1 0x54003402b8046 0x1cfc636845910d6 0x211c189808d0f42) (w 0x2b5c35f8375013e 0xac45b83590a6e 0x16040148de31332 0x8c00c8d530046))) (q (q (w 0x2040048695008e 0x812003c695123e 0x1e34e80070d2a 0x13f462f818117e5) (w 0xec012806904fe 0x23c02d809100ce 0x69448980770046 0x69434a80028013)) (q (w 0xe002800900da 0x14402283451bf5 0x12c4580827e8013 0x16040578d6b1c2a) (w 0xbc00d40198046 0x6470a827f0062 0x8c2c080291ad6 0x6454f89848033))))) (q (q (q (q (w 0xd141ba83130416 0x264632839511a2 0xc0038009057e 0x163434a80970052) (w 0xfc01d40098046 0x9604680510033 0x2a1410e8a1d0ffd 0x8c01480070cc6)) (q (w 0x76c72b886a8057 0x1cc04a801b0386 0x1c63c80230aae 0x1ae4010401b8016) (w 0x86037812f023e 0x22420585bb0079 0xd541a4802110d6 0x25a41a2801b116e))) (q (q (w 0x1c63c82bf0f22 0xbe005827f1392 0x9fa00dc02d0035 0x8c5b1802b0096) (w 0x77c0a58020805b 0x22dc016886b1cae 0xac13f802f0036 0xa434d837f13aa)) (q (w 0x1e443cc89690462 0x12945b18b0d057e 0x31e44e48c6b0ea2 0x243cd87d5004a) (w 0x1c001858d012e 0x6e00580230d2a 0x31ac00d8a9911a1 0x9422c86950046)))) (q (q (q (w 0x25c004879b0faa 0xc011858d0d2a 0x4400680708013 0xd141ac88b7002e) (w 0x234049809f0f1a 0x1c4e486130cc6 0x3a94761400d8016 0x282c41087651d12)) (q (w 0x234404c87990f3a 0x266411b88b7003e 0x31e44b480230862 0x3415f856b024e) (w 0x2c00389c90c26 0x266474480628023 0x1e740308a0b1042 0x7404c88b70f32))) (q (q (w 0x49c63c89690046 0x184c00682bf0ad6 0x5e00580071392 0xa6451f81b70f59) (w 0x378c2c08999001e 0x261403a801711a2 0x2724309800d0022 0x2435b86eb0d2a)) (q (w 0x1c33180230462 0x244c002800b0006 0x1a5c4f940038d3a 0xc4ec40078006) (w 0x2410b830e8013 0x1e003808d0052 0xc4df86a713dd 0x1e2b780068013))))))) (q (q (q (q (w 0x225c4ce81cb00d5 0x1a64024400d8006 0x460058007001f 0x34008800513e5) (w 0x10c413d40178006 0x2200dc0031312 0x26fc00d89f300f2 0xc4ce8003002e)) (q (w 0x1ac00788968013 0x3e00580070006 0xcc1a2803508d1 0x225c03a800f13e6) (w 0x26fc003800300d6 0x267400180090396 0x17dc3c7400f8006 0x2c0018007139a))) (q (q (w 0x5c6a989f2802f 0xc006800f0012 0x1bba004c00313de 0x1e403280330032) (w 0x72c4df801113e6 0xc00680090cc6 0x2c02489be801f 0x10a008c003000e)) (q (w 0x5e00786990006 0x5c00cc00313e5 0x3c1ed8989002f 0x14c45d401b8006) (w 0x5c4e681cb0a92 0x1c00180090036 0x267400189890016 0x2c4e640178006)))) (q (q (q (w 0x152445b401b8006 0x26ba00ec9ab00c2 0x1c4fa89f3009e 0x3c14006401f8006) (w 0x7c00e8007002e 0x3c00b80090036 0xc003800d133a 0x2600280190d32)) (q (w 0x15c009400d89b6 0x9c2b18be10b26 0x1a8c4198a35112e 0xc00689cd0bea) (w 0x3e00580070012 0x257c020819f09b9 0x1a8c4158a2d001e 0x26bc00889bf112e))) (q (q (w 0x27cc4e685f50d32 0x1c001800d0012 0x5470c40098016 0x20c02a80a0801b) (w 0x26240b4886f038a 0x19c1ba820b001a 0x1a644d780770002 0x244f989cd0bea)) (q (w 0x600580070006 0x3c14001800d1311 0x26bc0048001112e 0xc00389f30d32) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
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
  intro h10 h16 h28 h32 h44 h58 h59 h64 h75 h91 h108 h116 h122 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3778,(R u1 Z3 1),(R u1 Z3 1)⟩,Z929,(R Z1843 u44 44),Z2668⟩,⟨⟨Z176,Z3928,Z176,Z176⟩,(R u85 Z1111 85),(R u101 Z1999 101),Z2909⟩,⟨⟨Z496,Z4009,Z496,Z496⟩,(R Z1339 u122 122),Z2276,Z3323⟩,⟨⟨Z715,Z4109,Z715,Z715⟩,Z1573,Z2415,Z3568⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,Z989,(R u37 Z1885 37),Z2776⟩,⟨⟨(R Z272 u5 5),Z3944,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1166 85),Z2034,Z3052⟩,⟨⟨Z516,Z4027,Z516,Z516⟩,Z1436,Z2333,Z3380⟩,⟨⟨Z759,Z4125,Z759,Z759⟩,(R u101 (R u65 Z1698 65) 101),Z2471,Z3619⟩⟩,⟨⟨⟨Z87,Z3876,Z87,Z87⟩,(R Z1039 u116 116),(R u37 Z1912 37),Z2811⟩,⟨⟨Z334,Z3969,Z334,Z334⟩,Z1201,Z2056,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R Z614 u75 75) u108 108),Z4045,(R (R Z614 u75 75) u108 108),(R (R Z614 u75 75) u108 108)⟩,(R u85 Z1493 85),Z2356,Z3445⟩,⟨⟨Z816,Z4141,Z816,Z816⟩,Z1756,(R (R Z2588 u116 116) u122 122),Z3665⟩⟩,⟨⟨⟨Z146,Z3909,Z146,Z146⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),(R Z2858 u127 127)⟩,⟨⟨Z403,Z3991,Z403,Z403⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z668 u69 69),Z4091,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1525,Z2379,Z3509⟩,⟨⟨Z898,Z4157,Z898,Z898⟩,Z1800,Z2651,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3795,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z933,(R (R Z1865 u108 108) u116 116),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z180,Z3932,Z180,Z180⟩,(R u21 Z1130 21),Z2016,(R u121 Z2940 121)⟩,⟨⟨Z500,Z4013,Z500,Z500⟩,(R u91 Z1378 91),(R u101 Z2304 101),Z3328⟩,⟨⟨Z720,(R Z4113 u127 127),Z720,Z720⟩,(R (R Z1603 u96 96) u127 127),(R Z2429 u127 127),Z3598⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1011 u28 28),(R u101 Z1891 101),Z2791⟩,⟨⟨Z287,Z3950,Z287,Z287⟩,(R u85 Z1170 85),Z2044,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z536 u27 27),Z4031,(R Z536 u27 27),(R Z536 u27 27)⟩,(R u21 Z1449 21),Z2341,Z3395⟩,⟨⟨(R Z771 u75 75),Z4129,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1724,Z2485,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1046 21),(R u101 Z1933 101),Z2815⟩,⟨⟨(R Z349 u69 69),Z3973,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1215,Z2061,Z3187⟩,⟨⟨Z618,(R Z4049 u127 127),Z618,Z618⟩,(R u32 Z1503 32),Z2362,Z3456⟩,⟨⟨(R Z827 u96 96),Z4145,(R Z827 u96 96),(R Z827 u96 96)⟩,Z1761,(R (R Z2593 u116 116) u122 122),Z3680⟩⟩,⟨⟨⟨Z152,Z3914,Z152,Z152⟩,(R u21 Z1079 21),(R u37 Z1970 37),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z417 1),Z3995,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2166 u108 108) u122 122),Z3307⟩,⟨⟨Z691,Z4097,Z691,Z691⟩,Z1543,Z2386,Z3515⟩,⟨⟨Z903,(R Z4161 u127 127),Z903,Z903⟩,Z1811,Z2656,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z967 91),(R (R Z1869 u108 108) u116 116),Z2753⟩,⟨⟨Z184,Z3936,Z184,Z184⟩,(R u21 Z1140 21),Z2022,(R u121 Z2944 121)⟩,⟨⟨Z504,Z4017,Z504,Z504⟩,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R u101 Z2316 101),Z3337⟩,⟨⟨Z724,Z4117,Z724,Z724⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R Z2456 u44 44) u64 64),Z3608⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1017,(R u101 (R Z1904 u69 69) 101),Z2795⟩,⟨⟨Z293,Z3954,Z293,Z293⟩,(R u32 Z1187 32),Z2048,(R u121 Z3138 121)⟩,⟨⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),Z4037,(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44)⟩,(R u85 Z1475 85),Z2345,Z3428⟩,⟨⟨(R Z776 u75 75),Z4133,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1735,Z2537,Z3649⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),Z2829⟩,⟨⟨Z372,Z3978,Z372,Z372⟩,Z1224,(R u121 Z2100 121),Z3199⟩,⟨⟨(R Z644 u5 5),Z4082,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u32 Z1512 32),Z2368,Z3488⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4149,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1773,Z2639,Z3694⟩⟩,⟨⟨⟨Z159,Z3918,Z159,Z159⟩,(R u21 Z1085 21),(R u101 Z1985 101),Z2888⟩,⟨⟨(R u65 Z450 65),Z3999,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2170,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R Z4101 u127 127),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,(R Z1547 u96 96),Z2390,Z3522⟩,⟨⟨Z921,Z4165,Z921,Z921⟩,Z1818,Z2660,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,Z972,(R u37 Z1875 37),Z2767⟩,⟨⟨Z188,Z3940,Z188,Z188⟩,(R u85 Z1156 85),Z2029,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z509,Z4023,Z509,Z509⟩,(R u91 Z1424 91),Z2325,Z3357⟩,⟨⟨Z743,Z4121,Z743,Z743⟩,Z1659,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1029,(R u37 Z1908 37),Z2799⟩,⟨⟨(R Z326 u5 5),Z3959,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u32 Z1196 32),Z2052,Z3178⟩,⟨⟨Z603,Z4041,Z603,Z603⟩,(R u85 Z1484 85),Z2352,Z3434⟩,⟨⟨Z808,Z4137,Z808,Z808⟩,Z1752,(R (R Z2562 u49 49) u58 58),Z3658⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3901,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1065 85),(R u101 Z1941 101),Z2851⟩,⟨⟨Z392,Z3982,Z392,Z392⟩,(R u121 (R u91 Z1265 91) 121),Z2112,(R Z3207 u122 122)⟩,⟨⟨Z650,Z4087,Z650,Z650⟩,(R u32 Z1516 32),Z2372,Z3501⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4153 u127 127),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1796,(R (R Z2645 u116 116) u123 123),Z3710⟩⟩,⟨⟨⟨Z172,Z3922,Z172,Z172⟩,(R u85 Z1106 85),(R u101 Z1995 101),Z2900⟩,⟨⟨Z489,Z4003,Z489,Z489⟩,Z1328,(R (R (R Z2219 u75 75) u108 108) u123 123),Z3319⟩,⟨⟨Z705,Z4105,Z705,Z705⟩,(R u32 Z1557 32),Z2408,Z3546⟩,⟨Z925,Z1837,Z2664,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,Z930,(R Z1844 u44 44),Z2672⟩,⟨⟨Z177,Z3929,Z177,Z177⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R Z2910 u116 116)⟩,⟨⟨Z497,Z4010,Z497,Z497⟩,(R Z1340 u122 122),(R u37 Z2278 37),Z3325⟩,⟨⟨Z717,Z4110,Z717,Z717⟩,(R Z1579 u27 27),Z2417,Z3569⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1001,(R u37 (R Z1888 u5 5) 37),Z2777⟩,⟨⟨Z284,Z3947,Z284,Z284⟩,(R u85 Z1167 85),Z2035,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z517,Z4028,Z517,Z517⟩,Z1440,Z2335,Z3384⟩,⟨⟨Z760,Z4126,Z760,Z760⟩,(R u101 (R u65 Z1703 65) 101),(R Z2482 u108 108),Z3620⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,(R Z1040 u116 116),(R u37 Z1913 37),Z2812⟩,⟨⟨Z335,Z3970,Z335,Z335⟩,(R u32 Z1202 32),Z2057,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R (R Z615 u75 75) u108 108),Z4046,(R (R Z615 u75 75) u108 108),(R (R Z615 u75 75) u108 108)⟩,Z1496,Z2358,Z3446⟩,⟨⟨Z818,Z4142,Z818,Z818⟩,Z1757,(R (R Z2589 u116 116) u122 122),Z3666⟩⟩,⟨⟨⟨Z149,Z3910,Z149,Z149⟩,Z1076,(R u37 Z1961 37),Z2859⟩,⟨⟨Z404,Z3992,Z404,Z404⟩,(R u121 Z1280 121),(R (R (R Z2142 u10 10) u41 41) u58 58),Z3301⟩,⟨⟨(R Z669 u69 69),Z4093,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1532,Z2382,Z3510⟩,⟨⟨Z899,Z4158,Z899,Z899⟩,Z1801,Z2653,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R Z1866 u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z181,Z3933,Z181,Z181⟩,(R u21 Z1131 21),Z2017,(R u121 Z2941 121)⟩,⟨⟨Z501,Z4014,Z501,Z501⟩,(R (R u91 Z1389 91) u123 123),(R u101 Z2310 101),Z3331⟩,⟨⟨Z721,Z4114,Z721,Z721⟩,(R u32 Z1608 32),(R Z2432 u127 127),Z3602⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1013 u28 28),(R u101 Z1894 101),Z2792⟩,⟨⟨Z288,Z3951,Z288,Z288⟩,(R u85 Z1171 85),Z2045,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R Z538 u27 27),Z4032,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u21 Z1455 21),Z2342,Z3399⟩,⟨⟨(R Z772 u75 75),Z4130,(R Z772 u75 75),(R Z772 u75 75)⟩,Z1726,(R Z2486 u108 108),Z3641⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1048 21),(R u101 Z1934 101),Z2823⟩,⟨⟨(R Z352 u69 69),Z3974,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1218,Z2062,Z3188⟩,⟨⟨Z621,Z4079,Z621,Z621⟩,(R u32 Z1504 32),Z2365,Z3458⟩,⟨⟨(R Z829 u96 96),Z4146,(R Z829 u96 96),(R Z829 u96 96)⟩,Z1762,Z2594,Z3689⟩⟩,⟨⟨⟨Z155,Z3915,Z155,Z155⟩,(R u21 Z1080 21),(R u37 Z1972 37),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z437 65),Z3996,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58),(R (R Z2167 u108 108) u122 122),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4098,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,Z1544,Z2387,Z3517⟩,⟨⟨Z906,Z4162,Z906,Z906⟩,Z1813,Z2657,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R (R Z1870 u108 108) u116 116),Z2764⟩,⟨⟨Z185,Z3937,Z185,Z185⟩,(R u21 Z1142 21),Z2025,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z505,Z4020,Z505,Z505⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u101 Z2317 101),Z3339⟩,⟨⟨Z736,Z4118,Z736,Z736⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1018,Z1905,Z2796⟩,⟨⟨(R Z298 u69 69),Z3955,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1190 32),Z2049,(R u121 Z3150 121)⟩,⟨⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z4038,(R (R (R Z589 u10 10) u28 28) u44 44),(R (R (R Z589 u10 10) u28 28) u44 44)⟩,(R u85 Z1478 85),Z2346,Z3430⟩,⟨⟨Z804,Z4134,Z804,Z804⟩,Z1749,Z2541,Z3653⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3895,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u101 Z1938 101),Z2832⟩,⟨⟨(R Z378 u16 16),Z3979,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1227,(R u121 Z2102 121),Z3204⟩,⟨⟨Z645,Z4083,Z645,Z645⟩,(R u32 Z1513 32),Z2369,Z3491⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4150,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1783,(R (R Z2641 u116 116) u123 123),Z3696⟩⟩,⟨⟨⟨Z160,Z3919,Z160,Z160⟩,(R u85 Z1103 85),(R u101 Z1986 101),Z2889⟩,⟨⟨(R Z455 u75 75),Z4000,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1316,(R (R Z2192 u41 41) u44 44),(R Z3316 u96 96)⟩,⟨⟨Z698,(R Z4102 u127 127),Z698,Z698⟩,(R Z1548 u96 96),Z2391,Z3524⟩,⟨⟨Z922,(R Z4166 u127 127),Z922,Z922⟩,Z1819,Z2661,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z980 91),(R u37 Z1876 37),Z2768⟩,⟨⟨Z191,Z3941,Z191,Z191⟩,(R u85 Z1157 85),Z2030,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z510,Z4024,Z510,Z510⟩,(R u91 Z1428 91),Z2329,Z3359⟩,⟨⟨(R Z747 u16 16),Z4122,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u37 (R u1 Z1666 1) 37),Z2464,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1036,(R u37 Z1909 37),Z2802⟩,⟨⟨Z331,(R Z3960 u127 127),Z331,Z331⟩,(R u32 Z1197 32),Z2053,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z605,Z4042,Z605,Z605⟩,(R u85 Z1487 85),Z2353,Z3436⟩,⟨⟨Z810,Z4138,Z810,Z810⟩,Z1753,(R (R Z2563 u49 49) u58 58),Z3660⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3906,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),Z1957,(R Z2853 u127 127)⟩,⟨⟨Z400,Z3983,Z400,Z400⟩,(R u121 Z1268 121),Z2117,(R Z3209 u122 122)⟩,⟨⟨Z651,Z4088,Z651,Z651⟩,Z1517,Z2373,Z3503⟩,⟨⟨Z883,Z4154,Z883,Z883⟩,Z1797,(R Z2646 u123 123),Z3712⟩⟩,⟨⟨⟨Z173,Z3923,Z173,Z173⟩,(R u85 Z1107 85),(R u101 Z1996 101),(R Z2906 u116 116)⟩,⟨⟨Z491,Z4004,Z491,Z491⟩,(R Z1336 u122 122),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3320⟩,⟨⟨Z706,Z4106,Z706,Z706⟩,(R u32 Z1561 32),Z2409,Z3563⟩,⟨Z926,(R Z1839 u44 44),Z2665,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R u1 Z6 1),(R u1 Z6 1)⟩,Z931,Z1845,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z178,Z3930,Z178,Z178⟩,Z1128,Z2009,(R Z2911 u116 116)⟩,⟨⟨Z498,Z4011,Z498,Z498⟩,(R u91 Z1369 91),(R u37 Z2285 37),Z3326⟩,⟨⟨Z718,Z4111,Z718,Z718⟩,(R u91 Z1591 91),Z2421,Z3570⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1002,(R u101 Z1889 101),Z2778⟩,⟨⟨Z285,Z3948,Z285,Z285⟩,(R u85 Z1168 85),Z2042,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z519,Z4029,Z519,Z519⟩,(R Z1446 u96 96),Z2336,Z3388⟩,⟨⟨Z765,Z4127,Z765,Z765⟩,(R u101 (R u65 Z1704 65) 101),(R Z2483 u108 108),Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1041 u116 116),(R u37 Z1915 37),Z2813⟩,⟨⟨Z344,Z3971,Z344,Z344⟩,Z1205,Z2058,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R Z616 u75 75) u108 108),Z4047,(R (R Z616 u75 75) u108 108),(R (R Z616 u75 75) u108 108)⟩,Z1500,Z2359,Z3449⟩,⟨⟨Z821,Z4143,Z821,Z821⟩,Z1758,(R (R Z2591 u116 116) u122 122),Z3668⟩⟩,⟨⟨⟨Z150,Z3911,Z150,Z150⟩,(R u21 Z1077 21),(R u37 Z1962 37),(R Z2880 u64 64)⟩,⟨⟨Z405,Z3993,Z405,Z405⟩,Z1288,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3302⟩,⟨⟨(R Z670 u69 69),Z4095,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1533,Z2383,Z3512⟩,⟨⟨Z900,Z4159,Z900,Z900⟩,Z1808,Z2654,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R Z1867 u116 116),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z182,Z3934,Z182,Z182⟩,(R u21 Z1132 21),Z2019,(R u121 Z2942 121)⟩,⟨⟨Z502,(R Z4015 u127 127),Z502,Z502⟩,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R u101 Z2311 101),Z3333⟩,⟨⟨Z722,Z4115,Z722,Z722⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2435,Z3604⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1014 u28 28),(R u101 Z1895 101),Z2793⟩,⟨⟨Z289,Z3952,Z289,Z289⟩,Z1180,Z2046,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨Z565,(R Z4033 u127 127),Z565,Z565⟩,(R u21 Z1461 21),Z2343,Z3424⟩,⟨⟨(R Z773 u75 75),Z4131,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1729,(R Z2487 u108 108),Z3644⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1050 21),(R u101 Z1935 101),Z2824⟩,⟨⟨Z353,Z3975,Z353,Z353⟩,Z1220,(R u121 Z2093 121),Z3193⟩,⟨⟨Z628,Z4080,Z628,Z628⟩,Z1507,Z2366,Z3460⟩,⟨⟨Z830,(R Z4147 u127 127),Z830,Z830⟩,Z1763,Z2613,Z3690⟩⟩,⟨⟨⟨Z156,Z3916,Z156,Z156⟩,(R u21 Z1081 21),(R u37 Z1974 37),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z440 65),Z3997,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58),(R Z2168 u122 122),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4099,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,Z1545,Z2388,Z3519⟩,⟨⟨Z908,Z4163,Z908,Z908⟩,Z1814,Z2658,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z970 91),(R u37 Z1873 37),Z2765⟩,⟨⟨Z186,Z3938,Z186,Z186⟩,(R u21 Z1143 21),Z2026,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z506,Z4021,Z506,Z506⟩,(R u91 Z1422 91),(R u101 Z2320 101),Z3341⟩,⟨⟨Z741,Z4119,Z741,Z741⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2459 u16 16) u64 64),Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1020,(R u37 Z1906 37),Z2797⟩,⟨⟨Z300,Z3957,Z300,Z300⟩,(R u32 Z1191 32),Z2050,(R Z3155 u127 127)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4039,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u85 Z1481 85),Z2347,Z3432⟩,⟨⟨Z805,Z4135,Z805,Z805⟩,Z1750,Z2554,Z3654⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u101 Z1939 101),Z2838⟩,⟨⟨(R Z379 u16 16),(R Z3980 u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1230 u96 96),(R u121 Z2106 121),(R Z3205 u122 122)⟩,⟨⟨Z647,Z4084,Z647,Z647⟩,(R u32 Z1514 32),Z2370,Z3495⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4151,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1788,(R (R Z2642 u116 116) u123 123),Z3707⟩⟩,⟨⟨⟨Z161,Z3920,Z161,Z161⟩,(R u85 Z1104 85),(R u101 Z1987 101),Z2893⟩,⟨⟨Z486,Z4001,Z486,Z486⟩,Z1322,Z2207,Z3317⟩,⟨⟨Z702,Z4103,Z702,Z702⟩,Z1553,Z2392,Z3525⟩,⟨⟨Z923,(R Z4167 u127 127),Z923,Z923⟩,Z1831,Z2662,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3827,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z982 91),(R u37 Z1879 37),Z2770⟩,⟨⟨Z247,Z3942,Z247,Z247⟩,(R u85 Z1158 85),Z2031,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z511,Z4025,Z511,Z511⟩,(R u91 Z1429 91),Z2330,Z3372⟩,⟨⟨(R Z748 u16 16),(R Z4123 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u37 (R u1 Z1672 1) 37),Z2465,Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1037 u116 116),(R u37 Z1910 37),Z2803⟩,⟨⟨Z332,Z3963,Z332,Z332⟩,(R u32 Z1199 32),Z2054,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z612 u75 75),Z4043,(R Z612 u75 75),(R Z612 u75 75)⟩,(R u85 Z1488 85),Z2354,Z3437⟩,⟨⟨Z812,Z4139,Z812,Z812⟩,Z1754,(R (R Z2565 u49 49) u58 58),Z3661⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3907,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1068 85),Z1958,(R Z2854 u127 127)⟩,⟨⟨Z401,Z3984,Z401,Z401⟩,(R u121 Z1271 121),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3210 u122 122)⟩,⟨⟨Z656,Z4089,Z656,Z656⟩,Z1518,Z2374,Z3506⟩,⟨⟨Z894,Z4155,Z894,Z894⟩,Z1798,Z2648,Z3713⟩⟩,⟨⟨⟨Z174,Z3926,Z174,Z174⟩,(R u85 Z1108 85),(R u101 Z1997 101),(R Z2907 u116 116)⟩,⟨⟨Z492,Z4007,Z492,Z492⟩,(R Z1337 u122 122),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3321⟩,⟨⟨Z709,Z4107,Z709,Z709⟩,(R u32 Z1562 32),Z2412,Z3564⟩,⟨Z927,(R Z1840 u44 44),Z2666,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,Z932,Z1851,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z179,Z3931,Z179,Z179⟩,Z1129,Z2011,(R u121 Z2939 121)⟩,⟨⟨Z499,Z4012,Z499,Z499⟩,(R u91 Z1372 91),(R u37 Z2291 37),Z3327⟩,⟨⟨Z719,Z4112,Z719,Z719⟩,(R u91 Z1596 91),Z2426,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1010 u28 28),(R u101 Z1890 101),Z2790⟩,⟨⟨Z286,Z3949,Z286,Z286⟩,(R u85 Z1169 85),Z2043,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z521,Z4030,Z521,Z521⟩,Z1447,Z2340,Z3394⟩,⟨⟨Z770,Z4128,Z770,Z770⟩,Z1712,(R Z2484 u108 108),Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1044 21),(R u101 Z1932 101),Z2814⟩,⟨⟨(R Z347 u69 69),Z3972,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1214,Z2060,Z3186⟩,⟨⟨(R Z617 u108 108),Z4048,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u32 Z1501 32),Z2361,Z3454⟩,⟨⟨(R Z824 u96 96),Z4144,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1760,(R Z2592 u122 122),Z3670⟩⟩,⟨⟨⟨Z151,Z3912,Z151,Z151⟩,(R u21 Z1078 21),(R u37 Z1969 37),(R Z2881 u64 64)⟩,⟨⟨Z406,Z3994,Z406,Z406⟩,(R (R (R Z1309 u10 10) u25 25) u28 28),(R (R Z2164 u108 108) u122 122),Z3304⟩,⟨⟨Z671,Z4096,Z671,Z671⟩,Z1536,Z2385,Z3514⟩,⟨⟨Z901,(R Z4160 u127 127),Z901,Z901⟩,Z1809,Z2655,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z962 u27 27),(R (R Z1868 u108 108) u116 116),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z183,Z3935,Z183,Z183⟩,(R u21 Z1133 21),Z2020,(R u121 Z2943 121)⟩,⟨⟨Z503,(R Z4016 u127 127),Z503,Z503⟩,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R u101 Z2313 101),Z3335⟩,⟨⟨Z723,Z4116,Z723,Z723⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2437,Z3606⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1015 u28 28),(R u101 Z1898 101),Z2794⟩,⟨⟨Z291,Z3953,Z291,Z291⟩,Z1182,Z2047,(R u121 Z3137 121)⟩,⟨⟨(R (R (R Z586 u10 10) u16 16) u28 28),Z4036,(R (R (R Z586 u10 10) u16 16) u28 28),(R (R (R Z586 u10 10) u16 16) u28 28)⟩,(R (R Z1470 u25 25) u61 61),Z2344,Z3427⟩,⟨⟨(R Z775 u75 75),(R Z4132 u127 127),(R Z775 u75 75),(R Z775 u75 75)⟩,Z1734,(R u121 Z2516 121),Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1052 21),(R u101 Z1936 101),Z2826⟩,⟨⟨Z365,Z3977,Z365,Z365⟩,Z1221,(R u121 Z2096 121),Z3198⟩,⟨⟨(R Z643 u5 5),Z4081,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1511 32),Z2367,Z3467⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4148,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1765,Z2636,Z3692⟩⟩,⟨⟨⟨Z158,(R Z3917 u127 127),Z158,Z158⟩,(R u21 Z1084 21),Z1983,Z2887⟩,⟨⟨(R u65 Z441 65),Z3998,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1313 u10 10) u25 25) u58 58),(R (R Z2169 u108 108) u122 122),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4100,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,Z1546,Z2389,Z3521⟩,⟨⟨Z920,(R Z4164 u127 127),Z920,Z920⟩,Z1817,Z2659,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z971 91),(R u37 Z1874 37),Z2766⟩,⟨⟨Z187,(R Z3939 u127 127),Z187,Z187⟩,(R u21 Z1144 21),Z2028,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z508,Z4022,Z508,Z508⟩,(R u91 Z1423 91),(R u101 Z2322 101),Z3351⟩,⟨⟨Z742,Z4120,Z742,Z742⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1023,(R u37 Z1907 37),Z2798⟩,⟨⟨(R Z323 u5 5),Z3958,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1193 32),Z2051,Z3158⟩,⟨⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),Z4040,(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44)⟩,(R u85 Z1482 85),Z2348,Z3433⟩,⟨⟨Z807,Z4136,Z807,Z807⟩,Z1751,Z2560,Z3656⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3900,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1064 85),(R u101 Z1940 101),Z2839⟩,⟨⟨Z389,Z3981,Z389,Z389⟩,(R Z1232 u96 96),(R u121 Z2109 121),(R Z3206 u122 122)⟩,⟨⟨Z648,Z4086,Z648,Z648⟩,(R u32 Z1515 32),Z2371,Z3500⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4152,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1791,(R (R Z2644 u116 116) u123 123),Z3708⟩⟩,⟨⟨⟨Z164,Z3921,Z164,Z164⟩,(R u85 Z1105 85),(R u101 Z1988 101),Z2899⟩,⟨⟨Z488,Z4002,Z488,Z488⟩,Z1325,(R (R Z2217 u108 108) u123 123),Z3318⟩,⟨⟨Z703,Z4104,Z703,Z703⟩,(R u32 Z1556 32),Z2402,Z3545⟩,⟨Z924,Z1834,Z2663,Z3761⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,Z985,(R u37 Z1880 37),Z2771⟩,⟨⟨(R Z270 u5 5),Z3943,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1159 85),Z2033,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z513,Z4026,Z513,Z513⟩,(R u91 Z1430 91),Z2332,Z3378⟩,⟨⟨(R Z749 u16 16),Z4124,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u101 (R u65 Z1692 65) 101),Z2470,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1038 u116 116),(R u37 Z1911 37),Z2806⟩,⟨⟨Z333,Z3964,Z333,Z333⟩,(R u32 Z1200 32),Z2055,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z4044,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,(R u85 Z1490 85),Z2355,Z3439⟩,⟨⟨Z814,(R Z4140 u127 127),Z814,Z814⟩,Z1755,(R Z2567 u58 58),Z3663⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,(R u85 Z1069 85),(R u37 Z1959 37),(R Z2856 u127 127)⟩,⟨⟨Z402,Z3990,Z402,Z402⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),Z3231⟩,⟨⟨(R Z665 u69 69),Z4090,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1519,Z2375,Z3508⟩,⟨⟨Z896,Z4156,Z896,Z896⟩,Z1799,Z2650,Z3715⟩⟩,⟨⟨⟨Z175,Z3927,Z175,Z175⟩,(R u85 Z1109 85),(R u101 Z1998 101),(R Z2908 u116 116)⟩,⟨⟨Z495,Z4008,Z495,Z495⟩,(R Z1338 u122 122),(R (R Z2222 u75 75) u123 123),Z3322⟩,⟨⟨Z714,Z4108,Z714,Z714⟩,(R u32 Z1563 32),Z2413,Z3566⟩,⟨Z928,(R Z1842 u44 44),Z2667,Z3776⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
