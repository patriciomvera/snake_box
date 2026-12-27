import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2728056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293535) (lf 57349) (lf 57349)) (lf 1008911880453062800) (lf 69823350956079) (lf 1008928926708973774)) (node (node (lf 10268844169) (lf 11274616862) (lf 10268844169) (lf 10268844169)) (lf 828759099802173604) (lf 15369609413) (lf 2056427)) (node (node (lf 99516071190661) (lf 12885450816) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766697) (lf 7449731143) (lf 16577781975)) (node (lf 119859250954395) (lf 106115288604825) (lf 6376104027) (lf 3326211))) (node (node (node (lf 1089541) (lf 9663922192) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 140200686117047) (lf 141302345474209)) (node (node (lf 95667176464518) (lf 12214255651) (lf 95667176464518) (lf 95667176464518)) (lf 128655344124076) (lf 8486466157489704943750) (lf 1957999)) (node (node (lf 47832447000599) (lf 15435874371) (lf 47832447000599) (lf 47832447000599)) (lf 12282405043) (lf 1712335) (lf 9372081034554964132026)) (node (lf 6936696433977169445004) (lf 16845856923) (lf 53332555816989) (lf 3293467))) (node (node (node (lf 2617368583) (lf 10200834072) (lf 2617368583) (lf 2617368583)) (lf 100617059377319) (lf 106115691389105) (lf 129757741858980)) (node (node (lf 7674638256168252833928) (lf 13087604776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218125) (lf 745551) (lf 17248936113)) (node (node (lf 963853893275631750) (lf 139652339056726) (lf 963853893275631750) (lf 963853893275631750)) (lf 846777897163571364) (lf 5839151123) (lf 2089087)) (node (lf 18144022470673) (lf 68723570810925) (lf 139103322218701) (lf 3211569))) (node (node (node (lf 22541666164743) (lf 10469269532) (lf 22541666164743) (lf 22541666164743)) (lf 22542605918217) (lf 1597507) (lf 1071983720075411622)) (node (node (lf 15944596496389) (lf 126455917625396) (lf 15944596496389) (lf 15944596496389)) (lf 16040583343) (lf 7315628109) (lf 679987)) (node (node (lf 101715094446217) (lf 16912449643) (lf 101715094446217) (lf 101715094446217)) (lf 135801968320663) (lf 14765555860) (lf 141304359002305)) (node (lf 53328528744465) (lf 103915996946589) (lf 69825498701855) (lf 3162443)))) (node (node (node (node (lf 286727) (lf 3244397) (lf 286727) (lf 286727)) (lf 811043) (lf 69823216705567) (lf 1144036915530088654)) (node (node (lf 24740957921293) (lf 548894) (lf 24740957921293) (lf 24740957921293)) (lf 828759099802157192) (lf 56630687948871) (lf 13429788191944845590604)) (node (node (lf 10537312389) (lf 125357211287616) (lf 10537312389) (lf 10537312389)) (lf 12953460909) (lf 16040730831) (lf 2056315)) (node (lf 33537319477269) (lf 864792845495894168) (lf 14967087323) (lf 3244301))) (node (node (node (lf 10000343173) (lf 105562780467216) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 864796144299327662) (lf 9445746397716005126304)) (node (node (lf 44531361898505) (lf 14362001443) (lf 44531361898505) (lf 44531361898505)) (lf 7315267629) (lf 14027366537) (lf 17114718439)) (node (node (lf 30238650327047) (lf 1597547) (lf 30238650327047) (lf 30238650327047)) (lf 12282388627) (lf 14027448465) (lf 68727664902236)) (node (lf 8117414157133615890572) (lf 35738222026781) (lf 68725987057693) (lf 3227941))) (node (node (node (lf 10134560903) (lf 105563317338136) (lf 10134560903) (lf 10134560903)) (lf 127005875314855) (lf 106115557171377) (lf 1892455)) (node (node (lf 10403094675) (lf 126455112319016) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 1679555) (lf 15906513073)) (node (node (lf 1253401) (lf 15772418144) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 1728659) (lf 69827176546366)) (node (lf 35736342749209) (lf 106115557187765) (lf 14832738461) (lf 3277117))) (node (node (node (lf 9740061023700435124228) (lf 105563585773596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 2751782921) (lf 811075) (lf 843877)) (node (node (lf 10182728842672787832836) (lf 139650057355316) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416622097) (lf 14832738501) (lf 2023635)) (node (node (lf 828746454143238280) (lf 139654889193596) (lf 828746454143238280) (lf 828746454143238280)) (lf 9076626847213796245654) (lf 47834259308566) (lf 17249050849)) (node (lf 88521223381137) (lf 7084401006900703232156) (lf 69825364418639) (lf 3293515)))) (node (node (node (node (lf 9518817198302440767492) (lf 3285391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 69823216607263) (lf 53332622934048)) (node (node (lf 95118293082253) (lf 15301640222) (lf 95118293082253) (lf 95118293082253)) (lf 876591) (lf 15503843527) (lf 15906676941)) (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 11879653521) (lf 16040845519) (lf 8523833435)) (node (lf 3394345040695296950284) (lf 4501284810151336230938) (lf 14967070931) (lf 3178773))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (lf 1026919682631049348) (lf 35738356260897) (lf 15504023779)) (node (node (lf 114910844559501) (lf 876579) (lf 114910844559501) (lf 114910844559501)) (lf 3984766962290204639244) (lf 13289160840) (lf 17114718383)) (node (node (lf 100615582834835) (lf 17046683715) (lf 100615582834835) (lf 100615582834835)) (lf 32988906012708) (lf 15101206733) (lf 141304224653501)) (node (lf 52231030431767) (lf 68723570860061) (lf 139103322218715) (lf 3309863))) (node (node (node (lf 11208351879) (lf 123155503644696) (lf 11208351879) (lf 11208351879)) (lf 127005338427527) (lf 141300197728417) (lf 56631493189671)) (node (node (lf 14161207443) (lf 139649252048936) (lf 14161207443) (lf 14161207443)) (lf 7449468967) (lf 1794255) (lf 1153052362329948336)) (node (node (lf 17593863946260) (lf 15301697636) (lf 17593863946260) (lf 17593863946260)) (lf 34088551858198) (lf 14832787653) (lf 9445881521099734106334)) (node (lf 53330676293663) (lf 139100906021045) (lf 1826911) (lf 3244351))) (node (node (node (lf 10268778631) (lf 123155772080156) (lf 10268778631) (lf 10268778631)) (lf 92919941079177) (lf 1859779) (lf 197918938923048)) (node (node (lf 99516071190675) (lf 117659958689846) (lf 99516071190675) (lf 99516071190675)) (lf 35737416572945) (lf 15906480269) (lf 2056371)) (node (lf 32437673631771) (lf 101717107974313) (lf 122609976533143) (lf 1157564759124213952)) (node (lf 123705863938193) (lf 1564735) (lf 105785658228184424664121374) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 96114251522628260181950494) (lf 123710025212113)) (node (node (lf 1171471) (lf 16912449566) (lf 1171471) (lf 1171471)) (lf 1433773) (lf 15503777927) (lf 15906480301)) (node (node (lf 30238650343447) (lf 15033172035) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 53331750412305) (lf 16980598971)) (node (lf 121506572230805) (lf 16845873339) (lf 16846119067) (lf 3326229))) (node (node (node (lf 1006706695) (lf 138548129792016) (lf 1006706695) (lf 1006706695)) (lf 56628540153895) (lf 35738154827808) (lf 7315693605)) (node (node (lf 7674566190327676371080) (lf 98967321215016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992677) (lf 630851) (lf 9372022478413690945710)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 32988905898004) (lf 1712273) (lf 1153060609606910140)) (node (lf 3468267126628559306766) (lf 35738221912093) (lf 139103053766813) (lf 3260715))) (node (node (node (lf 13356032135) (lf 15771828248) (lf 13356032135) (lf 13356032135)) (lf 1035923583082487942) (lf 9445602264933595545760) (lf 131407143297191)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 1053962173398220994) (lf 1007699)) (node (node (lf 88520954929301) (lf 15435915366) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091735) (lf 14765670596) (lf 9445881518900173848766)) (node (lf 35736342732817) (lf 139101174472885) (lf 53332690001999) (lf 3350935))) (node (node (node (lf 92919001325701) (lf 15771861020) (lf 92919001325701) (lf 92919001325701)) (lf 101716705222821) (lf 13758931077) (lf 1007723)) (node (node (lf 12147925139) (lf 12214689846) (lf 12147925139) (lf 12147925139)) (lf 11879702697) (lf 6376005711) (lf 1126035161941164210)) (node (lf 120407060603027) (lf 101717107875993) (lf 1108007568553951382) (lf 3227907)) (node (lf 123708011454617) (lf 35738356211759) (lf 140202833862871) (lf 3277149))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (lf 303139) (lf 69823350956063) (lf 1144037465621479638)) (node (node (lf 11342585993) (lf 12080021534) (lf 11342585993) (lf 11342585993)) (lf 792726454291169416) (lf 13758931077) (lf 1941613)) (node (node (lf 10268876933) (lf 13087801408) (lf 10268876933) (lf 10268876933)) (lf 97318390276241) (lf 7449862223) (lf 16577781943)) (node (lf 981886983818403986) (lf 864792845495992488) (lf 6241869907) (lf 3350935))) (node (node (node (lf 1409359877) (lf 92368640737296) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 140200686117039) (lf 1153045214564942032)) (node (node (lf 113259362508934) (lf 12885426211) (lf 113259362508934) (lf 113259362508934)) (lf 1417261) (lf 14027382981) (lf 69826438291535)) (node (node (lf 30238650327059) (lf 15436636262) (lf 30238650327059) (lf 30238650327059)) (lf 12550840499) (lf 14027448465) (lf 2072701)) (node (lf 8117288054694580748428) (lf 9224227824150620029082) (lf 68725718605853) (lf 3326241))) (node (node (node (lf 2617434119) (lf 92369177608216) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 106115691389089) (lf 125909249589412)) (node (node (lf 1204243) (lf 117659019165736) (lf 1204243) (lf 1204243)) (lf 8707709976289488437388) (lf 876623) (lf 16040730801)) (node (node (lf 963870386017198226) (lf 125359358771296) (lf 963870386017198226) (lf 963870386017198226)) (lf 846777897163571348) (lf 12470404365078690807826) (lf 69827243532351)) (node (lf 35736342749213) (lf 68723570810909) (lf 123709890863261) (lf 3260721))) (node (node (node (lf 13745036271621) (lf 92369446043676) (lf 13745036271621) (lf 13745036271621)) (lf 2751782949) (lf 565315) (lf 1108012517094375590)) (node (node (lf 29139004497941) (lf 12080472116) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715618958) (lf 14027432133) (lf 67076786634802)) (node (node (lf 6789122479188201341064) (lf 16913358972) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7010591510958326464662) (lf 1761367) (lf 17249067233)) (node (lf 53330676293657) (lf 139100905971885) (lf 69825364451415) (lf 3195211)))) (node (node (node (node (lf 548871) (lf 3342701) (lf 548871) (lf 548871)) (lf 1351717) (lf 34638307647519) (lf 1843297)) (node (node (lf 9887797121270329483268) (lf 1597470) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 385069) (lf 56630687883271) (lf 13429720636300764741676)) (node (node (lf 12147990677) (lf 126456722931776) (lf 12147990677) (lf 12147990677)) (lf 11879686289) (lf 14966972615) (lf 8523849851)) (node (lf 51129505521685) (lf 864792845361676440) (lf 14832853203) (lf 3260685))) (node (node (node (lf 11074084997) (lf 9664225296) (lf 11074084997) (lf 11074084997)) (lf 810742502202318980) (lf 1144019871287689390) (lf 1153045214564843680)) (node (node (lf 44533509398543) (lf 15033172003) (lf 44533509398543) (lf 44533509398543)) (lf 4094009381) (lf 13960265924) (lf 16040911055)) (node (node (lf 47832447049751) (lf 1925315) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 15101206733) (lf 68727664902204)) (node (lf 34636831121431) (lf 68723839311931) (lf 12839366271999406604316) (lf 3309861))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 11208302727) (lf 11208302727)) (lf 127004935774343) (lf 106115557171361) (lf 7449927751)) (node (node (lf 12013707411) (lf 11275165736) (lf 12013707411) (lf 12013707411)) (lf 3288719375) (lf 1794253) (lf 140753462198480)) (node (node (lf 18143619768341) (lf 138553498501216) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 14698602707) (lf 69827176415294)) (node (lf 53328528793625) (lf 106115557187741) (lf 16980353181) (lf 3309885))) (node (node (node (lf 92918464454791) (lf 10469531676) (lf 92918464454791) (lf 92918464454791)) (lf 26940786647049) (lf 1614019) (lf 6913040425)) (node (node (lf 10182836929063844724740) (lf 105565330604086) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 35737416605737) (lf 15906480325) (lf 2023603)) (node (lf 828750302635278472) (lf 9076653869361651826838) (lf 51682885550102) (lf 17249050817)) (node (lf 106113677893785) (lf 9298023808194401697964) (lf 52232641437727) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 96111964126363120197550110) (lf 436900847076114464)) (node (node (lf 112710479126669) (lf 15435874334) (lf 112710479126669) (lf 112710479126669)) (lf 483363) (lf 13893165191) (lf 15906676909)) (node (node (lf 30238247673875) (lf 139650862661696) (lf 30238247673875) (lf 30238247673875)) (lf 12953460881) (lf 14966972559) (lf 8523833403)) (node (lf 88521223397517) (lf 12819341499) (lf 16846151899) (lf 3227925))) (node (node (node (lf 11074183301) (lf 125353990062096) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 35738289143856) (lf 1053968771944571074)) (node (node (lf 97317584773257) (lf 1925155) (lf 97317584773257) (lf 97317584773257)) (lf 11879686309) (lf 13960265864) (lf 16040714415)) (node (node (lf 118207768879251) (lf 17047249022) (lf 118207768879251) (lf 118207768879251)) (lf 32988906012692) (lf 123709085556881) (lf 141304224522429)) (node (lf 2287540397372235497486) (lf 35738221977645) (lf 123709890977949) (lf 3162411))) (node (node (node (lf 13355835527) (lf 125354526933016) (lf 13355835527) (lf 13355835527)) (lf 127005875298439) (lf 106115288670369) (lf 61029808136231)) (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (lf 7449600047) (lf 1925327) (lf 140753461969072)) (node (node (lf 13745371906056) (lf 15772450916) (lf 13745371906056) (lf 13745371906056)) (lf 30239925518358) (lf 14832787605) (lf 9445881521099734106302)) (node (lf 18143888220177) (lf 139100906021021) (lf 53332690034775) (lf 3277119))) (node (node (node (lf 11342520455) (lf 125354795368476) (lf 11342520455) (lf 11342520455)) (lf 101716705222823) (lf 1613893) (lf 893035)) (node (node (lf 10268876947) (lf 123157516910646) (lf 10268876947) (lf 10268876947)) (lf 11215908654132681343016) (lf 8707854109071898083468) (lf 1859795)) (node (lf 10404368998033204142098) (lf 101717107974297) (lf 135804653068439) (lf 3162371)) (node (lf 123708011454621) (lf 35738356244535) (lf 123710025195735) (lf 3227987)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 95119098552453) (lf 106115691405495) (lf 123710025212065)) (node (node (lf 9961593105863934074886) (lf 17046683678) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532077) (lf 127008023109831) (lf 139104127590605)) (node (node (lf 47830836387863) (lf 15033983072) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 53331750395921) (lf 17114816731)) (node (lf 103914654638229) (lf 12819325083) (lf 9224371956933029675162) (lf 3162391))) (node (node (node (lf 1543577607) (lf 139647641436176) (lf 1543577607) (lf 1543577607)) (lf 56628540203047) (lf 106115691421873) (lf 486444291670442020)) (node (node (lf 7674638247921714299016) (lf 100066832859176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11611185293) (lf 745549) (lf 16040960209)) (node (node (lf 118209782145171) (lf 14362173526) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447573) (lf 15101206673) (lf 1153060609606779068)) (node (lf 3468267126628559273998) (lf 68723839311917) (lf 15101305037) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 138548666662936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1035927981531652230) (lf 9445602264933595480224) (lf 135805189808295)) (node (node (lf 15944596496403) (lf 117659824472116) (lf 15944596496403) (lf 15944596496403)) (lf 12819226791) (lf 6241787981) (lf 1007667)) (node (node (lf 88520954929289) (lf 15772467302) (lf 88520954929289) (lf 88520954929289)) (lf 101717107859607) (lf 14765670548) (lf 9408965512754617893054)) (node (lf 53328528777233) (lf 106115557073053) (lf 69825498701911) (lf 3227975))) (node (node (node (lf 10268778629) (lf 138548935098396) (lf 10268778629) (lf 10268778629)) (lf 97318121808009) (lf 1876165) (lf 1941739)) (node (node (lf 86321931657349) (lf 15772074038) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783057) (lf 7449747535) (lf 17114783975)) (node (lf 120409073885339) (lf 106115288703145) (lf 1108003719927611542) (lf 3252619)) (node (lf 123708011454609) (lf 35738356211743) (lf 140202833862863) (lf 3293533))))) (node (node (node (node (node (lf 548869) (lf 3228009) (lf 548869) (lf 548869)) (lf 319523) (lf 34638576148511) (lf 1144037465621479630)) (node (node (lf 11342651529) (lf 12214255646) (lf 11342651529) (lf 11342651529)) (lf 828755251310133384) (lf 15369543813) (lf 68726792429645)) (node (node (lf 12147957909) (lf 117660629778496) (lf 12147957909) (lf 12147957909)) (lf 11879686313) (lf 14027448519) (lf 16577650871)) (node (lf 119859250946194) (lf 864792845495992472) (lf 8255152219) (lf 3178761))) (node (node (node (lf 2483101701) (lf 98965710602256) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 140200551866551) (lf 1013431976714698912)) (node (node (lf 113261375774854) (lf 548899) (lf 113261375774854) (lf 113261375774854)) (lf 3288703013) (lf 13356277897) (lf 69826438291503)) (node (node (lf 47830836371475) (lf 876611) (lf 47830836371475) (lf 47830836371475)) (lf 12148170899) (lf 15101206735) (lf 68727731888189)) (node (lf 8117414157133615939724) (lf 1548349) (lf 68725987057741) (lf 3178789))) (node (node (node (lf 4764917767) (lf 98966247473176) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 106115691323553) (lf 1062975421309026468)) (node (node (lf 1543675923) (lf 123156577386536) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 12175328519692063703106) (lf 17248919761)) (node (node (lf 963870386017198214) (lf 126458870415456) (lf 963870386017198214) (lf 963870386017198214)) (lf 828761849185206420) (lf 1761491) (lf 69826438225983)) (node (lf 53328528793629) (lf 95507501207548606221221916) (lf 139103322218653) (lf 3178813))) (node (node (node (lf 22541666164741) (lf 98966515908636) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663433) (lf 581699) (lf 1108016365720617126)) (node (node (lf 29138736029701) (lf 15772057652) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 14832771277) (lf 2056439)) (node (node (lf 720660063086346376) (lf 17046683755) (lf 720660063086346376) (lf 720660063086346376)) (lf 9076653869361651925158) (lf 51682885648454) (lf 17249067201)) (node (lf 53330676293649) (lf 139100905971869) (lf 52232909938719) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (lf 29140078370853) (lf 69823216672815) (lf 53332690051105)) (node (node (lf 9887797121271134789636) (lf 14362001438) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 368675) (lf 12027736546106338197510) (lf 13429788191944845393964)) (node (node (lf 12147925125) (lf 12885778496) (lf 12147925125) (lf 12147925125)) (lf 106114751733905) (lf 16040714439) (lf 8389615707)) (node (lf 51131384569877) (lf 4228358203) (lf 16846135515) (lf 3293453))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 13221568645) (lf 13221568645)) (lf 1026919682631073957) (lf 1144019321196298414) (lf 1153045214430625952)) (node (node (lf 44531361882121) (lf 15301640227) (lf 44531361882121) (lf 44531361882121)) (lf 7315234853) (lf 114362498449544) (lf 16040911023)) (node (node (lf 47832446984199) (lf 16912449603) (lf 47832446984199) (lf 47832446984199)) (lf 837769598330101906) (lf 1712333) (lf 68727664771132)) (node (lf 52229017165847) (lf 33539064504349) (lf 12839492372788972978204) (lf 3211559))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (lf 100617059360903) (lf 106115557105825) (lf 7449927719)) (node (node (lf 14161191059) (lf 15771959336) (lf 14161191059) (lf 14161191059)) (lf 7449485359) (lf 1925325) (lf 140753462198448)) (node (node (lf 13745439023113) (lf 139653010145376) (lf 13745439023113) (lf 13745439023113)) (lf 34638307581975) (lf 14430134419) (lf 69826371108926)) (node (lf 35736342749201) (lf 139101174472891) (lf 139103053652125) (lf 3162431))) (node (node (node (lf 9731907719) (lf 13087506460) (lf 9731907719) (lf 9731907719)) (lf 3288670217) (lf 1630403) (lf 843817)) (node (node (lf 10182836931262867980292) (lf 12214362166) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 26941055115281) (lf 13758931085) (lf 2056419)) (node (lf 828750302635262088) (lf 9076653868811560468630) (lf 423386199232135190) (lf 141304224555201)) (node (lf 123705863938201) (lf 9298023808194401632412) (lf 69825364418591) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3342703) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 96114251527134608856891438) (lf 53332622835744)) (node (node (lf 112711552966797) (lf 876574) (lf 112711552966797) (lf 112711552966797)) (lf 876603) (lf 15503909063) (lf 16980484301)) (node (node (lf 47830433718291) (lf 14362001475) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 8781650092566125265038) (lf 17114833147)) (node (lf 103914654638235) (lf 12685107379) (lf 14967070875) (lf 3277077))) (node (node (node (lf 13221666949) (lf 126453501706256) (lf 13221666949) (lf 13221666949)) (lf 30239724216359) (lf 35738289143840) (lf 1876069)) (node (node (lf 114910844690577) (lf 16912449571) (lf 114910844690577) (lf 114910844690577)) (lf 12685025453) (lf 13960249480) (lf 140203773452495)) (node (node (lf 100615582834823) (lf 123159664394326) (lf 100615582834823) (lf 100615582834823)) (lf 29140413874196) (lf 1843409) (lf 139104127525053)) (node (lf 3468132018089646800910) (lf 35738221977629) (lf 16980353243) (lf 3195179))) (node (node (node (lf 11208417415) (lf 126454038577176) (lf 11208417415) (lf 11208417415)) (lf 819750800968704134) (lf 7121298999747529801888) (lf 495452590436827174)) (node (node (lf 14161240211) (lf 105565196386356) (lf 14161240211) (lf 14161240211)) (lf 11879702695) (lf 1794243) (lf 140753327751344)) (node (node (lf 17593863946248) (lf 138553766936676) (lf 17593863946248) (lf 17593863946248)) (lf 34088551759894) (lf 14161584277) (lf 9445881521099733975230)) (node (lf 35736342732825) (lf 106115557138605) (lf 69825498701915) (lf 3309887))) (node (node (node (lf 84122371432581) (lf 126454307012636) (lf 84122371432581) (lf 84122371432581)) (lf 97318121824393) (lf 1679557) (lf 909419)) (node (node (lf 99516339626131) (lf 125356540198966) (lf 99516339626131) (lf 99516339626131)) (lf 11215841098488869093392) (lf 1695823) (lf 1859763)) (node (lf 10404369013426366930962) (lf 106115288719529) (lf 1108007568553951430) (lf 3187075)) (node (lf 106113677861009) (lf 35738356244511) (lf 140202833862875) (lf 3277139)))) (node (node (node (node (lf 1597587) (lf 83572547584016) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 140200686117051) (lf 123710025113761)) (node (node (lf 96216999387271) (lf 11274616867) (lf 96216999387271) (lf 96216999387271)) (lf 1925293) (lf 118211393151111) (lf 139104127590573)) (node (node (lf 30238247673863) (lf 15301640259) (lf 30238247673863) (lf 30238247673863)) (lf 3959873587) (lf 1513254010252525584) (lf 17114816699)) (node (lf 121506840682645) (lf 16845889723) (lf 1810525) (lf 3211543))) (node (node (node (lf 2617319431) (lf 85772107743256) (lf 2617319431) (lf 2617319431)) (lf 56628540137479) (lf 106115691421857) (lf 130307497435301)) (node (node (lf 7674638256168252850316) (lf 105564391079976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218149) (lf 876621) (lf 16040960177)) (node (node (lf 118209782145159) (lf 15772336214) (lf 118209782145159) (lf 118209782145159)) (lf 101716973625493) (lf 1728595) (lf 1139548160517701820)) (node (lf 1318945) (lf 68723839311901) (lf 16980386013) (lf 3326251))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 9445602264933327044768) (lf 1108016365720846534)) (node (node (lf 29138736029715) (lf 123157382692916) (lf 29138736029715) (lf 29138736029715)) (lf 11745419407) (lf 7315529805) (lf 811091)) (node (node (lf 88520954912905) (lf 138553901154406) (lf 88520954912905) (lf 88520954912905)) (lf 105015642841239) (lf 14094467220) (lf 17249067261)) (node (lf 53330676293661) (lf 139101174472877) (lf 53332690001951) (lf 3293511))) (node (node (node (lf 11342520453) (lf 139648446742556) (lf 11342520453) (lf 11342520453)) (lf 101716168319113) (lf 1613957) (lf 1958123)) (node (node (lf 99516339658901) (lf 138550679928886) (lf 99516339658901) (lf 99516339658901)) (lf 12953460911) (lf 5436465167) (lf 17114783959)) (node (lf 102265051635858) (lf 106115288703129) (lf 1108007568553853078) (lf 3260675)) (node (lf 864779649611399312) (lf 69823350956087) (lf 140202699612375) (lf 3342685))))) (node (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (lf 417827) (lf 69823216705591) (lf 1144037465621446862)) (node (node (lf 6198790635083801870468) (lf 12885426206) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 828759099802173576) (lf 1630279) (lf 68726792429613)) (node (node (lf 99516339626117) (lf 123158187999296) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766673) (lf 14966989007) (lf 1144050110474928310)) (node (lf 1286173) (lf 833265998702641304) (lf 6376087635) (lf 3211529))) (node (node (node (lf 2483200005) (lf 100065222246416) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 140200551833775) (lf 1153045214564941984)) (node (node (lf 26939175854089) (lf 1597475) (lf 26939175854089) (lf 26939175854089)) (lf 4094042157) (lf 14027382921) (lf 13503516619794991923246)) (node (node (lf 47832446984211) (lf 1925187) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 123709085573265) (lf 68726792364093)) (node (lf 8117414155484147122316) (lf 35738222026805) (lf 53332555702301) (lf 3195173))) (node (node (node (lf 4765048839) (lf 100065759117336) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 141300197744801) (lf 129757741613220)) (node (node (lf 10134659219) (lf 125355600674856) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 1695949) (lf 17248919729)) (node (node (lf 963870385950048390) (lf 15033262176) (lf 963870385950048390) (lf 963870385950048390)) (lf 846776247694688404) (lf 1794259) (lf 69827176546398)) (node (lf 18144022437905) (lf 95509714830349899919622172) (lf 16980353229) (lf 3244349))) (node (node (node (lf 22541666230281) (lf 100066027552796) (lf 22541666230281) (lf 22541666230281)) (lf 3288670247) (lf 680003) (lf 9076870067985174806694)) (node (node (lf 29139004465157) (lf 138550545711156) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622121) (lf 15906513101) (lf 2023651)) (node (node (lf 828750302635278484) (lf 17047576702) (lf 828750302635278484) (lf 828750302635278484)) (lf 9076653869361651925142) (lf 51682885648406) (lf 141304358772929)) (node (lf 87046201075363972919820304) (lf 139100905906333) (lf 69825364451359) (lf 3260747)))) (node (node (node (node (lf 548883) (lf 3244399) (lf 548883) (lf 548883)) (lf 29139809902597) (lf 69823216672799) (lf 53332622934096)) (node (node (lf 86321394720901) (lf 15033171998) (lf 86321394720901) (lf 86321394720901)) (lf 385059) (lf 14430101703) (lf 16980484325)) (node (node (lf 6641530511650192507012) (lf 15772155968) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460905) (lf 13893165199) (lf 8389615675)) (node (lf 2213753419977885646860) (lf 8254890043) (lf 14832853147) (lf 3211535))) (node (node (node (lf 11074117765) (lf 117657408552976) (lf 11074117765) (lf 11074117765)) (lf 1026915284316102788) (lf 1581121) (lf 1859683)) (node (node (lf 2951695233922430500872) (lf 15435874339) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 7315365933) (lf 114362498449544) (lf 17114718415)) (node (node (lf 84022336846697872777953286) (lf 16913031292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1482805) (lf 14027432081) (lf 68726725247036)) (node (lf 52231030448159) (lf 68723570860085) (lf 15101305051) (lf 3227943))) (node (node (node (lf 10134610055) (lf 117657945423896) (lf 10134610055) (lf 10134610055)) (lf 127005875364007) (lf 141300197728433) (lf 6912794663)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 1695939) (lf 130857723101360)) (node (node (lf 144128933447761928) (lf 126459138850916) (lf 144128933447761928) (lf 144128933447761928)) (lf 34088551858214) (lf 14698569875) (lf 140203773386943)) (node (lf 53328528793617) (lf 103916399665309) (lf 9298167940976811278492) (lf 3211583))) (node (node (node (lf 92919001325703) (lf 117658213859356) (lf 92919001325703) (lf 92919001325703)) (lf 97318121824421) (lf 1728707) (lf 827433)) (node (node (lf 86321931657363) (lf 13087719478) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605713) (lf 15906611405) (lf 2056403)) (node (lf 1269787) (lf 106115288719541) (lf 118211661586583) (lf 17248821441)) (node (lf 106113677893777) (lf 9298010295745849426076) (lf 69825364353055) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 88255274378863047984037892) (lf 96114251527134608856825886) (lf 53332488618016)) (node (node (lf 918828892453707908) (lf 1925150) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736881380318609442) (lf 14430036103) (lf 16980484269)) (node (node (lf 17044108140551) (lf 14362894422) (lf 17044108140551) (lf 17044108140551)) (lf 3691421747) (lf 1712209) (lf 16980599003)) (node (lf 103914386186389) (lf 12685107355) (lf 14698569883) (lf 3293461))) (node (node (node (lf 13221798021) (lf 15771762704) (lf 13221798021) (lf 13221798021)) (lf 30239321546759) (lf 35738289045536) (lf 7315693637)) (node (node (lf 6493974569610265067656) (lf 17046683683) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906250925) (lf 647245) (lf 140203773452463)) (node (node (lf 118207768879239) (lf 125358687682646) (lf 118207768879239) (lf 118207768879239)) (lf 270245118056103956) (lf 15101206673) (lf 1153060609606910172)) (node (lf 3468267126628559306774) (lf 68723839311925) (lf 14832853149) (lf 3244331))) (node (node (node (lf 13355901063) (lf 10201423896) (lf 13355901063) (lf 13355901063)) (lf 1035927981531660455) (lf 9445602264933595545776) (lf 131407143526599)) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819243183) (lf 1925339) (lf 1007715)) (node (node (lf 17593863929864) (lf 139653278580836) (lf 17593863929864) (lf 17593863929864)) (lf 101717107957927) (lf 14832672917) (lf 9445881521099197104318)) (node (lf 53328528777241) (lf 106115557138589) (lf 53332690034719) (lf 3326271))) (node (node (node (lf 9731907717) (lf 10469859356) (lf 9731907717) (lf 9731907717)) (lf 101716168335497) (lf 15369609413) (lf 876643)) (node (node (lf 10537312403) (lf 126456051843126) (lf 10537312403) (lf 10537312403)) (lf 106114751783081) (lf 5436465223) (lf 1728691)) (node (lf 102814874558611) (lf 106115288719513) (lf 999917328870719638) (lf 3195139)) (node (lf 123705863905425) (lf 69823350956091) (lf 123710025162959) (lf 3178845)))) (node (node (node (node (lf 106662426886276) (lf 85771570872336) (lf 106662426886276) (lf 106662426886276)) (lf 99517145063557) (lf 106115691372719) (lf 123709890896033)) (node (node (lf 113809185431687) (lf 12080021539) (lf 113809185431687) (lf 113809185431687)) (lf 1532079) (lf 127008023044231) (lf 9298226494919463764140)) (node (node (lf 47830433718279) (lf 15302418532) (lf 47830433718279) (lf 47830433718279)) (lf 3691405331) (lf 15101206735) (lf 16846119099)) (node (lf 121508719763613) (lf 12550824091) (lf 68725987057755) (lf 3244315))) (node (node (node (lf 4764803079) (lf 10200793112) (lf 4764803079) (lf 4764803079)) (lf 88859811084653856798556166) (lf 141300197744829) (lf 129757741859012)) (node (node (lf 7674638256168252850312) (lf 11274838056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906349229) (lf 647235) (lf 17248936145)) (node (node (lf 819738705199775878) (lf 138552827412566) (lf 819738705199775878) (lf 819738705199775878)) (lf 103915996881045) (lf 6107619411) (lf 1153060608667254972)) (node (lf 18144022470681) (lf 33538661785629) (lf 15101304989) (lf 3178801))) (node (node (node (lf 13745036271623) (lf 10469228572) (lf 13745036271623) (lf 13745036271623)) (lf 26940786663461) (lf 9445602263833815416992) (lf 1108016365720846502)) (node (node (lf 29139004465171) (lf 125356405981236) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 6241755205) (lf 811059)) (node (node (lf 101715631349909) (lf 139653412798566) (lf 101715631349909) (lf 101715631349909)) (lf 105015642742935) (lf 120960373522580) (lf 141304359002337)) (node (lf 35736342700049) (lf 139101174472861) (lf 69825498701903) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 286750) (lf 92919001391241) (lf 92919001391241)) (lf 6789194545579406164104) (lf 15369543813) (lf 1925347)) (node (node (lf 10537345173) (lf 139650191573046) (lf 10537345173) (lf 10537345173)) (lf 11879702673) (lf 6375989319) (lf 17114783927)) (node (lf 119857237680274) (lf 101716973658265) (lf 9076798001593970114710) (lf 3293443)) (node (lf 1008894837687255184) (lf 35738356146207) (lf 140202699579599) (lf 3211615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70c4b5c3fb0869 0xd8c375836a92db 0x8941f0834886c7 0xc841b34225820e) (w 0x41c10f834886d7 0x25c6385874a92df 0xaec0d04973881e 0x108c15049758572)) (q (w 0x1b643a54977883a 0x25ee3b3862c92f3 0xd0a4bec5dd0ad5 0x26061eb897f86fa) (w 0x260e37e85ff0ae9 0x69a4c2c5e112e5 0xd3a4c3c4ed09d2 0x85c14b840d046a))) (q (q (w 0x1dd43bd87a50f6e 0x262600887730ef2 0x262e37586f50cbd 0x136404b809f0175) (w 0x1ba43778750813f 0x263e064817c931b 0x68c0d483970309 0x264e36d83509323)) (q (w 0x1b842b349958e96 0x2666377855a932f 0xc5c1a8499b8e6e 0x1cda4cfc12b133b) (w 0x1bf42bc49a18e2a 0x2696385872c9347 0x269e1a3827d0685 0x15f24d4c12b0ad1)))) (q (q (q (w 0x123c2bbc5770dd2 0x11f42ae457d8bee 0x1bbc4d6c10d1357 0x26c60718332935f) (w 0x46c4be49b3876a 0x239c34788de92fb 0xdfc1be88bc936b 0x1c543b0873a936f)) (q (w 0x26ee082855a9373 0x24244dec68f1341 0x27064888913137f 0x234446789bd118d) (w 0x270e40d87e2937b 0x188a4e2c1f9111d 0x1c5439d49c78a6a 0x272e1ec89b89393))) (q (q (w 0x16a4e6c7670c4d 0x1aa43a949cf892e 0x226c38187150842 0x274644288931132) (w 0x11ec4e9c68f0c7d 0x22f41bc88ea93ab 0xddc1c088ba93af 0xdd442449d793ae)) (q (w 0x27664eb88471086 0x15ea4edc4950cc5 0x1b643a349dd892a 0x210c1bd884893bf) (w 0x11d42ac49e1936e 0x279638a873893c7 0x1d2a4f3c4970aed 0x17e44f349e987fa))))) (q (q (q (q (w 0x27b63af89c893d7 0x217a4f7c6691285 0x27ce44389f183d6 0x1e7409749f582d6) (w 0x27de10c82a08f3b 0xd0a4fcc10510c9 0xc0415049fb8dd6 0x27fe23a856093fb)) (q (w 0x18b2500c30f08bd 0xc5c19a4a038a6a 0xc643a38418940b 0x41445c4a078db6) (w 0x282e08288d29413 0x22e2506c68f0e7d 0x283e4db88d50702 0x1fa2508c10511d1))) (q (q (w 0xa5c26287bb1006 0x285612383689427 0x3e450bc3250685 0x286e07c801e9433) (w 0x7a50ec30f08ad 0x8641a44a1f892e 0x288e35886cc9443 0x1cea512c3d90e75)) (q (w 0x63c2ce8a27874a 0x1e0c3de418f8322 0x3fc0b247bd852e 0x28ae2a2855a9453) (w 0xa12516c6ff06cd 0x25e42b24a2f80b2 0x28ce12383629463 0xa8251ac3e50e75)))) (q (q (q (w 0x3fc4fc4a378e32 0x28e62e5855a93f3 0x28ee45c837911a5 0x28ec1bf83731175) (w 0x12c427184b29477 0x28fe15982a0947b 0x2906465837911f1 0x290e2e686950e7d)) (q (w 0x1582522c4970af5 0x291e23a85c901ee 0x7a524c5db0c29 0x1c0c3324a4b8652) (w 0x9041b14a4d8492 0x294621282a0949f 0x287a529c6f70abd 0x7e44824a1f88da))) (q (q (w 0xc3c1444a55926a 0x29662f989e694af 0xda252dc7110e95 0x1b3252ec6e90dee) (w 0x1bfc1b44a5f8d1e 0x1eee3dd829694c3 0xa1a531c58f0c4d 0x171451a4a658496)) (q (w 0x29a628686b894cf 0x1b2a535c76f0da5 0x292c1b44a6d89d6 0x292e12487030932) (w 0x142c2c484e909b1 0x166a537c62b0c5a 0xa22538c54f02f2 0x1172539c3010432)))))) (q (q (q (q (q (w 0xc1436a4a75861e 0x25e42b34a778d2e 0x7ac07e816c94f3 0x222e445801e94f7) (w 0x29f644681370266 0x7a53fc70506d1 0xa1a540c1350262 0x2a0447f4a83861e)) (q (w 0xf7c22f4a819266 0xf0c3964a8583d6 0x43450d4a878b52 0x2a262d4872c9437) (w 0x27fa545c58d0df1 0x17425a4a8d8b92 0x2040b54a8f8a2e 0x2a4e242855c9523))) (q (q (w 0xd3a54ac5450af1 0x3ec0b64a9787fa 0x1e4440c87b29533 0x190a54dc0e9052e) (w 0x14b425a4a9d88f6 0xcca550c475153f 0x74441f4aa38dc2 0x13144e1880c954b)) (q (w 0x2a9e20089c38d4e 0x1d42554c59d0ab1 0x205c3bc4aab8e2a 0xa82556c0110f6e) (w 0xd12557c3d107c6 0xc5c19849f793ee 0x2ace19083449563 0x18fa55ac5db0ac9)))) (q (q (q (w 0x1c6437c4ab78d36 0xc5c1a7432b8656 0xf4c1f382a09573 0x1e063c187809577) (w 0x1be23c1c32501ad 0x3d450b4abd864e 0x2afe19382a0942f 0x1be2560c3fd1571)) (q (w 0x106c22c4ac38e2e 0x141434c84d8958b 0x2b1e23686d30d9a 0x2b2636982b70d95) (w 0xa82565c6cb0d3e 0x46c0aa4acd8e3a 0x2b4628b8616959f 0x1de63bd87790021))) (q (q (w 0x1dee16d82d508ad 0x1b3436984e70d3d 0x2b56033815495a7 0xd9a56bc7bd1029) (w 0xd0256cc24f157e 0xe7437c4adb8642 0x93c1508ad9064e 0x2b7612282a0873b)) (q (w 0x1ca2556caad052d 0x1edc14b4adf8d06 0x1f963f284c48f6f 0xa82570c3c90541) (w 0x27da1e7c3e1079e 0x27de34086f10732 0xcb2571c2b90685 0x1b6c4f44ae581a6))))) (q (q (q (q (w 0x2ba634e864095cf 0x21a2575c11906a9 0x1d2a576c1e303ae 0x1dcc0084aef8db6) (w 0x103c57547738eea 0x2bae06886f88eeb 0x2b32578c1110ad5 0x17443084acd8d02)) (q (w 0x2bd608e815495e7 0xe8a567c1cb159d 0x3640a84af7864e 0xd5257dc11115f3) (w 0x1c543a94afd87f6 0x2c0608d888495ff 0xb4c35383f715ad 0xd4a56bc7470e96))) (q (q (w 0x11d425a4b03862e 0x15a43708352960b 0x2c262428642960f 0x1cb2585c0e502ad) (w 0x2c3e1998b0d8db6 0x221a588c31506cd 0x12142b04b138396 0x2c5e06c855e962b)) (q (w 0x2c6646185db11a1 0x2c6e2a483290df1 0x2c7647582491179 0x2fa58fc11102c5) (w 0xfec55c4b2180fe 0x2c960e286109647 0x2c9e1d0839f0df1 0xfaa594c2dd016d)))) (q (q (q (w 0x2140b643eb872e 0x2cb617884389657 0x2b82597c6d90ac9 0xae41f64ae187aa) (w 0x2c861888b209663 0x12d2599c4730ac1 0x15142ae4b3580f6 0xef40ea8438966f)) (q (w 0x17b4201874a9673 0x1b4c27386cc9677 0x29616e80a4967b 0x117422c82fb15c1) (w 0x117c1838976967f 0xacc1a04b4188b2 0x2d0e15b87390de2 0x10aa5a2c1c7104d))) (q (q (w 0x5025a3c2990536 0x15d25a4c0150026 0x17cc2ba4b4b8bee 0x15342bd4b4d8a96) (w 0x2d46382813b169f 0xd225a9c5450af5 0x1d525aac45f0566 0x2d5e38284210bf2)) (q (w 0xf2e1e583db0541 0xa6c191822f0681 0x15c02c836896b3 0x1a8c3528a1296b7) (w 0x286e2368a1a96bb 0x9625afc6310cbd 0x29741b38b6185b6 0x12c0b54b638dee))))))) (q (q (q (q (q (q (w 0xd9c5ad8b6096cb 0x2d8609c857b06d2 0x4040b6802b0689 0x2da62f6897296cf) (w 0xf2a5b5c2fd08b9 0x2db622e845f083e 0xbf415083cb1589 0xd12562cb6d0612)) (q (w 0x14ac3164b6f820a 0x2dce292862a96e3 0x2dd629285f70c55 0x2dde2f985b30c4d) (w 0xd9c16a813504b1 0x1ec54c4b7986ca 0x2df6243866696f7 0x2dfe0b5802902cd))) (q (q (w 0x2cc25c0c02d0ab9 0x2cc61a283430726 0xa825c1c6f10685 0x117c20d841f0612) (w 0x93c1b24b8588b2 0x2e2620d82a0970f 0xd925c5c5bd0e7d 0xd0a5c6c6ff0842)) (q (w 0x1a8432e4b8f818e 0x2d5e3b38b569723 0x1ce25b2c05516c9 0xb5c51f4b938d1e) (w 0x2e560268662947f 0xd0c1a48323147d 0x4142ae4b9788be 0x2e6e01686429733)))) (q (q (q (w 0x1bec33386ed0ea5 0x2e7e37a8340973b 0x2e625d0c6f50689 0xb643a94ba38a8a) (w 0x2e9e29a86d2974b 0x4204bc4f1012d 0x1bec32f44f18f02 0x2ea62f985768f03)) (q (w 0xbf422e82e10da1 0x2eb62fc85769757 0x18c45d7c7010cc5 0xe941f884589763) (w 0x2ed617e8ae09767 0x2b825dbc25306d1 0x2ee622f845d083e 0x9625ddc3930855))) (q (q (w 0x1d4c1b286b10d52 0x109c5284bbd8dfe 0x2efe114834494a3 0x1d4c5e0c2df06c9) (w 0x2f0e37f8715084e 0xc841b582db06d1 0x2e1e3818b86978b 0x2eea5e3c70306d5)) (q (w 0xd125ddc36b178a 0x17e44d14ae395c6 0x5400981469793 0x2f36310816c9797) (w 0xd0a5e7ca5106d5 0x2f3a5ddc3211776 0x1bfc1b54bcf8dfe 0x2f0c5574bd18842))))) (q (q (q (q (w 0x2b343a94bd38642 0x2f5e23d822e97ab 0x12ca5ecc3450aba 0x640a14bdb8a6a) (w 0x16f42ad4143828a 0x1a4423b863e828b 0xf741e682a097bb 0x2f862438b9097bf)) (q (w 0x2f8e14c829f07dd 0x2f965ef82d915fd 0x19725f3c6f10ea5 0x1c2c3a44be98c62) (w 0x2fb624c8bda97d7 0x2b325f7c70b1675 0x2fc63ac87550d62 0x2fce4ae83bd10e9))) (q (q (w 0x1c241a883f10ea9 0x2ed45c24bf58db6 0xc2422f4bb59772 0x1bb43224bb987aa) (w 0x19ec39c4bf78e6e 0x11641a18b970de2 0x1b943ac4b9787b2 0xc940a347578eae)) (q (w 0x17b44b847598642 0xbc15d822e97f3 0x14602880a497f7 0x1ae2052c6810e41) (w 0x11b425046b98cfa 0x18ce23886328943 0x29a234fc67b0d3d 0xe7c57247218cfa)))) (q (q (q (w 0x2b961b78bd094d3 0x1a224c0c0fd1301 0x19cc34646898ce6 0x1a2e339868a8d1b) (w 0x150a11fc205047d 0x1194246454388ce 0x1a9e33a86a6891b 0x29ea10bc203042d)) (q (w 0x1cc5324a7b86fa 0x29ce1bd8a7294cb 0x2d0a5e8c12b15f9 0x11ac5374b4387c6) (w 0x2b663818ad894df 0x2d8a563c29d158d 0x11b45254b638dd2 0x2ff62d48b249497))) (q (q (w 0x2d72227c44f17c9 0x1c0c1ce4b5d8cea 0x27e00d809e873b 0x2622503c317140d) (w 0x1dfc00849898406 0x1dde3bb80108eff 0xa5a008c77d0021 0x1ed414b477d8f66)) (q (w 0xa5e3dc82968f67 0x13123dac7e10989 0x1f9c26247b98fc6 0x1f8e3f484c48fc3) (w 0x150a262c7eb0989 0x1fd42a147e78fe6 0x1f3640c87cc8a87 0x1df23cdc8190f35)))))) (q (q (q (q (q (w 0x20643da477d9032 0x1e9e40d87a68f6b 0x1eca3bbc81b0eed 0x206c3dc47b39036) (w 0x1e4e40b87928f73 0x1eba3d4c8170f51 0x205c3ed47af902e 0x1fa640b88048fb7)) (q (w 0x1e2a3f3c8170fcd 0x20443e1478b9022 0x4640880108f87 0x1f8214bc811052d) (w 0x200c3c647e19022 0x1e5e40187968f1b 0x1f723d0c8030f41 0x200c3f747dd9006))) (q (q (w 0x1fbe40187fa8fd7 0x1dfa3f9c8031001 0x200c3f1477f9006 0x1f5e3ec87d68fc7) (w 0x1e8a3ccc7d90f31 0x24ac00f47a38fb2 0x133e267801e8fb3 0x7a237c46f003d)) (q (w 0x229c00f446b88d6 0x1fee494801e8feb 0x7a230c461003d 0x11c400f446d88da) (w 0x1326264801e88e3 0x7a26ac4d5003d 0x247c00f48019182 0x2016481801e9007)))) (q (q (q (w 0x7a408c92f003d 0x245c00f48179266 0x206e477801e9033 0x7a453c923003d) (w 0x246c00f484d909a 0x236646c801e9183 0x7a416c82d003d 0x7426c401f90da)) (q (w 0x5e00b84d8803b 0xd8a00dc01b09b1 0x10ec22744d995b2 0x21b63828b60889f) (w 0x11ba04fc013013d 0x1abc477c01b002e 0x23ba481c549131a 0x19ec34a89030bf6))) (q (q (w 0x156c4cd85490a8e 0x1c45f648ef8b7a 0x152423e846e9207 0x245e2de855b0ac2) (w 0x246e1da83b710f5 0x247e18d83191559 0x248e19c8333041e 0x14d4494c47b0969)) (q (w 0x2b8c015822e9257 0x11fc25a492f868a 0x4c423549338a6a 0x4ac1a84aad826a) (w 0x1c0c3314ad987f6 0xfb25f2c24916c3 0xd1432083230d26 0x2ffe1108ba10692))))) (q (q (q (q (w 0x300634885310d95 0x300e2fa85fb0035 0x8c2602c2bf0e75 0x92c53282850566) (w 0x3026207899e980f 0x1c7457183ed0685 0xc941a24c0b8de2 0x29445164c0d8442)) (q (w 0x30462018434981f 0x304e07981031001 0x1b3260ac3b51821 0xb842144c178d52) (w 0x10a638a8aab0eaa 0x17ae2f585e50fc5 0x12c260cc31715b1 0x4c409a8aad08da))) (q (q (w 0x307610f83449837 0xef44324c1f8642 0x91c2374c21876e 0x14943114c2394ba) (w 0x11aa613c5fb184b 0x15844dd8c298a92 0x30b6354898a9857 0x30be09a81311001)) (q (w 0x2362618c3bd12d9 0x2b32619c1350262 0x1d4c32f8693048a 0x18c437d86a9182e) (w 0x30de124865e986b 0x108c22e4c398d52 0x113e5ef844f1877 0x116417d83071711)))) (q (q (q (w 0x107c22e430788be 0x113e22784589713 0xc8c61ec0330681 0xb5c1508b5996b2) (w 0x2e5c22f84591686 0x1cec15b8a369687 0x1c543aa4a378e7e 0x2d0e1ec8b42972f)) (q (w 0xd0c01982bd045d 0x1cfc39d86f10682 0xc8c5ac8342987f 0x3106089877896b3) (w 0x15ea52dc5d514b5 0x175c3084c438dde 0x103c08c89948baf 0x311618f8350932b))) (q (q (w 0x17543084c478226 0x312e37e8b969893 0x313644284211135 0xd42627c36f15b5) (w 0x1c6439d4c518dc2 0x46008879498a7 0x156a3cac5a11891 0x4342304c498216)) (q (w 0x123c4c14c5581f2 0x31662e389e298af 0x1dfa62dc10d0ab5 0x744024c5d81b6) (w 0xd3a62fc0170036 0x8dc1a94c618db6 0x5c00d881698c7 0x1dc0604c6592ce)))))))) (q (q (q (q (q (q (q (w 0x1d845cb4c67811e 0x31ae1b7836698d3 0x3102636c4090e95 0x4f440b4c41823a) (w 0x31c608c835098df 0x19cc33c872b12c1 0x105c14b87d298e7 0x3642ad4c75871a)) (q (w 0x31e633c872898ef 0x1cb263dc31d0dc5 0xec61d88c7d8e1e 0x31fe16482cd0e91) (w 0x320616482cd0e99 0x31fa641c76113c9 0x318616482c718c2 0x1fb628e87b50fd9))) (q (q (w 0x321638084950ae9 0xd0a346c2a90d19 0x2a52643c32106de 0x1d745554c898e0a) (w 0x32363ae8c4a9917 0x108422b83d517e1 0x2042647c76506de 0xd52648c13d0276)) (q (w 0x31e2649c2c9058e 0xa9c3974c798ce6 0x325e1d58c7c992b 0x321a008c01101d9) (w 0x12545d74c9987b2 0x326e35486d2975f 0x32761b783d915b5 0x23aa64fc42108ad)))) (q (q (q (w 0x16b2650c8fd0ed6 0x1f843bc87f901b6 0x1dac4804ca38fca 0x1cea653c92d194b) (w 0x202a654c3470de2 0x1a36339868d0f7a 0x202e33c86750e8d 0xfdc655c7130e95)) (q (w 0x1d743b58912995b 0x24443b28968995f 0x14e43674cb1995e 0x32d624a865c9967) (w 0x15142af4cb78d52 0x32ee29c84ae9973 0x1d1a65ec3a50869 0x32fe2ef861509f6))) (q (q (w 0x3122660c3f70869 0xc846354cc38a8a 0x331601b846a98d7 0x331e1d583f50869) (w 0x156c24b80f91005 0x33262a2857b135a 0x31de2a28c7702a1 0x200a57ac06115e9)) (q (w 0x332e00b801d0036 0x277264ac2a91929 0x9841a94ccd8a8a 0x33463828c6a999f) (w 0x1992669c10d1021 0x1d2a66ac6fd0d52 0x17442bb4cd787e2 0x243c62f4cd98222))))) (q (q (q (q (w 0x336e1ff843698bf 0x217a66ec11906a5 0x13a42e74cdf8b96 0x1abc5554ce18aba) (w 0x339634b89e499c7 0x4446644ce787c6 0x1d744e44c7798ee 0x33a600e846c9993)) (q (w 0x1b52675c8150d4d 0x1c0463b4ced8d06 0x31de337866d129e 0x2bce2a28af30ae9) (w 0x12543808c770b3a 0x31de337866d129e 0x2242677c9770ea5 0x19bc63b8cf18396))) (q (q (w 0x33ce354865e98ef 0x1eea660c3ab1981 0x10da67ac2e705d6 0x93c32f4cf78802) (w 0x1d746734cf98d5a 0x323c1848bf099f7 0x323e3b286ff0842 0x7400b801b1031)) (q (w 0x107c22b4cfd927a 0x24da680c36f19ff 0x31de63b8d038cde 0x1d6a3e9c7d30831) (w 0x2b8c5ec4d058dda 0x2f664d6832501f2 0x1c1424b813d0af5 0x34266568a129a0f)))) (q (q (q (w 0x26a685c7190e79 0x2b9c1a84d0d8f1e 0x1d944bb8bf095cf 0xbf44bb8bd497e3) (w 0x15625eac7650612 0x42c6434d0f8dde 0x204c3534c8787ae 0x2f543548b3c9a23)) (q (w 0x3212689c7650d52 0x1a843a34c858a8a 0x345e35e87389a2b 0x12ca68cc3f108ad) (w 0x1c6439c4d1b892a 0x347e27d87ec9a3b 0x1d2a690c6ad0cc9 0x1a5c39c4d238e12))) (q (q (w 0x349e2f086109a4b 0x1f92694c01b1989 0x1992695c5df0baa 0x3192696c6ab0922) (w 0x28aa632c967003a 0x34c606c8d2f8b3a 0x1842699c6a10e99 0x146c30b4d358b3a)) (q (w 0x34e62d486109a6f 0x34ee18482fd0541 0x198a673cce712ed 0x221a69ec57f0de6) (w 0x7a69fc1cb03c6 0x33a26a0c10b021a 0x682674c48f092e 0x10d26a1c34717f6)))))) (q (q (q (q (q (w 0x15144d64d45877a 0x352623c84b49a8f 0x12ca6a5c4950aed 0x3e46a04d4d80da) (w 0x2b9e1fe8ae69a83 0x9526a7c0770965 0x3546331865d05be 0x354e03685390965)) (q (w 0x12aa319c67f0c65 0x15726aac4b3005a 0x30f41a14d5781f2 0x356602484ac987b) (w 0x15da052c58d0149 0x11ba6adc497027a 0x1c2c3a34d5d8a9a 0x35863578aca9abf))) (q (q (w 0x358e34a85c71341 0x359608583cf0685 0x22326b3c557068d 0xba466d4d698232) (w 0x35ae1fd835099b7 0x1741414d6d8232 0xfe411d834e9adf 0x310411e83529ae3)) (q (w 0x35ce3dd87b70efe 0x23226bac59d1985 0xb941434d778cd2 0x90421383649af3) (w 0x35f635486ce9af7 0xd926bfc2ef0871 0x1a0c3974d818482 0x12541248cd49b07)))) (q (q (q (w 0x36162fe857499ab 0x2bf265bc6fd196d 0xedc3954afd8232 0x362606781849b0f) (w 0x5b26c5c3fd0869 0x143c2504d8d8206 0x364628584a09b1f 0x20026c9c5570959)) (q (w 0xf545aa4d9580e2 0x2bfa5aac76712ee 0x1da439b4d978dfe 0x366e2e885649b33) (w 0x1cda6cec5bd0ac1 0x1bfc2274d9f8d1e 0x34ec5c4444f8842 0x36865c283cd17be))) (q (q (w 0x2e625dbc703176d 0x2d9c0168da38dee 0x1bec3548bd49b4b 0x2e560258b949b4f) (w 0x233a6d4c6910da9 0x20026d5c8630b52 0x4e42bc4dad8266 0x115c35e8c829b5f)) (q (w 0x1af657f86b117be 0xd8a6d8c5e117f9 0x1d842274db3849a 0xb7c32c8258889f) (w 0x1d8457f465980b2 0x36de3b58da09b6b 0x11ba6dcc07502d9 0x25dc22c4dbb80e2))))) (q (q (q (q (w 0x1240b64dbd9772 0x11f45eb4dbf82ce 0x3706571822e97af 0x18526e1c5470abd) (w 0x19026e2c1d10bba 0x18c431f4dc78c62 0x2f061708bc09b93 0x20026e5cbd70ac1)) (q (w 0x1af26e6c10d01f2 0x145c3684dcf99ce 0x15412c4dd18d06 0xf7c2e589b89ba7) (w 0x375e24a84aa9bab 0x2b326ecc5450ab1 0x29443ab87551782 0x377623d85589bb7))) (q (q (w 0x28fa6efcdcb0689 0xb5412c4de18836 0x2b6a6f2c3631bc7 0x14d436a4de19bc2) (w 0x37a609e8b529bcf 0x37ae2cf85d30c21 0x37b61dd8c950871 0xd3a6f7c5350c55)) (q (w 0x15a26f8c205040e 0x119c2328df38242 0x28061bd8a009beb 0x117c22c839b147d) (w 0x24c4385892c9bef 0x189c6fcc7670eda 0x37f631886f89bf7 0x37fe2ac80350ab5)))) (q (q (q (w 0xd241a183251989 0x380e07181509c03 0x78c0a84e0583ae 0x38260e588889c0f) (w 0x156c705c0c908c1 0x38362c785971bfe 0x382a707c6b10ead 0x38462ad8e0b8206)) (q (w 0x1b8c3b2870b1261 0x2482709c46908ce 0x1d443548e158cd2 0x119c371870b1262) (w 0x2c9270bc91d08d2 0x37d448a4e198bba 0x42423e85609c37 0x387e08c88889c3b))) (q (q (w 0x1c2c49886fd17ea 0x388e23d891c9c43 0xc5c19983b510d5 0x315423088d70212) (w 0x38962ad80d90192 0xe9421a83fb1111 0x16643b4873b1c4f 0x14ec3144e298b1e)) (q (w 0x3432716c7691c57 0x6cc1dd87b3014e 0x10d46638c9302aa 0x249445284bf086e) (w 0x4640e483fb0016 0x119c23289a89a1b 0x119408885689353 0x124432e4e2f88ce))))))) (q (q (q (q (q (q (w 0x38ce37d86b51c63 0x247271ac75d0e75 0x3ac0c84e378cde 0xbc43c687970116) (w 0x1449288a519ea 0x60a075c4b9001e 0xdfc1a18323064a 0xea446b80eb117e)) (q (w 0x16742e5886b076a 0x10dc1d282a71992 0x382c0a4816f086a 0x1bec354875081d7) (w 0x32541638a9a8323 0xccc38781dd0c1a 0x2ae437184350866 0x22942338317076e))) (q (q (w 0x11a40078005124a 0x26a64d488888f1b 0xea44354a9b91da 0x2ec05f87b30326) (w 0x20ac04d807f0f1e 0x12fc30a85170156 0xb940058925114a 0xb2c04c8435054e)) (q (w 0xfec21b816f0372 0x99c1a740ab83a2 0x26c3c787b3063a 0xb2c05588bf05e2) (w 0x10d421b81b9054e 0x2c49288a5097e 0x26e0e883fb02de 0xedc23089ad11ad)))) (q (q (q (w 0x3ac4d1892d019e 0x7441fd84350a8a 0x24c448089191112 0x222404d85d10bc2) (w 0x3842055c9011232 0xe3c63d40bb8a8a 0x2452075c46908ce 0x38344768a9b0156)) (q (w 0x64e0f6817e8157 0x15b2133c7011969 0x24b21c7c46708ca 0x24c44b683bd1992) (w 0xe5c095838f0bda 0x7b443581811112 0x15a21c7c0bb122a 0x59225fc46708ca))) (q (q (w 0x4447058561005a 0x2ec48a838f097e 0x383447680ab1202 0x32406a855a8177) (w 0x197a05dc0bb08c2 0x17ec3ab438f84de 0x741cd878f8d5e 0x24b263dc17f0302)) (q (w 0x5c2304c958b7a 0x38e62928e11803a 0x1d8c2dd85bf18f5 0xef44d24c7b924e) (w 0x16fc496886b1c77 0x31ec498859d0b7a 0x240470680ab0176 0xe5c1eb81828157))))) (q (q (q (q (w 0x31ee33788be8177 0x17442f089a31261 0x17743084e3d8c22 0x246471e89151c7f) (w 0x16740b381bd03f2 0x38f606780d51112 0x5fa720c07b02d9 0x11847208e4383d6)) (q (w 0x38340558e0b1c7a 0x390c03d81649c7b 0x1c042bd4e4188c2 0x12543188d509c8b) (w 0x19bc490891d0e02 0xe04723c8bf0cda 0x8aa724c0ab1c7a 0x11ec2ae4e4b857a))) (q (q (w 0x44472080d51c9b 0x11943378569123a 0x392448a8e0b08ce 0x38f41c088bf1c1a) (w 0xf7c39f40ab8156 0x26a451589149c7b 0x2140b44e0b9c16 0x277638089dc9c83)) (q (w 0x1cea6fdc5f91bf5 0x382c4764e4987be 0x141c70840ab8156 0x18b4313856109c6) (w 0x38e2705c92703f2 0x37dc1a44e398a62 0xe5c1eb81809bef 0xd226fbc9271bee)))) (q (q (q (w 0x2452727c22106f6 0x23b4723cdf51c8e 0x2ac425834906f6 0x87c63d4e5187b2) (w 0xdec63d4e5388c2 0x394c06983431cab 0x391a72bc3d9123a 0xf647288e571c9e)) (q (w 0x391e47680ab1096 0x118406a8bd70ab9 0x393e11482270442 0xd0c0f983970301) (w 0x37de3b7837b1bee 0x1cb436d8e131c41 0x37d430889150ba2 0x37dc48c85a903ae))) (q (q (w 0xd0c1d283d710d6 0x34c33788bf06f6 0x393c48e8e53123a 0x23b470680ab1096) (w 0xd226fbce47125a 0x384e48e80bb1caa 0x2482723c6691239 0x386c727ce4713ba)) (q (w 0x35670980d5019e 0x1bdc2a680bb068d 0x38346fb80d51c9a 0x386c055884b11da) (w 0x315447680ab1096 0x2774067813e8177 0x151405586691242 0x37de2e5873c81ab)))))) (q (q (q (q (q (w 0x2452709c1cb0c21 0x2ac4258df501aa 0x1ce206ac91d11da 0x394634e871507ba) (w 0x741cb85c70e75 0x312c2ff818102fe 0x1c547288dd512ee 0x156a729c9270ec2)) (q (w 0x1cec1cb81830192 0x39566fa89150a8a 0x11a423387090dc5 0x9843d482169caf) (w 0x1d0c0458ab90f12 0x184430b83bf015a 0x1b8c0ab8333031e 0x16f448c81d7140a))) (q (q (w 0x142338e550b3a 0x18d40b784b908d2 0x37d448a8e531262 0xc5c72b886b01c6) (w 0x22e391842f194e 0x156c064810908c1 0x24542a2808b0b96 0x7bc05f408b9bea)) (q (w 0x145c45f882b061e 0x8e404c80a900ba 0x33740da81550c2a 0x174444481190396) (w 0x1c2c49887651c42 0x1d9c2fc8e208133 0x18c449080991232 0x1c2c49886fd0df2)))) (q (q (q (w 0x11a423386e30e12 0x37d448a854502de 0x2b61e183328133 0x264435818f81c6) (w 0xc5c06a808b125a 0x383405d88d714d2 0x22e47680ab1096 0x222204cc3171361)) (q (w 0x3560b780bb9a1a 0x22c48081b59096 0x1d0e49688ed0156 0x18ec07582a70d19) (w 0x118c4528437086a 0x299a231c4b908d2 0xb1423144b98e2a 0x72411082a1123a))) (q (q (w 0xe24105821907f6 0x5dc1a183471112 0x23b4425892707ca 0x34c06487231202) (w 0x10dc16581b282ef 0x82c110891d08c6 0xe5c1a183470712 0x22240c083fb0232)) (q (w 0x34c06488ed02de 0x212c480886b03aa 0xb2e3188a9c81a7 0x34a231c47b0c8d) (w 0x22c0558e0d02ee 0x2222069c7430e46 0x235c18b81779ada 0x2ac42580d30d1b))))) (q (q (q (q (w 0x34e045890111da 0xe223c4c5451c35 0x31541a18347043e 0x26ce18b89b29363) (w 0xe7c1cb89b111ae 0x240470681870306 0x22c06984611096 0x3892069c8ed0156)) (q (w 0x34c43585cb0f12 0x212c04589010e86 0x18aa045c8ed0156 0x142c2bd40ab8a4e) (w 0xc5c63840d38af2 0x1e262e58a2a8e87 0x299e2ad84e90ab9 0x552534cce10ab5))) (q (q (w 0x7443084ce18152 0x383617884369a1b 0x1d52712c9271c71 0x27a21d0c3a10736) (w 0x4ac2b649e98e16 0x11942fc8889122a 0x24c22b6c5d108ce 0x17442b68e3993d2)) (q (w 0x394e20787428adb 0x15142ba4e559112 0x15d402b85789caf 0x396e24e85769cb3) (w 0x397600c85c502fd 0x190272fc5070035 0x1542bd4e618d1e 0x399623d863e9cc7)))) (q (q (q (w 0xcca733c3110da5 0xe041434e69862e 0x1ccc1a14e6b80de 0x4145cc85610dee) (w 0x39be2f088889cdb 0x6c62b8e719262 0x156c2ce858f0c22 0x39ce2a2892714ce)) (q (w 0x2a6c48a808b03c6 0x39d64258e0701b2 0x222273bc54518b1 0x24043b28931081e) (w 0x39ee4c288889cf3 0x22242e881cb036d 0x39ec49886fd1cb2 0x17840db4e7d8a8a))) (q (q (w 0x1d8449888890396 0x240473c8e7d125a 0x2454045816f1cea 0x39d642588ed1536) (w 0x39e638c85990305 0x23b44258e1f1ce9 0x39d607f8a389c3f 0xed446b81051ce5)) (q (w 0x39d443583fd086a 0x39d273ec9150a8a 0x7744358e7f8a8a 0x10bc3b88e7d9cfa) (w 0x3a0649889150c16 0x15dc741c59502fd 0x1b8a742c019092e 0x11a62348467062e))))))))) (q (q (q (q (q (q (q (q (w 0x26ec0b3858f1c85 0x3a1e1be8545020a 0x24b4385846911ae 0x647408901194a) (w 0x32964988915026e 0x151409b8e751d09 0x4dc2a28a449d03 0x245470f8ca50dfa)) (q (w 0x2a6e476808b1536 0x28f2652c5210969 0x28a40bf4e1f892e 0x268c02685951c86) (w 0x6437e85450af6 0x3a044964a29826e 0x3a1c46b84690e16 0x28a449881370032))) (q (q (w 0x299c2c7801a9453 0x15dc08289bb093a 0x27a423485d111ae 0x151409b89270e16) (w 0x127473e892c893b 0x174404d449d8ac6 0x127449889a31112 0x28a44808545026e)) (q (w 0x1276377873a8137 0x26e476809b0115 0x156a514c30f1cd5 0x2452721c5970b1e) (w 0x23b404d8e7d9352 0x2a0c02c8d528137 0x12ca742c07306f6 0x185428b8a8300b2)))) (q (q (q (w 0x1cc742882b03c2 0x37d463b4e8586f6 0x37d46ec89149d0f 0x3824744c6110b3a) (w 0x3a1445f8e8708f6 0x6660cc810e9d0b 0x247423d85591c9a 0x1572745c5450cde)) (q (w 0x183a0ccc5590332 0x24b425987250a2e 0x155c19981970e76 0x1c2418b80d9021e) (w 0x24542a2819908d2 0x66642588d71bea 0x664392ce091ce5 0x3a2c45f849700e6))) (q (q (w 0x212c7428df5122a 0x5f20ccc0190026 0x39c437e8dd50742 0x642348e21125a) (w 0x42c39243a18ba2 0x39cc57d85768e4b 0x1c9443581d7092e 0x386c2e883a111ae)) (q (w 0x24b20ccc84b0332 0x22c0cc89010176 0x5bc54d809b1096 0x16640c240bb91da) (w 0x5fa1d0c0190e32 0x389c00c873b0b1e 0x240405d83a103c6 0x2a6c04d884b0332))))) (q (q (q (q (w 0x156a0ccc08b11da 0x15142e5873b032e 0x2a6c04583a10332 0x26c4258e1b0176) (w 0x37d4425409b91da 0x60c1f485971376 0x1cec39b8397057e 0x2ee21785bd1cf2)) (q (w 0x2ea0cbc4990961 0x23b404580190ed2 0x5f205dc09b1232 0x5f63b6873b072e) (w 0x24642de80bb1202 0x22c00c8e790136 0x11946cd86268177 0x13ac72f419988ce))) (q (q (w 0x1c9639b862d0c4e 0x156c6ce86ef0ed2 0x249c0f680ff1c86 0x246405d85c50116) (w 0x37cc42540bb8136 0x23b423384650176 0xf7c1d0873a8177 0x5f21d0c76d0b8a)) (q (w 0x39720bec0191cf2 0xe840be8a9b8b1e 0xe5c3b4873a82fb 0x2a6c00c8e790306) (w 0x21ac0ea8e288307 0x212c0be89010306 0xe863b489188307 0x2a6e37286ef1cb1)))) (q (q (q (w 0x171431381950e75 0x24540c18a9b0742 0x22c04d89190176 0xfec0db418391da) (w 0x174444481190392 0x212c0be89010306 0x2464476808b02de 0x7e4313417d8136)) (q (w 0x3a040be41838eda 0x2ee04580bb122a 0x22220bec13714b1 0x189a0cac92d17de) (w 0x6de2c785950ec6 0x7b4444896d10d5 0x2bee06c8e4c8743 0x235c1db83a1036d))) (q (q (w 0x24b40ca89311376 0x5f448a858f0b2e 0x6560ea843482fb 0x5f6496817d0369) (w 0x4dc24b856d0aed 0x6407f817e836b 0xd1a0dbc0d51096 0x235c1bf85bf1b96)) (q (w 0xa6c1cf83971832 0x5b4444817f030a 0x1c40da8915036e 0x24b406a884b0326) (w 0x246405d817d0032 0x356476808b0136 0x2b20bec5bf0ab5 0x235c43580ad862e)))))) (q (q (q (q (q (w 0x64e06c810501fe 0x300a0dac59514c5 0x6de4bd86270a56 0x1d9c0da817f0b7e) (w 0x24544448b691262 0x249c0c98165026e 0x64e03881f90032 0x271a0dac767036d)) (q (w 0x5fc741858f0ede 0x246406a89010032 0x386a0dbc08b0136 0x330c46b439f94b2) (w 0x24c400d8e550b86 0x37d448a89eb0afa 0x64c4258927073e 0x235c72a8930873f))) (q (q (w 0x249c2df8cc3036a 0x64c425814303e6 0x35448081b7073e 0x26c48c80bb125a) (w 0x10d2045c08b11da 0x2ee1fd809b8392 0x158206ac30f0da9 0x64e082814388f6)) (q (w 0x12ac2a4804d08dd 0x11ec6ee8a9d0056 0x24b20dac5351256 0x1da43b189011c72) (w 0x189431685d10ede 0xe7e00d8e24836f 0x6d60da86f31bb9 0x3c4192854d01ad)))) (q (q (q (w 0x346c70a43a18266 0x15b629a89a9122a 0x31542cbc5490ab5 0xb4039897b88c2) (w 0x23b40da891d0ada 0x15b60da891d18f6 0x12d4039807d12f5 0x247429a856d18f6)) (q (w 0x7e442541b5836a 0x240461888888adb 0x16f434f497b83f2 0x2b8422b842d0536) (w 0x1b4c27786a90d5a 0x249c187837b0daa 0x24524f5c6210c3e 0x23b430d8df5190a))) (q (q (w 0x21ac6188c9494b3 0x212c0f68a639112 0x22fc4f5890114b2 0x18d4334866f1242) (w 0x6d24f5c8ed036a 0xb946764a598b7a 0x21ac1de84390e5e 0x167452c892d0b7e)) (q (w 0x6d4310861f037a 0x55402e892a8c3f 0x212c4448119037a 0x247430f890103f2) (w 0x222230fc8ed13d6 0x174438c892d12e6 0x2e4c4b9892c93d7 0x17443b789eb1112))))) (q (q (q (q (w 0x249c69d82fd15c2 0x25dc1d149eb91da 0xc8c4f58931159a 0xbf41848d3b15c2) (w 0x38424f5c08b124e 0x13bc2888a598036 0x162449386d50da6 0x1dbc0da861913d6)) (q (w 0xa0416d845c8c33 0x18646f749eb85f2 0x347230cc61f0ede 0x249c1cf4c958d1e) (w 0x3476272839f8a4a 0x2404531c5bf14c5 0x18660da88ed0c32 0xf6457082e115a5))) (q (q (w 0xdec5008bb908ba 0x1dbc63d8927061e 0x186448e8a631202 0x6d60da88ed0c3e) (w 0x396a30cc92714b1 0x1ec499461f826e 0x298e2a48e4c94b3 0x6da63dc30d08bd)) (q (w 0x10ca704c5310b86 0x5dc4804e1187fa 0x5de0f681f31096 0x17442f985651229) (w 0x119423487090b36 0xe7c2a3808b08ce 0x5dc70485bf036e 0x23b40da88d7062e)))) (q (q (q (w 0x17d438d859a82ef 0x141c2848756836f 0x18642a38144873f 0x25dc199839f01b2) (w 0x27b415f84e7074a 0x2452704c9271342 0x212c0fc81991bf6 0x24b41e1833301c6)) (q (w 0x382a0ccc3171c12 0x212c2a381f90e4a 0x3640718561028a 0x24b439d83a50666) (w 0x249c0cc89310e16 0x22220ccc709062e 0x1c9648083b512da 0x15b20ccc4690332))) (q (q (w 0x305420789010e86 0x24542fc89311112 0x18b431181bd1352 0x37e439241998332) (w 0x11a40bb886b0332 0x66647681b511ae 0x25ec68e87630c55 0x24c407185fb1096)) (q (w 0x18641e1870b0666 0x16f42d785bb125a 0x5dc43584690332 0x6d446b88ed062e) (w 0x66624884aa82ef 0x6d618b83fd06a1 0x3cc230456d8242 0x25ee1db83308e4b))))))) (q (q (q (q (q (q (w 0x1c9268ec54d13b9 0x2144974df98206 0x2bfc37d8e14925f 0x247430c89770d5e) (w 0x2e4c2e385b50d2e 0x249c38a89b913ca 0x75c73786109bf7 0x24c42ce85cb10d6)) (q (w 0x37ee0bb89191bf6 0x1acc704c5210da5 0x186469d82a11c17 0x1c5c38c86970d2a) (w 0x249c6fd873b0e7e 0x385628486cc9bf7 0x389646b809910d5 0x37ec1d283d907be))) (q (q (w 0x2404476892d194e 0x1cac6e88614994f 0x174444487090396 0x108c3588bf10ea6) (w 0x1bf4493829905fa 0xf2c7124dd19262 0x249c1d28dd115c2 0x24646fa89151202)) (q (w 0x37464768ca702ee 0x1cb430885d11c41 0x37d448a85a903ae 0x37ee47681771232) (w 0x172406c89871971 0x72c08c861902a2 0x22c44485fd0bfe 0x24c40bb891911da)))) (q (q (q (w 0x1cb46ba88d6930f 0x222408c8bf508d2 0x1bf46fd886b130e 0x329c6fa89151262) (w 0x1f1a65ccdd111da 0x3b41e287c78f26 0x4640a88bf508d2 0x2fc415188890396)) (q (w 0x14493886b130e 0x24c437e8901001e 0x3ac6e88df5122a 0x23b40bb89191972) (w 0x2fd46768728800b 0xc2430b85170232 0x249c30885d117e2 0x24646fa89150dfa))) (q (q (w 0x24044768ca702ee 0x140eb85a91112 0x329c0bb89191262 0x5dc48c8ca71cf6) (w 0x39ec498400591da 0x240465380050eca 0x160bb891911da 0x35b418a8cbd1361)) (q (w 0x23b40a4888907f6 0x246400281e3085e 0x19a411f400f82ee 0x22fc11087ad123a) (w 0xa9c13283470f66 0x324c05d8155074a 0x35b457e831d086e 0x35c088888907f6))))) (q (q (q (q (w 0x31540078461064a 0x22c0058925114a 0x246400281e311da 0x6a005c54502ee) (w 0x156c5338d2d0b12 0x24843808c850496 0x249c110891d0cd2 0x3934743400f8a8a)) (q (w 0x2464476800f117e 0x3e005854502ee 0x89c5eb84970961 0x246447688bf1d0e) (w 0x393a075c00b02ee 0x44402e80eb0442 0x3c06c8e0702ae 0x5dc48c800503c6))) (q (q (w 0x2a6c2cd400f8a8a 0x185430c859d0ba2 0x12cc28b85210c2e 0x22c24b8073147a) (w 0x78c2a281771232 0x2c0bb8919000a 0x1b9c2e88e5881d7 0x3a1c23d8a9d1d12)) (q (w 0x23b400780eb117e 0x5dc48c800503c6 0x3722005c00b0a8a 0x2c70d400f88f6) (w 0x23b4002868d11da 0x133c03884b0800b 0x3ae23d84aa8017 0x1b32132c48f0a42)))) (q (q (q (w 0x1c9472643c58d66 0x12d437984930056 0x11ec31f86470956 0x1c9624884b28d1b) (w 0x19a445f8921010a 0x261e002884b0cde 0x1a36290868f0d19 0x148434689871239)) (q (w 0x10d2346c0051096 0x1a3430c498783ba 0x12b2346c5c70b6a 0x4cc23049b18a0e) (w 0x1e344804a9b826e 0x385c3ad876507e2 0x140bb89190ba2 0x1bec31a8709062e))) (q (q (w 0x24c433489210d52 0x1e3647684690e16 0x21ac3b285c91595 0x222468681c51202) (w 0x1e34308860f0a2e 0x18d433489210d52 0x16740bb8919124e 0x23b4234870b1262)) (q (w 0x1b4a3c6c68d125a 0x172418986190d5e 0x21ac41587650b6e 0x34340e281cf1202) (w 0x184430785171112 0x2bf62ce81771232 0x15e454d81031525 0x174473e85450dfa)))))) (q (q (q (q (q (w 0x24c4002884b15fa 0x24b447684690e16 0x11a63c6891d0d1a 0xdf44448d0d1201) (w 0x212c0bb891902da 0x1c4230468d800a 0x2e8c346802d0f1b 0x184448a81bd0742)) (q (w 0x22c23384650aca 0x212c08281771232 0x279c2304177800a 0x15141d089ad1536) (w 0x1744002884b0116 0x235c4768e7d02ee 0x1b42045c59d08d2 0x22c2ad4177873e))) (q (q (w 0x291423044698a8a 0x11a408180f31536 0x162a280051096 0x11a6490847b1c8d) (w 0x151400287010ab2 0x164768e7d0116 0x3762045c1051455 0x2d44005468d88f6)) (q (w 0x144938ce90c32 0x2140b0886c8017 0x35a0b0c13913ba 0x1654230832901e6) (w 0x2c2a585791a0e 0x2a7c00281390e0a 0x15340b08e4c8017 0x2c03884610652)))) (q (q (q (w 0x152c2bc400b800a 0xde433688be82c3 0x1ec25884951242 0x40c0b44619800a) (w 0x2c03d861911db 0x2a52005c0050272 0x18fa30cc7050272 0xac23049278de6)) (q (w 0x1bd4194804b0c86 0x279e002836706c6 0x18fa522c32906d1 0x2a4e37986431c96) (w 0x248254dc5350969 0x82c32186310cda 0x36443583b50672 0xde445f855d01fe))) (q (q (w 0xddc480837311ae 0x246c3974afd800a 0x16742de85bf125a 0x2fd62ee888897af) (w 0x15842b28bd71232 0x2a4c31f81030d06 0x240446b8afd0de6 0x11941bb837306f2)) (q (w 0x2c48a800508ce 0x11945fa856495fb 0x2c48a8bd788ce 0xed421a4bf59232) (w 0x15940d8810511ae 0x2224480886b0ad2 0x5a40de81f903da 0x119c2328e2f02d6))))) (q (q (q (q (w 0x2fd4005891515fa 0x21ac2df89ec8363 0xe941db83b5125a 0xfc444481ad086a) (w 0x6b600286ff13ce 0x6b449885ed1111 0x11942b2856917ea 0x2bf4233800b122a)) (q (w 0xbc4415400b8362 0x6f40fb8439117e 0xd140b383a50442 0x235c19081050686) (w 0x2fd457e80050016 0x2dfc079878c8017 0x2c48081f902ce 0x2e0d88bf515fa))) (q (q (w 0x124098807b08c1 0x2e00281b10016 0x298a0d6c2490509 0x1c40b541b181e6) (w 0x1da45064461826a 0x20ae382836c8f1b 0x1cda4f3c3771b6d 0x2bf638a868f0eba)) (q (w 0x146838df90ab9 0x2f5e5eb89150a8a 0x22fa5fac42106c5 0x19a433789210492) (w 0x21425a4ca7800a 0x22fc676c5351973 0x2464005891d0cde 0x1bdc1b3400b97ae)))) (q (q (q (w 0x34362de855897af 0x35d62de875f1341 0x5a26e8c24906d1 0x15926ecc02d006a) (w 0x37d623384650bba 0x30526fcc3150665 0x17b42b24c158386 0x385e0828c989bf7)) (q (w 0x22fc37a8a4b0cc5 0x19a433783691242 0x11ec23e891d194e 0x11a2653c00b000a) (w 0x2c0028ca70e06 0x22fc3378e2288d3 0x2c002846906f2 0x11a423e8aac88d3))) (q (q (w 0xd12005c00b000a 0x5a2234c22101e2 0x17ec671492f925e 0x338e15d822a994f) (w 0x5e62a7817901ad 0xd0a70dc63113a9 0x8845594e2186e2 0x1f41424e2386e2)) (q (w 0x389e1db84349c4b 0x1d8c26385251ac1 0x38a64cb83529ac3 0x15dc2bc849f1ab9) (w 0x24c0d14d5d8e02 0xc8c1a04e2f8b86 0xbdc4fe4e398442 0x1ab417c86cc93fb)))))))) (q (q (q (q (q (q (q (w 0xa1a721c73f1576 0xd92725c24505f2 0x1342504e4f8e06 0x395625584b50a1a) (w 0x131272dc6fb0cb9 0x333272ec4e10b02 0x1c0c55e4ccd8e02 0x1aa437d8664957b)) (q (w 0x101c2068a129cbf 0x39c601b822a9cdf 0xa12739c63f0572 0x2f9273cc28905aa) (w 0x7444104e7b8c62 0x78c5524e7d83ca 0xa8455d8d0a954b 0x6c00e884c9a17))) (q (q (w 0x1e0a740c859002e 0x6a741c54901f2 0x365a742c51f0a56 0x265c1a84d9794a2) (w 0xe4c1504e878242 0x3a2639d8737057e 0xcca745c1bf1c05 0x152c6c2491f923e)) (q (w 0x1c2c5434d858dfa 0x3a3e0e786149d1b 0x85a748c5bb13c5 0x1dfc3d4812d18c6) (w 0x1cba749c7bb0f6e 0x3a561e08331055a 0x4b41a980470ad1 0x3a6627b848c9d2f)))) (q (q (q (w 0x3a6e1fe85db14f1 0x3a76101820712f5 0x4e443f89851141 0x3a7674e889e9d3f) (w 0x3a862f6840314f1 0x19a444e8e231159 0x31c3fa4ea38cda 0x3e43fa4ea58686)) (q (w 0x2bae3198aea9d4f 0x15ea754c41f1b01 0x43460e4eab8272 0x285609e8a14983b) (w 0x1fd2752cc3d1d49 0x3a8a756c1350262 0x3a8e38188af020a 0xdc41908c1d1d59))) (q (q (w 0xdc41908b6e9d5b 0xa8420d8bba9d5f 0x22cc7578219179e 0x3a8c756836b178a) (w 0x4043fa4eaf86e2 0xda41238eaf01e2 0xdc41908ea31d5a 0x3ab660e87f49d47)) (q (w 0xc841b4824701f2 0xa41424eaf86e2 0x3a8445b4eb1843e 0x8646f08a511146) (w 0xa14143887f067e 0x1fd409e80491152 0xdc4459835f1d62 0x3ab26f0c0c70222))))) (q (q (q (q (w 0x31c6f0836500aa 0x37861b883211d5e 0x884757c6691159 0x1fd402482851d67) (w 0xdc406383611d62 0x3ad66f08703115e 0x37843818eb3115d 0x2b8420f8a4e9d6f)) (q (w 0xc844598eb70682 0xa2275bceb506e2 0x10e40ab82e500ba 0x22cc1e7886103aa) (w 0x228c751884101b2 0xc841a083a51d6e 0xb5c1404eb786e2 0x3adc12083631d73))) (q (q (w 0x3a8275aceb506e2 0x3acc75a4ea18236 0x37866f08703115e 0x1541248aeb0281) (w 0x10d41f88a2d06ca 0xdc419083a513ee 0x7242b18de11c46 0x21fc75088b70dfe)) (q (w 0x5024fbcea31082 0xd0a575c247019e 0x37841b8832113ee 0x3a8445b86ff1af6) (w 0x21041b8832110fe 0x87c14049f79d46 0xd9409d82d70fea 0xdc450a8241178a)))) (q (q (q (w 0x3ab26bdc3210e0a 0x1c141b88a150276 0x3a8e4fb88a90642 0x3ab61b883211839) (w 0x35c1cd8ae30541 0xdac75687f50a9a 0x1c1450a8d7b1d46 0xc8445989f71152)) (q (w 0xd0a1cdcde106e2 0xdc419088b315c2 0x27de1cd88a31bc2 0x9047278eaf115d) (w 0xe6c45189f7083e 0xc841b88de11c46 0x27de29a86ce8737 0x22b25afc24f16bd))) (q (q (w 0x19b44574d7b8cde 0x388e336889c9bc3 0x1ab45af4ea38736 0x22bc381866f115a) (w 0x3a8e1cd889d1d46 0x22b45d8c4951761 0x1f6c4074eb38cde 0x27564ea88b49d6b)) (q (w 0x11dc2a68ac30039 0x1a3c320863f198a 0x14f42e885749587 0x22d438586e30e8e) (w 0x22dc35086ab1586 0x125465b82530cba 0x82445982071d66 0x19bc45686310e06)))))) (q (q (q (q (q (w 0x2b7a561c66d115e 0x3774759c63f0b3a 0x1c2c371853d08f6 0x82410386a9116e) (w 0x1c7c00e4eb78c62 0x89c34887f50542 0x11ec54e863f0452 0x197c1298ea31166)) (q (w 0x22b4318865d0922 0x19b445787030cde 0x21fa751c39b113a 0x1d8c4558ebb8bba) (w 0x1c2c2e888b7131a 0x1be429e86e30aca 0x3adc32e84871d46 0x18c43818209040e))) (q (q (w 0x2b0c454866d115e 0xe6c44e866f115a 0x22b431889d50642 0x227433688af0cde) (w 0x7dc05f439b8736 0x277c2b341f78a76 0x277e033815693ab 0x371a561c0170fe9)) (q (w 0xd12751c2210d1e 0x4ac43f4eb78dee 0x6c00e87f49d7b 0x17446424ebf802e) (w 0x3b0e29e81449d83 0x2ba2762c12106a5 0x15147264ec7844e 0x1aa437d8afe9d93)))) (q (q (q (w 0x3b361fd887e9d97 0xa0265ac6311969 0x17443ab4ecf8432 0x2b0e00d8ac29da3) (w 0x3b12769c1f908b9 0x1d1a76ac207040a 0x37c276bc70b0bb6 0x3b361cd88a11d9a)) (q (w 0x348276cc5110035 0x37c44504d21848a 0x21fa76ec39b1db7 0x22dc76e8edf881e) (w 0x3b761cd88a10d52 0x197437a8ea51999 0x29946908ae11dba 0x125438088b3061e))) (q (q (w 0x3a9676688a306f6 0x198c6a880551999 0x3a9424a839b0e02 0x3b743188d7a9dbb) (w 0xd4a6bdcea5113a 0x3a9610382051d7a 0x35ec454839b1142 0x2f662a48bd88737)) (q (w 0x35ee3b286a915a5 0x3af61bd83c91c71 0x1fd276ec1d302ad 0x12c6068ba11736) (w 0x3af44fe82810512 0x3b34451837b1166 0xa47534b9b8442 0xa24140804b1736))))) (q (q (q (q (w 0xdec1108ebd13fa 0x388c76688a31166 0x2daa5cdc39b115e 0x36f45dc8ae112ee) (w 0x22bc5cd8eae96d7 0xf0c430439b8736 0x81c06c80ff066e 0xcde1cd889f0406)) (q (w 0x22745cdc3811655 0x228c43081eb0cde 0xe6c44f83b70786 0x39344568331066e) (w 0xe6c44f8203040e 0x108453a4337866e 0x2ee603c816c94eb 0x824371853d066d))) (q (q (w 0xe6c74e4337840e 0x3a7600d87f49b7b 0x22cc2e485b71d7d 0x3abe0a5856a9d4f) (w 0x22bc44e82491a59 0x22da766c6690cde 0x1b3c3b286a11dae 0x19b444e830f0daa)) (q (w 0x11ec31f8631115e 0x1ca43418ecd115a 0x16fc75388ab0a42 0x1b8c29e855b0b3a) (w 0x3646de88a30412 0x81c19a80e310c2 0x21041cd889f0406 0x11ec2af4ecd866e)))) (q (q (q (w 0x156c23d8eb29dc3 0x1c0c4578669115a 0xcd406c8ecd0dce 0x227c371853d0406) (w 0x3b3610382090736 0x11ec77086311d65 0x19b433788af115a 0x3b3476288a09d67)) (q (w 0x81c10283371082 0x18ec7538b32866f 0x305c36986830a42 0x22b433488af0d52) (w 0x2cce10482031c9a 0x2cca753c1cb1c7d 0x1c2c45b830f0eca 0x81c19883c310c2))) (q (q (w 0x228c1cd889f0406 0x1abc7044b339b7a 0x1a441118e9c9c13 0x22bc33488ad153a) (w 0x22cc36986d50d52 0x38242a485470de6 0x3a742968ac29d3b 0x22cc18787651c12)) (q (w 0xcd2561c5490a8e 0x228c5618b3301b2 0x227c10182071b7a 0x2b0e38588b70736) (w 0x18fc349876519dd 0x1bec354847b0c62 0x19b433788af115a 0x2b0c44e8dbd1146))))))) (q (q (q (q (q (q (w 0x1c2c45b87091166 0x2cce10d82889587 0x27f43fa82a100f2 0xca419382470482) (w 0x10844598a2d06c6 0xcde5618336945b 0x22ac43f8db110c1 0xd92561c1f903d6)) (q (w 0x81c19a4cef864e 0x3a761cd889f0406 0xed439d85cb10c1 0x121c55a4ec5874a) (w 0xe6c762889e9d9b 0x3b8e3588bde9d8b 0x512772c08502c9 0x3b9e2de849d893a))) (q (q (w 0x3b1443086ef1ce9 0x227c19b88b5076a 0x1f1c0744ee98736 0xa340068003078e) (w 0x3aec30847c78526 0x3ba43e3818d0312 0xcc419a83371082 0xe6c44f8203040e)) (q (w 0x3ba6283862c9d77 0x228c00d81f90306 0x218468683b509d6 0x3cc37787170fea) (w 0x2e2c39d810301fe 0x227c45983a51dce 0x22ac19885bd0736 0x22d410182071d76)))) (q (q (q (w 0x21041cd889f066e 0xcdc3b488b48307 0x176c3084ebb8306 0x6340c488b71dcf) (w 0x22d445187c70ec2 0x1c44371418d866e 0x1f1e10482070a7e 0x4be218812f14f1)) (q (w 0x3400486151b8a 0x136c2d644318bb6 0x18440e8812e9dd7 0x176c3e384311dd6) (w 0x1e6c3fe875d116e 0xed407487910f32 0x22ac74e8331031a 0x81c75281831d76))) (q (q (w 0x80c00680090006 0xe6c44f8337116a 0x176c0f186108007 0xcdc76188b48013) (w 0x1c243b48ec4801b 0x22d4104800d0dc6 0x80c19880d9066e 0xe6c44f8e9d040e)) (q (w 0xc00488ab001b 0x16f43b68a02825f 0x21820c1c337116a 0x46c0c181f31d16) (w 0xc1cd889f10fe 0x1f3420989788307 0x72c0a587c50ace 0x3b541988611078e))))) (q (q (q (q (w 0x22ac2ed8e9d01c6 0x81c09788a30306 0xa4c147828d0406 0xc1cd889f066e) (w 0x52c2098a78825f 0x1fbc77586150396 0xf1c3e287cb0f9a 0xcdc149828f051a)) (q (w 0xe6c44f80e30bb6 0x13dc36c8ab4831b 0x1fdc3da828d997e 0x78c30a8eeb09b6) (w 0x1f1c76a8331031a 0x81c2ed8e9d01c6 0xcdc45888a50406 0x4bc001839b113e))) (q (q (w 0x6363818b5e825f 0x22ac0c1800d1145 0x145c30a400d825e 0x21842e58e34825f) (w 0xcd419880e3074a 0xc00688b70e2a 0xcdc45a8203040e 0x1fd2001c39b113e)) (q (w 0x39ac03c815b148a 0xc3c3818249050e 0x36451c8860801b 0xa3e1c08bb88307) (w 0x12c2149c8b31d7d 0x347219bc47f00f6 0x152c76c44318266 0x2e544ee8577147a)))) (q (q (q (w 0xcdc21887f5026e 0x1c0431884950cba 0xcde00188a91166 0x44409c83531141) (w 0xc4548207040a 0x1b5428486b88f33 0x106c15086970d9a 0x2f7a3cdc8b3083e)) (q (w 0x1e6c22b83630482 0xddc459830f145a 0x22b23cdc8af1c46 0x227419bc66f066e) (w 0xddc6d0879b001a 0x142c00e400d9166 0x16d43fa8d5d0af6 0x1e42a2855b14ce))) (q (q (w 0x281406c816900de 0x1c0419b889d0702 0xe6c44f82031166 0x3445080031152) (w 0xe0406c8e40866f 0xe6c44f8203140a 0x22bc711800d1142 0x39fc430400d866e)) (q (w 0x80c1038331076a 0xe6c44f80031152 0x363cc800d1146 0x1b5435984e30525) (w 0xdc11582f90d9a 0xf9c55d86410c7e 0x367c50686ed0e2e 0xa4e1cd88b30d1e)))))) (q (q (q (q (q (w 0x80c10383a50661 0xa4a19bc39b113e 0x11cc31d42938b96 0x3a7406c85450abe) (w 0xc45482090406 0x22b419b873f0d06 0x1b52149c5cb0526 0x3a7219bc6950a62)) (q (w 0x2104149886101c6 0x361cd889f001a 0xa4e06c85450289 0x22d2239c3df1485) (w 0x1e6e6de800d801a 0xcc41e1817d10c1 0x227c00682070406 0xdd476d417d8736))) (q (q (w 0xc3c22d845f07e2 0x3aca3e2c79b1146 0x1c2c10486e30a7a 0xdd468c47c7840e) (w 0x1dd42f088a112e2 0x1f1c44e830f10fe 0xe943cd88a3040a 0x5f445582030662)) (q (w 0xe6c44f86e30a7a 0x81c006870b0412 0x19b44ee88ae8f8f 0x2b0c74f87c5113a) (w 0x5f445587c71082 0xcc474e83a501b2 0x81c38586e30a7a 0xc45482090406)))) (q (q (q (w 0x228c006839b113e 0x378444e417d8f36 0xe9422d87c51b4e 0x81c6f8833107e2) (w 0xe6c44f82031166 0x5f445b879b1146 0xd9c1938d3a8413 0xddc210813908ba)) (q (w 0x228c45982091142 0x5f445b86fd0f36 0xcc2104c0031152 0x8240f588610786) (w 0xe6c44f8203040e 0x8263cd88a3001a 0x15143348e4d1159 0x1aa44578e9d01b2))) (q (q (w 0x5f445b86fd0ea6 0x22823e2c0031152 0x814210887f19ba 0x3acc44e47c7840e) (w 0xcc41d2845706ea 0x3a7466e80d91142 0x341018207040a 0x34ec43f839b113e)) (q (w 0x1f1437787090e3a 0x22dc10488410f8e 0x1e6c45188b302fa 0x2a0c03e87f4801b) (w 0x22bc66682490276 0x393468388ad0cd2 0xc454854506ea 0x37c20bece9d01b2))))) (q (q (q (q (w 0x5f60be88a11dbe 0x2a5c45083791c81 0x228c10382050f32 0x28e445a420582fa) (w 0x38c43085451b7a 0x22a406c82051082 0x227c0be88a30006 0x228a0bece9d0736)) (q (w 0x81645a8dbd0eca 0x60a104c07911d9 0x81c1988335076a 0x15141cd889f0406) (w 0x1d8445180031152 0x8140be88b7001a 0x360be88b7001a 0x22b474e854515f5))) (q (q (w 0x22a4006889d0cde 0x2c42540038006 0x363b08e508017 0x11ca0bec75d1d95) (w 0xdc460f41838ed6 0x8163b18c268407 0x37a2103c6fb1871 0x1c1450a439b8e0a)) (q (w 0x1e660f88e2e88e7 0x11a23cdc6731cb9 0x1c54605446986fe 0x1f1e0e68cda8f8b) (w 0x27023e5c4d31ac1 0xdbc5da47cd9962 0x21063b188ee8feb 0x30aa425c013180d)))) (q (q (w 0x1bec6894861820a 0x22763b28b6a90ff 0x376a44fc76519cd 0x1d946e748a18dfe) (w 0x1af63b086bc9147 0x181a452cae31bbd 0x1992301c60309a2 0x11a2303c6610dce)) (q (w 0x1cc4254469864a 0x1996266887e8cc3 0x212e336866f129d 0x21fe41986691069) (w 0x2812454c0c7169d 0x13b40d248ab8422 0x1a589d2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(2,1491011),(4,4685909894469454929945),(5,548888),(6,1148557008569901229),(7,15839584485),(8,163423802475829895813851561988),(11,1053962173398220933),(13,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(40,13825794191),(69,120960708944025),(75,1067447680156934276),(76,270246217769000985),(77,292768064666329113),(79,38884340957047103400135936313234882695),(82,1144052860663341242),(85,9445746397715132317841),(86,562980193548083220),(93,292766964819157017),(105,1108003719927685270),(106,1153051260939149481),(117,15369633990),(151,114905475432480),(161,15369732244),(162,139103322128532),(176,1108007568822427798),(187,77380661366800326631866544),(188,8080475631340185878675),(190,140204712976574),(193,139101979811997),(198,1071983720276615343),(199,562979093835128857),(200,1153061709118496990),(201,125908846813337),(202,292768064666312729),(203,127006747459719),(204,127007553347780),(210,7564052382712339865754),(214,8523224525001905701000),(216,15369183379),(218,571992890495377430),(219,9408852908469007302810),(251,8301827550826086908040),(257,824258248953725061),(258,140202833838287),(259,1148544913740587177),(260,828755250437603461),(267,10773348923201055662084),(274,828761848849604741),(287,10847144907794660253702),(306,15369691343),(307,130857387704535),(326,4685909891720273322016),(327,7121204408760111628421),(329,139103322169365),(331,14794766160564486242338),(357,15504023716),(387,633896029395852146904256479377),(405,9335160511064274591891),(411,1153060607928934576),(433,855785096552431766),(437,9076653869361651949718),(455,74357719596934550607175845),(461,118210789040263),(462,4746655843864697994391114873102486),(463,1153061706366836926),(464,968373436022988947),(472,68725651234845),(482,1153051260871901359),(485,1053948428361777309),(487,1053946228801650845),(501,9298023808193998979227),(532,633902378470275642222282490038),(536,127008022667411),(551,77078356106882334946943136),(560,828762947488784519),(561,15839568036),(564,1031423831812808851),(565,108311694327940),(566,109411205955716),(567,116008275722372),(568,124804368744580),(569,7932928714643804070023),(582,1468229558850871302),(590,9445872500154838778004),(592,1035945575865442438),(604,9445881522747591794845),(607,5839020054),(610,15053020595190753755202),(612,112709740839044),(615,113809252466820),(618,120406322233476),(620,70730683699002957085638806),(632,15089733908562725355524),(673,1801489334743490578),(694,4685864843627626668057),(699,122060220711062),(702,123709488226454),(715,14765162643),(747,436899747496984607),(757,122407650373614628820762655),(769,139653010940118),(771,130857387475110),(780,122060220588185),(783,999917328669024391),(793,15436906723),(812,131404995559591),(816,8523422683936004055175),(818,140203236368577),(836,1639378441399468108),(837,1639370194458083372),(838,15369732311),(847,1135037413527748780),(851,1648378493358686254),(860,1144045712428351662),(862,77078356160948071067795640),(912,1144045712428294318),(914,127007553347720),(929,279253417023758361),(939,1153061708313116862),(940,963869838073323654),(953,14351864145614343290884),(954,571987391796207641),(955,14499438098204019703812),(956,14647012050793696116740),(957,9445602263833815408807),(958,14352044302795457003554),(959,14942159955973048942596),(960,1148548762367180966),(961,7748447747163028619411),(964,139102650605716),(965,3285261),(966,1139536614907412668),(967,1153061707440578750),(969,3252501),(970,572010485097168925),(971,3318037),(972,8301958157414907936913),(973,15053034108739421585474),(974,118476722705714804257079302),(976,3318043),(977,3350817),(979,3219749),(980,3252517),(983,3252519),(985,14499618255385133416482),(986,14352044320389790793794),(987,14610298719827390726178),(988,14499618272979467206722),(989,14905446625006743552034),(990,15089914065743839068194),(993,3285297),(994,77078282130749907755303060),(995,35737282273297),(997,1148556458747240655),(998,8117432152838212714560),(1001,120897230824728158263427102),(1003,3350847),(1004,129202415255684),(1005,3252551),(1006,3318087),(1008,14794766178158820032578),(1009,14942340130748496445506),(1010,14610298737421724516418),(1011,1787978535861379090),(1012,3252585),(1013,3318097),(1014,32039854998555396720312336),(1015,3318109),(1017,3318111),(1018,9445786914167249608864),(1021,80273342496875),(1024,756685010740740136),(1025,1026900988382969956),(1026,864771401797632064),(1029,8523702366),(1032,1134987379439861884),(1035,1143994578694602878),(1036,963850593599782998),(1037,819735405523927094),(1045,7932955736241568268438),(1046,657604719426961424),(1056,140204712927380),(1061,15436906537),(1062,684627416702812184),(1072,990891434092576900),(1078,569517405582540486678446145689),(1087,126459139194896),(1093,80273342496798),(1102,9408893426019897614496),(1103,9408979016953410085045),(1104,633902377769191260138937663660),(1105,77078356160948071067746485),(1106,8117396154281387950228),(1107,1035908187637710950),(1108,1108003719121903763),(1109,454893802491289620),(1120,1008886589873487968),(1132,810728206269186100),(1142,828746454143139973),(1153,127008693756039),(1163,139103321620614),(1165,1134992872366907445),(1167,17613609731752801004877582749682155524),(1169,17613609731752801004877586598912491526),(1171,129757741736132),(1172,15369633928),(1173,15369773192),(1175,68915560935102387431063700),(1177,125909181988997),(1205,292766964819165215),(1206,292766964819157021),(1207,6936804533563372576901),(1208,69827377741886),(1209,572025878461472799),(1210,6383316631413488566420),(1211,1148546560793501868),(1212,69825297276990),(1213,562985691106394148),(1214,436896997308620825),(1215,7121289988699581522068),(1216,869294245831483545),(1217,1148536116574019782),(1218,572025878662799391),(1219,436884902144081949),(1220,1416241616446957777358985134688689933623803908),(1221,130857387319462),(1222,1153061708313116883),(1223,102265051635861),(1224,66498963579883003948712076),(1225,67624126308374),(1226,572008833413799961),(1227,51682885394454),(1228,16846127252),(1229,1153060608667254932),(1230,34088551882774),(1231,391847256133115935),(1232,1153061709319864540),(1233,1148539965200285846),(1234,69827377725500),(1235,6936791021115222950025),(1236,5839020087),(1237,14094073989),(1238,14094344325),(1239,16845807749),(1240,1004416529646256264),(1241,292764215905853465),(1242,1067452076055625780),(1243,833265447134036008),(1244,1148557007965921468),(1245,120960373399705),(1246,77379369779402714337017896),(1247,77380661434345523942031424),(1249,274854729019115366590001463342),(1250,869283249036984350),(1251,140752589668572),(1252,1153061709319733436),(1253,1148557007965921461),(1254,9408852909568585900192),(1255,7932847631706153353351),(1256,77378373466070448683270174),(1257,139103590695108),(1258,572017632124526614),(1259,833250047998476328),(1260,833201119059836952),(1261,1108012517094514854),(1262,127008023134358),(1263,184665178586120209),(1264,833265441161150488),(1265,14765670605),(1266,1153061709319864508),(1267,9335106449724992127129),(1268,572025878461554743),(1269,77378373727307269114462368),(1270,1148557008301686972),(1271,125359358795872),(1272,869283249036443676),(1273,725163656941387804),(1274,55616233081574212350754844),(1275,130857723240624),(1276,84122639171612),(1277,1112492474403037332),(1278,1053948428160475305),(1279,14765629588),(1280,9445602263833614033056),(1281,140752589652128),(1282,30240126828564),(1283,787363113913812898912548536350),(1284,756688860037414952),(1285,819739254820618292),(1286,1153060608197492924),(1287,833250047998459944),(1288,1143998427991883828),(1289,2150158270771006118241827568320546),(1291,846777897163399315),(1292,103366442524819),(1293,109413554888838),(1294,9445602264933595545769),(1295,118210855846020),(1296,6936804533563641110676),(1297,1153061708178522287),(1298,9445872513898734166197),(1299,1153060609606778941),(1300,869287647956377735),(1301,14765711508),(1303,7342632896587577229447),(1304,572008835561603134),(1305,7010591510957722353799),(1306,9445872513898734067869),(1307,77380587561800835915980974),(1308,139102315061396),(1309,833250047327371304),(1310,13758939272),(1311,1053947328648847525),(1312,833250050884157480),(1314,9076626847212990808211),(1315,13758603411),(1316,572010484829126688),(1317,69822808715649119333564548),(1318,1071983718196240553),(1319,7010591510958125162646),(1320,1148546560659218604),(1321,120959433859220),(1322,7895931627206777421888),(1323,869295894495002760),(1324,125909182128261),(1325,69825498669118),(1326,950360688727212182),(1327,1153060608801546416),(1328,9408668240540568174742),(1329,15369142419),(1330,1040432680804884615),(1331,14094540948),(1332,9298167939327006572692),(1333,1071980420332527792),(1334,1153052360450875589),(1335,77379886544987041975279776),(1336,9224371956933029240979),(1337,869294245496037512),(1338,77380661164109754487087264),(1339,1153060606787821737),(1340,572008835561537558),(1341,869294244422164616),(1342,689133764974657566),(1343,7932928714643804045462),(1344,9371635123209427206198),(1345,869295894495019144),(1346,77380587377133459179020441),(1347,563017030140600349),(1348,563017030140657693),(1349,9076816019291618558130),(1350,13758603412),(1351,13154000905),(1352,828750302635278481),(1353,8449559153044570308740),(1354,135254830145686),(1355,571992890495352870),(1356,6789122481387425824901),(1357,15101100168),(1358,15369781412),(1359,13758922888),(1360,1679496),(1361,45633759518740),(1362,83569393803297),(1363,21103746043025664075431042373938323519),(1364,14094467165),(1365,9445881522749001547998),(1366,887309742174822532),(1367,1139539361270243502),(1368,32989040255012),(1369,828762948898160788),(1370,572010484829143110),(1371,1139536614974398660),(1372,34088551882790),(1373,1139539361270186141),(1374,9224412492627606724791),(1375,1053942930132549804),(1376,571992890495377446),(1378,77379886400858658685845661),(1379,9445804942310728138925),(1380,140753461969069),(1381,77380550686334786272362700),(1382,140204578291884),(1383,436896994691325960),(1384,114905475416096),(1385,77380550686334786272100524),(1386,184665178586136593),(1387,2576168109073645555588336466624546),(1388,391848905400533023),(1389,846777897297813668),(1390,8634116660276118233255),(1391,130300517498972),(1392,1053948428361834670),(1393,828761849185280148),(1394,1148524020133961878),(1395,572008834085085206),(1396,1139536614974136484),(1397,64684283618913795192324247),(1398,864776896871931929),(1399,69825297104947),(1400,83019436843078),(1401,9076766467043145515040),(1402,247720521641435143),(1403,9224227824150620070042),(1404,81915763957782),(1406,140204712960220),(1407,9445881522749001547966),(1408,819702964561322007),(1409,30240126844950),(1410,13960323208),(1411,391851654179504150),(1412,125909249327237),(1413,238708374114467845),(1414,68725651243059),(1415,563000534983155732),(1416,9076653869361651695667),(1417,864744459064320025),(1418,125908846542981),(1419,120960373522453),(1420,9371909852130196578344),(1421,1126035161940942995),(1422,8523260544995784310824),(1423,6789122479188067024919),(1424,7674606730971398152334),(1425,292764215905927199),(1426,436900847075713053),(1427,1108009767241474203),(1428,53199193175658590463164552),(1429,828755250907390100),(1430,292766963879641105),(1431,67626274054214),(1432,623979815286658158755778363540),(1433,6789194547778630516869),(1434,114362363879557),(1435,14430011540),(1436,562985690770677785),(1437,572024228724351007),(1438,140753461944496),(1439,633896029395861154103377002641),(1440,633902377769060657948834136209),(1441,5192923326925279062998908862267552),(1442,6715263390865646936089),(1443,139650863194285),(1444,117657945956485),(1445,9076811512392852299974),(1446,1108009218089869510),(1448,118210789040275),(1449,135254360244374),(1450,5172593872878760172899240877752468),(1451,9408965501208202059959),(1452,8412562077158187901096),(1453,9076694401758298259591),(1454,2576140873485644109582156943425570),(1456,1040455772025577638),(1457,69521019982603231002017926),(1458,828754151395762311),(1459,6789217068524942598277),(1460,572025877991710751),(1462,633896029395834131955521421469),(1463,828761849185206425),(1464,1153045214430601376),(1465,1153045214564835488),(1466,1153045214095073440),(1467,9445746396066401747101),(1468,4990042272347147856988088550359193),(1469,828750302903738501),(1470,9076870067985174544455),(1471,828750302635278469),(1472,115458654150789),(1473,1130506872912519316),(1474,77379886400860857776398496),(1475,8523251547150365376687),(1476,77378373727311667630825632),(1477,1153060608667295932),(1478,9408708773487305965734),(1479,6936804533563976507539),(1480,1108012517094375535),(1481,1153060609606852796),(1482,1108012517093875847),(1483,9445881522749001416894),(1484,115461875736729),(1485,869287647553724564),(1486,77380661366797577248817318),(1487,1022420481855627428),(1488,1022418282630906004),(1489,118210654806169),(1490,77380661420849018577494191),(1491,140753462108336),(1492,1013430327111630998),(1493,77379960255393895804166304),(1494,1148541614467629206),(1495,127008761372838),(1496,127008962699430),(1497,9445602261633180622909),(1499,8523224525002509566087),(1501,628947895979257966596365402260),(1502,5192928283519737489895976628191366),(1503,8449437547608159715461),(1504,9076874545743393079471),(1505,77380661434325732129390767),(1506,9076626847213997645974),(1507,8523251547150365401238),(1508,1148541614467727510),(1509,117659959222405),(1510,77681785940469776760602760),(1511,77077654905422054855901334),(1512,391848905400434719),(1513,633902378470221580884275290293),(1514,9408947493957793226929),(1515,9076748448252428738710),(1516,101167217836179),(1517,15101116552),(1518,15369781453),(1519,1139539361538744494),(1520,1108012517093662791),(1521,1135011022027219100),(1522,1040455772025577641),(1523,9445881518900173586611),(1524,1108016365720871110),(1525,69827377872958),(1526,127008693616775),(1527,572025877991792671),(1528,9408947491757964665004),(1529,9298194926832661831741),(1530,9408708773487305867414),(1531,77380587570812985120686244),(1532,572025877991768095),(1533,125355601207437),(1534,563003286043746333),(1535,623990997887383082222459519124),(1536,1153052361860325581),(1537,9408893443614701092999),(1538,9445872513899875238061),(1540,572004985123282975),(1542,8449437547607555735699),(1543,77077654905422054654574742),(1544,571992890830749727),(1545,756688860038086696),(1546,571992890360979485),(1547,1153061708178972848),(1548,391848905400557599),(1549,824242854582878340),(1550,828761849185247365),(1552,810733703222796349),(1553,63777626210742464689619076),(1554,1153045214564942031),(1556,116011698274436),(1558,140203236155558),(1559,6752265019837868179496),(1560,562985691240456221),(1561,6752319063033396625460),(1562,77380661335271279808610473),(1563,9076870067985174683817),(1565,77380661164109754017374368),(1566,846777897163571333),(1567,633901773084911518939671339176),(1568,119988322814686348131360772),(1569,1130538760830238870),(1570,34088551628819),(1571,34088551653395),(1572,120960373399709),(1573,9445881522747390746814),(1574,869299739899117598),(1575,869298094457921700),(1576,45633893752854),(1577,1153060607593251003),(1578,99515802632259),(1579,140202162667727),(1580,16980263117),(1581,120960373399685),(1582,1002751380351690879196421210116),(1583,981897982156210240),(1584,69822679752751),(1585,247725470047715335),(1586,1144034165945630846),(1587,7674638256169058181253),(1588,9408979023552426025150),(1589,9076667383459068944534),(1590,572024229194063903),(1591,76774722469722402436710526),(1592,279253416822431769),(1593,16912310332),(1594,2555846072693576652367855465283614),(1595,8412530502476195242009),(1596,8389484636),(1597,77378373745326615426236561),(1598,68725651243067),(1599,69827176046639),(1600,69825296998447),(1601,1148557009039663292),(1602,15503966423),(1603,106115154485405),(1604,122060220588182),(1605,1148557009711120606),(1606,1148557008100319422),(1607,1148539963723669685),(1608,9298127387684947132540),(1609,30239858483222),(1610,1153060608197230779),(1611,68725651284027),(1612,1139516820879220884),(1613,1153061707843240112),(1614,1139516820879220900),(1615,77380661164111953577566384),(1616,1157525168114368566),(1617,1382790497486574173689316830798016512346079236),(1618,13893140616),(1619,9445881522749001441487),(1620,77380587498732848476881044),(1621,69825297104955),(1622,69825297129531),(1623,141304223744064),(1624,141295700901952),(1625,130857722839185),(1626,1108016365720871127),(1627,140203236540631),(1628,114362364010649),(1629,108864805675144),(1630,103908211408928),(1631,572024229395554336),(1632,572025876515348512),(1633,120960708944029),(1634,108312969494662),(1635,562985691508899871),(1636,140204712886460),(1637,8634103167071704154212),(1638,15503909014),(1639,2029367050631890780169),(1640,7932969250889076744342),(1641,9297974246605583335548),(1642,1148544913002389673),(1643,105011884277854),(1644,118210788319255),(1646,247725469846462489),(1647,139103052218396),(1648,2988516668874395099151),(1649,810740302977540228),(1650,1153061709319471277),(1652,8634058129426028748932),(1653,1837529677708247086),(1654,123708212846745),(1655,9076653871010986516646),(1656,1026875697131692057),(1657,1148553160413692070),(1658,122105418783587037975224354),(1659,571992890025566240),(1660,1108012517094252719),(1661,140204712566957),(1662,981902380337037398),(1663,77378373745326616365891759),(1664,77378373745326066475860143),(1665,125358687567913),(1666,9408947493957323702462),(1667,118211594346631),(1668,172881056573550245101896349177195809570850),(1669,76473266007791356970631325),(1670,139103322128580),(1671,16846127300),(1672,1819515279198765102),(1674,131400163344478),(1675,9445872513900009193649),(1677,127008023117960),(1679,33551602609418087808122896),(1680,1108012515215138985),(1681,137997232881726),(1682,1153060609606516909),(1683,572010485164277791),(1684,70730204155725630730969234),(1685,119688342092277903713206338),(1686,135255434059942),(1687,14429618269),(1688,14429167637),(1689,131400163115070),(1690,121502545199136),(1691,436899746557460497),(1692,563003286043754525),(1693,128655813984433),(1694,74357461301979076122427542),(1695,105559626096665),(1696,99515802632220),(1697,4624854909797813294788254985568404),(1698,562985691710226461),(1699,14429888645),(1700,114362967720069),(1701,127008492937366),(1702,114362498031751),(1703,114362498031749),(1704,74357461319984127709347974),(1705,13288743047),(1706,13960265861),(1707,115461875736723),(1708,936857587298787463),(1709,122060220588167),(1711,69827377872990),(1713,140754603188429),(1714,8633904988345255444637),(1715,8154348193072454975652),(1716,963817602948472855),(1717,292764215704543254),(1718,292764215704543257),(1719,792726454291169289),(1720,463906499438460975),(1721,1182079702824601934319425318565267198053597188),(1722,140204713017569),(1723,126455112310824),(1724,828755251309903921),(1725,631425590996296345203831603372),(1726,1148547662855405744),(1727,292766964148076561),(1728,74355948497810652570968233),(1729,130300517253180),(1730,140202431144134),(1731,563017030878896181),(1732,119859250946199),(1733,571992890830938144),(1734,828750302635163781),(1735,1035945575395221638),(1736,1035950524204638342),(1737,995409880146944136),(1738,6198795139782940852264),(1739,77380661434355422365933740),(1740,1139548160517742812),(1741,122601385640006),(1742,139103322013844),(1743,1153060609606852828),(1745,107764287692953),(1746,6789217058628868055173),(1747,1148546563343655089),(1748,1153047412648550576),(1749,9297915703655429546024),(1750,64985961599428849659052072),(1751,9076798001593969991833),(1752,572025878662602781),(1753,7010591510958125006983),(1754,9408979023553499766974),(1755,9335106449725059424416),(1756,6789122479188067098757),(1757,950343643813716100),(1759,828750302635262087),(1760,564556275180358766082617671812),(1761,120960977502356),(1762,436896997979987999),(1763,129757876101284),(1764,129757876101316),(1765,990886487297138836),(1766,815243901531111464),(1768,74357461130824696754151574),(1769,1035923583082487959),(1770,140204712665245),(1771,127008023118020),(1772,887310291930628229),(1774,15369732306),(1777,1035925232349929606),(1778,569509848836932696514374058118),(1779,140753327890608),(1781,563003285842878496),(1782,563000535318634528),(1783,140752589668512),(1785,391858252256043033),(1786,53332152967199),(1787,1139548160517439645),(1788,98410317651988),(1789,572004986935361567),(1790,9224480049372071608498),(1791,14765670533),(1792,7268863942938726662278),(1793,238708374383042582),(1794,436878302859436054),(1795,436884899660742676),(1796,140754602811568),(1797,140751381332143),(1798,292768063391268881),(1799,1153061707239112879),(1800,571992890830938160),(1801,436900847075713049),(1802,1153051261006373040),(1803,1139516820879220889),(1804,436899747228540957),(1805,16980435173),(1806,14765236357),(1807,118211258417287),(1808,6936800029964349284500),(1810,828755251310133381),(1811,562985691710398496),(1812,423386197419933718),(1813,9445746397716004733073),(1814,9335065933273747423377),(1816,1108016365720846543),(1817,140203236540623),(1819,15301369897),(1820,8449455565305607004329),(1821,572025878327336989),(1822,9445872506202152771741),(1823,436899747228549151),(1824,828755250437603476),(1825,633901773380122498155723169949),(1826,1040449725517054102),(1827,15301664835),(1828,9445872513898734166173),(1829,1040432680737775752),(1830,15369650324),(1831,8523251547150365376678),(1833,571987392802840601),(1834,1076486769141743812),(1835,135254830145734),(1836,1108007568553951367),(1837,1148548762367180998),(1839,140203236311206),(1840,139103590695076),(1841,9076766473646993891463),(1842,15839568098),(1843,1153052360450580625),(1844,32989040254996),(1846,9482765972356923302041),(1847,21103644591356310488466181658901839906),(1848,887308094182588581),(1849,71335072983966311997833381),(1850,139102315061401),(1851,16980304077),(1852,828758550046343304),(1853,1040457421293019305),(1854,79171347292193),(1855,139102650605721),(1856,981897982155882520),(1857,99516138307731),(1858,1053966022494265479),(1859,423386197889835033),(1860,77380587633866128682901678),(1861,238707824627228694),(1862,572025878662783005),(1863,436900846270406673),(1864,15101214925),(1865,9683563503006389360224245173253147453350794641412),(1866,563000534513369133),(1867,391858251249369095),(1868,1468229559052197894),(1869,4685909891719199383574),(1872,572004985794191385),(1873,1139537714687156393),(1875,436899747228540953),(1876,74356059178275094828277929),(1877,9076766473646994022553),(1878,100617462030469),(1879,3468379737510098706453),(1880,6789217063577542893701),(1882,3006791),(1883,950360688592978068),(1884,7047484994707095077028),(1886,1031430430090764457),(1888,15503908959),(1891,1139536614974202029),(1892,15369691284),(1894,896286151345365074),(1895,6789217067426303516838),(1896,1153061708312854623),(1897,77379554359468630516039833),(1899,572025879535558743),(1902,130618134431408136),(1904,125908847050900),(1905,9408979019704940634301),(1906,761196308224721044),(1907,572010485164728352),(1908,9445746398265760932000),(1909,12839492372788973019164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728056,get4 s2728056 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728056 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3172276c2191939 0x34a2456c00301c2 0x266451a48af803a 0xcd2458c5cb0216) (w 0x1d7c55548b3842a 0x22de3b18e2a916b 0x23be34b830b0da9 0x1cfa4ccc5c510d1)) (q (w 0x14dc31644eb89d6 0x150408a85689383 0x28b60908152942b 0x1be251ac9531995) (w 0x1cfa521c7150dfe 0x159a561c69707c6 0x7cc3164afb822a 0x2d3e3b785350b7e))) (q (q (w 0x2d7e03782470509 0x17c25b5c66f11a1 0x25943dcc7b90ffe 0x286c2ad47ff9262) (w 0x49c18f8352976b 0x301e0808db89773 0x302e0828dc116dd 0x26b260fc1f902d9)) (q (w 0x309e1be8c1d0dee 0x135423585cf0abd 0x17744a04c2b8992 0x176c44d4c398bc2) (w 0x1cba61ccc39111a 0x103c53c4c5d8b52 0x9fa665c12b0bda 0x4c44604cdb8486)))) (q (q (q (w 0x113413d816c99cf 0x346604282869a27 0x344e082837d1a26 0x1bc4fe8cdb0541) (w 0xc945348c2b09ae 0xf641e483d70dee 0x4141a4834507aa 0x30aa66dcc2706fa)) (q (w 0xb7c5694c2b88de 0x152453484d70542 0xf641e484511856 0x9bc10c8221184e) (w 0x5a402a816d14f6 0xdf40828cdb04e2 0x38045d1875894f7 0x5a402a8a7b0686))) (q (q (w 0x336c1be810504e2 0x11ac0378a828eb3 0xd0c37b83250aba 0x1d64613837d020a) (w 0x1d6666d87591a26 0x29ee41081db10bd 0x29ec0e281cf103d 0x309e774862694f7)) (q (w 0x150a615c5c50e79 0xc8471045438b0e 0x336e1dd872c8b0f 0x15da689c1df1afd) (w 0x2d3268ec049009a 0x1d1a694c701092a 0x27526aec7110bc6 0x159a6b0c11b0bda))))) (q (q (q (q (w 0x1d222f2c11b0bca 0x1f7c2464d7f9326 0x36f6379855e9b43 0x46c6e0c1c902a9) (w 0x185426d86109b9f 0x2b5e0018ad689b7 0x248a5aec00316b9 0xc3b949238006)) (q (w 0x1dde00187768ee7 0x1de2278c00309e1 0xc3bf47798006 0x1eee00187ba8eff) (w 0x1eda3dec0030f79 0xc3be47b78006 0x1ece00187b28efb 0x342214bc003052d))) (q (q (w 0xc5094d098006 0x33d60018cf49427 0x42651c0031945 0xc63a40118006) (w 0x31060018c4098eb 0x39ba6b9c0031ae5 0xc48f4ddb8006 0xe0018e92923f)) (q (w 0x377e17285170da9 0x200204dc4030135 0x91c1434de181ee 0x39fc43a4de980de) (w 0x1dfc3d8823e9be3 0x23d433488f69c43 0x1f863f087f89c47 0x16243024e2b9dd6)))) (q (q (q (w 0x24dc16589389c5f 0x39463bf87ba9c6b 0x39763f682ef1425 0x100c735c1d10869) (w 0x3a4e3188c369cdf 0x3a7649b82111185 0x3a7e15e82b30d9d 0x1e1603487730f09)) (q (w 0x3a9610b877f0f55 0x7400b801b1181 0x13c42624eb39292 0x10e41f98cf49d77) (w 0x77469c4ebf886a 0x210c4f08a1c9d87 0x19ac42a4ec5885e 0x216444f817d1d8a))) (q (q (w 0x2e4c42983d90ec2 0x3b161ec87150ec2 0x20fa765c5b51d01 0xfc42108847133e) (w 0x3b660e2883e9dab 0x3b6e11d840d1571 0x1534382813b0af1 0x13ae27484ea9dbf)) (q (w 0x12b2771cee31b69 0x37fc0148ee989ca 0x2132776c47514ce 0x3bbe532828700fa) (w 0x3bc6143802b0501 0x74e0e381d310bd 0x2f12779cadd0c0d 0xddc1b34ef586e6)))))) (q (q (q (q (q (w 0x3bde37b86e90272 0x1fde3da87f70b55 0xcc419980271d49 0x1e763bb879c9d4b) (w 0x1f9277cc37115b5 0x2afa77dc5d90ba6 0x2afe1b18c0f0482 0x3bf60808373177d)) (q (w 0x374277fca510eb5 0x40c2b04dd18e06 0xa42564f0188fa 0xd42781c47d0ac2) (w 0x159a782c3170242 0x3c262f68f078236 0x2332785c2490ccd 0x3a4a786c66f061e))) (q (q (w 0x19ec7324e938e06 0x30e44b84e658cfe 0x30de3818c369e1f 0x181a788c0d91409) (w 0x38046d14f13890e 0x368e0828dbf0686 0xe3e33f867d071d 0x19f432f80590cb9)) (q (w 0x3f442c4f158cfe 0x1f943ed848c9e2f 0x5ac063816c9e33 0x25c42f38b5c9e37) (w 0x71c0aa4f1d8e92 0x3c8607987d89e3f 0x374e1b28dd306cd 0x302a3a2c74506a9)))) (q (q (q (w 0x40c60f4f23935a 0x3c9e73289529e4b 0x1d4a794c1fb0c59 0x4847144f2b8df6) (w 0x3cbe090856a9e5b 0x1ca26d0c4f11b41 0x121c5784f318e16 0x1c0c3338af186da)) (q (w 0x39947868a349e67 0x133626684d309ae 0x134e1a986e11be5 0x92424388fb0242) (w 0x24f432f865d0466 0x135e33e867f04ce 0x3c363208e710c7d 0x58a79ac5410dc5))) (q (q (w 0x49c2b340fb81f6 0x36d637d8db49e6f 0x5a279cc0f308d9 0x189279dc13301e6) (w 0x177444b4f3d8b7e 0x399433789529e7f 0x11b27a0c8cd12a7 0x2b9a01ac0350192)) (q (w 0x10e2573c5db0242 0xdcc5b74f43874a 0xdcc6054f458642 0x74444b4c0b8642) (w 0x19fc33e8c369e8f 0xff47a38436986f 0xb944b38c3711f6 0x3d04266890f1292))))) (q (q (q (q (w 0x3d26577834e9e8f 0x23941a48f1710f1 0x2ae41d281dd03c6 0x8cc1398433086e) (w 0x1d6c1c7865f07e2 0x30dc47d8f470df6 0x19fc33e86811292 0x3d04266890f05ca)) (q (w 0x41c07a87d8871f 0xe941de834910f2 0x1d6c4b183f10866 0x19f434086fb116a) (w 0xe3c266890f05ca 0x3d0413782730496 0xe9418a83408fb3 0x1f644b38e11152e))) (q (q (w 0xb94119827304de 0x1f66266890f1e82 0x31460908c511be5 0x259c49e8ccb112d) (w 0x1f6432f86fb0e02 0x21e23ecc67f0cfa 0xedc1da89631856 0x19ec3408433074a)) (q (w 0x21e6266890f05ca 0xff44b386fb0eb5 0x1a0633e868107e2 0xe3c3ec887911c9) (w 0xe3e266890f0d02 0x37fa340c5451a19 0x23ea3ecc5bd0a8a 0xe3e7a0838f186e)))) (q (q (q (w 0x1bec4b383fd1461 0x259c1fe8f4890f3 0x19f43818f0a91cb 0x19f43034a318cfe) (w 0x8cc72d88e49857 0x19f451888fb1856 0x3d04266890f0cfe 0x3c82472c38f0ba2)) (q (w 0x4440b48a318206 0x174426b88591c52 0x9cc32d8275127a 0xe3c24a84990466) (w 0x3d044728c3711f6 0x9d443c865e84eb 0x125461b893d11f6 0xe3c2e888e5090e))) (q (q (w 0x243c33f867d1e82 0xc841b24275899a 0x13363348f26871f 0xdb232dc2d31425) (w 0x10da43cc3f10222 0x16473148e583c6 0x9d4266895a91f7 0x19f433d86cd04eb)) (q (w 0x3436385872a9857 0x59a731c20b0671 0x8441984f0b81fe 0x3b4676886149e2f) (w 0x19ec33e87650d99 0x3746b94f2184ea 0x31043db4f2781ca 0x3cbe2ed8f2e9e83))))))) (q (q (q (q (q (q (w 0x225e30a85e1112d 0x145c29c883703c2 0x19ec33e82750d9e 0x1dbc4a48f2112ce) (w 0x37475d4f21921e 0x3d2e18c83309e8f 0x177e2ef86a30e8d 0x1a8e42c8f211855)) (q (w 0x135a615c77d100d 0x1dc4266895b0df6 0x19ec33e86cf0a6a 0x135e391842f04ea) (w 0x24f428b8f3f0c29 0x19b44ad8cb70d9e 0x19f430581e30ee2 0x10bc13a867f0cf6))) (q (q (w 0x135e26b88cd0e46 0x19f426b89f71291 0x1a8c42c82750cf6 0x9d433d867d0d9a) (w 0x1b3c28b889689af 0x1da44b3894903c6 0x9d433d867d0eba 0x1a8c26b86cd12c6)) (q (w 0x216413a867b0cfa 0x1a8e29b862489af 0x21663db82370ef1 0x225e38685810e51) (w 0x13c24b1c9970669 0x1caa65bc115023e 0xdaa790c70f075e 0x78c7134f3f86e2)))) (q (q (q (w 0xfc01e84d29e9b 0x1ecc3d64f4f8242 0xfdc3dd4f51847e 0x1a1c5094f538802) (w 0x2c560848b149eab 0xd527abc4a50c8d 0x264c3964f598466 0xc601881a89eb7)) (q (w 0x9d433d867d13ed 0xa9419849499292 0x79441b49f79d4a 0x252428b85390c2a) (w 0x3d7e27d8a129ebb 0x3d863db879301d1 0x19ec33e8f5d0d9d 0x19f46594f5d84ea))) (q (q (w 0x2b62659c2750cf6 0x3d8e2ee812b132e 0x1eda69bc5a51a6d 0x1e440744f6587e6) (w 0x97c1984f678ee6 0x284a12fc4331572 0x145c2564f698a32 0x28c651884d69ed7)) (q (w 0x38327b6c1eb1e15 0x1bec78a4e0d83ca 0x128c51885609e2b 0x185c72d8f150b3a) (w 0x20dc2ed81e512ce 0x1b3c6598f5d0a2e 0x9d433f867b0cfa 0x24f44a484cd12b6))))) (q (q (q (q (w 0x540a381688cf7 0x299414482311462 0x9d414e80851cca 0xe04266895b186e) (w 0x182c33d890f0eb2 0x135c4a988cd1292 0x19fc266895b04ce 0x47c0a942678cfa)) (q (w 0xaac3dd427580c2 0x13362c286e2853b 0x1d5a26bc5011abd 0x1a1c395467b8ec6) (w 0x19fe3e784168cfb 0x255241bc1f3111d 0xd52466c8f51932 0x1bfc4af490f8ca6))) (q (q (w 0x1f2249ec3690e06 0xce21e3c3c7052e 0x19f23e4c3b30426 0x1d7c25c467d8776) (w 0x214442e883d10b6 0x14d425544b9908a 0x254e03888109293 0x3a024adc68f0da9)) (q (w 0x34cc30349678bea 0x29861b98a609463 0x117a5fac37717e9 0x217261bc3d90eda) (w 0x32ce422885b1d8a 0x34ce1bb842106cd 0xd9a732c2530cc5 0x3b16372870919ae)))) (q (q (q (w 0xd9c20d841f0541 0xc845304f1584ce 0x19e433b86e29ebb 0xdf40fc8c369edf) (w 0x19cc7988960986f 0x8341d983389ee3 0x31b63898c6c9ee7 0x23d27bac7110989)) (q (w 0x26224f3c26713ce 0x26261088317041a 0x3dde389838d0e95 0x3de635486311cb5) (w 0xdb2699c6ff1a65 0xf7c4754f7b8dfe 0xddc0b34f7d90ce 0x29461338a509eff))) (q (q (w 0x241a7c0c68f0c8d 0xebc7a549999332 0xfd41ff87b69e97 0x3e1639a86449f07) (w 0x1ca27c3c3f90f6d 0x26fc4884f898db6 0x24244f38852937f 0x237c57e88e69f17)) (q (w 0xdf41a44f8d91d2 0xe947318bf69f1f 0x241a7c8c68f141a 0x338a7c9c7690ed6) (w 0x10846344ce3805e 0xefc19c4c698dfe 0x1aa47954f95841a 0x1bec3188cf29f2f)))))) (q (q (q (q (q (w 0x1bfc210875499e7 0x3e6e09a88109f33 0x23ca7cec6ed0c7d 0x49c6224f9f8ed2) (w 0x7e45aa8458824f 0x8aa5aac26706fa 0x8e42464c458d3a 0x23844da8dc89f43)) (q (w 0x99c4bb4fa391be 0xa8613382a092ef 0x29ba04fc267013d 0x99c26c4a6f84ce) (w 0xe76133839c89b3 0x2aea569c26715a5 0x99c1e74abb84ce 0x2b861338ae0879f))) (q (q (w 0x2b2a1e5c2670795 0x99c5b64acb84ce 0x1fd613387f496db 0x2e1251fc267147d) (w 0x99c5ef4b8584ce 0x2abe1338aae97bf 0x2f3a5e9c26717a5 0x99c59f4bcf84ce)) (q (w 0x303e1338c0e967f 0x2d0a00bc267002d 0x99c1834b4384ce 0x2d061338b40860f) (w 0x6a51bc267146d 0x99c00e401b84ce 0x300e1338c02803b 0x2fc25eac26717a9)))) (q (q (q (w 0x99c6b24bf184ce 0x228e13388a29acb 0x34ea35ec2670d79 0x99c44e4d3b84ce) (w 0x227e133889e913b 0x36da6d3c2671b4d 0x99c2274db784ce 0x2b161338ac4889f)) (q (w 0x2282674c26719d1 0x99c74448a184ce 0x365e1338d969d13 0x390a4fec26713f9) (w 0x99c7424e4384ce 0x342e1338d0a9d0b 0x35ea457c267115d 0x99c77f4d7b84ce))) (q (q (w 0x3bce1338ef29dff 0x3b8a56ec26715b9 0x99c55f4ee384ce 0x2afe63c896084cf) (w 0x1e7600580c50f39 0x1fd24e2c9c5107d 0x5c46c47f58ede 0x3e9e1fc87ba9f4b)) (q (w 0x376c50984050f71 0x5c00e881a9bb7 0x3eae00e88109f53 0x3eb6295851f18c9) (w 0x5c00e801b114d 0x3ec618b8e969f5f 0x117422f83d512ed 0x2b844bb84589f67))))) (q (q (q (q (w 0x3ece7d982f70602 0x2b8241bc83710bd 0x1a4c4bb4fb58482 0x7400d8fa49f6f) (w 0x117c18089769f73 0x1a4c3204fbb88b2 0x96a7dfc21d1f7b 0x1a4c3234fc180de)) (q (w 0x27ac5704fc3843a 0x12ec2f849eb8442 0x227c50e44bb896e 0x5c00e88008be3) (w 0x25dc4fe845c913f 0x1d847dd83dd079a 0xf643b085f09f8b 0x3f1e1ec8a008be3))) (q (q (w 0x117c22c841b13f9 0x2f7c4fe8b889f93 0x161a5c4cfc9079a 0xc8c2144bd397a6) (w 0x10a65e983430dd6 0xc9c1d18aeb06c9 0x99e37f82670542 0xcc2575c3b70e5d)) (q (w 0x1aa45654fcb8db6 0x5c00d8faa9f9b 0x3a9415284329f57 0xecc3dd4fcf8662) (w 0xef44314fd1874e 0x3f560f68b2a9fa7 0x2f6a7ebcfcb0e59 0xecc5094fd9810a)))) (q (q (q (w 0x3f7618882869fb7 0x28826c0ca511b01 0x28862138a51079e 0x29827efc1cd1039) (w 0x17c0aa4a61848e 0x28ce09a8a329fc3 0x3f8e17c83050541 0x46c7454fe58506)) (q (w 0x3be61108ef89fcf 0x99a659ccb31091 0x108422b82f70602 0x185402e8f6a84cf) (w 0x14443004f6b82ae 0x7a7f4cb9715fe 0x3fae00b801d0036 0x20f407a81071099))) (q (q (w 0x29861908a609fdb 0xcc27cdcf9b11f9 0x37427f7c3b30426 0xc143664ff18652) (w 0x6c44f4ff38d52 0x3ea600d8fa8913f 0x37427fac41b0541 0x1bd45f24ff78642)) (q (w 0xb3c11f4ff99ba2 0x3ff65dc81271ff7 0x3f1a7ffc2491c9d 0x39545d34fc78eda) (w 0x1cc5415001861e 0xf645c18a24a007 0x40161238a829707 0x9fa7fac41f1fe9)))))))) (q (q (q (q (q (q (q (w 0x9fa803c24300de 0xcc2804caaf05ae 0x1dbc562500b855a 0x403663f8432958b) (w 0x3e766cf868f1f39 0xa02807c85b10a6 0x3fe2808cef10462 0x7b47724a4b9496)) (q (w 0x3f5607e8fd49ff3 0x3f245b682f70795 0x404e08f877e9f93 0x11e629584790959) (w 0x2eea80ac1c51a4d 0x405e1908ae31e2a 0x402280ccea915c1 0xfc45fc5009867e))) (q (q (w 0x3fd4527501b86ca 0x40661909018a03b 0x3f7280fc21d15d1 0x1ab432f4fdd8106) (w 0x408e0908150a043 0xd02812c7691381 0x1acc368502784de 0x2abc39a82f92053)) (q (w 0x40b63b48d9ea057 0xa82817c69d0541 0x28bc7ec4ae995d2 0x2e7c5744a2f810a) (w 0xa2416a8aaf1c72 0xf3c1a44ae9850a 0x16412d4e3981fa 0x2ba61108ae8a063)))) (q (q (q (w 0xd2419182190541 0xb443a450338686 0x40de01e8e20a06b 0x11c281cc1f31f91) (w 0x2ba4730807900de 0x3762234c22108d2 0x11dc3234ae99796 0xb6c3ab4dd98d22)) (q (w 0x2abc7f186b1050e 0x10a61bf842907a2 0xf2c1ed86b115a5 0x16c42e08fb8a077) (w 0x4036200900ca07b 0x12c425a85050941 0x41063508606a07f 0x410e111847f0c8d))) (q (q (w 0x11b2822c6e70c85 0xb3c63a4b5b96b6 0x4126782904786a6 0x33b2615cc2b0d15) (w 0x412e29a8fd914de 0x40e2826c52d0da9 0x7240a8503986ea 0x41461e58fbaa09f)) (q (w 0x414e0f583cb08bd 0x1172828c1eb20a1 0x7ac828842305ee 0x122c2448ebaa0a3) (w 0x410624390409d77 0x27b27d3c3f31f4d 0x28da82ac5c51576 0x415e54283df05ee))))) (q (q (q (q (w 0xce282cca511fd1 0xaac1e3505b804a 0x3fd422b505d871a 0x417e1ba830f0d2e) (w 0x99e1ba871504cd 0x1cea827c11b209d 0x83c4c450619576 0x418e16b8a369313)) (q (w 0x2e5a006c00d12ed 0x419638a87530a22 0x277a56ac1e115a9 0xe9419c506783c2) (w 0xd943bd8dd2a0d3 0x3e567ca8922a0d7 0x25da836c6ab0c0d 0x1aac369506f8d2e))) (q (q (w 0x3ee03d80faa0e3 0x190a839c2d50c0d 0x1b32622c63f188a 0x369c354817d20de) (w 0x11fc1148642a0eb 0x41de02a866288ff 0x1b3438b86ab115d 0x39c41ee83091726)) (q (w 0x1a3c320863f08ee 0x210c33788530c62 0x22bc29086d4a0f3 0x18fc38b8d3b08ee) (w 0x19bc4a1507b8c82 0x346283fc8c520fb 0xc9c7274d198492 0x420e4fe8286a103)))) (q (q (q (w 0x2e4c64a86ed20f5 0x2dac4ab507b8d1e 0x36d635b8db496d7 0x288a842c6b70cbd) (w 0x2e4c1e68bdf1a76 0x288e38a884b0d1e 0x22e2843c66f10a5 0x422e46f90898cde)) (q (w 0x41ec846c66f12ad 0x2322847d07511a2 0x1362848c95f1446 0x214a849cff50262) (w 0x41ec4485095a0f6 0x42661058a04a12f 0x36d284dc4910c0d 0x36d65ef83dd12ee))) (q (q (w 0x256a276c4ed1fe9 0x41ec47a495b8a6a 0x427e0908b00a13b 0x99c850d07b12ad) (w 0x1ab45d3509da13a 0xdd41209010a147 0x3e52852c8f52023 0x325469d4f95858a)) (q (w 0x1c5c3558c5ea14f 0xacc2758b930d9a 0x1904786863f0572 0x2424485868f0c62) (w 0x42a612e866f0cda 0x393a836c49120d9 0x42ae7f183950726 0x42127f9c6971fe5)))))) (q (q (q (q (q (w 0x421637d82a115ba 0x41c255bc477156d 0x148436550718a42 0x317c857c6ad215b) (w 0x2e4c64a87170542 0x128c83950b18d1e 0x2abc35686cb0d9a 0x3b1c31f84772162)) (q (w 0x1a3c336890b0c62 0x16e62dc873aa0e7 0x42c635486ab18c9 0x1cfc859c6970541) (w 0x1cec376871919f2 0x1a5c15a86cca16b 0x5ee0bd859aa16f 0x1b32718c6ab1c61))) (q (q (w 0x14847dc50b985aa 0xf9c3588d96a177 0xb7c85c50bd9576 0x42fe1199040a173) (w 0x1bb438c8cf90541 0x121c6fd883ea183 0x2aec12786ad0c0e 0x365c35b8aba9bf7)) (q (w 0x431635b8d96a187 0x40ba863c77f1fa1 0x173439b502f8e32 0x1bb478645cd8d36) (w 0x281c198469b8e6e 0x43264c48330940f 0x2fa865c06102a9 0x40bc39f50cd83e2)))) (q (q (q (w 0x3a22817cabb0e76 0xe4c1f450cf8b3a 0x289e3848a26a1a3 0xcc2869c6b70319) (w 0x1c0465a50d5841a 0x3bf61908efc996b 0x3fda519c3791465 0x61c4f94ff786e2)) (q (w 0x2d7e1bc8b5e93e7 0xcda653c75f194d 0xde46f443378ed2 0x3f561bf8fd49bd3) (w 0x256a2f8c37b0be1 0x1c0c67c495b8ed2 0x179629f85e499f3 0x34f277fc6ff1dfd))) (q (q (w 0x1c8c7d14d3d8e02 0x36862328da09f47 0x3eca80cc37b2031 0x7cc5624fb386f6) (w 0x29d63b28a74958b 0x41427e4c3751f91 0xdd45c450518702 0x11a61bf84689713)) (q (w 0x42f286bc76520e9 0x119478c50bd8eba 0x2d563b38b549e33 0x2f4a510c3711441) (w 0x119475d4bd386e2 0x417e3b5905e9d77 0x4022762c6f11d89 0xdec4f5433b8676))))) (q (q (q (q (w 0x3ff60038ffc93d7 0x415a133c76104cd 0xa6485250098702 0x41ce83990a8a0af) (w 0x2b5a81dc7652075 0x1bdc2ad4ad79016 0xf9408585cb0686 0x29d61ba8a7487cb)) (q (w 0x424a227c377089d 0xbdc82b509386ee 0x40ee1ef903aa0af 0x1cec39f87192165) (w 0x3982859cabb214b 0x1bc41b64e618442 0x1c425950d98dca 0x3ad675a86a6a1b7))) (q (q (w 0x4376295851f002d 0x54214ec77f0539 0xddc6db50df83aa 0x364e6c9816ca1c3) (w 0x438e0ee81e31079 0x33ce0be82db19e5 0x17d4601801d1f49 0xa1a872c5fb1f4b)) (q (w 0xf445578fe30482 0x2abc81950e78b0e 0x43ae3378890a1d3 0x35dc46350ed9102) (w 0x19b44a24d779096 0x19b442a50ef918a 0x421c42150f19086 0x33ec528817ca1e7)))) (q (q (q (w 0x2344336895ea1eb 0x1a5c85b8738a1ef 0x1d740be86a914a2 0x42fc3a650b78e2a) (w 0x3d262ed8ab51e92 0x22ec87cc66f11e9 0x18c47398dc6a1f7 0x43f624c846c9ce7)) (q (w 0x1d740be8ff314a1 0x255c334895e9fe7 0x237c33488e0a1ff 0x27be4f78944a203) (w 0x1a841b683f10e99 0x44433186070dea 0x1c0c55a8567090e 0x2ab452551038bb6))) (q (q (w 0x192c2b2510586f2 0x257c85e8874a20f 0x214c3348854a213 0x21472590e8a217) (w 0x443e3348872a21b 0x314e5578c530541 0x1e02888c01d1115 0x1bb439d47818d52)) (q (w 0x1d7c5e18e88a227 0xc9c8424bc38e2a 0x294472791158dea 0x3ae41b251178492) (w 0x1cc439a8c530482 0xc841108647208a 0x1cc677c83e306e2 0x2a9a75cc4f70fd9))))))) (q (q (q (q (q (q (w 0x2a9e4bc8747197e 0x54288cccbf15ad 0x47c0a8511b822a 0xce410a891ea23b) (w 0x160c2b247c98f92 0x447e3ee87e31d32 0x160c890c11f0acd 0x1cda891c7e3223e)) (q (w 0xcc6ce51258e2e 0x18c423d8a9d188a 0x1a3c739878c9b3b 0x449e29386248f1b) (w 0x44a62da85c7113d 0x44ae07b85491471 0x220a896c42120c9 0x31a442e512f8bba))) (q (q (w 0xc1a898c5d10bb6 0x73c41e881d07be 0xc1e0de883f038a 0x2db271ec5cb1c79) (w 0x36d44dc4b6d83de 0x44d635686d2a267 0xcc2b0513797be 0x44ee2428b092273)) (q (w 0x42d45ef844d2269 0x16f438185351406 0xbec51b513d8eda 0x2aac44d513f88b6) (w 0x16d42e387032162 0x167400486110ba2 0x10e41358338a163 0x450638190b484d7)))) (q (q (q (w 0x4502762c5db1d89 0x55c858826b074a 0x46c0a850b1a09e 0x42c48a2c8832287) (w 0x172c4e488fea163 0x3f4443384370802 0xe941d383b519ea 0x19413581150efe)) (q (w 0x23e413a815702a2 0x2726858800511a6 0x268638a8c051341 0x2724602d04f1101) (w 0x18442ed89d09393 0x42a475386490e46 0x192439189d0a163 0xc4c89b90b493a3))) (q (q (w 0x185428b87031042 0x274683389d10bb6 0x42a289bd1331135 0x2724858859d13a2) (w 0x14fc55a49c9a286 0x450c4e4888093a3 0x3df47ca8bde9393 0x27244424f95874a)) (q (w 0x78c85449c9a286 0x1cec1f88d22a163 0x217c2ed83df227e 0x42c466f91371042) (w 0x75c0f081cb037a 0x27264e481cb1102 0x10dc7a9875d1135 0x1dfc1358fd105ce))))) (q (q (q (q (w 0x222444188951ee6 0x5440328115110e 0x450c4e4827502ae 0xccc1f88b109a47) (w 0x348c4404b11886a 0xa3430a4d23a286 0x27243b58d229fa3 0x11942338ab49a47)) (q (w 0x44de18a836ca163 0x34fa8a3c5011b41 0x272669189c90ed6 0xa761c680250539) (w 0x214a691c76b1179 0xae419c8dc70422 0x34fe34b873d074a 0x1d3417384fb1a11))) (q (q (w 0x13641f8843714b6 0x185426d859d1a7e 0x21742ed8ec50c22 0x21247b988570016) (w 0x174469a89a09a7f 0x1c540be819114a2 0x34fc8a5c75d2293 0x34fe4248aa51086)) (q (w 0x14fc4bc85010cb5 0x136c2b3856b13aa 0x21728a6c5db195a 0x215c005914d2296) (w 0x3dcc69f8111154a 0x210c42288490716 0x3fd412791369a7f 0xe941ee8bdf0666)))) (q (q (q (w 0x1dac8a051378e06 0x44dc89886110b3a 0x20f28a5c8451a7e 0x45042e58ed99db2) (w 0x3a028a8d137229f 0x44b48a9c5b50b8e 0x452c3b59150a2ab 0x211c69f88450222)) (q (w 0x3ddc32d514b9392 0x44cc42e89d512f2 0x136c30a859d09ee 0x14fc42b800b0c22) (w 0x2e444ea465b8ace 0x196c8a7876110ba 0x8441d288530c62 0x121c19a8333041a))) (q (q (w 0x44c48a5856b132e 0x210c42387031a7e 0x9aa32dc9c9108a 0x172c4838871076a) (w 0x9b421b49c98b7a 0x1cec378836707e2 0x42a413583a50e06 0x55c088838b1392)) (q (w 0x25324e4c11b1102 0x10da5c8c7690eba 0x1dfc1d38f5319ea 0x251c48c8f7304d6) (w 0x1945c887691f26 0x27240ab811f022a 0x4543b488c4822b 0x46c441865b1392)))))) (q (q (q (q (q (w 0x4560a8811b110a 0x9ae2de89ed1135 0x93c5e1902f10f9 0x84449e83671122) (w 0xe941998339062a 0x192444785bd04d6 0x1a5c1ce426b8e06 0x1cec37786f106d2)) (q (w 0x16f43818b8b2226 0xb9c435891e873b 0x1d242198abb0cea 0xd9c1b483f1049e) (w 0xce418a86db041e 0x223c1ce83a50666 0x1c0c7b981d504d6 0x223a135c38b2152))) (q (q (w 0x196c135839d8ed2 0x44408a811b04ea 0x2702135c11b1106 0x6fc48388291332) (w 0x20824ccc1bd209e 0x266444785bd1382 0x19c08a81bd0cb6 0x258a4ccc26b02a6)) (q (w 0x242431282110ba2 0x20a42de8d9d0a6e 0x4240d44963920e 0x13fc6d049c9811e) (w 0x1b8418d89970ad2 0x258c827839c9787 0x4540de865b1332 0x9ae135815300ce)))) (q (q (q (w 0x23541ced04f1105 0x22f2135c26b12c7 0x2702135c26b180a 0x77c4138f9f0b7a) (w 0x6f413588f311d6 0x156a08ac65b022a 0x2c6c6ff826b821e 0x4362413c7170a8e)) (q (w 0x116c39d8a37049e 0x196c08d888e9333 0x8441658942980b 0x1945e183350416) (w 0x301413a864902a6 0x301632d88c511ba 0x43aa4ccd1371331 0x2f7c1508b8b0d3a))) (q (q (w 0x46c4cc841f0836 0x1a763b685bd0222 0x8444e08d9d1065 0x19c0328bc3066a) (w 0x16f4324869d02a6 0x220a34ec2750eda 0x270441249998236 0x1a744cc815300ce)) (q (w 0x220234ec76d0b7a 0xfc489f4bc38236 0x218c2b383df12f2 0x71c0df85ed1046) (w 0x23445e181511102 0x1db42de869d2266 0x220403388208d3b 0x7ec0ab81510236))))) (q (q (q (q (w 0x454602869d037a 0x142178f948d3b 0x418c22f4c0591f2 0x427c0a84d3f88b2) (w 0x1db46028d3f037a 0xe1c47982750b7a 0x45434e88bb11a6 0x1e3442941158cb6)) (q (w 0x450234ec3390422 0x16f434e4c058b7a 0x210c422865b10a2 0x1da4602469d822a) (w 0x2144423869d074a 0x8c208ac1150cb6 0x196e1408ef1057a 0xa8234ec2970fa5))) (q (q (w 0xaf414047d385ae 0x1bc42228ff50e72 0x9241ba8dd106c6 0x10047ed4c059712) (w 0x14fc4bc8333197e 0x32b426d86e10db2 0x3faa6cec5db2206 0x172c7b9c5b50b8e)) (q (w 0x3e568a0906d1eef 0x172c438800910f9 0xed47ca4f9f8b3a 0x176c69a4fdb8492) (w 0x237447490b503c6 0x21e421a502f8e06 0x3e5443cc1d521be 0x40bc7ed8333062a)))) (q (q (q (w 0x3f6e7f982490e06 0x16742e58aed0c21 0x241c48990b50bb6 0x3f6e7f987031fb6) (w 0x10e40ab82e51add 0x35bc0f1888e9adf 0x40be12483390416 0x241c4898aa32205)) (q (w 0x413c8174aa391aa 0x220c0f19142a05f 0xe94551902f11ba 0x2a8e1248ff31fb6) (w 0x3f6e2ce8ea7110d 0x202c88184671b39 0x9240f1889b0bb6 0x398c6b74d9da09e))) (q (q (w 0x413c6ce888e9adf 0xed46fc88789b3b 0x36763ae8d9c90f3 0x440c36c853f154d) (w 0x23a40f185db09b6 0x367447188d711ba 0x2a9e12486490eba 0x18c46cec2231611)) (q (w 0x4545538aa29bf3 0x181c4c58af0954f 0x25e43a383f10d42 0x1c0c2ed91030db2) (w 0x241c1248caf15e3 0x2a8e08a8aa3154e 0x1da4553c2491f29 0x92443c8d6f074a))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c3034caf8e06 0x121c14186290d87 0x265c2b4805d0ba2 0x2242314c6e102a6) (w 0x31fc17087c91d26 0x225444d842b0866 0xdb41f883931112 0x82c3148111023e)) (q (w 0xccc19c83150db6 0x16f48278aa7074a 0x10ae381824910f2 0x18a6238846d17c9) (w 0x32bc0de87690855 0x217c15f90c28857 0x27b438a875f0e6e 0x413c43c85bd0856))) (q (q (w 0x10ae1ce82490e06 0x1d7c82a89a12189 0x3c4c2b547378b7a 0x244c6b085ed0d42) (w 0x46c7f388690e6e 0x92421588d5110e 0x1eea215caa3022a 0x1eea3e4c3a90772)) (q (w 0x30121d6c3ad077e 0x6f40a88111226e 0x6f48a283bf9712 0xefa551c76d1712) (w 0x36d413343bf8ed6 0x237457888e884cf 0x99c5518249077e 0xefe08a85630856)))) (q (q (q (w 0x1a5462c86ef1b31 0x23ac82788848857 0x2d144424aa3877e 0x6f42de876d1382) (w 0xa72553cb0102a2 0xfc199833505a6 0x265c4ea854112f2 0x23fc2ed85670ad6)) (q (w 0x54c0eb88671baa 0x2c0447c800502a2 0x234c5518aa711e6 0x70c41e429d877e) (w 0x211c42e883f0e6e 0x38b40ec881c877f 0x265c6fd85d1107a 0x42d41d283330dc2))) (q (q (w 0x1c0c0de83bf0ed2 0x20fa1dfc5bd108e 0x42d41d284350806 0x16f442387030ed2) (w 0xefe14e8845077e 0xefc551cff310b9 0xa744248847022a 0x1b6c59d883e877f)) (q (w 0x1da485a83a50666 0x16f442288470e06 0xc9c1b64aa7853a 0x1cdc4d083e914a2) (w 0x2a9c42e875f13da 0x1c0c2de83bf0222 0x212408a88470492 0x92457843bf853a))))) (q (q (q (q (w 0x2a9e18c83328e6f 0x214442387371545 0xefe14e8115077e 0xfc433386f51c9d) (w 0x27544bc84870d42 0x2a8e38185670ad6 0x145c1b28a771fe9 0xc1c7778a490652)) (q (w 0x44f4428876b061e 0x21741ba82490e06 0x1592133c56304ce 0x1d344bc86a116fa) (w 0x211c13383be860f 0x314208ac115053a 0x4846bf86a11e26 0x99e1fe81211eb2))) (q (q (w 0x174142429d91aa 0x82c1a98a2d0466 0x258c0908317140a 0xefe08a834b070a) (w 0x220a4b1c5411c41 0x3dbc3d94a499996 0x8fc71087ad0a82 0x947a782ab071a)) (q (w 0xd4c5168e69059e 0x1418b8a051e0a 0x27521c6c1210696 0x3cbc7148b01a17e) (w 0x9741c68a48968b 0x45125bec649022a 0x21942de88dd03ae 0x2df44748dd52266)))) (q (q (q (w 0x192412e83bf071a 0x333c1c643bf822a 0x2df60908317140a 0x2f963248a2d1492) (w 0x23a43b08db51681 0x20941ce88d517ca 0x6f45be88b900ce 0xefc1c38a2d02a2)) (q (w 0x454090834b0c92 0x159c2068962873b 0xd2c0028e871c52 0xa9421c43bf8242) (w 0x2d124b1c3b30672 0x20fa5a0c5db0242 0x212418b8b4595b2 0x2df61ce8845022a))) (q (q (w 0x21145f2cc09107d 0x454a08ac115073a 0x301676a913320ca 0x2df408a885d0df6) (w 0x3d2208ac39d108a 0x15aa1cec5db12f2 0x4b41a98caf808e 0x2df43b58114999f)) (q (w 0x2df62e59060822b 0x92412290b310cd 0xcde7f183369aff 0x33e46dac6f30ab5) (w 0x23cc43885cb2166 0x1c2468a8f329bf7 0x1c2466b86ed0de2 0x21a4750885e99af)))))) (q (q (q (q (q (w 0x28e42a386089a2b 0x38b62de89c720da 0x35fc68a85630e82 0x45407180d90b7a) (w 0x45407180d91bf6 0x16f43c690ec9bf7 0x2a8a749c5ed1cc7 0x11aa777c24f0222)) (q (w 0x1214240801b003a 0x3c4e12790b28903 0x46c75088eb1546 0x3a4c68a85bd1cc6) (w 0x398e08a80e30716 0x241c749cea1111d 0x196a6fdcdfb1cc6 0x42cc6bf868f05f2))) (q (q (w 0x219c1c285cb1c86 0x37ec08a80e30e6e 0x33d4809914c9aff 0x45041d2843905d6) (w 0x2bb44358f9f195a 0x1d04433886310d2 0x21ae2ed880b0c16 0x43ea721cf1315e1)) (q (w 0x1ab428b86cb0d1e 0x23ac85981e30c2a 0x176c43585cb1c86 0x37407280e31afe) (w 0x1592435cdfb022a 0x3a4a232c46508ce 0x21ae4358f930ed2 0x2754280803f1b41)))) (q (q (q (w 0x374072814d0ad6 0x2744775414d8bb6 0x32dc3ef87fd1d32 0x27460a68155023e) (w 0x1cdc4758ea11109 0x1cf434790ec9aff 0x3a840aa81111d8a 0x2aec324814d03c6)) (q (w 0x37ec56788869bf7 0x2bc41278d150b96 0x5360718649029a 0x78c30a89d10011) (w 0x1c8c0a6800511d6 0x176c07280e30c92 0x21ac6bf838b1afe 0x17b4551414d822a))) (q (q (w 0xdd45c488370236 0x7cc69f486b8492 0x23cc7be83870b96 0x172c24e49d190ce) (w 0x21ac43388f31efa 0x44f4438449d885e 0x1cec3778a3890d7 0x21ac68ac3df0b96)) (q (w 0x45406c80e3029a 0x38c06c849d13a2 0x12760a6842f022a 0x4504578824f17bd) (w 0x1674753885e90d7 0x3454433886b13a3 0x45407180d9093a 0x5360a6876b029a))))) (q (q (q (q (w 0x15ac4ea8061228d 0x1e34845449d82aa 0x21ae08f90ca8f1b 0x2754280853f0fd9) (w 0x176c2b58ad50ace 0x34fe75088829a2b 0x37ee0a68d7f91aa 0x398e89e873711b9)) (q (w 0x1e3673185bd0f19 0x3840eb89990939 0x44bc73188b901b6 0x3c4c66b40e18c92) (w 0x21941ef85cb0e76 0x1e3446e912f01c2 0x5344698dfb0ed6 0x302444340e1822a))) (q (q (w 0x38414e8121036a 0x1db42de8626829b 0xa7451c8870853b 0x3cbc2b581bd0ba2) (w 0xf4023853d02aa 0x1412e8e211f62 0xc5c09083530696 0xa14ecf05081a)) (q (w 0x21dc4318211041a 0x141d283df0662 0x20da001c3170696 0x101c00184591682) (w 0x3c1460483f1081a 0x364324829d070e 0x39407180e10696 0x5343b5811501ba)))) (q (q (q (w 0x38a465783be8007 0xc524414d8242 0x43145be400381c2 0x38638a85cb1342) (w 0x329c34a85f51fd5 0x1c5437d8d750322 0x8465c8887d10e2 0x223c48383171ad9)) (q (w 0x25340708dd511e6 0x42cc1288e2c877f 0x245a128c5cb122e 0x329c34a85f50036) (w 0x1c5437d8d750322 0x158c10883bf04a2 0x2e4408a80e301b2 0x3d3c71042118006))) (q (q (w 0xfc27b8ca284a3 0x3a9c0aa861509b6 0x46c0e5897d0bca 0x25944988c391136) (w 0x167475343bf8ac6 0x3844e88e88893b 0x1c543ae817d084e 0x38c0018723077e)) (q (w 0x386108811501ca 0x72c39d8cbd11d5 0x219c44285cb1baa 0x1d740be83f11e0a) (w 0x1c8c07083bf0e2a 0x45407280e30006 0x36442040e18422 0xc4748211822a))))))) (q (q (q (q (q (q (w 0x32f446a43bf81c2 0x72c38a91330e76 0x1d7444183bf11ba 0x384474817d07e2) (w 0xefc46e849d0006 0x159a001c0e11106 0xefe2f180e18a7e 0x2fb437486f31729)) (q (w 0x3d9a3c6c9170ab6 0x16f43c648378016 0xc08a80d910a2 0x1e362a08f36822b) (w 0x347a4e8c76b20f1 0x136c706874d14b6 0x20fc55284031b8a 0x1cdc42189d11092))) (q (q (w 0x176c00188570016 0x27445f2884693a3 0xc422885d022a 0x1e742a08566822b) (w 0x410455a479d906e 0x2a5c4bc874d0466 0x2ae24e8c3fd0bb6 0x4525cac40d046a)) (q (w 0x455489942118422 0x45225f2c6fb0ec2 0x2f94424875d154a 0xc1088851022a) (w 0x1bec3b08c048423 0x2f945a2884897cb 0x21141088847062e 0x3fc2108c1150006)))) (q (q (q (w 0x24225a2c3790262 0x40c4604be58cde 0x70c21b4c0581e6 0x329e66588869813) (w 0x138e27185090035 0x2202631c12d18c5 0x3462657c863182a 0x9241bc90b52156)) (q (w 0x335e38187690b7a 0x34663b485bd1405 0x1362675c7bd19d5 0x3bbc26c4d1f9fea) (w 0x35b621e83dd17be 0xeb406f80e70efd 0x35d621086bc875b 0x2f7a6fdc6ff06ee))) (q (q (w 0x383622e845f05b6 0x36ca716c0f30ab5 0x3fd26d9cbdf087a 0x398e22b86d50d2e) (w 0x3c8a74cc6ff2259 0x3932762c6e90dd6 0x249e347847b124e 0x3bae2da85470ab1)) (q (w 0x3812777c2391c51 0x1b32789c34b213e 0x2bf43478f730d5e 0x3cce1098d729e47) (w 0x37547898f23221d 0x102c7a84f23861e 0x224c7f388749e6f 0x3c4c79188629e93))))) (q (q (q (q (w 0x288e5118dd51e92 0x3c4e38a8b932215 0x16d439a81771d01 0x1ba473480d90ab6) (w 0x2f7c4bb86b11dc6 0xc3c78983a507ba 0x19b44214f139ac6 0x288e51188551e26)) (q (w 0x26e2789c66912a1 0x41bc22b49b98b6a 0x12a41444c839906 0x82c36986e90aba) (w 0xcc435886bd01b2 0xe945ef843d1cd2 0xe041878fc51906 0x2e4c6bb44a9862e))) (q (q (w 0x35da35ec715074a 0x1af473480d9124e 0x39a2254ca230952 0x288e1d286bd81b2) (w 0x19a44848b93124e 0x12a638a84a91216 0x2f7c3588a5f20ad 0xc3c3a08669213a)) (q (w 0x44a2791c32f0ac6 0x22ec4de86ff225a 0x1c8c791866d0cd2 0x3b8c4dc49bd8e82) (w 0x297c71149b99fd2 0x1cd40bb860094bf 0x39e20bbc7570b6a 0x37fc2ad823102ba)))) (q (q (q (w 0x1ac4374817715fa 0x10f41ee8bdf1dc6 0xc3c1c08fc51906 0x320c33688ba9907) (w 0x182c2b189bd1bf6 0x10844dc49bd865e 0x158c4de88f70dfe 0x41624dcc4a90c16)) (q (w 0x26fc23d85b51f86 0x42a433488bd1212 0x182c2b186ff0e46 0x26e4475890b065e) (w 0xfc44cf44a98952 0x12a483a888702fa 0xe040428a829373 0x166c4c7855a937b))) (q (q (w 0x115a4c7c7170a8e 0x39ca641c30f0702 0x46c7014dfb8d1e 0x1cd41e28c649cf3) (w 0x11ba791c5b50b8e 0x156c2b0854915d2 0x36410590071e46 0xd2c18b83330662)) (q (w 0xd92574c3a50ac6 0x1574791c6e90dee 0x56413f8f49998a 0x28cc527813102b6) (w 0x23fc5c48ff50482 0x39e442e838115d2 0xf745ef887d038a 0x2ba6187889b07be)))))) (q (q (q (q (q (w 0x2ba473cc6692141 0x3bbe0958eee95d3 0x2ba64af8ae921ed 0xe04366868f0cb5) (w 0x2bf48804f5995ba 0x34ec15086b102ee 0xf641ee83cd12ee 0x41d48804177a0ea)) (q (w 0x182c0bb87151726 0x17c46bb4f678ac6 0x1c545c990751ece 0x5de2b1860b02ee) (w 0x3d9e187837b08ad 0x3a1a73cc3d91cf1 0x1d647b3885d07e2 0xa827b7c3d90c16))) (q (q (w 0x32543668ec70d5a 0x255c3478631214e 0x257c7b788d10cde 0x39e647483d91cf2) (w 0x1a3c358839f0d95 0x3b1e6b185b518be 0x1a3c76382d70d99 0x1c8c3348909137e)) (q (w 0x26fe46a8aaf0d62 0x22f477984870ad5 0x242c67989090cde 0xf4455786b1137e) (w 0x4ac46a85dd19f6 0x19a448449bf910e 0x3b1e38a8b9319e7 0x1b4c37a8273204d)))) (q (q (q (w 0x19bc45e8e5b0c0e 0x242c0c8850b0a0e 0x242462f86af1d8e 0x26fc6648b930b6a) (w 0x26fe46a8d630e2a 0xd02763c12115a9 0x1912779c37b0432 0x1ac04f4d679ace)) (q (w 0xa6414d842c9edf 0xf744bb8ee2885b 0x3e562a386f89dc7 0x18cc1f483950df1) (w 0x16d42a38afd1342 0x3ec638a817d1fd2 0x3f1634b82b50da1 0x3fc647583b510cd))) (q (q (w 0x1ac439d8b7d1f61 0x1c547f48aff0b6a 0x2df62838fc495ff 0x3ec60958121107d) (w 0x39227e2c40f1e09 0x1c5c2404e498b96 0x43a7cecd9f1f3a 0x7e468c5013803a)) (q (w 0x404e00b9012a04f 0x3e42817cdfb21dd 0x40a27c8c55f01b2 0x40a61e68bdf1a76) (w 0x1bfc6cb8b7d1555 0x17d40c84b7d8d5e 0xfc42e88e86a083 0xdbc61e822ea0ab))))) (q (q (q (q (w 0x415e1ec8321193a 0x22924bfc10512fd 0x22962de81450dee 0x27ba82cd07513dd) (w 0x1a5475986b31eb2 0x4024187899b131e 0x158c301829f0532 0x2f7c852498fa0b2)) (q (w 0x40c11890069337 0xc3c1c0898f180a 0x223a4c7c99b0532 0x40444794f599f8a) (w 0x266c14c830f1eb2 0x214446e9059129a 0x3dbc460498f931e 0x3e40868eb30a52))) (q (q (w 0x2e0c38b81ff0d2a 0x1d645128a010e7e 0x263c45883d906f6 0x1a56187899b0532) (w 0x398a4c7d07113dd 0x12ca5c1c30f0a42 0x27bc24880850a42 0x16d42e38eb29cc7)) (q (w 0xa827b7cf9d1eb3 0x1c6480f8fe3078a 0x2f7a38cc68f0dda 0x43fa1e2c30f078a) (w 0x32c48b4fc5a146 0x151c37c832d0032 0x4042196c7070e2e 0x3ce2383c299061e)))) (q (q (q (w 0x226a79cc8411806 0x11d479c89131832 0x271c7ec8ced1e02 0x358c4b350078b7a) (w 0x16f44e3900710ba 0x151c1cb81b692cf 0x27b44d08fb907d2 0x23a468c81ed1ac6)) (q (w 0xfa64b385bd108a 0x294474085f5172d 0x211c6b189a10dfe 0x12824b3c5bd10ba) (w 0x3ce447f8cd716be 0x3c0453b84750462 0x14d44e38fd919da 0x16f42b183e912ce))) (q (q (w 0x17d40cd901287d3 0x16f46b189ed1082 0x2e9c3588fc48337 0x16f45618c5305f2) (w 0x57c517846c92cf 0x8c42a3855b01e6 0x57e7ec8f010c12 0xc4451b8abb03f9)) (q (w 0x142c5d38fd905f2 0x16f450189c70a22 0x1c6638c8f9c9343 0x188a4f6c0c7021d) (w 0x9045ef452b8a56 0x2154813890a945f 0x2aee1ba8c9e946f 0x314a5cbc12102a9)))))))) (q (q (q (q (q (q (q (w 0x7e48254c539586 0x10bc25488c4993f 0x337c39d4cd7a0ea 0x220478b83a5076a) (w 0xc5c56c88910e2a 0x172c6cb8ff099db 0xe944f2873b0d2e 0x7d48704fc58e2a)) (q (w 0x158c61c8e789fe3 0x220424e88429cf3 0x22f482b8e171586 0x219a24ec8b91176) (w 0x1f2475f500783ae 0x169e2d386168f93 0xfe475fc2e7086d 0x12a40bb47c98f92))) (q (q (w 0x22f44689009a0ea 0x407e6658880a027 0x36cc5b18e2d1001 0x3c0422b8c2f1ada) (w 0x107c17e89d721c2 0x35b645e88bb1336 0x13143f6806309e1 0x38c0ab911b223a)) (q (w 0x176c30a84db0f2a 0x35b408a8d7680c7 0x176c3a086110b3a 0x220208ad013203e) (w 0x6f487088430396 0x22f480f88bb022a 0x407c24e4115a026 0x19bc8098115065e)))) (q (q (q (w 0xcbc0bb89be822b 0x26fe7808c0a893b 0x35b6484900912ad 0xac26d9cccb1121) (w 0xbb404488070d12 0x1e5450987b5041a 0x21cc6368519074a 0x7ac448883308ae)) (q (w 0x1c8c4f38ff106ee 0x185426d891d12a2 0x46c448408991ea 0x107c04488531a2a) (w 0xb1417e8db311ea 0x1854308859d1336 0x176c48e895109b6 0x36cc6788f8a8113))) (q (q (w 0x24244638089037a 0x4ac53c40899ada 0x176c44882b1881e 0x22448a1885285db) (w 0x23d44668e1701b2 0x214a344c72305da 0x6f40eb8b4306fa 0x237c45888730d12)) (q (w 0x4544848d6d0112 0x433c3084089a0fe 0x2bfc0e885dd084e 0x1c5421785631102) (w 0x45646888bb0dfe 0x1a267b1866f1101 0x29443198f951fd1 0x33ec37f832121ea))))) (q (q (q (q (w 0x234445d81150e2a 0x74471f41158ac6 0x1a2433781148f6b 0x3ad424641158112) (w 0x2ad432982d10a02 0x25e43a68aef069e 0x176c74d83fd025a 0x2cec2e58a268d13)) (q (w 0x19bc4408caf1cde 0x23367218d76900f 0x1fb450983b91a25 0x210c513c28d13cf) (w 0x167462989bf058a 0x1e5430a861109b6 0x22e4458886303ba 0x32b440590b11176))) (q (q (w 0x1a24403866f0bb6 0x35da08ac089022a 0xed421a83f102fa 0x33b447a48078112) (w 0x21cc2e5873b217a 0x22438a8115100e 0x22c60e88890900f 0x23d453ccf631121)) (q (w 0x314c3588b439b2e 0x1abc5a14caf99f6 0x33ec65785b5146a 0x22c46b1880711be) (w 0x1fb2403c089022a 0xed43ca843905e2 0x2d0c46688729687 0x136c47a859d051a)))) (q (q (q (w 0x254434486110c2a 0x176c45888c7123a 0x136c3ca8a26919b 0x289e2ed8cad0c2a) (w 0x2d0e4298ea11121 0x237c34488f5137e 0x255c2ed8d35119a 0x22408a88b1100e)) (q (w 0x11d47594089a0fe 0x234466b8176822b 0xf6434d4807917a 0x1a6e3478a0d07ba) (w 0x208c18985290da9 0x1674894861103b6 0x218c40385db0d36 0x22434788bd1c7a))) (q (q (w 0xf646fd90f68a53 0x1c8c3e68afd141a 0x2df447547cd8c6a 0x5dc24e89e518be) (w 0x89c1504807865e 0x32548538c9d1a02 0x244c73c83d911fe 0x201e347832f100e)) (q (w 0x19b48488dfb211d 0x16d42e388072152 0x101c86447cd8f9a 0x201e18b8c630f1a) (w 0xcc46318cab1311 0x202c18b878d100e 0xddc0eb884c900f 0x3ea400d8017003a)))))) (q (q (q (q (q (w 0x2f7c8148bab1ee6 0x6f42e385b50b96 0x42c42ed83a5100e 0x1a8485386d0900f) (w 0x201c5c987090e8e 0x221a403c5db0d1e 0x201c466c869038a 0x184430785170b96)) (q (w 0x2382403c59d0bb6 0x41ec34783d91ce6 0x19b4839869b100e 0x14a604485290f9a) (w 0x367c377847b1f21 0x2fdc19f855e8f9b 0x1a3c45c880788f6 0x1f345068d9f0dde))) (q (q (w 0x2eae33688e09313 0x1f345068bf79bf6 0x283437788071312 0x185a3e6c68f1b3e) (w 0x7744c4c4391bbe 0x1ed434783a519be 0x2622655c7cd0b3a 0x279443e81dd076a)) (q (w 0x16742e5868f1956 0x77442f4cab8f9a 0x32ac2ed8611195b 0x1f342e5859d0f6a) (w 0x16743da88809957 0x74238863e99af 0x1a3c240801b002e 0x33b63598aae99bf)))) (q (q (q (w 0x14141cf860721ed 0x1b2c55782d705aa 0x2fdc66f8ced0d9a 0x335c2e385b50d1e) (w 0x43da5fbc7cd1956 0x359c11382a1215e 0x1bb43788c6511d2 0x2fdc5c98c9513ca)) (q (w 0x1f342e385b50d1e 0x7446564bf79956 0x172c5fb8ee7192b 0x22429487cd0b3a) (w 0xbfe17f82a08a53 0x224294832f205d 0x1f3440388dc8f9b 0x2243478d9f0dde))) (q (q (w 0x1acc85647cd8a52 0x1f347ac902f155e 0x1ace29480890d1e 0x3d6487786ab2159) (w 0x1a3c29486b3141a 0x75c81140898112 0x20f40ed881c8a53 0x1f363c688368d67)) (q (w 0x120400e84711f09 0x171c2da801b002e 0x2fde04084b4900f 0xbec0fa837708b9) (w 0x29ec7be883d1fea 0xf741ef81c50396 0x343c39d42fb97be 0x32b6341863e9957))))) (q (q (q (q (w 0x3d4c14687eb0a39 0xbc421a861509b6 0x1fae2ed843905d6 0x335e3058d230111) (w 0x182c044875d11a1 0xe94608888099db 0x282451d83210686 0x1fb2504c8bb1172)) (q (w 0x10e421a8f5305de 0x1f8c3448a09076a 0x1e5426d8615051a 0x232c45f8ced0bb6) (w 0x2392504ccd703ba 0x2c6451384011902 0x22fc2b1875d11a2 0x210c513c1dd1196))) (q (q (w 0x335c30580891412 0x33b60e888809413 0x38ac3888b3b1101 0x136c3088615051a) (w 0x232c45f872319da 0x2c644688a0919ae 0x158c30580890eba 0x16b63f085ac851b)) (q (w 0x182c044876b17c9 0xdf46d14711851a 0x28260328cb68fc3 0x344265bc80b12c9) (w 0x19bc1464ceda246 0x7741da87ea99e3 0xdcc23e8e6c8fd7 0x23d43f588df1816)))) (q (q (q (w 0x2544388828d0d12 0x182c044875d12ae 0x2cec448428d99e2 0x3f4430885ad0b0a) (w 0x24744a887110e46 0x2243ae89570bb6 0x22c4678828d0c16 0x279a146ccf10e22)) (q (w 0xbc421b83f70802 0x176c3ca86150fda 0x176c7e843f783c6 0x1c441468b428f2b) (w 0x182c044875d12ae 0x77426d428d99e2 0x22c426d47eb8bb6 0x1d744ab85db051a))) (q (q (w 0x33c4388860b0112 0x1d1c16986a6851b 0x1d1e36c89790e23 0x15942b380451e31) (w 0x22c607f8560808b 0x1dac347800f1215 0x182c0448cd70cda 0x172c4584979851a)) (q (w 0x2d0e43e89e788f6 0x302e2e985a10c21 0x3c046ee81931525 0x335e23d86110b3a) (w 0x25e4146886303ba 0x335e66b828c99e3 0x335c0ee800f10e9 0x1a3c4bc8cf10cda))))))) (q (q (q (q (q (q (w 0x279e14689e7051a 0x25e44218a2710c5 0x289e305808913ce 0x25643f5879507ed) (w 0x43dc490885510ea 0x19b423d863f0c62 0x279c4bc8a2721c6 0x1a3c30580890eba)) (q (w 0xf9c11543f7851a 0x36f46fb81090216 0x11ec7c0863f0dda 0xa3434783f70b96) (w 0x3e00790f687cf 0xf9c2ed875d0d1e 0x2263058089051a 0x167436986ad1335))) (q (q (w 0x1dac30a86110a2e 0x1dac21784a8851b 0xfde3b58ae907cf 0x12a63b581771cf1) (w 0x1fae43e81c51135 0x22124bcc4110e99 0x6f421782fb1712 0xbec63d8a7a85f7)) (q (w 0x221217dc1bd0702 0x244a4f3c867038a 0x3d8c44d4a279372 0x1c8c3ae8cb115d3) (w 0x221437f8afe98f7 0x172c8594cd79136 0x221466b885f084e 0x4148734cd78eba)))) (q (q (q (w 0x1584556816899e3 0x3563b580d499f7 0xc3c542876b05f5 0x11ec65c42fb8ed6) (w 0x3bac2918fea950b 0x207c23d8a850a5e 0x14be3ac89088a47 0x118400f81c51115)) (q (w 0x3c6c08180ff13ce 0x279e0de80851656 0x176c3918cb1144d 0x34061f987b29973) (w 0x289a687c5c718bd 0x1c543ae819107ee 0x344e3798ab69a23 0x44ac859809d1115))) (q (q (w 0x14e463380bf0b96 0x39f442f80850622 0x221204ec1dd037a 0x26e2633c9e706f2) (w 0x26e63a087231962 0x13c2658c1211c05 0x328a68ac0e501ba 0x136c2b584f70b42)) (q (w 0x169a2d0c6150c22 0x1a42d08efb0a36 0x36c3bc87770f0e 0x3941c640698046) (w 0x11c28086531b42 0x36c4ea889a81b7 0x15ac3c6808904ba 0x1f743d840db8242))))) (q (q (q (q (w 0x11ec257451b891a 0xf8c6c08aae8b43 0x169e37f832106e2 0xfc03485410021) (w 0x5442b3856b0046 0x1a9a3c3c46502aa 0x1a9e52d8d5d0802 0x3d9a3d8c5f111d5)) (q (w 0x13b61ec84ed0ed6 0x1d740bbc3e702ed 0xfdc47447dd8c92 0xb7c81843f78c92) (w 0x11ec0428a830962 0x1dac3248e2314be 0x2a0a52fc381061e 0x1a3c5ef80852172))) (q (q (w 0x297c1588891212e 0x1dac33480890702 0x403c2968eca9947 0x1a3c23d80d5078a) (w 0x1dac651910b212a 0x22433486490e46 0x6a651c7dd07ee 0x148429688051dd6)) (q (w 0x2a140d8847b0206 0x328c4248909124e 0xfda651c6690112 0x344448947dd8fba) (w 0x176c3ee88d511d6 0x5da3eecca30ba2 0x21520bbc76120ea 0xac44af4ca38422)))) (q (q (q (w 0x30e414688f71126 0x34460448563061e 0x6c423d90fd0961 0x34426b3cdf9010a) (w 0x289a688c7dd02ee 0x3b32513c7410eba 0x21440984b30e8e 0x184426d8517223e)) (q (w 0x176c7e88ccf0c2a 0x23ac18b8a271226 0x328c688890d11aa 0x1f7600280890fba) (w 0x36e09080db1c51 0x14b47ce85b51f71 0x26d483d80d5078a 0x1dac33487232202))) (q (q (w 0x1b4c3508d5c9a23 0x136c03185170b5a 0x3f4465b86150c22 0xfdc6888d6d8bb6) (w 0x224391830f0ed6 0x1f7400281490006 0x37414e43f782ee 0x257c06c80e501c6)) (q (w 0xfdc47b88e1071a 0xc044825d02ee 0x244a14ec7dd0292 0x26e478280db081e) (w 0xa7446a88eb1972 0x27dc21c429d8fba 0xe9418b878d199e 0x167457e8cc91c46)))))) (q (q (q (q (w 0x19a432480050c22 0x1f76334889087ef 0x2e4c2ce83a51311 0x1d7438a868f15fa) (w 0xfdc2ee87dd1313 0xfde14e808904ba 0x3e342da90bb1509 0x22439183f72202)) (q (w 0x358c33486490e82 0x262488549b98eba 0x26e6324829d1372 0x23dc4fbcf631125) (w 0x4bc3694cb9853a 0xfc42e8843705ca 0x32e4354817d0322 0x26e438a829d0eba))) (q (q (w 0x43fc3448e22825f 0x145c54249b98c92 0x249a65cc0890c2a 0x23fc5a183b50d7a) (w 0xa744dc8cb90bb6 0x234c34488e88d7b 0x217235ec29d0d7a 0x1af465cc8470d12)) (q (w 0x257a35ec12f053a 0x226a664c8f70d12 0x274618b8f6313a2 0x3ea440d85471c59) (w 0x3c0423a84990922 0x145c2ce84b50966 0x176c04286150c22 0x22466489d111fe)))) (q (q (w 0xa7435e8ca3025e 0x23841fe839c93a3 0xa744e888d311d2 0x4192097c6bd025e) (w 0x18fc7dc90d10dce 0x11ec2e585b51f86 0x44044da8f8d1726 0x1c543ae8d6307ee)) (w 0x10bc04487230e82 0x4bc0a48003053a 0x3f78cd2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9335092931777203462169),(2,1491011),(4,4685909894469454929945),(5,548888),(6,1148557008569901247),(7,1144044063093489790),(8,19949194611137382822494212),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,702641815212294172),(24,66498188942734347585355909),(26,896324638145159302),(34,262474119405294048980687765580),(40,13825794191),(49,21103644608690191195342609218869108761),(52,11327819760854034797621422347156479428705696948230),(68,139099495997527),(69,120960708944025),(75,1067447680156934276),(76,270246217769000985),(77,571992890830741529),(78,633901770907893927031144194078),(79,4422080338314117699579800034803847),(82,1144052860663341242),(85,9445746397715132317841),(86,562980193548083220),(93,292766964819157017),(105,1108003719927685270),(106,1139540462057037993),(109,5152358466307322195485723373846553),(112,51683154124822),(117,15369633990),(125,6789122481387425939589),(138,1008926177124458592),(147,47832917008403),(151,76471273516169390656323608),(161,15369732244),(162,139103322128532),(166,314467601055266492132563820548),(175,2832505015121081938404390483978437978355933337),(176,1108007568822427798),(187,1148557006153195607),(188,8080475631340185878675),(189,75566055071195379099197597),(190,140204712976574),(193,139101979811997),(198,1071983720276615343),(199,562979093835128857),(200,1153061709118496990),(201,125908846813337),(202,292768064666312729),(203,127006747459719),(204,127007553347780),(205,5192928284427723302345138163163288),(210,7564052382712339865754),(214,8523224525001905701000),(216,15369183379),(218,571992890495377430),(219,9408852908469007302810),(233,85764121763857),(251,8301827550826086908040),(257,824258248953725061),(258,140202833838287),(259,1148544913740587177),(260,828755250437603461),(264,1139537711398584407),(267,10773348923201055662084),(274,828761848849604741),(287,10847144907794660253702),(296,138849662396972275202629149292962311643140),(303,19647332235249081842548777),(306,15369691343),(307,8522967767039607234585),(309,66498668522049267655917700),(314,391835709247488007),(326,76473081355678840729092128),(327,7121204408760111628421),(329,139103322169365),(331,1806001728584532012),(334,76471273516169390656585760),(336,12483674284),(344,572008835561480223),(357,15504023716),(374,8412287309746323251255),(381,626455997338361836537926565921),(383,102266461061265),(387,609136323133165828765366542398),(405,9335160511064274591891),(406,42208120885321533519417524968364622004),(411,1139534414541701289),(413,626455393059973521956687487112),(433,855785096552431766),(437,9076653869361651949718),(454,30830818381368988665061396),(455,9076653869361651949734),(461,118210789040263),(462,8522967772538641825847),(463,1153061706366836926),(464,968373436022988947),(470,262463237855265752723526688774),(472,68725651234845),(479,69825095983126),(482,77380587570800888680784041),(483,307041168638452088749129302044),(485,106115557081245),(487,103915996954781),(498,139100570427549),(499,77078356088867930598203445),(500,348491185187354209467999529310646994395160),(501,9298023808193998979227),(507,631425891309060112888416100384),(532,42540468506031001454635932252225306760),(533,139103322210509),(534,139650796011693),(536,127008022667411),(551,9408978994412750373017),(560,828762947488784519),(561,15839568036),(562,6308945987),(564,1139536611954204825),(565,108311694327940),(566,109411205955716),(567,116008275722372),(568,124804368744580),(569,7932928714643804070023),(572,1013422629388877957),(575,125909249466501),(576,125908712800453),(582,1468229558850871302),(590,633902378469982839519979241527),(592,1035945575865442438),(596,76471679101344632388640820),(604,45943830283361617287807000),(605,12913288357932668919838),(607,5839020054),(610,15053020595190753755202),(612,112709740839044),(614,441403896880578610),(615,113809252466820),(617,3210048751038498021398),(618,120406322233476),(619,572025878461669447),(620,8523251547150365327510),(621,53332622811168),(625,1076480171736342663),(629,1153060606586691772),(630,1139516820879220905),(632,1842008532686258180),(653,1328617970402385926),(657,76473007460605163475271696),(660,3579060193705750372372),(661,1153045214564942029),(663,68917036674623336392458304),(673,1801492083522560018),(694,4685864843627626668057),(699,122060220711062),(702,123709488226454),(707,846777347407683732),(715,14765162643),(720,125908041646216),(723,9408978992213727289513),(726,307041169708493860410606764060),(732,9445872513898667016349),(742,9445872513899338244253),(747,436899747496984607),(751,572024229798355023),(754,50033617788953),(757,122407650373614628820762655),(760,1148557006153883817),(769,139653010940118),(771,130857387475110),(780,122060220588185),(783,999917328669024391),(788,8523220013704153186436),(793,15436906723),(812,131404995559591),(813,71637267356225689452093606),(816,8523422683936004055175),(818,140203236368577),(829,1148548761964495038),(830,563017030409134125),(831,118479379190005248588890142),(832,139103322169540),(836,572010484829003831),(837,1639370194458083372),(838,15369732311),(842,5192923325111742881226512359227479),(845,9445872502353862074536),(846,311992928758686608703401328670),(847,1135037413527748780),(849,1013431976714305681),(851,906210495915243815936677494849),(857,5756068777312087449624),(860,1144045712428351662),(865,1040446426176692390),(899,8412584592957033013417),(904,110621398517228527652814911),(908,9445872514449094181033),(912,1144045712428294318),(914,127007553347720),(920,9335083933376122888361),(923,8523220013702877814871),(929,279253417023758361),(930,4685972946511357853718),(931,13503588675189469765710),(939,1153061708313116862),(940,1008912431551160473),(953,1751936540138848260),(954,571987391796207641),(955,1769950938648330244),(956,1787965337157812228),(957,9445602263833815408807),(958,1751958533056086060),(959,1823994134176776196),(960,140203236540582),(961,7748447747163028619411),(962,19948751844240868136501252),(963,20605184110272963695166342957482844182),(964,139102650605716),(965,3285261),(966,51682885427219),(967,1153061707440578750),(969,3252501),(970,572010484829118496),(971,3318037),(972,8301958157414907936913),(973,15053034108739421585474),(974,1906761920631698171574775615373316),(976,3318043),(977,3350817),(979,3219749),(980,3252517),(983,3252519),(984,77078355872688556246302774),(985,1769972931565568044),(986,436899747228819487),(987,1783483730447679532),(988,2555846082366163931527589801771038),(989,1819512527466643500),(990,1842030525603495980),(993,3285297),(994,77078282130749907755303060),(995,35737282273297),(996,122105418783585388170838045),(997,1148556458747240655),(998,232759023551496071958751133700),(1001,105015844151468),(1003,3350847),(1004,139103322169477),(1005,3252551),(1006,15301664798),(1008,869298094323531929),(1009,14942340130748496445506),(1010,14610298737421724516418),(1011,1787978535861379090),(1012,3252585),(1013,1144000075715584033),(1014,32039854998555396720312336),(1015,3318109),(1017,3318111),(1018,1013416031312847008),(1019,262472305979671133941301526556),(1021,80273342496875),(1023,628911624662493794067850821662),(1024,756685010740740136),(1025,1026900988382969956),(1026,864771401797632064),(1027,9335083947121561804964),(1029,8523702366),(1032,1134987379439861884),(1035,1143994578694602878),(1036,963850593599782998),(1037,819735405523927094),(1043,5132058764535627386361821307043992),(1045,7932955736241568268438),(1046,657604719426961424),(1051,1033125766064871882756),(1056,140204712927380),(1061,15436906537),(1062,684627416702812184),(1068,17613609726801645310645872814238875652),(1072,990891434092576900),(1077,391835709717291015),(1078,569517405582540486678446145689),(1084,609121813809266260121466642452),(1087,126459139194896),(1093,80273342496798),(1099,68726725271643),(1102,1148524020201070752),(1103,981897982156013608),(1104,77380661294714143680905388),(1105,9408979023550479794357),(1106,9335065912380409315476),(1107,1035908187637710950),(1108,1108003719121903763),(1109,454893802491289620),(1110,14942159953224739758086),(1111,981897982156251301),(1112,120959433679001),(1113,454892702778163205),(1114,9408979023553500029150),(1115,9408852909568585629841),(1120,1008886589873487968),(1126,864776896872185889),(1132,810728206269186100),(1138,436884902143983641),(1142,828746454143139973),(1143,1153060606787821713),(1149,1108003719927357575),(1153,127008693756039),(1159,4095641094161963606038),(1163,139103321620614),(1165,1134992872366907445),(1167,2150098844208105591415719610859524),(1169,2150098844208105591415721020260358),(1171,16980418708),(1172,15369633928),(1173,15369773192),(1175,68915560935102387431063700),(1177,125909181988997),(1182,55617340012335922936791142),(1188,15101116612),(1193,9297848144166145523836),(1197,139103590686896),(1201,292763115857379348),(1203,77380587534781986460999806),(1205,292766964819165215),(1206,292766964819157021),(1207,6936804533563372576901),(1208,69827377741886),(1209,572025878461472799),(1210,6383316631413488566420),(1211,140200686117036),(1212,572017632124198943),(1213,562985691106394148),(1214,436896997308620825),(1215,869298094323679385),(1216,869294245831483545),(1217,1148536116574019782),(1218,572025878662799391),(1219,436884902144081949),(1220,9408979014198187532320),(1221,130857387319462),(1222,1153061708313116883),(1223,9445759909613526188128),(1224,66498963579883003948712076),(1225,67624126308374),(1226,572008833413799961),(1227,51682885394454),(1228,810695765172363287),(1229,1153060607593291950),(1230,34088551882774),(1231,391847256133115935),(1232,9445872500153966395561),(1233,1148539965200285846),(1234,69827377725500),(1235,6936791021115222950025),(1236,5839020087),(1237,14094073989),(1238,14094344325),(1239,16845807749),(1240,1004416529646256264),(1241,292764215905853465),(1243,833265447134036008),(1244,76775202080538327689912385),(1245,120960373399705),(1246,106114214838425),(1247,8412706190147039068313),(1248,1153045214430232721),(1249,274854729019115366590001463342),(1250,869283245211238424),(1251,140752589668572),(1252,8117414157133615865989),(1253,1148557007965921461),(1254,9408852909568585900192),(1255,7932847631706153353351),(1257,139103590695108),(1258,572017632124526614),(1259,833250047998476328),(1260,833201119059836952),(1261,1108012517094514854),(1262,127008023134358),(1263,184665178586120209),(1264,833265441161150488),(1265,14765670605),(1266,1153061709319864508),(1267,6789163011581290135585),(1268,572025878461554743),(1269,77379701933420670235254944),(1270,6641530511650326749316),(1271,126459139850336),(1272,869283249036443676),(1273,725165861937610782),(1274,55616233081574212350754844),(1275,8485961694400538484791),(1276,84122639171612),(1277,1112492474403037332),(1278,106115355779241),(1279,14765629588),(1280,9445602263833614033056),(1281,140752589652128),(1282,30240126828564),(1283,6450078629181955299417894513049630),(1284,123615875086324775648419849),(1285,819739254820618292),(1286,1153060608197492924),(1287,833250047998459944),(1288,1143998427991883828),(1289,262470492037476332793191841836),(1290,47833453633555),(1291,846777897163399315),(1292,103366442524819),(1293,109413554888838),(1294,9445602264933595545769),(1295,118210855846020),(1296,77076068480927015890034836),(1297,103913848496181),(1298,9445872513898734166197),(1299,631425891677621186795227504693),(1300,869287647956377735),(1301,14765711508),(1302,391843405828882440),(1303,9334921799941246754983),(1304,8523287566048020906046),(1305,855784545856987271),(1306,1026940575633997924),(1307,9335088452913232085016),(1308,139102315061396),(1309,833250047327371304),(1310,13758939272),(1311,105015844151461),(1312,833250050884157480),(1313,9408979012556504359090),(1314,9076626847212990808211),(1315,13758603411),(1316,810717757753974836),(1317,8523224525001905586308),(1318,1071983718196240553),(1319,7010591510958125162646),(1320,140200551833772),(1321,120959433859220),(1322,7895931627206777421888),(1323,869295894495002760),(1324,125909182128261),(1325,69825498669118),(1326,950360688727212182),(1327,76471679353585798369566774),(1328,77075773324008039138902151),(1329,15369142419),(1330,1040432680804884615),(1331,14094540948),(1332,9298167939327006572692),(1333,1071980420332527792),(1334,1153052360450875589),(1335,9445746390018014355616),(1336,9224371956933029240979),(1337,869294245496037512),(1338,1148524020133863584),(1339,1153060606787821737),(1340,8412165710906445537335),(1341,85771571437601),(1342,689133764974657566),(1343,7932928714643804045462),(1344,9371635123209427206198),(1345,869295894495019144),(1346,125908041408665),(1347,563017030140600349),(1348,563017030140657693),(1349,9076816019291618558130),(1350,13758603412),(1351,13154000905),(1352,828750302635278481),(1353,8449559153044570308740),(1354,135254830145686),(1355,571992890495352870),(1356,6789122481387425824901),(1357,15101100168),(1358,15369781412),(1359,13758922888),(1360,1679496),(1361,571983915489803958286568579094),(1362,83569393803297),(1363,32989308690452),(1364,14094467165),(1365,9445881522749001547998),(1366,887309742174822532),(1367,139100905971886),(1368,32989040255012),(1369,828762948898160788),(1370,572010484829143110),(1371,139103590695117),(1372,34088551882790),(1373,77380661164111953510400169),(1374,9224412492627606724791),(1375,16912310364),(1376,571992890495377446),(1377,1153060607593193645),(1378,1013416031379972253),(1379,9445804942310728138925),(1380,140753461969069),(1381,9445868003702574022860),(1382,140204578291884),(1383,436896994691325960),(1384,114905475416096),(1385,9445868003702573760684),(1386,436871705521209361),(1387,38387896237737305700835372),(1388,391848905400533023),(1389,846777897297813668),(1390,1040433780048076967),(1391,130300517498972),(1392,106115557138606),(1393,828761849185280148),(1394,1148524020133961878),(1395,4685909891719199383577),(1396,9371513496329653854263),(1397,563009333223759925),(1398,864776896871931929),(1399,69825297104947),(1400,8523220012053610373207),(1401,9076766467043145515040),(1402,247720521641435143),(1403,9224227824150620070042),(1404,81915763957782),(1405,423386199231766547),(1406,140204712960220),(1407,5192928284428498070104232443756724),(1408,69820151979125755559075862),(1409,30240126844950),(1410,13960323208),(1411,391851654179504150),(1412,125909249327237),(1413,238708374114467845),(1414,68725651243059),(1415,563000534983155732),(1416,4989928379746658507590548987314196),(1417,864744459064320025),(1418,125908846616709),(1419,120960373522453),(1420,9371909852130196578344),(1421,1126035161940942995),(1422,8523260544995784310824),(1423,6789122479188067024919),(1424,7674606730971398152334),(1425,292764215905927199),(1426,436900847075713053),(1427,1108009767241474203),(1428,53199193175658590463164552),(1429,828755250907390100),(1430,292766963879641105),(1431,67626274054214),(1432,623979815286658158755778363540),(1433,6789194547778630516869),(1434,114362363879557),(1435,14430011540),(1436,562985690770677785),(1437,572024228724351007),(1438,140753461944496),(1439,77378373754333815486283921),(1440,8522967772538641768473),(1441,9372085526054527025180),(1442,1040432130579177619),(1443,139650863194285),(1444,117657945956485),(1445,9076811512392852299974),(1446,1108009218089869510),(1447,15101075613),(1448,118210789040275),(1449,135254360244374),(1450,77077322904563873509220500),(1451,9408965501208202059959),(1452,8412562077158187901096),(1453,74356280539203979342659716),(1454,314470321470415540720478142508),(1455,824251651548455047),(1456,1040455772025577638),(1457,69521019982603231002017926),(1458,828754151395762311),(1459,6789217068524942598277),(1460,572025877991710751),(1461,139653278924926),(1462,77378373727311667630678161),(1463,828761849185206425),(1464,1153045214430601376),(1465,1153045214564835488),(1466,1153045214095073440),(1467,9445746396066401747101),(1468,4990042272347147856988088550359193),(1469,828750302903738501),(1470,9445881522746383900855),(1471,828750302635278469),(1472,115458654150789),(1473,633901772310026670653931184297),(1474,9445602263833815474336),(1475,8523251547150365376687),(1476,9445872482560169549984),(1477,1153060608667295932),(1478,9408708773487305965734),(1479,6936804533563976507539),(1480,141304223744096),(1481,1153060609606852796),(1482,571987392802971689),(1483,391843406298685448),(1484,115461875736729),(1485,869287647553724564),(1486,77380661366797577248817318),(1487,1022420481855627428),(1488,1022418282630906004),(1489,118210654806169),(1490,77380661420849018577494191),(1491,140753462108336),(1492,1013430327111630998),(1493,126455917215785),(1494,1148541614467629206),(1495,127008761372838),(1496,127008962699430),(1497,9445602261633180622909),(1498,990907380098572422),(1499,8523224525002509566087),(1500,47832447107091),(1501,628947895979257966596365402260),(1502,5192928283519737489895976628191366),(1503,8449437547608159715461),(1504,9076874545743393079471),(1505,756652568838610967),(1506,9076626847213997645974),(1507,8523251547150365401238),(1508,1148541614467727510),(1509,117659959222405),(1510,77681785940469776760602760),(1511,9408668240540769550486),(1512,391848905400434719),(1513,77380661434325182239285396),(1514,1148553160883183793),(1515,9076748448252428738710),(1516,101167217836179),(1517,15101116552),(1518,15369781453),(1519,139101174472878),(1520,1108012517093662791),(1521,1135011022027219100),(1522,125357210992681),(1523,9445881518900173586611),(1524,1108016365720871110),(1525,69827377872958),(1526,127008693616775),(1527,572025877991792671),(1528,1148553159809441964),(1529,9298194926832661831741),(1530,9408708772936409096342),(1531,114362363879569),(1532,572025877991768095),(1533,125355601207437),(1534,563003286043746333),(1535,623990997887383082222459519124),(1536,1153052361860325581),(1537,1148541615004549255),(1538,1008890439170834528),(1539,6789217058628868120709),(1540,292768063861022749),(1541,436899197472735261),(1542,8449437547607555735699),(1543,9408668240540568223894),(1544,571992890830749727),(1545,756688860038086696),(1546,571992890360979485),(1547,1153061708178972848),(1548,391848905400557599),(1549,824242854582878340),(1550,828761849185247365),(1551,8301904129062719357064),(1552,810733703222796349),(1553,63777626210742464689619076),(1554,1153045214564942031),(1555,1153045214430617760),(1556,116011698274436),(1557,32947139744644019507281964),(1558,140203236155558),(1559,6752265019837868179496),(1560,562985691240456221),(1561,6752319063033396625460),(1562,77380661335271279808610473),(1563,9335065917328211706009),(1564,139652338819167),(1565,77380661164109754017374368),(1566,846777897163571333),(1567,633901773084911518939671339176),(1568,14647012062339038109700),(1569,1130538760830238870),(1570,76473007717332334281031812),(1571,34088551653395),(1572,120960373399709),(1573,9445881522747390746814),(1574,869299739899117598),(1575,869298094457921700),(1576,391851654649405465),(1577,1153060607593193646),(1578,99515802632259),(1579,140202162667727),(1580,16980263117),(1581,120960373399685),(1582,563009333559263261),(1583,981897982156210240),(1584,69822679752751),(1585,391843407506776071),(1586,1144034165945630846),(1587,6235688600986754228254),(1588,1148557008100139191),(1589,9076667383459068944534),(1590,69825297080351),(1591,76774722469722402436710526),(1592,279253416822431769),(1593,16912310332),(1594,311992928795602618697247981598),(1595,8412530502476195242009),(1596,8389484636),(1597,9482765933868177088567),(1598,68725651243067),(1599,69827176046639),(1600,69825296998447),(1601,9445602264933595422873),(1602,15503966423),(1603,106115154485405),(1604,122060220588182),(1605,1148557009711120606),(1606,1148557008100319422),(1607,1148539963723669685),(1608,9298127387684947132540),(1609,30239858483222),(1610,85768417058849),(1611,68725651284027),(1612,1139516820879220884),(1613,1153061707843240112),(1614,1139516820879220900),(1615,1153045212618367129),(1616,1157525168114368566),(1618,13893140616),(1619,864760953282494519),(1620,77380587498732848476881044),(1621,1153060607593316540),(1622,125909249589357),(1623,42540468506032815876382984386812502081),(1624,3209981195944173215769),(1625,5608377720134768689176),(1626,130857387729111),(1627,17046528094),(1628,76773504844972258383896600),(1629,108864805675144),(1630,103908211408928),(1631,572024229395554336),(1632,572025876515348512),(1633,120960708944029),(1634,108312969494662),(1635,562985691508899871),(1637,69824827285535),(1638,15503909014),(1639,423386197420032007),(1640,7932969250889076744342),(1641,9297974246605583335548),(1642,1148544913002389673),(1643,42374274369935739536986296026916962332),(1644,118210788319255),(1645,563017029805154349),(1646,247725469846462489),(1647,1139536614437535948),(1648,2988516668874395099151),(1649,98967322140813),(1650,1153061709319471277),(1651,67706598095883976588689504),(1652,981902929958592644),(1653,33551602663459632861003820),(1654,1237835655191587785307305903890138007039492121),(1655,9076653871010986516646),(1656,76471347316702669368926344),(1657,125357211312192),(1658,14905446628855839596585),(1659,571992890025566240),(1660,127008761110703),(1661,66497709304866584105386116),(1662,981902380337037398),(1663,77378373745326616365891759),(1664,118780872779649556926545964),(1665,125358687567913),(1666,9408947493957323702462),(1667,118211594346631),(1668,21103644601263457654040081686669410348),(1669,9335115471767049961629),(1670,69827377856572),(1671,9335047916675275423808),(1673,139103590572237),(1674,15089733919008555704326),(1675,9445872513900009193649),(1676,16980385952),(1677,127008023117960),(1678,122060220211335),(1679,8523265057949247438998),(1680,1108012515215138985),(1681,1157564203729944616),(1682,1153060609606516909),(1683,572010485164277791),(1684,127008694296791),(1685,119688342092277903713206338),(1686,135255434059942),(1687,14429618269),(1688,14429167637),(1689,9408708772937214402710),(1690,121502545199136),(1691,563003284902903825),(1692,563003286043754525),(1693,12953534641),(1694,8523395679381877997718),(1695,6641399871521232945177),(1696,99515802632220),(1697,4624854909797813294788254985568404),(1698,562985691710226461),(1699,14429888645),(1700,114362967720069),(1701,127008492937366),(1702,114362498031751),(1703,114362498031749),(1704,74357461319984127709347974),(1705,13288743047),(1706,13960265861),(1707,115461875736723),(1708,936857587298787463),(1709,122060220588167),(1710,69826371084375),(1711,69827377872990),(1712,572017631654305817),(1713,140754603188429),(1714,828761849185288349),(1715,127008962322585),(1716,963817602948472855),(1717,292764215704543254),(1718,348491350285925722158412243342094244249625),(1719,418473906098319514725744058388),(1720,463906499438460975),(1721,144296838723706290810476723457673614475268),(1722,9408979023550479794359),(1723,15436906664),(1724,828755251309903921),(1725,77078319199902630703136940),(1726,1148547662855405744),(1727,7084360442062221770777),(1729,130300517253180),(1730,140202431144134),(1731,563017030878896181),(1732,119859250946199),(1733,571992890830938144),(1734,828750302635163781),(1735,1035945575395221638),(1736,1035950524204638342),(1737,66800826271056817103773832),(1738,6198795139782940852264),(1740,1139548160517742812),(1741,122601385640006),(1742,125909249368197),(1744,3763487110841554223108),(1746,6789217058628868055173),(1747,140203236270257),(1748,1153047412648550576),(1749,9297915703655429546024),(1750,64985961599428849659052072),(1751,9076798001593969991833),(1752,572025878662602781),(1753,1026890540740436023),(1754,15235514516),(1755,1139516820946346144),(1756,6789122479188067098757),(1757,950343643813716100),(1758,124809335308436),(1759,828750302635262087),(1760,292751019887214600),(1761,120960977502356),(1762,436896997979987999),(1763,129757876101284),(1764,129757876101316),(1765,990886487297138836),(1766,815243901531111464),(1767,391848903789715464),(1768,8523224525002509721750),(1769,609136019573626447386241253544),(1770,140204712665245),(1771,127008023118020),(1772,15369609380),(1773,144295676237479092629783422816950273032236),(1774,15369732306),(1776,6198813155830516449320),(1777,1035925232349929606),(1778,569509848836932696514374058118),(1779,140753327890608),(1780,824255500174696583),(1781,563003285842878496),(1782,563000535318634528),(1783,140752589668512),(1784,9335088447419096809500),(1785,391858252256043033),(1786,53332152967199),(1787,1139548160517439645),(1788,127008962322565),(1789,9335092958717722132648),(1790,9224480049372071608498),(1791,14765670533),(1792,7268863942938726662278),(1794,436878302859436054),(1795,436884899660742676),(1796,140754602811568),(1797,140751381332143),(1798,77380587377133459179102368),(1799,1153061707239112879),(1800,571992890830938160),(1801,436900847075713049),(1802,1153051261006373040),(1803,1139516820879220889),(1804,436899747228540957),(1805,16980435173),(1806,14765236357),(1807,118211258417287),(1808,252559716987521837668862312452),(1809,126459139506230),(1810,828755251310133381),(1811,562985691710398496),(1812,423386197419933718),(1815,1144037465621504206),(1816,135255434215631),(1817,140203236540623),(1818,963860487056687190),(1819,15301369897),(1820,6789217066326187810969),(1821,572025878327336989),(1822,1153060608667033757),(1824,828755250437603476),(1826,1040449725517054102),(1827,15301664835),(1828,1153060609606557853),(1829,1040432680737775752),(1830,15369650324),(1831,8523251547150365376678),(1832,262463237744553761983627837444),(1833,571987392802840601),(1834,1076486769141743812),(1835,135254830145734),(1836,1108007568553951367),(1837,1148548762367180998),(1838,17614096561584327188230061121174118446),(1839,140203236311206),(1840,1139536614974202025),(1841,8412724217738882654304),(1842,9076838540037124972679),(1843,1153052360450580625),(1844,32989040254996),(1845,436884902144081951),(1847,572010483352567839),(1848,887308094182588581),(1850,139102315061401),(1851,16980304077),(1853,1040457421293019305),(1854,79171347292193),(1855,139102650605721),(1856,981897982155882520),(1857,99516138307731),(1858,123709689569415),(1859,423386197889835033),(1860,9445872513898734149806),(1861,238707824627228694),(1862,572025878662783005),(1863,436900846270406673),(1864,15101214925),(1865,8264713354956952313881),(1866,563000534513369133),(1867,391858251249369095),(1868,9445881522746383933623),(1870,8412679160296561352741),(1871,130855843766437),(1872,572004985794191385),(1873,1139537714687156393),(1874,2028404386586195586886435954900998),(1875,436899747228540953),(1876,74356059178275094828277929),(1877,9076766473646994022553),(1878,100617462030469),(1879,3468379737510098706453),(1880,6789217063577542893701),(1881,1008926177124515936),(1883,950360688592978068),(1884,32039854998554296873140240),(1885,262474421489161483201370275844),(1886,1031430430090764457),(1887,292768063793995808),(1888,15503908959),(1889,563003286044024861),(1890,9113718494294776807577),(1891,3579060193706555678737),(1892,15369691284),(1895,6789217067426303516838),(1896,77380661366775030481551392),(1897,77379554359468630516039833),(1898,77076142303916159324823576),(1899,572025879535558743),(1900,702645111263338520),(1901,572013781216305199),(1902,130618134431408136),(1903,122060220588179),(1904,125908847050900),(1905,1148557009710751933),(1906,761196308224721044),(1907,572010485164728352),(1908,995408230879887496),(1909,16980336836),(1910,115462479855749),(1911,3800452665381587591199),(1912,828759099802173573),(1913,7121289988699581685929),(1914,9076622342514455814294),(1915,7933050317332106633369),(1916,1031427681043259561),(1917,119687567288493311217205314),(1918,1031424932129742981),(1919,9408965508355497320620),(1920,14765203589),(1921,120960239321221),(1922,391847256133115929),(1923,423386199231815705),(1924,572004986935042073),(1925,828750302903738518),(1926,8707894651362471149736),(1927,9371909829592087273534),(1928,81917307691044),(1929,15301697639),(1930,74356059178275094828253334),(1931,454896551270432809),(1932,32040297760945562395926534),(1933,828750302635253896),(1934,21104030036374498170841165133007650847),(1935,139625333820366856),(1936,68726724976693),(1937,950363987329343654),(1938,8301904129062719258757),(1939,144296838723706290810587421937615168020501),(1940,9445746396615688069265),(1941,9445881521099197178046),(1942,423386197419933721),(1943,4685909891719534927897),(1944,69827377856604),(1945,9683596973179999703731512337621482112832281657348),(1946,549493036447842323),(1947,17614339905927684190041041413173665798),(1948,631425892895673813543597318276),(1949,968375085223272584),(1950,1013431975908999325),(1951,9076653868811761819798),(1952,2150098843603716468584700197396484),(1953,103908211294240),(1954,100617461989529),(1955,17614096554156082120614521895129235460),(1956,470472832268402796639185682566),(1957,68723436593188),(1958,4612122903329531928601),(1959,391843405828792327),(1960,262474118076930293647676858374),(1961,14905541226988472623148),(1962,20771398479259925572409339057071931438),(1963,1062975419496824969),(1964,1139533865859792992),(1965,4612100383681993433110),(1966,9408663735840623763606),(1967,2251609936497483573855380341899308),(1968,2150079032935904534211003999731716),(1969,436896996973273119),(1970,119687567144360528807575596),(1971,9445602264933595521193),(1972,17614238560735380151424580822902341649),(1973,59849059631501881341321236),(1974,869295893689606294),(1975,9445872502354130616416),(1976,138546988802140),(1978,123315119627687931564097602),(1979,139103053660188),(1980,140203236565190),(1981,9408695262138332397718),(1983,7121267459154894831764),(1984,139103590449316),(1985,14610298723676822274079),(1987,119687567144360529008975916),(1988,68726725247027),(1991,7121289988698641997972),(1993,141304223498304),(1995,1153061709118496958),(1996,9445881521098123124919),(1997,76167972019532010070442038),(1999,628950012780200493316701388825),(2000,98530332310453589293457414),(2001,9334935305786890158132),(2002,77077323039681759478710324),(2003,14905446628856175190060),(2004,981897982156128310),(2005,1135026966690889852),(2006,1144038015041675390),(2007,1035947774888738918),(2008,83568722632727),(2009,9445881489759290073248),(2010,7121294493398921978023),(2011,1148548212476879039),(2012,981897982156111924),(2013,77380661164111953577451680),(2014,125909249400996),(2015,125909249401001),(2016,69519950026403262925840521),(2017,125907236135081),(2018,633902378470239596923796766773),(2019,9335065917328211648672),(2020,9445602261084029583517),(2021,67623992074276),(2022,77380661429847974045417676),(2023,16616688747296235092697038377055305734),(2024,4685909895568966672416),(2025,6198808639032118452264),(2026,1013409433303359641),(2027,563000534983155748),(2028,123708347064473),(2029,8154325625040229892121),(2030,101166412513425),(2031,5608458752490387791896),(2032,144128933447737351),(2033,12483698857),(2034,837762450564874376),(2035,391842306719981593),(2038,6678405983748827086872),(2039,454899300049502253),(2041,1148557008704037033),(2042,106115691372716),(2043,1040432131384615062),(2044,8301796027828255506580),(2045,10847144917140509089798),(2046,10847144930335655264275),(2047,8523251547150365376681),(2048,633894821650741259777816928425),(2049,869295894495019143),(2050,7121271975399979548807),(2051,6715317457702084681753),(2053,490925348289396781),(2054,572024227247915055),(2056,564558995337248886891071504553),(2058,572010485164269597),(2059,76775866172376166591283348),(2060,9076667382909313130665),(2061,4989928379747691980159077558444063),(2062,58337460022479933414908054),(2063,756674562225528872),(2064,1108012517094187174),(2065,391843406298685460),(2066,1139534415548121233),(2067,139103321989273),(2069,633901772826603069157905178793),(2070,1139548160047980764),(2073,6936804533563708219540),(2074,572024227046481959),(2075,252559716987521837668862337028),(2076,9445746381770603176093),(2077,9408866404422468894877),(2078,9335065932723052249140),(2079,1035945575193837702),(2080,9445881521098727366875),(2081,129757741392005),(2082,135805055565988),(2083,20937491027505779936238007667455672342),(2084,1405091241687656415246162025162602923925118998),(2086,140753327726768),(2087,391848903789715476),(2088,9445881489758484668569),(2089,77378373727307819205763225),(2090,1004407726102994969),(2093,270245116042616837),(2094,307041168638461097597651427356),(2095,9335119960524209971369),(2099,436871705521192977),(2100,103907405889556),(2101,42540285907390561996526975170991505576),(2102,15503843494),(2104,140752992198832),(2107,9076838540037124710535),(2109,1153060608197271740),(2110,125359358738473),(2111,125359359328352),(2112,8523251548799699968166),(2113,7121280983148990349448),(2114,9408879933363091505321),(2115,125354526449688),(2116,98967321616436),(2117,125356406538292),(2118,139653278580777),(2121,8523265057398753271955),(2123,9445872482560504528926),(2124,90713400713236),(2125,130857387548838),(2127,100061396803607),(2129,1153048513300791471),(2131,9445872502352050094257),(2136,69825498636355),(2137,1153060607593136285),(2139,140204712976567),(2140,140753327480999),(2141,981899631423553588),(2142,1148557005885464733),(2144,9335183040058936975532),(2147,2150098845719558045365482201071620),(2150,68009751991577410062631048),(2153,1148544913941913775),(2154,270245118056177705),(2155,140204712976577),(2157,114362498097287),(2158,123709689569413),(2160,1139516820879048857),(2162,9408852910117267865652),(2163,76471347316702669368885384),(2164,9334881263145949929620),(2165,15301156894),(2166,15302197278),(2167,126458870956128),(2168,126455112728600),(2169,125355601100824),(2171,139653413142654),(2172,125356539822121),(2175,139653413634174),(2176,126459139489844),(2178,8523283071797061427332),(2179,499956189795901522),(2180,76473044444180145037426716),(2181,126459139260440),(2182,76473081315149197694148756),(2183,125354795393052),(2184,8043708269819782529054),(2185,1153060608063275196),(2186,9408879909723121746089),(2187,9408879910273145995433),(2188,314473645979557527896218501152),(2189,391830761445163027),(2191,551275048751903001356574278560723528859654),(2192,423386199231766535),(2194,1153060608667255003),(2195,8302034753246746378385),(2196,1139532215585407016),(2197,16979828883),(2202,1153048512159940783),(2204,120959433744517),(2205,125909249785989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728056 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec06c8dbd0c7d 0x4846588e071f3e 0x192c55a46bd8c16 0x18c2d6853f1aba) (w 0x176c3ca800909b6 0x1a3c35e88f911fe 0xa7400287231372 0x23a235ec3f7025e)) (q (w 0xfdc35e88d315ce 0x5521fbc12f053a 0xfe41a9825184a2 0xe344ce80e501ba) (w 0x23dc4708121062e 0x52400183f7000a 0x22412e829d025e 0x1ec43ae849c825f))) (q (q (w 0x14bc429429d8112 0x21241ec8b9e87ef 0xfdc23482211cc2 0x18021fbc25d13c2) (w 0x10a42da82f91c16 0xdfc0428caf21d2 0x10bc2b18853020a 0x182c044866907ee)) (q (w 0x11ec7c043f78eba 0xbb44ab44298442 0x22421488f507ee 0xac484b42ed8cd2) (w 0x255c1ec876b0bb6 0xfde04484291212 0x388c65083d920f5 0x1c8c14e83f711d6)))) (q (q (q (w 0x23921fbc6690c92 0x382444882e507f6 0x358c65785b5146a 0x141c55544698eba) (w 0x201c373902b0d5e 0x8847308afd1726 0x23d224ec75d0e2a 0x19a4044849d08d2)) (q (w 0x26e2176c3f705da 0xbb41fb80890852 0x1d6448542ed825e 0x414886442990aa) (w 0xc3c2ed828c88d3 0x11a44248cb3051b 0x182c39189e10852 0x4bc197808904ba))) (q (q (w 0xac4449442985da 0x244a24ec95f0bb6 0xcbc24e8b410952 0x23fc14688f68953) (w 0xa7421484a911d6 0xa36176812f0112 0x20fc214c37f08d1 0x4bc04489f71ec6)) (q (w 0x23da234c28d05da 0x22423488470852 0x642234c2ed025e 0x1d740bec17d20aa) (w 0x146c6f944a98e2a 0x1a400885411ffa 0x1e1c0118f4f0bb2 0x2594090815102aa))))) (q (q (q (q (w 0x1c8c4fb84a91682 0x1a6197808904ba 0x22142ee811b0f0d 0xcbc044825d0e46) (w 0xa34234806911f2 0x1a61768005025e 0x204c3a386a70089 0x185426d811f223e)) (q (w 0x1e542ed80090f0e 0xe0470689bc808b 0x242a097c30f0ed6 0xac406d428d99e6) (w 0x4bc87f910b0bb6 0x224880828d07ce 0x3bac2908c5e81b7 0x11ec542812f18b2))) (q (q (w 0x38f429c8a7a85db 0xbb4424876b01aa 0x1a3c23d863f0de6 0xbb604481bd01b6) (w 0x35471e8539103d 0x72c0f088870ed6 0x36c34782ed03ae 0x127206dc1bd0112)) (q (w 0x1a406d829d07ee 0x211c71e900681b7 0x23dc7118a5f0d1e 0x1c8c06d88eb1942) (w 0x221a06dc0690112 0x289c48985db0562 0x224108812f11aa 0x4be06d8069037a)))) (q (q (q (w 0x27841f284291db1 0x1a409782b184ba 0x23aa097c0db0112 0x84409789d705f6) (w 0x1a4044825d0562 0x2d04442412f81b6 0xc0e5829d1136 0x1a406d812f0292)) (q (w 0x12cc0298d8e8007 0x21fc04285391642 0x1a245a14053a216 0x22429185cb15fa) (w 0x32e42e58afc81b7 0x14c0ee80db107a 0x1a40de81e303ca 0x14e00185630112))) (q (q (w 0x7440f18c67108d 0x1a4001808900a6 0x1a2463d809c80a7 0x221410881d10112) (w 0x14c034800303a2 0x2742148aa4813b 0x1a4044800300a6 0x6c6898c588007)) (q (w 0x3bac25885050942 0x14e23d8085150a 0x417c5c186b90d99 0x1dac0bb824117be) (w 0xa340428a83061e 0x14c001808906f2 0x35b2034c0890ac6 0x43fc0de85db08ca)))))) (q (q (q (q (q (w 0x1dac0bb8db72202 0x442c2768375061e 0xc0448723051a 0x28bc83d409d80d2) (w 0xdd43b58ff506ca 0x4be7ed8afc81b7 0x5de29f91071ab9 0x184426d80630b59)) (q (w 0x2c4c031c5db1fa2 0x4bc48985db02ee 0x243448588d51092 0x1b9c37a80db1202) (w 0x11ec7e187310c7e 0x1c8c034809d0d1e 0x343a034c0030112 0x20146628f011dd6))) (q (q (w 0x41b44de81ad0cc2 0xde45a280850852 0xbe489a409d8492 0x3e42ad40db98a6) (w 0x1cdc489412f8a92 0x3fcc04e821109da 0x276044800300d2 0x3a8c31f91050421)) (q (w 0xa7634786311bf2 0xc0448069013a 0x10d41f88afe80d3 0x1d7437f842f0ac6) (w 0x1cec3578f76813b 0x2741d283b51f8a 0x10bc1a587150eba 0x2d7c1828230813b)))) (q (q (q (w 0x12d4079846b1bd2 0x167428b8f0119f6 0x43fc2ed86110c2a 0x1a43059101013a) (w 0xd2c1bc89e7010a 0x21467880890006 0x276001808906f2 0x151c158c01708dd)) (q (w 0xd5c1398a431c12 0x1bfc38a8b1b048e 0x21e2176c75d1ac6 0x443c88442fb81c6) (w 0x335a1abc741217a 0xd5c39d859d0f6a 0xc1a5860b0ac6 0x1c543a08069085e))) (q (q (w 0x44458843578eba 0xed417d815105da 0x22437f835701c6 0x44040f186330006) (w 0xbb6034809d2216 0x35740bb840119d9 0x185426d806314b6 0x1e5440590b10012)) (q (w 0x440417690ff0bb6 0x27488581e30e46 0x154c39d406380d2 0x1d742d38a4317a6) (w 0x1120bbc3210e2a 0x2244334892112b2 0xcbc0bb90ff1d42 0x27488581e300c6))))) (q (q (q (q (w 0x22412e87230c66 0x281a022c0690006 0x1f5c36782a50d42 0x145c1728c811ea6) (w 0x10e421a84c50fc6 0x302c3ca861509b6 0x42c40ee83b5182a 0x11c2031c5db1016)) (q (w 0x16d45be801d0036 0x1d7457e89e51ac6 0xed419c409d8d1e 0x5de42e88e901c6) (w 0x18c176cd3f1089 0x35ba031c20b02ee 0x36f412083a501b2 0x78c2e58d0b1bee))) (q (q (w 0x1bb442e88e910fa 0x1cf406c906882ef 0x20f21abc6ed1b7a 0x182c1ab85cb1f3e) (w 0x274031817705da 0x3f0c7c0863f0416 0x158c23d80532086 0x11434780690006)) (q (w 0x90414040638112 0x3be41e88aaf1fc6 0x11403183710442 0x802022c0030112) (w 0x40c7808b2b0b96 0x2d143308fdd0c52 0x10bc305821106f2 0xc022824900d2)))) (q (q (q (w 0x1b0468b40638112 0xa1c873833b2182 0x15c0248b470c0e 0x3fdc7f987030c52) (w 0x9241b883211c9e 0x3484252855c813b 0x152407c90e721d2 0x3ab41b88703013a)) (q (w 0x1a42178063013b 0xa740448003008a 0xe0018089008a 0x1e943b989250ef9) (w 0xc6418d811f042e 0x5444b183390592 0x38c21c84350666 0x416c0ab4045876a))) (q (q (w 0xed4071804500c7 0x420c20d9080808b 0x1c5c705860880d3 0x22651289cb05fa) (w 0x151c86d84930c11 0x4144dd89171082 0x1da42de89c70a6a 0xa7600190ee82ef)) (q (w 0x16f46cc86ef1bb9 0xa766bb868f053a 0x2a4a176c5bd0855 0x134255433b8206) (w 0x284442e43e7896a 0x10a600189ee87ef 0x29dc2858f3902bd 0x271c7ec8f0102ee))))))) (q (q (q (q (q (q (w 0x158c68c853505da 0x442c0018f930b7a 0x1822215c429053a 0x66c14f9011065a) (w 0x16f431985631336 0xa7e288829d061e 0x29dc14f808918a5 0x14d44e38a03174e)) (q (w 0xa7e14e8563061e 0xc7c9842b0292 0xcb614684290b7a 0xfa63b489a107d1) (w 0xfa4215c76912cd 0x1196086884c87d3 0x11a64e38d911fb1 0x29dc249817702bd))) (q (q (w 0x14d44e38fd908d2 0x57e68c87690b7a 0x271c0af8c0308d1 0x16f4885876905da) (w 0x5de14e85630852 0x10a6290852d002d 0x66e4d0842b0335 0x280c4488ea121fe)) (q (w 0x19a42de8769138e 0x10bc14e800313de 0x5de0bb8149065a 0xcb608f848b0ad5) (w 0x1a8a215c54115f5 0x754022446983e2 0x16f438c902c808b 0x2142254c769093b)))) (q (q (q (w 0xc2b184a900a6 0x3dba029c177053a 0x3e4c18780d51c2a 0xd5a06ac9070d1e) (w 0x237402288710b96 0x18fc7c0820b0442 0xc34780d508f6 0x14c254863504ba)) (q (w 0x2512029c29d02ee 0x3560298003146e 0x12a41f4874102bd 0x158c42a80d5085e) (w 0x14c0018945053a 0x5242de829e81ab 0x14c4a2876d01aa 0x251414e84a90006))) (q (q (w 0x257a0afc00300a6 0x3540a4829d0336 0x16f450189c702be 0xc02989450ed2) (w 0x5dc750889282ef 0x14c0af890b01aa 0xa7402989450952 0x165c46040538006)) (q (w 0x6fc0aa40d5980a 0x5de20d8af682bf 0x3acc35f86bb2249 0x92c51e84b30c0e) (w 0x3d6478080d50932 0x35683f8e63010a 0xc3c34a898f1eb1 0xc83f89071f26))))) (q (q (q (q (w 0x2e4438a817c8337 0x2744798267129a 0x2144108819b085e 0x14c001907f01aa) (w 0x32a467c8aae8007 0x22946e586f30712 0x1da42de8ac3028a 0x1da429a80da813b)) (q (w 0xdc4381838e81ab 0x16f406a40db8492 0x5742368bda81ab 0x280c481891701e6) (w 0x5762de8f010ed2 0x5f602980030422 0xb5430384991435 0x224356809d0da6))) (q (q (w 0x1da44e3853518a6 0x5f406a85bd02ba 0xe02980030ac6 0x2efa044c0c5106d) (w 0x14a04ec48514a6 0x5b2001c0031c36 0x1b94860405393f2 0x1c4c203874a81ab)) (q (w 0x1ecc1d3833082bb 0x8fc71087ad042a 0x49c1a8812d1fde 0x24ea0bec3171572) (w 0x23e44b2895919aa 0x2b1c150419b9196 0x1c6c38e8cf90cba 0x1aa46d38f2b0dda)))) (q (q (q (w 0x1a3210ac4210eca 0x32d211fcabf0b3a 0x1d3c30342678d52 0x4345df429d9a7a) (w 0xd5e2fc8c88853f 0x25944ac826712a1 0x19bc0cd42679276 0x1ec476419b84ce)) (q (w 0xe3e2fc861884cf 0x232c778830514a1 0x1954119826906ca 0x9a633b867502aa) (w 0x4443b1875506ba 0x121c5ab890d0392 0x1c1472c87fb0aea 0x2f2444a85f91dbe))) (q (q (w 0x1bc40e4826886bb 0xfa603e8b3284d3 0x1d5c45086590602 0x12a62108b8d0ece) (w 0x1bc425482691219 0x15d4243811106ba 0x3b7c3828e590ff6 0x15145e488950bf2)) (q (w 0x35d4486426991f2 0x78c4c4435d92ca 0x2594382823f06ba 0x23e413489471e26) (w 0x9a60cd89651276 0x24ec334823f12a1 0x2624486423f8336 0x19a4465895106ea)))))) (q (q (q (q (q (w 0x23e44b2823f0cda 0x8fe42b82690336 0x215c11f81cb1129 0x12a633688ca847f) (w 0x5c3fd451b86ea 0x58474485c10036 0x312c38a87051dbe 0x312c28684270bf2)) (q (w 0x17e438288b50ebe 0xdc42544523975a 0x23e41ab89468953 0x14be6c388e286af) (w 0x243433c86730952 0x312a254c8f90a36 0xd6425489610ebe 0x8fc4a385f906ae))) (q (q (w 0x24ec47c885704d2 0x339211fc19b12ca 0x2902134c435074a 0x2bf44a843578cda) (w 0x113c48644a98cd2 0x12a2227c1bd03a2 0x225422785d11a6a 0x294422782688953)) (q (w 0x1d74646889507e2 0x1c141ae84a911f2 0x9a647c896506ae 0x25941348523128d) (w 0x14ba134c8f90272 0x744308859d0116 0x2dfa1aec6790ce6 0x2ff43fd887703d6)))) (q (q (q (w 0xd8c77b832911f6 0xd7448684211a66 0x1c1430c85d1112a 0xe3c4a389610272) (w 0x66c11f835704d2 0x66e49d88f912ca 0x8fe4718d871219 0x2fa2134cbd70af1)) (q (w 0x12544ac43578d56 0x24341ba88cb0cda 0x19d45f5435d8806 0x1c1472b889506ba) (w 0xc42b0435d92c2 0xf0c43b810903e6 0x24341d28c5b11c6 0x15bc44a87fb0806))) (q (q (w 0xfc4134859d027a 0x19cc3958f710e92 0x258438286750cf2 0x1c1472b835d1dbe) (w 0xc647c893b0336 0x4f409d87d90ff5 0xc447c893b1912 0xc42e8880a8063)) (q (w 0x178444a40318336 0xc44a38741196e 0x1ae474f40318336 0x66e14c84c70a5a) (w 0x2162134c985110d 0x1a0c6c3435d846a 0x62e0c5872e871f 0xcee2b0833b0ab1))))) (q (q (q (q (w 0x113e4a5892b12a9 0x3941ae8c4106a5 0x952254c31701ba 0x95632f865d00b2) (w 0x241228dc5b1138d 0xdd452745238006 0x226c4b588fe8a5f 0x72441045539226)) (q (w 0x71c414456f83be 0x146a2d3c56f110e 0x16b63b6851b8be6 0x1cec5ef902d0e0d) (w 0x1db438b85b1144a 0xa1c03981408c03 0x90452783650652 0x1cec21e844d17be))) (q (q (w 0x347c088814e8cab 0x37743198826829f 0x19de33689388cb3 0x230c0718067029e) (w 0x236c437882f109e 0x19540fd81bd144a 0x1cec1ee85ad03f2 0x53e38b85b10eda)) (q (w 0x53c10885470cb1 0x1db438b85b1144a 0x19dc461414f83f2 0x1c0c30080030cab) (w 0x3e620a7c5ad029e 0x112c39d45ad8bea 0x1db438b85b1029e 0x39242d8876d1406)))) (q (q (q (w 0x266a0a7c76d0e2e 0x16f43b684ed0e0e 0x180668188c28897 0x11aa32cc48f0ae9) (w 0x39dc6838ce916a2 0x53c2a286810fb2 0x1a6a0a7c0030c02 0x53e0a7876d0b7a)) (q (w 0x12760a7876d0939 0x53e24e844b029d 0xdd421e8a4f17bd 0x12762fb86588897) (w 0x356c76f8d5508dd 0x1c1428f848f093a 0x19c78f46598bee 0x11ac67489488cef))) (q (q (w 0x1a2600d801d002e 0x2aa34ac7051d55 0x1b9462140ab8bee 0x15ec2c886048d47) (w 0x162467445918aee 0x396a353c8a9152a 0x11aa35ec6b50936 0x26235fc13d0276)) (q (w 0x8c0a840998786 0x162c2e7402382aa 0x20922c5c5610aba 0x16ec2ac46c18102) (w 0xf0486a47078902 0x1cc637b8a668e33 0x2c2239bc7cd0f39 0x360a39ec2291742)))))))) (q (q (q (q (q (q (q (w 0xd24322859d074a 0x8a4242809d1742 0xfb61cb83ec813b 0x25f46e284db1d71) (w 0x1312242c5dd0bca 0xba43f646458b3e 0x1dce64984368e9f 0x55418e803d1ca1)) (q (w 0x1dcc1a883550046 0x1bdc2ba4787988e 0x11bc2ba479d8dd6 0x1dc436a47a588da) (w 0x14a46a047b19afa 0xedc737452981b2 0x201e1938d3a8fb3 0x502413cdd308ba))) (q (q (w 0xe3c3234829818e 0xce4199820b0db6 0x1e4314438f876e 0xde4124828516be) (w 0x3fc1004629968a 0x11840b48445016a 0x40fc02b8a331bd2 0x11ec6b38a850962)) (q (w 0x40ca05ac08506f2 0x236a230c37b15c2 0x13843fb48418006 0x21e62ce872e90b3) (w 0x21fe38a875d1725 0x22860b38ee50705 0x1582452c5bb16e1 0x17dc72b48b58b7e)))) (q (q (q (w 0x24060ef89de91cb 0x448248bc5bf1985 0x16ac3bf853f0bc6 0x1fbc07280e301ba) (w 0x259e2ce872c8fdf 0x116622c8a3f08bd 0x39624c4c5f71cb1 0x7e44e6498f8be6)) (q (w 0x26d636c85689343 0x26e61b8824704fd 0x14ee3b7853b1e51 0x2e324e5c1030ab9) (w 0xc841b78ae500aa 0x274609a8a60939b 0x275e09881351031 0x1dda4efc1050685))) (q (q (w 0x3c14008477781ba 0x27961a58005024e 0x10e24f3c1e51659 0x43fa503c2f1039a) (w 0x1a0c7eb820b08c6 0x118e2d483c30e5e 0x118c31c8dc712ad 0x3f5c397820b0d06)) (q (w 0x226a231c5a90786 0x126c1ab46398396 0x12d429c883a9423 0x44e2513c05d00ce) (w 0x11ec5494a2f806e 0x10a425a4a379c9a 0x290e18b897a9483 0x16dc6324a5391fe))))) (q (q (q (q (w 0x298606e8e2094bf 0x29de78a83270541 0x82c517859d1fad 0x1c14024813e957f) (w 0x15f424e84ad018e 0x16bc6748c651f5a 0x542561c5451d22 0x2bde0eb8f6b19b2)) (q (w 0x281440b8d0711fd 0x82c42e83f70362 0x3b2401980d90a8a 0x171c1e1896895f7) (w 0x31c07b86a710fa 0x23fc3828d07102e 0x3642a28339140a 0x205c24b8af68d4f))) (q (q (w 0x23a408580f910fa 0x524561894d0d4e 0x1a3423d820b15f6 0x1a9e764803301b2) (w 0x3542561c13b18dd 0x16dc00b4af7a0ee 0x126c5a54afb8b92 0x16bc00b4afd8e02)) (q (w 0x2c463538b6a95ff 0x43fa589c5af0ab5 0x43fa590c54513ba 0x181a596c589190a) (w 0x141c28884b304e2 0x33a445790ff190a 0x151423a855b165a 0x1a9c59048af806e)))) (q (q (q (w 0xa1c36184b29643 0x4264474833d21fe 0x205c02b80550092 0x2c8435f80c711fe) (w 0x1a9c01b88af01b2 0x31c6de46c39622 0x319440b89db0b12 0x14b4015804904e2)) (q (w 0x321425584b10a42 0x43fc3808ccd092a 0x1a9e3538b110d86 0xabe15782a90871) (w 0x205a361c3f11339 0x43fa457ca19048e 0x31c53149db81b6 0x18c45b04b11902e))) (q (q (w 0x43dc1ba8a829643 0x15402480571642 0x2cb45a48b10965b 0x3c7c44d4b118292) (w 0x2a0c7ee805d1076 0x2dac87f83750492 0x682588c1111622 0xce2596c0c7019e)) (q (w 0x612599c0e30786 0x1a9c58841858b1e 0x185467081ba9623 0x30e41f8883b0236) (w 0x115c5b681bd1136 0x253418789411f92 0x257a5a0c375158a 0x136c12480231d76)))))) (q (q (q (q (q (w 0x46c2f2897d0856 0x111c44d8c3906c6 0xdd44a08965037a 0x13dc05487ec888f) (w 0x55430a84db0376 0x17942ee81cb12fa 0x11541f88c4d0236 0x2b144a68b41088e)) (q (w 0x25044988965061e 0x2ccc43e83750696 0x2504001896911d2 0x40741e544478416) (w 0x21f41ba84470572 0xc4b488e91666 0x1caa223c20b1282 0x1b6c06c8dbd195a))) (q (q (w 0xce41168e710b3a 0xe9415c8fd70662 0x82c001896911d2 0x179608d8676845b) (w 0x7be0f7889b1076 0x16fc4a68ea71135 0xcc5a0c1a90b3a 0x2d025a1cce30456)) (q (w 0x25a4599887d03de 0x116a5a0c20b0006 0x25340e38c4d0ede 0x2344033906702ae) (w 0x253429b80c0838f 0x265c0a98c3900ba 0x71c41d889b0236 0xacc5a080d9066a)))) (q (q (q (w 0x338c11681ef1686 0x2ccc43e844711a2 0xc4b4820b11d2 0x43da060c34b1282) (w 0x54406c90170e06 0x21f41b7811b037e 0x2f1c87b41bf990e 0x3041b7834b189a)) (q (w 0x6fe0608941037e 0x293c1b18ae1115d 0x6fc10c821f1fea 0x1a9c58880c106de) (w 0x88412590fe8183 0xdec50c88172006 0x15246ab41bf843e 0x181c40b84a5038f))) (q (q (w 0x299456e8e4b0d5a 0x2b841e482f721fe 0x86410f837b037e 0xb3c12841bf8442) (w 0x37478283530c72 0x21f45a7894d140a 0xc5c09089310786 0x35cc001896904ba)) (q (w 0x37407283c1075e 0xd4c5028ab1059e 0x25a449889651e0a 0x82c18b81210006) (w 0x6bc2b541ef91d2 0x25040df81ee845b 0x6fe06088ff0d4e 0x37407283af06b9))))) (q (q (q (q (w 0xd4c5028ab10e32 0x24c44b288e9062e 0x48400189690416 0x6240c541ef91a2) (w 0x21f45138155145a 0x4840018969169e 0x126403684ae8313 0x205c2948a6280db)) (q (w 0x2b5441d853900da 0x18fc3418189129a 0x2dac114863108f6 0x7bc468812121ee) (w 0x1b629c806c8313 0x20ec56a89491299 0x3c620c5c49900da 0x6fc0c4425189fe))) (q (q (w 0x1a9c4a080c111fe 0x62645687c88183 0x286477083a510f1 0x1a0c40b854901f2) (w 0x8a423d8dc90316 0xc4b490f716d6 0x3040a483890242 0x250412e81ef0696)) (q (w 0x3a5c128418b8d4e 0x1b642c289b50ace 0x18dc397872b09be 0x1cac36b863a837f) (w 0x7547fe80ec83df 0x47a78155145a 0x1ecc3cb87ad1ff6 0xfe41f983531f4e)))) (q (q (q (w 0x7ba000c12106a2 0x41dd8687037e 0x63348a430242 0x3e9c076c6390ee5) (w 0xef43f187f71426 0x18ec44b84df0776 0x24c44b28f890e56 0x290c474822112ae)) (q (w 0x1b6c0c588d10416 0x15a427f831d0dbe 0x25a409089970dc2 0x244c35389410006) (w 0x18e456841bf8182 0x9e45ed894d0f62 0x21f408589a70686 0x25a41d28727077a))) (q (q (w 0x7be34188e91226 0x1ef43dc83f901d9 0x2ec396879b0b02 0x6fc343868503de) (w 0x265c2b4848709fe 0xc5436d86e1063a 0x24c44b290ff0002 0x23a411089570242)) (q (w 0x25a406089131486 0x82c35389410006 0x1572000c18b11a2 0x413c44d40ed8a92) (w 0x169c21a418b81b2 0x36c12483f11fba 0x62c2c383a521fe 0x244c4a088e906e2))))))) (q (q (q (q (q (q (w 0x3f8417a418b8c6a 0x1ecc3bf87c1023e 0x10e421a82c90f76 0x13fc2c087fe837f) (w 0x7240a589970ad2 0x3940df81ef83c6 0xc6c18c83391fae 0x2594468818b076e)) (q (w 0xc4b4820b1262 0x19bc37089131282 0xc4b486870d0a 0x23fc06086a71282) (w 0x974007418b8002 0x62c4ab8683001f 0x7be37081ee84a3 0x47c20c85eb132d))) (q (q (w 0x1eec3d9877f0f9e 0xabc21c84350592 0x3f5c07284e103de 0xedc18d83190672) (w 0x944468822111d2 0x24c44b2818b12ae 0x250400189690416 0x406089130d4e)) (q (w 0x1a446e18c648317 0x3c23d81ef9c62 0x43dc5b587030c62 0x21f4085858711a2) (w 0x16741d283bd11d2 0x62c7c4872b1b0e 0x250400189690db6 0x23fc06089130d4e)))) (q (q (q (w 0x18f40f7418b8002 0x43dc00787030c62 0x1a4452f41ef91a2 0x7bc38186311c62) (w 0x23445b590f7001e 0xef443e810b0b0e 0x23a400088ff074a 0x25a4105818b12f6)) (q (w 0x250406089130006 0x72444d41ef8d4e 0x30448981ef0872 0x23440078b6a83df) (w 0x94611089da801f 0x17442df81f10c49 0x12142158539129a 0x413c03080650022))) (q (q (w 0x20ec44d8dcf0392 0x24c44b288d105e2 0x25a4105818b12f6 0x250406089130006) (w 0x1960c381ef0d4e 0x373c4af805d1c95 0x255c6b2889b0cd2 0xc84032822106e2)) (q (w 0x82c0c5897b11d2 0x304489800312d2 0x447f86a71282 0x10d41f8825080cb) (w 0x1844568cf484a3 0x331c827825111a2 0x75449889651b9e 0x3a0a030c969077a))))) (q (q (q (q (w 0x18444d425187da 0x23a40f7806510fa 0x447f818b12f6 0x25a410580c11226) (w 0x635389410006 0x284c2f584890ac9 0xaa427085a30f76 0x3ffc395872d12be)) (q (w 0x259418a86db0dc2 0x94440b40619262 0x86410f89df1502 0x1844bd88e90642) (w 0xde4519889b198e 0x442e820b11fe 0xb241f88187085e 0x25a41de8439086a))) (q (q (w 0x18635389410006 0xef4217834b0aa5 0x1a9c4a0800312d2 0x1c440b406180c2) (w 0x6c452c892b00cb 0x13743f640c196d6 0x1cbc76186170bb2 0x10e439682f10e1a)) (q (w 0x2594060894d0b52 0x25a41de88d11262 0x442e80610006 0x192030c6a71282) (w 0x214032cb6b0362 0x30e430840c18056 0x62e2ce85bf129a 0x23fc54083791495)))) (q (q (q (w 0x23a20f7d0ff1ec6 0x3fe47ea8aad14a6 0x22c444d81ef129a 0x3fc00189690286) (w 0x62e4a0820b0316 0xbbc1748f610671 0x25ec21c83190636 0x8410f88e9076e)) (q (w 0x25a410589650316 0x2504001800110ba 0x62e030887d0d4e 0x87c47483b7157d) (w 0x1a9c4a0800312d2 0x2a041bc816283df 0xdfc0b6425191fe 0xc4b48a4311d2))) (q (q (w 0x7a40f7825184a2 0x2504105818b1076 0x18443e80c101fe 0x62e353800110ba) (w 0x1bcc11c8af712bd 0x26ec5e880570dd2 0x2ab41c1889b10c2 0x5b40b285611502)) (q (w 0x234407f842f0b7e 0x5945748a8083df 0x25040f7c1ef129a 0x167c7b4423981fe) (w 0x371426d87c70776 0x20ec5038cc70f6a 0x7a44a6889b1872 0x2504498896503da)))))) (q (q (q (q (q (w 0x16746e1899084f3 0xdc00a889b0f6a 0x16fc51742ef805e 0x9e411c82ef129a) (w 0x3fc060818b11a2 0x21744b4806110fa 0x1a9c4a080030002 0x25340e8889a80c3)) (q (w 0x62e51780c18b7e 0x62c07f81bd03dd 0x21740c580651282 0x19603086a70002) (w 0x62e43e81c31135 0x942032c06100ca 0x62c07f81bd0416 0x68c1f581a883df))) (q (q (w 0x7bc017821f0436 0x3fc0de842f0006 0xbe0c580c10316 0x1fc41d81cd1135) (w 0x25040308065005e 0xbe000885d0d4e 0x2e6a030c033051d 0x2d94514406583f2)) (q (w 0x18403280f3102e 0xbc489838103f2 0x2caa030c00110ba 0x1960f5838101fe) (w 0x21f2060d04706a1 0x1d64474846300ca 0x25344a0800312d2 0x217435380611226)))) (q (q (q (w 0x3a030c02f0002 0x3e197822b057a 0x59a032cbfd10f9 0x244c00788e906fa) (w 0x184017800110ba 0x177411a8c748317 0x20dc3c68bb9024e 0xc5c198871918c6)) (q (w 0x23a447f8463140a 0xac0b1837d06ee 0x82c4b2818b0042 0xbc489800110ba) (w 0xc4b4806111a2 0x62e3538941129a 0xfdc07f846310f9 0x1a9c4a0800312d2))) (q (q (w 0x3a0f7c00110ba 0xd2c5e5423980c2 0x23fc1bb816c84a3 0x217411c802b04a2) (w 0x7bc01789130002 0x2745b542398d4e 0xdf44a0800312d2 0xc8c69d409d90ba)) (q (w 0xdf41eb898108aa 0x265c1a883f100ca 0x274540889b1872 0x442e823911d2) (w 0x25a4030802f1226 0x44435389410006 0x1964a681ef0316 0x7ac43e8c391a71))))) (q (q (q (q (w 0x25a44a68065037a 0x217435389410006 0x19601789130002 0xac40b81b1045d) (w 0x1f8460f8dbf0572 0x18447483f706fa 0xbc489806503f2 0x2afa000c00110ba)) (q (w 0x28bc2df887d0786 0x25040018969001e 0x1a9c03080650002 0x3e2f981608003) (w 0x272a017c4951291 0x16dc2ad406188fa 0x27607f88b480cb 0x62e15382a50671))) (q (q (w 0x7be01980cb08d9 0x30a211cc1111ad5 0x36fc0b6855b005a 0x9460f685bf013a) (w 0x413213cc7631935 0x4cc2bd428f8d32 0x131c26885ce85df 0x33a4247801687d7)) (q (w 0x141c2728fb887db 0x27e42ad44198b12 0x3ee2223c59d0b52 0x16ec7dc44638b5e) (w 0x12be17082a0890b 0x43a26fc3ed0af5 0x2dc47dc45298026 0x154e28d8b75207a)))) (q (q (q (w 0x161629285311f71 0x161e09e813b11b1 0x211441285e51105 0x22e22d1c1f903f6) (w 0x17ae47085e58cda 0x1b5436982bf095d 0x1a846af44af8726 0x220c2f6830f174e)) (q (w 0x158c42088e70bd6 0xbf435c45eb8ede 0x127c1cd46378d96 0x18ee18e835c8737) (w 0x414a31ec80708ad 0x1b52353c1eb1876 0x1ab456946378c6e 0x25c2365c3cb07b6))) (q (q (w 0x2f842b246d78bb6 0x14b46d446df9abe 0xbf45ef90a68e4f 0x1e6e0c389f88ee7) (w 0xbc69484751f71 0x118a3d8c54515fa 0x440434682651d22 0x3ee2231c5450f62)) (q (w 0x164c37c47078e0e 0x31c06585790f63 0x1f1e3808a108f73 0x1204348c6911b91) (w 0x125420c84aa8903 0x167430b4419990a 0x16dc43281db0d1a 0x14e429688251f72))))))))) (q (q (q (q (q (q (q (q (w 0x1f2634682650a2e 0x211441281e102ad 0x12d4542805d0106 0x11ec76480d90f92) (w 0x1064470866d1172 0x55220cc47b0d1a 0x20c422882503c2 0x44468d805d010a)) (q (w 0x220a3e4c54513ba 0x145c29c88251d1e 0x422c64285d10f92 0x237220cc4192202) (w 0x157a20cc41908c6 0x3cc4115859d0066 0x190c47386830d26 0x192431a8fa31b92))) (q (q (w 0x1c146d744638c62 0x1f262d785848abf 0x185a3ffc9851105 0x145c29c882503b6) (w 0x21943e488dd0b3a 0x76e27290bb0b6e 0x6423e4c7011cad 0x26344c148378eca)) (q (w 0x1426284850510c3 0x372243cc3fd0e91 0x100c3a648978d26 0x106442048af8bc2) (w 0x1dce3b587729163 0x22d62f081cb0c29 0x36ea4c0c99310f1 0x17844ca498d80f6)))) (q (q (q (w 0x265637e8c8a9327 0x26524dac5391ccd 0x1d2a4cac6af0bfe 0x1d746b147118e22) (w 0x276e20c88da9397 0x2caa503c5a91c31 0x76c3134a1193f2 0x1bf45f84a278c56)) (q (w 0x28ce24f8e449453 0x1c14194813b06d1 0x266e3b5899a9497 0x293e03984930b41) (w 0x384a529c1031701 0x1dbc4524a598bc2 0x14a600c852894bf 0xd62ac80350b35))) (q (q (w 0x2aaa540c2a70f0d 0x1c543aa8e8905c2 0x12123aec75d150b 0x1afc66644858b5e) (w 0x3943bb4abf88fa 0xe4c15a87d28eef 0x28123e9c27f056b 0x2b4658580e5004a)) (q (w 0x2b7642780e310dd 0xfd43be4ae991b6 0x16fc4e043f587fe 0xc49649c183e2) (w 0x1c0c24c8e649617 0x153e2a78a8a9623 0xc841a1835b0f05 0x634170836c8f07))))) (q (q (q (q (w 0x720c6c703049e 0x2d8432f850d17ba 0xc842a486f90e3e 0x1e0a545c7030c62) (w 0x2c9c1cc8a8b01f2 0x18c438185490df2 0x3e41a343998642 0x89c32082bf0f07)) (q (w 0xc84318824f0542 0xcf47de4a8b8732 0x31c0c683690542 0x18c454583990642) (w 0xafc1a34b278e06 0x72320c2270c82 0x2ed255bcab70e2e 0x34437c8ab7014a))) (q (q (w 0x190415090d3031a 0x2d8432f850d164e 0x1c0c00c83991516 0x11aa052c3210c62) (w 0x11b411486431612 0x18c432f865d04a6 0x12aa0c6c703014a 0x11ec236863f0d76)) (q (w 0x18c40c68b1108fe 0x127c73240a5814a 0x14cc866418d8e06 0x2b841138c4e8733) (w 0x72442f449f9fea 0x2a2e09a8bb68c83 0x2eea55bc13d176d 0x2c261908ae3181e)))) (q (q (q (w 0x223a588c0570cc5 0x14a2593c831039a 0x151c2ae85590b6e 0x140c2c089c29683) (w 0x10cc3a58749059a 0x361c270872318e6 0xb361db89a50e16 0x1d262d785bb113d)) (q (w 0xa1c51fc327147d 0xde40428dd106c6 0x3e42324b438c52 0x225e23d889688cb) (w 0x11ec44b8b350455 0x19bc4394b358596 0x11b423584b0968b 0x2d0e1248b42968f))) (q (q (w 0x1cbc16484dd1425 0x37b464b8439086a 0xfc01e8b069697 0x2ae0fd80aa960f) (w 0x42125afc0e31db9 0x22da5b0c6ed0e3a 0x11c4f248b783e2 0x314481183550046)) (q (w 0xb5c56649e58242 0x224a0c8c2790322 0x3fec1a942d7814a 0xdd47544b6b86a2) (w 0x2dc66e088d496db 0x357a3afc75f1509 0x3a62542c97105a6 0x16f47ac4b7d8ec2)))))) (q (q (q (q (q (w 0x275e09c89d696ff 0x1192297c41f0a5d 0xf547794465820a 0x14ae2dd852a9703) (w 0x1cf25c1c76f193d 0x1c6c2d6473d821a 0x152e2a5898e8b5b 0x1422177c54d05dd)) (q (w 0x107c24f45098bfe 0x263e3b5907a893f 0x8520c9c193137d 0xad425742158dfe) (w 0x21862ff8860895f 0x40424dfc67519d5 0x1dac34d4b918532 0xf163b583c48d37))) (q (q (w 0x1d3e72e82910e9d 0x2a6a5a5cc791695 0x2d0c3148c1b006e 0x1f744494037810a) (w 0x257433489548c53 0x3fd44fe8ece9737 0x2eb612480db0836 0xa025ddc53504f1)) (q (w 0x37ba5dfc30f06ea 0x8fa5e3c76f03f2 0x11dc348423f8ce6 0x1d8c38d90408d23) (w 0x5e619481789793 0x7e45e385891405 0x2f5e336889297a7 0x33ba3c3c3bb0f0d)))) (q (q (q (w 0x38247404be194a2 0xc146f34be990ba 0x19bc4674c058d26 0x29b45654c0b92aa) (w 0x30566d3827894db 0x1bb456682d50cbd 0x77c21b4c298df6 0x13142f187109877)) (q (w 0x2ac2621cf75102a 0x311e1e08d0d055a 0x11b423786951035 0x1c342c0872c8d2b) (w 0x13ce34c84f28b03 0x312e1b78ff506c9 0x165a5c5c7691715 0x7c4812459781ee))) (q (q (w 0x1c1447b41f18b8a 0x314e0018938989b 0x13ae62984eb0d01 0xf7c48581cd1821) (w 0x257c44984eb074a 0x7c60f888350e2a 0x13ac1e983371aed 0x30920f8c1f10b9a)) (q (w 0x146c0f88faf0bee 0x7c63b48c530b8a 0x357a19bc4ff09ad 0xa821e9c4fb09f2) (w 0x4f441544d79f7e 0x13ee1db843889d7 0x135e37a832709ad 0xdf4040810502d9))))) (q (q (q (q (w 0x5443c680108a37 0x72c0aa8b070046 0x233a2e6c5a90bba 0x2ecc199482b8006) (w 0x2262583c31706a2 0x29bc54d4bb39ca6 0x3096033883894df 0x377262fc5bf1c39)) (q (w 0xa02631c5470b5e 0xdec1108ebd13fa 0x319e0f0883898cb 0x1172637c65313a9) (w 0xa2263ac30f0702 0x2f8c3bd4c7b8446 0x305c7db8c348ef7 0x55a61ac30f0eca))) (q (q (w 0x254a612c539184a 0x4c47cd495380f6 0x25b2644c8fd0406 0x2147259033074a) (w 0x2ffc64489111736 0x2ffe44c837f10f6 0xdfc3ac8085183d 0x2ffe1bf8e4117fe)) (q (w 0xeb655883ad1409 0x298a60fc7651935 0x1dc408822b01f2 0x11ec03688970596) (w 0x233c336895d1816 0x14e4605847b096a 0x151c0198e4c80db 0x148424c8fab1022)))) (q (q (q (w 0x6c44a984b50962 0x1de348847b0596 0x16dc43d80e31849 0xcc1148ee111ce) (w 0x14847d585470596 0x3b1c47e4c258d22 0x784612822b014a 0x225c16585351296)) (q (w 0x1dc42d806d1072 0x302c467866d12ba 0x19c5678898984b 0x1dc42d806d1072) (w 0x302c467866d12ba 0x1c7c2a38dfc80db 0x38c41508fab064e 0x225c318870319f2))) (q (q (w 0x6647d540778d22 0x3094036894b18c6 0x2574605847b0d22 0x2bda036c8cf0cda) (w 0x12543188ccd00ee 0x2574036893f0e02 0x1b64678c0b0cda 0x1de09b81331021)) (q (w 0x26ea0ccc37f00d9 0x1b2567c5470b5e 0x664082825117fe 0x2f644a94af79296) (w 0x66408281691c82 0x414644806c8333 0x11f403b49538332 0x3d8c49f40779746))))))) (q (q (q (q (q (q (w 0x1d64488819900ee 0x226457b860b00da 0xac75b407792a6 0x29fa0ccc10514a6) (w 0x103c63849538642 0x1a6124806894a7 0x28260a88a0902ad 0x236c53fcea71105)) (q (w 0x28ec67d4af78832 0x3d8c4414bff91a6 0x3c044fc8bff1817 0x22c4473859d0b52) (w 0x220a5ffc8b9010a 0x422a612cbff0f6a 0x1ec03888d90362 0x3fc0b64c89810a))) (q (q (w 0x2a162ed8a849917 0x1d8c45290e5144d 0x3ee46448b04944f 0x237430e85f50bf6) (w 0x161456481908c3b 0x1d8c3548bc90eae 0x2c16644892a8323 0x271a644c1912202)) (q (w 0x7d45484c8d8ec6 0x326e24c8d4c9523 0x15824f4c5db13d1 0x2f046e944838906) (w 0xbfe18582fe993f 0x3522185c50d1595 0x7446934ca180fa 0x32a60148b369947)))) (q (q (q (w 0x1bcc549802b1539 0x32be1fe8986995b 0x3432658c21b1c49 0x1c2c3884cb3855e) (w 0x32fc3f188130bb6 0x1c2c32488d711c6 0x84447385a50b3e 0x204e2ed86110292)) (q (w 0x23a440981cb1105 0x1a846b088829027 0x6524c5c2491316 0x65646a88651842) (w 0x35fc1ba901b1105 0x239c38182491316 0x280a4c5c1490422 0x237445c876f0b46))) (q (q (w 0x422a2d1c98b1afe 0x38c42488631149a 0x168c24286ab0e06 0x276c474881311ba) (w 0x347c44b908a8b47 0x168c422837704ba 0x2cd40ed81429027 0x204c619908b0206)) (q (w 0x204e2d1884504ba 0x204c46a8b3b1105 0x236c42088e70e16 0x328a409c8e90832) (w 0x235401b88dd17fe 0x236c03c888300d2 0x28ec47481391866 0x22e42d188450696))))) (q (q (q (q (w 0x204c45c8b431026 0x24f201bc5a3108a 0xdc3a08649185a 0xadc7ab40698492) (w 0x445c10e8281035a 0x35e20d6c2491cf6 0x7245b8843700ba 0x3ffc44188d507e2)) (q (w 0x23644228329171a 0x198488b8cb11866 0xdc0348111035a 0x16fc46e40698492) (w 0x236c0d3859d0f6a 0x6b461081be835b 0x238c14182bb0572 0x174151825d11ae))) (q (q (w 0x239c0118cc716e2 0x236c46a81c91162 0x3e0c02f87788b47 0xb941818437104a) (w 0x7245b880230b46 0x4ec06380cf1106 0x92446b88e30222 0x9741a58a3b108a)) (q (w 0xa8c034837511aa 0xe43c2405f8186 0x6b40b781b3014e 0x54415d82b901b2) (w 0xb9414181950046 0x26640aa843700ba 0x239c12e88d711b6 0x23540e483f11162)))) (q (q (q (w 0xe424a829c8073 0xca402f8f7b1106 0xdd412480370186 0xd2c0348a3b108a) (w 0x126472f403984ba 0x3f9202fc249006e 0x17c46c821b00fa 0xe6124829b0072)) (q (w 0x15c4243856b11b5 0x2d8477f8a4d0ba2 0x92488a8f7b0222 0x1aa401b803914a2) (w 0x366c3ad4039806e 0x422202fc6ef0a7a 0x2b3455e40698072 0x17c44b80a78542))) (q (q (w 0x3de486986a9090e 0x237c31880370e06 0x17e20c88db00d2 0x2f243b185851591) (w 0x4940ba40698d52 0x1fb427e81bb0372 0x136c3dd859f0f42 0x331c3088dc51d86)) (q (w 0x177421b82f105ce 0x239c03488dd03a2 0x238c20c88db1082 0x220c45c82a311ae) (w 0xfc42108a5111aa 0xde01b803900be 0x239c46d8bef1105 0x309201cc4191082)))))) (q (q (q (q (q (w 0x211420c88db0cda 0x413a02fc03711c2 0x236c23d859d162e 0x220c20c910115ee) (w 0x17e01b88dd00be 0x16a41de8b4b0c2d 0x30e2de875e80d3 0x4402092c1bd144d)) (q (w 0x1d8c3aa416f9bba 0x494384843507e2 0x16742df8c210e5a 0x174406188e7191a) (w 0xe447486ff00be 0x32343e584848187 0x26642b54125960a 0x440429a80ea82eb))) (q (q (w 0x236c0ba8195890e 0x211401b84190186 0x19a446f40c380be 0x6b60118eba82eb) (w 0x17d42fd87072201 0x17c01c88e9006e 0x17c01c88e91912 0x824611405f8186)) (q (w 0x15241a588b91476 0x76c25640c380be 0x30a0d9cf0108fa 0x30e01b88e10cda) (w 0x23a20dcc5491319 0x30846c889a5024a 0x3c0462f81b30b3a 0x30c61981350372)))) (q (q (q (w 0x151442088e7006e 0x6542b440c380be 0x14f42a288db0222 0x2d8a092c03700be) (w 0x656009807d0716 0x1cc025838b14b9 0x10bc01b819511b2 0x494061805f0a92)) (q (w 0x121c2d08174824b 0x236474289990ad2 0x21142a385490a7a 0x151401b88e111b6) (w 0x30e09280c300be 0x5d6009847d207d 0x151401b81250186 0x367488040c380be))) (q (q (w 0x1bcc01b824711b2 0x2112092c05f0a92 0xd2c52e8a3b1e0e 0x236c2ee825d0a7a) (w 0x30c46e805f0a8a 0x6540888566832b 0x151446d853d0bba 0x220c06188dd00be)) (q (w 0xdc47085e5024a 0x183c26e872880bf 0x1b0402940c38b4a 0x6f40e781c506ee) (w 0x23547538611108a 0x2eaa029c5dd00be 0x10ac0d64125806e 0x17740e5897d0236))))) (q (q (q (q (w 0x21140f58a10832b 0x167c2d48865032a 0x22e41ba80530b4a 0xdc47088e3024a) (w 0x2104473805f11aa 0x3bdc2af40538ac6 0x14c4ed41258842 0x135c1b340539106)) (q (w 0x1f463d41ad8a5e 0x5040688e4c8367 0xd942c389ed00aa 0x135c0d98b83035a) (w 0x30147fa845717c6 0x1dbc81c830f06ea 0x440402f88d5029e 0xdc470866d1172))) (q (q (w 0x236c2f588e88373 0xdc0dc87050dfe 0x14c46e805f11aa 0x14e08d856a806f) (w 0x397a02fc3f90ef9 0x38a424388e10466 0x4ac2ee856b1dde 0x23a4441803711a6)) (q (w 0x237445c841911b6 0x1ba429e86de8373 0x236c0dc84630bb6 0x1064470847b0c62) (w 0x22c4473866d2116 0x234a0dcc8dd1172 0x22c447380370ffe 0x167c4e1420991ba)))) (q (q (q (w 0xaee3b28c74853b 0xbc646e8a7f1089 0x48417885cd1105 0xdc46988d7108a) (w 0x23742b1884111ce 0xd9e3b2905085e3 0x220c1b38f6311a9 0x23a40dc803711a6)) (q (w 0x16a443282f10412 0x158c42088e711ba 0xdc60588d28717 0x3864432446391ba) (w 0x23a40dc83671106 0xe2c17888dd0412 0x6e423188d48373 0x8260ee80688373))) (q (q (w 0x25a0dcc1b913b5 0xc3c60f40978582 0xbc651381b88583 0x182c178861d1911) (w 0x308460842f18372 0x220c20c884111ce 0x23a40dc81bd03da 0x234a1b3c8d505e2)) (q (w 0xbc447480371b16 0x70c441438b9842 0x154a1c5c8650716 0x118e0dc88410ed2) (w 0x18942c285470ab5 0x27e42df89710ba2 0xdc46983fd0372 0xe2c0c382f111d2)))))))) (q (q (q (q (q (q (w 0x23541b3846311ce 0xe601c88d485e3 0x17442fc8e8711b5 0x6440dc803711a6) (w 0x23a417888450372 0xfec44141918072 0x6441b3c03711a6 0x64645c8bab11aa)) (q (w 0x2ec08c81c90f0d 0xa24025825a8177 0x96e182821d0502 0x39544e384751f49) (w 0x1abc20c84850a6a 0x20921c5c1b90ec6 0x2e9c4da82e51876 0xd9c0c882f1108a))) (q (q (w 0x23541c581b90ec6 0x2fac4878c508323 0x236c420812111ce 0xff420c803711a6) (w 0x234c470819111d2 0xbc4422803711aa 0xb940e484368323 0x16141b386d31106)) (q (w 0x23a43b18bc90d52 0xbc442281910072 0x1b4a01cc1b911aa 0x12140c8c6af17aa) (w 0x6e401c876f03b6 0x1dbc292819085e3 0x30020c8c1b90072 0x199423a91011caa)))) (q (q (q (w 0x14d464685f51f72 0x6e43b782f10322 0x64601c88e90832 0x17ec3ab8ac912ed) (w 0x5bc0ed84850d5e 0x1dbc0c886e90df6 0xe647481b90072 0xe401b8a4911a5)) (q (w 0x14c46d4403793b6 0x4843a28f2c8073 0x1dcc5ac8d3a82df 0xf6461b8fc70323) (w 0x6420dcc1f906fa 0x18020c8c30f07b2 0xf644ef86f11726 0x30fa0edc37d0ed6))) (q (q (w 0x1d640ed42f1941a 0x7e43ac41b98372 0x2b4a1b3ca0103b7 0xb841ea830f13d6) (w 0xd9c57081db08ba 0x6e618781b906fa 0x6e60dc876f0eb1 0x76e77e89d706d5)) (q (w 0x136c30a82a71ebd 0x22bc6408a5b18da 0x100c0e884371822 0xd9e2fd8b72854f) (w 0x256a1c5c37d1139 0x31c444644198ee6 0xe2c01b446387e2 0x1d5c20e8d3a890b))))) (q (q (q (q (w 0x10762fd86af1c12 0x1bec354863104a9 0x11744038b7884ab 0x17d44d044d786ee) (w 0x13f6570803689bb 0x33f42d887172059 0x34ec3478039078a 0x428c49c43c5879a)) (q (w 0x2f7c1e289370cd2 0x18021e2c3cd1a76 0x2e2a1e2c3c50832 0xf3630083c50d1e) (w 0xda20cc5351829 0x14d4800453d9d7a 0x16c42e08cfc8aa7 0x161e1ec80368b0b))) (q (q (w 0xf2c01b8ae91cd1 0x16861d2814915c2 0x168e2fa85fb19f9 0x18ac2d7852519f9) (w 0x30322d8c8a50c4e 0xa24025881101f2 0x3af44fe873d18ca 0x17061bd80030442)) (q (w 0x2b842308a1919a5 0x129407645cd86f6 0x1f430388111436 0x173472582450d5a) (w 0xdec5cd830f14ca 0x2962076c0030b82 0x44c6b945c18b3a 0x152c4c4801a8227)))) (q (q (q (w 0x49c1fc8f648a97 0x1eac3d4879701d2 0x1cda2f2c027042e 0x78c21c45eb999e) (w 0x125455f84b08c3b 0x1b0620590368cc3 0x28ca241c5bb0905 0x1f1401b46df826e)) (q (w 0x1ca60ad8da48e0f 0x117a18fc31f0c75 0x3cba0c8c3d90322 0x4244d5463b8ca6) (w 0x116c7db86d48e6f 0x224a189c3130a72 0x1124365473d9ca6 0x17f45388a1e8893))) (q (q (w 0xebc73446cb8e36 0x6543ea80e5082e 0x122406187e31d76 0x10ac2b586d90a7e) (w 0xd4c11d8f050ace 0x5823a2c3170242 0x27fa3afc6fd0bfa 0x1e1e08287738b76)) (q (w 0x16ec23a8af90ac1 0x1eae24984aa8f43 0x31923dace01166d 0x3ab401b47c59f6a) (w 0xf0c2d48b0c8fab 0x6546d047ff831e 0x185426d84f7007e 0x5542ee8deb12fa)))))) (q (q (q (q (q (w 0x25fa0cac1cb0046 0xc6c79a480795c2 0x32841f4869e8637 0xdd41878de70366) (w 0x204e29a876f029e 0x33441b1877b14ed 0x374a3bdcff50e0a 0xe565f183ef072a)) (q (w 0x120a31ec63d20d5 0x15c400b84790052 0x2b143bd85f70be6 0x1a7a23cc14f0ede) (w 0x11346f3448389de 0x12546aa45718ede 0x196435c86d28ef7 0x1c8447248258a6a))) (q (q (w 0x17dc28a47218d72 0x16bc3114515891e 0x1a6428a80170be6 0x107c05087210da2) (w 0x7ec2228ff50842 0x1c140098b850c7a 0x204c29a877b0ede 0xafc39086d08143)) (q (w 0x1dbc7fa841f0876 0x209a28ac7050a6a 0x1172390c2fd089a 0x271a2b8c76f0ae2) (w 0x1dbc15f848308f2 0x1c842b84479829e 0x15c6382876f0a2a 0x2d5c3ab86f1193d)))) (q (q (q (w 0x1c8638284210bf2 0x8a449980291565 0x15c415f8479072a 0x2b14382814f0c7a) (w 0x204c29a877b0e42 0x145405043958ede 0x204c3b78721072a 0x1b42050c5350ef6)) (q (w 0x18b435c801709de 0x1104221857d001e 0x1c143b78359083e 0x20921cac5350ef6) (w 0x110629a877b0ede 0x2dd431685c3002d 0x110e3b781f316ee 0x1dbc30d852b15fd))) (q (q (w 0x1dec3938d7688f3 0x271c2f980170a6a 0x2f8c22d881308f2 0x53c22085350886) (w 0x2841ca876f06de 0x110624788e4872b 0x18b42f985bb002d 0x2841ca84530c56)) (q (w 0x1dbc38285350882 0x16b429580168143 0x1c1422080a10bf2 0xc2414740a18ede) (w 0x182433284a0872b 0x132c29585bb1e06 0x4c29a876f098e 0xa454d44418142))))) (q (q (q (w 0x5c2d784438ac2 0x12444a4447988fa 0x11142298de48a2b 0x2f1c3158b490da6) (w 0x14d43b78d910a1a 0x11e428a88130026 0x111629a8d5508fa 0x114e31585890c59)) (q (w 0x28605084410889 0x154c44f866d114d 0x6c00e841908d6 0x1dbc21085ad0f1e) (w 0x111623684aa8883 0x14d400d801d08d6 0x252423d8a6c88f3 0x53c31585110a16))) (q (w 0x35da28ac5350ede 0x21a2b8cacb0d56 0x11ec49584ab0926 0x14d43b7814f0ae2) (w 0x2d6c1fb0292 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17047003262),(1,2072663),(2,1491011),(4,4685909894469454929945),(5,548888),(6,1148557008569901247),(7,1108009218089869462),(8,19949194611137382822494212),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,702641815212294172),(17,17593863946245),(23,127008694264004),(24,7181353014),(26,619037123143232545581431955590),(27,1474612),(28,1153047413789401264),(34,30226355516597670351446041),(40,13825794191),(41,423386198426509337),(47,117571946960034927953240108),(48,14094114949),(49,2213847997219260760069),(50,120410617389204),(52,309514329593235973809167925277),(54,16912810108),(59,138550613057660),(68,1033125767164584837124),(69,120960708944025),(75,130302598029444),(76,562980193548083225),(77,571992890830741529),(78,123708212748441),(79,4422080338314117699579800034803847),(80,123708011634821),(82,127008962437301),(83,77077544414123640489361580),(85,9445746393866841890961),(86,562980193548083220),(90,8449617709735532109977),(93,309517048790827842191902367769),(96,2555846072693502838372161886076950),(97,563017030140936269),(105,1108003719927685270),(106,1139548709937668268),(109,1040435979809628329),(112,51683154124822),(117,15369633990),(118,869294245227233367),(125,6789122481387425939589),(137,144296838723706290810476723457673614516228),(138,1008926177124458592),(146,9408839394919601070233),(147,47832917008403),(151,14765432979),(161,15369732244),(162,139103322128532),(166,314467601055266492132563820548),(167,139103321989303),(174,69825297080375),(175,139627533044989960),(176,1108007568822427798),(183,4685972942113311342617),(186,126458199605381),(187,9224241334949502181530),(188,8080498149338322731155),(189,75566055071195379099197597),(190,144296673280162957671179105701973771796520),(193,139101979811997),(194,121508518387858),(196,17613609744132805676119706132193386502),(197,29140346839060),(198,1040455773166428295),(199,562979093835128857),(200,9445872482560236757152),(201,990892535483531417),(202,309517049934625036909253148690),(203,127006747459719),(204,828761847507263621),(205,1144040762948034725),(210,7564052382712339865754),(214,609135717452879030319060426902),(216,15369183379),(217,1031425481550143621),(218,571992890495377430),(219,9408852908469007302810),(220,7896075757792915562582),(223,1182057924753260983506807394971399410128404484),(227,13154820243),(233,85764121763857),(237,609135717342171543729148731478),(247,896314743211597958),(248,1139537164662710374),(251,8301827550826086908040),(257,824258248953725061),(258,140202833838287),(259,1148544913740587177),(260,37782510936674313209126941),(264,1139537711398584407),(266,140203236270263),(267,10773348923201055662084),(274,828761848849604741),(278,3210048755436209037334),(284,680079281552244767),(287,864790092891242603),(296,1013411081765462164),(298,9408879935012090527912),(301,69521684065389335192903849),(303,19647332235249081842548777),(306,15369691343),(307,101165338640517),(308,7084121750183130693687),(309,66498668522049267655917700),(314,391835709247488007),(316,1148544913673683120),(326,126459139588160),(327,140751247114413),(329,139103322169365),(331,1806001728584532012),(334,20771439044079435365527062735395242030),(335,1031425481885761669),(336,12483674284),(339,38387305919408948053024799),(343,59927746158624),(344,8043730788922128744582),(346,12819341489),(349,9408708776784901177497),(352,1148544912532709545),(357,15504023716),(358,38388006918186353922916405),(363,1031424932129325086),(374,16980385997),(375,1108003719121936531),(376,77380587498732848678346920),(381,74355690162263947768733721),(383,12483698833),(387,609136323133165828765366542398),(389,77380550641284494938177735),(393,77380661326244289210220689),(397,549493036447866899),(399,262463237633895815541051154436),(405,9335160511064274591891),(406,463922444504342535),(411,69827377619015),(413,8449599685441216643225),(427,1108012517295775942),(430,2150098843603716459575852614696964),(433,855785096552431766),(435,1153061707440578720),(437,9076653869361651949718),(453,1148524019999572121),(454,30830818381368988665061396),(455,8449491560009778503700),(458,140751247253677),(460,68009641311112967805321352),(461,127008022913159),(462,8522967772538641825847),(463,1153061706366836926),(464,968373436022988947),(470,262463237633904823839481896966),(472,68725651234845),(479,69825095983126),(482,77380587521265141070405718),(483,307041168638452088749129302044),(485,106115557081245),(486,77380587521265141070233686),(487,103915996954781),(489,69827377635407),(498,139100570427549),(499,13960249479),(500,828759100070633605),(501,1135030266232430748),(502,119861197504711),(506,14352044306644888551455),(507,1143996227424518168),(524,140203236532417),(526,1153061707440578753),(532,14631444613),(533,51682885181459),(534,139650796011693),(536,127008022667411),(544,77077322999148262582575236),(545,123709823680645),(546,936856484431577220),(547,7748321630426986422324),(548,633901470964173111270768582813),(549,76471679385118693416771734),(551,1134981881210372192),(553,1153045214363517088),(556,77378373745327715944538272),(560,869294245563146388),(561,7896066698359207247897),(562,99515802632216),(564,1013431976714281105),(565,108311694327940),(566,109411205955716),(567,116008275722372),(568,124804368744580),(569,7932928714643804070023),(572,1013429776751886468),(575,125909249466501),(576,1040457422635385037),(577,1135037413527888044),(578,1148524018590228532),(582,1468229558850871302),(590,1108009217821393103),(591,1031430430359216309),(592,1035945575865442438),(596,65965089389670053909351535265074847765),(599,140751448563901),(604,45943830283361617287807000),(605,12913288357932668919838),(607,5839020054),(610,15053020595190753755202),(612,112709740839044),(614,441403896880578610),(615,113809252466820),(617,3210048751038498021398),(618,120406322233476),(619,5192905994554511962463921920802969),(620,8523251547150365327510),(621,53332622811168),(622,9408852908469007163545),(623,9076779987195460681878),(625,1076480171736342663),(629,7932955736241568268423),(630,1139516820879220905),(632,1842008532686258180),(633,8117504253867792375948),(637,562985691106377760),(638,106115557081140),(644,1153061706769506511),(650,1013423728565346464),(653,869294244623491217),(657,139102583783488),(660,810733705035423879),(661,140752589668557),(663,869295345141883030),(669,123709823656081),(670,1031430430090666036),(673,1801492083522560018),(677,9076811512392852275335),(679,9076816019291618295955),(681,77379738971037750632390825),(687,999917328870596761),(694,4685864843627626668057),(695,79169199546393),(696,77380550641284494938177704),(699,122060220711062),(702,123709488226454),(704,68725852823612),(706,9335065932723589333078),(707,139101174472756),(709,9298167931629485654164),(712,76775866352537745550262422),(715,14765236371),(720,64684652643871105590157337),(721,9408852910117939150934),(723,105562780213273),(726,4564054729660228060631581164863513),(728,9445746397715602079830),(732,9445872513898667016349),(736,995365343147057177),(742,76169447894181291301585020),(747,436899747496984607),(751,572024229798355023),(754,144296340689155804304038070802436505927701),(757,1906761920934667505250779770560516),(760,1148557006153883817),(768,125358688239702),(769,139653010940118),(771,130857387475110),(780,122060220588185),(782,436884902009765913),(783,999917328669024391),(788,15436906526),(793,15436906723),(795,77380624464301681490378945),(796,1143983581094486041),(797,314470321470447071964445335577),(798,5192905994554511962466671773802664),(800,702597278212522009),(802,1010196854899879905402200621122),(810,126458199867478),(812,123709488226487),(813,71637267356225689452093606),(816,127008022913160),(818,140203236368577),(827,184664628830322705),(829,1148548761964495038),(830,563017030409134125),(831,118479379190005248588890142),(832,139103322169540),(836,1013429777355882700),(837,1639370194458083372),(838,15369732311),(840,15504023757),(842,7932789082711437377590),(845,1139536614571647144),(846,311992928758686608703401328670),(847,1135037413527748780),(849,138003139313814),(851,77380661164109754017226905),(857,5756068777312087449624),(860,1144045712428351662),(862,1148544913740849359),(863,968382234062151812),(864,16948995741288587545664319651470974980),(865,105007051874326),(869,77077138554231571340304516),(875,572025878663061566),(879,1040449725516685447),(899,77078282130749906077515828),(904,13503588686185123004494),(908,562979093835259945),(914,127007553347720),(915,140752857964720),(916,6789217054780443140229),(920,13758783636),(923,14094147717),(926,8486074287137854234649),(929,279253417023758361),(930,1405117106305249999676573964665131479547158553),(931,13503588675189469765710),(932,1013431426019033128),(935,2150158271677774314969489882955825),(939,1153061708313116862),(940,1008912431551160473),(942,1148557009710989532),(943,140202431144086),(953,15101173908),(954,571987391796207641),(955,14499438108649850052614),(956,1787965337157812228),(957,127008023117957),(958,1751958533056086060),(959,1823994134176776196),(960,140203236540582),(961,846776247694688403),(962,19948751844240868136501252),(963,123708816924825),(964,139102650605716),(965,3285261),(966,51682885427219),(967,1153061707440578750),(969,3252501),(970,572010484829118496),(971,3318037),(972,8301958157414907936913),(973,86321931657268),(974,122060220711091),(976,1013422618247897110),(977,3350817),(978,9076798001589674623108),(979,3219749),(980,3252517),(981,114363102429319),(983,3252519),(984,9076816020391130185906),(985,1769972931565568044),(986,7932946729592270520454),(987,1783483730447679532),(988,74357276821027540949966995),(989,1819512527466643500),(990,1842030525603495980),(993,3285297),(994,8449478084403188375721),(995,127008962699471),(996,127008492937414),(997,1148556458747240655),(998,232759023551496071958751133700),(1001,57733181584613656612864136),(1002,100616656429108),(1003,3350847),(1004,4686035998006323879967),(1005,3252551),(1006,15301664798),(1008,869298094323531929),(1009,14942340130748496445506),(1010,14610298737421724516418),(1011,1787978535861379090),(1012,3252585),(1013,1144000075715584033),(1014,32039854998555396720312336),(1015,67294743390343628106073905321132367893),(1017,3318111),(1018,1013416031312847008),(1019,262472305979671133941301526556),(1021,80273342496875),(1023,563003283292266521),(1024,756685010740740136),(1025,1026900988382969956),(1026,864771401797632064),(1027,869294245831622809),(1029,8523702366),(1032,1134987379439861884),(1035,1143994578694602878),(1036,963850593599782998),(1037,819735405523927094),(1044,963853893275656326),(1045,92367298945064),(1046,657604719426961424),(1051,1148555359436914881),(1061,15436906537),(1062,684627416702812184),(1068,269902968640626434001976442908),(1072,9445881514500583710918),(1077,391835709717291015),(1078,569517405582540486678446145689),(1084,572024230267854903),(1087,140204712960188),(1093,80273342496798),(1102,1148524020201070752),(1103,981897982156013608),(1104,58035154767080934788481172),(1105,9408979023550479794357),(1106,140752589529248),(1107,1035908187637710950),(1108,1108003719121903763),(1109,454893802491289620),(1110,14942159953224739758086),(1113,454892702778163205),(1114,572010484358963225),(1115,9408852909568585605265),(1120,1008886589873487968),(1126,864776896872185889),(1142,828746454143139973),(1143,1153060606787821713),(1149,1108003719927357575),(1152,292756517445337105),(1153,127008693756039),(1163,123709488013469),(1165,1134992872366907445),(1167,2150098844208105591415719610859524),(1169,2150098844208105591415721020260358),(1171,16980418708),(1172,15369633928),(1173,15369773192),(1175,68915560935102387431063700),(1182,55617340012335922936791142),(1188,15101116612),(1193,7932928714644005372054),(1201,292763115857379348),(1203,121504424476732),(1205,292766964819165215),(1206,292766964819157021),(1207,6936804533563372576901),(1208,69827377741886),(1209,572025878461472799),(1210,6383316631413488566420),(1211,140200686117036),(1212,572017632124198943),(1213,562985691106394148),(1214,436896997308620825),(1215,869298094323679385),(1216,4685968426419525967894),(1217,1148536116574019782),(1218,572025878662799391),(1219,436884902144081949),(1222,116008745582729),(1223,139103590424764),(1224,66498963579883003948712076),(1225,572010482681241625),(1226,140204712845519),(1227,51682885394454),(1229,139102986444974),(1230,34088551882774),(1231,391847256133115935),(1233,1148539965200285846),(1234,69827377725500),(1235,6936791021115222950025),(1236,5839020087),(1237,14094073989),(1238,14094344325),(1239,16845807749),(1240,1004416529646256264),(1241,292764215905853465),(1243,833265447134036008),(1244,55315034761450421757214855),(1245,120960373399705),(1246,106114214838425),(1247,4095636594410358423596),(1248,140752589136017),(1249,274854729019115366590001463342),(1250,869283245211238424),(1251,140752589668572),(1252,8117414157133615865989),(1253,17114833101),(1254,1148524020133961863),(1255,7932847631706153353351),(1256,9408663735840825090183),(1257,139103590695108),(1258,572017632124526614),(1259,824242854582845526),(1260,833201119059836952),(1262,127008023134358),(1263,846777897163571353),(1264,833265441161150488),(1265,14765670605),(1266,3210012722241076428825),(1267,436884902009708561),(1268,4686035998007800373303),(1270,6641530511650326749316),(1271,126459139850336),(1272,869283249036443676),(1273,725165861937610782),(1274,55616233081574212350754844),(1275,8485961694400538484791),(1276,84122639171612),(1277,1112492474403037332),(1281,140752589652128),(1282,30240126828564),(1283,563003285573984285),(1284,123615875086324776118198292),(1285,819739254820618292),(1287,833250047998459944),(1289,262470492037476332793191841836),(1290,47833453633555),(1291,846777897163399315),(1292,103366442524819),(1293,109413554888838),(1294,9445602264933595545769),(1295,118210855846020),(1296,77076068480927015890034836),(1297,103913848496181),(1298,9445872513898734166197),(1300,1148539965200146604),(1301,14765711508),(1302,391843405828882440),(1303,14765301893),(1304,8523287566048020906046),(1305,1040449725516660871),(1306,1026940575633997924),(1307,1031423281989845124),(1308,139102315061396),(1309,833250047327371304),(1310,13758939272),(1311,860288146155643045),(1312,119859921879173),(1313,562985691240636452),(1314,9076626847212990808211),(1315,13758603411),(1317,968375087236694163),(1319,1031438677770051719),(1320,140200551833772),(1321,571987392601514009),(1322,7895931627206777421888),(1323,869295894495002760),(1324,572010485164269593),(1327,123708817023136),(1328,16948995716527066676862577939511820292),(1329,15369142419),(1331,14094540948),(1332,9298167939327006572692),(1333,1071980420332527792),(1334,9445868003702574022853),(1335,9445746390018014052488),(1337,869294245496037512),(1338,1148524020133863584),(1340,8412165710906445537335),(1341,85771571437601),(1342,689133764974657566),(1344,17613609744134922034277388468646780950),(1345,869295894495019144),(1346,572025878663061551),(1347,563017030140600349),(1348,563017030140657693),(1349,8523224525002509590663),(1350,13758603412),(1351,13154000905),(1352,869295893421146257),(1353,8449559153044570308740),(1354,135254830145686),(1355,571992890495352870),(1356,6789122481387425824901),(1357,15101100168),(1358,15369781412),(1359,13758922888),(1360,1679496),(1361,571983915489803958286568579094),(1362,83569393803297),(1363,32989308690452),(1364,14094467165),(1365,9445881522749001547998),(1366,887309742174822532),(1367,139100905971886),(1368,32989040255012),(1369,828762948898160788),(1370,572010484829143110),(1371,8523364137141049639047),(1372,34088551882790),(1373,77380661164111953510400169),(1375,127008023027895),(1376,571992890495377446),(1377,9371914363979785339006),(1379,9445804942310728138925),(1380,140753461969069),(1381,9445868003702574022860),(1382,140204578291884),(1383,123709756448921),(1384,247727118711201797),(1385,9445868003702573760684),(1386,436871705521209361),(1387,38387896237737305700835372),(1388,391848905400533023),(1389,846777897297813668),(1390,7895909108658213396501),(1391,130300517498972),(1392,106115557138606),(1393,828761849185280148),(1394,1148524020133961878),(1395,4685909891719199383577),(1397,563009333223759925),(1398,864776896871931929),(1399,69825297104947),(1400,8523220012053610373207),(1401,9076766467043145515040),(1402,247720521641435143),(1404,81915763957782),(1405,121509860581509),(1406,1040455223410835663),(1408,69820151979125755559075862),(1409,30240126844950),(1411,633883637574033531911652163604),(1412,74356022284786947610296468),(1413,8322211907),(1415,563000534983155732),(1416,9076838540034977226887),(1417,123709756686484),(1418,125908846616709),(1420,9371909852130196578344),(1421,1126035161940942995),(1422,8523260544995784310824),(1423,6789122479188067024919),(1424,1040457421293019302),(1425,292764215905927199),(1426,436900847075713053),(1427,1008885487811174433),(1428,53199193175658590463164552),(1429,828755250907390100),(1430,6936696433976968110220),(1431,67626274054214),(1432,623979815286658158755778363540),(1433,562979092895604761),(1435,14430011540),(1436,562985690770677785),(1438,140753461944496),(1439,77378373754333815486283921),(1440,986396082614501511),(1442,125354794885148),(1443,80273476731012),(1444,117657945956485),(1446,1108009218089869510),(1447,15101075613),(1448,118210789040275),(1449,135254360244374),(1450,77077322904563873509220500),(1453,74356280539203979342659716),(1454,314470321470415540720478142508),(1455,238706724847099912),(1458,828754151395762311),(1459,6789217068524942598277),(1460,572025877991710751),(1461,88859811125191751070040070),(1462,9076667379610442653865),(1463,828761849185206425),(1466,1153045214095073440),(1468,4990042272347147856988088550359193),(1469,828750302903738501),(1470,1148557007093506231),(1471,139103053660256),(1472,869294245831614633),(1473,123708011520153),(1475,8523251547150365376687),(1476,9445872482560169549984),(1478,9408708773487305965734),(1479,6936804533563976507539),(1480,68915892985504014513070249),(1482,571987392802971689),(1483,391843406298685448),(1484,115461875736729),(1485,138553902006396),(1486,77380661366797577248817318),(1487,1022420481855627428),(1488,1022418282630906004),(1489,118210654806169),(1490,77380661420849018577494191),(1491,140753462108336),(1492,1013430327111630998),(1494,8523265057949247512745),(1495,127008761372838),(1496,127008962699430),(1497,9297731038475702411289),(1498,990907380098572422),(1499,8523224525002509566087),(1500,47832447107091),(1501,140203236532400),(1502,5192928283519737489895976628191366),(1503,869295344739205284),(1504,9076874545743393079471),(1505,756652568838610967),(1506,9076626847213997645974),(1507,123709957873817),(1508,140203236532443),(1509,117659959222405),(1510,77681785940469776760602760),(1511,9408668240540769550486),(1512,391848905400434719),(1513,1153045214363394201),(1515,15435374622),(1516,101167217836179),(1517,15101116552),(1518,15369781453),(1519,139101174472878),(1520,77078097640791172657283238),(1522,125357210992681),(1523,9445881518900173586611),(1524,77379296154583495754104856),(1525,69827377872958),(1526,127008693616775),(1527,572025877991792671),(1528,1148553159809441964),(1529,9298194926832661831741),(1530,9408708772936409096342),(1531,114362363879569),(1532,572025877991768095),(1533,125355601207437),(1534,563003286043746333),(1537,1148541615004549255),(1539,6789217058628868120709),(1540,292768063861022749),(1543,9408668240540568223894),(1545,756688860038086696),(1547,1153061708178972848),(1548,391848905400557599),(1549,824242854582878340),(1550,828761849185247365),(1551,1148544912532709552),(1555,1153045214430617760),(1556,9408970011955728621740),(1557,32947139744644019507281964),(1559,6752265019837868179496),(1560,562985691240456221),(1562,1148544913941995689),(1564,139652338819167),(1566,846777897163571333),(1568,14647012062339038109700),(1569,1010197459362812227416389943362),(1570,76473007717332334281031812),(1571,572025875844210733),(1572,120960373399709),(1573,74356059173770395689255078),(1574,1112515566226948150),(1575,869298094457921700),(1576,391851654649405465),(1577,139103657705574),(1578,99515802632259),(1579,140202162667727),(1580,16980263117),(1581,120960373399685),(1582,563009333559263261),(1583,15100780677),(1584,69822679752751),(1585,15369773275),(1586,1031430429688012966),(1587,9297807599672186118169),(1588,1148557008100139191),(1589,9076667383459068944534),(1590,69825297080351),(1591,38387195225429858958237718),(1592,279253416822431769),(1593,16912310332),(1594,9445602264932320280729),(1595,8412530502476195242009),(1596,8389484636),(1598,68725651243067),(1599,69827176046639),(1601,9445602264933595422873),(1602,15503966423),(1603,106115154485405),(1605,828750302903738504),(1606,140202833854684),(1607,1148539963723669685),(1608,9298127387684947132540),(1609,30239858483222),(1610,85768417058849),(1611,68725651284027),(1612,1139516820879220884),(1613,127007552839815),(1614,1139516820879220900),(1615,609138741132487128346504085672),(1617,572010485164548127),(1618,13893140616),(1619,864760953282494519),(1620,118210654445701),(1621,1153060607593316540),(1622,8449559153044570308745),(1623,4685909879624235933725),(1625,4686035980413802225696),(1629,108864805675144),(1630,103908211408928),(1631,572024229395554336),(1632,572025876515348512),(1633,120960708944029),(1634,108312969494662),(1635,562985691508899871),(1637,69824827285535),(1638,15503909014),(1639,423386197420032007),(1640,7932969250889076744342),(1645,563017029805154349),(1646,247725469846462489),(1647,1139536614437535948),(1651,67706598095883976588689504),(1657,125357211312192),(1659,571992890025566240),(1660,127008761110703),(1662,981902380337037398),(1663,77378373745326616365891759),(1664,118780872779649556926545964),(1665,125358687567913),(1666,9408947493957323702462),(1667,118211594346631),(1668,21103644601263457654040081686669410348),(1670,69827377856572),(1674,15089733919008555704326),(1676,16980385952),(1677,127008023117960),(1678,122060220211335),(1679,8523265057949247438998),(1681,1157564203729944616),(1682,1153060609606516909),(1683,572010485164277791),(1684,127008694296791),(1685,119688342092277903713206338),(1686,135255434059942),(1687,14429618269),(1688,14429167637),(1689,9408708772937214402710),(1690,121502545199136),(1691,563003284902903825),(1692,563003286043754525),(1693,12953534641),(1694,8523395679381877997718),(1696,99515802632220),(1697,4624854909797813294788254985568404),(1698,562985691710226461),(1699,14429888645),(1701,127008492937366),(1703,114362498031749),(1705,13288743047),(1706,13960265861),(1708,936857587298787463),(1711,69827377872990),(1712,572017631654305817),(1714,828761849185288349),(1716,963817602948472855),(1720,463906499438460975),(1721,144296838723706290810476723457673614475268),(1723,15436906664),(1725,77078319199902630703136940),(1726,1148547662855405744),(1730,140202431144134),(1731,563017030878896181),(1732,119859250946199),(1733,571992890830938144),(1734,828750302635163781),(1736,1035950524204638342),(1737,66800826271056817103773832),(1738,6198795139782940852264),(1747,140203236270257),(1749,9297915703655429546024),(1750,64985961599428849659052072),(1752,572025878662602781),(1753,1026890540740436023),(1754,15235514516),(1755,1139516820946346144),(1756,6789122479188067098757),(1758,124809335308436),(1759,828750302635262087),(1762,436896997979987999),(1763,129757876101284),(1766,815243901531111464),(1767,391848903789715464),(1769,609136019573626447386241253544),(1770,140204712665245),(1771,127008023118020),(1772,15369609380),(1773,144295676237479092629783422816950273032236),(1774,15369732306),(1776,6198813155830516449320),(1777,1035925232349929606),(1779,140753327890608),(1783,140752589668512),(1784,9335088447419096809500),(1785,391858252256043033),(1786,53332152967199),(1789,9335092958717722132648),(1790,9224480049372071608498),(1791,14765670533),(1792,7268863942938726662278),(1794,436878302859436054),(1795,436884899660742676),(1797,140751381332143),(1799,1153061707239112879),(1800,571992890830938160),(1801,436900847075713049),(1803,1139516820879220889),(1804,436899747228540957),(1806,14765236357),(1807,118211258417287),(1808,252559716987521837668862312452),(1809,126459139506230),(1811,562985691710398496),(1812,423386197419933718),(1815,1144037465621504206),(1816,135255434215631),(1817,140203236540623),(1818,963860487056687190),(1819,15301369897),(1820,6789217066326187810969),(1821,572025878327336989),(1827,15301664835),(1830,15369650324),(1831,8523251547150365376678),(1833,571987392802840601),(1834,1076486769141743812),(1835,135254830145734),(1836,1108007568553951367),(1839,140203236311206),(1844,32989040254996),(1845,436884902144081951),(1847,572010483352567839),(1850,139102315061401),(1851,16980304077),(1854,79171347292193),(1855,139102650605721),(1856,981897982155882520),(1861,238707824627228694),(1862,572025878662783005),(1864,15101214925),(1865,8264713354956952313881),(1866,563000534513369133),(1867,391858251249369095),(1870,8412679160296561352741),(1871,130855843766437),(1872,572004985794191385),(1874,2028404386586195586886435954900998),(1875,436899747228540953),(1879,3468379737510098706453),(1880,6789217063577542893701),(1881,1008926177124515936),(1883,950360688592978068),(1885,262474421489161483201370275844),(1887,292768063793995808),(1888,15503908959),(1889,563003286044024861),(1890,9113718494294776807577),(1892,15369691284),(1896,77380661366775030481551392),(1897,77379554359468630516039833),(1898,77076142303916159324823576),(1899,572025879535558743),(1901,572013781216305199),(1904,125908847050900),(1905,1148557009710751933),(1907,572010485164728352),(1908,995408230879887496),(1909,16980336836),(1910,115462479855749),(1912,828759099802173573),(1914,9076622342514455814294),(1916,1031427681043259561),(1917,119687567288493311217205314),(1918,1031424932129742981),(1919,9408965508355497320620),(1920,14765203589),(1921,120960239321221),(1922,391847256133115929),(1924,572004986935042073),(1925,828750302903738518),(1926,8707894651362471149736),(1927,9371909829592087273534),(1928,81917307691044),(1930,74356059178275094828253334),(1931,454896551270432809),(1933,828750302635253896),(1934,21104030036374498170841165133007650847),(1936,68726724976693),(1937,950363987329343654),(1938,8301904129062719258757),(1939,144296838723706290810587421937615168020501),(1941,9445881521099197178046),(1942,423386197419933721),(1943,4685909891719534927897),(1944,69827377856604),(1945,9683596973179999703731512337621482112832281657348),(1947,17614339905927684190041041413173665798),(1949,968375085223272584),(1950,1013431975908999325),(1951,9076653868811761819798),(1952,2150098843603716468584700197396484),(1953,103908211294240),(1954,100617461989529),(1955,17614096554156082120614521895129235460),(1956,470472832268402796639185682566),(1957,68723436593188),(1958,4612122903329531928601),(1959,391843405828792327),(1960,262474118076930293647676858374),(1961,14905541226988472623148),(1962,20771398479259925572409339057071931438),(1965,4612100383681993433110),(1966,9408663735840623763606),(1969,436896996973273119),(1971,9445602264933595521193),(1974,869295893689606294),(1979,139103053660188),(1983,7121267459154894831764),(1985,14610298723676822274079),(1987,119687567144360529008975916),(1991,7121289988698641997972),(1995,1153061709118496958),(2000,98530332310453589293457414),(2003,14905446628856175190060),(2004,981897982156128310),(2008,83568722632727),(2009,9445881489759290073248),(2013,77380661164111953577451680),(2016,69519950026403262925840521),(2021,67623992074276),(2022,77380661429847974045417676),(2023,16616688747296235092697038377055305734),(2025,6198808639032118452264),(2027,563000534983155748),(2031,5608458752490387791896),(2033,12483698857),(2035,391842306719981593),(2038,6678405983748827086872),(2039,454899300049502253),(2042,106115691372716),(2043,1040432131384615062),(2046,10847144930335655264275),(2050,7121271975399979548807),(2053,490925348289396781),(2054,572024227247915055),(2058,572010485164269597),(2059,76775866172376166591283348),(2060,9076667382909313130665),(2063,756674562225528872),(2064,1108012517094187174),(2065,391843406298685460),(2067,139103321989273),(2074,572024227046481959),(2077,9408866404422468894877),(2082,135805055565988),(2084,1405091241687656415246162025162602923925118998),(2087,391848903789715476),(2094,307041168638461097597651427356),(2102,15503843494),(2104,140752992198832),(2110,125359358738473),(2111,125359359328352),(2115,125354526449688),(2118,139653278580777),(2121,8523265057398753271955),(2124,90713400713236),(2125,130857387548838),(2127,100061396803607),(2136,69825498636355),(2137,1153060607593136285),(2139,140204712976567),(2140,140753327480999),(2147,2150098845719558045365482201071620),(2153,1148544913941913775),(2155,140204712976577),(2158,123709689569413),(2160,1139516820879048857),(2165,15301156894),(2166,15302197278),(2167,126458870956128),(2168,126455112728600),(2169,125355601100824),(2171,139653413142654),(2172,125356539822121),(2175,139653413634174),(2181,126459139260440),(2183,125354795393052),(2184,8043708269819782529054),(2185,1153060608063275196),(2188,314473645979557527896218501152),(2189,391830761445163027),(2195,8302034753246746378385),(2196,1139532215585407016),(2197,16979828883),(2205,125909249785989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728056 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115c194835f01ad 0xafc267865b0302 0x1a7c03984610536 0x11ec2a884b30aae) (w 0x144472a850d138e 0x2e9c6f38e0b20e2 0x53c2d68375061e 0x11e45a785350ede)) (q (w 0xd5a06bc4790a2a 0x43c487987030922 0x3ac2b8435783f2 0x53c1ab862b0a16) (w 0x214a075c5350ede 0x395442a847b0cd2 0xc3c5c18ba720e2 0x1dbc23c80d701d6))) (q (q (w 0x9245df40d78a6a 0x1a7c14c82bd0d72 0x53c1878ba71bce 0x313c13540eb8ede) (w 0x9ae25980870032 0x126432b8b1b09a9 0x1a7c15e82bf04d6 0x271c2c98547169e)) (q (w 0x3ac0a78acb0e06 0x16bc29d84d118c6 0x3ae29a876f17a6 0x379c22681771a75) (w 0x14d4229844101d6 0x16bc4e385950b26 0xa6434f40eb8ede 0x2b2c07586b90c6e)))) (q (q (q (w 0x110429a876f029e 0x28406b8c6309a2 0x4ec35f844481af 0x11ac25540eb827a) (w 0x3c1f6801b003a 0x9ae382865901d6 0x4ec5a8800f07d9 0x14d413543578e0a)) (q (w 0x3a4206bc0a101ae 0x27340a0426b8a8a 0x7e406389ed0c12 0x2d3c29588a50ee6) (w 0x110626584c70ede 0x3a42222cc8f006d 0x1824572810f0a92 0x14ac452877303f2))) (q (q (w 0x132c1358441169e 0x1dbc05080d7098e 0x6840c281a88143 0x4c40798f7e81af) (w 0x11e62f089708883 0xbc2265cc87006d 0x1dac1b784ed07b2 0x14561ba8a1c85e3)) (q (w 0x3434156c2ad0671 0x1f1477c452b8782 0x154633489368a77 0xdbc5d6853b0c51) (w 0x165688788748ae3 0x15c652c8571006d 0x2204876866d05ad 0x29642b882d7806e))))) (q (q (q (q (w 0x341c6a0855a8ae3 0x28bc23745ad8a8a 0x35041a2855b025e 0x16742d4832106de) (w 0x3b84541822e8cb3 0x9341b18f230092 0xd0c1a28ff515c2 0x4c190836f15c6)) (q (w 0x72c88d81948cb7 0x1cc80246b98236 0x196c06c86b88e43 0x21dc2d6886f0cb2) (w 0x16742d48c8710be 0x1b22b8c0370ae2 0x1732076c93f01da 0x1c14190847316da))) (q (q (w 0x15c4036836f01da 0x1dc42d406d806e 0x43cc5d6910a8ae3 0x14ec87845cd86de) (w 0xdc2e68037014a 0x29ec07e8f7e8b9b 0x3bd440340fd837a 0x196619087050272)) (q (w 0x27e40b480850325 0x3f4308859d0b52 0x196461c836f1522 0x3f63a080370b9a) (w 0x214144821f1835 0x25fa32dc36f061e 0x10a436846b98642 0x64c4d684830a8e)))) (q (q (q (w 0x64a0edc81903b6 0x76a0c9cee70b3a 0xc841b0835f1782 0xd945708131026a) (w 0x206421e8efd1d8a 0xf542288193089a 0xc841b781bd0d72 0x76e09881350cb2)) (q (w 0xf5c4468bfd10dd 0x64c28d8a7a86c3 0x1d0461c83d706c2 0x3f432d81db12fe) (w 0x1b42b885cd0cb2 0x3b82036c0370642 0xe9480c822f12ce 0x3440638a19068a))) (q (q (w 0x312c02a836f1182 0xa7c83f40fd8642 0x1c2c1b780fd183a 0x31c46040fd8642) (w 0x8641f480730692 0x64e1ea830914e6 0x76e190836f171d 0x1541b2849f20fd)) (q (w 0x30f4190836f1182 0x3f41ea819303b6 0x27ba07ec32106de 0x1c0c01b90ef0a76) (w 0x43ba07ec03701fa 0xf545708d1f0a5e 0x1c84877419386de 0xdbc3818a191182)))))) (q (q (q (q (q (w 0xdbc5c08f1483b7 0x31ac24f907f0642 0x64c61e819303b6 0x284036894b01fa) (w 0x1b601b832106de 0x115c7b38da71bc5 0x64e29c86d281fb 0x64c0ff815914d1)) (q (w 0x64e5de86ef0b26 0x2b8480c844d0d62 0x27345c680fd07ae 0x1d9444e8c8f15ca) (w 0xdbc4a686ff0842 0x64c57241db8642 0xdbc3b2889d191e 0xf547fa83d70642))) (q (q (w 0x93412083c91a76 0x90487b8ae105be 0xdbc5708ff5170e 0x226a0c9c3d50642) (w 0x16a438289411c32 0x2e344b4887d1896 0xdbc1eb83d50326 0x313a0c9c1db0642)) (q (w 0x76e05081930002 0x1d944e680fd1719 0x1b40c981db0842 0xdc190836f0142) (w 0x7fc29c88ee80db 0x263c0ce822f1c2e 0x32640c882f1187a 0x1dac27683d9193a)))) (q (q (q (w 0xdc1b7832100da 0x18640ff406d8142 0x148429c860519fa 0x34ec1478db70daa) (w 0xc39c87170836 0x3fd434b873f0b96 0x384c44640fd8ed6 0x137c49a884f1872)) (q (w 0xc07e837706b2 0x167420d8d3b051e 0x1c5c37786e50e7e 0x1dac7fa86970e72) (w 0x3f620f8bdf0142 0x35da0c9c029099d 0x263c3b580fd0a2a 0x76e0018934833b))) (q (q (w 0x56c60d858f1e01 0x424c26c817702fe 0x7ac22b83091a76 0x56e3b5837721c2) (w 0x33342e580cf02fd 0x5dc4cd86010b1e 0x8443b58515131e 0xa820adc32f02b6)) (q (w 0x56e3b5815b1a4a 0xe5444f866f1469 0x1bb438b80d51c62 0x1b40ce870302b6) (w 0x263c3b580fd0a2a 0x13c29c80a282b7 0x1bd417186d306da 0x33e4356824f20e2))))) (q (q (q (q (w 0xbf46bb80a38e06 0x1dac07e851502b6 0x1dac051415b931e 0xc49b40a385fa) (w 0x3f40518d7682ef 0x2d7a051c15b17be 0x230c417886f00ce 0x5a0bfc003109e)) (q (w 0x13ac09d84710b6a 0x327c1b6837702fe 0x1b3437386f50a72 0x1a6c78690b90daa) (w 0x1a3c6fd87271c16 0x1dac036832f0146 0xbf41ef83dd01fa 0x249a051c15b17be))) (q (q (w 0x2e444de8ef113da 0xdd45c4844b0482 0xf7c5ef82fd0146 0x1dac036832f02b6) (w 0x1ecc3e784128147 0x56e27a8fa881fb 0x20fa0bfc0e51e8d 0x361a0cec85d0fb2)) (q (w 0x1774442424d8db6 0x94607f8250851f 0xcca14fc3bb0f79 0x14dc64d42e3849a) (w 0xd8623a889e85e3 0x2e1a1b7cd5501d5 0x107c5c343d9884e 0x106e63b803687d3)))) (q (q (q (w 0x10f62e185b3002d 0x6a2225c53514dd 0x3b0c4334451879e 0x1aac24d8606893f) (w 0x2c245db8d4089b3 0x3ac4ee44eb8642 0x1a62c0806881d7 0x1e0a276c2bf0d3d)) (q (w 0x174c0704515864a 0x146e1e18c5c81c3 0x3a2297c3b71cd1 0x138c25945379ffa) (w 0x5f2271c4b10c0e 0x39bc41f417d858e 0x4b4013877e858f 0xcc41998fef1f4e))) (q (q (w 0x1455c83531772 0x34f229dc3170696 0x6d456081110466 0xd4418f83548b27) (w 0x97a18fc34b000a 0x16ce1db825f862e 0x1922e6c7b5006d 0xff42d940658a8e)) (q (w 0x196608280368b67 0x196e1fd81d11c4d 0x181a34bcccb1131 0x43746aa404b8096) (w 0x1ae60908d688d37 0x138a36acfd3119d 0x6a271c04900aa 0x28bc75b472180ca))))))) (q (q (q (q (q (q (w 0x22f239ccc5b021a 0xef443746d58daa 0x121c5ce473f920a 0x1ed608580368f07) (w 0x11aa158c01b0561 0x15646ff859b0192 0x166e620899c8193 0x1caa3e2c3fb1c4d)) (q (w 0x402c39548078786 0x12a43db48138782 0x20962df85968953 0x17a413c3fd1c4d) (w 0x172c70e405f87e6 0x16d401a855a9083 0x44a439d48458e2e 0xf5e1eb803690cb))) (q (q (w 0x17fc4c1850d1555 0x3b8c43248838dfa 0x230c37e85451106 0x1c563b087150006) (w 0x1d862e88b251101 0x162a432c8cf0b52 0x2cda2c5cdcd14ce 0xdc3ff88431826)) (q (w 0x233c0c3860b0b16 0x220e37e85451cb2 0x16343aa83f11eb5 0x210c6098a690ab6) (w 0x61c30587ff0786 0x15142bc81111cb2 0x225e46785a90dfa 0x1be411386570c65)))) (q (q (q (w 0x26dc09f83250a2a 0x1d544bb83d51c02 0x29a42ad858d0ea2 0x220c44b80371b9a) (w 0x61c1a5860b085e 0x15e42ba8e590e2a 0x21943b285450dfa 0x1f9232bc8d10e2a)) (q (w 0x3a5c3bc8ea50d0a 0x1b6438680df01ce 0x3a543968e690e5e 0x220206fc3170786) (w 0x1be638a88cf140e 0x2cba38ac7650ea9 0xf0c06f872d09ee 0x195c37c88c289ef))) (q (q (w 0x1a346bb465791a2 0x1cbe38d88370df3 0x7ac5078f110351 0x2a52432c42f0d4e) (w 0x54406c81a71b12 0x210c08c88810396 0x1bf4440876510ca 0x254161820b0536)) (q (w 0x28a4184869907b6 0x1abc5638860834f 0x1d9439781a7113e 0x69e514830910c6) (w 0xb0e2728509113d 0x1d44368870915bd 0x1abc2e4889e8a13 0x1bf446782c30a12))))) (q (q (q (q (w 0xc243b28dd50b3a 0x218c0d385b71452 0xb0e07f8a8c834f 0x3645464309913e) (w 0x210c0e5811902a2 0x17f4440889f0612 0x195c43181a70bfe 0x204c50941a791a2)) (q (w 0xe2c46480370912 0x65442181eb1cbe 0x8cc202840b0186 0x38a41a886d9090e) (w 0x265c2b380e10ad6 0x22fc2ee812b0f1a 0x22046ea88cf1196 0x195c43181a71186))) (q (q (w 0xc46141a791a2 0x17f473b889e8613 0xc265be8c690612 0x656215811b0329) (w 0x3c0407f8c2f02cd 0x10bc42189d903d6 0x654440438b9176 0x218c1c588cb0913)) (q (w 0x22ec18488cf0b52 0x177444045098b3a 0xfb2284c5090caf 0x4ec5a88a470ebe) (w 0x15146838e1d1002 0x218c28488c30e5f 0x167418488cf0b52 0x1cbc45d45099176)))) (q (q (q (w 0x16dc62b889e8e5f 0x1cbc3afc5450b92 0x23ec60987308e5f 0x1bfc09c8bf51a66) (w 0x316c40047318a8a 0xdc66889cd0276 0x151439888430ffe 0x218c18488cf0842)) (q (w 0xdc4e6858a90c3 0x151439888430ffe 0x233c305886109d2 0x20022c5c8630612) (w 0x334409d89cd1a8e 0x108443187ff006e 0x227a184c309119e 0x210c09285fd0bfe))) (q (q (w 0x22ec397858b0612 0x108437f8714824b 0x162e61e80368613 0x1cb461783a50786) (w 0xc2437887091a66 0x27643b08c69119e 0x142445d842f1086 0x1c5675388808613)) (q (w 0x49446185090612 0x3ec1948d948613 0x3ee0f58d3302c6 0x18440e78db91045) (w 0x3ec61788810bba 0x210c4ec81eb01fe 0x230c28488bb085e 0x1c54092830910c6)))))) (q (q (q (q (q (w 0x69c28481251186 0x17ec3a440fb91a2 0x1eea092c62b0c5a 0x17d431341a7915a) (w 0x4942928749113e 0x1d9c0fc8125914a 0x73e07d88c511a2 0x227a184c7670839)) (q (w 0x1d244e385f50f42 0x6f444081190612 0x22ec0e78843024a 0x3ec46287670142) (w 0x407c46140fb91a2 0x49605088bb01f6 0x35dc2f98361005d 0x15143a48ddd138e))) (q (q (w 0x21a017c1250ede 0x7e46aa84b31a3a 0x2dd405585f7091e 0x1dbc29a8125005e) (w 0x9946428d76805f 0x2c64244882a8157 0x232c42180ab1186 0x3ec01788c50e82)) (q (w 0x38432589c2824b 0x16a443141cf8ad6 0x6ac4ec86111eda 0x25c40a4842f1996) (w 0x3ec3a08b191186 0x73c44081ab8222 0x1c2c76b8a850186 0x13d446588bf1056)))) (q (q (q (w 0x230c3a08b19024a 0xc2601788c501f6 0x187c2bb8d551b59 0x14840928309091e) (w 0x10c41328d76824b 0x355425980711002 0xc26092850b0a42 0x1c142a2836f01a5)) (q (w 0xc2442189931176 0x3ec01788c51102 0x180c092850b0a42 0x3ec0178741024a) (w 0x28ac5118036824b 0x230c51288bb0e76 0x20ac3848d230146 0x10bc4b8874b119e))) (q (q (w 0x36aa184c0fb0e82 0x103c45d838b0146 0x17843a0859d0612 0xc2607d802f118a) (w 0x145c6bb877b01d5 0xc244c988b51176 0x151407d802f118a 0x2002075c59d0d1a)) (q (w 0x1be46668431026e 0x231452c88431e02 0xd8607580fb005e 0x38bc2af89851175) (w 0x44a44678a591086 0x1d042a280eb06c2 0x3ec01788c5024a 0x6ac1e981ce81d7))))) (q (q (q (q (w 0x30c6af8a850c1e 0x1c2c0ca88430612 0x22fc07588c31056 0xbc46285e11196) (w 0x278401b402f81f6 0xbe017888081d7 0x1a6a092c5e90fed 0x178415341ab9a52)) (q (w 0xa9e6598f52839f 0x652184c1091bc1 0x12646bb41958bba 0x414038833b147a) (w 0x41623a85611826 0x299c77688a91001 0x124774433b8a8a 0x2d4c23a833b0ab2))) (q (q (w 0x151462b86fd113e 0xff44c0433b9b0a 0xdbe48b803686c3 0xda05dc3fb0175) (w 0x167c3084325864a 0x42e08584508717 0x17e4440904f1185 0x1d8c07d8623117a)) (q (w 0xc4b0441d8e82 0xdf61be803688a3 0x13d60ea80e312c5 0x10e46c382a51f95) (w 0xda157c3b3055e 0x4dc66645098fc2 0xa0c19e82868a17 0xf861f080368a4b)))) (q (q (q (w 0xda10cc219006d 0xd1401b43418682 0x8961128036868b 0xda1b5c36b006d) (w 0xf2401b43438686 0xf561ea80368793 0xda1a3c347006d 0x25bc01b43498692)) (q (w 0x43e197810e8bd3 0xda083c107006d 0x3c401b40f581ea 0x3e607c803681e3) (w 0xda080c101006d 0xcf401b410d821a 0xdee1bd8036867b 0xda1bfc37f006d))) (q (q (w 0x269c01b421f843e 0xdc61b880368c07 0xda1b9c373006d 0xcbc1f743218642) (w 0xc8e191803687df 0xda1e8c3d1006d 0x89c01b42218442 0x8a61148036844f)) (q (w 0xe1a311c9af006d 0xcbc1c24387865e 0xe0e1978382870b 0x8c2115c32f0455) (w 0xcfc01b4231865e 0xf8e1f18036867f 0xda313c9bb006d 0x2b6c01b464b94e6)))))))) (q (q (q (q (q (q (q (w 0xf3e1e780368d37 0xda37ccb99006d 0x2b8c01b47099746 0x1cbe59880368e2b) (w 0xda398caaf006d 0x2f1401b474b979e 0x1dee5b380368ec3 0xda3d0cb3f006d)) (q (w 0x2e8401b47e1973e 0x80e10180368fef 0xda411cc4f006d 0x26b401b486197b2) (w 0x220e6b2803690cb 0xda44bc8a3006d 0x227401b48a39a86 0x22a66618036913b))) (q (q (w 0xda456ce01006d 0xe8401b48af944a 0x22c662a80368743 0xda45cceb1006d) (w 0x24bc01b48d396de 0x235e1978a9291ab 0xda46ccd47006d 0x22c01b48db9566)) (q (w 0x23765da80368117 0xda3acc759006d 0x286c01b48df980e 0x238e77a803691c3) (w 0xda472cefd006d 0x2d5401b48e79e7e 0x23be7ae803691d3 0xda47dd017006d)))) (q (q (q (w 0x3fb401b490fa032 0x24be7fb8036922f 0xda499ca17006d 0x3ecc01b495b9df2) (w 0x1fd63fa803692cf 0xda4b7ca21006d 0x17c401b498193f6 0x260e71c80368be3)) (q (w 0x31121f2c3e5006d 0x11fc01b4989865e 0x25fe4bf803688ff 0xda06dc0db006d) (w 0xcbc108446188c2 0x262e19789ec8423 0x22824cccf8f006d 0x277c01b48a1865e))) (q (q (w 0x4be09780369343 0xda4d3c9d1006d 0x71c01b49ad9372 0x26be50c8036838f) (w 0xda4dac9cd006d 0xcbc11f40a5814a 0x26de5848036847f 0xda4dcc32f1681)) (q (w 0xcbc294446588ca 0x26ee56780368a53 0xda4e6cc4b006d 0x1dc01b495392a6) (w 0x27461978cac80ef 0xda4edceb7006d 0x3d1401b41998332 0x15c62b8803693bb))))) (q (q (q (q (w 0xda0c8c191006d 0x3b401b41b98372 0x16b62d6803681db 0xda275c4eb006d) (w 0x1ca401b45158a2a 0xcbe1978a368e53 0xda3c3c787006d 0x1ce401b49df98ca)) (q (w 0x278662480368e73 0xda085c10b006d 0x1ae40a840378a4a 0x364c501452591e2) (w 0x27ae0fc85350ede 0x54a4f6c2551271 0xb7c23049fb9882 0x17406c8ba71506))) (q (q (w 0x1dbc0aa81511d16 0x21bc44686b9061e 0x28447881bd03e6 0x13847aa893685bf) (w 0x277c2f785e7063a 0x34344b98c710e5a 0x2504446870b1ca6 0x1684162842305b6)) (q (w 0xfc41d283c5127e 0x24ec16f845d08be 0x284478876f122a 0x25c44a042db861e) (w 0x24fc1f885d10b46 0x346463a8a5f0b62 0x223216fc76f03f2 0xdec1f884618e86)))) (q (q (q (w 0x23c416f884f05b6 0x11841bd45b18142 0x213c05088f105b6 0x24e2230c8c305be) (w 0xb0449b84051e66 0x168c2988039111a 0x1dbc48a893b1c1e 0xe61628317061e)) (q (w 0x35cc49c8dc70891 0x311c68684070d06 0xb1423080391282 0x9c56e80dd0b42) (w 0x2ac4734893f0416 0x16c422d83a5078a 0xc3c3b789151276 0x213c16d837b062e))) (q (q (w 0x28447888c305be 0x7cc56e85248073 0xdec01c83c5837a 0x230c16f884f05b6) (w 0x5241e240398142 0x2c1c20584a885b7 0x223435c8c71080a 0xb6c1e6893f0e32)) (q (w 0x245449d8317070e 0x97405088f10ede 0x3d0216dc1490072 0x101c18b8353172a) (w 0xb7e107820d1572 0xe1e00d80172221 0x183a06fc5a901bd 0x19e406f85d909ee)))))) (q (q (q (q (q (w 0xd2c00285a90e5a 0xfec21b40df8786 0x36e4b780da878b 0xa7a0c0c58f0301) (w 0x151462b429f8756 0x1016413890a879b 0x1322224c5f91919 0x278a230ce1d01ee)) (q (w 0x11f422144f78a8a 0x149627b83568887 0x110c4018669114d 0x14942a28d070d1a) (w 0x110c69486888887 0x1514382849d09ee 0x1dbc0de84048887 0x11244e3862512be))) (q (q (w 0x34a447b85f30a6a 0x2374422895d0886 0x17cc2a2854b169a 0x125c5ed44059a52) (w 0x1b942ad80c91a3a 0x3262a285f3080a 0x31c4538d1d0965 0x2bf42478f030ab6)) (q (w 0x15142be851f0bee 0x10140648688880b 0x35645a940c984d6 0x11266ff898a880b) (w 0x15f42bb80350039 0x1b946ff898b021e 0x354a01ac26b0a8a 0x3c26f44f7892e)))) (q (q (q (w 0x6a26fc54b027e 0x147e24b857d1752 0x18943b784f703f9 0x147c2b98535138e) (w 0x137c6ff855908d6 0x110e13584430a8a 0x742f9803502c1 0x6409780c70afa)) (q (w 0x19a4401403584d6 0xd601a844282c3 0x156423581370a3d 0x9ac2a28f0101e6) (w 0x147c0248bda8887 0x1a340b0826b092e 0xd407b8e1d0192 0xd62a2855b0886))) (q (q (w 0x255c4488e5310a5 0x3c72064ce230cd2 0xc3c6f3426b8e16 0x362c67944438ede) (w 0x110c87f910b0b4e 0x20c30183a509da 0x2bf4064879d17b6 0xfb41e685f70a8a)) (q (w 0x15f409980c71d92 0x16ec1ab85af003a 0x17dc05580350b7a 0xd42dd85af003a) (w 0x3b2457e83571c46 0x16bc00e857d018e 0x3262a280350b76 0x110e4ae83a51349))))) (q (q (q (q (w 0x137e4ae8bf31349 0x137c485837b0155 0x103c3a18443115a 0x257c47b889310aa) (w 0x16fc2de859d0192 0x2bf41e683570032 0x31c2fb855d0266 0x16ec2d7801d0afa)) (q (w 0x64a055c545006a 0x3262ab84ad1a3a 0x2ac09f80490965 0x1c14247857d0a6a) (w 0x133a09fc545093a 0x123c2a280c91356 0xd42fb813f0c3e 0x16ec34485350156))) (q (q (w 0x15aa01ac0350b5e 0x1d42055ce291602 0x32637e871b0bfa 0x52c3bc84db0fc9) (w 0x145c6a7413f81ca 0x64e37583448297 0xd5e1b9832110d9 0x8de11b812906a5)) (q (w 0xd4e1448fc10501 0x103e038813702c9 0x110e18787651575 0x1cb46c384e10d15) (w 0x32fc509449d876e 0x13b6110864689bf 0x5c41d7870f0721 0x83c006835d127e)))) (q (q (q (w 0x8d409183ad1d3a 0x230c55c899d046e 0xa8c1f889151276 0x3618b888d12ee) (w 0x18020b8c7651f75 0x83e461866d13da 0x5c6211834b02e2 0x13f41ed800d10dd)) (q (w 0x364bb842302e2 0xae40068c1706a5 0x5c421f843b057e 0x361a589770846) (w 0x83a0b8c9410576 0x1d9422e82bb85fa 0x5c44a0800d0696 0x19644ed8e4c801b))) (q (q (w 0x5a402b84b082e3 0xbf4114881885fb 0x11ec0d88e4d131a 0x5b20b8c65902e2) (w 0x320c31e42298f36 0x6cc4eb42fd86ee 0x19a44618937035a 0x24e41bb844d0cda)) (q (w 0x108437f821505fa 0x135a0d6c9050eca 0x1bfc10a81ad14ea 0x6b648287650842) (w 0x307c59e839f19f9 0x369c3548f2b0e36 0x230c3b2866d1272 0xbf6211820e8367))))))) (q (q (q (q (q (q (w 0x341c081b38366 0x2412006c8f10e82 0x146c49f41b38366 0x305c34190d706bb) (w 0xeb60dc830f0eca 0x21bc1d685511271 0xf6e4828a5503d6 0x1b34341868f06b9)) (q (w 0x21bc52a876507b6 0x24140dc830f03d6 0x320c1d28ab086bb 0x96c1a989770416) (w 0x6e418783810eca 0x7ac43783ad11e2 0xd743588551001a 0x21bc0d983ad1272))) (q (q (w 0x6b40068a5503d6 0x19a449c400d920a 0x168442741ad8d52 0x16dc2a38ee08367) (w 0x54439380d919fa 0x24fc0c7886f0d72 0x6cc22d887f037a 0xc5c427876508c6)) (q (w 0x96c150418f91e2 0x24dc0c7837b0a7a 0x1abc35486b1035a 0x63e482830f001a) (w 0x145c49a89771da1 0x1b3436980390d26 0x259c0de830f04ba 0x1f8432e41ad8eca)))) (q (q (q (w 0xafc25382190df6 0x1b4c569864b1272 0x6b449b86690d9a 0x1d9418785f106f6) (w 0x18540e5888c835b 0x174436981b38a2e 0x6b418b84630eae 0xc3c0c78039126a)) (q (w 0x23c4482876504ba 0x1b4a0c7c00d109e 0x17440d941ad8eca 0x24d429885a28367) (w 0x1d9417e87570366 0x6b615d81ad109e 0x63c0d686b1041d 0x21ba0c7c00d120a))) (q (q (w 0x2f7c1e5893f0ffe 0x241410a8654835b 0x2f9c5b641b3831e 0x110c48781ad0d62) (w 0x108437f89350366 0x24143b2818f0142 0x2232006c00d109e 0x6b649a818f9326)) (q (w 0x39320d9c8f105b6 0x1764034420f81fe 0x231436a88630c22 0x1b6c39540699186) (w 0x6c44c6892884b7 0xafe27285ce8577 0xb6e1e185a9161d 0x12c427385050561))))) (q (q (q (q (w 0x151c379847b0c7e 0xaee15d81b1131a 0x12d4255807108d9 0x23cc0ec87c485fb) (w 0x21c44188907111e 0x29ec30b4353889e 0x2d44de835306bb 0x167410786f90c6a)) (q (w 0x16d429c85350a2e 0xbf429084e50036 0xaec6ee81b100c2 0x1c4258849700b2) (w 0xd7487740b588f6 0x1c40cb80b506a7 0x377428b859d041e 0x18417e85390a6a))) (q (q (w 0x2d623d82bb0362 0x12c42e780851311 0x2d423684d508e2 0x18417e84e50a6a) (w 0xaec37c820f1bba 0x173a05ac47b0362 0x78430b41b199be 0x216a107c83d103e)) (q (w 0x214215dc83916be 0xbf6438883116be 0x2d43ff86b30c2d 0x83c02e80b50576) (w 0x14840d885b505fa 0x145c27285350a72 0x11ec25884ab00ba 0x219a107c59d016a)))) (q (q (q (w 0x1c0c50288fd05b6 0x393406c81ef1bfa 0x82c2e785470b1a 0xfac25082cb0d22) (w 0x182c10785630006 0x167452c885e83df 0xbf605a883d0577 0xd7630b8a8f02ad)) (q (w 0x6f40f08313103d 0xbf443e876506ba 0xe3c5878869074a 0x11ec41e8f7710f6) (w 0x364132859d016a 0x36416d42fd9d92 0x39dc77581b08627 0xd72132c26508f6))) (q (q (w 0x99442d838f83ae 0x3b2406c82fd0626 0x182c2ce80b508f6 0x21bc1c7884e85fb) (w 0x11ec0f782fd15ba 0x76a0f7c59d016a 0x82c59942fd8b7a 0xfac25082cb0627)) (q (w 0x2d44a5887110a2 0xe3e0f782fd041e 0x1dbc1d6c5a702ad 0x20c13d850d0da6) (w 0x364087822b003a 0x18fc726802b057a 0x11ec37386e9208a 0x16ec6318535016a)))))) (q (q (q (q (q (w 0x154a13dc92b00ba 0xa404343db8ede 0x18ac4e881fb1c9a 0x2d423d8d9107b6) (w 0xf6e3b7892b0a6a 0x38c4015801d08d9 0x23aa1f5c6310596 0x28140ab886703aa)) (q (w 0x8ac13e827106d2 0x10ee02e820b1d3e 0xeb602e80830759 0x2ce31580b30da5) (w 0x2cc36386210179 0x191c04b83ad010e 0x31c06580d90876 0x364405a846d14c6))) (q (q (w 0xf6c23d85351caa 0x9ec1f584a10a1e 0xe3c4958c630b76 0x27447264087841e) (w 0x25e23d807d0052 0x20f406c83c3161d 0x11b40438a6310b6 0xbf41c7892b012e)) (q (w 0x7bc107859d016a 0x1c2c3418806810f 0x268c373894d0c7e 0xd42a2847b152a) (w 0x173c1898dd88167 0x25c4c580b30b12 0x21c4132894b1d92 0x21c01a80b510a2)))) (q (q (q (w 0x31c05940bd83de 0x1c2c40340b39d92 0x1aec36280c9129a 0x135401986470d06) (w 0x12d415f85890166 0x9944a58871017a 0x7bc0438ec9006a 0x24ac2e7408788f6)) (q (w 0xcbc379807317ba 0x14a44dc8e4d124e 0x2d423d80870026 0x152489d810e810f) (w 0x21c2ac85610de6 0x6a043c0b508f6 0x11bc5ee8073194a 0x165c379854711ae))) (q (q (w 0x21c23d8559162a 0x11bc2908a4e8167 0x11ec2a482b111ae 0x6c29087aa817b) (w 0x20b40f0835c8197 0x213446084ab0a72 0x393406c80f708da 0x16fc2ce80b5017a)) (q (w 0x2cc2e485b70196 0x290205ec47b010e 0x2cc2db80bd012e 0x133a043c47b010e) (w 0x1bcc15880cb08fe 0x1ed45468e4d00ca 0x25e23d8087038e 0x12ac2ac85350361))))) (q (q (q (q (w 0x11b426484cf08de 0x25c23d8087038e 0x32c29683e68167 0x11fc3798864817b) (w 0x11ec05e80b28197 0xd4a059c0870196 0x167463180970a2e 0x135431883e70a72)) (q (w 0x21c2ac81c70196 0x2f6059854708f6 0x6c684f86b911e1 0x2f427686c9006d) (w 0x13541f3804d00b2 0x151c72681c70196 0xde23d80870166 0x55c0e98a7b1061))) (q (q (w 0x12c402e807321e2 0x25c05a8631006e 0x151c72680d918c6 0x2cc26a83e70a72) (w 0x11ec04381c70196 0x12640258196806f 0x6f422f8aec8097 0x12c87890ef0c2e)) (q (w 0xcfc36486bb0d8a 0x2a7431f8221067a 0x16741f38517006e 0x151c26a8e4d0ab2) (w 0x25c06580b318c6 0x2d423d8087038e 0x12e633885a806f 0xc42781e1105d)))) (q (q (q (w 0x151c15840598096 0x31bc0a640978a92 0x176c0908f2d1e5e 0x1b9c68240b381ca) (w 0x29447878000817b 0x29443a940cb87e2 0x28244358d14832f 0x7be2ed89d483a7)) (q (w 0x77445f8069119d 0x16a446288bd10c6 0x1a63058187119e 0x35da107c5351e79) (w 0x9ee3248265806e 0x2202153c2a70869 0x2fbc44042b1998e 0xc4e3b1878e85fb))) (q (q (w 0x234217ec2fd1179 0x230c41582fd040a 0x309a197c5bf006a 0x16fc19781f30ede) (w 0xbf601782fc865f 0x230c415820511a2 0x2694468433d806a 0xbc01b86d50f96)) (q (w 0xd4461882b0006 0xcbe19e859d065e 0xd446182fd1055 0x1074082884285fb) (w 0x17d444f877301b2 0xbf44688535191a 0x104a082c32f0e92 0x14fc3eb85670242))))))))) (q (q (q (q (q (q (q (q (w 0xa7217ec9c31886 0xbc45e800904f6 0x3b5c45f88cb066e 0x23142ed80c3150a) (w 0xa76415870b020a 0x78c13d87951385 0x2a1476b88bf1196 0x20ac38585db0186)) (q (w 0xcf601788bc865f 0xa7455a853f065e 0x122214ec105118a 0x231441588cb0bb2) (w 0xfc278432f820a 0x2f0c2b5802302aa 0x184426d859f098a 0x20ac45f88cb0856))) (q (q (w 0xa7407d88bd03c6 0x195c1978105118a 0x220201fc105118a 0x232c60788d1039e) (w 0x231432c8715117e 0x210c51d8321020a 0x35da14ec8bb007e 0x2e1c14e8c2f11ca)) (q (w 0x10bc03488631106 0xc8438a80cb0006 0x22ec4ee8a3b0cb2 0x414462803f1086) (w 0x218a034c5631056 0x3ec265870b1512 0x26841d28069117a 0x20ac45d8a3b0642)))) (q (q (q (w 0xfc4218105118a 0x1a64c28880807f 0x231441588bd01f6 0x2202065c03f020a) (w 0x231401f80cb1ec6 0x146417a403f820a 0x1efc14eca130197 0xe2c66383f50592)) (q (w 0xabc27d843509b6 0xedc0e8832f9b8a 0x232c440833d0bba 0x414462882b117e) (w 0xa74309403f807e 0x186410b85d10d0a 0xfd445d87a90f7e 0x10e44b683ff1f06))) (q (q (w 0x230c45f88cb130e 0x23140ee85a9007e 0x3f5c74a80e7020a 0x210c2d483b705b6) (w 0x220408288c50ffe 0xec439686db0e1a 0x41446285a915d6 0x39e07d88bd076e)) (q (w 0x17fc2fe8a67113d 0x10d41fd88bb0abe 0x231407f888103a2 0xfc4618545020a) (w 0xac615888bc853b 0xc247268669118d 0x15146428e591192 0x1d3a16dc03f1186))))) (q (q (q (q (w 0xe2c30a84db0196 0x1df43df82db0ba2 0x10e416482af0562 0xa7442181e31e9a) (w 0x22f41db80e710c6 0x232c46880fb0dfa 0x230c08288c5117e 0x330426f40cb807e)) (q (w 0x10e42d2859f0552 0x26946c381e3201a 0xe2a073c70b076e 0x39c19e40fb8baa) (w 0x22fc08288c50196 0x1784636429d9196 0x218c07f8d2e8553 0x41446280cb1d1a))) (q (q (w 0xfc461829d1086 0x1cb41db833c853b 0x32e065870b053a 0xd5c1b9813909d5) (w 0x234214ec5450e0a 0x2002034c6fd00d2 0x151409b813310ca 0x34a158c03f1186)) (q (w 0xa7445d82b100d2 0x23140c38065113e 0x151432c8a67020a 0x1a6065803f1186) (w 0x268c45d82391101 0x162436d88d10c32 0x1b54534872d134a 0x22c39188bd00d2)))) (q (q (q (w 0x231406584470cb2 0xfc4618545020a 0x1d7c4544069805e 0x232c44081cf11a2) (w 0x32c01f88c3117e 0xbc45e8105118a 0x82427c8ec28197 0x16a4396870d0c2e)) (q (w 0x32c43186d50413 0x210c01788bd03c6 0x41446288bf00d2 0x17f442240698e46) (w 0x316419d849707da 0x230c2a28069119e 0x232c0e7403f807e 0x22f408288c5117e))) (q (q (w 0x220401f88d1005e 0xfe2df89e0805f 0x6a2034c3a7154d 0x2ac2065c08f020e) (w 0x10c4ce4105854a 0xc4a040439572 0x10bc00641a9806a 0x6a601a81a90006)) (q (w 0xd48138003109d 0xd400186008473 0x16f42c38cab08f6 0x144400d429d8eda) (w 0xc3c23589c7174e 0x1c5c3118475053a 0x161c09788af1956 0x6ca14ec5bd0eda)))))) (q (q (q (q (q (w 0x8e40d4834b0006 0xba0d4c29d006a 0x10c7a841b38702 0x1eb41fc8d008473) (w 0x1c0628b6b133a 0xdcc46a4007862e 0x2ae2062c6590642 0x213214ec40d206a)) (q (w 0xac6239813b0faa 0xc8437f896f06c9 0xc263e9836485b7 0xcee4248bef107d) (w 0x3d4a19ec0372215 0xcec42d433f8cfa 0x24ba19dc00310ba 0x29487983710562))) (q (q (w 0xcec4278321067a 0x71469a899a8563 0x7160a788510bc2 0x71441e85cb1335) (w 0x20fc210885d083e 0x28423c8850838b 0x71442d83f1107e 0xcf20e2c42110ba)) (q (w 0xb3415843538c92 0x21241f8800b06a6 0x2142158c741038a 0x43cc7f18bbb1cd6) (w 0xd761db803706af 0x81c10c83a50fc1 0x294879835706e2 0x21241f8833d06ba)))) (q (q (q (w 0x20fc5288425038a 0x3a7a0e2c2b110ba 0xff416642078a72 0xcf61c08a568563) (w 0xd5e0d4814f11e1 0x16f44e585a31919 0x24141fe8cbc86bb 0x38c4629438186ae)) (q (w 0x1b9438b8cfd0cd2 0x6f41c091130e76 0x16f449b8a0305da 0x23c41ae89410ed2) (w 0x31fc67b42ed806e 0x1f8c26282a7053e 0x1c2c0f28d3701f6 0x5c40dc8600853f))) (q (q (w 0x6041d0417186fa 0x22b423583d70792 0x19641be87090116 0x26042c385ce8373) (w 0x13468e8b530b12 0x36fc0b48f6d03f2 0x13a432c837d026e 0x12b2153c08b0e12)) (q (w 0xa24017435d8852 0xe061eb83488513 0xba1c5c6f50685 0x6640dc42218442) (w 0xd0a153c37d054e 0xa9c0b8438f8dee 0xeb632c8168854f 0x4dc0dc88d902e1))))) (q (q (q (q (w 0xa9c1be83ad02e2 0x6463b5819082e3 0x15ea0dcc3230745 0x4dc0b4804d071e) (w 0xa9e3788342809b 0x25dc1508ba508ad 0x21cc5038890871f 0x864017866f1286)) (q (w 0xc8c3b2838f044e 0x25fc24281eb054e 0x225c03b817111d2 0xe3e4cc837d1302) (w 0xeb64478ccb11e5 0x30e437b84470c21 0x14240de8563075a 0xe3c000832102e2))) (q (q (w 0xc03b438f9332 0xdf44d08171071e 0x5c41d6894c871f 0x1164191897e8763) (w 0x26641c781f90ede 0x21840a3438f86fa 0x59c0b8856306fa 0xdf40fc8b2b1b7e)) (q (w 0xf0e01b8ad2828f 0x161c1ea84fd0d62 0xe3c1e48d3b071e 0x21c40e0883087b7) (w 0x34e20e0ca7b111e 0x30e44b8887d0fd6 0xdf43d083b107e2 0x1dc1eb81710ac6)))) (q (q (q (w 0xf6c0a3838f0b0e 0xb841e141f583ea 0xdf427e8d3b08ba 0xe3c2c383c907aa) (w 0x27c4665886685c3 0x1dc1eb8ee70b52 0x21f21e1c1710b0e 0x158c61c83c31a72)) (q (w 0x161c03b83d702e2 0x7041ed82e10762 0xe3c1eb814703ea 0x51c3a083b08383) (w 0x7d43b2894c83eb 0x7020a3c1470382 0x16a442f41c18eca 0x22120fac9a51996))) (q (q (w 0x7d4170c8671b62 0x21f4503889a83eb 0x5c40a381c103ea 0x161c03b83d7074a) (w 0x1d641324077871e 0xdf41c784fd07d2 0x1fd20a3c0770642 0x1de0a3807703f2)) (q (w 0x2a2a037c06f005d 0x196403b41478642 0x5c605a88f480ef 0x1a5409b8a1f16a5) (w 0x2d471141c19e76 0x1b7c0e0870503eb 0xba0e0cf3b0d2a 0x2a0c0174285850a))))))) (q (q (q (q (q (q (w 0x99484c833c86fb 0x4dc0b480d900ee 0x2d1c0e0c1c10dbe 0x10c45a3433d9e76) (w 0x1f1c59e8eb2871f 0x1af437688368763 0xb042738eb30bfe 0x1d940648da7182e)) (q (w 0xec483f42c18d52 0x1d9435482c10192 0x6f45cb40c99b4e 0x192c4b3885100ba) (w 0x1084479897700ee 0xfc4337802f133a 0x23cc49a888f0256 0x3263b280c90842))) (q (q (w 0x3244a18c3504a9 0x3aca064c4230842 0x369c59e8c1f073e 0x1bec06487530e36) (w 0x38a2064c7650d52 0x121c72f42558256 0x3cb42b582c18466 0xfe41f98f40873f)) (q (w 0x121c11984d28763 0xf0e090865d0cbe 0xfc462882c106a9 0x1aa409083c3017a) (w 0x5f455c42c18df6 0x8cc5e8888e82fb 0xf2628189be8787 0xf6e36d8aef10f2)))) (q (q (q (w 0x10d427a82c9123d 0x55c0a884390076 0x22201dc0e3076a 0x26740218089804e) (w 0x1cc4120830887d3 0xc84101858b0052 0xf3a014c21f06e2 0xdc419083650482)) (q (w 0x23c03a80b68613 0x4d409882dd1116 0x1d2c1848b7906ca 0xc841f083cf14a2) (w 0xc844d083730dfe 0x2a9442f882106e6 0x6f40ee81d103ca 0x2fc2938720816f))) (q (q (w 0x166477f40bf8732 0x2644601829905b2 0x2c4299810b0346 0x2c63da85bf0032) (w 0x2e40498c03116d 0x16fc3da80bf0162 0x35a049c04f0092 0xa6c1f08091165a)) (q (w 0x2e6412884c8163 0xa8442680cf0371 0x90405885e9054e 0x25bc16d836b0612) (w 0xdc441e86ff122e 0xc0c10c89ac817f 0x91c035836514a2 0x20741328371017e))))) (q (q (q (q (w 0xc8441f81c3039a 0x234a035c6ff037a 0x2fe1b983210432 0x133c188805103ed) (w 0x4c43ea807f1182 0x2fc528874b06ca 0xdcc05b86ff0642 0x222a028c06b134e)) (q (w 0x26da05fc82d039a 0x3c406bc6ff06e6 0x10bc3ea80bf0262 0x1460358051134e) (w 0x238c4778b6504b1 0x42e1b986ff017f 0x4d409888df1115 0x7640e188210216))) (q (q (w 0x1440358373037a 0x239433588908373 0x42c09a81311116 0x272085c02f1126) (w 0x4c409a801f155a 0x27e40b6809d8e52 0x6f40dc81e586e6 0x2ca46e941f780d6)) (q (w 0x1d45288b7906ca 0x23043cd808f0162 0x4c40fb88711062 0xdcc37f8321026a) (w 0x1440dc810b039a 0x2fc0de80b700d6 0x6f4035837300a2 0x75432040518dfe)))) (q (q (q (w 0x9ec449406b80a2 0x222a05bc0510392 0x25bc123822501ea 0xdc447383690e96) (w 0x1bfc190806b016e 0x449a035c0510392 0x1e640db83870bf6 0x222c41480cf01a2)) (q (w 0xdbc2df80931692 0x724035888f0ade 0x6f4028814903c6 0x1440e481d510be) (w 0x362414d819680a3 0xf3c5fd81a1054e 0xdcc3cd83d91306 0x1ae05286ff0642))) (q (q (w 0x170c04a853109e5 0xf846c48c03034a 0x1bb452884250ea2 0x15402b8667173a) (w 0x2f243b1806b0282 0x14437f81bd0d52 0x2d6c45c820280af 0xdc437f83211cbe)) (q (w 0x15e02880570492 0x29441e789750691 0xd22035c359084e 0xf641e78b2d17f6) (w 0x31c06d80a50642 0x25605e865e8127 0x1e642d38fdf107d 0x2542fa85fb003a)))))) (q (q (q (q (q (w 0xd6c45183cf0d6e 0x33c06d806b0126 0xc8402b80c70262 0x29437f81bd085e) (w 0x70c41f405780a2 0x190441e406b83aa 0x70c0f2409380d6 0x25602b8093037a)) (q (w 0x222c0ec88df1041 0x25404981bd10be 0x24c1b98a8b0262 0x15e028832100ae) (w 0x61435a871d0eb5 0x23c06581a1087a 0xf3c35b867a811f 0x20740e2808f811e))) (q (q (w 0x73442684b9122e 0x1bfc3a081bd0392 0x4ec2fc860b00a2 0x4e4049806b027a) (w 0x2944047406b80ae 0x222c2b781070162 0x4f4049806b107e 0x15c09c85f90276)) (q (w 0x15e02886ff037a 0x2a9444781c910a1 0x220a047c05700d7 0xc84047837307b2) (w 0x70c438408f80a2 0x23c02b8c95111e 0x23e3b189c080af 0x272405c40958ade)))) (q (q (q (w 0x94c12783cf0b7e 0x7340e2881d06da 0x182c04a883f0972 0x1bfc3a081bd0642) (w 0x24c0c3805100ae 0x1e6c0b3409580d6 0x35c04a40b186e6 0x222a05bc42f00ae)) (q (w 0x404078801f0386 0xdcc54580b1016e 0xc840288057012a 0x1d44104051837a) (w 0x15e42f888b03b2 0x73400f8075103d 0x5b409880570386 0x19640de81671b7e))) (q (q (w 0x6f40b3405786e6 0x15c3cd837300eb 0x15c0c38373013a 0x15c3cd81bd02da) (w 0x744445405786e6 0x39f459340959182 0x4c404a88df013b 0x15c1b981bd026a)) (q (w 0x15c32c807480af 0xdbc427405786e6 0x10bc0e4806b0676 0x226203ac05700a2) (w 0xc24132409587ca 0xc841a18883170e 0x178c09240b18f6a 0x138405883f112e2))))) (q (q (q (q (w 0x22341d289a51a1a 0xc843da836f0686 0x222444a860b030e 0x1d4028889b012a) (w 0x144374803e80a3 0x21ba028c05700d6 0x144049406b8006 0x294879405180ae)) (q (w 0xdc416b81c921e2 0x2232028c05700a2 0x22640018057806a 0xbc01b841a80eb) (w 0x226403a888f0006 0x18cc19582a080eb 0x1cc434d895b0432 0x4ec2a68761125e))) (q (q (w 0xdc423980291116 0xc446870500ea 0x2532014c3211132 0xc4784075806a) (w 0x16bc26e842c812b 0x2de0428b468163 0x2e6017866f1005 0x2f60a781a91035)) (q (w 0x2fe65f80fb1a11 0x1bf4771887f02c1 0x435c45380031032 0x1c143d240cb9022) (w 0x222c30289931036 0x2f446084d5099e 0xc40c80cb102e 0x2dc05c40bd9022)))) (q (q (q (w 0x11c405e8e8113a6 0x132426a84cf08d6 0xed419940b79022 0x2cdc00f831701b2) (w 0x20442358e7f0d2a 0x206205cc0b7100a 0x1be440880b90006 0x204205cc46f08d6)) (q (w 0x1740ab40bd8006 0x78c59b80d9168e 0x1a0446080b9109a 0x204423580b7100a) (w 0x168a05bc0bd1032 0xdcc0a340b98bf2 0x32e33c823e817b 0x11a2068c4c70901))) (q (q (w 0xc844e640d78b7e 0x3c637f819681b7 0x1ee207ac6731855 0x19d44e140cd819a) (w 0x41e1db82e281f7 0x4032062c0b50189 0xc04017410b8e16 0x506182802e824b)) (q (w 0xba0a3c21b005d 0xbdc01741618432 0x65e186802e830b 0xba0d0c30f005d) (w 0xdec01741a586ea 0x6e6188802e836f 0xba0e1c26f005d 0x9cc01741e585f2)))))))) (q (q (q (q (q (q (w 0x1fe03f802e83ef 0xba041c083005d 0x1e40174085810a 0x1ce039802e80f3) (w 0xba101c21f005d 0xdc4017421986f2 0x87e120802e8437 0xba112c243005d)) (q (w 0x92c017423f848a 0x90e124802e8483 0xba10ec21d005d 0x1f401742238446) (w 0x91613b802e80fb 0xba124c271005d 0x91c017424b84fa 0x93e1bf802e848f))) (q (q (w 0xba129c281005d 0xa1c017425984fe 0xbe141802e84cb 0x8ba12bc25d04ad) (w 0x974115422f84ba 0x9be12e83888457 0x10d212ec25d0705 0x175a138c4371502)) (q (w 0x88432142738b3e 0x9ee121866284ef 0x55a13ec0850961 0x11ac59b827f81b2) (w 0xa0e0418cba8503 0x784258805d0501 0x9f44268283105a 0x11b423589491d66)))) (q (q (q (w 0x78626784d50992 0x2140c0b51211 0x91c40242838dfe 0x9344bd428791d6) (w 0x11ac236827c849b 0x19bc01b880284fb 0x268213ec27d054f 0x9ea16bc32106e6)) (q (w 0x11b432e427b8e06 0xb6640b84710d52 0x156216dc2a703c1 0x7cc52f8c27012e) (w 0xb763b7846b0b7e 0xb6c40c8fe71115 0xb7400f827d109a 0xb8e1db8b0e85bb))) (q (q (w 0x7c2b080e30b3a 0x213423580b7021e 0x7e16e880504fa 0x158406c904f1115) (w 0xb74402801f0b7e 0x206413e884d08d6 0x654445401f85b6 0x2dc13e884d0ff6)) (q (w 0x7c46082db1032 0x2de29580fc803f 0xf6a16cc6fb05b1 0xd441aa831d05a2) (w 0xb6616c881685bb 0xb6c40c8ccb1115 0x206c236827a85ef 0x19a445382d905ee))))) (q (q (q (q (w 0xbf217bc471054e 0x3cbc061815d0a02 0x27a436b8a851dae 0xbe6665870b0bb6) (w 0xff443c867d05b9 0xbdc40142dd8e16 0xbdc153827685ef 0x9de2358471003e)) (q (w 0x2552153c1a10511 0xcd217bc0370cde 0x960728153004a 0x6e4180c243005d) (w 0x24fc6b088988607 0x181c350804f199a 0x13e24c8e5f12d2 0x4f444c8ea1127d))) (q (q (w 0xc14027805a860b 0x69410c891110b6 0x126472f896900e6 0xc14488404f8486) (w 0x9945db885b0342 0x25a402782431516 0x198c72f80730dea 0x19bc38182430932)) (q (w 0x13e01b89551736 0x92c02dca4b05b5 0x1e402d424b8056 0x6941be405b8432) (w 0x2264750896885b7 0x24447278a51060b 0xca42b8806d0436 0x21ea184c2770462)))) (q (q (q (w 0x2bc417d894b18be 0x6e410042fb8e06 0x99454d816d15f6 0xb6c23e82191e02) (w 0x2bec6de865e861b 0xec4b4887b0d52 0x258449681e305f6 0x11f4010906d0e06)) (q (w 0x2a6c4a5430f9222 0xb6c186885b061e 0xac101847d0066 0x3a8444c402ba0da) (w 0xc1618289108067 0x145c2518aa90c2d 0x81c74f894b00b2 0x5243548e5f1776))) (q (q (w 0x44402c8154840f 0xda44a5805d0106 0xc140d280a105b6 0x24fc3818149040e) (w 0x1660a085490652 0x864103c08504c9 0xc240a0805910b6 0x19bc5cd802b04ee)) (q (w 0xae49f803712aa 0x397c252827f0ab9 0x2444182854903be 0x69442d82771072) (w 0x174042807d0106 0x2554337802f04a6 0xac49f80371736 0x33c7a183a280b3)))))) (q (q (q (q (q (w 0xc145288acd06da 0xb9449f870303be 0x6e441c81a11222 0x5040f282a1064e) (w 0x864042828484ff 0x29445a4836c860b 0xc2615083270e06 0x86c18482fb12d1)) (q (w 0x9fc408807d050a 0x504488830510b6 0xac02c81a103ca 0x25543378b9b127e) (w 0x1f4648402b806e 0x125455f8ccd0962 0x25543378b9b0056 0x14d468d402b806e))) (q (q (w 0x393c0a38ff480b3 0xea0a3c1a5050a 0xee07183b500c6 0xae121804f0055) (w 0x16e2027c1d50075 0x115a031c71707be 0x794150427f836e 0x90c13242fb8282)) (q (w 0xc3e04284b28613 0xc4612181a51719 0x2c0a18ec7b50701 0x1b740908df30ca2) (w 0xcee18a83468657 0x9da1a3c0791e49 0xd4678d816b026a 0xc1a1aac00310b5)))) (q (q (q (w 0xd8c1b483f10dea 0x1c0c1218aa30222 0xd440378276860f 0xccc013821686b3) (w 0x1ecc1d783191e96 0x3dc13b43198f4e 0x1e4476435b8212 0x16bc2dd8e8086d7)) (q (w 0xdc620182cc86df 0xd8a0e0c06f0381 0x15821bac247027a 0x3acc4608589018e) (w 0x14b4290807300fa 0x3aca063c4ab0962 0x71c46043799b0a 0x1ec41f6437b91b2))) (q (q (w 0x23045a986330652 0x11d435f8abf0af2 0x1514683870508fa 0xe0657d8e1c86ff) (w 0x1ed454680651d65 0x36142db86ca8707 0x9da1c3c3cd0702 0xe6609a83898262)) (q (w 0x27ba1d1c66b1285 0x90430343d9816a 0x80c4ee43db8932 0x156415f84ac87c3) (w 0x36147598e7708ea 0x153a1f2c3cd0a8a 0xc9453484950c66 0x287c470803716fe))))) (q (q (q (q (w 0x21941f2849711ba 0xf961e685450dfa 0x2d4c2ba8115018d 0xf342a286fd1b0a) (w 0x11d42528378822b 0xdc4254379879a 0x125c0248b5287d7 0x1bf41f2837906f6)) (q (w 0xdee1bf837a86f3 0x4c2a281b30381 0x66e0cd822a8027 0x19bc4f7824305b5) (w 0xc9c0a341c19286 0x4940c282310542 0x51e1218265050a 0x431a115c477153d))) (q (q (w 0x36341a8437f8246 0x404101834886a3 0x341c01b837a8203 0xb4654437b8a8a) (w 0x16e121805a805b 0x223a1f2c37311f5 0x28fc13243f59996 0xa82209c36306d2)) (q (w 0x29441938363043e 0x5041444327981e 0x107632483d886c7 0xa12110c22111b5) (w 0x4c446081c10446 0x25141218219026a 0xdc444741c1883a 0xf8446043719232)))) (q (q (q (w 0xc8405e83690262 0x251412182190e06 0x49413240bd883a 0x90c10c81c11a3e) (w 0x2f41b88907128a 0x158c0ed894b083a 0x9dc0988a44817b 0x2f40e0c06f00f2)) (q (w 0x251438182190486 0x2d44a140bd883a 0xeb405e83718cde 0x8d419d834e817b) (w 0x41f219dc349049e 0x2682113c161044e 0xc8c5e88235049e 0xcec11382a1111e))) (w 0x113c2c507f2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17047003262),(1,2072663),(2,1491011),(3,2150187977402165231815292388286483),(4,4685909894469454929945),(5,548888),(6,140202094542912),(7,1108009218089869462),(8,19949194611137382822494212),(9,968380033025499176),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,80273342496821),(17,17593863946245),(18,238718269719232517),(20,824226905019629593),(21,1135034111972311080),(22,14429528197),(23,792724804889280552),(24,7181353014),(25,9297731038477849993241),(26,1843415),(27,229),(28,1013427576855248936),(29,32038969482768517775466521),(31,123709152272436),(33,34088551882759),(34,30226355516597670351446041),(37,9297843639466133823521),(38,609131486028015899737309896756),(39,3911007016939516305433),(40,100609676443681),(41,423386198426509337),(43,15100198942),(44,127008694263944),(45,69823399006939383589814312),(47,14352044306644888641580),(48,14094114949),(49,1153060607526183069),(50,14698127508),(52,35738087759892),(53,139102583488540),(54,12953509940),(55,84121834545192),(57,9195020328),(58,139652406165600),(59,12953264180),(60,84121834528808),(62,9195003944),(63,84122371432488),(65,9731907624),(66,10268778536),(67,1876021),(68,1365185175439756402694),(69,120960708714548),(71,140202833322129),(73,85772108046369),(74,139102583701558),(75,14161658060),(76,562980193548083225),(77,571992890830741529),(78,123154966519841),(79,4422080338314117699579800034803847),(80,15101075639),(81,139654956851383),(82,127008962437172),(83,77077544414123640489361580),(85,8522967770889374326806),(86,562980193548083220),(88,68010157896526919519019161),(89,314466089639593440526574231573),(90,1876121),(91,172884213733364772104735740640730689028116),(92,1148541615004549206),(93,37782842869974101360107545),(94,1008890437694128215),(95,1416267481563032150045984118791972550156320800),(96,2555846072693502838372161886076950),(97,563017030140936269),(98,100615582826548),(99,67708074038096596736671784),(100,1148544913606451296),(101,105561505751093),(102,9076816018191837995155),(104,127008962724045),(105,1108003719927685270),(106,1139548709937668268),(107,123709957578897),(109,9076667379610039926836),(111,37782510923150869070675997),(112,53332421566486),(115,314474552821496176064613228569),(117,833201118925619224),(118,1135024766794563636),(120,9445881521099196784812),(122,4021840609816753848364),(124,10000425012),(125,33551455035463848864268334),(126,262462633466165444101101944862),(128,6936804518167793008680),(130,270246217769164845),(131,563009331411722260),(133,572025876515356719),(134,10000310324),(135,5756068780064155664437),(137,144296838723706290810476723457673614516228),(138,9408848402119190642728),(146,106114751766568),(147,47832917008403),(151,14765154356),(159,1182071540700742911100902374766373612128714758),(160,11879686184),(161,15369732244),(162,139103322128532),(163,571997214042835696264117919784),(165,108861383024721),(166,314467601055266492132563820548),(167,139103321989303),(173,981896881167261750),(174,69825297080375),(175,139627533044989960),(176,95118829191208),(183,4685972942113311342617),(184,100065826603062),(186,126458199605381),(187,139103523487844),(188,8080498149338322731155),(189,75566055071195379099197597),(190,144296673280162957671179105701973771821096),(191,2150158270771006118239077379776518),(192,121508518396059),(193,139101979811997),(194,106114751782952),(196,17613609744132805676119706132193386502),(197,29140346839060),(198,1040455773166428295),(199,7895778474032449904665),(200,1139516820946157620),(201,1112490274037334068),(202,4612163453320041848857),(203,106114751537192),(204,828746453270700084),(205,76775275971131501166633001),(206,76772397918730644395302936),(208,12953460776),(210,106115288719400),(211,2150098843603384418175927833501702),(212,139103321989175),(213,1040455223410737285),(214,8265105185166896586777),(216,117659958190103),(217,106115288473640),(218,571992890495377430),(219,106115287646248),(220,11879456808),(223,1182057924753260983506807394971399410128404484),(224,74355727132368820902109224),(225,97317987590184),(226,860288144343277592),(227,13154541620),(231,4685950429613471047711),(233,123615875086331373792002073),(237,139103255052384),(240,968354193227153448),(242,11879702568),(247,572017632325853206),(248,1139537164662710374),(250,126456052260918),(251,101716705206312),(257,90718635196456),(258,140202833838287),(259,828759099600740392),(260,37782510828580774923730973),(263,123709957603485),(264,1139537709519003701),(266,140203236270263),(267,10773348923201055662084),(268,101717107744808),(269,101717106917416),(270,125905692565544),(271,100617059360808),(272,8449437548705657290792),(273,125905155432488),(274,96218475716648),(275,37222197353837516774165116227322019887),(276,6789122481387425824820),(277,15369609352),(278,3210048755436209037334),(279,1026915284114505769),(280,1026915284114505781),(283,247725470047789063),(284,17614339903451804111510816558892253223),(287,127005338427432),(288,127004801294376),(289,127005875298344),(290,101716033871912),(291,100616522227752),(292,91820295004200),(293,64986515060305552884154408),(294,563009331411722276),(295,101715093651496),(296,123707407442073),(297,828759099600830504),(298,423386197419933727),(299,1035927981531652137),(300,6789194543930004275240),(301,68726724984883),(302,864792845494951977),(303,2398355985748178935849),(306,828759099600601128),(307,101165338640517),(308,7084121750183130693687),(309,2576175535806227546357594954498079),(311,864792845495762985),(312,262463238002880242657853120534),(313,563003285842427935),(314,391835709247488007),(315,9798992004),(316,1148544913673683120),(317,1040455772025577512),(318,84122438516868),(319,77378373754336014173110312),(320,105563384741952),(321,135801968304254),(322,828753601908244520),(323,58034601211620937035071528),(324,828759099466383400),(326,126459139588160),(327,819708464871432246),(329,139103322169365),(331,1806001728584532012),(334,572024226576769071),(335,314474552821496182661750202385),(336,12483674284),(339,869295894159228968),(340,69825498406943),(342,490925348289355796),(343,562985691106353184),(344,38388006918186353922859061),(346,12819341489),(349,8154163511946989764633),(351,9298167940976811319452),(352,9408879931157423513625),(353,13758603417),(355,5608382208891056259096),(357,15504023716),(358,38388006918186353922916405),(363,103366375186484),(364,1040411787265081470),(365,869295344537632808),(366,38388006918205595376345110),(367,2576128482901396048662391750434841),(368,6715317474199524352054),(369,563000535318700052),(374,1139534415145648214),(375,1108003719121936531),(376,127008693690503),(379,16912449577),(380,2576175536713881281385732613005337),(381,12483698728),(382,778590804504510143203671435431559478238015438962227920921),(383,12483698833),(384,8523220017553651859496),(385,8523220010955307024424),(386,824250002281013288),(387,69822255308792517060386856),(388,8523224525002375233576),(389,77380550641284494938177735),(390,510086610666832207130729160744),(391,114362498097192),(392,9408879915220948369448),(393,140202833731774),(396,973058653721331985961728704552),(397,549493036447866899),(398,869295894159401012),(399,32038821863774984626946052),(400,12282388532),(401,12550823988),(402,12013690932),(403,9408668240540165390376),(405,3800475183379724541977),(406,463922444504342535),(407,1393940870750534635070855588879369224822456351),(411,69827377619015),(414,64987511306093169573167236),(415,1000293939749595542457611198527),(416,846777896962129972),(417,846777896961998900),(418,828760198978109492),(419,8301904129062719234088),(420,846777896022474804),(424,828762947488784520),(425,10201391128),(426,83571205922840),(427,1139534415145738326),(428,55617339931263982550155304),(429,10537312390),(430,981893583572369541),(432,572017630178107414),(433,828757450198941736),(435,1153061707440578720),(437,828746454143115304),(439,1013431426018902040),(440,123155570753577),(441,101717107744820),(442,7932955736791659372584),(444,9408848402116372070452),(445,1008924526312685620),(446,869295894293446696),(447,144290691023950803611259265665017258754052),(448,13825712261),(449,1008919576765530164),(450,864792845495762997),(451,140202431144093),(452,824242854582861956),(453,1022420481855356980),(454,30830818381368988665061396),(455,8523364120095464931460),(458,140751247253677),(460,100615582834820),(461,127008022913159),(462,8522967772538641825847),(463,77077543819580861120192534),(464,968358592548855860),(465,1026943867255783465),(472,2150098845719631841347877252292612),(479,69825095983126),(481,8264893498942047133751),(482,292764215570333727),(483,307041168638452088749129302044),(484,4095636603756207259692),(485,106115557081245),(486,17114521807),(487,103915527053364),(488,139100906020916),(489,69827377635407),(490,106115557072948),(491,106115556941876),(492,126458870833248),(493,130857386958888),(496,824242853374230568),(497,139100905906228),(498,76775866167856072209104948),(499,13960249479),(500,18740379584585983353618453),(501,1884201),(502,119861197504711),(503,9298010295745312423989),(506,1008876141962518583),(507,1143996227424518168),(514,9076766472547482501255),(519,968361891083747463),(521,609122116668365387428021731368),(524,140203236532417),(525,8412152194057900466201),(533,51682885181459),(534,139650796011693),(536,127008022667411),(544,869295344135118995),(546,1148539963723669556),(548,66498668413960677508685877),(549,1153045213020946568),(552,8322375767),(553,1153045214363517088),(560,990904628500668550),(562,81922609283096),(577,1135037413527888044),(582,1468229558850871302),(590,110016861820443816769265708),(591,55011880739619910873260086),(592,1035945575865442438),(596,17613609726801645568909298694829056021),(599,140751448563901),(605,12913288357932668919838),(607,5839020054),(610,15053020595190753755202),(614,441403896880578610),(620,127008023109798),(625,1040451373978804359),(634,292763115857354777),(637,562985691106377760),(638,106115557081140),(645,127008022667399),(650,103365100068916),(657,139102583783488),(661,572025875709927444),(663,562985691240636436),(667,48854727042712330370368120658547875844),(669,262473816915472123455556984870),(673,1801492083522560018),(679,9076816019291618295955),(680,125358687707222),(694,4685864843627626668057),(696,138546787024920),(699,122060220711062),(702,123709488226454),(704,68725852823612),(706,9335065932723589333078),(707,139101174472756),(709,846777896961876020),(712,76775866352537745550262422),(713,571995401465826033167269027893),(714,126459139293212),(715,14765236371),(717,119988322846223092274110468),(726,990910127802843164),(729,4686035980413466746921),(736,995365343147057177),(742,7932946729590055813172),(751,572024229798355023),(754,144296340689155804304038070802436505927701),(757,1906761920934667505250779770560516),(780,122060220588185),(782,436884902009765913),(783,999917328669024391),(787,120960373170228),(788,15436906526),(793,15436906723),(795,77380624464301681490378945),(796,1143983581094486041),(797,314470321470447071964445335577),(802,1010196854899879905402200621122),(812,10268876852),(813,4612122903329062166559),(816,127008022913160),(818,140203236368577),(827,184664628830322705),(830,563017030409134125),(831,118479379190005248588890142),(838,15369732311),(843,1134976933407940663),(845,846777897297674292),(846,311992928758686608703401328670),(847,1135037413527748780),(849,138003139313814),(851,77380661164109754017226905),(857,5756068777312087449624),(864,16948995741288587545664319651470974980),(865,105007051874326),(879,1040449725516685447),(899,77078282130749906077515828),(900,118210654576692),(904,13503588686185123004494),(906,828760199582089268),(908,562979093835259945),(914,127007553347720),(919,623979815286658157105034461236),(920,139100905914420),(923,14094147717),(924,120958628175924),(926,8486074287137854234649),(927,7896071240446439505981),(930,1405117106305249999676573964665131479547158553),(931,13503588675189469765710),(939,1153061708313116862),(942,1148557009710989532),(953,15101173908),(954,571987391796207641),(955,14499438108649850052614),(956,1787965337157812228),(957,6789203547829985910836),(959,1823994134176776196),(960,140203236540582),(961,77380661366797576711749703),(962,19948751844240868136501252),(963,123708816695348),(964,139102650605716),(965,3285261),(966,51682885427219),(969,3252501),(970,572010484829118496),(971,3318037),(977,3350817),(980,3252517),(983,3252519),(985,1769972931565568044),(986,10537312308),(987,1783483730447679532),(989,1819512527466643500),(990,1842030525603495980),(993,3285297),(996,127008492937414),(997,1148556458747240655),(998,232759023551496071958751133700),(1004,4686035998006323879967),(1005,3252551),(1006,15301664798),(1009,14942340130748496445506),(1011,1787978535861379090),(1012,3252585),(1014,32039854998555396720312336),(1015,67294743390343628106073905321132367893),(1017,3318111),(1019,1022418281489924148),(1023,563003283292266521),(1029,8523702366),(1033,563017027187785773),(1041,869298094457782324),(1042,15100780691),(1044,963853893275656326),(1056,16979828869),(1061,15436906537),(1068,269902968640626434001976442908),(1074,14093951028),(1077,391835709717291015),(1084,572024230267854903),(1089,828760199649271860),(1102,1148524020200898612),(1104,58035154677005093749030965),(1106,140752589529248),(1109,454893802491289620),(1110,7268863942936511954996),(1111,9445872513898734166068),(1112,81922609406004),(1113,454892702778163205),(1114,572010484358963225),(1126,864776896872185889),(1132,14429495348),(1134,990907380098187316),(1136,109411407282228),(1143,9408663727593414115380),(1152,292756517445337105),(1153,127008693756039),(1165,1134992872366907445),(1169,2150098844208105591415721020260358),(1177,846777895552704564),(1182,55617340012335922936791142),(1193,7932928714642998607924),(1201,292763115857379348),(1205,292766964819165215),(1206,292766964819157021),(1208,69827377741886),(1211,140200686117036),(1212,572017632124198943),(1214,436896997308620825),(1216,1112492474402766900),(1218,572025878662799391),(1221,5756068781163868618805),(1223,139103590424764),(1225,572010482681241625),(1226,140204712845519),(1227,51682885394454),(1229,139102986444974),(1230,34088551882774),(1231,391847256133115935),(1232,846777896962039860),(1234,69827377725500),(1236,5839020087),(1239,103366442246196),(1240,1004416529646256264),(1241,292764215905853465),(1242,1148524020133584948),(1243,74356022284786945529905204),(1245,123709756219444),(1247,4095636594410358423596),(1250,869283245211238424),(1253,17114833101),(1255,7932847631706153353351),(1259,824242854582845526),(1260,833201119059836952),(1261,950360687451996212),(1262,100616321048628),(1266,3210012722241076428825),(1267,436884902009708561),(1268,4686035998007800373303),(1269,8301926652010738950280),(1271,126459139850336),(1272,869283249036443676),(1273,725165861937610782),(1274,55616233081574212350754844),(1275,8485961694400538484791),(1277,119988322814681399993368580),(1282,30240126828564),(1285,819739254820618292),(1289,262470492037476332793191841836),(1290,47833453633555),(1295,118210855846020),(1301,14765711508),(1302,391843405828882440),(1304,8523287566048020906046),(1305,1040449725516660871),(1306,1026940575633997924),(1308,139102315061396),(1313,562985691240636452),(1315,13758603411),(1317,968375087236694163),(1320,140200551833772),(1321,571987392601514009),(1324,572010485164269593),(1327,123708817023136),(1328,16948995716527066676862577939511820292),(1331,14094540948),(1332,9298167939327006572692),(1333,1071980420332527792),(1334,9445868003702574022853),(1340,8412165710906445537335),(1342,689133764974657566),(1346,572025878663061551),(1347,563017030140600349),(1354,135254830145686),(1355,571992890495352870),(1356,6789122481387425824901),(1357,15101100168),(1360,1679496),(1363,32989308690452),(1366,887309742174822532),(1368,32989040255012),(1371,8523364137141049639047),(1375,127008023027895),(1376,571992890495377446),(1377,9371914363979785339006),(1380,140753461969069),(1381,9445868003702574022860),(1384,247727118711201797),(1385,9445868003702573760684),(1386,436871705521209361),(1387,38387896237737305700835372),(1388,391848905400533023),(1390,7895909108658213396501),(1395,4685909891719199383577),(1397,563009333223759925),(1400,8523220012053610373207),(1401,9076766467043145515040),(1402,247720521641435143),(1404,81915763957782),(1405,121509860581509),(1409,30240126844950),(1413,8322211907),(1416,9076838540034977226887),(1417,123709756686484),(1421,1126035161940942995),(1422,8523260544995784310824),(1423,6789122479188067024919),(1424,1040457421293019302),(1425,292764215905927199),(1433,562979092895604761),(1435,14430011540),(1436,562985690770677785),(1442,125354794885148),(1447,15101075613),(1448,118210789040275),(1449,135254360244374),(1454,314470321470415540720478142508),(1455,238706724847099912),(1460,572025877991710751),(1466,1153045214095073440),(1469,828750302903738501),(1471,139103053660256),(1482,571987392802971689),(1485,138553902006396),(1491,140753462108336),(1495,127008761372838),(1496,127008962699430),(1497,9297731038475702411289),(1500,47832447107091),(1501,140203236532400),(1507,123709957873817),(1508,140203236532443),(1509,117659959222405),(1510,77681785940469776760602760),(1515,15435374622),(1517,15101116552),(1520,77078097640791172657283238),(1522,125357210992681),(1524,77379296154583495754104856),(1525,69827377872958),(1526,127008693616775),(1527,572025877991792671),(1528,1148553159809441964),(1531,114362363879569),(1532,572025877991768095),(1537,1148541615004549255),(1540,292768063861022749),(1548,391848905400557599),(1549,824242854582878340),(1556,9408970011955728621740),(1560,562985691240456221),(1564,139652338819167),(1568,14647012062339038109700),(1571,572025875844210733),(1574,1112515566226948150),(1576,391851654649405465),(1577,139103657705574),(1583,15100780677),(1584,69822679752751),(1592,279253416822431769),(1593,16912310332),(1596,8389484636),(1598,68725651243067),(1602,15503966423),(1605,828750302903738504),(1606,140202833854684),(1608,9298127387684947132540),(1609,30239858483222),(1610,85768417058849),(1611,68725651284027),(1617,572010485164548127),(1619,864760953282494519),(1623,4685909879624235933725),(1631,572024229395554336),(1634,108312969494662),(1635,562985691508899871),(1637,69824827285535),(1638,15503909014),(1639,423386197420032007),(1645,563017029805154349),(1646,247725469846462489),(1651,67706598095883976588689504),(1657,125357211312192),(1663,77378373745326616365891759),(1665,125358687567913),(1667,118211594346631),(1670,69827377856572),(1674,15089733919008555704326),(1677,127008023117960),(1683,572010485164277791),(1685,119688342092277903713206338),(1686,135255434059942),(1688,14429167637),(1691,563003284902903825),(1698,562985691710226461),(1701,127008492937366),(1705,13288743047),(1711,69827377872990),(1712,572017631654305817),(1720,463906499438460975),(1721,144296838723706290810476723457673614475268),(1725,77078319199902630703136940),(1726,1148547662855405744),(1731,563017030878896181),(1736,1035950524204638342),(1752,572025878662602781),(1753,1026890540740436023),(1754,15235514516),(1759,828750302635262087),(1767,391848903789715464),(1770,140204712665245),(1771,127008023118020),(1772,15369609380),(1773,144295676237479092629783422816950273032236),(1783,140752589668512),(1784,9335088447419096809500),(1786,53332152967199),(1791,14765670533),(1794,436878302859436054),(1795,436884899660742676),(1797,140751381332143),(1800,571992890830938160),(1807,118211258417287),(1808,252559716987521837668862312452),(1809,126459139506230),(1812,423386197419933718),(1815,1144037465621504206),(1816,135255434215631),(1817,140203236540623),(1818,963860487056687190),(1819,15301369897),(1821,572025878327336989),(1827,15301664835),(1831,8523251547150365376678),(1833,571987392802840601),(1835,135254830145734),(1836,1108007568553951367),(1839,140203236311206),(1844,32989040254996),(1850,139102315061401),(1851,16980304077),(1855,139102650605721),(1862,572025878662783005),(1864,15101214925),(1865,8264713354956952313881),(1866,563000534513369133),(1867,391858251249369095),(1872,572004985794191385),(1879,3468379737510098706453),(1885,262474421489161483201370275844),(1887,292768063793995808),(1888,15503908959),(1889,563003286044024861),(1897,77379554359468630516039833),(1898,77076142303916159324823576),(1899,572025879535558743),(1901,572013781216305199),(1907,572010485164728352),(1909,16980336836),(1917,119687567288493311217205314),(1920,14765203589),(1922,391847256133115929),(1924,572004986935042073),(1925,828750302903738518),(1930,74356059178275094828253334),(1931,454896551270432809),(1936,68726724976693),(1937,950363987329343654),(1939,144296838723706290810587421937615168020501),(1943,4685909891719534927897),(1944,69827377856604),(1947,17614339905927684190041041413173665798),(1949,968375085223272584),(1956,470472832268402796639185682566),(1957,68723436593188),(1958,4612122903329531928601),(1959,391843405828792327),(1960,262474118076930293647676858374),(1969,436896996973273119),(1985,14610298723676822274079),(1987,119687567144360529008975916),(1995,1153061709118496958),(2000,98530332310453589293457414),(2003,14905446628856175190060),(2008,83568722632727),(2022,77380661429847974045417676),(2023,16616688747296235092697038377055305734),(2035,391842306719981593),(2039,454899300049502253),(2042,106115691372716),(2058,572010485164269597),(2064,1108012517094187174),(2065,391843406298685460),(2077,9408866404422468894877),(2084,1405091241687656415246162025162602923925118998),(2087,391848903789715476),(2094,307041168638461097597651427356),(2102,15503843494),(2104,140752992198832),(2110,125359358738473),(2115,125354526449688),(2118,139653278580777),(2125,130857387548838),(2127,100061396803607),(2136,69825498636355),(2137,1153060607593136285),(2139,140204712976567),(2153,1148544913941913775),(2165,15301156894),(2172,125356539822121),(2175,139653413634174),(2181,126459139260440),(2183,125354795393052),(2188,314473645979557527896218501152),(2197,16979828883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728056 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x444127807f02c5 0x76464982e71062 0x58e21a8433037a 0x89e16b822711e5) (w 0xc141b282b914a1 0x253437f89ef0486 0x19641138221017a 0xffc75f832106e6)) (q (w 0x58a110c051111e 0x21c411088f307f2 0x196411383a5079e 0x5f47e74163858a) (w 0x10c21981271ae2 0x49e1fc831704be 0x88c1238ce7064d 0x250c1448265043a))) (q (q (w 0x1fc18489450cd2 0x86417282e91062 0x10cc1ff888e80ff 0x1fe1db807f02fb) (w 0x23cc03f82e702f9 0x241c0b183b7024e 0x76c4a589471232 0x1fe05e894d0ac6)) (q (w 0x2f44a680c907b1 0x19fa03fc07f0193 0xebc55341278f66 0x15a427f856682c7) (w 0x88c1c4832682fb 0x27bc0428289043a 0x88610c8243048e 0x86411081c104c9)))) (q (q (q (w 0x70605e894d0dfe 0x290c1058085005d 0x76c4a58207049e 0x23cc06489070ac6) (w 0xf0c48342218382 0x23cc11082238192 0x13ec1f041c18382 0x91c0988277013a)) (q (w 0x7dc11188f3064e 0x25342b181db1296 0xb940648907017a 0x88637f8be083ef) (w 0x23cc447809d0789 0x241c05e894d0442 0x6e40fb82e50192 0x2760e0814105f6))) (q (q (w 0x160425d817d1bb5 0x2f448c878d0a82 0x158c0ed894b00fe 0x241c4a38fa70fe6) (w 0xd343cb80e90192 0x251c109853b1f4e 0x290c01383b70292 0x241c2b181db1296)) (q (w 0xdc4a1407f8192 0xccc219807f017b 0x23cc0e681d9062e 0x93c10c83b709f6) (w 0xb940dc8831013a 0x252c06489070382 0x1fe1b8856303b6 0x1cc04ec4130509))))) (q (q (q (q (w 0x1a945f540c9848e 0x176c19641c18802 0x76e01b89ee83b3 0xf5427e821f01b5) (w 0x1cc12382da81b7 0x88635483da83ef 0x115a111c0371735 0xcf2113c3dd085a)) (q (w 0x15140d9808500c2 0xb160a788f68573 0x9e613c8ac91851 0x1c7435b81250541) (w 0x4963aa875708b6 0xba60d981f908bd 0x7a193c1b31da5 0xd9c00b801d0036))) (q (q (w 0x22941c983ef0162 0x7e435382e9064e 0x2c60d080770366 0x7400d801704ed) (w 0x14c434c86d0802f 0xddc1a383588037 0x3fd200ec1f90882 0x36c13f882302c2)) (q (w 0x17d400b42e98342 0x22946f785fb064f 0x18b42778016865b 0x1d4a19dcb7508a6) (w 0x5c74886e90dde 0xcf618987570bea 0x114c56585110c11 0x7a1a3ca5f0c56)))) (q (q (q (w 0xa2200fc06f00f2 0x1a6a037c2b7057a 0x80c1a242b782c2 0x91c09e8952857b) (w 0xf8c15b413d8436 0x1fc49a42b78436 0xfec08c8270869b 0x2022138c34b000a)) (q (w 0x25821a7c2170f52 0x258c08943598196 0xdc62c184cc86cf 0x1272138c1c904e1) (w 0x9c4449434f869e 0x7ac54c438992b2 0x58c07a81068727 0x1ea410b824c820f))) (q (q (w 0xabc6638f8301ea 0x1c3c1a78f4a842f 0x41c07282170d3a 0xc643e082f51a6e) (w 0xabc30e84350592 0x3a5210bc3b703c6 0x2baa126c2af0c1a 0x9342f542f58d0a)) (q (w 0x290c01383170bca 0x5841b1424d8a5e 0x93c0f682288633 0xad412c41ed810a) (w 0x112c4f5422986be 0x96604281b303f2 0x1b4c5d3853903fd 0x1d9444e84fd0d62)))))) (q (q (q (q (q (w 0x214215ac3d700ee 0x50400d434f869a 0x1bb43a880f10172 0x1aa437d82430cbe) (w 0x1bd413d401b8ec6 0x1f416c40f18622 0x8fc132414180e6 0x17c3c8423f83ca)) (q (w 0x1c01380e907d2 0x2c7a02fc213000f 0x3a61198b0301fe 0x2812109c0dd0d81) (w 0xdfc12f426184c2 0x2c8c1fd8235133a 0x250a11ac317046e 0x19b43378945014a))) (q (q (w 0x23ac03b8846814b 0x1aa413c8f96846f 0x244212fc5350ec6 0x214a13cc8fd0842) (w 0xebc63e427b80ee 0x9ee13d890885b3 0x10e21afc9fb0f6d 0x1732175c2eb0776)) (q (w 0x22c32c8733009a 0xd8e1f48a42809b 0xc5c6b883671c0d 0xd8c297436783c6) (w 0x15ec79d8a1e86c7 0x86409c808504ce 0x16d400b42678a8a 0x272c4ca875d06ff)))) (q (q (q (w 0xef410443ad8dfa 0x39a41d383668413 0x223a1b3c1e315a2 0x23aa1ddc8f304e2) (w 0xee00288670076 0xea0eec1dd0411 0xeea01dc86703aa 0x291c1f64209928e)) (q (w 0xf341c08387143e 0x774003852e870f 0x2c0a003c8491486 0x153c53443bb9882) (w 0x23841c388dd064a 0x39642ba8633143e 0x151437e803711b2 0x196c71143c3875a))) (q (q (w 0x88c01b828d0c52 0x1d521e2c1db075a 0x4441f6871b0d86 0x2a541ca85751c46) (w 0xf143b28bf1006e 0xe561e185450dfa 0xf0e1c387ff0b29 0x1bf401b85752216)) (q (w 0xeb61d682230a8a 0x76a1cacc850729 0x32141ca8619075a 0x26dc470857e875b) (w 0x43415e43c58a8a 0x4f41e2813b04ee 0xeb422283210436 0xaf601a86fd072a))))) (q (q (q (q (w 0xaf615e8c8507d5 0x2c42481dd1079 0x57e08c815e872b 0x4fa081c10304f9) (w 0x55c0aa80dd022e 0x3444a141178396 0x151432c8a6681a3 0x9f60428aa0827f)) (q (w 0xaf42ff85fd002e 0x12ac24a910a875b 0xeb423a852d006e 0xaf42ff85fd002e) (w 0x212c2968dd6875b 0x17f400b8475016a 0x421a1e2c2bd0bfe 0xeb41e283cd806e))) (q (q (w 0xf1664a88cc875b 0x13942ad84611315 0x12c425584e300fa 0x11d42a28495199a) (w 0x88c1e184aa879f 0x11d41e7852d006e 0x17fc2fe80171cee 0xeb61d68149057a)) (q (w 0x14b401b8dd71095 0x17f400b83ad08ea 0x9da1d6c2bd0bfe 0x1ed415f8a1f080a) (w 0x11d45338559038e 0x1bf41d688d91cee 0x17f400b85f90a8a 0x20c20e3c2bd0bfe)))) (q (q (q (w 0x174041887116be 0x4544288aa1070e 0x5c2fc81c704fa 0x45615e85ff0bfa) (w 0x17e433780d103b5 0xaf42ff85fd002e 0xde2068c115038e 0x17fc0e380d10706)) (q (w 0xc2068c2bd0bf2 0x45633c867510f2 0x71e5ae89791425 0xaf6199905d0669) (w 0x1a3400b86330199 0x262c08780d31cee 0x3fc43940cd8a8a 0xb5412b410f90a6))) (q (q (w 0x7c60f88944857f 0x33216ac4490ab5 0x28ac2ac8dff157e 0x33fa066c7050a8a) (w 0x8c20c2c185034a 0x5a19ac2650566 0x1eda1bcc5c90b6e 0xd721c1c3af0782)) (q (w 0x1f423e84d1091e 0x3c00b43818702 0x12540d5400f8afa 0x376403d819a8357) (w 0x3bc00f419b8456 0xc3a077c16b02ce 0x1de20b3c521091e 0x25aa091c1290246))))))) (q (q (q (q (q (q (w 0x16ec00b412983a2 0x8ae1da8cae82d7 0xf2a1c3c09b111d 0x7cc09287570d6e) (w 0x4122092c6fb0ece 0x51a1d6c121062e 0xca41e1c1a50282 0x29a188c7410622)) (q (w 0xc6c6b940a7843a 0xdc1968346843b 0x42ca1a3c76f0a6a 0x6161ef85cb030a) (w 0x197a1e5c5bf1919 0x1bfc35482431b6a 0x8c45e5836a879f 0x7ac6454227844e))) (q (q (w 0x35ec03786cc86d7 0x1be3b281a10d52 0x40a1ecc0851915 0x5a4064810381e6) (w 0x14e423e8bf68193 0xf763b3832c87b7 0x9621efc6b52135 0x2d44aa42598ede)) (q (w 0x2d44a743e390b6 0xb621f7c85507d3 0x38475d43ff8b3e 0xc5c0908f2f004a) (w 0x9da200c5db0856 0x38a2202c07d00e6 0x7be2ed81ef0c76 0x248a209c03712ad)))) (q (q (q (w 0x2b24528441d8216 0x23f2189c3130d5e 0x214a20fc8991996 0xf9c2504423806e) (w 0x2cc1c643e78956 0x1edc7a883ba8167 0x1e7a1ddc34b000a 0x17544ce81731882)) (q (w 0x1c4c0ae84070722 0x9c4c9834b000a 0xccc06e80e31562 0x314c4ae4173862e) (w 0x1ae035887a8723 0x109649f8dd51209 0x3a543db81270b35 0x3132214c31705b2))) (q (q (w 0xd5c48244338e02 0xd7e0b1835e86af 0x24fa21dc21f06c9 0x53c47f435786ae) (w 0x96c199414f8352 0xee01d88ea84b7 0x23fa21ec00d1281 0x2ada21fc8f101a2)) (q (w 0x94c125818d0dea 0x90c0d081a505b6 0x92e8958276831b 0x94e4af80d11271) (w 0x23f216dc1cf1125 0x394c44644439766 0x111e01588fc888b 0x11264b480d1127d))))) (q (q (q (q (w 0x23f4225c24315e1 0x11362b183910166 0x1f9c2a184c10e8d 0xf4c16980fa889f) (w 0x30c6af89710b3e 0x1c2c2f08a59116a 0xf043438d0c85a7 0x203c695871088a7)) (q (w 0x2fac1e4897088b3 0x3f6295816301fa 0x242c4838b1d15e1 0x3b5c4a343c98696) (w 0x216416c445b8cea 0x42c448c445d9e42 0x2234068889a88bf 0x244c068890488c3))) (q (q (w 0x8540c6894088c7 0x24d4068894c88d3 0x25640ca894488d7 0x22143b5818488db) (w 0xebc0b941859132 0x11be18b8f2682e7 0x44e18b8d710225 0x11c649d80d112c9)) (q (w 0x11ce48a80d11261 0x23f223bc0031295 0x148c4884095812a 0xf04156825a88f3) (w 0xab60e7883e84b7 0x4161d981051c21 0x1c1409d83291e29 0xdfe2e3837e88f7)))) (q (q (q (w 0x7c64ae81f110e9 0xf0a1abc3571269 0x1e2443e43c39496 0x53c4a6447f9282) (w 0x1206224835701a2 0x8e61fe82391581 0x12164ab80d1126d 0x23c2244c083005d)) (q (w 0x217a247c9050146 0x23da0c2c887030a 0x12664ae890b0146 0xd4483818d11e5) (w 0x128e6988610893b 0x1982252c035111d 0x245424a8b51080a 0xb12253c0051242))) (q (q (w 0x1cf424c41a98352 0xb6c0f842c581a2 0xb1625382c5009e 0x2c0c1198bb11121) (w 0x128c0a842db9ca6 0x51c52584048933 0x13641bf8a2a8947 0x103415e823301b2)) (q (w 0x61418b899d1606 0x174470284990396 0x6166668c850222 0x614488818d0885) (w 0x174424c4185858a 0xaf66668c850222 0xb140c2844383c6 0x127472984a4830b)))))) (q (q (q (q (q (w 0x8cc2e88a308933 0x12761fe8ac10b26 0x32144798abf018d 0x127424a8ccd006a) (w 0xb140c284950932 0x2564760880a818f 0x72c23040c7818e 0x6160638253057a)) (q (w 0x20c41d81df02ad 0x118c29a8d1b00ba 0x6144a6814f0526 0x34406382530892) (w 0x24fc0c7848e818f 0x22320a7c741018e 0x129c0a78185839e 0x2fb20a7c0c71276))) (q (q (w 0x317c4128277080a 0x24ec253804f10de 0x53c1ab89351272 0x9c4230414f818e) (w 0xa4e21e893b04e3 0x10fa162d0b71281 0x24fc0a782c50526 0x252063c0c71272)) (q (w 0x11dc48886970142 0xce0198563089a 0x82c02581970911 0xeb40928ab108ee) (w 0x5542b581af0ba2 0xb3c7108f4f008e 0x2c0c1f8806b0466 0x3c1407280e301ba)))) (q (q (q (w 0x2c2c228838d0242 0x158c1c8803312d2 0x12e06380031222 0x18c486980a70595) (w 0x90c0d283111e46 0x2444025809504f2 0x158c1c8803312d2 0x11da019c0c70006)) (q (w 0x78c2e8883901ae 0x11c0aa856b03be 0x2c0c1fc8e211e9e 0x48478280e501ba) (w 0x2c2c027806b071a 0x252025c56308a2 0x1ae2b1802b8056 0x8841bc835b079d))) (q (q (w 0x1aa053c24320da 0xc1c880330096 0x39a2019c0c70ac6 0x21d2025ca050556) (w 0x1ae06c80e30f12 0x15146ff85c11125 0xdd423d81e1018f 0x6a47fa81a5128a)) (q (w 0x94c47b895d1216 0x18740f840d78ac6 0x62c06b83b309ea 0xa8c4ae806b0096) (w 0x151451c885e81af 0x38c23f81259ca6 0x3442b1804b01b2 0x72c442414f8066))))) (q (q (q (q (w 0x54c02e866111e6 0x3334088803502a2 0x28e455f886682a7 0x54c06c80e3166e) (w 0xcc06b818b8a8a 0x1f4561414f829e 0x112203ecccd0cc2 0x111c0cbc5631766)) (q (w 0x35e01980d7029e 0x3fbc558820b1c69 0x11144a084250766 0x844019804b15ba) (w 0x53e18b80d70722 0x123c1d9809b1119 0x23c416282110e82 0xe440198211029e))) (q (q (w 0x6bc44c414f81ae 0x3d3c02381550ad6 0x39406e8b031c42 0xa2c1c681211e0a) (w 0x53c015893f125a 0xae01980d70722 0x1ac502826305bd 0x142b1895904a6)) (q (w 0xf1c78b40338696 0x381416d880b02ba 0x321425281110ba2 0x394c5ca8317199a) (w 0x1272035c02b0066 0xac019806b092a 0x34431c82bc80d7 0x158c06889130902)))) (q (q (q (w 0xcc035847104e2 0x492019c5630056 0xcc02580d901c6 0x364071847e8097) (w 0xcc106804b140a 0xce06885630056 0x2964895859d0199 0x31c683889304ee)) (q (w 0x6a44a2804b8a8a 0x1ae01988f71216 0x1ac027804b03e1 0xcc018892111ee) (w 0x12e019818b0ac6 0x2b0c0168eeb06b9 0x12540688ccd157e 0x158c0258253087e))) (q (q (w 0x28c484402d8066 0x52c41c403391ea 0x252c44c8ad5116a 0x333401a81111922) (w 0x23f42b18449092a 0xac016895d032e 0x24dc10582ca805b 0x1112025c8ab140a)) (q (w 0x1ae01683910422 0xe441088741091d 0x612051c06b005a 0x35e48a80c79276) (w 0x9dc48082f1105d 0x21bc62f85c50b2e 0x49648a893b009e 0x1dcc3798e31012d)))))))) (q (q (q (q (q (q (q (w 0x1c0c09280d9028a 0x23c405180d7126a 0xe44108802b00d6 0x8d4230406b805a) (w 0x24ec48a804b01ca 0x361088941001a 0x250400690b711e1 0xe44015806b0422)) (q (w 0xbdc015400d805a 0x984516400d801a 0x1f72015c1211606 0xdc32490ff1ca6) (w 0xaec066402d81a2 0x19a4019404b90ce 0x3401680d1006e 0x444069837e805b))) (q (q (w 0x15140c38e05019a 0xdc49b40338e0a 0x34051c66900d7 0xc2016c003005a) (w 0xe9c08940cd88a2 0xff40da8105086a 0x35e1a58005022a 0x11c41b380d908fd)) (q (w 0x26cc568800501ae 0x3442b181e30696 0x9dc68388f481af 0x172c420912b0d1a) (w 0x13c33485450096 0x2104125411381ae 0x140198d070096 0x35c06685450226)))) (q (q (q (w 0x782019c00d005a 0x151439b8d072256 0x11cc21f804f10fa 0x34406b80cd0066) (w 0xb6016800d0ac6 0xb400680030145 0xecc1d3846e805b 0xc5c6b8834b000a)) (q (w 0xa941f9846e8067 0xcc21c84351562 0xd2c00281e306ce 0x24ea019c3171ae2) (w 0x19b4006404b88a2 0xd40ed402d805a 0xc1ab40a38c92 0x3401680a2819b))) (q (q (w 0xb401b8176805b 0x1d2016c00d0cd2 0x1924111407581a2 0x2c0a006c02d001a) (w 0xeec1af8c41007a 0xb6734838302c6 0xb43f488b30ce1 0x14ac25388950706)) (q (w 0x1c2c14e8e69062e 0x54c446402d801a 0x2232016c02d1126 0x1b8c3178893175e) (w 0x20345818233089e 0x1ecc14b87b7023a 0xc5c06e88950776 0x1c2c14e8173188e))))) (q (q (q (q (w 0xb6006802d01ca 0x2234443818d1109 0x129c169802d1126 0x58c05b402d801a) (w 0xcdc75787948147 0xffc17e40b78bb6 0x30c05180b701f6 0x176c5428ed712e2)) (q (w 0x42c422d81950166 0x34385860b005a 0x39c85884a6805b 0x34016842f0196) (w 0x21f4068886e805b 0x35e01684608167 0x44e09380430775 0x2b440a8821302a9))) (q (q (w 0x72c08c8cdd18e2 0x35e253831701ae 0x6941218bb10785 0x47601b83108233) (w 0x35c21f81191282 0x35e016825308c6 0x3d3456883b102a9 0xb94152828900ba)) (q (w 0x290c1c2861d0416 0x341db842f0696 0x29c4a0411983c6 0x494068807c824b) (w 0x2cc06b8119087e 0x1ffc253825308e2 0x10a203ec02d001a 0x5542ee860d18f2)))) (q (q (q (w 0xb3c7108f4f199e 0x48407280dd1606 0xc5c1c689a91e0a 0x221c08e888481af) (w 0x1f444980d71136 0x3c208cc00d005a 0x32c47c8965090e 0x4640ca846d12fa)) (q (w 0x1f4006860b01ae 0x3740df40d7805a 0xe344d48ad107e6 0x10bc0658f4d076e) (w 0x2212078c1e3055e 0x1674449889b079e 0x1a740b182d901b2 0xabc164819501e2))) (q (q (w 0x78c7a680cb0c3a 0x1f406b842f076e 0x2242016c00d005a 0x35e334807d806e) (w 0x19a420940f1930a 0x3c6078843d01a2 0xfb206bc0d70059 0x391c0e3411982f2)) (q (w 0x1a0c0d086ce824b 0xf042298d0d1212 0x145c3508037024a 0xaa413985a51abe) (w 0x72c52c85e1116a 0x177c078803101ae 0x496006802d0e16 0x291c07b811916a1)))))) (q (q (q (q (q (w 0x7dc1c081e11586 0x118c21f843d01a2 0x1ffc07881250166 0x39a078c02d001a) (w 0x10bc06587d91112 0x49633484848233 0x464093c669042d 0x3c421780cb0066)) (q (w 0x2692078c02d001a 0x1de426283830b3e 0x100405180e51a2a 0x65421589710186) (w 0x116c54285db01ce 0x1c2c0ec90b10bbe 0x1de43e840a38c16 0x19e414a831b082e))) (q (q (w 0x16940bf902281cf 0x1d1421485d90c1a 0xcac78289a901ce 0x8f418b802501c2) (w 0x3860908b030476 0x2c0c070864f12f9 0x1912070c0a30242 0x265c01240e78b4a)) (q (w 0x1f3c20a81ba8233 0x18543c287770152 0x8c0a8848b0856 0x177414a829102aa) (w 0x46c0e5897d1bea 0x28c07080d7032a 0x2a6006802d01e2 0x10bc0658033024d)))) (q (q (q (w 0xb407880a30152 0xe4482402d801a 0xce01684a5126a 0x241c4a6811d11e5) (w 0x2844424039928a 0x35e44788870153 0xd1c43440e1871a 0x5540de888f041e)) (q (w 0x2c0c7a885d1007a 0x311c203840d029a 0x158c3918f050242 0x3c607080e301ca) (w 0x23417980af03cd 0x1ff43c587c30f46 0x138427c85ab0ff2 0xeb4089872b08ba))) (q (q (w 0x160c36c856b1026 0x10a474b804702aa 0xb3c710803d0082 0x3c1409080f11606) (w 0x37406b83171352 0x3407080e501c6 0x87201ec033005a 0x3b6c6238407004a)) (q (w 0x26a478281210656 0x76a020c70b062e 0x2a4146408d8c92 0x2a60468649006e) (w 0xeb473440418082 0x12dc22e40af84b6 0x1f3c3fe84170b56 0xdc405787771a2a))))) (q (q (q (q (w 0x2c0c11e823b0852 0x4841958099004a 0x2a418b89a91e0a 0x34019803d0082) (w 0x128a019c895005a 0x125412181a51642 0x2514483893511e6 0x1060d08a6a807b)) (q (w 0x23c204cc0351209 0x26604c80a1006a 0xcc0168e53007a 0x2347298098807b) (w 0xf6019802d007a 0xb423580350879 0x122c388403d807a 0x1eec19b88150efe))) (q (q (w 0x464409808d8f7a 0x1024208880b00a6 0x17b437084670a82 0x46c3858f0917f2) (w 0x219c0f983dc8133 0x8b40aa40a991fe 0x11e08d8f4f008e 0x2be4d48a610719)) (q (w 0x21a2054c0a10151 0x242c48988eb014e 0x5a01cc0390152 0xf2c1f385f508ea) (w 0x2a448988690f96 0x2a62b18535006e 0x69422b80372075 0x23cc0d084210eca)))) (q (q (q (w 0x2a4483894d10e2 0xa3201cc0390c92 0x192401b910f169e 0x11c057864903b6) (w 0x3c1466e80250816 0x3f9c04c8039062e 0x1c8c019803d0236 0x1232012c02d001a)) (q (w 0x14fc1df8565023e 0x16ac019c4c10bc6 0xb343f7833e8073 0x10bc06588891122) (w 0x34342708bef0e16 0x16740a183b7134a 0xf606c83b7134a 0x1ef43ef87fd0071))) (q (q (w 0x32c01e806904b6 0x3434270810b085e 0xc0201cc3b7134a 0x2484105815700ba) (w 0x2ccc0ea803b05ca 0x61c0718b39009e 0x10bc065856d0072 0x24845dd89308073)) (q (w 0xabc0df803b85ca 0xedc0e48cc709f6 0x374072842f0196 0x224c1e7889a808f) (w 0x26642f88850b7e 0x226c78283f104bd 0x38c02380990712 0x2fb4449404781b2))))))) (q (q (q (q (q (q (w 0x42407b840504ee 0x13a04cc09910be 0x413c04c8b390076 0x10bc0658047071a) (w 0x21c405382088077 0x251448c894d009e 0x10bc06580390076 0xe6006802d004a)) (q (w 0x3642ce81430fb9 0xedc4d28bef0077 0x96c33480f4808f 0x343427081c100d2) (w 0x11e02383b7134a 0x46c15784bf037d 0x32c1db81c9198e 0x13e06e80e5085e))) (q (q (w 0x226c1e58205064d 0x1a642f87730b7e 0x13e06c80e3009e 0xbec2e8871f02f5) (w 0x124c0178565002e 0x12cc1238555090e 0x101413b8aa11536 0x217c62f80f70a6a)) (q (w 0x112017c069110a 0x1b84105802f0cd2 0xb8c19983390b3a 0xedc027852f209e) (w 0xe4324804703b6 0xbe0068025005a 0x323201cc3b70135 0x16fc4a087730172)))) (q (q (q (w 0x15c01c80b300ea 0xbc012802d001a 0x223a022c0e301b2 0x34022846b0072) (w 0x1160178025005a 0x5aa01cc03900ad 0xbc01c40478b5e 0xb41c3800d004a)) (q (w 0xe60068025076e 0xdc64687cb008d 0xf9c23a80b8808f 0xdc3e580470036) (w 0x39a421f80350a6a 0xedc39180351282 0xbc022803908d6 0x6e006802d004a))) (q (q (w 0x6c01a866f00d5 0xb601b90ea804b 0x45a017c03720f9 0x247401cc7ed00ce) (w 0x167c2f080370cde 0x22d41e98a590b4a 0xb47298031005e 0x167c1e98038805b)) (q (w 0x29642f088b50b4a 0x94016801a8073 0xedc20e4025801a 0x23d40508908805b) (w 0x96c0834045806e 0x13c01d803c809f 0x26946c3810b09c2 0x1c2c3378045076e))))) (q (q (q (q (w 0xdc48e403b8c16 0x101c254403d8cde 0x3c140158b95188e 0xee44a803d0076) (w 0x202c02987190119 0x265c2a084090822 0x3c245fc85ed0232 0x1c2c01e803b0236)) (q (w 0x9d412d802c8077 0x6c01d800c805b 0x28c07e403b804a 0xb433780bd150a) (w 0xca015c45b0056 0x30c22c80fb0fb6 0x3b5c2ed80a3016e 0xac017870b150a))) (q (q (w 0xe8c4df402b88b6 0x104438c8337006e 0x35844cb856b0812 0x46c5fc85ed0072) (w 0xec22f845b0056 0x9600d800d004a 0xdc015c66f0909 0x20ca016c0250036)) (q (w 0xdc4ab8873011e 0x1f408d8fe70cee 0x19bc00d40338cde 0xb4019801a8073) (w 0x7ec1ee4025804a 0xdc01c88908067 0x340ca802e8073 0x6c0168039004a)))) (q (q (q (w 0x74c3f8851c801b 0x251c2ee81cb0c2a 0x3426184bd124a 0x6c01c811b0cee) (w 0x672006c025005a 0x3401a885101a2 0x6344c288468037 0x20fc42880d110ba)) (q (w 0x3401b910b001a 0x3400d8849006a 0x217200dc00d109e 0x3442880d1058e) (w 0x96006884f006a 0x3334838837f05a9 0xdc016d10b0a8a 0x382c00b402f801a))) (q (q (w 0x1dac2e580631336 0x1dac01780398306 0x216c01288490342 0x96006884f0036) (w 0x6843b5898f0059 0x216c41e83b51092 0xe94006884f0036 0x2c0e74025804a)) (q (w 0x2144068885d10ae 0xe2016c00d006a 0x20fc01688490342 0x213c00d885b004a) (w 0x11f413b401b801a 0x962028a9b17da 0xc0a016c9c5068d 0x207404880830462)))))) (q (q (q (q (q (w 0x6f40e680930346 0x10d41b78829019e 0x41b41b68403076e 0x90c0e283291092) (w 0x2da442380a10e06 0x9400a8019107e 0x216c2b18851006e 0x56006801b0422)) (q (w 0x112c4238fb10155 0x3400d80150bb6 0x6e452381fc802b 0x943e58017065a) (w 0x2f243b184191776 0x29c1ca4019806e 0x214401b885b0622 0x6c00682110032))) (q (q (w 0x21247f78006805f 0xc5c00688570016 0x3e5c38d8be8800f 0x1d940d08ed50cca) (w 0x21440178847000e 0x5442e84230032 0x6c324821110b6 0x341a94007801a)) (q (w 0xf34006800710aa 0x34b41864007801a 0xd4404e89d702b2 0x90c3818219010a) (w 0x24e200ac007001b 0x5400dc945006a 0x2f241588940802b 0x2f6c4828491002e)))) (q (q (q (w 0x2c1a688f104b2 0x9f404280150292 0x38bc780402f800e 0x321402c8167071e) (w 0xe604280d10a16 0xbc49f403b800e 0x5401d834d05da 0x9da00ac01b000e)) (q (w 0x4cc09b801f0726 0x1e454c401b81de 0x1c10c80ef13ae 0x1c0d9801a805f) (w 0x152458980168037 0x9f401281030922 0xee042890317b6 0x54003807f000e))) (q (q (w 0x13e3b380b0807b 0x21a2029c2411621 0x1c06c80ff015a 0xc4c60184a080af) (w 0x9f43b180470966 0x2fbc4af80850a6a 0xe4403f8c531126 0x1c00a8563007a)) (q (w 0xe445b4889280b3 0x3642031c8f70ac6 0x18c4af80471806 0x314c29a827d0966) (w 0x5403f8563007a 0x16602c8007010a 0x224c5b4804f12bd 0x164485801d11ee))))) (q (q (q (q (w 0x1fc01e8c530722 0x5600380150ac6 0x36003800d11e1 0x5a200ec0070072) (w 0xf610c813900b6 0x2212027c39b0206 0xcba02cc1cf0896 0xedc44281d10bba)) (q (w 0x158c0a4800b012a 0xc324801506b2 0x16e003842f003a 0xf7c21c8afb1235) (w 0x306c00082e51e02 0x2741828265037a 0x864121870306a2 0x21400e800300b6))) (q (q (w 0xc1ac8059000e 0x1c0a4800b003a 0x762178649002a 0x1c0a480df0499) (w 0x37c297805f1ec6 0x5400381491486 0xcc4044833280b3 0x30e202dc0070292)) (q (w 0xb443a685d11a96 0x45402d83a70472 0x8ac0828a970086 0x192400a899d0222) (w 0x741fe8741062e 0xed44b684608087 0x38cc04b405f803a 0x2cc1618e750de6)))) (q (q (q (w 0x1c01c894100be 0xedc094846080bf 0x192400a805f127e 0x17e0038039003a) (w 0x3d8c1ac80591131 0x192400a805f0006 0x10c02fc01d085e 0x7402f83fd073a)) (q (w 0x10f200ec649002a 0x10e00e80070072 0x17e3c987af0a6d 0x16e18b812d00b5) (w 0x1c0a48ccf0f99 0xc5c1998331004e 0x105c2d282d880c7 0xb3c03185dd1df6))) (q (q (w 0x1f4402d899d1606 0xccc639802700be 0x1c0a4800b0662 0x9e00a80df062e) (w 0x4ac4cf8f371605 0x5418b85dd199e 0x17e08888a080b7 0x15c02d80c113e6)) (q (w 0xc5c1a5890d10d2 0xf0400a80df000e 0x1a60018027075e 0x68403780010511) (w 0x30408889f480d7 0x16e18b800700b6 0x6cc02d836b10ed 0x9c1e083af00d2))))))))) (q (q (q (q (q (q (q (q (w 0x214001801501be 0x6cc0354027800e 0x2d404280271222 0x192400380430006) (w 0x29447a44043803a 0xacc098813502b2 0x9941428351013a 0x244c58e88eb0df6)) (q (w 0x1ac042814913b2 0x10c4ec80b5010a 0xc0038149003a 0x10fc234846280b7) (w 0x10e00e804300b6 0x3d444f9805f1c51 0x37c5428c4710d2 0xc003891100ae))) (q (q (w 0xc5c6678ccb0696 0x542ed815d1016 0xe940d0845480af 0x25c403189f107e2) (w 0x6cc66585db01be 0xd2c02b841f000e 0x192400a8043003a 0xc1c47540578006)) (q (w 0x192400a80430bb6 0x52400e805713b2 0xdac170405b800e 0x10c05a8085028e) (w 0x15c4ec8649002a 0x16c0038149003a 0x15e0018057088e 0x7432482690029)))) (q (q (q (w 0x29f4785405b8086 0x1c0d9805700f2 0x17c074826480bf 0x16c0d080070366) (w 0x544c289f110be 0x1c02d80430c92 0x6e0f5801a80b7 0x192400a8a8700b5)) (q (w 0x221a02dc0430e16 0x156c2ce805fa02a 0x151443486df0206 0x1c48889051cfe) (w 0x10c00e8649002a 0xa22034c05b00ae 0x6cc0d0876b044e 0xe4042893f000e))) (q (q (w 0xd2c02d8069016a 0x15c0218741000e 0x241402788ea80b7 0x21bc0f5802e809f) (w 0x54478888d1b62 0x16c02780430c92 0xbe003801d00ae 0x22146d8801b10cd)) (q (w 0xbc0098103007a 0x13c0218649002a 0x1c00e805700b6 0x15c02d800c802b) (w 0x7c6628288801b 0xdfc06981330342 0xf447e855d0ab6 0x151400984330206))))) (q (q (q (q (w 0x27643248015001a 0x15c02d804f0292 0xbd2006c007003a 0x174c3de87e301ce) (w 0x18c1f98fa70bb2 0x9347f783b706c6 0x1c0a4800b1ae2 0x162009c0df062e)) (q (w 0x344ae890b12b2 0x6e05a828c802b 0x3064009401d800e 0x540068359003a) (w 0x17d451a40138006 0x19a4023827d0f96 0x34009834d21fe 0xc00a8007016a))) (q (q (w 0x4e001800d0446 0xc006802712b9 0x7606f910e802b 0x4c00382590699) (w 0x7c00e8222803f 0x10bc0d9836b002a 0x2d400680030026 0x94a009c007010a)) (q (w 0x1c05a8013024a 0x40c0b44013801a 0x5d460d80c8802b 0x1a00ec219010a) (w 0x1bfc00e401f83ea 0x4c006801f21fe 0x18a2009c007016a 0x3400980b516d2)))) (q (q (q (w 0x2d40068e23000e 0xc0068223000e 0xa1c19a8304803b 0x5d460d816901e6) (w 0x21405a82190696 0x7e00e8007001a 0x2d400f8bef0c51 0x4e0038013001a)) (q (w 0x7dc0ba8c1b0029 0x8640068013010a 0xc1118007003a 0x2d42a84013801a) (w 0x340098939000e 0x23dc158890a8027 0x5600381490016 0x88c05a8e7510e5))) (q (q (w 0x4c00680070a8a 0x37c44ae401d8cd2 0x7c115801c803f 0x4c00680070456) (w 0xd400681da803b 0x7d200ec01d0026 0x7600e8007001a 0x74003800d0035)) (q (w 0xff43268bea803b 0x740068ac1002a 0x6c006800703ea 0x43fa00ac00d000e) (w 0x340038015016a 0x1a006c01301a2 0x3600680130572 0x4c3828267000d)))))) (q (q (q (q (q (w 0x141c717400d801a 0x321423e8f01095a 0x1c40034013892a 0x164438083ee802b) (w 0x125c2bb84b30a0e 0x19b433780d10292 0x540038137001a 0x151451983ee8037)) (q (w 0x34336866f0292 0x18200ec007026e 0x4cc13b80070a8a 0x97400e800702d2) (w 0x10c41f7401f801a 0x1c0a4807b04ee 0x9e006866d0cde 0x9da00fc01d003e))) (q (q (w 0x7a017c07b0862 0x76003801d0206 0x7e01781ab071d 0x19b433783e9000d) (w 0x141c2c8403d801a 0xf424a8d4b0966 0x6e068801b004e 0x212a00ac0151c3d)) (q (w 0x3c00a801f0336 0x4e4382800d01a2 0x4e4382801b000e 0x9da007c01d000e) (w 0x10c4285802f0026 0x4e00380d1007a 0xcec31b8903003d 0x2f1c3b785350bee)))) (q (q (q (w 0x344003801303f2 0xc44c400f801e 0x226c3c088928027 0x6e05a8890802b) (w 0x5da00ec0b512ad 0x2dec13b401f816a 0xddc07f84411b7e 0x7c003402783d6)) (q (w 0x7e006866f001e 0x3c00380b5126d 0x6a017c00d0cde 0x19bc003802f1996) (w 0x2fbc00d403d801a 0xf40b880270502 0xf8c0178e8d10e6 0x1c0a4866f003e))) (q (q (w 0x1e0a013c00d010e 0x15ac1f882330eca 0x267c2ee82550502 0x1aa40178ad90256) (w 0x1c3378027003a 0xc5c00680871096 0x1c33781710036 0x2ab40b2403d801a)) (q (w 0x14e45fb81e908fa 0x21cc08788330102 0xa041db81dd13ce 0x9c00e803d042a) (w 0xf8c00580871096 0x524006866f003e 0x1d8c7e64027800e 0x2da40168280807b))))) (q (q (q (q (w 0x1dcc01e801d0b66 0x212c48185350206 0x19bc00f83e3010e 0xd340178149001a) (w 0xb6003800f004e 0x1dcc01e8bef0039 0x240c29a81030036 0x28414080871096)) (q (w 0x9c1a6802d02e2 0x52400f83e3005e 0x34337800f000e 0x126c1778276800f) (w 0xf92006c7010dbe 0x27a4424400f8272 0x767b1883e8037 0x7e19280f90689))) (q (q (w 0x9e00381b70639 0xd2c00281ef05f1 0x11c4138402d8242 0x7e003801e805f) (w 0x2ee450a817d1f41 0x143ed87790a82 0xb201ec1210696 0x20d2016c60b08b6)) (q (w 0x257c48589450066 0x1c1432c800e8067 0xd41bd400f800e 0x331c0d34043800e) (w 0x1c01f404fa09e 0x213c03b8904807f 0x27a41aa4057800e 0x16e003834080b3)))) (q (q (q (w 0xd0a030c0070689 0x1c1ea4063800e 0x1ae003834880d3 0x3e2037c0070f69) (w 0x1c0864075800e 0x1f6003832480f7 0xc8a040c0070641 0x1c1e84087800e)) (q (w 0x23600385868113 0x282a047c0070c4d 0x1c0754091800e 0x266003869a8127) (w 0x1c2204dc00709f9 0x1c38a409d800e 0x29e003872e8147 0x1dea054c0070e61))) (q (q (w 0x1c3fb40ab800e 0x2be0038706815b 0x42058c00710c9 0x1c20d4011800e) (w 0x2de0038882816b 0x22b205cc0070b15 0x1c45740bd800e 0x32600383a08183)) (q (w 0x2362065c0071161 0x1c04540cf800e 0x34e00388dc8117 0x260206bc00711dd) (w 0x1c49940d9800e 0x37e00383f681bb 0x4ba070c0071341 0x1c4d740e3800e))))))) (q (q (q (q (q (q (w 0x39e00389b481cb 0x1192074c007136d 0x1c4ed40eb800e 0x3c6003819881df) (w 0x1732079c00713b9 0x1c2b840f5800e 0x3e6003819081ef 0x16b2076c00701d9)) (q (w 0x1c03640fb800e 0x3f6003851480db 0x26ea07fc0070f0d 0x1c32c4103800e) (w 0x41e0038372820b 0xf5a084c0070e71 0x1c0c9410b800e 0x1de0038076821b))) (q (q (w 0x6da087c007049d 0x1c0144113800e 0x456003838a8053 0x14208bc0070405) (w 0x1c10d4051800e 0x31600380c48233 0xb5a08ec00702c1 0x1c080411f800e)) (q (w 0x496003827e8203 0xad2093c00703d9 0x1c15b4129800e 0x4b600383188257) (w 0x4f2097c00705d1 0x1c06d4131800e 0x4ce00383e081b7 0x8da09ac00704f5)))) (q (q (q (w 0x1c0524139800e 0x136003804c814b 0xc7a003c007027d 0x42c03141238246) (w 0x4fe04382a0827b 0x1fe428807f08d5 0x27a0a1c3fb1811 0x80412b82bf0532)) (q (w 0x1c62078071139e 0xa6c1cb822f01f9 0xdc04580c90302 0x187c2898070813f) (w 0x148404f8277026e 0xdfc0038105019e 0x1c604580078b6a 0x19240458007021d))) (q (q (w 0x22c0b3837e800f 0x141c536407180e2 0x1c04355849b1cae 0x172c1bc877107d6) (w 0x22c087809d0e82 0x349c449409d806e 0x27e1e2808b0b3a 0x27c380849b15e5)) (q (w 0x22c1bf83c50b3a 0x16246424007800e 0x2740038a6907d6 0x1514082808b021e) (w 0x212442b82ac800f 0x1e0028007013b 0xde204fc19f02d9 0x328a064c08b02ce))))) (q (q (q (q (w 0x217a07ec08b0b3a 0x22c2ce80fd1c76 0x3d4078809e81fb 0x3241f586df001a) (w 0x22c082854506f2 0x221c80a8868813f 0x167407b809f01fa 0xbfc100409f8116)) (q (w 0x1cd40b685070da2 0x3d407887c90112 0x34355849b009a 0xdfc03887010dbe) (w 0x414045809f1cea 0x14003809d0a8a 0x1c0638904800f 0x126c3e44007800a))) (q (q (w 0x21c41358379128a 0x325c66d85d10d0a 0x1c2c4b88f311862 0x250c045859d07fa) (w 0x84006404d806e 0x251c3368123128a 0x31843db816707fa 0x25b40a183b90752)) (q (w 0x3dc73f8b7f10e2 0x251c2a2808b009a 0x24d44838851111e 0x1e002800711e6) (w 0x3644c899311f9 0x144c988f9039d 0x110c01b86288043 0x264c44340218042)))) (q (q (q (w 0x63c478404d91d6 0x86003804d0042 0x1c0108209120d 0x1d0400782ac800f) (w 0x39405c82768043 0x26942ce80fa809b 0xe940e7802903ba 0x2d408c8131009a)) (q (w 0xd2c01880810042 0x32c2ad4021806e 0x2d469381310b3a 0x1514010800b1112) (w 0x9da010c03700a2 0x182014c07500f6 0x1a038c07b022e 0x24540c240218042))) (q (q (w 0x1c1a580310042 0x1d409d80e88043 0x464098807104ee 0x24d2018c7050102) (w 0x8600380210086 0x3c01880b51091 0x1c0108907120a 0x442a003c0370e82)) (q (w 0x21c15082252042 0x18c06c811504ee 0x42c08e811701ca 0x44c03b806f004e) (w 0x7fc07c400f806e 0x302010c0771aa6 0x26c41bf40438ed6 0x1a8c06c80430aae)))))) (q (q (q (q (q (w 0x287c2028b530aee 0x33c089808d01ca 0x226089837c8087 0x33c50f802104ed) (w 0x3c089808d01ca 0x1ae08b806a8043 0x22e07280eb04ee 0x222010c02101ed)) (q (w 0x13204ec073044a 0x204382813101b6 0x405441f404d8226 0x3c41e80210b52) (w 0x154044400f80ee 0x33c20282770086 0x34089808d01ca 0x1ec035400d809a))) (q (q (w 0x34007402184ee 0x274150400d800e 0x1bc0318087023a 0x374013811704ee) (w 0x217c013c1130216 0x9c43340439326 0x18a2021c04d0086 0x264c30885d1190a)) (q (w 0x15601b85a903ae 0x16a402a8d271109 0x34026804303ae 0x4f2006c007001e) (w 0x1741be400f80de 0x8cc007887102be 0x44c5298775062a 0x82007c07710a2)))) (q (q (q (w 0x3c447402181ca 0x1c006804d11e6 0x3e3378134801b 0xdc003842f016a) (w 0xdc006907d001a 0x1cc1208088801b 0x340d680568087 0x23c2026c007085e)) (q (w 0x1c006804d00da 0x43c02c8092800f 0x25c2498276801b 0x3c04187808f01c6) (w 0xc07b404d84fa 0xc2c00b4055800e 0x16601b8cf280af 0x18e003805513d2))) (q (q (w 0x1c0318ae700b1 0xa8404380e080c7 0x1ae11f812d0152 0x8fc096813f016d) (w 0x17a043c08500f7 0x242c04388690b52 0x15400d800713d2 0x360318007001a)) (q (w 0xb42b18ae708f1 0x81a006c007001a 0x20405b821f03ca 0xdc08788f50037) (w 0x3b0c334887310a6 0x23da02fc0370bb6 0x43c00d810f010e 0x90c0538e4e8037))))) (q (q (q (q (w 0x6c43388750102 0x176c7618723020a 0x7141b2401b821e 0x90c38180810232) (w 0x17c00d8855108e 0x21460d80c48037 0x6c42488eb0266 0x6e006800700aa)) (q (w 0x15632480030445 0x46402a83070721 0x1562ed8563012a 0x87c12380a90041) (w 0x3402a405f8232 0x19f488c4055800e 0x23ac47a81e30cd2 0x18e01b870b0bb6))) (q (q (w 0x185414f859f0fd9 0x117c22d8cbf0012 0x1c2ed81e30186 0x1641e440098e16) (w 0x340318009000e 0x2602a80070036 0x36003800305ed 0x2200dc0031221)) (q (w 0x67c084400d801a 0x56c56b405596f6 0x19a433e80650586 0x1c2c2ed88f5108e) (w 0x16601b806f13d2 0x30c54282eb017d 0x127a031c5db0e16 0x116c031805100b2)))) (q (q (q (w 0x2c00385db13d2 0xdc006800917ca 0x117c22d80628017 0x2c5f281e3000e) (w 0x2601b800d0012 0x3b2005c0a3045d 0x1c00485630006 0x8fc04186b2801b)) (q (w 0x10c045809b1dce 0x9c41e85a92216 0xb401b80770226 0x166004800d000e) (w 0x18e217806d0271 0x219c0eb85a91dcd 0x164031802700da 0x9e00680070012))) (q (q (w 0x24007c42f001d 0x1c0168037004e 0x1b487c400d801a 0x240068027006e) (w 0xdc0bb89548013 0x158c749834e801b 0x9e0038009120e 0x1e00483f5000d)) (q (w 0x48457a80230079 0x1c03688f2805b 0xd4003c0270012 0x9e01b89370013) (w 0xf601385630019 0x16601b8db3004d 0x9c01e8bef1121 0x28447a4027806e)))))))) (q (q (q (q (q (q (w 0x1c013890900b2 0x10b40924027806e 0xbb449f403d80d2 0x1661a58009000e) (w 0x38c39f859d1349 0x19bc49c8025104a 0x18e01380070cd2 0x8202cc00900b2)) (q (w 0x44c35680430136 0x19a433780411272 0x1c02c80270a6a 0x161439d40418012) (w 0x3547278d2d095e 0x4ac08c87030486 0x14d4334866f0722 0x24fc3b488f10102))) (q (q (w 0x240208027000e 0x16624880168087 0x10dc02e82e50611 0xda4088805102aa) (w 0x1c0c121836507e2 0x10a02ec0810232 0x23c4050800900c6 0x2600380090082)) (q (w 0x41b4248824517b5 0x442c01280e306de 0x10601b8007021e 0x158c4428bef0129) (w 0xc3c07f80588087 0xdc08186290a6a 0x1c00180f717de 0x41b40e186ce80b3)))) (q (q (q (w 0x28c1b784830d56 0x1f403a80e3003e 0x442c3918535004a 0xa32012c03706aa) (w 0x9403b80590076 0xdc00480070082 0xb743298c50804b 0x10c1b083fd02de)) (q (w 0xee004909f004e 0x4a020cca711d5 0x240208ea10076 0x9408c81130027) (w 0x17433488928077 0x24750842f0026 0x3b400d4041804e 0x6e2b1860b019a))) (q (q (w 0xfc4356809b08ad 0x1a846b08beb1126 0x68401e866915a6 0x1c3a080130ede) (w 0xdc39180270012 0x1dbc381812e8027 0x242a01ec8871126 0xf405085ed060e)) (q (w 0x2400380130cd2 0x10400d8041004e 0x9400480070076 0x182003c0270cde) (w 0xc3a004c0370016 0x2f34026400b80ae 0x2c29a8105010a 0xdc29a810301fe))))) (q (q (q (q (w 0x4e08b82288017 0x21ca00dc0db0041 0x3d8c4a182511862 0x1c01b810f090a) (w 0x255c068800d1122 0xf62012c007006e 0x944294027821e 0x2ec4484025806e)) (q (w 0x34012803712a2 0x1447a895701a2 0x2172012c007006e 0x43c01dc84f01a2) (w 0x1c01d403d800e 0x45c07780b08077 0x414042816914fa 0x9633480248083))) (q (q (w 0x10e1d583f30869 0x12d40cf84930179 0x5c290804d061e 0xb0c013808500ca) (w 0x1fa013c06f021e 0x275c06b404d8016 0xc402f80711282 0xec00381190102)) (q (w 0x15e07b800301ee 0x16613b80af1635 0x87c12380b701d6 0x71442e86ff06ca) (w 0x1c040811900e2 0xe6414180e880bf 0x1c402f810501e6 0x17e00381190102)))) (q (q (q (w 0x1924319842f00ae 0x32030c037004a 0x9421780310cd2 0x204213843a8063) (w 0x162031c6ff0232 0x1c87f40298052 0x1bfc0144059806e 0x44457c80a68053)) (q (w 0xa4123836906ca 0x16437f8063016e 0x10bc03880310e46 0x46404086490c66) (w 0xdc030802500a2 0x4741148098804b 0xda41b2804914a2 0x1c405b8029048e))) (q (q (w 0x18c37f81190102 0x1c4b282708053 0x9401c895e8063 0xc4003803b1282) (w 0x9da018c00711fe 0x214058816900a6 0x43407780ad021e 0x257c00080df003e)) (q (w 0x1c42e810f004a 0x259405d889a8073 0xe4003800312d2 0x1c00288ff0062) (w 0x213c042806a8063 0x94129803d01a2 0x2ca01cc0070062 0x5b40de80271a8a)))))) (q (q (q (q (q (w 0x414020808507f6 0xf401c8007127e 0xc406888f1109e 0xee00c88548073) (w 0x397c836837901a5 0x76087801c807b 0x43c00e803b00fd 0x760038003004a)) (q (w 0x215409389f700fd 0xf201dc007004a 0x5042a4801f0492 0xf6003807b0442) (w 0x217a01dc01d0076 0xec41e804d1ec6 0x760038003003a 0x21540ee801900fd))) (q (q (w 0xc07b801d004a 0xc005403b800e 0x77403f400b821e 0x3dc00e803b0016) (w 0xf2005c0070006 0x184200ec847021e 0x5b40de85a9051e 0xee0878091010a)) (q (w 0x40c00b85350e49 0x219c01d807f01fe 0x23dc4238085003a 0x3dc00280250016) (w 0x1c01880390006 0x2c003802e8017 0x7601880d111e2 0x48416085d1073d)))) (q (q (q (w 0x221201cc389005f 0x52400c88f3032a 0x23dc04a88f90006 0x7406880250072) (w 0x17a005c00b0062 0x40200cc0370c66 0x7141cc80790026 0x64121893d1c9e)) (q (w 0x1c08c808100ae 0x18cc014895e8027 0x4c02e8037000e 0x2e005842f004a) (w 0x16c13b80490451 0x4e08c8081003e 0x7c2028113054d 0x2c48980010226))) (q (q (w 0xbc1464001800e 0xdc00580930033 0x14e46be828c803b 0x2a84100869f0372) (w 0x414013812d02da 0x2c001860b010a 0x64424401f806e 0x2c475801d003e)) (q (w 0x25da00cc0370002 0x840928073025a 0x6843b281130252 0x34421e8019003b) (w 0x66003800b0002 0x5c07184051541 0xcb42fd85f50c36 0x2c4838763008e))))) (q (q (q (w 0x10f40018019003a 0x1c005800101a2 0x294408e80128017 0x1bfc1218e4f06d2) (w 0x4e08c808100e2 0x18cc01480e70035 0x2c08c86ff0026 0x4232000c0370002)) (q (w 0x2e01b8001000e 0xdc4848a790909 0x19bc0004013800e 0x1c03f80130033) (w 0xdc00780008027 0x43e4000400f8026 0x802007c00f006e 0x47c055805507b6))) (w 0x20408280770012 0x421c000800f020e 0x7c0370002 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,40),(1,2072663),(2,1491011),(3,127),(4,828760197904236585),(5,254),(6,14362312804),(7,1835032),(8,2435096330065307287556),(10,1017904783707389982),(11,14631420108),(12,101),(17,17593863946245),(21,125352781987881),(22,14647106637932286705689),(23,1148544904411406361),(25,8486069783540978417680),(26,1843415),(27,229),(31,15101214877),(33,562985691509088288),(34,123701769535542),(37,14362312811),(39,1393940869088431678395401368433570654267318278),(54,1581239),(55,1286293),(75,14161658060),(82,123157584019497),(90,1026874047126118425),(104,2089175),(127,15101173913),(129,15101288601),(196,17613609744132805676119706132193386502),(216,117659958190103),(238,563003284164976669),(258,140202833838287),(299,1035927981531652137),(311,864792845495762985),(373,562985690569449504),(406,140754602959008),(414,1153061708313141438),(524,140203236532417),(533,51682885181459),(793,15436906723),(953,15101173908),(997,1148556458747240655),(1061,15436906537),(1077,391835709717291015),(1266,3210012722241076428825),(1436,562985690770677785),(1442,125354794885148),(1447,15101075613),(1501,140203236532400),(1515,15435374622),(1522,125357210992681),(1583,15100780677),(1593,16912310332),(1665,125358687567913),(1767,391848903789715464),(1819,15301369897),(1987,119687567144360529008975916),(2065,391843406298685460),(2087,391848903789715476),(2110,125359358738473),(2115,125354526449688),(2165,15301156894),(2172,125356539822121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2728056 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x1c01b802b0001 0x3fc3e580168027 0x4c00180370206 0x22007c00b001e) (w 0xfc62f826f0dee 0x260008b4f00de 0xdc000800f210d 0x2d4017884a801f)) (q (w 0x487c80370002 0x2f940004013806e 0x2d140004017806e 0x2a00ec0370037) (w 0x483e800f0026 0x10ac0084013806e 0x46c2ee904f0046 0x4600081e310d6))) (q (q (w 0x4068866f0019 0x61c00890ea803f 0xdc000800f016a 0x4601b80011c6e) (w 0x2a006c0190019 0x77400d4019803e 0x38dc01b80110032 0x1b45f280370002)) (q (w 0x29401b80010026 0x340a008c0010026 0x4e01b8001006a 0x12c43d81892045) (w 0x66000800511fa 0x2794021802d1f0d 0x6e000886710ee 0x4448866b0029)))) (q (q (q (w 0x1ac412b8037000e 0x2eec027833d0c66 0x10d417282e707e2 0x6c1de8b3918e6) (w 0xc435801905d6 0x6f40098035000a 0x5240048763065a 0x2c00780370002)) (q (w 0x19ac41940038022 0x5c20c81fb0066 0x43b1832d0c16 0x5540338007006e) (w 0x1d8c19681bd0362 0x3c0018001006a 0x25a001c0110016 0x16fc01f8773040a))) (q (q (w 0x340c000400580de 0x9b459c4007806e 0x40078dcf003a 0xb945dd8bd68013) (w 0x34004885f1672 0x1401a800f000e 0x16000800b0022 0xd2c002866f0089)) (w 0x80110006 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h44 h52 h58 h59 h60 h64 h79 h81 h100 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3755,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z827 u79 79),Z1562,(R Z2430 u79 79)⟩,⟨⟨(R u100 Z185 100),(R Z3963 u79 79),(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1037 u116 116),(R u106 Z1755 106),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z499,Z4065,Z499,Z499⟩,Z1219,(R u37 Z1970 37),(R u121 Z3039 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1437,(R u37 Z2278 37),Z3327⟩⟩,⟨⟨⟨Z35,(R Z3897 u79 79),Z35,Z35⟩,Z924,Z1586,Z2477⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z3985,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1817,Z2806⟩,⟨⟨Z522,Z4089,Z522,Z522⟩,(R u121 Z1265 121),(R u120 (R u100 Z2043 100) 120),Z3155⟩,⟨Z718,(R u85 Z1493 85),Z2333,Z3447⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3920,(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,Z1637,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z405,Z4021,Z405,Z405⟩,(R u85 Z1112 85),(R u37 Z1879 37),(R u120 Z2894 120)⟩,⟨⟨(R Z560 u79 79),Z4132,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1336 u122 122),(R u57 Z2080 57),Z3211⟩,⟨Z779,Z1518,Z2369,Z3546⟩⟩,⟨⟨⟨Z149,Z3941,Z149,Z149⟩,Z992,Z1659,(R Z2643 u116 116)⟩,⟨⟨Z470,Z4043,Z470,Z470⟩,(R u85 Z1170 85),(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨Z605,Z4158,Z605,Z605⟩,Z1387,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3294⟩,⟨Z795,Z1543,Z2392,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3813,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R u1 Z849 1) 21),Z1569,(R Z2434 u79 79)⟩,⟨⟨Z261,(R Z3967 u79 79),Z261,Z261⟩,(R Z1041 u116 116),Z1782,(R Z2774 u56 56)⟩,⟨⟨(R u106 Z503 106),Z4071,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u120 Z1223 120),(R u101 Z1987 101),Z3105⟩,⟨Z683,(R Z1445 u124 124),(R u101 Z2304 101),Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3903,(R u65 Z63 65),(R u65 Z63 65)⟩,Z929,(R Z1600 u79 79),Z2485⟩,⟨⟨Z360,Z3997,Z360,Z360⟩,(R u21 Z1080 21),(R u100 Z1857 100),(R u120 Z2837 120)⟩,⟨⟨Z529,Z4093,Z529,Z529⟩,(R u121 Z1277 121),(R u120 Z2047 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z723,Z1503,Z2345,Z3491⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3925,(R u65 Z116 65),(R u65 Z116 65)⟩,Z971,Z1643,Z2594⟩,⟨⟨(R u65 Z437 65),Z4027,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1131 21),(R u101 Z1890 101),(R u120 Z2901 120)⟩,⟨⟨Z565,Z4136,Z565,Z565⟩,(R Z1340 u122 122),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z783,Z1527,(R u106 Z2373 106),Z3602⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3946,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u52 Z999 52),(R u37 (R u1 Z1678 1) 37),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R Z481 u42 42),Z4049,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1190,(R u101 Z1936 101),(R u121 Z2937 121)⟩,⟨⟨(R Z615 u108 108),Z4167,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1391,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z3304 120)⟩,⟨Z814,Z1547,Z2399,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3823,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z898,Z1573,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z287,(R Z3973 u79 79),Z287,Z287⟩,(R u21 Z1052 21),(R u100 Z1797 100),(R u120 Z2791 120)⟩,⟨⟨Z512,Z4077,Z512,Z512⟩,(R u120 Z1227 120),(R u101 Z1998 101),(R u57 Z3117 57)⟩,⟨(R Z693 u142 142),(R Z1470 u157 157),(R u101 Z2313 101),Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3909,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z934 u81 81),Z1609,(R u121 Z2516 121)⟩,⟨⟨Z395,Z4005,Z395,Z395⟩,(R Z1102 u150 150),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2841 120)⟩,⟨⟨Z541,Z4101,Z541,Z541⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2051 120),Z3199⟩,⟨Z743,Z1510,Z2358,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3931,(R u65 Z126 65),(R u65 Z126 65)⟩,Z981,Z1648,Z2610⟩,⟨⟨(R u65 Z447 65),Z4033,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1142 21),(R u101 Z1895 101),(R u120 Z2909 120)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4142,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u106 Z2148 106),Z3258⟩,⟨Z787,Z1533,Z2382,Z3609⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3952,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1018,(R u101 (R u65 Z1704 65) 101),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨⟨Z488,Z4055,Z488,Z488⟩,Z1199,(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨Z621,Z1422,Z2214,(R Z3313 u124 124)⟩,⟨Z818,Z1553,Z2406,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,Z920,Z1579,Z2463⟩,⟨⟨Z300,(R Z3979 u79 79),Z300,Z300⟩,(R u85 Z1060 85),(R u100 Z1801 100),(R u120 Z2795 120)⟩,⟨⟨Z518,Z4085,Z518,Z518⟩,(R u57 Z1242 57),Z2020,(R u121 Z3138 121)⟩,⟨Z704,(R u85 Z1482 85),(R u101 Z2322 101),Z3420⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3916,(R u1 Z89 1),(R u1 Z89 1)⟩,Z945,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u52 Z2554 52)⟩,⟨⟨Z401,Z4017,Z401,Z401⟩,(R u85 Z1107 85),(R u37 Z1874 37),Z2858⟩,⟨⟨Z548,Z4126,Z548,Z548⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 (R u100 Z2056 100) 120),(R Z3206 u122 122)⟩,⟨(R Z748 u143 143),Z1514,Z2365,Z3522⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z985 u81 81),Z1655,Z2639⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,(R u85 Z1159 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57)⟩,⟨⟨Z592,Z4148,Z592,Z592⟩,Z1373,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3262⟩,⟨Z791,Z1539,Z2387,Z3613⟩⟩,⟨⟨⟨Z181,Z3956,Z181,Z181⟩,Z1026,(R u100 Z1751 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u106 Z495 106),Z4059,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u120 Z1215 120),(R u37 Z1960 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z651,Z1428,(R Z2219 u108 108),Z3321⟩,⟨Z822,Z1558,Z2414,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R u1 Z836 1) 21),Z1563,(R Z2431 u79 79)⟩,⟨⟨(R u100 Z186 100),(R Z3964 u79 79),(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1038 u116 116),(R u106 Z1756 106),Z2753⟩,⟨⟨(R u106 Z500 106),Z4066,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1220,(R u37 Z1972 37),(R u121 Z3040 121)⟩,⟨(R Z669 u69 69),(R Z1442 u124 124),(R u37 Z2281 37),Z3328⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3900,(R u1 Z37 1),(R u1 Z37 1)⟩,Z925,Z1588,(R Z2482 u108 108)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z3987,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1076,(R u100 Z1845 100),Z2823⟩,⟨⟨Z524,Z4090,Z524,Z524⟩,(R u121 Z1268 121),(R u100 Z2044 100),Z3158⟩,⟨Z719,Z1496,Z2339,Z3475⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3922,(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,Z1638,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z406,Z4024,Z406,Z406⟩,Z1128,(R u37 Z1880 37),(R u120 Z2895 120)⟩,⟨⟨(R Z561 u79 79),Z4133,(R Z561 u79 79),(R Z561 u79 79)⟩,(R Z1337 u122 122),(R Z2086 u42 42),Z3227⟩,⟨Z780,Z1519,Z2370,Z3548⟩⟩,⟨⟨⟨Z152,Z3943,Z152,Z152⟩,(R u52 Z993 52),(R u37 (R u1 Z1666 1) 37),(R Z2644 u116 116)⟩,⟨⟨Z471,Z4044,Z471,Z471⟩,Z1180,(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z612,Z4159,Z612,Z612⟩,Z1388,Z2170,(R u120 Z3298 120)⟩,⟨Z796,Z1544,Z2394,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3817,(R u1 Z11 1),(R u1 Z11 1)⟩,Z883,Z1570,Z2435⟩,⟨⟨(R Z270 u5 5),(R Z3968 u79 79),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1044 21),Z1785,(R Z2776 u56 56)⟩,⟨⟨(R u106 Z504 106),Z4072,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u120 Z1224 120),(R u101 Z1995 101),(R u57 Z3106 57)⟩,⟨Z684,(R Z1446 u124 124),(R u101 Z2307 101),Z3376⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3904,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z930 u81 81),(R Z1603 u79 79),(R Z2486 u108 108)⟩,⟨⟨Z363,Z3999,Z363,Z363⟩,(R u21 Z1081 21),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 Z2838 120)⟩,⟨⟨Z531,Z4094,Z531,Z531⟩,(R u121 Z1280 121),(R u100 Z2048 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z730,Z1504,(R Z2351 u42 42),Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3926,(R u65 Z117 65),(R u65 Z117 65)⟩,Z972,Z1644,(R u52 Z2600 52)⟩,⟨⟨(R u65 Z440 65),Z4028,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1132 21),(R u101 Z1891 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z566,Z4139,Z566,Z566⟩,Z1341,(R u121 Z2102 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z784,Z1529,(R u106 Z2374 106),Z3603⟩⟩,⟨⟨⟨Z173,Z3947,Z173,Z173⟩,Z1001,(R u101 (R u65 Z1692 65) 101),(R u52 Z2651 52)⟩,⟨⟨(R Z483 u42 42),Z4050,(R Z483 u42 42),(R Z483 u42 42)⟩,Z1193,(R u101 Z1937 101),(R u121 Z2938 121)⟩,⟨(R Z616 u108 108),Z1392,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3305 120)⟩,⟨Z815,Z1548,Z2400,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,Z1574,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z288,(R Z3974 u79 79),Z288,Z288⟩,(R u21 Z1053 21),(R u100 Z1798 100),(R u120 Z2792 120)⟩,⟨⟨Z515,Z4078,Z515,Z515⟩,(R u120 Z1228 120),(R u101 Z1999 101),(R u57 Z3118 57)⟩,⟨Z699,(R u85 Z1475 85),(R u101 Z2316 101),Z3415⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3910,(R u65 Z69 65),(R u65 Z69 65)⟩,Z936,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2537 u81 81)⟩,⟨⟨Z396,Z4006,Z396,Z396⟩,(R u85 Z1103 85),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2842 120)⟩,⟨⟨Z542,Z4102,Z542,Z542⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2052,Z3200⟩,⟨(R Z745 u143 143),Z1511,Z2359,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3932,(R u65 Z127 65),(R u65 Z127 65)⟩,Z982,Z1649,Z2613⟩,⟨⟨(R u65 Z449 65),Z4034,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1144 21),(R u101 Z1896 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4143,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 Z2150 106),Z3259⟩,⟨Z788,Z1536,Z2383,Z3610⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3953,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1020,Z1712,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u106 Z489 106),Z4056,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1204 u56 56),Z1957,(R u121 Z2942 121)⟩,⟨(R Z640 u5 5),Z1423,Z2215,Z3317⟩,⟨Z819,Z1554,Z2409,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,Z921,Z1580,Z2465⟩,⟨⟨(R Z323 u5 5),(R Z3980 u79 79),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1062 85),Z1808,Z2796⟩,⟨⟨Z519,Z4086,Z519,Z519⟩,(R u57 Z1245 57),Z2026,(R u121 Z3143 121)⟩,⟨Z709,(R u85 Z1487 85),Z2325,Z3422⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3917,(R u1 Z90 1),(R u1 Z90 1)⟩,Z954,Z1634,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z402,Z4018,Z402,Z402⟩,(R u85 Z1108 85),(R u37 Z1875 37),(R u120 Z2888 120)⟩,⟨⟨Z554,Z4127,Z554,Z554⟩,Z1326,(R u120 Z2057 120),(R Z3207 u122 122)⟩,⟨(R Z749 u143 143),Z1515,(R u106 Z2366 106),Z3524⟩⟩,⟨⟨⟨Z139,Z3938,Z139,Z139⟩,(R Z988 u81 81),Z1656,Z2640⟩,⟨⟨Z460,Z4040,Z460,Z460⟩,(R u85 Z1166 85),(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨Z596,Z4149,Z596,Z596⟩,Z1375,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3263⟩,⟨Z792,Z1540,Z2388,Z3645⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3959,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1027,(R u106 (R u100 Z1752 100) 106),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z496,Z4060,Z496,Z496⟩,Z1216,(R u37 Z1961 37),(R u121 Z3036 121)⟩,⟨Z654,Z1431,(R Z2220 u108 108),Z3322⟩,⟨Z823,Z1559,Z2416,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3795,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R u1 Z842 1) 21),Z1565,(R Z2432 u79 79)⟩,⟨⟨(R u100 Z187 100),(R Z3965 u79 79),(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1039 u116 116),(R u106 Z1758 106),Z2770⟩,⟨⟨(R u106 Z501 106),Z4069,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u120 Z1221 120),(R u101 Z1985 101),(R u121 Z3041 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1443 u124 124),(R u37 Z2284 37),Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3901,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,Z1592,(R Z2483 u108 108)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3989,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1077 21),(R u100 Z1848 100),Z2824⟩,⟨⟨Z525,Z4091,Z525,Z525⟩,(R u121 Z1271 121),(R u120 Z2045 120),Z3168⟩,⟨Z721,Z1500,Z2343,Z3488⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3923,(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,Z1640,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z408 1),Z4025,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1129,(R u37 (R Z1888 u5 5) 37),(R u120 Z2899 120)⟩,⟨⟨(R Z563 u79 79),Z4134,(R Z563 u79 79),(R Z563 u79 79)⟩,(R Z1338 u122 122),(R u121 (R u106 Z2093 106) 121),Z3231⟩,⟨Z781,Z1521,Z2371,Z3598⟩⟩,⟨⟨⟨Z155,Z3944,Z155,Z155⟩,Z995,(R u37 (R u1 Z1672 1) 37),(R Z2645 u116 116)⟩,⟨⟨Z473,Z4045,Z473,Z473⟩,Z1182,(R u101 Z1933 101),(R u121 Z2935 121)⟩,⟨⟨(R Z613 u108 108),Z4160,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1389,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3299 120)⟩,⟨Z797,Z1545,Z2395,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,Z894,Z1571,Z2439⟩,⟨⟨(R Z272 u5 5),(R Z3971 u79 79),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1045 21),(R Z1788 u36 36),(R Z2777 u56 56)⟩,⟨⟨(R u106 Z505 106),Z4073,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1225,(R u101 Z1996 101),(R u57 Z3111 57)⟩,⟨Z690,(R u21 Z1449 21),(R u101 Z2310 101),Z3378⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3905,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z931 u81 81),(R Z1605 u79 79),(R Z2487 u108 108)⟩,⟨⟨Z366,Z4001,Z366,Z366⟩,(R u21 Z1083 21),(R (R u100 Z1866 100) u108 108),(R u120 Z2839 120)⟩,⟨⟨Z532,Z4099,Z532,Z532⟩,(R Z1282 u81 81),(R u120 (R u100 Z2049 100) 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z731,Z1506,(R Z2354 u42 42),Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3927,(R u65 Z118 65),(R u65 Z118 65)⟩,Z979,Z1646,(R u52 Z2601 52)⟩,⟨⟨(R u65 Z441 65),Z4029,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1133 21),(R u101 Z1892 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z567,Z4140,Z567,Z567⟩,Z1358,(R u121 Z2106 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z785,Z1530,Z2375,Z3606⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3948,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u52 Z1008 52),(R u101 (R u65 Z1698 65) 101),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R Z484 u42 42),Z4051,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1194,(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨(R Z617 u108 108),Z1393,(R (R Z2196 u59 59) u171 171),Z3306⟩,⟨Z816,Z1550,Z2401,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3825,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1575,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z293,(R Z3975 u79 79),Z293,Z293⟩,(R u21 Z1057 21),(R u100 Z1799 100),(R u120 Z2793 120)⟩,⟨⟨Z516,Z4083,Z516,Z516⟩,Z1235,Z2009,(R u121 Z3132 121)⟩,⟨Z700,(R u85 Z1478 85),(R u101 Z2317 101),Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3911,(R u65 Z70 65),(R u65 Z70 65)⟩,Z941,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2541⟩,⟨⟨Z399,Z4013,Z399,Z399⟩,(R u85 Z1104 85),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2849⟩,⟨⟨Z546,Z4124,Z546,Z546⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 (R u100 Z2054 100) 120),Z3204⟩,⟨(R Z746 u143 143),Z1512,(R u106 Z2361 106),Z3519⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3933,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z983 u81 81),Z1653,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u65 Z450 65),Z4035,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1156 85),(R u101 Z1898 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4146,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u106 Z2152 106),Z3260⟩,⟨Z789,Z1537,Z2385,Z3611⟩⟩,⟨⟨⟨Z178,Z3954,Z178,Z178⟩,Z1021,(R u106 (R u100 Z1749 100) 106),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z491,Z4057,Z491,Z491⟩,(R Z1205 u56 56),Z1958,(R u121 Z2943 121)⟩,⟨(R Z643 u5 5),Z1425,(R Z2217 u108 108),Z3318⟩,⟨Z820,Z1556,Z2411,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,Z1583,Z2470⟩,⟨⟨Z332,Z3981,Z332,Z332⟩,(R u85 Z1064 85),Z1809,Z2797⟩,⟨⟨Z520,Z4087,Z520,Z520⟩,(R u57 Z1248 57),(R (R Z2034 u36 36) u56 56),(R u121 Z3144 121)⟩,⟨Z710,(R u85 Z1488 85),Z2329,Z3424⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3918,(R u1 Z91 1),(R u1 Z91 1)⟩,Z956,Z1635,Z2586⟩,⟨⟨Z403,Z4019,Z403,Z403⟩,(R u85 Z1109 85),(R u37 Z1876 37),(R u120 Z2889 120)⟩,⟨⟨Z558,Z4128,Z558,Z558⟩,Z1328,Z2064,(R Z3209 u122 122)⟩,⟨Z777,Z1516,(R u106 Z2367 106),Z3525⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z989,Z1657,(R Z2641 u116 116)⟩,⟨⟨Z462,Z4041,Z462,Z462⟩,(R u85 Z1167 85),(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨⟨Z602,Z4152,Z602,Z602⟩,Z1379,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u120 Z3292 120)⟩,⟨Z793,Z1541,Z2389,Z3649⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3960,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1029,(R u106 (R u100 Z1753 100) 106),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z497,Z4063,Z497,Z497⟩,(R u120 Z1217 120),(R u37 Z1962 37),(R u121 Z3037 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1432,(R Z2221 u108 108),Z3323⟩,⟨(R Z824 u79 79),Z1560,Z2420,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z847 1) 21),Z1566,(R Z2433 u79 79)⟩,⟨⟨Z188,(R Z3966 u79 79),Z188,Z188⟩,(R Z1040 u116 116),Z1765,Z2771⟩,⟨⟨Z502,Z4070,Z502,Z502⟩,Z1222,(R u101 Z1986 101),(R Z3050 u124 124)⟩,⟨Z671,(R Z1444 u124 124),(R u37 Z2287 37),Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3902,(R u1 Z43 1),(R u1 Z43 1)⟩,Z927,Z1597,(R Z2484 u108 108)⟩,⟨⟨Z359,Z3990,Z359,Z359⟩,(R u21 Z1078 21),(R u100 Z1851 100),(R Z2829 u56 56)⟩,⟨⟨Z528,Z4092,Z528,Z528⟩,(R u121 Z1274 121),Z2046,Z3178⟩,⟨Z722,Z1501,Z2344,Z3489⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3924,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,Z1642,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u65 Z434 65),Z4026,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1130 21),(R u101 Z1889 101),(R u120 Z2900 120)⟩,⟨⟨(R Z564 u79 79),Z4135,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1339 u122 122),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z782,Z1524,(R u106 Z2372 106),Z3601⟩⟩,⟨⟨⟨Z158,Z3945,Z158,Z158⟩,(R u52 Z996 52),(R u37 (R u1 Z1677 1) 37),Z2646⟩,⟨⟨Z476,Z4048,Z476,Z476⟩,Z1187,(R u101 Z1934 101),(R u121 Z2936 121)⟩,⟨⟨(R Z614 u108 108),Z4161,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1390,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3300⟩,⟨Z801,Z1546,Z2398,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R u1 Z16 1),(R u1 Z16 1)⟩,Z897,Z1572,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z284,(R Z3972 u79 79),Z284,Z284⟩,(R u21 Z1049 21),(R u100 Z1796 100),(R u120 Z2790 120)⟩,⟨⟨Z506,Z4074,Z506,Z506⟩,(R u120 Z1226 120),(R u101 Z1997 101),(R u57 Z3112 57)⟩,⟨(R Z692 u142 142),(R u21 Z1456 21),(R u101 Z2311 101),Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3908,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z932 u81 81),Z1606,Z2488⟩,⟨⟨(R Z376 u136 136),Z4003,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1085 21),(R (R u100 Z1867 100) u116 116),(R u120 Z2840 120)⟩,⟨⟨Z533,Z4100,Z533,Z533⟩,Z1288,(R u100 Z2050 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z734,Z1507,(R u106 Z2356 106),Z3501⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3930,(R u65 Z125 65),(R u65 Z125 65)⟩,Z980,Z1647,(R u52 Z2604 52)⟩,⟨⟨(R u65 Z443 65),Z4032,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1140 21),(R u101 Z1894 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4141,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2109 121),Z3257⟩,⟨Z786,Z1532,Z2379,Z3608⟩⟩,⟨⟨⟨Z175,Z3951,Z175,Z175⟩,Z1016,(R u101 (R u65 Z1703 65) 101),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z486,Z4052,Z486,Z486⟩,Z1196,(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨Z618,Z1421,Z2211,(R u120 Z3310 120)⟩,⟨Z817,Z1551,Z2402,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,Z1577,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z298 u69 69),(R Z3976 u79 79),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1800 100),(R u120 Z2794 120)⟩,⟨⟨Z517,Z4084,Z517,Z517⟩,(R u57 Z1239 57),Z2011,(R u121 Z3137 121)⟩,⟨Z703,(R u85 Z1481 85),(R u101 Z2320 101),Z3418⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3913,(R u65 Z71 65),(R u65 Z71 65)⟩,Z944,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u52 Z2553 52)⟩,⟨⟨Z400,Z4015,Z400,Z400⟩,(R u85 Z1106 85),(R u37 Z1873 37),Z2850⟩,⟨⟨Z547,Z4125,Z547,Z547⟩,(R (R Z1313 u58 58) u154 154),(R u100 Z2055 100),(R Z3205 u122 122)⟩,⟨(R Z747 u143 143),Z1513,(R u106 Z2362 106),Z3521⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z984 u81 81),Z1654,Z2632⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,(R u85 Z1157 85),(R u101 Z1901 101),(R u57 Z2923 57)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4147,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1369,(R u106 Z2161 106),Z3261⟩,⟨Z790,Z1538,Z2386,Z3612⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3955,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1023,(R u100 Z1750 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u106 Z492 106),Z4058,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1213,(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨Z650,Z1426,(R Z2218 u108 108),Z3319⟩,⟨Z821,Z1557,Z2413,Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3896,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z923,Z1584,Z2476⟩,⟨⟨Z333,Z3983,Z333,Z333⟩,(R u85 Z1066 85),Z1811,Z2804⟩,⟨⟨Z521,Z4088,Z521,Z521⟩,(R u57 Z1251 57),(R u100 Z2042 100),(R u121 Z3150 121)⟩,⟨Z713,(R u85 Z1490 85),Z2332,Z3445⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3919 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z959,Z1636,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z404,Z4020,Z404,Z404⟩,(R u85 Z1111 85),(R u37 Z1878 37),(R u120 Z2893 120)⟩,⟨⟨(R Z559 u79 79),Z4131,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1331,(R u57 Z2076 57),(R Z3210 u122 122)⟩,⟨Z778,Z1517,(R u106 Z2368 106),Z3545⟩⟩,⟨⟨⟨Z146,(R Z3940 u79 79),Z146,Z146⟩,Z990,Z1658,(R Z2642 u116 116)⟩,⟨⟨Z465,Z4042,Z465,Z465⟩,(R u85 Z1168 85),(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨Z603,Z4153,Z603,Z603⟩,Z1384,(R (R u106 Z2168 106) u122 122),Z3293⟩,⟨Z794,Z1542,Z2390,Z3651⟩⟩,⟨⟨⟨Z184,(R Z3961 u79 79),Z184,Z184⟩,Z1036,(R u100 Z1754 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u106 Z498 106),Z4064,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u120 Z1218 120),(R u37 Z1969 37),(R u121 Z3038 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1434,Z2222,Z3325⟩,⟨(R Z825 u79 79),Z1561,Z2425,Z3752⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
