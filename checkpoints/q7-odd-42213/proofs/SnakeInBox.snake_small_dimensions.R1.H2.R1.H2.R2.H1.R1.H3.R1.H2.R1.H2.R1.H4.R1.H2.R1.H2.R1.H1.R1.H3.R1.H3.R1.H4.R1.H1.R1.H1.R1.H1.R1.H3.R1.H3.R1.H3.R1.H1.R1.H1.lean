import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2743026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080300084) (lf 57349) (lf 57349)) (lf 819750800968704134) (lf 6376005711) (lf 68726792364093)) (node (node (lf 95117487743109) (lf 131956697071716) (lf 95117487743109) (lf 95117487743109)) (lf 62125695639569) (lf 12839366271999406604316) (lf 3408153)) (node (lf 30238247673875) (lf 106115288703145) (lf 1892455) (lf 3318163)) (node (lf 87421577519247) (lf 175926223028272) (lf 8855504637150434525356) (lf 123155503644696))) (node (node (node (lf 10000343173) (lf 15772074038) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034107016) (lf 6510223437) (lf 17248936159)) (node (node (lf 96217938911367) (lf 138555109113976) (lf 96217938911367) (lf 96217938911367)) (lf 132503030800529) (lf 1826911) (lf 3457321)) (node (lf 100615985488019) (lf 12550824091) (lf 62129454243881) (lf 3285391)) (node (lf 88521223381137) (lf 1613893) (lf 8855513644349823500462) (lf 123155772080156))) (node (node (node (lf 11208302727) (lf 1597526) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 1080987069898653840) (lf 17248821441)) (node (lf 1204243) (lf 169328817643540) (lf 1843297) (lf 3244351)) (node (lf 12416393365) (lf 68723570810909) (lf 132506789404841) (lf 3539321)) (node (lf 55528894308389) (lf 127007486173319) (lf 141303419363505) (lf 138549069316126))) (node (node (node (lf 22541666230281) (lf 15435874390) (lf 22541666230281) (lf 22541666230281)) (lf 11879702695) (lf 2039961) (lf 3260675)) (node (lf 10268876947) (lf 101717107859607) (lf 9445746397716005126304) (lf 3408201)) (node (lf 10478164998020038606868) (lf 139100905971869) (lf 68727060930637) (lf 9664380944)) (node (lf 1026915284316102788) (lf 1679437) (lf 991287) (lf 105564391079976)))) (node (node (node (node (lf 1597573) (lf 12080472116) (lf 1597573) (lf 1597573)) (lf 10920940892388331929636) (lf 14966989007) (lf 1711436585126035516)) (node (node (lf 112711552868493) (lf 15772467302) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849705) (lf 14832853149) (lf 3522841)) (node (lf 47830836387863) (lf 106115288604825) (lf 128108608413863) (lf 3473761)) (node (lf 999887088878043278) (lf 869298094524989600) (lf 62129856897103) (lf 131951596797976))) (node (node (node (lf 11074117765) (lf 12885450816) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 6510223377) (lf 17181917406)) (node (lf 927837191354318991) (lf 8855301943827497287824) (lf 53332690001951) (lf 3244331)) (node (lf 819738705199775878) (lf 35738222026805) (lf 7584161893) (lf 3441009)) (node (lf 123708011454621) (lf 15369609413) (lf 13577312605488510992464) (lf 136349911810076))) (node (node (node (lf 13355835527) (lf 15302418532) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 1810643) (lf 141304224686305)) (node (lf 14161207443) (lf 103916265447573) (lf 193520556818524) (lf 3375425)) (node (lf 102815008792731) (lf 139101174472891) (lf 136905372803241) (lf 3391869)) (node (lf 88255274378863047984037892) (lf 1477237857080344584) (lf 9445818464107209818288) (lf 12885426211))) (node (node (node (lf 84122371432583) (lf 16643981398) (lf 84122371432583) (lf 84122371432583)) (lf 16040452263) (lf 14967087323) (lf 3350935)) (node (lf 86321931657349) (lf 101167352037526) (lf 59930162274341) (lf 3539273)) (node (lf 8117288054694580748428) (lf 9298023808194401697948) (lf 110016382146554406048989228) (lf 136349106503696)) (node (lf 56628003282983) (lf 6241755205) (lf 2039929) (lf 123156577386536)))) (node (node (node (node (lf 106662426886276) (lf 105565330604086) (lf 106662426886276) (lf 106662426886276)) (lf 10920940892388331913224) (lf 16040714439) (lf 139105067180221)) (node (node (lf 918828891648401540) (lf 16107044971) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766697) (lf 15101304989) (lf 3227941)) (node (lf 47832447049751) (lf 7084382990303170461848) (lf 1071984270166999206) (lf 3391845)) (node (lf 88521357631633) (lf 1153027619828400288) (lf 132507192058063) (lf 10469269532))) (node (node (node (lf 7231862348606289805445) (lf 125357211287616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 123709085573265) (lf 17249050865)) (node (lf 97316511015053) (lf 12148170899) (lf 12913148743045081579550) (lf 3375413)) (node (lf 1261021641035644936) (lf 68723570860061) (lf 8121098345) (lf 3539313)) (node (lf 8264866511433774596240) (lf 1026932878448541828) (lf 13577312605488242360368) (lf 100066161770526))) (node (node (node (lf 7305658333200028598407) (lf 16107044931) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 1810581) (lf 141303956119745)) (node (lf 15944596496403) (lf 828761849185206420) (lf 15101321425) (lf 3506497)) (node (lf 120407194820755) (lf 106115557138605) (lf 893035) (lf 3383707)) (node (lf 125905692598437) (lf 1695949) (lf 2056403) (lf 15301640227))) (node (node (node (lf 92918464454789) (lf 15033262176) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622121) (lf 9224371956933029675162) (lf 3547567)) (node (lf 12147957909) (lf 101717107974297) (lf 130307766132901) (lf 3260747)) (node (lf 8117414157133615890572) (lf 35738356244535) (lf 139104396091597) (lf 10200834072)) (node (lf 88859811120685952352403462) (lf 14027432077) (lf 140754200363192) (lf 15771959336)))) (node (node (node (node (lf 2483200005) (lf 123157516910646) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 16040714383) (lf 1153060609606779068)) (node (node (lf 87420906365063) (lf 16912449643) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607917) (lf 14832738461) (lf 3309863)) (node (lf 100615582834835) (lf 1531963) (lf 1908841) (lf 3178861)) (node (lf 106113677910169) (lf 1614019) (lf 16040911055) (lf 105563585773596))) (node (node (node (lf 4764917767) (lf 131954281152576) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 132505178579089) (lf 17249018081)) (node (lf 7674638247921714299016) (lf 837769598330101906) (lf 15101321375) (lf 3506485)) (node (lf 153933305774088) (lf 35738221912093) (lf 132506789404901) (lf 3424633)) (node (lf 1351717) (lf 6912925767) (lf 132507192107185) (lf 125354929586206))) (node (node (node (lf 1677795335) (lf 16912449603) (lf 1677795335) (lf 1677795335)) (lf 4228243495) (lf 5839052823) (lf 3187075)) (node (lf 29138736029701) (lf 34638307581975) (lf 123709890896033) (lf 3227973)) (node (lf 981886983818403986) (lf 139101174472877) (lf 1925347) (lf 92368640737296)) (node (lf 125906229502117) (lf 1794255) (lf 1728691) (lf 16643981347))) (node (node (node (lf 756688309946753158) (lf 138553498501216) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695672361) (lf 68725718605853) (lf 3522833)) (node (lf 12147925125) (lf 136902151184567) (lf 1062977070778040484) (lf 3408215)) (node (lf 10551960982613777367054) (lf 35738356146207) (lf 139104127590573) (lf 105563317338136)) (node (lf 127005875314855) (lf 15906611405) (lf 2056411) (lf 100067638165556))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157382692916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1035923583082487942) (lf 7449747535) (lf 208915598770268)) (node (node (lf 112709673787525) (lf 136354743648356) (lf 112709673787525) (lf 112709673787525)) (lf 62126769446929) (lf 12839492372788972978204) (lf 3424537)) (node (lf 47830433718291) (lf 106115288703129) (lf 61029808136231) (lf 3375457)) (node (lf 122606218076311) (lf 175926223011888) (lf 9298240007368015970476) (lf 125354526933016))) (node (node (node (lf 11074084997) (lf 131953610063926) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 7583965261) (lf 16846282975)) (node (lf 113811198828687) (lf 132504104607889) (lf 53332690034775) (lf 3506473)) (node (lf 100615985488007) (lf 16845856923) (lf 8121032807) (lf 3309935)) (node (lf 106113677893785) (lf 6778626117) (lf 1974385) (lf 125354795368476))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 1794259) (lf 141304224751857)) (node (lf 1543675923) (lf 169328347742228) (lf 53332690051153) (lf 3277119)) (node (lf 12416458905) (lf 68723570745373) (lf 136904835915945) (lf 3187075)) (node (lf 55528088969221) (lf 113263053914246) (lf 141303419347177) (lf 11274616867))) (node (node (node (lf 1677860873) (lf 876630) (lf 1677860873) (lf 1677860873)) (lf 11879702671) (lf 16644833432) (lf 3293443)) (node (lf 99516339626131) (lf 101167352135846) (lf 15504023779) (lf 3424585)) (node (lf 88521223348365) (lf 139100905906333) (lf 68727060930605) (lf 123154966773776)) (node (lf 1026919682362613892) (lf 5436448837) (lf 843863) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 131953475846196) (lf 1204359) (lf 1204359)) (lf 89464347790445215167578120) (lf 16040730831) (lf 1711436585126035516)) (node (node (lf 112710479093893) (lf 131956831289446) (lf 112710479093893) (lf 112710479093893)) (lf 106114751783057) (lf 139103053766813) (lf 3522845)) (node (lf 30238247673863) (lf 136902151184553) (lf 127008828350631) (lf 3490145)) (node (lf 999887088878010510) (lf 1153027620096901296) (lf 62129856897071) (lf 136349643374616))) (node (node (node (lf 13221601413) (lf 13087801408) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 7583965201) (lf 17181819102)) (node (lf 927837191354310790) (lf 8855301943827363070096) (lf 53332689936415) (lf 3260715)) (node (lf 819742003734659206) (lf 35738222026781) (lf 62129454227497) (lf 3457393)) (node (lf 106113677861009) (lf 13758931077) (lf 13577312605488510992432) (lf 138548935098396))) (node (node (node (lf 11208417415) (lf 15435874371) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 1728709) (lf 141304224555201)) (node (lf 12013756563) (lf 101716973625493) (lf 193520556818512) (lf 3408193)) (node (lf 120407194837147) (lf 103916399665309) (lf 1080992019110461608) (lf 3416479)) (node (lf 88255274414894044026257412) (lf 1477237857751449608) (lf 9445818464106941382832) (lf 1597475))) (node (node (node (lf 92918464454791) (lf 16912449622) (lf 92918464454791) (lf 92918464454791)) (lf 16040452239) (lf 14832853147) (lf 3416479)) (node (lf 10537345173) (lf 100617260679318) (lf 1603340847951945796) (lf 3162443)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 139104396091621) (lf 138548129792016)) (node (lf 30239321546759) (lf 7315628109) (lf 25233924200) (lf 125355600674856)))) (node (node (node (node (lf 1089541) (lf 12214362166) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 13893165199) (lf 141304224653533)) (node (node (lf 918828892453707908) (lf 16108052592) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 123709890863261) (lf 3309861)) (node (lf 47832446984199) (lf 9150449853405433594008) (lf 1044962122311188646) (lf 3424613)) (node (lf 106113677910173) (lf 9445602263833815416992) (lf 132507192058031) (lf 92369446043676))) (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 132505178595473) (lf 17249050849)) (node (lf 114909770817679) (lf 12550856883) (lf 15101321435) (lf 3391797)) (node (lf 153933305790484) (lf 35738221977645) (lf 66528037642281) (lf 3252619)) (node (lf 8265006124671624773784) (lf 1630279) (lf 13577312604388730732592) (lf 105563719991326))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 1613973) (lf 141303419248833)) (node (lf 29138736029715) (lf 846776247694688404) (lf 15101321377) (lf 3522881)) (node (lf 120409073901723) (lf 106115557138589) (lf 909419) (lf 83572547584016)) (node (lf 99517145063557) (lf 1679555) (lf 2056371) (lf 15435874339))) (node (node (node (lf 92919001325701) (lf 15772418144) (lf 92919001325701) (lf 92919001325701)) (lf 62125695688745) (lf 1810525) (lf 3383707)) (node (lf 99516339626117) (lf 136901614297269) (lf 128108474179749) (lf 3293515)) (node (lf 1302559) (lf 35738356244511) (lf 139104396091565) (lf 92369177608216)) (node (lf 100617059377319) (lf 14832738501) (lf 2072827) (lf 131952670539816)))) (node (node (node (node (lf 4630683653) (lf 125356540198966) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 6510223439) (lf 1139548160517701820)) (node (node (lf 113809185431687) (lf 16913358972) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833297) (lf 16980353181) (lf 3326247)) (node (lf 87421443301511) (lf 12685107379) (lf 62129454243941) (lf 3309933)) (node (lf 106113677910161) (lf 1630403) (lf 16040911023) (lf 10469531676))) (node (node (node (lf 4765048839) (lf 136352327729216) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 132506252353681) (lf 17249018049)) (node (lf 7674638256168252850316) (lf 1482805) (lf 14967070879) (lf 3522869)) (node (lf 10268893333) (lf 68723839311917) (lf 136904835916005) (lf 3449251)) (node (lf 29140078370853) (lf 5839052807) (lf 141303419363561) (lf 126454441230366))) (node (node (node (lf 2751537159) (lf 16913031292) (lf 2751537159) (lf 2751537159)) (lf 7449468967) (lf 1540282755446259734) (lf 3195139)) (node (lf 10182836931262867980292) (lf 4228309015) (lf 17248821457) (lf 3342661)) (node (lf 981886983952621714) (lf 139101174472861) (lf 2056427) (lf 98965710602256)) (node (lf 125906229436549) (lf 1925327) (lf 137454121795762) (lf 16912449571))) (node (node (node (lf 756688309946753156) (lf 126459138850916) (lf 756688309946753156) (lf 756688309946753156)) (lf 62126769446957) (lf 68725987057741) (lf 3277077)) (node (lf 6641530511650192507012) (lf 101717107875993) (lf 1044961022799544484) (lf 3178845)) (node (lf 88521357582479) (lf 11732412989545260630046) (lf 130307497500845) (lf 10201096216)) (node (lf 127004935774343) (lf 15906480269) (lf 2056379) (lf 105565196386356))))) (node (node (node (node (node (lf 1106053) (lf 125356405981236) (lf 1106053) (lf 1106053)) (lf 1384489) (lf 7449862223) (lf 208915598770236)) (node (node (lf 95118293082253) (lf 138553766936676) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 15101305051) (lf 3473689)) (node (lf 17044108140551) (lf 136902151184565) (lf 131407277777095) (lf 3408225)) (node (lf 720663361889681550) (lf 106115557171377) (lf 9298226494919463764140) (lf 126454038577176))) (node (node (node (lf 13221568645) (lf 136351656640566) (lf 13221568645) (lf 13221568645)) (lf 10994736881380318609442) (lf 62128917192781) (lf 140754267521246)) (node (lf 927828394321764486) (lf 8855301943827497320616) (lf 53332690034719) (lf 3522857)) (node (lf 711652314142883974) (lf 1126003273486450842) (lf 7047274537) (lf 3342703)) (node (lf 106113677893777) (lf 6778560517) (lf 62129722695729) (lf 126454307012636))) (node (node (node (lf 10134610055) (lf 15033983072) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 1728659) (lf 141304224751841)) (node (lf 10134659219) (lf 1387141674136010772) (lf 1585320401457348688) (lf 3326271)) (node (lf 6789122479188201341064) (lf 106115557187765) (lf 136905372803301) (lf 3219847)) (node (lf 55528894341157) (lf 5436399625) (lf 9445818464107210014896) (lf 12080021539))) (node (node (node (lf 2751602697) (lf 1925206) (lf 2751602697) (lf 2751602697)) (lf 16040468655) (lf 1794139) (lf 3318163)) (node (lf 10537312403) (lf 101167352135830) (lf 1053968771944571074) (lf 3457353)) (node (lf 103914654638229) (lf 7084401006900703232156) (lf 68726792429645) (lf 126453501706256)) (node (lf 1368103) (lf 6241787981) (lf 843831) (lf 13087604776)))) (node (node (node (node (lf 1597575) (lf 136351522422836) (lf 1597575) (lf 1597575)) (lf 10920940888539839889416) (lf 14027448463) (lf 1711436585126035516)) (node (node (lf 112711552835717) (lf 136354877866086) (lf 112711552835717) (lf 112711552835717)) (lf 132504104607919) (lf 15101305037) (lf 3359007)) (node (lf 47830433718279) (lf 136902151184537) (lf 131407143297191) (lf 3514795)) (node (lf 999886538786652302) (lf 1153027620096901280) (lf 13503516619794991923246) (lf 138548666662936))) (node (node (node (lf 11074183301) (lf 12885606464) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 62128917192721) (lf 16779165918)) (node (lf 10035389090457605750792) (lf 12282405043) (lf 52232909938719) (lf 3309867)) (node (lf 1253401) (lf 68723839311931) (lf 8121032805) (lf 3482023)) (node (lf 123708011454617) (lf 125907840311429) (lf 111225344864161882050265136) (lf 92369580261406))) (node (node (node (lf 13355901063) (lf 15436636262) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 1728661) (lf 141303956250849)) (node (lf 7748434236364146507923) (lf 846777897163571364) (lf 193520556802128) (lf 3440961)) (node (lf 120407060603027) (lf 139100906021045) (lf 1117024664621465768) (lf 3441021)) (node (lf 99517413531813) (lf 1477237857751433224) (lf 9445818463007429755056) (lf 704547))) (node (node (node (lf 92919001325703) (lf 125359358771296) (lf 92919001325703) (lf 92919001325703)) (lf 1071953480082833550) (lf 14967070875) (lf 3449251)) (node (lf 99516071190661) (lf 106115288719541) (lf 1603340847951945764) (lf 3195211)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 132507057823949) (lf 85772107743256)) (node (lf 56628540153895) (lf 14027432133) (lf 141303956185273) (lf 126455112319016)))) (node (node (node (node (lf 1409359877) (lf 13087719478) (lf 1409359877) (lf 1409359877)) (lf 128104984289447) (lf 16040845519) (lf 1153060609606910172)) (node (node (lf 1171471) (lf 16643981419) (lf 1171471) (lf 1171471)) (lf 132503030833321) (lf 139103322218653) (lf 3211559)) (node (lf 84023517546408279781031942) (lf 9150449853405433495704) (lf 1071984270166769830) (lf 3506533)) (node (lf 123705863954589) (lf 565315) (lf 16175194319) (lf 98966515908636))) (node (node (node (lf 2617319431) (lf 12885778496) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 132506252353741) (lf 17249050817)) (node (lf 6493974569610265067656) (lf 12282388627) (lf 15101321423) (lf 3424565)) (node (lf 1261021641035644936) (lf 35738221977629) (lf 7584161833) (lf 3375481)) (node (lf 303139) (lf 5839118407) (lf 132507192107241) (lf 10603905054))) (node (node (node (lf 13745036271623) (lf 16643981379) (lf 13745036271623) (lf 13745036271623)) (lf 4228259887) (lf 120960373522580) (lf 9482761497348356702400)) (node (lf 15944596496389) (lf 846777897163456660) (lf 15101305041) (lf 3547567)) (node (lf 981871590655615122) (lf 139101174472885) (lf 1941739) (lf 85771570872336)) (node (lf 125906229469349) (lf 1794253) (lf 1859795) (lf 1925155))) (node (node (node (lf 92919001391241) (lf 131956428636256) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446959) (lf 68725987057755) (lf 3211535)) (node (lf 10537312389) (lf 106115288719529) (lf 130307497435301) (lf 3342667)) (node (lf 52231030431771) (lf 35738356211759) (lf 132507057627309) (lf 98966247473176)) (node (lf 127005338443943) (lf 15906480325) (lf 16980599003) (lf 136350717116456)))) (node (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 8560118005452542083208) (lf 7583965263) (lf 1153060608667254972)) (node (node (lf 96217938927759) (lf 136355548954736) (lf 96217938927759) (lf 96217938927759)) (lf 106114751733905) (lf 139103053652125) (lf 3408169)) (node (lf 100615985504407) (lf 12685107355) (lf 57731273498665) (lf 3162479)) (node (lf 123705863954577) (lf 1728707) (lf 131407143362735) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 138551351017536) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 1080987069898670284) (lf 17248952545)) (node (lf 7674638256168252850312) (lf 33538661720085) (lf 14966972575) (lf 3359031)) (node (lf 10805780631) (lf 68723839311901) (lf 128108608659625) (lf 3473785)) (node (lf 55528357437477) (lf 6912794631) (lf 132507192074417) (lf 131951999451166))) (node (node (node (lf 22541666164741) (lf 15033172054) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 2040033) (lf 3227907)) (node (lf 86321931657363) (lf 1396149973036613654) (lf 15101206689) (lf 3342663)) (node (lf 1286173) (lf 103915996946589) (lf 1941613) (lf 100065222246416)) (node (lf 810742502202318980) (lf 1794243) (lf 991335) (lf 98967321215016))) (node (node (node (lf 1155085) (lf 15301697636) (lf 1155085) (lf 1155085)) (lf 35737416572945) (lf 53332555702301) (lf 3277079)) (node (lf 1237015) (lf 136901614297257) (lf 1062975421309026468) (lf 3277149)) (node (lf 122606352326807) (lf 1581121) (lf 139104127393965) (lf 13087473688)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 16846119099) (lf 12080144436))))) (node (node (node (node (node (lf 1204357) (lf 126455917625396) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 14027448519) (lf 208915598639164)) (node (node (lf 112710479126669) (lf 15435915366) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 16980353243) (lf 3490073)) (node (lf 30238650343447) (lf 136901614280873) (lf 131407277777063) (lf 3440993)) (node (lf 999887088878043286) (lf 141300197728433) (lf 1957999) (lf 15771828248))) (node (node (node (lf 10000375941) (lf 138550679928886) (lf 10000375941) (lf 10000375941)) (lf 1433773) (lf 7584096337) (lf 17181917422)) (node (lf 927837190414786694) (lf 8855234388183685070992) (lf 53332690001999) (lf 3162411)) (node (lf 819742003801809042) (lf 1548349) (lf 66528037642341) (lf 3408241)) (node (lf 123705863938193) (lf 11953940561512599404548) (lf 62129722499121) (lf 131951865233436))) (node (node (node (lf 11208351879) (lf 15301640259) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 14698569875) (lf 141304224751809)) (node (lf 10403111059) (lf 103916265447589) (lf 1585320401457348688) (lf 3350935)) (node (lf 87421711769747) (lf 106115557187741) (lf 136904835899561) (lf 3375485)) (node (lf 55528894275589) (lf 1477237857751449668) (lf 8892402629997261095088) (lf 12214255651))) (node (node (node (lf 2751668233) (lf 16107044950) (lf 2751668233) (lf 2751668233)) (lf 11745419407) (lf 6376104027) (lf 3326211)) (node (lf 12147925139) (lf 828762948696850582) (lf 1876069) (lf 3490121)) (node (lf 6936696433977169445004) (lf 9298023808194401697964) (lf 68726792429613) (lf 131951059927056)) (node (lf 30239724216359) (lf 7315529805) (lf 712759) (lf 11274993704)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 10920940892388331929608) (lf 14966972615) (lf 141304224768221)) (node (node (lf 112711552966797) (lf 138553901154406) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849681) (lf 16980386013) (lf 3178789)) (node (lf 47832447000599) (lf 136901614182553) (lf 1071984270166999238) (lf 3539297)) (node (lf 88521357631641) (lf 1153027620096835744) (lf 16175194343) (lf 86871887822876))) (node (node (node (lf 13221798021) (lf 123158187999296) (lf 13221798021) (lf 13221798021)) (lf 128655344124076) (lf 132506252353743) (lf 17249050873)) (node (lf 10035389090457605734408) (lf 12550840499) (lf 52232641437727) (lf 3326251)) (node (lf 13745439023113) (lf 68723570860085) (lf 7047258153) (lf 3506545)) (node (lf 123708011454609) (lf 15369543813) (lf 13577312605488510795824) (lf 98966650126366))) (node (node (node (lf 13356032135) (lf 1597547) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488437388) (lf 1810629) (lf 141303956250817)) (node (lf 1220629) (lf 846777897163571348) (lf 15101321437) (lf 3473729)) (node (lf 102815008776339) (lf 139100906021021) (lf 1117024664621449384) (lf 3539325)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 2056419) (lf 15033172003))) (node (node (node (lf 84122371432581) (lf 126458870415456) (lf 84122371432581) (lf 84122371432581)) (lf 1450033) (lf 16846119067) (lf 3482023)) (node (lf 10268876933) (lf 101717107974313) (lf 1603338648727093284) (lf 3244363)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 132507057823917) (lf 86871619387416)) (node (lf 56627600613383) (lf 15906513101) (lf 17249018041) (lf 11275165736)))) (node (node (node (node (lf 4630585349) (lf 12214517814) (lf 4630585349) (lf 4630585349)) (lf 101716705222821) (lf 14966972559) (lf 1153060609606910140)) (node (node (lf 9961593105863934074886) (lf 16644923512) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751766673) (lf 16980353229) (lf 3227943)) (node (lf 87421443301523) (lf 9150449853405299277976) (lf 1071983720075411622) (lf 3539301)) (node (lf 88521357598865) (lf 581699) (lf 16175194287) (lf 100066027552796))) (node (node (node (lf 2617434119) (lf 15772155968) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 123709085556881) (lf 17249018097)) (node (lf 7674566190327676371080) (lf 12550824083) (lf 123710025097375) (lf 3473717)) (node (lf 153933305790472) (lf 68723839311925) (lf 8121032745) (lf 3408249)) (node (lf 319523) (lf 6912860231) (lf 141303419363565) (lf 123155906297886))) (node (node (node (lf 22541666164743) (lf 16644595832) (lf 22541666164743) (lf 22541666164743)) (lf 7449485359) (lf 52232641372183) (lf 3162371)) (node (lf 29139004497941) (lf 1499191) (lf 15101304993) (lf 3178821)) (node (lf 981886983952629915) (lf 106115557073053) (lf 1958123) (lf 86871082516496)) (node (lf 125905424130181) (lf 1695939) (lf 1859763) (lf 16107044899))) (node (node (node (lf 756688309476966532) (lf 136354475212896) (lf 756688309476966532) (lf 756688309476966532)) (lf 35737416605737) (lf 53332555816989) (lf 3457297)) (node (lf 12147990677) (lf 106115288719513) (lf 1062977070778040516) (lf 3359063)) (node (lf 52231030431767) (lf 35738356211743) (lf 139104127590605) (lf 100065759117336)) (node (lf 100616656707719) (lf 13758931085) (lf 16980598971) (lf 138549740404776)))) (node (node (node (node (lf 9463472261) (lf 12214689846) (lf 9463472261) (lf 9463472261)) (lf 8560118009301034123400) (lf 62128917192783) (lf 17249034479)) (node (node (lf 113810124972175) (lf 138554572243056) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607913) (lf 9298167940976811278492) (lf 3424553)) (node (lf 100615582834823) (lf 16845873339) (lf 7584161895) (lf 3211631)) (node (lf 123708011454623) (lf 1859779) (lf 16040714415) (lf 10469687324))) (node (node (node (lf 10134560903) (lf 704579) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 1080987069898670224) (lf 17248952513)) (node (lf 7674638256168252833928) (lf 169328817643556) (lf 1008928926708908190) (lf 3211583)) (node (lf 10268893321) (lf 68723570810925) (lf 136905372803303) (lf 3506553)) (node (lf 29139809902597) (lf 98531217821735768159698950) (lf 141303419363537) (lf 136350046027806))) (node (node (node (lf 1677795333) (lf 15301640278) (lf 1677795333) (lf 1677795333)) (lf 7449468943) (lf 1843353) (lf 3252619)) (node (lf 99516071190675) (lf 101717107957927) (lf 17248821409) (lf 3375433)) (node (lf 51131384569877) (lf 139100905971885) (lf 68727060930661) (lf 105562780467216)) (node (lf 1026919682631073957) (lf 1053962173398220994) (lf 991319) (lf 100066832859176))) (node (node (node (lf 86321394720901) (lf 15772450916) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446953) (lf 68725987057693) (lf 3375385)) (node (lf 17044108140563) (lf 136901614297241) (lf 1062977070777794724) (lf 3211615)) (node (lf 122606352326799) (lf 175926223028284) (lf 9298240007368016167116) (lf 10201251864)) (node (lf 127005875298439) (lf 1695823) (lf 2072701) (lf 13087703092))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ea2451c37706fd 0xc9c19a861b0936 0x1a0c39d8706914b 0x22a615682e4914f) (w 0x22ae07981d305a9 0x1c9c388c74b0e21 0x19cc37b845a915b 0x12a4457c1370cfe)) (q (w 0x2461fb80909163 0xb3a459c4a908b5 0x1d4437b48b58606 0x116c36fc6df116f) (w 0x19fc3a886bc9173 0x22ee3a587488d7b 0x22fe30188bd8e0a 0x17400148c18992))) (q (q (w 0x9ac05348c380ae 0x231e2eb8510918b 0x5a40b8831d02b5 0x232e2f986149193) (w 0xb02466c8bb0e4d 0xacc0ac48cf81ae 0x42445948d1856a 0x20ec18787e091a7)) (q (w 0x235e31788ca91ab 0x20ba46cc80d101e 0x20f246dc6470c8a 0x194646d88790ca2) (w 0x236e2f986350c31 0x235246ec74b0d95 0x18bc41e430d861a 0x1d1437648df8c76)))) (q (q (q (w 0x19d61e7867511c3 0x235418683090fe9 0x23562f98618861b 0x1c0a471c35511b5) (w 0x1cec35a48e58ea2 0x228431a883a8d6b 0x163c31348e791be 0x1bda475c5f311d3)) (q (w 0x7e428948e591ca 0x1c2e386870a91db 0x23c626588ef8da2 0x612479c8dd0d65) (w 0x1d2c38241858332 0x23de2f9861691eb 0x8ba47cc63311a9 0x3c43ca48fb839a))) (q (q (w 0x23fe148822e91fb 0x2406239855d0c35 0x1bca481c56b0c39 0x8941e786ad0e02) (w 0x39c15882ce920b 0x24260738010920f 0xe42485c3550c31 0x19a4357490d8332)) (q (w 0xad417246af844a 0x24461b08618921f 0x1aca47ec0eb11f9 0x215c00849138e96) (w 0x245638686b890af 0xe0a48bc1f305d1 0x18bc2f8491991e6 0x247618385f09237))))) (q (q (q (q (w 0x247e42e81ad1059 0x1ce6366873b0e71 0x11c2490c5d905cd 0x1ab411249238bea) (w 0x199611886650d5b 0x87a492c48f11f1 0x1254488492783f6 0x111c0a684709253)) (q (w 0x111e12385c4829b 0xb04495c6b50e99 0x11fc1a08607125b 0x1cec3a6492f81ae) (w 0x242607c89089263 0x70413f89190589 0x24d627c885e9267 0xdfc46ec8dd0e91))) (q (q (w 0x1acc3a5869c926f 0x9fc29582bf0412 0x24ac15f49398382 0x1a7c39d86cc9277) (w 0x24fe2f38776927b 0x1c1c4a0c73b0dc5 0x132c4a2c3cb1287 0x25262f98624928f)) (q (w 0x1d4a4a5c5ef0c55 0x1ccc32e494d80ca 0x160a4a7c0030d52 0x254627b84fb048e) (w 0x1a7a4a9c35f045d 0x255e39489558e76 0x254a4acc47308a9 0x15743024953869a)))) (q (q (q (w 0x19ac3a4860692b7 0x257e45e860692bb 0x23ec1684961899a 0x258e1d7895091f7) (w 0x14d425488b9078d 0x4843b980fd0ede 0x259621381f9121e 0x18124b3c337057d)) (q (w 0x24fa4b4c66b0e92 0x258c1d0801112ca 0x13c1d9839b12a2 0x1e243c3850b0a12) (w 0x25ae15682d092cb 0x6e40e087751212 0x1ca4336869f0412 0x7e43b9827f0b66))) (q (q (w 0x1e0c2af8529127e 0x1de43c4842712ca 0x18bc31d86370f1a 0xf44207894b0be2) (w 0x7941cd877f0786 0x25962868509009e 0x8ba4b6c2af045d 0x199a1a7c34f06c6)) (q (w 0xac406646678cd2 0x25be07180108cd3 0x8224b8c2b30bb5 0x8ba4b9c52b0382) (w 0x23d435949758566 0x133247ac2c1099a 0x25e63018977917a 0x25ee40d855f1045)))))) (q (q (q (q (q (w 0xdfa49bc9370c0d 0x109c266497d91e6 0x101c2ba83de92ff 0x26061cd85cb0b8a) (w 0x18aa4c1c95f0991 0x26161cd83c3081e 0x157c49a4987809e 0x179c3fc49358aba)) (q (w 0x262e2f388109313 0x8ba4c3c50d130d 0x2374302498d8bf6 0x264619b8383131f) (w 0x1b9a458c1091161 0x265635189938e1a 0x14d4213820f0796 0x19c4344499784fe))) (q (q (w 0xe424ccc1390d13 0x10b4265499b8326 0x197c32e8002933b 0x2686130838a933f) (w 0x17142e583ef0b09 0x269603389969347 0x269e3f588311102 0x4da4d4c149030d)) (q (w 0x3f409949ab80c2 0x7f44ba82e4935b 0x26be15682cc92eb 0x42352c6710d49) (w 0xb3c45589b18562 0x26d60fa822e9367 0xf2a4dbc55f0fe5 0x19c4dcc4270a6a)))) (q (q (q (w 0x26f60a4816c9377 0x8924dfc6710d75 0xbcc4b5494f929e 0x270e4a184cc9383) (w 0x19c3fd89971015 0x271621383c6932f 0xf22354c6a90449 0x14bc44049c780ce)) (q (w 0x19c4dc83c91393 0x1bbe37783ce9397 0x8ba4e6c345045d 0x26cc4e7c35d0696) (w 0x74c4d849b3860e 0x23ea4d8c2d5059e 0x23ee2ad85d3063e 0x274621380670fe5))) (q (q (w 0x1c24395c72d0e55 0x13344eac5b313a7 0x2766317888493af 0x276e3178637113d) (w 0x11c24eec5f712e1 0x277e2fc84bb0296 0x2786359874b0d01 0x25ca4f1c7110dc1)) (q (w 0x1a9410649e584fe 0x19c29a89b90dd2 0x1a724f3c7e11072 0x19c439849e98e22) (w 0xb3a338c6d30b66 0x90c16749eb805a 0x27be39686e493db 0x32c15c49f18d0a))))) (q (q (q (q (w 0x27ce4f881388197 0x1f7a4fac07f02e1 0x26ba4fbc811134a 0x18c3ac49f985e6) (w 0x27cc4dc49fb80ce 0x197446149f380ce 0xbcc454465d8cbe 0x230e2bc84f88cbf)) (q (w 0xa35ec6bd026d 0xe0a32bc6590cae 0xb44b746598d96 0xbcc4e789f9059e) (w 0x1a74104496f855a 0x27fe06485da93fb 0x1a14500c72d0d41 0x281607e845a9407))) (q (q (w 0xb400880c5121d 0xab417989f9059e 0x26362ad898c940f 0x28262fc84bb0c59) (w 0x8024b7c1fd12dd 0x42c09b49b39366 0x70427d88309417 0x1cec3414a0d8372)) (q (w 0x4cc508c6cd141f 0x28562f986269427 0x285e41682f9102d 0xf0a50cc1090f61) (w 0x27841614a1b8736 0x287e02f8138943b 0x1fec41881c113cd 0x103c4a449e78fc2)))) (q (q (q (w 0x2886286804f1436 0x20b443389a50fcd 0x289621388669447 0x289e33586b30581) (w 0x18bc5104a298e0a 0x115401280109443 0xb4411085d90562 0x24244d881cd047a)) (q (w 0x74c22280109457 0x25b448482d10bb6 0xf6c4d9849f1456 0x23ec1e183d107b2) (w 0x7e40fa83071362 0x13c484850b0a12 0xc7c316496d8736 0x179c3ef49b1845e))) (q (q (w 0x103c286894a9367 0x252e027839b0786 0x288a515c3af09f5 0x17c431d86370bce) (w 0x14240f283b31296 0x1304510896d12ca 0xecc31d89f69297 0x28b431b8822945b)) (q (w 0x25940f2894b130e 0x7f42608a2112da 0x28b650881369297 0x24f41034a2f8706) (w 0x28c60338136840f 0xf0c1ed840f1361 0xab44e082cf0486 0x25b44a5820105e6))))))) (q (q (q (q (q (q (w 0x13c260839b1212 0xdaa1edca210a1a 0x25e2484c24b063e 0x36409c494b88fe) (w 0x704297820c92db 0x26c60278a1a92f3 0xafc30281b91269 0x28ce0a3816a926b)) (q (w 0x258c141897b1321 0x51c0c880110eba 0x2084413818d0316 0x25ee07e88219046) (w 0x1d740318283145d 0x4a406381890322 0x234c3d8897b1042 0x209c19b83b30736))) (q (q (w 0x2ea094c823102e 0x1ec44c68191010a 0xa0c254862d0eba 0x1c0c1c184cb04de) (w 0x4a437b86730d92 0x109c40b8827066e 0x11fc47a41299046 0x7d4094879701ae)) (q (w 0x101c207842713ee 0x7941d983d10826 0x142c2868509009e 0x209c40883371046) (w 0x259431d86371362 0x24d443341299442 0x19ac35987490bce 0x1ace19b837f0d96)))) (q (q (q (w 0x1c1426685e71449 0x1b2630387490cd6 0x7d437986651319 0x1f344318a23079e) (w 0x11ec23a85e7107e 0xdd41b8862d0d92 0x7941d986370d66 0x2594285850d0a12)) (q (w 0x26c420783ff066e 0x245416046658252 0x1b2609986b38d0e 0x179c435482181fa) (w 0x19960948a210cca 0x199447ac5e71059 0x132a094c63b0252 0x4da332c45b11ca))) (q (q (w 0x19c4dd88e593e2 0x24d6497879e922b 0x4248ac0fd1229 0xf0c1e88963121e) (w 0xecc1cd85ef13ce 0x20e448a8637106e 0x13c0f283b30c6e 0x28844b2850b0a12)) (q (w 0x7e431d87e107b6 0x26944ed43c38252 0x25941e181e50766 0x288409481f90fee) (w 0x25ee38284ca922b 0x20844d2c5d305c9 0xf0c48a83370bde 0x1fca410c9650252))))) (q (q (q (q (w 0x272c4d383c70a52 0x5bc3c749cb86fa 0x9141218121018e 0x279e1d784f90022) (w 0x234c22d84c31396 0x9bc2e38a23131a 0x1bdc36686e50706 0x1a14339866d0cde)) (q (w 0xecc1cd867f0d06 0x11541d080fd06fa 0x1992336c5d108e6 0xe6c4f384a913a2) (w 0x26da337c0fd0766 0x263433789a700ce 0x11542ae83b31446 0x19b409b86370ba2))) (q (q (w 0x181c30284730aba 0x1eb2336c0fd06fa 0x18dc511466f80ce 0x19be1be866f11a6) (w 0xebc31b89d11395 0x18dc4e846838742 0x1a0c22a8473099a 0x4dc33781210022)) (q (w 0x1bdc34086e10e0a 0x1d1c3a486730cd6 0xecc1cd80fd0cda 0x2692335c5d1066e) (w 0x2084067866b0bde 0x13c0f289b1080e 0x7e4285850d0a12 0x24544b2812903fa)))) (q (q (q (w 0x19c4bc466b8786 0x269434089ac8cdb 0x181c3a485ef0e96 0x18b433580d708fe) (w 0x4a44b2840f0a1a 0x176a335c915066e 0x332337c445056a 0x265a339c0e5028e)) (q (w 0xdf433587dd0c6e 0xf6c4b283b303ca 0xf0c31d87fa8cd7 0x20021e1c3db0cd6) (w 0xf0c0fc81291312 0x1434207862b07b6 0xf0e4cc870e8253 0x4a450d43db819e))) (q (q (w 0x179c4004129809e 0x4a623081288cd7 0x26e2341c8ef0999 0x3f40a246e58dbe) (w 0x2d41f8843c8def 0x25f415f43f1817a 0x1d2e2af86028e93 0x208619183210bb5)) (q (w 0x24562b1833f0c09 0x12c41e788e10dfd 0xc7618e83668963 0x29a1b3c5fb0c59) (w 0x9f41c140a784ce 0x23861a087988dff 0x27324b2c3371271 0x90c1b5497d86a2)))))) (q (q (q (q (q (w 0x25bc4e08a0706ce 0x18ec286804f0736 0xda4114836e92df 0xdbe2f3885c86d3) (w 0xbcc2f849899032 0x26661fa84f8932f 0x21b24d2c957041d 0x25bc401896512a2)) (q (w 0x142c2848135019e 0xf44317887910e6 0x1a843968685081e 0x1c3437383c90742) (w 0x83c2f388190d46 0x18ec417827f00ce 0x217431b88750a6a 0x7941d984610f02))) (q (q (w 0x142e4c386390252 0x197c40183370705 0x179c40c850b01fa 0x83c34f873b0d9a) (w 0x79442e80670a6a 0x21d413f862f10f2 0x1e0431d882f0c6e 0x4a44c3863908c2)) (q (w 0x284c1c1450b9362 0x1a8619e83828d3f 0x142c3f481f91311 0x142e09489870c72) (w 0x1d3c36a86bb0585 0x172c1f785c48d77 0x1b9e13380aa8b8b 0x83c4b7ca030271)))) (q (q (q (w 0x83a4c3c0670a6a 0x26c629a89a780ce 0xe441c6828b12f9 0x272e0518188936f) (w 0x14ec4e6c4e30a25 0x1c002812493a3 0xac4156812693cf 0x78c0f08243059e)) (q (w 0x166c117412793ce 0x99411e82a693e3 0x1c4a4fbc391071a 0x27ac4fc49319262) (w 0xd5c11749eb855a 0x12e43144a07868e 0xabc0f082cc9427 0x13c1734a218452))) (q (q (w 0xb442b4a23809a 0xab416789af018a 0x28d61228170944b 0x1ca251bc4e30a21) (w 0x281c1c64a398e76 0xb4251dc391051a 0x1cec3894a3d81e2 0x1cee2af86048e27)) (q (w 0xb8a51fc3b30a2d 0x182a520c6270a0e 0x28e4371460b9262 0x10ac1e685b30dc7) (w 0x9841c8493180ca 0x290e0fe82e29473 0x1872522c1490649 0x15ac30b4a47891e))))) (q (q (q (q (w 0x292e1dc88669493 0x16ca526c0430a25 0x189a466c603119a 0x294628b8a4f8b9e) (w 0xf32529c5d70599 0x9943134a558856 0x199e333800294af 0xf3252cc24109f9)) (q (w 0xa344be4a5b80ca 0x28e651c82e294bb 0x62a52fc1ff05cd 0x8b41b54a61813a) (w 0x29960ed82d094c7 0x189c533c26905c5 0x1b8c1e54a698be6 0x27b64f682d08dc7))) (q (q (w 0x4ae00380050255 0x1d9a535c5870c59 0x263a536c27f04fa 0x1b543694a6f8abe) (w 0xba4133818a8da7 0x29ce21585b294e3 0xa9253ac02902e1 0x29a44a94a778476)) (q (w 0x26343134a79855a 0x222c140876494f7 0x29fe02582e294fb 0x8ba540c42b0ea5) (w 0x2852541c3590692 0x189a542ca8304ca 0x138c2874a878ba6 0x18a42cb898c9513)))) (q (q (q (w 0x4741724a8b8c56 0x29741c64a8d855a 0x173c27e4a5d8722 0x2a464c68628951f) (w 0x2312549c3550719 0xac04848c58832 0x1b9e02386e68123 0x1682053c047014d)) (q (w 0xe7c27245a18aae 0xec61cc83b089cb 0x16022bfc5550afd 0x15542c145818aaa) (w 0x16162aa85848b07 0x2422065c3210195 0xbb445446118c22 0x2a361788a8c9213))) (q (q (w 0x7c22b4c5510ad1 0xe541d341f1836e 0xefe1cb83be874f 0x7222c6c5530b19) (w 0x6d40e541c9836a 0x27ae17989ea8397 0xe32115c22b1301 0xa0449849818336)) (q (w 0xe1e1c38a849263 0xa331c6630005 0x1984001465b8cb6 0x198635382248007) (w 0xf3a112c6ab0449 0x1bb41e746a78dd6 0x1bae37883ce8d57 0xf3a376c6f3079d)))))))) (q (q (q (q (q (q (q (w 0x1d4434643cf8dea 0x19de39686768d1b 0x1a2a343c70d0d0d 0x1b5433c468b8daa) (w 0x1b563a1871c8cf3 0x1a9a330c7430cc1 0x1d1432d46a78e86 0x1aae3a286aa8cb7)) (q (w 0x1a5a348c7330d21 0x1ccc36c46978e66 0xe39080028db3 0x1baa112c7210449) (w 0x1c0433146eb8e42 0x1bb638086ec8cc7 0x1a6a362c6c70d89 0xf5c008469b8d8e))) (q (q (w 0xe761ce801087af 0x421ccc3990021 0x213c00846c78f96 0xe6e1cd80108de3) (w 0x421cfc39f0021 0xf7400843d387a6 0x1bce3f2801087bb 0x4237ac8490021)) (q (w 0x216c00847019056 0x1c7642980108e1b 0x42390c8410021 0x2134008472d902a) (w 0x1d0e3be80108e67 0x423a2c8450021 0x1e7400847518ffe 0x3e00783de8023)))) (q (q (q (w 0xf7a004c00907bd 0x25d4174400d801a 0x1df629a893087bf 0xafa3cec1c10585) (w 0xcdc3d547cb8382 0x244c3e547e5866a 0x3400788568fff 0x13b240ac8970012)) (q (w 0x4641cc482b8e22 0x46442b4841823e 0x26fc15f4845823e 0x157c49d86049093) (w 0x92c30c484d8382 0xb3a429c581109f 0x174c2fd89ed06d6 0x216e39c837e86d7))) (q (q (w 0x24c6141855f14e5 0x1bb249dc5f30c51 0x1e524bac4af095a 0x1852539c337067a) (w 0x1504463485390a6 0x22ec39d4a858b1e 0x16ca54bc727152b 0x184216821112ae)) (q (w 0x126c30e40618502 0xe1e1c383909533 0x186254dc919057d 0xe1c1c64a9d8936) (w 0x2a7e01682cc870f 0xe0a510ca21055e 0xf32550c27f14de 0x270c1e64aa3884e))))) (q (q (q (q (w 0x13a435282109387 0x25fc4e189d70e1e 0x2a96213806704fe 0xfe4553c2470b01) (w 0x7a40f7894e9553 0xb412381e0929f 0x18642e982cd059e 0x288416742cd8c3a)) (q (w 0xa2c1174a21855e 0x10941e74aab852e 0x24042d9441f883e 0x12942644901899a) (w 0x4dc16c820e955b 0x2abe13f838285b3 0x8260db81b50411 0x1da2558c6890e61))) (q (q (w 0xb62559c8971556 0x19f216cc6a50d12 0x1e5a08ac1150006 0x199a33ec75d034a) (w 0x14ac4414ab58216 0x161c2d84ab78a66 0x215c04c818a9573 0xe001867a9577)) (q (w 0x19ee08080d10265 0xdd416c865d0d51 0xe0c19c838106e2 0x19ec35282090da6) (w 0xfe430c465d8d12 0xfe42438814957b 0x2afe2f988f70c32 0x1c02560c0d10cc5)))) (q (q (q (w 0x2b0e004800d001e 0xf3410884e90b65 0x24ea562c067084e 0x13b43e84ac78c6a) (w 0x33c4ac4ac9836a 0x4dc06a8ab49597 0x13aa33dc1390cf6 0xe5442388590abe)) (q (w 0x1544302889890b3 0xfdc01583b0956b 0xae07b817108aa 0x275a566c1b909d9) (w 0x18d447b4acf884e 0xb4c156831495a3 0x18c449d4ad385aa 0x2b5e0dc820c95ab))) (q (q (w 0x2b6615682ed059d 0x18b256dc0670271 0xd445454add8be6 0x2b7e31f82ed0716) (w 0x832570c5510c05 0x1832571c1b7036a 0xcb43034ae5846a 0x2b8e0338ae295cf)) (q (w 0x2b62001c00301b5 0x1a243a040db86aa 0x2bae2cb8a1495d3 0x2bb616985d30c31) (w 0xfac2754aef86aa 0x2ba657485ea95e3 0x28c2579c58f0c55 0x157430a4af58d12)))))) (q (q (q (q (q (w 0x19c1e54af78be6 0x2bee2a884ec95f3 0x8d62b382350c09 0xa2b3c41b0795) (w 0xdcc1bf4afd8186 0x7f41754aff865a 0x282e02b8a0a9603 0x1bd2581c0190419)) (q (w 0x2c16004800f001a 0x132a572c23715c9 0x1741084b078836 0x19c1084b098386) (w 0x2bf20dec1bd1617 0x83c09b8139006e 0x2ba409942098412 0x4e45018210961b))) (q (q (w 0x2c464c9873e961f 0x56a589c58f0a29 0x1ce42f54b158326 0x1a9410447398706) (w 0x2c241044b178d12 0x2b0a58cc6890d4a 0x15cc47b4ac3906e 0x10cc05d457386be)) (q (w 0x18c446a4b1b813e 0x2c7e0f282ea963b 0x1324590c8a7026d 0x118a591c4a101fa) (w 0x2c9e2608b25825a 0x1ab2594c5dd10c1 0x1442595c27104ee 0x205a596c59303fa)))) (q (q (q (w 0x18c42b94b2f8bc2 0x2b7c14c8a8a8ae7 0x343904adf8c7e 0x2cc6432800f0012) (w 0x132c4a1c9430799 0x1b0e361837a9667 0x1a24352865d0411 0x13344e1870f074a)) (q (w 0x173c316420980ce 0x25164a284cc8cbb 0xdfa59ac5970c4d 0x4e259bca0f0d9a) (w 0x18fc5454b399422 0x1a144f783cc9677 0xa641468a7a967b 0x27a41064b3f8c7e))) (q (q (w 0x2b624f4c1ed09de 0x20525a0c35301ee 0x7b41064b43892e 0xb7635e82dc968b) (w 0x2da35eca010421 0x27c219849f0322 0x27ac0f0443387b2 0x14525a3c2f3135e)) (q (w 0xe841e44b498b26 0x280456b89c09697 0x2d3623f898295af 0x163c31285cf0a21) (w 0x143a5a7c53f0c6e 0x163c09486250b9e 0x2d3e31b853f169e 0x24de23f833d126d))))) (q (q (q (q (w 0x23da4c7c98f06fd 0x14d44e44b518c5e 0x2d4e50181369393 0x79407e8b55841e) (w 0x2d5e15682e31152 0x2b125acc55f0b65 0x1b3c4aa89410e56 0xb641c04ac58d9a)) (q (w 0x9fc265870f0da6 0x2d76208862c96b7 0x13225afc19b136d 0xa341174b6188fe) (w 0x2d961c58b638532 0x4e45b3c8a70995 0x250e4a184c496d3 0x2dae07b80f90021))) (q (q (w 0x1c72550c33d1541 0x2db6449800f001a 0x2daa4fec82b13f9 0x9a41004b6b81ce) (w 0x13925b7c5130a1e 0x2a7c16744e58ab2 0x2af655e8b50953f 0x10842328675012d)) (q (w 0xf2c25f84290836 0x14540bc83b3081e 0x21845a7858f0942 0x79c0f5868d13de) (w 0x19fc34281e503da 0x41c1bb813705ba 0x218c41f84c10f6a 0xa3c53d409780ce)))) (q (q (q (w 0x11fc58b41798536 0x132c10483a50e1e 0x7b629780671666 0x10a40f68a1510d5) (w 0x171413781790ec2 0x128425e84bb1662 0x20fc15d8b4f0b1e 0x265c40b809710c6)) (q (w 0x25e416852f0c6e 0x265c0bcc5e5102d 0x232a0f6cb270c6e 0x2182104c571092e) (w 0x2c9c42f809703da 0x16cc16c8730812f 0x21ac5ab855f102e 0x18aa0f6c62f0bde))) (q (q (w 0xb6425087311572 0x7b44cb881716b6 0x109c13f8ac50702 0x20b4593809710ce) (w 0x25e42f852f00ce 0x1cc45ab82d9102d 0x2b142af83810b66 0x219c435842704fe)) (q (w 0x19c31b862f0bda 0x1a2c0b041ed8a5e 0x24dc067874f02ea 0xcf41b586071306) (w 0x49c172416188fe 0x49e17982ad1382 0x11343cf81610bb5 0x20b43da812701ee))))))) (q (q (q (q (q (q (w 0x49e17982ad10d6 0x1c8434280f915ad 0x48c09081e5026e 0x49c17282e301fa) (w 0x81409682ad05e6 0x2c9c42f852f00ce 0x5862f28860824f 0x5e20bac3a113d1)) (q (w 0x14fc43084e5024e 0x2d1a093c097164e 0x189a16cc2f314f2 0x2cd44a98b510b6a) (w 0x7b443281270be6 0x2c9c42f882d012e 0x16cc58c8730824f 0x109c033855f1542))) (q (q (w 0x21aa16ec52f04fe 0xe0c19382dd11aa 0x9fc5528ac508e6 0x25c0f6812710ce) (w 0x20b441f8b270576 0xb3a04bc85f0a5e 0x27e2093c0f7139e 0x29e416c8617048e)) (q (w 0x7b6179862f0be6 0x25c16cc3050be1 0x2c8c48442dd964e 0x2d043cf847f15be) (w 0x1152232c09700ce 0xb542ec81b902ea 0x1e7c1a980f7059e 0x260a0bac47308fe)))) (q (q (q (w 0xc9c1a88b3b0942 0x41c3da43518716 0x16f62de8b3e820f 0x5d4327830506a2) (w 0x146429f886100ce 0x28845b24175860a 0x11940ba881686a3 0x25c327885f05ba)) (q (w 0xd541a84175964e 0x814327817510d6 0x2c9c04b830510ca 0x2d044a5879e82eb) (w 0x5d4433855f084e 0xb3216ec09710be 0x191c1aa80db08a2 0xc1410282dd10d6))) (q (q (w 0x25a16ecb27012e 0x1d821a8cb270c76 0x6e40158061034a 0x3dc16782d50bb2) (w 0x11cc23f879f06a6 0x14ac5938097060a 0x217c0ba88670abe 0x2d7c08381368057)) (q (w 0xa0438787610d12 0x19c0158acf12fe 0x2c9c04b830510ca 0x157c16e88170a56) (w 0xd4442f817510ce 0x282c36e83be8057 0x2cc4344867b07fe 0x121c4a2870f0f3e))))) (q (q (q (q (w 0x25fc280849b092e 0x8142a58067084e 0x219c295883f0f9a 0xb342f8847310be) (w 0xac435864706aa 0xc140ba82dd102e 0xae1028b27012e 0x25e1d1856509d5)) (q (w 0x132a0bac3f50761 0x7cc17142dd8956 0x1196285851086a3 0xcdc302450b8a1e) (w 0x1342078a1a8acb 0x17b6063815a8b8b 0x132a33ac70b0e7d 0x13d422a467b8852))) (q (q (w 0x1a3632486148d17 0x16c249bc56b0c29 0x163c59f494b8e56 0x29360208a4c93d3) (w 0x2a0c1c585b915a1 0xe1a2dcca150b2e 0x143410143878c6a 0x2852286c04f04d2)) (q (w 0x10b42d94a7b8c6a 0x16c44e984cc9543 0x243631f890c954b 0x7824bbc9770c19) (w 0x186a55cc2d113da 0x76427c4ac58af2 0x14fc2f84acf8ade 0x143c094851095af)))) (q (q (q (w 0x2c5e25484ca8253 0x17c258cc4e309f1 0x2c9e31b8b238a8a 0x2cfe074806f0289) (w 0x2d1e29d84e309ed 0x7fc4e84b4f8aba 0xab453f865e96af 0x2d7e3218b2296b7)) (q (w 0x17cc3178a790c31 0x2dc61dc845a96cb 0x7f42cd8a8705c5 0x2dd6025820296e7) (w 0xba245fc55f117d 0x2aac4cd4b7783ca 0x126c46d4b79868e 0x12c3794b7b86b6))) (q (q (w 0x2df617282e3018a 0x2dfe29d84e30251 0xe2a5c0c53b0be1 0x2aac1c94b838482) (w 0x2de44c04393834a 0x18ac1328a069303 0x2de64cd8193071a 0x2e160cd8aab0711)) (q (w 0x29525c3c63b0c51 0x146c2764a5580c6 0x5f40c181689713 0x25fc45e860c8307) (w 0xe0a5c5c47b0ac2 0x176a572c33b15ca 0xcdc4264b8d89c6 0x2e4606b8132971f)))))) (q (q (q (q (q (w 0x18aa5c9c5e7107d 0x10ec2704b958b2e 0x18962c78624972f 0xf225ccc08b1191) (w 0x12d43154b9b9622 0xf225cfc595173b 0x2e861ca83970a6e 0x18725d1c24703b9)) (q (w 0x166428b4ba586b6 0x2ea61ad8618974f 0x14dc5d08b110bd5 0x12e43154b1180ce) (w 0x165425e862a9743 0x2eb624d861a9757 0xb3a5d7c9bf0e2d 0x18bc49d4bb1860a))) (q (q (w 0x2ed60d484e09767 0x13e25dbc1fb0a25 0x15ec0ee4bb98ad6 0xf1c4f188589777) (w 0xe541cb88470a52 0x2ef616384f890b3 0xb025dfc063026d 0x15745d64bc1866a)) (q (w 0x2f1624884e09787 0x160a5e3c4b909c1 0x138c27d4bc9849a 0x242e325890a9797) (w 0x2f3625985f908e1 0x2f3e141842b0b61 0x204a5e8c24b0b05 0x9fc2d848139726)))) (q (q (q (w 0x10e404380be9727 0x2f563188aea97a7 0xdfa5ebc5df10a9 0x124447c4bd9866a) (w 0x1926324890297b7 0x17cc2b586310c29 0x2f5e2308bd697bb 0x20fa5efc6430be1)) (q (w 0x18cc4654bd797ae 0x7e41734be1891e 0x23de5c188f697c7 0x7c25c1c53f17bd) (w 0x9140ee4be58d2e 0xbbc0ea896a97cf 0x2f5c588877a92d7 0x2fa622984fa9623))) (q (q (w 0x21ea5f5c33706fd 0x23fa5f6c85f0bc6 0xa2410f48ff850a 0xbc0ee4bef83ea) (w 0x13e45f8c4f70486 0x15ac48186150b9e 0x138c4764bf38c86 0xbcc07b82d097eb)) (q (w 0x14c42f54bf7855a 0x34007874297f3 0x19a25fdc7870012 0x2db2334c44501ce) (w 0x2925b6c8930012 0xbdc1748045023a 0x3b44f640a5814e 0x2ffe2bd84fc97fb))))) (q (q (q (q (w 0x16825fac53d17e9 0x28e2600c26b0832 0x6d44b34c038ba6 0x11fc19e898292cf) (w 0x301e1d9845a980b 0x4ca604c0f90d8d 0xbcc5ad4b37966e 0x30260628c091817)) (q (w 0x8bc064831f12e1 0x76c27181fd0d8e 0x1f443e98b5b05c6 0x2804106852f0a4a) (w 0x6dc03381370d0a 0xb3c4f681b50faa 0x302417989c1055a 0xab417140c981fa))) (q (q (w 0x13944ff4b5b85e6 0x7cc0fc86c711f6 0x25ac0e98b5b0096 0x270416780c90f86) (w 0x32615682f31812 0x1b1e03383b91161 0x197a47dc4271289 0x11843b840c98192)) (q (w 0x13b2064c0c913ff 0x177c3e64b5b8abe 0x2b22064c0c90fb2 0x28da604c7110aba) (w 0xbc44544a3783fa 0x1f1c2f387cc981b 0x2b8c3e140c98192 0x304631b85f0981f)))) (q (q (q (w 0x18e42f84c138a92 0xb6631d82d88c73 0x2d2260ac47f0999 0x157c5644b4983ea) (w 0x104450d4ac98fa2 0x1f1260cc511182f 0x23b260dc0c912ce 0x14bc3e84c1d9832)) (q (w 0x14943e9858f16fe 0x14d43eb845d0f9e 0x150c6074ae395c6 0x142a607c5e30fa6) (w 0xacc1714c1f8b1e 0xfec12685809843 0x186424d87909847 0x2d1a3c8c327066a))) (q (q (w 0x174422a4c25889e 0x3243c887c4984f 0x30a61598a448f23 0x18d45688b731505) (w 0x9042c04c2b8faa 0x17c41c58abd0a76 0x17cc4758a831856 0x18ec17c8b730faa)) (q (w 0x179c3e385df0fb2 0x27fa3eac5e30fa6 0x2b2438b86a5181e 0x1f4c2f885190a76) (w 0x179c3e382f90bc6 0x1f6c2ef87d90c76 0x2b5c3eb47d58faa 0x1f1c17c863b0faa))))))))) (q (q (q (q (q (q (q (q (w 0x1f642f187d30bce 0x18dc56b47d58bbe 0x1a746048b5093ff 0x25944f283270fb6) (w 0x150c3e887c31272 0x1f140db85190a76 0x1f5c3ea87c90192 0x1f4c2ef87d913fe)) (q (w 0x26fc60d41b78bc6 0x1f5c3e8873b0e9e 0xcdc2f187d313fe 0x6dc2f8862f0fb6) (w 0x3243e285df0fb2 0x286a3e8c7d50f92 0x2fd41748939809a 0x16642f387c703f2))) (q (q (w 0x178c3e987d116fe 0x1f640db86390f9e 0x246460d46398bbe 0xcdc31c87c304fe) (w 0x6dc2f8862f0fb6 0x3243e289ff0fae 0x177c3ec85e30fa6 0x2b8a0dbc7d50f92)) (q (w 0x1f144b386b71402 0x1f0c17f87710192 0x179c3e381b705fa 0x1f543e485df0fb2) (w 0x1f140da8a9a8c73 0xbf43e1827f0192 0x1f242f387c7036e 0x1e442ef87d90faa)))) (q (q (q (w 0x18e43ed85f30c5e 0x177c3ec87d50f92 0x163c527850a8193 0x3243eb86370a7e) (w 0x177c3ec85e30fa6 0x6d629f8c1e8193 0x6de50086b7057d 0x29aa31cc59b146d)) (q (w 0x3243e647718942 0x1dee5eb877a8193 0x23aa3c8c3fb1791 0x15045f747c38c62) (w 0x1f1e2a08b488f8b 0xdaa3e4c5291261 0x17cc55e436b8be6 0x1f3e1768a5c8f9b))) (q (q (w 0x29723e8c2f316c9 0xf4421947d38c7e 0x16e631f85b88867 0x1e603c800500f5) (w 0x1ee15482270555 0xaa622083d1087d 0x2fca155c62f0f99 0x354560443f8a8a)) (q (w 0x174434544418192 0x126c30c861d15da 0x5d2345c0f706c2 0x18742e88455005e) (w 0x3dc1b0891115da 0x19c4a647cd8936 0x1f5e61181708fab 0x71c16147d98c3a))))) (q (q (q (q (w 0x7bc02b820c8fb7 0x23ae31e8b9683df 0x2f7a488c2fd0be1 0xfd430e49198a92) (w 0x20cc2f1882c9263 0x23d4408494d8a7e 0x190c4a6899711eb 0x25962a48910929b)) (q (w 0x259e1618baf09dd 0x2976213855f12ed 0x177c54dc5e31119 0x2b0643f8b04957b) (w 0x562564c5f30bb5 0x6360c5818d031e 0x1e92571c25b0b19 0x223a576c79f0bc6))) (q (q (w 0x178c4444b058bc6 0x14525a4c8651113 0x187c2ed4b658b36 0x2cbe2ef8b2e972f) (w 0x21a25d7c59b0c59 0x2cbc4128bc98bce 0x2f7e2ef887697af 0x179c40c4bef90ba)) (q (w 0x182e3058b8897e7 0x30263cf8b4d10d5 0x145c4f8c55713e1 0x25263178948981f) (w 0x306e21a849309c1 0x307e129825b0b61 0xbd4615c1f905c5 0x30be319893a985b)))) (q (q (q (w 0x4da2eac5d508a9 0xf942644c318212 0x3244a74c338996 0x195e0648656929f) (w 0x199a32dc0c90cb5 0x3244cf46678192 0x198e0648662933f 0x1aba356c0c90d59)) (q (w 0x32435446af8192 0x198606486608d53 0x452112c0c90449 0x32448241158192) (w 0x2cae0648b2a920b 0x2bf2001c0c90005 0x11a425f40c98192 0x30d620d890495fb))) (q (q (w 0x21a461bc4610efd 0x30ee23087889873 0x215a4b2c64312c9 0x1bf206ec0dd01d2) (w 0x198c35646eb8dd6 0x7e429e85108dfb 0x7043f34c3d89c6 0x109c44e4c3f90be)) (q (w 0x72433186929883 0x31164a488269887 0x1d12623c4270b61 0x21cc0078009001a) (w 0x312e33383ce9893 0xdfc1c183711655 0x313e0d2838e989b 0x1e221f9c3f31261)))))) (q (q (q (q (q (w 0x92c0b849319502 0x26d428a424d849a 0x314617b82e49503 0x120635386fb0901) (w 0xafc16080191885 0x2aac04080b48df7 0x8b41b24c4380de 0x128c3774c53844e)) (q (w 0xbc45324c55894e 0x79451f4c5781da 0x316622e84be947f 0x155c57c8a3f1361) (w 0x10c50d4c5b8ab2 0x317e29c851098bb 0x2412630c1c10421 0x18ec31345638ac6))) (q (q (w 0xb8c5ba82e498c7 0x21ce22e887296eb 0x316a632c0eb0289 0x1cc439486a51282) (w 0x6dc1084c5b8b66 0x155c6314c678382 0xecc5024c698ab6 0x13e2502c51705d6)) (q (w 0xebc0184c6b8372 0xebc27e4c6d80fe 0x12c023818c98df 0x128431640478016) (w 0x225e2ef889698e3 0x28f615682f11479 0x9e0b6802702d5 0x1c92639c33b1209)))) (q (q (q (w 0x162c4824c758d5e 0x31e615e838298ef 0x15642ab850b1111 0x11843c3488990ca) (w 0x22242a18b488f0f 0x13ac4f183c698f7 0x1fc663d87f089d7 0x2224449853f1691)) (q (w 0x278e3178a149127 0x139c2a5855f18b5 0x2d262d182050a32 0x13f435281b90421) (w 0x2ccc26583a10e1e 0x21fc63885590aaa 0x156c4f1889b1692 0x9fc44485190aae))) (q (q (w 0x1fc40338893084e 0x21cc3c38c69106e 0x155e59c83828aab 0x15661c1893d0421) (w 0x2d6a1e1c3c312fd 0x34c625455b8382 0x1fc600d80c88f0f 0x1c6241bc2350df9)) (q (w 0x48433946618cc2 0x1332339c445056a 0xfa621083cd07d2 0x10841d18af10999) (w 0x21ce03383cc8e33 0x21fe35481eb133d 0x107a2aac555112d 0x222626484cb08ea))))) (q (q (q (q (w 0x1cfc38584270995 0x40c08686669127 0x226e1978604912f 0xeec4cf4af1920a) (w 0x216e42d85ea9673 0x13122aac55510c9 0x43409a4865884e 0x10042d84b4980ae)) (q (w 0x12e46174405880a 0x30be25c88ea96b7 0x12e462dc63d0c55 0x94c0f84c698b1e) (w 0xb32638c20d0422 0x7c263dc3550c96 0x16a444842238446 0x31fe13f820e98fb))) (q (q (w 0x320619981c50589 0xba2641c32d0c09 0x2f943544c8585ee 0x2c0e00a8b02990f) (w 0x322600a80190421 0xb12645c69518e1 0x142646c1bb0666 0x96c2d64c8f8132)) (q (w 0x2a22648c273041e 0x1aa2649c5390b1e 0xafa64ac27904e6 0xde43544c97865e) (w 0x1a6c0f84c9986e6 0x1a6e1da83b9079e 0x18b25e3c641178d 0x2f9a64dc18b0832)))) (q (q (q (w 0x163c62f4be78052 0x16c1e44c5f89c6 0x14e427b405b8776 0x327e2bc81dc993b) (w 0x8ba64ec4e31939 0x15544b1422f8aaa 0xf7e2aa83de92c7 0xd3a4d1c5551345)) (q (w 0x15544e7434f8aaa 0x25462aa8950939f 0x281a4bec55512f9 0x15543e74a078aaa) (w 0x2a0e2aa8a828f9f 0x29e24a9c55512a5 0x15544db4a798aaa 0x262aa8008936f))) (q (q (w 0x32555c5551555 0x1554007400d8aaa 0x49e2aa8126801f 0x2d8a2dcc5550b71) (w 0x15540f64b638aaa 0x1f462aa87d083db 0xe1a3e9c5550fa5 0x155451d43878aaa)) (q (w 0x2e162aa8b849477 0x2de24c0c5551301 0x15541c94b798aaa 0x23fe2aa88fe8727) (w 0x310a540c5551501 0x15544da4c438aaa 0x26d656387fa8aab 0x1dda11cc2390395))))))) (q (q (q (q (q (q (w 0x25f416a82ed0606 0x163413985b29943 0x194c3e74ca38b52 0x32965bb820c8f9f) (w 0x16ca653c0090ea1 0xdd43564ca984fe 0xfec12685809957 0x32b60b88b1d0c36)) (q (w 0x32be004800f0e59 0x32b61b085f31959 0x24007800d0e65 0x30b61568c2c9963) (w 0x329e007800d194d 0xb94659c5d30c51 0x1eba65bc11d196b 0x3c3794cb996f2))) (q (q (w 0x23fc1c84cbb8012 0x32f61c6834911ff 0x254a59acb351521 0x1fc0184cbf972a) (w 0x2f2e29e8bca9983 0x330e19483330d59 0x1d52662c5870c55 0x1d5a3aac18f032e)) (q (w 0x1d563aa878f0342 0x32fe3188cbf1639 0x23fa663c7250b19 0x190447fc38d068e) (w 0x332e04e80b49993 0x8ba02ac055026d 0x632666c289052a 0x63660085a107b2)))) (q (q (q (w 0x12fa5e6cbcd001d 0x333e49d8a15082a 0x42668c5970b91 0x46004800f001a) (w 0x284a669c2430c39 0x12f46244cd58ba6 0x3f41724cd78976 0x32ee0068cba99b3)) (q (w 0x16c2657c00d195d 0x175c4764cdb8b16 0x10bc2704cdd97c6 0x337e3298a3a89c3) (w 0x3372670c9a9045d 0x48442b4cdd8a82 0x30642894ce38246 0x201a672c5431833))) (q (q (w 0x274c2d84ce78bc6 0x33ae42288a899d3 0x33b6156835112f9 0x87a46ac62f11a9) (w 0x150c2f8421f98ba 0x45c08d885699df 0x10c421b881499e3 0x33d625d881499e7)) (q (w 0x8ba67bc2830ed1 0x6941c44cf98af2 0x150c2cd850a99f7 0x13e41fa858299fb) (w 0x31564cf8c5499ff 0x13aa680c6d30e61 0x2472275c4270abe 0x7341174d038c5e))))) (q (q (q (q (w 0x341616782d5055e 0x18ec4194d07939e 0x342e32385f09a13 0x1e5a2b1c5610ac5) (w 0x3392071c72d01c6 0x100c2d54a4d949a 0x1a2461844038b66 0x343e13a83809a1b)) (q (w 0x167e25e859f0c59 0x34462ec89df102a 0xf2a59ecb3d026d 0x166440a4d1393de) (w 0x12cc25a88149a2b 0x33d625e8cf49a2f 0x231c2088ccd043d 0x7e45f18cdd0566))) (q (q (w 0x2f8e44b83ce843f 0x33360c58c010c59 0x1ca2625c3bb1895 0x7e46724cdd8d6a) (w 0x1c4e3898acc9a33 0xe0a566c1f905d1 0x4ca68dc4cd11de 0x288c1cd4d1d93c2)) (q (w 0x198633085689447 0x2d3e2d483a1169d 0x326268fc42d0999 0xa0c2ab4d21933e) (w 0x4641734d2380c6 0x34962f3881c85cf 0x52c0b44d278bc6 0x34ae2a385f09a53)))) (q (q (q (w 0x2052664c1a91991 0x1bf2696c61b0aee 0x145a37ec37106ea 0xa0c5504d2f9436) (w 0x32ae1b88caa9543 0x23e2698c59b1429 0x24ea24ac495069e 0x4240994d338942)) (q (w 0x12ec25e8cae9a6b 0x34e61a786189a6f 0x274e2d489d30995 0x296a69dc0491435) (w 0x151443d4d3d8852 0x1944dc4d3f8a7e 0x189c20a893a9a83 0x305c5b74d438be6))) (q (q (w 0x35163958c46982f 0x351e1d981e513a1 0x31c410886971929 0xe441a48aaa8d2f) (w 0x2dd26a4c19b071a 0x1fe24d0c2e31342 0x152a6a5c30505f2 0x9a42d04d4d8b72)) (q (w 0x35464f081349a9f 0x13ea6a9c24303b9 0x227264fc4f7193e 0x29ea6aac8830a52) (w 0x166c2884d578b36 0x356e13285a09ab3 0x1efa51bc265146d 0x355c5414d5d8212)))))) (q (q (q (q (q (w 0x357e4f082c49aaf 0x356611785551ab1 0x5c40a5808f1029 0x30a4117408f82d6) (w 0x2bae575834e9853 0x7722dac5b51429 0x14e458c4d61800a 0x358e2d08a149633)) (q (w 0x2fc05b82630549 0x33e62fb8cf8854b 0x30a266bccd71275 0x4da614c61b0af2) (w 0x19c5b44d6580ae 0x186467c861c9acf 0x350c6b14cf9869e 0x35a62ae8ca89ac7))) (q (q (w 0x230a2abc0670aad 0x32a2669c57919a6 0x9d46614d6b915a 0x26564ca8aa29adb) (w 0x18b200ac0151912 0x2f9464c4c898b32 0x162463b4be586f2 0x333608e8ccc98ef)) (q (w 0x2f926b7c08707f9 0x27941088333006a 0x1b4c35283830702 0xd629581c104fe) (w 0xafa478c8f10705 0x3a44fa4be58376 0x5ac08d80dc93eb 0x359c22b869e9ae3)))) (q (q (q (w 0x35ce213827f13e6 0x215a6bac46d02b5 0x9ac6974d7780d2 0x315a050c0a30142) (w 0x12f44e540a3855a 0x315e3208a129397 0x342a617c19d185d 0x146c2ad4d2f860a)) (q (w 0x156e1808cec8a37 0x23fa66fc1a919bd 0xbf456648ff85ea 0x32f617a8cbc959b) (w 0x16d2575c63115d5 0x2d6c66b45b58b86 0x158e2a885628b87 0x28263bc55318ed))) (q (q (w 0x150410f40a184ce 0x1a6e1dd869a843f 0x1f3266bc5d31a21 0xbdc1c3468b8d16) (w 0x310e0d58c428f9b 0x30a21cbc3970d35 0x29a45ba469b869e 0x29a615682f30c5e)) (q (w 0x132a59acd371669 0x149444549d593aa 0xbf43bb4c298a6a 0x18c09c430f861e) (w 0x34462e982ea99db 0x2fd410f84111271 0x2b6c3fa421f987a 0x29865308ce09273))))) (q (q (q (q (w 0x61a61ecc750b19 0xd34510414b8296 0x26564ca821098eb 0x338617880a319d5) (w 0x18bc534853b132d 0x14ec2cc850a99d7 0x1a245df4d7989c6 0x35f613a86ae9af7)) (q (w 0x2fc458c4d7f84f6 0x31745404bf189c6 0x1f1611685930f8a 0x1a04540c9130f39) (w 0x19c6c1c1391b03 0x1f7429788049b0b 0x36261e284ca9b0f 0x1fa44368d851005))) (q (q (w 0x347668e82c29b17 0x9644b94d8d8206 0x2a04365869d0702 0x15c02e86631986) (w 0x2c3a02bcd8d161e 0x22024b9c0670382 0x19c5874d8f9b0a 0x364613f81c10a56)) (q (w 0x364e2138d331acd 0x18bc4418ab712e5 0x25ce6c7827f1b26 0x32ec2d4849715ed) (w 0x189c6a184bb0b0e 0x1cac69a87ad1276 0x17cc38787090d12 0x2bdc69984ca95ef)))) (q (q (q (w 0x109c2948af78c5e 0x25cc3fa87eb0fe6 0x1a142c3894a92e7 0xecc09c81e50a2a) (w 0x27cc0338427130e 0x202c3ee8d8704fe 0x1ea228ac7c312e6 0x252e193833517b6)) (q (w 0x22744b9c45d10e9 0x361e22e886c97b7 0x36445ed4d959106 0x11743f44d959b2a) (w 0x11744014d978fea 0x36546cdc80d1b33 0x14563e185151b2e 0x363c6cac62f1b25))) (q (q (w 0x70413f80569b3b 0x2154441889d1266 0x15e28c8d9d112a 0x1fd43f9842715ed) (w 0x240202bc51900ae 0x1a24395870f0be6 0x35cc09c83270d0a 0x1f7413f8067084e)) (q (w 0x15e28c80571016 0x34c42e1834f0555 0x2bde31787b70f42 0x153c6c38d9112e5) (w 0x366c02b8d9700ae 0x15e3e1851500ae 0xcd43b6849b11a9 0x214a28ac933064e)))))))) (q (q (q (q (q (q (q (w 0x14543c449338bea 0x1e2c3ba87730f06 0x10fa02bc7c300ae 0x241228ac56b184a) (w 0x11dc2ab831904e2 0x334c3d38327045e 0x106c2398cf90c32 0x34cc6b384c91866)) (q (w 0x32344ed85f30c72 0x1a0434489130e1e 0x224441180670272 0x14ec27185ff10a2) (w 0x27cc6a3898692e7 0x14544b989db84fe 0x2d2e1d98b4a92e7 0x6e44f789d109f6))) (q (q (w 0x261c587868503ca 0x19c29d84e30272 0x14545ed827f0a6a 0x25c24b9c05712e6) (w 0x119c1cb4bdb8886 0x25fc1f48d67183e 0x14d44f98427130e 0x1c3c3e1889d04fe)) (q (w 0x1a1434489ef0e56 0xe5e44a80670272 0x14e42b58bf10c91 0x1b444a583828c93) (w 0x227413f89390d0e 0xe5c43b848f0c92 0x32ea1cbc05712e6 0x32ea324c487092e)))) (q (q (q (w 0x334c2bb822f17b6 0x35e431786490c2a 0x1f7c29d85f30c72 0x15c27183970fea) (w 0x200c4ed880a872f 0x20343ee845d0a2a 0x2eca1cbc057072e 0x1c2c26589398942)) (q (w 0x109c2c385b10e5e 0x2dfc13f85351297 0x117428a87810f12 0x15c1cb878b0ee6) (w 0xe5e67484ca80af 0x237a4b9ca8112f5 0x3614418497b8bfe 0xbe46c2881a93b7))) (q (q (w 0x2a064ed86470be2 0x1fe43fd82f91a15 0x12845634a819502 0x1a2438784cb17b7) (w 0x276c03384270272 0x12844da49db9b1e 0x202c033842716d2 0x15c540853f13b6)) (q (w 0x206417c882e936b 0x17fc32885f108ba 0x276e22e882e8ca3 0x2062540c45d1b15) (w 0x26d45404bf188ba 0x132c4538132936b 0x1d62453c4a90212 0x2da43d680631a92))))) (q (q (q (q (w 0x1fa42138bdb114e 0x191c5c1845d0fe6 0x2a063ef87e105f2 0x20e42138d3316d1) (w 0x19c46f853b0ca2 0x208a612ca810bfe 0x191c2f882f91b2a 0x14ec3288515184a)) (q (w 0x145602b8a81136a 0xe42328c49b1749 0x355c46d49b5834a 0x1e0c5ed89729503) (w 0x1e243c084270a76 0x191c5c1845d0be2 0x1dcc3bb877905f2 0x145602b85150eea))) (q (q (w 0x2da24b9c4c108c5 0x239a5b4c067084e 0x14544b94b838bfe 0x30962478a80974b) (w 0x14545d2883b10ee 0x2ba409c405780ae 0x2ba603385370a2b 0x213e2f9884f1195)) (q (w 0x8ba54eca9d0ed9 0x125c5fd4ba583fa 0xe02646cd43090e 0x5c265dc37f1ada) (w 0x62a674c07f01ea 0x12de25b809f813e 0x13f267cc4090179 0x15a685c5770752)))) (q (q (q (w 0x2f043d440578bbe 0x24426a3c83b1783 0x351e6a389118a86 0x2b3441d88a50581) (w 0x32266448814914b 0x351c30786131149 0x3222452c49b01fa 0x1284699860f0c5e)) (q (w 0x4cc344870f0992 0x11cc2438497114a 0x346402688ec8c1f 0x175c17148a58a86) (w 0x7e417e8acd114a 0x18b44ef8d149913 0x335a2bec57d19ea 0x198c0e388831a16))) (q (q (w 0x15f411782511986 0xb040dc83350f52 0x1764159861b0586 0x22541758d110bae) (w 0x4343df883b10aa 0x7e407e81090206 0x303c2508c06838f 0x34442be822f175e)) (q (w 0xbac15985d90bae 0x23b42a08c408afb 0x1efc58b88d30766 0xb0419a87a90afa) (w 0xbac68885d70c36 0x1c3c33f88b703f2 0x15f641d81330d12 0x1f5c2d7819119ed)))))) (q (q (q (q (q (w 0x2ebc316869b0b0e 0x3d421384cb0942 0x15743e1889d0be6 0x894361469b99c6) (w 0x1cac34d8bc0844b 0x4cc344870f0d0a 0x1efc2138b168d37 0x1f0c30d889d0d36)) (q (w 0x1a24387857d0be6 0x322441d81c70266 0x2d0a0e3c0570c1e 0xc9c160457d890e) (w 0x2b320e3c1c70c1f 0x1ae43438463135a 0x246a0e3c057038e 0x21dc34dc54305fa))) (q (q (w 0x20320e3c057038e 0x71e02b81c70d36 0x121c6228599195d 0x17fc15586191a6e) (w 0x33742d4469b8be6 0x161c21382c10a52 0x15dc50a88231036 0x125c30a855d0ae2)) (q (w 0x17cc193893b1a6e 0x1fe408487b10d36 0x109c3e188228ae3 0x1c3c49d84a10996) (w 0x18bc2b881330d12 0x71e0e388251032 0x30722b8c6451221 0x183c492464583f2)))) (q (q (q (w 0x183e69a86811226 0x20343078b5b0f7d 0x344c34245718ae2 0x15c422e88248c1f) (w 0x24420e3c057038e 0x15c661284630c8e 0x1a6e185864719dd 0x15c0e38571104a)) (q (w 0x121c24b8010838f 0x1b0e120821a8ae3 0x26b627181d71455 0x23b61cf839b11d9) (w 0x12563198d310929 0x1ab619583390d59 0x2a0456384971a6d 0x177c0e34b438f62))) (q (q (w 0x2f0615982ea838f 0x1e2c2a1830f1235 0x179c02b81c70bbe 0x71e0728a3280af) (w 0xccc16282330705 0xc3e1858cee8467 0x28ce19383351539 0x84254ec49b1a71)) (q (w 0x3c1cc4c0784fa 0x30761d783a9001a 0xf341e583a31895 0x309602682e8879b) (w 0x310602c83bb115d 0x2fe2622c65b1915 0x4346b248939126 0x31060868c409897))))) (q (q (q (q (w 0x1b4463ccc790421 0x4dc34286871402 0x177c3d44c8b84fe 0x337624a846299af) (w 0x335a67bc27b1931 0x335e02b80d719ba 0x17cc66ecd311539 0x5360a6800e9a27)) (q (w 0x322a68ac5991839 0x2862645c0670a6a 0x179c4124a19821e 0x1b4c3528c789a33) (w 0x26ec22b84ca98f3 0x322c63c86e90e1e 0x14d4033842704fe 0xaac6ab87989917))) (q (q (w 0x1e9c3c980111916 0x350c25d8d1301ae 0x5cc3e1893b15ee 0x18bc488845d01ae) (w 0x34ce68987a095ef 0x109c69ccb67026d 0x1e4c08484a900ce 0x35c68987a70f1e)) (q (w 0x244457b8d330f86 0x2bde317845d01ae 0x16644a4c4bd1291 0x35c2f387969a67) (w 0x2bde57b862f1a26 0x344e1e883d5097d 0x15e66b8af700ad 0x203257bc497194d)))) (q (q (q (w 0x16a266bc0570bbe 0x15dc39588050a52 0x161c2658ca70e12 0x2a4450a84a10976) (w 0x17fc46c884f0aba 0x121c57b48d9884e 0x1f0c698880b11b2 0x236631785e91a66)) (q (w 0x1fe44888a310fb9 0x18643fd83271146 0x1b4c31785f31502 0x121c66748a38d12) (w 0x132c38788a31523 0x12a4084862f084e 0x117440188d90f5e 0x202a451c05719ae))) (q (q (w 0x228e02b88a30f86 0x5629a801b0029 0x6e31a8c8d1501 0x228c46cc5df0f15) (w 0x109c13f88f095ef 0x32343e18788991b 0x6c3b987791466 0x24fc31785f31222)) (q (w 0x11743c087751272 0x1d6200dc8a315ee 0x83a3acc27f0506 0xc9c3ff48a38502) (w 0x28ce6a18abe927f 0x4741744af79aae 0x358c0be891699af 0x245e65e8ac705ea))))))) (q (q (q (q (q (q (w 0x1d92698c5d905c5 0xc6c5644d338852 0x2f7442784e506ca 0xc926a3c4870886) (w 0x18c3b4415582aa 0x359e22185da9acb 0x333a6b6c17508a9 0x1cca6a3c7c31a8e)) (q (w 0x2bac6a34d738bc6 0xc6c2ed4d878982 0x5d600381749b17 0x18626c7c5e70e59) (w 0x17cc2608d871522 0x186454e8d469523 0x333c50a84870b2e 0x24c05c4a9d8be6))) (q (q (w 0xad44f38125007e 0xe1c17182e90362 0x351e5d98d1305f2 0x349a6c3c30b1a55) (w 0x9a4132843d1a8e 0x2a044278d631802 0x333c6a18d13090e 0x17cc2608bb318c6)) (q (w 0x3602667c46116f6 0x362a6a3cb9101ae 0x24006822f073a 0x2eac25d84e5001e) (w 0x2f542f98bb30f86 0x17cc5ee884f0c32 0x16544a44bd58412 0x25262f18cb08b2b)))) (q (q (q (w 0x24006839f036a 0x2f542438595001e 0x179c5a145958412 0x2a042a54b439a4e) (w 0x2d0e5a182f91236 0x341ce80fb08a9 0x15dc60e800f0012 0x1a6c48b8d2697ab)) (q (w 0x5cc4658bd51686 0x12ec6a1846116f6 0x2b6c32449179766 0x192434d89488c93) (w 0x109c263870f0d12 0x15c45b68bfb01ae 0x2dec48b8473092e 0x12ec2508d4308c2))) (q (q (w 0x5f417445719766 0xe1e5d982f9070e 0x329c1558d5719cd 0x2ecc6a184bb0ae2) (w 0x192606b86c88ae3 0x1ec234dc0671161 0x183c09c49178d8e 0x25266af81388c1f)) (q (w 0x2ea256dc33501ae 0x23941e54b438936 0x2db619a864891cb 0x113c60e85f5126d) (w 0x15ac5bf8b470b22 0x1ddc67581ec9753 0x13fa653c4610bce 0x29241638cb1889e))))) (q (q (q (q (w 0x17cc5ee856b0a8a 0x2cd448b4ceb964e 0x17cc2808a690fbe 0x1f0c40e45738ae6) (w 0x33ac2f3857303da 0x185a2b9cca70412 0x2d8c1c54917954e 0x2d7c1aa830518ea)) (q (w 0x245a4a6c94d060a 0x11445d882d50ba6 0xd5418282cd092e 0x8242e18a9c922f) (w 0x189625986248b87 0x22d2534c0671861 0xe9427748b581e2 0x1e120e1c52f0386))) (q (q (w 0x31407d44ef8bc6 0x2a7629e8d5881f7 0x170a553cb1502dd 0x1ffc34e45c38fa2) (w 0x200c0338c66962b 0x206423087d10f02 0x21b43f4827f0bce 0x1f46155832710ea)) (q (w 0x2fca59ac1c115b5 0x173c5de4c6783da 0x24dc5af8903087e 0x1fb221fc5450ad6) (w 0x240e61487f30a3e 0x116a5afc2f50715 0x1ab46264bbd8942 0x11f623e84cc989b)))) (q (q (q (w 0x31341ba82710701 0x301e0328c06989b 0x172263ac5e31065 0xa3c1174ca784de) (w 0x9fc2998738851f 0xdfc13d8caa8a67 0x109423e4cab8706 0x126c07b8cac884b)) (q (w 0x120e375848288fb 0x1bae24d87d71759 0x25b23ebc05d112d 0x330c3e54cad80ba) (w 0x15324f2c9e5183e 0x6e427e84ff09c6 0x16cc10883a10aba 0x1536140806514b6))) (q (q (w 0x132252dc6570dad 0x343a23bc4a308ee 0x1bb465586ad06ea 0x15442a98c7c9987) (w 0xf1c00b83a698fb 0x19d42f540178796 0x1f603e81708ceb 0x2e42661c4251985)) (q (w 0x34c3334b91821e 0xfb427b4ceb81b2 0x357e21e8d0f87de 0x277a4e3c3b9138d) (w 0x48c17549df8886 0x196c2208a1e9b17 0x11526c8c6950d32 0x91c2e8858107e6)))))) (q (q (q (q (q (w 0x2bbc485861d07e7 0x1876247864b06aa 0x242e2208a1f0cc5 0x115250fc1ff1b15) (w 0x76c6374aef8752 0x362e132821a98df 0x2e2628e8d6b1711 0x244c4aa872b13c9)) (q (w 0x1b2c36686cf0dda 0x32341c184a70946 0x2af24f2c27f084e 0x178c4374d6b88c2) (w 0x15c62b88cce9b2b 0x206417c8d4d0be1 0x16e2667c877105e 0x20cc40e857105f2))) (q (q (w 0x2e0c66785e3111a 0x2a422b8c5e70bbe 0x16561be8abd0b2a 0x364a548cc8b13e5) (w 0x222c3f687851916 0x35ac2b885950bc6 0x170c3e888528b2b 0x19c59a87a10936)) (q (w 0x21dc40c87810a3a 0x1654437886d0fd2 0xdf46b585df0be6 0x22322b8c5e70ae2) (w 0x15c42ef85e30c5e 0x1174446457199ce 0x15c42ef85958bc6 0x179c0f6881c8ae3)))) (q (q (q (w 0x178c2b885df111a 0xe5a2e1c7c30ae3 0x189c49d85870942 0x14bc3e8c27f0be6) (w 0x177c44e84271106 0x214c57b883a90a7 0x1fd443b85710b86 0xffc2c648538bbe)) (q (w 0x1abc30d87250afa 0xce4195855d04ba 0xe0c6548b93064e 0x1c24369872b0702) (w 0x17cc13f88950e1e 0x2a344d8878a84bb 0x330c356882504b2 0x1b4c35283810706))) (q (q (w 0x2ebc4a989010e62 0x129c25187bf0dda 0x132c2128b170942 0x225442a850104ba) (w 0x177c2f9827f084e 0x1efc0c7846284b3 0x32a4397870b162e 0x11f41b08bad0aba)) (q (w 0x21dc21388830a5e 0x1ea2195c5f30bbe 0x17fc473832b04b2 0x1fd4441852f10ee) (w 0x9662ef889d0bbe 0xcd412e842513c9 0x14bc2ef889510aa 0x231c580425d884e))))) (q (q (q (q (w 0x1bac1a7859b03fa 0x3ac2f9818f023a 0x2c5c01a870e8657 0x2f5c16b832b0f7e) (w 0x2034473825d0f52 0x153c21382590036 0x15c428085ff113a 0x1fd4441889510ee)) (q (w 0x214c31888530bbe 0x6c4cb8bf2806b 0x6c2b986430a7e 0x15c401a864308c2) (w 0x32a4274821084b3 0x2804213827f1546 0x1f4212ec72b13de 0x27242f38823084e))) (q (q (w 0x26ca195c01b03da 0xd400d832b03da 0x6c633857104b2 0x1f2a12cc571006a) (w 0x118412c432b91e6 0x96601a862f006a 0xce612c897b0069 0x6c48b81ed1315)) (q (w 0x15c401a833904b2 0x6a19cc03508c2 0x190c4a683ff88c2 0x15c401a82590672) (w 0x23e212cc45d006b 0xce600d848f0592 0x291c30c83f315a5 0x7c21f9c61d091e)))) (q (q (q (w 0x4dc4d8810d1b22 0x3443668955141e 0x254c2ab838304a2 0x9fc16b83f3064e) (w 0xce430e883b062a 0x227442a80350a02 0x1ea43fa878b00ce 0x177c2b8801b0d16)) (q (w 0xf7c41240d184b2 0x283c09b80fd021e 0xd7c13f83830d9a 0x31ec166883b064e) (w 0x6c3c5806701a2 0x1fd401a848f0ae2 0x117c12c85df113a 0x26c2068c5c3006a))) (q (q (w 0x9fc3428a01163e 0xd431980d083e3 0x143c115822e806b 0x173c2fc85fb165a) (w 0x18fc2c789e90c4e 0x94613f85aa81a3 0x160212cc0f914c9 0xaac27882470b6a)) (q (w 0x265c53c89f916a2 0x20242b28834859b 0xfce2c88a888673 0x21fa212c6431751) (w 0x14d462341e783ce 0x13a623f8a5c88fb 0x13c62af852b0b55 0x20b22a7cd010b5d)))))))))) (q (q (q (q (q (q (w 0x13c17545738bbe 0x1636580822e8b03 0x18a2098c6b30261 0x192c2fa85af8966) (w 0x170e1768a928b6b 0x32f42e1801b0ae1 0x350c5ea45718c96 0x170c2478b430c2a)) (q (w 0x17cc32585b50ae2 0x15c42698ac68ae3 0x177454088608ae3 0x25e412982108b6b) (w 0x21a2129c1c100ce 0x123e247845d0b6a 0x2e9428b45718ae2 0x117c2b845b589c6))) (q (q (w 0x170e0338b208ae3 0x160a30ec48913bd 0x31742be81fb0d86 0x1884238464b9436) (w 0x356418d8321157e 0x192c10d82410b06 0x2a1402183a909ea 0x307422185f90bb6)) (q (w 0x138c29e81fb0a22 0x35641598bd683f7 0x14f40fd84f903a2 0x110c27185f90bb6) (w 0x233a0fdca1b183a 0x2614649421b8682 0xcec2ac42418c7a 0x338c175432184ee)))) (q (q (q (w 0x17cc30d44f5855a 0x138c29d850e8ab3 0x324c0278c5e8c97 0x1a2e17b8cde809f) (w 0x1532356c33f17c9 0x23f4167454d8856 0x1b0e15d8327067a 0x189a392c53b09f5)) (q (w 0x2902397c5d30a0e 0x8f4117898d0636 0x1f465b98391071a 0x492404cc770b51) (w 0x3f44544853818a 0xcdc160487f826e 0x16162c285c6919f 0x20022e3c02b0fcd))) (q (q (w 0x18bc6b148f38bbe 0xee4213866491f3 0x157c2d3801691fb 0x169e2bb84fc802f) (w 0x24062f986311491 0x131248bc4271829 0x2b7432a494d8956 0x704415497b8c56)) (q (w 0x262e23a8602930b 0x1f6a4adc95b09f9 0x9fc58749b39226 0x27962ef885693bf) (w 0x2b224fcc2830705 0x150c4764a47855a 0xab44be8bb091db 0x2a1617c8cb49493))))) (q (q (q (q (w 0xf4c1eb85df1661 0x1aec3a54a8987ba 0x2dac22a46bb8382 0x363a549c47308fe) (w 0xf4c1eb8b3111da 0xf5c5988d7307ba 0x1d2a476c3dd07a6 0x2a4c09b86811176)) (q (w 0x14ec37a80350e1a 0xe7c3968b6f021e 0x23b437980670736 0xe641ce84610e86) (w 0xf5c22e8c491662 0x78237ac3dd07a6 0x27b41168a670b6a 0x445b58bf7024e))) (q (q (w 0x1152008c2ad05e6 0x2a4c24f897f07b6 0x291c386815d0bfe 0xe6c1cf86f50022) (w 0x1d0c47686f300ce 0x31241cc839d08c2 0xf741e983d708ba 0xf4c1eb8b311ae6)) (q (w 0x90c51a401187ba 0x29621edc24d09fa 0xee4663423b8476 0x26e42d486af076a) (w 0x1a7437087271922 0x11843a1882b00ce 0x1bc4426833f065e 0x31242138b310a6a)))) (q (q (q (w 0xf741e983d708ba 0x1bcc00887510382 0x35ca24fc55f11da 0x127c56089510a76) (w 0xe641cf85a30bfe 0xf741eb83d31662 0x1c045488742893f 0x9a415c838708c2)) (q (w 0x12fc47c8a15045a 0x14ec39986290772 0x17cc3178c9f0bb6 0x312424f870d006a) (w 0x1d4447686f308ba 0xe641cf85a30022 0xf4c1eb8b31073a 0x8ec1c7401187ba))) (q (q (w 0x445448856873f 0x4dc3f881388023 0x13ec29c8bd087af 0x76c63782ed15a6) (w 0x25ac1568a65075e 0x184427e43dd89c6 0x110c696449f858e 0xb1c2be84550ba2)) (q (w 0x2082308c01b0596 0x1842378c669088a 0x8bc2da859d183a 0x18422fbc5f70bea) (w 0x145c28984f30b32 0x17dc337885703fe 0xc540ec81db09c6 0x9fc35e45f783aa)))))) (w 0x29a444e80670d0a 0x308c5190a72 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,80273342496881),(10,4169401036213244305413),(11,6653432572926306143540192211419185),(13,1139537711398584407),(19,8117414157133615939717),(21,8412530502476195242009),(26,139103523110999),(35,67103426606789407144091783),(39,132506655170695),(42,1261021641035620359),(43,76473081297118850762317849),(45,12101532534548031938567),(48,279807093712985176152765308945),(60,92369178460297),(61,1080969475564830864),(62,8117414157133615890445),(71,41210530509533317509903960959219826808),(72,108313439240333),(75,1603350193800781901),(79,8191286701821508370577),(80,1040455770481877135),(81,1031424932129742981),(82,7600927853712000549007),(83,113260906021007),(100,19949194611138482535448580),(101,100067639189659),(104,1085495069048840375),(109,1139516820879220884),(110,9150292209824074612856),(113,55012803184930330922893340),(125,6641530511650326749316),(131,711616023815725079),(138,212945636025492529259076435972),(147,828761849185288349),(148,9187550532977523703905),(149,100066162565253),(152,2213847993370768736264),(165,8191340745017036873878),(166,75566055071188231870718099),(170,619035913036677177451832639634),(176,15435743287),(186,130307430326419),(188,12214657110),(193,67405731727066671241920652),(194,7121159369465303056526),(198,39881687938962269253581582750819991698),(218,136905372786914),(219,163281503690788),(222,89464348029139844178714649),(225,195719848075269),(227,8117414157133750182035),(228,10773348923201055662084),(229,10773348927599370608644),(243,2150098843603716459575852614696964),(246,9335174022960856342696),(247,89464348038143194538647559),(248,695777617002347576089525952537),(253,614088083401167997881646653560),(259,11843025890646184722440),(260,140754468872397),(269,1387177408263856153),(271,8892371100948357374121),(273,10847144912193042309126),(274,32038858770779428822024222),(277,633898146676441616215547707565),(279,12483674284),(281,11807303351597028188180),(282,1711436584655921197),(284,10773389486384832880644),(285,1031448572636569773),(288,8892402627248280838278),(294,8744747577974843482260),(296,111225344864161882050142249),(297,89464348029142593092001817),(300,1031425481885761669),(302,1052283189384355031163068555272),(327,1085469776657350801),(338,4868293345967529398097962876371080),(340,131956429430928),(341,139104932700348),(358,9445872513346562351285),(364,136904768495797),(366,1585320400517718047),(371,6789226075724599992467),(390,833250051756654632),(391,1153058409308233897),(398,9298023808193998979227),(400,37782769078483210838769672),(405,1445711009750097961),(412,14020390286112150356075),(423,139100905914525),(424,828762948696924329),(435,15973728443),(436,1135012671898681500),(437,9261130317297867784340),(439,15033172023),(451,9335174003719402733727),(457,77378373745327715944472721),(459,34156213156237184156172336),(460,108311694327940),(461,109411205955716),(462,116008275722372),(463,633894519456098771227775443104),(467,1459221259950268420),(472,125358017388676),(479,12027736550504854511622),(481,4169401060401426366472),(486,3657466509564609364549745593785629328673931268),(487,15053020595190753755202),(489,112709740839044),(491,693267278405405726601897902086),(493,567044850418962585529831628948),(494,41875712476804072290849526162107039877),(495,1040432681274671254),(500,12987985065750416695304),(504,594278926303732231058777817224),(505,8892375605650516467910),(511,1139547610426015831),(513,13577312604388730724400),(514,13577312602189103489072),(527,123314603042287727034376258),(530,9335174030110903541857),(537,5111763974927156791759565879345288),(543,77380587629366377950445736),(544,14942159953224739758086),(547,77380144857964061660651685),(562,9187550532977523704007),(571,1585320401255981085),(574,13577312605487772336169),(576,262472305979671133941301526556),(577,307041169708493860410606764060),(583,139103321989206),(586,139103724904605),(591,5091451855366102777275151107399836),(600,262472003637517751443241058334),(603,8301967166263765680273),(624,77380144799411771899764896),(626,15436906723),(628,4612194980717128024093),(629,37783101295547713162100804),(631,126454038454296),(632,111225787599531549271654441),(634,74960153139680789218230392),(645,1121527164670107874),(646,131404995559591),(650,544992731194359816),(653,107599010140683813456879657),(665,544997681681367081),(678,500950148459655933253255014664146889547793),(679,11843318662559812943920),(682,1040433780048076967),(683,2398346971950914674708),(684,139104060407996),(685,869298644213735593),(689,309519165997544756919495245870),(690,1711436585125814325),(691,12101532540046328512520),(692,13429734148748914294828),(696,139103321989303),(697,12885893184),(702,1139547059999326328),(703,1135039063399366860),(704,896316943107276935),(705,1135039063399170220),(706,5111763979158803083382923770331308),(710,8523233532201764487318),(714,126458937671767),(719,137452846440607),(720,1080995317645164718),(723,9335083949870273822884),(727,140754267414747),(730,71939609694265668510605484),(732,139104395731128),(734,132506789093553),(737,194066553970710),(738,14966907031),(739,8412530541509596594201),(746,124809335308436),(758,981886983952621719),(763,2821381866108212938730996914187743416149803095),(773,309519165960709828213360525348),(775,3837283093786361233416),(776,337598826436751822682979120714882463555609),(782,14698143901),(786,9445858998152788189403),(796,1044962122512392367),(802,8560329705972250779782),(804,270245116646727702),(805,1121527164602982598),(808,1153060608667033757),(811,1751936540138848260),(812,228702781145136),(813,1769950938648330244),(814,15973769438),(815,136901480063126),(816,277331515939669825596911108140),(817,1823994134176776196),(818,3579091736498750930966),(819,1842008532686258180),(820,99516138307731),(821,12080046132),(822,10920927384338228887577),(823,137454121574547),(824,11843318661460032880688),(825,100615985537171),(826,23690420328),(827,3481873),(828,3547409),(829,193520556818449),(830,7121262956098378498064),(833,176478126571600),(835,3514649),(836,3547417),(837,8892344059559316529305),(838,9335178533710866424028),(840,3252517),(843,402913099930024543022337191212044221743110),(845,3579060201952892936217),(847,2398346971949840908308),(848,1441220604597764125),(850,3547433),(851,14352044320389790793794),(852,1783483730447679532),(853,14499618272979467206722),(854,1387177408263987241),(855,1842030525603495980),(857,154485410668564),(858,3449141),(861,37783101282031963524636692),(865,55617266225352479594782781),(866,3350847),(867,3800466176179530096665),(868,270245116378267668),(873,3547457),(874,3187055),(876,3252549),(879,2810185),(881,1661885442473639944),(882,12654975394653657178120),(883,113260906135695),(885,626473226597592412882832957588),(886,14942340130748496445506),(887,14610298737421724516418),(888,1017916332270862483),(891,6789122479188067024919),(893,6247229765882061438275931940732934),(894,2150098845719631841347876782391300),(895,1441187618913329169),(896,864771401797632064),(901,3514721),(904,3416421),(905,1896106160080879717),(908,13135667104731418599501),(910,1080944183911415920),(912,80273342496854),(914,9187519006130528878756),(917,3481969),(918,819735405523927094),(919,1153049613215096999),(924,544992733879042096),(925,1711436585461653564),(930,1008886589873487968),(932,292768064666509348),(933,1711436585461653596),(938,725163654659670032),(940,756683909819277361),(952,16778125407),(957,548888),(958,508966136084504593),(963,17614096554156082120614521895129235460),(968,138554573168781),(974,1387164214124421140),(993,16980517095),(994,596757225156414545737377218729),(995,1085494517078286505),(996,13577366650332836798481),(997,1387164214594281513),(998,1139516820879048857),(999,8892344059559316725920),(1000,77379849678512244976443552),(1001,1085473625417883808),(1002,83572547723273),(1003,123615875086324775648419849),(1004,5192923328738667914020240177209492),(1005,1387164214124249093),(1010,1134992872366907445),(1023,1878056573977665577),(1028,500914421643819640010504582637496452988972),(1033,1491011),(1034,1117012568181407864),(1040,124258908332187),(1045,1878060425221546020),(1051,517249969057446105599272303691146228449284),(1056,887309742174822532),(1058,9150409303414520447096),(1060,238048294379556),(1062,4612194980714644938793),(1063,140754468700333),(1065,711652314142908550),(1067,1116972980930379896),(1068,1135032458006888515),(1069,544992733879058492),(1074,1585329197751713884),(1081,12101532530699741241369),(1087,10331005444226245926920),(1092,1010265462141191375150966882370),(1097,66528037576798),(1099,15089828501747556081668),(1101,1711436585125765173),(1105,89464680084040121072099336),(1106,9187519004478375534743),(1107,3579060207449779937300),(1108,101167352160406),(1109,6936804533563372576901),(1110,3023205),(1111,3468379737509561810952),(1112,3579060201952221798408),(1113,12618009843414641926166),(1114,869298094323679385),(1115,3383639),(1116,1481735960290443286),(1117,3416445),(1118,3121505),(1119,1589839395522650204),(1120,563009333559541852),(1121,9335097462319832473764),(1122,131401304367238),(1123,1071984270166614182),(1124,544759509646406076895413289100),(1125,140754468831452),(1126,37783101313563760603562032),(1127,1387177409069359124),(1128,981885336094474395),(1129,12618009843414641926169),(1130,139104932823228),(1131,139104932954332),(1132,136349643104280),(1133,139102986444988),(1134,3121473),(1135,141303955292224),(1136,7084252354570109820981),(1137,139102986444981),(1138,3837283093786361249800),(1139,141295566651456),(1140,140754267545831),(1141,8892344075504718184593),(1143,2892097),(1144,3579091732649453518896),(1145,12080586804),(1146,12886392896),(1147,9445872482560505217197),(1148,1139547611030405294),(1149,4169432588352093732872),(1150,4169428084752600719382),(1151,9445602261084029583517),(1152,139104396026044),(1153,131956831748201),(1154,262470492037476332793191841836),(1155,103366442524819),(1156,106115154485398),(1157,122414069709916001290829830),(1158,8892199939422968602777),(1159,101167351906451),(1160,1153058409308151977),(1161,3416373),(1162,1711436585461260333),(1163,1585335795895246877),(1164,1139547611097137321),(1165,139104932921528),(1166,1153058409375244457),(1167,725163659089330240),(1168,950360688727212182),(1169,9335052421375286984858),(1170,16980385980),(1171,70126220762169645747732615),(1172,9445872513899069612189),(1173,3121461),(1174,209460992057364),(1175,563003283292266521),(1176,1080947483116970008),(1177,77380587588826833874542796),(1178,5755947154282887159833),(1179,9445872513900143747292),(1180,16980582495),(1181,17181941982),(1182,2629929),(1183,1878104955240751145),(1184,3449161),(1185,31435650401719606072344584),(1186,3837359667078345834504),(1187,3837359668177857462280),(1188,2213847999418284015624),(1189,76473745645596442985504816),(1190,12986944727638283509791),(1191,2150190453584585897409895756611588),(1192,76171182117838041390874820),(1193,139100905971886),(1194,3449129),(1195,3023145),(1196,115461875466333),(1197,114856402490096809503858748),(1198,229256563753020),(1199,194072191664188),(1200,563003285909930044),(1201,76171182117838041390874757),(1202,1139547611097129129),(1203,3837377668280903565332),(1204,229256563884092),(1206,1261037034399662085),(1207,163279154610184),(1208,1126024165750956215),(1209,16644243553),(1210,122407650373614628820762655),(1211,4612172460519632535612),(1212,10920927384338228887560),(1213,9150666055327424430272),(1214,106115557138606),(1215,193521630584924),(1216,9445602261633114284177),(1217,563003286044246076),(1218,15385071003414905135145),(1219,4169180355983011160084),(1220,15033876576),(1221,1711436585126076507),(1222,16845750444),(1223,563009331411796028),(1224,563009331411722288),(1225,3514697),(1226,279805884528780543951089467400),(1227,1153058409375260853),(1228,8560320698774472663204),(1229,9445602261634255151261),(1230,1585329197751713809),(1231,1787965337157812228),(1232,633894820470032532275081920680),(1233,633901471333153050184327233708),(1234,13614165527149926465544),(1235,10920940892388331929625),(1236,8191196629828961018006),(1237,1261030437330010129),(1238,1044962122512277637),(1239,846777897297813668),(1240,10920981424784978264089),(1241,1878056573507633157),(1242,9445602261634255134865),(1243,9445602261634590703761),(1244,12101573072442370629640),(1245,12101573072442370629657),(1246,66497856896837421320347788),(1247,3547445),(1248,1121496924677243028),(1249,3837359667078345818120),(1250,12101573076292473503812),(1251,99135754595085518851350553),(1252,131956697014313),(1253,932341340871843994),(1254,1044962122512515238),(1255,103915996954781),(1256,1121523316177813670),(1257,34156213174255431157792848),(1258,34156139369260889317965872),(1259,34156139369260889183748144),(1260,1157562008733712484),(1261,136902083346496),(1262,1139534964633067703),(1263,279805883348067319445595521032),(1264,2531609),(1265,16980582638),(1266,1116972980930379863),(1267,86871620378757),(1268,132506654875825),(1269,1121499673590669445),(1270,828761849185280148),(1271,3481929),(1272,131407143190700),(1273,4169401048307872243732),(1274,66497856775238581711151237),(1275,633897844481704541626427506832),(1276,1441214007528095761),(1277,92368640614409),(1278,32644834507252272699064356),(1279,136905372786872),(1280,3481897),(1281,2433305),(1282,6937173413731375961323562964074583),(1283,106115557081245),(1284,15973703839),(1285,1261038134985170951),(1286,574472489769213077312093102117),(1287,3449113),(1288,2629913),(1289,140754267414687),(1290,17181941998),(1291,1121498017812709430),(1292,819741999438700567),(1293,13826056326),(1294,154484940767252),(1295,1040432131183206535),(1296,8412562077158187901096),(1297,7342632904285098229892),(1298,614075085788296581294037450872),(1299,229252201357332),(1300,194067829268500),(1301,1044961022799282309),(1302,176473294159880),(1303,2398346971949840908296),(1304,153934379556886),(1305,1153060609472299128),(1307,8560329707621518287023),(1308,77378373727311667765043360),(1309,9445818439364708139165),(1310,100617461989529),(1311,1071983720074371111),(1312,77380476876838841076867250),(1313,1040432681274720431),(1314,9224218816401005338781),(1316,9187347844052901281940),(1317,131948912369735),(1318,75264192600716637436690569),(1319,17181819107),(1320,1153052361994322086),(1321,1022420481855627428),(1322,12101573076290526978065),(1323,140754267021487),(1325,1463706163987136516),(1326,4612194980717128286268),(1327,8523224525002509566087),(1328,67101729389236637372956817),(1329,9298023808193663434908),(1330,8449437547608159715461),(1331,1076461478293684399),(1332,1261055727171264537),(1333,16779034735),(1334,1080943079768596521),(1335,1445724207446794300),(1336,67102172214685994126139542),(1337,810733703222796349),(1338,66497856797758229383905413),(1339,8855301943827497287845),(1340,9445872480361213518005),(1341,16980492481),(1342,8855473062466562695209),(1343,828762948696727687),(1344,139103724863681),(1345,139101174472878),(1346,9445854484105249874070),(1347,17181819059),(1349,140753663410348),(1350,100617461948569),(1351,1130533264211607716),(1352,279803768539670353421751623705),(1354,1878069771674361916),(1355,1661896989560578108),(1356,1153060608666992797),(1357,136354877866071),(1358,8523427210625778286761),(1359,846777897163571333),(1360,111225344855152483302383633),(1361,12101573076292473487368),(1362,34156213156237184021954608),(1363,36558191927280464109599749622318907532),(1364,1080994217999442085),(1365,106115355779217),(1366,1585320401323122719),(1367,1441214007528095785),(1368,3023129),(1369,9150454357554480742416),(1370,208924121587772),(1371,1117018059497611305),(1372,68915560935102388437680260),(1373,5030587275445956498801798342017144),(1374,16644882519),(1377,981897982156210240),(1378,9335178527112722612397),(1379,16980361409),(1381,115461875015701),(1382,1121523313090568342),(1383,8892375604550803300525),(1384,139104060186812),(1386,16980517086),(1387,1153058409979633848),(1388,869298094457921684),(1389,2398315440155648008200),(1391,1085489568940482741),(1392,208915598762076),(1393,1648378493358686247),(1394,14020966716625669070893),(1395,1711436584052072507),(1396,66523205148692),(1397,139104395698333),(1398,15436316700),(1399,1031445275041439892),(1400,517249969098023311461261407400700556984364),(1401,140753663484126),(1402,238047019081750),(1403,9445872512799960735864),(1404,12101532530699875459097),(1405,1603340298196131876),(1406,1008928926910234782),(1407,1441220604597854239),(1409,10920940888539839766533),(1410,138553901154391),(1411,193520556818511),(1412,89464348029139843910148101),(1413,10920940892388331913241),(1414,544992731194376212),(1416,8120721449),(1417,1085495069048881318),(1418,1337624618693206057),(1419,1585320400987488287),(1420,1085497268072390820),(1421,72845418376549429549342860),(1422,139104395952316),(1425,1153058409979617464),(1426,16644833305),(1427,136905372770488),(1428,15436030038),(1429,14905446628855839596585),(1431,1491065),(1432,119860593524822),(1433,3837359668177857445896),(1434,30527775260712291088408584),(1435,2398355985746165415956),(1436,14647106646730057334788),(1437,132506050896044),(1438,3837283092686849622024),(1439,55616491367525793297211525),(1440,106115154485405),(1441,1153060609606557853),(1442,89464348038150891455676424),(1443,1121526065091354820),(1444,10330568516986596392967),(1445,1477290092405784584),(1446,563003286043983901),(1447,7464543298107294035887320063410245),(1449,163279154626568),(1450,31433842382079911780335624),(1451,9187519006128649724039),(1452,111225787599528250737033264),(1453,16980385951),(1454,137453853335751),(1455,9445602263833748308137),(1456,1585335794821480477),(1457,132504104681649),(1458,1044962120431952038),(1459,154487894032464),(1460,4169401061502011777044),(1462,292763114783580182),(1463,70126220951332925597876358),(1464,1540287703718486038),(1465,1153048510549385391),(1466,8486331036855090659496),(1467,101167351906343),(1468,9445732870971788091549),(1469,16980123805),(1470,55617340012337022381359144),(1471,1121527164602982497),(1472,1153058409308528824),(1474,7121289991448763293841),(1475,137455665397953),(1476,279807093676109723846278717476),(1477,563012082338471996),(1478,1126026915805282482),(1479,4612194980714980483113),(1480,10330568524685056909337),(1481,111225344864159681416273961),(1482,140753663410351),(1483,1157556511042060466),(1484,4462669916623847844076646281920645),(1485,1697914238821498888),(1486,140753462108367),(1487,140753663434959),(1488,140753462108319),(1489,1067452079008948356),(1491,1040455772629680294),(1493,140753663287455),(1494,1139548160517439645),(1495,137454457438383),(1497,16980582622),(1498,77379554490089513994952861),(1499,8560329705973257412743),(1500,9335137996365948010660),(1501,71637304344289428509073540),(1502,1540353673946251286),(1503,153933305790481),(1504,102816619479190),(1505,1139548157295960173),(1506,9445746397715199426717),(1507,8302025739449482346655),(1508,16643981367),(1509,1040457421158686884),(1510,68010194866584508416868499),(1511,13577312605488242237457),(1512,1135039063399170237),(1513,72845344589573134576918664),(1515,2031798),(1516,1441187619047645213),(1517,16980123743),(1518,139104396026076),(1519,136354475016279),(1520,16980476129),(1521,2150158273491163044391430960373764),(1523,98967322140813),(1524,1044961022799282325),(1525,1441220604597878837),(1526,15436906596),(1527,16644833376),(1528,136901412257846),(1530,1040457421293019305),(1531,1121496924677243037),(1532,25233924209),(1533,981897982155882520),(1534,6789217068525815013509),(1535,8449626711987856973988),(1536,131957436235919),(1537,77380513590157164810723488),(1538,563003286044024861),(1539,10920940901734180749329),(1540,9297861628024106696764),(1541,136901480063111),(1542,100617461899414),(1543,8523413684433733386406),(1544,136905372795064),(1545,136905372401833),(1547,72241878051680065372356742),(1548,1044962122310926470),(1549,77380144799411770892746909),(1550,125908712800453),(1551,13577312602188096593959),(1552,102816686727334),(1553,131957302001805),(1554,896317493198766215),(1555,138003474841748),(1556,131956831232041),(1557,1040432681274720425),(1558,1040437629077069993),(1559,1085491220019667089),(1560,1261055726500126728),(1561,193520556818509),(1562,2150175605558518084890695901233196),(1563,16710811672),(1564,8053768216),(1565,136905304703000),(1566,33551602663459632861003820),(1567,1026913079789002789),(1568,51682885181447),(1569,58337533764408135539343493),(1570,402911604467305548626650698080924291088388),(1571,13577312605488242499632),(1573,1261055727171215367),(1574,122113314174702019078856733),(1575,9445602263833278390417),(1576,869295345343078550),(1577,864795044384989340),(1578,2150175607069896720337864199553028),(1579,137454054547615),(1580,1121518917393170590),(1581,132507124900062),(1584,89464348029142593159110664),(1585,137455665529025),(1586,6789122481387425939592),(1588,132506655137951),(1589,1062977070778040357),(1590,69217054412140212074381445),(1591,1062975421308903557),(1592,6004321182859828938078344638955526),(1593,20771337592410081520240230993746149422),(1594,126456722808896),(1596,1072087508490764745174706987016),(1598,1657456611449176144),(1599,89464680084053315413131272),(1600,11363649248705133256724),(1601,1711436585125814331),(1602,869295344537772182),(1603,262474118076966323544475885574),(1604,136904701305001),(1606,4169401061503622676521),(1607,59847953106111429574983815),(1609,132506655170758),(1610,14610330271413866733609),(1611,1387177408666705956),(1612,14610298723676822274079),(1613,9224371949782244253846),(1614,1085497268072390852),(1616,58337349301477045585756184),(1617,7464832940408710983637451789680681),(1618,732916120596831323781475893256),(1619,9445818464107209818161),(1620,111225344855152482161532969),(1621,122113314206249757130063927),(1622,1261037035473543173),(1623,981897982156128310),(1624,1062977070777999524),(1625,17181687987),(1627,9445732866023918657689),(1628,633892402618375286417453907998),(1629,122113314206249757130080309),(1631,1139543211775852725),(1632,59243416400319521383055493),(1634,17181687919),(1636,1013416031379857565),(1637,53199193144132843315757192),(1638,619042563678369188839767138457),(1640,9445818463005818880175),(1641,77380587552798587014054061),(1642,140752589316255),(1643,828762947891486873),(1644,101167352135703),(1645,111225344837137533896097839),(1646,1153060609606869149),(1647,1085491218207932573),(1648,9150616485492067344504),(1649,9150409306713055330424),(1650,9187519004477435986054),(1651,126455917502516),(1652,8117414157133615865989),(1653,15089733919008555704326),(1654,153933305774097),(1655,1153058409308160169),(1656,9150301217023463555192),(1657,9150598490336890331256),(1658,1117015316825890936),(1659,119687825583426245512011807),(1660,67405252188283597323616392),(1661,7121289990348714778769),(1662,1121523315976298665),(1663,623994323909329235073576566948),(1665,1139547610493132969),(1666,6936804533563708219540),(1667,6789217066326523355284),(1668,1157562008867749952),(1669,1139536614974398628),(1670,1950106469487812616),(1671,1044961022799651021),(1672,138000991568022),(1673,123160269267102),(1674,1076487319904272581),(1675,1117016417612955768),(1676,136351656640599),(1677,3579082725450198777904),(1678,238710573137838100),(1679,1585329197751697425),(1680,2150098845719631791801134055735300),(1681,4169256927621164466193),(1682,126456051843159),(1683,15436529751),(1684,66499000473372251483439244),(1685,1153058409173942441),(1687,1139547610493231285),(1688,116010826260646),(1689,1035907085978312785),(1690,1261055726500126740),(1691,1004414879304769590),(1692,3579091732646768853000),(1693,13826056335),(1694,12101532540045590077457),(1695,1121528814003601508),(1696,12101573072442370629649),(1697,17181941967),(1698,15680241429891131383856),(1699,3726481016211514794006),(1700,9445872482560236576913),(1701,1121502422502916148),(1703,1080995317645164711),(1704,1391626030229389320),(1705,851279296895164548),(1706,1117024664285020265),(1707,139103724642493),(1708,8560329705972452130985),(1709,1080995317645164721),(1710,9150296695277598482455),(1711,72544109497576526230200526),(1712,810742502202318983),(1713,1153060608935772334),(1714,1116971880478351369),(1715,137454121869490),(1716,111229919670200760267186217),(1718,8744783632613741068420),(1719,71334740861516989099909265),(1720,41210530464959013098370621046831374456),(1721,1035908187637710935),(1722,1004404982089474194),(1723,74959046177398833338679416),(1724,136904701681871),(1725,238045945315345),(1726,123616834497173789994262572),(1727,15089945617330784911409),(1728,1265567024185417748),(1729,3726481016211246317576),(1730,454892702174224404),(1731,1153058409174016169),(1732,1585320401457176585),(1733,72241877799447149084442760),(1734,3209972179398599802899),(1738,126458870366295),(1740,136901278040116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743026,get4 s2743026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af6289804d05d5 0x7fc27a87bf0c22 0x138c0dc81db10ae 0x17e46b344f5855a) (w 0x13e41fa88150de7 0xc5c18a82ad09f6 0x13ea37ac12d09c6 0xc4c32283c103f6)) (q (w 0x2f5a0fdc12d09c6 0x22720fdc1fb05de 0x21dc1e482410a6a 0x19c34288b113de) (w 0xf0427d8a690742 0x7ec3fa86f50822 0x7ee1d9886909c6 0x7457182390b55))) (q (q (w 0x269c1e486930e46 0x28044f7872b12ea 0x9fc21188af083a 0xaec03388e50d0a) (w 0xc5c534889d0c22 0x146429e85390fea 0x215444a883b03f6 0x424096850109ce)) (q (w 0x1e2a0fdc3b310d2 0xe0c3668a0f1462 0x72a11cc89d04fe 0x198c34786990446) (w 0x6408781030cae 0x84409c8137006e 0x9fc29a8067134e 0xbb453f89088397)))) (q (q (q (w 0x47c3904223855a 0x3c416742418232 0x1bc034872081e3 0x1916069865a8627) (w 0xcf430488dd155d 0x1a3e12a837a8caf 0x1b2a349c06b124d 0x2d4c10846999056)) (q (w 0x1c3623d84cc8deb 0x19c69c44218842 0x1cce19b89488e47 0x1d0e05f840d0169) (w 0x193c5914751834a 0x23764af897e8fe3 0x43c15f89e1026d 0x1fc617c87f091db))) (q (q (w 0x249e2a2856d09ed 0x1d224b5c28b140d 0x1a0c37f4749866e 0x12a447e46838852) (w 0x28d60878d1c92eb 0x291e253841b0cc9 0x296617282b3045d 0x4da53fc0671689)) (q (w 0x25e2544c059006e 0x22549c06716a6 0x1d4624c84890ea2 0x2afe24c84890011) (w 0x2b0605c817f017d 0x31320adc46b02b5 0x14dc58544418882 0x5a418e81709593))))) (q (q (q (q (w 0xf8e1f183a6863b 0x233a392c4e30e49 0x11943254ad3937e 0x794490446589c6) (w 0xf542498b988c97 0x9ae13580aa8927 0x189a56ec5e31001 0xffc40349f793ee)) (q (w 0x2c06400880f0bc6 0x21cc4d38a8907ad 0x14d43fe877500ce 0x1a243ee827f084e) (w 0x1ca44a087310d4a 0x2a2656e88068ffb 0x356c1c54add93fe 0x33643fc4b0f8c4e))) (q (q (w 0x4246bd4b1f821e 0x132c3d7875b0e1e 0x109c1c68193034a 0x2c863ba880d0c76) (w 0x201c4cd86c70f5d 0x15244ff85bd0fba 0x202a591c80d0c76 0x11843ba8b231642)) (q (w 0x2c86406863b0be2 0x2c8425084a91971 0x20346cc880d0c76 0x2cb622e880c9643) (w 0x1c8c4038cef0fb9 0x424254842712ea 0x18ec2f88b231016 0x201e5968803101a)))) (q (q (q (w 0x203440384610ee9 0x257e4af84c4900f 0x11843ba8b1f0e45 0x27dc3ee842d0ba6) (w 0x16f414284a11016 0x26044cd8b790eb6 0x200c40387af0326 0x17c45908a07165a)) (q (w 0x1d6e400880d0c76 0x1ebe4d5842d16cd 0x1d6c335c66b1a95 0x293c094475b901a) (w 0x2606503838e900f 0x2012527c1a30721 0x20046738b810e96 0x11fc4bf87051176))) (q (q (w 0x28c23a5cb011006 0xc2c6a587dd021e 0x25fc38786890e96 0x2c0423f88010c76) (w 0x1d6c3ca845d1006 0x1d2e40684610eea 0x202c56e866b1019 0x281a335c80d0e96)) (q (w 0x266c0c9838d051a 0x14d413c85b28e97 0xe444b5838c8eb7 0x30742b68c9c8f2b) (w 0x2b76065847092d7 0x267a135c41904d5 0x133202cc05f00b2 0x13c50d44198cea)))))) (q (q (q (q (q (w 0xf5c439404f9926 0x18621ebc0671896 0x350a33ac61b0b6e 0xa8c6274b1f8c6a) (w 0x82631882088547 0x2412590c5df0cd5 0x12246944b23894a 0x2d4604c80ba968b)) (q (w 0xa2c5558a071379 0x2bce31f8af2937b 0xe041c1837918e5 0x106c16e4b5395fe) (w 0x191606c864485bb 0x1b225b3c5370bd5 0x1e2c5b5c0d70682 0x2e0e45087a90cd6))) (q (q (w 0x1e7a5ccc9fb0269 0x20045d2c77f01ae 0x14dc2a687889753 0x1dfa2a6c78b0ee6) (w 0x117c22e8bb191b2 0xf44203858497ab 0x49c14487c70f8a 0xc1c2a481290bae)) (q (w 0x286c2078b5c8513 0xeac04183fc881f 0x3fc0828d208b0b 0xe0c09b82770f8b) (w 0x216c3a086d30d12 0x267a3e3c53716ce 0x176a5aec0ff020a 0x138c1568445131a)))) (q (q (q (w 0xb4a5f2c229045a 0x76427c824b01ce 0xab427181fd045e 0x3141754bf397ca) (w 0xb4a5f9cbf3055a 0x30560ec84f90496 0x2fcc60a8639045d 0x2f9615684e317ca)) (q (w 0x2fce27d8a2b0731 0x143c0ff839b03b6 0x143e5f284e30a22 0x76c38ec0110e39) (w 0x1af25f9cbf3182b 0xab42718bf303fe 0x143e287858f17ca 0x19c29b8b9b16cd))) (q (q (w 0x241d685a68d7b 0x15343a945a783b6 0x1d4e5e884fc8a9b 0x4da516ca2d155d) (w 0xbb41714b9b93f6 0x288a5f9c2ad17cb 0xab405182f105ce 0xb1c1b0875285cf)) (q (w 0x20ec30887be8ea7 0x14ec434878b0fea 0x1af443446118a7a 0x1efa35ec7e70efe) (w 0xe6a0fdc78b03f6 0x76c175804d0242 0x177c44e4a23855a 0x143c29c853b1893))))) (q (q (q (q (w 0x3136287853910ce 0x2fcc29d85df03f5 0x143c28482e305ce 0x6742314c4f855a) (w 0xebc3a981590312 0x1ec62781210736 0xf441ec841304da 0xb1c2e2804d1436)) (q (w 0x138c11682e305d6 0x141429e853b055a 0x14e428482e717e6 0x484627407b8a1e) (w 0x286c1e883dd0736 0xbac16482c7009a 0xb9c29d82ad05c6 0x143c03d89530a12))) (q (q (w 0xb1e04982a480f7 0x2fcc0dc8a230c21 0xe6e287850905ce 0x3e467181f10271) (w 0x26bc16981fb019e 0x1e2c3fa80670736 0x14ec156807b0bbe 0x14241738bf30a7a)) (q (w 0x16aa03dcc4d0a1e 0x1b5c2ae86d515c6 0x7420e83e309fa 0x26c45858af90372) (w 0x1cf435289930e56 0xe842f587410e7e 0x1dfc43486bd04fe 0x1404273807b0fce)))) (q (q (q (w 0x14f429d851909c6 0x143c28482e70766 0x74638407b989a 0x1a5436b83a70002) (w 0x20ea000c6ab0d4e 0x14ec5f9807b0ae6 0xb4a03dc50f0a12 0x16320f8c1d906be)) (q (w 0x1d6439c42e7855a 0x26c449e86a086bf 0x1e2c3fa88a10f52 0x20ea1afc75906be) (w 0x1bfc3b3439b8bbe 0x1d7a209c7f31072 0x264c209835f14aa 0x104e3a0873f0da6))) (q (q (w 0x17ac44e835f1075 0x137c05f8bd50826 0x18ac0f2865509b6 0x30741758599097a) (w 0x1dc27e81570742 0x92c1ae823d0492 0xb4c17682f1064e 0xb9c0ec89ed03e2)) (q (w 0xab433486f108de 0x14f429d85390a32 0x39c00580070a1e 0x2e6a0abc4e30cde) (w 0x284453441f18d12 0x20ec3df82e7955e 0x17ac43487f5113a 0x1dfa0f8c1f10e82))))))) (q (q (q (q (q (q (w 0x7c45d8435f8bbe 0x104e53385b483e3 0x2b644f6834512fa 0xd1603d82ad05da) (w 0x104e18f8413045d 0x1ec156890713da 0x137e271866f01ce 0x55c03d82e1181d)) (q (w 0x137c271866f063e 0x6cc26c8bcc8a13 0x2e405a83a90816 0xd7411e8249093e) (w 0x31c33784450a12 0x145c135800700ee 0x1ec27184df05c2 0x39c1a281f10016))) (q (q (w 0x55c07e81190242 0x146429c853b0a7a 0x135416340c78a1e 0x118c26b848d0922) (w 0xb4c27981d908aa 0x146415681f1018e 0x3f4222853b0a72 0x55c08c80770242)) (q (w 0x1c287800b0a7a 0x1532063c0e7068a 0x264c39582a51736 0x1cf404986890d4a) (w 0x124426a87410e7e 0x118c2f584d7091a 0x13cc0ec861108aa 0x31c19382d30372)))) (q (q (q (w 0x14ec29c8519055a 0x1dc09080fd088a 0x2c29e81570232 0x39c1a280070a1e) (w 0x31e2fd8c0e80ef 0x7fc28b85f91a29 0x92c24f8c6f0732 0x138c0ec82d306ba)) (q (w 0x55e03b807b055a 0xab42ed807b018d 0x305416941b389c6 0x141c0ff85b5063e) (w 0x143c29c81570366 0xab42ed807700f6 0x27c42da415789c6 0x104c16741b380f6))) (q (q (w 0x138c2ed815713da 0x186a0abc07b055a 0x177c3da41f1892e 0x219c53487f28493) (w 0xa962ef87e684d7 0x1b4c1c1826b04fe 0xb1e2f587410d12 0xb1c3b98aaf0f11)) (q (w 0xc9c2f587410da6 0x2b22163c1b905a6 0x1a9413582a504fe 0xd7c2f587410d12) (w 0x14f428c82ad058e 0x9242b9850f0a72 0xb4c19382388493 0x18443df81090372))))) (q (q (q (q (w 0x21a43c587f51076 0x14ec29c82ad0492 0x72a11cc50f0a7a 0x1a843668955141e) (w 0x13d4169834b0f52 0xab415d850109ce 0x14f43fa827f10aa 0x143c29c853b113a)) (q (w 0x22842fb8d0a8397 0x21a43c5883b0396 0x1ec287853b09c6 0x219a0e5c1b300ee) (w 0x9262ef87e718fe 0x79412486051079 0x110c1e885a705d6 0x14c16983270aba))) (q (q (w 0x14f40ed83fb0062 0x1cdc45d87410d4a 0x287c1ce8c6f0bd6 0x14e40ab8077055a) (w 0x143c28c83a909c6 0xb1e1a285728493 0x8e20ecc1d917fd 0x7fc1758a1f023e)) (q (w 0x1e2218fc345055a 0x1cac09b877304a2 0x1d0439e85870d12 0xb842f58517058e) (w 0xc4124805301fa 0x8e42ae83fb0396 0x28c0ed8c6f14ca 0xd140ab831f073a)))) (q (q (q (w 0x14e429e8519055a 0x76403b807b0a1e 0x5520abc4e30752 0x17ec1718a1f0592) (w 0x7fc60781ff055a 0x55c07c80f707a6 0x7641ea807700f6 0x320aac4e30752)) (q (w 0x145c0abc5990de6 0xab40aa807b03fe 0x47c52f407b89c6 0x15e41a681b28397) (w 0x76c63783dd05a6 0x1ec38e80f90146 0x14e415684e302aa 0x1de03b850f0a76))) (q (q (w 0x1641c18cf706fd 0x28e0ff82ea80f7 0x7c20aac4e31a15 0x90c54e41b38be6) (w 0x138c0aa81b31aa6 0x28c159857700ee 0x2f8423140a3801a 0x28c026811f13a2)) (q (w 0x28e00681ff0aee 0x3ec22a85d10c51 0x136c26885ed02da 0x7741fe822909ba) (w 0x123427e8d5317ce 0x47c0918463183a 0x27445fa800d00ee 0xbaa07dc1ff09c6)))))) (q (q (q (q (q (w 0x1e402880a919aa 0x12341fe843709b6 0x145c2cd89d108c6 0x138c27e8be703fe) (w 0x20f203ccbf500ee 0x2a615f87e511c2 0x202c3ee8a73155d 0x26fc054880f0ff6)) (q (w 0x2a62f587410da6 0x50e0ff814305d1 0x2a920aac2f70711 0x20ec43b827f084e) (w 0x55405487f5113a 0x3423984990286 0x145c2c385130a32 0x32ca054c45f03fe))) (q (q (w 0x2cc0aa82eb0caa 0x1a464780511a26 0x117c05483fd0552 0x2f9c0ee823b00f2) (w 0x307427e81b91aa6 0x27445fa800d00ee 0x28c07d81ff09c6 0x177c5d440518e3a)) (q (w 0x17ac3a086891732 0x232405b8bd51706 0x1904226862909a6 0xfc022831708c6) (w 0xbac17180fd023e 0x31c1598a1f12e2 0x15ec1fc83ef045e 0x14642cd80510f22)))) (q (q (q (w 0x144c5fa89d10a2e 0x340ff807709c6 0x13da028c71d0146 0x28e2bd8079983a) (w 0xacc282859b045e 0x190468882eb0c4e 0x2f0411740a989c6 0x14f45e5863903a2)) (q (w 0x2cc18b82e88167 0x1340548077183a 0x14422e81ff001a 0x2e8c5a340a98e3a) (w 0x118c5668c1d0e4a 0x14402680770152 0x177c43540518e3a 0x7fc1e08ba68153))) (q (q (w 0x1e45dd87248167 0x31e29d84e3183a 0x3ee1fd83f7168d 0x183412a83e71209) (w 0x2b94573838306fe 0x173c2fd8d588287 0x76629d84648367 0x30d20edc1a711d5)) (q (w 0x30cc26484cb08ea 0x8e617a835083e3 0x90e242848d1029 0x26b2124c1490311) (w 0x8a462142518a7a 0xb1e0d089f48553 0x16ba18fc19d096d 0x14e41f943458bf2))))) (q (q (q (q (w 0xd3631d8a848697 0x124a166c62f0599 0x3d46364351800e 0xe6629289c686bb) (w 0x291a1e9c19114c1 0x149453f43dd876a 0xfbe0d289bc87cf 0x9721f9c0d31b19)) (q (w 0x169400b425d8a5e 0x102e03387c6802f 0x2aa0a1cae10285 0x2de05f80b704c6) (w 0x9363c8824d0639 0x1892131c5510671 0x2ed219cc63d0bf2 0x2438e44138c82))) (q (q (w 0x12161138a6288cb 0xd2a249c4670c0d 0x138c493800d0782 0x127e042816c8697) (w 0xf2225bc34f1759 0x52a1f1c3cb07c6 0xc20a5c4bb031e 0x14bc63044d18756)) (q (w 0x28e410182e289ab 0xf8a26bc11f0fa2 0x286c5b743e394b6 0x27dc60182a689b3) (w 0x8f61c8838d047a 0x136e31b858f100d 0x13762fc84bb0c51 0x34aa26fc1bf0ccd)))) (q (q (q (w 0x13ce185837d11be 0x1184054c0a91141 0xc9c0dc860a89eb 0x14262af82cf05a2) (w 0x4f41c8821509ad 0x3144171863b0be2 0xd661ac88f6827b 0x4e226bc07710c1)) (q (w 0x1c32287c1330fae 0x129c25183cf083e 0x1dc42d8441f9112 0x1cac39f870b098a) (w 0x23cc40644c58e7a 0x1ff22b9cb010a9b 0x11fc21385b308c2 0x15cc2af852b040a))) (q (q (w 0x23cc4068d9904fe 0x200c21388cc8b1b 0x157c295858d165a 0x15ce479827f0ae6) (w 0x20042b98b210ff5 0x159e1da85668ae7 0x6e44e88b4b0e49 0x25541078b0b03ca)) (q (w 0x2dd22c6c0671282 0xe841cc45a594ce 0xa3e14d828e8b4f 0x346a274c33d09d1) (w 0x13a2d7c33d08fe 0x229456645b59af2 0x1ca22f6c7f90bb7 0x2dfc2c38b930b1a)))))))) (q (q (q (q (q (q (q (w 0x17de29a827f084e 0x1f742fb85731009 0x6d440585e70bda 0x17a433587fb1006) (w 0x17b622e88010eea 0x179c3fc82fd1855 0x175c2b987dd1002 0x11842f684e3100a)) (q (w 0x17b631b89108ae7 0x182e20d83b5128d 0x14fc22e84db1005 0x23922b9c5731016) (w 0x199c02c8c410986 0x15cc54444c3912e 0x18364c6862c8ae7 0x1532136c59b04d9))) (q (q (w 0x26344b8454d8ae6 0x50c2664573845e 0x33243ca823c8c23 0x17f4192461b8c82) (w 0x59c0a48b84864b 0x2f5c2ee84d68bfb 0x12d427044d790d2 0x18964be854c89c3)) (q (w 0x199e23484971661 0x2cc2334c3550a99 0xa259c4b3096a 0x14e456744b59606) (w 0x17e4314466b89c6 0x1af625487228d4f 0x1b565298be905a9 0x27e4057832700f9)))) (q (q (q (w 0x14543698679019e 0xa0c5fc80630e82 0x2be1d8845480fb 0x2b0a1d8c2491555) (w 0xdac2a646d792d6 0xd5c0b1824e86d7 0x78c057857f04de 0x2bf468986f50f4e)) (q (w 0x19c0e08d4713ce 0x22040be854d0036 0xab415987f3045e 0x2dcc5c087d10bb2) (w 0x188c20a8a4113fe 0x18ec26085f10a32 0x1e920b1c0fd025a 0x15341c58d47140e))) (q (q (w 0xacc5b18d3f0b2e 0x16943f6888b055a 0x18ec2f880fd02c6 0x25e419381b682c7) (w 0x34fc033838b0382 0x8bc2d087ed0532 0x79413485070566 0x22a417482e50a9a)) (q (w 0x18ec2f8841502c6 0x26d41b641638bc6 0x98453d8227045a 0xb8c2d289a116ea) (w 0xfc21e80b8836f 0x279c0928d130126 0x89c134819b05d2 0x30042d08391136a))))) (q (q (q (q (w 0x2e1c6318aab082a 0x6dc2e982b50566 0x2a8c52540938c76 0x27bc22a83a10792) (w 0x2bf40d8868502ca 0xba407e817d026e 0x10542d08b0f04d2 0x174c2ec8b8718c6)) (q (w 0x1404260863b025a 0x219c451876082cb 0x1a142f18a010fce 0xb940f280fd026e) (w 0x27ec11e816505c6 0x4b428089030126 0x83a049c4c10c76 0x1fca0b2c7ed14fa))) (q (q (w 0x131c1378427041e 0x2bc50384730716 0x3140b281d916e6 0x6c44f381251a26) (w 0x17c4250817d0a32 0x1304631862b0ba2 0x17c2057c63b047a 0x1c3c05785a50a0e)) (q (w 0x4dc34286891402 0xb940f2804b01fa 0x27ec049812d05c6 0x157c2d640af8c76) (w 0x1fcc3f587f7084e 0x22042138396818b 0xe2c13780c509aa 0x1a145038a010e56)))) (q (q (q (w 0x3f40be81370362 0x141c60782e906b2 0x4b45b98b810a0a 0x128411e89fb0982) (w 0x18ec2f885190b0e 0x34cc53e8396818b 0x146406287ed1116 0x318c2f884a10b0e)) (q (w 0x174c2eb82b3170e 0x24c2a6863b015e 0x2ae406f871c815f 0x59618287d2818b) (w 0x66e07a80e50e39 0x2ae20d8c0d3129d 0x88c4f3812501ce 0xb52092c2ad1212))) (q (q (w 0xd5456888e31552 0x7662ef8866836f 0x153211ec8a90a99 0x243c38e426185da) (w 0xd562ef8b2885db 0xfe020803f05d1 0x342020cadf0a99 0x2d042a6436d8fa2)) (q (w 0x11540ba8aa68a0b 0x5bc2e8846f0646 0x5d627a878c82df 0x1c92191c5df10bd) (w 0x18ec5c0446f88a6 0x16dc22984f68aff 0x138c32688190252 0x6440b645a19702)))))) (q (q (q (q (q (w 0x1ec423f831b0f2e 0x23743ae8b971042 0x109c0948d59114e 0x11343bb88191a46) (w 0x1e441fc846108ba 0x208c2298b4712a2 0x33c41383370b42 0x2e0440b84e30a86)) (q (w 0x15340e8857f1022 0x7541ff846f03aa 0xdea0b6c81708de 0x320c02c82550d82) (w 0x234c09c8beb0706 0x22dc34386cb0e9e 0x1ac435c8913137e 0xcdc1d983f3058a))) (q (q (w 0xc2c109881113a2 0xb2c01681dd0a9a 0x1c942ae82470372 0x114c40b8819168e) (w 0x1ddc40980cf08ba 0x33fc392402d8282 0x7740a0c53b09c6 0xfe60518cae8597)) (q (w 0x246c18385f70fbd 0x6c21288230eee 0xffe29d8461102e 0x6c1ff8d2f1021) (w 0xffe29d8461102e 0x11be40885f71045 0x361a1ffc3ff17e1 0x153c1c145a18c76)))) (q (q (q (w 0x1114577814c8a9f 0xa0c3ae86930e5a 0x11fc3cb854f04de 0x536128897708e6) (w 0x113c2258add172d 0x5342ae84f700f2 0xffc413854d066e 0x5b42d088110b0e)) (q (w 0x4a430f86211af2 0x208c213853b09c6 0x5365f885ef13fe 0x341427c824b0281) (w 0x27fc67e814d03aa 0x14ec27185ef02da 0x3643c3414187fe 0x229c1ee8c41029b))) (q (q (w 0x6443d88a190952 0xa0c3cb875d049a 0x153c239847f08ea 0x208c2138b8b12ee) (w 0x153419b881f1026 0x6d42ae88271022 0x128450c866482db 0x2084213847109ba)) (q (w 0x16d46ac81b31046 0x33941d98411001a 0x112c0e8821313a2 0x13dc27c844f0752) (w 0x2e0448e802d02da 0x1ddc40b85a10282 0x161c1ff882708c2 0x14ec2718bf10252))))) (q (q (q (q (w 0x26342fc83f8805b 0xfe415c8d668283 0x2c00282cb0452 0xb41ff814109b2) (w 0x4a42cd8d790b6a 0x50629d84e317e2 0x11843bb81b508dd 0xb43ef84e317e2)) (q (w 0xb60a0853b05b2 0x109c29a8b4f1545 0x14ec27181290b0e 0x7fc6128b568283) (w 0x6d62fb87e682db 0x34c37d424b90ce 0x18743c943f98582 0x234c4bf87ad08fe))) (q (q (w 0x1ac435c88b70e16 0x139c2fb87e307f2 0xecc54843f9866e 0x1dc2a68b570496) (w 0xffe3fb85b5113e 0x1ca41d08941078d 0x14d41ea8b9312a2 0x30ec3b98051084e)) (q (w 0x138c094858708c2 0xf0400585b50a76 0xb921e3cb570766 0x11be15a82ff0232) (w 0x17e46bc80c717f5 0xf1c38e846f0cde 0xf1e2da84e300ee 0xf1a237c4610f19)))) (q (q (q (w 0x3a1e3c4e30bb6 0x19bc2fc8d79018e 0x1a9a238c07709c6 0x139e17484bb0bde) (w 0xfe43de869b0fe5 0xecc02884e707fe 0x2d5c1e0804d0496 0x11c438e803303fe)) (q (w 0xf1c09682cb0462 0x138c03b854d0bb6 0x17bc31442318b6a 0x26442fb87f68497) (w 0x24c419b854e8597 0x161c3ac82cb08de 0x1c940eb855d0252 0x2d1c23080770a9a))) (q (q (w 0x16d4271853b075a 0x81c37f42cb8462 0x1d9c19b87d514da 0x6e4165889f0fe6) (w 0x1dc2a6872503ae 0x144c1d6846103ca 0x14ec00283d11436 0x81e11885b509c6)) (q (w 0x5ec0bf824b05c9 0x81c05f80b90dce 0x15cc4c68a770bb2 0x8c50d851303fa) (w 0x2d1c392857b03ae 0xf4407d83ad1abe 0xdf4260853b09c6 0x258c11880050b6a))))))) (q (q (q (q (q (q (w 0x8c42da853b09c6 0x5fe27185da82f7 0x6c3bf8867036a 0xb4230807702f6) (w 0x5ee016817b084a 0x157410689570b51 0xebc0f28b47141a 0x5b450d87010a26)) (q (w 0x138c30f85ef0cde 0x161c03b854d0a76 0x1d7a0b6cd790a6a 0x29dc2ae8ac100c2) (w 0x8c03c8a0d01f6 0x112c25f89631456 0x2e3431487010886 0x357c31c85350cde))) (q (q (w 0x35e450d851305be 0x1534033816d1702 0x109c0bf87e100ee 0x138c09488390982) (w 0x28c56140238a76 0x1eca051c98d0bf2 0xecc02688b109ce 0x140ff8b5700a2)) (q (w 0x18e4051866f0046 0x5fc3f080671af2 0x138c03b812d0036 0x1cac0a040238a76) (w 0x11843bc405193de 0xb441680230147 0x15fa011c5b502f6 0xb401180fb85f2)))) (q (q (q (w 0x50622e88788047 0xea44b184710e39 0x16aa0b6c53b09c6 0x157429a858d0e52) (w 0x161c5ab816d168e 0x20bc43a87e904fe 0x1450d40fb81f6 0x2d1c392824703ba)) (q (w 0x1ba20bdcd7900ee 0x139c1e487b71a1a 0x13460e80670a6a 0x14340bd83a102da) (w 0x21d43c080fb0766 0x138c2858d790fd2 0xb4011845d0a76 0x5b622e885c81f7))) (q (q (w 0xbb207dc02301f6 0x118407d417b9082 0x118400d816c81f7 0xb4011807701f6) (w 0x3ee49585648047 0xb40bf85b50045 0x89c0d98bae8047 0x1e5c25080f71a0e)) (q (w 0x206c21384e90cca 0x20441d983070046 0x208c2a1891d0c76 0x322440b8819104e) (w 0x5fe0fa8b64805b 0x22ac07185d7176d 0x5744e78d07024e 0x13a43cb40e382fe))))) (q (q (q (q (w 0x209c011881b01c6 0x204418388231032 0x32242a1891d0c76 0x2972016c02d01c7) (w 0x18ec187417f866e 0x206c0bf8811036b 0xdea103c54d0046 0x229c34f8b3704ea)) (q (w 0x34c59c84c28463 0x22ec641424781b2 0x91c09982310d02 0xf7437783cf0d8a) (w 0x109c0da8811066e 0x11843bb88170a52 0x1534103847508f6 0x157c40f8813005a))) (q (q (w 0x206441380231036 0x2a8a016cc891046 0xe9406c89b30dc2 0x1a3a103c52900be) (w 0x22ec5f583831906 0x107c38787050da6 0x81c32d88970d7e 0x205c081810d0212)) (q (w 0xcdc2af881f1026 0x1752086c8110a9a 0x13ac69b83a10932 0x33f42cd81b30c5a) (w 0x286407b8d07044e 0xc1c07183b3102e 0x1e5c2308777021a 0x206c2a1852909d2)))) (q (q (q (w 0x209c40c88230046 0xb66448811005a 0x17c2071c4610eed 0x150c016830b0c76) (w 0x150c681801a805b 0x32240168461102e 0x26ec5f8402d88ba 0x25e464b86970076)) (q (w 0x1c5435289bf1326 0x15340e084ed0e2e 0x19c2af852b103e 0x25041eb410d8fbe) (w 0x97465486850e52 0x14ac015842709d2 0x6ce15d80670abe 0x434182881117e2))) (q (q (w 0x4363ef881b1026 0x25e434b803b1375 0x19c295869d0dc2 0x140408642318382) (w 0x4360118823005a 0x4344138035102d 0x38e071802d0046 0x1532086c4a31181)) (q (w 0x204c4088b8f0366 0xe32125c7df1036 0x18419383410cfa 0x1f7c29581c1109a) (w 0x9cc48240618abe 0xe8c1da83430662 0x23ec4bb810d13ae 0x109c295847f1386)))))) (q (q (q (q (q (w 0x2562086c55f00ce 0xa043be89d70742 0xd4c51083930eba 0x18ec030854d01ee) (w 0x1e5c2af84270a56 0x207c40d87df021a 0x12845c340619026 0x1cac38f8ca284eb)) (q (w 0x132c1da87090d56 0xb2e0338427128e 0x1c1416588bb1315 0x9d459984cb0746) (w 0x157c12580610ba2 0x19c40b8035104e 0x206421384610eee 0x14ac40f88130a02))) (q (q (w 0x206c411802d0fbe 0x18622e80e30046 0x38e17f82f90ef1 0x37c1208a5f0021) (w 0x1aba008c2ad01da 0x2b4c3a740df8676 0x186a125c55f0aca 0x9fc2ab42758352)) (q (w 0x18ac0be88528597 0xb8c3e885071492 0x18ec16c822316e6 0xb7e15682f31212) (w 0xcf43038af50e9d 0x336409387a708fe 0x4b443a82df1072 0xbcc1568a43113e)))) (q (q (q (w 0xbb661d87f303da 0x336454981e505c5 0x79454943059102 0xbb4182854c861f) (w 0xb43f9806108ba 0x9c40f843058046 0xcc657f838304ee 0xcc2182c3051875)) (q (w 0x91c28743318952 0x11d420d86ef079e 0x315426484cb1866 0xfcc62583e912da) (w 0x1c2c230878900ce 0x1adc35c89ef0d0e 0x214441c8337057e 0x91e44f87f31122))) (q (q (w 0x30ec5c3816318c5 0x22040e089c9048e 0xc142e980350fe6 0x1174176854d10ea) (w 0x219c011802d00c2 0x9ac64b822482c7 0x91e4488a0f0d6a 0x159c518896d17c5)) (q (w 0x11d423d89ef0d0e 0x325c57386b70d72 0x1d343838331044a 0xe0c5f58271048e) (w 0x272403383210656 0x219c02b889f066e 0xbfc17c87891072 0xbb42a681c102c6))))) (q (q (q (q (w 0x21d442888910fe6 0x18401680231102 0x115c516416388ba 0x2a4438584cb048f) (w 0x217c368842700ce 0x9ae5c78337155e 0x1bd422b87090995 0x109c0338a9104ba)) (q (w 0x9fc442886b0382 0x17445e1426b84d6 0x2abc22a85b3064e 0x1b3c1d087310936) (w 0x265463c80cf1752 0x109c03389df04ba 0x9ac00d8c3f10be 0x8c2135c54d04fe))) (q (q (w 0x21342af832f130a 0x285c02b883d0463 0x14041358831106a 0xbe417f8163005a) (w 0x272403082f30a9a 0x6c3c642ed8046 0x1e0c071877f171e 0xbfc0b1802305da)) (q (w 0x38e03082f30a9a 0x1b82176c5670799 0x4c2182c337152a 0xc14176810301a6) (w 0x81c19b84270a52 0x107a098c17f08ea 0x1c3c44d85b31afa 0x1a1434488bb0e56)))) (q (q (q (w 0xf7437743058d02 0x4be069812f00b2 0x4cc44b8a29083d 0x320219dc207066e) (w 0xcec34083051226 0x2e2c23a8131025e 0x4be19b855f02fe 0x14a421380570fee)) (q (w 0x1fac3b987e10fce 0x8c07187ef0fc6 0xbe417f8163005a 0x38e03082f30a9a) (w 0x1e4a098c0d71b09 0x1cbc2f8430589d2 0xcee31d82e505d2 0x25f21a1c02b0a99))) (q (q (w 0xdee15689eb1486 0x21c9c1090d79 0x28044f7870f07d2 0xf7434286890946) (w 0x19c5188b3d0e46 0x109c43e88470a02 0x6011885f02c6 0x20c400080fd0675)) (q (w 0x4b413580e300c2 0xb40b189c90576 0x22b457d40018046 0x704280823118fa) (w 0x1e52118c163084e 0x1ebc1d6c76b11ce 0x226403382ed0946 0x1eac0c980d301b2))))))))) (q (q (q (q (q (q (q (q (w 0xe4c3e0883d01ae 0x26ac1d642ed884e 0x64c17686e90d12 0x1f0441e80d70f56) (w 0x4d2176c4270726 0x216417683ad943a 0x70409682bb00ae 0xeb2176c067084e)) (q (w 0x5ba1d6c0670382 0x2d0c32887d91846 0x2ea40b7c35b0936 0x21ac32383ad019e) (w 0x38c2f482ed105a 0x4b413580010462 0x272401681630576 0x191c0b742ed8046))) (q (q (w 0x33c416886b1752 0x15c19d883c82df 0x3f409682bb02de 0x1adc500897882df) (w 0x19c174879d03ca 0x184176816f01fa 0x9ac000823101c6 0xb40b182bb025a)) (q (w 0x30da000c0231392 0x2e3c435416f806a 0x2e3c2374231905a 0x8c016816f0146) (w 0x1e0a051c00102c6 0x4051816f88c2 0x9bc4ea40a38046 0x2134193863b0716)))) (q (q (q (w 0x109c61b84a90abe 0x11843b7426b88de 0x64c31d838c85db 0xc9c1a084610eda) (w 0x9ac176846f109a 0x9ae4e48c37006a 0xbb631d87d10be1 0xb4071800104d5)) (q (w 0x5bc05181630046 0x1f9a000c0230002 0x14a409740a3806a 0x22f439d412f884e) (w 0x694057416f8996 0x11fc057c79305da 0x1dcc213855f12ee 0x9ac1a080ae84d7))) (q (q (w 0x11843b9812f0fc2 0x1f9c3f187ef00c2 0x38c15d80a30fee 0x8c00087eb02c6) (w 0x49c1824001805a 0xab40f68a430fee 0x2df455c40a38fd6 0xab405187e106f6)) (q (w 0xab409e82de8147 0x9fc21385ae815f 0x195a097c8310f46 0x1e6c0d9426b88fe) (w 0x1db20d9c55f04d6 0x6ce0d9826b89d2 0x20a441a810d0f31 0x118409781b30ef2))))) (q (q (q (q (w 0x2bc1568a43024e 0x1a1443f410d8146 0x5d441e806704ba 0x2bc051810d110a) (w 0x20ac393410d83da 0x27040dc84271952 0x14ac2af877f0022 0x20b442f886b0056)) (q (w 0x28c0f680af021a 0x8c07180010a9a 0x60b18061005a 0x161c1e28bbd0c59) (w 0x1c9c10584f11952 0x79454a869d0df2 0x26344e082e30372 0x27ac5fe80ed064e))) (q (q (w 0x72c60680c501fa 0x290c436855f0a56 0x463f4827f055a 0x2a5419e81270f41) (w 0xab42958b0b0d3a 0x33c2ab40a384fe 0x6e44d789c1064e 0x21b400887810146)) (q (w 0x1fa413f82ad1486 0x4642e80af105e 0x2174008803510f1 0x28e0ad81668023) (w 0x1a0434e8c4b0d2d 0x20ac03381c10a56 0x1404426832f10ba 0x1e040e0852b10e2)))) (q (q (q (w 0x442a687e908c2 0x58c2af802d00c2 0x1174011800110da 0x21e400d885c815f) (w 0x4423080af018b 0x4011816300c2 0x312008c02d08ba 0xbe42a6882f171e)) (q (w 0x1fa400882ff05e6 0x11740b1800110da 0x6011802d00c2 0xd40a083370dfd) (w 0x84450086cf040a 0x14bc0e0827d00ca 0x19144b3401190da 0x140402d8c710d2a))) (q (q (w 0xb629781c100ce 0x4d45a481031889 0x2afc2ea851280b7 0x1d1403f8b1b1436) (w 0x33c0698c450066 0xb41d083a500b6 0x9bc0f281910ce6 0x30c4585820d0f6e)) (q (w 0x1404340869d0dc2 0x14bc0e088431032 0x1d8c3ff806710ba 0x14fc23087810022) (w 0x21b401a8141066e 0x814011885d0002 0x1e040338adb0f42 0x8c43681c108c2)))))) (q (q (q (q (q (w 0xbe43278ad68023 0x20640008011105e 0x442f687e88023 0x27fa008c0011032) (w 0x2064008854d05e6 0x136a008c45d0002 0x600880010a7e 0xa22008c4471345)) (q (w 0x1ffc34040238b26 0x244c64b402d866e 0x16e2f38000806b 0x28b2030c5b709f1) (w 0x1b52057c33d00ce 0x13e439283a917a2 0x23c2062c1d509c6 0xeec22d40e38506))) (q (q (w 0x11d44af410d8226 0x4be2f3877e8227 0x2bc20a0c05b186d 0x362c288415b922a) (w 0x2e720b1c555045e 0x170405f41678b32 0x72e4cc87248367 0x41a0f6c1c10e91)) (q (w 0x241ce4107821e 0x164460e834a8417 0xa2613f86a08423 0x217216fc00d08c9) (w 0x3c16f42ed8b8e 0x219c2fb882c85bf 0x72a176c14105da 0x20e5c53b09c6)))) (q (q (q (w 0x6f217fc45d06de 0x14ec16c41bd84f2 0x153417f81410056 0x42f381b50fce) (w 0x6f44ab875a8057 0x22e42b341bd8a6a 0xc9213cc4a7076a 0x8bc22182af1042)) (q (w 0x305c2c98211139e 0x171c271866b16fe 0x15340a0800105ae 0x84602d853f05fe) (w 0xac26082ed0a99 0x16c10887e705fe 0xbb62fb81408423 0xc1c48c82270045))) (q (q (w 0x8e17f82110a9a 0xc1c01180f71a0d 0x2dfa011c2110a9a 0xbfc27181d500c2) (w 0x8c2a1854d123a 0x166c68340238422 0x1534183806181ee 0x3dc2a643058422)) (q (w 0x1284213816e81ef 0x18b4433886b10be 0x3dc167832706c2 0xc1409485cf0bae) (w 0x1534183805b05fe 0x8e01182110a86 0xc1c17f806116fd 0x8e01182110a9a))))) (q (q (q (q (w 0x219a030c00d0415 0x20b43f382ed0b6a 0x15340a0805b0b8e 0x27fa094c02b05fe) (w 0x5be094854d060e 0x150c2a683070189 0x219c274885e818b 0x82e435879f105a)) (q (w 0x5bc681805b018a 0xbfc2a681290a86 0xb7a011c0230056 0x18bc155861908d2) (w 0x2ea46c1402b8be6 0x2a043f3849b00ce 0xaec02b885f036a 0x3160a0812d0046))) (q (q (w 0x150c26d8cab10cd 0x4e448580670fce 0x1ae448986870d96 0xcd4080810b0582) (w 0x204c5d4879f16da 0x2174431800105ae 0x15c062882d08ba 0x50409680230576)) (q (w 0x3162f9862f19ba 0x27441098d610401 0x10442ce8b810203 0x1c9459885790c26) (w 0x113c2438497168e 0x21745bf800105ae 0x8c15d805708ba 0x4a60628141025a)))) (q (q (q (w 0xb5c208859d0201 0x40601182bb0002 0x138c002825109b1 0x15dc18d815682df) (w 0x8bc46b893b0056 0x55e29d84e319a6 0x84622185f51719 0x84403c85771661)) (q (w 0x2c0ab822d0572 0x5bc0ee821319ca 0xb5c5c08cd30202 0x8c15d80570002) (w 0x14ec2718141025a 0x21742128b7f0c5e 0xaec02b80c508ba 0x4a40a0812d0046))) (q (q (w 0x55e6bc80c48203 0xae432383490c31 0x1364176800b105a 0x15c00082d70fce) (w 0x50409680230576 0xaa005c53b09c6 0x29340b1416f8636 0x248c005816f0aaa)) (q (w 0x2cc42fa82110196 0x1c94461844b02ae 0x219c09481010396 0x14ec22e885d084a) (w 0x416b80c509c6 0x4b401182bb00ae 0x127416f400b8282 0x27843ed40c58916))))))) (q (q (q (q (q (q (w 0x32e06c805f12da 0x40608581eb1525 0x42e243849705bd 0x21ac0a0892f0045) (w 0x1bf2094c16d0016 0x7b408080d30642 0x19c2978d850382 0x32e06582d71026)) (q (w 0xcdc07dc0fb057d 0x4dc069805882af 0x1d242ae8c6a82c7 0x3ea0b7c337131e) (w 0x1e40e5855d0372 0xddc3da861d1662 0x138c094879f02de 0x21ac6bc83370a76))) (q (q (w 0x3ee00080230016 0x19c51880510d09 0x16d40da88670fce 0x117442e8001020e) (w 0x14607d882d0282 0x137400280c71661 0x35e431d81b5182e 0x8c15d800105ae)) (q (w 0x21745bf853b09c6 0x14407d882d08ba 0x117426d885c80a3 0x24b430240c78a7e) (w 0x79c64a89fc81f7 0x404069832f133e 0x7046c2884d037a 0x157c29482d71026)))) (q (q (q (w 0x41e02c81368203 0xb6c06986890d52 0x7143a7837506e2 0x55c2b2898f01f6) (w 0x1f9c0da882d066e 0x109c2af82070202 0x14442f80c710ce 0x21ac431845d10ba)) (q (w 0x401182d71026 0x602d800b0282 0x2e06b8d510435 0x2cfa011c3070a99) (w 0x1f9a028c191023a 0xd4c2a6405b8bc6 0x3ee23f8960818f 0x1fb2080c3d51265))) (q (q (w 0x40202dc00100b6 0x2a7c2a64129890e 0x5be25e8c9a8283 0x50a0dac4bd013d) (w 0x14242a641438926 0x71602c896c837b 0x1aca0e5c4a7160d 0x197c2a641e7866e)) (q (w 0x7b6158854c83d7 0x2eaa103c4751305 0xc0c2a642118c6e 0x7360e6854c8427) (w 0x1532128c2d10a99 0xbcc2a642ab859e 0xae6169854c8563 0x1532167c2d50a99))))) (q (q (q (q (w 0x39c2a640f381e6 0x3b6076854c81cf 0x1532164c2c90a99 0xc042a640f981f2) (w 0x74e0e9854c85a3 0x1532169c2ef0a99 0xab42a642d585e2 0xb6e15d8364855b)) (q (w 0x1532157c2af0a99 0xaec18b41d583aa 0xbbe15d831085db 0x78a0eec2bb03b9) (w 0xaec0ef41e38576 0xbc615d836883bf 0x1532179c9cf0a99 0x265c2a642ff9382))) (q (q (w 0xc0e484854c8603 0x1532182ca8d0a99 0x254c2a6430793da 0xc5e53c854c8623) (w 0x1532192ca250a99 0x238c2a640db81b6 0x49e093854c8677 0x15321a4c9290a99)) (q (w 0x2fdc2a6434b9816 0xb6616c854c86a7 0x15321adc2bb18a5 0x156c2a64361997e) (w 0xda6616854c86cb 0x15321b7cca10a99 0x33842a643718f9e 0xdde45a854c86eb)))) (q (q (q (w 0x153202bc2bb00ad 0x1b0c2a6437b90fe 0xb36166854c874b 0x153200dc2bb0035) (w 0xaec18e40f181e2 0xf06483854c863b 0x15321e2c2bb17cd 0x1dc2a642238446)) (q (w 0x98e15d826280ef 0x93212cc2590a99 0x2f942a6424d8576 0xf2651e854c878f) (w 0x24a1e6c4d70a99 0x4942a640938576 0x6de0db854c824b 0x153215dc9b70a99))) (q (q (w 0xda41aa416582ca 0x83c51f83ca86d3 0x48c09087208797 0x281c1c28cd087af) (w 0x2c2c27f8c3e870b 0xe141c7826f0b7a 0x1f9c1fb83fb078a 0x11142b68d6c878b)) (q (w 0xf140b888c9070a 0x12e457480cf06a2 0x13845988c1b086a 0x1a2c3bf8491068a) (w 0x194c0d488ff0fce 0x337c2f587410d4a 0x86c3bf438590ce 0x15c4435879f08be)))))) (q (q (q (q (q (w 0xe142f58741137e 0x217c17a821e870b 0x14dc29688610fce 0x219c1c2821f8a46) (w 0x6e407e8ca4870b 0x1a243528251177e 0x2d9c5748741019e 0x18e0318261055a)) (q (w 0x1d8403183690fcd 0xdc40d681af0efe 0x18e433821f070a 0x21841be85e5142d) (w 0x126416f41ad8002 0x175427e421f8912 0xdc603383c286d3 0x21720b0c00102c1))) (q (q (w 0x17943bb438588be 0xf1655e88688787 0x26421fbc6790159 0xcb406f43f98506) (w 0xcb60ca8c1a81bf 0x20e21ffc0770685 0x14b429888310dae 0x512208c0011076)) (q (w 0x28c0b8441f81ba 0xd62051c22906ae 0x18fc5af43598c6a 0xfac2b44425853e) (w 0xfae19b86070aca 0xe22223c2410605 0xe2a22bc28b0356 0x2182146c63f051a)))) (q (q (q (w 0x21a2232c00102f2 0x167c1a7446f82c2 0x17cc30a8617018a 0xf5421e80b688e3) (w 0x14403f88c907b2 0x684003800501d2 0x21a40968c3680a3 0xf32074c5e1016f)) (q (w 0x30221ecc0b70bd2 0x12840d1838b064e 0x2bcc1b689e90f86 0xd5417b83850c7e) (w 0x2cbc41680b710ce 0x24d4435436d816e 0xd52245ca83140e 0x1c2c33d449d8b1e))) (q (q (w 0x17ac151873f0ec2 0x122c49785190f3e 0x21ac59483ff01a2 0x12743158a7b0942) (w 0x21743bf87e70c7e 0x145c2e28d1081a3 0x173c2ee886103fa 0x3442cb8b950c4e)) (q (w 0x18c1b688670c7e 0x8e2068cb2f105a 0xd942458597150e 0x18c42e80d1084a) (w 0x219c416863f165e 0x304a031c36d0efe 0x2e946c240d1835a 0x1dfc2cb8625140e))))) (q (q (q (q (w 0x2a4c09242398fce 0xb940f280fd02fa 0x318c31585d305c6 0x217c1c583910472) (w 0x3443f385f10b7a 0x18fc0d6877f164e 0x21a4000886102f2 0x219c416836d00c6)) (q (w 0x3461398cda80c7 0x1e12092c341144d 0x177c3cf42398786 0x111422180608547) (w 0xd96026858080c3 0xda21b6c5e310d1 0xc9c55743698aba 0xffe15882cc8787))) (q (q (w 0x1592212c63d173d 0x8de19b8383046e 0x16e152805b0fe9 0x1f2152c643087d) (w 0x10742d4407d8856 0x122e5588138887f 0x50e20083370285 0x2f5a24ecb7110d1)) (q (w 0x135e16b84c388ba 0x2a6a184c30900b5 0x178423744d98036 0x358c1ad861888df) (w 0xb74591435b8be6 0x191c4d041f183e2 0xac415680010cd2 0x2cd4575879e89b7)))) (q (q (q (w 0x15141a1806710be 0x21742f480b70efe 0x1e7c24d88d508ba 0x21741a18067166a) (w 0x1dfc2a2885f08ba 0x25e2270c5e9016e 0x1a2435281390362 0x2a642ae84ed0e2e)) (q (w 0x1dfc41f886300ce 0x147432185e9016e 0xc9c0e0800110c2 0xcd43cf83330652) (w 0x3646c08cac8363 0xc9c480885f0362 0x6c62f480b70efe 0x17606c805d1291))) (q (q (w 0x2dc3bf80671291 0x30fc0d8c1b10bd2 0x2e92194c2051202 0x17a405b83290936) (w 0x2bac5d2432991aa 0x6c419485e9016e 0x15ac65882a48363 0x6c40dc8c3f0653)) (q (w 0xd0a0d8c4e1040a 0x17a405b877f0652 0x6c4102845d10ba 0x25bc1f3432989c2) (w 0x11043cf433380ce 0x1a1c3678a0b0936 0xf9c19986a31402 0xa9440b83290372)))))))) (q (q (q (q (q (q (w 0x13840d883430602 0x218441f8863040a 0x2dc3bf86430002 0x6c622e885d0bd2) (w 0x6c402d896508c9 0xa962d180628363 0x24c40b41b18362 0x1dfc000886102c2)) (q (w 0x24e0d685e9016e 0x19a2180c387102d 0x6c442e88db0126 0x136c5d283708127) (w 0x217402d81b110ce 0x17a405b877f16f6 0x205c247809308e6 0x252c4f1409382c2))) (q (q (w 0x9fc00088610a42 0x20b40d8886700b6 0x351434240938126 0x27cc4c381390a06) (w 0xca613f852100ce 0x11c2049c09302d9 0xdf416d89d30aba 0x20b40b083008667)) (q (w 0x284c42e84270666 0x89c43388610a3e 0x189c1348587045a 0x128400088f90be6) (w 0x350c0d88bb30056 0x4a425f42698c5e 0x6c42ff848f09e6 0x3162094c62f0126)))) (q (q (q (w 0x350c0498d2b0202 0x4060d8862f1766 0x31408082fd02f1 0x89c116802b05b6) (w 0x218447c8d431766 0x18bc04981b10002 0x20b2015c26906fa 0x4a2062c02b163e)) (q (w 0x20b4062862904d2 0xae31785f30056 0x31646b855d13a5 0x2ecc08585870942) (w 0x147c2f98d430c4e 0x219c213800110c2 0x18bc26b885d0362 0xac01182cd102e))) (q (q (w 0x484429402b8126 0x24e1a581eb0e3a 0x42a080cd5706a9 0x18c2d188db163e) (w 0x27a080c10106fa 0x1b4c308409f832e 0x1c2c39b88bb0e82 0x22fc68f41298e7e)) (q (w 0x3b406d886b08fe 0x1e7c1ec885f088e 0x2f5c0d587610346 0x20b403185e9123e) (w 0x14143cf40db816e 0x1c4c1b7417988fe 0xd543018a430e9a 0x3b42af8179055a))))) (q (q (q (q (w 0xe143e6844710d6 0x18c0748527102e 0xf6442f80b7025a 0x2de06d882d0426) (w 0x16e40db40db86fa 0x3b6110805a81d3 0x16a0bcc0c7059d 0x295c1c541b183aa)) (q (w 0xab45eb41b7845e 0x36a0eac46106ee 0x11845eb41eb8bbe 0x3f445987be8443) (w 0x36c09e8303060a 0x1ea209ec2ad0426 0x4f2134c47f08c2 0xc9c3038747116e))) (q (q (w 0x13d40f582690442 0xee40ea80c70cd2 0x290c230888d01b6 0xab410981d50c4a) (w 0x118443b81eb0442 0x16a06dc45f03d6 0x1034055406d80da 0x89c14b82a9017e)) (q (w 0x16a055c06f0356 0x101c2e5413d843a 0x324c2c7804f13d2 0x22320eac5390c7e) (w 0x60a0f5c51f0a62 0x21720c1c4bd157e 0xffc3df42139b2a 0x8763e087b50bbe)))) (q (q (q (w 0x88657480d50815 0x81a0cfc19f178d 0x46b942698926 0x11ba166c7210553) (w 0x468443018bce 0x15e09680568667 0x94a1b7c3d112d5 0x6943ca42538a5e)) (q (w 0xdde15683c686e3 0x19821c3c5531879 0x148406843c78aa2 0x1600280aa81a3) (w 0x1d42055c3370749 0x64c1d843a580fe 0xf66253860a8763 0x289a1f3c00112f5))) (q (q (w 0x3d40c14407866e 0x1f6298807c8307 0x2852071c42d01c5 0x158400b440d8c62) (w 0x10b60c885fc802f 0x16a0fdc00103f5 0xa4402d44418a92 0xa4e149805a8523)) (q (w 0x16a14ac29500b5 0x73402d41cf839e 0xa16142805a839b 0x16a14ec29d00b5) (w 0x151c02d429f853e 0x11be29e805a888f 0x16a238c54100b5 0xc2c02d42fd85fa)))))) (q (q (q (q (q (w 0xbd617a805a8617 0x16a168c2d100b5 0xa1c02d42a18542 0x85610a805a850f) (w 0x16a03ac07500b5 0x1c402d407380e6 0x1ae035805a80e3 0x16a0e9c1d300b5)) (q (w 0xb4c02d42fb85f6 0x7ce0f9805a85a7 0x16a0fac1f500b5 0x74402d41f983f2) (w 0x75e0eb805a83a3 0x16a10bc21700b5 0x8c02d41f783ee 0x16e10c805a8047))) (q (q (w 0x80a100c2050401 0x8140f04203840a 0x77610281dc83c3 0x77a0f1c20503c5) (w 0x81418a41df840a 0xa9e10282a68433 0xbb218ac2050a95 0x81417742ed840a)) (q (w 0xbbe23a8aac840b 0x144a26dc1b109f5 0xc2452744e183f2 0x257456582c489cf) (w 0xd0423f897689d3 0x13a40dc895a89d7 0xb5407844e99176 0xdc41b40f1855a)))) (q (q (q (w 0x19b412984d5192e 0x2792276c0670382 0x215a166c721059a 0x4a2154c7210552) (w 0x100439b88bb0926 0x4a639f870b099a 0x2fa200c56f1631 0x124e040829300e2)) (q (w 0x1e121f3c59b07cd 0x35a2278c00108c2 0x21dc44e8559084e 0x7e417a82e289e7) (w 0x15b41d484fe89eb 0xa7c32985cc89f3 0xf541b7835489ff 0x3462280c53103b2))) (q (q (w 0x6a415488c9143e 0x11543d485d9088a 0x123443480cf01ae 0x15dc3c8845f0f16) (w 0x13ec0d881d709ee 0x14d428c83a909c6 0x14041ea836f113a 0x1341ef450988ba)) (q (w 0x142e27082f51436 0x142c41285091469 0x117c3c5886907a2 0x13ec0d881b90af6) (w 0xf541b7889d0a6a 0xea428c84e309ee 0x2282284c50108ba 0x6c4284841102ae))))) (q (q (q (w 0x14d42ae85770372 0x138c44e84f709f6 0x14641ea83d106de 0x55e22e85010752) (w 0x33b43df8c2f0ed1 0xb1435c86871a6a 0x33c3c5883b066e 0x175434688a109fe)) (q (w 0x6e40d880790b9e 0x227421a84f90ada 0x55c44681eb0a4a 0xf4428c850110d2) (w 0x117c24683a907aa 0x11741e2415788ba 0x13fe04c82028823 0x22ba1f7c3ef16a1))) (q (q (w 0x140625084b91aba 0xb8a21fc589087d 0xfe43b4450983ee 0x286c02180490172) (w 0x227427183d109c2 0x24842b9404388de 0x286c0268a37042e 0x20940fc84e10086)) (q (w 0x1e442bd88a10bce 0x136c27d855d0aee 0xf4423780791a1e 0xf541b784e310d2) (w 0x10e1d4845d0822 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,19949194611137382822494212),(2,58337054081508224680427653),(4,119860593524869),(5,4611924725152235044872),(6,119860593524871),(7,119860593524883),(8,633901471333153050184327233701),(10,4169401036213244305413),(11,99143871261571439259074609),(13,1139537709519003701),(17,136901613223976),(19,8117414157133615939717),(21,16980582486),(22,10367633174907889033257),(26,1878069768050090020),(31,101167351799943),(32,1085489568940482612),(33,8449622208383128444968),(35,67103426606789407144091783),(39,132506655170766),(40,39881383678047928786774250131914031237),(42,1261021641035620359),(43,1139537705156648985),(44,1787965337627672585),(45,6789194543930004275240),(46,2213848002167801323525),(48,14161658060),(49,7516897344),(53,79723788034088),(54,84121834545192),(56,79723788017704),(57,84121834528808),(58,84122371432488),(59,127008962437172),(60,8707908163813708087502),(61,53171412006145085557781410714598129673),(62,544741980111174542949083193361),(71,41210530509533317509903960959219826808),(72,108313439240333),(73,75264487532408351403049012),(75,1603350193800781901),(79,8191286701271349903505),(80,1040455770481877135),(81,477897147109524877472645136524),(82,7600927853712000549007),(83,113260906021007),(84,16913465468),(85,6789203543979815608381),(87,37783101119874337782046742),(89,1040455772629557383),(91,84118411411508),(98,5132066190358526275053957432459344),(99,106115556941876),(100,19949194611138482535448580),(101,309517050082099923503146147865),(104,13577312601638340780073),(109,12953264180),(110,9150292209824074612856),(111,15089999660526313381934),(113,4169401061503622676497),(115,10000425012),(116,9335079428127294914612),(118,8560118009300698333224),(120,103366375186484),(121,86321663090740),(123,10537312308),(124,10000310324),(125,563003285104459805),(128,139101173915734),(131,14647975838706609340434),(133,139104328851662),(134,1540282755446136839),(137,4612122919274396909628),(138,212945636025492529259076435972),(146,1878069767647240212),(147,828760199649271860),(148,933444572132135927281867038780),(149,100066162565253),(151,10200997912),(152,454892702174257177),(158,8560118003803140194344),(160,846777896961876020),(161,7708107968795214563182757821292597),(165,986375740105891990),(166,2150158270771006118239077379776518),(170,7121289989798958989465),(171,125909182554217),(173,517249969199440316075822910370519823327278),(176,16710811703),(177,119996218070699937080983573),(178,1121528811319722036),(179,140752992346319),(182,16710893654),(183,1126013717034819734),(186,16912449560),(188,7121271964953813876788),(189,72542818022805739064574084),(191,37783101282034714921148469),(193,8227964015537009295493),(194,7121159369465303056526),(198,39881687938962269253581582750819991698),(205,131951932645510),(207,1013430876397641887),(214,136902151184470),(216,125905154768936),(217,636374026791797746632246788232),(218,932333094467453073),(219,77380476696671216616276140),(222,3732404118460760474107254697328692),(225,195719848075269),(226,119996218070699937080950789),(227,8117414157133750182035),(228,10773348923201055662084),(229,193520556761167),(230,95118829191208),(231,95118829854760),(232,125905692565544),(233,90718635196456),(234,132506655170753),(235,125905155432488),(236,16107118704),(237,8892344075504718160017),(238,774709854475821097),(239,1026915284113858601),(240,1026915284114505769),(241,1026911433608568873),(243,1265580219130355732),(245,136354877808745),(246,12013690932),(247,89464348038143194538647559),(248,58488567378209362450399145763029745695),(249,100617059360808),(250,127005338427432),(251,100616522227752),(252,127005875298344),(253,4685803655132672480905926376882296),(256,819750800901324841),(257,1035923583015108649),(258,7084382990301290471465),(259,563003286044237884),(260,16980517069),(261,76171182099803297217781846),(264,136905372590239),(265,15436873824),(266,128104984272936),(268,9150449853405433364521),(269,1387177408263856153),(270,824245601549320222),(271,131956228079773),(272,2454434025279854992525379355516953),(273,106115154108468),(274,32038858770779428822024222),(277,633898146676441616215547707565),(279,12483674284),(280,76169410694408231476174889),(281,11807303351597028188180),(282,1711436584655921197),(283,14020966716623857033261),(284,126456052252696),(285,1031448572636569773),(286,101167351906356),(288,824242854582845526),(289,1117016417478754424),(291,2292147520116859287201885414694920),(292,8191196629828961017998),(293,4612194980714980483092),(294,5111761502976050173704969630416949),(296,828760198978109492),(297,10920927384338631565337),(300,1031425481684066356),(302,128452537753131901211975688),(304,106115288719412),(305,1711473419906539573),(308,1711436584387829820),(309,386283236050378982394293657624),(310,1040428282691240078),(314,8855450571411964747933),(316,3837359664329499262984),(322,106114751782952),(323,97318524297256),(324,11806479219254303727645),(326,1085473625686343855),(327,132503634845841),(328,106114751766568),(329,97318390079528),(330,132503030833192),(334,106114751537192),(335,132504104607784),(336,132503030603816),(337,10469974044),(338,16173940800),(339,8855234388183684874281),(340,80273342496888),(341,846777896961998900),(342,12282388532),(343,12550823988),(344,136901614297140),(348,846774597487591476),(349,9445602261633181294644),(355,8117414155484079988869),(356,103916265185332),(357,4169256927622238248980),(358,9798992004),(359,846777896022474804),(360,106115287646248),(361,101717106917416),(362,101717107744820),(364,136904768495668),(365,7084401006900166230069),(366,193520556695583),(367,131956026753228),(371,34155364430349063527063577),(374,9150449853403419287593),(375,1585335794821455903),(376,1135012671898484789),(377,103915527053364),(378,106115288719400),(381,101717107744808),(382,136901614297128),(383,1121496923536261172),(384,55),(385,106115154231348),(386,100615985504308),(387,828760199582089268),(388,106115288473640),(389,136902151184424),(390,833250051756654632),(391,6161667413321164464150),(392,139100905914420),(393,689131017068421206),(394,1080992019110461481),(395,9445872480361213517876),(398,5111711971772292256281481385705525),(399,1013423726283374737),(400,37782769078483210838769672),(401,15301812324),(402,614075085788296564800222068788),(404,34155954870277359087591444),(405,1445711009750097961),(406,77380144799411770892738717),(408,479170744280076426255796059554922390429727),(409,141303955112000),(412,132506655138011),(413,139102986444852),(417,8412152194057900466201),(418,17181712603),(420,9445872513899069415476),(421,136901479686196),(422,1121518365959446678),(423,139100905914525),(424,68009641239055924328562821),(425,1121496923536334900),(426,1884281),(428,139101174431917),(429,633901773527678430297696993333),(430,8449347462419258081413),(431,10201538584),(432,1139543211775852596),(434,109413689344135),(435,15973728443),(436,8449599685440142737517),(437,9261130317296189997108),(438,16643981415),(439,1085494519159013581),(440,1153027619828244625),(442,9150616485490188025908),(443,106115154362420),(445,10331005444217588883464),(450,10268442710),(451,4095636594410358423596),(457,3579060207450451075097),(459,34156213156237184156172336),(460,12101528030948404568089),(461,136352327458880),(462,116008275722372),(463,633894519456098771227775443104),(466,66800272769640569601327237),(467,1459221259950268420),(470,3726481016211246333972),(472,67102504229048926839382158),(479,12027736550504854511622),(480,103366442246196),(481,1441255792191217705),(482,16644882552),(483,33853944789819433645621292),(484,100616321048628),(485,54504352009753514187822073206347735048),(486,136354810478644),(487,15053020595190753755202),(489,8191129075284660371601),(491,824246153117728854),(492,468427693399597064),(493,567044850418962585529831628948),(494,53332153065494),(495,1040432681274671254),(497,6652887871751647589935397692555268),(499,8855477610054709412015),(500,12987985065750416695304),(501,940944446718664416743829970988),(503,4462645154196284682130860201312391),(504,594278926303732231058777817224),(505,391842307055493139),(507,15975240682192081371144),(511,139104932519988),(512,1085494519158644900),(513,13577312604388730724400),(514,13577312602189103489072),(515,1878069768452743188),(517,2454434025279854992525379355484164),(518,16980517102),(519,16778846342),(520,15436882040),(521,8302034753246813757597),(524,544992736026787920),(527,5030493192002897036437608471773304),(528,193522435891277),(530,16175079631),(534,477901681466796651469736124556),(537,5111763974927156791759565879345288),(543,13577312604388730921039),(544,136905372803112),(547,136904835899432),(555,7121289990348647637137),(562,16711598166),(567,128108608659496),(568,132506789404712),(571,1585320401255981085),(574,13577312605487772336169),(576,262472305979671133941301526556),(577,307041169708493860410606764060),(578,1135012671898640540),(581,202861573210120),(583,139103321989206),(585,7674624745369370665000),(586,139103724904605),(590,12618689905102531837974),(591,66497856833787026402918545),(600,262472003637517751443241058334),(601,123710025072726),(602,49183545378064469805294304435057606662),(603,1139548160517324957),(609,1843382),(610,933482351654335229949452615728),(616,7563903741933061734533),(618,10920927384338698674184),(619,1843255),(620,9335169477575558488117),(621,8560320698773867495464),(622,17181663391),(623,123615100264526885496700934),(624,8560329705973257527336),(626,15436906723),(627,9445602257234933522472),(628,8458527445006288408157860892475445),(629,4612172460518827008029),(630,34714098604284611795312093153019641677493777350660),(631,126454038454296),(632,16710942744),(633,500937685973619976815002565263087681151017),(634,1040437629077045288),(636,1085495068914720932),(639,69519654846967387146805289),(640,614086269790690275904240951304),(642,106115154288692),(644,828762948696596520),(645,574474002033355361343142985768),(650,544992731194359816),(653,107599010140683813456879657),(665,544997681681367081),(684,139104060407996),(689,309519165997544756919495245870),(696,139103321989303),(697,1017928976788996268),(702,1139547059999326328),(705,1135039063399170220),(706,8707854109071897665669),(714,126458937671767),(723,12101951378110745485337),(727,4612122911576070422557),(737,194066553970710),(738,14966907031),(746,124809335308436),(774,130856783298732),(775,3837283093786361233416),(782,14698143901),(786,106115557081140),(796,1044962122512392367),(804,270245116646727702),(805,950360688727080999),(811,37783101313557161721536541),(812,228702781145136),(814,15973769438),(817,1823994134176776196),(819,1139533316103979094),(820,139101174472756),(823,137454121574547),(824,11843318661460032880688),(825,100615985537171),(826,9335178533711067709628),(827,3481873),(829,193520556818449),(833,3579082717203525869585),(835,3514649),(836,3547417),(840,3252517),(844,1445714860993978404),(850,3547433),(852,1783483730447679532),(854,1387177408263987241),(861,37783101282031963524636692),(867,3800466176179530096665),(868,270245116378267668),(873,3547457),(876,3252549),(879,2810185),(881,1661885442473639944),(882,12654975394653657178120),(883,113260906135695),(885,626473226597592412882832957588),(886,14942340130748496445506),(887,14610298737421724516418),(890,31433842382078812268707848),(891,6789122479188067024919),(895,1441187618913329169),(901,3514721),(904,3416421),(908,13135667104731418599501),(910,131951194325124),(912,80273342496854),(913,3579091732647842619414),(917,3481969),(921,37781330178397317089099784),(924,544992733879042096),(925,1711436585461653564),(929,7637744768020833730696),(933,9445818439364708130973),(938,725163654659670032),(957,548888),(968,138554573168781),(993,16980517095),(994,2150098845719631791801134525636612),(996,13577366650332836798481),(997,1387164214594281513),(1016,1121528813735911607),(1023,1878056573977665577),(1028,500914421643819640010504582637496452988972),(1034,1117012568181407864),(1040,124258908332187),(1058,9150409303414520447096),(1060,238048294379556),(1062,4612194980714644938793),(1063,140754468700333),(1069,544992733879058492),(1074,1585329197751713884),(1081,12101532530699741241369),(1097,66528037576798),(1099,15089828501747556081668),(1101,1711436585125765173),(1111,3468379737509561810952),(1112,3579060201952221798408),(1115,3383639),(1117,3416445),(1119,1589839395522650204),(1122,131401304367238),(1123,1071984270166614182),(1124,544759509646406076895413289100),(1125,140754468831452),(1127,1387177409069359124),(1128,981885336094474395),(1129,12618009843414641926169),(1130,139104932823228),(1131,139104932954332),(1132,136349643104280),(1138,3837283093786361249800),(1139,141295566651456),(1140,140754267545831),(1142,26296350433634148675690504),(1143,2892097),(1146,12886392896),(1149,4169432588352093732872),(1150,4169428084752600719382),(1154,262470492037476332793191841836),(1158,8892199939422968602777),(1161,3416373),(1163,1585335795895246877),(1165,139104932921528),(1170,16980385980),(1171,9187564042126802657476),(1179,9445872513900143747292),(1180,16980582495),(1181,17181941982),(1183,1878104955240751145),(1184,3449161),(1185,31435650401719606072344584),(1186,3837359667078345834504),(1187,3837359668177857462280),(1190,12986944727638283509791),(1194,3449129),(1199,4612122919274464018492),(1204,229256563884092),(1208,1126024165750956215),(1209,16644243553),(1210,4169428084752130498582),(1212,10920927384338228887560),(1213,9150666055327424430272),(1215,193521630584924),(1216,9445602257236074430621),(1217,563003286044246076),(1219,4169180355983011160084),(1220,15033876576),(1221,1711436585126076507),(1222,16845750444),(1223,563009331411796028),(1224,563009331411722288),(1225,3514697),(1229,9445602261634255151261),(1230,1585329197751713809),(1231,1787965337157812228),(1234,13614165527149926465544),(1235,10920940892388331929625),(1236,8191196629828961018006),(1240,10920981424784978264089),(1244,12101573072442370629640),(1245,12101573072442370629657),(1247,3547445),(1250,12101573076292473503812),(1253,932341340871843994),(1254,1044962122512515238),(1257,34156213174255431157792848),(1260,1157562008733712484),(1261,136902083346496),(1262,1139534964633067703),(1267,86871620378757),(1268,132506654875825),(1271,3481929),(1276,1441214007528095761),(1280,3481897),(1281,2433305),(1282,6937173413731375961323562964074583),(1283,106115557081245),(1284,15973703839),(1287,3449113),(1289,140754267414687),(1290,17181941998),(1293,13826056326),(1295,1040432131183206535),(1301,1044961022799282309),(1302,34154552751081375735660552),(1303,2398346971949840908296),(1304,153934379556886),(1305,1153060609472299128),(1306,3209981195944441618452),(1309,9445818439364708139165),(1313,1040432681274720431),(1314,9224218816401005338781),(1319,9445602261634255134873),(1320,1153052361994322086),(1324,828762948428464278),(1326,4612194980717128286268),(1331,1076461478293684399),(1332,1261055727171264537),(1333,16779034735),(1335,1445724207446794300),(1336,67102172214685994126139542),(1338,66497856797758229383905413),(1341,16980492481),(1349,140753663410348),(1351,1130533264211607716),(1352,279803768539670353421751623705),(1355,1661896989560578108),(1356,1153060608666992797),(1357,136354877866071),(1360,111225344855152483302383633),(1361,12101573076292473487368),(1365,106115355779217),(1367,1441214007528095785),(1369,9150454357554480742416),(1370,208924121587772),(1371,1117018059497611305),(1373,5030587275445956498801798342017144),(1374,16644882519),(1375,121509860581509),(1378,9335178527112722612397),(1379,16980361409),(1380,10921017453581997211673),(1386,16980517086),(1389,2398315440155648008200),(1396,66523205148692),(1397,139104395698333),(1398,15436316700),(1401,132506655113409),(1403,9445872512799960735864),(1407,1441220604597854239),(1409,10920940888539839766533),(1410,138553901154391),(1412,89464348029139843910148101),(1413,10920940892388331913241),(1414,544992731194376212),(1416,8120721449),(1417,1085495069048881318),(1418,1337624618693206057),(1419,1585320400987488287),(1421,72845418376549429549342860),(1422,139104395952316),(1423,16980238529),(1426,16644833305),(1427,136905372770488),(1429,14905446628855839596585),(1431,1491065),(1433,3837359668177857445896),(1434,30527775260712291088408584),(1435,2398355985746165415956),(1437,132506050896044),(1438,3837283092686849622024),(1442,8080394567646874599564),(1446,563003286043983901),(1449,53171655395067583412431608611286155295),(1450,31433842382079911780335624),(1452,111225787599528250737033264),(1453,16980385951),(1454,14647012049144898576388),(1456,1585335794821480477),(1457,132504104681649),(1459,25233924137),(1460,4169401061502011777044),(1461,562979092425809942),(1462,292763114783580182),(1465,1153048510549385391),(1467,101167351906343),(1468,9445732870971788091549),(1469,16980123805),(1474,7121289991448763293841),(1476,279807093676109723846278717476),(1477,563012082338471996),(1478,1126026915805282482),(1479,4612194980714980483113),(1480,10330568524685056909337),(1482,140753663410351),(1488,140753462108319),(1490,702645110525304853),(1493,140753663287455),(1495,137454457438383),(1496,16644243480),(1497,16980582622),(1500,9335137996365948010660),(1503,153933305790481),(1506,9445746397715199426717),(1508,16643981367),(1511,13577312605488242237457),(1513,72845344589573134576918664),(1514,1843224),(1515,2031798),(1516,1441187619047645213),(1517,16980123743),(1518,139104396026076),(1519,136354475016279),(1525,1441220604597878837),(1526,15436906596),(1527,16644833376),(1532,25233924209),(1538,563003286044024861),(1539,10920940901734180749329),(1543,8523413684433733386406),(1544,136905372795064),(1548,1044962122310926470),(1550,125908712800453),(1551,13577312602188096593959),(1552,102816686727334),(1554,896317493198766215),(1555,138003474841748),(1556,131956831232041),(1559,1085491220019667089),(1560,1261055726500126728),(1563,16710811672),(1564,8053768216),(1568,51682885181447),(1570,402911604467305548626650698080924291088388),(1571,13577312605488242499632),(1572,136355548889175),(1573,1261055727171215367),(1576,869295345343078550),(1579,137454054547615),(1581,132507124900062),(1586,6789122481387425939592),(1588,132506655137951),(1594,126456722808896),(1596,1072087508490764745174706987016),(1602,869295344537772182),(1603,262474118076966323544475885574),(1606,4169401061503622676521),(1609,132506655170758),(1611,1387177408666705956),(1612,14610298723676822274079),(1619,9445818464107209818161),(1620,111225344855152482161532969),(1622,1261037035473543173),(1627,9445732866023918657689),(1629,122113314206249757130080309),(1632,59243416400319521383055493),(1634,17181687919),(1637,53199193144132843315757192),(1638,619042563678369188839767138457),(1643,828762947891486873),(1644,101167352135703),(1652,8117414157133615865989),(1653,15089733919008555704326),(1656,9150301217023463555192),(1657,9150598490336890331256),(1658,1117015316825890936),(1659,119687825583426245512011807),(1660,67405252188283597323616392),(1661,7121289990348714778769),(1669,1139536614974398628),(1670,1950106469487812616),(1671,1044961022799651021),(1672,138000991568022),(1673,123160269267102),(1675,1117016417612955768),(1676,136351656640599),(1681,4169256927621164466193),(1682,126456051843159),(1683,15436529751),(1688,116010826260646),(1693,13826056335),(1694,12101532540045590077457),(1695,1121528814003601508),(1696,12101573072442370629649),(1697,17181941967),(1700,9445872482560236576913),(1703,1080995317645164711),(1704,1391626030229389320),(1706,1117024664285020265),(1714,1116971880478351369),(1719,71334740861516989099909265),(1720,41210530464959013098370621046831374456),(1722,1004404982089474194),(1723,74959046177398833338679416),(1727,15089945617330784911409),(1732,1585320401457176585),(1738,126458870366295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2094274864b134d 0x3f4087891312aa 0x2abc51686cb0d9a 0xbb402b88a1066e) (w 0x1e2c033837d09c6 0x2bc3d4404984fe 0x342c16788a101ee 0x1bd451781b9064e)) (q (w 0x1dc4128219021e 0x10c033827f0092 0xea4434815706fa 0x2274271845f0f16) (w 0x11741ea841106de 0x2fc01e80ba8087 0x12603b8bd6807b 0x8ba03bc45d0822))) (q (q (w 0x17ec2cd8a07073e 0x2e627186290c56 0x145c11d82650ae5 0xb3419381ff071e) (w 0x113407a80e50d92 0x13f205dc4e3019e 0x19bc0ee88c907f6 0x2ec613835107b6)) (q (w 0x2e425c85010766 0xf5400587a90352 0xc04412806709c6 0x1dc3c580571142) (w 0x21a4320841108be 0x10c41d848d0752 0x141c688400b88ba 0x67c62b8ba11a1e)))) (q (q (q (w 0x2c07e81090f7e 0x21a418088250c82 0x138c22f878b091a 0x1174021883b0822) (w 0xc9c6b288ec8017 0x6a4464817107de 0x11543d48445073a 0x209451a80cf01ae)) (q (w 0x15ec0dc81d70a16 0x136c27d85770f22 0x2c23780791a1e 0x21a41e880431076) (w 0x117c3c5848d0752 0x138c1ea836f08ba 0xa40ee400b8822 0x10e27e83fd048a))) (q (q (w 0x10a02bc0f702f1 0x722021c4350ada 0x73c02d40198032 0x1e617b8a3a80ef) (w 0x321205cc0011b29 0x28aa05dc11f03ee 0x39623784e303ae 0xacc17481f3045d)) (q (w 0x7dc154411f85ca 0x55e17282e9056a 0x120bcc0b917bd 0xad462840058102) (w 0xa4403980768393 0x176415a8573059a 0x13d405d81f90bae 0x137c1e740778612))))) (q (q (q (q (w 0x85e2b18561192e 0x174c2eb840f181d 0x2ec0fc8227045a 0x72203bc07709ea) (w 0x11bc4e641198232 0x2ac55741c983f2 0x304210cc2d5055a 0x354416243098882)) (q (w 0x29640258202858b 0xa7c5b182991842 0xdda146c38b051a 0x77214cc62503e6) (w 0xa44117402f805e 0xe3c2fd859b06a3 0xaea1b7c6290c56 0xd1416f41af835e))) (q (q (w 0x134c1c8416782ce 0xacc11786290522 0xbd427a8b730ba6 0xd160d489808577) (w 0x3c00680090599 0x1722006c42f0013 0x10a007c4350aea 0x10e2e7848d0752)) (q (w 0xb321bbc09d09fd 0x32ea036c06d00e6 0x21721cfc7c50cc6 0x35fc1e7417982f2) (w 0xf4620d894c8753 0x2f4043809b05bd 0x10c416f403d807a 0x1f1204dc03d086e)))) (q (q (q (w 0x231205ec27b00be 0x137400442df8236 0x9d21eac63d084a 0x6d4004427585ea) (w 0xd220a5c1970296 0xa7467d43498be6 0x231c17d82e2853b 0xfbe2c7847103f2)) (q (w 0xfe627a85d709c1 0xba41fc804d1831 0x13d42eb82f503f2 0x21414980be809b) (w 0x11ec1d440858322 0x1ce41b984670956 0x14c442d88930832 0x12a44ce43f9884e))) (q (q (w 0xff607586f687f7 0x11bc4e68c251831 0xf3a208c1f909c6 0x1cec00c442f883a) (w 0x326434882bf0582 0x14c419b823710b6 0x22ec3a089bf0da6 0xb8a00ccbf90e6e)) (q (w 0x353c642423783f2 0x40441642bf94f6 0x3cc53a82b88583 0xd26319834881e7) (w 0x52a233c32f0c0d 0xdcc0f8414b823a 0x1ac038871c83e3 0x2c3407f839e80d7)))))) (q (q (q (q (q (w 0x1d044df86d30466 0x4e4082805f0bd6 0x17ac3a08689161a 0x1c6243800880bf) (w 0xcf45b0847f0251 0xd72094c73f0e16 0x101425841d783ae 0x41427683e28467)) (q (w 0x2ba4656813701a6 0x1d044df86a50d12 0x1cfc4c987371176 0x102a1aec0670bd6) (w 0xde406f439f995a 0x1bb459587390702 0xbbc57f82dd079e 0x10843a086d30a6e))) (q (q (w 0x37e5b3873f0e16 0x2c4a1c0c1d10ae5 0xdcc1d443e383f2 0x12364778bea890f) (w 0x2d720b1c163166d 0x1bbc0b180ff038a 0x1b44507870b05ba 0x3fe19b8beb0d9a)) (q (w 0xedc21f86d9002d 0xe0c13d83a91932 0x1c2436989410e56 0x132c1b9870f0e0e) (w 0x147c213833701fe 0x158c3388b52802f 0x12ac1bc83730752 0x147c213801701fe)))) (q (q (q (w 0x58e22385f0802f 0xe460f80d3042d 0x269c09c85b3080a 0x2554507872b1372) (w 0x1b3436789131282 0x28b45578c8d0d96 0xcdc29a827f084e 0x32b43e241c580ce)) (q (w 0x106c25586890e46 0xde40f889050e1e 0xc8210bc0ff06e6 0x79c09c41bb8376) (w 0x1c2439584f283cf 0x130464684cb064e 0xc8644e84270a6a 0x26a41a78ac5045d))) (q (q (w 0x13da1b9c5f307ce 0x24dc2e78bb9005e 0xbe32185450ad6 0xde621884370011) (w 0x1d0c04d807f0551 0x2204dc06b034e 0x33cc04d80bf010e 0x4e204dc06b034e)) (q (w 0xdfc1c18133017a 0x332a05ec6cb0d02 0xef40a64133850e 0x741d3414d876e) (w 0x15b421c8d6e803b 0xd5c0d2849e850f 0xd1c6ba81688553 0x1c0d28ce900fe))))) (q (q (q (q (w 0x105c67c41a581ea 0xe84613862c868f 0x364161437f8b0e 0x4e200ec3a7003a) (w 0x12ac34483cf19d6 0x23944a386e9020a 0x109c29a80671376 0x135c2b88824820b)) (q (w 0x10ac24585b08587 0xf2a1d4c0670502 0x25fa1dbca0113de 0x2022092c1250e0a) (w 0x122400443cb9316 0xcfc35444058932 0x2c6c40a4417865e 0x13240a184cc8837))) (q (q (w 0x1a2445d86d10e1e 0x41a0a1c6810d0e 0xbbc07f86ef02ee 0x50c264842107a2) (w 0x41e35d888281ff 0xeda0bbc63f09cd 0xe32177c7090b0e 0x7a44d2438d8326)) (q (w 0x58a068c0d104e6 0xf2a0f4c30b0c76 0x1c4445d872b012e 0x1c14384832f067e) (w 0x157c213897f14ba 0x4c609887a4812f 0x9ce17083770315 0x13f41ed80290639)))) (q (q (q (w 0x66c38e824d075e 0x12842c389d285c3 0x232c2ae8ac714f6 0xb0c43b842708e6) (w 0x1efc17a8d4886ef 0x22dc5c888d3104a 0x1c0c6b280670d12 0xddc4bf89450e1e)) (q (w 0x1ea443b83b9084e 0x2dec161888d03d6 0x21a445088e70036 0x6e3c5883b113a) (w 0xdbc315859b140d 0x271217ac6410352 0x4361dd810d0dbe 0x21341b7c00b1105))) (q (q (w 0x21dc32081670576 0xebe44e897306ef 0x1b8a1dbc83b0036 0x120420183b5083a) (w 0xf84033853504de 0x59c13a81a9071e 0x1ea44b988770c82 0xedc19383410c02)) (q (w 0x21a444a885517ae 0x6c3c5883b113a 0x66c61343b5911a 0x67c2e983ed143e) (w 0x66e320816718ae 0x1a9409a82bd1615 0x2aca09ac0670d12 0x161c21586270bf6))))))) (q (q (q (q (q (q (w 0x4d439885ab0b66 0x9bc0cd87bf0212 0xc9c3008535071e 0x6a45eb83b704ea) (w 0x11e443b87a90c82 0x227443483b508ea 0x223400d878b1076 0xfb4613413588e6)) (q (w 0x31120cfc6290826 0x19c62081371406 0xebe1d7888c876b 0x67c00580cf020d) (w 0x19040b382750922 0xebc1a087a908c6 0x41e446889d0942 0x22740cfc42712bd))) (q (q (w 0xdba1bbc89d06ee 0xaf41da436f875a 0x4241b780d901a6 0x124429a819b0f7e) (w 0x118c320816704ea 0x41c1bb83410f52 0x1e2c44e886910aa 0x20ec5eb82d7111a)) (q (w 0x21a42f181350036 0xf3c67586c88037 0x21a2083cc4107ba 0x2cc40a413589b2) (w 0x1244271800b05c2 0xa0c04d876884eb 0x264404dc89d04de 0x9d44418b8f0abe)))) (q (q (q (w 0x1ea433981950c3a 0x1e2c44e86c901ae 0x2f5c4b9887706fa 0x6c09a88a1066e) (w 0xdbe19b8648857b 0x2f619b84070179 0x138c0fc846f0a21 0x7ec030838086ef)) (q (w 0xddc4e686390b32 0x138c005841108de 0x34343a7400b83f2 0x1204377860900b2) (w 0x2cf4365807a80b3 0x16421183a312d2 0x2c4418d550abe 0x12b425780bd01a6))) (q (q (w 0xdbc5eb897310ee 0xb9c42a889506fa 0x228419b82bd0f7e 0x1e2c44e801b026a) (w 0x33dc4c7405990d2 0x2c441855f1322 0x310406c80d3133e 0x1efc17380590d92)) (q (w 0x21a444a8855057a 0x21dc1be878b113a 0x228419b8bd712e6 0x2e446801b026a) (w 0x9fc1768b77130d 0x62c04c8a1b0392 0x348c3b4819d063e 0xcdc1be878b113a))))) (q (q (q (q (w 0x2f5c00d81351142 0x1664b988770972 0x19cc0ca861d04e9 0x1e2c02c80d70f52) (w 0x25cc43b801b06fa 0x196202cc13517ae 0x1ea430e89690136 0xbac15a824b01ae)) (q (w 0x220c5c7855f03f2 0x3f408487bf00b2 0x1e2c44e88690016 0xcdc5eb897310ee) (w 0x223400d81351142 0x19c41c1400b86da 0x25cc63488768037 0xe2202cc00b078a))) (q (q (w 0x28203dc193140e 0x3f437a409b8bae 0x11c40268bd6817b 0x1361e2883b0016) (w 0x163c528830f1105 0x22c41d9863f03aa 0x2c1e2804d00ce 0x1efc3c581091076)) (q (w 0x2daa026c86900b2 0x1643df81358212 0x21dc16188a110d2 0x1663c5883b009a) (w 0x94c1dd86ad190d 0x280464b845b12f2 0x19fc3428913116e 0x7260e080670d02)))) (q (q (q (w 0xbac0fdc5c5181d 0x174c2fd835703fa 0x2bcc1c783450b9e 0x2c329858f0c4e) (w 0x1ea40d48bd7078a 0x13443b883b00b2 0x20ec00583c513d2 0xd942e7840e809b)) (q (w 0x2c7202cc511118e 0x136445041a995d6 0x50c09c424b90d2 0x86a129c0d708fe) (w 0xf5213ac6811226 0x2c4a15ec63d065a 0x7e42c783390456 0xa542f1888d08e2))) (q (q (w 0x18f42f388251516 0x1284231800b10d2 0x22342d38a8e8457 0x31a450989ef0ade) (w 0x220c0dc86851516 0x35c59a8adb0272 0x128402688690f52 0x18f43c5822b00ce)) (q (w 0x2c15e84630016 0x2232161c4a108c6 0x178c44181b90802 0x2a2c0338b3515b6) (w 0x118c005863d0456 0x21a4026878b0942 0x10c2fc881485cf 0x135444184250c52)))))) (q (q (q (q (q (w 0x12440ed876904fa 0x18f450082e70f52 0xb0c3df8a690d0a 0x21a4250822b00ce) (w 0x134231878b0016 0x76e13a81388087 0x92c3c587a901ae 0x2c25c82bc8457)) (q (w 0x2092115c22b08c6 0x22342f3847107c6 0x42445783b30772 0x2c434822b0f7e) (w 0x220a13ac0430f16 0xee444681c91926 0x29a42f388af0766 0x9d411587bf0212))) (q (q (w 0x1e2c0058869112a 0x90a021c0430496 0x3f40ce8c2f036a 0x35c09a86c90f7e) (w 0x92c19b88690f52 0x1e2c0218d65009a 0x2f12026c4630016 0x1340d38bd31a2e)) (q (w 0x19c21d82a10c7a 0x118c02180531aca 0x2232005c00b0f16 0x18d45ed88fd15ee) (w 0x227443488a11076 0x13642281448087 0x4d600582f717ad 0x1f0c55e419d9076)))) (q (q (q (w 0x80c17441a790d2 0x22840d380428393 0xe341428a068087 0x157c27541a79336) (w 0x8ae44e84271106 0x28427d81d1045d 0x62c22684531042 0x138c6788145030e)) (q (w 0x9b2072c46f01ca 0x1ea0e8c28503ea 0x6040a481d106a2 0x2ebc2e780a08303) (w 0xa44462860c8143 0x284503807b053a 0x51408d81810312 0x39411587a901d6))) (q (q (w 0x2c0cc84a1061a 0x20ec43484a90f7e 0x51c07d87a881cb 0x2c0368117030e) (w 0x227421383c501ca 0x12a43df81990942 0x20ec021800b10d2 0x184204803c81cb)) (q (w 0xf62218445073a 0x21a444e88fd1119 0x22c4e58814822f 0x33c40138169140e) (w 0x332013c1990302 0x51c50381850136 0x5140368445038e 0x3ac0cc861d004e))))) (q (q (q (q (w 0x1dc5eb40278016 0x20ec072800b022e 0x2c14f890c8117 0x5a41ab80908137) (w 0x51c22281c708aa 0x75400880ec8123 0x18fc14f84710b1e 0x1da40d583908023)) (q (w 0x22dc38184c70852 0xa7c008888d093a 0x4645eb40118c7e 0x2c23f801100da) (w 0x26c3df84a90bfe 0xa7c0bb401190d2 0x22c00580110f52 0x10c41d800b061a))) (q (q (w 0x267417783968023 0x14d421380650502 0x5ac18d8c0e8117 0x1b9c69d8b8d0552) (w 0x12fc1f885f908da 0x344c271803d068e 0x4ec55d403d834a 0x29204dc0e101de)) (q (w 0x62c2e9809b02de 0x209408e8c51028a 0x66425081350602 0x115204dc83b0016) (w 0x942ec88d108d6 0x1c7462881870042 0x209408c811d007e 0x128409a809b0602)))) (q (q (q (w 0x8641d800b0332 0xc04412811d18c9 0x26e0058199026a 0x1ec117823f02e1) (w 0x62c4d480a1140e 0x1ee0758199027e 0x31440c580a10401 0xecc28b8047027e)) (q (w 0x181c3a689411372 0xd9c32e862d0ba6 0x1ec239821f0b32 0x14c0cc889d0c3a) (w 0xf14010809b008f 0x4400581350942 0xf12010c83b0086 0x11e0058135008e))) (q (q (w 0x21a41dc86e50939 0xf7c1ab808e80f7 0x22341808825023a 0x14c02384bd00f6) (w 0x11fc3d480eb0136 0x664010819f08e6 0x4409a889d0016 0xe5a010c83b0086)) (q (w 0x1941408b3306fe 0x209442280510ed2 0x51429a84271792 0x1ea400581a301d6) (w 0x12a40cf847308fe 0x1efc434889d0982 0x112c4104047826a 0x7742c1816b09fa)))))))) (q (q (q (q (q (q (q (w 0xa2c14b8aab140e 0x138c0458769007a 0xb5c095884d1106 0x1efc254889d0bfe) (w 0x2c0d180eb10d2 0xe9a01ec4c11a26 0x1bbc39586d916b2 0x267413c8b330e12)) (q (w 0x6943b480650502 0xf441288450026 0x5141b6888d008e 0x4d429a889510aa) (w 0x11ec23984270226 0x11fc3d481a301d6 0x22743df84a9033e 0x2122009c00b10d2))) (q (q (w 0x2a8c4cf86e9037e 0x111422a83a1021a 0x1a4037871d0182 0x220c271808b0ed2) (w 0x14d40058855109a 0x14c43484a9113a 0x28c09f83de807b 0x46401f871d003e)) (q (w 0x1bbc446803d104a 0x4c029827900f6 0x11fc3d480eb0346 0x44c0cf847308f6) (w 0x4d401087bf0952 0x225442a84270a6a 0x44021883b0016 0x2bca008c869113a)))) (q (q (q (w 0x4e4348a9b0942 0x1d2c00fcb4d0f51 0x4e09a80130c7e 0x22344f48a4f003d) (w 0x4d4005863f06da 0x21a400987bf0952 0x4641d80430022 0x242009c06d0289)) (q (w 0x3ac0a2806d00ea 0x664239847f0f52 0x68c20f401f8016 0x2c7c1ef82be8043) (w 0x2284180882506b2 0x4407e883b0016 0x940bd403d833a 0x3ac0a28455007e))) (q (q (w 0x11cc23f87a90346 0x2342021cc510bb2 0x6140c58469157e 0x1bc01280a708aa) (w 0x7fc38e80ef028a 0x4640cc816f1536 0x31442ec85d3190a 0x2274254819e804b)) (q (w 0x11c01287be808f 0xf418088250086 0x3f441d800b10d2 0x2a6a012c19d0022) (w 0x4443df890d13d2 0x251a01ec8690016 0x2a6a023c3b90a4a 0x18fc62885d311d2))))) (q (q (q (q (w 0x21a4012803d104a 0x4407e883b0016 0x239c5194011833a 0x964508011064e) (w 0xc9c2398d71003d 0x441a087a90346 0x7e005830d1076 0x26a431682df0491)) (q (w 0x22342028026807b 0x1c0c45b83fd093a 0xf425084bd10ca 0x291415b806d003e) (w 0xa444c6822f0292 0xc9c1c4829d050a 0x941a087a90346 0x2c186883b0022))) (q (q (w 0x223407e88fc803f 0x2ec03b806d0042 0x1efc2548bd70232 0x20ec005830d003e) (w 0x4401283410f52 0x10b200fc869113a 0x26a402280b101ba 0x68c1c48b850762)) (q (w 0x29c2e9816e8043 0x4741748c510316 0x1efc0108301104a 0xc9c43484a10952) (w 0x941a087a90346 0x674005883b0022 0x3ac10f84548043 0x174c2ec83a102de)))) (q (q (q (w 0x4740218c511286 0x9e44e84270346 0x1c3c1c3825f07ed 0xfec1ec8047072e) (w 0x21a403280270f7e 0x9e44e8535084e 0x113c5c681df1981 0x80c163806f0892)) (q (w 0x2964025884501ba 0xa5c2fd8c210566 0x9c3b48ab308ae 0xc04412815504de) (w 0xc9c00f819d0042 0x1ea40d1833f065e 0x20ec00880250682 0x1e45eb401f8016))) (q (q (w 0x1ea40d1801f0c7e 0x20ec00580250682 0x19cc00940118022 0x3ac17d811d031e) (w 0x19ec47786fe8027 0x860378d76803f 0x106a012c4330809 0x2d1418e829b17a6)) (q (w 0x1304012800b01d6 0x10f2012c01106fa 0x73c3a180310756 0x9e14984930102) (w 0x205404e8153045d 0x65c04f818b030e 0x82467a8ad48063 0xf45a688a0807b)))))) (q (q (q (q (q (w 0x3014450403d913a 0xf6646803c8087 0x63414a85bb01d9 0x174c08f8cb70c5a) (w 0x7e417282b50566 0x47417d82e903e6 0x23407784d0808b 0x1cc0e7804519ea)) (q (w 0x47417d8157023e 0x11f42f98a6a808b 0x1b3c2d7872b1142 0x11e2138aaf04fe) (w 0x20c21c81b30c59 0x2745458031131a 0x1bc08e81970316 0x13742df8a088063))) (q (q (w 0xa6c0408159017e 0x1c03780310452 0x1e08e8197030e 0x15d402781e3049d) (w 0xa3c40a82730112 0x54417282eb045e 0x1c16682b5029e 0x62c0c3809d0132)) (q (w 0x1a0c3b48197036a 0x2b5445082f108fe 0x5741be8047113a 0xcd45eb8045023a) (w 0xf2003c0110016 0x2f5c02280070942 0x1e00883350016 0x22740f584111aa9)))) (q (q (q (w 0x2f3c2c3897a8063 0x73c2b9403d86fa 0x34c402d85d7108a 0x7e42cd82e305d2) (w 0x178c1cb888d04de 0xbec2f9862d0b0e 0x1d42548043084e 0xbec018803d0ed2)) (q (w 0x109c58b87090e56 0x1efc2f38825113a 0x13040088869000e 0x9bc1cb40438016) (w 0x73c28b805b0b0e 0x21142e28c0f00da 0xba42eb82b3056a 0x22340fc84a905c6))) (q (q (w 0x2c17d803106da 0x179c412889d084e 0x10c43480070f7e 0x11e1f78abc8087) (w 0x179c412800b0086 0x12a4602404390d2 0x13944b8822e8097 0x1842cb8bdd109e)) (q (w 0x1f0c6a18a150afa 0x14e10486310be6 0x323444e804b1142 0x12a42f388250086) (w 0x4419a80070f7e 0x4cc117400790d2 0xf2021c02700fe 0xf644e80110982))))) (q (q (q (q (w 0x68403a80510099 0x175c0fd404b85f6 0xb8c1748227045a 0x2a8401e855d096e) (w 0x22340fc804b0ed2 0x2c5c384872b06da 0x17cc07580130f7e 0x130443480110936)) (q (w 0x227421380070f52 0x2f5c00582fb0062 0x11cc075804a8063 0x220c3e48a5d0ed2) (w 0x1cac1b6888d0822 0x1143df8b170e12 0xbec01888a1066e 0x21a4008800b17ae))) (q (q (w 0x109c00387a90982 0xd3c3754031913a 0x47466683e706e6 0x128425487bf031e) (w 0x3ac2f9849b0982 0x2c24d8bd70642 0x1c3d4886906fa 0x11f201ec0110062)) (q (w 0x1284367872b198a 0xcdc13f8c8d155e 0xc401e88a10caa 0x1304008837d113a) (w 0xf624d81a88063 0x2c5eb80470061 0x254056404590d2 0x1284367818b0cee)))) (q (q (q (w 0x10a413e801f0dfe 0x21c012401f80ca 0x7c3b4814b0042 0x2c0c7811d0ce6) (w 0x2f5c01e88a1066e 0x11400387a90062 0x9c41e3401f8022 0xe0c3e586ad0c0a)) (q (w 0x1b4c4df88bb15fe 0x8619b870f0e0a 0x1c6c3e586ad07d5 0x1b2c37689131176) (w 0x11ec01083310396 0xcdc25482071306 0x11400f87bf0043 0x225442a803d1142))) (q (q (w 0x1c3d488690022 0x2a003c0310b46 0x1e003887708be 0xaa005c34101f5) (w 0x4600380011a4e 0x222a005c4270015 0x4693401f8bc6 0x161c28c80c4804b)) (q (w 0x29ec25085f10216 0x18bc31482f9163e 0x350c08540318be6 0x1c317800106b6) (w 0x4400384270062 0x1c0158001003e 0xc62508c8c8023 0x2072008c01102f1))))))) (q (q (q (q (q (q (w 0x2c43540458bc6 0x11fc092400b90ce 0x43c2888f01ae 0x12e033860e808f) (w 0x76a023c5e3008d 0x7a026c0d700ce 0x16e003801f8002 0x440058007008e)) (q (w 0x178c09684f0808f 0x1c008800b008e 0x2e003800115da 0x5e2008c0b910b9) (w 0x6fc02e400b8016 0x1762f184f0808f 0x2c034c45d000d 0x1b60008c748017))) (q (q (w 0x219a037c5e31871 0x219a039c88b0bc6 0xac435405b80b6 0x223c5bd883280eb) (w 0x1d400585e30002 0x178c03a4079800e 0x246c17e8d2480f7 0x28542c389d30a32)) (q (w 0x2ecc46b84a10aba 0x126c00084270c5e 0x178c000886f111e 0x20600380750016) (w 0x23545d983270061 0x204003800b0936 0x4582403180f2 0xc4003807980ea)))) (q (q (q (w 0x1c03a80011b2a 0xc400f80748063 0xc6003845d000e 0xb8c50382150715) (w 0x18a431585d314ce 0x162c45d815a8103 0x19ec4e987050b12 0x11ec23a80810942)) (q (w 0x217c3b0855f012e 0x18ec0f483710be2 0x147c2138301102e 0x2184431883f0016) (w 0x20b40d680310002 0xe1a040c85d000e 0x226c2d98257046a 0x1c1438488bb0e56))) (q (q (w 0x109c26589d307ba 0x14642af81090952 0x69c2f8887b0f76 0x20cc199830b03d2) (w 0x9a041c00110de 0x178c041408981ea 0x204003800b0062 0x1cac13482328103)) (q (w 0x27e436586cf1176 0xf5c0ab40838506 0xc74239817e8117 0x75c013885f011b) (w 0x1ac04580f500fe 0x19cc04187610322 0x20fc1be85ff0f6a 0xcdc5c5851f10c6))))) (q (q (q (q (w 0x2184180881705fa 0x2c01880810002 0x129400b4083800e 0x2184431883f0106) (w 0xcdc5c580070002 0x10a041c0810062 0x22c035831901ea 0x9ec17e8673044a)) (q (w 0x2fac1c1881704aa 0x1ed436985e50322 0x132c3b080170e1e 0x2e2c04180e3040e) (w 0x20fc4318861084e 0xcdc00580070002 0x15200bc0810062 0x33ac3668897141e))) (q (q (w 0x10e69189f901b2 0x1560ab81230599 0x75c013808d10f5 0x1ac02a80f500fe) (w 0x19cc02187650322 0xf3c2f3881d05fa 0x212c44387bb1716 0x17fc00580070002)) (q (w 0x204018833706fa 0x5c25484a70946 0x222013c0170bc6 0x47c0ab819100d6) (w 0x20743dd82fd0ce6 0x41c07e810f0212 0x442588870eca 0x2e2c00b800b000e)))) (q (q (q (w 0xcdc013820701c6 0x5c2f180310102 0x1cc00380010426 0xea200bc0070002) (w 0x161c3b084a5029a 0x2de431583710f6a 0x14840058b8b0c76 0x218c0008861035a)) (q (w 0x12840038031107e 0x2cf41d0823a804f 0xc542e78265054e 0x18ac1b8838b01fa) (w 0x18ec1a685f10c52 0x1484033800b064e 0x58440b81ad084e 0x1284003800110c2))) (q (q (w 0xcc53881c88087 0x4143da81150326 0x2394069847501fa 0x2e2c013804b11f6) (w 0x2c2508043008e 0x6b403384270a42 0x44308161102e 0x1c018883f10c6)) (q (w 0x146c5c583a6804f 0x267c38886db082e 0x34c1de870519d6 0x2ccc4a384cb01b2) (w 0x218c41f802716d2 0x109c290806701a2 0xc4003800110c2 0x31e43a78268804f)))))) (q (q (q (q (q (w 0xcdc13f8329038a 0xc40338027105a 0x21842908863107e 0x349a013c0070002) (w 0x12841998b7905f2 0x20cc21383930f76 0x116439140438002 0x19c2138043128e)) (q (w 0x1c0008c290016 0x2a441238c8c8017 0xc4033800b066e 0x4400b80270bc6) (w 0x13ba005c05b000e 0x1c2308c390002 0x584003400b8016 0x2e034800a8023))) (q (q (w 0xc2417e8011102d 0x2a008c0070016 0x2c9c42f4017854a 0x4b416b80cb040a) (w 0xdf4008807510c6 0x9e0058007002e 0x249a018c06703cd 0x8440048c1d0baa)) (q (w 0x7ba021c63709ba 0xb45188115162a 0x1ed4021885f0382 0x11cc23d8475042e) (w 0x33c0138337008e 0x20fc431803101a6 0x2c29280670376 0x4400b800110c2)))) (q (q (q (w 0xc72021c00700ea 0x21c39085850aea 0x2420280330872 0x19cc1088191022a) (w 0xac41f817309ba 0x205c003800b0c6e 0x3fc3e2848c8057 0x28c43b0802b0f6a)) (q (w 0x6ec02181430d06 0x9c01880cf01a6 0x19c023804d0f3e 0x2184431883f0a4a) (w 0xcdc1be80110002 0x5b40038075002e 0xbf42f84011800e 0x110400880011a4e))) (q (q (w 0x4200bc0070016 0x9e00380011a4e 0x2c0038637002d 0x2460e8926802f) (w 0x1eec3a581308057 0x193c00b80110212 0x9c3f8887b05f2 0xc600380010016)) (q (w 0x126c54c8363005d 0x2c2b580070c86 0x12841ab8b3a805f 0x35c06983b50f4a) (w 0x14640e082c501b2 0xa342f8887b064e 0xccc17c87f10062 0x4400580011066))))) (q (q (q (q (w 0x19c003802705ae 0xc600885e3002e 0x1b84146893f108d 0xe6432782f90fe2) (w 0x41ca884b1052 0x9c00b80110016 0x11744374033800e 0xcc01840438002)) (q (w 0x33c20285d48063 0x6e412987330f4a 0x307410484f9111e 0x84426e80090056) (w 0x34fc31b884b0062 0x1c000887b0016 0xbc010888e8057 0x1eec0848b6d0f4a))) (q (q (w 0x2c2d1887b0056 0xc400b80670022 0x1c00088871096 0x1a7401a8b2a8043) (w 0x312c62283830cc6 0xcdc01680470656 0xfcc3d2803d111e 0x840e0852f166a)) (q (w 0x1c000884b110e 0x9c16b80110016 0x178c018801700ce 0x10c003400b8022) (w 0x2e00885e30016 0x2c278401180de 0x1784003c011000e 0x1c06b8ae88017)))) (q (q (q (w 0x5e2ef80068023 0x8600385e908c5 0xb8a013c48f1059 0x9c435402b83e6) (w 0x17c24a8ba4804f 0x21ac0138b5b0f6a 0x1c41f88630a62 0x1e7c17a882c804f)) (q (w 0xb625c821b119e 0xb2017c6410575 0x2fe43a089bf15d2 0xb60108007004e) (w 0xf5a018c4b905e9 0x2141e9831d00fe 0x2c40b867300d6 0x20b403e876106f2))) (q (q (w 0x33c25c85ff0062 0x1c30e8491032a 0xb840598c1c8063 0x2b2427181b909fa) (w 0x8c4126827f10be 0x205c339819b105a 0x124430e80310016 0xb40678ba5032a)) (q (w 0x17fc5fc87410d4a 0xb60108007004e 0x64416802f17ad 0x1c43088630bd2) (w 0x1c3da8ae90033 0xefc20e8872805f 0x33ac36d86dd003a 0xd7409b803909da))))))))) (q (q (q (q (q (q (q (w 0x26fc35286890a62 0x1cfc4c987371176 0x1d0406c806701a6 0x59c1f0800717f2) (w 0x1ed401780190c82 0x844308027005a 0x102a00ec863107e 0x6400e882d066e)) (q (w 0xb43da802f01b2 0x218c0108861004e 0x1c2ee8007107e 0x1a00cc0070bbe) (w 0x1a00cc01903b2 0x21aa00cc01906be 0x177c00c88610f86 0xa9400c401d800e))) (q (q (w 0x163c02c83e28043 0x11c4005881703f2 0x3f40da402790c2 0x1e7c518804f0322) (w 0x1d843ff801110be 0x1bfc34488610f6a 0x1d0439b83370da6 0x8400c802716ce)) (q (w 0x98c1cf8007003a 0x1d0439b86891176 0xcdc0138b1116ce 0x1c00c802106fa) (w 0x362409b4011803a 0x6608488d30952 0x4600385df0021 0x42006c4350019)))) (q (q (q (w 0x177c3bf80070bba 0x125c0384011800e 0x11cc0dc8368803b 0x26fc2338c971136) (w 0x8639b88bb0e82 0x217a013c3370a65 0x5e2016c0070a5a 0xc6008802f88be)) (q (w 0x42019c2fb0821 0x4c3da403587de 0x17fc19b820b07f2 0xdf4008812d0ef6) (w 0x1ce2009c00710ce 0x120c19a8bd9090e 0x132c26684a50e32 0x4c66b87b505ba))) (q (q (w 0xbec42f812d0ef6 0x219c21381f90022 0x1c443a086d3006a 0x17ac39f870b0e6e) (w 0x218c40b802d000e 0x4401988168027 0x1c2ef80310026 0x20b2009c0070bc2)) (q (w 0x2c00b881700ee 0x1c1aa80130022 0x4e1d280508017 0x213c16d84e513b9) (w 0x199c33a806117ba 0xf449d8a151a86 0x5e2f982090c62 0x5a016cb2f000d))))) (q (q (q (q (w 0x1c43381010f86 0x156200bc86b005a 0x109c654855d0786 0x1cac3a086d30936) (w 0x21ac16085eb0e7a 0xa8c0bc80070016 0x14ca018c017000e 0x5c1608031066a)) (q (w 0x117c43580070016 0x9f439c40178022 0x5c19b80070016 0x4b43bd80de8063) (w 0x218c003800b0022 0x101460e82868067 0x6840da861d0296 0x1d8401987b5023a))) (q (q (w 0x5c3cf88670062 0x217a018c011005a 0x17ac39b80310ffe 0x5c19b80070016) (w 0x2a018c17900c6 0xc400b8007004e 0x11cc4c684c4804f 0x4c028826f0516)) (q (w 0x51408e8241000a 0x3ac2d181190626 0x1c2f581a305ee 0x440bc802d084e) (w 0xec0108c86800b 0xe84281885f04b6 0x35045ac8c47041e 0x1d8414080651a7a)))) (q (q (q (w 0x264c39586ad000a 0x1cfc39e86a5137e 0x20b42f584270e82 0x1c00580eb004e) (w 0x5c431802d05ae 0xc400881790f3e 0x17aa002c01108be 0x44096877b0252)) (q (w 0xbc0028017000e 0x109c20c40138022 0x4c1c2847f00c6 0x5c00280070022) (w 0x1c29b80070bbe 0x177c1e640058016 0x2f5a003c0050bd2 0x1c230800506ea))) (q (q (w 0x460038c388017 0x21a42f180491119 0x1e4003c005000e 0x103420a801c8027) (w 0x5e3178bdd1276 0x1d4000800b09dd 0x1ec003400b800e 0x1401181628043)) (q (w 0x9c49c8722804f 0xffc213881d021e 0x84437888b0c5e 0x4c22e800b002e) (w 0x14003800100ea 0x4e2f38c388017 0x5e0f680e704a1 0x8600282d100ad)))))) (q (q (q (q (q (w 0x12d200bc005002d 0x19040d74027800a 0xfc09e402d800a 0xbe00281f705a6) (w 0x46938465000d 0x170c48b4031800e 0x5c01782cc8067 0xac415682590362)) (q (w 0x2c9a00bc005000e 0x1401880070562 0x1c2238016805f 0xd61a582cc802f) (w 0xe611e81b90179 0x9fc19480cf05fe 0x4614886110ce 0x1c158802f00ce))) (q (q (w 0x140188011002e 0x1e7c07e80328077 0x219c41685050606 0x5c00580110076) (w 0x460028031005e 0xab417281210069 0x1ef2019c0050562 0x1dba01ac88b0d8e)) (q (w 0x8f401980fd12ea 0x96400087890f0a 0xac40178011055a 0x14018800708c2) (w 0xac401c83528077 0xcc3c74039800a 0x109c1c985af0072 0xec033801f04fe)))) (q (q (q (w 0x30a415682590016 0xbc0088001002e 0x1400380310562 0xee02e8006803f) (w 0x20cc36380330f65 0x245c3c740338002 0x1a8c213870b0726 0x4840dc820d006a)) (q (w 0xb8c16682ff03ca 0x1414181834b0126 0x7c01d80670066 0x2c0178c290022) (w 0xab412c84610002 0xc400b80070562 0x11740bc400b800a 0x1dfa003c0070016))) (q (q (w 0x942005c005016e 0x141554011800a 0x7e0028260802f 0xb3a017c0050571) (w 0x1407b4031800a 0xd600280e68067 0x3e201dc0050591 0x14156403f800a)) (q (w 0x11e00282ae8087 0xbca024c0050cd1 0x14312404b800a 0x13e0028302809b) (w 0xc1a028c0050609 0x141884055800a 0x166002831680af 0xdaa02dc0050649))))) (q (q (q (q (w 0x14020405d800a 0x17e002833a8083 0x322001c0050005 0x141a14061800a) (w 0x1a6002812680cb 0x502035c0050695 0x141a9406f800a 0x1ce00282d880e3)) (q (w 0xdea03ac00506c1 0x141ff4077800a 0x1f600283c080f7 0x8f203fc0050445) (w 0x140de4081800a 0x21600283c88107 0xb52043c0050a09 0x141584089800a))) (q (q (w 0x23600281648117 0x8a047c005018d 0x1406d4023800a 0x24e00280e88123) (w 0x87204ac00505a1 0x140e94097800a 0x26e00282d28133 0x3c204ec0050399)) (q (w 0x1410c409f800a 0x28e00282988143 0xd22052c00501e5 0x23c00b4005800a) (w 0x29e2428202802f 0x1be03e806f0599 0xd601a803f0599 0x2b601f80990021)))) (q (q (q (w 0xb3401f80990061 0x5e01980168063 0x782018c07d0061 0xc8c441403f80aa) (w 0x9140f04055800e 0xcc0b880a5005e 0xfc008407d800e 0x2443c54011800e)) (q (w 0x29c037403f9076 0x10c000806b05c6 0x28c018406b8116 0x2425d80748063) (w 0x8243188bab003a 0xb3402e866e803b 0x26c021802a80bb 0x142401a805c8057))) (q (q (w 0x26c02180ad00d2 0x1c272802b8056 0x26c021837d046e 0x178c61b405d97ae) (w 0x246000878500eb 0xc0440e85e3102d 0xaa04cc05d0002 0x17400084e506fa)) (q (w 0x6da02ec0070132 0x23c01085d3013a 0x22fa010c095002e 0x8da047c91708fe) (w 0xc204ac09b0086 0x254272802b00fe 0xc60038bd70136 0x1394015805d11e9))))))) (q (q (q (q (q (q (w 0xae00380310002 0x8c02f84510125 0x17e003802b0062 0x8c00b80470041) (w 0x5e018802b0c76 0x17444585e300c5 0xc401183090002 0xc40008bec8043)) (q (w 0x1e40184023800e 0x23c3cf402b80be 0x1e92023c0170bc6 0x40158047011e) (w 0x84c01180170062 0x117401080310002 0x179c03240178062 0x192010c007002e))) (q (q (w 0x2172011c017000e 0x60c4f3402b8bbe 0x440408b950052 0x18dc038803300d2) (w 0xc600b808b0086 0x2092023c5df00c5 0x1dda009c4610026 0x4e5978013025e)) (q (w 0x99c3ab87550169 0x1ce417180df04de 0x301c09f8029156a 0x20400880690156) (w 0x21404480510372 0x1d0435285370086 0x5745b387371176 0x5d41af80170066)))) (q (q (q (w 0xa60bc877b007a 0x1e3a01ec63100b1 0x2ad4094842103e2 0x9dc138803d02ea) (w 0x27c193873910b6 0x14dc3bd808900a2 0x1cfc38587371176 0xa41af801716ce)) (q (w 0x12c3d4402982f2 0x260c446847f1486 0x5d461c84a90bc6 0x1efc193803d02f2) (w 0x224028809f08c2 0x2443c5403d8086 0xa60098029007a 0x5c01ecd1900c9))) (q (q (w 0x84022405d800e 0x1c032805d0002 0x942314021802e 0x1c00b812d00ca) (w 0x11601480259312 0x312c3dc81c30005 0x1c4458880650032 0x1c2c39a88b70e6e)) (q (w 0x1a2409b80c30e7e 0x2ba40338b670e82 0x1eda02ec007002e 0x1d04344885d14d2) (w 0x17202fc01716ce 0x19400c80970252 0x1a24588804500be 0x1c2c39a88b70e82))))) (q (q (q (q (w 0x1c0148b670e7e 0x11dc1e74019802e 0xfa46258897004e 0x264c588806507b2) (w 0x4dc061873f0e16 0x1a9458180670d12 0x14dc5748b670e82 0x2ad40158007002e)) (q (w 0x8340dc802f064e 0x6400e82eb03ca 0x1a9445d813701fa 0x1d0439b80cf0d12) (w 0x19c29b8b6715d2 0x5c02280430052 0x76018806a8033 0x2c92013c07b00a5))) (q (q (w 0x9c096837d003a 0xa40228019002e 0xfc03a84f08033 0xa600c8b2f003b) (w 0x18a010c0470041 0xa401088190bce 0x6402340218032 0x5a00ec019003a)) (q (w 0xd4008402980d6 0xa4027807f13ce 0x5c021808b025a 0x1040be808c8023) (w 0x22c02182e500d6 0x118c0188011002e 0x740968047004e 0x3122008c0190042)))) (q (q (q (w 0x219c2f1888b0002 0x665ea80118022 0x83a00ec4c30021 0x309c0f283f5194e) (w 0x163c02188e905d6 0x9bc0074021802e 0x12cc2678020801f 0x163c19c800d18b6)) (q (w 0x1454067863d06aa 0x4dc07e86a50a6e 0x19c5b387410d12 0x5c008801d0032) (w 0x3c2b9400d8bbe 0x28140f281fd16aa 0x2425085cf0ba2 0x18f4212862b11d2))) (q (q (w 0x5c19c858f0086 0x424618867f116e 0x21a42ca8c690f7e 0x117400688830a5e) (w 0x74008801900ce 0x219a004c007002e 0x44004845d1892 0x1484000887a8013)) (q (w 0x1c00b8ab70a56 0x2240558a6e801b 0xf0c017400f8142 0x1bd434381b90da2) (w 0x5c13f800d026e 0x66492886a8023 0x21da00ec00710bd 0x1c00b8b2f007a)))))) (q (q (q (q (q (w 0x9e032885c8043 0x349c014c017000e 0x94009402b8002 0x14cc193809e8027) (w 0x9643480170efe 0x3f452189751119 0x27c04087bf00ae 0x177c46c808900a2)) (q (w 0x5d403d8179004a 0xbe00980430012 0x540af88550005 0x4e44bf85df0206) (w 0x1c245578c4b026e 0x9fc12e86cf0d0a 0x2fbc00b80670012 0x1da001c02900aa))) (q (q (w 0x5c033825d0d0a 0x5403d8878802b 0x22c18a85f113b2 0x4c01780030002) (w 0x5c00380090b46 0x2d640558a968027 0x177c3c588830112 0x109c5eb8043004a)) (q (w 0x4c13f800d02f2 0x5600b80070012 0x2e240dc807104d5 0x1e1411c855f084e) (w 0x423087830f02 0x5c0048013002a 0xe0018015800e 0xc015803900d5)))) (q (q (q (w 0x4c2ff801500ce 0x2413f837d001a 0x2245d84003802e 0x5d4319892500b2) (w 0x2840dc86988027 0x157c006877f010a 0x2f5c0098009003a 0x220a00ac0170006)) (q (w 0x542ef878b001e 0x10c00180090026 0x3e003801717ae 0xc9c04b82210f3d) (w 0x20fc00c8b5b000a 0x21a400b886310d6 0x2c2401b8060800b 0x1a9400882891362))) (q (q (w 0x2ba43a080cf0da6 0x9fc0068bf9107e 0x1400e80670086 0x240018bd7001e) (w 0x42002c869002e 0x25c02c81090076 0x22845ad8633124a 0x5c03380430bbe)) (q (w 0x562ef80048027 0x62c03e82670095 0x1efc25c819505d6 0x124400880fd0212) (w 0x4600b80430066 0x11e41f28897085d 0x2bc16580d50036 0x443d4833d0cae))))) (q (q (q (q (w 0x225444188550abe 0x19c0028013002a 0x9fc0068bd7001e 0x1c00b80030012) (w 0x1422e8002800b 0xfc2ef800a8007 0x2e01080058006 0x5c00380270009)) (q (w 0x12403f806e801f 0x3c1cd801f0152 0x46001800b0086 0x2232007c5df001d) (w 0x11fc02680831486 0x1fc3d4805b006a 0x220c00f8087009e 0x10c007883b10ee))) (q (q (w 0xc00480110016 0x2efc3b0400b800e 0x7c027802d01fa 0x1a245978003105a) (w 0x140058bf90e82 0x2d52007c5df0012 0x33643b481e50502 0x10c00f802d05c6)) (q (w 0x3c41d806717ae 0x2400680050016 0x30dc002c0170006 0xc01189da8017) (w 0x1ca005c00b000a 0x400485a3062a 0x1c00580050003 0xc0364009802e)))) (q (w 0x140008009000a 0x17000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h36 h44 h59 h64 h81 h95 h106 h107 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4040 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z983 u81 81),(R u37 Z1960 37),Z3178⟩,⟨⟨Z285,Z4144,Z285,Z285⟩,Z1201,(R Z2351 u42 42),Z3433⟩,⟨Z515,Z1431,Z2594,Z3756⟩,⟨Z761,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2802,Z3931⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4060,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1041,(R u36 Z2022 36),(R u127 Z3245 127)⟩,⟨⟨Z343,Z4165,Z343,Z343⟩,Z1227,Z2382,Z3512⟩,⟨Z550,(R u85 Z1490 85),Z2654,Z3823⟩,⟨Z814,Z1712,Z2855,Z3952⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4084 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R Z2063 u100 100),(R u127 Z3300 127)⟩,⟨Z406,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2435,Z3609⟩,⟨(R u108 Z607 108),Z1519,Z2680,Z3864⟩,⟨Z898,Z1810,Z2894,Z3979⟩⟩,⟨⟨⟨Z158,(R Z4126 u107 107),Z158,Z158⟩,(R u85 Z1156 85),(R u108 (R u106 Z2265 106) 108),Z3323⟩,⟨(R u106 Z489 106),Z1375,Z2485,Z3653⟩,⟨(R Z694 u16 16),Z1545,Z2767,(R Z3908 u107 107)⟩,⟨(R Z932 u81 81),Z1905,(R u59 (R u57 Z3003 57) 59),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1011 u28 28),(R u101 Z1986 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z289,Z4149,Z289,Z289⟩,Z1215,(R u106 Z2362 106),Z3439⟩,⟨Z519,Z1437,Z2630,Z3761⟩,⟨(R Z774 u95 95),(R Z1653 u95 95),Z2812,Z3936⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4065,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),(R u36 Z2029 36),(R u127 (R (R Z3260 u95 95) u123 123) 127)⟩,⟨(R Z350 u69 69),Z1233,Z2389,Z3521⟩,⟨(R Z562 u107 107),Z1501,(R u36 Z2659 36),Z3828⟩,⟨Z819,(R u106 Z1755 106),(R Z2880 u64 64),Z3958⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R u108 (R u106 Z2144 106) 108),Z3304⟩,⟨(R u65 Z447 65),Z1326,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3614⟩,⟨Z647,Z1530,Z2691,Z3874⟩,⟨Z906,(R (R u36 Z1842 36) u44 44),Z2909,Z3987⟩⟩,⟨⟨⟨Z172,(R Z4130 u107 107),Z172,Z172⟩,(R u85 Z1168 85),(R u101 Z2304 101),Z3328⟩,⟨Z496,(R (R Z1392 u95 95) u123 123),Z2560,Z3660⟩,⟨Z719,Z1549,Z2776,Z3915⟩,⟨Z943,(R u37 Z1910 37),Z3052,Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4050,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1015 u28 28),(R u101 Z1996 101),Z3193⟩,⟨⟨(R Z296 u69 69),Z4154,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1219,(R u106 Z2368 106),Z3491⟩,⟨Z531,Z1441,(R Z2642 u123 123),Z3776⟩,⟨Z805,(R Z1657 u95 95),Z2838,Z3941⟩⟩,⟨⟨⟨Z87,Z4071,Z87,Z87⟩,Z1076,Z2046,(R u127 Z3292 127)⟩,⟨Z382,(R u121 Z1271 121),(R Z2408 u63 63),Z3563⟩,⟨(R (R Z586 u16 16) u28 28),Z1510,(R u36 Z2664 36),Z3832⟩,⟨Z825,(R Z1761 u100 100),(R Z2884 u64 64),Z3965⟩⟩,⟨⟨⟨Z139,Z4095,Z139,Z139⟩,Z1129,(R u108 (R u106 Z2156 106) 108),Z3309⟩,⟨Z460,(R Z1338 u122 122),(R u108 Z2466 108),Z3618⟩,⟨Z657,Z1537,(R u37 (R u21 Z2710 21) 37),Z3881⟩,⟨Z922,(R u101 Z1889 101),(R u121 Z2940 121),Z4001⟩⟩,⟨⟨⟨Z179,Z4135,Z179,Z179⟩,Z1187,Z2325,Z3339⟩,⟨(R u106 Z501 106),Z1423,Z2580,Z3666⟩,⟨Z723,Z1554,Z2793,Z3920⟩,⟨Z962,(R u101 Z1935 101),(R (R Z3100 u122 122) u123 123),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4056,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1036,(R u101 Z2000 101),(R Z3207 u122 122)⟩,⟨⟨Z331,Z4158,Z331,Z331⟩,Z1223,(R u106 Z2373 106),Z3505⟩,⟨Z541,Z1447,Z2647,Z3810⟩,⟨Z809,(R u101 (R u65 Z1692 65) 101),(R u127 Z2849 127),Z3946⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4075,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),Z2053,(R u127 Z3296 127)⟩,⟨Z402,(R Z1282 u81 81),(R u127 Z2418 127),Z3569⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1514,Z2674,Z3860⟩,⟨Z883,(R u36 Z1773 36),Z2889,Z3973⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4099,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1140 21),(R u59 Z2190 59),Z3318⟩,⟨Z473,Z1358,Z2476,Z3635⟩,⟨(R Z669 u69 69),Z1541,(R u101 (R u85 Z2745 85) 101),Z3900⟩,⟨Z927,(R u101 Z1895 101),(R u121 Z2944 121),Z4011⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4139,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1195,Z2339,Z3399⟩,⟨(R u106 Z505 106),Z1427,(R Z2589 u122 122),Z3718⟩,⟨(R Z749 u16 16),Z1561,Z2797,Z3925⟩,⟨Z971,(R u101 Z1939 101),(R u127 (R u121 Z3143 121) 127),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4041,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z985 u81 81),(R u37 Z1961 37),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z286,Z4145,Z286,Z286⟩,Z1202,(R Z2354 u42 42),Z3434⟩,⟨Z516,Z1432,Z2613,Z3758⟩,⟨Z763,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2803,Z3932⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4061,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u36 Z2023 36),(R u127 Z3251 127)⟩,⟨Z346,Z1228,Z2383,Z3514⟩,⟨Z555,(R u85 Z1493 85),(R u36 Z2655 36),Z3824⟩,⟨Z815,(R u36 Z1724 36),Z2859,Z3953⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4085,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u121 (R u106 Z2096 106) 121),Z3301⟩,⟨(R u1 Z408 1),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2437,Z3610⟩,⟨(R u108 Z610 108),Z1520,Z2682,Z3866⟩,⟨Z899,(R (R Z1813 u100 100) u107 107),Z2896,Z3981⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4127 u107 107),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1158 85),(R u108 (R (R Z2274 u100 100) u107 107) 108),Z3325⟩,⟨Z491,(R (R Z1389 u95 95) u123 123),(R u121 Z2516 121),Z3654⟩,⟨Z708,Z1546,Z2768,Z3909⟩,⟨(R Z933 u81 81),(R u37 Z1906 37),(R u59 (R u57 Z3013 57) 59),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1012,(R u101 Z1987 101),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z291,Z4150,Z291,Z291⟩,Z1216,Z2365,Z3458⟩,⟨Z520,Z1438,Z2636,Z3762⟩,⟨(R Z775 u95 95),(R Z1654 u95 95),Z2813,Z3937⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4066,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),(R u36 Z2030 36),(R u127 (R (R Z3262 u95 95) u123 123) 127)⟩,⟨(R Z352 u69 69),Z1234,Z2391,Z3522⟩,⟨(R Z564 u107 107),Z1503,Z2660,Z3829⟩,⟨Z820,(R u106 Z1756 106),(R Z2881 u64 64),Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4089,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u108 (R u106 Z2145 106) 108),Z3306⟩,⟨(R u65 Z449 65),Z1328,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3615⟩,⟨Z648,Z1532,(R Z2696 u100 100),Z3875⟩,⟨Z908,(R (R u36 Z1843 36) u44 44),Z2910,Z3990⟩⟩,⟨⟨⟨Z173,(R Z4131 u107 107),Z173,Z173⟩,(R u85 Z1171 85),(R u101 Z2311 101),Z3331⟩,⟨(R u106 Z498 106),(R (R Z1393 u95 95) u123 123),(R (R Z2562 u49 49) u58 58),Z3661⟩,⟨Z720,Z1550,Z2790,Z3916⟩,⟨Z944,(R u37 Z1913 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨Z35,Z4051,Z35,Z35⟩,Z1017,(R u101 Z1997 101),Z3198⟩,⟨⟨(R Z298 u69 69),Z4155,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,Z2370,Z3495⟩,⟨Z532,Z1443,(R Z2644 u123 123),Z3778⟩,⟨Z806,Z1658,Z2839,Z3943⟩⟩,⟨⟨⟨Z88,Z4072,Z88,Z88⟩,(R u21 Z1077 21),Z2047,(R u127 Z3293 127)⟩,⟨Z388,(R u121 Z1274 121),(R u127 Z2411 127),Z3564⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1511,Z2665,Z3854⟩,⟨Z826,Z1765,(R Z2885 u64 64),Z3966⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,(R u21 Z1130 21),(R u108 (R u106 Z2158 106) 108),Z3310⟩,⟨Z462,(R Z1339 u122 122),(R u108 Z2468 108),Z3619⟩,⟨Z660,Z1538,(R u37 (R u21 Z2716 21) 37),Z3895⟩,⟨Z923,(R u101 Z1890 101),(R u121 Z2941 121),Z4003⟩⟩,⟨⟨⟨Z181,Z4136,Z181,Z181⟩,Z1189,Z2329,Z3341⟩,⟨Z502,Z1424,Z2583,Z3668⟩,⟨Z724,Z1556,Z2794,Z3922⟩,⟨Z967,(R u101 Z1936 101),(R u127 (R u121 Z3132 121) 127),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4057,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u36 Z2016 36),(R Z3209 u122 122)⟩,⟨⟨Z333,Z4159,Z333,Z333⟩,Z1224,(R u106 Z2374 106),Z3506⟩,⟨Z543,(R u85 Z1478 85),Z2648,Z3816⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),(R u127 Z2850 127),Z3947⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4076,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),Z2057,(R u127 Z3297 127)⟩,⟨Z403,Z1288,(R u127 Z2424 127),Z3570⟩,⟨(R u108 Z595 108),Z1515,Z2675,Z3861⟩,⟨Z894,(R u36 Z1774 36),Z2890,Z3974⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4100,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1142 21),(R (R Z2192 u41 41) u44 44),Z3319⟩,⟨(R Z484 u42 42),(R u59 Z1360 59),(R u108 Z2478 108),Z3641⟩,⟨(R Z670 u69 69),Z1542,(R u101 (R u85 Z2746 85) 101),Z3901⟩,⟨Z929,(R u101 Z1896 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4013⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4141,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1197,Z2343,Z3417⟩,⟨Z506,Z1428,(R Z2591 u122 122),Z3742⟩,⟨Z755,(R Z1579 u63 63),Z2798,Z3926⟩,⟨Z972,(R u101 Z1941 101),(R u127 (R u121 Z3144 121) 127),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,Z989,(R u37 Z1972 37),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z287,Z4146,Z287,Z287⟩,Z1213,(R u106 Z2356 106),Z3436⟩,⟨Z517,Z1433,Z2626,Z3759⟩,⟨(R Z771 u95 95),Z1643,Z2804,Z3933⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2025,(R u127 (R Z3258 u123 123) 127)⟩,⟨(R Z348 u69 69),Z1230,Z2386,Z3515⟩,⟨(R Z560 u107 107),(R Z1496 u95 95),(R u36 Z2657 36),Z3825⟩,⟨Z817,(R u36 Z1728 36),Z2872,Z3954⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4086,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1108 85),(R u121 (R u106 Z2100 106) 121),Z3302⟩,⟨(R u65 Z434 65),(R (R Z1314 u28 28) u58 58),(R (R Z2456 u44 44) u64 64),Z3612⟩,⟨Z612,Z1527,Z2684,Z3868⟩,⟨Z901,(R u36 Z1825 36),Z2907,Z3983⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4128 u107 107),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1159 85),Z2276,Z3326⟩,⟨(R u106 Z492 106),(R (R Z1390 u95 95) u123 123),(R Z2537 u81 81),Z3656⟩,⟨Z709,Z1547,Z2770,Z3911⟩,⟨Z936,(R u37 Z1907 37),(R u59 (R u57 Z3014 57) 59),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4047,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1013 u28 28),(R u101 Z1988 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z292,Z4151,Z292,Z292⟩,Z1217,(R u106 Z2366 106),Z3460⟩,⟨Z521,Z1439,Z2639,Z3763⟩,⟨(R Z776 u95 95),(R Z1655 u95 95),(R Z2832 u63 63),Z3938⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4069 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),Z2031,(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩,⟨(R Z378 u16 16),(R u121 Z1265 121),Z2395,Z3524⟩,⟨Z565,Z1504,(R u36 Z2661 36),Z3830⟩,⟨Z822,Z1757,Z2882,Z3963⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4090,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u108 (R u106 Z2147 106) 108),Z3307⟩,⟨Z455,(R Z1336 u122 122),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3616⟩,⟨Z651,Z1533,(R Z2698 u100 100),Z3876⟩,⟨Z920,(R (R u36 Z1844 36) u44 44),Z2911,(R Z3997 u107 107)⟩⟩,⟨⟨⟨Z175,Z4133,Z175,Z175⟩,(R Z1180 u95 95),(R u101 Z2317 101),Z3333⟩,⟨Z499,Z1421,(R (R Z2563 u49 49) u58 58),Z3663⟩,⟨Z721,Z1551,Z2791,Z3918⟩,⟨Z945,(R u101 Z1932 101),Z3096,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4052,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1022,(R u101 Z1998 101),(R Z3205 u122 122)⟩,⟨⟨Z300,Z4156,Z300,Z300⟩,Z1221,Z2371,Z3500⟩,⟨Z538,Z1445,(R Z2645 u123 123),Z3782⟩,⟨Z807,(R u37 (R u1 Z1666 1) 37),(R u127 Z2840 127),Z3944⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4073,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),Z2051,(R u127 Z3294 127)⟩,⟨Z400,(R u121 Z1277 121),(R u127 Z2416 127),Z3566⟩,⟨(R (R Z589 u28 28) u44 44),Z1512,(R u36 Z2666 36),Z3858⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1770 36),Z2886,(R Z3971 u107 107)⟩⟩,⟨⟨⟨Z146,Z4097,Z146,Z146⟩,(R u21 Z1131 21),(R (R u106 Z2168 106) u122 122),Z3316⟩,⟨Z470,(R Z1340 u122 122),(R u108 Z2472 108),Z3620⟩,⟨(R Z666 u69 69),Z1539,(R u101 (R u85 Z2736 85) 101),Z3896⟩,⟨Z924,(R u101 Z1891 101),(R u121 Z2942 121),Z4006⟩⟩,⟨⟨⟨Z184,Z4137,Z184,Z184⟩,Z1191,Z2332,Z3384⟩,⟨(R u106 Z503 106),Z1425,Z2586,Z3670⟩,⟨Z740,Z1558,Z2795,Z3923⟩,⟨Z969,(R u101 Z1937 101),(R u121 Z3137 121),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1039,(R u36 Z2017 36),(R Z3210 u122 122)⟩,⟨⟨Z334,Z4162,Z334,Z334⟩,Z1225,Z2375,Z3509⟩,⟨Z544,(R u85 Z1481 85),Z2651,Z3818⟩,⟨Z812,(R u101 (R u65 Z1703 65) 101),Z2851,Z3948⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4077,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1104 85),(R Z2058 u100 100),(R u127 Z3298 127)⟩,⟨Z404,Z1305,(R u127 Z2428 127),Z3572⟩,⟨(R u108 Z598 108),Z1516,Z2677,Z3862⟩,⟨Z896,(R u36 Z1775 36),Z2892,Z3977⟩⟩,⟨⟨⟨Z155,(R Z4124 u107 107),Z155,Z155⟩,(R u21 Z1144 21),(R u108 (R u106 Z2261 106) 108),Z3321⟩,⟨Z486,(R (R Z1362 u25 25) u28 28),(R u108 Z2479 108),Z3651⟩,⟨Z671,Z1543,Z2753,Z3902⟩,⟨(R Z930 u81 81),(R u101 Z1898 101),(R u59 (R u57 Z3001 57) 59),Z4017⟩⟩,⟨⟨⟨Z247,Z4142,Z247,Z247⟩,Z1199,Z2344,Z3427⟩,⟨Z512,Z1429,(R Z2592 u122 122),Z3746⟩,⟨Z757,Z1606,Z2799,Z3927⟩,⟨Z980,Z1957,(R u121 Z3150 121),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4043,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1010 u28 28),(R u101 Z1985 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z288,Z4148,Z288,Z288⟩,Z1214,(R u106 Z2361 106),Z3437⟩,⟨Z518,Z1435,Z2627,Z3760⟩,⟨(R Z773 u95 95),Z1647,Z2806,Z3935⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4063,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1060 85),(R u36 Z2028 36),(R u127 (R (R Z3259 u95 95) u123 123) 127)⟩,⟨(R Z349 u69 69),Z1231,Z2387,Z3517⟩,⟨(R Z561 u107 107),Z1500,Z2658,Z3827⟩,⟨Z818,(R Z1737 u42 42),Z2875,Z3957⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4087,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u121 Z2109 121),Z3303⟩,⟨(R u65 Z443 65),Z1325,(R (R Z2457 u16 16) u44 44),Z3613⟩,⟨Z645,Z1529,Z2688,Z3873⟩,⟨Z903,(R (R u36 Z1839 36) u44 44),Z2908,Z3985⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4129 u107 107),(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1167 85),(R u37 Z2278 37),Z3327⟩,⟨(R u106 Z495 106),(R Z1391 u123 123),Z2541,Z3658⟩,⟨Z718,Z1548,Z2771,Z3914⟩,⟨Z941,(R u37 Z1908 37),(R u59 (R u57 Z3015 57) 59),(R Z4024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1014 u28 28),(R u101 Z1995 101),Z3187⟩,⟨⟨Z293,Z4152,Z293,Z293⟩,Z1218,(R u106 Z2367 106),Z3488⟩,⟨Z522,Z1440,(R Z2641 u123 123),Z3764⟩,⟨Z804,(R Z1656 u95 95),(R u127 Z2837 127),Z3940⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2045,(R u127 Z3291 127)⟩,⟨(R Z379 u16 16),(R u121 Z1268 121),Z2400,Z3525⟩,⟨Z567,Z1507,(R u36 Z2663 36),Z3831⟩,⟨Z823,(R u106 Z1758 106),(R Z2883 u64 64),Z3964⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1128,(R u108 (R u106 Z2154 106) 108),Z3308⟩,⟨Z459,(R Z1337 u122 122),(R u108 Z2462 108),Z3617⟩,⟨Z656,Z1536,(R Z2699 u100 100),Z3879⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z3999⟩⟩,⟨⟨⟨Z178,Z4134,Z178,Z178⟩,Z1182,(R u101 Z2322 101),Z3335⟩,⟨(R u106 Z500 106),Z1422,(R (R Z2565 u49 49) u58 58),Z3665⟩,⟨Z722,Z1552,Z2792,Z3919⟩,⟨Z946,(R u101 Z1934 101),(R u108 Z3097 108),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4055 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1026,(R u101 Z1999 101),(R Z3206 u122 122)⟩,⟨⟨(R Z323 u5 5),Z4157,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1222,(R u106 Z2372 106),Z3501⟩,⟨Z539,Z1446,(R Z2646 u123 123),Z3783⟩,⟨Z808,(R u37 (R u1 Z1672 1) 37),(R u127 Z2841 127),Z3945⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4074,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),Z2052,(R u127 Z3295 127)⟩,⟨Z401,(R u121 Z1280 121),Z2417,Z3568⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1513,(R u36 Z2667 36),Z3859⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1771 36),Z2887,Z3972⟩⟩,⟨⟨⟨Z149,Z4098,Z149,Z149⟩,(R u21 Z1133 21),Z2188,Z3317⟩,⟨Z471,Z1341,(R u108 Z2474 108),Z3632⟩,⟨(R Z668 u69 69),Z1540,(R u101 (R u85 Z2742 85) 101),Z3897⟩,⟨Z925,(R u101 Z1894 101),(R u121 Z2943 121),Z4009⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4138,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1193,Z2333,Z3395⟩,⟨(R u106 Z504 106),Z1426,(R Z2588 u122 122),Z3716⟩,⟨Z743,Z1559,Z2796,Z3924⟩,⟨Z970,(R u101 Z1938 101),(R u121 Z3138 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4059,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1040,Z2019,(R u127 Z3239 127)⟩,⟨⟨Z335,Z4163,Z335,Z335⟩,Z1226,Z2379,Z3510⟩,⟨Z546,(R u85 Z1482 85),(R u36 Z2653 36),Z3820⟩,⟨Z813,(R u101 (R u65 Z1704 65) 101),(R u127 Z2852 127),(R Z3951 u107 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4083 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1105 85),(R Z2062 u100 100),(R u127 Z3299 127)⟩,⟨Z405,(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2430 u107 107),Z3608⟩,⟨(R u108 Z600 108),Z1518,Z2678,Z3863⟩,⟨Z897,Z1791,Z2893,Z3978⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4125 u107 107),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1145 21),(R u108 (R u106 Z2262 106) 108),Z3322⟩,⟨Z488,Z1369,(R u108 Z2480 108),Z3652⟩,⟨Z690,Z1544,Z2764,Z3903⟩,⟨(R Z931 u81 81),(R u101 (R Z1904 u69 69) 101),(R u59 (R u57 Z3002 57) 59),Z4018⟩⟩,⟨⟨⟨Z284,Z4143,Z284,Z284⟩,Z1200,Z2345,Z3432⟩,⟨Z513,Z1430,(R Z2593 u122 122),Z3752⟩,⟨Z759,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2800,(R Z3930 u107 107)⟩,⟨Z982,Z1958,Z3158,Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
