import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2611480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (lf 11879686309) (lf 14832738501) (lf 9076870068535266394310)) (node (node (lf 110511187435657) (lf 138548129792016) (lf 110511187435657) (lf 110511187435657)) (lf 33538661834789) (lf 1728595) (lf 132507192058031)) (node (node (lf 47832446984211) (lf 126456051843126) (lf 47832446984211) (lf 47832446984211)) (lf 68723570810909) (lf 123709622395033) (lf 17249018073)) (node (lf 11342749829) (lf 56630151028807) (lf 69825498701915) (lf 141303956250849))) (node (node (node (lf 13221568645) (lf 3342673) (lf 13221568645) (lf 13221568645)) (lf 4228243471) (lf 4058707078566841466894) (lf 66527500509225)) (node (node (lf 96216999387271) (lf 1277980) (lf 96216999387271) (lf 96216999387271)) (lf 34088551858198) (lf 5704925252) (lf 62129856716849)) (node (node (lf 2147688470) (lf 131955623329876) (lf 2147688470) (lf 2147688470)) (lf 139100905906333) (lf 16846135515) (lf 2072701)) (node (lf 10847144907794660253702) (lf 127008023109831) (lf 1008928926708973774) (lf 3178765))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (lf 62125695688721) (lf 62127843434513) (lf 132506789159081)) (node (node (lf 369322658980085779) (lf 1638472) (lf 369322658980085779) (lf 369322658980085779)) (lf 2039991) (lf 51682885648454) (lf 8892402629997261095088)) (node (node (lf 33537319477275) (lf 136354877866086) (lf 33537319477275) (lf 33537319477275)) (lf 140200551833775) (lf 53332555767837) (lf 69827243663455)) (node (lf 57727112241189) (lf 468418346611146760) (lf 123709890961569) (lf 3195173))) (node (node (node (lf 22541666164741) (lf 3187075) (lf 22541666164741) (lf 22541666164741)) (lf 16174686377) (lf 123709085573265) (lf 15906480301)) (node (node (lf 117108257235077) (lf 131952670539816) (lf 117108257235077) (lf 117108257235077)) (lf 4228341811) (lf 119311441764553) (lf 2056403)) (node (lf 10805813401) (lf 46734143692805) (lf 139103053766813) (lf 141304359002361)) (node (lf 8560081976655523119240) (lf 181425459019852) (lf 127558517031076) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 15906480269) (lf 9076870068535266164902)) (node (node (lf 7379454317793767399558) (lf 92369177608216) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 4026966052) (lf 6107619411) (lf 140203773452495)) (node (node (lf 10256777044238822162438) (lf 139650191573046) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12685107357) (lf 9150562459341049888920) (lf 8389615707)) (node (lf 810742502202318980) (lf 56629748359175) (lf 69825364451415) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3293523) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 14027448463) (lf 15638257833)) (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (lf 12819292327) (lf 121510330785941) (lf 4169459615997977296944)) (node (node (lf 10268893333) (lf 123159664394326) (lf 10268893333) (lf 10268893333)) (lf 69823216672815) (lf 14967070875) (lf 68727664902204)) (node (lf 127005875314855) (lf 963883583378350214) (lf 53332690051153) (lf 3227927))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (lf 11215841098488869093392) (lf 62128917192781) (lf 68727060930605)) (node (node (lf 10403111059) (lf 1884262) (lf 10403111059) (lf 10403111059)) (lf 1482905) (lf 423386199232135190) (lf 1007715)) (node (node (lf 6936696433977169445004) (lf 138554572243056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 2105535) (lf 68725718556749) (lf 69827176546398)) (node (lf 216195324652584968) (lf 114912455614601) (lf 9445746397716005191840) (lf 3162407))) (node (node (node (lf 40133852274697) (lf 83572547584016) (lf 40133852274697) (lf 40133852274697)) (lf 3691421747) (lf 114912724066449) (lf 62129856897103)) (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (lf 12819341499) (lf 136904298930391) (lf 1728691)) (node (lf 15100813469) (lf 117111747322053) (lf 139103322218701) (lf 141304358969585)) (node (lf 163831125229612) (lf 14631420108) (lf 61029942616135) (lf 3178813)))) (node (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 6376005711) (lf 62129454243913)) (node (node (lf 95117487743109) (lf 116558433779736) (lf 95117487743109) (lf 95117487743109)) (lf 12148056213) (lf 14698586323) (lf 1144046262788341966)) (node (node (lf 118209782145171) (lf 126457259802696) (lf 118209782145171) (lf 118209782145171)) (lf 12685058221) (lf 6376104027) (lf 13946306041455445753914)) (node (lf 56628003282983) (lf 12027736546106405347334) (lf 12913288357382577635406) (lf 3227907))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (lf 11745419407) (lf 16040845519) (lf 136904835915977)) (node (node (lf 6493974569610265067656) (lf 126454307012636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 105015642742935) (lf 972894631594852500) (lf 132507192107217)) (node (node (lf 1270046982634954770) (lf 138552827412566) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1432213954964668462) (lf 53332555817045) (lf 141304224653533)) (node (lf 127005875298439) (lf 44535120453701) (lf 53332622934096) (lf 3293467))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 62128917192721) (lf 16980517101)) (node (node (lf 86321931657363) (lf 2080894) (lf 86321931657363) (lf 86321931657363)) (lf 1384601) (lf 122609976533143) (lf 811059)) (node (node (lf 8117414157133615890572) (lf 139654889193596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 2105533) (lf 105180088500219139439820828) (lf 141304358756543)) (node (lf 468400752277356552) (lf 7969930299079227113608) (lf 1859683) (lf 3309863))) (node (node (node (lf 92918464454791) (lf 100065222246416) (lf 92918464454791) (lf 92918464454791)) (lf 3691405331) (lf 132506252353737) (lf 69826438291535)) (node (node (lf 7822230220957683957892) (lf 126455917625396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550824091) (lf 136903762043033) (lf 16712130775)) (node (lf 1351717) (lf 117111478853765) (lf 121510330736797) (lf 17249067249)) (node (lf 12483674284) (lf 7315529805) (lf 61029808136231) (lf 3162431)))) (node (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 5302181903) (lf 57731273269289)) (node (node (lf 918828891648401540) (lf 131951596797976) (lf 918828891648401540) (lf 918828891648401540)) (lf 34638307680279) (lf 14698569875) (lf 1974385)) (node (node (lf 963870385950048390) (lf 139651399532616) (lf 963870385950048390) (lf 963870385950048390)) (lf 16980091053) (lf 6376087635) (lf 17114816731)) (node (lf 30239724199943) (lf 113812943986823) (lf 140202833862871) (lf 3326211))) (node (node (node (lf 2617434119) (lf 3293535) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 53331750412361) (lf 16175145129)) (node (node (lf 7674638256168252833928) (lf 139648446742556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405017) (lf 52232641470535) (lf 141303419347153)) (node (node (lf 102265051635858) (lf 136354475212896) (lf 102265051635858) (lf 102265051635858)) (lf 12819292335) (lf 51133398294557) (lf 1153060609606779068)) (node (lf 1035927981531652230) (lf 44535120437257) (lf 53332488618016) (lf 3244321))) (node (node (node (lf 40133852209159) (lf 3285391) (lf 40133852209159) (lf 40133852209159)) (lf 132503030833321) (lf 123709085573321) (lf 139104396091565)) (node (node (lf 117110136283283) (lf 116559507521576) (lf 117110136283283) (lf 117110136283283)) (lf 1116992775226982552) (lf 9076770979996205891734) (lf 2023651)) (node (lf 53328528777233) (lf 1153025970829394080) (lf 139103322218715) (lf 9445881521099733975230)) (node (lf 11879653541) (lf 8560262142083443753096) (lf 15906709701) (lf 3244331))) (node (node (node (lf 84122371432581) (lf 123154966773776) (lf 84122371432581) (lf 84122371432581)) (lf 12550856883) (lf 8855446076609906966728) (lf 13503584177088541343790)) (node (node (lf 47830433718291) (lf 109963377180726) (lf 47830433718291) (lf 47830433718291)) (lf 68723570860085) (lf 136903762026697) (lf 16577781975)) (node (lf 1315075283132653572) (lf 14295801989) (lf 9298167940976811278492) (lf 17249050873)) (node (lf 7315267629) (lf 14027432133) (lf 495453140528185382) (lf 3326271))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 155653) (lf 155653)) (lf 12685025453) (lf 15906480325) (lf 9076870068535266394278)) (node (node (lf 110512261243017) (lf 139647641436176) (lf 110512261243017) (lf 110512261243017)) (lf 32988906012708) (lf 5839167571) (lf 140203907735759)) (node (node (lf 47832446984199) (lf 131953610063926) (lf 47832446984199) (lf 47832446984199)) (lf 68723570745373) (lf 136904298930329) (lf 1153058410315186392)) (node (lf 12148121765) (lf 43435608825863) (lf 53332690001999) (lf 17249018097))) (node (node (node (lf 10000375941) (lf 3162451) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 14027448519) (lf 16175145191)) (node (node (lf 113809185431687) (lf 92369446043676) (lf 113809185431687) (lf 113809185431687)) (lf 30239925518358) (lf 6174711876) (lf 62129722499121)) (node (node (lf 1677901832) (lf 136353669906516) (lf 1677901832) (lf 1677901832)) (lf 9298010295745849426076) (lf 14832853147) (lf 68727731888189)) (node (lf 10847144912193109417990) (lf 118211393151111) (lf 1144037465621479630) (lf 3293455))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (lf 26941055115281) (lf 53331750395977) (lf 9150666052579047833768)) (node (node (lf 10134659219) (lf 1736788) (lf 10134659219) (lf 10134659219)) (lf 12282306713) (lf 51682885648406) (lf 9445818464107209818288)) (node (node (lf 51131384569883) (lf 138553901154406) (lf 51131384569883) (lf 51131384569883)) (lf 1564861) (lf 68725987057741) (lf 69827243663423)) (node (lf 26940786663433) (lf 114912455614661) (lf 123709622460577) (lf 3227941))) (node (node (node (lf 40133852209157) (lf 3219847) (lf 40133852209157) (lf 40133852209157)) (lf 132503030800529) (lf 132505178595473) (lf 1135039063399170220)) (node (node (lf 117110136316053) (lf 136350717116456) (lf 117110136316053) (lf 117110136316053)) (lf 4228341787) (lf 136903762043093) (lf 2056371)) (node (lf 123705863938201) (lf 46734412128261) (lf 123709890928845) (lf 141304359002353)) (node (lf 385069) (lf 1695949) (lf 129757540286628) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 8707854109071898083468) (lf 9076870067985174806694)) (node (node (lf 7379454317793767399556) (lf 98966247473176) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 12148170917) (lf 5839151123) (lf 140203773452463)) (node (node (lf 118207768879251) (lf 116561655005256) (lf 118207768879251) (lf 118207768879251)) (lf 16980091067) (lf 9150593986187843141784) (lf 8389615675)) (node (lf 1368103) (lf 56630687948871) (lf 69825364418639) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3342675) (lf 13221666949) (lf 13221666949)) (lf 11879702671) (lf 14966972615) (lf 136905372803303)) (node (node (lf 26940249612297) (lf 116558702215196) (lf 26940249612297) (lf 26940249612297)) (lf 12819292311) (lf 121510330671253) (lf 508967238280806448)) (node (node (lf 10805780629) (lf 126458199326806) (lf 10805780629) (lf 10805780629)) (lf 1432179320012849198) (lf 16846119067) (lf 68727664771132)) (node (lf 127004935774343) (lf 1035941177416278150) (lf 53332690051105) (lf 3277079))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (lf 11216124826914795126824) (lf 62128917192777) (lf 62129722466349)) (node (node (lf 12013723795) (lf 1966192) (lf 12013723795) (lf 12013723795)) (lf 2039989) (lf 119311441748167) (lf 1007699)) (node (node (lf 8117288054694580748428) (lf 139654083887216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 17248542881) (lf 51132995575837) (lf 69827176546366)) (node (lf 468400752277372964) (lf 119310502125705) (lf 9445746397716005126304) (lf 3211559))) (node (node (node (lf 40134926016521) (lf 85771570872336) (lf 40134926016521) (lf 40134926016521)) (lf 3959857203) (lf 132506252353741) (lf 62129856897071)) (node (node (lf 117110136283269) (lf 109963242962996) (lf 117110136283269) (lf 117110136283269)) (lf 12685107355) (lf 123709622509721) (lf 1126035161941164210)) (node (lf 10805780625) (lf 13758963909) (lf 123709890863261) (lf 141304358969569)) (node (lf 1433773) (lf 1679437) (lf 61029808365639) (lf 3277117)))) (node (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 7449747535) (lf 62129454243881)) (node (node (lf 95118293082253) (lf 117657945423896) (lf 95118293082253) (lf 95118293082253)) (lf 846776247694688404) (lf 14295916691) (lf 1080995317645164718)) (node (node (lf 118209782145159) (lf 131954818023496) (lf 118209782145159) (lf 118209782145159)) (lf 12685058205) (lf 6241869907) (lf 17114833147)) (node (lf 30239321546759) (lf 12027736550504854511622) (lf 123710025195735) (lf 3252619))) (node (node (node (lf 1543577607) (lf 3342685) (lf 1543577607) (lf 1543577607)) (lf 16040452263) (lf 14966972559) (lf 128108608430249)) (node (node (lf 7674566190327676371080) (lf 131951865233436) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9076653868811560468630) (lf 990909030104334484) (lf 132507192107185)) (node (node (lf 1270064576834273307) (lf 139652339056726) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 11732696719070832541742) (lf 68725987057755) (lf 139104127525053)) (node (lf 819750800968704134) (lf 57729259987013) (lf 53332622934048) (lf 3326235))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702673) (lf 101553310987325458780586000) (lf 16175177933)) (node (node (lf 117108257235091) (lf 98967321215016) (lf 117108257235091) (lf 117108257235091)) (lf 2039977) (lf 9076798002144061571270) (lf 679987)) (node (lf 1318945) (lf 1450145) (lf 105181121531399715726917660) (lf 140203773386943)) (node (lf 11342766245) (lf 8560226109437932765320) (lf 23757373539) (lf 3326247))) (node (node (node (lf 110510650499207) (lf 109960827043856) (lf 110510650499207) (lf 110510650499207)) (lf 11289668611578937106450) (lf 123709085524113) (lf 69826438291503)) (node (node (lf 7822230220957885309060) (lf 131953475846196) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16845856923) (lf 123709622493385) (lf 17114783975)) (node (lf 29140078370853) (lf 13490495621) (lf 139103053717661) (lf 17249067233)) (node (lf 1417261) (lf 6241755205) (lf 495453140528414790) (lf 3211583)))) (node (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 7449862223) (lf 66528037642313)) (node (node (lf 918828892453732493) (lf 136349643374616) (lf 918828892453732493) (lf 918828892453732493)) (lf 30239992635415) (lf 1744981) (lf 62129856946281)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 16980091037) (lf 8255168603) (lf 17114816699)) (node (lf 56628540203047) (lf 127008023060679) (lf 140202833862863) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 62127843434569) (lf 16712016073)) (node (node (lf 1204243) (lf 1376296) (lf 1204243) (lf 1204243)) (lf 16711606453) (lf 52232641470487) (lf 132507057660081)) (node (node (lf 119859250954395) (lf 138553498501216) (lf 119859250954395) (lf 119859250954395)) (lf 17114325175) (lf 68725718605853) (lf 1139548160517701820)) (node (lf 1384489) (lf 468418346611163204) (lf 123710025212121) (lf 3293473))) (node (node (node (lf 40134925950983) (lf 3342703) (lf 40134925950983) (lf 40134925950983)) (lf 11879686289) (lf 132505178595529) (lf 132507057627309)) (node (node (lf 86321931657349) (lf 117659019165736) (lf 86321931657349) (lf 86321931657349)) (lf 4228358203) (lf 9076798002144061472918) (lf 2023635)) (node (lf 53328528744465) (lf 1613893) (lf 123709890977949) (lf 9445881521099197104318)) (node (lf 97318121808009) (lf 647245) (lf 15906414757) (lf 3260715))) (node (node (node (lf 110510650499205) (lf 126453501706256) (lf 110510650499205) (lf 110510650499205)) (lf 12282388627) (lf 8265082710607389065360) (lf 13503584176538181550126)) (node (node (lf 30238247673863) (lf 116560447045686) (lf 30238247673863) (lf 30238247673863)) (lf 68723570860061) (lf 119311307448473) (lf 16577781943)) (node (lf 1315079681447600132) (lf 954875284611965060) (lf 9298154428528259072156) (lf 141304224686305)) (node (lf 4094009381) (lf 14832771277) (lf 128108608413863) (lf 3350935))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (lf 15906250925) (lf 13758931085) (lf 8781695141208057757862)) (node (node (lf 6198790635083801870468) (lf 85772107743256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4026966066) (lf 6107603027) (lf 140203907735727)) (node (node (lf 10256632912558071889926) (lf 136351656640566) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 11658617006051033448476) (lf 136903761928345) (lf 2056315)) (node (lf 11611185285) (lf 56630687899719) (lf 69825498701911) (lf 17249018081))) (node (node (node (lf 11074117765) (lf 3227987) (lf 11074117765) (lf 11074117765)) (lf 4058562945784431820814) (lf 14966989007) (lf 16712016103)) (node (node (lf 113811198713999) (lf 98966515908636) (lf 113811198713999) (lf 113811198713999)) (lf 34088551759894) (lf 121510599237843) (lf 508967238281003088)) (node (node (lf 17593863946248) (lf 138552693194836) (lf 17593863946248) (lf 17593863946248)) (lf 1564735) (lf 14967070931) (lf 68726792364093)) (node (lf 100617059377319) (lf 127007486173319) (lf 1144036915530088654) (lf 3162391))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (lf 62125695672361) (lf 62127843418185) (lf 1941613)) (node (node (lf 12013707411) (lf 1753174) (lf 12013707411) (lf 12013707411)) (lf 16711606425) (lf 47834259308566) (lf 9445818464106941382832)) (node (node (lf 51131384602653) (lf 139653412798566) (lf 51131384602653) (lf 51131384602653)) (lf 1564849) (lf 53332555702301) (lf 69827243532351)) (node (lf 57727649128487) (lf 119310502125765) (lf 9445746397716005191888) (lf 3309861))) (node (node (node (lf 40134925950981) (lf 3277179) (lf 40134925950981) (lf 40134925950981)) (lf 16174686353) (lf 123709085556937) (lf 1957999)) (node (node (lf 99516339626117) (lf 138549740404776) (lf 99516339626117) (lf 99516339626117)) (lf 8254906427) (lf 119311441764505) (lf 1859795)) (node (lf 10805813393) (lf 1459208065542299652) (lf 139103322218709) (lf 141304359002337)) (node (lf 483373) (lf 1794253) (lf 129757942939812) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 1695823) (lf 1908841)) (node (node (lf 9887797121271134789636) (lf 100065759117336) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12685058213) (lf 12470404365078758055954) (lf 131407143362735)) (node (node (lf 118207768879239) (lf 117661166649416) (lf 118207768879239) (lf 118207768879239)) (lf 139100906021045) (lf 9150593986187708924056) (lf 8523833435)) (node (lf 30239724216359) (lf 56630687883271) (lf 12913153249393756520526) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3178845) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 16040714439) (lf 132506789404873)) (node (node (lf 44533509529617) (lf 117658213859356) (lf 44533509529617) (lf 44533509529617)) (lf 12282290327) (lf 990910679573217476) (lf 508967238012370992)) (node (node (lf 10268876937) (lf 131955757547606) (lf 10268876937) (lf 10268876937)) (lf 1432213954964701238) (lf 9224371956933029675162) (lf 68726725247036)) (node (lf 127005875364007) (lf 1035945575865442438) (lf 53332689952801) (lf 3326231))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (lf 11216124826914795126800) (lf 53331750363153) (lf 1639371844329504812)) (node (node (lf 12013756563) (lf 2031736) (lf 12013756563) (lf 12013756563)) (lf 12148088985) (lf 122610110881991) (lf 1007667)) (node (node (lf 8117414157133615939732) (lf 138555109113976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548465) (lf 68725718556701) (lf 69827176415294)) (node (lf 468396903785332744) (lf 119311039013001) (lf 9445746397715736690848) (lf 3227943))) (node (node (node (lf 40134926082057) (lf 1179664) (lf 40134926082057) (lf 40134926082057)) (lf 3557187603) (lf 123709085556881) (lf 69826572574799)) (node (node (lf 6641530511650192507012) (lf 116560312827956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819325107) (lf 136903762043081) (lf 17114800375)) (node (lf 15100813465) (lf 112713432342661) (lf 139103322218653) (lf 17249067257)) (node (lf 1532077) (lf 5436448837) (lf 61029808365607) (lf 3309885)))) (node (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 6375989319) (lf 66527500755017)) (node (node (lf 112710479126669) (lf 123155503644696) (lf 112710479126669) (lf 112710479126669)) (lf 1499191) (lf 14698602707) (lf 1144046262788145326)) (node (node (lf 819738705199775878) (lf 136352864600136) (lf 819738705199775878) (lf 819738705199775878)) (lf 16980091061) (lf 8255152219) (lf 16980599003)) (node (lf 56628540153895) (lf 118211393167559) (lf 140202833862875) (lf 3260675))) (node (node (node (lf 2617319431) (lf 3211615) (lf 2617319431) (lf 2617319431)) (lf 16040583343) (lf 16040714383) (lf 16712081641)) (node (node (lf 7674638256168252850316) (lf 136349911810076) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1499317) (lf 990910679573102740) (lf 132507192074449)) (node (node (lf 120407060603027) (lf 126458870415456) (lf 120407060603027) (lf 120407060603027)) (lf 12819325111) (lf 53332555816989) (lf 1153060609606910172)) (node (lf 1035923583082487942) (lf 40136939708425) (lf 436900847076114464) (lf 3178785))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (lf 16174686383) (lf 101553901283135817486237712) (lf 16175177901)) (node (node (lf 99516339626131) (lf 100066832859176) (lf 99516339626131) (lf 99516339626131)) (lf 2039961) (lf 8191327264458147414166) (lf 67076786634802)) (node (lf 18143888220177) (lf 2105521) (lf 105181121517887267174711324) (lf 9445881521099734106334)) (node (lf 11879653543) (lf 8560262138234951729288) (lf 1892579) (lf 3162411))) (node (node (node (lf 110511187370119) (lf 116557896908816) (lf 110511187370119) (lf 110511187370119)) (lf 12550840499) (lf 132505178546321) (lf 69826438094895)) (node (node (lf 1237015) (lf 136351522422836) (lf 1237015) (lf 1237015)) (lf 1548349) (lf 136904298930389) (lf 17114783959)) (node (lf 24741763391493) (lf 14295867589) (lf 139103053652125) (lf 141304224751857)) (node (lf 3288703013) (lf 7315497029) (lf 495453140528414758) (lf 3277119)))) (node (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 6375989263) (lf 66528037642281)) (node (node (lf 918828892453707908) (lf 138548666662936) (lf 918828892453707908) (lf 918828892453707908)) (lf 34638307581975) (lf 50583239802948) (lf 62129856946257)) (node (node (lf 18143619768329) (lf 123159530176596) (lf 18143619768329) (lf 18143619768329)) (lf 139100905971885) (lf 4501428942933745877018) (lf 16846119099)) (node (lf 56628540137479) (lf 118210990497927) (lf 140202699612375) (lf 3178761))) (node (node (node (lf 4765048839) (lf 3342687) (lf 4765048839) (lf 4765048839)) (lf 26941189333009) (lf 62128917192783) (lf 15638012073)) (node (node (lf 3422740499) (lf 1474612) (lf 3422740499) (lf 3422740499)) (lf 1499305) (lf 47834326425623) (lf 9445818464107210014928)) (node (node (lf 119859250946194) (lf 139653010145376) (lf 119859250946194) (lf 119859250946194)) (lf 17114325167) (lf 53332555767885) (lf 1153060608667254972)) (node (lf 26940786663461) (lf 468414498119122952) (lf 123710025212065) (lf 3326241))) (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (lf 16174686381) (lf 114912858284177) (lf 16980484301)) (node (node (lf 99516339658901) (lf 123156577386536) (lf 99516339658901) (lf 99516339658901)) (lf 4094124083) (lf 9076798001593970114710) (lf 2023603)) (node (lf 1297054836503805968) (lf 46734412161093) (lf 139103053766869) (lf 9445881518900173848766)) (node (lf 11342749833) (lf 745549) (lf 129757943185604) (lf 3309867))) (node (node (node (lf 110511187370117) (lf 131951059927056) (lf 110511187370117) (lf 110511187370117)) (lf 837769598330101906) (lf 8855378520966094717072) (lf 140203907735783)) (node (node (lf 47830433718279) (lf 117659958689846) (lf 47830433718279) (lf 47830433718279)) (lf 33538661785629) (lf 136903762026649) (lf 16577650871)) (node (lf 11611218085) (lf 1630279) (lf 1826911) (lf 17249050865)) (node (lf 7315234853) (lf 15906513101) (lf 127008828350631) (lf 3178821))))) (node (node (node (node (node (lf 141838207991812) (lf 3162439) (lf 141838207991812) (lf 141838207991812)) (lf 12684992677) (lf 15906611405) (lf 9076843046387410583718)) (node (node (lf 7379454317793297612932) (lf 1245208) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3557179428) (lf 5704933395) (lf 132507191861423)) (node (node (lf 10256777027746147745798) (lf 138550679928886) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 11658900734477227884572) (lf 8265118743802991411352) (lf 8523849851)) (node (lf 12148056197) (lf 47833655336967) (lf 69825498701903) (lf 17248952545))) (node (node (node (lf 13221601413) (lf 3277139) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 16040730831) (lf 15638257865)) (node (node (lf 113261375774854) (lf 100066027552796) (lf 113261375774854) (lf 113261375774854)) (lf 12282388647) (lf 119311307530389) (lf 508967238281003056)) (node (node (lf 2147688456) (lf 139652204838996) (lf 2147688456) (lf 2147688456)) (lf 69823216705591) (lf 16846151899) (lf 68727664902236)) (node (lf 127005338443943) (lf 127008023044231) (lf 1843297) (lf 3211543))) (node (node (node (lf 10134610055) (lf 3342691) (lf 10134610055) (lf 10134610055)) (lf 62125695639569) (lf 44535388905489) (lf 68727060930637)) (node (node (lf 14161191059) (lf 1835104) (lf 14161191059) (lf 14161191059)) (lf 1482921) (lf 51682885550102) (lf 9445818463007429755056)) (node (node (lf 103914654638229) (lf 136355548954736) (lf 103914654638229) (lf 103914654638229)) (lf 1564833) (lf 68725987057693) (lf 69826438225983)) (node (lf 26940786647049) (lf 119311039013063) (lf 8302034753247350751392) (lf 3326245))) (node (node (node (lf 22541666230281) (lf 3309947) (lf 22541666230281) (lf 22541666230281)) (lf 1466419) (lf 132505178579145) (lf 69826572574823)) (node (node (lf 117108525670533) (lf 139649252048936) (lf 117108525670533) (lf 117108525670533)) (lf 4501284810151336230938) (lf 123709622509769) (lf 1859763)) (node (lf 123705863938193) (lf 1459212463857246212) (lf 123709890928797) (lf 17249067261)) (node (lf 483375) (lf 1794255) (lf 1892455) (lf 3309875)))) (node (node (node (node (lf 9798992004) (lf 3342663) (lf 9798992004) (lf 9798992004)) (lf 15906218125) (lf 5436465223) (lf 66528037642343)) (node (node (lf 86321394720901) (lf 109961363914776) (lf 86321394720901) (lf 86321394720901)) (lf 12685058197) (lf 14430150867) (lf 140203773255855)) (node (node (lf 118209782161559) (lf 123158724870216) (lf 118209782161559) (lf 118209782161559)) (lf 139100906021021) (lf 1794139) (lf 8523833403)) (node (lf 25841275035655) (lf 12027664488512367419398) (lf 12913288357932669026382) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 3244381) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226791) (lf 13893165199) (lf 132506789404841)) (node (node (lf 2951695233922430500872) (lf 123155772080156) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16577388711) (lf 990910679573217428) (lf 508966138500743216)) (node (node (lf 7969714099905612644488) (lf 136353804124246) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1432213954964701230) (lf 1810525) (lf 139105067180253)) (node (lf 127005338427527) (lf 1646665) (lf 53332555735073) (lf 3277083))) (node (node (node (lf 13355901063) (lf 3260781) (lf 13355901063) (lf 13355901063)) (lf 11879702697) (lf 62127843385361) (lf 1639378441399271468)) (node (node (lf 7748434236364146507923) (lf 2064508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711590057) (lf 119311441649815) (lf 811091)) (node (node (lf 8117414157133615939724) (lf 139654620758136) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1548449) (lf 68725718491165) (lf 69826371108926)) (node (lf 468400752277372936) (lf 8560262142083443769540) (lf 9445746396616225063072) (lf 3260711))) (node (node (node (lf 79791760605864921497911300) (lf 92368640737296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959873587) (lf 132505178579089) (lf 69826572574767)) (node (node (lf 7822230220957885309074) (lf 117659824472116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819325083) (lf 119311441666201) (lf 16712130791)) (node (lf 15100813457) (lf 14295834821) (lf 139103053717709) (lf 141304358904033)) (node (lf 1532079) (lf 6241787981) (lf 56631493189671) (lf 3326269)))) (node (node (node (node (lf 2483134469) (lf 3260747) (lf 2483134469) (lf 2483134469)) (lf 4228259887) (lf 7449731143) (lf 66527500754985)) (node (node (lf 112711552966797) (lf 126454038577176) (lf 112711552966797) (lf 112711552966797)) (lf 34638307680295) (lf 14430134419) (lf 1144045712428351662)) (node (node (lf 963853893275631750) (lf 138551887888456) (lf 963853893275631750) (lf 963853893275631750)) (lf 12684992669) (lf 6241869851) (lf 16980598971)) (node (lf 56627600613383) (lf 127007486189767) (lf 123710025162959) (lf 3293443))) (node (node (node (lf 4764803079) (lf 3277151) (lf 4764803079) (lf 4764803079)) (lf 16040452239) (lf 1712209) (lf 16175145161)) (node (node (lf 7674638256168252850312) (lf 138548935098396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12282405033) (lf 1761367) (lf 141303419363537)) (node (node (lf 120409073868947) (lf 131956428636256) (lf 120409073868947) (lf 120409073868947)) (lf 17114325179) (lf 68725718605909) (lf 1153060609606910140)) (node (lf 1035927981128999046) (lf 44535120453641) (lf 53332622835744) (lf 3211553))) (node (node (node (lf 22541666164743) (lf 3244399) (lf 22541666164743) (lf 22541666164743)) (lf 11879686313) (lf 101553901350691461298487312) (lf 139104396091597)) (node (node (lf 117108525670547) (lf 109962437656616) (lf 117108525670547) (lf 117108525670547)) (lf 16711491737) (lf 9076798002144061571222) (lf 2056439)) (node (lf 53328528777241) (lf 2105505) (lf 123709890978005) (lf 9445881521099734106302)) (node (lf 11342766217) (lf 8560262142083443769480) (lf 15906660517) (lf 3195179))) (node (node (node (lf 110512261111943) (lf 117657408552976) (lf 110512261111943) (lf 110512261111943)) (lf 12148170899) (lf 132506252353681) (lf 13503521126143398363182)) (node (node (lf 30238247673875) (lf 139650057355316) (lf 30238247673875) (lf 30238247673875)) (lf 33539064504349) (lf 123709622493337) (lf 17114783927)) (node (lf 29139809902597) (lf 13758931077) (lf 8265136760400524181660) (lf 141304224751841)) (node (lf 4094042157) (lf 7315628109) (lf 468430992672604198) (lf 3309887)))) (node (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 7449731087) (lf 62129453998121)) (node (node (lf 1216014783430647814) (lf 139648178307096) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 34088551858214) (lf 6174711890) (lf 62129856946225)) (node (node (lf 17593863946248) (lf 126458065109076) (lf 17593863946248) (lf 17593863946248)) (lf 139100905971869) (lf 14967087323) (lf 1144052860663316666)) (node (lf 10846928735012546469894) (lf 127007083520135) (lf 140202699579599) (lf 3227913))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (lf 62125695688745) (lf 53331750412305) (lf 136905372803273)) (node (node (lf 5570224147) (lf 1490998) (lf 5570224147) (lf 5570224147)) (lf 1499289) (lf 52232641372183) (lf 9445818464107210014896)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (lf 140200551866551) (lf 68725987057749) (lf 2089087)) (node (lf 22542605918217) (lf 468418346611163144) (lf 123710025179297) (lf 3178789))) (node (node (node (lf 40133315338245) (lf 3162491) (lf 40133315338245) (lf 40133315338245)) (lf 11879653521) (lf 132506252353743) (lf 16980484269)) (node (node (lf 117108525703317) (lf 126455112319016) (lf 117108525703317) (lf 117108525703317)) (lf 8254890043) (lf 123709622509781) (lf 2056419)) (node (lf 1297089471455658000) (lf 42336097181701) (lf 121510733455517) (lf 9408965512754617893054)) (node (lf 15637749897) (lf 745551) (lf 129757943185572) (lf 3326251))) (node (node (node (lf 110512261111941) (lf 136349106503696) (lf 110512261111941) (lf 110512261111941)) (lf 1482805) (lf 8855446076609906966672) (lf 132507192058063)) (node (node (lf 47832447000599) (lf 123157516910646) (lf 47832447000599) (lf 47832447000599)) (lf 68723570810925) (lf 136904298930377) (lf 2039929)) (node (lf 12148088997) (lf 47834058006599) (lf 53332690034775) (lf 17249050849)) (node (lf 7315365933) (lf 14027432077) (lf 131407143297191) (lf 3227973))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13024a9c3850981 0x1d324aac38b0b06 0x120c26149578e0e 0x1c9c365849c92b3) (w 0xcdc19e81f092b7 0x2576365874c866f 0x257e03a807d001d 0xa124b0c7730b9d)) (q (w 0x167c269496384d2 0x1b4415149658dea 0xe1426349678bee 0xca40c6829e92d3) (w 0x1efc3ec817903d2 0x1e243c8878b0f26 0x1b9c301496b800e 0x3fc090496d8dba))) (q (q (w 0x25c6333874a92df 0x25ce36d86e10ea9 0x1c544bac6510e69 0x544175813c92ef) (w 0x1b3415049798296 0x25f636984c292f7 0xac4bfc0d7001d 0x12ba4c0c4ad095e)) (q (w 0xa824c1c7350dc2 0x1c4c39a498584d2 0x2626241849e930f 0xeaa4c5c6f509ad) (w 0x263626a84d70df2 0x135626a86db09b5 0x12c226dc597072a 0x6e24c7c0eb06e2)))) (q (q (q (w 0x1f3a4c8c22f0552 0x1d844c347cf90b2 0x248432889249327 0x1de43c2893a932b) (w 0x266636b8734932f 0x23d447584f911d9 0x1c4c3b3873891eb 0x267607184ae9337)) (q (w 0x267e3b6877912a1 0x238a4d0c8631025 0x213a4d1c2d505a2 0x5b4463484f90b2) (w 0x269e3898738934b 0x227c4d4c3151335 0x1dcc2e449ab913a 0x26be30786ac935b))) (q (q (w 0x1c4c19d867d0ead 0x233c46888cb0df6 0x17724d8c8bf1192 0xb4446a49b38c7a) (w 0xaf444449b5857e 0x181a4dbc9b5111a 0xe6c26c49b98736 0x2224169889a9377)) (q (w 0x1b2c3a449a39346 0x22224dfc4c1137b 0x12b24e0c2c9058e 0x140446349c386d2) (w 0x1c4c39b49c59182 0x27261ce84d4938f 0x22824e5c765134d 0x1e9c08249cd82c2))))) (q (q (q (q (w 0x229407188aa820b 0x274606e88bc939f 0x228a4e9c7a7020d 0xb4445d49d585a2) (w 0x88410e829e93af 0x276e1b484b493b3 0xa1a4eec4710b9d 0x194439e49df84d2)) (q (w 0x278e371873693c3 0x279616482d111a5 0x279e47b80e3124d 0xf843ee883b1031) (w 0x31400749e983d2 0x27b606c800e93d7 0x106620c841f137d 0x1ce24dfc39d001d))) (q (q (w 0x1e6c3ef49ef862a 0x123c25747df83d2 0x27ce18f873893e3 0x1ea24fac71703e1) (w 0x37c47647a990ba 0x12ba06ec9cf01ba 0x15c41f448ed8ae6 0xfe41eb49cf8abe)) (q (w 0x1e6c3d649f787aa 0x15c406b84b48f5b 0x9ec00749f986d2 0xcfe19f81f084f7) (w 0xdbc14986e90965 0x58c46349fb82fe 0x27fe24184a093fb 0x1d324e4c5931391)))) (q (q (q (w 0x1c542964a018e1a 0x28162b485c49407 0xfa2503c6510d7d 0x1b4c25045618ac2) (w 0x1f763ee81e89413 0x1a5a4f9c56d13e5 0x10041f44a0b885a 0x173c2158a0d8a3e)) (q (w 0x4d42964a0f8b9a 0xe5c48644998932 0x7bc13e4a118742 0x284e16982cb0366) (w 0x1bac0658379001d 0x12c420083e90a42 0xa42f04a15895e 0x2854061800f0056))) (q (q (w 0x1caa50ac48f131a 0x28662a38a178602 0x27b24c0c9cf1301 0x10042ee49ed81d6) (w 0x286e28f83e9080e 0x149c50ec37507d1 0xac00780c50dd6 0x285450d84af095a)) (q (w 0x1bbc1d4890b091e 0x28562fe85fb00a2 0x12d250dc40707d1 0x3c2b8836901ce) (w 0x2604248849307d2 0x276e2b889da943f 0x3a510c36f0961 0x4ba511c0e101a6)))))) (q (q (q (q (q (w 0x19142ef4a258102 0x28a604780b0944f 0x28ae21b805507b1 0x28362588a0d095d) (w 0x1772516c7070e55 0x28c61fc8a2f87fa 0x28ce21b86530d81 0x28d61f483750959)) (q (w 0x17824c6ca0d1319 0x12441f44a0d86de 0x1c7638e86ea946f 0x3a51cc6d30509) (w 0x3144c64a3b8186 0x123c1538a130196 0xf844d08854931b 0x123c4c04a3d8cee))) (q (q (w 0x1d5251fc0510752 0x1ac4344a418e26 0x291642e87909487 0x198a523c0070fb2) (w 0x29262ee85e10416 0xc36186831d03e1 0xf840038a451029 0x1e343c78104863b)) (q (w 0xde45244105800e 0x291613482828f1f 0x1772525c5850981 0x19742ee4a4d8c8a) (w 0x294632e85de949f 0x7c2529c269053d 0x1582187c30f0642 0x8c405343218aea)))) (q (q (q (w 0x15863cd87988463 0x3a3ccca270e4d 0x1baa06ac0e501aa 0x1ff41b2479b84f2) (w 0xf844088a558f16 0xc94382874c94af 0x296e24184c094b3 0x1baa52ec7070e4d)) (q (w 0x150424f4a5f8e2a 0x2936526872694c3 0xfa2531c35b0bc1 0x299e38a8a658cba) (w 0x1c0a534c32514a5 0x1b4c1434a6b899a 0x17840b88a6d893e 0x296c4774a6f8a7e))) (q (q (w 0x141c1e28a6f0596 0xdf42be8703099a 0x17f42fd85a70dde 0x112c2dc48ef8936) (w 0x29c629f879894df 0x1afc211865b07d1 0x74c5384a738d8a 0x1d74382822f0366)) (q (w 0x14437788ef0eaa 0x23be2fe85ff0bf6 0x141c1e2853f1499 0x1d5c3828703099a) (w 0x126c2d382a90eba 0x1b1410286bc94e3 0x1bbc53888ee94eb 0x23be2fe85ff0bf6))))) (q (q (q (q (w 0xaa4538c2d30365 0x10ac3ae8a77845e 0x246c38184f90752 0x29ac3ae4a7980a2) (w 0x29ee271870294d7 0x29e653c8a7d9186 0x1d5c21587190b41 0x29e425b8a770eba)) (q (w 0x17ec02885a70dde 0x1b144904a778bfe 0x7c253cc4f9078e 0x7540d94a7394e6) (w 0x23bc53b41d5844e 0x29de38d81f091df 0xefa538c2c114e1 0x1b453fc61f0896))) (q (q (w 0x1b1446d892d1503 0x108c5388227034e 0x246c27c83a9121a 0x1c0c2ff805106fa) (w 0x22fa538c5fb0dde 0xdf45404a8381fe 0x2a1e07f84c6950b 0x2a1447d84f911f1)) (q (w 0xdf42c28a8711aa 0x2a2e13482a29513 0x2a244848a8d81fe 0x23d454288d29513) (w 0x2a2637f88f59512 0x240c547c585150d 0xea421186c51296 0x6cc1138a8914f2)))) (q (q (q (w 0x62c1be82c10596 0x19243944a8980a2 0x2a4e22585b69523 0x1bbc3818a8914e1) (w 0x73a538c5fb0bfe 0xb4c5384a898c3e 0x221c2fd86ef14fa 0x11442db4a7191de)) (q (w 0x2a56322872694fb 0x1e463c98791000d 0x24223c9c1710f31 0xa1a54bc2690582) (w 0x2a5e54b87938f26 0x17ec54b86cb093d 0x29c4477853f0bfa 0x14fc369849e952f))) (q (q (w 0x1c1c2fe85fb0f26 0x1e4e5388a970a7e 0xd6254bc22f0365 0x33a54cc22f044e) (w 0x1bac007871f0a56 0x7bc1458291030e 0x1c840d988bd0a57 0x2a761ad84a29537)) (q (w 0x6241f281ed0e3d 0xa9c15d837b0dd6 0x177c2ee8a9b005a 0x1c8438387270c8a) (w 0x19141ad895a9537 0x6cc29585df0bc2 0x1c8454d88f70576 0x132c267853f0936))))))) (q (q (q (q (q (q (w 0x169c37787030a0e 0x1e4c1d7849b0bfa 0x17ec4778a7105a6 0xbd4395452b80a2) (w 0x2a860338124953f 0x120c551c0ff0989 0xe6c4848933154b 0xdf447b89190576)) (q (w 0x141c1e28a4c954f 0x1c1c29f849b0b4e 0x133c2658a9a9553 0x1c0c5538aa90736) (w 0x14fc16987930a56 0x1bbc4778a710936 0x221c2fe85fb00a2 0x1e4e1fc837a8a57))) (q (q (w 0x62238ec4950e39 0x1f7c42d48ef805a 0x2a6e07a812094e3 0x1932553c3f50e4d) (w 0x20443c58aa99092 0x69c0f84aab87c2 0x14fc3838a4c955b 0xd6c29f84a2949b)) (q (w 0x291c0f44a4d949a 0x17f42fd8a4c948f 0x2abe201837a949b 0x1c7c0f782bb0365) (w 0x125c13b83e50dd6 0x177c016800f06f6 0x16e238fc0510bba 0x1db438f4ab182b6)))) (q (q (q (w 0x1c9a38fc5df02fe 0x125c13b86eb0e0a 0x19140288187001e 0x7ac3c1866284ef) (w 0x178420182bb0366 0x14438f82cf04ee 0x5c453142778e42 0xb3e53684a30577)) (q (w 0x23da38fc6cd0509 0x293413b876d059e 0x126c2fe85fb0dde 0x9de295853f0736) (w 0xa7a167c7d903d1 0x1b2c39347d98da2 0x1b41de4a4d893e 0x2ace0a9812694c7))) (q (q (w 0x1caa40ac81507c1 0x15042514ab58d96 0x2ae6016837a956f 0xa3455dc2070311) (w 0xb41bd84010e7a 0x2af60e9849b0bba 0xa2c0c4800b1425 0xfa438a86eb054e)) (q (w 0x14455e820b0cba 0x1bbc38184cb03a6 0xe841cd85fd0bf6 0x284e50482868517) (w 0x5e2145c7790515 0x1e243c58abd8f7e 0x33413e4abf800e 0x2b0e04982109583))))) (q (q (q (q (w 0x1254528ca5107d1 0x1b4034886e958b 0xdf454088ba90df 0x2942563c2d3110e) (w 0x197c2ef4a518e2a 0xe6c56388c09593 0xa9c52886ea958f 0xe842fe85fb0dde)) (q (w 0xe842fe85fb158a 0x1c0450388ca94a3 0x1440d982270bfe 0xa2c1698ac714a2) (w 0x1b343a6428b8bf6 0xa2c3bc870294a3 0x1a145c5fb0dde 0x3ec3c5c78b0f12))) (q (q (w 0x9dc14588ce958b 0x1c52a878884ef 0x1e262a085b28517 0x296a52ac1570b65) (w 0x3d42634ac78b0a 0x2b3629f89889597 0x2312567c35b0939 0x2b4613b88cf159a)) (q (w 0xcaa569c0fb0249 0x1d844684ad58fe6 0x23141be84831496 0x131256bc27715a2) (w 0x1c4c3ab4ad98906 0x2b7607f88c495b7 0x229a56fc0ff1205 0x2a5c56d4ae18a82)))) (q (q (q (w 0xa54552893305a6 0x2b8e16088fc952f 0x6cc484822f15b5 0x2a5e54b82d30582) (w 0x2b8a572c2c1117d 0x1442ff8a97158e 0x2312563c37d0dde 0x2a5c5638ae7951e)) (q (w 0xdf413b8ad115ae 0x221c2ff80510dde 0x2a5e031812684ef 0x1b1453c84230751) (w 0x16144a54ac78d32 0xea42158a871482 0x2b1c1be8a791206 0x246a53cc703096e))) (q (q (w 0x24b2543c39b09f2 0x29e63818a79158e 0x23d446d8a811219 0x1bfc27184f914f2) (w 0x23d656d870306fa 0x2a0449089950d7d 0x249c5478a871216 0x2b6c47a88d911f6)) (q (w 0xb040ea81b3045e 0xdf438182d30596 0x17ec028818b0dde 0x1c8413b88870bfe) (w 0x23d613b88c283ab 0x26562b7855d07d1 0x3a0eac77903a9 0x61c0074a798042)))))) (q (q (q (q (q (w 0x131436982a2950f 0x2b461bc85e0958f 0x3fc5634ad7801e 0x228c54088b2958f) (w 0xdf416987831302 0x2a044a4498180a2 0x2864169878311ca 0x123c271837d1302)) (q (w 0x1c144c686ea91cb 0x138c2478a1511ca 0x144377839b0742 0x75413b88870bfa) (w 0xdf44438ae711ea 0xea427c8a1e84ef 0x9dc45f48e580a2 0x260604980b484ef))) (q (q (w 0xa144c6c6cd0e55 0xe6c2718a3e942b 0x2b1c49948e591ca 0x28fe1808284943f) (w 0xe8450f4ae784d2 0xdf457388b911ca 0x267c47a88870316 0x9de13b88bf0eda)) (q (w 0x9da472c5850b61 0xde425a42778582 0x267e1b783d891eb 0x239a50fc36f0959) (w 0x22f2574c8db0b0a 0x233a13bc2cb04ee 0x7560ea82770a56 0x11e213bc8ef0bb9)))) (q (q (q (w 0xffe05b80b107fe 0x75223cc0250311 0x29c433b41d585aa 0x141628283a88a57) (w 0x1baa575c48f09ad 0x1ca2179c2f305e2 0x20d2576c64905fe 0x16444d0c3e11342)) (q (w 0xb5c16281b28b23 0xb5e22588ca858b 0x2342577c44b0b61 0x19bc3a44af18b0a) (w 0x2bd655c85de95e7 0x1d7421585050e05 0x140c381450594d6 0x10ac1d44503927a))) (q (q (w 0x141411782c495ef 0x24a2162c0510a06 0x13fc44a88ff158e 0x1d7421587030752) (w 0x62c0d9822f14d6 0x754169805106fa 0x140e37785fb0bfe 0x1772282c599118d)) (q (w 0xfa41d483c50cc2 0x1c6453b842b0e06 0xaa453587570eba 0x1443778503035a) (w 0xaa62ff85fd0bf6 0x1c0a1e2caa5124d 0xf1449945038dde 0xdf428184e909ea))))) (q (q (q (q (w 0xaa444f893d1212 0x17ec2ff81d5058a 0x5c414442a98dde 0xaa616082a8858b) (w 0x177a1e2c4030bbd 0x17ee3318a4911de 0x231a2fec35b0969 0xaa4468876b03aa)) (q (w 0x29ae00f83d88553 0x1afa57cc48f0961 0x2a2257dc6c507fa 0xe5c2834a8980da) (w 0x1b3c2f945078742 0x1ab257fc4c515fb 0x113c1df4b018cce 0x2c162a6849e9607))) (q (q (w 0x181a583c6670e91 0x1bbc3128b098baa 0xcd419c81f09617 0x2c3e2cb84d2961b) (w 0x2c4624a859309a5 0x1bf4088849709b1 0x2c56088800e9627 0x1bf419d85990eb1)) (q (w 0x1b40338872962f 0xc2418b81f09633 0x2c761ad85e29637 0x1a5258fc57b0b89) (w 0x19cc4f44b21885a 0x1b3c2fb4b238ce2 0x2c9e2ea8602964b 0x199c594c1950bf1)))) (q (q (q (w 0x2cb636485f29657 0x15a4597c4650b9d 0x2cce38387489663 0x173259ac45f0b99) (w 0x172259bc45f0b2e 0x182a59cc5930ab6 0x113c1e04b3b86fa 0x181a59fc06b167b)) (q (w 0x13125a0c18b06fa 0x18dc3624b25964a 0x137c5754b4388e2 0x2c5e3b98b16968b) (w 0x2d1e31086171221 0x8bc158804d0365 0x2d2632887368563 0x12c25a5c0450c0d))) (q (q (w 0x199c5994b4d81c6 0x2d461ad83c0969f 0x1a5a9c3fd0b9d 0x166426a45618ac2) (w 0x188c37c860696ab 0x1ac1e04b578baa 0x252c123888296b3 0x2d761c284c496b7)) (q (w 0xcfa5afc3850bf1 0xdf4260433f8682 0x2d861cf83d68683 0x4625b1c5991315) (w 0x1a9a08cc00b0012 0x940a84b658cce 0x1914382873a96cf 0x21a4123889896d3)))))))) (q (q (q (q (q (q (q (w 0x2db653b875696d7 0x2dbe238862d07ad 0x2dc602180490161 0x2dce489824710e5) (w 0x12ba5bac44f10d1 0xc2c0f84b778aca 0x17542f14b798632 0x7ac0f7832296f7)) (q (w 0x2df62ea86008647 0x2dba5bfc7070e95 0x1a1453b4b6f873e 0x295a5c0c75d0eb2) (w 0x18744894b838c8e 0x1b7c2f14b858c42 0x1d725c4c735170f 0x8c23adc75b0dae))) (q (q (w 0x139c26d40498092 0x136e3788a7a8463 0x1062178c2f11581 0x1e5c00344198b16) (w 0x1e363c680068ebb 0x7a2003c795000d 0x1f5c0f447958faa 0x7a63ed81e88f2f)) (q (w 0xf82139c7e704e5 0x204c1f047d59022 0x1f6e40b83e08faf 0xf823f3c81907c1) (w 0x20a424643e19036 0x204e412848c9023 0x123240bc8270919 0x208c24648199056)))) (q (q (q (w 0x206e42185d2891b 0x174a411c8470ba5 0x21142e948259082 0x174e41f85d2904f) (w 0x1c42414c8650e21 0x217c388482b90ce 0x1fc643087f08e23 0x1f223d2c8610f49)) (q (w 0x218440347c990c2 0x1e564308794900f 0x12323eac8610fa9 0x21842e9448d90c2) (w 0x1c4643087108ba7 0x212a3e0c8630f81 0x218c3c6483f90c6 0x1e5e43187968f1b))) (q (q (w 0x20923ebc8630fad 0x21743cf482590c6 0x1f0e42e87c28f3f 0x1ffa3e6c85d0f99) (w 0x217440547ff90ba 0x204e42e88129017 0x200240dc85d1035 0x2164003480190b2)) (q (w 0x7a642c81e8800f 0x1e8a3edc8590fb5 0x20ec3d847a39076 0x1eee41d87ba8f63) (w 0x2032401c83b1005 0x20ec41c480d9076 0x1d7641d875c9073 0x20423f3c83b0fcd))))) (q (q (q (q (w 0x1fec3fc48119076 0x1f1e3fd87c68ff3 0x1f4a3d9c7fb0f65 0x1fec3f747d38ff6) (w 0x1ef63fd87bc8fdf 0x2dba3fdc61f167d 0xdc4007483b80ea 0x159425784b50926)) (q (w 0x9b41358a469083 0xa2414281771087 0x11c431b899e908b 0x11c41b983d8908f) (w 0x1bec303484b8c6e 0x1af242ec1a910b3 0xfa242fc65308d6 0x218e2ca88618b36))) (q (q (w 0xf5a432c20d0e71 0x23c2433c4710c82 0x1afa4cfc8eb070a 0x1e4253dc62f0cfa) (w 0x130c263848b070e 0x2cfe22f85c49583 0x69c53b4b6f8b36 0x29ec3ab86030caa)) (q (w 0x18e42ea86f30cfa 0x2e361ad84b29717 0xc725c7c6650e95 0xf025c8c487090a) (w 0x28241424b938896 0x1ce410289f4972b 0x65c52342058e7a 0x1c4c3ac49f58322)))) (q (q (q (w 0x96c12981f0972f 0x2e6e07b87909733 0xf825cec5811401 0x13625cfc43d0892) (w 0x2e644384ba18dc2 0x42400387aa9747 0x1f9c428864e8f57 0x2e9e1fa84a2974b)) (q (w 0xa825d4c485093d 0x2eb607b8bab84e2 0x127254dc1531535 0x16042d94baf8a62) (w 0x2e5a5d9c5311763 0x79c1984bb58dea 0xcec468432d865a 0x16741f44331917e))) (q (q (w 0x2ee636982a0976f 0x1faa5ddc05503a1 0x14d45d84bbd83d2 0x2efe202809c9763) (w 0xf425e0c1950bed 0x3a42574bc38732 0x101c39c4bc58ae6 0x2f261ca8964978f)) (q (w 0x1d224e1c56f1385 0x2f2e3528b6996d2 0xa8a5e6c6cd053d 0x1ec05c4bcf8326) (w 0x1d9c5cb4bd1811e 0x2f56297849e97a7 0x2e6a5ebc4490b71 0x1b40924b9b81f6)))))) (q (q (q (q (q (w 0x2f6e33386a497b3 0xc125eec16510d9 0x1fd2182c7950fd2 0x2f861978bdf83d2) (w 0xc941ac4be385b6 0x2f9e27084ae97cb 0xbec5f4c70b0e55 0x2fb63ae87c497d7)) (q (w 0x2c525f7c6f50ebd 0x8643a54b158226 0x8643a74bf1842e 0x1d9c4e34bf3842e) (w 0x8545e68bf097eb 0x1e543f04bcd842e 0x2072126c24d17ef 0x115622a881d8faa))) (q (q (w 0x134a5fcc327053d 0x2fe25fdc6f90736 0x138426b4bf984de 0x1d8c5204bfd891e) (w 0x30063b18bb497ff 0xa7a601c6d10bed 0x7dc3964c05842e 0x302601d85f6980f)) (q (w 0x49a605c67d1285 0x106c2f94c0d80c2 0xe46044c0f882a 0x3046192829e9813) (w 0x240a609c67d0d89 0x1d2a60ac9070efa 0x123c5f34c178656 0x3066371873897cf)))) (q (q (q (w 0x1c3c3a64c1b8526 0x1d9c3be894a983b 0x25243b88950983f 0x19f43ad4c1f983e) (w 0x308e1cd86009843 0x12ca612c67d0c5a 0x191439a4c27891e 0x30ae03683be9853)) (q (w 0x161c2db84130e91 0x30be21c83be985b 0xaca618c06d024d 0x15c5694c33835a) (w 0x30de05f849e986b 0x26ea603c1f9180d 0xa8a61cc48f09c2 0x1dc41ac4c3b837e))) (q (q (w 0x123c07484b2987b 0x310607a84d4987f 0x3d41be857d09a9 0x31162c3874c9887) (w 0x2282623c70f0e95 0x15e2624c8c30ae6 0x271a625c4b10802 0x15cc4404c4d8cb2)) (q (w 0xfc44ad4c4f90d6 0x7fc5554c5187da 0x3156384872a98a7 0x315e34081ad0c05) (w 0x1d7a199c7f50665 0x2c5426b4c598dbe 0x44c26c4c5b8dfa 0x1d6262ec6fd073a))))) (q (q (q (q (w 0x121424e4c5f867e 0x318e38b873a98c3 0x31963b883371701 0x97412a833716d9) (w 0x6540e64b6d8ee2 0x18b433e8afa98cf 0x31a63b8867d16da 0x2fee270848f17f5)) (q (w 0xfa2635c39b07ad 0x1cda636c45b08ce 0x16043f34c6f8e2e 0x160440a4c718b0e) (w 0x12145d74c738b0e 0x123c27184ae975f 0x31de3b089c698eb 0x31e612e825503e1))) (q (q (w 0x3d463dc37d09b9 0x1374372860698fb 0x320629f890698ff 0x263a641c39507d1) (w 0x8cc0d94c85891e 0xf5a643c6070c02 0xf3a644c07308ea 0x12c2645c3d70042)) (q (w 0x8d43494c8d81b2 0x32465da8a41191f 0xf425e3cbc718ed 0x44c26a4c778082) (w 0x125c0074c93873a 0x325e3428756992b 0x326632b856f130d 0x326e37687690e05)))) (q (q (q (w 0x1a52255c4ab0525 0x1c1454f4c9d884e 0x303e60785b6953f 0x214264fc03d071d) (w 0x328e1b28ca19006 0x6e40f04ca58c9a 0x32a60ce82a2994f 0x1f74167875d1736)) (q (w 0x104c20785f29957 0x2d2607cc0f195b 0x134a657c0b70036 0x1bd46124cb18b3a) (w 0x18041548602984b 0xeaa154c6ed0e7e 0x155c1f44cb3885a 0x32409e4cb58ac6))) (q (q (w 0x2aa63ca8aa8996f 0x32e60ad844d0b6d 0x2d405b801b0139 0x20404e80b88037) (w 0x32ee22c85cc813b 0x3a65ec42b0759 0x1bdc56d4cbf80ea 0x330e3bd87349983)) (q (w 0x2db2662c5650969 0x2d2a663c6f30cfa 0x194c3634b4b8086 0x332e08784d69993) (w 0x14411985ff0369 0x333e3b38ada999b 0xeaa668c4510d5d 0x17ca669c4d70856))))))) (q (q (q (q (q (q (w 0x1d3a66ac6690702 0x185446f4cd78cce 0x1b642f04cd991ae 0x337624884b299b7) (w 0x337e32a81830bbd 0x12ca670c61b11c1 0x75430145db8bb6 0x17542ef41d58c02)) (q (w 0x18942ea85dc99c7 0x339e24784d899cb 0x13e4674c36f0969 0xc6c2b9899a99d7) (w 0x199411d86a699db 0x18942ea81d499df 0x3fc26141d58dde 0x33ce336874899e3))) (q (q (w 0x33d607c80fd0ac1 0x33de40a83e11582 0xdfc20cc4190841 0x1f0c40a44218cda) (w 0x33ee1ad84ac99f3 0x2e5a67ec48f0959 0x13cc50f4cff8dda 0x34062798ce8943f)) (q (w 0x2cf24f8c4df13e1 0x89c0da4d0380d2 0x341e2b2873c9a0b 0x2c0a684c4710d8d) (w 0x15fc2d94b0380d2 0x11c42e64d0b8a66 0x127a687c4e71a1b 0x1baa688c5110a32)))) (q (q (q (w 0x1e142e44d138baa 0x12b401584ae9a2b 0x345e0ab81268057 0x1c0a68cc1570241) (w 0x13dc4ce4d1b8c76 0x11c427385c4933b 0x39c1b884b49a3b 0x348623b85ca9a3f)) (q (w 0x1a24691c3970c01 0x19f43aa4d258de6 0x117c1f44d278de6 0x34ae2cd875a9a53) (w 0x1be426c4d2d8d06 0x34c610581889a5f 0x26ea699c31b0e79 0xc6c39c49bb8df2))) (q (q (w 0x1cea69bc7671a6b 0xc6439b4d398ae6 0x5e269dc65f0e26 0x1c4c4f94d3d8f86) (w 0x34fe2ea8a0c93e7 0x17326a0c36f0bc9 0x10ac26c4d4388c2 0x138c26b4d4589ae)) (q (w 0x18fc64d4d478de2 0x352632e873c9937 0x1d8467f4d4b8ad2 0x12bc20084b099ff) (w 0x312e62584ae9a9b 0x18ae377862b0e05 0x172a281c6250a05 0x13c26b4d4f82d2))))) (q (q (q (q (w 0xe8c26a4d5189a6 0x123c2718d508747 0x1e043814d538de2 0x177a6aac6f109d2) (w 0xa342ef4d578ca2 0x1d546478758851b 0x1b126acc6ed191f 0x13844e1426384c6)) (q (w 0x56c53e4d5b891e 0x357e06f88ec9abb 0xf626b0c357025d 0xe7c1ea4d6388b6) (w 0x359e17587389acb 0x35a636b86e11aa1 0x17225a9cb530e79 0x171a6b5c77f02da))) (q (q (w 0xdac1e84d6d88ca 0x2dfa6b8c4651adf 0x38c6744d738cce 0x8c44e483e899d3) (w 0x35d624984ae9393 0x1b0a637c65118dd 0x4341d142298452 0x212e03e884a8747)) (q (w 0x4341ce8d711391 0x83c33149c980ea 0x35de2498a209ae3 0x280a6bcc5d50bc1) (w 0x1dfc4f74d7b8b26 0x35fe02a812e9afb 0x360621284270eb5 0xf3a6c1cd51001d)))) (q (q (q (w 0x1b8439a4d8586de 0xfe41fe84ad1b0f 0x362e24a8d509b13 0x26ea6c6c6ef1a25) (w 0x25405c4d8f892e 0x364e22d86c49b23 0xe5422d86371b09 0x365e34386be9b2b)) (q (w 0x135403a842507a1 0xeac2694d99821a 0x36066c086c29b37 0x33f2674c4fb19d1) (w 0xc941594cfd86de 0x367e24a84d69b3b 0x2c5a6d0c6e50bb9 0x34c42ee4da38e26))) (q (q (w 0x36963728d318bc2 0x35da6d3c47107b1 0x1dec4f04d7781a6 0x36ae37e82b29b53) (w 0x1c4c32887630e69 0x36be2b284ac9b5b 0x36c62b28765130d 0x2baa6d9c3e50b45)) (q (w 0x14bc39d4aeb8dfa 0x36de10481889b6b 0xa8a612c5d51849 0xe9c64a4db992fa) (w 0x325637c84d509ae 0xf6421680450759 0x1bcc3004dbb879e 0xfdc28883e09b7b)))))) (q (q (q (q (q (w 0x30e637c8c389b7f 0x27a23cdc6fb0f35 0x1c0a6e0c3270652 0x81c4774dc389ea) (w 0x1b7c2ef8dc58bba 0x1dd432889e10e6a 0x37262ea885c9b8f 0x111439383f30775)) (q (w 0x4742db4dcb8c8e 0x184466a4dcd877e 0xc6c3be873c99ab 0x7c41878c629b9f) (w 0x156424a8d7a98c7 0x116423283e89af7 0x185430d893e9ba3 0x330619f8cc09ba7))) (q (q (w 0x375607f897d0541 0x1cd410682e903e1 0x210c142420d8e72 0x1bd424a8cb085d3) (w 0x28663838a189087 0x412658c2ff0e55 0xa24134826d0032 0xe6c5844dd7850a)) (q (w 0x18345c28617127e 0x376633085e29613 0x5e26e4c6291b91 0x1d743e18103179e) (w 0x1cb26edc7dd059e 0x10d43494ddd83fa 0x37741414ddf846e 0xf42624ddd85fe)))) (q (q (q (w 0xe426f0c1030546 0xd6c2f24de3881e 0x32162708c849bcb 0x2c9a6f3c15b0b6d) (w 0x26f42614b27835a 0x37a60338126937b 0x37ae24784e11441 0x37b633e86f315b5)) (q (w 0xeea611c5d51845 0x15f43ad4def87ea 0x1b8426e4df18cca 0x1d226fac75f1be7) (w 0x1ca26fbc7070b0a 0x3d426e4df98c9a 0x37f60aa81269bf7 0x28826ffc3b10b61))) (q (q (w 0x10b41d44e0189f6 0x19943524e038c06 0x381e1b784b29c0b 0x364a42ece0310b9) (w 0xdbc6dd4d938d06 0x382607f8db89c07 0x2772705c7f907c1 0x1dec4ba49dd8a02)) (q (w 0x383e29e8bd69c1b 0x1faa708c7631691 0x384e18383651002 0x173a70ac68516f1) (w 0xfbc2aa4e17884a 0x11c427985ce9c33 0x103c3658a4a9c37 0x1bec5934e1d985a))))) (q (q (q (q (w 0x1bdc19d8cce964f 0x388631a87029c3f 0x363a711c53f1429 0x15a45a94d8f8216) (w 0x123c26f8b7696a7 0x389e38287589c4b 0x351a204c4091ae1 0x1d9c69d4d47891e)) (q (w 0x35c63b18dec9a77 0x35da67ec4e119f9 0x13bc6c74d7789f6 0x211e27988469b1f) (w 0x2dba41dc5011075 0xfec6c44b6f8ede 0x212e280884a9b13 0x25da6cac4e11b29))) (q (q (w 0x13cc42049778aba 0x2f1e3898bc69083 0x2c224e4c4ef1391 0x1bcc6344b098c3a) (w 0x324637a8c9098d3 0x22a210c58b0841 0x3ca044c0890012 0x1822045c0ef0016)) (q (w 0x2f1a077c6050db2 0x18d46e340f38ec2 0x18262a48c508c0b 0xf82210c43b0841) (w 0x176a5e3c5310a7a 0x1ce439e8c1b0dc2 0x3a418f85730bb7 0x306e5a38cd8863f)))) (q (q (q (w 0x290e58c8a43111d 0x1b5258cc2db059d 0x1d945204c519046 0x34863b78d2099b3) (w 0x1cf26e3c0ff12b1 0x1b40914ded8806 0x2ae2715c0ff1c53 0x3e42624e2d8802)) (q (w 0x38c61c28e2f8916 0x38ce16d82dd053d 0x85c3ecc7d90be9 0xe142f94e358432) (w 0xeec2408b8c9c6f 0x3fc0914b8d8982 0x38ee367849e9c73 0x173a71ec0f90985))) (q (q (w 0x11c4279856702d2 0x240784e3f8f0e 0xe2c18e40f1801a 0x1f5c41a858e9c83) (w 0x1bd424a84dc9c87 0x40413882a29c8b 0x1524553849c9c8f 0x392e0fa817a9c93)) (q (w 0x1d64578caf11189 0x393637086db0afa 0x393e43681591141 0x3946228844d1225) (w 0x2e4270bce170b91 0x191c24f84a306c2 0x166426e4e538e4a 0x15ac2e54e558dea))))))))) (q (q (q (q (q (q (q (q (w 0x14642d84e5788d6 0x87c3564e598a26 0x1b2c6794e5b842a 0x397e26f8dae9cbb) (w 0x1a9435681f91749 0x398e28c88169cc3 0xa8414f8039020d 0x10402284d4820f)) (q (w 0x1be41cd8b109ccb 0x1c342c487489ccf 0x25ee4bd874a9cd3 0x27a2735c80f0721) (w 0xa12736c5890b16 0x11841f44e6f84d6 0x197c39a4e7188da 0x39d637284b29ce7))) (q (q (w 0x39de2db83ef0b65 0x24ba73cc51f0b41 0x224a73dc89b09ca 0x13f673d84e309fa) (w 0x13c648d84f11121 0x39ee3ae87d10341 0x386473ec7db1061 0x39fe28f85a29c33)) (q (w 0x34fe4868d3f1255 0x17da611c6271845 0x13f42784e818712 0x18a430144f18dfe) (w 0x1b0227ec5d50352 0x1e72741c20b0402 0x67a3cec06f0f16 0x1ab2742c2cf0f9a)))) (q (q (q (w 0x16143a74e878896 0x3a2e0b283589d13 0xa8c746c6d10be9 0xcda748c1951d1f) (w 0xca45294d3b9a76 0x44426b4e938336 0x37b274ac4970dfa 0x1c542bb4ded8802)) (q (w 0x333a74bc7370e7a 0x2dd44474e159c2a 0x5544504b759132 0x5b427585ce9d33) (w 0x43e0878aea9d37 0x145c3ea882d0aa1 0x2e6404880b08a2f 0x19f423e4aeb80f2))) (q (q (w 0x179274ec4230756 0x87c5294e9f830a 0x14dc6e089e916fe 0x3a8617f82f90a92) (w 0x19b43a484110d49 0x162c1bf84c09d47 0xcce0f483329d4b 0x2052512c4ef1449)) (q (w 0x2852753c5830afe 0xcfc3af4ea98a9a 0x3ab61ae831c9d57 0x384757c4fb0969) (w 0x741e84eb186e2 0x2cea759c371096a 0x3fc1504b3b8316 0x62c3054eb584d2))))) (q (q (q (q (w 0x13f637d84fc9d6f 0x180a75ccaf112ad 0x1443004ebb8c46 0x202c1c84ebd8c06) (w 0x206c40a4ebf902a 0x3b0e2f6829e9d83 0x1792762c19514a5 0x5c458e4ec786f6)) (q (w 0x3b260ac85b8963b 0x27a2765c81d08a5 0x1b4471b4ecd8c92 0x3b460ca81ce9d9f) (w 0x173a769c7470549 0x1bcc3ab4ed582de 0x3b661be80ee9daf 0x73a6f2c1711bc9))) (q (q (w 0x1b45a84edb80ce 0x39ae2b08e6a96a3 0x2b2e159837d1595 0x3b7615186d31545) (w 0x1b5213bc2770bbd 0x206c36a4edf8916 0x3b8e08084c29dc3 0xc72772c6f3199d)) (q (w 0x159c2e54ee78822 0x3fc5dc8aa29dd3 0x397e2478e5e9dd7 0x3bb62b2848f0055) (w 0x3bbe135826d13e9 0x3bc61c78561101d 0x7424e9c78d13a5 0x40c5924ef382ee)))) (q (q (q (w 0x14dc3934b25871a 0x300c14f4ef58e12 0x6541524c03832a 0x3be603681d09def) (w 0x1ca277dc66b13d1 0x37342634efd8e0e 0x373622583850c22 0x2c8a77fc75d0fa1)) (q (w 0x2a142694f018a66 0x3c1622588e49e07 0x127a783c4450d5d 0x12c1d54f098902) (w 0x3c365cd82ce9e17 0x482787c0290311 0x9ac1414f1181ee 0x3c5640583929e27))) (q (q (w 0x1d225fccbf90499 0xc7278bc5870ce2 0x14dc6304f198b12 0x3c6e13687aa98c3) (w 0x16e240ec81d08ad 0x3c7622183c107e6 0x1eaa78fcb9b0241 0x139c2e34f21986e)) (q (w 0x3c9617c8e6e9e47 0xf02793c66d0d59 0x86c0e74f2980da 0xb3c0c987909e57) (w 0x308e37c8c229e5b 0x3cbe38485110e4d 0x16cc2db8533173d 0x1c2c17c87289e63)))))) (q (q (q (q (q (w 0xb3a79ac9e91e67 0x7dc4f44f378cde 0x1ab40fc86a49e73 0x3cf61ad89fe9e77) (w 0x16e279fc54714a9 0xd476e4f418a7a 0x4ca7a1c0ff006e 0x1e5c3e54f4585c6)) (q (w 0x1c9c1f786a49e8f 0x10541dd4f498c8e 0x3d1c0d04f4b8822 0x3d362418e489e8f) (w 0x34ca7a7c44f1cb5 0x23d27a8c77f0ada 0x62c15248f581ce 0x3d5636485f49ea7))) (q (q (w 0xb3a7abc667160e 0x6745924d3d9a7a 0x86c11185f4964b 0x3d6e0ff86ae9eb3) (w 0x48a7aec17913bd 0x1ab27afc05701fa 0x7427b0c41b0822 0x1d945cb4f638032)) (q (w 0x3d9e32386ae9ecb 0x2cca7b4c5150da9 0x162c2608f6b882e 0x1f6c41885529edb) (w 0x3dc61ef85529edf 0x31527b9cde30981 0xad44534f758a6e 0x3de65f98f2a9eef)))) (q (q (q (w 0x7340e882150345 0x3df62b583e89ef7 0x11cc2e54f7f8ab6 0x23e443888ff0efe) (w 0x3e0603381d088e7 0x160c0908cf5178d 0x3e0e241849f0b56 0x2dfa7c2c0570245)) (q (w 0xf40e64f87864a 0x3e2e41685529f13 0x1b540bd81e504e5 0x1f2c3e285151ef6) (w 0x208c036837f19ee 0x33d4145878d0eba 0x130407e80f901fe 0x1c2c6fc427387e6))) (q (q (w 0x14dc3ea89e91092 0x3e3e3bf88c69f1b 0x3e413983850515 0x9ce1f984c101fa) (w 0x1dcc7c8c2b511fd 0xcc4189835911a2 0xad445f4f939eee 0xf827cac95901fe)) (q (w 0x33d41458c2b0822 0x1f527cbc4bf01f2 0x17b436a4f998b16 0x1f547c68f8a9f37) (w 0x23447cc882c9f17 0x14bc39089a90aa6 0xb747cd8b7e9f1b 0x1c1c4f48f8b05b6))))) (q (q (q (q (w 0x57c2c782470486 0x1f4c3de88371ef6 0x16ac24183e10fb6 0x162c0e881cd042a) (w 0x54c7c688cf1f26 0x90e0e8823b0b56 0x55446782b508e5 0x54c2d58243160a)) (q (w 0xd8400a8019181a 0x34442be80ff1f2e 0xfcc2978f5f1f2a 0x90e241849f0942) (w 0x1054036806114ad 0xfcc12184c50246 0x120c24f84a11a22 0x5a446342439f2a))) (q (q (w 0x20ae41586d488e7 0x20de0e68e4b039d 0xa2a702ce050eb5 0x295a725c015076a) (w 0x48c20a8015076a 0x540934f8b898a 0x128424f8f830b56 0x90c45d4f838906)) (q (w 0x25646888f8a8487 0x120c24f84a107e6 0x3e4e39282889f1b 0xc1a7cac53919ed) (w 0x3e660fb8bbd977a 0x8f40e7821d015d 0x145436a826b0fba 0x3e542a9808d02be)))) (q (q (q (w 0xdfc4138f7b02e6 0xa2c09383850762 0x1d7407f82731c96 0x1f2c3db8cf51066) (w 0x3e43c587a10f1a 0xfcc4ac80fd0982 0x236241849f0942 0x14dc145837f19ed)) (q (w 0x127c25083f3011a 0x13044ac80fd01f2 0x88c195408d8906 0x9ac0a28f98843b) (w 0x9ce45e82870512 0x1e86599841713d1 0x1bdc4a2838b13d1 0xcc416c82b30df6))) (q (q (w 0x99c13582ff0f42 0x14dc45e82870512 0x7440c5821504e6 0x12841f98019039a) (w 0x2340308c0d093e 0x256426080f501fe 0x1bfc08d82430906 0x3d7c7cb8f8a811b)) (q (w 0x127c25083f31a22 0x22f2139c08d0906 0x17cc7bd4f8b8486 0x27a43cb841b0f96) (w 0x3e560e681d1042a 0xa24368826b03ee 0x12fc0e88f8b050e 0x38e409183f30032))))))) (q (q (q (q (q (q (w 0x18424f84a11a22 0x120c04682730002 0x9ce1f6828a811b 0x33d4145837f07c1) (w 0x2ef27c5c0fd01f2 0x74413581f7042a 0x641438289039a 0x14f429f8e4b1f16)) (q (w 0x298424f84a10a62 0x130407c80fd117a 0x2347c1848312b2 0x194423e408d8486) (w 0x2a64159424396a6 0x1ce41ac86d7040a 0x88c3d04a998efe 0x22ea3d0cb3312ae))) (q (q (w 0x1d944f94b53811a 0x225444f8885113a 0x11c41e749f39116 0x1f1c4114f8b8c5a) (w 0x3e662ca83e89f2f 0x3e6e1b0837f0639 0x23a27cec2c91179 0x221a7cfc2c9057e)) (q (w 0x3e8e5a98fa19f3a 0x3e961c5819113d1 0x3d8a7d3c2df0da9 0x105c75f4f63802a) (w 0x34de3898d369f53 0x4127d5c1b10c0d 0x256424184c10076 0x3ebe5a988869f5b)))) (q (q (q (w 0x3ec60b981f70511 0x1d3420b870d07c1 0x7e40e84fb38e9e 0x199c7348a569f6b) (w 0x28027dbc3850716 0xa2c4b58f9b064e 0x9a408089df02e6 0xfcc4ac84c10076)) (q (w 0x2806241849f0942 0xf3a7dcc6510d85 0x14047ddc4710c6e 0x306660c8a989f7b) (w 0x28064ef81771401 0x3efe6d482bf1205 0x2bcc3a6881b1631 0x3edc39c87050daa))) (q (q (w 0xa140b982f51f7e 0x13047d6826d050e 0x12841f9852f0efe 0x68a579c483093e) (w 0x1e5c7df87cb160e 0x9ac17a81f7042a 0xa240e881cd0d9a 0x2bcc0bb8015050e)) (q (w 0x12844ac84c10076 0x2804241849f0a5e 0xed41c28f7a95e7 0x2c661938c1c876b) (w 0x3ede134817312d5 0x3e8c5a98af31f5d 0xbe43d04af3918e 0x9b414288cf0a6e))))) (q (q (q (q (w 0x127c25083f30982 0x14e418347a18906 0x3dec2f88fa51666 0xb3c3ca87cd0fd2) (w 0x74413582151f62 0x541438289039a 0x2564260803b02ee 0x120c24f84a107e6)) (q (w 0xa1c0b987a09f7f 0x28047df8fad04da 0x1e865a98af31f46 0xb3c7d287cd1ef5) (w 0x254c52b4af3839a 0xb6c3a64fa592aa 0x1fbc1834fc18e1e 0x3f0e7e0853f178e))) (q (q (w 0x3f047e1837f1c25 0x5cc7d6826d050a 0x128453084c102ee 0x120c24f853f0a7a) (w 0x9b47df8fac9c27 0x3e8c5008e13050e 0x24da3d0c7a116a6 0x252c459830f1396)) (q (w 0x28061ad8b890ca2 0x8fc0e7821f0d51 0x19f42ea8dbc8d53 0xed41454e138c46) (w 0x3eb615f889c876b 0x1aa460f8a01120e 0x193c13582cf0426 0x145429c85370daa)))) (q (q (q (w 0xe147cd83b1104e 0x1d74725828b10a6 0x5dc0b985610f22 0xfcc297848302e2) (w 0x1e343e583b48763 0xec24f84a107e6 0xed64ac84830982 0x1fa429c8537060d)) (q (w 0x3ec410a879515e6 0xed400a81cd03a2 0xec4143828904d6 0xec24f84a107e6) (w 0xec64ac84830982 0x1f54400837f06c9 0xfcc2a9882d1062 0xdfc1c28ec0876b))) (q (q (w 0x1ff41c585d29003 0x1b54400836514ae 0x20c61f983b50e46 0x14dc467899b11a1) (w 0xbd429784831062 0x20043f3882a9403 0x209c36a482b86fe 0x200c1c587111f7f)) (q (w 0x20ac1b28a570ffa 0x2804582853905ee 0xec4001826d050a 0x130424f84a107e6) (w 0x1e845a98fa30906 0x1c4637b82b28763 0x2422500c31b114d 0x8fc1674fc3857e)))))) (q (q (q (q (q (w 0xfdc3274fc5848a 0x152429b88149f8f 0x194431b85e49f93 0x3c4e17c8f129f97) (w 0x68a7b8c3db1ee1 0xdfc1c283e10fa6 0x3e6c4138f689f9b 0x9a424f84a107e6)) (q (w 0xa2a7e7c3850906 0x3f4624f84a107e6 0x277a7e9c31b06b1 0x3f3c7e84fd582ee) (w 0x3f5e7ea875d0906 0x3f5a04fc221013d 0x1b527ebc1030202 0x1c9a7ecc29f05ca))) (q (q (w 0x3f5c7d14fdb8d9a 0x120c1d889590982 0x37fe6ff849c8763 0x9b44158fa70509) (w 0x200624188011f36 0x120c298853d0942 0x2564260803b1bfe 0x14fc6ff482b8906)) (q (w 0x20ae24184c11056 0x37fe1458e4b1de5 0xb7c36a8fa5104d 0x200c0b987ef060e) (w 0xd941428287100a 0x2bca779c00304da 0xa1c0e6826b042a 0x37fc0bb8fd51f62)))) (q (q (q (w 0x2984779828b1c96 0x256424184c10076 0x128429e85311056 0xec4241849f0906) (w 0x14fc24f47a18f42 0xec424187a11057 0x3f0c44f43b19f46 0x20061c388008f43)) (q (w 0x278417a82c51711 0xe1c7cd4dff8ca2 0x14046864ef386ba 0x3e2601b8f889f47) (w 0x131401c80330399 0x1df46ff4f899f12 0x14bc1ad88cf1196 0x373a7d2c49f0942))) (q (q (w 0x120c7d24dcf8ca2 0x3ec61fa86ae9f4b 0x178c012c0251b6d 0x2e7c7d883e09b6f) (w 0x1bdc19d8bd29f63 0x3f764fa85f49faf 0x5cc368826d04d6 0xa24142890102ee)) (q (w 0xbd437b86f30cca 0x23444d38bd30eb6 0x14bc467857d0662 0x1d9c3bf893c934f) (w 0x25443b9893a9fbf 0x120c24f89a71fbe 0x3f863b38af0934f 0xcc45e986f7117d))))) (q (q (q (q (w 0x269c467857d15e2 0xefa4d3c3b1096e 0x9b42b08ef300b6 0x1d04333881b0daa) (w 0x271421b83611cc2 0x120c4638d6b0b96 0x162440a83e10afa 0x221c2c289a50b16)) (q (w 0x5cc17e8288938b 0xfcc7c789c497a7 0x120c24f84a10a5e 0x269c1d8858516a6) (w 0xafc45f49a79f4a 0x269e4d388ce938b 0x1e2a082c1050989 0xed441684c50202))) (q (q (w 0x3021dac3f30aa6 0x17e441345538202 0xf840c686d50836 0x3edc6ed88291f9e) (w 0x1c3ae8fd10ac2 0x3f5417b81430aa6 0x9a41428d111bc2 0x120c24f84a107e6)) (q (w 0x1312414c9df02e6 0x295c3c888010202 0xed42c185851d4e 0x128468883f31052) (w 0x9a46f08fd5093e 0x1d1462843b58906 0xa8c15081951003 0x314633e8ed69053)))) (q (q (q (w 0xed64d383b50761 0x9b41458f9b0209 0x2c8c2fc41058906 0x206c41a81910b1e) (w 0x163e40a87d713d2 0xd942fc81bf077d 0x8924d3c8051046 0x17e2779c1c7037e)) (q (w 0x1ff42e98f8f8322 0xcb477983bf06ca 0x162c4d387f90fbe 0x163c208841d0836) (w 0xbe439188310daa 0x414143828502e6 0x127c2a4853f160a 0x41624184a11a22))) (q (q (w 0x73c11f823d08ad 0x16c40f818f077e 0x295c3eb89e9070e 0x21447e28df888af) (w 0x73c1b288030ffe 0x13140198039077e 0xa0422b84150822 0x3e240b986cd04d6)) (q (w 0xd944018826903f 0xcc01c83bf0bf2 0x1b5426284110836 0xbe4391883108ae) (w 0x3e240b9881f050a 0x152429f8b05020a 0x120c2508d11093e 0x8545798f94820b)))))))) (q (q (q (q (q (q (q (w 0x744368826b05fe 0x541438289039a 0x1524082800102ee 0x120c24f84a11a22) (w 0x175433e8eba820b 0xcec3ac44578de6 0x16c1de481f8dee 0x2d4c0824af3870e)) (q (w 0x269a082c3b50762 0x404208841b0ac2 0x20c436a84c50b1e 0x15240b982f90e46) (w 0x277c68882850a7e 0x3f54582849f0942 0xec424182691bc2 0x3efa082c105076a))) (q (q (w 0x1f121d8c7410cce 0x163e1b283b59006 0x23dc4748713103d 0x20c636f85dc8e83) (w 0x1d024d3c6d90bb9 0x17723a0c8f70ece 0x4045d54b538c46 0x37e632f81889757)) (q (w 0x1d6a75dc1950721 0x17dc33286d11822 0xfa2779c1951652 0x115a7c4c5690ab2) (w 0x17545a94f958316 0x3e6e4d488bc96a7 0x3f627d2c26f0da9 0x9bc7d34fbf84de)))) (q (q (q (w 0x3f6614b86d49f9f 0x1a9433d823f0d5d 0x2340828fa09fc7 0x2974467408d8376) (w 0x3e963858fa4820b 0x1ab24d2c9a5110d 0xcc0e74fe59f8a 0x87c10d8b7e9fcf)) (q (w 0x3fae6e08e429fd3 0x378262fc6f718bd 0x19046d34fed84d2 0x11cc4504fef8106) (w 0x3fc632a833688e7 0xb447f9c08d1175 0x5f432a85e49feb 0xcfc5c04ff78c72))) (q (q (w 0xb1c45e4ff98dee 0x3ff636682829ff7 0xae615c82b71f5d 0x35e27ffc2cd1fe5) (w 0x17bc0d04d798c52 0x3ff67fe872aa003 0x219e280808310cd 0x3fba801c3870989)) (q (w 0x40c8014fef8a02 0x27f64fe88a0a007 0x2e92161c2c31175 0xb3445d500587da) (w 0x26a47c1889c859b 0xb344c4853f0a5e 0x2a9445f42cd811a 0x14447218415110e))))) (q (q (q (q (w 0x401e46789890a92 0x3dbc804c3f30941 0x4fc4f98aa5082a 0xb344c485110906) (w 0x2a9444349f38e42 0x22842a58e43082a 0x262428888bf13e6 0xb367ff82cd200e)) (q (w 0xb324f9c17f1af1 0x152472142b98572 0x10544c485110a7e 0xae445e42cd954a) (w 0x2a966e489348573 0x35e6128825903e1 0x1e445d58f450aa5 0x9a414384a10032))) (q (q (w 0x3d163d984831fda 0x3e327c1cf83110d 0x3e0c4634f8d81fe 0x20547a288be9f07) (w 0x15042c18bc70a7a 0x3ffe15c89890a22 0x3e0c7ff808d0585 0x402472142c3918e)) (q (w 0x3d144174f838a22 0x14447c18f711066 0xaf47d7482f8906 0x3f5c4674f45917e) (w 0x3d1404689b49ee3 0x3d2e7a58f82936b 0x277c25080190515 0xbfc55e4f83875e)))) (q (q (q (w 0xd846eb89df0f16 0x4047c188c11e96 0x2347218415098a 0x120c7f685a70a22) (w 0xae44da82cd0a92 0x1b52166c2c31312 0xb344174abda002 0x26d416185a71312)) (q (w 0x154c55f42c38572 0x128400c814305fa 0x9a416189df050a 0x120c15c89b51fda) (w 0x50e4688989011a 0x1d5215ccdc7110d 0xb0e1d6842b085a 0x2e5c56d84310b41))) (q (q (w 0x154e00c8fd0859b 0x2624417c53f119d 0x3d2e103873c9313 0x22f27c1c3db06c9) (w 0x3ffe45f8faf856a 0x1472800c3fd07a5 0x190436250078e12 0x154c143500b88e2)) (q (w 0xaf445f45538942 0x50c15c8f44a01b 0x150445c41439fea 0x3fd633586ac9e8b) (w 0xef2807c21b0341 0x36ec805501186c2 0x2af26ddc2610c82 0xa8415187450652)))))) (q (q (q (q (q (w 0x22f41638ff2957b 0x404e00885609fe7 0x3ab280ac3610941 0x19bc3a54ead86c2) (w 0x406622f85caa02f 0x19bc353501b8ef6 0x407e80688baa03b 0x25d431c86511061)) (q (w 0x2b563cb8ad49063 0x2782810c179050d 0x7ec0bc502396f2 0x409e1438285204b) (w 0x2af415087d31001 0x9a424184bf070a 0xfbe1f783ba9003 0x4042b08ead07c2))) (q (q (w 0x23440084c5202a 0x3fcc4da84831fda 0x20060a1858b0b12 0x203436a85ef0721) (w 0xa8c15087d10e8a 0x2af62c584bf157a 0xa1c1f980190639 0x2af426281010942)) (q (w 0x2342c4858b1002 0x50c2418fed04d2 0x3eca046c9b51fe6 0x15843c882cf0652) (w 0xa1c7e0801903f6 0x40425083f31bae 0x46c0468a5b12b2 0x50c2418fed04d2)))) (q (q (q (w 0xae20a1c9b51fe6 0x127c4da8143011a 0xadc45e408d8906 0x11941b683d08287) (w 0xae60ff8304856f 0x23446648018446 0x296e0be8ac8936b 0x1b0a55ec6810c05)) (q (w 0xfc41dd4dd78d0e 0x2cb63338b2c9fdb 0x3fce32886390bbd 0x177a80ac65f03e1) (w 0x16144ab4aaf955e 0x3b363238ecca053 0x1d2a452c31b1149 0x396c73d502b843e))) (q (q (w 0x1abc20986a6a05b 0x194c1b585e4a05f 0x40ce28f8576a063 0x1c5c0f88aad1579) (w 0xe641f450358dbe 0x40e602c8122a06f 0xf541ec84230759 0x40f633280eea077)) (q (w 0x27a281fc0191729 0x2f8a820c5490a6e 0x411615190438436 0x11442dc50479d6a) (w 0x283c7f7504982b6 0x16c2825c47110ce 0x11ac2e74f739ee6 0x413e23386c6a09b))))) (q (q (q (q (w 0x22fa686c4ff1a19 0xdf41e9505192c6 0x5c4143505380aa 0x390282bc26920ab) (w 0x6745234e41871a 0x291e1be903c833b 0x162481ec70d160d 0x416e21383e8a0b3)) (q (w 0x54282ec4370775 0x11ac1f4505f85ea 0x2ef2831c45f20c3 0x419e16d906583f6) (w 0x3eda7b7c4451edd 0x110c1e04fb782ee 0x41ae16a8886a0d3 0x29fa836cd3b0eb1))) (q (q (w 0x10c45cb506f80d6 0x22f2838c7130eae 0x56c5505073862a 0x41d60ad8de89543) (w 0x3dec0e887cd1f89 0x277c0df8122a0ef 0x41e607f82690546 0x41ee16088bb117e)) (q (w 0xa2283ec4ff1a35 0xb2c45e507f85ea 0x41ac169907b0597 0x42065e98844a0f7) (w 0x177c18c831511dd 0x19fc36250838bba 0x26d683d89b4a10b 0x23bc1bd83191bd9)))) (q (q (q (w 0x188c2ee85df005a 0x2332477c5d50ca2 0x37e42f0507ba0f6 0x61c2f04df98bba) (w 0x134303508786e6 0x422e6f6837aa113 0x29944e3508d830e 0xfa422d86c6a11f)) (q (w 0x177438a8c7906d6 0x19445a48c6f2123 0x9fc477860d0baa 0x281a849c49b136a) (w 0x281a84acb790d02 0x31bc63c4a078c1a 0x31e43408a06a12f 0x424c1858b79140f))) (q (q (w 0x18744eb5093936a 0x2e1446b50999196 0x232c30e88baa137 0x26d483d9093213b) (w 0x4242849c88705a2 0x19445a48c6f0dbe 0x34245308934a123 0xc2c18d8c791162)) (q (w 0x187449f86512122 0x232284fc60d11be 0x18744a55093a126 0x31e484a50a191ce) (w 0x2de43458ee4a147 0x147c1664ee59a76 0x1bcc69d899b172e 0x177484688ea859b))))))) (q (q (q (q (q (q (w 0x175432890910bbe 0x424c4da860d0936 0x222430e8898972f 0x23cc30e88d2a14b) (w 0x26d45cb909ca14f 0x428c8534b97a0f6 0x18345cb830b062a 0x2e5e849907b136a)) (q (w 0x424c0dd89c11179 0xb2447849c1972e 0x270684989c1112e 0x177c2ee83152119) (w 0x23842ea865111de 0x17725cbc60d1836 0x3fcc32881812116 0x232c306849b0baa))) (q (q (w 0x3fcc16888969fe7 0xebc310861b172e 0x98484a4ff38936 0x2e5c7f988c91196) (w 0x27041d786210c36 0x41ec4da860d0936 0x3fce3be90989383 0x422e46f861d127d)) (q (w 0x41ec4da8ff32149 0x23424dac9c10efa 0xb4444349c18ece 0x1df446549b5936a) (w 0x223c84888989fe7 0x235c84888e0a11b 0x234306908d05a2 0x23430b860f1fe6)))) (q (q (q (w 0x2212846c9b520f6 0x258c4db49d593aa 0x23430b908d05ea 0x222a849c9b520f6) (w 0x423418a909313ca 0x26d483d808d0c2e 0x41ec30a808c93cb 0x271a4dac9b513ca)) (q (w 0x65454649e58cba 0x423631b9090951b 0x1d22848c26d1fa1 0x292c1b185311f52) (w 0x154c7e8849f0d9a 0x232a1b1c48313fe 0x2e12849c61d211a 0x185c0dd891111de))) (q (q (w 0x2304849808ca12b 0x427c50388caa127 0x2345bc830b0906 0x185c8498315212a) (w 0x23424d81bb0c3a 0x3e4008828a940f 0x25646fc83f301fa 0x17544ff835b093e)) (q (w 0x23430684832116 0xb1c15a88d4a127 0x277c8128962a12b 0x281c7c6901ea13f) (w 0x20c2503c9b520f6 0x120c4ff835b17aa 0x3d7c07c8362a147 0x429c49b858512b2))))) (q (q (q (q (w 0x2340dd861d0c2e 0x183c2c29092a14f 0x429c04688e111ba 0xd8c55288fea127) (w 0x154c36687490bd2 0x130407e80f906fa 0xd8e046848312b2 0xd8c2c282bd11fd)) (q (w 0xd8c15e88e886c7 0x41ec4da8f8d2126 0xd8e503877f0efa 0x2a96046861d1195) (w 0x371c2c282c711b9 0x26d41b18aa5212a 0x281c3bf877d20f6 0x2a9615e890886c7))) (q (q (w 0x2344da90a11f1a 0x281c3b3877d20f6 0x1a045bc436386c6 0xaf44814a078d7e) (w 0x186c3108b972146 0x3e3424d83af011a 0x2e5e1b189b520f6 0x3e3447082bd1829)) (q (w 0x41ec04686210c36 0x26d43908b970efa 0xdac527436386c6 0x293e22d9084936b) (w 0x315c39e865903e1 0x2e5e39c86df0e2e 0x80e32c82030d7d 0x1afa691c67f1a45)))) (q (q (q (w 0x291a83dc233044e 0x37b455c50858316 0x2d2436f85dd0bbe 0x2ae631a86510eea) (w 0x2b6a671c62319c5 0x1c5c80a50938d26 0x425619f9070a02b 0x15d632e85750e69)) (q (w 0x428670b8f990b91 0x428e39a86df04ed 0xa0a853c43d1749 0xc9476250a99f6e) (w 0x1ce480a873ca157 0x41c4849430f861e 0x424e1bd8df8a02b 0x3d2c56450ad8012))) (q (q (w 0x39c46574ac98cbe 0x3d2e02d8a7e995f 0x2c9a857c61f1d0d 0x19a477d4b278d16) (w 0x42c60b982829df7 0x73a859c5290279 0x9c5df50b580b6 0x399e2738e66977f)) (q (w 0x43a722c59d1c89 0x137c776410f89ca 0x42de09f89cc9ddb 0x3432818c6372061) (w 0x1bec62b4d0d8f02 0x348e3168d2298af 0x3b425b2c60f16c9 0x1bdc7554ed18c2e)))))) (q (q (q (q (q (w 0x31fe37c8c7e9d57 0x38d2825c5012095 0xe1c7e64e358336 0x392e01b8e4a9f9b) (w 0x3aa2575c16b15d5 0x15d41f44ea98602 0x42ee1b583e8a173 0xc7622280650639)) (q (w 0x24fa85ec1450945 0x36b285fc61f0c32 0x1a409350c19f12 0x1b5c37182b2a187) (w 0x19b43338e6aa18b 0x43260ff86a6a18f 0xc32865c1931d7d 0x11ac6f686bd0d02))) (q (q (w 0x338c2ee818706f6 0x19443bd86230baa 0xeec18e83bca19b 0x29c433d431d8c3e) (w 0x433e0bb828694e3 0xa8a868c04307a5 0x1541e950d3832a 0x3a9c2d950d5824a)) (q (w 0x8bc22b50d78f22 0x189434482a8a1b3 0x65446442a98baa 0x222430b8896a1b7) (w 0x183c30b88e0a1bb 0x239c30b8944a1bf 0x2e14670909aa1c3 0x1964101873699c3)))) (q (q (q (w 0x1d8c6b8867d067e 0x348c1f442038e26 0xf0e1e18792a137 0x338a3c9d09d0119) (w 0x1d3a6e2c5d51b8a 0x1b9c33282b3064a 0xdf407a860701de 0x161437d8a4b0986)) (q (w 0x17a62f484c0a1c7 0x2442872c6df0e71 0x1c0a873c9130c1e 0x103c22a50e989f2) (w 0x43ae73b85b71762 0x482876c26d050d 0x3f409050ef81f2 0x378c28984c0a1e3))) (q (q (w 0x431a6f1c80d0fce 0x1ddc6e150c78916 0x43d601a81a2a1e7 0x33aa87bc7150e69) (w 0x17746fc87310052 0x33ae1b78a0d21d2 0x331287cc3631185 0x28342798df90052)) (q (w 0x43ee2ea862706de 0x188c3288dc51b51 0x43fe16088faa1fb 0x43fc6e182c111fd) (w 0x265e39089970dde 0x370e2be8fd715d1 0x1ce439e868d14cd 0x229c5008573061e))))) (q (q (q (q (w 0x23e4036812702ae 0x33ac0ea87790582 0x175431290ff132e 0x265e37783631176) (w 0x266a533c5731a65 0xb044464ceb9dca 0x1a043624997932e 0x233287fcb791a67)) (q (w 0xa45b34997932e 0x189c1b78a0d1bf2 0x12d25b3c5d50ae6 0x44061bc8ad10052) (w 0x94e1ac82530409 0x21963898865130d 0x1c842d985851361 0x112486b51038bce))) (q (q (w 0x16e403080f921af 0x440c7af81270242 0x179c39089b0a207 0x99487f8b969363) (w 0x1bec465886d0c5a 0x16142db84371182 0x26c661890751362 0x2e5e2448561173d)) (q (w 0x16dc21e8e6b0982 0x39ac5cb8a4aa1ff 0x2e5e2c285b7087a 0x2e5c882cceb11a1) (w 0x49c090806101f2 0x30c42f389b11ebe 0x292a4d8d1030a5e 0x10e41db8cf70912)))) (q (q (q (w 0x26c445d510380c6 0xd8c62449b1917e 0x22cc18d82529893 0x296439c510790fa) (w 0x22842c2831b04a6 0x54c624910510da 0x26c64d8815702b6 0x16e42c290d7183d)) (q (w 0x2e5c4934a598b66 0x2d9c48949219242 0x2e5c5b389189893 0xd8c2f389211892) (w 0x1e4475390fe9243 0xc6c5ee892096cf 0x312670e85b69243 0x15142b0858507c2))) (q (q (w 0x435e4598c1f0a6a 0x2e5c45c854516cd 0x3e452c892121ae 0x3d7c093812100c2) (w 0x179c3908c3120ea 0x1d22490c7670efa 0x3f043668a51043a 0x4c3fb8289050e)) (q (w 0xcc21e8b971bc6 0x4842d98e770b6e 0x239c8778a93024e 0x24844698dc311c2) (w 0x179c25b877d0ece 0x41da10ec8bf1362 0xd9a490c2891f82 0x29667828b9307e6)))))))))) (q (q (q (q (q (q (w 0x16c47b98489173d 0x3f147e0884496cf 0x16bc7e386af0d52 0x1e44404884916ce) (w 0x16143c6878b0ac2 0x2e5e13382b296cf 0x33d45b3880514b1 0x474490817302ee)) (q (w 0x16141b1872101f2 0x1b403090c69243 0x48c26184c7137a 0x232c4688af11242) (w 0x1d9c7af88bd213a 0x265c2f384b70efa 0x87645d821d1362 0xa1458681ad172d))) (q (q (w 0x1bec17a831916f2 0x26c60d681f09243 0x341a10ec21d110d 0x1d8c49e4a598cbe) (w 0x5dc7bd4b678ef6 0x23c07381509b87 0x131420a8e6a9ee7 0x3dee369826d12fa)) (q (w 0x3f1e2ea86271419 0x1ce410281ad2189 0x87446341ad86b2 0x6b649081ac840b) (w 0xcd45bc8a5903e1 0x159407a81ad0672 0x159412941ad8efe 0x43ec521421d8efe)))) (q (q (q (w 0x87432f8b0c9243 0xa1417a8d071242 0x48c03680611ef6 0x3d7c3bf85e7035a) (w 0x7d435741ad917a 0x6b445d492183fa 0x22ec033886c835b 0x54c0b78a59824e)) (q (w 0xb6487c8205035a 0x6b644389970dfe 0x8160d486fb10b9 0x1994077896d1595) (w 0x1b2c4ae8749064a 0x217637d858521c6 0x1624244870d0a39 0xbdc17e87dc92db))) (q (q (w 0x22fc15e81ac932f 0x2b2e13c82b2835b 0x25ec3328ed91dd5 0x3b6607f8f5301fe) (w 0x3d0c0fd82db1e8d 0xa8c71c89630436 0x3fc13489df1d6a 0x3d0e84289bc9dd7)) (q (w 0x3b27a9ca8f1b72 0x12d437084931a6a 0x1dfc2798565143e 0x30ec7754f7b86de) (w 0x22f407f826913be 0x6b60d685e71c72 0x30ee2c280ff1ea5 0x3d4e377863121d1))))) (q (q (q (q (w 0xfa20d6c1ad110d 0x2b2485150779662 0x431e21183e8a10b 0x1a9a86bc61b0d49) (w 0xdc73550e387e2 0x2e4c28585fc9cd7 0x17f61d7806d0c3e 0x38326edc1731bb5)) (q (w 0x9a46ed4e0d8e2a 0x43e624c83e89bb7 0x130c26285831cd5 0x43fe37289b49cd7) (w 0x1624882c4890985 0x1ab43258f36a213 0x20547e284450d5e 0x3b8e2458ee28c97))) (q (q (w 0x3cde194818d14a5 0x442e261857d1ad5 0x4436123806b039d 0x2c2887c2d10359) (w 0xd345df847d0142 0x39cc6d790fb16f2 0xfa438a84910e72 0x1dfc2e78e171b12)) (q (w 0x4b4095800f221e 0x38406984f70aca 0x4ba069c1ad01be 0x2ddc2498cc514f2) (w 0x1dfc4c1412b89ee 0x4bc0958b4b0bb2 0x1b9436d8cc50aca 0x34c0b684f716ee)))) (q (q (q (w 0xfe482d40d3835a 0x2ddc240910a8257 0x6b427b85650252 0x1f7a069c0d301ea) (w 0x2eac77188290436 0x3edc24581011c8e 0x277c4b181fb04d2 0x4b60818bce8253)) (q (w 0xec2094c2690252 0x2eac0c984bb0eba 0x38cc6238fc10542 0x277c0bb8129064e) (w 0x34c463412984d2 0x385c4bb906081a7 0x1dec27b85650b9e 0x231c0d680d302da))) (q (q (w 0x18dc6d08a2081a7 0x12b21a6c65106de 0x41c2414c55d0922 0xbf45f149839a76) (w 0x2efe00b817894f3 0x34625e7c4250d85 0x368614a8cc59506 0x168282dc26921a5)) (q (w 0x1d6c2ae87331b02 0x37122d0c6851b5a 0x13026c0c6510c46 0x3f48404dc58d9e) (w 0x1682869c12120e3 0xc2c5bc833718f2 0x16862d384b70632 0x22e4109815721a5)))))) (q (q (q (q (q (w 0x43ee17a831b16f2 0x168638985a11691 0x178a885c0ff1541 0xcdc70a44ab8956) (w 0x18fc8744e158632 0x443e36f8b48a1d3 0x2872888c5731a69 0x20c64ba88310e2a)) (q (w 0x12b2840cf5f2101 0x3c3c25951138dc2 0x1a1c5bc4f0f8bc6 0xc2c63c845f0d86) (w 0x2de463c8dd6a22b 0x16546934dd78616 0x35e46cb81f0a22f 0x194436f871714b6))) (q (q (w 0xcf46954d798c72 0x44663e688569b2f 0x15944ba8d791061 0x270e27d89c29063) (w 0x258627b816d12c1 0x159427b8f991ad5 0x41426b5cdb10cba 0x15944e58d7985ea)) (q (w 0x6545634f999fae 0x33ac478899f20a3 0x3e6444388d30e82 0x124450f85950e7e) (w 0x26a46d88d6b14ca 0xe145634f998aca 0x84c8404ac7832a 0xbd45bc88b911ee)))) (q (q (q (w 0x159439c91111afa 0x13dc0b68e16a103 0x2de43478d96a237 0x2a626cbc5651396) (w 0x49c091815301ea 0x6bc1d2860a9533 0x41c409143a58d1a 0x2de445c88f70426)) (q (w 0x41c617a831b062a 0x2a6288ec29505b1 0x1b8c88e8909161a 0x1b48388d070cbe) (w 0x42043708a1f1232 0x2a66473889f0aca 0x267c3ad866515fd 0x258c675833711e2))) (q (q (w 0x41c64d4886501fe 0x1d6c14286651d9d 0x23e467583371202 0x219439f90710e82) (w 0x439a3a0cfd71352 0x1d046758dd39ba6 0x12442ca8a1f110e 0x272c17a8d6b14ca)) (q (w 0x17123a0c5651b62 0x35ae27989cb88b2 0x1712767c0c301d9 0xa32838c4f308ca) (w 0x25d44f086050dbe 0x36ba146c6350ca2 0x1b5c87950e78dc2 0x1ce42ec90e6a1e7))))) (q (w 0x2992873c5651a0e 0x36ba6d8cdb10b36 0x159450e8a651b0e 0x1ce487390f29b0f) (w 0x2442873c4f50aca 0x42fe85f89130c26 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(13,515044718053547161499015979150),(18,98967322140813),(21,990910679573217413),(36,13825794191),(68,900812294652559497),(69,954862087519273109),(70,66527433515093),(78,34564065999672052511452006068327161988),(79,1216014784571498502),(105,9335092949921024442455),(106,99516339626118),(110,689132662241525788),(119,1071984270166769830),(120,954862087519248519),(121,1148557009912176828),(130,138546988810332),(131,84023517582450822507331602),(135,999917329071923353),(140,117659959222405),(148,38387564128771841032888361),(149,131406270963909),(150,391843407506776071),(161,12282306612),(206,255033179546521786635035754500),(214,1139537711398584407),(234,136905171460193),(244,220455974060076),(257,9408979020804318355639),(258,574474002033391393988452622470),(262,9445872513898734149806),(270,76472860084829651450724497),(276,77380144857966262831538351),(280,1013428127551529110),(289,348491185369895898923806418571888220700816),(294,4132331908230449299472),(297,77380587498733948458238097),(305,77380144857964063808102545),(313,2988696837048477204484),(315,8707908162161353261224),(317,100617327526020),(325,2804229396311381688324),(326,9445872513350387859624),(340,140204444541135),(344,105014636109975),(347,68010047270111171421732997),(348,4021664959535279095836),(349,127558515990565),(353,633902378359595182179548192902),(354,11073454133),(357,2039860),(358,77380661434351573404401852),(359,217707194990636),(363,131947905556553),(372,2213848004917117108228),(376,100067639189659),(377,1108009767241474203),(386,2250764014361342476316),(390,139100905971886),(391,1153060607593136285),(398,2292135137996457148764911801876486),(399,1153060607123431581),(400,139103053660317),(401,1135011022027219100),(406,174830805049398),(408,12818825270),(409,4648863265240792809516),(411,17114325164),(415,140200551833772),(416,109407715909714),(422,9335137987568781041812),(433,16979255381),(465,8191327264457945718919),(466,9076838540037728886919),(472,122106193763040056035655730),(474,2662693),(481,954878033323925636),(482,1044959372122824868),(496,224306412503116),(503,3837341644433029382212),(511,4868332964281059952614886513688712),(516,138554573168781),(524,38387453479846891496267846),(528,572019280922140745),(554,33853243727977340482420752),(555,140203907670182),(569,10805313564),(572,810742502202318989),(582,14351972260597132320786),(588,9224371956933029240979),(597,584376011005927966967250436260),(618,999917878962077846),(621,1153058409375523029),(632,1121515609998917656),(638,130857387352233),(641,140754200355032),(642,140202699579488),(643,69823731201487537983512728),(651,29017651143494064922656795),(661,33854018585804027250196524),(681,25692699257127271913373702),(688,224851335888900),(698,1153060609606656157),(711,1319596477093814276),(712,4649007398023202455628),(720,77380661434357070223384663),(745,26106183779),(749,77380587498746592842129556),(756,4095650118955552137298),(765,623994323909315712178925699240),(766,2765597334176669277562461589244633483342848025),(770,9335174030110164943016),(772,68725181653069),(789,1153058409979633880),(805,8032148673972031706720393975250985),(852,34156139369251540314693640),(904,9408695262138332397718),(910,9076816018191838306482),(911,8254881845),(928,5192928284428276713678398739652695),(941,1153061708313116862),(942,222652312633348),(964,436900846605959197),(965,213856219611140),(966,216055242866692),(967,76171182117836391251017861),(968,218254266122244),(969,1080956277666537557),(970,213858904293420),(971,216057927548972),(972,8560307153885360767068),(973,9224412492627606724791),(974,21762140573662811898560516),(975,3252489),(976,139646432886808),(977,3318031),(978,3186967),(980,3252503),(981,3173083187703512612868),(982,3350807),(984,3318043),(985,3350811),(989,3318049),(990,3350817),(992,3219749),(993,3252517),(995,3350821),(996,3186983),(998,3252519),(999,3285287),(1001,3350823),(1002,213861052039244),(1003,216060075294796),(1004,4058752127206357917734),(1005,220458121805900),(1006,222105241501740),(1007,224854020571180),(1011,222657145061452),(1015,3350845),(1016,3187007),(1020,3350847),(1021,508946894631018513),(1023,3252549),(1024,33551713168274343802077212),(1025,3318085),(1027,3187015),(1029,3252551),(1030,3318087),(1032,14942268070955837972498),(1033,14647120165776485146642),(1034,217709342736460),(1035,14757800630218742456338),(1036,15052948535398095282194),(1037,26643054691),(1038,33853465129440271045066768),(1039,1153061709118423223),(1041,27381252195),(1042,26374619235),(1043,27112816739),(1044,1139531116745236676),(1045,68725986992210),(1047,138544975421525),(1048,9445872508951267549353),(1051,88255421988844984502124548),(1052,3318111),(1053,8892371098750474723463),(1055,3219821),(1056,9335065928324669931654),(1057,1148538315999994054),(1058,2213848004917117394950),(1059,1085491219550249096),(1061,1085491218744549509),(1063,3285357),(1068,8560329705973257527462),(1070,70126220757660545743331415),(1071,9445818464106941522125),(1072,1148541615004664012),(1073,140202833862860),(1074,1153061709319733421),(1075,8892344063958369771673),(1079,756683907134595081),(1106,1139514621653581852),(1138,572010485164728400),(1142,9335025395928627650708),(1143,633901773564576417647234023592),(1146,990910679572783237),(1168,508963937866588197),(1193,463922444504809545),(1194,463924093772251215),(1195,69827377741886),(1196,51682885672982),(1197,563009333223923780),(1198,69825297276990),(1199,110511187443849),(1200,9408852908468604633241),(1201,4026982453),(1202,9408812373322977894598),(1203,3837386676579804168214),(1204,463922444504735766),(1205,2576009637332894140240437096529924),(1206,572007736318550042),(1207,47832447057945),(1208,572024230469492798),(1209,1153061708313116883),(1210,1153060609606951132),(1211,1153060609002791125),(1212,66498963579883003948712076),(1213,572017629976780822),(1214,51682885394454),(1215,959353042293014660),(1216,62870636653085369849487502),(1217,1153061709319946447),(1218,34088551882774),(1219,1153061709319864540),(1220,138544975372373),(1221,9408839395470833500310),(1222,68725651243059),(1223,7969952822025367494789),(1224,126456656355462),(1225,1148557009912430812),(1226,139103053717710),(1227,1819487788119474205),(1228,1153060609405583580),(1229,140204712886460),(1230,8302025742199402438809),(1231,8486403092793753395252),(1232,192970331111500),(1233,8053391384),(1234,10805313560),(1235,135805525622980),(1236,140204712886453),(1237,8117382627536097214488),(1238,9408852909568586088608),(1239,4464621033075656753200),(1240,1040433780786299047),(1241,1062973770363863209),(1242,1139538264241840329),(1243,3624206360),(1244,74357498236005668642955430),(1245,8523368657784919367830),(1246,572017632124526614),(1247,968384434159108228),(1248,17249050750),(1249,9335011883480142913689),(1250,1253430),(1251,1153061709319864508),(1252,1013428127148482695),(1253,77379554490089514531938505),(1254,10805780508),(1255,121510330744989),(1256,86321931657268),(1257,3172948079714691497988),(1258,85764591550488),(1259,1253416),(1260,30239925592079),(1261,7969952819276588228756),(1262,77380144799410671112683673),(1263,3691421732),(1264,1153060609002799292),(1265,1153060608666992819),(1266,1153061709319610556),(1267,9371635122109512581172),(1268,3320765255823988736044),(1269,98416291004548),(1270,117110136283270),(1271,1153060609606779061),(1272,1013430876867567764),(1273,127006747828393),(1274,31131979875570177766735876),(1275,8560262140434176327816),(1276,7969952819276588228755),(1277,66498779297106896220397716),(1278,88520954478620),(1279,5839167556),(1280,1139514621787815964),(1281,9335052421375286984858),(1282,77380587521269540660576461),(1283,633901773564598946642567602352),(1284,5704810547),(1285,1144045712428294318),(1286,1044959372659728548),(1287,77379554463061318557016224),(1288,1040445326731427912),(1289,46733808017444),(1290,68725651243061),(1291,563017029805056029),(1292,572025878662783005),(1293,130306960736462),(1294,119861063303365),(1295,1013430876733325513),(1296,972894631594893460),(1297,117108257235078),(1298,64987179116064012466552977),(1299,127558516768877),(1300,53198639728292136364343429),(1301,8560262138234816569353),(1302,69827377725500),(1303,1044959372391325892),(1304,127558517137613),(1305,8892402627796425637969),(1306,8117549295912521187534),(1307,117112150016204),(1308,5570527285),(1309,83023128215684),(1310,33854018585810625662386222),(1311,68723033915421),(1312,9445881522749001547998),(1313,900803498021822473),(1314,32989040255012),(1315,1044962118283944007),(1316,9298240004618700030148),(1317,572010484829143110),(1318,68726725247061),(1319,77380144830941916221218992),(1320,69825297104947),(1321,34088551882790),(1322,436900847075696665),(1323,3320765255824928448516),(1324,92368640671769),(1325,1139538264241578153),(1326,69827377856604),(1327,9335160511064878760114),(1328,53332018872349),(1329,3837251568591855493145),(1330,139104127500494),(1331,1153060608667197597),(1332,105007051874342),(1333,70125667467947571225600133),(1334,50583239565348),(1335,508960090381426720),(1336,38085258954455229361668140),(1337,5192893617573409720037767491485870),(1338,9445818464106941382829),(1339,140204578291884),(1340,4648863266889993142301),(1341,77380661380311127124476073),(1342,508960090515308561),(1343,4169401049959085973512),(1344,4169401049959085973529),(1345,100061396803607),(1346,7342313101425507639321),(1347,99516876472454),(1348,4169292949822187552793),(1349,30240126844950),(1350,3800421122591875735577),(1351,4685909891719534927897),(1352,563017031214399533),(1353,508960090515644448),(1354,130300517498972),(1355,40134322102277),(1356,348491351847970873658754936797892541661271),(1357,10805764121),(1358,13221199957),(1359,138001393885276),(1360,436871705521209361),(1361,391858252256043033),(1362,139649319157814),(1363,563017029805252677),(1364,4132561606655657492524),(1365,4132561614353581309996),(1366,1040433780048076967),(1367,70126036420842894237401220),(1368,436899746758729745),(1369,10804731912),(1370,68725651431484),(1371,53332018757661),(1372,9335174030109628235964),(1373,851279296895164548),(1374,74357830281905344559308966),(1375,1623493642813708484612),(1376,14647138180724011745284),(1377,71333560125763489279221905),(1378,14351814601070975533060),(1379,3800421132487614603289),(1380,9445872504003532390573),(1381,9076653871010919268502),(1382,68725987008597),(1383,108308070047826),(1384,1044959372659425413),(1385,247715573369208839),(1386,283758665985802284),(1387,8560307180826013089926),(1388,47834460635158),(1389,9445881522749001547966),(1390,117651435364375),(1391,8855256872091256037399),(1392,6715317457704702353462),(1393,136903559659574),(1394,2039862),(1395,68723168157725),(1396,9371909852130196578344),(1397,6862968002277859770501),(1398,563017031214342189),(1399,508960090515800137),(1400,139652338819167),(1401,3837314620635906121735),(1402,71335183664443400249737413),(1403,1004420378071195782),(1404,972895731307806868),(1405,9445818464106941358256),(1406,495453140528291910),(1407,4058752127208035762198),(1408,4685981958661636489264),(1409,4169432575156477435921),(1410,68725181661213),(1411,572024230469492830),(1412,74357793311820262300000297),(1413,136904701427878),(1414,12819292332),(1415,74357239914028594649227462),(1416,9076811514592278274246),(1417,972895730301067411),(1418,118209782145156),(1419,1148555359034204343),(1420,69825297080375),(1421,12685000861),(1422,129757539246117),(1423,42540407589477549259031706479166587036),(1424,1144046262788087982),(1425,38387490413869084560539692),(1426,468430991934283783),(1427,1148545463831945391),(1428,4058752127206894788649),(1429,38387564205356125449019433),(1430,4686026999605779816518),(1431,77379554481080115515695264),(1432,77380587521266241387438240),(1433,69827377872990),(1434,77380144799411771631329440),(1435,77380144799408473029337248),(1436,77379554476576516559077533),(1437,9076870067985173766183),(1438,4169432575156343152648),(1439,77380144799411771899838671),(1440,9076843046387409543207),(1441,9445818464106471563440),(1442,9076811516241478590614),(1443,1035937873579024425),(1444,1153060609606951100),(1445,9076843046387410083975),(1446,7969952822025031950489),(1447,572025879736934494),(1448,7268485583388174262297),(1449,132506990731460),(1450,9408852906269715513494),(1451,1085494518219325606),(1452,3837283095438514528273),(1453,9372026932528314458153),(1454,463918595878494230),(1455,4058752127208035786790),(1456,70126220906302428157116551),(1457,9408852906269715611798),(1458,4686017992406793510960),(1459,1157564208629399648),(1460,76472675504764283819761758),(1461,8855121781692070961176),(1462,1148553161084879025),(1463,9408924968811891458255),(1464,6494006103054195196039),(1465,8855337954475728314409),(1466,8855337958878606925848),(1467,9335065929974743187604),(1468,16980091054),(1469,129757875830948),(1470,1108016365787996358),(1471,69827377872958),(1472,77380661402831873436532908),(1473,309519165997544756919897989124),(1474,1080973869852729385),(1475,138004548583588),(1476,9445872506202152796324),(1477,77380661380308375593943209),(1478,4462657519994195737160312458649670),(1479,131400163344446),(1480,3136320334185749331972),(1481,4169432588350818648072),(1482,46733808074805),(1483,9076653868810755031091),(1484,12483698833),(1485,1787959290313760772),(1486,69825498669118),(1487,1837530776884428881),(1488,9261373529272213880982),(1489,837769598127751184),(1490,4575283472122610548780),(1491,59929558425677),(1492,6174761045),(1493,47832917008403),(1494,34088551653395),(1495,53332421550148),(1496,572010485097168925),(1497,572010485097603104),(1498,9445881522747390746814),(1499,1148540514956067020),(1500,45633893752854),(1501,617050326775963684),(1502,4575067281746162974748),(1503,1315075283132653581),(1504,3837386691973973729321),(1505,65289669037080275546341511),(1506,9335025395928627847325),(1507,1837521980522930254),(1508,9408812373322977894601),(1509,5131994380165357688429141639807056),(1510,69822679752751),(1511,77380144857966263838302384),(1512,62871559003799854209179781),(1513,29140078370845),(1514,14831755346),(1515,508960090381459488),(1516,328785314934104086),(1517,4685981960860727042128),(1518,10805813264),(1519,175375997321260),(1520,567488191557648428),(1521,567488191758975020),(1522,1153024870512328767),(1523,990910129817329812),(1524,68725651243067),(1525,68725651234845),(1526,161079661477892),(1527,9408965508355497582782),(1528,69827176046639),(1529,69825296998447),(1530,140204713017532),(1531,167679415926828),(1532,314470621930798349222781698064),(1533,1040453574143418569),(1534,9076798001594171465878),(1535,9408979023553701462238),(1536,9408979020803647135934),(1537,3837386676580274069545),(1538,247725470584791078),(1539,68725651152941),(1540,468430992672219143),(1541,9408974517205159870566),(1542,22542136057861),(1543,3837386691975785865248),(1544,105007051849766),(1545,77380661380308928101482672),(1546,1157525168114761782),(1547,96114288681857373186736174),(1548,5192923324204900807452214141649046),(1549,1035937876733272169),(1550,69825297104955),(1551,141295700902000),(1552,9445881516150925017278),(1553,130857387614409),(1554,1148550411634532553),(1555,990910129817288852),(1556,1153060609606778989),(1557,3837283095438648746009),(1558,572024229395554336),(1559,3837359659931050491912),(1560,40134926139417),(1561,74357461157846294518423702),(1562,247720521641435143),(1563,50583239319571),(1564,1040449725718405270),(1565,70126220505421030774726681),(1566,9408924949568290160800),(1567,8117535783463230546077),(1568,999917878962077719),(1569,972895723387936791),(1570,572024229395554366),(1571,69826370846779),(1572,4685909895568966672416),(1573,623989487689483388551901184148),(1574,9445881522748665594029),(1575,8154420226473410658320),(1576,9445881521099398504638),(1577,4132561614353581310013),(1578,68725651497020),(1579,8892375605650314944687),(1580,9408947493957323702462),(1581,8191327264458147291268),(1582,7969961829224622252167),(1583,9445881521098123042988),(1584,68725584339012),(1585,9335115471767049961629),(1586,1148553161084747948),(1587,3837386668332527419400),(1588,1148550411634450633),(1589,70126220906306276918108296),(1590,132505782591689),(1591,1153060609002537147),(1592,1824027674583752780),(1593,1783495277937418316),(1594,1121517267924459668),(1595,65289669010057028514799751),(1596,16174760113),(1597,9076798001593969721415),(1598,9076798001593969074199),(1599,70126220933327874010955926),(1600,9297978721614351212598),(1601,981902929958609095),(1602,968391031363379333),(1603,609136625549358428175966994566),(1604,72846340893919642727358599),(1605,8560262142083443769477),(1606,7969952822025031950483),(1607,633902378359595187678180262094),(1608,633902378470248625024578281678),(1609,8191327264457543311495),(1610,8523395679932774531204),(1611,77380661420849022000152751),(1612,9445881522748665798861),(1613,1148554810352140489),(1614,1144046262788169902),(1615,12027664488512367419431),(1616,2990405),(1617,1643855650264489988),(1618,33853944681730844303654916),(1619,4706088535477877643381044008779910),(1620,463901001544548359),(1621,2089231806845254059076751080964100),(1622,468430992672694351),(1623,68010120926460533521105029),(1624,563017029805056045),(1625,1076486768202145926),(1626,123709890928846),(1627,119859250946199),(1628,436900845800595473),(1629,77379554490087314904653984),(1630,1035950524204638342),(1631,905307647540011140),(1632,9445881522748464226476),(1633,9335178533710866424028),(1634,819708464334086169),(1635,140203907670193),(1636,9445818460806795862192),(1637,74357129233564152391721113),(1638,131404995559591),(1639,1148557009711120574),(1640,4169450606599229276177),(1641,4990042280206309504225034221305990),(1642,508963389319012425),(1643,572019281996005438),(1644,9408979023553500029150),(1645,135805256892580),(1646,990912328840544404),(1647,1085495068713197741),(1648,1080973873006977129),(1649,132506990731428),(1650,136905037242564),(1651,9076770979996407218326),(1652,990909029500231833),(1653,140204712976604),(1654,140204712829085),(1655,1076457625304793192),(1656,423386199232012313),(1657,572024230469419087),(1658,1842020078028251140),(1659,232759931426677612220204130308),(1660,161084493905996),(1661,990910679573217349),(1662,120960709206217),(1663,1148557009912316094),(1664,1013430876733251732),(1665,4169432575156343218193),(1666,1035925232349929606),(1667,9445872506202488479932),(1668,77380144848956865694474416),(1669,563003285842878496),(1670,9187564039927510933664),(1671,77380144799411771564171424),(1672,6376087637),(1673,1126035162276708530),(1674,9187491980684071469216),(1675,53328260309000),(1676,53328260309014),(1677,1153058410315055305),(1678,77380144799411771899830473),(1679,8117540287063193264261),(1680,77077913344508114605703313),(1681,9076883578784056991945),(1682,9408884439714182586569),(1683,9445881521099398504670),(1684,1085491219885859020),(1685,9445881514501254799550),(1686,9445881516150522241214),(1687,8523368657784919343254),(1688,8560307171481238175876),(1689,77380144830941916288123055),(1690,1153060609606779037),(1691,140204712886429),(1692,9335178530960543547549),(1693,17114833087),(1694,2140029502325107499012),(1695,70125593703468927250251848),(1696,1062977069704093860),(1697,77379554490087314904318097),(1698,9076770979996205965462),(1699,1121518367436087446),(1700,1153060607593390268),(1701,1153060607928934588),(1702,972894631594926228),(1703,9445746397716005126301),(1704,9076798002144061571207),(1705,1121518367436087431),(1706,1121528813937500375),(1707,1139543212446990500),(1708,633902378359608698477062373582),(1709,1139528917520589001),(1710,508960090515251217),(1711,9335025395928627650713),(1712,9482599315528928624776),(1713,72846340893922941463986312),(1714,70126220906298579530875015),(1715,9445872513898734117019),(1716,1130525566757953671),(1717,77379554490089514330611913),(1718,68010268698602297154412704),(1719,7969930301278451712136),(1720,1148557009375518910),(1721,572025879736934462),(1722,990910679572709523),(1723,117111478493331),(1724,12685066293),(1725,1139534415481462938),(1726,1139548159779504309),(1727,7969714099905612644361),(1728,9335137995813507465384),(1729,74357129233564152391417988),(1730,8560262144832692625606),(1731,77380587521267341637361870),(1732,9445872495206566863053),(1733,9076798003793396162695),(1734,1126036811544150194),(1735,1040449724912705683),(1736,62871706577752443885592712),(1737,77380661380308926490812592),(1738,1085485721992159433),(1739,9445881522747592057039),(1740,534855084371945943980223701127),(1741,4990042282019735149658621567631494),(1742,9076622340864584368191),(1743,9076798003793396162710),(1744,436896996301971481),(1745,1148557008301646007),(1746,8560239617486827618436),(1747,72846340934460285912645768),(1748,1139543211977179324),(1749,7932955736241568268438),(1750,140204713058524),(1751,9335065929974743187652),(1752,9408979012007621247189),(1753,1144037465621381325),(1754,1139548160517439581),(1755,8707881124070914588813),(1756,423386197419933718),(1757,42540184495352216104079571086688682153),(1758,9408911461862038323398),(1759,1837528577726980174),(1760,38386715538020300621275180),(1761,5963285945831363350983996258435077),(1762,54432134520902),(1763,423386199433338905),(1764,127006882062505),(1765,37783433377475084505653318),(1766,34155954870293305093595161),(1767,139104395952285),(1768,123709689569481),(1769,1080990367828877417),(1770,423386197889835033),(1771,77380587593334830743019709),(1772,1017926228882333860),(1773,1764713253186938012756388855562244),(1774,563000534513369133),(1775,131957436235919),(1776,391858251249369095),(1777,67294236325151776657194310137004228614),(1778,129757941899301),(1779,436900846270357521),(1780,22542136057873),(1781,118211795820692),(1782,1153060606586691772),(1783,4021858626415561875526),(1784,1153061705090981983),(1785,9261373532570748764310),(1786,631423777755100336306609701014),(1787,572025879535558743),(1788,76473118397796776538341508),(1789,9076798001593970114583),(1790,15944596463624),(1791,9445872508950931865653),(1792,959382182840967316),(1793,591805464962424588981860171977),(1794,633902377326325248144136011856),(1795,990909030104375444),(1796,423386197419933721),(1797,175378145067084),(1798,1139543211977179355),(1799,508960089911697440),(1800,1148557009979580604),(1801,140203907670214),(1802,1148557009711145149),(1803,9445746396616225054880),(1804,307037240588872628475169177628),(1805,77380144799410671918325920),(1806,4685909891720273322016),(1807,140204713033911),(1808,1153058410315260120),(1809,563003285440004149),(1810,1139534415213011092),(1811,9445881518899099844731),(1812,40134926082070),(1813,391853303446970393),(1814,995412079304810661),(1815,47833453633555),(1816,463918595274121235),(1817,33539064520742),(1818,468430989786751023),(1819,4058752127208774099017),(1820,47832447000584),(1821,6644531285),(1822,423386199231766547),(1823,1085491219550249117),(1824,31133160660864922755940356),(1825,4649011904371877331020),(1826,1148538315932745878),(1827,47832447107091),(1828,563017029335531597),(1829,342312608973602825),(1830,9445696852070775922783),(1831,85771571437601),(1832,1080973868241920017),(1833,309519165997522238921828179974),(1834,9408852905719624155286),(1835,77380144799411770892746909),(1836,53332421533776),(1837,508963937866604583),(1838,572019281391935567),(1839,1139534415213011140),(1840,307043285955930541509908742220),(1841,14757823148216879308818),(1842,999917878961578119),(1843,1040455223679312073),(1844,69826371084375),(1845,2069045966237253913933491984211972),(1846,38386900045993434027507756),(1847,4027015221),(1848,123709689569425),(1849,1153060609606779053),(1850,1022438075987951764),(1851,53332622811168),(1852,1008928926910300366),(1853,30829305680793252013326340),(1854,191870819483724),(1855,1144037465621504206),(1856,3837386691974174916615),(1857,8892402627796626940069),(1858,17531416839961858464342022),(1859,4169459613798484222000),(1860,572017632325853246),(1861,9445588753034396278929),(1862,495453140528029734),(1863,4058752127205888016406),(1864,4058752127205888040982),(1865,572013781216305199),(1866,999917878961954963),(1867,633901773380077451713015414940),(1868,85764121763857),(1869,9445746396616157954201),(1870,631421661064923781390836826246),(1871,1062977068563013765),(1872,314474552341826793549437788213),(1873,4686022496006420889679),(1874,572004986935435337),(1875,1783478785128718412),(1876,68725181423645),(1877,9408965508355497320620),(1878,27203967239142594794635270),(1879,8117526769666905809044),(1880,990909029500002437),(1881,66498890031625530464845957),(1882,391847256133115929),(1883,9076870067985174806567),(1884,9371909829592087273534),(1885,807160482324201356930176049158),(1886,9076870068535266394247),(1887,30830929165428868883472390),(1888,459421593857802316),(1889,4095641109555126394930),(1890,463904850171043881),(1891,71335183601388607151308932),(1892,436899746758762513),(1893,29017540449518823783596048),(1894,37783101318059662709833774),(1895,6641530511650326749316),(1896,4464575966839121977352),(1897,4685972946511357853718),(1898,9445746396616225063057),(1899,9445881521099197178046),(1900,70126220505415531538866201),(1901,3837138962656239230993),(1902,3210048751038498021398),(1903,549493036447842323),(1904,1787996129121157170),(1905,51682885427219),(1906,140204712976573),(1907,28715308994614063085436932),(1908,77379554490085665703985309),(1909,3763527634444456624153),(1910,1139534415213011077),(1911,31131795439656287464644612),(1912,25994783138088232987705348),(1913,633902377325937933076073472041),(1914,68726725238869),(1915,463904850170945558),(1916,3837251556495415607321),(1917,34156250045217882449068076),(1918,69827377856572),(1919,162179173105668),(1920,2576175538225075449395465706487852),(1921,40878264100173258244856219515085987865),(1922,4685981954812607651913),(1923,4169450606597887303728),(1924,14160724053),(1925,1035941177416278159),(1926,17531453733450004876681220),(1927,4787208281858330549579496553808040),(1928,30238717452307),(1929,68723436593188),(1930,14647174208971610841094),(1931,572024229798355023),(1932,314465485176787228646323568644),(1933,25993897608793307228454916),(1934,3837359658831538552840),(1935,1787959290783539204),(1936,27808467073952805745115140),(1937,68010268698601747599925408),(1938,8389091381),(1939,4685981958660092977200),(1940,3837283095438514528281),(1941,3837206520499544596488),(1942,143617668984422448746939432964),(1943,68726725271643),(1944,15053106176229332729888),(1945,68726724976693),(1946,309517654139239919536151314476),(1947,571987392802971689),(1948,27203708975711765798461486),(1949,508967238012370989),(1950,13221158997),(1951,563003286043729945),(1952,436895898468458528),(1953,574473998380395573308752715798),(1954,9371648620262064889941),(1955,30829748429675369062522886),(1956,4612235519711716900941),(1957,4169401049959085973511),(1958,563017029469773901),(1959,4169432575154934046737),(1960,139104060448925),(1961,1153058409308397769),(1962,554003234286264358),(1963,4685981958661636603942),(1964,468430992672546863),(1965,4169432579004164341805),(1966,10773146266165894774788),(1967,47831507476487),(1968,508963938873499696),(1969,468412297619251205),(1970,9408979023552627589310),(1971,4612194982365254754352),(1972,441403896880578610),(1973,572025878461669447),(1974,572025877991931983),(1975,2515298594319336799028898450448412),(1976,140202632208508),(1977,66498779238544706290983045),(1978,68725584339004),(1979,99516271738908),(1980,38387232118904810627211272),(1981,76472860084835698227740804),(1982,1013431426824650909),(1983,123709890871453),(1984,3837138962656105013265),(1985,1459209714809741316),(1986,22541666271239),(1987,105011884302446),(1988,139103322218702),(1989,72846304040972138493558980),(1990,47834460512281),(1991,4058752127206894723113),(1992,123157449801782),(1993,563009883046584356),(1994,140203907670055),(1995,19663732835),(1996,77078356066360934893158487),(1997,140204712886324),(1998,1253428),(1999,10268098612),(2000,426008),(2001,77380144799411770624311449),(2002,563003834994483255),(2003,441397847553171506),(2004,33551455035462749084246022),(2005,74357498236005667501957255),(2006,138550747037720),(2007,1499188),(2008,1010193228048634083570570797104),(2009,15053115172981817532478),(2010,4021858607171692167176),(2011,314454301432251563378183651334),(2012,9445872508952139923632),(2013,8892344072204908544196),(2014,8892344063958369992857),(2015,441397847418920998),(2016,69825297096763),(2017,139648245415990),(2018,1783487578738401321),(2019,127007888842916),(2020,1783494178157273166),(2021,1139543210366369956),(2022,222855504012178968679329153063),(2023,441397847553171511),(2024,3136315827283694764036),(2025,9445872480910432272541),(2026,30240126869509),(2027,140204712902839),(2028,4501446951832817950759),(2029,68726725247027),(2030,2231322579063310783879495375011844),(2031,141304223744096),(2032,1157564206817222751),(2033,7423673909982550660257605707481129),(2034,119687825601462085639159849),(2035,3837138962656239214599),(2036,69827377356839),(2037,237713202851774116047855476780),(2038,4021858624766025973828),(2039,8892344063958235553945),(2040,140203907719359),(2041,17249050736),(2042,4169432591649823129647),(2043,132504305901737),(2044,9445881516150320717996),(2045,1384500),(2046,563000534983155748),(2047,442420),(2048,71637415024765417651994760),(2049,391858252457369607),(2050,37480722203630075017469996),(2051,4612109407376003186714),(2052,51132995616845),(2053,77380144857960215047700649),(2054,1384502),(2055,10847144917140509089798),(2056,3837305613436785328133),(2057,224859053506566),(2058,633902378470275652120437309614),(2059,572024230469156911),(2060,77380144799411771899764896),(2061,76473450434700800018735264),(2062,4685981960860726591535),(2063,442408),(2064,10773137257317372592132),(2065,1153060609002799278),(2066,1315084628981489668),(2067,1315080231606091780),(2068,572025878663061566),(2069,572024227046481959),(2070,2292169807571370176393482675994628),(2071,508966138500735024),(2072,132504910110884),(2073,8265145769249046364316),(2074,626473529050466816413817733289),(2075,981896882443313287),(2076,40133852315655),(2077,574473699433001609407595872390),(2078,572019281996005467),(2079,382838957232398341),(2080,37782363340203724858834988),(2081,567488191758958631),(2082,38083487882363923601915926),(2083,2555799030065094259274660068925462),(2084,508960090381033489),(2085,77380144799400223604736153),(2086,77380144799410672119685280),(2087,77380144848956864352297136),(2088,3800421130838347161625),(2089,8560226109437797523465),(2090,11073396786),(2091,11073413173),(2092,572019281995980887),(2093,463901001746030614),(2094,941309501624598596),(2095,8117288054694178029629),(2096,1085491219885859022),(2097,132506252427473),(2098,4575067281746162917404),(2099,4575076290594685100060),(2100,3837359658831538847752),(2101,2039832),(2102,9445881522749270048990),(2103,4169401049959085973521),(2104,77379554490089514330595529),(2105,16980090932),(2106,53329065615377),(2107,633901772974222062692798636192),(2108,391843407708102681),(2109,9445818463007429484711),(2110,1153058410315129033),(2111,12684009508),(2112,42540448223629861501332011118173167641),(2113,9335115478367609528488),(2114,633901773380113488207689449640),(2115,1044959371854258309),(2116,74357498236005667501695111),(2117,8855473075661977755750),(2118,1153060609002643644),(2119,9445881522747122237628),(2120,25692699257127271980384260),(2121,5132024102214232180264296217116804),(2122,77380661434359818600505516),(2123,1153060609002537137),(2124,131951663980649),(2125,74357830277398995616235721),(2126,131952670613609),(2127,1315081331319046148),(2128,77380661308244735987122336),(2129,633901773380113484906470146216),(2130,8855193843688987762712),(2131,307043285919005528165165137964),(2132,2576014589999930154452790685089798),(2133,860244157368016937),(2134,5132024102214232180264296217116807),(2135,4169459609948582707241),(2136,270245118056177705),(2137,122608030015634),(2138,3837251556495415623687),(2139,10805813401),(2140,9445872513898600054941),(2141,119860593500357),(2142,382843355815747613),(2143,1080990367828746281),(2144,1148557009375469774),(2145,40134322102289),(2146,1130507972356915350),(2147,119860794851527),(2148,4169459613796068098093),(2149,2069028632356399463574783756935207),(2150,76473450461724046513471669),(2151,29140413915141),(2152,70125372288515545213755527),(2153,215419702678512447208275812377),(2154,574467049787519346382024679446),(2155,4464621033075992297545),(2156,1148550411634335919),(2157,126447528517671),(2158,8486258962214796730392),(2159,1080956277666685031),(2160,9371981909726180876393),(2161,4169459613797410512944),(2162,1153060608063275196),(2163,9445872513349314060476),(2164,9445854497302610878665),(2165,2576143347552481506861701180661776),(2166,3557064723),(2167,47830903496723),(2168,47830903496711),(2170,10847144912193109417993),(2171,1153060608667255003),(2172,75566055071188231870718099),(2173,5152358494113796683296500263231513),(2174,76473450461724047050178728),(2175,1139538263235207369),(2176,8560307184677793996933),(2177,2576106208444350366860598569017353),(2178,51683154124822),(2179,5192923328738372630991675618197520),(2180,69825095983126),(2181,3579060193706555678737),(2182,4169432575154531385361),(2183,1153060609002856636),(2184,1153060609606721693),(2185,1130524467246309572),(2186,77380587593334831883870397),(2187,77380661420846272550281435),(2188,3006759),(2189,9445746396616023728281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611480,get4 s2611480 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611480 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238446b861111bd 0x433447750f3a17e 0x433653a833e91df 0x1f72825c16d2095) (w 0xc946f8511d864e 0x22c40ab88969be3 0x44862a285b8a23f 0x1742b051238886)) (q (w 0x43bc87883e108aa 0x16dc73b8bb1024e 0x55c450405d8b0a 0x2a3a878c88721df) (w 0x3fc2c28aa121d6 0x293e3168a4e9543 0x42a22d0c5a111a1 0x9a40968ee3064e))) (q (q (w 0x118c72785b6a153 0x28745338dd7086e 0x278438a86511bfe 0x43ae2d0858512ea) (w 0x1b0c475899f20b9 0x3c3c63c863706b6 0xc5418c8d812146 0x1b8436f89e10ca2)) (q (w 0x199487589750e2e 0x16144ba87050e92 0x30747db499f8b42 0x3b8c8548283025a) (w 0x375c4ca4c1d84d2 0x199484b86c29b03 0x36045a487050e92 0x41762c28d818ca2)))) (q (q (q (w 0x14bc2d884371b01 0x267e2d08585133e 0x25d44f086df2105 0x10dc82e4d818ca2) (w 0x360429785850b62 0x16862d0899f0c1a 0x231a4cfc23b016d 0x43d40e545a18b42)) (q (w 0x2e64052801a9b03 0xcdc347875a8037 0x2de2347c31916f2 0x6e18c830b0036) (w 0x228282ec16b04a5 0x331615a8887198a 0x199c45981571131 0x21a2841c1ad223e))) (q (q (w 0xf42854c88502b2 0x13ec04084810682 0x168446543419386 0x12b427d888ca1d7) (w 0x2b6c10986db21a6 0x23e419b8b7906de 0x1a9c3328cc112c6 0x19144328a9305ea)) (q (w 0x27256dc61d130e 0x21c447c816b1d62 0xbd473789e8813b 0x39dc56d823f048a) (w 0x16cc29a85b7087a 0x1bdc84a4adb917a 0x425617a89629983 0xfa46608a01114a))))) (q (q (q (q (w 0x1c8456d8e190a1e 0x10f473b85b306c6 0x261c32e88650b6e 0x258c3d04adb862a) (w 0x2b6c18a88f721f6 0x317c6bc47a185ea 0x3a3a56dc57d0e26 0x1d6c3328b29097e)) (q (w 0x2b6c45e4d79832a 0x12dc5788865062a 0x229618a88a495b7 0x22ec8758adb0f41) (w 0x2b6e34783e88f43 0x16cc57885b30afa 0x14bc2ae856f096e 0xec26047a18f42))) (q (q (w 0x864369897d108a 0x1a94357828517a6 0x27444650f58b5e 0xafc878409d9746) (w 0x10dc225809d1747 0x55c0ac90f50b62 0x2764c3864510ca 0xbd404e8ba31401)) (q (w 0x381204ec30b0636 0x2742be85ad0662 0x187484a89870c8a 0x234483989870cba) (w 0x39e400d886c813b 0x15bc2b984370d1e 0x2b6c2be85b1132a 0x14bc0a984b702b2)))) (q (q (q (w 0x280200dc56f0aba 0x425400d89951982 0x27446890730632 0x6e45d90eb0f42) (w 0x13ec04ec08107a1 0x2304878842b06de 0x56425b8e7910da 0x14bc2be85b1086e)) (q (w 0x14bc2be85b10896 0xd64677875a8d1f 0x271c322868f1a76 0x54c38987390ae6) (w 0x1c4c39c85731142 0x34ec6bc88c88d1f 0x15f425b88bf059a 0x197c2d9857d18be))) (q (q (w 0x1c4c39c852f138e 0x6c45d90eb0c3a 0x43ac30e868e859b 0x6e166801b1176) (w 0x252c5ad8cd11105 0x6e00d88d0859b 0x1a3e45f82bf110d 0x335c58382e50655)) (q (w 0x3074869868e85cb 0xc6c45082130b0a 0x22ec45e8b7905ea 0x1b34679468f862a) (w 0x14d45e98285174a 0x1e862c2854521ea 0x2714841871f0e91 0xc5418d82f50b0a)))))) (q (q (q (q (q (w 0x219617a8585183a 0x22f24e3c7051851 0x1a3c18a88bb10ca 0x3a347c5a10036) (w 0x3ac441483d1206e 0xd060408d770682 0x219658386cb12a5 0x28061b784fb0959)) (q (w 0xc9482e887d1ca2 0x1ce437087050e9a 0x21f62d985b70a5e 0x2b6e44c8c311225) (w 0x22cc83a8bdd220d 0x2c3456d83af00ba 0x14bc70e873d0cbe 0x2a342d985b71206))) (q (q (w 0x161413f81ad127e 0x2b7c092405d9132 0x2b6e489806d056a 0xebc55082b51205) (w 0x23cc18f88b315b6 0x161443e889900ba 0x168400d868f1176 0x16140948c1c80bb)) (q (w 0x280482e88728253 0x3312439c7390dc2 0x21cc46481ad063e 0x1c14583874d064a) (w 0x16cc53e852f0e72 0x6c2c2805d1526 0x444c39c405d8d1e 0x21f611d8be490e7)))) (q (q (q (w 0x29f645d81291389 0x3e72439c36f10e5 0x94c43d4a7d94fa 0x1d3444b832502b6) (w 0x54c39c8705160e 0x2e7c3fc82e484a7 0x335c734821b032a 0x16c488f90831eae)) (q (w 0x6b4129852f0ae6 0xe941f442538b0a 0x6547ab43a5801e 0x94c18f90f09543) (w 0x232c53e88bb0c3a 0x174347801b0b42 0x17681b83d08037 0x94e1b784fb0681))) (q (q (w 0x2d9200dc01b118d 0x3a421a0cb07138e 0x440c09345a18cce 0x271e22491208d1f) (w 0x11522aace7d0aa9 0x16dc70e868f20ea 0x16140ab8bb11cee 0x1a3e25b8fe088ab)) (q (w 0x115660f84551131 0x151622485450b61 0x29f66068cf50241 0x55c4e38adb87c2) (w 0x1c8460f8767113e 0x2e8e2c28c4895bf 0x3d5c66b821b05c9 0x33a47588df885cb))))) (q (q (q (q (w 0x1df400d4be586de 0x19da62fc5a7183b 0x257433bc7490446 0x94c4414cc18d96) (w 0x2a8417242539232 0x16dc21e87db0fea 0x3afa3edc5b30a6a 0x1fd626084c30076)) (q (w 0x23ac09482bf11f1 0x28041648a93198b 0x94c3ed87f50902 0x2a4c228843d0ece) (w 0x14bc29a84371196 0xd9a129c5b30b6e 0x112c53f83bb00ca 0x19ec0f18ba499a3))) (q (q (w 0x215466883851fc6 0x39843ea87d70ffa 0x1a3c1294cd18896 0x33be31383d884a7) (w 0x33ce2d9853515bd 0x381c7e382910359 0x120456d888f112e 0x10f467987db0fea)) (q (w 0x115429785350896 0x94c39085b30b6e 0x160c2bf8ade8fb7 0x94e12987db0b0a) (w 0x317c16bc2d70b6d 0x2b6e1648cc48fb7 0x2b7e31380df1161 0xdbc27d83cf096a)))) (q (q (q (w 0xad447c4adb95b6 0x244444781ad01fe 0x5c45dd83d2998b 0x2eee1b78fc70c4e) (w 0x33d40d18061039d 0x33145dd889701fe 0xe443e8880f15b6 0x232c58386a11bc6)) (q (w 0x88c1be803b0fb6 0x2e7473484c10986 0x312470c84890e1a 0x16dc29784371382) (w 0x94c1b187210b66 0x169c00d88bb18be 0x68e2d3801b0d1e 0x12d2129c68f1ced))) (q (q (w 0x94c0d1468f81be 0x2f920d1c5a70036 0xdbc2ea85dd0e62 0x94e3068ce12116) (w 0x429415a8c3b1205 0x1df48458253035a 0x183430e8617183e 0x6c39088bb0346)) (q (w 0xa144f341a38b4e 0xdfc2608b8d0da6 0x151429a814519a2 0x94e22585b10a5e) (w 0x3f8c0328ac110ad 0x33441ad83f71726 0x120424484bd0966 0x14bc5c6838506fe))))))) (q (q (q (q (q (q (w 0x1eda25ec44b0b62 0x9a40ae86d5104a 0x2a608d80a91f86 0x2d643228b1d03a1) (w 0x2d6c44182cd00d6 0x2e4c0e38286859b 0x334432283f30d5e 0x1b3438285150e76)) (q (w 0x175425e82cd0152 0x23dc1bf8385128a 0xc6c06f82c9171a 0xd8c39082531172) (w 0x2a622585b10a5e 0x22f2129c1450f41 0x94c7ce40e381c6 0x94e22585b10e42))) (q (q (w 0x1943c887b902b9 0xfcc5798b930ff6 0xb36244848b0aaa 0x1e5c0328245039d) (w 0x44340ae44bd8f1a 0xa7419384bd0f6e 0xb8436a44bd9dc6 0x1ed441287f10656)) (q (w 0xb8608d815d0f6e 0x178c2f285d50c85 0x7441ad864502e2 0x91c0358b590d5e) (w 0xa247ce4515875e 0x5743db87971f82 0x2e4c3378245038e 0xfdc1f986a50d5e)))) (q (q (q (w 0x112c2d884210aaa 0x1a8639083630236 0x39a411184bd05c1 0x1454350870d173a) (w 0xb3426084c3070e 0x2a4210886504a6 0x1c847f9844b0b62 0x46c0d186ff06c6)) (q (w 0x6c3be87671176 0x12dc3b38af10b4e 0xef2054c5a70036 0x254c1c2848119f6) (w 0xb862408cf084a7 0x6b415a8bc51206 0x1b42b98253127e 0x115444c85851166))) (q (q (w 0x142c39088e1183e 0xebc25b86ff0152 0x94e2d3801b0efa 0xad45e282e111a9) (w 0x373445188df035a 0x12dc4448ae902ae 0x11560ab888685c3 0x17f44a280e90359)) (q (w 0x12dc44f88b91b9a 0x112c2d8852f0b4e 0xb345a884ac897b 0xb36297844b0902) (w 0x12d430085d91a71 0x3a433286db0dc2 0x17540d68bcb178a 0x1a8644288970636))))) (q (q (q (q (w 0x190c47a80e91b49 0x3a47bb47a19162 0xd6c25687a1035a 0x1a8479485fd01fe) (w 0xb3426084c306fa 0x14bc25e842110ca 0x1df41b187210b62 0x6c3b382e10896)) (q (w 0x169c25b86ff0a16 0x12fc09142cd875e 0x161444f806d1502 0x94c1708455059a) (w 0x142c0d1801b0ece 0x169c25b86ff0152 0x3fcc00d40a9875e 0x11741f442538b4e))) (q (q (w 0xa12170c469059b 0x1f9c11188bd132e 0x39744ae8749169a 0x1b4c36584810912) (w 0x12f627d836f0a8a 0x25547348e0b05c9 0x23222fec6671542 0x28046748da50c4e)) (q (w 0x21b2350c36f1d62 0x14bc2d88437013a 0x13041be85fd0d42 0x23041b784fb097a) (w 0x22ec12985451382 0x5642d3801b0152 0x6c25b8fe10346 0x15cc347409d8b4e)))) (q (q (q (w 0x246445c836f09f6 0x4a415f88a682b3 0xdbc25a80df01ba 0x1b2c58340dd89f6) (w 0x189c1be88b11496 0x20422e83d907a2 0x3742b98c4f132a 0x13ec1b783630e42)) (q (w 0x12d456f8da48103 0x199c7588a0119d2 0x91c2d886ad0a5e 0xdbc27d808108a2) (w 0x56445d82531182 0x169c00d8767013a 0x2740ac85850152 0x2a42d3801b0ece))) (q (q (w 0x27637285e28103 0x161458386cb0bf9 0x3742248bca81bb 0x2f12094c5850cce) (w 0x244426181ad0902 0xc6c2c28129198a 0x2464489850b0ae6 0x1bfc25b88d71152)) (q (w 0x169c00d877d0ece 0x169c4e0801a82b3 0x142e0d688c8897b 0x12cc2408a830985) (w 0x221c28580e9056a 0x22ec450831b0252 0x56412984bd06de 0x68c04080a908aa)))))) (q (q (q (q (q (w 0x175431385dc8253 0x228c22480dd223e 0x14bc2b987310b62 0x94c1b784bd0252) (w 0x6c054845502b2 0x2bc40d180810b4e 0x169c00d84b70ece 0x6c3be909c8103)) (q (w 0x435200dc0810b4e 0x3aba040c37d097e 0x188446040a986de 0x4a6168801a81bb) (w 0x2e7a0acc14512c5 0x68e2db85b30a6a 0x13ec041863d07b1 0x541b3425386de))) (q (q (w 0x182a22ac3bf0776 0x33b445044bd8dbe 0x4a44b788868a17 0x221c0ab850a8a6b) (w 0x38e229ac1290a6a 0xf41c28e7b00c6 0x4a609488868a8b 0x17c466091190341)) (q (w 0x6ec46889bd082e 0x131c01e84c30036 0x20343e845fd81fe 0x397458381a10722) (w 0x1b2c2a285fd11a2 0x131c261821b007a 0x6ec6ea8db91dc6 0x4a407f85350036)))) (q (q (q (w 0x4a629a84b715e2 0xe4631e836f07a5 0x14d636784b90be5 0x2832094c129117d) (w 0xaf400d45458c7a 0x20a41f4401b8252 0x17f630d89188253 0x1a86481861b11f1)) (q (w 0x2262398c61b1181 0x23023d0c8970c1e 0x43fc4e147db8c2a 0x20a41ea842307d2) (w 0xdbc27d808304a6 0x17f62fe894a8ff7 0x22ca398c7311195 0x1e8242bc8a90c36))) (q (q (w 0x1e863068dd30ff6 0x23864a286151231 0x23ae478861511d5 0x1b9c36c81d30565) (w 0x1b7c83f873a9383 0x445450e8f0e9387 0x1b7c3bd8d070632 0x194466186e10e2a)) (q (w 0x341c18a8c1d0aca 0x279e60e86510ef6 0x1a3a531c38514c5 0x6c463468f89f6) (w 0x421432290d695b7 0x2b7e2e585d1086e 0x254c1ad84811b5d 0x172421b857d0776))))) (q (q (q (q (w 0x15940b684f70b9e 0x365c7cc4ae9870a 0x38dc4d28ade95e7 0x2a6443286670afa) (w 0x6c37f8ae91132 0x43da56fcaf30aca 0x362435283e90c8a 0x446c27b85cf086e)) (q (w 0x244c447866702da 0x15946708adf1232 0x404c6fc4adf95e6 0x17e42e8819707c2) (w 0xd6c1f684211c6e 0xe145318e311856 0x2f7a58ec6671cd2 0xb940c8870f048a))) (q (q (w 0xb967ab8b070682 0x2a644658b1d1181 0x1bfc5798adf0236 0x279c32188c919c2) (w 0x1dfc45d8adb0dfe 0x5bc1ac434195b6 0x1d2c11d8b6b064a 0x26ae4d5866716ca)) (q (w 0x298c1ad82910bc1 0x87254cc31521ca 0x1d2c5b9832502de 0x2a6448c866716ca) (w 0x176c46588bb1356 0x26a437f86430e42 0xc5468386450e0a 0x15946be86e1133a)))) (q (q (q (w 0x279c6708adb0682 0x38ac15a8900843b 0x87446f8911112e 0x15946be86e1133a) (w 0x2b6c3bf834115b6 0xd060708da4843b 0x2e2246fc0df095d 0x1141e7499d86b6)) (q (w 0x446c1f449a987b2 0x2a8417249ab913e 0x1a9421b85c50afa 0x2bcc4d582e58cce) (w 0x437c39a86450cba 0x1b84279836f1052 0x1dfc4658565143e 0x36c46b583e89357))) (q (q (w 0x1974279836f1052 0x159450f86e10e6a 0x2a6417290809533 0x437c39a86451196) (w 0x159450f86e109e6 0x22ec56d877f1356 0x876464821d13ce 0xb964bd87451fb1)) (q (w 0x131a3a2cbb916b9 0x38f24bdc0fd071a 0xe3457f49ab8916 0x20c4463438d81fa) (w 0x365c3a049e796ce 0x1d04168889e8e83 0x6c7ef89e715b6 0x2a6631e87fa93cf)))))))) (q (q (q (q (q (q (q (w 0x17e24f3c9e70439 0x20c256fcaff053a 0x199c56f48318efa 0x2a6446083851196) (w 0x279c443821d1062 0x1dfc5744af395b6 0x6ec57989b695d3 0x2ba44894af3843a)) (q (w 0x1b2471b88c095d3 0x2a6457486670e96 0x2bcc443821d1062 0x22524f3c9e715b6) (w 0x1854418890f0ff6 0x6c4f3860d0f42 0x1b942a247a1843a 0x20c43a04545943e))) (q (q (w 0x234400d8fdf0e83 0x1d1c57f47fb95b6 0xe1407f8eb512d2 0x111403183be93cf) (w 0x67c3e587d70f1a 0x17e4364874b0436 0x10841c68e691c6e 0x1fec4f388cb0cce)) (q (w 0x20c40dd83851c62 0x6042a2419f95b6 0x1d0448c838d9ef6 0x159408d801b1fbe) (w 0x20c4465454584fe 0x17bc29a82e48e83 0x1d043338adf137a 0x3fc1348eb50546)))) (q (q (q (w 0x403456d819f0a8a 0x67e10e87a11ff6 0x67c6e982c70719 0x2b6c41885650236) (w 0xf620cfc21d0f42 0x5fc45e41dd83ba 0xb960cf88c8843b 0x1d721c6c2471f01)) (q (w 0x6c0694535952e 0xc542ed401b85ca 0x1dfc56d801b0aca 0xde42f140d395b6) (w 0x197c1d281f08a8b 0x1b5c38b87150cba 0x175418a8d7d0e7a 0x34c06c80eb0efe))) (q (q (w 0xb9456d801b0aca 0x34e0c385448037 0x8cc2ff842d0d25 0x1d6c37090c509ba) (w 0x134a075c6f70eb2 0x1802172c59909ce 0x1c6438d8c5714e6 0x19f46638ed70dbe)) (q (w 0x1eaa1d2c33b0ee2 0x185c2f94545817e 0x123c26f84d28bb7 0x1d0631b8c8a8bff) (w 0x13743d0c0f50245 0x19fe33f8b7c8ff7 0x3452418c7871a9d 0x322c00749e782d2))))) (q (q (q (q (w 0x28e651c849e94e7 0x2a662978a9785ea 0xf8c23386971d05 0x6347964adb83d6) (w 0x12d41a084ac95d3 0x2bce1fa864c8683 0x2bfe65684111b89 0x6ca58ecb9b0545)) (q (w 0x2d46301860100a2 0x1ce25acc7651921 0xd8c4624b5b8e2a 0x2df62ac8e0c96cf) (w 0x1c545c6c34f0e71 0xefa5dcc5590b92 0x3c6a5ddc12518fa 0xa14019806304d2))) (q (q (w 0x230a5e2c121024e 0x19c6fe4bcb8036 0x226433390d697bf 0x2f96447889f112e) (w 0x4e260ec0510565 0x313e38a8c499ace 0x30ce5868c3303e1 0x33426e83ab1ce6)) (q (w 0x313c00680c9026e 0x35ec2ac83e702d2 0x139c24a87150dfa 0x313e3bf85931772) (w 0x4dc0668c330755 0x3062066c3e7001a 0x2c34066813905d6 0x1c5437e84cf1ce6)))) (q (q (q (w 0x1dfc6bd8bb909ce 0x3122066c5930ab2 0x1c5406684dd0222 0x156424a86fd1af6) (w 0x1c5469a877f0b26 0x33662785590efe 0x207a09bc3631795 0x33446241398b2a)) (q (w 0xbae16088cc819b 0x2332066c0cd026e 0x10ac75944cf89ea 0x230c00d82ea9833) (w 0x31261ca84d29867 0x11e2627c5972035 0x102c39e8b890632 0x1dfc232836b0cba))) (q (q (w 0x272e2cb89ca88f3 0x3bb462d85971b0d 0x334462848f09be 0x30ce61988c30efe) (w 0x315e21183fd07d1 0x30ca62dc42d0d85 0x139c6244c5f96ce 0x2fc40e74c498b2e)) (q (w 0x324c74a8a729987 0x165c2738459072a 0x197406683e89927 0x8c04c4cc59ea2) (w 0x32dc011c14f029a 0x172c230842309ba 0x1b8438b8cc50b2e 0x5a439c865d0cbe)))))) (q (q (q (q (q (w 0x3343bf831b1ea2 0x21b204ccc5f0dfa 0x1c5e5f281211d32 0x3d438b82ad0c15) (w 0x1ce432286e109ba 0xab637e873d21ca 0x26c62ea89b10c15 0x369426e80f50e2d)) (q (w 0xa241ad8171005e 0x190c8518645172a 0xc2c18c809b1362 0x108c04482ad05ea) (w 0x172c21b8461084e 0x368c37e877f189e 0x126c04582eb0582 0x30cc15e82b50132))) (q (q (w 0x22662f859707c6 0x3d43708c290e2d 0x117c21184d509a6 0x22e2cb84370b86) (w 0x22645b58b751601 0x375c6d4409b913e 0x222444b809b0ca2 0x235a04dcc1b0efe)) (q (w 0x49c156c86f1486 0x1dfc045809b0b87 0x1452045c16f02a6 0x223c434889916ea) (w 0x43f467085c31112 0x2240a9816f0116 0x317c1608da30dfa 0xaf415a809905d6)))) (q (q (q (w 0x2e540b8899c8113 0x197439e82f50512 0x3343bf808907d2 0x22615a88bd1866) (w 0x48c0e780390f55 0x2302045c23b052a 0xd64045809980da 0x1b4c243828505ea)) (q (w 0x22e5368177093e 0xa143e182fd02f1 0xd743698485102a 0x29b4251849f06c2) (w 0x228c46b809b881a 0x264091471787d2 0x197c5bd88c88133 0xa543d58b0d1812))) (q (q (w 0x127c61b835b0d9e 0x29b40b881770946 0x1dfc38b808b0132 0x15b42b4852f019a) (w 0x30cc1b182bd0112 0x23bc60d408b9f5e 0x225a38bc77f19c2 0x86444c85f511de)) (q (w 0x265c0c781cf047e 0x2e4414287e700b6 0xd7436986cf090a 0x29b40bb84a3093e) (w 0x223c1f48885081a 0x126c38b877f1112 0x54c0b785c2831f 0x3ebc38b818f0116))))) (q (q (q (q (w 0x22429785690ada 0xbac15e849b019a 0x15a423c40899866 0x31242978f088117) (w 0x22c1f484e71396 0xaf4066877f056a 0x30cc0448c5f0dfa 0x139c2cb8cba8113)) (q (w 0x22615f80888117 0x1be426986e50c15 0x63e37a8cd8819b 0xbae45d905b1191) (w 0x11e63338247135d 0x240446a88711206 0xbae17589051212 0x234c47985a111e1))) (q (q (w 0x43cc17588e911ee 0xb540448f89166e 0x431c26a80f5086e 0x15640b6877f0b9a) (w 0x1a4a175c4eb0ad2 0xcf41a18427189a 0x1dfc5da818f066e 0x5b43bf85cd05d6)) (q (w 0x165c7c4418f89d6 0x4434481418f831e 0xbae47c88d510e2 0x18341758a8b1179) (w 0x4340668c870316 0x135421386e501ea 0x165c1d085cd09a6 0x63c37c8f89166e)))) (q (q (q (w 0x13ac0b680890efe 0xff41fc8b88831f 0x9a4141817107d2 0x90c39e428385ea) (w 0x3a6c3bf8e170506 0x5b427585c90b26 0x145448142438efe 0x2354438846b0c42)) (q (w 0x90c1f4890511f2 0x10dc70b82d50112 0x13ac2e485931d36 0x63c45e877f02da) (w 0x3a6c1f4846d031f 0x13ac2e485931c2e 0x3e22121c77f02da 0xbdc4b5428388c2))) (q (q (w 0xd0e2cb83e885d7 0x1dfc275816d0b9a 0x63a2e1c5590ad2 0x90c2e182430506) (w 0x90e2cb8d42831f 0x2ee20c7c2c9031d 0xb440c742838b26 0x13ac1419076831f)) (q (w 0x1dfc0b6818f0116 0xb2614183e8831f 0xb922e1cb310116 0x258c44542e58dea) (w 0x2e54474460b8242 0x1594044860b11f6 0x176439b831505ea 0x3d41e883d706b6))))))) (q (q (q (q (q (q (w 0x8c40a98d691cca 0xfa44e5808b0b2e 0x63c641800f1ba2 0xc563bf84e70506) (w 0x139c23280411add 0x1b5c5d0460b873a 0x182c32e87350e2f 0x139c3bf8569073a)) (q (w 0x8c218ac315001e 0x452305c08b1536 0xc0c5f1486f8012 0x136429285a291a7) (w 0x19b43a7452589aa 0xe846de48d78b0e 0x2bdc3ad48e98d12 0x1302477c76f1c26))) (q (q (w 0x3d92478cb33148e 0x115a479c6f50b32 0x42c247bce1300a2 0x18bc81a499d85fe) (w 0x291e0fd81ca9363 0x2e4254dc53307c1 0x128c24f8033002a 0x27c257bc121024e)) (q (w 0xd8c47d49f181d2 0x113c28a4b3191fa 0x1f7c429864e96eb 0x2e2631285e096f7) (w 0x45a5d0cefb0d49 0x16244a941178186 0x6c48e4bb58912 0x167c5db4bb986c6)))) (q (q (q (w 0x30a631a8d3097cb 0x2e444048fbf0f2d 0x9bc3cb4c33871e 0x19e460488550546) (w 0x3bc233cc08d1866 0xa9414f8037017a 0x65471a8f591da2 0x30de3288ce29867)) (q (w 0x171a626c4eb0b99 0x14442604c4f8ace 0xfcc1f74c5f8912 0x26864d0858c87df) (w 0x35b265dc7131c21 0x10d46fa4cc58ad6 0x127a668c6f5085e 0xeac26e4cd9890e))) (q (q (w 0x33b621183aa99d3 0x127a597c563165d 0x1b243a44ab5956a 0x3132678c5f5082a) (w 0x922626c7730b32 0xc9c6234bf797ee 0xd74323895a99e7 0x16cc2978cfc92b7)) (q (w 0x17d464f85f299f7 0x1b343918284993f 0x34562b384b48e47 0x1722698c5991689) (w 0x297269ac5930aae 0x159c4f84d398c8a 0x102482f872893e3 0x191c3934d3b8c8a))))) (q (q (q (q (w 0x256e2a4895a9a87 0x1a526b3c4df0961 0x35b630386010466 0x35be40a880b193d) (w 0x12b2550c6131541 0x14fc2d84d7989be 0x1bbc3188c869af7 0x36261808a149afb)) (q (w 0x35cc7a4821b1cd9 0x3cbc2604d978bf2 0x15fc2d84da38912 0x345627b8d149b5f) (w 0x35426d8c5971aa1 0x5b44d64dbd8b26 0x371636584c4935b 0x12726e6c61f128d))) (q (q (w 0x28bc5244dd78906 0x378e00f83d2945f 0x177410583fd0312 0x19b45994df99492) (w 0xc0c3944e059ec2 0x3b52705c7df1d9a 0x12c223bc78708ee 0x14fc4a84e0d81c2)) (q (w 0x38662a185b89c23 0xe8433f4e1d8886 0x38863c18e208cff 0x38e6510836f1b49) (w 0x431a71ec1eb0d29 0x17242e685570ac6 0x147c2158a1c9ca3 0x1be42478c9509b2)))) (q (q (q (w 0x10b421884d489b3 0x319e0368c669ce7 0x39f62be806d1775 0x2c3a757d089190d) (w 0x4132587c6f90742 0x34d41f44ed58ac6 0x2b4a69acb371daa 0xc944c24ad380b2)) (q (w 0x21662ea88589daf 0x32606180c90291 0x4f2778c3010511 0x124c64645238a46) (w 0x3c3e17c8ae8991b 0x3c6e1cf807307a5 0x1cb275fc4151d7d 0x3be2396c3030c92))) (q (q (w 0x13cc2e34f2d8c42 0x3d96429864c9ea3 0xd9a7bbd0450541 0x10ec7b74f7b87da) (w 0x3e062c98d9e9edf 0x3e6622f87810b89 0x3e2a5c4c5d51711 0xdc47064fbf8736)) (q (w 0x3f0e2af84ae9c1b 0x3d4268ac0df1a29 0x3642574f518ace 0x7d41444fd98926) (w 0xa44f54fdf83ee 0x1f467783ac93d7 0x1dbc6094cef8012 0x14fc30485b89fc3)))))) (q (q (q (q (q (w 0x3fce32d904e9fc7 0x404e1f183e70af1 0x37aa6c2c63b1b09 0x2d04263501b8186) (w 0x4ba5a0c0ff1c12 0x8dc053503581b6 0x40de3369040846f 0x40f268bc06d1a2d)) (q (w 0x202440587d718e6 0x383c6078d6ea07b 0x35be00480ec981f 0x299e26d85d914cd) (w 0x34d2826c4e90a05 0x95434b4d3589be 0x2c6c1ac504f8d7a 0x417e1378ae8a0bb))) (q (q (w 0x3b6a7becf7d0b9d 0xca41824edb848e 0x413c3635077864e 0x187c12286aea09f) (w 0x42063328b32a0ff 0x3322826c7852099 0x30cc33c4cc988ce 0x30ce31b8cc88cf3)) (q (w 0xcd637e83351595 0x2b2e12a8b79212d 0x31426b85270dd5 0x32c37540c58186) (w 0x12bc258852109b2 0x175437c848f018a 0x32e37c867e818b 0x31226cc65316a5)))) (q (q (q (w 0x362c1d540c58016 0x10d411b45279086 0x18c02c8790846f 0x123c27284d28cff) (w 0x332637e8cca8dd7 0xea670988f70751 0x349a665c6f718c9 0xd440a44d8b8ee2)) (q (w 0x108c4b9896486a3 0x123c2695083884e 0x2d4a842c6f109c6 0x302465450898caa) (w 0x1df45bc908c9953 0x2b2e3be8acaa12f 0x41b24c1c6f51305 0x260a836c7670dea))) (q (q (w 0x2f244ca509d8ece 0x17ca851c48f19fa 0x120436784d306fa 0x189c1198606a14b) (w 0x1a5437c839b0baa 0x16645ac46918d22 0x2ece5d98c0e96b3 0x2ffa607c3e31b65)) (q (w 0x19041314bff8dea 0x994745426388ea 0x1a0c2cf8bfe9b67 0x32e31180ca97ff) (w 0xeea33bc6770e99 0x161c21c8749082e 0xf0401b83929d17 0x10e42d850b18776))))) (q (q (q (q (w 0x200459950c58b0e 0x255c51682db0e4e 0x1bd463248018e0e 0x34be1d38d2ea1a7) (w 0x435624980d71c0d 0xe4603b83990721 0x135a872c1610af1 0x39c4bf50eb8df2)) (q (w 0x354c51d8d46a1e3 0x354e2b183e89477 0x43ce2d981571001 0x2ccc1118fc10655) (w 0x1f9c3fb87070e9a 0x35be0068d6ea1eb 0x43de1df8f7b0779 0x323a87dc59d14c9))) (q (q (w 0x1dc461050fd8e32 0x25e600589789843 0x290264cc7631931 0x1c4c3ac820d046a) (w 0xac51d8c74841b 0x83211ac48f09c6 0x2c5461c50ff8ec6 0x18a452d510386e2)) (q (w 0x10141bd4a5b8baa 0x103c57f4405804e 0x1224245831c881f 0x2bfe00989de863b) (w 0x36dc2055107824e 0xab615681229b6f 0x7f45798ca11ef5 0xe7c7d54ca18032)))) (q (q (q (w 0x2a1c56b439f8df6 0x1b431083bc950f 0x297e24a8a5e95af 0x1cea7d5c08d1189) (w 0x60c6ec510d8ade 0x22441b188929bb3 0x23641b188daa227 0x44565b388c291b3)) (q (w 0x2ad288cce4f118d 0x214c5794ab58a7e 0x448650e85dca23f 0x449648b8a3f1151) (w 0x33844718dcd1229 0x373604688c299c3 0x35ba205c0250815 0x124425884ad0abe))) (q (q (w 0x121429b9006a24f 0x42261b79088a00f 0xae639582db0571 0x30da121c16f0485) (w 0x38b63288b531c5a 0x22f2690c1671a41 0x1bd469849f193e2 0xa8480782a29a63)) (q (w 0x29741af8feca253 0x2c8c3ee83ef0eba 0x3b0c7d2435f8ce6 0x16241af84bb04de) (w 0xe144ab8bab0e8a 0x12241af44bb964a 0xc9c3a38ee312a6 0xd7e1c28b250976))))))))) (q (q (q (q (q (q (q (q (w 0xfbc52e83f11bdd 0x1d161118b328977 0x437c8454def92ae 0x67e2f3819e9d87) (w 0x41c2575c1ed15d5 0x1e1c8254fa58ac6 0x1dde3bb90e69fdb 0x4e2626c16d1899)) (q (w 0x139c4e541398e32 0x10ce2198cd09397 0x361224ac4951b79 0x139c7df4cd189f2) (w 0x359e2478d669b0b 0x42326dec59f2105 0x1df48114fbf8efa 0xe9637b83a4a047))) (q (q (w 0x298a4d8c6d71361 0x185c5944a638c32 0x319e30c8c66a097 0xab2477c8f711dd) (w 0x184c2d042ad8236 0x192e30f864a8b43 0x14525bac1bb16e9 0x8ac05345158c3e)) (q (w 0x250a115c0b90166 0x3f8230fc9170c2a 0x1854480507188e2 0x4264046508391f2) (w 0x42363078942a117 0xfcc0918e4b15b1 0x42664ff8483093e 0x86c5f184151b81)))) (q (q (q (w 0x3bd417f83f315b2 0x4047238bab1dc6 0x154c3228963093e 0x37840b8835b0bca) (w 0x26dc13489df13fe 0x120c1b1889d1116 0x42622a9c08d0c1a 0x295c445c0031506)) (q (w 0x27fc24f83f3075e 0x10544ac4bab8906 0xd944028cf515b2 0x241c29b8bab1116) (w 0x27fc24f83f31f1a 0xaf42a9848306c6 0xebc84581bb058e 0x42344a442c78f26))) (q (q (w 0x1e4e1b188ce8aa7 0x1b52445cfed058d 0x2b6419280f5172e 0x2e5e241870716fe) (w 0x1c1c5cb8f4d1d81 0x120c260858b1cd2 0x3fb632a8d089757 0x2eae1b18bab119d)) (q (w 0x102e329840b2061 0x3e8e3c3816d1f45 0x169c3c384730b95 0x15f424f852f0a9a) (w 0x3bd43228b52a117 0x120c7b685e70fea 0x422e241908a9deb 0x1fd477a8537159d))))) (q (q (q (q (w 0x1c1c7a68f6d2116 0xb1c23883af0906 0x2b3e1b188cf0bce 0x171a77ac36b09b1) (w 0x1fd22e3c50113fa 0x169c2e349fda116 0x120c29b849e8b8f 0xfa469288d0a11b)) (q (w 0x2b3c2ea808d0c1a 0x180c1138b50a133 0x3bd484c50df8d82 0x1c6488b5099858e) (w 0x426446890e78ede 0x127a567cacf058e 0x2b6420a8e430a92 0x254424185a71b8e))) (q (q (w 0x227c48480ff06c6 0x426630b88c89b8f 0x23444591179176 0x22fa445cacf110e) (w 0x222e445912b9f1a 0x4e2418c55b1061 0x15342e3512d8ede 0x3db44fe45c78a5e)) (q (w 0x120c4a287071e9a 0x2b3c1638471075e 0x11c484549fd8a1e 0x17a4599512f858e) (w 0x120c046912f0bd3 0xd8c46788d113fa 0x222e163888b225a 0xb1c3b7908d1b8d)))) (q (q (q (w 0x3e3448449fd8f26 0x44b66c983e89b8f 0x1834619888b1b8e 0x227a6e3c2c7011a) (w 0x18346198dc7225a 0x27f444582c7011a 0x22224fec2c704c2 0x23564fe88d51f1a)) (q (w 0x98484590812015 0x44ac44484710f0e 0x23563c982c711aa 0x185c44b8f8d1201) (w 0x2356567808d11aa 0xfa24fecacf1191 0x342434182012062 0x3fe4238865514ea))) (q (q (w 0x30cc1f44dc78c1a 0x235415e88e6a103 0x239e04689fd0c2e 0x218481881d91865) (w 0xb1c47388bb1b8e 0x27f430b88d51116 0x7661638787011a 0x3db484585e90fe9)) (q (w 0x764383908d1e9a 0x11c41d78483011a 0x2dba0ecc793058e 0xdac24e83e90a5e) (w 0x219c7de90e106b6 0x120c26085e906fa 0x1e4c4458acf058e 0x140604681d90a02)))))) (q (q (q (q (q (w 0x1e4c16384710b8d 0x22ea2e3c57d03b2 0x171c24e835b1fde 0x76416384830a02) (w 0x7664fe808d0c2e 0x1b7c53b82270c05 0x418c53a42c78de6 0x1dbc306867d21ce)) (q (w 0x26441578758893b 0x1c642ca81e10372 0xdec00483e90042 0x5f4363845f08d6) (w 0x306c12c86551fee 0x1dbc30681eb093a 0xabe33e88ee8373 0xcfc15787db1191))) (q (q (w 0x2340ec81b9096e 0x1f6c04642af8936 0x166c1d488c903b2 0x29da24ec1d9096e) (w 0x19f4693875b21b2 0x2c1445045018ede 0x5fc4ef88ea8b8f 0xcdc3ad45e982e2)) (q (w 0x126c0dc849d0ede 0x22c23edc08d03b2 0x233a430c8a90c2a 0x21842418363160a) (w 0x6e419b4867811a 0x222e04681d90936 0xabc84185e91835 0x127424d81b90a02)))) (q (q (q (w 0x329a46ac08d03b2 0xdec01086b30012 0x1b6446a8cdb0bbe 0x1dbc306888b1702) (w 0x12742808c1b055e 0x764046849b0372 0x219a010c7db0d0a 0x172c2e2850902c6)) (q (w 0x1dbc23584b70dfe 0x6e424e85010042 0x58e0ec808d0936 0x58c20085e90bc9) (w 0x306c84180210ca6 0x6e4157849d0a02 0x764046860d0936 0x245c30d89488043))) (q (q (w 0x6e63b98d4e82c7 0x232a157c1d91181 0x234157861b0042 0xabe76086d48043) (w 0x17544f9817f155d 0x1406398808c893b 0x1bec1be8665172d 0x27fa284cdc909fa)) (q (w 0x162428488f91d5a 0x183424188f11eda 0x1e4c13686d1011a 0x2eaa284c1ab0062) (w 0x13f437d837d0cca 0x1f9a2f4c5e71b92 0x3a9447886b38b12 0x1c1c7a686d5104e))))) (q (q (q (q (w 0x14242f488f9120e 0x18342418363154a 0x14260d585e7011a 0x209c4788f6d0d65) (w 0x120c3838f4d0daa 0x1e4c2f3808d0c1a 0x8428482690356 0x22f401088d103b2)) (q (w 0x234306849b093a 0x2320d5c00903b2 0x6ac45d81d901ba 0xabc05e8eac8357) (w 0x127c1d9853715b2 0x2347a6848313fe 0x12dc10288be8767 0x6ac0ec808d0c1a))) (q (q (w 0x23431088bb0baa 0x76446084832006 0x3db438383b28357 0x6ae0d585e70906) (w 0x23040d5802111a1 0x23241b188cf03b2 0x764460808d0c2a 0x3bf40fe8a448043)) (q (w 0x154452e41ab85fe 0xf843838ecd1c16 0x1caa0ecc7d5105a 0x399c85d42058a7e) (w 0x3d021d9cd850196 0x1a4c755449d8886 0x33a2284c1ed03de 0x17a637e800d0222)))) (q (q (q (w 0x14aa359cc050395 0x2c8c111869d0826 0x1f6e4ab8b330b62 0x20b631383730bc1) (w 0xa82433c10d001d 0x26e2445c2dd05b6 0x235637c85d50c4e 0x1df43288b871691)) (q (w 0x1bd42cc8d5091cf 0x23be3bd8d0691d7 0x437a478c0d71ae9 0x18040c3817f0786) (w 0x2d4c67185d50df2 0x18d46aa417f8c46 0x2a8c75f84c28787 0x6c48f499181fe))) (q (q (w 0x1bf448049b986c6 0x27f668889a093e7 0x35a426984650755 0x1b8436b83e30b8a) (w 0x27fe20a8f6a88cb 0x2a9620984111665 0xf82557c1131b55 0x67c45b4acf8fde)) (q (w 0x88c2fc419f9156 0x36f42e64ad98436 0x17241fd85cc96df 0x2eae2038ce4972f) (w 0x40d2602c68b14ed 0xde46b34c1b80fa 0x259e0ca8966994f 0x155c50f4ce38c2e))))))) (q (q (q (q (q (q (w 0x56c4404ce98922 0x29ec7f88b8a9a0f 0x6d253dc2610ee2 0x304a5c5cccd21a2) (w 0x157c7034c138ee2 0x3f1c1b78df8999b 0x40042ee4d4f8baa 0x3a9c0d14d5586d6)) (q (w 0x35d63118b509acf 0x127c24284871d59 0x125c5b14d858946 0xfa26d5c4eb0216) (w 0x150c3934a119422 0x37262b98c3e9b8f 0x3ce4cd80f32065 0xf846e087ad020d))) (q (q (w 0x266e3698485090e 0x15fc1f08b9f1c31 0x20026fccf310b06 0x25b42d98a2d0282) (w 0x37ba0a0c5850a66 0xee40e7496d8b0a 0x19ac0c885f49c17 0x30be1bf8c2e9c33)) (q (w 0x3a9607a848109ad 0x1b946d2801f1419 0x3afe3688bc09d4f 0x447a6ebc53f1bad) (w 0x10e42db4ec18fbe 0x1a4c53b875e9e63 0x1c1c15c8a5c9e83 0x3d363108c2a8573)))) (q (q (q (w 0xfa27b5c7730271 0x19f4873876f10be 0x7c453b879a90bf 0x43fc5ff89948f37) (w 0x3fbe2088e429f7b 0x150c2d883f10e4d 0x400e2498e06a003 0x40ce221835d1e51)) (q (w 0x1b3c1518c7d0bed 0x41a81ac6d30902 0x41fa831c6d3090e 0x189c6a7508b8c92) (w 0x42362c08ecc9a9f 0x40e285dc0630781 0x43466c2903981f6 0x43f27c3c6651f0d))) (q (q (w 0x7e45fb50d987ce 0x38220fcc6a50d5a 0x12825fbc0ff1da6 0x10bc7854ed39722) (w 0xbf42098dc0885f 0xfb44b1895d0e92 0x298425186cb090a 0xf5217ec5410b62)) (q (w 0x26ce31e89b318ae 0x2cd2359c18d0d65 0x166c80c4b358b36 0x19f42ea8d748b37) (w 0x16544d64c578de6 0x2df41f44d758aae 0x3c2e6b8892a96fb 0x2a9a6ddc4711b75))))) (q (q (q (q (w 0x6c4674aa787e6 0x12546d883e8a033 0x17543118cde9b63 0xc4412d835899bf) (w 0x1bcc38c8758a1bf 0x9bc19382e6a1c3 0x150449242e78e1e 0x28163bd8a04a1fb)) (q (w 0x2aaa87fcaa713d1 0x1d2c20d89e9202e 0x39746e0511f92ae 0x440c1ea495d92ba) (w 0x2cb65968b06a257 0x417a896c10d1a5d 0x3db43fa505f84e2 0x167486c47f58b0a))) (q (q (w 0x1cfc578874ea25f 0x3fc43635131864a 0x3fc6132847506b2 0x1e0c7f8907510ed) (w 0x3fc616988db0c7e 0xb3a899caf30945 0x24ac0ca8e93163a 0x24cc38387990baa)) (q (w 0xbe40b881771fe2 0x258c4ef899d05ea 0xb4c46d853f0c7e 0x1e665668ae304d2) (w 0x1e64571cb67119d 0xa461447999186 0x18fc1b78a21141a 0x1b6436d8b1d89f2)))) (q (q (q (w 0x1e0c13f879921d2 0x1e6616588cb05a6 0x1e6437884ed1c41 0xfa23ccc8c11196) (w 0x2e6c6394c298e32 0x38863788e209fe3 0x1e6616a8799110d 0x283c65e80451b4d)) (q (w 0x18fc7a98cd108e2 0x13fe68684ff08e2 0x34342be89591185 0x23143c184ff01fe) (w 0x221c57288c70786 0x230416a88cb0f32 0x1e661a78fbe89ff 0x43a44accacd1185))) (q (q (w 0x25bc47f4a0f8f06 0x41f41608153141e 0x13b446788c50f06 0x18fe31f87830e06) (w 0x11ca507c6f11189 0x230c241849f0a9a 0x2c744678a0f12b2 0x9fc31f86d90db6)) (q (w 0x120e27f88c10f32 0x120a27fcb230a55 0xb2c16a888705a6 0x3edc4ef44839196) (w 0xc9c07b80fb0c7f 0x1e660ca8a5320b6 0x6ac4ab90011b81 0x38d411249598e0e)))))) (q (q (q (q (q (w 0xca44ec86730336 0x2c768838b9a941f 0x66c112cbcd0449 0x334619489d90ce6) (w 0x1c642ce8499137d 0x343617c89628933 0x40043f387f7065e 0x131c36584890716)) (q (w 0xa8c0cd8eb50986 0x2fa2197c26901fe 0x159c2e447f785f2 0x86c8324be982d2) (w 0x3d4e15182a11116 0x1d7a83ec3f51949 0xc414544bd897a 0x3c24383f50032))) (q (q (w 0x277c4158a4d0946 0x36e29f80d101b6 0x293425180191949 0x86c0ce513593be) (w 0x67613489850546 0x44de6688f1713d1 0x44e660d8cbf025d 0x367e37a859d1b3d)) (q (w 0x3b9a89dc399079d 0x121400a83ed01f6 0x4842dc8127090e 0x15045308ab70f12) (w 0x15f43c44ee782ae 0xc042a3898c8f13 0x2a9c652498d947e 0x1c9c53684a302ee)))) (q (q (q (w 0x14fc36986cb1bba 0x9b476f4ca59056 0x14402183d09dbf 0x44fe820849ea27b) (w 0x322a7fcc5991ff1 0x1b128a0c62d0736 0x450e2388c930d2e 0x165c4e585ff0af5)) (q (w 0x450e31b91429397 0x1a5c1f484070d85 0xd1c1188f810b9e 0x1e1c1558339068a) (w 0x11c427391410dfa 0xd1618088848557 0x450a8a2c3011df9 0x11c427391410f0e))) (q (q (w 0x2ce459b8f7ca287 0x227a7bec78702d2 0x451e0908301145a 0x22f48a381211109) (w 0x3e0407a8089119e 0x1e1c2978c3307d2 0x11c42738f7d0dfa 0x164c840514782a6)) (q (w 0xd6415f91471a3a 0x11c42738f7d0646 0x1e1c15a80892286 0xe544e542ab8556) (w 0x2272191c3e307ce 0x48c44f49cb8246 0x450e18088a0a103 0x1544e59081145a))))) (q (q (q (q (w 0x3d426883e9056e 0x173c19a85930a5e 0xd4c63c8d050b9a 0x450415e80090556) (w 0xc8c15a88bd057e 0x1bf423884e71efa 0x21d2155c0890f0e 0x97461942b780ce)) (q (w 0xaac09c8ff907d2 0x139c37e8f7d0646 0xaae23887870112 0xc8e5368ef11155) (w 0x3fca19ac0211185 0x14bc19144d184ba 0x5c413f84710816 0x102a191d03106da))) (q (q (w 0x11c415e83230ad6 0x9fc04488cf06da 0x31a41d643239f5e 0x3e942b18eb30b4a) (w 0xf8c1f2832309e6 0xaac00484710f0e 0x4e469683e88647 0x369a09cc7870676)) (q (w 0x12d41d6801d0c5a 0x11c41f485571d66 0xdb61b884f30012 0x2d0a1cbc3971f15) (w 0x32f421685cd06a6 0xe5c00484710f0e 0x1d04279837106da 0x173a1b6c47109e6)))) (q (q (q (w 0x23121b8c5cd0a3e 0xc8c1b68397866a 0x3792155c8cb0556 0x153469c43238c8a) (w 0xdbc2798fba86db 0x11c43c385cd0856 0xe64042440b89e6 0x11c41b78847079e)) (q (w 0x5bc31b811b09e6 0x402c5278e028b4b 0x1e1c31b85a504c2 0x102c1f484f308e2) (w 0x2692205c39707d2 0xd1445e45a58b4e 0x1c1c39582b5057e 0x169470d852f1f5a))) (q (q (w 0x38fc3c3808911a2 0x33a41cb81390816 0x4e615588cb072e 0x324c58a8f8107d1) (w 0xd1631b86fd09ce 0x4e2205c5931a39 0x4e615588cb068a 0x18dc26881892061)) (q (w 0xad615e82b50f0e 0xd164958021123d 0x232c15582b50271 0x121455541399182) (w 0x127c155c4a3154e 0x1c1c526872b03fe 0x5242918150856b 0x3d8c4fa45a5862e)))))))) (q (q (q (q (q (q (q (w 0x161c33a8b328e83 0x272e0fe82888ceb 0x1f6a527c2ff1dfa 0xbec0a08a5d2002) (w 0x151c3838a2d0606 0x14fc2a388aa8283 0x230419c909685f7 0x7400743039196)) (q (w 0x1f6e4dc892a8673 0x22aa4dccbb91251 0x21d644888751bfa 0x2d0e4658fbf1181) (w 0x21d446c82b72225 0x22b215bc01b06c6 0x224c46d887717be 0xb147e542b7856e))) (q (q (w 0x2abc088800f06e6 0x11d415982bf056e 0x41ec36386d90dce 0x230431b865104ee) (w 0xc0c3be8faf04fe 0x95418d831905ea 0xaf44658b4316f2 0xade2a18f0084ab)) (q (w 0xb163c1876d0d29 0x2e242ef83750cc5 0xc0e0c486250baa 0x296c4d88e2d12e9) (w 0xa36716828c8633 0x44043c783791755 0x1e6a3c7c6250baa 0x6b4462479b964e)))) (q (q (q (w 0x236627488c690eb 0x3a4d8c59521c1 0x173a52dcd1f11e2 0x29f46fc4aaf88da) (w 0x22ae06a88aa964f 0x32724c4c3631311 0x8cc02183d70d6e 0x2b9414a8b0b1afa)) (q (w 0xf8c85642338baa 0x17545908695190e 0x2d0e2bf91048d6f 0x12b2315c7830c55) (w 0x131a3c1c48f09c6 0x16c2081c103070e 0x4ac1eb4b798a66 0x3cd2095c3d501de))) (q (q (w 0xbb467f4bab95da 0x8ca176c59d14be 0xa543778b511642 0x140c31285d515ca) (w 0xa8482f82a48467 0x324e3448d2a990f 0x3c3a433c8671929 0x42c64a4c9d85fe)) (q (w 0x1a3435b486790ce 0x2b9414a86ef0552 0x7ac18142a98c4a 0x1ade2488fc28607) (w 0x2d821e2c3c51711 0x181471e4b4b9696 0x14442aa460584ee 0x1d8410645118b6e))))) (q (q (q (q (w 0x2d866e88c8a8ec3 0x4ae020804d0255 0x2682557c167155d 0x3abc7394c8b8e1a) (w 0x17541e24cff8742 0x167c52043c58c4a 0x15fc5bc4d058d12 0x34763368ecc96f3)) (q (w 0x2312695cc0d1e3d 0xbb41f44d3989da 0x35f627688c085db 0x21d26d3c00b04f9) (w 0x9fc835811b1afa 0x9fc43a4d7d8596 0x41ac08d82cb10eb 0x175457a8ce49bf3))) (q (q (w 0x2ab45854af58c4a 0x2bd484984cd0cbe 0x35f41d783e51406 0x18942ea8df909c6) (w 0x9f400582f10dd2 0x2b9414a82cb04fe 0x1974380873484fb 0x9f6371827d07d2)) (q (w 0x19744c982d30c09 0x1bbc13e8a5f07d2 0x17540ea82cb04fe 0x363213ecdf90c4a) (w 0x197439790931b4e 0x35b40f584cb04ee 0x2b9414a86ef0d2a 0x35f41d782cb04fe)))) (q (q (q (w 0x18942ea8df909c6 0x41b477280f287cb 0xc8416983e50e26 0x37e427184e904fa) (w 0xc6414640f383aa 0x138c6be83af0eea 0x3cc463427d9bf2 0x3ce6fc84e904fa)) (q (w 0x2d4432e82ed0d29 0x2b9414a86ef04ee 0x18942ea82cb04fe 0x3cc16981ef03da) (w 0xaa2079cdf904fa 0x13a4283860105a6 0x1754377906b0236 0x138c6be83af0c4a))) (q (q (w 0x3cc165827f1bf2 0x265467540f384fa 0x39c47c485ce83df 0x140a13ec16f0486) (w 0x482079c0f30ef2 0x140a146c15315ba 0x29ac0c442a98eda 0x9dc1b583c507fa)) (q (w 0xb4c11981eb0bf6 0x3cc165827f0552 0x8ce31585d50c62 0x3cf45c442779a72) (w 0x2b9416589df02e2 0x8cc27c88c304ee 0x9de07988ce8467 0x3704154cb9b1309)))))) (q (q (q (q (q (w 0x33fc18182c485db 0x18940ea85030f1e 0x2b9414a86ef0baa 0x18ac07982cb04fe) (w 0x2282079c4e305a6 0x54c093806917ba 0x3ce07988c283ab 0x128c1ad90551711)) (q (w 0x14fc1658ae504d2 0x2302079c27701e6 0x413446342338466 0x2b92079c8c501e6) (w 0x3ce079906b1c56 0x3cc13bc2d31175 0xb16180872881e7 0x4282181c46d0b95))) (q (q (w 0x3cc1194319955e 0xf8c2138b1e81e7 0x8ce86c8c8f0eaa 0x23221e2c6990905) (w 0x3d44c243e581e6 0xdac0ee903088db 0x1bc458841dd88ce 0x133637a90d88997)) (q (w 0x4212189c3131179 0x4362281c4e91ca2 0x141e07986ed0b2a 0x290222ac64708a9) (w 0x1bd42cf8965085a 0xde61bc8af88bf7 0x181621e85830b61 0x2a52312c65521a5)))) (q (q (q (w 0x18ae3aa86c30e0a 0x18c60b282651b21 0x1bbe06f8571095d 0x12c2380c0df1c01) (w 0x18c091478f8dc2 0x5c417a88e69407 0x370487a4a5f86b6 0xca40ec4a6b92ae)) (q (w 0x2dfc6798f490b16 0x2a563838e691666 0x2d82556c3951b31 0x2fcc3564aaf9cce) (w 0x1146764af58cde 0x10bc04989810162 0x8146298a5c8163 0x1604383853f0976))) (q (q (w 0x3d9479749818b0e 0xdbc1a04b0b8fbe 0x1c2c76f434189f6 0x2c7e31690709623) (w 0x2812074c0e91179 0x8a43ab4a0588d6 0x160c79842298d0a 0xf9c2ce852696a3)) (q (w 0x131c7178f188a4f 0x2fc43564b898976 0x28fc0994bf38cde 0x162425c826d0182) (w 0x1f7456087910f62 0xedc5f98f25059e 0x1643838aed1712 0xfa225cc61b0842))))) (q (q (q (q (w 0x7f45b247b19a92 0x764225908a83fb 0x11141e04b6593d2 0x2f42624b89954e) (w 0x1e4456c831d055e 0x192c7a483b70772 0x1884337901717e6 0x19402d84210e0e)) (q (w 0x1f7c4118ede863b 0x153c333907f060a 0x2d943c88f49088a 0x3b3477e8a5d0c96) (w 0x10843838621063a 0x3b8218ec06500b6 0x1f74167875d017a 0x37bc26183b72116))) (q (q (w 0x12242c484c110ca 0x19402d8707063a 0x31343b98dbc817b 0xa4614881e0863b) (w 0x31e06380c316c5 0x22f2188c3111179 0x9fc07642938526 0x39607288bc81db)) (q (w 0x22f206cc0d91179 0x9d445e428f851e 0x60e0c188bc84eb 0xb620c3c1871179) (w 0x9fc0c442d984fe 0x192e4fd88bc8313 0x22f2178c27f05e1 0xc3445e4865969a)))) (q (q (q (w 0x27ee61f88bc861b 0x22f24c7c98f1179 0x35445e49ed93da 0x27be4f788bc81ab) (w 0x22f25a6c27f1b49 0xc7c45e4b63990a 0x3c613f80f0863f 0x22f25b2cf911179)) (q (w 0x12ac45e4c3fa10e 0x34e06988bc8957 0x3b3a0d6c27f0359 0x3f6445e4c5384fe) (w 0x2aee13f8aba990b 0x92646cc8d1179 0x2a1c45e402584fe 0x323e6ec88bc950f))) (q (q (w 0x449a672c27f1b6d 0x9fc6b74ced84fe 0x5fe0bf88bc99ff 0x22f269cc27f1a9d) (w 0x9fc7534d499b92 0x35b686f88bc9a9f 0x38e2455c8ab1179 0x337c45e4d6f84fe)) (q (w 0x9fe13f834099bf 0x284a148c2911179 0x247a1a0c0150026 0x149a45ec92301e6) (w 0x3ec7c2492389d6 0x20b62ea882c9afb 0x1d2c4ab841b1341 0x27fc1df4d8d8e0e))))))) (q (q (q (q (q (w 0x2e6c0914d91954a 0x36967b18b829b33 0x2dd26d3d03f0511 0x36de30d86990dfe) (w 0x2cee0e78b3b077d 0x37f26e4c1730511 0x3cdc7864dd980d2 0x17d26fcc2690546)) (q (w 0xc9c7db4e018d9e 0x1b1c1fc85e49c07 0xc9c6fc43f98ca6 0x37e60bb817314a6) (w 0x3cbc16d8bf11e71 0x2dfc77e8ea30d4e 0x386e3838f491666 0x22f645e83631255))) (q (q (w 0x260e3b2898316b1 0x3f725acc4e718d5 0x1332635cefb02ee 0x17346878dd11cce) (w 0x123c51a44cd8b32 0x1b945104e3989be 0xf6402289ed150e 0x3d5a71ecc8d079e)) (q (w 0x30c6c14e3f8b0a 0x1bd42478eed16ee 0x2dde26f8d310b32 0x18cc06682b10ebd) (w 0x1b8426a8d250d12 0xe6c37c84d30dca 0xac668f897e819b 0x156e2ca855b1a41)))) (q (q (q (w 0x165624784e11791 0x1b940708abb0bc5 0x339a55dc4ad096a 0x406c1184bc998ee) (w 0x33f42b1855707d2 0xf44732833898ef 0x165c247836f1442 0x139c1f48dd11906)) (q (w 0x31dc67e85630aae 0x36e47a184c68673 0x34865fb8e8e98ef 0x3fc76c874718ed) (w 0x2a566fb8a949b07 0x1d52728c3011ff9 0x399637a87190b3a 0x30d414f838f1d7d))) (q (q (w 0x19444774e69832a 0x1e4473b881491df 0x231c04488be9ce3 0x308a73bc329119e) (w 0x16645b74e8f8d22 0x128c553913496df 0x44d2751c7070a7e 0x274a753ca4d174e)) (q (w 0x1b4c24382a31952 0x16960f685a49d5f 0x26b2759c1731f69 0x26b62cc8c4d07f6) (w 0xdac32986370bb9 0x128c1fa899a86d7 0x82c0c4499b893e 0x336c2ee84b10052))))) (q (q (q (q (w 0x1932258c6d90db6 0x15c0e84ebf87ee 0x18f410e85e49d9f 0x18dc63683d89db3) (w 0x3c065f9908c98db 0x294a757c6cf1d5d 0x1ab4786c21f0446 0x22b2787c61d047e)) (q (w 0x198a78cc0df15ce 0x60c2f147338e66 0x79475f8f329e3f 0x21dc21b8de69d7f) (w 0x98e32082630d8a 0x24ac595c38f1655 0x26547e3880d081a 0x24c40188171132e))) (q (q (w 0x3c64007828712c6 0x28845008e0d115a 0x35dc1d782690e02 0x10dc7f24de789f6) (w 0xec1c783d11016 0x17e4545858706fa 0x199c0ca8aa119e6 0xfec5084f31875e)) (q (w 0x189c13f83d507b2 0x12444af8f311256 0xebc46d8f371bce 0x284627d8d7706de) (w 0xba6f3c1191ac1 0xbe0c285e3041e 0x83e1618eab1bcd 0x1c1c7898cb11b2d)))) (q (q (q (w 0x240448384c90cce 0x123c24089df11fa 0x4bc0b690e48587 0x5c446882c301ea) (w 0x14bc24886630bc6 0x24ca161c6e5005e 0x6c4dc88fd1422 0x24e40ca8e3e8993)) (q (w 0x24bc4a08905129e 0x232c16188410992 0x83c1be860d1176 0xbc36d86e1091e) (w 0x288c00780a90dca 0xf44216842b0732 0x18ec31b862707c6 0x257c12984fb07b2))) (q (q (w 0x83e15f836f1aee 0x61c06987330525 0x3c054802f041e 0x1ba41f183991446) (w 0xf6431b83d10dca 0xdbc6bb895f09f6 0x2ca472688fe805f 0x1d6c4688667165a)) (w 0x358445d83471cf2 0x13ec254812f091e 0x1a7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(13,139102516093015),(16,123703179010133),(17,544755279439118145865691381904),(18,92370050850869),(21,990910679573217413),(23,7859263349284746633369),(36,13825794191),(46,539807146797449369332682391687),(64,4706034071859284243751928628248601),(68,16980385975),(69,9445746393866841956512),(70,66527433515093),(76,109953914445846),(77,62565305748812726406545437),(78,129756533653668),(79,1216014784571498502),(84,990909029500002452),(88,569512871704852527901645709457),(94,21104030033901640812728881618362900489),(98,8523382169133892935827),(99,9408852906269715112083),(100,6936696433976968110220),(101,132506655056079),(102,77077544396112542662516937),(105,11952974985572147871582771302274459643023955204362675703046214),(106,86321663098932),(108,117107988783156),(109,3184717162462432486483099661033525),(110,109959283810345),(113,117108257234996),(114,86321663090740),(116,117108525670452),(117,633902377990552206066352316566),(118,5756068780064155664437),(119,1071984270166769830),(120,954848892909838389),(121,2040039),(129,423386198628032519),(130,138546988810332),(131,84023517582450822507331602),(135,999917329071923353),(139,963853893275656326),(140,117659959222405),(148,9335025395928359600324),(149,574474001738252496559116836999),(150,391843407506776071),(155,16979533911),(156,1013410529593393224),(160,38388006895683750425165853),(161,12282306612),(172,418865005472260125),(177,9298239987019668201577),(191,596759038729724015453832396852),(193,11611185204),(195,11074052148),(196,774711505958502453),(199,139103322169497),(206,255033179546553311831286497284),(207,47152682302493003382161436),(209,15053052124237509427229),(213,572025875844210733),(214,1139537709519003701),(220,9408852909568586023069),(234,88515585212441),(236,21104030014089462360109902238228889646),(238,8892375597402568597673),(244,220455974060076),(247,1148557008704282830),(252,279807698175818431620207411216),(254,38387859393793699971702821),(257,9408979020804318355639),(258,563017030140862524),(262,9445881522749001416924),(270,11342749748),(274,38387453335714109019439118),(276,633902378359595188228338614447),(277,62871743399174749788635270),(280,1013428127551529110),(281,2854842515301932198114110859174158771685064860),(282,1121518367771648213),(283,16040190086),(289,9445746394417134690449),(294,4132331908230449299472),(297,959381083329470617),(298,1139511319159767112),(305,348489191548157391938094979565655664803865),(313,2988696837048477204484),(314,12550823988),(315,2039848),(317,100617327526020),(318,77380587521267341637378193),(319,70125815064418157159718965),(321,9445872500154771898583),(325,2804229396311381688324),(326,117658549149721),(327,12684795956),(328,70124191552762044386181172),(340,14646994047942407692292),(341,2535603291679989189576067904028716),(342,900812294114713622),(343,36876001039406278252265522),(344,66498890031621679220957318),(346,4686036006254473289806),(347,314474553005990655443782287404),(348,38388006873148707509223452),(349,127558515990565),(354,563017030878797853),(355,77078282337941882249027756),(356,77380587521266242058567884),(357,2039860),(358,981899631423725713),(359,217707194990636),(363,1080917243191697440),(364,1116992774421545013),(368,119860794826897),(370,9408852905719624179910),(371,571990141984759834),(372,2213848004917117108228),(373,172873578874968364381127541040892480634884),(374,65965515379698897883999027741442908164),(376,100067571884085),(377,1108009767241474203),(381,954848891298914397),(382,38386973864499873858363421),(385,77379554490089513793355921),(386,2250764014361342476316),(390,139100905914420),(391,1153060607593136285),(392,12684992564),(393,12684861492),(394,9335065929424181543044),(396,633902377437140877203553362065),(398,9408852906269715587225),(399,1153060607123234868),(400,139103053660317),(401,127550664253477),(406,174830805049398),(407,2555893126203350765299276764848153),(408,12818825270),(409,4648863265240792809516),(410,123709286195287),(411,17114325164),(412,123709488275657),(415,140200551833772),(416,46732801024005),(417,1013432526336352460),(418,8486515701484524347494),(422,9335137987568781041812),(424,9482347116149087568012),(431,2576175538225112369901912153579564),(433,16979255381),(437,132506319429833),(438,1067422939064475677),(440,9445746396066469249184),(444,972895731307413637),(454,4169432557562009690129),(456,7859249837935705792647),(459,123709421158521),(463,8560329705973458854023),(465,8191327264457945718919),(466,1148550411701772471),(468,9408924972110023606472),(472,122106193763040056035655730),(473,1085494518890553545),(474,2662693),(481,136905372737751),(482,16712081480),(496,224306412503116),(498,2039910),(503,468425493705203782),(508,9445818460806594298020),(511,4868332964281059952614886513688712),(514,116561655931021),(516,138554573168781),(517,77380144799410672321093833),(519,468430991934496847),(524,38387453479846891496267846),(528,572019280922140745),(535,126457260597391),(537,9408807865323961368719),(554,6571810230749138825169523169632326),(555,140203907670182),(562,5192918373956085552022920585994445),(566,83017289097269),(569,10805313564),(571,1085491220020134033),(572,38387859393793702119153681),(577,16711024712),(582,14351972260597132320786),(586,9076811514592278274183),(588,631415919036265033522105000068),(590,436895898267099168),(597,584376011005927966967048994868),(600,74659729623348183425155125),(604,172884214037722241537469079757871506333700),(605,4686036001855420047430),(606,631423777755140872551546732710),(613,9187491979034535583942),(614,77380661308242536896733344),(615,123709622493304),(616,9445818460806594502829),(618,999917878962077846),(620,132506654974148),(621,1153058409375523029),(632,1121515609998917656),(638,130857387352233),(639,2576143351783574328584661903982636),(640,1080973869852581973),(641,77380439947316950917095584),(642,140202699579488),(643,9445881520549575532763),(644,631424986754742959876469121207),(645,140204712828956),(648,2515258979331053215718157349814300),(650,614090801233340453610114588689),(651,29017651143494064922656795),(657,121508518387858),(658,628947897159993720095716720790),(659,77078097834465200302645448),(661,33854018585804027250196524),(666,14942191480071398768646),(674,3173213809135472132100),(681,9298240003512342618217),(682,37480131907821365579317276),(685,9408924968811823866001),(688,224851335888900),(698,1153060609606656157),(711,1319596477093814276),(712,4649007398023202455628),(714,1148536116775346377),(717,77380661380305079072579744),(720,4685981958108659130390),(722,6383294111765480226956),(737,77380587521266242058526880),(739,85770296270930),(745,26106183779),(749,4464607518428148318249),(756,569519521387309359252769267859),(765,77380661434343326463181007),(766,9372026963314640625769),(767,9076811516241478590662),(770,508960090381541455),(772,68725181653069),(773,9445746393866841956377),(783,9298194951023394496617),(786,1148550412037243095),(789,42540468488705584999568901700238418012),(792,8892267504960976068744),(799,38385534842804145920032774),(805,66498779297106895414919220),(826,572025878662996015),(827,110621398517234025747955790),(828,424668942145445204006839788728132235133438911254267870346294931537924),(831,1787969185918369801),(839,8117526769666905841817),(840,9372026984761090752713),(848,8855337975369738035254),(852,34156139369251540314693640),(857,3837170492802037260324),(859,986407079945412756),(885,9076798001594171441305),(887,7969952822025635733657),(896,959382182841000089),(904,9408695262138332397718),(907,1130522268155822230),(910,9076816018191838306482),(911,8254881845),(913,68727731888181),(918,563012082002665501),(920,131954818097257),(928,2109625635283976939289021046382610),(930,572025878461538351),(941,1153061708313116862),(942,222652312633348),(944,9408979025203304317148),(955,1139547610023633084),(961,1121517267924459716),(964,1004356048922083357),(965,213856219611140),(966,216055242866692),(967,1130522268021588116),(968,218254266122244),(969,8322211925),(970,213858904293420),(971,216057927548972),(972,4685936895723972141081),(973,77077581330138583950352556),(974,21762140573662811898560516),(975,3252489),(976,10133643272),(977,3318031),(978,3186967),(980,3252503),(981,3173083187703512612868),(982,3350807),(984,9445872497405925638332),(985,3350811),(989,3318049),(990,3350817),(992,3219749),(993,3252517),(995,3350821),(996,3186983),(998,3252519),(999,3285287),(1001,3350823),(1002,213861052039244),(1003,216060075294796),(1004,4058752127206357917734),(1005,1139537163924217958),(1006,222105241501740),(1007,224854020571180),(1011,222657145061452),(1015,3350845),(1016,3187007),(1018,2576175535504770962805170025103432),(1019,68725651234869),(1020,3350847),(1021,74357129229057803178680328),(1023,3252549),(1024,4686035996358868369436),(1025,3318085),(1027,3187015),(1029,3252551),(1030,3318087),(1032,14942268070955837972498),(1033,14647120165776485146642),(1034,217709342736460),(1035,14757800630218742456338),(1036,15052948535398095282194),(1037,26643054691),(1038,33853465129440271045066768),(1039,1153061709118423223),(1041,27381252195),(1042,26374619235),(1043,27112816739),(1044,1139531116745236676),(1045,68725986992210),(1046,127007083233413),(1047,138544975421525),(1048,8892344075504651468957),(1051,88255421988844984502124548),(1052,3318111),(1053,8892371098750474723463),(1055,3219821),(1057,1148538315999994054),(1058,2213848004917117394950),(1059,1085491219550249096),(1061,1085491218744549509),(1063,3285357),(1067,8855337961076086874140),(1068,1044962120432017574),(1070,70126220757660545743331415),(1071,9408924972660920426702),(1072,8486403079601895841820),(1073,140202833862860),(1074,7969952822025031721012),(1075,8523395679932774555780),(1079,819738705199775877),(1081,77380587498748243787456700),(1082,1139537713680285749),(1086,1153024869437792305),(1093,33539064520726),(1106,139100904914972),(1109,7822090597270244720668),(1118,9335088446873300566118),(1129,4649142491166938611741),(1130,127008023060646),(1131,572019281593229374),(1132,136903762042976),(1135,8117540287063797244057),(1136,9371981927318366920809),(1138,572010485164728400),(1139,1139543210030760100),(1140,9408884439714182652111),(1141,9408852906269715611783),(1142,9335025395928627650708),(1143,1139543211977121980),(1144,990910679572783251),(1145,1148557008301646014),(1146,990910679572783237),(1147,140203907670151),(1168,508963937866588197),(1169,631423777459965944126303174809),(1193,463922444504809545),(1194,463924093772251215),(1195,69827377741886),(1196,314474552489441285133971152949),(1197,563012081533165641),(1198,314470925601283958557255327788),(1199,110511187443849),(1200,9408852908468604633241),(1201,4026982453),(1202,9408812373322977894598),(1203,3837386676579804192790),(1204,463922444504735766),(1205,2576009637332894140240437096529924),(1206,572025878663061551),(1207,47832447057945),(1208,572024230469492798),(1209,1153061708313116883),(1210,1153060609606951132),(1211,1153060609002791125),(1212,66498963579883003948662917),(1213,463922444504342535),(1214,51682885394454),(1215,959353042293014660),(1216,2576175538527343797788370534998086),(1217,9408979020254428274903),(1218,34088551882774),(1219,1153061709319864540),(1220,6510272597),(1221,9408839395470833500310),(1222,68725986730013),(1223,7969952822025367101492),(1224,2069028635076703936651532179808262),(1225,1148557009912430812),(1226,139103053717710),(1227,1819487788119474205),(1228,1153060609405583580),(1229,2576135918400793430707230954848280),(1230,562979093835259945),(1231,7674566190327676338225),(1232,3542202753600629358668),(1233,8053391384),(1234,10805313560),(1235,135805525622980),(1236,8560262142083443753095),(1237,51682885181459),(1238,9408852906269715570841),(1239,4464621033075656753200),(1240,9445881510652964200638),(1241,559614792184095684223145681032),(1242,1139538264241840329),(1243,3624206360),(1244,1139533865389334624),(1245,8523368657784919367830),(1246,572017632124526614),(1247,968384434159108228),(1248,8375677594009993519254),(1249,9335115475618426691620),(1250,1253430),(1251,508960089374457885),(1252,1013428127148482695),(1253,59927410679853),(1254,10805780508),(1255,121510330744989),(1256,86321931657268),(1257,3172948079714691497988),(1258,85764591550488),(1259,1253416),(1260,30239925592079),(1261,7969952819276588228756),(1262,77380144799410671112683673),(1263,3691421732),(1264,1153060609002799292),(1265,1153060608666992819),(1266,1153061709319610556),(1267,9187491980684071469213),(1268,3320765255823988736044),(1269,98417364869254),(1270,117107988676660),(1271,1153060609606778932),(1272,1013428127953821748),(1273,1112515566226948150),(1274,31131979875570177766735876),(1275,8560262140434176327816),(1276,7969952819276588228755),(1277,8117535783463230349364),(1278,3542202751401538994252),(1279,69827377619015),(1280,990909030104375449),(1281,40133852315653),(1282,9335137992517187469517),(1283,633901773564598946642567602352),(1284,5704810547),(1285,1144045712428294318),(1286,1044959372659728548),(1287,4685941425712012869679),(1289,46733808017444),(1290,68725651243061),(1291,563017029805056029),(1292,572025878662783005),(1293,130306960736462),(1294,119861063303365),(1295,1013430876733325513),(1296,972894631594893460),(1297,117108257235078),(1298,64987179116064012466552977),(1299,127558516768877),(1300,53198639728292136364343429),(1301,8560262138234816569353),(1302,69827377725500),(1303,9298240004618700071108),(1304,127558517137613),(1305,8892402627796425637969),(1306,8117549295912521187534),(1307,117112150016204),(1308,50583239622709),(1309,9187478466036428349572),(1310,33854018585810625662386222),(1311,68723033915421),(1312,9445881522749001547998),(1313,900803498021822473),(1314,32989040255012),(1315,3837197513300155637798),(1316,9298240004618700030148),(1317,572010484829143110),(1318,68726725247061),(1319,69827377405997),(1320,69825297104947),(1321,34088551882790),(1322,436900847075696665),(1323,3320765255824928448516),(1324,92368640671769),(1325,8117540287063193264262),(1326,69827377856604),(1327,1139543201506893861),(1328,53332018872349),(1329,3800421132488487018521),(1330,139104127500494),(1331,77380587629352083225354397),(1332,105007051874342),(1333,314474552378742799696000426028),(1334,50583239565348),(1335,508960090381426720),(1336,38085258954455229361668140),(1337,70125667467947571359662214),(1338,9445818464106941382829),(1339,140204578291884),(1340,4648863266889993142301),(1341,140203907670185),(1342,1842020079102066713),(1343,4169401049959085973512),(1344,4169401049959085973529),(1345,100061396803607),(1346,7342313101425507639321),(1347,8560307180824805031988),(1348,4169292949822187552793),(1349,30240126844950),(1350,3800421122591875735577),(1351,4685909891719534927897),(1352,563017031214399533),(1353,508960090515644448),(1354,314474553079809160783900344375),(1355,103910023536693),(1356,121508719140917),(1357,15053106167432971141196),(1358,13221199957),(1359,138001393885276),(1360,4685981958111276490793),(1361,391858252256043033),(1362,69827377635407),(1363,68727664648261),(1364,4132561606655657492524),(1365,4132561614353581309996),(1366,65289927291497307480203399),(1367,574474001996506921287833665669),(1368,436899746758729745),(1369,10804731912),(1370,68725986992188),(1371,53332018757661),(1372,9335174030109628235964),(1373,4787193425368933242347324710264885),(1374,74357830281905344559308966),(1375,1623493642813708484612),(1376,14647138180724011745284),(1377,71333560125763489279221905),(1378,14351814601070975533060),(1379,3800421132487614603289),(1380,9445872504003532390573),(1381,16980517041),(1382,68725987008597),(1383,174278633439308),(1384,1044959372659425413),(1385,328793011515498503),(1386,283758665985802284),(1387,4464440867097980248089),(1388,468430990793498671),(1389,628946386297930151885490462885),(1390,117651435364375),(1391,33249297426088228964261943),(1392,6715317457704702353462),(1393,14362312789),(1394,2039862),(1395,68723168157725),(1396,17531453724441157293981700),(1397,779206857906569349),(1398,563017031214342189),(1399,508960090515800137),(1400,139652338819167),(1401,1639371844329447468),(1402,4685981958661032509487),(1403,3394583758416938008601),(1404,972895731307806868),(1405,9445818464106941358256),(1406,495453140528291910),(1407,30240126607365),(1408,4685981958661636489264),(1409,4169432575156477435921),(1410,68725181661213),(1411,572024230469492830),(1412,74357793311820262300000297),(1413,309518863249585521697912897580),(1414,12819292332),(1415,8523409190731657134287),(1416,4612127419023585878035),(1417,972895730301067411),(1418,118209782145156),(1419,1148555359034204343),(1420,69825297080375),(1421,12685000861),(1422,14646962521644095184919),(1423,9408924972110761762992),(1424,1144046262788087982),(1425,38387490413869084560539692),(1426,468430991934283783),(1427,37783101264014815430705177),(1428,4058752127206894788649),(1429,443749310251506649769545999409062447751174),(1431,77379554463064067738771616),(1432,1139528367697477686),(1433,69827377872990),(1434,77380661380305078804144288),(1435,77380144799408473029337248),(1436,77379554476576516559077533),(1437,40878588655868438485289975538365308936),(1438,4169432575156343152648),(1439,77380144799411771899838671),(1440,609136625549358370994986082329),(1441,53332421566486),(1442,9076811516241478590614),(1443,1035937873579024425),(1444,1153060609606951100),(1445,609136625549358438073316745351),(1446,8560239617486022017077),(1447,572025879736934494),(1448,436896997912944672),(1449,132506990731460),(1450,9408852906269715513494),(1451,1085494518219325606),(1452,70126220946838673564442760),(1453,1153060607593504956),(1454,463918595878494230),(1455,4058752127208035786790),(1456,70125999554385140944257157),(1457,968391031362986036),(1458,123151745204276),(1459,16980295765),(1460,76472675504764283819761758),(1461,8855121781692070961176),(1462,1148553161084879025),(1463,77380661308242536896782496),(1464,6494006103054195196039),(1465,8855337954475728314409),(1466,74962255762226326813351953),(1467,1148557008301646037),(1468,563003285842878544),(1469,4575283464424686731308),(1470,1139543211977064652),(1471,69827377872958),(1472,77380661402831873436532908),(1473,309519165997544756919897989124),(1474,1080973869852729385),(1475,138004548583588),(1476,37783433377475084505653256),(1477,4848070368971887026478075889385639),(1478,1153060609606779041),(1479,131400163344446),(1480,3136320334185749331972),(1481,4169432588350818648072),(1482,46733808074805),(1483,9445746397715736666272),(1484,12483698833),(1485,1787959290313760772),(1486,69825498669118),(1487,1837530776884428881),(1488,2292179711696996144672912345350188),(1489,572010484829118496),(1490,4575283472122610548780),(1491,59929558425677),(1492,6174761045),(1493,2535603291982183741980529763196974),(1494,34088551653395),(1495,53332421550148),(1496,572010485097168925),(1497,172882219972599780439410026393038251163680),(1498,572013783632502857),(1499,1148540514956067020),(1500,1139533859148005463),(1501,40878264097695863098152565067800059912),(1502,4575067281746162974748),(1503,1315075283132653581),(1504,3837386691973973729321),(1505,65289669037080275546341511),(1506,3173168776439746789401),(1507,1837521980522930254),(1508,4990007617582904262690735348285575),(1509,139096341798996),(1510,69822679752751),(1511,77380144857966263838302384),(1512,62871559003799854209179781),(1513,29140078370845),(1514,14831755346),(1515,508960090381459488),(1516,328785314934104086),(1517,4685981960860727042128),(1518,10805813264),(1519,22541934731281),(1520,567488191557648428),(1521,567488191758975020),(1522,140202699579596),(1523,990910129817329812),(1524,9445746397715736731805),(1525,68725651234845),(1526,161079661477892),(1527,9408965508355497582782),(1528,69827176046639),(1529,4686022496006152257583),(1530,140204713017532),(1531,4685972942113311342617),(1532,314470621930798349222781698064),(1533,1040453574143418569),(1534,9076798001594171465878),(1535,1148557009375387855),(1536,9408979020803647135934),(1537,3837386676580274069545),(1538,1148555909729673388),(1539,68725651152941),(1540,468430992672219143),(1541,9408974517205159870566),(1542,22542136057861),(1543,139653010940109),(1544,105007051849766),(1545,9408924972660920287408),(1546,1157525168114761782),(1547,96114288681857373186736174),(1548,552187756411311228135876927621),(1549,65289410570969868984828037),(1550,74356280566225577106915463),(1551,141295700902000),(1552,1148550411634589886),(1553,130857387614409),(1554,1148550411634532553),(1555,990910129817288852),(1556,140204578554060),(1557,3837283095438648746009),(1558,572024229395554336),(1559,3837359664329499680776),(1560,40134926139417),(1561,1153054009516957872),(1562,247720521641435143),(1563,139104396042404),(1564,1040449725718405270),(1565,70126220505421030774726681),(1566,9408924949568290160800),(1567,1044959371853865012),(1568,999917878962077719),(1569,972895723387936791),(1570,572024229395554366),(1571,69826370846779),(1572,9076811512392852299977),(1573,623989487689483388551901184148),(1574,1148541614467711129),(1575,68010268680586249578479773),(1576,9445881521099398504638),(1577,5756068781163868618805),(1578,68725651497020),(1579,9408924972107875860648),(1580,9408947493957323702462),(1581,77380144848943670346965168),(1582,7969961829224622252167),(1583,51133398310982),(1584,68725584339012),(1585,9335115471767049961629),(1586,1148553161084747948),(1587,3800358072196287201305),(1588,1148550411634450633),(1589,1260133678297417662621697375581541731127304210),(1590,8892312547007516934280),(1591,1153060609002537147),(1592,1824027674583752780),(1593,1783495277937418316),(1594,1121517267924459668),(1595,70126220505419381507285014),(1596,16174760113),(1597,9076798001593969721415),(1598,9076798001593969074199),(1599,70126220933327874010955926),(1600,9297978721614351212598),(1601,981902929958609095),(1602,990910679572701236),(1603,2287643987311497232388),(1604,72846340893919642727358599),(1605,38387933104204405648506956),(1606,972894630654926900),(1607,1017926228882333748),(1608,633902378470248625024578281678),(1609,9445881510652964102334),(1610,8523395679932774531204),(1611,77380661420849022000152751),(1612,1148557009375371469),(1613,1148554810352140489),(1614,309503447969474753250602401796),(1615,807170154911494033511581073480),(1616,4132561611055247695909),(1617,1643855650264489988),(1618,37783064370525570580521001),(1619,1013428127953748101),(1620,3837386691972967055367),(1621,2089231806845254059076751080964100),(1622,468430992672694351),(1623,68010120926460533521105029),(1625,1076486768202145926),(1626,123709890928846),(1627,119859250946199),(1628,436900845800595473),(1629,140204713058492),(1630,1035950524204638342),(1631,905307647540011140),(1632,110621398472192531379150926),(1633,38387896246718663949074440),(1634,68010268680581851062206621),(1635,140203907670193),(1636,8191327264458147291289),(1637,1148550411030290604),(1638,8080633286467624607892),(1639,1148557009711120574),(1640,572013781216280623),(1641,4990042280206309504225034221305990),(1642,508963389319012425),(1643,572019281996005438),(1644,6174711827),(1645,135805256892580),(1646,990912328840544404),(1647,132506654711860),(1648,1117024662406365289),(1649,4464575975085928947734),(1650,584376010969011970168549867573),(1651,9076770979996407218326),(1652,123709756711113),(1653,140204712976604),(1654,66196658576715272812552245),(1655,4381530375597318538182288185958533),(1656,38387453524891683795820582),(1657,69826370822199),(1658,1842020078028251140),(1659,232759931426677612220204130308),(1660,161084493905996),(1661,7933059328923166031904),(1662,120960709206217),(1663,702645114753835061),(1664,1013430876733251732),(1665,4169432575156343218193),(1666,77380661434359820211380431),(1667,9297807599672186118169),(1668,77380144848956865694474416),(1669,563003285842878496),(1670,68723436609589),(1671,77380144799411771564171424),(1672,6376087637),(1673,1126035162276708530),(1674,1013427027301343385),(1675,436889298781052953),(1676,53328260309014),(1677,1153058410315055305),(1678,314474553079813667132507897902),(1679,8117540287063193264261),(1680,314468205850217692773788885014),(1681,9076883578784056991945),(1682,9408884439714182586569),(1683,9445881521099398504670),(1684,1085491219885859020),(1685,1787959291387576345),(1686,9445881516150522241214),(1687,8523368657784918950023),(1688,1148541614467752086),(1689,77380144830941916288123055),(1690,9445818456958974992544),(1691,140204712886429),(1692,623994323872363675588291264565),(1693,5111761502976050029588131682951290),(1694,2140029502325107499012),(1695,70125593703468927250251848),(1696,1062977069704093860),(1697,563017031214661709),(1698,9076770979996205965462),(1699,1121518367436087446),(1700,9335020892328060756020),(1701,1153060607928934588),(1702,972894631594926228),(1703,574468561313742256950693929013),(1704,9076798002144061571207),(1705,1013431426824708302),(1706,8560307176430450032776),(1707,1139543212446990500),(1708,633902378359608698477062373582),(1709,1139528917520589001),(1710,508960090515251217),(1711,9335025395928627650713),(1712,9482599315528928624776),(1713,72846340893922941463986312),(1714,70126220906298579530875015),(1715,1010278759882413210262051225629),(1716,1130525566757953671),(1717,77379554490089514330611913),(1718,9445588744786985230388),(1719,574469468081893928822908158005),(1720,1148557009375518910),(1721,572025879736934462),(1722,9408852907919050186905),(1723,117111478493331),(1724,8302025743299115630788),(1725,563003286044188752),(1726,30239321432071),(1727,7969714099905612644361),(1728,5963285945831363328468749115490313),(1729,70126220505428727356121113),(1730,414377900197355526),(1731,77380587521267341637361870),(1732,68725651185693),(1733,1148555360108077278),(1734,38388006891177951707627582),(1735,1040449724912705683),(1736,4686036001855554265096),(1737,77380661380308926490812592),(1738,1085485721992159433),(1740,1787959290313637892),(1741,4990042282019735149658621567631494),(1742,9076622340864584368191),(1743,1148538315999994006),(1744,436896996301971481),(1745,563009333156831302),(1746,20771479616326887109168025268530839593),(1747,46733271146501),(1748,1139543211977179324),(1749,1148541614467260563),(1750,140204713058524),(1751,436899747497435216),(1752,74357239914028594649202823),(1753,9445818437715709108369),(1754,1139548160517439581),(1755,544997682218082321),(1756,423386197419933718),(1757,5192893615155299817392525297615017),(1758,9445881502405955821775),(1759,1837528577726980174),(1760,38386715538020300621275180),(1761,5963285945831363350983996258435077),(1762,67625804152854),(1763,563017030879158349),(1764,32988905971753),(1765,37783433377475084505653318),(1766,116556353568855),(1767,139104395952285),(1768,123709689569481),(1769,1080990367828877417),(1770,423386197889835033),(1771,563003285574426692),(1772,40134120775697),(1773,1764713253186938012756388855562244),(1774,563000534513369133),(1775,131957436235919),(1776,391858251249369095),(1777,70125372288515545213739141),(1778,129757941899301),(1780,22542136057873),(1781,118211795820692),(1782,1153060606586691772),(1783,69827377741871),(1784,1153061699789250623),(1785,9261373532570748764310),(1786,631423777755100336306609701014),(1787,572025879535558743),(1788,38385424153325907137044505),(1789,9076798001593970114583),(1790,15944596463624),(1791,9445872508950931865653),(1792,495453140528291878),(1793,314455812589526081664652034054),(1794,4686036006805034360880),(1795,990909030104375444),(1796,423386197419933721),(1797,31435060011321008660488230),(1798,7969952822025367265413),(1799,508960089911697440),(1800,9372080965826292457557),(1801,140203907670214),(1802,1148557009711145149),(1803,9445746396616225054880),(1804,4169432591651031081001),(1805,4686036006805437251688),(1806,563003284903239712),(1807,140204713033911),(1808,136905372664023),(1809,563003285440004149),(1810,1139534415213011092),(1811,9445881518899099844731),(1812,40134926082070),(1813,391853303446970393),(1814,9335137995815655211208),(1815,47833453633555),(1816,463918595274121235),(1817,33539064520742),(1818,468430989786751023),(1819,4058752127208774099017),(1820,8302025744948517314766),(1821,6644531285),(1822,70125667490469417988948020),(1823,38387564205356127261220902),(1824,31133160660864922755940356),(1825,4649011904371877331020),(1826,1148538315932745878),(1827,47832447107091),(1828,563017029335531597),(1829,342312608973602825),(1831,85771571437601),(1832,563000534513254429),(1833,309519165997522238921828179974),(1834,9408852905719624155286),(1835,77380144799411770892746909),(1836,53332421533776),(1837,508963937866604583),(1838,572019281391935567),(1839,1139534415213011140),(1840,307043285955930541509908742220),(1841,14757823148216879308818),(1842,1153061708313092311),(1843,1040455223679312073),(1844,443745488518150098702177469541958224707609),(1845,2069045966237253913933491984211972),(1846,38386900045993434027507756),(1847,4027015221),(1848,240188780698889948748083937284),(1849,1076479072627450006),(1850,1022438075987951764),(1851,572025328839942191),(1853,30829305680793252013326340),(1854,40878122108417200277344613688752209945),(1855,1144037465621504206),(1856,3837386691974174916615),(1857,8892402627796626940069),(1858,17531416839961858464342022),(1859,4169459613798484222000),(1860,572017632325853246),(1861,38387896246746154290192452),(1862,495453140528029734),(1863,9372026980363044241609),(1864,4058752127205888040982),(1865,572013781216305199),(1866,999917878961954963),(1867,633901773380077451713015414940),(1868,85764121763857),(1869,9445746396616157954201),(1870,631421661064923781390836826246),(1871,1062977068563013765),(1872,314474552341826793549437788213),(1873,2576175538527085489315496675680300),(1874,9076798002144060530711),(1875,309518863138878033458666840108),(1876,68725181423645),(1877,9408965508355497320620),(1878,27203967239142594794635270),(1879,2109625640422907954463209425141764),(1880,990909029500002437),(1881,4021858611570007154696),(1882,391847256133115929),(1883,9076870067985174806567),(1884,9371909829592087273534),(1885,807160482324201356930176049158),(1886,9076870068535266394247),(1887,13429792697192867651637),(1888,4132561602807366795308),(1889,1080990365681393769),(1890,463904850171043881),(1891,71335183601388607151308932),(1892,436899746758762513),(1893,29017540449518823783596048),(1894,37783101318059662709833774),(1895,3837138962656105013255),(1896,4464575966839121977352),(1897,3136297815087563980804),(1898,77380144799408472895103136),(1899,105007051874326),(1900,1062960026132750388),(1901,4169432557562143907857),(1902,3210048751038498021398),(1903,549493036447866899),(1904,1787996129121157170),(1905,51682885427219),(1906,140204712976573),(1907,436895896790343705),(1908,77379554490085665703985309),(1909,3763527634444456624153),(1910,1139534415213011077),(1911,31131795439656287464644612),(1912,68723033800733),(1913,633902377325937933076073472041),(1914,132506654974153),(1915,463904850170945558),(1916,3837251556495415607321),(1917,34156250045217882449068076),(1918,69827377856572),(1919,162179173105668),(1920,172884214058004657791356654391719614857274),(1921,40878264100173258244856219515085987865),(1922,4685981954812607651913),(1923,4169450606597887303728),(1924,14160724053),(1925,77078356138419077612617814),(1926,61026586763311),(1927,36574175367821401210085417),(1928,30238717452307),(1929,68723436593188),(1930,14647174208971610841094),(1931,572024229798355023),(1932,529902717759412028285227819061),(1933,70126220870269782511984775),(1934,3837359658831538552840),(1935,1062973770028130356),(1936,27808467073952805745115140),(1937,68010268698601747599925408),(1938,8389091381),(1939,4685981958660092977200),(1940,3837283095438514528281),(1941,3837206520499544596488),(1942,4464440855001540362265),(1943,68726725271643),(1945,68726724976693),(1947,571987392802971689),(1948,27203708975711765798461486),(1949,508967238012370989),(1951,563003286043729945),(1952,5172623587974540044265836049186988),(1954,9371648620262064889941),(1955,30829748429675369062522886),(1956,4612235519711716900941),(1957,4169401049959085973511),(1958,4464472393944773500953),(1959,4169432575154934046737),(1960,68010268667072701447536797),(1961,37478951158555966760517654),(1962,554003234286264358),(1964,468430992672546863),(1965,4169432579004164341805),(1966,10773146266165894774788),(1967,47831507476487),(1968,508963938873499696),(1969,468412297619251205),(1971,4612194982365254754352),(1972,441403896880578610),(1973,140202833830071),(1974,572025877991931983),(1975,307043285439372167850207289372),(1976,140202632208508),(1977,66498779238544706290983045),(1978,68725584339004),(1979,4648854256392002174998),(1980,38387232118904810627211272),(1981,1459212464192790532),(1983,123709890871453),(1984,9076811514592278274198),(1985,1459209714809741316),(1987,131404458352765),(1988,139103322218702),(1990,47834460512281),(1991,4058752127206894723113),(1993,563009883046584356),(1994,140203907670055),(1995,19663732835),(1996,75264524615086170844102863),(1997,140204712886324),(1998,1253428),(1999,10268098612),(2000,426008),(2001,1085491220154228889),(2003,441397847553171506),(2004,33551455035462749084246022),(2005,117655865196629),(2007,1499188),(2008,1010193228048634083570570797104),(2009,15053115172981817532478),(2012,9445872508952139923632),(2014,77078356160951921304854741),(2015,139104395796668),(2016,69825297096763),(2018,1783487578738401321),(2019,127007888842916),(2020,1783494178157273166),(2021,1139543210366369956),(2022,222855504012178968679329153063),(2023,441397847553171511),(2024,3136315827283694764036),(2025,9445872480910432272541),(2026,30240126869509),(2027,140204712902839),(2029,68726725247027),(2031,3557171245),(2032,77077913376038260135559344),(2033,563003285440143392),(2035,3837138962656239214599),(2036,69827377356839),(2037,237713202851774116047855476780),(2038,77380144830938617283477677),(2039,4649011904371877355596),(2040,314466089934835922396606816260),(2042,4169432591649823129647),(2043,132504305901737),(2044,77380661380305078736838828),(2045,1384500),(2046,563000534983155748),(2047,442420),(2048,563017030140936269),(2049,990909029499961491),(2050,37480722203630075017469996),(2051,563001636575420442),(2052,51132995616845),(2054,1384502),(2055,10847144917140509089798),(2056,3837305613436785328133),(2057,1135030266232430748),(2058,633902378470275652120437309614),(2059,572024230469156911),(2060,117106310848599),(2062,4685981960860726591535),(2063,442408),(2064,10773137257317372592132),(2065,139104395952302),(2066,1315084628981489668),(2067,1315080231606091780),(2068,572025878663061566),(2069,572024227046481959),(2070,2292169807571370176393482675994628),(2071,508966138500735024),(2072,132504910110884),(2073,31435650361178962618818585),(2074,609133602643964089856338354214),(2075,2576175538829833489089161882615852),(2076,40135865606151),(2077,574473699433001609407595872390),(2078,98834371735454046510235724),(2080,37782363340203724858834988),(2081,567488191758958631),(2082,38083487882363923601915926),(2083,2555799030065094259274660068925462),(2084,508960090381033489),(2085,4464607518426269147177),(2087,633902075796053850299794325710),(2088,3800421130838347161625),(2089,8560226109437797523465),(2091,11073413173),(2092,572019281995980887),(2093,463901001746030614),(2094,9445588746437192319133),(2096,1085491219885859022),(2097,84023517686049007905202200),(2098,4575067281746162917404),(2099,4575076290594685100060),(2100,3837359658831538847752),(2101,2039832),(2102,1148557009979424983),(2103,4169401049959085973521),(2105,16980090932),(2106,53329065615377),(2107,38385719337267581029810204),(2108,391843407708102681),(2110,4132561604457372418052),(2112,1143997876691714056),(2113,8486403093895547002934),(2116,1085494518085132461),(2117,4612194969170645196841),(2119,9445881522747122237628),(2120,25692699257127271980384260),(2122,12684025909),(2124,126451958226985),(2125,74357830277398995616235721),(2126,140204712845519),(2127,1315081331319046148),(2129,9408979007059282010313),(2130,609133602681357481412095959123),(2131,307043285919005528165165137964),(2132,5756068777312087449624),(2133,860244157368016937),(2135,4169459609948582707241),(2136,807168341448901064183173947460),(2137,122608030015634),(2138,3837251556495415623687),(2139,10805813401),(2140,9445872513898600054941),(2141,3837283095438514397189),(2142,382843355815747613),(2143,1080990367828746281),(2144,1148557009375469774),(2145,40134322102289),(2146,572010485164662857),(2147,119860794851527),(2148,4169459613796068098093),(2149,2069028632356399463574783756935207),(2150,633902378027517761154866208951),(2151,29140413915141),(2152,3394583758416736870425),(2153,1148550411030552748),(2154,990909029500035219),(2155,4464621033075992297545),(2156,77380661402831324217852123),(2157,126447528517671),(2158,8486258962214796730392),(2160,9445881510652762874046),(2161,4169459613797410512944),(2163,1148550411634614491),(2164,9445854497302610878665),(2165,8523395679932775022742),(2166,3557064723),(2167,85768416796697),(2168,117108525670534),(2169,38388006895683750760710169),(2171,97926828689894800309157892),(2172,75566055071188231870718099),(2173,9408979018604690989262),(2174,9298113844446847803421),(2175,309521885379608566890307633196),(2176,8560307184677793996933),(2177,8523364153085176357047),(2179,247727118711201797),(2180,69825095983126),(2181,3579060193706555678737),(2182,9335178530960543686844),(2183,1153060609002856636),(2184,1153060609606721693),(2185,1139528367697231896),(2186,16980295892),(2187,126455112474729),(2188,123155772473377),(2189,9445746396616023728281),(2190,14905541203348301398060),(2191,2576175541549842782730036271595564),(2192,8707908162163903733966),(2193,436891499951816733),(2194,9298059818841827352626),(2196,88859811125191751070040070),(2197,4706091021635264702561671072637064),(2198,8523368657784918974599),(2199,77380661402831324217827543),(2200,963875332141465697),(2201,13429734148748377497644),(2203,21103969142102152850809888762241630252),(2204,534850851397385166723711402130),(2205,70125667467950870096281735),(2206,7969930299079092658311),(2207,37782068178787746623897644),(2208,72846304000439192561197189),(2209,85770296074293),(2210,572025879400980509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611480 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c4588e511285 0x5c429788cb057e 0x178c0c481eb0d26 0x15c42b78563080e) (w 0x33bc1be86370c1a 0x189c24783ad009e 0x13ec1b783d107b2 0xbc1f48f9d12be)) (q (w 0x94c3728d770922 0x241c366872881a7 0x241a107c963050a 0x376a149c8a70602) (w 0xbdc161ce4715b2 0x250c45b81951806 0x300a264c1771262 0xc0445881950586))) (q (q (w 0x5dc2648f1905f2 0x123c14988bb13be 0x191432e82bf041e 0x34c0548ce50d1e) (w 0xdf401783e91f3a 0xf641e8860d0c4e 0x1b9427d836f04a6 0xbe6bb895f0922)) (q (w 0x1692054c3fb0af1 0x34e3aa875f0696 0x58489c82bf0231 0x374405484a909f6) (w 0x123c0178d770922 0x1d541a4875e8233 0x622107c5b115e2 0x178c468802501a6)))) (q (q (q (w 0x1abc35686450cce 0x24d449b8879048e 0x183408c820f11ba 0x108c2128a491a72) (w 0xfa422d842708ba 0x14bc25483fb0152 0x1b9437086db06de 0xbc6e88437091e)) (q (w 0x3862069cd770922 0x2f4c14288450da2 0x24d449b88af0602 0x3864174411991ba) (w 0xa140b981770da2 0x8fc7fa420f8512 0x1c946d78ecc84a7 0x21ac1f582cc8527))) (q (q (w 0x1abc5bc824713d2 0x22b44aa82530526 0x83c18082f905fe 0x228c45984370902) (w 0x233c08c898d1162 0x183431b86270062 0x3ac413f868f001e 0x3744247836f01a6)) (q (w 0x34e6bb8491005e 0x1b9427d836f1365 0xbc6bb895f0922 0xf544da90c684ff) (w 0x2aec88642c38dca 0x1b841f4899507fa 0x199c46842cd8922 0x21dc12386ad0ece))))) (q (q (q (q (w 0x6c3ed88db125a 0x2c02174c48f119a 0x251c4a0887f048e 0x11e443b434b91c6) (w 0x6c3ed88db125a 0xba452088d10696 0x1aba174c48f0db6 0x236c4968877048e)) (q (w 0x1094174434b8036 0x189c166842708ba 0xb0c306863b0c6e 0x257c27d836f01a6) (w 0x35dc248802f086e 0x24ca017cf9d04fe 0xbd43568bf50cce 0x21dc322820f048e))) (q (q (w 0x1f6c1a588db125a 0xfec23f90130036 0x263449840d3886e 0xb0e494827f915a) (w 0x91c12982930d5d 0x22cc435860508a2 0x263417c88b11146 0x11447644247942a)) (q (w 0x91c4a48881116e 0x46608c893a848f 0xe644ca82c3048e 0xc429780d307a2) (w 0x158c6e8805c81a7 0x1d4500836f19d2 0xbc7068d77001e 0x11745e1405d89f6)))) (q (q (q (w 0xa4e4c688a0848f 0x265408c82c3919e 0xc427d80d3048e 0x189c6b240d380ea) (w 0x265428f80a88233 0xe7455684d507a2 0xb3603a84fb021a 0xb441668ec301a5)) (q (w 0x17403a811910ca 0x13ec7068d77001e 0xdbc01787011402 0x34e16a88cc80bb) (w 0x32fc1ec405d80ba 0xb3672785b88233 0x10dc2978701118e 0x383408c847508e2))) (q (q (w 0x18dc0178a011aee 0xbe1b784fb00ba 0x1764428ab110d5 0x4664408dfd1139) (w 0x22bc43c8dfd1129 0xba685485b885a3 0x154017898d0231 0xfa42ae82d100ba)) (q (w 0xfec238847508b6 0xf541e78055086e 0x14bc31b802f06de 0x4664c688a680bb) (w 0x344c37d89df120e 0x12442908a2113d6 0x3f1c77a81710af2 0x12dc00d9013075a)))))) (q (q (q (q (q (w 0x49a168c5a700ba 0x4a21a5c5b91456 0x4a66ca836f1ab6 0x22741a5c1570695) (w 0xdbc450898d0252 0xe662978637005e 0xe64456834b1125 0x18dc017836f05a2)) (q (w 0x15944dc42d18a5e 0xe660b88ef08697 0x22bc80983ad1f8e 0xb441a5805d1276) (w 0x10b43c386c48697 0x82c0c483e903b6 0x1b6466d85dd003e 0x33a4238863706de))) (q (q (w 0x36ea0edc8470ac6 0x74042420b8f0e 0x17346a7816f1442 0xbc1b78cbd0416) (w 0x1e1c42384710c6e 0x82c2ea909a8417 0xd2c674856303b6 0x353c51041db80ba)) (q (w 0x82e1b7807f003a 0x177438386450589 0x2ff44c586d9127a 0xb1619c848f06de) (w 0x147c2bc83992061 0x82c62982c50697 0x4a449d8deb0c6e 0x76c19c802f115e)))) (q (q (q (w 0x30c162439985a2 0x451449e40c39bd6 0x191435886b91cca 0x30c00780290bca) (w 0xe641ec80a90a3e 0xce4094893b115e 0xdbc16881db1bd6 0x136c46640c38c6e)) (q (w 0xa41ec85e50d72 0x37ac31b836f003a 0x22d450c894e83b7 0x28ec4c5894d1272) (w 0x37ac01781db18a6 0xd2a0edc48f0672 0x622162c3390252 0x18dc64d8adb03ba))) (q (q (w 0xb1445a41dda062 0xf6400f81dd129a 0x147c2bc80a92062 0xce41cd812903b6) (w 0x30c02e863706de 0xf8c77a83ac8153 0x30e06188cc8253 0xb4c3c084b121d1)) (q (w 0x1af20edc63706de 0x76c80986510eea 0x40ec1d683c9085a 0x17405480c301e6) (w 0x15e202ec63706de 0x1b9403b836b108e 0x33b4510834d1ade 0xdbc02e800919fe))))) (q (q (q (q (w 0x3b202ec637005e 0x12d437284932202 0xbc1b7805d095a 0x358c1f4405d8c6e) (w 0x2d34007836b00ee 0x23d447886e50922 0x17431b836f095a 0x3c22d83908153)) (q (w 0xdbc24983e9169a 0x116c89d40c38c6e 0x25fc51041db87d2 0x15c42af81db0186) (w 0xdbc31b805d0152 0x7741058c6c83bb 0xdbc02e80a90abe 0x30fc007405d8c6e))) (q (q (w 0x288435b86e503b6 0x323431b80e913b6 0x3a054c36f00ba 0x7761b7805d191a) (w 0x76e0ed84671351 0x82e61f86e5131d 0x82c1b781db03b9 0x22520edc63700ba)) (q (w 0x2f7c46e41dd85d2 0x77416688af10f2 0x33a4054802f086e 0x3c4d484750a5e) (w 0x12b464686370416 0x76c248836f00ba 0x2a0c56e88fc858b 0x3b6435d8290859b)))) (q (q (q (w 0x26a40228051058a 0x2884646820b001e 0x18dc02e81db0922 0x393c43c405186de) (w 0x10dc0ee81271d32 0xbc02883d500aa 0x12b42978ce90152 0x3c4d484750922)) (q (w 0x174646820b03b6 0x21b2028c36f0c6e 0x333202ec88702b6 0xfa4854849101d2) (w 0x3a466e40a9805e 0x55c0ad886b07d2 0x172054c36f0152 0x221a02ec475005e))) (q (q (w 0xbc23a805d14b2 0x161407488ac80bb 0x381c01485b70312 0x13842dc852f0a8e) (w 0x1ac40e980ee83b7 0x18dc1b78fc716a6 0x3be02e8051078e 0x21ec0eeca4f056d)) (q (w 0x16146fb85b702b6 0x82e78988c511ca 0x23940eec1dd1bed 0x3c4c1058893112e) (w 0x11d421b84e1005e 0x8740b8805101de 0x1ac44d3420b80ba 0xa463b8875b18ca))))))) (q (q (q (q (q (q (w 0x56c43d832f10e1 0xaf4148857d0b6e 0x23147fb8437066e 0x11d431b802f110e) (w 0x14427080ef06de 0x82c468805d043a 0xa4619b87568417 0x221c456896f114d)) (q (w 0x2a407485b90a8e 0x2a6270802f1c0e 0x2a42978a5d11a1 0x56c44f40a98286) (w 0x50e52e85b91106 0x98c704815b10e1 0x293c134913684c7 0x225c44f888d0e0e))) (q (q (w 0xaf42a185ab04c6 0x3ccc0a18af10b6e 0x7840c582910152 0x1aec35886b90a1e) (w 0x179436f83e90c8a 0xbc1058cdb141a 0x119c23a84370c6e 0x1747fb83cd08b6)) (q (w 0x14427080ef06de 0x3be683889c8153 0x6c449815b10ed 0x5c44e140ef81de) (w 0x19447e58ed90bba 0x14bc467863706de 0x3bc02e84370b72 0x14427084750152)))) (q (q (q (w 0x116c51b88c7005e 0x17602884f308ce 0x2a602884f3118d 0xaca077c57d18c9) (w 0x10e1e980430082 0x1b7c38c836b07d1 0x13e0278c1c8287 0x7c400781af1579)) (q (w 0x27fc2f88a3c835f 0x14cc7048a8f137a 0x40a452e83290a86 0x233c105c0ff0b0a) (w 0x98e32886450d32 0x65459181f7148d 0x2ac0fb824c8523 0x5c414e81cd0396))) (q (q (w 0x28f47e38c771746 0x18dc34c8291112e 0x2ae2c28b19005e 0x1204703828701d1) (w 0x31dc3fa81710532 0x2ac86e86171f8e 0x3bf44b689571bee 0x151c2a18533110a)) (q (w 0x22744448a5d0a5e 0x18dc1d7858504c6 0xbc32886450152 0x381c4ef80e88157) (w 0x28f40b8840d146e 0x18dc34c83af1a7e 0xa42131c05109c2 0x255c19482630c2e))))) (q (q (q (q (w 0x39a2148cb191666 0x30d41c7904b0e8e 0x1b6c6918a368533 0x24ac69f85d503b6) (w 0x194c0548637075e 0x138432889310caa 0x185c14c41db80a2 0x31cc2d5880b03b6)) (q (w 0x3bf414885a90b0e 0x151c2a18533115a 0x24c446d8a5d0a5e 0xbc1d780ab1126) (w 0x1914054805109c2 0x44da055c6510ca6 0x1c1c13481ab1e66 0x76e52e85330a86))) (q (q (w 0xbb2148c0e90c95 0x161c63985ab220e 0x2ccc33a82628533 0x6ac0ed829914d6) (w 0x22b477e82f50522 0x14bc2a385430a66 0xbc449893114ba 0x1914054805109c2)) (q (w 0x2ae05586510ca6 0x1a64017820b110d 0x76e05480ab0c8a 0x2a3c4de85f11285) (w 0x227407f8c3b1c12 0x1944055858503b6 0x2ae0548637005e 0x17940b889df1db1)))) (q (q (q (w 0x76e31b836f0156 0xdbc05590570bc9 0x414c2fb420b8c6e 0x185c131c195039a) (w 0x3482148c8db1256 0xa6607f8617032a 0x2d0c4de81931f51 0x1c1c6dc9001151e)) (q (w 0x3fc2c282991286 0xb1600d83af1176 0x221429780e91ce9 0xb1444e81411002) (w 0x82c148801b0b0a 0x17942e8817103b6 0xdbc05585dd16a6 0x1442708637005e))) (q (q (w 0x2322055c0a900ba 0x17431b836f04c6 0x250a0a0d1171176 0x2d0c2f789911b8e) (w 0x1b4407f8aa30546 0x3ce20edc6cf0d92 0x72c2a185331c66 0x255435987270e52)) (q (w 0x225c86e889d032a 0x177432281db1112 0x1b2436785d11bc2 0xdbc1d781410da2) (w 0x6c01780a90c6e 0x8ec3b886c48283 0x19941e98055039e 0x6545e085f506fa)))))) (q (q (q (q (q (w 0x222444f889721ba 0x2a8c2d5808083b7 0x382415186d31fb6 0x436c45d408181fe) (w 0x76c46786450102 0x5c450685e50ba2 0x18dc017836f0282 0x6c05580a900ba)) (q (w 0x115c1138c128283 0x18dc0a088d118ae 0x50614a80ab00ba 0x23120edc6d918b1) (w 0x50602884e10282 0x82e02884e11189 0x782113cadd110d 0x62c091805504c2))) (q (q (w 0x89c44388cf0102 0x17431b85e50c8a 0x2a40a0820b0036 0xdbc017805109c2) (w 0x2324077832e8103 0x8742ea86d9119e 0x2a40178081110e 0x5041b78ff70156)) (q (w 0x2342040c20b0036 0x30a040c0810156 0x415c10e40ab8922 0x2040a08637141a) (w 0x30e28f8cca8103 0x4032077c02f110d 0x1dc43ab41418102 0xcfc06183e90d06)))) (q (q (q (w 0x14bc52e88d10dbe 0x191432a88bf119e 0x40c47e58a0d0bca 0x20431b836f19b6) (w 0x1b041aa86bc8417 0x8743228104843b 0x62400f83d3085a 0x50402e863706de)) (q (w 0x41610588d10a5e 0x217437d82a71a25 0x273c1d6852104fe 0x2a4468810507d2) (w 0x7c1e98129094a 0x138402e863706de 0x82c0c4800900a2 0x10ac66541058282))) (q (q (w 0x4a408280c307d2 0x624004801f07a6 0x174270863706de 0x30e0a0820b00a2) (w 0xd5c02080c9001d 0xf4c80991310566 0x1dc44688a0b0d2e 0x1b1c33286d90dce)) (q (w 0x3a0c1038b8b0bba 0x422432a8e9f0402 0x18dc1b780c303d6 0x2a402e84f309c2) (w 0x504105802500a2 0x22fc34c83af04aa 0x6c46240258102 0x22fc0128fae8187))))) (q (q (q (q (w 0x20445f40258102 0x32f434181da8103 0x8043b886c68193 0x18dc1b786550bca) (w 0x13c021410580ba 0x8e402583d28087 0x1a1412881a500ee 0x9e450681f10312)) (q (w 0x18dc1b780430dce 0x41419f86f700ba 0x27ac159404b8102 0xcfc37b818903a6) (w 0x12c08b8081020a 0x1de017805109c2 0x325a064c0c90759 0xf4c0eb81b50ee2))) (q (q (w 0x1b7c37382b30192 0x12c08b8077141a 0x138431b802f06de 0xcfc37b805d00a2) (w 0xf4a025c081020a 0xa400e8a0d0192 0x18dc1b7804b0012 0xcfc02e805109c2)) (q (w 0x1e6a025c081020a 0x18dc082804b0baa 0x12e02884a70102 0xa432a82bd0311) (w 0x18dc1b78a0d0bba 0xc9475c40778102 0x24c406b800f0086 0x20402e863704fe)))) (q (q (q (w 0x270c01486e70db2 0x138402580a911a2 0x941b7817100a2 0x622064c0770bae) (w 0xc9407a8e831382 0x1d243a6897d0cca 0xa1c36680c90b0a 0x1dc040805d0c6e)) (q (w 0x12c468802902e2 0xc9402140298152 0x221406b874d001e 0x1c1c37386d9131a) (w 0x1dc040805d0c6e 0xdbc0148fcb113a 0x14427088930b0a 0xbc025889f0152))) (q (q (w 0x39c4c688848193 0x2a4017889d0192 0x3261b780291f96 0x22e445881dd14b9) (w 0x39c2082c98d1e66 0x16140ab8bb112f6 0x4144a88943116e 0xdf41d68e2f081a)) (q (w 0x7407383d304fe 0x9fa08bc0090022 0x10c00780d7020a 0x32408b88cf161a) (w 0x3f2c2f286450caa 0x1b6437385d50052 0x18dc1b7804b00ee 0x2a402e805109c2)))))))) (q (q (q (q (q (q (q (w 0x3e3c3ef40298102 0x150c17f83e1056e 0x297477e86170a66 0x24c449588db1e66) (w 0x10b475588d11496 0x7c1e9837d197a 0x19542068d230012 0x2ac0c086450ca2)) (q (w 0x1b6c3708481146e 0x381c50685dd06d6 0x18dc1b780291cea 0x2a402e805109c2) (w 0x2047d78081004a 0x7e02884f9119a 0x91a012c0d9001d 0x2d8c012402980e6))) (q (q (w 0x2bf426040259bd6 0x10e2c186690716 0x5e2025c5851379 0x3bbc143405199f2) (w 0x1dbc696405d837e 0x31c43a28b9c80ef 0x21244288aab0f2a 0x7fc392864d218a)) (q (w 0xc6c0b28f728103 0x1bb43b040a98ae6 0x32601e8e848157 0x297480082db0101) (w 0x1c1c4ab82050a7e 0x4162cf90fa8103 0x19244f4904118a9 0x188c42f41179dfa)))) (q (q (q (w 0x112c6bd41298196 0x69622590d68283 0x29b20dac43b0d49 0x5c450941d39f26) (w 0x75e2ee85df06b6 0x13a426584950755 0x396c7aa41db8de2 0x431a0eec66717e6)) (q (w 0x1b8426985c508ca 0x1b244048c9e8403 0x81e623874b0f2e 0x3d52105c03b1515) (w 0xfa210ecbf1042a 0x76a113cb9716de 0x13720edc0f307ce 0x44637e84970222))) (q (q (w 0x5e4242835d19f1 0x29b424f84a30032 0xa940cc83048473 0x26120ccc0fb1116) (w 0x128a123ca530072 0x3704831426386ba 0x12143eb87a71dce 0x128c1f68af684f3)) (q (w 0xa463338bb284ff 0x1372153c44b1edd 0x1b8438a83fd218e 0x27bc39e85cb0dae) (w 0x3d4369849f0a5e 0x22343bf82a5053e 0x42d2162d0730112 0x139c2e142d18c42))))) (q (q (q (q (w 0x23145b38bca85a7 0x221c017911485d3 0x1b842de84d285db 0xcfe39b873d0dae) (w 0x169c17689a505a5 0xc2c09d42d38efe 0x139c16440cf819e 0x2c437413b8efe)) (q (w 0xf5c02a811e8593 0x17641eb42ed8c7a 0x34176808507a2 0x3d40a982c9062a) (w 0x1164118808b0486 0xa5432e813b072a 0x139c169811b0efe 0xbd44b19072810b))) (q (q (w 0xe54045833f0463 0xbb604284e70efe 0x4ec2b482310e79 0x44543bf808505da) (w 0x1dfc8398872810b 0x8c604284f30aca 0xbb62798ce91b0d 0x35ac8888c1901d9)) (q (w 0xbb437084931ba2 0x8c450f8ce91a02 0x46c042856509e6 0x482042c77f05a6) (w 0x54c14a8597059a 0x3b63bf85651c2e 0x3bb4118cc5309a9 0x3b42e28423051a)))) (q (q (q (w 0x159470b81692236 0x1b845c640ed8efe 0x159470b80ed095e 0x30c26780ed8efe) (w 0x1dda076c0ed09be 0x1dfc27a8e17069e 0x108c118428d8aca 0x137c5f485c5095e)) (q (w 0x224c2cb8eed091e 0x3b4146889b0036 0x3b63bf85652236 0x8c6443818f05d1) (w 0x6541e18b6b039d 0x1c0c30680f3112e 0x13a41218a430de2 0x226c4d180850efe))) (q (q (w 0x8c611880ed2226 0x3b4118818f2229 0xa361f288cc8463 0x1d2c3a7851b0b19) (w 0x3b607688c2859b 0x48c36b86e11bf5 0x21b417a80690e72 0x172c2308423050a)) (q (w 0x14bc86842d38b2e 0x8c4206826905a6 0x3b60768b670efe 0x54c0b790c310d9) (w 0x214460823101da 0x195c84a873c81db 0x2df2118c77f0ad2 0x352a118c23101da)))))) (q (q (q (q (q (w 0x2d6a169d0950efe 0x425416983e90ab2 0x3e74076c0ed0efe 0x6c3bb88cc85a7) (w 0x230c0769073118a 0x32146d8800e85d3 0x397c77684df1bda 0x27bc36b86e105d2)) (q (w 0x41cc3bf88c30aca 0x2c3c10042e981da 0xbb637086d70b2e 0x3b4839877f0f61) (w 0xa0c07689ef05da 0xa0c1a142ed8efe 0xc2e17685690efe 0x1b5c3978c5b09a5))) (q (q (w 0x125c83983531692 0xfa459b845f01da 0xa0c17685690616 0x35a45a443158efe) (w 0x3b48398315001e 0x3ee2185c77f0616 0xc2c1648e731596 0xb4c14a83e908be)) (q (w 0xbb42b4877f0506 0x22645ba88688593 0x3d4091830b911e 0xc56521842309aa) (w 0xcfe52181270615 0x338418a85cd02a6 0xb2c16980851176 0xfa4121859701da)))) (q (q (q (w 0xbb42b482830592 0x90e0768ffb0efe 0x2332164c0ed1ff5 0xb42176c0ed0596) (w 0x10342978d850326 0xbb416488bb05d2 0x36140c982c4862b 0x14bc16980ed21a2)) (q (w 0xba412185bb0b82 0xd6419282c91176 0x90c2e083150476 0x3b4206877f20e6) (w 0x15641f480851182 0x5bc19f42438ad2 0x1c5483987b0858b 0x1dfc076824313de))) (q (q (w 0x2140a982c4862b 0x22ec07682cb05a6 0x37ec15642c58592 0x172c23084230616) (w 0x21416982cb058a 0x90c4f786e10dae 0x22ec310877f01da 0xc542cb82ed0592)) (q (w 0x3b483982431b52 0x11845b986ae855b 0xb142cb85cb086e 0x19741f48ce11196) (w 0x1c5432282ad0ca2 0x22ec12189ef0e7a 0x2143bf82cb0592 0xba2042c0ed20e6))))) (q (q (q (q (w 0x294a042c08516ce 0x53a076c3292056 0x1bfc28a4243827a 0x162c20c42ad8376) (w 0x22ea162caa50ce2 0x14bc31542c989fa 0x83c4fa8e8085a7 0x1b44135826d02ee)) (q (w 0x83e30c82850512 0x2b12174c53f1499 0xd489442ed81ee 0x1f241768a8b0246) (w 0x4472185d09f0f7e 0x23ea18ac3290356 0x43f445b433f9902 0x2b8447d434385f6))) (q (q (w 0x249c1b189328697 0x23ec01088fc869b 0xe6c172434f91fe 0xd5e134830a86a7) (w 0x23f21c8c52f142d 0x1b0a1cac0850112 0x438486c4399971e 0x2cca1d6c6f521a6)) (q (w 0x101c5fa43c98afa 0x230a1e6d0731f36 0x363c00743d18a7e 0x242c2a088a887a7) (w 0xff62be8b1887b3 0x1e4a20cccb30ebd 0xbc46044599bae 0x118630e808c88b7)))) (q (q (q (w 0x29a232c60f0119 0x96c57580b90852 0x1e603c816b03d6 0x29e2b5846b1d35) (w 0x1b120b5cb4f1191 0x19f41d48cc70846 0xea631187711c26 0x32c3118afb07d1)) (q (w 0x23a436f8d8a8847 0x399421144298b3e 0x108e66387710cfa 0xcf419d8a7b18ad) (w 0xea46928142867b 0x1d5c36f84230c46 0x1dc433e86f3067a 0xdf40c58edc867b))) (q (q (w 0x119e07f86010c06 0xfa223ac2db188d 0x974108447993ee 0xc76275831c8423) (w 0x405a23fc41b0a55 0x36040e844919cee 0x12963238bda892b 0x318206ac0d502a1)) (q (w 0x34442c644a786b6 0x12c600f88c08953 0x2cc225acde910d9 0x12e2260c8fd0036) (w 0x302471444b980c6 0x7ec66a82391b0a 0x186c5368a391c76 0x19fc60481228993))))))) (q (q (q (q (q (q (w 0x121c1ae88151b0a 0x127c2518d1119aa 0x3672265c61b1c76 0x190445d44cf8dfa) (w 0x13d64f688aa89b7 0x22f227cc76b0a0d 0x1e4c0cf44fb8fb6 0x13f637a912e833f)) (q (w 0x2cba283c76f0b35 0x1bcc682450f89e6 0x146e37a85268a2b 0x33228fc46f0c61) (w 0x139c26640cd8b3e 0x148627589ac899b 0x41b2293c0f31ab1 0x125c2f4452b8e26))) (q (q (w 0x15a63098e188ab3 0x248a2b7c76f1ff1 0x184c12945798dea 0x1e6004807884a7) (w 0xc6213ec28304f9 0x86410e416782ce 0xc663378d1c843b 0xb121d6c3370759)) (q (w 0x5dc6ed42c58716 0xd7e30a835e8717 0x34ea100c6d70401 0x36c4e845838e42) (w 0x95e12b88ba81b7 0x22ea12cc2591175 0x97c45d424f849e 0x98613088ba84bf)))) (q (q (q (w 0x22ea2cdc6391175 0x18f445d45a58c52 0x16f631788ba8b77 0x22ea2e0c6331175) (w 0x3fec45d42bd857a 0x94612888ba8b87 0x22ea041c0831175 0x77c45d407180e2)) (q (w 0x69e0d388ba83bf 0x22ea0d4c1a91175 0x60445d417d82fa 0x1fe03f88ba8303) (w 0x6da0f0c1e11175 0x6ec0d941b78376 0x6260dd81888367 0x21a2ebc1bb0c85))) (q (q (w 0x6ec16c40878376 0x90e00682428377 0x2dd216cc08d1529 0x1a6415645d98d32) (w 0xbfc7598efc855b 0x139c6e883ce8bd3 0x18063228fda879f 0x1ca2302c44d077d)) (q (w 0x178c32286138e3e 0x6ca2f1c28902e2 0x293c56a422f845e 0x3cb412286768c33) (w 0xe146e0900f02ea 0x131c6ea8ac10d96 0x1f3426181031b72 0x44243eb8855102a))))) (q (q (q (q (w 0x4c143410381fe 0x5f40f044c78246 0x1b4c84841e184b2 0x12841f983648c53) (w 0x18be1a090108c57 0x3d4c318c14519b1 0x40e4176878b0242 0x18e666c875c8c67)) (q (w 0x16a431dcbf313d1 0x18f638385430b0e 0x94612c825103e1 0x190632983750bc9) (w 0xdd4462848f1af1 0x166c36346438ac6 0x11ac32982610f0e 0x1976043822a8c97))) (q (q (w 0x2d20dac6690369 0x1d6201fc0b9007e 0x2a2a331c75b180a 0x1b3c07f8aa30bde) (w 0x7600e80868bdf 0x154412486471e0d 0x1f7c3ca88330fc2 0x154657388ce810f)) (q (w 0x12bc16784811dc1 0x2f42d2466985f2 0xf042ea85df05ce 0x191c34e81710a2e) (w 0x19a477e8a2d148a 0x3b433385831192 0x6ac16c835b0842 0x13dc68a856701be)))) (q (q (q (w 0x230c46088a10e0e 0x8439888cf1196 0x2b5205ec2690b4e 0x145e4ab82e79e4a) (w 0x160e3838aed1bde 0x12ec5c484bf0971 0x3c9473644b98e0e 0x233c25c870715da)) (q (w 0x1a643988887026e 0x2a2415e44b99182 0x2fc480b88bf0436 0x1c1c44384b901da) (w 0x12e64608137119e 0x2bb4334cf2513d1 0x1a404346758e0e 0x1c9c8a28f3300da))) (q (q (w 0x19d432390011712 0x37bc3838aed0842 0xf740818582810f 0x230421084b9010e) (w 0x4dc3988887119e 0x13ea043c6990a02 0x40e25b81ad0036 0x1614782853312b1)) (q (w 0x228485b80bd118e 0x4dc46788bf0aa2 0xafc21080870d32 0x1e5a043c8c1010e) (w 0x2d2c53940bd9e4a 0x189c2ea8691084e 0x6b61cd86f91846 0x48a1eac37307a9)))))) (q (q (q (q (q (w 0x347a01bc0370076 0x157c24c4421939e 0x12662ca84211086 0x11e6066884308f1) (w 0xdf407a896711fd 0x167c4b28d451992 0x225449a851b07d2 0x24a437a891d091e)) (q (w 0x2fba25cc90f0c36 0x2f0433286d11822 0x339a27dc1951652 0x604568450199a6) (w 0x44aa0c0c5a50baa 0x24da2a8c5c10736 0x6b22afc90f003e 0x39fc25745839b1e))) (q (q (w 0xe8c4ca89988ceb 0x2f3a1d1c48f1aa2 0x2b2c1d185a30862 0x11145bd43a38ca2) (w 0x1a162b98cfc8cef 0x2dfa280c48f0a01 0xd7e1c2835f15be 0x1e2347c24f03e1)) (q (w 0x644ef40798122 0x258c17c838a8123 0x1054261438b93be 0x29c435244c5898a) (w 0x372c7f54693a116 0x1ade1fb8aa88d63 0x1ae60d485a510b1 0x24dc49e84231269)))) (q (q (q (w 0x183c30a855e8847 0x1bd470a455f926a 0xc341fd82288d77 0x1c4c32b89e50e6a) (w 0xc3635d8cba8453 0xf1e6cf83c71c89 0xfee1f4859d0c49 0x1b12312c361157d)) (q (w 0x187a32bc6831b7a 0x3efc71646bd803e 0x188c3288a0713c2 0x37b447346c19596) (w 0x29b417a81711d2e 0x126c2a086511472 0x1b9e00f89188dcb 0x69e2de81a71579))) (q (q (w 0x261a376d0730e6d 0x14ac4ca859d14ca 0x14540f746fba13a 0x1c060ca87d883df) (w 0x2cfa381cbff2181 0x224480472f8b2e 0x21404488f88e67 0x21404488fa8e6f)) (q (w 0x14547c4820c8e73 0x2e52106c5990dea 0x27846ff82f506b6 0x1d5e8878d568e8b) (w 0x1b1a0c4c02d0311 0x9662cd865504b2 0x1bd42cc88eb1b35 0x212c4e4800e8ec3))))) (q (q (q (q (w 0xb1e53a82c68eef 0xfa23cdc67d1fc2 0xeb23d8c4fd0a42 0x219c1f4847d00f2) (w 0xc742758c4d0a42 0x5bc6b640798b32 0x6141bb8b86875b 0xc743d841858cc2)) (q (w 0x1d6c216876086ef 0x166424784df0bfe 0x19860b48e5688fb 0x15e618e857907d1) (w 0x3a7435a804503c1 0x156c4188e651c8a 0xbd410841e18b32 0x17941ad8405172a))) (q (q (w 0x23ec2cd817d0caa 0x179629085788ab7 0x1ad603b8c290eb1 0x22c23e4c6f50b32) (w 0x39523ebc94315ce 0x199407a87d992e6 0x3bcc38082a506fa 0x41723fac599032a)) (q (w 0x35d41f4480182d2 0x20c627b816d1daa 0x9846098afb1a51 0x20ce33e90e70b7a) (w 0xa3a420c65b0d85 0x12b42df83590376 0x258436184030966 0xfa463c856308d6)))) (q (q (q (w 0x314464986e10e36 0x20cc33e90e71842 0x44c0278e54851f 0x1b8c2b78185001e) (w 0x166458b85590dc2 0xcec03b83e90dee 0x433c67b404f9ed6 0x6164a986d30912)) (q (w 0xfa21fcc3f907d1 0x5b459b8b39014e 0x17242ab8dd0814f 0x143c43184f30b9a) (w 0xdc450d85ce8807 0xfea045c4e70116 0x34242cc90d309a2 0xdc626d82611b26))) (q (q (w 0x21c21fdc6371fd9 0x232a259c88d1bd2 0x5f42ef44d1803e 0x23447e450f8cbe) (w 0x7dc7ad456f91f6 0x121415383c08b7f 0x277c25184a10026 0x18cc3df42a78122)) (q (w 0x32cc2694633a13e 0x1d643ad86e11ad2 0x144c7b4465f8dea 0xba419184a28dc7) (w 0x231237bca6d0647 0x335402848438042 0xa2436686d115da 0x256c6d38f75050a))))))))) (q (q (q (q (q (q (q (q (w 0x6d43928e3a80a3 0x28c1f441b599aa 0x28e01f80b7012a 0x117c34182d30a0d) (w 0x87c74242d387d2 0x3f5c0ab8788843f 0x228222fc8cf1142 0x1c4c84e83e90aea)) (q (w 0x146c77388cf0ece 0x143480f8887118e 0x21e2283c6ff13ae 0x132c0a0457582ca) (w 0x230446587898a7e 0x275c4648887118e 0x24425145078a0e 0xc3618688ce908f))) (q (q (w 0x2402425cea91141 0x166c1fc4859857a 0x277c11c8171081a 0x146c13082691bba) (w 0xc3480f853f0ee2 0x141c4eb86ff0a1a 0xfe646388c10b86 0x1cfc19888f3119d)) (q (w 0x3bec21b86a48a0f 0x14bc29b87250372 0x14417f81b50472 0x3aa448188a712b6) (w 0x21642cc82bd1e4a 0x1462e18dd30a0e 0x277c4b182690c65 0x141e0ac84a28373)))) (q (q (q (w 0x1a3a319c085119d 0x1d641ac871b04ae 0x17e02f8b3c8d1f 0x66c0da90410471) (w 0xc9452988cb1192 0xbfc17c81d50d1e 0x2b9c443896305ea 0xcdc71341b58ee6)) (q (w 0x216617a83110e56 0x14431981b50b85 0xddc6e985990dea 0x14646083f90ee6) (w 0x156c19d864b0f91 0x1442cc90d30ee6 0x78416941b587f2 0x261452980f50316))) (q (q (w 0x5a43308801064a 0x1bd444e8ae7110a 0x434c0f582610ee6 0x7862f287030b32) (w 0x442cd86551d8d 0x22840cd86611956 0xc945d68a531192 0x2b9c79281d50d1e)) (q (w 0x277c17a8171119e 0x6d413481e112c6 0x434c0f987730dea 0xfe402887030b32) (w 0x4646185c31182 0x2e4a028c66517dd 0x2e820dac09115fe 0x78629985430e4a))))) (q (q (q (q (w 0x243a169c6e109a5 0x2344c489350c2a 0xe5c4618011118a 0x377475340118022) (w 0x2c74090437784d2 0xd941da817887f3 0x156e208827e86cb 0x22da2f2cee71141)) (q (w 0x192e49d89071dce 0x24b23e4cee71161 0x21761b187db0c1e 0x1bda42fc5d1144d) (w 0x34da37bc907067e 0x218e37b909d0642 0x1c4c84e84fd2171 0x2941f448658ece))) (q (q (w 0x277a052c71914ee 0x2194467853f0646 0x231c00885bb10c6 0x29b400c84a28647) (w 0x423a437c53f06ae 0x21ce3b3909d09fa 0x1b3c0bc8ca917d9 0x128c24f8cd90122)) (q (w 0xbd40fd88730686 0x22fc134896313be 0x21fe19188cb0c1e 0x21fc44b87c91201) (w 0x24ea3e4c32313ae 0x258c75482f510e6 0xc8c3e488ff115e 0x24aa3e4cfab0647)))) (q (q (q (w 0x183c42e8553159a 0x154e19188cb0f92 0x154c49a84651251 0x1772191c8cb0646) (w 0x101c36f84010b76 0x5a42e282330af6 0x139c27e84cd1ba2 0x231437a89830b32)) (q (w 0x4419187730042 0x2214754889c8467 0x8ce15e82328647 0x170a200d07310e5) (w 0x34f2119c8c30466 0x258c4ef8f2505fe 0x15ee0ab89c68aa7 0x964192846d078d))) (q (q (w 0x167438c90d30eb2 0x9846c98c3307d2 0x11b637a877109b6 0x16ca3e4c9d7110d) (w 0xd2c0ab85b90ab6 0x11b447f8863114e 0x1f24119801109b6 0x26247c6834e8697)) (q (w 0xaf43e4834b118a 0xd2c1b888428697 0x230c11987710022 0xe9c11b40118b86) (w 0x12602486030c0e 0x832119c6a10add 0x13bc23c420d8eca 0x20e1cd85c10106)))))) (q (q (q (q (q (w 0x2d8424b812b001d 0x399c1cd835316aa 0x38b46d6412b89ce 0x1e6c47490608697) (w 0x1dbc2cc8d270dbe 0x112c8164353a1ce 0x16940084371836a 0x1674190857688db)) (q (w 0x3b942958ceb13ca 0x1f22190c7670a2a 0x179c30d81b506ae 0x230480f88cb0022) (w 0xc844674479918e 0x218c45344db8022 0x442e082bd1d52 0x128c048830a8a2b))) (q (q (w 0x14fc2f38269110e 0x11e404184db0a2a 0x2b8c23cc8c70022 0x8ce15e823289b7) (w 0x8cc2e082bd0ded 0x23fa119c7210022 0x11e41198515857a 0x21bc449423389b6)) (q (w 0x3bac494452b9312 0x8cc4eb852b112a 0x442f3847909b6 0x399421483e88467) (w 0x8ca214c67d0ee2 0x1e2119c011067a 0x20e3b988330106 0x641538507220d)))) (q (q (q (w 0x252448b81630372 0x170409542a793be 0xa9e153889c8257 0xc2a19ec083110d) (w 0x3d463f837d0c5e 0xc9452989850316 0x230417a81d50d1e 0x3aa4134833d12c6)) (q (w 0x166480f8085054e 0x179c37987731066 0x8cc42180830256 0x4ac398846d0022) (w 0x8cc3b988431066 0x2bec21440118022 0x9843b8867d0b7a 0x230c00885c28107))) (q (q (w 0x4ae33b86a68023 0x1d620eac19705a1 0xc9407a837d1be6 0x1bd4762905b1de6) (w 0xa1c6f284a28467 0xb461c48f4a854f 0x41d422f8bdd1fa5 0x405411682bf110e)) (q (w 0x22fc3b383311c3e 0x1bd400887210e7e 0xc2e43288a0845b 0x19942fa86cf14c2) (w 0x6547628325199e 0xd8c462861d0dea 0xd8c462822d1192 0x2da116c8cb0022))))) (q (q (q (q (w 0x367c1e38e450796 0x2c5403d8a28867b 0x1d7c5cc8ddf067a 0xcec37a87190a12) (w 0xd5405c436382ca 0x4441e58e948173 0x1ee03d8073001e 0x8ac05c811301d5)) (q (w 0xd8c1f4809508d2 0x2da05cc1650676 0xcec075843306aa 0x3aaa05bc45d02ca) (w 0x2cc12d8ddf014a 0x2dc58a808f17a2 0x1ec05c83e308ba 0x50446040a582ca))) (q (q (w 0x221a059c57d119e 0x271446788c10f12 0x121463540b7845a 0x336432486470d9e) (w 0xba4792882b14da 0x2e630e833f120e 0x41d445080a510d9 0x271446788871d52)) (q (w 0x10f45c140a58022 0x128c2d88177090a 0x14fc1748a6d1056 0x2e4052857d119e) (w 0x4411680b7075e 0x23240088461118a 0x40d441588ce814b 0x18740ca86f50166)))) (q (q (q (w 0x1b841be84fa816f 0x2e637a84d709aa 0x114406d8a2510d9 0x2e42be85b11142) (w 0x233c29f8ea9139a 0x3d405b83af09de 0x2e205bc61d20b6 0x187437f80b30a1a)) (q (w 0x3ec7e840db8022 0x9a444e90cf01ee 0x416c37a90351056 0xa2c251422b832a) (w 0xfac86780f701f6 0x233c1f488870a7e 0xebc115859f0b3a 0x416c07a80b701b6))) (q (q (w 0x9a4008861d045a 0x3aba05bc8c9014a 0x6544ef882b02ee 0xa2a06dc61d08c2) (w 0x433c07d84a30c8e 0x336406d82e90992 0x233c495853f20b6 0x11840528269016e)) (q (w 0x231c465822d0022 0xc743b987b0814b 0x36dc43440b7814a 0x36e5218123111e) (w 0x8ae0b78b99195d 0x37448528bd50b89 0x377c11580db09ce 0x1d6c07a8b150cca))))))) (q (q (q (q (q (q (w 0x2c5c19d871b01d6 0x13f430b85990dea 0x4405b80a50ee6 0x1dcc11940b7917e) (w 0x185c0528599016e 0x3d405c40b78022 0x232a115d05b01b7 0x29205bc8c9016e)) (q (w 0xefa052c0b71086 0x16e21d805b0706 0x43e472283a7001d 0x2de1f4871907d2) (w 0x294a116c3210149 0x112c5748f0f14f2 0x16fc5f1425b85ee 0x8b611688ce8517))) (q (q (w 0xbe418ec70b0409 0x274c11f8fe6867f 0x2ba45298a8b17c2 0x267429f8cd9067e) (w 0x187425b873f045a 0x27147ea82690236 0x1fdc16743558022 0x231a1b1ccd90f22)) (q (w 0x3c0c460435586aa 0xa9c313850d0166 0x20ac32282810902 0x221c71182e914da) (w 0x2ce29f87210dfe 0x30ac56b843b1d59 0x2cc11642818c3a 0x441aa80a50de6)))) (q (q (q (w 0x2a2407b8c9c8167 0x2cc463422d9c52 0x133403c40b39196 0x29403cc77302da) (w 0x83405243558166 0x262052c8cf0166 0x169c7548473099a 0x3ac44380f50ee6)) (q (w 0x29445f87730676 0xd5400880b30b32 0x8b45cd8fc48133 0x433c79280eb9c52) (w 0x133444388c112c6 0x294754877308e6 0x441aa809904d2 0x26646580b30b4e))) (q (q (w 0x2962ea86271369 0x4423080991189 0x2ce23088c48133 0x14204cc0991195) (w 0x6541528e91064a 0x8b604c8f9c80a3 0x2eba1aad02f08a5 0x7fc5d2864f1946)) (q (w 0x26bc74386a7087a 0x233c04c84008707 0xf2e6888590878f 0xc864678321078d) (w 0x16cc2dc84110795 0x14fc25b873f1fc6 0x65481a882a878f 0x3ffa208c61d0803))))) (q (q (q (q (w 0x104446444338132 0xc8437a80110866 0x20ac34e8e008823 0x16c47ff819505d2) (w 0x15f4464853f0c3a 0xc8400880990822 0xf1e1e383208823 0xba425186a31b49)) (q (w 0x121430e844b0a7e 0x221a229c43d1056 0x10541e5445d845a 0xf2e25b895b1502) (w 0x13419e8d5507d1 0x1ab40d9823b00e6 0x1994344868b0092 0xe6c46a8c230c4e))) (q (q (w 0x1cfc43683cb1182 0x1754008861d0dea 0xc8429f81530b62 0x56c2088433052a) (w 0x44229845d078e 0x2fba024c8c70642 0x148c344871b05de 0x166406a81491efe)) (q (w 0xfa2026c08f0012 0xb92066ce67019a 0x338c028837d0dc2 0x166405c80f50b32) (w 0x1a241d087d88173 0xcdc33140d58b32 0x139c66280cc8293 0xb963b984cc819b)))) (q (q (q (w 0x176438d8b9910d1 0x1fd4192875906b2 0x166437a8897111e 0x1dcc37f80110c3a) (w 0x1fd443e8a8885df 0x1dcc46488c1032a 0x8b404c831305de 0x124008861d0866)) (q (w 0x139c05c88c885df 0x12430e843305de 0x40d42e342ef8022 0x23242cc86f5032a) (w 0x18742198085119e 0xbbe17780110092 0x3547bf8303016d 0x9d438e40b78b32))) (q (q (w 0x2c072804c81ab 0xa841b08a08809b 0x13405b80f5190e 0x21a41d6832503e6) (w 0xc4c3b9888f1b6e 0x1343d080b681cb 0x1dcc0368db710da 0x52407288c10626)) (q (w 0x8b42cc86f50ee6 0x12417780110866 0x1242cc80cd0132 0x31ec140404d85de) (w 0x3364240848501ea 0x15345828d7d0246 0x1bd403688cf1142 0x175478f40b78b32)))))) (q (q (q (q (q (w 0x2934251864506b6 0x2dc48b88a90a9a 0x1bd444387730292 0x44219822d0b32) (w 0x26402482ef041a 0x13602482e5009a 0x54c0b784b508b9 0x232c0088049009a)) (q (w 0x185c06d80508093 0x1341be82d2809b 0x13630b86f51de6 0x14630b84e70171) (w 0x26600880490165 0x2ce13884870da9 0x24b40108989126d 0x12646180490132))) (q (q (w 0x193a04cc54317ad 0x2e635380b78892 0x112c72d8b791f99 0x174c588878a819b) (w 0x5dc1b387fd0f2a 0x33454481cd047e 0xe14225908b00da 0x1aa434940cd870e)) (q (w 0xe1406686471e66 0x1b45408f29185e 0x55c59340cd8896 0x16ac6a140db89ea) (w 0x1840908e410d9a 0x41447048e470546 0x3fc5a181951da2 0xa8c1378be081cb)))) (q (q (q (w 0x3d8c5094149854a 0x3c2c467420d82ee 0x1e4c18688c4845b 0x309448042718092) (w 0x4264008427591f2 0x314454f83588503 0x1b3c41542a1998e 0xba417f913285a7)) (q (w 0x14fc02486991c46 0x1cfc19687f3107e 0xe9446442e584e2 0xb961728ffe85df) (w 0x231a181c9891189 0x35c446742e585ca 0x8a45db43219192 0x1bd43b18c0117fe))) (q (q (w 0x115c4644229919e 0x274c0368376867b 0xe1e66c8fd50066 0xe1c0e7862106ed) (w 0x33644ce8ae91516 0x14fc7ea8269067e 0x14fc89982e8870f 0x5ec3e38853078f)) (q (w 0x5ee55a90430396 0x5ea1e5cf630945 0x5ee29f83cb070e 0xe1e55a81ff05d1) (w 0x41f4251417b82f6 0x5ec310853f05d2 0x1e5442483c682f7 0x6400a81c8878f))))) (q (q (q (q (w 0x5ec1e3818d0946 0xe1c29f8ab505b6 0x12434c873f096e 0xc0c13882e50022) (w 0x18b41634015918e 0x1dbc33e8c51163e 0xebc027417b88e2 0x1a64483804f8272)) (q (w 0x198444241c98092 0x21243f8832c858f 0xfac34c87290c9a 0xcb6202821085cb) (w 0x196c36f836b170e 0xccc10d81cb02e2 0x1cfc17282f505b6 0x1d6438c83e90e0a))) (q (q (w 0x1d6c33e81c900ee 0x1dbc37a85991702 0x124462832511e6 0x72e00880150042) (w 0x13ac0a98d2b058d 0x19342e285cb109a 0x1cac394852f0a9a 0xb1e23583eb0d32)) (q (w 0x36ac27587770cbd 0x1dbc2cc875b0cfa 0x323c0c1832c85cb 0x6ec196c36b0cb6) (w 0x1bfc16382f505ca 0x1c1436f8011052a 0x1dc3ac871907d2 0x23142cc86f51702)))) (q (q (q (w 0xb1e024876f0042 0x72c46288f3119e 0x72e19280150042 0xd4c3ac8143168d) (w 0x1dbc00886f50b32 0x1de306804900ee 0x1dc1a2817b1219 0x12400886170c42)) (q (w 0x1bd42cc8b8080ef 0x7cc46281438ede 0x5401080770396 0x17da00ac049064a) (w 0x1b2c3678aa71c96 0x27d40e7849f0946 0x14fc66c820d067e 0x12461080111192))) (q (q (w 0x5ee13888c71ffe 0x29344fa8e0b20f9 0x2324106833f0946 0x16c466c80490d32) (w 0xa842be853f0022 0x1dc42be85b302a6 0x231c7ff853f0092 0x37d20bdc27102f6)) (q (w 0xa94332837d01ea 0x1bd40ca87011806 0x72c605875a8397 0x3b14190420d9802) (w 0x12411480490022 0xcfc66c8ae88453 0xfa2172c53f14a6 0x1a0c36f8719065a)))))))) (q (q (q (q (q (q (w 0x434c42c875b0eb2 0xb9437a80490ee2 0x72c211853f0796 0x4402486990e7e) (w 0x72e00a817b0452 0x104c2f583b70cf1 0x3b440ca87011806 0x1dc41504321811a)) (q (w 0x16c40a983211192 0x1cfc29f83cb0b66 0x4400a80490d32 0x167c1f483eb0afa) (w 0x8a40e588c70b3a 0x241a0bdc01502f6 0x1cfc19841cb8676 0x8ba150c17b0453))) (q (q (w 0x2324117c45711ee 0xa5437a80490802 0xc3618680488643 0x2102190c0110642) (w 0xfa419b8b6d086e 0x167c2ce87530b62 0x14fc190857d0ea2 0x5ec37a8049061a)) (q (w 0x23446288c70542 0x14fc17f8ffc82f7 0x3ffc008817304e2 0x2312150c17b118e) (w 0x2672186c08d061a 0x7fc393432184d2 0x434c46241ff8e56 0xcf4024432d8092)))) (q (q (q (w 0x1b3414f818b032a 0x54186853f03fe 0x231c150801102f6 0x1bd43b786b482f7) (w 0x19f40e442a18b32 0x1243b78c010eb6 0x12438181cb0b32 0x198402788a68393)) (q (w 0xa840e486991d52 0x16643b7875b0cfa 0x54c259404f8092 0x97418883ad06b2) (w 0x440278f9f1f5e 0x234462876f0286 0x15e20e4c04902f6 0x1dbc290816d099a))) (q (q (w 0x72c19d81ba8397 0x4a400880490dfe 0x8a40e441cb8092 0x8340f982c68393) (w 0x23446285990286 0x50e024876f0022 0x50c4648295045d 0x540e480110fea)) (q (w 0x5ec3b7808d118a 0x4484c81438092 0x30941a5891682f7 0x4431080490393) (w 0x1241778274841b 0x4431086170c1a 0x185c4c4893484bb 0x97612e88c50022))))) (q (q (q (q (w 0x384c628842b1851 0x23e43b88c2118d2 0x8ba13ac60d074a 0x18843068275074a) (w 0x50c12e80490022 0x3f6c7248aa884eb 0x547ca8a528543 0xbbe024817b04ea)) (q (w 0x19f40bf86530851 0xa7a19ec60d0092 0x115c0c58b530c02 0x1e4c22c853f06b6) (w 0x5ec177833d118a 0x12413a8295118e 0x240200ac143002a 0x188430b86990272))) (q (q (w 0x540a180490022 0x24346e890cc84eb 0x19f41a990e7045e 0x44310860d04ea) (w 0x8403b80490ede 0x5ea13ac0150286 0x1dc13a8295045e 0x440a180150042)) (q (w 0x1a641e340158092 0x1fdc00a8c070092 0xb4c2fa40778a7e 0x30f20a1c219042a) (w 0x50c43d88b102ca 0x1dc11e8e2305ea 0x3aa400a823b0092 0x9c47ff82290022)))) (q (q (q (w 0x2f8203bc25d118e 0x3f5419f82e5042e 0xa820a1c53f180e 0x5ee36686d304de) (w 0xa7c5f08be30639 0x301c0ca8e3502f6 0x1a6439f88c90a7e 0x231c00880150092)) (q (w 0x1de1408077061a 0x8b20bdc203119d 0x28cc1f44203845e 0x8662be859d0b62) (w 0x1dc31183a5117d 0x86419642298092 0x8ec31180cb19be 0x231429f80770cfa))) (q (q (w 0x9c4114873f0286 0x2340248011002a 0x36641674143918e 0x8340bd88fc8433) (w 0x80a0bdc60d0092 0x5ec14a81c90bce 0x188403b80490f26 0x2f8a0bdc0110286)) (q (w 0xc0a0e4ca53042e 0x301c55a81c9067a 0x5ec29f8229052a 0x50c0e280770e7e) (w 0x1de4638011002a 0x14644b8051111d 0x23147ff81cb009d 0x2322027c0770042)))))) (q (q (q (q (w 0x1664008876f009a 0x1dc0108049118a 0x7cc19282c6809b 0x225c0a1d0d30fea) (w 0x13ac2cc82710ede 0x2314008804f009a 0x5ee03b80210092 0x319c19281f5058d)) (q (w 0x9c43b780150fea 0x1dc0108049118a 0x13c0bd88c90022 0x2314275804c82f7) (w 0x2442026c0770042 0x1664138876f0286 0x1dc0108049118a 0x50e0bd804f0022))) (q (q (w 0x13340a9816f0969 0x5ec02680510286 0x2314008876f009e 0x13603b80210092) (w 0x2312027c3fb21a5 0x1dc01080490252 0x1340278b4680a3 0x1dbc462859900a2)) (q (w 0x5411d80770042 0x4646180490022 0x19f43b8822f0eb5 0x1bac6a88418802b) (w 0x136272848f0dea 0x197c26b80f51dad 0x13e008848f0dea 0x221a028c4e12145)))) (q (q (q (w 0x3ef203bc011021e 0x329c00741298dea 0x23ac4468dab1446 0x32420a1c4df091e) (w 0x1d9c2fd416f8ece 0x123c446890709ca 0x258c79281e082f7 0x93c19b8f40838b)) (q (w 0x5bc46741c984ae 0x2f741ff886c8397 0x231c22583bf00d2 0xeac022837d1ba6) (w 0x2b9c4504045885e 0x46447f41f3917e 0x80e03486048233 0xa12022c04503e5))) (q (w 0x9a422581f38516 0x8366e98a8b0436 0x106023804107fd 0x261439f820d118d) (w 0x11426e80f5117e 0x4424781c90396 0x232c46087c90dea 0x8b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(8,17114497145),(10,9408924972110560280617),(13,139102516093015),(14,7379382258549992243241),(15,16174981321),(16,123703179010133),(17,544755279439118145865691381904),(18,968391031362994228),(20,7969925795479465107591),(21,990910679573217413),(23,14295834777),(27,4764934151),(31,7674638256168252833927),(32,4868332964281059952614886916366471),(33,4169432591650964299855),(34,2843671722104747239748643046017724487683186728),(36,140203840405625),(37,572017632325853206),(38,5172633488472244598844934522912921),(39,42540468449085760533105294572536651829),(40,1148557007630541001),(45,4169432578455213776903),(46,31131795408129440671145988),(47,4169432575156343152645),(56,79723788034088),(59,9408839394918929473560),(60,9408920468511134507161),(61,8191322753160126275721),(63,110510113595432),(64,38388006963239394573197385),(65,1148550411634532392),(66,16980385847),(67,7379269653164534194229),(68,16980385975),(69,77379997225455333127299232),(70,66527433515093),(72,37936842579973),(76,563012082338471968),(77,62565305748812726406545437),(78,129756533653668),(79,1216014784571498502),(81,539804727765020336780639010951),(82,139103724740809),(83,77380144799408473028927641),(84,1139527814250373253),(85,1148557009912316124),(88,569512871704852527901645709457),(89,549493036313665555),(91,110016824886428222653866028),(92,7383104139015163964862157734412332),(94,1769983376590487596),(97,139102583955577),(98,8523382169133892935827),(99,9408852906269715112083),(100,21460573363691889757585447),(101,132506655056079),(102,1405117107468344778395863274293116260929839129),(103,5131989435056580243812910122565779),(105,1253496),(106,9076816018191838306356),(108,117107988783156),(109,24759589573900113011479607078572859417),(110,109959283810345),(113,117108257234996),(114,20771641885506934663654495469762322457),(116,117108525670452),(117,20771479527182207147364574256085278724),(118,572024226576769071),(119,14295834648),(120,954848892909838389),(121,2040039),(129,9334737114967692730421),(130,1148557009107017943),(131,84023517582450822507331602),(135,999917329071923353),(136,999917328065290387),(139,2576175538828874190838386907365422),(140,8264961085924356571189),(148,9408979020803647135957),(149,20605326119329652371561890912894566444),(150,391843407506776071),(155,16979533911),(156,1013410529593393224),(157,9335065929424517562569),(160,4612194978517903646793),(161,77077323003656809273016344),(164,4648827229846032924694),(172,418865005472260125),(177,9298239987019668201577),(179,77380661308244735986737297),(181,1035897741673111646),(183,77078356133924276226678990),(189,631414407657593547103708561432),(190,11611185192),(191,596759038729724015453832396852),(192,127007888285736),(193,11611185204),(194,2089320948200522316165638569402393),(195,11074052148),(196,887303695665373225),(199,139103322169497),(204,153523003019512336662214680583),(206,255033179546553311831286497284),(207,5755942663878540451868),(209,15053052124237509427229),(210,4464621033075992436809),(211,9076883578784056729640),(212,127005875298344),(213,572025875844210733),(214,76775645023134608787054738),(215,4990069519723467428909853051076740),(217,819750800901324841),(218,34155991763769905492959237),(219,1035927981061619753),(220,307034822109913480925787922436),(221,1116992773346992169),(226,20771479603947184743181294285697228844),(233,563009882509713444),(234,4464575976734726627335),(235,1062977070575558709),(236,21104030014089462360109902238228889646),(237,1121520016971981000),(238,4685981958661636489263),(239,15637487656),(240,20771479603947184743181294286099922988),(244,220455974060076),(247,9445881522747994726613),(249,311995045891603032488714584110),(252,279807698175818431620207411216),(254,38387859393793699971702821),(255,68727664771117),(256,5192918373956085552022920720220375),(257,3837359656632313913361),(258,563017030140862524),(259,21103725755664602350500046195415957548),(261,319785813670150151),(262,2676402516834497818219274670888521978675109910),(263,34155954762188220057092137),(264,8892393596405767504012),(268,17531453733450004876558340),(270,572014334193311791),(271,33549831559837081724575750),(274,38387453335714109019439118),(275,633902377437149885506078302368),(277,5172564159598545494521264617201705),(280,1139543211975827509),(281,5192928275058178729465298972745769),(282,1121518367771648213),(283,16040190086),(284,27808430148949908308459560),(289,544759510679549847462585925767),(291,34088551882759),(294,4132331908230449299472),(296,132503634845736),(297,508963388110790697),(298,1139511319159767112),(300,1153054009718054952),(301,11510674742889119802034104935050835321003652038660),(303,11879456808),(304,16174686248),(305,50583239761993),(313,2988696837048477204484),(315,2039848),(316,21103462039768473187642116909790756893),(317,100617327526020),(318,9445872500154570563729),(319,3394583760066339667993),(321,9445872500154771898583),(325,38085332750439823301910574),(326,983142),(327,5192928282917156359676454994690230),(328,21103786602893413748318751897244205088),(329,85770296369205),(332,38387859348748908074704921),(339,8707908088487697883186),(340,14646994047942407692292),(341,2535603291679989189576067904028716),(342,4464621016580968751121),(343,36876001039406278252265522),(344,66498890031621679220957318),(346,4686036006254473289806),(347,314474553005990655443782287404),(348,38388006873148707509223452),(349,127558515990565),(350,1499176),(353,138548934877237),(354,572025879065714767),(356,130857387352104),(357,2039860),(358,105785695184723516353790014),(359,217707194990636),(360,4169428084751191056391),(363,1080917243191697440),(364,314474553374970580061811040311),(368,119860794826897),(371,4611969774894283341868),(372,68726725288021),(373,172873578874968364381127541040892480634884),(374,1751930493294796804),(376,100067571884085),(377,1108009767241474203),(381,954848891298914397),(382,38386973864499873858363421),(386,2250764014361342476316),(389,9408979020254428192796),(391,1153060607593136285),(392,12684992564),(393,12684861492),(394,14905541237433698803765),(396,38388006967750691788636218),(399,1153060607123234868),(400,562980193548214313),(401,9297861658260072210456),(407,2555893126203350765299276764848153),(408,12818825270),(409,4648863265240792809516),(410,123709286195287),(411,17114325164),(412,123709488275657),(415,563003285439995957),(416,46732801024005),(417,1135023664799686749),(422,1144053407936053374),(423,7896161326732369723446),(424,9482347116149087568012),(425,9408924972660920426711),(426,55829868002678163399809617816247992336),(427,3763383518155996602372),(431,2576175541247426918938485090345004),(433,309512818251381413798393987076),(434,22972247214597134723883012),(438,1067422939064475677),(440,153824911881255351396810407594756526981126),(443,37783064348007572443684917),(444,972895731307413637),(449,1382810917752065132032530784992476247068377092),(453,37782141844153106822406162),(454,4169432557562009690129),(456,995364245313331229),(458,139103322161238),(459,123709421158521),(460,633898146602546530435076145214),(463,8560329705973458854023),(465,348491351847953542196158116166552958214279),(468,1148550411634524360),(472,122106193763040056035655730),(473,1085494518890553545),(474,2662693),(481,136905372737751),(482,16712081480),(484,122604070346862),(485,3837337145229770563589),(486,140204712763444),(487,70125999554384591188443332),(488,116556621946973),(489,8523364146484884848772),(490,8560262138234951237765),(492,7822320292946741272648),(496,224306412503116),(498,2039910),(503,468425493705203782),(508,1787959292192882713),(510,122604069806135),(513,9445881507353623863456),(516,138554573168781),(517,77380144799410672321093833),(519,468430991934496847),(528,7969952819826344042629),(535,126457260597391),(554,6571810230749138825169523169632326),(557,14295441480),(562,544997684231725141),(563,609138438975003871652071530521),(569,10805313564),(570,69826370838587),(571,1085491220020134033),(574,5192928282312287594472423474921662),(575,33854018585813373099032620),(577,16711024712),(582,14351972260597132320786),(584,4686031508153813434415),(586,727940178934492593807220351012),(588,77077101647232625978974365),(590,436895898267099168),(594,38388006967746843095203917),(595,108310284689493),(596,12913153249393488076878),(597,584376011005927966967048994868),(600,16174981192),(604,23295247235587990335686331355599524728070170026008),(605,4686036001855420047430),(606,631423777755140872551546732710),(608,1139528365683712054),(610,47834259382294),(611,238718269719232517),(613,299615645461923311531781070873),(615,7932924208294592167999),(616,14295834736),(618,999917878962077846),(620,132506654974148),(632,1121515609998917656),(636,1148554810285105371),(637,5172633486054134205238603736866857),(639,2576143351783574328584661903982636),(640,609136020532996767301737037958),(641,77380439947316950917095584),(642,140202699579488),(645,140204712828956),(647,1139538264241578024),(648,2515258979331053215718157349814300),(650,123151745204264),(651,38388006882150959028748332),(653,9408875425917187055816),(655,1085480220675416200),(658,628947897159993720095716720790),(659,77380661420850671200747726),(666,14942191480071398768646),(674,3173213809135472132100),(680,571993588077164205907767263272),(681,4611933745547038752772),(682,37480131907821365579317276),(684,69521425950597087592112275),(687,8486511197329034125408),(688,224851335888900),(692,508963389318750249),(698,1008894837753905168),(701,508960089374433305),(705,76775645023134608787054745),(711,1319596477093814276),(714,1148536116775346377),(717,16175145000),(720,4685981958108659130390),(722,15638257704),(733,15638011944),(734,132506789404712),(735,508963937866719277),(736,128108608430120),(737,426024),(745,26106183779),(747,9150666052579047833641),(748,9150094024497334394897),(749,4464607518428148318249),(753,1017921276314353717),(754,702614873888448537),(756,38388006927186405009727496),(759,3800475183379724541977),(766,9372026963314640625769),(767,9076811516241478590662),(772,68725181653069),(773,9445746393866841956377),(777,68726724984885),(780,38388006742541569670684718),(783,9298194951023394496617),(786,210471872120571476263527661574),(788,3136270780844275187716),(789,11953909041263882600452),(792,382839505645969427),(793,15100510263),(796,1824008432324231172),(797,21103969166863069256719845256314961964),(798,21104030014091880470053096371689832492),(799,38385534842804145920032774),(800,1085495067840979108),(801,123709353992278),(805,76170591596807562296205337),(811,633902378027490730761478856880),(814,34564106562010543295006309156171841577),(815,633902377621617325143594959038),(820,37782252628212985362759724),(826,628941248031092350388593606804),(831,1787969185918369801),(834,1139528917520556189),(840,9372026984761090752713),(848,8855337975369738035254),(856,11419342040929701176033868587937209849138725183532),(857,3837170492802037260324),(859,4132561616001506328620),(860,127006882062376),(861,1148557009375387837),(862,76171219002310186616430697),(864,1153060609002889428),(881,53882311630898),(882,5192923329040751506690898829680669),(883,1144046810798473288),(885,9076798001594171441305),(886,1153060609606910004),(887,7969952822025635733657),(891,623991905319608502758341525557),(893,1153061709319692501),(904,9408695262138332397718),(907,1130522268155822230),(911,8254881845),(913,68727731888181),(918,563012082002665501),(919,77380144799410672119767247),(920,131954818097257),(921,1139537164662259766),(923,139103322046536),(924,139103322144852),(928,2109625635283976939289021046382610),(930,9445872508950930956341),(939,9445872508951737106596),(941,1153061708313116862),(942,222652312633348),(944,631418941572179510276503748808),(961,1121517267924459716),(965,213856219611140),(966,216055242866692),(967,1130522268021588116),(968,218254266122244),(970,213858904293420),(971,216057927548972),(972,4685936895723972141081),(974,21762140573662811898560516),(975,3252489),(976,10133643272),(977,3318031),(978,3186967),(980,3252503),(981,3173083187703512612868),(982,3350807),(985,3350811),(989,3318049),(990,3350817),(992,3219749),(993,3252517),(995,3350821),(996,327704),(998,3252519),(999,3285287),(1001,3350823),(1002,213861052039244),(1003,9298194926832661749813),(1005,1139537163924217958),(1006,222105241501740),(1007,224854020571180),(1011,222657145061452),(1015,3350845),(1019,68725651234869),(1020,3350847),(1021,74357129229057803178680328),(1023,3252549),(1024,9445746380120866013341),(1025,3318085),(1027,3187015),(1029,3252551),(1030,3318087),(1032,14942268070955837972498),(1033,14647120165776485146642),(1034,217709342736460),(1035,14757800630218742456338),(1036,15052948535398095282194),(1037,26643054691),(1038,33853465129440271045066768),(1039,1153061709118423223),(1041,27381252195),(1042,26374619235),(1043,27112816739),(1044,1139531116745236676),(1045,68725986992210),(1046,127007083233413),(1047,138544975421525),(1048,77380661380305078602809497),(1051,88255421988844984502124548),(1052,3318111),(1053,8892371098750474723463),(1055,3219821),(1058,2213848004917117394950),(1059,414377898653687813),(1061,85770296270901),(1063,3285357),(1067,8855337961076086874140),(1071,127554355568739),(1072,8486403079601895841820),(1075,8523395679932774555780),(1081,9408979020254428192956),(1082,1139537713680285749),(1106,139100904914972),(1129,4649142491166938611741),(1130,127008023060646),(1131,572019281593229374),(1132,136903762042976),(1135,8117540287063797244057),(1136,9371981927318366920809),(1139,1139543210030760100),(1140,9408884439714182652111),(1141,9408852906269715611783),(1142,9335025395928627650708),(1143,1139543211977121980),(1168,508963937866588197),(1195,69827377741886),(1197,563012081533165641),(1198,314470925601283958557255327788),(1201,4026982453),(1203,3837386676579804192790),(1204,463922444504735766),(1205,2576009637332894140240437096529924),(1206,572025878663061551),(1207,47832447057945),(1208,572024230469492798),(1210,1153060609606951132),(1211,1153060609002791125),(1212,66498963579883003948662917),(1216,2576175538527343797788370534998086),(1218,34088551882774),(1220,6510272597),(1222,68725986730013),(1225,1148557009912430812),(1226,139103053717710),(1227,1819487788119474205),(1229,2576135918400793430707230954848280),(1230,562979093835259945),(1231,7674566190327676338225),(1232,3542202753600629358668),(1237,51682885181459),(1240,9445881510652964200638),(1243,3624206360),(1244,1139533865389334624),(1245,8523368657784919367830),(1247,968384434159108228),(1250,1253430),(1251,508960089374457885),(1253,59927410679853),(1254,10805780508),(1255,121510330744989),(1258,85764591550488),(1259,1253416),(1260,30239925592079),(1261,7969952819276588228756),(1262,77380144799410671112683673),(1263,3691421732),(1264,1153060609002799292),(1265,1153060608666992819),(1267,9187491980684071469213),(1268,3320765255823988736044),(1270,117107988676660),(1272,1013428127953821748),(1273,1112515566226948150),(1274,31131979875570177766735876),(1276,7969952819276588228755),(1277,8117535783463230349364),(1278,3542202751401538994252),(1279,69827377619015),(1281,40133852315653),(1282,9335137992517187469517),(1287,4685941425712012869679),(1289,46733808017444),(1290,68725651243061),(1292,572025878662783005),(1294,119861063303365),(1295,1013430876733325513),(1297,117108257235078),(1302,69827377725500),(1303,9298240004618700071108),(1304,127558517137613),(1306,8117549295912521187534),(1308,50583239622709),(1311,68723033915421),(1313,900803498021822473),(1316,9298240004618700030148),(1318,68726725247061),(1319,69827377405997),(1320,69825297104947),(1321,34088551882790),(1322,436900847075696665),(1323,3320765255824928448516),(1325,8117540287063193264262),(1326,69827377856604),(1327,1139543201506893861),(1328,53332018872349),(1329,3800421132488487018521),(1331,77380587629352083225354397),(1332,105007051874342),(1334,50583239565348),(1335,508960090381426720),(1336,38085258954455229361668140),(1342,1842020079102066713),(1343,4169401049959085973512),(1344,4169401049959085973529),(1346,7342313101425507639321),(1347,8560307180824805031988),(1348,4169292949822187552793),(1349,30240126844950),(1350,3800421122591875735577),(1351,4685909891719534927897),(1352,563017031214399533),(1353,508960090515644448),(1355,103910023536693),(1356,121508719140917),(1357,15053106167432971141196),(1358,13221199957),(1360,4685981958111276490793),(1361,391858252256043033),(1362,69827377635407),(1363,68727664648261),(1364,4132561606655657492524),(1365,4132561614353581309996),(1367,574474001996506921287833665669),(1369,10804731912),(1371,53332018757661),(1372,9335174030109628235964),(1377,71333560125763489279221905),(1379,3800421132487614603289),(1380,9445872504003532390573),(1381,16980517041),(1383,174278633439308),(1384,1044959372659425413),(1385,328793011515498503),(1386,283758665985802284),(1387,4464440867097980248089),(1388,468430990793498671),(1394,2039862),(1395,68723168157725),(1397,779206857906569349),(1398,563017031214342189),(1399,508960090515800137),(1401,1639371844329447468),(1402,4685981958661032509487),(1404,972895731307806868),(1409,4169432575156477435921),(1411,572024230469492830),(1412,74357793311820262300000297),(1413,309518863249585521697912897580),(1415,8523409190731657134287),(1417,972895730301067411),(1418,118209782145156),(1420,69825297080375),(1421,12685000861),(1424,1144046262788087982),(1425,38387490413869084560539692),(1426,468430991934283783),(1427,37783101264014815430705177),(1428,4058752127206894788649),(1429,443749310251506649769545999409062447751174),(1433,69827377872990),(1434,77380661380305078804144288),(1437,40878588655868438485289975538365308936),(1440,609136625549358370994986082329),(1441,53332421566486),(1442,9076811516241478590614),(1443,1035937873579024425),(1444,1153060609606951100),(1447,572025879736934494),(1448,436896997912944672),(1449,132506990731460),(1451,1085494518219325606),(1452,70126220946838673564442760),(1454,463918595878494230),(1455,4058752127208035786790),(1458,123151745204276),(1460,76472675504764283819761758),(1464,6494006103054195196039),(1467,1148557008301646037),(1469,4575283464424686731308),(1471,69827377872958),(1474,1080973869852729385),(1476,37783433377475084505653256),(1480,3136320334185749331972),(1481,4169432588350818648072),(1482,46733808074805),(1485,1787959290313760772),(1486,69825498669118),(1487,1837530776884428881),(1490,4575283472122610548780),(1491,59929558425677),(1492,6174761045),(1493,2535603291982183741980529763196974),(1494,34088551653395),(1495,53332421550148),(1496,572010485097168925),(1498,572013783632502857),(1500,1139533859148005463),(1501,40878264097695863098152565067800059912),(1502,4575067281746162974748),(1503,1315075283132653581),(1506,3173168776439746789401),(1507,1837521980522930254),(1508,4990007617582904262690735348285575),(1509,139096341798996),(1510,69822679752751),(1512,62871559003799854209179781),(1513,29140078370845),(1516,328785314934104086),(1517,4685981960860727042128),(1518,10805813264),(1520,567488191557648428),(1522,140202699579596),(1523,990910129817329812),(1524,9445746397715736731805),(1525,68725651234845),(1528,69827176046639),(1529,4686022496006152257583),(1531,4685972942113311342617),(1532,314470621930798349222781698064),(1533,1040453574143418569),(1534,9076798001594171465878),(1540,468430992672219143),(1542,22542136057861),(1543,139653010940109),(1546,1157525168114761782),(1547,96114288681857373186736174),(1549,65289410570969868984828037),(1551,141295700902000),(1552,1148550411634589886),(1553,130857387614409),(1555,990910129817288852),(1557,3837283095438648746009),(1558,572024229395554336),(1560,40134926139417),(1562,247720521641435143),(1563,139104396042404),(1564,1040449725718405270),(1568,999917878962077719),(1569,972895723387936791),(1570,572024229395554366),(1571,69826370846779),(1572,9076811512392852299977),(1573,623989487689483388551901184148),(1575,68010268680586249578479773),(1577,5756068781163868618805),(1582,7969961829224622252167),(1583,51133398310982),(1584,68725584339012),(1585,9335115471767049961629),(1586,1148553161084747948),(1587,3800358072196287201305),(1591,1153060609002537147),(1592,1824027674583752780),(1593,1783495277937418316),(1594,1121517267924459668),(1598,9076798001593969074199),(1601,981902929958609095),(1604,72846340893919642727358599),(1605,38387933104204405648506956),(1609,9445881510652964102334),(1610,8523395679932774531204),(1612,1148557009375371469),(1614,309503447969474753250602401796),(1616,4132561611055247695909),(1618,37783064370525570580521001),(1620,3837386691972967055367),(1621,2089231806845254059076751080964100),(1622,468430992672694351),(1626,123709890928846),(1627,119859250946199),(1628,436900845800595473),(1632,110621398472192531379150926),(1633,38387896246718663949074440),(1640,572013781216280623),(1642,508963389319012425),(1643,572019281996005438),(1644,6174711827),(1647,132506654711860),(1651,9076770979996407218326),(1652,123709756711113),(1656,38387453524891683795820582),(1657,69826370822199),(1658,1842020078028251140),(1661,7933059328923166031904),(1662,120960709206217),(1663,702645114753835061),(1665,4169432575156343218193),(1669,563003285842878496),(1670,68723436609589),(1671,77380144799411771564171424),(1672,6376087637),(1673,1126035162276708530),(1675,436889298781052953),(1676,53328260309014),(1677,1153058410315055305),(1682,9408884439714182586569),(1685,1787959291387576345),(1687,8523368657784918950023),(1688,1148541614467752086),(1689,77380144830941916288123055),(1690,9445818456958974992544),(1694,2140029502325107499012),(1696,1062977069704093860),(1698,9076770979996205965462),(1699,1121518367436087446),(1700,9335020892328060756020),(1702,972894631594926228),(1704,9076798002144061571207),(1705,1013431426824708302),(1707,1139543212446990500),(1709,1139528917520589001),(1710,508960090515251217),(1711,9335025395928627650713),(1712,9482599315528928624776),(1715,1010278759882413210262051225629),(1721,572025879736934462),(1726,30239321432071),(1727,7969714099905612644361),(1729,70126220505428727356121113),(1730,414377900197355526),(1732,68725651185693),(1734,38388006891177951707627582),(1735,1040449724912705683),(1736,4686036001855554265096),(1740,1787959290313637892),(1744,436896996301971481),(1745,563009333156831302),(1747,46733271146501),(1753,9445818437715709108369),(1754,1139548160517439581),(1755,544997682218082321),(1758,9445881502405955821775),(1759,1837528577726980174),(1760,38386715538020300621275180),(1761,5963285945831363350983996258435077),(1762,67625804152854),(1764,32988905971753),(1766,116556353568855),(1767,139104395952285),(1768,123709689569481),(1769,1080990367828877417),(1772,40134120775697),(1774,563000534513369133),(1777,70125372288515545213739141),(1780,22542136057873),(1781,118211795820692),(1783,69827377741871),(1784,1153061699789250623),(1788,38385424153325907137044505),(1790,15944596463624),(1793,314455812589526081664652034054),(1794,4686036006805034360880),(1795,990909030104375444),(1796,423386197419933721),(1799,508960089911697440),(1800,9372080965826292457557),(1805,4686036006805437251688),(1806,563003284903239712),(1808,136905372664023),(1810,1139534415213011092),(1812,40134926082070),(1813,391853303446970393),(1814,9335137995815655211208),(1815,47833453633555),(1816,463918595274121235),(1817,33539064520742),(1818,468430989786751023),(1819,4058752127208774099017),(1820,8302025744948517314766),(1821,6644531285),(1822,70125667490469417988948020),(1823,38387564205356127261220902),(1824,31133160660864922755940356),(1825,4649011904371877331020),(1827,47832447107091),(1828,563017029335531597),(1833,309519165997522238921828179974),(1836,53332421533776),(1837,508963937866604583),(1838,572019281391935567),(1839,1139534415213011140),(1840,307043285955930541509908742220),(1841,14757823148216879308818),(1843,1040455223679312073),(1845,2069045966237253913933491984211972),(1847,4027015221),(1851,572025328839942191),(1853,30829305680793252013326340),(1854,40878122108417200277344613688752209945),(1855,1144037465621504206),(1858,17531416839961858464342022),(1859,4169459613798484222000),(1860,572017632325853246),(1861,38387896246746154290192452),(1862,495453140528029734),(1863,9372026980363044241609),(1864,4058752127205888040982),(1865,572013781216305199),(1872,314474552341826793549437788213),(1873,2576175538527085489315496675680300),(1874,9076798002144060530711),(1876,68725181423645),(1879,2109625640422907954463209425141764),(1882,391847256133115929),(1883,9076870067985174806567),(1885,807160482324201356930176049158),(1886,9076870068535266394247),(1887,13429792697192867651637),(1888,4132561602807366795308),(1890,463904850171043881),(1893,29017540449518823783596048),(1894,37783101318059662709833774),(1895,3837138962656105013255),(1896,4464575966839121977352),(1897,3136297815087563980804),(1901,4169432557562143907857),(1903,549493036447866899),(1904,1787996129121157170),(1905,51682885427219),(1907,436895896790343705),(1908,77379554490085665703985309),(1909,3763527634444456624153),(1912,68723033800733),(1913,633902377325937933076073472041),(1915,463904850170945558),(1916,3837251556495415607321),(1918,69827377856572),(1919,162179173105668),(1920,172884214058004657791356654391719614857274),(1924,14160724053),(1926,61026586763311),(1927,36574175367821401210085417),(1928,30238717452307),(1929,68723436593188),(1930,14647174208971610841094),(1931,572024229798355023),(1933,70126220870269782511984775),(1934,3837359658831538552840),(1936,27808467073952805745115140),(1937,68010268698601747599925408),(1938,8389091381),(1939,4685981958660092977200),(1940,3837283095438514528281),(1941,3837206520499544596488),(1942,4464440855001540362265),(1943,68726725271643),(1945,68726724976693),(1947,571987392802971689),(1949,508967238012370989),(1951,563003286043729945),(1954,9371648620262064889941),(1955,30829748429675369062522886),(1956,4612235519711716900941),(1958,4464472393944773500953),(1959,4169432575154934046737),(1960,68010268667072701447536797),(1961,37478951158555966760517654),(1962,554003234286264358),(1964,468430992672546863),(1966,10773146266165894774788),(1967,47831507476487),(1968,508963938873499696),(1969,468412297619251205),(1971,4612194982365254754352),(1974,572025877991931983),(1976,140202632208508),(1977,66498779238544706290983045),(1979,4648854256392002174998),(1980,38387232118904810627211272),(1981,1459212464192790532),(1983,123709890871453),(1984,9076811514592278274198),(1985,1459209714809741316),(1987,131404458352765),(1988,139103322218702),(1995,19663732835),(1996,75264524615086170844102863),(1998,1253428),(2000,426008),(2001,1085491220154228889),(2003,441397847553171506),(2007,1499188),(2008,1010193228048634083570570797104),(2009,15053115172981817532478),(2015,139104395796668),(2016,69825297096763),(2018,1783487578738401321),(2019,127007888842916),(2020,1783494178157273166),(2023,441397847553171511),(2024,3136315827283694764036),(2026,30240126869509),(2031,3557171245),(2036,69827377356839),(2039,4649011904371877355596),(2040,314466089934835922396606816260),(2048,563017030140936269),(2049,990909029499961491),(2050,37480722203630075017469996),(2051,563001636575420442),(2052,51132995616845),(2057,1135030266232430748),(2059,572024230469156911),(2060,117106310848599),(2062,4685981960860726591535),(2063,442408),(2064,10773137257317372592132),(2065,139104395952302),(2066,1315084628981489668),(2067,1315080231606091780),(2068,572025878663061566),(2071,508966138500735024),(2073,31435650361178962618818585),(2075,2576175538829833489089161882615852),(2076,40135865606151),(2078,98834371735454046510235724),(2080,37782363340203724858834988),(2082,38083487882363923601915926),(2083,2555799030065094259274660068925462),(2084,508960090381033489),(2085,4464607518426269147177),(2087,633902075796053850299794325710),(2091,11073413173),(2092,572019281995980887),(2093,463901001746030614),(2096,1085491219885859022),(2098,4575067281746162917404),(2099,4575076290594685100060),(2100,3837359658831538847752),(2101,2039832),(2103,4169401049959085973521),(2105,16980090932),(2106,53329065615377),(2107,38385719337267581029810204),(2108,391843407708102681),(2110,4132561604457372418052),(2112,1143997876691714056),(2113,8486403093895547002934),(2117,4612194969170645196841),(2124,126451958226985),(2126,140204712845519),(2127,1315081331319046148),(2131,307043285919005528165165137964),(2133,860244157368016937),(2135,4169459609948582707241),(2136,807168341448901064183173947460),(2137,122608030015634),(2141,3837283095438514397189),(2142,382843355815747613),(2143,1080990367828746281),(2145,40134322102289),(2146,572010485164662857),(2147,119860794851527),(2148,4169459613796068098093),(2149,2069028632356399463574783756935207),(2151,29140413915141),(2154,990909029500035219),(2161,4169459613797410512944),(2165,8523395679932775022742),(2166,3557064723),(2167,85768416796697),(2168,117108525670534),(2169,38388006895683750760710169),(2171,97926828689894800309157892),(2175,309521885379608566890307633196),(2177,8523364153085176357047),(2179,247727118711201797),(2180,69825095983126),(2181,3579060193706555678737),(2186,16980295892),(2188,123155772473377),(2191,2576175541549842782730036271595564),(2192,8707908162163903733966),(2193,436891499951816733),(2194,9298059818841827352626),(2198,8523368657784918974599),(2206,7969930299079092658311),(2207,37782068178787746623897644),(2208,72846304000439192561197189),(2209,85770296074293),(2210,572025879400980509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611480 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116022909d119d 0x4747ef81c514dd 0xdf422a83bf0d5e 0x3d417684dd0ffa) (w 0x44247849b0dea 0x2612023c1b50896 0x1cfc4648047041a 0x22fc4638dd30f92)) (q (w 0x11646088cb008a 0x1dcc32f804f0661 0x4439f804509be 0x233a022c5c3057a) (w 0x13e008804500a2 0x716008802f1119 0x126408a89f907d1 0x442ca84e113ae))) (q (q (w 0x72e57388848393 0x7140e5802f0021 0x346445041c58392 0x72407a804f038a) (w 0x2ff424784e11aa2 0x13e02280110dea 0x23fc49d8ae7115d 0x2ff402881c9009e)) (q (w 0x123c37a84e11aa2 0x13e02280110672 0x71645b8d191139 0x354401282bd009d) (w 0x123c37a804509c2 0x60443340458022 0x13e008804509ca 0x2eb4529824706e1)))) (q (q (q (w 0x72e3b381ee8393 0x169450e90570bc1 0x83636f871903df 0x2a2c192818b0979) (w 0xe8426e80f5130a 0x4424786f50d12 0x1ab410b81f28437 0x9a439f875f0cca)) (q (w 0x8340e483250896 0x179c10d80110dea 0x445fd88c1008a 0x22fc44388cb008a) (w 0x344a027c8c7009e 0x7bc38c852d05e2 0x1754008848f0dea 0x2b9c4e7885683df))) (q (q (w 0x1a840e5816303de 0x13c30685d511d2 0x13e008804517f6 0x6041f480c5001d) (w 0x137c4758b0f0c86 0x11424784b7009e 0xe9c13d404f8022 0x1bd458a84dd0e22)) (q (w 0x16e2062c1810352 0xcec06241638a22 0x440278045091e 0x27e464140458b86) (w 0x13842108499137e 0x2f74058404f8b2a 0x275c443820310da 0x842058c37d04c2))))) (q (q (q (q (w 0xfa432d809720ae 0x1d643ad87190d06 0x137407a8985064a 0xc5c45f88c10162) (w 0x31943b88011091e 0x4a416180450dea 0x231c00f80450022 0x112058c011008a)) (q (w 0x2c605880838106 0x170a062cb9b1515 0x3c4429a40b18162 0x218458d8ac28353) (w 0x1904341847b131a 0x19540be82590d7e 0x157c09486bd0c1a 0x7ac3b882610022))) (q (q (w 0x7c02286f518ca 0x170c05880450022 0x4a609488ce8163 0x20e15e80830161) (w 0x195a058c1c51275 0x1d5438d82510b36 0xce424787610d06 0x5f63b786f509be)) (q (w 0x20c0be85bd06a5 0x250a022c011008a 0x46c84e817b20b6 0xeac02284d701ea) (w 0x1bd42728d510dd6 0xd42041c011091e 0x312c65b802702c2 0x1343ad871b0f1e)))) (q (q (q (w 0x135c085800f01c2 0x35441d5842d0a36 0x1bd4375848f09ca 0x23e48378870804f) (w 0xcdc4c28aeb1206 0x3d41be8027064a 0x354426b810b001e 0x10bc022848f09ca)) (q (w 0x1c8437a80110dd6 0x12e449b40278106 0x12dc1d583e3004e 0x1bac08d80450936) (w 0x123c37a84e51aa2 0x9e008802f0022 0x1bd482d8c7d09f5 0x24ec47f89350e26))) (q (q (w 0x20e84e816e809b 0x245c82d8c7d1501 0x227448389431292 0x123c37a804d0106) (w 0x1145a380270022 0x20e1be87fa809b 0x22340b7ca8100da 0x5ee247890311f2)) (q (w 0x112c787828b1089 0x225c4478ec505a2 0x5f65a383211132 0x2d1c82d80471181) (w 0x5bc4884047808a 0x4424786f5008e 0x3afc3fb4047808a 0x2e6c71a8cab109a)))))) (q (q (q (q (q (w 0x416c03681cf01ee 0x11c49f8913032a 0x9a4190817d219e 0x1bd4008873f02f6) (w 0x1344638045168e 0x8ac3eb4047804e 0x13c58480b10232 0x354426980f5036e)) (q (w 0x11c270805117fa 0x4424786f5004e 0x3841bc4027808a 0x442728867008f) (w 0x1bd40b78887004e 0x23040228011091e 0x232c013801117f6 0x20c5404027918e))) (q (q (w 0x1467b88026809b 0x1bd4460848f02dd 0x114008802700ee 0x13c14940279196) (w 0x1bd401384e109a6 0x231c0288011091e 0x1460088129004f 0x20e0858047001d)) (q (w 0x11445f82331191 0x5402286210ee2 0x7c01388c1008a 0x53a00ac011004e) (w 0xc5c2b880971566 0x1b40f688a1027a 0x23040088887131a 0x1c6434183e90ab2)))) (q (q (q (w 0xcec40f8c210eb6 0x1bd4028877118ca 0x440878027008a 0x44013801f002a) (w 0x35440124015918e 0x547d0402789c2 0x123c37a804c80a3 0x136022806d0022)) (q (w 0x232a04bcc310089 0x1364608051009a 0x56c450809310d9 0x1954108809702ae) (w 0x14463283110306 0x230402680150dea 0x123c37a8026809b 0x231c0088015009a))) (q (q (w 0x9e6cc8814802b 0x1e46a680c70229 0x50c00a404d87d2 0xa3c02640518022) (w 0x1dcc23e89b11926 0x1bfc0288985064a 0x123c47583390dea 0x5469880f509be)) (q (w 0x3d40228e290022 0x13600880151a62 0x1dcc7ce8ef3112d 0xd6c5878ad70286) (w 0x353457c855707d2 0x188402689ed095e 0x137c24788eb008a 0x1bd400a85ff06fa))))) (q (q (q (q (w 0x1dcc5f4404d8022 0x1461348a3f1152 0x18345c28353168d 0x4400a8339008a) (w 0x2c3c4b3891080f3 0x1444f684af196a 0x11402688f9122e 0x137c24788eb0672)) (q (w 0x17fc1be8d3101ea 0x4400a8b770dea 0x114714807700f2 0x540088d3101ea) (w 0x4400a83391182 0x233c3b386fa802b 0x13664c88ce808b 0x309a022c0450021))) (q (q (w 0x344c4644051943a 0xbfc0f082f10e36 0x258c792814f0486 0x2dc402980a11636) (w 0x14e12f844b00e2 0x167400889cf00a1 0x2322038c0150b3e 0xbfc0f08053074e)) (q (w 0x43c44b18f250082 0x97c04a85b100e2 0x1cc4465886d0896 0x1bd44e782d702a6) (w 0x167c2ce83e9091e 0x22fc65c8045075e 0x542be80110b32 0x9a451f88a10f92)))) (q (q (q (w 0x16644638045117e 0x77c3624041802a 0x14e01f80b5046e 0x147a038c5050029) (w 0x9845ee809500a6 0x2284436846f0ee2 0x1c43e4898d1972 0x16741f4857d0082)) (q (w 0xaf402280150b3e 0x13940718d4c8083 0x170a029c887091e 0x273c46f40418082) (w 0x139400a859f091e 0x14bc51a40718022 0x1de459844b0b62 0x1e62a38aef1195))) (q (q (w 0x123c272807100ed 0x1e42ce859f0022 0x11600a857d008a 0x112c84581e1041d) (w 0x11444340719e4a 0x55c28588ce808b 0x42ca03bc0111862 0x178c17a814f05e6)) (q (w 0x35c03888c90baa 0x16c41ad848f00a2 0x2e4c04a89cf17ba 0x232c43688a10896) (w 0x1b465c8077131a 0x15f437a8011008a 0x542cf859d07d2 0x27ea038c0410c42))))))) (q (q (q (q (q (q (w 0x233c79f88a1139e 0x1c41e68045143a 0x16741f4857d0022 0x134022c0150b3e) (w 0x542cf859d07d2 0x1bbc149404d8022 0xfa4008848f09ca 0x221c00a859f0b3a)) (q (w 0xfa40088053009a 0x13600a859f0b3a 0xfc32e801d12f1 0x99428f80950ae2) (w 0x55c43688a108de 0x30c408d83e902a6 0x44022804d1972 0x542ce859f0afa))) (q (q (w 0x16644638041075e 0x3bc460401d802a 0x230201fc01d0022 0x15f467d4041803a) (w 0x10600880150082 0x276c15884691791 0x13841b48571009e 0x56c46088a110da)) (q (w 0x16741f486f502ae 0x4401f80410b3e 0x1664463801d002a 0x31c45494015802a) (w 0xfe00a88d0803b 0x43b2020cf45124d 0x31cc3e1867f204a 0xee476940458682)))) (q (q (q (w 0x2f12026c5b70872 0x41944b14045808a 0x373c44e404f93be 0x127425b804480a7) (w 0x16401f804d024e 0x230c24e812700c6 0x1d3a022c8c10f92 0x13c026c3291e1a)) (q (w 0x128c048878c80e3 0x9a412381070f4e 0x3f04737407799b2 0x16fc528828480f3) (w 0x2f1c3fc89e90656 0x2bd403c853d0a62 0x2bd40fc866d0127 0x7ec11c409580f2))) (q (q (w 0x241c60a8744812f 0x14fc04a88cb057a 0x234429785af0b56 0x5402287c902b6) (w 0x29b404b8a38812b 0x544688095218a 0xf041b081b8812b 0x16bc29f8f53023a)) (q (w 0x25e4ef896304d2 0x28666c86250945 0x25e81c81fb012e 0x11404a896313be) (w 0x1c204ac7c9027e 0x1c62d5853f1632 0x25646180951181 0x33cc19386670391))))) (q (q (q (q (w 0x11487789b68163 0xd7413c40b5812a 0xa1c04b88a8818f 0x9a43e4815712c6) (w 0x230c04a8045016a 0x143c0d38c62808b 0x1be42ea8e2d0ca2 0x18343509083120e)) (q (w 0x25439086f6812b 0x25615e80450c1a 0x186c4838c150d81 0x23e435090830232) (w 0x1142d38095057a 0x30dc70880a0812b 0x246447085fd2072 0x9a414381fb02e2))) (q (q (w 0x3b45de409792c6 0x16ac29f86cb1632 0x24488384a30942 0x258c134828703f6) (w 0x374c2f38356816b 0x3a8c1768f5281af 0xd5c84f86150f7e 0x258c134828703f6)) (q (w 0x25c05a80d70d32 0x11400a813f0f92 0xaec4ef4097812a 0x215c2ea85410946) (w 0x187a05ac60d1ba6 0x150475482a70ca2 0x30da06bc60d10c2 0x38e46780e1a0ae)))) (q (q (q (w 0x3be13480b501ae 0xfc0778a1913a9 0x3be0228095012e 0x30dc1ab8343108d) (w 0x179c077828702e2 0x9a404b80b501ae 0x1164618045012a 0xfac1c080651da5)) (q (w 0xd6c1bd83bb0782 0xb62ef85dd005a 0xb8c2c085310a39 0x2e945c8870f188e) (w 0xf041ae836116f6 0x174466a85f50386 0x69479d8645005a 0xb443338253215e))) (q (q (w 0x232c02288c90896 0xfc37f80450bae 0x3c040a0402d9182 0x232c032c7070896) (w 0x14fc19f8a5d218a 0xb601f802d1182 0x69204ac4751779 0x1ef41f0409796d2)) (q (w 0x99c2678a50816b 0x1f543da815c81af 0x16e42d882630b02 0x221a077c44b218a) (w 0x3612085c0f51c52 0x3bc7148a810076 0x103404940efa18a 0x30c41be85ab0a4a)))))) (q (q (q (q (q (w 0x169c00a88871502 0x3bc08586f90896 0x169c37f89c50a1a 0x112c156802d027e) (w 0x23044658045007e 0x98c17b863a805b 0x431451c86cb090a 0x112c2a08bd314c2)) (q (w 0x11401688d11142 0xb646088cb002a 0x176a077c173060d 0x3c5c33883810d92) (w 0xa140778286821f 0x41947bc8fb281df 0x43b407782850fde 0xdc1b087ab04da))) (q (q (w 0x16ac6158f2900f2 0x1b47148c310b5e 0x14bc29f853d00a6 0x3c2426b4053827e) (w 0x42e37e857d0216 0xe43658cc320c9 0x1e424f8a391b0a 0x221c0368e2914da)) (q (w 0x14c862810b0102 0xfc45f89c50a1a 0x12dc02285a70dfe 0x230409f802d0d32) (w 0xd0c3be874480a7 0x42e029802d0a5e 0x3aa44a88c1f0dc9 0x45634c85a71172)))) (q (q (q (w 0x29b451c8a5f120d 0xafc4538ea90946 0x22dc68b83228253 0xd6c0b882f511ce) (w 0x128c5368a39056a 0x1a6408590c50252 0x1140168053022a 0x297c48b410b802a)) (q (w 0x3aa42518a6d1472 0x14c08588a907b2 0x105c5d2402d805a 0x6f453f90af0d5e) (w 0x13c2df8e33037e 0x112c787896313be 0x91c5c882ae80a7 0x1c3c1938c2d1d8a))) (q (q (w 0x3f54134804f00e2 0x3cdc29e85310a7e 0x11401f813f00e3 0xd74029410b805a) (w 0x112c2d884a31a22 0x29743fb806480a7 0x38ca029d0c500a6 0x258c0278d850326)) (q (w 0xfc02988ca80cb 0x32741054053827e 0x6ac040898106c6 0x43140324081945a) (w 0x20409f803f1e6e 0xfc79b8cd91faa 0x11408580530d32 0x1c2029c8c1005a))))) (q (q (q (q (w 0xb400a80410a82 0x252a020c053008a 0x4545e9896304b6 0x128a032cfd51172) (w 0x43145e98a61018e 0x10466c80651142 0x1140168015096e 0x1a94489404180a6)) (q (w 0xd6c4cd83ed11ce 0x161c3a38c7102e2 0x277c251807705ea 0x3b9c4b182fd132e) (w 0xf648928f3717a6 0x14c02089191152 0x5425b802d04d2 0x8fc857402d808a))) (q (q (w 0x419c14340418cde 0xd9c7454053850a 0x21440bb8aab1006 0x7947998ebf1e26) (w 0x19629985430e0e 0x1b7c3438a3107d1 0x2aa038c6c70d7e 0x234203bc993020a)) (q (w 0x33f4280408197ca 0x75a055cc5319fe 0x31e2ea86230ca2 0x1b7c6ab81890bb9) (w 0x41631a865112ea 0x138c63a802b0155 0x42e37880f3091e 0x231a082c7750209)))) (q (q (q (w 0x102c0ed41158786 0x149a094d0610f02 0x16642e28dbd0402 0x268209ec76b09f2) (w 0x3cc09e41419ec2 0x1b7c564413d89d2 0x41432c87350c6a 0x3e6409441058eea)) (q (w 0x1dac2cc813d0b8a 0x51c69a412989d2 0x4f671288ef0ef6 0x50e1cd8b130359) (w 0x2814141872f07d1 0x41413b41478ef6 0x138c46141058a5e 0x414463882f02df))) (q (q (w 0x194403841059c42 0x20bc463407192ea 0x1de4533417b9186 0x5f629787830216) (w 0x9a4762821300a5 0x232445088bf061e 0x1c84079852f0582 0x5f446185410ef2)) (q (w 0x22fa0bec8c704ee 0x3cc16088c90f32 0x22745a788988313 0x5f40798189112e) (w 0x14bc11a857d020a 0xf44467410584ee 0x6de17f8dc88313 0x5ea0dcc2410d59)))))))) (q (q (q (q (q (q (q (w 0x2342082c17d020a 0x388203bc52f00ee 0xdd4040417b89c6 0x6242978783046a) (w 0x1de463810500ee 0x12b401591030155 0x2332015c4e117ce 0x123c015407780ee)) (q (w 0x1c54038402b8dfa 0x20600c836680e3 0x23c18490b30295 0x39c00581651ee6) (w 0x23e04082868017 0x2ae2c985971c71 0x40da073c3612175 0x153446141058cde))) (q (q (w 0x21445f414b9142 0x42c0a5417d8112 0x2334297817d119e 0x5ac468410b80ee) (w 0x42c4f3857d1196 0x13a4079817d119e 0x1dc29788cd0252 0x1de03b88cd0786)) (q (w 0x29a085c7871a69 0x1da053c4eb0f0e 0x396c112407781a6 0x3efa069c32913b2) (w 0xbfc167412985ea 0xd04790414b85f2 0x62618d8fbe82d7 0x38a481c80f70c7d)))) (q (q (q (w 0x51a0e1ca1505f2 0x51e26f85650156 0x3a0e2c39b155d 0x27a20e5c83b2282) (w 0x3b320efc7f712b6 0x9dc46641e585f2 0x7b62c08ba483d7 0x1b4c365805312e1)) (q (w 0x1c841f28253093e 0x230c53781570896 0x16040f241ef89c6 0x2d3c5ed8a151e2e) (w 0xf9412988cf0e0e 0x3cc22590bf03de 0x73a0f7c8c1110e 0x232a0f9c191043a))) (q (q (w 0x7ac46888d903de 0x2eb20f7c8cd00ee 0xc2a100c0f7208a 0x3cc036812702ae) (w 0x13c454b88728407 0x82e07984b70406 0x94c467814b1429 0x9a40ca82a31736)) (q (w 0x232422580e7117e 0x232c160816f01e6 0x82c07990bf110e 0x7bc0f588c71182) (w 0x5be466807709d2 0x1e843788a8519cd 0x35f46c241ef80da 0x247c2d885870417))))) (q (q (q (q (w 0x83622589451202 0xa8c07a8a8509a9 0x127a107c269032a 0x83c47d8e291d4a) (w 0x83c2be85b0841f 0x3cc160844b041a 0x232c10181ef0de2 0x77c1c08a808407)) (q (w 0x1b4c1438173090a 0xf9412988cf093e 0x7bc22582031186 0x1dc0f588871196) (w 0x77e460816f119a 0x140c07a8153023d 0x2aa08fc7851a8e 0x47c0f7c5971aa6))) (q (q (w 0x231c0ed806d119a 0x47e0f588cd03be 0x221446783011459 0x7bc11a85670aca) (w 0x225444f81db112a 0x23340ef8077023e 0x80e1608902823f 0x8360ef817d118d)) (q (w 0x70e4a281c31201 0x38a2107c3c90b91 0x165c2e690c71882 0x5a41078f7f0ad6) (w 0x1e6447d8ea9114e 0xb040e188d10cce 0x70e0ed80f30f0a 0x24fc4a587990405)))) (q (q (q (w 0x231c10688cf0386 0x7ac0ef816f00ee 0x221c08f88cd01e6 0x77c463411f9182) (w 0x197c1a382268387 0x3cc28d85990ed6 0x23340b7811f0386 0xe3a08fc8cd05aa)) (q (w 0x1e64468416f81f6 0x70e0f588cd07ca 0x16046388b9f0949 0x70e0e1888683b7) (w 0x2b920efc339118d 0x346a0e1c8cd0386 0x70c37884ed0eda 0x233416a88cd023e))) (q (q (w 0x5ee466817b023f 0x36ca101c6bb1571 0x30c40ad886d2156 0x28e417a83011142) (w 0x1a6424187691186 0x80c46488cf117e 0x5ec44380f30582 0x47c0e181eb00ee)) (q (w 0x47c4668115119a 0x23341e2811e80ef 0x233416a8077075e 0x33d40bb8ef080ef) (w 0x153c1f080f39c52 0x3d7c42241158a76 0x29f4079815e823f 0x255c6f78ad481e7)))))) (q (q (q (q (q (w 0x9a4823417b8b12 0x80e17f81c381fe 0x2002106cedf1955 0x100a107c7871a66) (w 0x1dc46242118ee6 0x2e9411f901c80ef 0x33d43c88d668437 0x3f64e380fd01f2)) (q (w 0xa6414802907d1 0x161c5d581e512c5 0x112c30884a50b02 0x7965a787071d26) (w 0x2a3c2638b431c81 0x16144d5826901fe 0x1c1c5768844844b 0x89e1c4844b04a6))) (q (q (w 0x7ac03b8a8d0519 0x1dc57288cc80ef 0x59e0b3886c80ef 0x1de466807720d5) (w 0x8a649389891279 0x2282038c07112e9 0xca469e422b91da 0x232c0e481b50162)) (q (w 0xebc14381fb0e62 0x43da0e4c07704d2 0x2e6c33f82a3007a 0xf616787ff0f22) (w 0x72646381c911a1 0x3161678f470189 0x34a00ed1230039 0x221a069c2691e1a)))) (q (q (q (w 0x2ef20e4c9630392 0x199c2df81f91bb2 0x283c0f2844b0162 0x2c603b82690c2a) (w 0x7965cd8f1d18e5 0x2c64b180b11195 0x18547868e351d0d 0x2c4468422d80ee)) (q (w 0x7e4124812a8163 0x1e543f0804f1bb2 0x33cc1348615141e 0x23a095c0770cce) (w 0x3d243928d030996 0x1c1c5a78e1b02be 0x258c1fc812b15ce 0x1f743dd82cf0ffe))) (q (q (w 0x1854507866719e6 0x4322047c07704d2 0x258c047812b83ee 0x2c449b893d0cce) (w 0x2c603b81c90c2a 0xb3c3e181b51eb9 0x76e0ed8b4e83ef 0x33cc2258f3b03ed)) (q (w 0x225444f8667045a 0x72430a80b11132 0xdc08440b180ee 0x19fc2c28123077e) (w 0x112c142826d14a2 0x9247d841c98f52 0xb3c56a81c883ef 0x8b615e89068393))))) (q (q (q (q (w 0x1232117c0770206 0x1efc2e986d51cb2 0x39bc0e4423382f2 0x19b42c387488393) (w 0x72438f8bf2846b 0xb2445342378896 0xaf447e42419162 0x8dc49082888487)) (q (w 0x55c00e42378896 0x1efa00ec7dd177a 0xfbc0bc8393100e 0x49c537816300c6) (w 0x645c941638896 0x7dc858424f80c6 0x58c40387e502b6 0x143df87c70f86))) (q (q (w 0x11424d823302f2 0x19bc22583af0486 0x1dc143824f0cda 0x16401b83be800b) (w 0xb745ce800482c7 0x7438782db05ee 0x112c11b85bf045e 0x43fc85840058cde)) (q (w 0x2b544058b9d2052 0x1438382f90296 0x8dc2df866f0cda 0x201c85840058896) (w 0x2e940bc83f50f7e 0x161c3668287049e 0x7457a8bf30b02 0x69422585bf045e)))) (q (q (q (w 0x2b520fbc07708ea 0x7dc3838b7f17e6 0x8dc2df800508ea 0x1605888cb0896) (w 0x141d782bd0d41 0x2eea002c0770162 0x23420fbccb90afa 0x7740e44005800a)) (q (w 0x185422586671e76 0x2b546b941c980ee 0x3cec0e48475003a 0x1854225866703ba) (w 0x1446888cb00ee 0x1644388c70162 0x18845ec81e51525 0x39f454940b180da))) (q (q (w 0x6ea0e4c44b0c42 0x6ee03b80050dfe 0x720f2d0ef1861 0x35c14285bf1f82) (w 0x43c426e81b10afa 0x15cc0548c27162a 0x2a041be844b091e 0x1040368b9306b6)) (q (w 0x7637e80770c42 0x74054c02d1185 0x56c0f288c910da 0x1dc31083af1862) (w 0x233c03b8103118a 0x145a00ec1bb000a 0x35e225908b0082 0x27fc06b85810cd1))))))) (q (q (q (q (q (q (w 0x74383908b1712 0x112c54081bb052a 0x14020806d0c42 0x7646588d100ee) (w 0x2bbc049870d0aa9 0x2a041c0844b160e 0xfd43cc8c3102ae 0x18845c98667034a)) (q (w 0xfd40f6807700da 0x2e4c33381a51e76 0xe04310806d0896 0x10646880771502) (w 0x35cc56a82db044d 0x422c1298a810f32 0x7402088d10896 0xbaa002c8cb000a))) (q (q (w 0x277c07b80fb219e 0x765e9826912c6 0x39c42286310f55 0x745e9816315ea) (w 0x1dc310806d0246 0x10685e8b94803b 0x3caa002c005118d 0x14ec88f8ad5047e)) (q (w 0x2b9c6c491451e4a 0x1b43838b8915da 0x405a049c0770c42 0x57a06bc23f1e56) (w 0x3c940d2c7970f6e 0x1c1c06b809315da 0x6c603b862100da 0x30a002c005110d)))) (q (q (q (w 0x1dc02480c3802a 0x258a0ddc005119e 0x231445f81e58406 0x1dc00280150e7e) (w 0x5446241ed8376 0x7b615e81ec8407 0x1da113c7db1285 0x80401e40c38186)) (q (w 0x9a403b862112c6 0x422c3108f0f036a 0x23f201ec44b00ee 0x1dc310803d019a) (w 0xa5406688c4807b 0x1cfc0dd8f25007a 0x1400a80490936 0x232c03b81ed0c42))) (q (q (w 0xb3c5f082a8800b 0xf613487f71bba 0x33600181091405 0x3d32002c005118d) (w 0x36220dac37f0876 0x2bb43584115822a 0x25a46e28cd50912 0x3fc75a85ef1546)) (q (w 0x6ee1c280770c36 0x27ca002c005110d 0x9f443841ed8df2 0x80626f877f0112) (w 0x397c100835b1a05 0x5f60be8004845f 0x3d3400e841513f9 0x1dc618804106ba))))) (q (q (q (q (w 0x86e10d89e8803b 0x1e410d85391751 0xd7400e843b13fa 0x30c430d8bd30082) (w 0x5f4467401d80ee 0x5f61808bc480f3 0x441c0768f250189 0x86e3838aed15a6)) (q (w 0x228443685630015 0x34bc05d83e9001e 0x3d43d58b451f02 0x49c090805900c6) (w 0x137c2478b0f2186 0x9042be8c4e8017 0x2fcc34a8b33086e 0x8ce38382130cde))) (q (q (w 0x86c0f6800b1191 0x2422005c8d102fa 0x17c0af417d857a 0x1f7406287bb0122) (w 0x2b9c30d8f252072 0x1dc38380ed0356 0x9062d388d1046f 0x2b545998bf10281)) (q (w 0x191c29d8d8d0632 0x1c1c8a28d891e4a 0x2c0c1be85fe8283 0x1eec4ab815f0afa) (w 0x186c2d387dd15aa 0x2bb40a082331e4a 0x54c03b861b0e0e 0x9044648b0f03da)))) (q (q (q (w 0x137c24785a70016 0xbfc062400b91a2 0x2312119c9632072 0x3e5c36a400b8016) (w 0x9b4876848702f2 0x49c02c80630f56 0x230c3838aed0242 0x1e4002800b0436)) (q (w 0x18c1ab817c8437 0xd8a0bec21b024e 0x2fcc0b189ff2082 0x186c2278b0301ce) (w 0x1dc792870715da 0x38144fe8b3282c7 0x1edc05e8bf10cde 0x186c4ad816302be))) (q (q (w 0x230c03b870715da 0x2bb411b861b0282 0x5f400580770e0e 0x86e03c80050b4e) (w 0x31840af843b0169 0xd5c048805f01ce 0x256c75482bd1212 0x169c0be821b124e)) (q (w 0x1403c800b0c36 0x3c9410c400b80ee 0x2d613490cf00bf 0x35144508f7f0155) (w 0x7b471480f5168a 0x24c06b8aed016a 0x137c247806d0e0e 0x186c03c800b000a)))))) (q (q (q (q (q (w 0x6c2049c8d100ee 0x142d388c302c6 0x3f5407589628157 0x9b477040eb9e4a) (w 0x1eac7e48b910e46 0x396c01c843b1b0a 0x8fc7968a8902ee 0x256c30d8db7034a)) (q (w 0x1dc79281b71d52 0x2ac493908101d6 0x142d38c310126 0x2314005806d00f2) (w 0x199c04a8bc48017 0x11146458cd680f3 0x77473b84910876 0xedc2fc40938c36))) (q (q (w 0x265c0d481f91d0a 0x430c333807905ee 0x49c02c861b178a 0x24c5e2812b00ee) (w 0x199c03b861b0b4e 0x3f7c0fe828880f3 0x12055c12b00ee 0x233a03cc00b00f2)) (q (w 0x1ce449240eb8402 0x39bc69e828882c7 0x8e421d81f882fb 0xd840be814508ea) (w 0x23c07581630082 0x24c333861b1bb2 0x1d2a0bec0770b4e 0xa14366826b15aa)))) (q (q (q (w 0x696333808f012a 0x3262f980c90be9 0x169c049817d0349 0x1dc30d80ab00ee) (w 0x2c00288c50cce 0x9ac064407980f2 0x32604a82850da2 0x24220bec3951261)) (q (w 0x23420d2c0850112 0xedc56c407980f2 0x49c0478ad503ba 0x2bb46b9861b1e4a) (w 0x5e20d4c0770e0e 0x1ed43e087a5019a 0xe240af82870f6e 0x3d6456c844f0da2))) (q (q (w 0x23c56a814103ba 0x6a43838aed1ae6 0x234403b8f250c36 0x2c00280790b4e) (w 0xe240cb85f880f3 0x3ac00e8162811f 0x760be85a71bb2 0x2aa066c0951089)) (q (w 0x7406640ab8cce 0x24c333808f0f32 0x1dc30d80ab0b4e 0x1e4005800511a2) (w 0x2bb406b82e6803b 0x186c6b987990e0e 0x74468807700da 0x1dc101800b00f2))))) (q (q (q (q (w 0x1f346e187908017 0x1e608188ce803b 0xebc03b808711a1 0x57c7a78a88810f) (w 0x186c08a82cf1f8a 0x743dc8077036a 0x38ac7af812301f2 0x2b52047cc31036e)) (q (w 0x3c946b98a4f15b2 0x21e043800a8127 0x2c04390190091 0x3764438404980ee) (w 0x10dc4cf40eb914e 0x407a081c6a50d4e 0x3bac45f41159dd6 0x45608a800a832f))) (q (q (w 0x1dc30d8f25011d 0x142d3811500da 0x22fa047c0490016 0x2c024808f0376) (w 0x45615e80050b4e 0x1a8c3fb874116bd 0x368c62f8aed0d3a 0x11140c28e430e12)) (q (w 0x45453181b51e9a 0x12404783851c62 0x186c00580870e7e 0x1603b80050b4e) (w 0x2e04280891205 0x2d2002c0051195 0x11fc5bf40499e6e 0x2dfa043cad512ae)))) (q (q (q (w 0x293c59189e915b2 0x18541628bb50976 0x23e03b8f25070a 0x3702002c005110d) (w 0x25ac083848500b6 0x1ea440d80b30daa 0x258c4ef8f250296 0x3cdc134870715da)) (q (w 0x7da02dcfd512b6 0x2322059c15b089a 0x246a071c00501c6 0x41e03b891d008a) (w 0x456034815b024d 0x233a071c0e3117d 0x11dc07541a98462 0x3ae26f813d0aca))) (q (q (w 0x231409ec03f00ed 0x6d601f88c48363 0x6ee47e80151211 0x24aa071c2bd01c5) (w 0x24c20f6c945002a 0x2d5a0fbc951002a 0x73456b818b06fa 0x30dc5a9817106b6)) (q (w 0x7f603686210ca2 0x1446488c500ee 0x1dc03c88cf01c6 0x398c1ef8cc081c7) (w 0xc11942019026 0x7a440d86d50402 0x21544b182f90296 0x3b40d58269017a))))))))) (q (q (q (q (q (q (q (q (w 0x28205ec49b0e0e 0x41c4ef853f2072 0x231c0d583af017a 0x22fc002869901c6) (w 0x17a402440a1857a 0x22fc03b862100da 0x73a024c0a101c6 0x2f63838bf11fd2)) (q (w 0x21c3fb833f00c9 0x188403680bd0bd2 0x38c14a88c700ee 0x28402480050d32) (w 0xd647a38a688093 0x1e1c2398d348143 0xbd405041078b4e 0x9842398f252072))) (q (q (w 0x169c00289630f0e 0x1c1c07681ab15ce 0x83a024c04901c6 0x2863c386c51f0e) (w 0x12615e8049117d 0x2d4043cf25010d 0x1405e85e90d32 0x1b403b862101c6)) (q (w 0x17a404340498092 0x2d6310806d017a 0x21a0cbc1970091 0xaf40cb4087949e) (w 0x1dc71580b4832f 0x1a6402480e3032e 0x1a40594049800a 0x2ce02481b080d3)))) (q (q (q (w 0x2d649480151279 0xebc46483a911a1 0x1402480b3096e 0x265403886968093) (w 0x194435f86c7084e 0x1df413080450b36 0xebc46788c5118e 0x1242f38077000a)) (q (w 0x166c3ab40458e7e 0x3e2404d88a680e3 0x58c3a2852f0ada 0x143c3808901d6) (w 0x231400281a9045a 0x154a022c1b1008a 0x9a430a8a0f1406 0x2aa452e409b80ee))) (q (q (w 0x2441e084430b5e 0xfe404d8b9b023a 0x9a430a8a0f059e 0x2ce03b8d0d0356) (w 0x297459985eb0dc5 0x111c3f38aa91e5e 0x2441de83c10702 0xfe45cd811d02be)) (q (w 0x1f74167809b0f76 0x9a430a8a0f1e4a 0x2cc03b8ae70356 0x1240028699203e) (w 0x19c42544045808a 0x1f745bf89571072 0x1140d8409b95aa 0x2ce5dc893a808b))))) (q (q (q (q (w 0x233a071c4c1120d 0x16487b40eb9796 0x1efc3e2878b1006 0x2d7401c821e80b3) (w 0x1b443698e370bee 0xe1430a8179050e 0x7ec0ce403980ee 0x3fc4ef89631406)) (q (w 0x17da0cbcf251c62 0xbfc3688e37043e 0xef400c8289050e 0xe1430a800100c6) (w 0x184a031c0771e4a 0xe40cec2ff1396 0x3c940cb806300b2 0x38c430a808d070a))) (q (q (w 0x185404680eb00ee 0xe6024804500ee 0x9ac10e8fdf1779 0x5dc8678ef90512) (w 0x11603b8d170c2a 0x2545de85eb1f4d 0x2fc142817300b3 0x1143d5826d21da)) (q (w 0x1b40f987990246 0xe2403b8d170c2a 0x73c2f88b7e808b 0x3c940db824d15aa) (w 0x1b40f98799008a 0x11603b81150c2a 0x9343688fc10509 0x1dc30a81d51812)))) (q (q (q (w 0x21147e08bbc80c7 0x3f7c77c406380c6 0x145c03140eb82e6 0x4540228f4d0b5a) (w 0x3ac0918c311a2e 0x185403681f30f32 0x17c4166404580ee 0x93456a8839039e)) (q (w 0x1146ec82f7132e 0x3ac1c488450702 0x18543cc806d03e6 0x151402c406380ee) (w 0x18c5de826b219e 0x3ac1c488450246 0x18543cc806d03e6 0x1b44604405980ee))) (q (q (w 0x202031c845050a 0x3cb40ea8f630c72 0x265c0a2824d1006 0x18c6188dd905ee) (w 0x1854036812301d6 0x1dc56b8f4d07da 0x57c05681ce822b 0x201436a87bd0bda)) (q (w 0x27f44d08f7b0a32 0x9ac16f8fc1219e 0x45404a8bbd0ce2 0x7cc03180451862) (w 0x1854036812301d6 0x16456b8f4d07da 0xf74585405980ee 0x1d2c41c86710b1a)))))) (q (q (q (q (q (w 0x1c1c3ee8ad50e9a 0x114031805905f2 0x1b4091879903e6 0x6d403b861501d6) (w 0x12400280770d32 0x3ba40cf40458072 0x37f40a9878702c6 0x23c40e8a7d0166)) (q (w 0x1a645da858507c2 0x15f421b808d00da 0x103c53183ed030a 0x1dc1c286151e9a) (w 0x2cc80c816280b3 0x1ef411e80f280c7 0x214c77c8f251552 0x18c6d18af31942))) (q (q (w 0xfb403b808d0d32 0x30c42d68e4301d6 0x103c53183ed030a 0x1641c286151e9a) (w 0x12401c804500ee 0x7ec4ef4005800a 0x14443403992c6 0x44842ae9022800b)) (q (w 0x32c2ea8651034e 0x1df436086f90b7a 0x1dc30a835e808b 0x188403287f68093) (w 0x308c47e405980ee 0x2ef2031c8f91202 0x9a44b186e314aa 0x1abc5cf8b9d15aa)))) (q (q (q (w 0x2dec6388d5d0492 0x1f8c3ef88230fba 0x36fc82440658f2e 0x2360fc874f0d4a) (w 0x1994047c2c900c5 0x2b54464808d0167 0x11242bd8bbd12c6 0x1963ef806507b6)) (q (w 0x209425188111f9d 0x2443e587d10b56 0x91c73d81a1220e 0x258c2c08bad14a6) (w 0x2322046cb19064e 0x39bc17b80950166 0x1aba032c065011a 0x7e2046cb7b06aa))) (q (q (w 0x206436a874321c6 0x3d1c529808d07ba 0x404882490946 0x5e40aa81590006) (w 0x258c5de89df07f2 0x1f7c411882104d2 0xb3c3e187970fc6 0x4c0848122811b)) (q (w 0xa140bc826d0002 0xb2446440b38512 0x1c3460b40eb80c6 0x1a9c124844113d2) (w 0x1fcc3f18b7b0d4a 0x16343a740f38f2e 0x22449a41158656 0x18e03182c91286))))) (q (q (q (q (w 0x3cc1ed83dd0229 0x1fcc04680630cca 0x1943ef8797107a 0x16342428e628113) (w 0x1f3c41288390daa 0x91c0d087cb0fa2 0x33cc20d8bad14a6 0x1c3c1358b19064e)) (q (w 0x199423a8284811b 0x224135808d00c6 0x11245d2406580ca 0x34c38685870d4e) (w 0x19bc076804d179a 0x22635c88be809b 0x134464808f1642 0x194109873f0d32))) (q (q (w 0x3d841f889a0809b 0x19bc5e680d30d4e 0x34e08484c6811b 0x1eb40bc80030002) (w 0x163441a883d0f82 0x18c34a840d050e 0x1b34386874f011a 0x19bc02684911cee)) (q (w 0x1cfc34c80650426 0x294c1238e7a809b 0x9ac17b828480c7 0x1f7463881a280cb) (w 0x55c2bd80650fbe 0x1a7434f80ae811b 0x4840198126822b 0x616251881682b3)))) (q (q (q (w 0x24720bec17d1251 0x11440dc419782c6 0x69e0018108833f 0x1b343f683070509) (w 0x235c80b8b9d0fce 0x56403741a983ce 0x31cc2d6879f024e 0x136002804c80df)) (q (w 0x1f7c538841b0345 0x23a0d1c15700ca 0x5e400081a114a6 0x9ac3e087d3050e) (w 0x19ec538885510b6 0x6c6332807703da 0x1f943278249205d 0x6843e587cd107e))) (q (q (w 0x35740478a53048e 0x7b40d883db0836 0xcca0d8c66500ee 0x6c4029826b04d2) (w 0x114412441a38346 0x1e5c35286a70fc6 0x6c62bd806516f6 0x2de35380b70d59)) (q (w 0x56c41f87e50492 0x68488387cb0f9a 0x14c71980fb00c6 0x277c4b18f5301ee) (w 0x9a40d181b1009e 0x13e03b82bd0376 0x2464493857317cd 0x24f2031c9331172))))))) (q (q (q (q (q (q (w 0x7dc0be8015034a 0x49c883879c8347 0x396c10a80b8834b 0x294c10b80b68173) (w 0xc1c3f5884f0172 0x3ec07b81a502ae 0x3c344b1819f1eee 0x79c15e81bb04d2)) (q (w 0x13403b81a3009e 0xc069404d800a 0x60486a800e809f 0x2e619c88c0816f) (w 0x2404069c12912c5 0x232c488894304aa 0x232a07dc077000a 0x13602680fb01c2))) (q (q (w 0x407a070c2bd11f1 0x9ca026c8cf009a 0x29b42dc8cd90032 0x55c2a08ab702b2) (w 0x14f42d5895c81f7 0x441c5d784a10946 0x1cca094c3570122 0x1a144504181810a)) (q (w 0x30e407a8d19034b 0x6c409488c28363 0x6c41cd80888363 0x2fec49240899182) (w 0x1a4448384310252 0x245c1cd8c230d72 0x1dc00a86990112 0x6c612a88fa8113)))) (q (q (q (w 0x49c019854102d5 0x14a0b5c1571a32 0x11446540538d9a 0x1404488cf008b) (w 0x1cdc48740899192 0x2ef20eac9170373 0x51424884dd07fa 0x128c07a86cb0902)) (q (w 0x24488384c70942 0x77c0cb896306ae 0x79e1cd86f904d2 0x5e4250854b0b1d) (w 0x1eac87680bf19b2 0x48409380330682 0x23fc3bf860a83ef 0x79c61186910d72))) (q (q (w 0xe6c03b80150d32 0x26ea022c04503aa 0x154240812301ea 0x37441ad8b590942) (w 0xce47338197079e 0x1834022893b09ce 0x232404481d50736 0x1dc0da8005009a)) (q (w 0xe7c05b4045918a 0x1e4022404d8baa 0x34944e7404580ee 0x1e62e085d5009a) (w 0x8aa044c0051181 0x11205bc48f09c2 0x154445f40458072 0x3d4270812300aa))))) (q (q (q (q (w 0x11480f41d59872 0x154403f8b14808b 0x89a03fcc3909c2 0x16ac0c241e790ea) (w 0x235c58c83b11f62 0x1d742b08007173a 0xa744658bbd019a 0x3efc49a815701ee)) (q (w 0xbd40c081270246 0xa140e081bf037a 0x5dc79b8df91afa 0x12dc48881ed13be) (w 0x37e2003c07704d2 0x1c4ef88d50316 0x4f40448005008a 0x429c35640078072))) (q (q (w 0x2ec411f866f203a 0x18740ab808d138e 0xb4485418180ee 0x44c87888a0805b) (w 0x3d468c80b7117e 0x6c205bc1df1872 0x1dc25b816b0302 0x191403d81028227)) (q (w 0x199421a81d70862 0x175461186271d1e 0x1ee34c8077002a 0x14c41838235159d) (w 0x59403d88c28207 0x187483a88a110da 0x1dc002825500ee 0x1ee0028113117e)))) (q (q (q (w 0x1dfc30580a50275 0x378c41640a591fe 0x10c4088800f06e6 0x189c747839f084e) (w 0x95434c85d51846 0x2941cd8077002a 0x22400280b700f6 0x4f400380451192)) (q (w 0x3b3c0308efe80f7 0x91430e81d1092a 0x2960b981e300ee 0x29446580c70361) (w 0x5cc03b90ed016e 0x11400288c90112 0x79c467807b000e 0xfcc081400780ee))) (q (q (w 0x284c14486cd04d6 0x233a022c28714da 0x303407e4007800e 0x25203dcd1902ae) (w 0x199c4b1812b011a 0x4072044c269141e 0x2340ee821d214e 0x55c4e38bb10156)) (q (w 0x22fa046c0770c1e 0x35144ca40a584aa 0x4fc68c802b01ea 0xae37e84e1091e) (w 0x22603b860f0111 0x230404480d31195 0x1dc0da8007000a 0x183c05580c88113)))))) (q (q (q (q (q (w 0xe3a05bc66700ee 0x6a481e8ad9006e 0x2dc0ee8449087a 0x23403b860f0156) (w 0x36d2046c007000a 0x1b7c14282a705ea 0xbd46d340c783ae 0x14bc2988a570e76)) (q (w 0x3c5c250849f07e6 0x1b7c06386cd0da6 0x31e465865103ae 0x1dc002808d0149) (w 0x4dc03b81b50112 0x1e640da408980ee 0x602046c0770036 0x69446040c997a6))) (q (q (w 0x34e00280890192 0x232c00f825511f1 0x1c044808d01a6 0x18a069c077000a) (w 0xac62e88b921e2 0x34c48c81bb09c2 0x1dc00d849b091e 0x1c04480c3011a)) (q (w 0x1dc00d88c5000a 0x1fa416d80ee8057 0x249c17680fb12c6 0x3b1482d8799219e) (w 0x18e03b801104d2 0x230a016c02d00ed 0xe0c142408d8056 0x383c09386d1038e)))) (q (q (q (w 0x199c03b86170522 0x11241c140c382ee 0x185c04a823f03ba 0x16ac58340d38cce) (w 0x34c1428a390d9a 0x2ac02281770186 0x185c064808d008b 0x1c04484b700ee)) (q (w 0x18dc063408d800a 0xb404681b11196 0xac03180770c2e 0xb600280070112) (w 0x185c48d80c90089 0x644029404580ee 0x1ec71f8e89160e 0x1dc30b80450b0a))) (q (q (w 0xb40da40458cce 0x952016c077096e 0xb4071834d008a 0x224015801100c6) (w 0xae003800500ee 0x441a016c1df0371 0x1f0c0bc8091217a 0x277c4b18065059e)) (q (w 0x232c3be8070808b 0x5c402280950cce 0x277c01c8cd105ea 0xb40cb826912c6) (w 0xa140fd81f68073 0x4843d5826d21da 0x116093834102b2 0x29b2029c629204d))))) (q (q (q (q (w 0x18e6d38019028a 0x2ac07983ed03f1 0x32b480240718cce 0x77480e86c90e1a) (w 0x2ac038821d0922 0x1140208155014a 0x65c0328039096e 0x25d2022c077005a)) (q (w 0x75c36f8b491532 0x183c465877d0ca2 0x18aa038c0770c1a 0x1e2c4018639017e) (w 0x14e02987bf0f8a 0x1b2465683f113f9 0x12440ee901d0e9e 0x199c05b821d1cee))) (q (q (w 0x11425b8077014a 0xb40cb803900e2 0x8400d81628073 0xe400dc9b902fa) (w 0x33c42fc403980ee 0x14e42a58b2314ae 0x11605f8cd90942 0x1b3c3ee86730be9)) (q (w 0x1740228fd10eba 0x4840938159181a 0x1dc30b806517a6 0x200c7c18206808b) (w 0x124202ec7dd15aa 0x174038c1911eaa 0x10405280630cce 0x2f4c3cc84b7008a)))) (q (q (q (w 0x6c016819700ca 0x10603b80390c2e 0x403081f30199 0x1dc30b80ab0cce) (w 0x25402e8b94808b 0x199c30b807080bb 0x254737805c80c7 0x199c055804500c6)) (q (w 0x10430b8799014a 0x12dc01c802d032e 0x12dc0d180770036 0x14a00dc0770036) (w 0x48409383410066 0xce19c88c2805b 0x14003802b0035 0x3d543a44007919e))) (q (q (w 0x28a00dc6730322 0xae5e8800f00e6 0x3964599869d14b9 0x1b544098e630a66) (w 0x1f0c0bc881b0006 0x293c792814b03d2 0x3b44b189df04d2 0xd454540398e0e)) (q (w 0x3c94062805f1736 0x3b8201ac9630296 0x215401a80030402 0x52c3cb81e90072) (w 0x258c1348a4f1e4a 0x4a401cc70701da 0x293c01c8ea3149e 0x231201cc007000a)))))))) (q (q (q (q (q (w 0xe4464804183aa 0x297201cc0051182 0x255c5ce83190c7a 0x1ea40d3404596fe) (w 0x31cc03781590242 0x3d24599819f0b5a 0x11456a866f17e6 0x14e5278f250e0e)) (q (w 0x295c83e85871cb9 0x12142518aa70032 0x20ac29f82e903a6 0x1452780391186) (w 0x22fa01cc0070e0e 0x230446488c500fe 0x3c9430c405d800a 0x16144b6895700c7))) (q (q (w 0xe600380391dd6 0x19648680151231 0x1be03b80390369 0x22fa038c2bd0231) (w 0x230403888d100f2 0x1bc46485a71dd6 0x1c600280070072 0x1c4039c011124d)) (q (w 0x1dc01c806f1312 0x1dc30781da8073 0x3a8c00f88c280df 0x1f7c3ee806f1196) (w 0x34340d5826919a2 0x1be03b81b51182 0x1914038c5bb1a81 0x1dc307805280f3)))) (q (q (q (w 0x2304268805380de 0x1be00280070072 0x20ac29f82ab05d1 0x1452780531186) (w 0x1bc00387071e2e 0x14e03b81b50072 0x18a037c17100f1 0x16144ab9001044a)) (q (w 0x25ba03cc70712da 0x131c197803d0b56 0x3fc545819b04d2 0x150c54d403d80f2) (w 0x14744d5813080f7 0x1fe2bf84890e12 0x78472d8e8d0509 0x1dc792860f0b5e))) (q (q (w 0xf480f40898cd6 0xe6003803900a6 0x50201ec4b11195 0x3b401a405395ce) (w 0x2360ce8707006b 0x1446480411181 0x1c1c88380348083 0xb44614035833a)) (q (w 0x6d400380350082 0x3aa01ac077000a 0x2684109840d0d2a 0x14ec5bf8b3300c6) (w 0x3bf4516869b0c8e 0x1cfc1808ae700a6 0x1a6403b81b5033a 0x27c08a8a5c8083))))) (q (q (q (q (w 0x398c1ef85131666 0x1b540af8a531026 0x1e8c3dd87cd0342 0x400980171046) (w 0x1f7416781e90006 0x277c076808d0fbe 0x3c940ce870704d2 0x6d424d805d00a7)) (q (w 0xe401a804100ee 0x231202ec005000e 0x103446088c91d1e 0x24402984a31d42) (w 0x6d439f8963011a 0x14e020869900ee 0x1aac0578bbf03a5 0x884688858d154a))) (q (q (w 0x19bc80b815f1666 0x1e5c41e87b917e2 0x1e9c3d687a90f82 0x41a081230212) (w 0x3c940ce87070006 0x84c34a808e8123 0x2ccc4d08063081a 0x14dc082854916fe)) (q (w 0x6d4792819d0e7e 0x23e34c88c900ee 0x29b4251864706c9 0x230c048808f14ba) (w 0x674020805d00a6 0x1401c81b5000e 0x2ca020c03500ee 0x212442987a50f8e)))) (q (q (w 0x11c479140538c9a 0x2ccc2be80e10a2a 0x14bc29d8d8d0446 0x3bf4516808707ee) (w 0x232c0da830115ce 0x2cca02ec077118a 0x2a94057841d083e 0x92c10083771d42)) (q (w 0x1eec3f086d502be 0x4c00b885b1046 0xb3c3ca81e90006 0x3b404687df0fba) (w 0x1c1c134896313be 0x1dc0da8f25033a 0x1c15300ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,170159794721453710608482833858388973330457),(2,10201145397),(3,83571205644313),(5,139104328884336),(8,17114497145),(10,17114521721),(13,4685941425714630090793),(14,8052374135007485404650563811999750),(15,16174981321),(16,123703179010133),(17,544755279439118145865691381904),(18,968391031362994228),(19,27203708975708465048649732),(20,626462949731893429312716677255),(21,539804728687429599710227349649),(22,3136270780843537203225),(23,14295834777),(25,123709488177236),(26,45942944668485653083979801),(27,4764934151),(28,684600473231360025),(30,14295105608),(31,14429438073),(32,45943350568931011546382361),(33,4169432591650964299855),(34,314474553079782135336167489580),(35,972895731307454597),(36,314474552710770679473701822508),(37,572017632325853206),(38,574474001812025962054066348072),(39,688320655740280225601519927301),(40,8117549295362765340820),(41,18611402936584278814240106696319238169),(44,2576175538527085484812447072559145),(45,1416267480067610102345729331721828230555312152),(46,26587095494228173867366700539539947549),(47,309501634506926831462938378244),(49,4686035979313888010286),(50,900789202827526216),(52,609131486839312320218980884497),(55,959377228863701029),(56,1062966623538020392),(57,116556689252436),(59,983093),(60,38388006922706997456838681),(61,1837537373954220110),(63,5719949022559438141061568426901529),(64,1459212463857246245),(65,7969961830870668206214),(66,16980385847),(67,38388006963242140667650094),(68,2535581006038756241226440072593441),(69,77379997225455333127299232),(73,314474553079782138635239211061),(75,42041297962314610478772947590270664777),(76,563012082338471968),(77,21104029989330661426832836753604591660),(78,129756533653668),(80,4888635188482049043042334944518269),(83,1085491219684106393),(84,64987585124560023898038325),(88,21103948884451349357563186867280748548),(90,1008875593884500054),(92,123709488275528),(94,4686036001853406519304),(101,132506655056079),(103,5131989435056580243812910122565779),(106,9076816018191838306356),(107,38387896287282397079478280),(108,117107988783156),(109,24759589573900113011479607078572859417),(110,109959283810345),(112,109955995058216),(114,20771641885506934663654495469762322457),(115,3837305617285277491205),(116,117108525670452),(118,572024226576769071),(120,954848892909838389),(131,1085491219684565020),(133,1085491219684565152),(135,38387859348754407243718697),(139,2576175538828874190838386907365422),(143,26296350424623101667254297),(150,391843407506776071),(156,1013410529593393224),(161,76775645023134608787054775),(163,1139543211977138389),(164,4648827229846032924694),(179,77380661308244735986737168),(183,807162900397206027469699883031),(189,38388006868658302424105004),(191,596759038729724015453832396852),(193,11611185204),(195,11074052148),(196,139104395796637),(199,139103322169497),(204,153523003019512336662214680583),(206,8389042221),(213,572025875844210733),(214,76775645023134608787054738),(215,4990069519723467428909853051076740),(217,819750800901324841),(218,8456708182),(219,68723033874473),(220,139101643472968),(225,38084373326079461861720089),(226,70126220946839223790018693),(228,40878122108422338876237323709953867801),(229,4888632710788249733009307142922386),(236,21104030014089462360109902238228889646),(242,4649142504360675549209),(244,220455974060076),(245,983080),(247,1013432526336352469),(249,4685941425711475925000),(254,626470506182398303005783171097),(255,68727664771117),(258,563017030140862524),(261,27808430148949908442652697),(262,1360485669730347099899032106072221965416079364),(264,1148541614333436064),(276,1144037464882528343),(279,5132006767729172664608014987608089),(282,572024230469443663),(295,34155991763769904284770309),(304,16174686248),(319,3394583760066339667993),(326,983142),(332,38387859348748908074704921),(343,36876001039406278252265522),(347,314474553005990655443782287404),(348,38388006873148707509223452),(350,1499176),(354,572025879065714767),(357,2039860),(359,217707194990636),(364,314474553374970580061811040311),(368,119860794826897),(381,954848891298914397),(386,2250764014361342476316),(393,12684861492),(394,14905541237433698803765),(399,1153060607123234868),(400,562980193548214313),(410,123709286195287),(412,123709488275657),(417,1135023664799686749),(423,7896161326732369723446),(438,1067422939064475677),(443,37783064348007572443684917),(453,37782141844153106822406162),(454,4169432557562009690129),(456,995364245313331229),(459,123709421158521),(460,633898146602546530435076145214),(465,348491351847953542196158116166552958214279),(468,1148550411634524360),(473,1085494518890553545),(474,2662693),(481,136905372737751),(485,3837337145229770563589),(489,8523364146484884848772),(490,8560262138234951237765),(496,224306412503116),(508,1787959292192882713),(516,138554573168781),(557,14295441480),(562,544997684231725141),(563,609138438975003871652071530521),(569,10805313564),(577,16711024712),(595,108310284689493),(597,584376011005927966967048994868),(610,47834259382294),(611,238718269719232517),(616,14295834736),(618,999917878962077846),(620,132506654974148),(639,2576143351783574328584661903982636),(640,609136020532996767301737037958),(650,123151745204264),(658,628947897159993720095716720790),(681,4611933745547038752772),(688,224851335888900),(692,508963389318750249),(698,1008894837753905168),(705,76775645023134608787054745),(720,4685981958108659130390),(734,132506789404712),(736,128108608430120),(737,426024),(747,9150666052579047833641),(748,9150094024497334394897),(754,702614873888448537),(759,3800475183379724541977),(772,68725181653069),(773,9445746393866841956377),(777,68726724984885),(793,15100510263),(805,76170591596807562296205337),(826,628941248031092350388593606804),(857,3837170492802037260324),(859,4132561616001506328620),(883,1144046810798473288),(886,1153060609606910004),(907,1130522268155822230),(918,563012082002665501),(942,222652312633348),(965,213856219611140),(968,218254266122244),(970,213858904293420),(971,216057927548972),(982,3350807),(985,3350811),(989,3318049),(992,3219749),(993,3252517),(1006,222105241501740),(1007,224854020571180),(1025,3318085),(1029,3252551),(1030,3318087),(1034,217709342736460),(1037,26643054691),(1041,27381252195),(1042,26374619235),(1043,27112816739),(1047,138544975421525),(1048,77380661380305078602809497),(1051,88255421988844984502124548),(1052,3318111),(1053,8892371098750474723463),(1058,2213848004917117394950),(1061,85770296270901),(1071,127554355568739),(1106,139100904914972),(1129,4649142491166938611741),(1130,127008023060646),(1168,508963937866588197),(1195,69827377741886),(1197,563012081533165641),(1201,4026982453),(1206,572025878663061551),(1207,47832447057945),(1210,1153060609606951132),(1211,1153060609002791125),(1220,6510272597),(1222,68725986730013),(1226,139103053717710),(1230,562979093835259945),(1232,3542202753600629358668),(1254,10805780508),(1255,121510330744989),(1259,1253416),(1262,77380144799410671112683673),(1263,3691421732),(1264,1153060609002799292),(1265,1153060608666992819),(1272,1013428127953821748),(1274,31131979875570177766735876),(1278,3542202751401538994252),(1279,69827377619015),(1290,68725651243061),(1292,572025878662783005),(1295,1013430876733325513),(1297,117108257235078),(1302,69827377725500),(1303,9298240004618700071108),(1313,900803498021822473),(1316,9298240004618700030148),(1318,68726725247061),(1321,34088551882790),(1325,8117540287063193264262),(1326,69827377856604),(1328,53332018872349),(1343,4169401049959085973512),(1344,4169401049959085973529),(1347,8560307180824805031988),(1348,4169292949822187552793),(1351,4685909891719534927897),(1352,563017031214399533),(1358,13221199957),(1360,4685981958111276490793),(1363,68727664648261),(1364,4132561606655657492524),(1365,4132561614353581309996),(1379,3800421132487614603289),(1381,16980517041),(1384,1044959372659425413),(1386,283758665985802284),(1395,68723168157725),(1398,563017031214342189),(1399,508960090515800137),(1404,972895731307806868),(1420,69825297080375),(1426,468430991934283783),(1427,37783101264014815430705177),(1428,4058752127206894788649),(1429,443749310251506649769545999409062447751174),(1433,69827377872990),(1434,77380661380305078804144288),(1437,40878588655868438485289975538365308936),(1440,609136625549358370994986082329),(1441,53332421566486),(1442,9076811516241478590614),(1443,1035937873579024425),(1444,1153060609606951100),(1447,572025879736934494),(1448,436896997912944672),(1458,123151745204276),(1471,69827377872958),(1476,37783433377475084505653256),(1480,3136320334185749331972),(1481,4169432588350818648072),(1486,69825498669118),(1487,1837530776884428881),(1491,59929558425677),(1494,34088551653395),(1496,572010485097168925),(1507,1837521980522930254),(1510,69822679752751),(1518,10805813264),(1525,68725651234845),(1529,4686022496006152257583),(1531,4685972942113311342617),(1532,314470621930798349222781698064),(1542,22542136057861),(1543,139653010940109),(1549,65289410570969868984828037),(1553,130857387614409),(1558,572024229395554336),(1560,40134926139417),(1562,247720521641435143),(1569,972895723387936791),(1570,572024229395554366),(1572,9076811512392852299977),(1587,3800358072196287201305),(1591,1153060609002537147),(1592,1824027674583752780),(1593,1783495277937418316),(1604,72846340893919642727358599),(1610,8523395679932774531204),(1618,37783064370525570580521001),(1620,3837386691972967055367),(1640,572013781216280623),(1647,132506654711860),(1652,123709756711113),(1662,120960709206217),(1669,563003285842878496),(1671,77380144799411771564171424),(1672,6376087637),(1675,436889298781052953),(1685,1787959291387576345),(1698,9076770979996205965462),(1700,9335020892328060756020),(1707,1139543212446990500),(1709,1139528917520589001),(1711,9335025395928627650713),(1712,9482599315528928624776),(1721,572025879736934462),(1726,30239321432071),(1727,7969714099905612644361),(1729,70126220505428727356121113),(1730,414377900197355526),(1732,68725651185693),(1734,38388006891177951707627582),(1735,1040449724912705683),(1736,4686036001855554265096),(1744,436896996301971481),(1753,9445818437715709108369),(1760,38386715538020300621275180),(1766,116556353568855),(1768,123709689569481),(1780,22542136057873),(1781,118211795820692),(1783,69827377741871),(1784,1153061699789250623),(1788,38385424153325907137044505),(1790,15944596463624),(1793,314455812589526081664652034054),(1794,4686036006805034360880),(1795,990909030104375444),(1796,423386197419933721),(1799,508960089911697440),(1805,4686036006805437251688),(1806,563003284903239712),(1813,391853303446970393),(1815,47833453633555),(1817,33539064520742),(1821,6644531285),(1822,70125667490469417988948020),(1827,47832447107091),(1828,563017029335531597),(1833,309519165997522238921828179974),(1838,572019281391935567),(1840,307043285955930541509908742220),(1843,1040455223679312073),(1845,2069045966237253913933491984211972),(1855,1144037465621504206),(1863,9372026980363044241609),(1864,4058752127205888040982),(1865,572013781216305199),(1876,68725181423645),(1879,2109625640422907954463209425141764),(1882,391847256133115929),(1883,9076870067985174806567),(1885,807160482324201356930176049158),(1886,9076870068535266394247),(1888,4132561602807366795308),(1890,463904850171043881),(1893,29017540449518823783596048),(1894,37783101318059662709833774),(1896,4464575966839121977352),(1901,4169432557562143907857),(1903,549493036447866899),(1905,51682885427219),(1907,436895896790343705),(1909,3763527634444456624153),(1912,68723033800733),(1915,463904850170945558),(1918,69827377856572),(1930,14647174208971610841094),(1931,572024229798355023),(1933,70126220870269782511984775),(1938,8389091381),(1939,4685981958660092977200),(1940,3837283095438514528281),(1942,4464440855001540362265),(1943,68726725271643),(1947,571987392802971689),(1956,4612235519711716900941),(1960,68010268667072701447536797),(1964,468430992672546863),(1967,47831507476487),(1968,508963938873499696),(1971,4612194982365254754352),(1974,572025877991931983),(1979,4648854256392002174998),(1984,9076811514592278274198),(1998,1253428),(2001,1085491220154228889),(2007,1499188),(2015,139104395796668),(2018,1783487578738401321),(2019,127007888842916),(2026,30240126869509),(2039,4649011904371877355596),(2040,314466089934835922396606816260),(2048,563017030140936269),(2049,990909029499961491),(2051,563001636575420442),(2052,51132995616845),(2057,1135030266232430748),(2060,117106310848599),(2064,10773137257317372592132),(2068,572025878663061566),(2073,31435650361178962618818585),(2078,98834371735454046510235724),(2084,508960090381033489),(2085,4464607518426269147177),(2087,633902075796053850299794325710),(2092,572019281995980887),(2093,463901001746030614),(2100,3837359658831538847752),(2105,16980090932),(2106,53329065615377),(2107,38385719337267581029810204),(2108,391843407708102681),(2117,4612194969170645196841),(2124,126451958226985),(2136,807168341448901064183173947460),(2146,572010485164662857),(2147,119860794851527),(2149,2069028632356399463574783756935207),(2151,29140413915141),(2165,8523395679932775022742),(2166,3557064723),(2169,38388006895683750760710169),(2180,69825095983126),(2181,3579060193706555678737),(2186,16980295892),(2188,123155772473377),(2191,2576175541549842782730036271595564),(2198,8523368657784918974599),(2206,7969930299079092658311),(2207,37782068178787746623897644),(2209,85770296074293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2611480 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x145423882610141 0x16f400188a101c2 0x10446588c900ba 0x6d4003803502a6) (w 0xe03b80050072 0xe3a009c1071215 0x203414e85f913fe 0x154c18a8001098e)) (q (w 0x5e2000c26919a2 0xa1c3e087ad009e 0xe3c3688809101e 0x18c4ff80371eb2) (w 0x35cc0ce80010126 0x6d403b860f0cce 0x153c029400180ee 0xc045738a2d1dfa))) (q (q (w 0xcc0094017833a 0x1e1c1ac4013918e 0x54c19288c704c2 0x14dc2a483f91b1a) (w 0x258c1bb82cf05ea 0x3c940ce826919a2 0x232c46280170026 0x1e1c68740338002)) (q (w 0xb40a988c71182 0x26c3398b330afa 0x3c9400b80130066 0x446588c5033a) (w 0x1c01c8077036a 0xd3a000c003000a 0x19140b88071057a 0x12dc1808ef11dfa)))) (q (q (q (w 0x132001c0771dd6 0x170445f88a10ace 0x844618eeb1192 0x1454070800300ee) (w 0x1bc30940039dd6 0x2342009c3011de2 0x38400984730422 0x145401080730027)) (q (w 0xe03b8eeb0006 0xa00bc13911f1 0x401c8007000a 0xc9c263820c8007) (w 0x3fc2f78e930356 0xb638382691d6a 0x12fc36884c72041 0x1f0c3ef80931eb2))) (q (q (w 0x3d2440a83e11e4a 0x41643338b4f15da 0xb14383860f1ae6 0xd3a019c02d00ee) (w 0x5c01ac01f0272 0xb403b84b7118e 0x231a016c0331196 0x1dc23280730026)) (q (w 0x243a009c02d03ca 0xd428a4017802e 0x1dc00988cb002e 0xc01681e5096e) (w 0xe400380050002 0xe0b482108003 0x2342009c3391189 0x4c460402d8022))))) (q (q (q (q (w 0x4e403b4013800a 0x3d82019c005117e 0x26c7a489fd047e 0x6743838667169e) (w 0xd603b861d1e4a 0x139c39f81431191 0xcc01a88bf0d32 0x4c46188c50b4e)) (q (w 0x37e2019c0070002 0xd64ef805f037e 0x6740198fd501da 0xce00380010e0e) (w 0x20e4688866d0b19 0x2b543ee895716fe 0x2ccc7a489fc806f 0xdc11f866f1c0a))) (q (q (w 0x67438380170c3a 0xd200bc0771e4a 0xd60ce8fd51e6e 0x4c019890b002e) (w 0x1c00080050b4e 0x2fc04982ae8027 0x1e44090838f04da 0x160463985ad1016)) (q (w 0x18402b8b331e92 0x2b5405e866f17e6 0x1874792819d008a 0x5e03b8707046a) (w 0xce01a84d1118e 0x231c00b8ca51185 0x1c00280010066 0x1c00080350026)))) (q (q (q (w 0x72009c0051182 0x208c76f875d00c2 0x1f743ef82cf1ae6 0x3d7c792861d00c6) (w 0x5e03b870715da 0x162c0338f491d95 0x37bc06b866f17e6 0x1874792817b002e)) (q (w 0x5e383807715da 0xce83c85a709a2 0x3db201bc33500ed 0xda01cc58b1cba) (w 0x41e400b40338066 0x4c01988c0802f 0xce00280070002 0x231c4b68079010d))) (q (q (w 0x40a200bc01720f2 0x5c4b6803500c6 0x1c00280130066 0x1dc0da80138002) (w 0x26743668aec802f 0x191404e8a1e8067 0x362430981710a5e 0x1cc450836f1de2)) (q (w 0x1c8a180770042 0xaca01ac013002e 0x15f426180f50692 0x22fc0b48f510b9e) (w 0x1ba4240913d20f2 0x159c50f8a5b0db6 0xdbc6748dd1006a 0x84039800109e6)))))) (q (q (q (q (q (w 0x230403b8013002e 0x441144021800a 0x1401e403580ee 0x4c00b8021006a) (w 0xae170802a806f 0xcc50a8089023d 0x5c47e388c9164e 0xd401b88c70512)) (q (w 0x400b80130042 0x1fc7664041800e 0x7a403d87af0e4e 0x1b3436885690fbe) (w 0x1874021898d0066 0x3f140e7404580ee 0x48c07c879113ea 0x13603b8f5f0c3a))) (q (q (w 0x13e1f08b9f1ecd 0x1584099848b0181 0x4745a1804f0f66 0x433c143804d038e) (w 0x3f12021c043008a 0x1dc30e81d1003a 0x18408e8e6a803b 0x43b414386d3003a)) (q (w 0x3f1c464401d9ebe 0x3d7c021801d02e2 0x2c9c4c680330c3a 0xcc0e182f900ee) (w 0xdc00288c70082 0x5c0098021006a 0x1446080070002 0x57421f84fe8003)))) (q (q (q (w 0x16cc2d88b33200e 0x1e543da87dd18e2 0x60008886800b 0x3a3c0d684971891) (w 0x2ca2003c4e70df2 0x4e550905b1886 0x43aa00bc16d0215 0x200ec4e5091e)) (q (w 0x63c463402193ae 0xf4a019c001119e 0x7141e9403580fa 0x191410485de806f) (w 0xbd452e814f0046 0x3c940db8845056e 0x233a011c0211666 0xc40b080230312))) (q (q (w 0x8400d86371912 0xe7408684d50afa 0xd0a00dc00109de 0x44646b085b512ea) (w 0x2322011c00101e2 0x1c5c011803f0036 0x3224017857d181e 0x149436c8e7f086e)) (q (w 0xf5c21285a30a52 0x1dc00a80750c6e 0x13bc1ce810d09aa 0x2a8445f401b8002) (w 0xe7408684d50afa 0x232c010800109de 0x232403b84b7036a 0x1200dc8c70036))))) (q (q (q (q (w 0x2f1c46785b10c12 0x4c478b8d570e8e 0x1ebc36485d11652 0x1f7c4618ca90076) (w 0x5c40b98e0303d2 0x65476281cd064e 0x408d826920b6 0x1601081f30d32)) (q (w 0x2ec00280d11afd 0x416c07a8c1b001e 0x13bc09f8161117e 0x18dc000802f0042) (w 0x3f547578a60800b 0x46c0ca88c31142 0x1445f80210002 0x1625b8001005e))) (q (q (w 0x4e33380130041 0x13bc00288cb117e 0x1dc25b81b50002 0x16463801b1192) (w 0x325429284311845 0x1be42778009021a 0x18b41ea40098736 0xd46c7800f0736)) (q (w 0x1dc00a84ef0012 0x5427785830002 0x16002800100ee 0x1e1c4ee83911141) (w 0x4002816d014e 0x13bc00988c88037 0x233c383801b1196 0x22fc0008005031e)))) (q (q (q (w 0x6e03b84b7036a 0x46c784ef0395 0x13bc2c18e671ba2 0x6c0008077002a) (w 0x1600082bf000a 0x6e03b80212132 0x24007803507a9 0x5400d8d8f0736)) (q (w 0x14306800109de 0x20ec01b400980ee 0x11c42cb808b209e 0x13bc0b68fa30f0e) (w 0x183430e88cb0012 0x540108001000a 0x33c5a4400580ee 0x140400786d70dba))) (q (q (w 0x3d41d180471446 0x1dc00a802120b6 0x42478d5f031e 0x2324002877d12ee) (w 0x1405480768013 0x3c2728008801f 0x4467818f118e 0xd6c8348aa88013)) (q (w 0x4bc57c8a5d00aa 0x416c3ef80f500f6 0x232406f810f00b2 0x28644e688a11182) (w 0x3cdc19080050002 0x6e24d80770042 0x400d8017118d 0x230a00bc0090d32))))))) (q (q (q (q (q (q (w 0x3c46380a71096 0x5a004c0090002 0x6d4000800909ca 0x232a004c077096e) (w 0x2600488c90026 0x1394275800f118d 0x12dc0da80010012 0x72004c8bf00ee)) (q (w 0x288c37c8d450cea 0x4e272848f225a 0x5e00084e50105 0x2403b80150025) (w 0x123c89680170002 0x169c00084e50012 0x5e7c081ee8027 0x2437c801d118e))) (q (q (w 0x20c009800109ca 0x1394004848f225a 0x3e00780138002 0x29c450401b8066) (w 0x231c4618ea91196 0x4009800f0036 0x4e00988c2801f 0x408d805b1181)) (q (w 0x242f38005096e 0x6c0108013001e 0x22fc03b84b7036a 0x2302004c001057e) (w 0x840048621000a 0x4064462400580ee 0x3e00280770013 0xe2a002c0051189)))) (q (q (q (w 0x8479b85851dc6 0x6e22d80008027 0x9a47bb81010715 0x4c4b180210642) (w 0x2d4468583e08027 0x73c035815d1c3a 0x15843c582170f6a 0x1acc7238a5302ee)) (q (w 0x408d8013031a 0x2b9c0108269025a 0xe2a009c0050036 0x3c94167881b1dbe) (w 0xc8402487071e6e 0x6e002801b0042 0x1e1c4688b351061 0x232c00084f702da))) (q (q (w 0x3c00d8013118e 0x17642b38166803b 0x1dc01086ff1142 0x23443b9800109ee) (w 0x6c573800108b6 0x3c00988c7003a 0x3734002400f917e 0x2007c077001e)) (q (w 0x116a007c00f057e 0x8403b80010c42 0x26244618001801e 0xcd4002400f800a) (w 0x1dc000800f118e 0x352002cf9d0003 0x28bc71e400f8002 0x17541b784f30c4e))))) (q (q (q (q (w 0x42e140138002 0x3a3c07490128037 0x419c8deb19fa 0x8604288c6803b) (w 0x21b2011c005110d 0x94270802920ea 0xbe0008d5b06de 0xc62d08ff11541)) (q (w 0x37a2017c02f1181 0x3a401488792232 0x356c1b7802509c2 0x6e400083391bd6) (w 0x6c4678023005e 0x319c68b88b0804b 0x278c36f84ab02e2 0x41cc18f89e11692))) (q (q (w 0xa600086510efa 0x3ebc361846310e1 0x12ac0c181f10d0e 0x1b5c36f899500d2) (w 0x31bc5a489e30e7a 0x123c3be8acb20e6 0x7f401480010ca2 0x9400d86210046)) (q (w 0x2e4c4654029919e 0x22840008d4906b6 0xa4310806d1a2e 0x6c0128023119e) (w 0x1cf436f84aa8053 0x1df48398b4913c6 0x43288c6702e2 0x51c0fe893516ca)))) (q (q (q (w 0x6c01280230052 0x233a017c001119e 0x2d92010c0290042 0x8bc00540338002) (w 0x8c01480210066 0x233c00d80250c42 0xb2c4668009005e 0x416540098002)) (q (w 0x40c38ad08017 0x966c182d88043 0x3aea014c9f11161 0x122c7238e2f098a) (w 0xbe07f880b0f22 0x3b440f981f517f1 0x1b4310819518ce 0x30c40ad88c90067))) (q (q (w 0xed41b34035807a 0x3ca400c8aa7106e 0x319c7688033015a 0x1c1c0368621032a) (w 0xa449540198002 0x30c401a88c70032 0x424d8009007a 0x42c49a4029836a)) (q (w 0x42c05a40359256 0x55401a8033118a 0x30c40a9802902ae 0x30c401e4029807a) (w 0x3c09a81ae806b 0xc4c4e78051029a 0x188c0108cdf01d2 0x437c80cb0baa)))))) (q (q (q (q (q (w 0x8646281531142 0x55c462810b118d 0xa401a81530042 0x6600c8c308043) (w 0x2302010c0211195 0xa600080e91bd6 0xd6458903d1655 0x7fc5f58dc1223d)) (q (w 0xd42a38bb114ba 0x30b404c8c350052 0x8400487070c3a 0xde05c88c6806b) (w 0x20240b74035806a 0x27fc36887970546 0x386c2fc85f50c92 0x35cc33383270652))) (q (q (w 0xee30e892b032a 0xdc0ab80291141 0x24010803b006a 0x744604029836a) (w 0xa401086990e7e 0x6c46280090e42 0x364703401d8046 0x21dc78d8a870926)) (q (w 0x28bc1c68015080e 0x5c44688a490bba 0x1941b78fc70c4e 0x1c8401485d5003a) (w 0x8c010861d0d32 0x56000801b0012 0x1874633824f0061 0x386c42f85f4803b)))) (q (q (q (w 0x654633866702e2 0x2401088c90c3a 0x541d786990bae 0xa6011801b0042) (w 0xae40cc8f1518e5 0xc60008a2d21e6 0x16ac03d8b190fbd 0x2a040ab908b0062)) (q (w 0x35c6c881c90896 0x187403687071712 0x137c00b8b448063 0xc409180f5118e) (w 0x84036848f0df2 0xa446285e70012 0x6d4011801b002a 0x5e715803c802b))) (q (q (w 0x16145fb90012195 0x1c1c07f804b151e 0x243c31380248043 0x4e00988c0804b) (w 0x1a6439088c9004a 0x5c01c80210c3a 0x2414c80ff2212 0x8c00a801b1c56)) (q (w 0x3a446f88e08802f 0x2d1c48881951dee 0x7c37383a90ee2 0x38ac07f84b71196) (w 0x8c00a801b002e 0x3941228148803f 0x3fc0ca8e910cd6 0x101c0a840218c3a))))) (q (q (q (q (w 0x189c2ee8a490812 0x1754004872106de 0x2304012c00101d2 0x844648bdd0626) (w 0x8c00a801b2216 0x5c00f86990012 0x400c54340298002 0x292478d840701b6)) (q (w 0xdbc3138a2f0bba 0x175401488a910d6 0x368488580211192 0x5400d87210936) (w 0x1a6400b80090046 0x1ee2010c001003e 0x48c030815f005e 0x6545928edb12de))) (q (q (w 0x24d2014c61d01fe 0x24444a288b10006 0x941c685748007 0x22bc7e3831302e2) (w 0x4c0008699121e 0x2439080290006 0x522001c61d0d32 0x19ac36688d31522)) (q (w 0x65474882a50546 0x1a92012c61d01fe 0x19143328f2f1fde 0x29242ee846707d6) (w 0xdbc31386f31682 0x24390890f127a 0x232400985d50d32 0x1c840108003004a)))) (q (q (q (w 0x5c0048023002a 0x6c00f861d0d32 0x6c01180151c56 0x3eba001c8bf119a) (w 0xe00180098002 0x4e51686b71df9 0x230c001c00b0005 0x161c2d48e60802b)) (q (w 0x17d200bc6671542 0x187433381951c76 0x22943be89e0803f 0x542978541105e) (w 0x2e9c55540218002 0x297483b8b9d188a 0x233c383820503fe 0x8c00a86991dce))) (q (q (w 0x9fa012c0010042 0x134a014c5b9185a 0x21b42be846f218e 0xc943a68399222a) (w 0x41cc0a9815b06b2 0x1c5438286e10dae 0xa4000877d0dda 0x3efc376850d0e0a)) (q (w 0x19448398acb0efa 0x46c2d38021004a 0x40018023002a 0x96001802c8043) (w 0xf2a010c8bf0042 0x2dfc0cc87910d3e 0x43cc83b8c73175a 0x18740ff80298c8e)))))))) (q (q (q (q (q (q (w 0x232c3838a2d14ba 0x127a016c001119e 0x16cc70785871722 0xb2017cc0d186a) (w 0x5400d813f105e 0xa2016c0230042 0x232c0ff8ee70c3a 0xbec3838a2d14ba)) (q (w 0x842d3802d0c96 0x6c0018023002a 0xc00888d10002 0x103469588148053) (w 0x303405888c11d1e 0x14f429880030022 0x19942068e60805b 0x9a018cc231d1e))) (q (q (w 0x29fc04b80e7082e 0x16bc01888c100da 0x4454464802d0b56 0x5c29780030022) (w 0x14c4390853d0c3a 0x42a088a51196 0x8ec006802a802f 0x1a341f386ad0366)) (q (w 0x308c74788d50cca 0x40cc00f88c11192 0x21b488a861d0892 0x6c00b88cb2092) (w 0x5400180110052 0x3c6a006c0230042 0x109c34681b3153a 0x308c74788d50c4e)))) (q (q (q (w 0x445400f88c11192 0x6c00b904910da 0x5400180110052 0x20da00fc0230042) (w 0x39843e186651d6e 0x31cc1be85d50df2 0x7446480e70b02 0x112c5778a7f218a)) (q (w 0x4454006801f00da 0xbc0a9861d0e42 0xa400d80171196 0x8c00180150042) (w 0x8c00a85e50002 0x22fc001801111a2 0xc12006c00b119a 0x483b40178002))) (q (q (w 0x7e000817e803b 0x337a010c0010571 0x418940278002 0xa600688c68003) (w 0xd64521823b039d 0x1e1c0b480011b66 0xae804849e8003 0x4e193801d0025)) (q (w 0xa7c369826f227d 0x38cc0fd8016803b 0x6cc77e81cd0426 0x3af430186450316) (w 0x188c2ea8003003e 0x39244fe40178df2 0x153423985ce805b 0x182c827402f8a5e))))) (q (q (q (q (w 0x1e1c0178a5d0c8a 0x3b02017c4e708e2 0x230a018c4a303fe 0xecc0018011005e) (w 0x3431981b50c6e 0x4601184b70052 0x242a017c6330051 0x7200cc0030032)) (q (w 0x3b440f981f50026 0x1b46338dfd1b22 0x4e0ca86170066 0xa7c33886d30059) (w 0x6543838b7f12ae 0x15340188a5c805b 0xc9c19480011152 0x64009802d064a))) (q (q (w 0xa400681950c2e 0x6c08d8011096e 0x4e01787070046 0xc00f836d002d) (w 0x136425389a0802f 0x7c400783e907d6 0x5c33286811666 0x36142a489fc801f)) (q (w 0x7d400e40178326 0x5c0e781cd179a 0x5e0368d9112ae 0x22c4000829d0245) (w 0x24440368b470236 0x15341054001864a 0x1b46c880170002 0x2302000cb471222)))) (q (q (q (w 0x3400740178022 0x32c01385d5096e 0x5c0368d910df2 0xbc00980150002) (w 0xa425b801b0022 0x4406e800d0046 0x233425b81b50036 0xe5a000c0290786)) (q (w 0x120c466400f8006 0x2452008c00f075e 0x2312009c92f158e 0x440098483158e) (w 0xa4000800f03d6 0x4007828d0046 0x645f88cb0052 0x1054367802b1341))) (q (q (w 0x2a8482585f51a22 0x460ca861d0cce 0x15345268d7d1ca5 0x1e00388c08027) (w 0x30c200ac43b1e4d 0x1f7200bc7bb02be 0x49200cc245047e 0x1c340af86d50536)) (q (w 0x1e445c888150f72 0x1f744908175088a 0x3cb45448193031a 0x5c0368019002a) (w 0x3dc09140158c3a 0x230c00888c8803b 0x6c25b800d0006 0x209c00a40118002)))))) (q (q (q (w 0x4e08b8013002e 0xa439f80070021 0x2cea003c0010d32 0x1994797869d0d3e) (w 0x2e245bf89571b1a 0x73a00ac61d0e0e 0x209400c86d5052e 0x57c28987b70f76)) (q (w 0x1c1c30e80d70042 0x2048584017864e 0x734401880d0d46 0x1cb414e87dd1512) (w 0x5c29d81230e4e 0x364400a832703b2 0x1b461880d71712 0xc00288910bb2))) (q (q (w 0x1bfc38384b7001a 0x179c00d802f0c3a 0x400886f90baa 0x256c0094003800e) (w 0x364400e870701ae 0x54193861d00da 0xc2ec802300da 0x179c2ea86f9000e)) (q (w 0x3437f861d0022 0x4017801b096e 0xa2000c00b119a 0x2c4668001001e) (w 0x22fc00588cd004a 0x12 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h28 h32 h44 h58 h59 h64 h79 h92 h114 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u96 := (R (R (R Z3966 u15 15) u32 32) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2611480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1103 85),(R u101 Z1936 101),Z2641⟩,⟨⟨Z185,Z3916,Z185,Z185⟩,Z1293,Z2064,Z2839⟩,⟨⟨Z528,Z4058,Z528,Z528⟩,Z1519,Z2267,(R u92 Z3097 92)⟩,⟨(R u114 Z925 114),Z1771,Z2385,Z3307⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1143 21),(R Z1983 u167 167),Z2667⟩,⟨⟨Z332,(R (R Z3940 u15 15) u79 79),Z332,Z332⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z2869⟩,⟨⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z4120,(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,Z1546,(R u101 Z2310 101),Z3158⟩,⟨(R Z959 u17 17),Z1808,(R Z2430 u79 79),Z3372⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1192,Z2021,Z2692⟩,⟨⟨(R (R Z429 u10 10) u137 137),(R (R Z3969 u15 15) u79 79),(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,(R u96 (R u92 Z1427 92) 96),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2908⟩,⟨⟨Z674,Z4151,Z674,Z674⟩,Z1597,Z2342,Z3225⟩,⟨Z993,(R (R Z1844 u44 44) u164 164),Z2474,Z3489⟩⟩,⟨⟨⟨Z155,Z3866,Z155,Z155⟩,(R u96 Z1226 96),Z2046,(R u114 Z2798 114)⟩,⟨⟨Z500,Z4030,Z500,Z500⟩,(R u21 Z1458 21),Z2251,(R u121 Z2940 121)⟩,⟨(R u96 Z815 96),Z1727,Z2365,Z3291⟩,⟨Z1038,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u114 Z2591 114) u122 122),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u101 Z1941 101),Z2645⟩,⟨⟨Z192,Z3922,Z192,Z192⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u57 Z2076 57),Z2849⟩,⟨⟨(R Z538 u15 15),Z4064,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u96 Z1529 96),Z2273,(R u57 Z3111 57)⟩,⟨(R Z930 u81 81),Z1775,Z2394,Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3704,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1157 85),(R u101 Z1988 101),(R u114 Z2677 114)⟩,⟨⟨Z353,Z3949,Z353,Z353⟩,(R u92 Z1372 92),Z2150,(R Z2882 u184 184)⟩,⟨⟨(R u92 Z594 92),Z4124,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1571,(R u101 Z2317 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z971,(R Z1813 u97 97),Z2437,Z3425⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1203 u32 32),Z2025,Z2768⟩,⟨⟨(R u65 Z443 65),(R (R Z3974 u15 15) u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 (R u92 Z1432 92) 96),(R (R Z2196 u59 59) u171 171),(R u57 Z2923 57)⟩,⟨⟨Z718,Z4163,Z718,Z718⟩,(R u96 (R u92 Z1639 92) 96),Z2346,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z1010 u28 28) u148 148),Z1851,Z2484,Z3498⟩⟩,⟨⟨⟨Z159,Z3895,Z159,Z159⟩,(R u57 Z1239 57),Z2050,Z2812⟩,⟨⟨Z504,Z4034,Z504,Z504⟩,(R u85 Z1475 85),Z2255,(R u121 Z2944 121)⟩,⟨(R u96 Z819 96),Z1749,Z2369,Z3295⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2600,Z3598⟩⟩⟩,⟨⟨⟨⟨Z35,Z3661,Z35,Z35⟩,Z1128,(R u37 Z1960 37),Z2653⟩,⟨⟨Z285,Z3929,Z285,Z285⟩,(R u92 Z1328 92),(R u121 Z2096 121),(R Z2853 u117 117)⟩,⟨⟨Z554,Z4107,Z554,Z554⟩,(R u96 Z1537 96),(R u37 Z2278 37),(R Z3129 u53 53)⟩,⟨Z943,(R Z1788 u33 33),(R Z2408 u15 15),Z3321⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,(R u85 Z1167 85),(R u101 Z1998 101),Z2681⟩,⟨⟨Z400,Z3954,Z400,Z400⟩,Z1384,(R Z2167 u122 122),Z2888⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4131,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R (R Z1578 u15 15) u32 32),Z2330,Z3198⟩,⟨Z982,Z1819,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3447⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,Z2031,(R u114 Z2790 114)⟩,⟨⟨Z486,(R (R Z3980 u15 15) u79 79),Z486,Z486⟩,(R u96 (R u92 Z1437 92) 96),Z2214,(R u57 Z2927 57)⟩,⟨⟨Z723,Z4167,Z723,Z723⟩,(R u96 (R u92 Z1645 92) 96),Z2351,Z3247⟩,⟨(R (R Z1015 u28 28) u148 148),Z1866,Z2488,Z3505⟩⟩,⟨⟨⟨Z173,Z3902,Z173,Z173⟩,(R u57 Z1251 57),Z2054,Z2823⟩,⟨⟨Z510,Z4043,Z510,Z510⟩,(R u85 Z1490 85),Z2259,(R u121 Z3028 121)⟩,⟨Z883,Z1753,Z2373,(R u96 Z3299 96)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1908 37),Z2613,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),(R u37 Z1971 37),Z2657⟩,⟨⟨(R Z296 u69 69),Z3936,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1353,(R u121 Z2109 121),Z2859⟩,⟨⟨(R Z564 u79 79),Z4113,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u96 Z1541 96),(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨Z953,Z1798,Z2414,Z3327⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3755,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,Z2016,(R u114 Z2686 114)⟩,⟨⟨Z405,Z3960,Z405,Z405⟩,(R u92 Z1423 92),Z2181,Z2899⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4138,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u96 Z1584 96),Z2336,(R Z3207 u122 122)⟩,⟨(R Z988 u81 81),Z1831,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3471⟩⟩,⟨⟨⟨Z150,Z3823,Z150,Z150⟩,Z1221,Z2042,Z2794⟩,⟨⟨Z495,Z4023,Z495,Z495⟩,(R u92 Z1444 92),Z2220,(R u121 Z2936 121)⟩,⟨Z792,(R u96 Z1656 96),Z2358,Z3260⟩,⟨(R u92 Z1026 92),Z1870,(R u114 Z2579 114),Z3521⟩⟩,⟨⟨⟨Z178,Z3909,Z178,Z178⟩,(R u121 Z1274 121),Z2058,(R Z2830 u53 53)⟩,⟨⟨Z516,Z4053,Z516,Z516⟩,Z1507,Z2263,(R u121 Z3039 121)⟩,⟨(R (R Z906 u17 17) u50 50),(R u114 Z1758 114),Z2379,(R u96 Z3303 96)⟩,⟨(R u21 Z1080 21),(R u101 Z1932 101),(R (R Z2619 u59 59) u179 179),Z3612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1104 85),(R u101 Z1937 101),Z2642⟩,⟨⟨Z187,Z3917,Z187,Z187⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2067 57),Z2840⟩,⟨⟨Z532,Z4061,Z532,Z532⟩,Z1520,Z2268,(R Z3099 u122 122)⟩,⟨(R u114 Z927 114),Z1772,Z2387,(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1144 21),(R u101 Z1985 101),(R u114 Z2674 114)⟩,⟨⟨Z333,Z3943,Z333,Z333⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z2875⟩,⟨⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z4121,(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,Z1551,(R u101 Z2311 101),Z3168⟩,⟨(R Z962 u17 17),Z1809,(R Z2432 u79 79),Z3388⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1194,Z2022,Z2698⟩,⟨⟨(R u65 Z434 65),(R (R Z3970 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1428 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2909⟩,⟨⟨Z681,Z4152,Z681,Z681⟩,(R u96 (R u92 Z1633 92) 96),Z2343,Z3226⟩,⟨Z995,Z1845,Z2479,Z3491⟩⟩,⟨⟨⟨Z156,Z3868,Z156,Z156⟩,Z1227,Z2047,(R Z2803 u117 117)⟩,⟨⟨Z501,Z4031,Z501,Z501⟩,(R u21 Z1461 21),Z2252,(R u121 Z2941 121)⟩,⟨Z816,Z1730,Z2366,Z3292⟩,⟨(R u21 Z1044 21),(R u101 Z1889 101),(R (R u114 Z2592 114) u122 122),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),Z1957,Z2646⟩,⟨⟨Z193,Z3923,Z193,Z193⟩,(R u92 Z1316 92),(R u57 Z2080 57),Z2850⟩,⟨⟨Z542,Z4103,Z542,Z542⟩,(R u96 Z1530 96),Z2274,(R u57 Z3112 57)⟩,⟨Z936,Z1782,Z2399,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1158 85),(R u101 Z1995 101),Z2678⟩,⟨⟨Z370,Z3950,Z370,Z370⟩,(R u92 Z1373 92),Z2161,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u92 Z603 92),Z4126,(R u92 Z603 92),(R u92 Z603 92)⟩,(R (R Z1574 u15 15) u32 32),(R u101 Z2322 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z972,(R Z1814 u97 97),Z2439,Z3427⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1204 u32 32),Z2028,Z2769⟩,⟨⟨(R u65 Z446 65),(R (R Z3977 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 (R u92 Z1433 92) 96),Z2198,(R u57 Z2924 57)⟩,⟨⟨Z719,Z4164,Z719,Z719⟩,(R u96 Z1642 96),Z2347,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z1011 u28 28) u148 148),Z1853,Z2485,Z3500⟩⟩,⟨⟨⟨Z160,Z3896,Z160,Z160⟩,(R u57 Z1242 57),Z2051,Z2813⟩,⟨⟨Z505,Z4038,Z505,Z505⟩,(R u85 Z1481 85),Z2256,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u96 Z820 96),(R u114 Z1750 114),Z2370,Z3296⟩,⟨(R u85 Z1060 85),Z1905,Z2606,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R u37 Z1961 37),Z2654⟩,⟨⟨Z287,Z3930,Z287,Z287⟩,(R Z1339 u122 122),(R u121 Z2100 121),(R Z2855 u117 117)⟩,⟨⟨Z558,Z4110,Z558,Z558⟩,(R u96 Z1538 96),(R u37 Z2281 37),(R u121 Z3132 121)⟩,⟨Z944,(R Z1791 u33 33),Z2409,Z3322⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3749,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1168 85),(R u101 Z1999 101),Z2683⟩,⟨⟨Z401,Z3957,Z401,Z401⟩,Z1393,(R Z2168 u122 122),Z2889⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4132,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R Z1579 u15 15),Z2332,Z3204⟩,⟨(R Z983 u81 81),Z1821,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3449⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,(R u96 Z1216 96),Z2033,(R u114 Z2791 114)⟩,⟨⟨Z489,Z4017,Z489,Z489⟩,(R u96 (R u92 Z1438 92) 96),Z2217,(R u57 Z2928 57)⟩,⟨Z777,(R u96 (R u92 Z1649 92) 96),Z2353,Z3257⟩,⟨(R u92 Z1017 92),Z1867,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3506⟩⟩,⟨⟨⟨Z174,Z3906,Z174,Z174⟩,(R Z1256 u17 17),Z2055,Z2824⟩,⟨⟨Z511,Z4046,Z511,Z511⟩,(R u85 Z1493 85),Z2260,(R u121 Z3036 121)⟩,⟨Z894,(R u114 Z1754 114),Z2374,(R u96 Z3300 96)⟩,⟨Z1076,(R u37 Z1910 37),(R (R Z2615 u59 59) u179 179),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R u37 Z1972 37),Z2664⟩,⟨⟨(R Z297 u69 69),Z3937,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1355,Z2117,Z2860⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,(R u96 Z1542 96),(R u37 Z2290 37),(R u121 Z3144 121)⟩,⟨Z954,Z1799,Z2416,Z3328⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2017,(R u114 Z2687 114)⟩,⟨⟨Z406,(R (R Z3963 u15 15) u79 79),Z406,Z406⟩,(R u92 Z1424 92),Z2183,Z2901⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4139,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u96 Z1586 96),Z2339,(R Z3209 u122 122)⟩,⟨Z989,(R (R Z1839 u44 44) u164 164),Z2462,Z3473⟩⟩,⟨⟨⟨Z151,Z3825,Z151,Z151⟩,(R u96 Z1222 96),Z2043,Z2795⟩,⟨⟨Z496,Z4024,Z496,Z496⟩,(R u21 Z1449 21),Z2221,(R u121 Z2937 121)⟩,⟨Z795,Z1712,Z2359,Z3261⟩,⟨Z1027,(R u37 Z1873 37),(R u114 Z2586 114),Z3522⟩⟩,⟨⟨⟨Z180,Z3911,Z180,Z180⟩,(R u121 Z1277 121),Z2059,(R Z2832 u53 53)⟩,⟨⟨Z520,Z4054,Z520,Z520⟩,Z1510,Z2264,(R u121 Z3040 121)⟩,⟨(R (R Z908 u17 17) u50 50),(R Z1760 u97 97),Z2380,Z3304⟩,⟨(R u21 Z1081 21),(R u101 Z1933 101),Z2630,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),(R u101 Z1938 101),Z2643⟩,⟨⟨Z188,Z3918,Z188,Z188⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u57 Z2070 57),Z2841⟩,⟨⟨(R Z533 u15 15),Z4062,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1521 u32 32),Z2269,Z3105⟩,⟨(R u114 Z928 114),Z1773,Z2388,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3701,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1154 u151 151),(R u101 Z1986 101),(R u114 Z2675 114)⟩,⟨⟨Z336,Z3944,Z336,Z336⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2144,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4122,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1553,(R u101 Z2313 101),Z3178⟩,⟨Z967,Z1810,(R Z2434 u79 79),Z3422⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1195,Z2023,Z2753⟩,⟨⟨(R u65 Z440 65),(R (R Z3971 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1430 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2910⟩,⟨⟨Z687,Z4153,Z687,Z687⟩,(R u96 (R u92 Z1637 92) 96),Z2344,Z3227⟩,⟨Z996,Z1846,Z2482,Z3495⟩⟩,⟨⟨⟨Z157,Z3870,Z157,Z157⟩,(R u96 Z1228 96),Z2048,Z2806⟩,⟨⟨Z502,Z4032,Z502,Z502⟩,(R u21 Z1462 21),Z2253,(R u121 Z2942 121)⟩,⟨(R u96 Z817 96),(R (R Z1735 u33 33) u50 50),Z2367,Z3293⟩,⟨(R u21 Z1046 21),(R u101 Z1891 101),(R (R u114 Z2593 114) u122 122),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),Z1958,Z2647⟩,⟨⟨(R Z272 u5 5),Z3924,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u92 Z1325 92),(R Z2086 u33 33),Z2851⟩,⟨⟨Z547,Z4104,Z547,Z547⟩,Z1533,Z2275,(R u57 Z3117 57)⟩,⟨Z941,Z1785,(R Z2404 u15 15),Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3742,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1159 85),(R u101 Z1996 101),Z2679⟩,⟨⟨Z373,Z3951,Z373,Z373⟩,(R u92 Z1375 92),(R Z2164 u122 122),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u92 Z605 92),Z4129,(R u92 Z605 92),(R u92 Z605 92)⟩,(R (R Z1576 u15 15) u32 32),Z2325,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z980,(R Z1817 u97 97),Z2444,Z3430⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1206 u32 32),Z2029,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R u65 Z449 65),(R (R Z3978 u15 15) u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1434 92),Z2201,(R u57 Z2925 57)⟩,⟨⟨Z720,Z4165,Z720,Z720⟩,(R u96 (R u92 Z1643 92) 96),Z2348,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z1013 u28 28) u148 148),Z1862,Z2486,Z3501⟩⟩,⟨⟨⟨Z161,(R (R Z3897 u15 15) u79 79),Z161,Z161⟩,(R u57 Z1245 57),Z2052,Z2814⟩,⟨⟨Z506,Z4039,Z506,Z506⟩,(R u85 Z1484 85),Z2257,(R u121 Z3026 121)⟩,⟨(R u96 Z822 96),Z1751,Z2371,(R u96 Z3297 96)⟩,⟨(R u85 Z1062 85),(R u37 Z1906 37),Z2607,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u37 Z1969 37),Z2655⟩,⟨⟨Z288,Z3931,Z288,Z288⟩,Z1341,(R u121 Z2102 121),(R Z2856 u117 117)⟩,⟨⟨(R Z559 u79 79),Z4111,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u96 Z1539 96),(R u37 Z2284 37),(R u121 Z3137 121)⟩,⟨Z945,Z1796,Z2411,Z3323⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3752,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u114 Z2684 114)⟩,⟨⟨Z403,Z3958,Z403,Z403⟩,(R u96 (R u92 Z1421 92) 96),(R Z2169 u122 122),Z2891⟩,⟨⟨Z651,Z4134,Z651,Z651⟩,(R u96 Z1580 96),Z2333,(R Z3205 u122 122)⟩,⟨(R Z985 u81 81),Z1822,(R (R Z2459 u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,(R u96 Z1217 96),Z2034,(R u114 Z2792 114)⟩,⟨⟨Z491,Z4018,Z491,Z491⟩,(R u96 (R u92 Z1439 92) 96),Z2218,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z788,(R u96 (R u92 Z1650 92) 96),Z2354,Z3258⟩,⟨(R u92 Z1020 92),Z1868,(R u121 (R u114 Z2516 114) 121),Z3517⟩⟩,⟨⟨⟨Z176,Z3907,Z176,Z176⟩,(R u121 Z1268 121),Z2056,Z2826⟩,⟨⟨Z512,Z4047,Z512,Z512⟩,Z1500,Z2261,(R u121 Z3037 121)⟩,⟨Z895,(R u114 Z1755 114),Z2375,Z3301⟩,⟨(R u21 Z1077 21),(R u37 Z1911 37),(R (R Z2616 u59 59) u179 179),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),(R u37 Z1973 37),Z2665⟩,⟨⟨(R Z298 u69 69),Z3938,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1358,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2862⟩,⟨⟨Z570,Z4115,Z570,Z570⟩,Z1544,(R Z2299 u173 173),(R u121 Z3150 121)⟩,⟨Z956,Z1800,Z2420,Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3757,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1188,Z2019,(R u114 Z2689 114)⟩,⟨⟨(R u1 Z420 1),(R (R Z3964 u15 15) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 (R u92 Z1425 92) 96),Z2185,Z2906⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4140,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u96 Z1588 96),Z2340,(R Z3210 u122 122)⟩,⟨Z990,(R (R Z1842 u44 44) u164 164),Z2465,Z3475⟩⟩,⟨⟨⟨Z152,Z3854,Z152,Z152⟩,(R u96 Z1223 96),Z2044,(R u114 Z2796 114)⟩,⟨⟨Z497,Z4025,Z497,Z497⟩,(R u21 Z1452 21),Z2222,(R u121 Z2938 121)⟩,⟨(R (R Z798 u15 15) u32 32),Z1723,Z2361,Z3262⟩,⟨(R u92 Z1029 92),(R u37 Z1875 37),(R (R u114 Z2588 114) u122 122),Z3524⟩⟩,⟨⟨⟨Z182,Z3914,Z182,Z182⟩,(R Z1282 u81 81),Z2060,Z2837⟩,⟨⟨Z521,Z4055,Z521,Z521⟩,Z1517,Z2265,(R u121 Z3041 121)⟩,⟨(R u114 Z922 114),Z1765,Z2382,(R u96 Z3305 96)⟩,⟨(R u21 Z1083 21),(R u101 Z1934 101),Z2636,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3642,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1107 85),(R u101 Z1939 101),Z2644⟩,⟨⟨Z191,(R (R Z3919 u15 15) u79 79),Z191,Z191⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u57 Z2074 57),Z2842⟩,⟨⟨(R Z534 u15 15),Z4063,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1524 u32 32),Z2271,(R u57 Z3106 57)⟩,⟨(R u114 Z929 114),Z1774,Z2390,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R u114 Z2676 114)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3945,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u92 Z1369 92),Z2147,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z4123,(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,Z1566,(R u101 Z2316 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z969,Z1811,Z2435,Z3424⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1201,Z2024,Z2767⟩,⟨⟨(R u65 Z441 65),(R (R Z3972 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 (R u92 Z1431 92) 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2911⟩,⟨⟨Z709,Z4162,Z709,Z709⟩,(R u96 (R u92 Z1638 92) 96),Z2345,Z3231⟩,⟨Z1001,Z1849,Z2483,Z3496⟩⟩,⟨⟨⟨Z158,Z3871,Z158,Z158⟩,Z1235,Z2049,Z2811⟩,⟨⟨Z503,Z4033,Z503,Z503⟩,(R Z1470 u157 157),Z2254,(R u121 Z2943 121)⟩,⟨Z818,(R (R Z1737 u33 33) u50 50),Z2368,(R u96 Z3294 96)⟩,⟨(R u21 Z1050 21),(R u101 Z1895 101),Z2594,Z3560⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3651,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1112 85),(R u37 Z1959 37),Z2652⟩,⟨⟨Z284,Z3928,Z284,Z284⟩,(R u92 Z1326 92),(R u121 Z2093 121),Z2852⟩,⟨⟨Z548,Z4105,Z548,Z548⟩,Z1536,Z2276,(R u57 Z3118 57)⟩,⟨Z942,(R Z1787 u33 33),(R Z2406 u15 15),Z3320⟩⟩,⟨⟨⟨Z87,Z3745,Z87,Z87⟩,(R u85 Z1166 85),(R u101 Z1997 101),Z2680⟩,⟨⟨(R Z376 u136 136),Z3952,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u92 Z1376 92),(R Z2166 u122 122),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z613,Z4130,Z613,Z613⟩,(R (R Z1577 u15 15) u32 32),Z2329,Z3192⟩,⟨Z981,Z1818,Z2450,Z3446⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1213 96),Z2030,(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z455,(R (R Z3979 u15 15) u79 79),Z455,Z455⟩,(R u92 Z1435 92),Z2205,(R u57 Z2926 57)⟩,⟨⟨Z721,Z4166,Z721,Z721⟩,(R u96 (R u92 Z1644 92) 96),Z2349,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z1014 u28 28) u148 148),Z1865,Z2487,Z3503⟩⟩,⟨⟨⟨Z164,Z3900,Z164,Z164⟩,(R u57 Z1248 57),Z2053,Z2815⟩,⟨⟨Z508,Z4040,Z508,Z508⟩,(R u85 Z1487 85),Z2258,(R u121 Z3027 121)⟩,⟨(R u96 Z823 96),(R u114 Z1752 114),Z2372,Z3298⟩,⟨(R u85 Z1066 85),(R u37 Z1907 37),Z2610,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3666,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1131 21),(R u37 Z1970 37),Z2656⟩,⟨⟨Z293,Z3933,Z293,Z293⟩,Z1352,(R u121 Z2106 121),(R Z2858 u117 117)⟩,⟨⟨(R Z560 u79 79),Z4112,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u96 Z1540 96),(R u37 Z2285 37),(R u121 Z3138 121)⟩,⟨Z946,Z1797,Z2413,Z3325⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3754,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1171 85),Z2011,(R u114 Z2685 114)⟩,⟨⟨Z404,Z3959,Z404,Z404⟩,(R u92 Z1422 92),Z2170,Z2893⟩,⟨⟨Z663,Z4137,Z663,Z663⟩,(R u96 Z1583 96),Z2335,(R Z3206 u122 122)⟩,⟨(R Z986 u81 81),Z1825,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3470⟩⟩,⟨⟨⟨Z149,Z3821,Z149,Z149⟩,(R u96 Z1219 96),Z2035,Z2793⟩,⟨⟨Z492,Z4022,Z492,Z492⟩,(R u92 Z1440 92),Z2219,(R u121 Z2935 121)⟩,⟨Z790,(R u96 (R u92 Z1651 92) 96),Z2356,Z3259⟩,⟨(R u92 Z1023 92),Z1869,(R u114 Z2574 114),Z3519⟩⟩,⟨⟨⟨Z177,Z3908,Z177,Z177⟩,(R u121 Z1271 121),Z2057,(R Z2829 u53 53)⟩,⟨⟨Z515,Z4049,Z515,Z515⟩,Z1506,Z2262,(R u121 Z3038 121)⟩,⟨Z897,(R u114 Z1757 114),Z2377,Z3302⟩,⟨(R u21 Z1078 21),(R u37 Z1913 37),(R (R Z2618 u59 59) u179 179),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),(R u37 Z1974 37),Z2666⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3939,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z2863⟩,⟨⟨(R (R (R Z586 u10 10) u28 28) u140 140),Z4117,(R (R (R Z586 u10 10) u28 28) u140 140),(R (R (R Z586 u10 10) u28 28) u140 140)⟩,Z1545,(R u101 Z2304 101),(R Z3155 u117 117)⟩,⟨(R Z957 u17 17),Z1801,Z2425,Z3353⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1189,Z2020,Z2690⟩,⟨⟨(R u1 Z421 1),(R (R Z3965 u15 15) u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 (R u92 Z1426 92) 96),Z2188,Z2907⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,Z1592,Z2341,Z3211⟩,⟨Z992,(R (R Z1843 u44 44) u164 164),Z2468,Z3488⟩⟩,⟨⟨⟨Z154,Z3865,Z154,Z154⟩,(R u96 Z1225 96),Z2045,(R u114 Z2797 114)⟩,⟨⟨Z498,Z4027,Z498,Z498⟩,(R u21 Z1456 21),Z2250,(R u121 Z2939 121)⟩,⟨(R (R Z801 u15 15) u32 32),Z1725,Z2362,Z3263⟩,⟨(R u92 Z1035 92),(R u37 Z1879 37),(R (R u114 Z2589 114) u122 122),Z3525⟩⟩,⟨⟨⟨Z183,Z3915,Z183,Z183⟩,Z1288,Z2061,Z2838⟩,⟨⟨Z522,Z4056,Z522,Z522⟩,Z1518,Z2266,Z3052⟩,⟨(R u114 Z924 114),Z1770,Z2383,(R u96 Z3306 96)⟩,⟨(R u21 Z1085 21),(R u101 Z1935 101),Z2639,Z3635⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
