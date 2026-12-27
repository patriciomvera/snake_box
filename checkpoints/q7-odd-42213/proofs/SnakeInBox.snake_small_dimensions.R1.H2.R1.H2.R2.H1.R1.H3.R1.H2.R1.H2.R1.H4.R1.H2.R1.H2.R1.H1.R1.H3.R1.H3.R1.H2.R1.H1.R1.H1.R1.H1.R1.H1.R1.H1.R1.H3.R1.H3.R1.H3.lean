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
private def s2608124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558433779736) (lf 57349) (lf 57349)) (lf 4094009381) (lf 7449747535) (lf 15906480301)) (node (node (lf 84122371432581) (lf 136352864600136) (lf 84122371432581) (lf 84122371432581)) (lf 12148170899) (lf 6174711890) (lf 8523849851)) (node (lf 30238247673863) (lf 4094009373) (lf 53332555816989) (lf 3293443)) (node (lf 2214797329) (lf 56630687899719) (lf 53332622835744) (lf 3162443))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 8781650092566125265038) (lf 140203907735783)) (node (node (lf 113809185431687) (lf 126458870415456) (lf 113809185431687) (lf 113809185431687)) (lf 34638307680279) (lf 119311441748167) (lf 68727664902236)) (node (lf 819738705199775878) (lf 1135011022429913260) (lf 105181121517887267174711324) (lf 3277083)) (node (lf 1315079681447600132) (lf 118211393151111) (lf 23757373539) (lf 3211615))) (node (node (node (lf 9597689991) (lf 2080894) (lf 9597689991) (lf 9597689991)) (lf 12819226767) (lf 101553901350691461298487312) (lf 62129789829168)) (node (lf 1204243) (lf 16711606441) (lf 123709622509721) (lf 69827176546366)) (node (lf 1270064574820999186) (lf 139650796044462) (lf 139103053652125) (lf 3326247)) (node (lf 10846928735012546469894) (lf 114912455614661) (lf 16040911047) (lf 3162479))) (node (node (node (lf 22541666164741) (lf 138550545711156) (lf 22541666164741) (lf 22541666164741)) (lf 7583703057) (lf 1728595) (lf 2056403)) (node (lf 117110136283283) (lf 12685107355) (lf 6241869907) (lf 141304359002337)) (node (lf 86322065875085) (lf 1459208065542299652) (lf 140202833862875) (lf 3211583)) (node (lf 26391030841380) (lf 7315497029) (lf 16712081577) (lf 100065222246416)))) (node (node (node (node (lf 1106053) (lf 131951596797976) (lf 1106053) (lf 1106053)) (lf 7315365933) (lf 7449862223) (lf 69826572574823)) (node (node (lf 7379454313395251101828) (lf 123159530176596) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 32988906012708) (lf 990910679573217476) (lf 8523833403)) (node (lf 47832446984199) (lf 68723570810925) (lf 53332555767885) (lf 3178761)) (node (lf 10625756950164750401552) (lf 56630151012359) (lf 141302345474265) (lf 3293515))) (node (node (node (lf 13221601413) (lf 139648446742556) (lf 13221601413) (lf 13221601413)) (lf 3154436111) (lf 62128917192783) (lf 140203773452495)) (node (node (lf 44532435656713) (lf 139653010145376) (lf 44532435656713) (lf 44532435656713)) (lf 34088551858198) (lf 9076798002144061571270) (lf 139105067180253)) (node (lf 18143619768329) (lf 1564735) (lf 139103053766869) (lf 3293473)) (node (lf 12148056197) (lf 1035945575462789254) (lf 1613989) (lf 3318163))) (node (node (node (lf 10134610055) (lf 117659019165736) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 132506252353743) (lf 9445818464107209818288)) (node (lf 10134659219) (lf 16711590041) (lf 136904298930389) (lf 140204578824415)) (node (lf 120407060603027) (lf 4094042145) (lf 1826911) (lf 3260715)) (node (lf 127005875314855) (lf 745549) (lf 1974503) (lf 3309935))) (node (node (node (lf 40133852274697) (lf 117659958689846) (lf 40133852274697) (lf 40133852274697)) (lf 97318390276241) (lf 6107619411) (lf 1126035161941164210)) (node (lf 99516071190661) (lf 12550824091) (lf 14967087323) (lf 141304224686305)) (node (lf 6936696433977169445004) (lf 112713432342661) (lf 140202699612375) (lf 3350935)) (node (lf 385069) (lf 15906513101) (lf 1941613) (lf 123154966773776)))) (node (node (node (node (lf 1089541) (lf 1277980) (lf 1089541) (lf 1089541)) (lf 15906250925) (lf 14027448519) (lf 69826572574767)) (node (node (lf 9887797121270329483268) (lf 138552693194836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685058227) (lf 990910679573102740) (lf 16980598971)) (node (lf 10256777044238822162438) (lf 103916399665309) (lf 53332555702301) (lf 3244301)) (node (lf 123705863905425) (lf 12027736550504854511622) (lf 141302345441489) (lf 3293521))) (node (node (node (lf 7231862348606289805445) (lf 1638472) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4058562945784431820814) (lf 62128917192781) (lf 1080995317645164718)) (node (node (lf 114910844559501) (lf 136355548954736) (lf 114910844559501) (lf 114910844559501)) (lf 12819292311) (lf 9076798002144061472918) (lf 1153060609606910140)) (node (lf 2147688456) (lf 8523341879) (lf 139103322218709) (lf 3227941)) (node (lf 25841275035655) (lf 40136939708425) (lf 61029808365639) (lf 3309923))) (node (node (node (lf 13355901063) (lf 136350717116456) (lf 13355901063) (lf 13355901063)) (lf 7583703087) (lf 114912724066449) (lf 811091)) (node (lf 12013723795) (lf 136351657033880) (lf 123709622395033) (lf 9445881521099734106334)) (node (lf 119859250954395) (lf 4161142816) (lf 69825498701911) (lf 3244337)) (node (lf 127005338427527) (lf 1794253) (lf 16175128777) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 136351656640566) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3691421747) (lf 14698586323) (lf 17114783959)) (node (lf 117108525670533) (lf 4094124085) (lf 16846151899) (lf 1157563659344281824)) (node (lf 8117414155484147122316) (lf 14295867589) (lf 1144036915530088654) (lf 3260741)) (node (lf 1433773) (lf 13758931085) (lf 1639371844329504812) (lf 138548129792016)))) (node (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (lf 15906349229) (lf 16040714439) (lf 69826438094895)) (node (node (lf 112710479093893) (lf 131955757547606) (lf 112710479093893) (lf 112710479093893)) (lf 103915996881045) (lf 51682885648454) (lf 1144052860663316666)) (node (lf 118207768879239) (lf 139100905971885) (lf 68725718556701) (lf 3293463)) (node (lf 29140078370853) (lf 127008023060679) (lf 9445746397716005126304) (lf 3244381))) (node (node (node (lf 4764803079) (lf 1884262) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 62127843385361) (lf 62129856946225)) (node (node (lf 7674638247921714299016) (lf 139654620758136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405033) (lf 136903762043093) (lf 2089087)) (node (lf 10268876937) (lf 11732696719070832541742) (lf 139103322218653) (lf 3211559)) (node (lf 56627600613383) (lf 360328107062231048) (lf 60480052543558) (lf 3244397))) (node (node (node (lf 22541666164743) (lf 116560312827956) (lf 22541666164743) (lf 22541666164743)) (lf 7583703085) (lf 123709085524113) (lf 2056439)) (node (lf 86321931657363) (lf 8254890043) (lf 9150593986187843141784) (lf 9445881518900173848766)) (node (lf 51131384602653) (lf 42336097181701) (lf 12913153249393756520526) (lf 3309875)) (node (lf 1384489) (lf 5436448837) (lf 1974441) (lf 83572547584016))) (node (node (node (lf 110510650499207) (lf 117661166649416) (lf 110510650499207) (lf 110510650499207)) (lf 3691405331) (lf 14698569875) (lf 16577650871)) (node (lf 7822122132367603810436) (lf 68723570860085) (lf 9224371956933029675162) (lf 3219847)) (node (lf 53328528777241) (lf 1630279) (lf 53332689952801) (lf 3211591)) (node (lf 1417261) (lf 8707854109071898083468) (lf 139104396091597) (lf 92369177608216))))) (node (node (node (node (node (lf 155653) (lf 117657945423896) (lf 155653) (lf 155653)) (lf 3020201997) (lf 6375989319) (lf 139104127393965)) (node (node (lf 110510650499205) (lf 138551887888456) (lf 110510650499205) (lf 110510650499205)) (lf 12282388627) (lf 5704925252) (lf 8389615707)) (node (lf 47830433718279) (lf 8389107757) (lf 68725718605909) (lf 3318163)) (node (lf 53328528744465) (lf 47833655336967) (lf 53332488618016) (lf 3195211))) (node (node (node (lf 13221568645) (lf 131951865233436) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 1712209) (lf 140203907735759)) (node (node (lf 113811198713999) (lf 131956428636256) (lf 113811198713999) (lf 113811198713999)) (lf 30239992635415) (lf 119311441649815) (lf 68727664902204)) (node (lf 963853893275631750) (lf 1135011022429913244) (lf 123709890978005) (lf 3293467)) (node (lf 12148088997) (lf 127007486173319) (lf 1892579) (lf 3244383))) (node (node (node (lf 10134560903) (lf 100066832859176) (lf 10134560903) (lf 10134560903)) (lf 16040583343) (lf 123709085573321) (lf 62129789599792)) (node (lf 1812127763) (lf 16711606425) (lf 119311441666201) (lf 69827176415294)) (node (lf 1270064576834273307) (lf 4228358193) (lf 8265136760400524181660) (lf 3162411)) (node (lf 10847144907794660253702) (lf 14027399367) (lf 16040911015) (lf 3211631))) (node (node (node (lf 40133852209157) (lf 139650057355316) (lf 40133852209157) (lf 40133852209157)) (lf 91882494582086001678942224) (lf 5839167571) (lf 2056371)) (node (lf 86321931657349) (lf 16845873339) (lf 8255152219) (lf 141304358969569)) (node (lf 103914654638229) (lf 1459212463857246212) (lf 123710025162959) (lf 3277119)) (node (lf 22542538801160) (lf 7315628109) (lf 16174882985) (lf 109960827043856)))) (node (node (node (node (lf 1204357) (lf 136349643374616) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 6375989263) (lf 62129856897103)) (node (node (lf 7379454317793297612932) (lf 126458065109076) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4026966066) (lf 990910679573217428) (lf 13946306041455445753914)) (node (lf 10256632912558071889926) (lf 68723570810909) (lf 68725987057749) (lf 3211529)) (node (lf 88521223381137) (lf 56630687883271) (lf 123709890961569) (lf 3342667))) (node (node (node (lf 11074183301) (lf 1376296) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 53331750412305) (lf 140203773452463)) (node (node (lf 44533509398537) (lf 131956831289446) (lf 44533509398537) (lf 44533509398537)) (lf 30239925518358) (lf 8191327264458147414166) (lf 139105067180221)) (node (lf 2147688470) (lf 4228341815) (lf 121510733455517) (lf 3326241)) (node (lf 810742502202318980) (lf 1035945575865442438) (lf 15906414757) (lf 3342687))) (node (node (node (lf 11208351879) (lf 123156577386536) (lf 11208351879) (lf 11208351879)) (lf 3288719401) (lf 123709085573265) (lf 1007715)) (node (lf 10403094675) (lf 16711491737) (lf 123709622493337) (lf 140204578824383)) (node (lf 120409073885339) (lf 34088887386144) (lf 53332690034775) (lf 3309867)) (node (lf 127004935774343) (lf 745551) (lf 2040039) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 123157516910646) (lf 40134926016521) (lf 40134926016521)) (lf 132503030833297) (lf 5839151123) (lf 17114800375)) (node (lf 117108257235077) (lf 16845856923) (lf 16846135515) (lf 141303956250849)) (node (lf 8117288054694580748428) (lf 14295834821) (lf 140202699579599) (lf 3178821)) (node (lf 483373) (lf 14027432077) (lf 68727060930637) (lf 126453501706256)))) (node (node (node (node (lf 872488965) (lf 92369446043676) (lf 872488965) (lf 872488965)) (lf 12684992677) (lf 14966989007) (lf 62129856700463)) (node (node (lf 86321394720901) (lf 139652204838996) (lf 86321394720901) (lf 86321394720901)) (lf 12685058213) (lf 1761367) (lf 17114816731)) (node (lf 100615582834835) (lf 139100906021045) (lf 68725987057693) (lf 3211543)) (node (lf 123156108116120) (lf 118211393167559) (lf 9445746397716005191888) (lf 3277139))) (node (node (node (lf 1105927) (lf 1736788) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 53331750395921) (lf 1144046262788145326)) (node (node (lf 97317584773257) (lf 138554572243056) (lf 97317584773257) (lf 97317584773257)) (lf 12282290327) (lf 9076798001593970114710) (lf 1153060609606779068)) (node (lf 10805780631) (lf 8523341871) (lf 123709890928797) (lf 3309861)) (node (lf 56628003282983) (lf 44535120453641) (lf 61029808365607) (lf 3342691))) (node (node (node (lf 13356032135) (lf 138549740404776) (lf 13356032135) (lf 13356032135)) (lf 3288703017) (lf 132506252353741) (lf 811059)) (node (lf 14161207443) (lf 136351522816152) (lf 136904298930329) (lf 9445881521099734106302)) (node (lf 119859250946194) (lf 4026925088) (lf 69825498701903) (lf 3309873)) (node (lf 127005875298439) (lf 1794255) (lf 15503794345) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 138550679928886) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3959857203) (lf 14295916691) (lf 17114783927)) (node (lf 117110136348821) (lf 4094124061) (lf 14967070875) (lf 3162371)) (node (lf 8117414157133615890572) (lf 13758931077) (lf 1843297) (lf 3293509)) (node (lf 1532077) (lf 15906611405) (lf 1639378441399271468) (lf 139647641436176)))) (node (node (node (node (lf 306264566675865605) (lf 116558702215196) (lf 306264566675865605) (lf 306264566675865605)) (lf 15906218125) (lf 13893165199) (lf 13503521126143398363182)) (node (node (lf 918828891648401540) (lf 136353804124246) (lf 918828891648401540) (lf 918828891648401540)) (lf 846776247694688404) (lf 51682885648406) (lf 2072701)) (node (lf 118209782161559) (lf 139100905971869) (lf 68725718491165) (lf 3326231)) (node (lf 29139809902597) (lf 118210990497927) (lf 9445746397715736690848) (lf 3277149))) (node (node (node (lf 2617434119) (lf 1966192) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 62128917192721) (lf 62129856716849)) (node (node (lf 7674638256168252850316) (lf 139654889193596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282405017) (lf 119311441764505) (lf 69827243532351)) (node (lf 14563942553) (lf 140200551866551) (lf 139103053717709) (lf 3227943)) (node (lf 56628540203047) (lf 40136872591368) (lf 60480052543526) (lf 3260781))) (node (node (node (lf 40133852209159) (lf 123157382692916) (lf 40133852209159) (lf 40133852209159)) (lf 3288670225) (lf 132506252353681) (lf 2023651)) (node (lf 117108257235091) (lf 4228341787) (lf 9150593986187708924056) (lf 9408965512754617893054)) (node (lf 270233571774644236) (lf 46734143692805) (lf 12913288357932669026382) (lf 3277117)) (node (lf 26940786663461) (lf 6241787981) (lf 2040009) (lf 85771570872336))) (node (node (node (lf 92919001325703) (lf 123158724870216) (lf 92919001325703) (lf 92919001325703)) (lf 11289668611578937106450) (lf 1744981) (lf 2039929)) (node (lf 1237015) (lf 4094074925) (lf 1810525) (lf 3227907)) (node (lf 2214830097) (lf 47834058006599) (lf 53332555735073) (lf 3227975)) (node (lf 3288703013) (lf 1695823) (lf 139104396091565) (lf 98966247473176))))) (node (node (node (node (node (lf 155655) (lf 123155503644696) (lf 155655) (lf 155655)) (lf 7315234853) (lf 7449731143) (lf 1135039063399170220)) (node (node (lf 110511187370117) (lf 139651399532616) (lf 110511187370117) (lf 110511187370117)) (lf 1482805) (lf 6174711876) (lf 8389615675)) (node (lf 47832447000599) (lf 8389107741) (lf 51133398294557) (lf 3326211)) (node (lf 6509830169) (lf 56629748359175) (lf 141302345490649) (lf 3244363))) (node (node (node (lf 10000375941) (lf 136349911810076) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 53331750412361) (lf 140203907735727)) (node (node (lf 113261375774854) (lf 136354475212896) (lf 113261375774854) (lf 113261375774854)) (lf 34638307581975) (lf 122609976631495) (lf 68727664771132)) (node (lf 963870385950048390) (lf 1135011022429847708) (lf 139103322218715) (lf 3326235)) (node (lf 12148121765) (lf 127008023044231) (lf 1941701) (lf 3277151))) (node (node (node (lf 11208302727) (lf 109962437656616) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 132505178595529) (lf 62129655382064)) (node (lf 3422740499) (lf 12148088985) (lf 136903762043033) (lf 69826371108926)) (node (lf 1270064576834265106) (lf 4228358177) (lf 9298167940976811278492) (lf 3195179)) (node (lf 10847144912192706764806) (lf 7969930299079227113608) (lf 15503777959) (lf 3244399))) (node (node (node (lf 40134925950981) (lf 109963377180726) (lf 40134925950981) (lf 40134925950981)) (lf 97318524493969) (lf 6107603027) (lf 1859795)) (node (lf 99516339658901) (lf 12819325083) (lf 6376087635) (lf 141304358904033)) (node (lf 103914386137229) (lf 117111747322053) (lf 140202833862871) (lf 3309887)) (node (lf 26391030841352) (lf 14027432133) (lf 16711753897) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 7449731087) (lf 62129856897071)) (node (node (lf 7379454317793767399558) (lf 131955623329876) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 3557179428) (lf 972894631594852500) (lf 17114833147)) (node (lf 10256777027746147745798) (lf 68723570745373) (lf 53332555767837) (lf 3227913)) (node (lf 123705863938201) (lf 12027664488512367419398) (lf 141302345474257) (lf 3178833))) (node (node (node (lf 13221666949) (lf 1474612) (lf 13221666949) (lf 13221666949)) (lf 4228243471) (lf 53331750395977) (lf 131407143362735)) (node (node (lf 2951695242168969052168) (lf 138553901154406) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 34088551759894) (lf 9076798002144061571222) (lf 139104127525053)) (node (lf 1677901832) (lf 8523341883) (lf 139103053766813) (lf 3178789)) (node (lf 1368103) (lf 1646665) (lf 129757540286628) (lf 3162467))) (node (node (node (lf 13355835527) (lf 126455112319016) (lf 13355835527) (lf 13355835527)) (lf 62125695688745) (lf 132505178595473) (lf 1007699)) (node (lf 12013707411) (lf 100067639099544) (lf 119311307448473) (lf 140204578693311)) (node (lf 102265051635858) (lf 4161241136) (lf 69825498701915) (lf 3326251)) (node (lf 100617059360903) (lf 181425459019852) (lf 1892553) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 126456051843126) (lf 40134926082057) (lf 40134926082057)) (lf 1080961229026328744) (lf 12470404365078758055954) (lf 16712130775)) (node (lf 117110136316053) (lf 9224227824150620029082) (lf 14832853147) (lf 1157564759124410608)) (node (lf 8117414157133615939732) (lf 117111478853765) (lf 1008928926708973774) (lf 3195205)) (node (lf 483375) (lf 14832738501) (lf 68727060930605) (lf 131951059927056)))) (node (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (lf 11611185293) (lf 16040730831) (lf 69826438291535)) (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 12685058197) (lf 52232641470535) (lf 17114816699)) (node (lf 118207768879251) (lf 139100906021021) (lf 68725718556749) (lf 3227927)) (node (lf 123156108116112) (lf 127007486189767) (lf 8302034753247350751392) (lf 3178845))) (node (node (node (lf 1543577607) (lf 1753174) (lf 1543577607) (lf 1543577607)) (lf 12819243183) (lf 62128917192777) (lf 1974385)) (node (node (lf 6493974569610265067656) (lf 139654083887216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 105015642742935) (lf 123709622509781) (lf 1139548160517701820)) (node (lf 14563877015) (lf 69823216705591) (lf 139103322218701) (lf 3326245)) (node (lf 30239321546759) (lf 44535120437257) (lf 56631493189671) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 139649252048936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62125695672361) (lf 123709085556881) (lf 679987)) (node (lf 14161240211) (lf 4228358203) (lf 9150593986187843240088) (lf 9445881521099733975230)) (node (lf 1286173) (lf 1613893) (lf 69825364451415) (lf 3326257)) (node (lf 819750800968704134) (lf 14631420108) (lf 2040049) (lf 3277179))) (node (node (node (lf 84122371432583) (lf 139650191573046) (lf 84122371432583) (lf 84122371432583)) (lf 3557187603) (lf 14698602707) (lf 16577781975)) (node (lf 117110136283269) (lf 8389107771) (lf 14698569883) (lf 3187075)) (node (lf 1318945) (lf 14295801989) (lf 53332690051153) (lf 3342661)) (node (lf 1532079) (lf 14832738445) (lf 16980517101) (lf 85772107743256)))) (node (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 16040845519) (lf 13503584177088541343790)) (node (node (lf 918828892453707908) (lf 138552827412566) (lf 918828892453707908) (lf 918828892453707908)) (lf 1499191) (lf 47834259308566) (lf 68727731888189)) (node (lf 118209782145171) (lf 139100905906333) (lf 105180088500219139439820828) (lf 3162395)) (node (lf 29140078338053) (lf 127007083520135) (lf 9445746396616225063072) (lf 3293533))) (node (node (node (lf 4764917767) (lf 2031736) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 101553310987325458780586000) (lf 62129722499121)) (node (lf 7674638256168252850312) (lf 16711606453) (lf 123709622509769) (lf 69826438225983)) (node (lf 7969714099905612644488) (lf 140200551833775) (lf 121510330736797) (lf 3260711)) (node (lf 56628003266567) (lf 43985364631560) (lf 56631426072614) (lf 3309933))) (node (node (node (lf 40134925950983) (lf 126455917625396) (lf 40134925950983) (lf 40134925950983)) (lf 7583703081) (lf 8855378520966094717072) (lf 2023635)) (node (lf 99516339626131) (lf 4501284810151336230938) (lf 1794139) (lf 141304359002361)) (node (lf 88521223397525) (lf 46734412128261) (lf 12913288357382577635406) (lf 3326269)) (node (lf 22542605918217) (lf 7315529805) (lf 2039977) (lf 1179664))) (node (node (node (lf 110511187370119) (lf 126457259802696) (lf 110511187370119) (lf 110511187370119)) (lf 12282405043) (lf 51132995625029) (lf 2105593)) (node (lf 30238247673875) (lf 4094074909) (lf 53332555817045) (lf 3252619)) (node (lf 53328528777233) (lf 56630151028807) (lf 53332622934096) (lf 3293511)) (node (lf 4094042157) (lf 5436465223) (lf 16980484301) (lf 100065759117336))))) (node (node (node (node (node (lf 141838207991812) (lf 126454038577176) (lf 141838207991812) (lf 141838207991812)) (lf 4094009357) (lf 5302181903) (lf 1957999)) (node (node (lf 110511187435657) (lf 117661971955796) (lf 110511187435657) (lf 110511187435657)) (lf 33538661834789) (lf 121510330785941) (lf 8523833435)) (node (lf 47832446984211) (lf 33538661785629) (lf 68725718605853) (lf 3350935)) (node (lf 6509830161) (lf 56630687948871) (lf 123709890961617) (lf 3260747))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 62127843434569) (lf 132507191861423)) (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (lf 34088551858214) (lf 118211661586583) (lf 68726725247036)) (node (lf 1253401) (lf 1135011022027194524) (lf 123709890977949) (lf 3211553)) (node (lf 11611185285) (lf 1035941177416278150) (lf 1941669) (lf 3293535))) (node (node (node (lf 13355786375) (lf 116559507521576) (lf 13355786375) (lf 13355786375)) (lf 8781505959783715618958) (lf 114912858284177) (lf 17248952557)) (node (lf 369322658980085779) (lf 16711590057) (lf 123709622493385) (lf 141304358985919)) (node (lf 102814874558611) (lf 4228259873) (lf 9298154428528259072156) (lf 3244331)) (node (lf 10847144912193109417990) (lf 647245) (lf 9076870067985174806694) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 116560447045686) (lf 22541666230281) (lf 22541666230281)) (lf 132503030849681) (lf 5704933395) (lf 1728691)) (node (lf 117108525703317) (lf 16845889723) (lf 4501428942933745877018) (lf 141304224751841)) (node (lf 121506572181645) (lf 13758963909) (lf 140202833862863) (lf 3326271)) (node (lf 26391030824968) (lf 14832771277) (lf 1117024664419893416) (lf 117657408552976)))) (node (node (node (node (lf 9798992004) (lf 139648178307096) (lf 9798992004) (lf 9798992004)) (lf 11879686285) (lf 4058707078566841466894) (lf 69826572574799)) (node (node (lf 7379454317793767399556) (lf 136353669906516) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 4026966052) (lf 990909030104334484) (lf 16980599003)) (node (lf 10256777044238889312262) (lf 95509714816837451367415836) (lf 68725987057741) (lf 3326217)) (node (lf 123705863938193) (lf 12027736546106405347334) (lf 123709890896033) (lf 3211601))) (node (node (node (lf 13221798021) (lf 1490998) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 62127843418185) (lf 140203773255855)) (node (node (lf 88520417992841) (lf 139653412798566) (lf 88520417992841) (lf 88520417992841)) (lf 12819292327) (lf 9076770979996205891734) (lf 1153060609606910172)) (node (lf 17593863946248) (lf 4228309039) (lf 123709890928845) (lf 3195173)) (node (lf 30239724216359) (lf 44535120453701) (lf 1892455) (lf 3228003))) (node (node (node (lf 11208417415) (lf 131952670539816) (lf 11208417415) (lf 11208417415)) (lf 3288719377) (lf 123709085556937) (lf 1007667)) (node (lf 10403111059) (lf 136351657132200) (lf 136903762026649) (lf 140203773386943)) (node (lf 119857237680274) (lf 4161241120) (lf 53332690001999) (lf 3178801)) (node (lf 127005875364007) (lf 1695949) (lf 1892521) (lf 3162491))) (node (node (node (lf 79790579942186610048679940) (lf 131953610063926) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1466419) (lf 14430150867) (lf 17114783975)) (node (lf 99516339626117) (lf 1548349) (lf 14967070931) (lf 1157564758855909600)) (node (lf 8117414157133615939724) (lf 13490495621) (lf 1144037465621479630) (lf 3227973)) (node (lf 163831125229612) (lf 15906480325) (lf 62129722466349) (lf 136349106503696)))) (node (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 12684992653) (lf 14966972615) (lf 69826438291503)) (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 12148056213) (lf 52232641372183) (lf 16846119099)) (node (lf 100615582834823) (lf 103915996946589) (lf 51132995575837) (lf 3277079)) (node (lf 1351717) (lf 113812943986823) (lf 9445746397716005191840) (lf 3195229))) (node (node (node (lf 2617319431) (lf 1835104) (lf 2617319431) (lf 2617319431)) (lf 11879702671) (lf 53331750363153) (lf 62129856946257)) (node (node (lf 7674566190327676371080) (lf 138555109113976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9076653868811560468630) (lf 119311441764553) (lf 1153060608667254972)) (node (lf 10805780629) (lf 69823216672815) (lf 123709890863261) (lf 3162407)) (node (lf 56628540153895) (lf 43985364631620) (lf 61029808136231) (lf 3195245))) (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (lf 3288702993) (lf 132506252353737) (lf 67076786634802)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 9150562459341049888920) (lf 9445881521099197104318)) (node (lf 51131384569883) (lf 46734412161093) (lf 69825364418639) (lf 3227955)) (node (lf 1035923583082487942) (lf 1679437) (lf 1974473) (lf 3309947))) (node (node (node (lf 92918464454791) (lf 116561655005256) (lf 92918464454791) (lf 92918464454791)) (lf 3959873587) (lf 14430134419) (lf 16577781943)) (node (lf 6641530511650192507012) (lf 33539064504349) (lf 16846119067) (lf 3195139)) (node (lf 2214830105) (lf 954875284611965060) (lf 53332690051105) (lf 3162439)) (node (lf 12483674284) (lf 15906480269) (lf 16175177901) (lf 1245208)))) (node (node (node (node (lf 10000343173) (lf 123155772080156) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 16040714383) (lf 13503584176538181550126)) (node (node (lf 96216999387271) (lf 139652339056726) (lf 96216999387271) (lf 96216999387271)) (lf 34638307680295) (lf 51682885550102) (lf 68726792364093)) (node (lf 118209782145159) (lf 851282596235411612) (lf 105181121531399715726917660) (lf 3244315)) (node (lf 1315075283132653572) (lf 127008023109831) (lf 1859683) (lf 3342685))) (node (node (node (lf 4765048839) (lf 2064508) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 101553901283135817486237712) (lf 62129789829200)) (node (lf 7674638256168252833928) (lf 12282306713) (lf 136904298930391) (lf 69827176546398)) (node (lf 1269787) (lf 105015844192430) (lf 139103053717661) (lf 3309863)) (node (lf 56628540137479) (lf 43985364615176) (lf 60480052314150) (lf 3342701))) (node (node (node (lf 13745036271621) (lf 131953475846196) (lf 13745036271621) (lf 13745036271621)) (lf 62125695639569) (lf 8855446076609906966672) (lf 2056419)) (node (lf 117108525670547) (lf 12819341499) (lf 6376104027) (lf 141304359002353)) (node (lf 103914654638235) (lf 1459212463857270853) (lf 123710025195735) (lf 3162431)) (node (lf 26940786663433) (lf 6241755205) (lf 1646761) (lf 92368640737296))) (node (node (node (lf 110512261111943) (lf 131954818023496) (lf 110512261111943) (lf 110512261111943)) (lf 12550840499) (lf 50583239802948) (lf 2056315)) (node (lf 47830433718291) (lf 8389107765) (lf 68725987057755) (lf 3260675)) (node (lf 6509830173) (lf 43435608825863) (lf 53332622934048) (lf 3342663)) (node (lf 7315267629) (lf 6376005711) (lf 16980484269) (lf 109961363914776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x126245ec3810931 0x1b0a45fc3870a9e 0x118c24d48c18d02 0x1a84326847e9187) (w 0x231e32686c2918b 0x232603e8085001d 0xa2a04dc3f10135 0x15ac25448cb84e2)) (q (w 0x194c15548cd8ce2 0xe0424f48cf8b7a 0xcdc0d782a691a3 0x1cb43a3819f03de) (w 0x1bcc37d86f50dfa 0x41409548d3800e 0x235e30486c091ab 0x236632e86610da1))) (q (q (w 0x1a3c46dc5f50d5d 0x574065814c91bb 0x5cc17081528197 0x193c154415d82d6) (w 0x238632a849a91bf 0x122a471c0df001d 0xaa2472c6af0cc2 0x1a3435748e784e2)) (q (w 0x23ae231848091d3 0x12c2476c6710959 0xe4c255c4ab0cba 0xdb424644b18ac6) (w 0xbf414548ef81ea 0x1cf2479c65511e3 0x1b74474473d8f8e 0x23de076848a91eb)))) (q (q (q (w 0x214c47cc5f511d1 0x1e0a47dc84f10aa 0x1f1c3dd48fd8fa6 0x23fe34686b28f77) (w 0x240643d84cd1111 0x240426884cb10ed 0x240e1cc84ae9203 0x241624c864d0d7d)) (q (w 0x12aa483c68d0d61 0xcc436149098736 0x243637088fe9217 0x42a487c69105d9) (w 0x3b440d49118e26 0x3944164815902a 0x2456389810c9227 0x8a61168229054d))) (q (q (w 0x167248bc3650921 0x9c4146491988ae 0x13ec2f486b49237 0x9cc35f8338923b) (w 0x17d435b491f8c9e 0x1c0e38187189243 0x1c6643180ed1125 0x248e42f80ed1119)) (q (w 0xf343a587a90f11 0x384007492583de 0x101c2068904924f 0x10361cd800e880f) (w 0x1d360f787070e99 0x1aca482c46f0915 0xca41a849298636 0x1c563e687149257))))) (q (q (q (q (w 0x205407280e710b1 0x205629f848a81cb 0x2166295853d07a9 0x42c38dc7070e35) (w 0x24be10581f6925b 0x1504498c5f90d6d 0x14f406f84909267 0xcec0fb493586ca)) (q (w 0x24e60c68836926f 0x242249dc4630905 0x63409e49098abe 0x24fe34386c2927b) (w 0xf524a0c68f09f1 0x195424149438a5a 0x1d2e3a581ee928b 0x13e24a3c5391251))) (q (q (w 0x126a4a4c4790292 0x454007494b918e 0x44c007494d8232 0xe5443c494f822e) (w 0xdd40074395873e 0x249e07a892692a3 0xf524a9c37107a9 0x13ac334495587e6)) (q (w 0x256629e891692af 0x3a4adc36b0919 0x257e075895d81b6 0xd424b0c0870279) (w 0x2596198896384ba 0x12324b3c17506a5 0x1a04352496986ea 0x25b6198835092d7)))) (q (q (q (w 0xf544b7c3710911 0x25ce19882a692e3 0x25d607180d9001d 0x19a24bbc2ff12d5) (w 0x195414546978d2e 0x25ee064800e92f3 0x1f0a4b7c53b12dd 0x186c4bec3cd11fa)) (q (w 0x2606327890a92ff 0x1b424c1c55112e6 0x1ac3ec49858d1a 0x26263e686fa930f) (w 0xd8a4c5c0070e8e 0xf343c086f50ed6 0xc4c18c81f6931b 0x1c4c48784931f))) (q (q (w 0x640f14989879a 0x1bdc37c89109323 0xb9c34c46f9800e 0x26562a884989327) (w 0x2da4cbc271054d 0xc740fb4999812e 0x15044a14315862a 0x266e11e80a49287)) (q (w 0x35a382c7070e09 0x37400747078502 0x1dac1b0499d81de 0xf343c0899f8dea) (w 0x268e23184989343 0x265a4d2c6810d41 0x1a3c33449a78662 0x26ae28684809353)))))) (q (q (q (q (q (w 0x1a924d6c5fd07a9 0x10d42c149af85fe 0x26ce34a81f69363 0x6144dac2ff06a5) (w 0x26e612e81e4936f 0x1b44ddc4350779 0x26fe082882e937b 0x1a8a4e0c2710555)) (q (w 0x10d42c049c38bda 0x271e31c86a2938b 0x16024e4c0fb025d 0x17a435049cb8876) (w 0x273e17f88ca939b 0x1bee37e86fb000d 0x20b237ec1850261 0xbbc35249d1857a))) (q (q (w 0x2756082849c93a7 0xf941bb49d788c6 0x1a5e23a869693b3 0x4aa4edc74d0f95) (w 0xf8435049dd81f6 0x27863da85f093bf 0x278e1e687810dea 0x160a4c5c98b03dd)) (q (w 0x193c14549e5886e 0x26be4d782ff13cf 0x10d41db49e98a16 0x1d1e3a381ee93d7) (w 0x1a824f6c653054d 0xeea4f7c4810c9a 0x5d409849f180da 0x1e163c283cc93e7)))) (q (q (q (w 0x27d618b831103ed 0x11fc4fbc64d0d49 0x27ee286848493f3 0xa324fec2130355) (w 0x1cb40cf49ff928a 0x1c37986f51403 0x281604981729407 0x1f7a503c5ff0d69)) (q (w 0xd4a504c06d00d2 0xd542414a0b85fa 0x283e32786c2941b 0x1a508c50908fd) (w 0x1bca37ac6f50de6 0x15fa379c007133e 0x15444d1499f8a1a 0x285607d849e9427))) (q (q (w 0x15fa50bc50b11d5 0x4040974a198a92 0x287636e88409437 0x1b4a50fc4630939) (w 0x41441a4a218d1a 0x28960c2812a9447 0x276a513c50d102d 0x1b0c117861b065a)) (q (w 0x18c0984a298d7e 0x14ec29483d49457 0x28be2a88580945b 0xaaa518c1a9001d) (w 0x1272519c49d0caa 0x4145194a358caa 0xbe017800e9467 0x28de10c82e30649))))) (q (q (q (q (w 0xa2c51cc64f0d49 0x1c763e8871c9477 0x20fc51ec9cf105d 0x2906185828a947f) (w 0x15442be4a4384e2 0x291e21a8830948b 0x1222524c3750921 0x291c41d4a4b86d6)) (q (w 0x21242a88854948f 0x11cc1418668949b 0x294604080b6949f 0x186a529c2190c09) (w 0x11bc2564a5593b6 0xbac174866894af 0x17b418486a285d3 0xf3447e87a094b3))) (q (q (w 0x294252dc55d11fb 0xb841904a518126 0x75419d86da8643 0x1f7252ec1f50d2a) (w 0x96c1a94a5f830e 0x298e161882e94c3 0x15f2532c4351075 0xb244164a67886a)) (q (w 0x29ae2a8884094d3 0xc8e19181f3064d 0x1662193c6110d7d 0xa3a536c4fb02ea) (w 0x17a43204a6f832e 0x29ce237848c94e3 0xc1453ac17706a5 0x29e628c88ea94ef)))) (q (q (q (w 0x16e253dc06d03c9 0x29fe24e8a7d8ca2 0xef2540c6090c85 0x14642404a838872) (w 0x2a1e30486be950b 0x8d41a081f304d9 0x7c40f983409513 0x2c00481228683)) (q (w 0x2a3631581f69517 0x12a2547c2df0649 0x157c2544a918ac6 0x11dc2574a9388ea) (w 0x3a54ac679023a 0x19c3f14a97823a 0x1f4c3b64a9980da 0x185430b89248edb))) (q (q (w 0x2a7632885bc9537 0x16e254fc1b70b7d 0x176c4424aa18c96 0x2a9634086be9547) (w 0x166a553c4490b35 0x165a554c4490ac6 0x1232555c55f0a4e 0xde42e34aad8b52)) (q (w 0x1272558c607155f 0x12d452b4ab3953a 0x2ade2f485ac956b 0x8ec15a804f03a9) (w 0x8ee2fa86b083ab 0x123215ac235125d 0x1824552492f81da 0x2aee237892e9573))))))) (q (q (q (q (q (q (w 0x27255ec3e90b39 0x1c140034abf87ee 0x2b062b284aa8e0b 0xefa561c2110b59) (w 0xe0424e4ac580d6 0x2b2622c80bc958f 0x24da565c3810b7d 0xde424c4937867a)) (q (w 0x2b3e2b288ec959b 0x1b6a568c6090c81 0x96c3f64ad38c0e 0x12c05a4ad584ba) (w 0x14c42454ad7808a 0x2b6e2d286ae95b3 0x298256ec6810d81 0x20fc40887dd060a))) (q (q (w 0x21cc182881695bf 0x1b5431289b295c3 0xc144104ae38db2 0xc1440c4ae5915a) (w 0x17ac4d04ae79106 0x2bae32f85ac95d3 0x196436c4aed8d5e 0xa404d46d78dae)) (q (w 0x1b66025899a8137 0x28da258c4bd0961 0x12ec55d46ab8d56 0x28de0c58a509337) (w 0x247a203c557080d 0x1c04003491f84e2 0x1bde37b80068e03 0x7ba003c6ff000d)))) (q (q (q (w 0x1d140f746ff8e86 0x7be3a481ee8e87 0x9ea3a2c75704f5 0x1e041e6427b8eb2) (w 0x1d5e3c183cc8e93 0xf323acc7870799 0x1e2c1e647818f12 0x11b63c9846c879b)) (q (w 0x16823c1c7af0b41 0x1ec42d047878f66 0x16863d685a08f13 0x1a2a3c5c7d50d15) (w 0x1f3c34547938fae 0x1d7e3e8875e8d17 0x1dda39bc7d10e6d 0x1f443e047778fa2))) (q (q (w 0x1bfe3e886fe8f5b 0x16823a4c7d10e91 0x1f4434545a18fa2 0x1cbe3e9872e8d17) (w 0x1eda3cbc7d30f2d 0x1f4c37b47af8fa6 0x1d0e3e987428def 0x1c323abc7d30ead)) (q (w 0x1f34398470d8f9a 0x1cee3e6873a8e63 0x1dea3b7c7cd0edd 0x1f343a2477b8f9a) (w 0x1e0e3e687828e8b 0x1a3b8c7c70ee1 0x1f1c0f740078f8e 0x1d663e3875883df))))) (q (q (q (q (w 0x1ca2391c7a90e45 0x1ea43b947298f52 0x1df63d4877c8ee7 0x1e723c8c7a90f21) (w 0x1ea43d3479d8f52 0x1c063d487008f4f 0x1d9a3c0c7a90f01 0x1da439a47678ed2)) (q (w 0x1c963b487248e6b 0x1c3a3a0c7690e81 0x1da43ae470f8ed2 0x1cae3b4872a8ebb) (w 0xa323aac7690ea9 0x2adc35347698ca6 0xbf417f88268f53 0x9d4139898a8f63))) (q (q (w 0xa3c145819b0f67 0x1f062b383d48f6f 0x86435947c78ac2 0x215c1c0885c8f9b) (w 0x11ac1c186fa8f9f 0xd423e8c49b093e 0x11242c947d384c2 0xd5424747d58ace)) (q (w 0x171c30386c08faf 0x26c2528c65f0cfe 0x90405a4ab7830a 0x11944c44abb846a) (w 0x10d41df4aef88ce 0x25164a2828a95e3 0x2bce0d981b91315 0x1bea57ac68d0da9)))) (q (q (q (w 0x153449f4af781fa 0x10a421883cc95f3 0x30e061814095f7 0x191257ec661095d) (w 0x79248ec583123a 0x1b4257fc12f054a 0xd4a580c6070a92 0xcc0074b0384ba)) (q (w 0x4440038716960b 0x1e043de85f2960f 0x2c2e13c82a89613 0x13f423f4b0d81fa) (w 0x2c462a6857e961f 0x71c0f04b1389fa 0x2c5e3388af4962b 0x5a258cc56907a9))) (q (q (w 0x19541544b1b82a6 0x2c7e34886b2963b 0x1d6e18781ef0eb5 0x16f2588c5011621) (w 0xe5c1e24b21836e 0x14fc079848a9647 0x2c9e1f986b2964b 0xa9a594c3931199)) (q (w 0x6d41554b2b8c9e 0x2cbe27d8480965b 0x160a598c6090b71 0x40457b4b338862) (w 0x2cd6036812e95ef 0x1a9259bc50b0b05 0x19c436d4b398d0a 0x2a5e08f8a969677)))))) (q (q (q (q (q (w 0x2cf611182250d81 0x2cfe11182250d89 0x2d0614d827d05a1 0x88c1108b2b1679) (w 0x2d0e37f874e9657 0x10fc3c6c7490f19 0x19d41cc84a8968b 0x11bc25b84ac968f)) (q (w 0x2d2e36f89849693 0x2c5a5a6c6211309 0x194c2de4b4f8dbe 0x1d563aa83cc96a3) (w 0x2ce25a9c1fd0d4d 0xf42de4b5585ea 0x2d66030813096af 0x100c5adc4090b71))) (q (q (w 0x2d5e01d8b5696bb 0xa9a3a8c6fb0ea1 0xf2421f4b5f8652 0x198c3594b618796) (w 0x1a243614b638536 0x123a5b3c32d16cb 0xbbc1a74b6988de 0x2db603683bc96d7)) (q (w 0x154c2c084010d7d 0x2dc6196834e96df 0x286a5b9c06d0261 0x7fc5a94b7580b2) (w 0x2dde0e982b696a7 0x2de623780f3091d 0x12aa5bdc3290d85 0x1b0a5bec3790a92)))) (q (q (q (w 0x1a243604b7f8aa6 0x2e0e29f88109703 0x241a5c2c6231309 0x23fa5c3c3190bf6) (w 0x6b415b4b898dbe 0xf744624b8b81f6 0x1f2c30d4b8d87b2 0x2e4634186a4971f)) (q (w 0x1d2a5b8c2f516e1 0xd425c9c24b04a6 0x1b7c5c34b958666 0x2e663b18338972f) (w 0x12ba5cdc65f0db5 0x2e7633c839b023e 0x1b7c5c389370da9 0x11bc2594b878d1a))) (q (q (w 0x2e865b38924973f 0x1ad25d1c46508fd 0x26041544ba58d22 0x2e9e34783d49303) (w 0x2d1a5d4c46108fd 0x1afa5a3c4b708de 0xde42554bab8c0e 0x6c40f24bad81f6)) (q (w 0x144c18286a4975f 0x154c2a687809763 0x154c2a687849767 0x157626f855c976b) (w 0x122a587c465161d 0x241a5dbc46f0972 0x142c2bf4bb98dba 0x10ce21985829777))))) (q (q (q (q (w 0x12ca5dec5130afd 0x21ca5dfc0fb06f2 0xe4c1ea4bc18a16 0x23be23788ee9787) (w 0x12aa5e2c30306a5 0xcc44c04bc78732 0x2f26070848c9303 0x26145e5c2430c61)) (q (w 0x2c9c5dc4b17962e 0x2ee602183c4964f 0x20c1b484510789 0x2f3627586988107) (w 0x2f3e1cd811f0955 0x5ca5e8c477001d 0x14ec4744bd3812e 0xfec1ea4bd58bf2))) (q (q (w 0x2f6620a863297af 0x16023aac75504c5 0x2f6e21283b70806 0x16025adc37d16b5) (w 0xfc1c64b5d96ba 0xd843b987bc97bb 0x6ec1534bdf8be2 0x6fc1554be1865e)) (q (w 0x1d2c3a3870115ee 0x10041fe85b897c7 0x2ea5aecb5d17cb 0xd4a5f3c0bd003a) (w 0x15a4254425784ae 0x1b6c30385ba97d3 0x2fae352867f0c96 0xe9a5f6c2ff0d45)))) (q (q (q (w 0x2fc62e08bef8832 0x2fce297852307a9 0x264a5fac0cf02a5 0x1bfc4f046c78d8e) (w 0x60c21b85809327 0x2f400e809c93c3 0x5fc4cf4bf78176 0x2fee198834e97f3)) (q (w 0x2725fec4430b35 0x83c01283f502ce 0x3a0b3c0b7017a 0x19cc510420f80fa) (w 0x300637486ae97ff 0x12b2601c5310921 0x105c1d34c058236 0xdf42dc4c07895a))) (q (q (w 0x18243624c098c16 0x3036202838e9817 0x123a54eca9d1179 0x11bc2574c0f8b56) (w 0x304e1b584909823 0x1c1260ac60f0d7d 0x1f4460bc0ff0206 0x103a60cc785079a)) (q (w 0x183c1bd8407880e 0x306e2378488881f 0x292a60ec66b15e9 0x131c6094a4b898e) (w 0x308625a8904983f 0x1ada119c23303ad 0x47c6084c238a62 0x309e28789b0984b)))))))) (q (q (q (q (q (q (q (w 0x2d4e1818b5306a5 0x30a625e84570b35 0x30ae26f84e50901 0x30b6244802d0915) (w 0x4aa617c1790b05 0x271c3604c3182f2 0x23de26588f6938f 0x115e22b84bd0b25)) (q (w 0x30ce078836d0921 0x1ba461ac45b0b31 0x30e604c815c986f 0x30ee2b184430b29) (w 0x30f631185670dad 0x240a61fc675095d 0x14fc35a49038cea 0x310e34689469883))) (q (q (w 0x4f2622c5fd0d69 0x760718173003a 0x12ba623c44b0b35 0x12b2624c4ad082e) (w 0x3072625c66d0972 0xfb42464c1d8dba 0xe7c4664c4d8916 0x314612d8350989f)) (q (w 0x1b52629c6070b71 0x242a175c2eb05ca 0xcc446b4c558d02 0x3166297849098af) (w 0x316e25480510959 0x316a1d0c3a10955 0x3176336846f0972 0x317e47285a51805)))) (q (q (q (w 0x31863688bcb0da9 0x6dc4c14c638cd6 0x31962a88c549307 0x2052633c27111e1) (w 0x11bc25d881581ce 0x19643308c5a98d3 0x2af655e86b698d7 0x1652636c533183d)) (q (w 0xd9c1e24c6f889e 0x182456e4c71889e 0x304e0768c1298e7 0x2426258890907a9) (w 0x122a63ac5650b25 0x8d43244c7788e6 0x158c08c83a0846b 0xe6c63889088743))) (q (q (w 0x1812484c07d0232 0x11cc4ad4c718436 0x25062af894098f3 0x13e263dc3310699) (w 0x1b5a63ec5610d26 0x3a63fc413082a 0x19843574c8198b6 0xf941f484891907)) (q (w 0x321e04283c4990b 0xaa24e1c3031385 0x322e1388c898662 0x11d462d4c8d820a) (w 0x324612e8642991f 0x2482481c4771205 0xc6c11d4c938636 0x5fc1a74c958d1a))))) (q (q (q (q (w 0x1f420983c4992f 0x25a264cc1190956 0xe9c254496981d6 0x304e2668c129937) (w 0x241607684bb1209 0xada60dc36b1835 0x11d42564c9d8652 0x31e606d8c78993f)) (q (w 0x1ad4650c5e90c89 0x329637489209947 0x1aba653c679056d 0x32a634685f50dbe) (w 0x23a2655c5310911 0x15ba656c5310dc2 0x19e452b4caf87a2 0x32c6137828a94af))) (q (q (w 0x71a5c2c5671709 0x8540d54cb38e76 0x12b41d28bd0842b 0x5aa5e8c6750956) (w 0x18ca65ac537012e 0x137c1e64cb78472 0xcdc4924cb987c6 0x8ac0e04cbb866a)) (q (w 0x1fda65ec5b90b7a 0xc545d24cbf830a 0x142c4fc4ba583ee 0x11cc07087069983) (w 0x331617f85f29987 0x250629284751281 0x331e221844f07a9 0x7da5ffc93717fd)))) (q (q (q (w 0x1acc357821905be 0x1ece3d9828a9993 0x2fa6338847517d1 0x9c413a80190df1) (w 0x12aa665c28b051e 0x16b2666c11b0982 0x2cb40cf4ccf8c02 0x1d1c38087310212)) (q (w 0x107c3184cd18e96 0xfc24e4cd3848a 0xe3a66ac1090556 0x15444a54cd787fa) (w 0x1d5c488494b8662 0x336627d896a9223 0x3332477c4b711dd 0x1dec3e24cdb8aca))) (q (q (w 0x337629889048f8b 0x337e23784b712b5 0x3386310866f1441 0x1ad2671c70f00e1) (w 0xd4c27d85e905de 0x10ec0c385830c8a 0xf841db4ce584c2 0x181c2a486d699cf)) (q (w 0x33ae33084b299d3 0x1afa676c549150d 0x160a677c6810aa2 0x17c43514cf18a26) (w 0x33d61d7857c99e7 0x18fa67bc4cd12b5 0x134448c4cf98c0e 0x33ee37488da9233)))))) (q (q (q (q (q (w 0x8ea67ec5091665 0x104c2ce423b8dbe 0x34061ed852099ff 0x2dbc1fe864d1329) (w 0x240e08a89029a07 0x166a55ec5351579 0x2b62682c19108b6 0x122a683c46f096a)) (q (w 0xfdc6384d098a66 0x312e2378c4a98e3 0x306a670c6df19c1 0x133463c4c1b896e) (w 0x240e261890298f3 0x32123eac6e50fa9 0x12f461d4c8587ce 0x309633c8c249877))) (q (q (w 0x32d264ac6df1929 0x14a446e4cb5831e 0x2c9e3468b2691bb 0x2e1a484c4c31211) (w 0x19c458b4b878ce6 0x33161008cc4962f 0x103a528c65914a1 0x24047440f8aae)) (q (w 0x1b74593408d811a 0x2c9e28a8b8c811f 0xf32207c427081d 0x324a5c6c4fd0a12) (w 0x19846074c938a72 0x14fc35986b716c6 0x1ffa5b1c0f30636 0x195a4c3ca99130e)))) (q (q (q (w 0xa843828a998f0e 0x23041c18381020e 0x78a150c4990936 0x2612607c1b900b2) (w 0x1b9461a4d0b8dc2 0x343608288c2986b 0x343e347852d1251 0x4b2688c3ef0d6d)) (q (w 0x34560828d1380da 0x345e23580ff0939 0x1d441314d198702 0xb5416b82a68ea3) (w 0x27b64f685ba85af 0x16e268dc2250446 0x11843eb4d1d8702 0x4b23ebc499076e))) (q (q (w 0x19cc3344d1f820a 0xc6435b4d218d1a 0x13046824d238bf6 0x19442404d258aca) (w 0xde01b81c09a4f 0x156a694c0ff0935 0x12ca695c7570f42 0xaaa696c67108ea)) (q (w 0x11fa697c10704f2 0x187a698c51513be 0xffc1de4d338456 0x68269ac37b1346) (w 0x1cb40d04d3783f6 0x34ee53588349a73 0x34f63ee817d1021 0x2a363378a8d0b8d))))) (q (q (q (q (w 0x261267fccff0b2d 0xd6c5774d3f8dba 0x1a7c2f58481090a 0x350e29c86b49a83) (w 0x351633885650965 0x351e22985370b31 0x3526110822b0c85 0x32aa60ac64d1829)) (q (w 0x159c2cc4d4b896a 0x7fc5844d4d8886 0x11b26a7c63f0c86 0x60412b446d89ca) (w 0xa9c01d810c84af 0x14c2554d518552 0x11c2554d53809e 0xe645494d558086))) (q (q (w 0x155435f4d578cea 0x237c3604d598d0e 0x15542ab892491bf 0x3576139828a9ab7) (w 0x357e22a844b07a9 0x15fa6b0c5ff0d5d 0x70a6b1c58107b6 0x1e6a6b2c7010e7e)) (q (w 0x35a66808d678eb2 0x16f26b5c4e90add 0x54c0b84d6d870a 0x5c6005802b004e) (w 0x702384c6f50e11 0x34fa6b7c7470e76 0x155c3624d718cd6 0x35d621a86429ae7)))) (q (q (q (w 0x1e2c6bbc5510d89 0xcac5c94d798cae 0xeda6bdc34f06a6 0x2ef26bec42506f6) (w 0x194c2dd4bbd82fe 0x12b26bfc1b70556 0x360623b8679023a 0x13ec28586b51019)) (q (w 0x34461f68d109b07 0x361608c8d550279 0x147252bc11b14ad 0x18fa6c3c7490f2a) (w 0x362630786bf07fe 0x362e2ab837b0931 0x36360f881f5063d 0x25825ccc1ef1731))) (q (q (w 0x152c3c249618986 0x89430d4d8f8a9e 0x364e28c8a3a9b23 0x26226cac9370db5) (w 0x13342484d9786ae 0x366e1b680eb1b33 0xaa2557c1ad155d 0x171a6cec271020a)) (q (w 0x1dec1c74d9f835a 0x1e0c3c24da18f0a 0x36960db89969b47 0x24926d3c17d0b05) (w 0x194c68e4da98bda 0x36b60db81e49b57 0x28526d7c06703c9 0x19dc2e382b706f2))))))) (q (q (q (q (q (q (w 0x36c63c18656942b 0x26026d9c1070935 0x4f24c0c551020a 0x26226dac18b12ea) (w 0x14cc2cc4db787fe 0x36ee50782a69b73 0x2c760828b1d13a9 0x30b26a5c46f1a95)) (q (w 0x1d0a6dec53108de 0xab26dfc7390402 0xbec3a64dc1892e 0x231c45e4dc385e2) (w 0x371e0c283509b8b 0x37260db8b5112e5 0x79a48ac6f71229 0x3ec15b4dcb8336))) (q (q (w 0xe0454e4dcd8652 0x1c263848070953b 0x2ace1c581091565 0x1a826e7c7310e8d) (w 0xa9a6e8c6830a06 0x36ea5a8c1b716a2 0x1b40f34dd38a92 0x37246e08dba9bab)) (q (w 0x24926e0c1b70662 0x1a043514dd78c1a 0x376e19886c49bb3 0x12026eec33118e5) (w 0x18c57b4ddf88c2 0x378e0cb85ac9bc3 0x4aa015c02b0355 0x9cc1444de581fa)))) (q (q (q (w 0x37a613b82a69bcf 0x37ae2a986150d7d 0x2c1a6f6c5551311 0x16dc0f14def84ea) (w 0x1e363c684409be3 0x2e026f9c5b703c9 0x305424c4df5865a 0xbe46ae4c1587fa)) (q (w 0x36be1138dae9bef 0xefa6fcc0670879 0x11642ca4dfb80da 0x37fe11381e49bfb) (w 0x38063a381b50df5 0xca4701c25d0699 0x1a0c26f86a09c0b 0x160427f8afa9c0f))) (q (q (w 0xbe43514e098afe 0xf742f94e0b8d0a 0x383e30887469c1b 0xd32708c1fd1249) (w 0x18fa709c30304b2 0x385e3218e1583fe 0x1d2a386c70d0e8d 0x14242c14e1984a2)) (q (w 0x387616d81429c37 0x191270fc7430e71 0xf6c31f4e2187b6 0xeda711c5eb0d42) (w 0xd54712c3ff0806 0x387e70f81c29c4f 0x38a6199832d0e95 0x34c2715caa111ad))))) (q (q (q (q (w 0x1a2446b4d3188c6 0x38be20283cc9c5b 0x282a524c0f11491 0x192c2dd4e3184b6) (w 0x38d63048a871c67 0x2a7271bc06b0779 0x143c2194e39836e 0x38ee08486fa8867)) (q (w 0x16ea71ec1bf1565 0x35b271fc227045e 0x76c1444d6d8372 0x1212720c34d132e) (w 0x8243224e4386b6 0x391e0c38c509c8b 0x392647886551355 0x392e02c81030259))) (q (q (w 0x393620483ff0c85 0x38a2727c1810fa5 0x79a728c3530602 0x1b8457a4e538032) (w 0x395e26f8ba29cab 0x26843b98e291ae5 0x138c32b4e5986c2 0x12642028aa49cb7)) (q (w 0x1e6c28f4e5d8aae 0x1e7c28f4e5f8eb2 0x127424c8c171856 0x118c240848307be) (w 0x2d3633b8b4c9cc3 0x2e02731c3cb0a3d 0x399671485571b22 0x71a733c5031721)))) (q (q (q (w 0x39a60f181e70442 0x149c735c53707a9 0x1e5420187489cdb 0xf7c615851f1cc2) (w 0x398623184810906 0x153c0958c171719 0x39be23184810aee 0x305c38280590259)) (q (w 0x39ce3ca851e9ce3 0x195c0d081eb04f5 0x1ce439984e31cd2 0x1e1c036837b1832) (w 0x305c37986f70e02 0x126408180ff020a 0x19fc35f427b87be 0x1ba46494e758d6a))) (q (q (w 0x20da649c8a9116a 0x324e4088c93121a 0x205c4378c9510e9 0x39e618d88109cef) (w 0x9741a386c51926 0x79c0c281770b6e 0x5c00c8b5903c6 0x147a73dc3810de6)) (q (w 0x1df41c783cb02ee 0x61439c873f0f2e 0x5c00c8b591cd2 0x1a6c73d827b06b6) (w 0x4142318499050a 0xf7c27d810301fe 0x33ce3428cf29cf7 0x140c3a489250f6a)))))) (q (q (q (q (q (w 0x974129883f1cfb 0x78c0f383490366 0x1bcc00b801916b2 0x39fe1ef8381070e) (w 0x147c740c6850d45 0x17c41c787430796 0x94c3cb87af0efa 0x88439c873f04ba)) (q (w 0x79c0c281770692 0x645ac81e31cd2 0x39fc13d835b002e 0x120424183df1cf6) (w 0x4142318499050a 0x39ee461810301fe 0x6840f281e9038d 0xd2a73fce691a6e))) (q (q (w 0x7ac0f482010672 0x20da1a5cd370342 0x204418d8c930a72 0x9ec1c086f29927) (w 0xf7c24c810301fe 0x2db41ff83cc84f7 0x125c07f8c170de6 0x324c2ab87489d07)) (q (w 0x1a6c28f879504ba 0x39f47394e858aee 0x30c16e4e738e92 0x17c43da871d0dfe) (w 0x20fc329864b0d46 0xd1c73984090b72 0x3a141a4825d04a6 0x5dc1108577092e)))) (q (q (q (w 0x5c00c81e703c6 0x392c1ef8e8316b2 0x118c24084831856 0x324c41f40c39cf6) (w 0x17c43a18e8102ee 0x155c1a4825d04a6 0x39a439c87af0eae 0x2d642bb81050186)) (q (w 0x640f381e30442 0x12041ef8e83002e 0x120c73d8c2b1c96 0x1844d040c388c6) (w 0x1274096840300da 0x120c61583df0186 0x30e73d84630902 0x1b0238ec2f519e5))) (q (q (w 0x1a344144c938662 0x33ce49088db0636 0x39fa73dc7930cad 0x1bdc38087390e66) (w 0x78c69b81e49d0b 0x33e667c86d69a6f 0x1bca743c20103cd 0x2682744c0170762)) (q (w 0x4b420180170762 0x5c0984e8b893a 0x120473785771d1b 0x20aa737c4630906) (w 0x30ac74540c38186 0x120424183df1186 0x16dc1564e8f88c6 0x9843224e9191be))))) (q (q (q (q (w 0x29ec113834c9d27 0x9cc143874b1726 0x1e7c28f84e30cae 0x1c043c481551ce2) (w 0x1bcc1c08e690332 0x3fc74486f70e72 0x4141ef84990206 0x230c241848104f6)) (q (w 0x140c60c427b88c6 0x3fc379837b04f6 0xf7c24c88c30206 0x9ee23184810906) (w 0x2d9c5c98e5106a1 0xdec2828c189ca3 0x1bcc40884630932 0x230c08180ff04f6))) (q (q (w 0x118c240848307be 0xd24147882c84f7 0x3a560ac828e9ce3 0x645ac8e7103cd) (w 0x118c241827b002e 0x1014492427b8186 0xe1c4924e71954a 0x392c7418e8a9d2f)) (q (w 0x120424183df1856 0xf32741c27b08c6 0x15542ab86811a62 0x30e061882c9a63) (w 0x102439c85b91cd1 0x79c11089250e86 0x194c13981fd03c6 0x79c061828d051e)))) (q (q (q (w 0x4b41ef8019092e 0x12042418c2b1a3e 0x9ec741800100c2 0xdec1e640c388c6) (w 0x40c07f8c170de6 0x142474486fc84f7 0x3fc08184810906 0x118c4618d1f8932)) (q (w 0x38ba061c0c31cde 0x38a436186c509c6 0x8bc7384e2f8e02 0x20aa738caa51182) (w 0x1ba448c4e838186 0x20343708c429d17 0x1fec402880f0fea 0x251c15d88169887))) (q (q (w 0x3a6642086e10d1a 0x22d274dc5d11071 0x3a6c41845d18ba2 0xe3c2d886569d3b) (w 0x3a7e1e584e31ab2 0x394473f817b00e1 0x3a7c4d0851f070e 0x1ddc39a870f0f32)) (q (w 0x1dd43b9876f0e6e 0x1bcc1b080c50ed6 0x394624c803d07be 0x39fa750c7350f0d) (w 0x1d243c2872d0e76 0x1c140838e7e9d47 0xe041e687350e82 0xf52752c37b0762))))))))) (q (q (q (q (q (q (q (q (w 0xa8473f4ea78ac2 0x1a044d083b10702 0xa861e687410e6a 0x5c00c8df11b41) (w 0x2a9420282a106b6 0xa8c69b42a18a06 0x1d0473f4df18cae 0x3aa62d087870e5a)) (q (w 0x3141d883810cae 0xf448586f91ca2 0x41c7284eab8932 0x126401e83df0de6) (w 0xf7c75584e31d4a 0x118c4618499007a 0x71c74f8e969ca3 0x1d0c39c87470e8a))) (q (q (w 0x370460686c48e8b 0x2e4c3be87450662 0x78c1108b6704a6 0xd6c00b801903ce) (w 0xf41ef8e510006 0xa8446184630932 0x118c24c803d07be 0x39e448642a19186)) (q (w 0xe1c4d085051082 0x2c523a2c3df09f6 0x5ec345834b03da 0x1c432b8e9904b6) (w 0xe3c73f87890796 0x1dcc06284630e8a 0x1bcc083883f105a 0x1ddc39b875f007a)))) (q (q (q (w 0x1dd438787350ed6 0x7b641b83df06c2 0x3aa432b84e31d45 0x37c21a5ce85018a) (w 0x1a2e3c3873309c6 0x41c3828701079a 0xdec1d883810696 0xf41ef846303da)) (q (w 0xaec73b887283db 0x217c37088f88e8b 0x1d12430c86110c6 0x218442d4c0d8a0a) (w 0x2186381810a90b7 0x24441c38e690e7e 0x79c12e803d181a 0x195c3be87889223))) (q (q (w 0x30361e584e3071e 0x174645785d11109 0x97437088db1075 0x220c74d88b29be3) (w 0x39443468df09ca3 0x22822e8c25d0ba2 0x6dc2e8887b0b9a 0x78c12e885b1222)) (q (w 0xd6c00b801903ce 0x13ec46181ed0006 0xa84231849907be 0x89c0d081e083db) (w 0x2e4c1a6833903d2 0x1cd432b86850d3a 0x1dd43b9875f0b42 0xd841c380c50ed6))))) (q (q (q (q (w 0xf41ef89a10de6 0x249417a8e728ba3 0xbd4740475f8a06 0x1ebc38e874290b7) (w 0xe1c73487390e3b 0x884129825d0ebe 0x5c00c81e703c6 0xe041a5475f87be)) (q (w 0x1d7c2e8837b0762 0x140c01e83df08c6 0x6dc4c886f28ba3 0x2622488ce890702) (w 0x20ea4c8c35b06f6 0xff42028c911d3a 0x41c48889911b42 0x7b453c85030ba2))) (q (q (w 0x120424183df0542 0x230c2318499007a 0x39fa0f6ce830fee 0x1dac3ba87370e6a) (w 0x1c0434542a186c2 0x118c1ad89910e0a 0xf408389111d12 0x1c1471745d187be)) (q (w 0x24a432386ee8d17 0xc6c2b984fb1b06 0x142c406850d0fea 0x16041a38d728c8f) (w 0x92c49283fd080a 0x32cc3a34df196ce 0x37c61298df09967 0x42a717c2d90cad)))) (q (q (q (w 0x2e344d0871b0006 0x1afc48584051ca3 0xf41ef86470cfe 0xd2a323c6b909fa) (w 0xd6c1bd83b10ba2 0xf41ef8463117a 0x174633d86468697 0xf146d080571be5)) (q (w 0x1914320842307fa 0x360c40485e904ba 0x1744407868d192a 0x20343fa831b0ffe) (w 0x11ec33d87fb09aa 0xde41ef83550926 0x142c27e8573007a 0x118c24c834b0a1a))) (q (q (w 0xa946b944d59186 0x368400c840503c6 0x41c4888e890de6 0xf7c72845d1807a) (w 0x338c3ba464789fa 0x394a150c3610542 0x61c1508ce3802e 0x191c45f83fd0b02)) (q (w 0xd2c2e8803d1be2 0x118c24c83df09fa 0x32443a242a19186 0xf432383fd080a) (w 0x22ba2e8c50d0a16 0x22aa3a2c8850b9a 0x22b26b9c87f0b9a 0x35cc65488830b9a)))))) (q (q (q (q (q (w 0xff42028c910e8a 0x174408389111b42 0x13f401e83df09f6 0x173442e45d18a16) (w 0xc4884745917e 0x1d144d08da10c8e 0x135415085d110ae 0xf41ef8e830696)) (q (w 0x13f446184630932 0x118c240848303da 0xa864308b9283db 0x21ac40b86e1128d) (w 0x6443ee434b8d1a 0x202436f892889ab 0x1be22e8c68d0fea 0x118c24c8745807a))) (q (q (w 0x3a0c3fb485d9186 0x66417d828e90c3 0x79c1a18a0e9223 0x5c00c828d051e) (w 0x120c48883df0d16 0x101434383cc9253 0x79a6b9c6c50d86 0x1d346b94d8383fe)) (q (w 0x397a6f8c24b0686 0x1b0c3628687080a 0xe040e381e49be7 0x1dcc39d83610762) (w 0x37cc1998e290e8e 0x37c65b388f11be2 0x234c4c88335127d 0x41c48d81990de6)))) (q (q (q (w 0x230c24c803d04e2 0x118c240848307be 0x2d9249fc91b0336 0x6644694b65866a) (w 0x19fc35948d384e2 0x126401e8df09ca3 0x120424183df1186 0x39c26f8c28b08c6)) (q (w 0xa2c6f8850305f2 0x66c0cc885d04ea 0x120424183df0932 0x9d44944df188c6) (w 0xf46f88929851a 0x118c24088c30932 0x37c674181ed127e 0x394e45f88bd1341))) (q (q (w 0x1a2634482d50d85 0x794714822b0d89 0x1e0449283b1167e 0x1a2428484fd1b42) (w 0x10141bd8e589ce3 0x9d41458e531ce2 0xf40cd819910ba 0x13f424188c30932)) (q (w 0x24a423184810a12 0x118c24c803d0902 0x3a0c0f6893f1186 0x23e4437485d9be2) (w 0x243445148f990ea 0x22d441183151253 0x24fe1aa8aed0bea 0x37c601e819b0df1))))) (q (q (q (q (w 0x1d1400b82a103cd 0xf46f8828d04e6 0x118c24c84830543 0x1b8445147459186) (w 0xebc322893f116a 0x190449488b4927f 0x17d449f8c0d0b62 0xd5427d85ad0bd2)) (q (w 0x118c27186570b3e 0xbfc1778197107e 0xd82494c24b043e 0x1e6c3a4877106f6) (w 0x24fe1ef851f0f2a 0x1e0c3b7838106c1 0x138c49486570e8e 0x23c417882ff127e))) (q (q (w 0x24a60cc83df08c6 0x30361bd83811b45 0xdec60687811cf5 0xa34494828a9be3) (w 0x120c3a2800304ea 0x118c24c803d0902 0x217474181ed1186 0x24660c689188e8b)) (q (w 0x1d1a494c673056d 0x17ca729c255049a 0x140c3c24e5987c6 0x14e440c4e718a2a) (w 0xbe46f34e7390f6 0x398e1e38e629bcf 0xf7c4c887891cb5 0x118c13884810906)))) (q (q (q (w 0xf7c3794e5b8702 0x204273cc4810906 0x246a73dc83f0a72 0x396c73c4e818336) (w 0x3a16740870108c6 0x3a1274bc3e10d4d 0x7b4742c109020e 0x118c3a288c30932)) (q (w 0x33d667a847e8e8b 0x9d46f88e2f0515 0x37c62318c0d1322 0x118c27e85090906) (w 0x126401e8cf51d33 0x33d274dc4631186 0x118c24c8e9b0a16 0xd142d08d7899eb))) (q (q (w 0x16043b5877105e2 0xff420283610516 0x191c0018275117e 0x118c24c803d0542) (w 0x3a1428484fd1186 0x33d423184991186 0x1bcc7448dca8543 0x118c15084828b43)) (q (w 0x21743a284630902 0x142c24042a19d06 0x1d1423182a10c8f 0x24dc57a41ed83da) (w 0x1abc43785ff0ce6 0x228a150c68d11b6 0x2e4a3a2c6e10dbe 0xe0c6f8477184e6))))))) (q (q (q (q (q (q (w 0x33d636f883a90bb 0x13ec2a4883f0542 0x16843b8828c9af3 0x268400180010336) (w 0x35e424045a190ba 0x29bc5764d7988c6 0x32943748a6f85de 0x29bc4904dcb8bea)) (q (w 0x197c6f14a6f8bea 0xbbc13a86b5051a 0xd5427d8ccb0216 0xd41de83609be3) (w 0xf7c24b8df10002 0x37c42d0849c9be3 0x363c3c087150ede 0x372c454854f0aea))) (q (q (w 0x35e445d88b50bea 0x30ac27d83df06aa 0x168623184810906 0x26461ab83831321) (w 0x16860f68e830b41 0x20e248cc5391231 0x2d3636f882f169a 0xbf447887710699)) (q (w 0x1d64714879b0a3e 0x24441ef87718f02 0x20426bcc4810906 0x155c6bc4df1831a) (w 0x16840f685510aaa 0x1dc42ad45a188c6 0x1d5c32287a10aea 0x30ac48883df1612)))) (q (q (q (w 0x97472684810906 0x397c1f18e208ee3 0x16b401382149af3 0x393426f8d78804f) (w 0x7b42318770842b 0x19cc41745a18b42 0x664183828e8ee3 0x127408386f49af3)) (q (w 0xf7c28f893f0f2a 0x3a1608380c69c43 0x195c20485bf0f11 0x1e2c72d83cd035e) (w 0x39e438288d319a2 0x55c74280070e02 0x30ac66a8e8105ee 0x120c1ef82710516))) (q (q (w 0x246c0cc84630902 0x1e2e083849c85ef 0x363c4d086fb10ba 0xbdc710854f0aa2) (w 0x12042418c2b07be 0x118c1388cd51d02 0x369435e85be85ef 0x1aec54c485d836e)) (q (w 0x168417b81ec9533 0xf3472685f085ef 0x1bd4382824b0f6a 0xa3c0cd89110f6e) (w 0x2eba2d0c28b04ea 0x1e04492805d1726 0x92c37f4baf9342 0xec2f881e50f6a))))) (q (q (q (q (w 0x102424e8c91006a 0x16845d7840307fe 0x66c32782730d46 0xbfc488828f0516) (w 0x156c54d85be8b43 0x24943c187a10366 0x16825d7c7850eae 0x120c61584810a2a)) (q (w 0x1741dd45a188c6 0x97473e4cd18706 0x156a710c5150496 0x1e84710834d1c52) (w 0x137c28587810eae 0xce41a74e218a2a 0x7bc39487630312 0x1e0c3dc4e5b8e96))) (q (q (w 0x1e0e32b86a30be2 0xbde17b85a103d9 0x127456383b11cfd 0x16861b08705018a) (w 0xd843dcc7730e65 0xd401d83bd1a6e 0x420183ff093a 0x34dc01d849c9cfb)) (q (w 0x2684399838300ba 0x39f60008e7d0f02 0x20b441782bb0fed 0x195a73fc2f71d06) (w 0x18ac6854e9b8d76 0x22ac4c78e9d8cde 0x3a7e34686b311b6 0x1d1474f88db1145)))) (q (q (q (w 0x172445a47458d1a 0x39323a2c745115e 0x102454f874504ba 0x1d1669585490806) (w 0x2e4a585c1071615 0x79c129825d1cca 0x1f243828019002e 0x155c73e8781079a)) (q (w 0x1d141988dc11616 0x9e474d8b0a8e8b 0xe3c151849c9ccb 0x641ad801703c6) (w 0x1e2473286570e0a 0x78a732c55708c6 0x34bc3828019002e 0x30ac3a2882c9a5f))) (q (q (w 0x120424183df09f6 0x22ca3a2c83f08c6 0xe469b4e9b8b92 0x1bdc08481b5093a) (w 0x9743224d378e5e 0x378e2f48de29d3f 0x181c3298b5f0dad 0x3a8e0db8a9f0b7a)) (q (w 0x3a9629a852507a9 0x7b417b87451cfd 0x3aae13b86568e8b 0x3ab60ec869b0e89) (w 0x195a717c2771c5d 0x2e4c3c98351053e 0x1e246bd8d2f1c5e 0x14245c687811cfa)))))) (q (q (q (q (q (w 0x118c24084830aee 0x153c34d8e7f05ee 0x7640f6854b0aa2 0x34bc1e6429f9d5a) (w 0x2acc24084830a12 0x153c2a5829f036e 0x7b42318e7f1d5a 0x80458a429f83b2)) (q (w 0x2ace10281a08f27 0x18fc30f824d0c89 0x3aae3428eaa962b 0x34bc3bd81b71cc9) (w 0x34c473887811cfa 0x155c2aa82f708c6 0x145434081d903da 0x42c38e87129ccb))) (q (q (w 0x3ab615281e08e3b 0x1a74757cdb10e8d 0x1ca45c94eb185ea 0x1e0c1a786850312) (w 0xa8e15182a51d62 0x89c152c18906a1 0x6841b081e100d6 0x92c39a872b0ee6)) (q (w 0x3aa475887870f12 0x3aa634e86570606 0xef403581df0549 0x1ca43b183610672) (w 0x1d343a581ef0eea 0x31475485bf0366 0xffc204849d0df2 0xbd473e8d2b0806)))) (q (q (q (w 0x96c72d42a58606 0x1ac1b047638496 0x1ccc39487730312 0x396e0f081e50342) (w 0xd4c72d82271965 0x1e0c3428763069a 0x77c0c483528ec7 0x1dcc1b083bd00d6)) (q (w 0x17c43df87bd0e56 0x16e42df864b0d46 0x38dc0c441df8ec6 0x1d943b6872906c2) (w 0xd341a983390ec2 0x77c0f581e904a6 0x127464886f9018a 0x34ac20183ff0812))) (q (q (w 0x30c17b82a51cfa 0x285c0f68c2b0906 0x118c240851514f2 0x97438e41df83b2) (w 0x79c24e824b04a6 0xc00c80170ebe 0x120c73e8a79142e 0xbdc61584810a2a)) (q (w 0x118c0ec80c303da 0xbd41818bae854b 0x79c03581888e3b 0x1a8c129820506a6) (w 0x195c606871d1c42 0x1d04395876f0b42 0x34c43c289a10e6a 0xa940ef85570d02))))) (q (q (q (q (w 0x120c06182f71cfa 0x29e450b81ed1856 0x76423184810a2a 0xa96197874a83bf) (w 0x2e4c6bd83510606 0x1e240358eab0312 0x34dc3808d350e4e 0xbdc73e8a791cf2)) (q (w 0x12740838409153e 0x120c7328d2b0806 0x120428a8a171856 0x118c0ec81ed0186) (w 0x96c151418983be 0x79c0f1824b04a6 0x32440c48019002e 0xffc204849d153e))) (q (q (w 0x120c7328d2b0806 0x145453c8a171856 0x7b40ef84630902 0x3a6a061c1d90186) (w 0x6dc69988ad1a9e 0x34ba0c4c7810f92 0x2e340c484831cfa 0x152c47585750a12)) (q (w 0x39fc3a2854f0aa2 0x7b4231829f0186 0x3352061c1d905ee 0x30c415418984e2) (w 0x7b61aa87a883bf 0xa7e339893715c5 0x32f2151c5b31c5d 0x24c01842f796ae)))) (q (q (q (w 0x16ce32782888b43 0x1c7615d82b910c1 0x77a393c1870fe5 0x16d40e14729858a) (w 0xbc417d874a8e57 0x1d7e18288128e8b 0x1f6a3b1c5b30d49 0x181c36b47658302)) (q (w 0x17a46648cf88f07 0x16643578d8d0846 0x1e26370868d121a 0x20ea3d4c9391021) (w 0x62c3ee4939969a 0xafc4154a799022 0x2ebe18a88fe969b 0x6340c887d30fb5))) (q (q (w 0xb144154c0d82ea 0x3356737880c997b 0x187c1a782a3054d 0x1d3431f82770656) (w 0x1ad412882590bd2 0x1fd42e8831b123a 0x33543468e6f0ffa 0x143428584fb08c6)) (q (w 0x1f245c685770aea 0x142426f854f0f02 0x1c740618cbd11d6 0x1fdc4eb882e8547) (w 0x145426f8d2b0806 0x120a2e8c83f11d6 0x100c72f8cbd87be 0x118c0aa8c4313ae)))))))) (q (q (q (q (q (q (q (w 0x1a6c15188eb09be 0x100c4eb87f69887 0x310c40885171a56 0x174447584df105e) (w 0xd3a151c7290546 0x1c7415145d185ea 0x142c28a8d2a8547 0x275c20188eb09be)) (q (w 0xa8e151882c93af 0x22825d7c6e1175d 0x38747424c438b9e 0x120c00c86fb1616) (w 0x118c0c48271051a 0x39bc3fb4cd58e4a 0x33544174cf9906e 0x153c5c685090f0a))) (q (q (w 0xa8c47584df0a1a 0x34d60618b4c9a5f 0x33e641b8cf91a5e 0x32f626f8cbd1a55) (w 0x398c3cf8cd50f31 0x1e7e23184df197a 0x1a8c37a82051401 0xa2c147864f0032)) (q (w 0x30c08180ff128a 0x100c17f8a1f0fee 0x15cc15184df1a56 0x287e475851519f2) (w 0x1cdc37f81c50461 0x16e41a4834505f6 0x102c204879504e6 0xa343b4828f0806)))) (q (q (q (w 0x472f851f0262 0x39841ef80170032 0x118c50f87f70906 0xa8c47584df0186) (w 0x201a0e2ccf90ae6 0x93c505440b8b9e 0x56c10187b30122 0x1bec388871f028a)) (q (w 0x5dc6ae828f0032 0x127408180ff05fa 0x1fdc2418d2b0806 0x33e42b984df08c6) (w 0x23ac0e285170546 0x21b42e688648123 0x194c01a85b9077a 0x1274241828b1996))) (q (q (w 0x34ac20183ff0812 0x49c2b984df08c6 0x23ac28a8cf90122 0xf520a2c2a305fe) (w 0x389465e41c598fa 0x1eec72c863e8407 0x8543cd840904b2 0xf7c47c851f1cbe)) (q (w 0x147e43984df09f6 0xe045d78e9d10d9 0x108c432851f076e 0x1b842cb859909a2) (w 0x13ec2a4814510e6 0x33e40488df10ae6 0x34d4048414591d6 0x24e20a2c811028a))))) (q (q (q (q (w 0x2bd42dc83290fa6 0x19cc37084030812 0x20bc41f8d2b09aa 0x194c0ba85730a92) (w 0x24467c84df11e2 0x51428b85190546 0x1e2447c451791d6 0x77c15f88730dc2)) (q (w 0x5140aa85190a2e 0x23ac27d85490122 0x24667c82a3050a 0x246c24180190de5) (w 0xc245004145875a 0xd6c665891b0dea 0x41c0a288310406 0x30c6958403093a))) (q (q (w 0x118c0c4857309be 0xa8c04889d70a2a 0x195a0a2ccf911d6 0x5143cf42038e56) (w 0x24467c857311d6 0x3a1450141458546 0x120c00c8157060e 0x9c40a2891b0516)) (q (w 0x118c15180910312 0x24642088eb0186 0x120a0a2c2b90ff9 0x55e2318c171d1a) (w 0x51643081450ff5 0x55c2c083fd1719 0x12640a2818502af 0x24423188eb1186)))) (q (q (q (w 0x3a642ef87fe828b 0x126401e886111d6 0x51450b88c308c6 0x55c24041458122) (w 0x230c24c8145030a 0x1fda0a2c09108c6 0x2440a281579a1a 0x288420e856c828b)) (q (w 0x6473c42a395ea 0x145e48d8483060f 0x20b228fc50b1d31 0x1bce415856d858a) (w 0x20fa388c0c3028a 0x1cae475871f8a16 0x20ea3c4c1871395 0xafc432479f9952))) (q (q (w 0x230c01e851f0bbe 0x23ac38884630932 0x51604881df028a 0x147c0a281070a2d) (w 0x118c24c88c3007a 0x51604888eb0e22 0x1fd228bc98f0d65 0x1a0c273451f933a)) (q (w 0x1c4638e882e89cf 0x1c760488157105a 0x1f4e37086e51165 0x1c7641687290e39) (w 0x141423189910905 0x5160a288368e53 0x9d400c89911cf1 0x118c145828f0906)))))) (q (q (q (q (q (w 0x1fee01e82ff1cce 0x23e624183070519 0x24e62b385611359 0x6b40e485bb1071) (w 0x24dc5ff82b70c0e 0x17fc329826f0ce6 0x173c41c41c991f2 0x23a40e488f98702)) (q (w 0x3ec430883f0dc2 0x13ec24c87fb007a 0x230c07f84630902 0x1c740a287f7105e) (w 0x51604881570122 0xa3a0e4c45507a9 0xafc4174307860e 0x5160a281df1397))) (q (q (w 0xa2c00c82fb1405 0x51413881071236 0x230c24c803d0906 0x24406184630e3a) (w 0x143441440919082 0x1c763068642828b 0x275e197825106a1 0x70a500c2611415)) (q (w 0xcdc1014a03844e 0x80e15482ab0d76 0x11fc39482590429 0x34c41ae838f0c36) (w 0x1bdc3a1877d0f96 0x1ce439f87410eae 0x8ac13b803f0386 0x237c15482ad0b6e)))) (q (q (q (w 0x120a394c463093a 0xd6c6cb4a1786b6 0x1bdc1ae8482943f 0x8ac0e187390eae) (w 0x36ec34384050b6e 0xcc448581070d8a 0x118c24c803d0186 0x1ca21aec0911186)) (q (w 0x155c2aa85510186 0x1ca604883311616 0x1fda65ec9f50535 0x1c443948cd5820a) (w 0x33e630886c08e53 0x77e0ef82c50e51 0xe1c54386871cbd 0x77c1ae87108e53))) (q (q (w 0x118c68f41df905a 0x1c46102828886bb 0x38a436086390699 0x1a0417f86a314b2) (w 0x1b046c8834c9a1b 0x34be22485989a3f 0x2cf41a64d358dd2 0x81400c819e9a6f)) (q (w 0x365e17f86a3051e 0x365a6f8c6110c81 0x34c439a81df0186 0x34c649d80910d02) (w 0x5c00c8e950261 0xf340ef8e8f182e 0x2442ab855507be 0x15441ef8e5f0fee))))) (q (q (q (q (w 0x24ec04885570aaa 0x20ac4758d311396 0x1cc46cb4d318186 0x101424186811ce2) (w 0x12042318499154a 0x77c04880c308c6 0x9d47574d979a62 0x1a1c66586f905f6)) (q (w 0x118c6f9893f0666 0xd6c5b3803d07be 0xbf46654e1d8702 0x305c5c78d589c43) (w 0x37cc70e893f0666 0x24fe1c0835b07be 0xf7c282827b1c41 0x191213dc35b007a))) (q (q (w 0xd141a3828f040a 0x24fc07f81310d16 0xec413d8df31c3a 0x2441ad83af1b16) (w 0x118c24c803d07be 0x9ee0ef8d311186 0x4c400c8345051d 0x118c07f8e891cf2)) (q (w 0x1fdc345c03d07be 0x24fe2b983df1be6 0x23c4710868b141d 0x398c1c74b8f807a) (w 0x9ec5c7893e9c3b 0x12642b981df0122 0x365c69888c308c6 0xa3249fc2bf1276)))) (q (q (q (w 0x389617d8275033e 0x2e3466586f90e6a 0xf40ef80c304f6 0x2446c5835b1186) (w 0x9ee69884630932 0x38be7148a9b0d89 0x1e0471782fb1995 0x38be01e838707be)) (q (w 0x310c27e8c190815 0x118c24c8d8b0702 0x37ca205c3df06b6 0x1a2e1ef88050d16) (w 0x160436283451995 0x38bc6d083fd080a 0x1a2c27e835d1887 0xf41ef8b67171e))) (q (q (w 0x365c46184630932 0x24fc15f81df0816 0x20bc0488d311276 0xf7c5b38c4286bb) (w 0x23aa205c03d09fa 0x9ec241435d86ba 0x126474181df0ff6 0x34c41ae88c308c6)) (q (w 0x1df43ce8e1c84f7 0xbec4278e290e52 0x204c0c68ccb1d16 0x120c1ef8e211be6) (w 0x77c04887fb10a6 0x126401e88611d06 0x15cc69888c308c6 0x30c13d884509f6))))))) (q (q (q (q (q (q (w 0x9ee231848106ba 0xa2c345c201033d 0x9d439a8729851a 0x362c1ad8991171a) (w 0x24ec20584fd08c6 0x230c24c8e830122 0x118c13d884b1a62 0x1204061835d03be)) (q (w 0x1d0454c427b88c6 0x125c1c082030552 0xeda1aec27108c6 0x287c1e6840b87b6) (w 0x127450b81070e0a 0x118c0c480c306ba 0x155c2aa81df04f6 0x16d41c7435d8122))) (q (q (w 0x1cfc35d877d0cae 0x125c10182ab0552 0x644c442038aae 0x41c241828d07be) (w 0x155c1ae8203093a 0x62413880c30aaa 0x9ec0ef809108c6 0x1d1c19b8d728187)) (q (w 0x6410087050df6 0xf7c665828d0d12 0x268c46181070906 0x62413881270186) (w 0x9ec0ef809108c6 0x24406181568123 0x246231848104f6 0xf12061c2b91059)))) (q (q (q (w 0x397a0abc44f06d2 0x24441e418987be 0x80e2a48ad283bf 0x23fa13dca1f0905) (w 0x1544461435d8dba 0x1a260c389e48b6b 0x1aee374845b0b39 0x7da3fdc6091541)) (q (w 0x5dc09548618bfe 0x23fe2a888c09187 0x1a0c49fc5eb1b51 0x27960828a249323) (w 0x1b022dac1050b69 0x10043204a998456 0xc5c14d4ad38c8a 0x310e1218314971f))) (q (q (w 0x332e1c385570931 0x34c6314866f1a15 0x362e1f984e90a85 0x34da6cbc39707a9) (w 0x279c5f64d378666 0x37c26d4c2ff1b43 0x16c0964df184a2 0x38762318ac69be7)) (q (w 0x284a710c0191289 0x183c4924a138702 0x145428189249c5f 0x188c2fb86489c6f) (w 0x396e229859c8bef 0x2352730c8cb105d 0x36764658d9d068a 0x2a1a732c1bf1315))))) (q (q (q (q (w 0x120c50f85550d0e 0x332c5638109020e 0x10ec3214ccb88c6 0x39e64d686b49cdf) (w 0x62624181890901 0x262a73ec41507a9 0xa924c5c32b065e 0x14e45d742a58656)) (q (w 0x39fe02f8130975f 0x2512741c45307a9 0x541474307860e 0x3a2e1988c0a9d0b) (w 0x397a746c2c310d9 0x134c2cd4e5f885e 0x284e50988389d1f 0x1ca24d1c3811345))) (q (q (w 0xd243224e998ca6 0x77e2ee81de9d37 0x234a6dfcdbf0385 0x217424c48d38336) (w 0x1b4c20e8af490bb 0x3fc50f4af58d1a 0x5d42cd4e9d8206 0x3aae6bc87b69d53)) (q (w 0x241a728ce510d7d 0x17f44834d8b9b16 0x3ac63258a869d5f 0x1a2e48d868b1195) (w 0x2ffa759c5fb03ed 0x3ad618a831d0c4a 0x207a75bc4fb11d5 0x175441e4eb982ee)))) (q (q (q (w 0x1a3c29686b49d77 0x3af629c890c8a5b 0x288275fc9110f6d 0x8dc1364ec18c62) (w 0x1602761c0bf016e 0x604098442b8856 0x1c043a24ec580ce 0x38be3088e2e9d8f)) (q (w 0x20c2430c69110c1 0x15043574ec98bb6 0x3a9c2cb4ecb8bfa 0xcc46d24ecd99fe) (w 0x3b4619987b69d9f 0x2c22769c331105d 0x6145b94ed587ba 0x3b663038c909daf))) (q (q (w 0x172c4d1c9a31071 0x3b6676c8d3e9db7 0x3b6276ec05d143d 0x10d42a48a6b0cd6) (w 0x3b664158edb1076 0x1b476dc1770261 0x3b860c780bc9dbf 0x134e269818d0b39)) (q (w 0x1ada771ceb71991 0x218618a86b310c2 0x34fc60e82431dc5 0x22841c084990a92) (w 0x3b8e231866b0d1a 0x34fc60e8243175d 0x19ac77189a30a92 0xf4c2a18cc89dc7)))))) (q (q (q (q (q (w 0x30746318243079e 0xe0424c85491a7e 0x1a34231847b1142 0x2bd47604d3f8cd6) (w 0x3b9616f831e9d83 0x3adc346890d1ac2 0x34fc4d18549183a 0x2bd47534c1d9dc6)) (q (w 0x172c60e88409a7f 0x172c5094c1d9db2 0x358660e8a13906e 0x3a9e4118edf1011) (w 0x3ade38087451d7d 0x155c2aa84630311 0x5542b9869b1346 0x201c17e8a749347))) (q (q (w 0x3a741dd4ebf9042 0x3a761c0806d1c3a 0x1fda76cc2130b59 0x22f42ab85551d3a) (w 0x118c753825d1d7e 0x21bc1c0885c9d3b 0x3a3242ec4631156 0x20ba746c82118ce)) (q (w 0xb0c42e8e8d1996 0x35842e589a31d3a 0x35d242ec82b183a 0x172c41c49a384ba) (w 0x1b9c5098a1c983b 0x9443a2485d90ba 0x3b2442e882c9427 0x182c6eb485d9d76)))) (q (q (q (w 0x114404b83f8943b 0xd9e2fe83670a82 0xa22665c18706a5 0x38c5024d618332) (w 0x34fe69f86d4940b 0x7926ebc4f302a5 0x1d40074e9d80ba 0x355e25e8d5680eb)) (q (w 0x295a696c5691a59 0x12d46de4a578976 0x2e163708b849b7b 0x2462692c6e51a49) (w 0x19cc6ca49198dd2 0x3a9e36f8eb49b2b 0x305268dc1bb1a35 0xe47444c1587fe))) (q (q (w 0x364e1858d929d13 0x204275ac17f06a5 0xb243fb4ebf8a1a 0x345415e882e8593) (w 0x10bc0328988857b 0x3b5676a86429313 0x20ea15ec2bd0591 0xaf441542c984ba)) (q (w 0x120a15ec85d1d92 0x77c15e485d9342 0x1adc3488eb283bf 0x32a215ec3150d66) (w 0x2e165c289a19d4a 0x1a60c080690261 0x3ace32c8663056d 0x19020efc1df1079))))) (q (q (q (q (w 0x1f1430d4ee38412 0xedc4c483ba8f8b 0x3b9e4ed861e9313 0x1fd2774c19b0519) (w 0x2fea775c17f030a 0x6dc1554eed82fe 0x3bc6040813c9ddf 0x363476082df067d)) (q (w 0x964128874c85bf 0x3bd676587c69de7 0x279a0efc09103bd 0x279e35f86c5068a) (w 0x26521e0c3c113b1 0x3fc28481311d12 0x61449d812b0afe 0x7da49dc55108c6))) (q (q (w 0xa2a4ecc98f163e 0x9d41464b1f85e2 0x3bde71483509d13 0x138424c4ef985f6) (w 0x13863be878119ae 0x20f266bca131df1 0x1f344744ef98b96 0x11a44ca47cd8d1a)) (q (w 0x18c21283b31832 0x3be433d82d29df7 0x3bfe68185809dfb 0x39d2780c1cf03ed) (w 0x22a273ac5e90c6e 0xd42781c6e90dbe 0x38a4509c34f1426 0x3c1e1998cf89e0b)))) (q (q (q (w 0x2062734c19b1cd1 0x66c3804f098b9a 0x17f41b885ac9e17 0x3c3e2128c189e1b) (w 0x5dc4618dcd069d 0x3c4612c8e289b9b 0xbcc1808e1906a1 0x5dc15b8dcd0652)) (q (w 0x1d2a70cc8c301f6 0xd4a789c2f30602 0x31a788c34f1e22 0x173c77e4f1584ea) (w 0x3c440f487449dfb 0x10a42704f059e0a 0x328a78bc5511e0a 0xd4a651c2ef0692))) (q (q (w 0x3c6617d828f03f6 0x424155803f093d 0x3c7603286fa9e37 0x285278fc41107a9) (w 0x197c331867f1756 0x20aa50ac67f16f6 0x37ec4184b7b95aa 0x30da5d5c4231056)) (q (w 0x73c4304c37831e 0x3c8e0c2834e9e43 0x3bda792c68f19f5 0x3bde788825d0602) (w 0xf52538c22f14e1 0x3a9c4994f119292 0x3ca631489529e4f 0x2da795c2e1063d)))))))))) (q (q (q (q (q (w 0x126a796c0290046 0x383a797c55508d2 0x10bc32286430bde 0x36ca707c7851ca6) (w 0x19541444db388d6 0x127c01d89b89e63 0x265a799c38300ba 0x3a7a79ac337035e)) (q (w 0x1abc2ce85e90846 0x2444768834c9e6f 0x8bc5828eaa9da3 0x20ac12e8c91069a) (w 0x36c2a485950846 0xbf4265853101d6 0xc9c3a14b0582ea 0x66c0ce871310aa))) (q (q (w 0x12641c186f90216 0xa740938b0511c2 0x9cc32a864f051e 0x67617e828b04ea) (w 0xca4007894f16ed 0xa2c137819d069e 0xbf407580db0cee 0x193c69b419d857e)) (q (w 0x3c019828b1d56 0xafc0ce88b5109e 0x3ac06d881105fa 0x193c783419d81ce) (w 0xafc425828b1d56 0x228c00782fd0066 0x20aa193c81f1152 0xca41a6883b04ba)))) (q (q (q (w 0x3c08b81d3056e 0xbf433b828b04de 0x67478482bf160b 0x36c07580e7064e) (w 0x10742ca40db9dfa 0xefc2e3842312a6 0x74c09e8057008e 0x12441aa8677022e)) (q (w 0xa40ae419d8996 0x19940ce800e864f 0x11c4408818d064e 0x132c248848b08e6) (w 0x2dec5054b778a62 0x25425bdc1750322 0x11c42488b7b033a 0x132c3328473057e))) (q (q (w 0x14c4265848b16ee 0x67606d8efd106e 0x171c02a841f07a9 0x1f41ce836503a6) (w 0xe7633b8819001e 0x74c2e3862d0629 0x11c2d289531a86 0x63409e800f0cee)) (q (w 0x19943308c03073a 0xe7656c847108e6 0x366c011893d1031 0xe766018531073a) (w 0x45c0078d9b1061 0x11cc298839d022f 0x77c0ce890115b2 0x2c121cec0db1dfa))))) (q (q (q (w 0x2dec09e495188e6 0x45c15f89510046 0x11cc60185311dfa 0x107c02a411795b2) (w 0x36c08b839c80ab 0x3bf40ef819d1202 0x1542e340db906e 0x36c41640558746)) (q (w 0x45e633882e81b7 0xe76073819d9022 0x28043d449019dfa 0x25460ba883b09aa) (w 0x72c03d805512a5 0x19746018375001e 0x2b6423884730cca 0xb3c4808efd0996))) (q (q (w 0x49203dc82d01b6 0xe7456c84730926 0x39f2092cefd0996 0x25442ca41cb87ca) (w 0x171c0e5849b0a92 0x11c40928051009e 0x300c32e84610cca 0x14c406d839d15b2)) (w 0x1ec07d8efd0996 0x4f905a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(14,544758906216522944908151144581),(19,8707881124070914588813),(21,810742502202318997),(23,108312969494662),(27,10846928735012546469897),(39,42208120929891606395447815998964236375),(42,609136323133350497794323972231),(52,4899151889),(58,689131017068421252),(65,7969916788280344584325),(70,900812294652559497),(71,1148557009912176828),(72,8120885333),(77,108313439240333),(97,12282306612),(101,102265387180181),(114,689132662241525788),(139,12214247453),(162,9371648620262064889941),(171,68010047270111171421732997),(174,66498963579883003948712076),(179,66800826099900788803485832),(184,66498963705999737574629509),(196,37480242588286357860892700),(206,12215091253),(226,77077323026173159754268826),(228,1013429776953229457),(234,105014636109975),(239,16979255381),(246,8338666980381257408572),(247,220455974060076),(257,9408965512751395758175),(263,905307647540011140),(266,37480869804611960045961244),(276,30239925592079),(281,1035925232349929606),(282,77380144857966262831538351),(285,1148557009979580604),(299,32988368936977),(317,27203967257159742351622150),(335,9445881516150320717996),(336,77380661434346625332805686),(337,633902378470275643323539177662),(338,222105577119788),(346,105015844151461),(350,9445872508950931685533),(356,16106528809),(363,33539064520742),(367,42540468506038256780661738482194350236),(372,1108009767241474203),(373,9445881518899099820187),(379,88859848212345678522023959),(387,25692699257131120405397510),(394,139100905914525),(400,1135011022027194523),(401,138551150149788),(403,544759511011474145549174849669),(416,17047216301),(421,77078355872688551347273756),(430,1148557009912299708),(435,1139523419156750481),(458,1040445326731427912),(464,8302007728900203028615),(480,954878033323925636),(486,224306412503116),(515,38387453479846891496267846),(517,418877101442646084),(518,968384434159108228),(519,572019280922140745),(533,436900846203306001),(537,563003284902903825),(555,77380144799411771899830473),(566,14757823148216879308818),(597,999917878962077846),(600,1013428127551529110),(617,77380439947315850935247001),(618,123705863905296),(624,67294236325151776657194310137004228614),(627,4612109407376003186714),(651,9445872513898734067886),(655,6678405983748827086872),(662,1139540462795194525),(686,12913288357382778961998),(694,11342651444),(720,59243416400319521383055493),(729,67623992074276),(730,4685909891720541560857),(744,68723637968928),(763,77380661380295732351074477),(803,68725986992210),(836,53332488560657),(837,1315081331319046148),(843,9076816018191838306482),(853,138004615635100),(861,76473450434699700238286993),(867,1157563659545428159),(875,1153061708313116862),(876,13825794191),(889,10268082216),(890,213856219611140),(891,216055242866692),(892,1992356458997280194564),(893,218254266122244),(894,6509764616),(895,213858904293420),(896,222652312633348),(897,3318039),(898,224851335888900),(899,7748447747163028619411),(900,21761550277852453192908804),(902,145689183371308),(903,3350793),(904,490925348289396781),(906,3252503),(908,9371635122109512581172),(909,3350807),(910,508963388110798895),(911,138544975421525),(913,3318043),(914,3350811),(915,1143993478645817377),(916,1315080231606091780),(917,138544975372373),(919,3219749),(920,3252517),(922,3350821),(923,3186983),(925,3252519),(926,3285287),(928,3350823),(929,216057927548972),(930,222105442885678),(931,217707194990636),(932,213861052039244),(933,222105241501740),(934,224854020571180),(936,2271751207637107473949635981131780),(938,2271852728392916064217720206721040),(939,216060075294796),(940,220458121805900),(941,37478951172067865758367772),(942,3350845),(943,756690507694317608),(945,563000534983155748),(946,702640708921819161),(947,3350847),(948,6644211748),(950,3219781),(951,3252549),(952,17114783798),(953,3318085),(955,3187015),(957,3252551),(958,3318087),(960,222657145061452),(961,1153061707239112815),(962,217709342736460),(963,27381252195),(964,62128917299217),(965,391858252256043027),(966,33853465129440271045066768),(968,3318097),(969,5963280981679716535897700746731526),(971,3219805),(974,3318109),(975,140204712886384),(979,3318111),(980,88520954478620),(982,3187055),(983,3219821),(984,138548934582325),(985,2213848004917117108228),(987,2213848004917117394950),(988,2662693),(989,3285357),(992,1148541615004664012),(994,12064675088394053337134),(995,140202833862860),(998,1153061709319733421),(999,8486403092793753395252),(1000,14647138180724011745284),(1001,1157565307067269232),(1002,9408924968811891458255),(1003,544757998046121431976292982854),(1021,572024780225306694),(1034,9335025395928627650713),(1068,121510330744989),(1069,8389492795),(1070,27203967257159742553391108),(1072,1153060607593136285),(1118,463922444504809545),(1119,463924093772251215),(1120,69827377741886),(1121,1946361878),(1122,563009333223923780),(1123,69825297276990),(1124,110511187443849),(1125,4026982453),(1126,9408812373322977894598),(1127,463909248217432086),(1128,463922444504735766),(1129,314454301432251563378183651334),(1130,47832447057945),(1131,572024230469492798),(1132,1153061708313116883),(1133,1153060609606951132),(1134,1153060609002791125),(1135,572017629976780822),(1136,51682885394454),(1137,959353042293014660),(1138,77380587570808037050065044),(1139,34088551882774),(1140,1153061709319864540),(1141,6174728277),(1142,9408839395470833500310),(1143,968391031363379333),(1144,3557179421),(1145,5570469917),(1146,1148557009912430812),(1147,8302025742199402438809),(1148,92914571616327),(1149,77379369779402714337116200),(1150,192970331111500),(1151,572025878663061566),(1153,1040449724912705683),(1154,990910129817165977),(1155,1153061709319864508),(1156,1013428127148482695),(1157,69827176415287),(1158,1148557008301686972),(1159,9334908288592877338778),(1160,3557138473),(1161,86321931657268),(1162,3172948079714691497988),(1163,8117540287063462060180),(1164,9335137992515777699993),(1165,3691421732),(1166,626473224678613065226743316512),(1167,96113661366432238636785710),(1168,1153060609002799292),(1169,8855126288044705611828),(1170,3320765255823988736044),(1171,117110136283270),(1172,9408695262138332397718),(1173,12818186272),(1174,15089679859869974413318),(1175,7969952822025031950489),(1176,9445872508950931939516),(1177,9445872508949925167261),(1178,7969952819276588228755),(1179,140200551833772),(1180,1148557009107034335),(1181,572010484829167641),(1182,68010047053911997807755400),(1183,37783101318059662709833774),(1184,1139534415481462938),(1185,139103053660317),(1186,46733808074805),(1187,9445872513899069612189),(1188,9224371956933029240979),(1189,572010484828921878),(1190,118207768879236),(1191,100615582834820),(1192,8855450553817697615925),(1193,119861063303365),(1194,130306960736462),(1195,9076816019291618558130),(1196,7969952819276588228756),(1197,972894631594893460),(1198,959350843269759108),(1199,117108257235078),(1200,64987179116064012466552977),(1201,62126568054816),(1202,572019278774345760),(1203,10805018672),(1204,972894631594500229),(1205,69827377725500),(1206,69822679744544),(1207,1139529467276443853),(1208,8117549295912521187534),(1209,69822679760934),(1210,86321931657350),(1211,69827377725493),(1212,5570527285),(1213,83023128215684),(1214,201766424133708),(1215,33854018585810625662386222),(1216,572010484828921881),(1217,4685936918815998140457),(1218,9445881522749001547998),(1219,900803498021822473),(1220,2292135137996457148764911801876486),(1221,2324537475457372700676),(1222,3320792278522472734724),(1223,139100905971886),(1224,37783470270965980770811950),(1225,4132561606655657492524),(1226,572010484829143110),(1227,34088551882790),(1228,62871706505693199774892168),(1229,968391031027835033),(1230,99516339626118),(1231,436900846605959197),(1232,1148557009375469774),(1233,508967237542551593),(1234,69827377856604),(1235,69822679785510),(1236,9335160511064878760114),(1237,53332018872349),(1238,139104127500494),(1239,8389361717),(1240,508960090381426720),(1241,140204578291884),(1242,68723033899040),(1243,563003283292422169),(1244,62125158744072),(1245,508960089106333704),(1246,4169401049959085973529),(1247,100061396803607),(1248,30240126844950),(1249,68727664943149),(1250,508960090515644448),(1251,38388007008284184792236081),(1252,83015275585544),(1253,11342651446),(1254,130300517498972),(1255,8389058613),(1256,16711606324),(1257,103912238432348),(1258,391858252256043033),(1259,62126098341920),(1260,9445872497403442348204),(1261,201764276387884),(1262,10133700633),(1263,563017029805252677),(1264,436900845800595473),(1265,4132561614353581309996),(1266,53332152868889),(1267,572017632124248097),(1268,68725986992181),(1269,508960089106333764),(1270,495452588020785190),(1271,68726725247061),(1272,328801260268757017),(1273,10804731912),(1274,103915996954781),(1275,68725651431484),(1276,563000536661000252),(1277,53332018757661),(1278,851279296895164548),(1279,46733808017444),(1281,10847144917140509089798),(1282,66497856775238581711151237),(1283,1139548159443697837),(1284,756683907134595081),(1285,29140279623709),(1286,13221142610),(1287,69825297104947),(1288,436895898602676292),(1289,1819516376025833504),(1290,75868618400830034323161175),(1291,46734747705349),(1292,122602056810528),(1293,247715573369208839),(1294,34156250045217882449068076),(1295,27203967239142594794635270),(1296,9445881522749001547966),(1297,117651435364375),(1298,6509764630),(1299,6715317457704702353462),(1300,38387896282777701094899756),(1301,40134322102277),(1302,139103053717710),(1303,572010484829126688),(1304,99516876472454),(1305,391851654179504153),(1306,47833453846550),(1307,7674552683927042113669),(1308,68725651243059),(1309,68725651243061),(1310,12214837301),(1311,16912924725),(1312,68723033915421),(1313,68723168157725),(1314,572010485164728400),(1315,131954817900625),(1316,990910679572783237),(1317,1013430876733325513),(1318,9371909852130196578344),(1319,9224480046622218576019),(1320,9261305965378909757502),(1321,1135039063399170237),(1322,33854018585804027250196524),(1323,999917329071923353),(1324,563017031214342189),(1325,4649007398023202455628),(1326,631423777755100320911433457798),(1327,9664471073),(1328,32988100558865),(1329,16711360566),(1330,131947905556553),(1331,508960090515800137),(1332,16711360564),(1333,139644487065687),(1334,9445746397715198877729),(1335,9445872508950931865653),(1336,1067415238322028591),(1337,972895731307806868),(1338,32988570296345),(1339,68722698199065),(1340,88520953921552),(1341,328789163828887577),(1342,60480052420678),(1343,495452589698629654),(1344,572019281995890736),(1345,508946894765039624),(1346,68725181661213),(1347,572024230469492830),(1348,1144046259566682280),(1349,117657945956485),(1350,77077544414117043620905126),(1351,1135012122142802076),(1352,74357239914028594649227462),(1353,9076811514592278274246),(1354,972895730301067411),(1355,118209782145156),(1356,572024227046481959),(1357,38387490413869084560539692),(1358,463922444504735782),(1359,495452588557656105),(1360,67627347927110),(1361,139654687866952),(1362,69827377872990),(1363,77380144799411771631329440),(1364,77380144799408473029337248),(1365,77379554476576516559077533),(1366,972894631594598548),(1367,9076870067985173766183),(1368,9076838540034976899143),(1369,1315111018065862660),(1370,9076811516241478590614),(1371,508960090381426713),(1372,572025879736934494),(1373,7047444454062500708488),(1374,77380587521266241387331744),(1375,1067447680156934276),(1376,9408852906269715513494),(1377,1017921279804940452),(1378,360328106927792145),(1379,463918595878494230),(1380,68009493737162027396350088),(1381,495452589698654246),(1382,109407715909714),(1383,9408852906269715611798),(1384,572019282331623472),(1385,62129655373872),(1386,131951059410985),(1387,6494006103054195196039),(1388,9335065929974743187604),(1389,1153060609606779077),(1390,69827377872958),(1391,1134992877668343840),(1392,1135007172124975158),(1393,77380661402831873436532908),(1394,1135033560404377661),(1395,1135017067729715261),(1396,309519165997544756919897989124),(1397,138004548583588),(1398,9445872506202152796324),(1399,3136320334185749331972),(1400,508960089106317320),(1401,31131979875570177766735876),(1402,9445881522749001294014),(1403,1787959290313760772),(1404,69825498669118),(1405,1837530776884428881),(1406,9261373529272213880982),(1407,19042611016973841802141704),(1408,9445881521099733065823),(1409,62126433837088),(1411,3173083187703512612868),(1412,4575283472122610548780),(1413,47832917008403),(1414,34088551653395),(1415,53332421550148),(1416,572010485097168925),(1417,572010485097603104),(1418,906210194089666827543739220009),(1419,633902378470248625024578281678),(1420,1148540514956067020),(1421,539798683504857145109157920908),(1422,391851654649405465),(1423,3959857202),(1424,463924642386993193),(1425,65289669037080275546341511),(1426,9335025395928627847325),(1427,68725181653069),(1428,9408812373322977894601),(1429,69822679752751),(1430,247725470047715335),(1431,14831755346),(1432,572019281996038214),(1433,508960090381459488),(1434,328785314934104086),(1435,563003285440167968),(1436,68725651243067),(1437,9408965508355497582782),(1438,69827176046639),(1439,69825296998447),(1440,74960337607122626161082516),(1441,167679415926828),(1442,33853243727977340482420752),(1443,1040453574143418569),(1444,9076798001594171465878),(1445,9408979023553701462238),(1446,12282175528),(1447,9408979020803647135934),(1448,463909248687333417),(1449,68725651120160),(1450,8389361723),(1451,56631425687559),(1452,22542136057861),(1453,463924644064911433),(1454,463924644199129120),(1455,105007051849766),(1456,12396716470724299653136),(1457,1153060607123431581),(1458,69825297080375),(1459,8523595835),(1460,990910129817288852),(1461,12684083232),(1462,360328107062009881),(1463,572024229395554336),(1464,69827377455136),(1465,40134926139417),(1466,247720521641435143),(1468,8117535783463230546077),(1469,72543850968404178132967453),(1470,972895727079120967),(1471,572024229395554366),(1472,69826370846779),(1473,139103053717532),(1474,1148557009711145185),(1475,9408979020803646873781),(1476,1148557009375428796),(1477,9076653868811559428119),(1478,1837521980522930254),(1479,6678523090535292575892),(1480,68725651497020),(1481,222105241526313),(1482,69822209974304),(1483,1148557009375109293),(1484,4648863265240792809516),(1485,9408947493957323702462),(1486,7969961829224622252167),(1487,9076798001594171441302),(1488,38386863166017186210103340),(1489,50583642480708),(1490,9335115471767049961629),(1491,139105066926284),(1492,116004651442244),(1493,941362284558057497),(1494,999917878961037335),(1495,1148557008301310109),(1496,68727664812061),(1497,1824027674583752780),(1498,1783495277937418316),(1499,1121517267924459668),(1500,65289669010057028514799751),(1501,563003286044188704),(1502,68725987065885),(1503,9076798001593969074199),(1504,9297978721614351212598),(1505,981902929958609095),(1506,68722698330144),(1507,8523395679932774949014),(1508,7969952822025031950483),(1509,1080995317645164735),(1510,1144052860663341242),(1511,8191327264457543311495),(1512,8523395679932774531204),(1513,66498484090639526938181777),(1514,9445881522748665798861),(1515,14631403599),(1516,1144046262788169902),(1517,436892599463739424),(1518,12027664488512367419431),(1519,33853944681730844303654916),(1520,56628540227631),(1521,2089231806845254059076751080964100),(1522,56631426162767),(1523,7674638256168252850309),(1524,1148538315999994054),(1525,5172623582532897679568312717508646),(1526,68727664902197),(1527,1076486768202145926),(1528,131405062922374),(1529,123709890928846),(1530,119859250946199),(1531,515044718053547161499015979150),(1532,53332622876701),(1533,69823015346208),(1534,77379554490087314904653984),(1535,9445881522748464226476),(1536,9335178533710866424028),(1537,9335065929974743072916),(1538,74357129233564152391721113),(1539,4990042280206309504225034221305990),(1540,508963389319012425),(1541,572019281996005438),(1542,8301759996829528211484),(1543,463893304023654407),(1544,9076770979996407218326),(1545,990909029500231833),(1546,572019280922157135),(1547,1842020078028251140),(1548,232759931426677612220204130308),(1549,120960709206217),(1550,2039910),(1551,1013430876733251732),(1552,1013430876867567764),(1553,9445872506202488479932),(1554,7969961830873688367239),(1555,4612194978516762697760),(1556,77380144799411771564171424),(1557,6376087637),(1558,990910679573217413),(1559,436899746758762521),(1560,53328260309014),(1561,8117540287063193264261),(1562,77077913344508114605703313),(1563,76473450434700800018325649),(1564,544759511306622050728527675525),(1565,8302025743298712903840),(1566,9445881516150522241214),(1567,8523368657784919343254),(1568,9335178530960543547549),(1569,1139542110183596189),(1570,1139548159443837116),(1571,77379554490087314904318097),(1572,9076770979996205965462),(1573,1121518367436087446),(1574,972894631594926228),(1575,9408879927867479834831),(1576,34087612186641),(1577,131398552535110),(1578,69827377741879),(1579,572024230469492791),(1580,8302007727800557535380),(1581,9076798002144061571207),(1582,1121518367436087431),(1583,77380587521268441148989588),(1584,633902378359595187678180262094),(1585,633902378359608698477062373582),(1586,572025878663061559),(1587,3691421725),(1588,1139528917520195737),(1589,1130525566757953671),(1590,1013427027636887700),(1591,68010268698602297154412704),(1592,138554573168781),(1593,572025879736934462),(1594,77380661308244735987212496),(1595,990910679572709523),(1596,117111478493331),(1597,69823015346224),(1598,9408852908469007302810),(1599,1153061706366836926),(1600,74357129233564152391417988),(1601,1153060608667254995),(1602,9445872495206566863053),(1603,65289669010057028514816133),(1604,69822679760918),(1605,69822679785494),(1606,572004985123282969),(1607,9076798003793396162695),(1608,62129789599785),(1609,69827176546359),(1610,1148557009375109277),(1611,53330475188253),(1612,534855084371945943980223701127),(1613,4990042282019735149658621567631494),(1614,9076622340864584368191),(1615,9076798003793396162710),(1616,130299711848496),(1617,76473782453516195873660961),(1618,1139543211977179324),(1619,7932955736241568268438),(1620,140204713058524),(1621,9335065929974743187652),(1622,1148557009039925461),(1623,1144037465621381325),(1624,12012978229),(1625,30829748465705265861550086),(1626,8301958157414907936913),(1627,1144046262788145329),(1628,1837528577726980174),(1629,38386715538020300621275180),(1630,6678523091085048389780),(1631,10201341985),(1632,563003285440069692),(1633,959366236768223379),(1634,13429720619805472890917),(1635,123709689569481),(1636,9445872513898734149806),(1637,53330340872209),(1638,8302034750497363517593),(1639,1017926228882333860),(1640,391853304319385607),(1641,131957436235919),(1642,83568722632727),(1643,14905541230836494802976),(1644,121504558719036),(1645,9408852905718818726041),(1646,9335065929424987136153),(1647,118211795820692),(1648,1148557009375518910),(1649,37936372719621),(1650,1139548152262303761),(1651,490936345016475718),(1652,1153061705090981983),(1653,9261373532570748764310),(1654,1004372544080191591),(1655,572025879535558743),(1656,563003285104230429),(1657,77380587593326032837394460),(1658,141304359002224),(1659,959382182840967316),(1660,572024230469156911),(1661,1139548160853287132),(1662,508960089911697440),(1663,9445746396616225054880),(1664,105181121517887267174752284),(1665,4685909891720273322016),(1666,77380144799411771630887057),(1667,1139534415213011092),(1668,8302007727800892760212),(1669,9408979023553500029150),(1670,1819524076835577909),(1671,1153060607526084765),(1672,1153060606586691772),(1673,40134926082070),(1674,391853303446970393),(1675,47833453633555),(1676,463918595274121235),(1677,56628540219439),(1678,495452590436966473),(1679,906210496653181138926179958844),(1680,9408979012556504359090),(1681,9445872508950931742893),(1682,9408924968811555397777),(1683,6644531285),(1684,423386199231766547),(1685,4649011904371877331020),(1686,1148538315932745878),(1687,77380144799411771899764896),(1688,9408979015306290381007),(1689,13503584176538181550119),(1690,76473450434700800018735264),(1691,69827176136751),(1692,1747425245675167748),(1693,139652338819167),(1694,85771571437601),(1695,633902378470293669817146245310),(1696,309519165997522238921828179974),(1698,9408852905719624155286),(1699,77380144799411770892746909),(1700,62127776063527),(1701,1139534415213011140),(1702,77380661308244735383117984),(1703,37480869867659605177909324),(1704,84023517582450822507331602),(1705,999917878961823879),(1706,999917878961578119),(1707,1040455223679312073),(1708,69826371084375),(1709,38386900045993434027507756),(1710,4027015221),(1711,123709689569425),(1712,270245118056177705),(1713,53332622811168),(1714,30829305680793252013326340),(1715,191870819483724),(1716,307037240588872628475169177628),(1717,1144037465621504206),(1718,463924642588205063),(1719,17531416839961858464342022),(1720,1148557009912447198),(1721,15053115172981817532478),(1722,508967237542551600),(1723,572017632325853246),(1724,29140078370845),(1725,1819487238497837088),(1726,436896997912944708),(1727,495452587550908438),(1728,999917878961954963),(1729,490917101146767368),(1730,67103352950413652806238343),(1731,29017651170518961356374044),(1732,572024230469533775),(1733,5192928284427686408865239228973212),(1734,103915929854108),(1735,1783478785128718412),(1736,13503521126143398363185),(1737,68725181423645),(1738,9408965508355497320620),(1739,981896882443313287),(1740,8117526769666905809044),(1741,990909029500002437),(1742,47832447229977),(1743,9076870067985174806567),(1744,68726724984885),(1745,459421593857802316),(1746,463904850171043881),(1747,436899746758762513),(1748,8389492789),(1749,495452589698654259),(1750,463901001410486280),(1751,2324505951910792208401),(1752,1787996129121157170),(1753,51682885427219),(1754,65287787225962336325009542),(1755,28715308994614063085436932),(1756,77379554490085665703985309),(1757,572008833883758630),(1758,1139534415213011077),(1759,252558206272996199300352745478),(1760,572013783363805225),(1761,224854221955118),(1762,4685936917166730846270),(1763,53330475089945),(1764,572013782222954537),(1765,9335137992517053087797),(1766,74355690216362669104144409),(1767,161082346160172),(1768,68726725238869),(1769,1004372540053184550),(1770,328789163828871193),(1771,122608030015634),(1772,69827377856572),(1773,69826371108919),(1774,572025879736934455),(1775,14160724053),(1776,14647043587536429703177),(1777,124257968168997),(1778,30238717452307),(1779,68723436593188),(1780,34088820334630),(1781,572024229798355023),(1782,314465485176787228646323568644),(1783,25993897608793307228454916),(1784,69826572550191),(1785,40133852315655),(1786,8523726907),(1787,8389091381),(1788,6815127335798129937043953392230409),(1789,360328106927792153),(1790,68010268698602296885641361),(1791,283753167957860360),(1792,143617668984422448746939432964),(1793,62126568210473),(1794,105010944245801),(1795,68726725271643),(1796,15053106176229332729888),(1797,68726724976693),(1798,1639378441399312428),(1799,980486898678163469707078221865),(1800,27203708975711765798461486),(1801,68727060545581),(1802,508967236401504301),(1803,62129789599789),(1804,1000329907432803624791153287193),(1805,436895898468458528),(1806,463918596079820822),(1807,30829748429675369062522886),(1808,382838957232398341),(1809,563017031214809165),(1810,10773173287763390390276),(1811,108308271325257),(1812,222109872152620),(1813,4685981961960171290686),(1814,572019281995743291),(1815,38387564236874176417710124),(1816,238713322386726929),(1817,67627347927078),(1818,572019281996005414),(1819,37782363340203724858834988),(1820,3800452665382795665449),(1821,14647106637931078631428),(1822,56630687752199),(1823,56631426015279),(1824,2287666511357753573417),(1825,50583239729157),(1826,508950742452011053),(1827,53330475032593),(1828,53332018634781),(1829,47831507476487),(1830,62128782958640),(1831,62126567923729),(1832,77380587498732844852559966),(1833,1783487578738401321),(1834,9408979023552627589310),(1835,52232909922372),(1836,1639378441399410732),(1837,77380144799410672119685280),(1838,572025877991931983),(1839,2515298594319336799028898450448412),(1840,12214304821),(1841,12839492374438441771036),(1842,255033179546521786635035754500),(1843,68725584339004),(1844,727939572700690847966047551493),(1845,1013431426824650909),(1846,123709890871453),(1847,508967237542346769),(1848,1783494178157273166),(1849,9335047906772287815708),(1850,626464157735029014700755763281),(1851,76471273520688934880198684),(1852,9335178522164786217148),(1853,123709890199580),(1855,17593863905285),(1856,30240126869509),(1857,1085491219885859022),(1858,32988905676805),(1859,274745968568901640),(1860,3557064723),(1861,572019281996005431),(1862,9187514462393827377205),(1863,77380439947316950446899353),(1864,4685936904520669257750),(1865,62129655382033),(1866,418863904819781661),(1867,563000536124137532),(1868,1315105520574857220),(1869,508966136889974817),(1870,328789163828887559),(1871,62129655382057),(1872,19663732835),(1873,77380661294669605875671081),(1874,139103322218702),(1875,9408979020801432281245),(1876,9445746397715736690721),(1877,2213848004916915970054),(1878,2324537477657939705879),(1879,1153061709319610556),(1880,572019281996046430),(1881,1130507972356915350),(1882,53330340872221),(1883,1955562059937267892228),(1884,1008892084880678937),(1885,1974392),(1886,1148557008301424797),(1887,85768417288277),(1888,633902378470275652120437309614),(1889,594274089346039146732810502280),(1890,2751668241),(1891,2250741493062791380996),(1892,2039880),(1893,1153060609606656157),(1894,77380661308244735987122336),(1895,572013781216305193),(1896,4685743239840148037638),(1897,12214853695),(1898,307043285955953059507911131180),(1899,53331213230105),(1900,1062973770028261549),(1901,1946361864),(1902,222854899623056136559195734025),(1903,40134926114841),(1904,68009751991577410062631048),(1905,508967235126427693),(1906,860291444757594268),(1907,38085258954455229361668140),(1908,29140413915141),(1909,85772108308513),(1910,572010483016982557),(1911,463901001544704022),(1912,65287897906426778783719557),(1913,224857711657009),(1914,77380661434362018832048285),(1915,14905541230835152453661),(1916,1892472),(1917,2576106208444350366860598569017353),(1918,15503622296),(1919,4685909895568966672416),(1920,1040433780786299047),(1921,1157564208629399648),(1922,1819524076029780000),(1923,69827176570927),(1925,14942101413027458990086),(1926,1139534964834541732),(1927,1967626491485638722245902460985348),(1928,75566055071188231870718099),(1929,222105442828317),(1930,369324308247527443),(1931,1416251144686167403945379579562595431200587782),(1932,3557138464),(1933,423386197420032007),(1934,14647043579839378432006),(1935,119860794851527),(1936,77380587548290036698243229),(1937,53330475188249),(1938,1139543211977179355),(1939,77380661434357069687218333),(1940,9408915964911037358277),(1941,851279297163526299),(1942,7674732831760427630725),(1943,69825095983126),(1944,45633759518756),(1945,4169387546856986583047),(1946,571987392802971689),(1947,5192923331760871782607764019093545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608124,get4 s2608124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20da03dc1091659 0x2374741404f809e 0x132c298859d19fe 0x172402740db8dd2) (w 0x3c8450a404f8b96 0x1544408853f0d66 0x14a42388488824b 0x19cc46e82a28397)) (q (w 0xe761388eee8547 0x192246ec6510931 0xbb2480c7f3089a 0x11c43344a01829e) (w 0x17ec1068648942b 0x2cb617e8816960b 0x19225bbc6610911 0x34d62248d35083a))) (q (q (w 0x350e2d6802b091d 0x203c3f9819101b5 0xd541dd806d00d6 0x22bc442838114de) (w 0x1724654886310aa 0x14c446d86611496 0x203c76f88849cfb 0x18d434d8cf311f6)) (q (w 0x198452588f71952 0x3caa784c53111b6 0x11c463e88f7102a 0x20562658531121a) (w 0x28ce0db83811465 0x31fc46c88f71dc9 0x33fc2c9818d082a 0x171a63fc5670996)))) (q (q (q (w 0x74631681d10746 0xe8e14586071b55 0x2c7453f83290f05 0x31fc1ea4783820a) (w 0x32407b4815902a 0x36ae3308caa98ff 0x317e264853118bd 0x2b6e3478adb0395)) (q (w 0x308c35985a51b55 0x320c6554dab8a62 0x320e2988953135a 0x3b026d5c4c91b55) (w 0x1f340b18ee51b1a 0x34c2790c531121a 0x348c4ec4d318ace 0x1e0c2a4849e93b3))) (q (q (w 0x17e41ea4783820a 0x3cae7898d7a9a47 0x10b479cc5110b05 0x3cf612583509e77) (w 0x28a2795cf2b065e 0x3cfe2348687117a 0x8ac20287c5071d 0x283c15389950b6e)) (q (w 0xcc408488c70d8a 0x95a1c7c5511296 0x340c5a289250602 0x2d9c2c08d631622) (w 0xccc79e42578aa2 0x3ec0d68eb28f8b 0x234454e83291086 0x213442286c31216))))) (q (q (q (q (w 0x19fc24988fb149a 0x22f40ee8f309297 0xe041dd8d3b153a 0x2a7624988af110a) (w 0xd4c21182490c91 0x11343ee4b458b02 0x218413387dc889b 0x11345828649063e)) (q (w 0x1afc3038b45030e 0x254c4a58a9d0aa2 0x1724537835506d6 0x32a431a869b050a) (w 0x1a3c348867f0bea 0x99e49082ef11b6 0xa665768299091d 0xd4c124825b1201))) (q (q (w 0x5fc14c89530c4e 0x23ec43189d919e6 0x32a42fa86350d36 0xbbc46d868f0cc2) (w 0x99c416431f9242 0x189e0bf8810889b 0x154435f8607168a 0x99c18f844d16c6)) (q (w 0x236c490867f05de 0x188c42042678bea 0x924211864907aa 0x5fc17783530b06) (w 0x14ec29485f51706 0x210218fc26709f6 0xc7e2fa831f120e 0xc7c2a886270afd)))) (q (q (q (w 0x20dc133853f09f6 0xc7e56683c484cf 0x2494226c22f0c81 0x2c443c048619612) (w 0x1e4a46dcd631dee 0x3c5c270875b0e7e 0x99c41d44e1807a 0x1e4e6ae892484cf)) (q (w 0x22f247dc2ef1195 0x1222480ca870c9a 0x1aca490c36b099a 0x3c2c144494b96ee) (w 0xa946d982711e36 0x1e0479f843e93b3 0x358c7148d030f22 0x94c12d834f0b02))) (q (q (w 0x1e02537c55106a6 0x16046b18b111a06 0xd4c1a782531c52 0x365c1e24a9d8aa2) (w 0xbbc581882a959b 0x9c46b04aed84ce 0x1dc451049d993b2 0x23a42f486410c0e)) (q (w 0x27645c1825d1082 0x20b412e834d0652 0x181c36b88408ee3 0x1dc42a485791922) (w 0x9741a6832902fe 0x2d8c408477185de 0x1dc60bf877111d3 0x18245688e0d0c85)))))) (q (q (q (q (q (w 0x9747998ed093b3 0x17344184a218aa2 0x27645108839160b 0xa3c0cc874d0f7e) (w 0xccc2a88b670d36 0x20ac12e834d0ee2 0x20b4177826715da 0x1dc6576817f11d2)) (q (w 0x13ec3208ce90afd 0x1a3448386b30bd2 0x28861178b9891d3 0xd4419488e91081) (w 0x1a3442048e984ba 0x23a40bf8b830d66 0x23a613387711056 0x11a424d84e10931))) (q (q (w 0x39d446d8d6915a2 0x160419884fb0852 0x27141a8857f1ac6 0x77c34d8b030f8a) (w 0x13862a88b6704ba 0x242c41781251071 0x1acc728867f0c12 0x2e0c270817f0aa2)) (q (w 0x23a441584e102fe 0x49641b877104ce 0xd4c1a782590549 0x138677d813084cf) (w 0x95c1998b3f1b8d 0x29346b1858109c2 0x124c31a86df10aa 0x29c435a425782fe)))) (q (q (q (w 0xd4c6e382ef1e26 0x4c0ad44e182fe 0x10c479c40138262 0x22f473f8b6082b7) (w 0x1d1451487910e02 0xccc343818505f6 0x11a424d80ff15f2 0x236e6b385208ee3)) (q (w 0x23a65ac8c170255 0xc043e28b111741 0x5fc2a88a9d1dfe 0x29c62a88efe949b) (w 0x614538877114dd 0x1544234849b0206 0xc0412983528ee3 0x1afc117861a953b))) (q (q (w 0x2bb632688c70c37 0x3c230807d063d 0x1941b1431f8912 0x26ee21a89bb076e) (w 0x2c5430f81e91611 0x1dac3e189bb0702 0x10d46a787490eae 0x299653285809377)) (q (w 0x20b258ac0e70921 0x168c2f34b4581da 0xd542f481970b5a 0x1ac562864503ce) (w 0x1fda562c3ad04be 0x111c1ea4b6182f2 0x133429f8b1496ef 0x33a6442882906d6))))) (q (q (q (q (w 0x1e7a679c6650b59 0xbdc24f479f938a 0x340e45e83810ca2 0x1e7c4158a4d1081) (w 0x26ec41d479f9e76 0x77c34d8ca91056 0x152c2a785511e76 0x124c3cf8d3b0f3e)) (q (w 0x10d467a8d3a8f3f 0x1e7c27d85830afe 0x1e7e2b981250926 0x26ee2a585010afd) (w 0x1d34226cb090899 0x10a41a8830105e6 0x160412e8b0315f6 0x1b7c4424d679ac6))) (q (q (w 0x358c6b3887f149a 0x20c26cbc9bb0d36 0x83c1e2479f8f3e 0x108c6cd831e9b67) (w 0xdac2bf858109f6 0x1eda18fcc79099a 0xbf45058f190496 0x304c007885f0066)) (q (w 0x492706cc791b36 0x1bba67ac57319ea 0x11347894e518bae 0x2c0c3c083510602) (w 0x56c226c82b04ba 0xc7c2a78e5119ea 0x19ec34d89bb0f3e 0x213218fc573024a)))) (q (q (q (w 0x3a1c1a9479f8b92 0x1e7c4208a2904a6 0x138c24c88bd0766 0x1a6c2128d6908d2) (w 0x19ec377831f03be 0x15fc6b18573024a 0xa1c32b479f8b02 0xd0c2db85b103c2)) (q (w 0x215c2e48a6f10fa 0x2be46ac82bb0932 0x35a4432846909c6 0x21146748a71071e) (w 0x15fc2c08d630f3e 0x1bbc18f81df0d36 0x15cc092867b19ea 0xa1e2498cf51a76))) (q (q (w 0xa1c1c7c9c51061 0xf8c74f882a8f3f 0x1a6c21a858311b6 0x153c2a5883103be) (w 0xa1e18f82870f3e 0x12443cfc0e71021 0xa1c5c184cd06d6 0x2d6460c4287863e)) (q (w 0x21fc4278809084a 0x95e12b87f8863f 0x203c5ac8f0f1b2d 0xc7c36f8257149a) (w 0xc7e6b185811376 0xc7c426c5d71075 0xc7e1438573024a 0x2d641e68c17025d))))))) (q (q (q (q (q (q (w 0x203c526cf3b00da 0x26ec36f8257110a 0x202212bc54f0aa2 0x95c43f884f149a) (w 0x20ec2eb854f1376 0xa1c2b98125063e 0x4c60b88c284af 0x3c4c4928f2305b6)) (q (w 0x1e04270825104b2 0x56c4dd87f915f6 0x1604214857f09f6 0x4e4dd869b1ace) (w 0x1a34009854f0899 0x95c31a815b0dde 0x49433d869b1376 0x2212009c2870ae6))) (q (q (w 0x236c77f84250bae 0x358c2c081df0d36 0x22f42e4880684af 0x310216dc4690ffe) (w 0x215c18d8b250cc2 0x3b5c40c88850ee2 0x19ec24984d905b6 0x95c2fa85810ae6)) (q (w 0x20ec36f85d70afe 0xa1c2b981251056 0x1c3403842578026 0x7940f080150402) (w 0x1ffc2e688070b6e 0x804030801a80e3 0x1d0c37b835f040e 0x41419c87610eda)))) (q (q (q (w 0x1904117807101fe 0x126c24c85e9007a 0xbbc16a84690d6a 0x97458183511ad2) (w 0x1bbc35c868d1056 0x18d44e2843b0852 0x16046b184fb04ae 0x19ec0ef869b0afe)) (q (w 0x4c1438573024a 0x203c5b988848027 0x20ec36f85d70aa2 0x19040db8d328037) (w 0x1d9c3e4833903c2 0x1e040f482010412 0x10c416a886115f6 0xd44177868d123a))) (q (q (w 0x18d412e8b030dde 0x153c2a5882b0036 0x1a6c14380130aa2 0x4e2b981250cf6) (w 0x5c235805d0de9 0x35f43ca8499077a 0x6e46d852106f6 0x1c61c085c91041)) (q (w 0xe04103c5c91071 0x6c1ef83b704af 0x5fc0ef869b0afa 0x42a143c82b0026) (w 0x11ac576890b16ae 0x126424f864d0ca2 0x1c63e4882900e2 0xd546688f1d0775))))) (q (q (q (q (w 0x1264230846b091e 0x1c5c03880e704ae 0x10b43c087590f0a 0x6140bf8287084a) (w 0x49436f882b0026 0xaec3e7410b8ae6 0x28a448885c910da 0x126445e83cb1216)) (q (w 0x210412bc68708d2 0x49436f882b0216 0x1c5c038410b8ae6 0x10b412b87810eb2) (w 0x28b42be882907f6 0x5fc08584fb0a7e 0x1b7c4158013030a 0x175c4188573024a))) (q (q (w 0x3ab419c40719076 0x1d9c72c81eb040a 0x187c3e187cb0f5e 0x11a4117849b117a) (w 0x328c00d834d0796 0x15f474f84fb07c6 0x77c34d84351aea 0x366200dc25d02fe)) (q (w 0x39c418810b86d6 0x6c0bf82579022 0x18d437786b90d1a 0x1c42b981250cf6) (w 0x5fc5c180131056 0x6e0098cbf0026 0x1c624986df1a75 0xca436d866f0bcd)))) (q (q (q (w 0x3244651834d0c0e 0x14fc415883b04ba 0x1a342a483ad1022 0x6c2bc80710dde) (w 0x49433d801302fe 0x14fc12b401b8ae6 0x4c0bf801b1022 0x2bea009c013197e)) (q (w 0x6e2c0857f0a02 0x1a6c46d86871215 0x1e5c680407183be 0x22f468184690e72) (w 0x2104151882e84af 0xcf429f82bc850f 0x1b7c41782871022 0x99c4eb8f12850f))) (q (q (w 0x319c41642a38f02 0x210215ec013058a 0x358c15e8ca900e2 0x15fc27d8581084a) (w 0x4a038c9c51076 0x1bbc35b42bd8bb2 0x328c322868d0bd2 0x232c27d82ef0692)) (q (w 0x19ec41d84350afa 0x15b403882bd0ae6 0x272c00940718026 0x177c418807105b7) (w 0x177c41840718026 0x206219cc013063f 0x13ec2c1435f8bbe 0x21bc15c885e8797)))))) (q (q (q (q (q (w 0x215c15c88648863 0x13860838e3a889b 0xd8a280cf1304cd 0x1c361de83b7002e) (w 0x1c5e386876f1b1d 0x23e43acc3b707be 0x176441d84350b06 0x1d86038801303be)) (q (w 0x1e2a3acc7590b05 0x328c465476d88d6 0x204429f8ca91076 0x1c43b0857902fe) (w 0x1db437b47618d1a 0xef400b806f0e16 0x1db61c08e3d076e 0x29ac00987610ad9))) (q (q (w 0x1c619c82db00e2 0xb6e3c0874504cd 0xd3a2b6c15b0545 0xe043c1476185fa) (w 0x1d661c087588ee3 0x1d623c1c0710fed 0x27943c14759886a 0x22f447982568f17)) (q (w 0x23cc5ae8d6884af 0xce23cbc65108d2 0x1e2c2c0857f04ae 0x1a6c0ef801303b2) (w 0xce62ef885684af 0x95c654885f138a 0x95e2bf84fb0026 0x247a15ec2bd1075)))) (q (q (q (w 0x944791828b0ece 0x282c17e801b0c76 0x2a1c420401b8b02 0xaf400d8d6909c6) (w 0x77c34d8797117e 0x1e0c2bf85811ac6 0x3bf441c8257105a 0x1da417b401b80e2)) (q (w 0x4c424b8c17002a 0x363c1e6873b0256 0x20ea12bc54b0a9e 0x95c2888287850e) (w 0x4c0ec85730926 0x1e0c00d85510f16 0x2ac00a875084af 0x3c6411182750206))) (q (q (w 0xa3c145812b0262 0xa1c50582fd1e46 0x15cc24982570b06 0x15443c5801303b2) (w 0x124c69d87830036 0x1d6418f40ab8036 0x77c009801b0156 0x1c477e8839105a)) (q (w 0xae43c5882e8037 0x1e0c0c280130036 0x6e74281308027 0x212c4358dc11e05) (w 0x1c600988a1024a 0x2ae4188a331071 0x152469a8e830b31 0x5d463d890b0492))))) (q (q (q (q (w 0x308c1778331069e 0x3004347867f0dd2 0x39f441785310bea 0x34d2092c0710dd2) (w 0x31ec1a7824902ea 0x27c212bc6e90662 0x21943fe82878702 0x254c12b884310da)) (q (w 0x3c2447b829906aa 0x19843478a4b024a 0x1ba46118c0105de 0x1c62fa80710a62) (w 0x20da092c4cd1629 0x4dc47242578026 0x14c426580db0bea 0xa1c41840db8dd2))) (q (q (w 0x3b646a142bd86aa 0xbdc15e883885ef 0x197c330882b0fee 0x36c2fa8ca519f6) (w 0x208206dc2570a62 0x1fdc15e887d1dbe 0x33ec33082991056 0x2d8c15d85f5194a)) (q (w 0x1ba4298807101b6 0x2e9a038c5d704ae 0x33fc2ce8f37190a 0xa660c8859481b7) (w 0x10f41a980a903cd 0x2c243c78209040a 0x32441ee8c150eae 0x182412e8d5915a2)))) (q (q (q (w 0x19ec03885e68153 0xbde3298e3e857b 0x8143c78df903cd 0xf7460a8b090eae) (w 0x18246ac8ad10c86 0x9744b38f36887b 0xdac4a582ef1076 0x14c45258661098e)) (q (w 0x1c415e882b04ae 0x3b441a38a0e89c7 0x16542a48e0d0516 0xcc66382fd16f6) (w 0x366c092800f1046 0x131c4048923116a 0x307c525847306d6 0xa2c17b87b68a23))) (q (q (w 0x3c17e8033069a 0xeb44078d9b19d2 0x84c015463b9222 0x2b442f485ad0d6a) (w 0x9741b582850c76 0x2a438c880e8057 0x77c34d85110056 0x72c60f83ad0026)) (q (w 0x199433084c706d6 0xae2988a4b08e6 0x20ec12e843d1081 0x95c27186e10056) (w 0x1c4009869b1056 0xada015c2bd075a 0xac41c4071808a 0x192c24b85b88057)))))))) (q (q (q (q (q (q (q (w 0xcc47488b1c8153 0x5dc3b04213820a 0x10f62358d28857b 0x29fa271c18f1bf9) (w 0x24321c5c1030716 0x2052288c53111f6 0x17f4298890d0dc2 0x34fa31dccad0bfe)) (q (w 0x17f431d87fd0ce6 0x197e3468cad0dc2 0x144432f89370ff9 0x2104656863b0bfe) (w 0x192c68e451184ae 0x1c6630486c10cbf 0x356c1db83590e01 0x15242ca84230e8a))) (q (q (w 0x9c45f083811b8a 0xbec1988b0b1c7a 0x235c0548c0a8ea3 0x2c7c3a8887f0c12) (w 0x322c13889510516 0x108c70b40a98662 0x152401d85951ade 0x18244808a7f0b7e)) (q (w 0xe04199832d10de 0x20c426581d9057e 0x314596828a8ea3 0x2b1c01a86f9057e) (w 0x124465580e708c2 0xef41db8355002e 0x37142a485950846 0x20c426585310702)))) (q (q (q (w 0x4c05489510ea2 0x14442ef84cb0a62 0x2a601582570bb2 0x9643ab85ef15a1) (w 0x7060e08d6f0e72 0x103c53f85bf0076 0xcb43048d590702 0x2a43fb42bf8666)) (q (w 0x144616288628153 0x17be19887191075 0x1c62162c2c510ad 0x17bc21882bf857e) (w 0x177c31d8511058a 0x95c2ec80a903b2 0x127a054c7f70056 0x41458e8a7f0d7a))) (q (q (w 0x1b8449c82a0858b 0xa8629888b5195a 0xbbc41783a317fd 0x14c4370890d0f9a) (w 0x9ce1398b1e8747 0x1e941de873d006d 0x16f4695855b085e 0x2344563865108d2)) (q (w 0xe8c42040378702 0x35321d1c2571b3a 0x72c641865d1e42 0x131c1b58a4b183e) (w 0xa1429886e11062 0x2a412b85d90746 0xeea0e5c8410056 0x27621acc35900c6))))) (q (q (q (q (w 0x1bfc14587b50686 0x1c4456843a384e6 0xe8c218c25905f6 0x16ec329864b11ae) (w 0xe8e30482730382 0x7a41288ed51be1 0x35641c383a303d3 0xccc0e043a38c12)) (q (w 0x3ac446b85570a23 0xe8c2df85b90c96 0x18241c58d5904e6 0x1a6c0e58c8d1076) (w 0x2a401585d903b2 0x1e841ac86f68397 0x11a4204855b1a56 0x38f44ea8a7f093e))) (q (q (w 0xd6668c8381020a 0x29fc306860b006d 0xae44df40378702 0xd64150882d006e) (w 0x95c2ec81d90026 0xa860d1882c806f 0xc7a1d1cc1f0899 0x3cc1af4037806e)) (q (w 0x70218fc8c30672 0x125c0f48e3516ce 0x7063048d59070e 0x235c2ab832d0a21) (w 0x16fc2dc864b1d62 0x35641d1831f0382 0x20ec30482bf0716 0x1a6c0e580370426)))) (q (q (q (w 0x95c2ec853103b2 0x20e4015c0a90056 0x2a6199834c806f 0xd4a0e0c25d1ba9) (w 0xbbc40881770592 0x84e51587008397 0x19dc13e81d31c31 0x235407f88430426)) (q (w 0x204c01981771186 0x3cc4938845109e 0x1ad42d5829a857f 0xce61ba85ac863f) (w 0x4c77e863b009d 0x7444c74013806e 0xdd44a9831f001e 0x1984333847308e2))) (q (q (w 0x3b447b8c030cba 0x13e29885a30996 0xdc12b80130fee 0x172441581cb03a3) (w 0x95c009831b006e 0xc7e0d483388397 0x1fdc03682c903cd 0x32945a081971056)) (q (w 0x13c298867b0396 0x13e01b82570026 0x20420e5c2950025 0xafc5b982c982ee) (w 0x3cc0e58ca503a2 0x95c0098531009e 0xdc2e78831006e 0x98a009c0370b9a)))))) (q (q (q (q (q (w 0x12f425440379686 0x63c2cc404f8aca 0x11bc25a84a88397 0x12cc07d812c83a3) (w 0xafe4bc848084af 0x380219cc01503c1 0x974505435f835e 0x220a1d1c17f0717)) (q (w 0xf842f8444d8bae 0x2f941ff88dc8a23 0x16ae0c385808ab7 0x5322f7c6e1162d) (w 0x57e06782e102be 0xf0c255463b8d66 0x164c34789410c76 0x77c41a85250b2e))) (q (q (w 0x1be60ef88348787 0x534255800d074d 0x53635982e102be 0x327a0afc5251e49) (w 0x25040a686750c76 0x57c22e818f0df2 0x1a3c1e883d30786 0x53629285970b26)) (q (w 0x32a0afc5db1079 0x11c456c84f905c2 0x1acc41985250d1e 0x53429285970d1e) (w 0x4bc5df83bc8197 0x18c1388dee829b 0x4ac098828b006a 0xf0e009883285c3)))) (q (q (q (w 0xc1a22ec17b1c61 0x1f72183c65504ea 0x14c15b44f98302 0x1c660ef83c28c77) (w 0x1cf63048e330d81 0x1d462d18f010b8d 0x1d6650489871089 0x1b441847618262)) (q (w 0x1da607d8767825a 0x1e0e25e856317f9 0x19d425486650b8d 0x1e3e3388d0a8f17) (w 0x32a3cbc563188d 0x19c402740cb8abe 0x1e9632c8afc809f 0x12ac25784ef0add))) (q (q (w 0x154c30786c489df 0xea625183a88f5f 0xd023e6c2531789 0x159472a47cf8ad2) (w 0x1a3437748158ce2 0x3582421c6b70d6a 0x13fc1e648578612 0xd400b8aee90bf)) (q (w 0x4ac09884850902 0x218e0798c2090c3 0x11dc141811d01ad 0x21a40ef886681af) (w 0x234621c8ac48507 0x23563a687bf0be5 0x264246ec5511201 0xbfc1a648e58d0a))))) (q (q (q (q (w 0x29fc580849e91e7 0x48e064812291f3 0x22f2485c18114c1 0x222248fc4690aaa) (w 0x2c62444c1df0026 0x236402749238ad6 0x137c24c49398aca 0xf7c205494b88d2)) (q (w 0x259e31e870c92a3 0x15624bcc3e31b0d 0x15943c748fd91fa 0x26462fe85ac8f1f) (w 0x31ba11dc68d0475 0x150462249bb8a6e 0x6fc1c285be9397 0x2766233848093ab))) (q (q (w 0x38a2515c9f70901 0xcd45c04a4d9766 0xd5c2f588c494d7 0x29be09084b2918b) (w 0x29c62bf84fb1835 0x29fe2dd8bdd0b71 0xa2a0f6c1ed13f1 0x124234ec64f0d3a)) (q (w 0x159455a49f98a66 0x157c2918596958b 0x14644fb8a8495fb 0x9840c0835293ef) (w 0x218e29988629603 0x1a0419889c718f5 0x19b425f84a8938f 0x2c5613e8d209617)))) (q (q (q (w 0x1232462c5151189 0x142c2be4b17896a 0x2c2e2b28b0a963b 0x28ea105c20b1585) (w 0x381c24c4ac38616 0x152c2be4b1f88d2 0x27e25aec4351687 0x157c62d49f98996)) (q (w 0x19a427b83d496f7 0x294a5c1c5a3073e 0x6a418f8b410b92 0x16b215cc5a30572) (w 0x39e2355c2930d56 0x28b4247866108e2 0x3bf444782970526 0x11cc1744ba783be))) (q (q (w 0x254c5d34bc59986 0x1a3c0fb87510c5a 0x1bba5eec6770d22 0x1ad435886290a62) (w 0x17242d485a7174e 0x293c00781d30b8e 0x6940d485a317ba 0x68c16886770526)) (q (w 0x28563498a148347 0x2e9e726860f1549 0x1d3449f830d0d45 0x2f76075848c861b) (w 0x316c08a8969001d 0x1a9a4b4c4bb095a 0x61c5304be5860a 0x2ff628588ba94c3))))))) (q (q (q (q (q (q (w 0x10b4600c50f0b05 0x305612e81e09807 0x254a60fc25d11e5 0x2f4425784e9082e) (w 0x12aa610c67508de 0x532620c419083a 0xe7c5484c4580da 0x14bc72d4a918cea)) (q (w 0x311c57e83d4988f 0x7fc1a94aa99552 0x16c50d4afd8412 0x31be19488e69437) (w 0x321606480cf02d1 0x54a645c30b051d 0x11cc5e444ed89da 0x323617c835e9793))) (q (q (w 0x10fa652c2271731 0x10fe2c1857f07fe 0x5ca655c4c70b29 0xd8a190c16b0642) (w 0x5ec1a94cad87b2 0x39c6844cd1860a 0x320e67f8c8299d3 0x327a67ac4271cbd)) (q (w 0x1bac2c94cfb8abe 0xdb45ee4d018892 0x2f76073882886db 0x27e2681c52b0915) (w 0x14cc65549f981ce 0x11cc070848a9957 0x7f40fd828e9a13 0x242e683aa9a53)))) (q (q (q (w 0x142c59385829a6b 0x34fe08a84ae9a77 0x350e1e783d30a89 0x122a6a6c0c919bd) (w 0x11ec27d851301ca 0x31661b88c5881cb 0x164c09984110955 0x30e26acc56319fe)) (q (w 0x4f261cc3d10a6e 0x9140524d6181c6 0x28de20d8a36848b 0x3da6b2cd6505ad) (w 0x2dac35840f78012 0x2f9628c8be49acf 0x19846358bf11615 0x2fc666c85989617))) (q (q (w 0x3092554c4b51551 0x9dc1af4c25874a 0x95612a864499b3 0x33425684f10cd1) (w 0x34433440cd8192 0x122c24684eb1842 0x168c33a846f019a 0x323c1d340d18016)) (q (w 0x107c1224c2197d2 0x18c02d86fa848b 0x11bc25d84a8991f 0x365e0bf85829ad3) (w 0x2332602c6791809 0x104620a841111b2 0x38aa6ccc76f0e19 0x10d46cb4d9d8c12))))) (q (q (q (q (w 0x286627d8a189b2f 0x11bc60d8b291459 0x12a41bc85b89b8b 0x17ba6f7c4610ca2) (w 0xf3c65745ef8aca 0x15ac3388b4a995f 0xd5c5084b4b8c46 0x186e30d86c29423)) (q (w 0x109435f8405076d 0xe41c84df18aa6 0x15f26fcc3b7077e 0x30fa6fec553084a) (w 0x6145fd4c3f874a 0x38062a4858097f7 0x14cc5244e0d895a 0x24f6073893c9c33))) (q (q (w 0x312a078c0f111c5 0xf524bdcc5d12f6 0x3407b4c4b8a5e 0x31760fe835081ef) (w 0x38ae1de8cad0775 0x31824d6c5691359 0xdd45b44e318d26 0x2f5636f8bd496d3)) (q (w 0x1b5466482431309 0x25ec5db4cc98d1a 0x38d623784b9185a 0x332271dc18f0b29) (w 0xcc439e4e3d8dbe 0x395612186329ca3 0x63400580e31871 0xa41f883769cb7)))) (q (q (q (w 0xff61fe855a8053 0x12a456084770241 0x26222adc6710aca 0x215a235c46908d6) (w 0x246a4c4c9c30c9e 0x39d60988e5f802a 0x32440f286071b3d 0x9c1fc4d9f84ba)) (q (w 0xfe63ac812c804f 0x1d663fc88d11011 0x22ca73cc4cb0fed 0x11e44ab444d889a) (w 0x255e12182b688f3 0x2f964478be51049 0x18042fe89370d31 0x35a73ec3d105ce))) (q (q (w 0x172441d4e7f852e 0x26a623a89a89d0b 0x6a41ea83731321 0x3a1e4f887f69323) (w 0x323c3618e570f09 0x109c74387f910aa 0x2e8a72bc3bb076e 0x393447e8177042a)) (q (w 0x97436183511b8e 0x395c3ff8845110a 0x3b825d1c0c106aa 0x23443ec4e8788aa) (w 0x7043ef4e918ff2 0x3a4450483bd0872 0x15044218e871062 0x7dc383824102a2)))))) (q (q (q (q (q (w 0x6941498297056a 0xb9c5d185ad032e 0x17f404583290cfe 0x329c3348d2107ae) (w 0x47423b83d50576 0x1a6c4d48991001e 0x173413e85a30cee 0xde42e485cf0b96)) (q (w 0x124c1cf83a50b8a 0x3b1442242419d0a 0x261c1de42b58ffe 0x28241de4ba38872) (w 0xad421c8ba30ff2 0x1fe60778030856b 0x11dc6538e7d0cd1 0x31c43fc800f023a))) (q (q (w 0xd540f381970b5a 0x1f644c3825d13e2 0x23415a87e30fbe 0x173c2e6827d0b46) (w 0x17242e283a506f2 0x6945c7408d8cee 0x19a40a38699126e 0x11dc06e8707194e)) (q (w 0x9f42d18677023a 0x5740ba834e828f 0x1c1e04b83d10652 0x57405780b3048d) (w 0xbbc4fa83f30e0e 0x3bc3fc829b0b5a 0x51c00781a906e6 0x9f42d1808d012e)))) (q (q (q (w 0xf441d285c50b82 0x2be5f288b6811b 0x5d409586a31019 0xc1428f40b38bd2) (w 0x5d4059812b101a 0xfe474887fe8167 0xa6c00f80b31d86 0x1aac638860107d2)) (q (w 0x6a41b9867f0b5a 0x474253800f0cd2 0x168c33b82b701f6 0x173c2e585cd04fa) (w 0x2341d285c50b92 0x1f62059ce850482 0x1d820a3c7ff0eb2 0x3b0c123c14709f2))) (q (q (w 0x2a3c14d44a7803e 0x12942c98193094e 0x1bb423b84a1001e 0xfa473e89370cd2) (w 0x169c638860107e6 0x173413e85a30cee 0xe942e485cf0b96 0x2cc7428241011a)) (q (w 0x6a41b985ac8943 0x129e0ba8350894b 0xa5410e85990492 0x5445e880d709b6) (w 0xfb449b83290562 0x6942d680290782 0x1b1c34c89370d9a 0x3c23b866905ce))))) (q (q (q (q (w 0x168c33b84a1094a 0xe942e585cd04fa 0x3a14120808d07a2 0x373440c408d8166) (w 0x29d2059c3b70ffe 0x2144412821d84ba 0xad43ee43c19016 0xd04192816b031e)) (q (w 0xad615884ad09b6 0xedc0c784351095 0x21121a0ca0900da 0x164c40244a19606) (w 0xeec21184350682 0x5ac0ba84a1076e 0x4bc50484a08683 0x2e40a384f90943))) (q (q (w 0x83405280b30846 0x128c1a0832503e2 0x1bb415a82b701f6 0x13dc27584f105de) (w 0xb4334829b0d26 0x11d41aa80290046 0x6a41ea85ad0d2e 0x173413e85a30cee)) (q (w 0xde42e785cb0b92 0x3a141cf83a50b8a 0x16b2014c241011a 0xddc23b8b831cfe) (w 0x168c33b8029001e 0x2341d285cd04fa 0x395c20584848053 0xed44f985988167)))) (q (q (q (w 0x146435042b58846 0xdde42988130683 0x2ce05982b516d9 0x102e4418ae70d45) (w 0xd0640683410a3d 0x1bb41bb840b0166 0x136c194867f0d26 0x329c33484790f9e)) (q (w 0x11dc1ea80dd019a 0x2ce13e80c1023a 0x108c15a80bf0fd1 0x2db44de89f102ea) (w 0x102c468834116e6 0x13ac27886ed06ee 0x11d4334867f0d26 0x3c1ea80ef003e))) (q (q (w 0x294c108829b0166 0x17a42d38c710c0a 0x168c33b808d0052 0x173c2e585cd04fa) (w 0xe942e283790b92 0xa61208e85073e 0x8040d087b91959 0xd346ea8b6d0032)) (q (w 0x329c194825d13e2 0x23613e8285023a 0x26441008dd91121 0x1cd469984dd0342) (w 0x1dac3ba87ad0e92 0x1904656842f084e 0x17a453d8dd516da 0x9744f883550b5a))))))))) (q (q (q (q (q (q (q (q (w 0x4414285a30b5e 0x2004046800f0352 0xaec014884710ee 0x17341d2839f1d0a) (w 0xa62e283790b9e 0x1d2460b84690939 0x10bc213876b0eea 0x37545b68019195a)) (q (w 0x2004046c25d13e2 0x21dc15d888706f2 0xa42e785cd108e 0x21e476f881c8167) (w 0x33604888491006 0x33444d81df015d 0x3bc01685ad0bd2 0x3341e040af8352))) (q (q (w 0x200c6ea8878819b 0x3e2108c0911092 0x334177829b015e 0x3360488834815f) (w 0x2ce01480b31df2 0x212440189f110f1 0x226404888b08483 0x172401480b3111a)) (q (w 0x23441840298b96 0x173c2e687f71056 0xaec014847b06f2 0x274761408d9d0a) (w 0xad676d88248167 0x8ac0e3803b0259 0x1dac2f487370c82 0x65c00c8cad0b5a)))) (q (q (q (w 0xd5453d8dd516da 0x21e4120825d00da 0xa7404688491006 0x173c2e685a30b5e) (w 0xaec014847b06f2 0x13ac4aa408d9d0a 0x542120cb69063e 0xd061b8848f0a7a)) (q (w 0x330c5e28b8309ee 0x19a4120800f023a 0xe941cf846f124e 0x168c33b8029011a) (w 0x11bc1a0402984fa 0x14fc421408d89ee 0x1a640a8831d0bfe 0xf5420e856b0ea2))) (q (q (w 0x12cc27b84b5011a 0x4746618bc5152a 0x19a401485cb0b92 0x19dc2d1827d08de) (w 0x1aa41f98a52811b 0x2da40d4831f0536 0x10743648e548483 0x74c25985c7194e)) (q (w 0x9021a0c677023e 0x384046424181ea 0x19a41a08241001e 0x9f42d1867708de) (w 0xa6a046c0290b92 0x255a120c1a50632 0x19dc0fb8751039e 0x1fb21a0c02904fa))))) (q (q (q (q (w 0x5421bbc84f1216 0xd040d2829b062e 0x9f46618bc509ee 0x168c33b8a4f01c2) (w 0xe96504812e82a3 0x1fdc27c84a106ed 0x32446fd887e86ef 0x13640c78db90846)) (q (w 0x13c42478d0906aa 0xc9434c8bcd0dda 0xf0617180e108e6 0x1a3c205cf0d07a9) (w 0x11e41e0882a88f3 0x7dc546862d0fee 0xa415985c70c0e 0x54407d811306ee))) (q (q (w 0x17242e585cf011a 0x19dc52782e30b9a 0x7121e0c2930b46 0x2f6420a81930b1e) (w 0x1aac05c80b506e2 0x7c418b820d042e 0x33c52784730782 0x171c122800b0116)) (q (w 0xa42d186770566 0x3ec0898377001a 0x17342e485cf02a2 0x14cc2c380b2838b) (w 0x123c26c858b0a5e 0xa6c2d481a5155a 0x172413e8377038a 0x3ec239808d0b96)))) (q (q (q (w 0x173c0a881130116 0x38400585cd001a 0x3b0c1fc81468167 0x14bc2998587013a) (w 0x2ab424784d90b16 0xbbc14d85a9034a 0x172c2e4827d0166 0x22c07d8473011a)) (q (w 0x342e781510226 0x276070800b0b9a 0x18ca059c6951519 0x3ca20a8c69907a6) (w 0x74c2e381510d26 0x864355831f001e 0x7cc0d2829b062e 0x9f42d1867703e2))) (q (q (w 0x54604e80290b92 0x1fdc0c78bab1b71 0xa6c177832506ee 0x122c1aa85a909b2) (w 0x2f3407d84f1091e 0x173c2e683410d32 0x168c13e8669011a 0x172c2e486ed0cee)) (q (w 0x13e41d28ae6838b 0x14cc5fb83771cf2 0x3ec24784d90b16 0xf3c20f85a9155a) (w 0x18cc5ec829b056e 0x7d417182e704da 0x17342e380b3038a 0xa42e485cf0b96)))))) (q (q (q (q (q (w 0x168c13e8669011a 0x28c414d40b38cee 0x170c0e9875105c6 0x27401481510166) (w 0x19dc2d1827d0cd2 0x14ec24740b38576 0x7dc316895307aa 0x1a3c34882410ea2)) (q (w 0x9f433480290166 0xdda059c6770b46 0x124426c8bf5196a 0x3ec1928a530a7a) (w 0xa4c2d6840b05de 0x1ad20a8c47112a6 0x70441841c58a76 0x65c415883b0fee))) (q (q (w 0x18b415d81510536 0x19dc3a8834103ee 0x172c2e6827d0b46 0x23401485c90b9e) (w 0x32f440840b38166 0x20fc0f38a77032e 0x20c4009806d04ba 0x20d4415883b0fee)) (q (w 0x173c2e485cd04fa 0x3be405981f5011a 0x220c76f882682a3 0x26e444c41c190a6) (w 0x694667420d9092 0x86612e8640842f 0xdc410b82bb02a1 0xa5450041518b46)))) (q (q (q (w 0x7d43198695126e 0x13e4095429384fa 0xfa41fb80b90fee 0x10c02482970b5a) (w 0x2a341a08cb701f6 0x3c0e985c70526 0x54407a80ed01e6 0x27401485c90cee)) (q (w 0xdc410b83d1079e 0x24dc72a41518b46 0xf5450a8e548527 0x22a46dc8828852b) (w 0x22ec21a8a7702ea 0x324412e8b730dda 0x215445a88850026 0x63c6dc4297913e))) (q (q (w 0x35dc0e087f1114e 0x22cc376889d1c9e 0x8320e0c29715ba 0x1b40f4873b038e) (w 0x212443c88991c1e 0x1b0434381c10026 0x70614b8add1bea 0x263c14d80f30569)) (q (w 0x226c014827d0346 0x1734440806d011a 0x68e2e585cf10a2 0x22e40d18add116d) (w 0x107431484150382 0xca4121829507f6 0x173c13e85af053a 0x181c01981510b92))))) (q (q (q (q (w 0x168c33b81d30b8e 0x17342e5808d0052 0x68e3b3882a811b 0x68a0e0c8c31021) (w 0xadc07d85cd0b9e 0x9f433b81d3011a 0x2ca046c2bb0fee 0xae414d85ff0626)) (q (w 0x3d415d81a9063e 0x168c0a8808d001e 0x23604e85cb04fa 0xba427b8d450d31) (w 0x2a5406b866909b6 0x90c4fa409d88ee 0x207414d85c7056e 0x29ec53b8197035a))) (q (q (w 0x27444e88030422 0x974048827d0cee 0x27408e8834813b 0x17342d182bb0122) (w 0x23401485cf0b96 0x47c41a409d9d0a 0x3cb427c81468167 0xbbc5818175048a)) (q (w 0x3c0d4829b0b5a 0x190421185e90166 0xacc2e386071922 0x173413e85a30cee) (w 0x172c12e80910052 0xaec2e78e850b92 0x14640f640b3813a 0x29ec4fa880d0fea)))) (q (q (q (w 0xca465381ad039e 0x168c14d82ef069a 0xada07ac25d04fa 0x6b402a85c70526) (w 0x79c0f0800f00ae 0x19dc0cb81a9034a 0xa42e4827d0b46 0xc4418b834080ab)) (q (w 0x15414d80f5015e 0x168c04e82bb0166 0x2342e585cd04fa 0x2c14742825d0b9e) (w 0x1b4c2b286f080ab 0x329c2e181d314ba 0x19dc1a089370d2a 0x17242e785cb04fa))) (q (q (w 0x173c02a882a813b 0x154046883280ab 0xd346a0883e80ab 0xadc30383290c82) (w 0xec0d684270b8e 0x1b40968a7b1b3e 0x2be12e827d0cee 0x2ce28c83051455)) (q (w 0x19041a684271a81 0xadc30383291922 0x147c01981d30b8e 0x19dc057880d0166) (w 0x20cc418825d04fa 0x85c2308a0c815f 0x18a436583d50cd2 0x2b7442a8d2d013a))))))) (q (q (q (q (q (q (w 0x171c15b86070652 0x2cc409899d03a6 0x211c42980911092 0x9f42d18677015e) (w 0x3a1404680290b9a 0x27602a82bb0b9e 0x203408f80b30a3d 0x2be04887691006)) (q (w 0x2bc43b8d131001 0xaec04e80fb1056 0x2342e785cd00aa 0x243c0fb40559df2) (w 0xac40a785ad0bfe 0x263c14d899d005a 0x264415985c70c5a 0x26a408f800f0352))) (q (q (w 0xa413e85a30cee 0x77c401409d80aa 0x3d63b480af9002 0x3d442381df1091) (w 0x173415d809d01eb 0x27602a808d0b9e 0x27408e811301e9 0x15404685cf0b9a)) (q (w 0x3d637c8832813b 0xf5418c8d11042d 0x1a442c285630682 0x2a5433484b309b6) (w 0xaec07a89a908ee 0x172c014808d013a 0x168c13e80550b9a 0x395415b41138cee)))) (q (q (q (w 0x264400781d30b8e 0x23404e80f51352 0x9f402a85c90052 0x51e08986770b46) (w 0x22320a7c2191169 0x1b0434381890432 0x162435a414f829e 0x9405c41518d62)) (q (w 0x55407c801f048e 0xa6c136882b029e 0x5442f485a70bfe 0x105415b898f0652) (w 0x181c2e1862d083e 0xfec089869b04fa 0x12cc23086610ae6 0x51c2b184ab0cee))) (q (q (w 0x15404e82bb01ea 0x17342e485cb011a 0x28020a7c5cf0052 0xa6c1578341133a) (w 0x3c0a881a90bfe 0x171c0e781d3131e 0x12cc2558661029e 0x27407a89a90ac6)) (q (w 0x9f402a8029011a 0x51c08986770b46 0x6a44ce829a829f 0x263c28b800f0a86) (w 0x31042e381cf03a6 0x53c37784db0f4a 0x3d44d48147079e 0xa4046809d0576))))) (q (q (q (q (w 0x1542e685c90b96 0x44c33b85a304fa 0x171c36782b6828f 0x15ac4c8800f03a6) (w 0x23404e80f51352 0x168c13e80550052 0x53e0a381130cee 0x24dc4c880f90481)) (q (w 0x205469886e1128e 0x1a340a784ab09b6 0x3d44d48113028e 0x23402a809d0576) (w 0x9f42e685cb0052 0x20da014c5a30cee 0x142c51540559a7a 0x2760488832811b))) (q (q (w 0xfdc1f883eb004d 0x140c273411387ea 0x137c4bf414788ca 0x1b0411286390812) (w 0x2fb41f1834d0d86 0x53e17f896b0d02 0x24920a8c25b19a1 0xd3c353822307ba)) (q (w 0x68e5a98b5506a6 0x25f20d2c64f12e5 0x25ac3518d1f07c6 0x1a0435284df0d02) (w 0x71e56e88c10812 0x30d20e5c45b0395 0x218c41641e9831e 0x8363388ac483db)))) (q (q (q (w 0x8461548a030555 0x14e410bc6e11991 0x192c62986da8433 0x235431f42418cfe) (w 0x364459589da848f 0xd340ff86a28527 0x103c2f841ff8606 0xf7467342958f02)) (q (w 0xa5214bc951134a 0x356c3df849908d2 0x2a9214ac74b0e9a 0xaa157c8c1045e) (w 0x1441d4402b8b5e 0xad60c58a048567 0x317a15cc539186d 0x1b9c6d542e38dce))) (q (q (w 0xba623a8b7a85cf 0x2c5a189c4771a7d 0x15ac208432588de 0xdde265893c8683) (w 0x30e21d2c52915b5 0x13046ac43a98016 0xfae34689ca8783 0xc8a193c02d064d)) (q (w 0x5fc2b642df85be 0xfc60ec88d08647 0x2fc05b82370149 0x26e04d8320814b) (w 0x20aa11bc1df107d 0x2a1441f43218186 0x195a1fac46303be 0x14744d243f99b46)))))) (q (q (q (q (q (w 0xf34340893f061a 0x1a92186c7490f2a 0x137c352440b8a16 0x159410b44118d06) (w 0x10766478130842f 0x1c12239c42d1c35 0x4c4031805b1bca 0x7d43188d9488f3)) (q (w 0xc6c0b9448f83e6 0x3404544a18a72 0x464007408b8016 0x19c42b28c5a8947) (w 0x139e3748c22894b 0x314206fc0df18ed 0x7242ce417b82f6 0x222a275caab0f2e))) (q (q (w 0x21b2278c1df0026 0x30ac47e45178cf2 0x112c2b185948a3b 0x12a422783a68a3f) (w 0x19641e7859318d6 0x157c1ea444f8cc2 0x10041ff8aa48a53 0x7cc0fa826c8b0f)) (q (w 0x206c01588268b17 0x214c00988468057 0x89c11785be8b1f 0x16a61a0859a8b4f) (w 0x17062cb83e70b35 0x35822e1c1b71ca1 0xdd419245c5810a 0x171e0db88ce864b)))) (q (q (q (w 0x292a316c9bb1785 0x2f1a319c4710a46 0xbec6e746778986 0x1a5e4888b088d23) (w 0x23da014c0291059 0x287a34cc4710a46 0x1214240846508ce 0x1aae20283bc8d53)) (q (w 0x130408a8477159d 0x3cac6f287008d8f 0xc8a364c17716b2 0x4c402f82630f5e) (w 0x3c4c37f87010e9e 0x3f44b68af91656 0x289417983010202 0xc8e198818517f6))) (q (q (w 0xc8a365ce751d8d 0xc8e51281010d92 0x1a3c528839507a9 0x160c27d89510d66) (w 0x364431a8afb0dde 0x1df43e583d70722 0x1ce439f87410eae 0x37d45bf81ad0386)) (q (w 0x20fc3ad82d905ae 0xbbc35c867b0ae6 0x1b2c0fe8af91302 0x25b45958a250202) (w 0x6145fd8331161a 0x1a821cac5af0646 0xa4c492893f0a1e 0x1a0456e82f516fe))))) (q (q (q (q (w 0x2be459585af072a 0x6144b681fd0662 0x3542149c83917f6 0x119c1e68cbb0e36) (w 0x30021cac65508ca 0x153c2a583cd15f6 0x154415746c99c12 0x15f410186428d97)) (q (w 0x1b361d38a928407 0x16ea367c185166d 0xaa2383c60d0366 0x21c6da4737946a) (w 0x26c239cc4ab0736 0x33c239fc1850a16 0x10942c0474182fe 0xf342f88dd08e9f))) (q (q (w 0x2bf46ec47518f7e 0xe7c2b18ccc8eb3 0x1d9e2898c2e8ec3 0x1ce23b4c68d0de1) (w 0x38c77847398986 0x1e5e1fe83cc8f2b 0xc140d1c1a30b05 0x2d2c51647a58a26)) (q (w 0x323c6c747ad9c7a 0x88411285be8f73 0x1a823e7c5a706a2 0x1f66287857d07ba) (w 0x16f23efc0970175 0x118432882ab177e 0xcbc37f47f98caa 0x9562f682549017)))) (q (q (q (w 0x24fa422c64d1421 0x86c55f48478a9a 0x37245d682ac909f 0x37ca428c331036e) (w 0x14cc71d48638202 0x17ac74d86a29103 0xf4c718489b885e 0x84613c8210916f)) (q (w 0x2a9a468caef0905 0x159c69748f78ace 0x243e67088969217 0x277a49ec4030b71) (w 0x694360495587be 0x20fa0d2c331036e 0x3f45f149578026 0x2646286889092fb))) (q (q (w 0x190a4d4c18506a5 0x2a1a4e5c3b71562 0x36f44ae47fb8ff6 0x30fa4aec46f15b2) (w 0x9e466c49db8232 0x27ce2b488b693bf 0x20fa500c5110909 0x215c4c946f98df2)) (q (w 0x281634983d49407 0x3f408088d31235 0x6dc4cb839d066a 0x6ec68d823091a7) (w 0x8a619b82290c2e 0x2232118ce7515ed 0x1032504c01303be 0x252634985691292)))))))) (q (q (q (q (q (q (q (w 0x2f7a506c2f91671 0xe646d94a1187c2 0x399250ac4c31206 0x9c447382ab044e) (w 0x1714107813c9463 0x19c42b48c9e841f 0x3b42978916946b 0x337c44c40ed89a2)) (q (w 0xf640808db689a3 0x4c42338465002e 0x27ec4cf812b0b06 0x245e0bc850d1356) (w 0x28e24cfc3ff0b05 0x26ae520830b0a26 0x14e02980450789 0x37624fdc565053d))) (q (q (w 0x4b44074a398616 0x293e04888929497 0x27441a4a51913e 0x2074048881a94a7) (w 0x29d667d83d494bb 0x5ca53bc55f08ad 0xa3a542c16909da 0xc246ec8a87840a)) (q (w 0x142c289881a951b 0x2a9e00f800e951f 0x2252555c4f1112d 0x133c3fb48899112) (w 0x26de12e89b6899f 0x32a558ccbf1255 0x20da065c6e7097e 0x2ecc7824abf897e)))) (q (q (q (w 0x2b6e22a859c958b 0x2cd2573c3030e99 0x23a43644afb81f6 0x10d457d8e0c962f) (w 0x2cd64fa817295f7 0x1caa59bc8591859 0x273c41f472b83be 0x24925b4c1df1673)) (q (w 0x10443d24b27964e 0xa04070829a8f4b 0x4f43ca807496f7 0x1e562af895280eb) (w 0x2e0e23784b90911 0x2e3e0bb83051605 0x332a163c2c71059 0x13fc2be4ba384c2))) (q (q (w 0x2eb617d8e2e9757 0x277e15489df0559 0xee25e2c2711c81 0x128c5e843918722) (w 0x33fc2b081c88773 0x32320e4c5970b3a 0x4545e844a38612 0x11c468143b98772)) (q (w 0x1d0621a87408b2f 0x9c45e2807b1315 0x262e36e8cc880f7 0x214a5e3c53f1039) (w 0x63c56d475f8ebe 0x13ae0c784ea90a7 0x23f256dc25d1b8d 0x15ac4c24bcd8d0e))))) (q (q (q (q (w 0x152c5d54bd18c52 0x2f6616b875a9757 0x84e78981010425 0x3b325efc60f127d) (w 0x1c44351485390a6 0x2c2c36b47118612 0x12fc371866b0daa 0xf6c50e4b0b8aca)) (q (w 0x151a1edc6410c8a 0xf3c2c9859b031a 0x14cc06f454787a6 0x2fd66ee882e97cb) (w 0x30523b2c1770ec9 0xcac4054bf7836e 0x2a4e3368a929017 0x22da600c671116d))) (q (q (w 0x30562e5866b0ac2 0x2e0a60bc23917cd 0x2612611ca2d12a6 0x19c42b588cd0832) (w 0x26161ba8a72919b 0x30be214854f0af9 0x1b44324867f1399 0x39c29e848a8c93)) (q (w 0x30d60738cf6939b 0x4b2246c6610919 0xe4c64c4c3780c6 0x4c46f0812a9873) (w 0x1d663ac8e28987f 0x237a2c7c0910b1d 0x3cc41648df8662 0x314e2b18d0098a3)))) (q (q (q (w 0x8d631282350da5 0x39c29e83710921 0x1b4e2f586a686e3 0x30861e985691841) (w 0x1e4a140c2811059 0xd3c1a982231e32 0x317e27f857e8f27 0x2cd2388c6550e21)) (q (w 0x345c6f640f381e6 0x190a24fc297093e 0x50a59ac611167a 0x125413a80c71482) (w 0x1f4437d87230aaa 0x2cd46fb87470e96 0x1a0452c849f0766 0xb1224ac40f00b6))) (q (q (w 0x81456842c58702 0x1f460bb8f18893f 0xd4c5f681fb0b65 0x9520fdc2fb15fa) (w 0xc36492830d086a 0x16ce4aa842f077d 0x11ac1fc80c50939 0xecc1da86fb0b4e)) (q (w 0x33e459a8e0f1c46 0x17420786810c22 0x10bc74f43f980ca 0x103c1fc893f061a) (w 0x1c040628db0861b 0xecc12a874b0e8e 0x126448082af0936 0x1a0418684690aaa)))))) (q (q (q (q (q (w 0x20b2186c06500ba 0xa6c4164317862e 0x3be077882c8537 0x20b206ec0dd1059) (w 0x3a441640e181c2 0xaee15d882c81d3 0x20b213ec27d1059 0x9fc41642918522)) (q (w 0xc46188882c84ff 0xb4a0d4c1a91059 0xa1416642d3850a 0xb3e14282ce859b) (w 0x20b20d5c2850355 0xc64416431b8636 0xfe64fa882c8633 0x20b2235c92f1059))) (q (q (w 0x263c416449b9336 0x24be592882c893b 0x20b24aacb871059 0x2de4416498f972e) (w 0x27d65a0882c9337 0x20b2493c9271059 0x304c4164947928e 0x26764ce882c964b)) (q (w 0x20b25a0ccdd1059 0x23bc4164b79992a 0x2416482882c91df 0x20b25c3cd0f1059) (w 0xa146c64b6396c6 0x304e73b882c972f 0xb7a1a5c34b1059 0xa1477242df850a)))) (q (q (q (w 0xc7e18f882c98ef 0x27f263fc28518fd 0x2f2441649fd850a 0x2c5658a882c9793) (w 0x26a089c2850225 0xa14013409b850a 0x3de14280f6804f 0x20b2142c6991059)) (q (w 0x2dec41644a18942 0x3b6076882c8d33 0x27fa079c0f31059 0x222a416c017002a) (w 0x3082447c88f0b96 0x4ec2cc49ff8982 0x102447e413b8b26 0x2dee34086c11182))) (q (q (w 0x2ba2646caf70259 0x38841474c9599c6 0x18d433d83f09933 0x79455783bc993f) (w 0x168607185a0955f 0x22da656c199051d 0x32e265bc1531bae 0x2cf47084cb99b86)) (q (w 0x36243208e0705aa 0x388c5528add1bb2 0x1da436b4cbb8d02 0x12723b4c66f0db6) (w 0xf142d2890705be 0x110c2b2855b1aaa 0x12f45d785ef0832 0x1e3c12186e10ce2))))) (q (q (q (q (w 0xc4414d4443902a 0x355c600455b84fe 0x15942cd8c29198e 0x12d423789708b37) (w 0x241e3388b9e8b4b 0x36f456c80c91901 0x8342b2867108de 0xbd457340c9896a)) (q (w 0xe646438a1492e3 0x1e2c0ea86da942b 0x198425586290ba6 0x7561cc86750952) (w 0x174e1af8e9d0e01 0x1e2e2f68dcf1565 0x238a369c50f0da5 0x149c0f448e39866))) (q (q (w 0x12dc5944ab38ac2 0x27f42d64ae788de 0x1224248866501d6 0x325c54e8e2893fb) (w 0x2212594c17f0f02 0x2ee46084b9f9836 0xf546a684b0975f 0x2ee660d852f0a46)) (q (w 0x256c1e28d55154d 0x2f0c2b1846f06d6 0x148c25e83d5198e 0x256e5dc8c1b0a5e) (w 0x25ac6ec841112f1 0x1a4c2b486d092f3 0x17d42734aa78ce2 0x312467d895289cf)))) (q (q (q (w 0x17d623784b51a96 0x16a25dcc1330955 0x161425945a98aca 0x6646c14585895e) (w 0x30a652f85829803 0xe523aec75d0f7d 0xe56240848507c2 0xbfc17e8bc71139)) (q (w 0x2f1e1f185f087c3 0x320617f86a517da 0x211a643c05903cd 0x8bc4cb4cbd966a) (w 0x934321822f8456 0x1ab635686049987 0xab401e82790219 0x1c540db8b5112e6))) (q (q (w 0x1c56198874714aa 0x2f1e0f58bc71c15 0x69c2d6821b0061 0x332e6ca82ce8437) (w 0x212442a89770b1d 0x22b43298b308b1f 0x65c3b18289089a 0x113600986050b5a)) (q (w 0xccc1ee843111a9 0x32446fa865315a2 0x16e412e8e0312d6 0x113444b88990c12) (w 0x1ec429988a68863 0xf84009899505fe 0x163c42084fb0862 0x11841d6883d09f6))))))) (q (q (q (q (w 0x42c1e783790bae 0x3c332821b1996 0x10641cb841712be 0xdac1e285db0b9a) (w 0x11bc63c88c90bbe 0xa6a20bc4cd0cc2 0x105c0d4831f0d5a 0x257c007810b0436)) (q (w 0x199433383cf072e 0x232426685d7078a 0x2c0a10dc36b18f2 0x1e9218fcbf715c2) (w 0x1d7c409857f0a9e 0x1e0220bc8491096 0x3cac182854f0822 0x21bc45188230afe))) (q (q (w 0x2b9458144319132 0x65c20b8431063e 0x4f441f85ad02ea 0x13ec29e853b07e6) (w 0xaec5928b4501da 0xf5c2eb85df0cca 0xeac028847107aa 0xf142e6846f0436)) (q (w 0x31e446484cd06d6 0x82c05c819481db 0xfcc09e85ad0356 0x34d4243853d0a5e) (w 0x11bc1d5804d00a2 0x13341b583c50b9a 0xf5407681131192 0x199463c84710436)))) (q (q (w 0x368445340b98bbe 0x17043d8834f1a7a 0x24dc76185710dda 0x14415b81370652) (w 0x18042fe82cf0756 0x42c01381250bd2 0x14c07681130172 0x173410d83d50756)) (w 0x177c1e285db0bae 0x199c32e84cd06d6 0x232423784710cca 0x2798f2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(9,139102516093015),(13,270245116848054277),(14,544758906216522944908151144581),(19,959382733066936473),(20,15503646772),(21,47152682302493003382161436),(23,108312969494662),(27,33852062992223840661471248),(39,9408852905719624179910),(42,123155772473377),(52,4899151889),(56,74355948493304302285168775),(58,534838459797035636284502196369),(61,215419702752330950350376943620),(65,7969916788280344584325),(69,900812294652584073),(70,68725986992188),(71,1148557009912176828),(72,8120885333),(77,5111711973283449530799767854121013),(78,14228070487),(82,62871743399174749788635270),(84,69823015288879),(85,8486403041664314974233),(87,1139528367697231896),(89,8389304349),(97,12282306612),(100,1148557008301646037),(101,1139547610023682263),(102,14362288213),(104,8523382169133892935827),(107,968374535534575763),(109,5192923324204900924559546804740137),(110,86321663205428),(111,990910679572783251),(112,117107988783156),(114,534854480019500388186961190964),(116,84122639835188),(119,86321663090740),(120,117108525670534),(121,66498779175494311507755060),(122,16980295892),(123,702645114753835061),(139,12214247453),(145,963853893275656326),(146,8117526769666905841817),(157,9445746397716005126297),(162,9371648620262064889941),(163,563001636575420442),(166,4990022472863264430258459691393032),(167,572025878998401077),(168,68722228437009),(171,68010047270111171421732997),(173,508960089374457885),(174,66498963579883003948712076),(175,1646712),(179,66800826099900788803485832),(184,66498963705999737574629509),(189,34087612162065),(196,37480242588286357860892700),(206,12215091253),(209,37782510945688110338900000),(210,572017632728244265),(212,11074052148),(213,774711505958502453),(224,10469187606),(226,9335178530960543686844),(227,4686036006255144190012),(228,77380661308244735986761873),(229,77380144799411771899355281),(232,9076811516241478590662),(234,77077544396112542662516937),(239,16979255381),(244,77077913344508114605678737),(246,1013428127953821748),(247,220455974060076),(253,68723033874464),(255,68727664525357),(257,5172633493306766826251792895574064),(259,1974374),(262,1148541614467752086),(263,534850851397385166723711402130),(264,88859811125186252303917062),(265,1480766946375792021628752140361746),(266,37480869804611960045961244),(267,9408979023552627572951),(268,9408979023552627589277),(270,508939745993400345),(276,572013781216280623),(279,61026586763311),(280,14646962521644095184919),(281,1035925232349929606),(282,633902378359595188228338614447),(283,8322211925),(285,140204713058492),(288,77078097798420454123036742),(290,16040190086),(291,307043285955822447420793798700),(298,563012081197359145),(299,74357129229057803178680328),(307,1819516375891632160),(313,483381),(317,27203967257159742351622150),(318,12282388532),(319,12550823988),(320,12013690932),(321,1139528367697477686),(322,1013430326977044532),(323,3800421132488487018521),(328,12685041716),(329,38387859344250806005465113),(330,2576135916889267167259876921819180),(331,572025877320769606),(332,68010268698602297355346065),(333,846774597487591476),(335,9445881516150320717996),(336,11342749748),(337,34155475169369097972744221),(338,222105577119788),(343,69827377741871),(345,1035947224730230935),(346,8117414155484079988869),(348,9335137992517186986129),(349,12282175540),(350,34088417468441),(351,50583239622709),(354,4685936913317500477465),(355,16711491636),(356,10469253145),(358,100066833662005),(359,136351657033781),(361,136350717378613),(363,33539064520742),(365,279801652587471650594130083872),(367,5192928282312656551857600070910005),(368,3173168776439746789401),(369,1139547610023633044),(371,1139547610023633084),(372,9076811514592278274183),(373,9445881518899099820187),(379,56629077106735),(387,3136270784692700471302),(390,2576175538828948004834630107996169),(392,103916399468596),(393,9076770979995400216723),(394,139100905914525),(395,103915459944500),(396,139100905906228),(397,139100905775156),(400,12281348136),(401,572010482681225241),(402,1013428127953748101),(403,66498963746517840032841861),(412,216195324652363781),(416,9445881502405955821775),(421,77078355872641819284504604),(428,38084963779533401053650969),(430,1148557009912299708),(431,17531453724441157293981700),(435,1139523419156750481),(438,7969952822025367265413),(440,972894631258988697),(443,8301994186211859808392),(453,508935897702727709),(455,900782054391398432),(456,6612318096553315727870111797805062),(458,2576135918400793430707230954848280),(462,463901001746030614),(464,8302007728900203028615),(465,508960087763918877),(466,1153060607526371541),(468,8301958159064376705157),(476,8523395679932774555780),(480,9445746396616157946009),(481,139096341798996),(485,121502545084448),(486,224306412503116),(493,279807093676073700546348187692),(496,8154424768003639320629),(501,1148557006959247517),(504,9150665986597812772881),(506,5839167517),(508,103915527053364),(510,56630687965263),(515,38387453479846891496267846),(517,563017030140862524),(518,968384434159108228),(519,572019280922140745),(520,68725852823612),(526,1787969186388189202),(533,436900846203306001),(537,563003284902903825),(542,51682885181459),(543,831929559901807477600748306448),(545,5172640919135090053105432059625624),(551,5192918373956085552022920585994445),(555,77380144799411771899830473),(558,29139809837073),(565,7969952822025031721012),(566,14757823148216879308818),(569,436895898267099168),(572,1842012383460196377),(582,1130522268021588116),(583,631424986754742959876469121207),(586,21104030014086741649686830087330144260),(589,968391031027605556),(590,139100905914420),(591,4685981958108189401125),(592,76472859846120726573711412),(593,309503447969474753250602401796),(594,9408852906269715611783),(595,10805035056),(597,999917878962077846),(600,1013428127551529110),(615,136903762026520),(616,8855396532612066312278),(617,77380439947315850935247001),(618,123705863905296),(624,1787976884513071108),(625,68010268698602296885616785),(627,1139543211977121980),(629,77379554481080116186423441),(630,121508518387858),(631,628947897159993720095716720790),(632,1139537157682937943),(636,9663946777),(640,14905478148554867605533),(648,1639371844329447468),(651,1112515566226948150),(654,3542202751401538994252),(655,68010194893611054184792209),(660,1013432526134952140),(662,1139540462795194525),(675,5192920848324896140774745310879897),(685,842263300809064500),(686,12913288357382778961998),(694,34155733477830424946540573),(706,77682560721752317327098006),(707,69827377635407),(709,131953946140840),(715,986407079945412756),(717,77380661308242536896733344),(720,59243416400322270162124933),(722,8302025744948517314766),(723,56629546967087),(724,77380661308242536896782496),(725,53332622835729),(729,4612235519709502054408),(730,4685909891720541560857),(737,572019281995685929),(738,65289410570969868984828037),(739,463909248217456662),(744,68723637968928),(745,8214556646256115929675977248096260),(759,77078356133924276428005582),(762,9335160510514854535318),(763,77380661380295732351074477),(781,110621398517234025747955790),(787,10469777441),(790,4564091872093495685051753457516701),(793,123709756711113),(797,74356280566225577106915463),(803,68725986992210),(804,42540468488705584999568901700238418012),(815,554003234219024457),(827,8523395679382079217814),(836,53332488560657),(837,1315081331319046148),(840,1319588229816950830),(843,37480722203628425615679529),(844,959370085729984564),(846,68727731888181),(852,414377900197355526),(853,499943544405434376),(861,76473450434699700238286993),(867,1148541614467260563),(868,15053106176229332672544),(869,572025878663061551),(870,4990042282926540199340384112410758),(871,563003285440167961),(873,563012082338471996),(875,1153061708313116862),(876,13825794191),(889,10268082216),(890,213856219611140),(891,216055242866692),(892,14362312789),(893,218254266122244),(894,6509764616),(895,213858904293420),(896,222652312633348),(897,3318039),(898,224851335888900),(899,508963389318750249),(900,21761550277852453192908804),(902,11953868506118054551622),(903,3350793),(904,563017029201076269),(906,172882053839338143529901008860700159057944),(907,240189082819691435953056456774),(908,16979533911),(909,3350807),(910,508963388110798895),(911,138544975421525),(913,3318043),(914,3350811),(915,1143993478645817377),(916,1315080231606091780),(917,6510272597),(919,3219749),(920,3252517),(922,3350821),(923,391851654649405462),(924,67103315993873461336522897),(925,3252519),(926,572019281995743270),(927,4612194978517299568665),(928,563012082338439197),(929,216057927548972),(930,222105442885678),(931,217707194990636),(932,213861052039244),(933,222105241501740),(934,224854020571180),(935,436900846203641888),(936,123315045791160495952724012),(938,2271852728392916064217720206721040),(939,216060075294796),(940,14905541237433698844704),(941,37478951172067865758367772),(942,2990397),(944,8523409190181364228249),(946,85771570913305),(947,563003285104205849),(948,631424382291869186307911303358),(950,255041945181172799619350069264),(951,3252549),(952,77380660758732454326886425),(953,3318085),(955,3187015),(957,3252551),(958,3318087),(960,222657145061452),(961,9445746393866841956512),(962,217709342736460),(963,27381252195),(964,62128917299217),(965,309519165997400627436425879556),(966,33853465129440271045066768),(967,1148557009174143191),(968,3318097),(969,3320765255824123011104),(970,8302039254097997709509),(971,15053007084392475664460),(974,3318109),(975,117108257234972),(979,3318111),(980,88520954478620),(982,77078356160951921304854741),(983,572019281593229374),(985,2213848004917117108228),(987,2213848004917117394950),(988,240189082819655403304323792905),(989,3285357),(992,1148541615004664012),(994,69822142816288),(995,140202833862860),(998,68722496970784),(999,56629546836000),(1000,29140078272537),(1001,1157565307067269232),(1002,9408924968811891458255),(1003,544757998046121431976292982854),(1004,563017030140936269),(1007,62871706577752443885592718),(1020,74357129228998971589320742),(1021,572019281996005446),(1029,213859239911468),(1034,1148557008301646014),(1046,46732801024005),(1057,76473708756679523212951740),(1058,553996086185402441),(1059,2576175538829759720132764454305838),(1062,1646704),(1063,130302598029444),(1064,67103352950395507508174889),(1065,633902377437140877203553362065),(1067,562979093835259945),(1068,121510330744989),(1069,8389492795),(1070,27203967257159742553391108),(1071,15053106167432971141196),(1072,3394583758416938008601),(1073,40135865606151),(1088,68010268680586249578455185),(1092,1139533865389334624),(1095,116556286443604),(1101,4612235519709502054433),(1115,77380661402831324217852123),(1118,463922444504809545),(1119,463924093772251215),(1120,69827377741886),(1121,1946361878),(1122,563012081533165641),(1123,69825297276990),(1124,110511187443849),(1125,4026982453),(1126,77380661434343326463181007),(1127,463909248217432086),(1128,3136297815087563980804),(1129,4685936895723972141081),(1130,4575283464424686731308),(1131,572024230469492798),(1132,1153061708313116883),(1133,37480131907821365579317276),(1134,4685981958111478079561),(1135,69826370789398),(1136,51682885394454),(1137,66498890031621679220957318),(1138,4612240023311276949550),(1139,34088551882774),(1140,1842020079102066713),(1141,6174728277),(1142,9408839395470833500310),(1143,968391031362986036),(1144,3557179421),(1145,68723637919792),(1146,1148557009912430812),(1147,77380661380305078804144288),(1148,633902378359595112352035946518),(1149,12684025909),(1150,3542202753600629358668),(1151,572025878663061566),(1152,4685981958111276752969),(1153,1040449724912705683),(1154,990910129816936500),(1155,9408839394920943370390),(1156,1013428127148482695),(1157,77380661380305079072579744),(1158,1148557008301686972),(1159,77078356138419077612617814),(1160,3557138473),(1161,86321931657268),(1162,3172948079714691497988),(1163,436895896790343705),(1164,9335137992515777699993),(1165,3691421732),(1166,626473224678613065226743316512),(1167,572013783632502857),(1168,990909030104375449),(1169,140202699579596),(1170,3320765255823988736044),(1171,117107988676660),(1172,9408695262138332397718),(1173,12818186272),(1174,15089679859869974413318),(1175,9335025395928627650612),(1176,9445872508950931939516),(1177,9445872508949925167261),(1178,7969952819276588228755),(1179,140200551833772),(1180,77380661366794279854874822),(1181,572010484829167641),(1182,495452590437032015),(1183,37783101318059662709833774),(1184,1139534415481462938),(1185,139103053660317),(1186,46733808074805),(1187,9445872513899069415476),(1188,631415919036265033522105000068),(1189,51133398310982),(1190,118207768879236),(1191,100615582834820),(1192,51132458672198),(1193,119861063303365),(1194,9408979020803646873652),(1195,117106310848599),(1196,7969952819276588228756),(1197,123709488275657),(1198,76472860098354195905847430),(1199,117108257235078),(1200,64987179116064012466552977),(1201,62126568054816),(1202,572019278774345760),(1203,802219301633099083632540696625),(1204,9076798001594171539609),(1205,69827377725500),(1206,69822679744544),(1207,1139529467276443853),(1208,224858516987950),(1209,69822679760934),(1210,86321931657350),(1212,314474552452552297287644577820),(1213,9187478466036428349572),(1214,2089231806845254059076751081005060),(1215,33854018585810625662386222),(1216,572010484828921881),(1217,4685936918815998140457),(1218,972895731307413637),(1219,900803498021822473),(1220,563012079385419817),(1221,9408979025203304317148),(1222,3320792278522472734724),(1223,1148557009375043636),(1224,9298113844446847803421),(1225,4132561606655657492524),(1226,572010484829143110),(1227,34088551882790),(1228,62871706505693199774892168),(1229,8117535783463230349364),(1230,86321663098932),(1231,436901396831920160),(1232,1148557009375469774),(1233,508967237542551593),(1234,69827377856604),(1235,69822679785510),(1236,53330340872217),(1237,68725986730013),(1238,9408979018604690989262),(1239,8389361717),(1240,508960090381426720),(1241,140204578291884),(1242,68723033899040),(1243,4612194978515151822873),(1244,62125158744072),(1245,68010268680581851062206621),(1246,4169401049959085973529),(1247,100061396803607),(1248,30240126844950),(1249,68727664943149),(1250,508960090515644448),(1251,572025879736582199),(1252,83015275585544),(1253,4990044759106894406187790411268144),(1254,7969952822025635733657),(1255,8389058613),(1256,16711606324),(1257,103912238432348),(1258,495452588758982663),(1259,62126098341920),(1260,6174711827),(1261,8523368657784918974599),(1262,10133700633),(1263,2287643987311497232388),(1264,436900845800595473),(1265,4132561614353581309996),(1266,53332152868889),(1267,572017632124248097),(1268,68725986992181),(1269,508960089106333764),(1270,495452588020785190),(1271,68726725247061),(1272,328801260268757017),(1273,77380661402831324217827543),(1274,74960337548573631176671284),(1275,68725181480989),(1276,1013427027301343385),(1277,77380661380305078736838828),(1278,4787193425368933242347324710264885),(1279,631423777459965944126303174809),(1280,13429734148748377497644),(1281,2535578531971291479010751478612009),(1282,140204578554060),(1283,1139548159443697837),(1284,1139542655241158743),(1285,29140279623709),(1286,68725651234869),(1287,69825297104947),(1288,4132561604457372418052),(1289,1819516376025833504),(1290,69823436044572959950012569),(1291,46734747705349),(1292,122610378350624),(1293,328793011515498503),(1294,34156250045217882449068076),(1295,27203967239142594794635270),(1296,4649079440771954163756),(1297,117651435364375),(1298,6509764630),(1299,6715317457704702353462),(1300,38387896282777701094899756),(1301,68725651447868),(1302,139103053717710),(1303,572010484829126688),(1304,255033179546553311831286497284),(1305,3800421132487614603289),(1306,1148538315999994006),(1307,62871780468309880617443461),(1308,572025879400980509),(1309,68725651243061),(1310,12214837301),(1311,16912924725),(1312,68723033915421),(1313,68723168157725),(1314,572010485164728400),(1315,131954817900625),(1316,990910679572783237),(1317,1143997876691714056),(1318,4685909896117984157740),(1319,1144030862041358423),(1320,1144031967324389497),(1321,14363033721),(1322,33854018585804027250196524),(1323,999917329071923353),(1324,563017031214342189),(1325,4649007398023202455628),(1326,963886878959804444),(1327,9664471073),(1328,53330340814865),(1329,16711360566),(1330,1080917243191697440),(1331,508960090515800137),(1332,16711360564),(1333,69826370822199),(1334,9445746397715198877729),(1335,4990022472863264961743147158880390),(1336,7933059328923166031904),(1337,972895731307806868),(1338,74357239914028594380767382),(1339,77380144799410672321093833),(1340,88520953921552),(1341,328789163828887577),(1342,60480052420678),(1343,98531513046213137300832328),(1344,572019281995890736),(1345,508946894765039624),(1346,56826376431345253139759244),(1347,59927410679853),(1348,1144046259566682280),(1349,117657945956485),(1350,69827377405997),(1351,954848891298914397),(1352,8523409190731657134287),(1353,9187491979034535583942),(1354,972895730301067411),(1355,118209782145156),(1356,572024227046481959),(1357,38387490413869084560539692),(1358,24741763350557),(1359,495452588557656105),(1360,67627347927110),(1361,139654687866952),(1362,69827377872990),(1363,1153061708313092311),(1364,9445818456958974992544),(1365,1139537163924217958),(1366,972894631594598548),(1367,4990062091780815136696132941717512),(1368,105013561794608),(1369,9408924968811823866001),(1370,9076811516241478590614),(1371,508960090381426713),(1372,572025879736934494),(1373,7047444454062500708488),(1374,77380587521266241387331744),(1375,136903762042976),(1376,9408852906269715513494),(1377,68725651185693),(1378,38387564173826530413551648),(1379,463918595878494230),(1380,68009493737162027396350088),(1381,495452589698654246),(1382,539807146797449369332682391687),(1383,9408852906269715611798),(1384,572019282331623472),(1385,62129655373872),(1386,131951059410985),(1387,6494006103054195196039),(1388,9335065929974743187604),(1389,508960088367898649),(1390,69827377872958),(1391,1134992877668343840),(1392,1135007172124975158),(1393,77380661402831873436532908),(1394,1135033560404377661),(1395,1148536116775346377),(1396,309519165997544756919897989124),(1397,138004548583588),(1398,110621398472192531379150926),(1399,3136320334185749331972),(1400,508960089106317320),(1401,31131979875570177766735876),(1402,9445881522749001294014),(1403,1787959290313760772),(1404,69825498669118),(1405,40878142403238241520247975905333608473),(1406,7315234848),(1407,19042611016973841802141704),(1408,62126433706001),(1409,62126433837088),(1410,1892424),(1411,3173083187703512612868),(1412,4575283472122610548780),(1413,9408960997608574746814),(1414,34088551653395),(1415,53332421550148),(1416,572010485097168925),(1417,572010485097603104),(1418,9408979012556504358964),(1419,37783101264014815430705177),(1420,1148540514956067020),(1421,539798683504857145109157920908),(1422,563003286044188752),(1423,563009333156831302),(1424,463924642386993193),(1425,65289669037080275546341511),(1426,990909029500002356),(1427,309512213788597724866498904108),(1428,314466089750377500405987090461),(1429,69822679752751),(1430,819740898182479925),(1431,14831755346),(1433,508960090381459488),(1434,572024230469304367),(1435,7969952822025702842501),(1436,16911884341),(1437,9408965508355497582782),(1438,69827176046639),(1439,69825296998447),(1440,9335065929424986906676),(1441,436899747497435216),(1442,117108257234996),(1443,1040453574143418569),(1444,9076798001594171465878),(1445,1148557009375387855),(1446,12282175528),(1447,9408979020803647135934),(1448,463909248687333417),(1449,68725651120160),(1450,8389361723),(1451,56631425687559),(1452,22542136057861),(1453,463924644064911433),(1454,4169401060405856100425),(1455,105007051849766),(1456,83569393541149),(1457,1153060607123234868),(1458,69825297080375),(1459,8523595835),(1460,47834460512309),(1461,12684083232),(1462,360328107062009881),(1463,572024229395554336),(1464,69827377455136),(1465,40134926139417),(1466,247720521641435143),(1467,981899631423725713),(1468,1148557009374912564),(1469,38388006891177951707627582),(1470,972895727079120967),(1471,572024229395554366),(1472,69826370846779),(1473,1121517267924459716),(1474,1148557009711145185),(1475,1153060607525888052),(1476,1148557009375428796),(1477,9076653868811559428119),(1478,1837521980522930254),(1479,563012078579982361),(1480,68725651497020),(1481,222105241526313),(1482,69822209974304),(1483,103915594154037),(1484,4648863265240792809516),(1485,9408947493957323702462),(1486,7969961829224622252167),(1487,9371936899574268936264),(1488,38386863166017186210103340),(1489,62128917020689),(1490,9335115471767049961629),(1491,572025879736737840),(1492,116004651442244),(1493,563003285842878544),(1494,314470926228473253214082777141),(1495,4990007617582904262690735348285575),(1496,68727664812061),(1497,1824027674583752780),(1498,1783495277937418316),(1499,1121517267924459668),(1500,8191327264457341804697),(1501,563003286044188704),(1502,68725987065885),(1503,9076798001593969074199),(1504,9297978721614351212598),(1505,981902929958609095),(1506,279256165937225769),(1507,13429792697192867651637),(1508,972894630654926900),(1509,1080995317645164735),(1510,38387933104204405648506956),(1511,8191327264457543311495),(1512,77380661434359820211380431),(1513,66498484090639526938181777),(1514,1148557009375371469),(1515,14631403599),(1516,307027567890899491850291560476),(1517,436892599463739424),(1518,9371905340287721914396),(1519,314474553079813667132507897902),(1520,56628540227631),(1521,2089231806845254059076751080964100),(1522,1013428677709635731),(1523,7674638256168252850309),(1524,1148538315999994054),(1525,5172623582532897679568312717508646),(1526,68727664902197),(1527,1076486768202145926),(1528,633893310382759229058416877628),(1529,123709890928846),(1530,819724959559327847),(1531,508963386433019940),(1532,53332622876701),(1533,572010483016982553),(1534,9372080965826292457557),(1535,9445881522748464226476),(1536,490921499461754888),(1537,563003284903239712),(1538,8191327264458147291289),(1539,4990042280206309504225034221305990),(1540,508963389319012425),(1541,572019281996005438),(1542,8301759996829528211484),(1543,463893304023654407),(1544,9076770979996407218326),(1545,76471273272983254901096476),(1546,9445881520549575532763),(1547,72240992355726661814173829),(1548,232759931426677612220204130308),(1549,120960709206217),(1550,2039910),(1551,563012079989465129),(1552,77078097834465200302645448),(1553,9335174017465445949646),(1554,8523368657785120546951),(1555,4612194978516762697760),(1556,79171347513424),(1557,6376087637),(1558,990910679573217413),(1559,508960090381541455),(1560,53328260309014),(1561,8117540287063193264261),(1562,959382182841000089),(1563,40133852315653),(1564,65289927291497307480203399),(1565,8302025743298712903840),(1566,9445881516150522241214),(1567,1787969187931750425),(1568,1076479072627450006),(1569,1139542110183596189),(1570,4990022472863264430258460295430169),(1571,77380144799408472895103136),(1572,9076770979996205965462),(1573,1013431426824708302),(1574,972894631594926228),(1575,9408879927867479834831),(1576,117108525670452),(1577,75264524615085071064031439),(1578,69827377741879),(1579,572024230469492791),(1580,1013428677710028948),(1581,9076798002144061571207),(1582,34088954470432),(1583,563003286044237856),(1584,633902378359595187678180262094),(1585,633902378359608698477062373582),(1586,572025878663061559),(1587,3691421725),(1588,1139528917520195737),(1589,1130525566757953671),(1590,1013427027636887700),(1591,105007051874326),(1592,138554573168781),(1593,572025879736934462),(1594,77380661308244735987212496),(1595,860291444220592181),(1596,117111478493331),(1597,69823015346224),(1598,9408852908469007302810),(1599,5756068781163868618805),(1600,13429792702691700809772),(1601,633901772974231070992236191904),(1602,6936696433976968110220),(1603,216195324518277127),(1604,69822679760918),(1605,68723033800733),(1606,1787959290313637892),(1607,1787969185918369801),(1608,62129789599785),(1609,69827176546359),(1610,2535581007851886648687804327264297),(1611,53330475188253),(1612,46733271146501),(1613,4990042282019735149658621567631494),(1614,9076622340864584368191),(1615,544997682218082321),(1616,130299711848496),(1617,76473782453516195873660961),(1618,4648863265240792793127),(1619,7932955736241568268438),(1620,140204713058524),(1621,68010268667072701447536797),(1622,32988905971753),(1623,139653010940109),(1624,12012978229),(1625,30829748465705265861550086),(1626,8301958157414907936913),(1627,633902378211994207990228148370),(1628,32946733884750300218564654),(1629,572025879736991852),(1630,21104030036377521703014940302641840186),(1631,10201341985),(1632,563003285440069692),(1633,4169324478868675223593),(1634,13429720619805472890917),(1635,123709689569481),(1636,9445881522749001416924),(1641,131957436235919),(1642,83568722632727),(1643,14905541230836494802976),(1645,9408852905718818726041),(1647,118211795820692),(1648,1148557009375518910),(1649,37936372719621),(1650,1139548152262303761),(1652,8302007727800892760217),(1653,9261373532570748764310),(1654,1004372544080191591),(1655,572025879535558743),(1657,129756533653668),(1658,307043285439372167850207289372),(1660,572024230469156911),(1661,9076811514592278274198),(1662,508960089911697440),(1663,9445746396616225054880),(1664,75264524615086170844102863),(1666,77380144799411771630887057),(1667,1139534415213011092),(1669,9408979023553500029150),(1670,1819524076835577909),(1673,40134926082070),(1674,391853303446970393),(1676,463918595274121235),(1677,56628540219439),(1678,495452590436966473),(1681,1139543212782469326),(1682,9408924968811555397777),(1683,6644531285),(1684,3557171245),(1685,4649011904371877331020),(1686,1148538315932745878),(1691,69827176136751),(1692,1747425245675167748),(1693,563003285440143392),(1696,309519165997522238921828179974),(1697,1135030266232430748),(1698,9408852905719624155286),(1699,77380144799411770892746909),(1700,62127776063527),(1701,1139534415213011140),(1703,37480869867659605177909324),(1705,999917878961823879),(1707,1040455223679312073),(1709,38386900045993434027507756),(1710,4027015221),(1711,123709689569425),(1713,53332622811168),(1714,2068956826090948387987620001529860),(1715,9445872513899806834720),(1716,9076798001594171441305),(1717,1144037465621504206),(1718,463924642588205063),(1719,17531416839961858464342022),(1720,1148557009912447198),(1721,15053115172981817532478),(1722,508967237542551600),(1724,29140078370845),(1725,1819487238497837088),(1726,436896997912944708),(1727,495452587550908438),(1728,999917878961954963),(1730,67103352950413652806238343),(1731,29017651170518961356374044),(1732,572024230469533775),(1733,5192928284427686408865239228973212),(1735,1783478785128718412),(1736,13503521126143398363185),(1737,68725181423645),(1738,9408965508355497320620),(1739,508960090381426717),(1740,14647093140879649087558),(1741,990909029500002437),(1742,572019281995808830),(1744,68726724984885),(1746,463904850171043881),(1747,436899746758762513),(1748,8389492789),(1750,463901001410486280),(1751,2324505951910792208401),(1752,1787996129121157170),(1756,77379554490085665703985309),(1757,572008833883758630),(1758,1139534415213011077),(1759,252558206272996199300352745478),(1760,572013783363805225),(1761,224854221955118),(1762,9408979007059282010313),(1763,53330475089945),(1764,572013782222954537),(1765,9335137992517053087797),(1767,161082346160172),(1768,68726725238869),(1769,1004372540053184550),(1770,328789163828871193),(1771,122608030015634),(1772,69827377856572),(1773,69826371108919),(1774,572025879736934455),(1775,14160724053),(1777,124257968168997),(1779,68723436593188),(1780,34088820334630),(1781,572024229798355023),(1783,74357129233564145680179283),(1784,4686022487208381456452),(1786,8523726907),(1787,8389091381),(1788,98531217821736868141146180),(1790,572010485164662857),(1791,283753167957860360),(1792,122602056712224),(1793,62126568210473),(1794,105010944245801),(1797,68726724976693),(1801,68727060545581),(1802,508967236401504301),(1803,62129789599789),(1804,1013428677709635717),(1806,463918596079820822),(1807,30829748429675369062522886),(1809,563017031214809165),(1810,10773173287763390390276),(1811,108308271325257),(1812,222109872152620),(1813,11953868502269360668676),(1814,572019281995743291),(1817,67627347927078),(1818,1121518367771648213),(1819,37782363340203724858834988),(1820,3800452665382795665449),(1823,56631426015279),(1825,50583239729157),(1826,508950742452011053),(1827,53330475032593),(1828,53332018634781),(1829,47831507476487),(1830,62128782958640),(1831,62126567923729),(1833,1783487578738401321),(1836,1639378441399410732),(1837,1013422626637553797),(1838,572025877991931983),(1839,30240126607365),(1840,12214304821),(1841,12839492374438441771036),(1843,68725584339004),(1844,727939572700690847966047551493),(1845,1013431426824650909),(1846,123709890871453),(1847,508967237542346769),(1848,1783494178157273166),(1849,9335047906772287815708),(1850,247727118711201797),(1853,123709890199580),(1856,30240126869509),(1857,1085491219885859022),(1859,68009641311112967805321352),(1860,3557064723),(1861,572019281996005431),(1862,9187514462393827377205),(1863,77380439947316950446899353),(1865,62129655382033),(1866,418863904819781661),(1867,563000536124137532),(1868,1315105520574857220),(1870,328789163828887559),(1871,62129655382057),(1872,19663732835),(1873,77380661294669605875671081),(1874,139103322218702),(1875,9408979020801432281245),(1876,9445746397715736690721),(1877,2213848004916915970054),(1879,1153061709319610556),(1882,53330340872221),(1883,1955562059937267892228),(1884,1008892084880678937),(1885,1974392),(1886,1148557008301424797),(1887,85768417288277),(1888,633902378470275652120437309614),(1892,2039880),(1893,1153060609606656157),(1895,572013781216305193),(1897,12214853695),(1899,53331213230105),(1902,222854899623056136559195734025),(1903,40134926114841),(1905,508967235126427693),(1907,38085258954455229361668140),(1908,29140413915141),(1909,85772108308513),(1910,572010483016982557),(1911,463901001544704022),(1913,224857711657009),(1914,77380661434362018832048285),(1916,1892472),(1922,1819524076029780000),(1923,69827176570927),(1928,75566055071188231870718099),(1929,222105442828317),(1930,369324308247527443),(1932,3557138464),(1935,119860794851527),(1937,53330475188249),(1939,77380661434357069687218333),(1941,1819484488779169821),(1942,7674732831760427630725),(1943,69825095983126),(1946,571987392802971689),(1949,436891499951816733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b42029c3e70a89 0x190c30488410de2 0x228445187e904be 0x104c2e68c291096) (w 0xf542228415088e 0x198432e84fb07ce 0x11c40138cc70846 0x1c1a05cc15f0cf6)) (q (w 0x35e414587b70ca6 0x2284451881f0616 0x1c1c3d940ed9096 0xa2c0cc819b0ca6) (w 0x93438e410b851e 0x1a7c5a1893e8227 0x1f6c1eb8b76832b 0x19145d5825f124a))) (q (q (w 0x207445f8113032a 0x42c18582f90612 0x204c411842308c2 0x20fc07689ab1042) (w 0x3c2eb85cd0066 0xdac05c8d9b024a 0x11c40138cc708de 0x27f40e240b998f2)) (q (w 0x19841ea8a2d07d2 0x27f435a412588e2 0x5f412f8a0a8417 0x212444c881d0fce) (w 0x11bc41e80131112 0x5f6330820b0a7e 0x22643f3825f0c89 0x17a441e80131092)))) (q (q (q (w 0x175c092844702fa 0x13341b580b90bb6 0x9c663842308de 0x2a0205cc5df08e2) (w 0x228445188a915aa 0x291439341259096 0x13ec21181250b06 0x4c3784125906a)) (q (w 0x20f409286d1106a 0x105422384130b9a 0xf9c2ed83d5088a 0x331c2ef80b9164a) (w 0x1984238846f004e 0xf8408540278cba 0x4c55588491132 0x2e61f3845f1a86))) (q (q (w 0x225440e89ab1139 0x44c0ca86448217 0x1f6c617843b04be 0xbe441088131046) (w 0x369a092ca3b1356 0x22cc3f888270876 0x3b44534125824a 0x28b4085812501db)) (q (w 0x13ec05c83c5072e 0x331c56640b98066 0x24841b586330a5e 0xdb463c800f00fa) (w 0x2c8a085c4cd004e 0x26ac4084125888e 0x28b4076883f02fb 0xcc26680b9024a))))) (q (q (q (q (w 0x13a402940b980fa 0x30e425583c5145a 0x1f426681190736 0x173423585df0172) (w 0xdb463c800f0216 0x9c61a8921099a 0x9e2eb815f06d6 0x21a205cc9ab102d)) (q (w 0x18ea076c9bf1446 0x196c5cd410b80a2 0x65651287f6824b 0x20d2105c0270fed) (w 0x26ac3fa421b8026 0x23bc070800e84bf 0x18dc55040e199be 0x126218fc6a70d4a))) (q (q (w 0x153c305838714fa 0xe5e26384e286db 0x33a21d5c759069d 0x1b9461e43e188de) (w 0x104e21b85aa87e7 0x308a20bc54d18bd 0x19ac4c54431919a 0xa2410286408877)) (q (w 0x35ba222c2fb04b2 0x8241a64447807e 0x26b212cc2590c82 0x38dc5c8444d8ad6) (w 0x37642f6845f924a 0x24c077817288d7 0x121e21a8b1c88e3 0x18fa24cc3ff0ea1)))) (q (q (q (w 0x109c31f44c7886a 0x13a62608c04899b 0xe9a14cc4c10531 0x19b425f8a9305d2) (w 0x2cd46a48e328a8b 0x31741a745718c12 0x164c2278f1e8b1f 0x2692227c6610952)) (q (w 0x1de453f45ab9402 0x2e0436087430c96 0x2cf41108e328b83 0xffc70a8e4c8443) (w 0x172c1e985448c67 0x18ee01986a88a8b 0x19e423b811d0965 0x265c01d88e68cb7))) (q (q (w 0x1b461ab84848d5b 0x1c7624283d910c1 0x1ada393c43519e9 0x1b843c788151886) (w 0x115414c47438a72 0x14945eb86a88533 0x24c2292c4fb0a6a 0x307441e45358a6a)) (q (w 0x1d7e47d86b68eb3 0x1aca2e9c5d30e95 0x1ace3468ec1172e 0x24dc31786291d81) (w 0x12ca3b1cbff0ce6 0x265a09ac4a9026a 0x356a3d2c3371532 0x2ae47118df50666)))))) (q (q (q (q (q (w 0x1a044e1860918e6 0x1e143c68d988f63 0x18542ab84068fb7 0x7c53944078b0e) (w 0x161e31684aa803f 0x1a7c4b887bf0b55 0x173e2e7882a8b57 0x23b2271c4bd09c5)) (q (w 0x12fc2b282b111b2 0x31045e5462d8dc6 0x172c25f862d0562 0x18b628589ee8563) (w 0x219a3f4c331029d 0x264441347f19782 0x289c4334813951e 0x224c0ef889e9093))) (q (q (w 0xa86150882a9097 0xf3e1e783d30a85 0xd447148cd71959 0x13f464884290f02) (w 0x18240c2825d0a12 0x10e621c8e9290ab 0xeac4b88b3d1729 0x10cc20b8781079a)) (q (w 0xf121d5c681030e 0x20ca1f4c3ef07d2 0x9fc176441788be 0x10ce5f786da85db) (w 0x20c2430c0271061 0x1774415488991ba 0x227616a8b808bbb 0xd4c19682530e99)))) (q (q (q (w 0x227e3e28dc3069e 0x235245fc40914a9 0xd0c568864307ba 0x2336304873d0666) (w 0xd3c3e882230f65 0x4c40958353006a 0x25443dc47d185fa 0x271455b8497077a)) (q (w 0x1ee607f8435030a 0x2dea476c8c3104d 0x25ac28188fb8a2a 0x2486420883f0122) (w 0x1b6a3efc4550fbd 0xf543e3816f09ee 0x112c22a8e6d0c62 0x25456b80b704d6))) (q (q (w 0xf52498c04b008a 0x25de1f9845b1332 0xf542cb8591116d 0x2f43e3844b08b6) (w 0x13dc6ca498b9d0e 0x5743e381f10472 0x2c422a80f302d6 0x2c66288533001a)) (q (w 0x8e42108a051b29 0x25c3e381e904da 0x262c05880b7012a 0x2c6339853318a2) (w 0xc5c04a8c851509 0xaec3fb41f183e6 0x2b22164c2c90473 0x29ec0f2883100ae))))) (q (q (q (q (w 0x1b5c372883b04ba 0x159c3ef83d489ef 0x8f411f84f70ac2 0x6b40eb8233067a) (w 0x3cc41942339056 0x20d41ea80910a6e 0x5d42b285610ace 0x13e449b8095067a)) (q (w 0x13de4ce8172847b 0x2dc4ce808b1635 0x2362045c095062e 0x106c2558d450b12) (w 0x20d4258808b083e 0xf54419844b0122 0x13dc29385370a66 0x20f418b8095047a))) (q (q (w 0x24a44e889370676 0x13e409381750466 0x22e11c827d0592 0x1e413589d10bcd) (w 0x112c05081670176 0x14dc27683d502d2 0x25418b800d0a4e 0x11c02680b680f3)) (q (w 0x20d462d8d2d0b22 0x13d4371883d0122 0x375c0a981e9116e 0x1e4079816f1066) (w 0xcec19e8317012a 0x1e60068673126e 0x16444bb826d0179 0x15946a98d2d0daa)))) (q (q (q (w 0x24c404889b3106a 0x20f405883f91066 0x42c022804b039a 0x22c03c82b713a2) (w 0x19cc0ba827d09f2 0x20dc06182c90472 0x272025c239030a 0x1b8c159883d1956)) (q (w 0x18bc2cc85950842 0xfe42b3844b0146 0x32d40b68c7d07aa 0x3c09180cf01a6) (w 0x20f203cc8351516 0x20cc048808b93a2 0x14402180b101a7 0x10e41a80790092))) (q (q (w 0x10a024c53301a5 0x10e41a80490186 0x1b6c2c88245182d 0xc4465b86931842) (w 0x7a40b5815d07f2 0x3bc2b2847109c6 0x842d640498126 0x18bc79680b7024a)) (q (w 0x8649b85650146 0x30c122826d17cd 0x181401089b30db6 0x149c7368d5f07e6) (w 0xea425089370092 0x3c077809303e2 0x10c2b2811d023e 0x12c41b867309f2))))))) (q (q (q (q (q (q (w 0x5d411c8127030a 0x8611c81771022 0x2044021c1770fed 0x12e65f88368093) (w 0x1467758eb91009 0x1f9203cc0290041 0x28e3f387ef0122 0x2972058ca5f106d)) (q (w 0x1562069c81d0026 0x374447d40ef8792 0x18dc56e40f3934a 0x2fc427d8345134a) (w 0x4760ba84230b32 0x16aa08fc0291071 0x7fc07989210c2e 0x2104340869b15ba))) (q (q (w 0x175c41840f38122 0x264c1028dd50247 0x25ac6ec8515024b 0xccc1a28347065a) (w 0x20ac014883901e6 0x1e44208cbf0186 0xaec41d89d1107a 0x49441d40f38472)) (q (w 0xcb44b58dd907c6 0x4961998345068e 0xd246ea819713e9 0xe5c4bc883105de) (w 0x49446085490aae 0x14cc62881ed106a 0x30c41580f31066 0x10c024804b197e)))) (q (q (q (w 0x1e411c884109f2 0x47a079c2bb13a2 0x12c0f688350f62 0x3cc15d88410092) (w 0x17ac235411f80f2 0x2b441998345065a 0x20cc014883918e6 0x3cc12e8ba7023e)) (q (w 0x1e442080c31056 0xf5436c899881e7 0x116425e8c3b19f6 0x79453d80571062) (w 0x2a5c19482b7035a 0x47e33c825d1c06 0x157c2b1893307a9 0x18ea092c2b90dd2))) (q (q (w 0x20c4007842719ea 0x1a3c27181491946 0x20fc26e855f1282 0x2b5c15b415d9cf6) (w 0x26740a982e50b16 0x9f4250816f01ba 0x1a1c0c440dd8636 0x1aa410a86c3118e)) (q (w 0x1b453d812d0076 0xf541fd8c3b1062 0xd140ae80dd012e 0x20ec54b825d023e) (w 0x19e40f68833024a 0xc6c38c8471106a 0x2104079883f1cf6 0x10c41e823909f2))))) (q (q (q (q (w 0x20ac65f804b0092 0x1e415d80c313a2 0x20aa03cc27d02ea 0x30ec41880c316e6) (w 0x63c41f853900f2 0x30c54480bc81e7 0x3c02680470216 0x33ec0a484b30b22)) (q (w 0x157c4a08b8708ea 0x2a5c75e867904fa 0xc6c29c818f08e2 0x30c06e4047907e) (w 0x3cc02383d5012e 0x18d40c78471152e 0x20fc29c831b0cf2 0x7941948b8a808f))) (q (q (w 0x20ac0338351025e 0x11c3ee82610186 0x11e33c807904fa 0x7940d689c9056d) (w 0xd44194827d00ce 0xf12026c25d00f2 0xe6406080f9005a 0x116425e895b0536)) (q (w 0x20c40cb88390e02 0x233402b805900c2 0x6b40f28a7b03c2 0x1f7417789dd056e) (w 0x1341a9832d1c52 0x9f41a88a9d0652 0x204433c812700f2 0x30c415825d008e)))) (q (q (q (w 0x21044958814805b 0x30c415825d005a 0xe32016c83f00f2 0x44c2d387770852) (w 0x23340d08b990e5a 0x79400a820100b2 0x371c16a8a7b03c2 0x2774653404784ba)) (q (w 0x371c1948047035a 0x97401488391606 0xb441b80c31056 0x1e413e829d0926) (w 0x20d438c808a805b 0x48a016c83f005a 0x20ec03c882b16e6 0x14d2016c0c3005a))) (q (q (w 0x4c14140478dd2 0x323c1de404d90d2 0x22e031849480c3 0x39342048251048d) (w 0xb845628a5b05e2 0x10d40c285811e32 0x2bac35a40c38122 0x3ce35686a881bb)) (q (w 0x317a07cc6e518e9 0x19e464e411f8822 0x5262f1882a824b 0xaa0aec6e31829) (w 0x19c44f9402b846e 0x5ae372890a82cf 0x30e20c4c66f17a1 0x19c461041cd8986)))))) (q (q (q (q (q (w 0x7562b581d483e3 0x166a119c0810b41 0x172c6314239897a 0x91637289fa847b) (w 0x27fa123c4cb12b9 0x130c50a426b8ce2 0x85e33882168507 0x882159c18f10a5)) (q (w 0x172c3b44221844a 0xb263088bde8573 0x34da005c00b064d 0x62c03a43118d02) (w 0xc5e1c3840680eb 0x113a193c5eb12cd 0xb2c415433b8cb2 0xcf62f0882a8597))) (q (q (w 0x20aa134c2691055 0x176441543878bca 0xf262ef882a872f 0x20aa160c2c11055) (w 0x1dc415426584ca 0x1fe03f882a80ef 0x75a163c2c71055 0x7640d541d783b2)) (q (w 0xb460ec82d08357 0x179a136c1d904d9 0x764044440783b2 0xb4e0ec82d28113) (w 0xb3a166c1d90599 0x18d41f841d983b2 0xfc613b8714859f 0x106e1848c011bb1)))) (q (q (q (w 0x68a01bcb3d006d 0x68e2c183ff0822 0x1ca2208cc911165 0x1cbc37b841f84ea) (w 0x112e6e787288843 0x6e17e801b0fa1 0x2764380444f82ee 0x15d459a892488b3)) (q (w 0x11c6340850f0aa6 0x4343968003033d 0xbc417d87030dfe 0x6fc145828d0e8a) (w 0x6fe13882a70552 0x210a24ac6df1e4d 0x12fc62944a18bfa 0x133630584cc89eb))) (q (q (w 0x1e143ba84270e19 0x18c02d8c8f0e0a 0x2fc02080ba8a6b 0x2fe283893e8083) (w 0xa5c2d984970115 0x1e04686408b8d02 0x20fc3fb85550116 0x22e418840f0e32)) (q (w 0x1a0452c8df71249 0x125c2f58bec892f 0x103e1578681081e 0xa3c31b8019077d) (w 0x323c37d82ff17da 0x40c5b38a590e8e 0xabc21e840f1e5e 0x20c4340808b154a))))) (q (q (q (q (w 0x22e38c87f7107e 0x40e40680131001 0xc340f283831965 0xcb412e85eb052a) (w 0x53c5f683111312 0x1c6441f868105fe 0x20ba14ac29d169a 0xa5438c883f0fd2)) (q (w 0x22e41880910116 0x22c38c87b1107d 0xa5642c8c328117 0xa545f4852b1291) (w 0x11bc21842af95ce 0x194c5af8b3a861b 0x6dc54f8b210c0e 0x10c61ba849a881f))) (q (q (w 0x122a21ecc071821 0x2df46ce44979ad6 0x8ac70f452b9816 0x16266e988508aaf) (w 0x162e2378b9d01c1 0x7a21ec46f0879 0x6448d401f8046 0x2e4c1528de88047)) (q (w 0xc0c1af459b84a6 0x143d945a185ea 0x12741f38234800b 0x1a342fc8eaf0d5e) (w 0x13ec4ea86a8846b 0x6dc4f643e79992 0x16b65a589a08b57 0x1766035825b1b59)))) (q (q (q (w 0x1aa4689865116ad 0x3a9466445df8902 0x159433881890bc3 0x3e43ea8e828313) (w 0x151a2f1c4c104d6 0x129464d45478892 0x3a2f2c6710aca 0x188c49c45e79212)) (q (w 0x14dc29383d51786 0xdcc57545f988ae 0x17920d3c601034e 0x12d40e886d70832) (w 0x1b521b9c56508de 0x2082300c3f3140a 0x17da302c8ad1486 0x23646a245f78892))) (q (q (w 0xab41bc860701f6 0x15940db8ea30b56 0x148c2b085988c5f 0xba617486cc8a47) (w 0x19542348ee91831 0x2d344174469917a 0x18de3808a128ac3 0x20ec4e28c2b0185)) (q (w 0x339403940c388e6 0x108438580c310fe 0x1fdc098882d006a 0x32fc346869b032a) (w 0x254446d40739066 0x10d438f85828187 0x20cc65f88311076 0x1ce2b0883700e6)))))))) (q (q (q (q (q (q (q (w 0xc820cacef30799 0x232a039c82f00e6 0x133431988d505e2 0x160c26f82db0c16) (w 0x2f842398435138a 0x20e441d82db84e2 0xd140df44219062 0x18ee465827117c2)) (q (w 0x1a6c24984211072 0x9c45f081be8843 0x20cc09384208cb3 0x19ce0fe8e448843) (w 0x20fa210c42100e5 0x1084419868f93d2 0x119439383be8843 0x246c2428483002a))) (q (q (w 0x108441b46ad8046 0x21e431d82da8843 0x2444f488971132 0x32e41a942db824e) (w 0x98420984390d12 0x2f8421a876d030e 0x222c446888706da 0x9c409382db10ee)) (q (w 0xb6e0398421106e 0x2354421832b16d5 0x1024319863f0bd2 0x160c26f84fb14b6) (w 0x19ec23989c513ae 0x2042210c4350122 0x13ec21cc8430636 0xd1c32282030bd2)))) (q (q (q (w 0x1a34338867b0652 0x1bca101c17f086a 0x2c3431b42db85b6 0x1ae4210883e8c6f) (w 0x20ec16d804b00e6 0x1b5433f840a8c77 0x1fda357c329068a 0x2d4c24c46c38e7e)) (q (w 0x11e45dd86cf08e6 0x142c3618809030a 0x20c403982db0c76 0x385c1f188d488f3) (w 0xcbc36d86070c7e 0x18ee2a483290656 0xde4266895114b5 0x3ec35a84ab0bd2))) (q (q (w 0x18ec791812b05de 0x10d435c84930ce2 0x271426f854909f6 0x30a361c68d030a) (w 0x1ee41c0836d1186 0x137c44886c3110e 0x99a061c185138a 0x1334193869f0ee6)) (q (w 0x1dc452d8e4d0806 0x30c34d850f0de2 0x2adc0c289c509be 0x21dc400888b111a) (w 0x136c03986b908f2 0x12a2039c67b05b6 0x1b5c3308c6b17de 0x20da061c6710daa))))) (q (q (q (q (w 0x25f2039c39700e6 0x1e43fe42679e32 0x46c59642db830a 0xca46208175069e) (w 0x20543c782190b52 0x19c42b286e10bde 0x2d3443943278982 0x3bd410c4327864e)) (q (w 0x20d210cc68d0dc2 0xdb60398091064e 0x16a41948c0d1045 0x1b842f788150432) (w 0x319c41f84c10ce2 0x1cc048836d106a 0xdb44e7856086db 0xaf410c881686db))) (q (q (w 0x21cc3fe88150652 0x86441f44798ce2 0x10542cc44db8ce2 0x1b842f7878f0a72) (w 0x136c03946c38aca 0x1242ff8d6689b7 0x17bc40a87630652 0x209a2ffc6e10d1a)) (q (w 0x17fc366c80d089e 0x1cc1b6847909b6 0x232c348868a88f3 0x22cc26dc6ad04e6) (w 0x2f843388c670432 0x136c411421984e2 0x319c1388be10432 0x86603984791072)))) (q (q (q (w 0x11e637085390565 0x28c23c844f01a5 0x135c401883f00d2 0x1cc048867b0432) (w 0x302464040a386da 0x1cb439a87490f7e 0x14541028653033e 0x36a434e828b051e)) (q (w 0xbfc7338c99135e 0x944309864281a7 0x1cb43a486ff084e 0x36a41478205033e) (w 0x399c45588c504e6 0xbfc64c80d305fe 0x1a7c69340a38146 0x39ca069cc09099a))) (q (q (w 0x15cc193821718ce 0x85e04888791106 0x20643f1818f0d85 0x85c3ff82bd1c9e) (w 0x220c40a832910fe 0x16e210bc09110f2 0x194c1838a1d0712 0xa3c28a820515d2)) (q (w 0x26bc4a28da90516 0x399c43f8c9904e6 0x28c10b887d05fe 0x10645dc40a380e6) (w 0x1b842f7878f0b52 0x85e2b284c1107e 0xfec30383e70ff9 0x1b842f7878f0642)))))) (q (q (q (q (q (w 0x8663388565101a 0x1ac405d8be7109d 0x12740ba87650492 0x90c20a834f069a) (w 0x1e3c4a3832919a6 0x1b8434685ef102a 0x18fa05dc219107e 0xd2c2f481770e3a)) (q (w 0xfec30386b109f6 0x17bc3c7890d0642 0x90e2b986e10d1a 0x90e121832110e5) (w 0x243430389d50a49 0x90c41f82bd8f1e 0x85c05d82ef0432 0xc8415e886e8433))) (q (q (w 0x2ec17782191166 0x24441a8839042e 0x1bca05dc0a300e6 0x1dc05a42178146) (w 0xfe44ce8165013e 0x25c05083d4816b 0x2866af8041017a 0x2f404a809f03ed)) (q (w 0x59c17485910082 0x19c403b80a107a6 0xe9c7888a6e812b 0xf4c1e8869308ea) (w 0x16142cc40bd8ce2 0x115400780cf01aa 0xf541d383a9196a 0x356190882e819f)))) (q (q (q (w 0x28434a814b05d9 0x1dc0c780b5012a 0x105405b40b5933a 0x2cec0b08cd30c62) (w 0xfe40fb89b305da 0x1dc05a826904ca 0x1f744ce8565031e 0xb9423a8c7c816b)) (q (w 0x1de03b80950142 0x1c841df835b000d 0x18f415481410252 0x1a1442d827705ba) (w 0x182003cb0d1cce 0x18668d874706fa 0x1c0ca84270fd6 0x2c340ba824900ee))) (q (q (w 0xca4709834f069a 0x28ac43184fb016a 0x35473389f7133a 0x7da03bcb01118a) (w 0x156c04a826904ca 0x1f7204ac7dd0542 0x109c32140a1831e 0x23147338a1d08be)) (q (w 0x19042db82aa816b 0x270c2f6864f0482 0xcbc1958329016a 0x18621380608253) (w 0x9ea0a0cb010fb9 0x40407e864d099a 0x2d409489c30bda 0x2d6197832b1cce))))) (q (q (q (q (w 0xfec73680bd019d 0x159441c80b5032a 0x231414e8e670ce2 0x2c0405081410656) (w 0x2c040508077012a 0x275203bc7f701aa 0x1e42d80070c72 0x27dc003806108bd)) (q (w 0x2c341a78e13118a 0x1dc41c834d04a2 0x204441d87f701aa 0x1a7c23f400793ee) (w 0x190c3208651075e 0x2e643068e3f0f9e 0xbd418183450686 0xd1461f874680c3))) (q (q (w 0x10743a34077865e 0xf6a05ac9d7012b 0x34c6a086a91ba2 0x2c3405a834910c6) (w 0x20e418182f500ee 0x1fdc003883b01aa 0x2ec0518073042e 0x1e4198831019a)) (q (w 0x2d2c2fd8ea50d6d 0xb944a040738dca 0x1cc31283d503ee 0x20543c78b4b008e) (w 0x178c2a38e6a808f 0x159437284c104d6 0xbbc023883e80e7 0x1e1cb800680ef)))) (q (q (q (w 0x28e3388b8510e5 0x2d640b8ae113ed 0x31f431282eb067d 0x1b9423a8527154e) (w 0x192205dc6710aca 0x2f61ea84fb0c46 0x2042067c22b1add 0x205441f40d39b26)) (q (w 0x5063038b3a81ab 0x52e0118e5f15e1 0x3a0b0c6610951 0xfa442141658626) (w 0x85e1308e6e83ef 0x1adc2b485fb053d 0x1b7c5a5894307aa 0x4aa10cc4951d4e))) (q (q (w 0xf2400342318462 0x9066c98816800f 0x90e6fb89931b51 0x37dc14582f71731) (w 0x99637987f684c3 0x37445698b270c89 0x5260a4883a84d3 0x9ae2b286e50bf1)) (q (w 0x2042051c0b50145 0x1a344a340b58166 0x1e2e7800684f7 0x622154cb4d0fed) (w 0x8c43a341898dc2 0xb764f48836857b 0xf52174c029105d 0x2d2c36f8235154e))))))) (q (q (q (q (q (q (w 0x2fe44cf82a285d7 0x20fa176ccfd0a1a 0x1b842f040f581ea 0x37dc3a642f78aca) (w 0x26a436481fb04a2 0x3a72183c2ff030a 0x2e3435443138372 0xc4c089860b1b86)) (q (w 0x20e412e8d75086a 0x1a3436d83291c06 0xc9e12e8d750c0e 0x13f4284860b0d2d) (w 0xc9c2a4857d1072 0x97421a8d750c8a 0x20ec41886710d36 0xc2193c007106e))) (q (q (w 0xda404c82ef02e2 0x25d41a98541091e 0x2f0c1c9840d1192 0x36042558bcf15aa) (w 0x28d434680070e72 0x1ce4058811b0986 0x2c241ed40998236 0xbec17884fd0852)) (q (w 0x1a6c581857f0b02 0xd9c52f417184ba 0x15ac1ea83d702e2 0x28d440880990a92) (w 0x1c724882f0236 0x26641c83270986 0x119c7268c2b10b9 0x33f402c8b0702e2)))) (q (q (q (w 0x12c5ac81310256 0x9740ef88390fee 0xc9c1d680070132 0x77c41a88371076) (w 0x3b9a04cc8370d1e 0x1b520b8c8d5078e 0xca407d837919d6 0x19c46d2839d1d46)) (q (w 0x26414e81d8864f 0x103a04cc0070cf6 0x12b4255866106f2 0x37bc597433f8ce2) (w 0x1b8468586071992 0x20fc26085650ce2 0x8fc0eb434b8132 0x42e08586db1252))) (q (q (w 0x199c0858329183d 0x336c274811b0cc2 0x2642b28671105e 0x1220ebc0070696) (w 0x19041a885e90e86 0x342c40a86070652 0x97441f85650ce2 0x75e0eb8099000e)) (q (w 0xbfc4c48261183d 0x75e00381d70d72 0x75c19386e11671 0x26600380990aca) (w 0xe740ebc0fb067d 0x20e404c883a847f 0x16a42f74099819a 0x17a442142618dc2))))) (q (q (q (q (w 0x181c6ba88368697 0x97470183290572 0xe7c6ef84b286d3 0x204442184fb1286) (w 0x19ec21a8e9f0bd2 0x1c08d80990cde 0xda441b82fd05de 0x20c4003882f0132)) (q (w 0x20bc08d80990cee 0x62e0c58bd286db 0x73c0e9831512ea 0x297c1948cb11252) (w 0x3a7a0e7cb031c06 0x20dc33d84350696 0x240c46481f683a7 0x74c41883990986))) (q (q (w 0x20444a181cf05de 0x26433d88371c92 0xf54417811b000e 0x20fc1b6856b0ad2) (w 0x1741bf83bc839f 0xb740e741f7884e 0x330c0b88e9e839f 0x10d46ba82fb05e2)) (q (w 0x2642d786b906d2 0x20c4003825d039e 0x1f720b8c0990cee 0x85c4a18315056a) (w 0xae430386290c56 0x253447388110652 0x319c04c817101f6 0x5c641b883f039e)))) (q (q (q (w 0x26d437886af106d 0x19ec0b8869b183e 0x1c12e80990cde 0xcac0cc88d482e3) (w 0x3a7c1778e030512 0x9c421a81d31986 0x20444a18b0507ae 0xf546338099107e)) (q (w 0x20dc00385690ad6 0x5c60e78171139e 0x73e17c86850815 0x27120e9cab10571) (w 0x74c2a482898096 0x1c12e8d750c0e 0x20dc0b88099160a 0x344c07e835e82e3))) (q (q (w 0x3f425141d394f6 0x20ea16ecd1314f6 0x396c069417182e2 0x1d8408d8a3507aa) (w 0xee441f81d90982 0x26433d81890982 0x34e00381710aca 0x20fc0b881890131)) (q (w 0x89c53d88308133 0x357427d8b9909c6 0x1fdc40884f9135e 0x364c4c48c1f1606) (w 0x159435c825d05fe 0x34c0b88099000e 0x34c4e7809881a7 0xb7457b8e528133)))))) (q (q (q (q (q (w 0x26441d40d39a26 0x380a04cc091106a 0x80c0bf820517b2 0x10d421081131d3e) (w 0x20e44188bf7036e 0x1c15d882f0d72 0x1c22089c099107e 0x3ec01c82ab04f2)) (q (w 0xe60db833f081e 0x2fe41ea83671021 0xe42a4856b0ad2 0x1f745fb8dad002a) (w 0xeb412e868d1072 0x20bc09381130986 0x1a340038ce50576 0xe641b8099107e))) (q (q (w 0x44e04c82bb105d 0x5c6557805d0d51 0xe7c0b886650269 0xf5427d83fb0ad6) (w 0xc6c1f5852d0d6a 0x3a7c30386270bd2 0x1ae421a8d750842 0x20fc12e868d0ce2)) (q (w 0xfb45fc843882e3 0x11441dc82830a92 0x2fa41ea808307d2 0xe6426181d5010e) (w 0x19ec3ee81711062 0x1c41f868d19ca 0x20dc04c80390226 0x35fc19481408073)))) (q (q (q (w 0x20ba041c1b7055a 0x1d6c4eb87f7005a 0x2cec30386410412 0x2c0c1a8832905aa) (w 0xc3a043c25d0096 0x50610485f30eba 0x2640038039010d 0x87c46a40878d1a)) (q (w 0x17a435a83cf0c62 0xca459d86070c82 0x2a741a882ef05e6 0x5540bf815b1606) (w 0x1a34003825d010e 0x19041ee814082b7 0xb5459d86070c86 0x97458183510652))) (q (q (w 0x2bcc3fc8b068283 0x1ad427d89d90902 0x2cec30386410bd2 0xbbc179832900b2) (w 0x2c0c54e83510262 0x21c0bb88c316b2 0x124c0ad88a1100a 0x1c12e80390ce2)) (q (w 0x13ec25040598d1a 0xbbc33d80878afe 0x248c02588371606 0x1c01c80590a92) (w 0x30ac52d4059907e 0x1ad427d857f02b7 0x10a430386410bd2 0xbbc194891d0572))))) (q (q (q (q (w 0x1ae45818cfd06a2 0x1c12e80590926 0x16601c804b0d1a 0x12c58182ef010d) (w 0x1642a489230cf6 0x20fc41b8039000e 0x6dc3fc86468073 0x21e3c5826880b3)) (q (w 0x2fdc6d6860d002a 0x5c6709825d0b56 0x18b4242863d1929 0x20ba101c4350a16) (w 0x17ac0ad420580f2 0x324474f857d0812 0x119410142098a16 0x1ae410484290c8e))) (q (q (w 0xe601c80070926 0x275c18182f5010d 0x5c2043c25d1606 0x2fda0b8ce0305ea) (w 0xe441b4087810e 0x9a434f84588073 0xd4418182f5054a 0x2dd412e89d71606)) (q (w 0xbc14d420396b2 0x13b45e1827f078a 0x5cc0b485270b1a 0x1a541728b3a805f) (w 0x5a473684ed0c52 0x24c004856509ee 0x1a4c54883d48013 0x2aec59d42098cc2)))) (q (q (q (w 0x24c00483f90c56 0x3a436385650102 0x262608e5b0412 0x2066ab81d507a9) (w 0x13a074c18904c1 0x171c04183790cc2 0x159419f80fb0aca 0xde402b8a828313)) (q (w 0x1d409e887d0fd6 0x4a2104c33f0956 0x9740b88087068a 0x82407d88391062) (w 0x20fc00381130ce2 0x3614007801101d2 0x159426080991226 0x1f72008c0390d8e))) (q (q (w 0x444188009193e 0x244c6c2800f000e 0x1b1c2b284c10132 0x33cc02740098072) (w 0x233c018837918e2 0x20e40db836f0352 0x83c04280fb0102 0x361400780091376)) (q (w 0x1b1c2b280071226 0xe426080e90226 0x3a441f80b50132 0x2052004c0390982) (w 0x1ea40bd8adf0652 0x5d40c884d5031a 0x1c01c85730012 0x159451a85868013))))))))) (q (q (q (q (q (q (q (q (w 0xd440308b028023 0x20bc03c88391062 0x20fc04c86b904ba 0xc600380390d86) (w 0x19c01780930fb9 0x2c0c09782ef00ae 0x1e46c08a97133a 0x4407d882f179e)) (q (w 0xc425e82391376 0x159400380990fee 0xb2008c0090072 0x2643fb88110166) (w 0xba4008882f0012 0x243fb40118132 0xa7400482d0805f 0x4633d80070022))) (q (q (w 0x20c2018c6e104f5 0x443fb817516e6 0x42a027c0070012 0x19c45678ac10cc2) (w 0xb443940618aca 0x2846d78b9880cf 0x2c0c1a882f50606 0x2b5403381750d72)) (q (w 0x182018c18f0062 0x21cc13e88c301f6 0xd441948815104e 0xc425e817504ba) (w 0xe4008804f005e 0xc405a80070132 0xe401780110132 0x2a5c1684031800e)))) (q (q (q (w 0x3ec097805702ae 0x355c0ea84ab07aa 0x159433d80310732 0x12f400881750012) (w 0x1c01c802f009e 0x110c10188ac8063 0x62400881750012 0xe4017804f097a)) (q (w 0x1734018829d000e 0x20a004c83b009e 0xde40b0401183ae 0xbe3388ea30022) (w 0x101413b8e370bbd 0xd1c2d58b51054e 0x29ec125825316e6 0x12f40c44031836e))) (q (q (w 0x2600480cc8073 0x109c1de84051921 0x390c2d0404f80da 0x24419405794f6) (w 0x1862878b328013 0x19c43c78c4105ed 0x2060c28b1680cf 0x2bfa041c33903c9)) (q (w 0x1e4581408780da 0xd42049c9890606 0x120a04ccc1f00f2 0x14241b040b586c2) (w 0xc23389d90906 0x42e487883e81d3 0x244aa8b4f0099 0x20bc10c88108227))))) (q (q (q (q (w 0x20da094c835107e 0x2409482fd1d6a 0x362c5c4412f846e 0x1b7c089835305de) (w 0x4a441f817f02aa 0x4bc11b8009106e 0x258441841138652 0x44a097c1750162)) (q (w 0x28420abc83713d2 0x2c3c6e88015076a 0x89c52d81e103ca 0x34ec2bf8b9907fe) (w 0x20bc03c858316a6 0x2431a86b916aa 0x55c249850b000e 0x44e41b80cd0226))) (q (q (w 0xec42c08409153d 0x3a42418b8d076a 0x1dac23389d9068a 0x202c3a689150f66) (w 0x6dc01a81e10332 0xcbc1958dad073a 0x338441f40359d02 0x2400380351072)) (q (w 0x3a624981130652 0x3a40c289110579 0x44c197832b000e 0x2d2c11a8b1881d3) (w 0x20fc33886df169e 0xca400480e902af 0x5864058d3881d3 0x142c66085110d4d)))) (q (q (q (w 0x15fc24c858282e3 0x1ed40b883451a76 0xcbc195880b0e9a 0xc0c046417b8a16) (w 0x18d4074808d82f6 0x25f2074c1130012 0x9c41ce80350332 0x78400a832f0656)) (q (w 0x207201acdad036e 0x8041a9817f16f2 0x78400a803502c2 0x42c41f8dad036e) (w 0x1c1948009046e 0x18d404680e90226 0x121201ac1130012 0x14544c9408d99c6))) (q (q (w 0x20da074c6a50d46 0x6b44944035806a 0x69c4418a9714f6 0xf5440686630bae) (w 0xa7c330869309d2 0x20542b286d510e6 0xfcc00386e50ce2 0x20d401a83290012)) (q (w 0x29b4352410b8122 0x7a4408411386a6 0x13ec22b813b130e 0x1cd43df85f10d42) (w 0x7840f280150342 0xc1417a8b99044e 0x18d435c811305fe 0xf5c33f810b000e)))))) (q (q (q (q (q (w 0x1b5434983d508a6 0xfcc37285650ce2 0x33400480350652 0x164c26082d0802b) (w 0x19ec4c986a109f6 0xa7422983d70c6a 0x19fc34983d5107e 0x19c440a85650daa)) (q (w 0x1c00483f30dca 0xca4195832f106a 0x5601a8091002a 0x1b94338856515c5) (w 0x24400a81f9106a 0x560048329006a 0x3a7201ac2ff0409 0x164103410b835a))) (q (q (w 0x18b202cc6710012 0x4bc0a3842513c6 0x277c0b480fb027e 0x2342be8913012e) (w 0xbbc0ba850b0c4e 0x12c058834d05fe 0x20ba046c3d706a2 0x8ec00440b1926e)) (q (w 0x541a682ef0227 0xd41a6412f907e 0xd600a812f06a2 0xbbc0898059107d) (w 0x16600a8007069a 0x15ac2b4808d07a9 0x44c41f80590a92 0xd3417780090c6a)))) (q (q (q (w 0x20dc01a8015000e 0x20fa02cc091106a 0xd3417783030226 0x215a02cc059002a) (w 0x1dc1a6408d84e2 0x1de02c80150012 0x159433886e50c01 0x18846a388208227)) (q (w 0x159437286d70226 0x5ac27d80568227 0x2ec40383d5161a 0x2084039887d1a8e) (w 0x1b9411c8565053a 0xc1408982ef008e 0x1b9431780770b92 0xd341a881750012))) (q (q (w 0x540038059006a 0x28646544015819a 0x4a40044035969e 0x11e41b8e490122) (w 0x3a43d9864b1ad9 0x3264129824b1bee 0x1454121405785fe 0x94c1258635135e)) (q (w 0x1c00a8009008e 0x1660048157008f 0x8ec60982ef192d 0x1ce31a86b910e6) (w 0x1cc49b898f107d 0x2441b80590652 0x10943a84047808e 0xd2469d8583087e))))) (q (q (q (q (w 0x1d343c887b502e2 0x142c5aa874b0dfe 0x18d41258253106e 0x54003825b0012) (w 0x24441a804700b3 0xd1c01a883e808f 0x540048da50652 0x127201ac839000e)) (q (w 0x19c411d82eb0c4a 0x1c0407e8a2480e7 0xd4039883e80ef 0x11c41b80cd0012) (w 0x1724004403580b2 0x1d1a01ac035008f 0x16b40044059991a 0x24441a883f006a))) (q (q (w 0x15c13588648177 0x2431a886d0482 0x1c01a80bb002a 0x4a673681ca8227) (w 0x9243f185f71032 0x159400486e5002a 0x4a4410412f806a 0x17dc09780570fd6)) (q (w 0x2437282490c6a 0xd42b2801504b6 0x175c05d8d93000e 0xd40048113048a) (w 0x2acc29b80bc80af 0x1f8422d80a30396 0x1594338869b0dca 0xaec5b987f68147)))) (q (q (q (w 0x96c02b80a30042 0x2400a82490176 0x4ba010c007006a 0x1c12d80bb0166) (w 0x9142eb8021002a 0x2ec003825b0146 0x2400a8249006a 0xbc3f54021808e)) (q (w 0x243728d250982 0x2faa017c565000e 0xcac1a1837d1c6e 0x6dc3178ea30652) (w 0x19c4129824b100e 0xc441c40478aca 0x2ec00486e5008e 0x1c12d8021005e))) (q (q (w 0x564188035002a 0x5413580391041 0x8405d80090166 0x242e48007006a) (w 0x10ca003c833019a 0x11bc3388d6918b6 0xbbc0e240158976 0x14ec24483ef1196)) (q (w 0xbe07d8c6e8043 0x8449184ad002a 0x1c25d846f0ce2 0xbc25640218d1a) (w 0x1c23786710186 0x20bc0108b38805f 0xc600380270de6 0x25441bc89dd120d))))))) (q (q (q (q (q (q (w 0x1eec72c4035800e 0x13343cd8afd0073 0x137c01a88db0a42 0x61400d89c50a92) (w 0x21b443287fd156e 0x1c23d886f10d6 0x18ec31b40478d36 0x10d44e28ab71436)) (q (w 0x32fc41d87f70296 0x15e338868d0d36 0x9c45f082671449 0x15c41b40a3830a) (w 0xbc473a80a280af 0x1ffc051c8cb030a 0x11c02b887b10fa 0xa4433440578062))) (q (q (w 0x210c52d8c090b3e 0x181c31f85e907c6 0x137c27d84350cf6 0x2c418c8a068167) (w 0x13ec2a480b31676 0x1ff416d8ab7138a 0x21bc435886d10ca 0x11bc33884930d72)) (q (w 0x15c003868d0062 0x25442db82d68163 0x18fc2b688db0eb6 0x94442185e9099a) (w 0xd3c2c7835105de 0x160c27d84df0c76 0x1a6c23d867b138a 0x2ce21a80070d1a)))) (q (q (q (w 0x19c440488070096 0x1cec57b82108177 0x385c15287470e02 0xcac19786db0c0e) (w 0x35943a540bd8652 0x371c2c7870104a2 0x18c05e8b0d1e46 0x10d4059814d00b6)) (q (w 0x1a34003846f0ce2 0x272448340b3830a 0x20ea05ec3790766 0x2c402b80bb0166) (w 0x20c4018867b0de2 0x12c523858080af 0x20dc01880570a92 0x2f6c1aa899a80af))) (q (q (w 0xc601887f68163 0xd0c15280050e01 0x1b5c3038d75088a 0x9c431b89d70652) (w 0x160c289c50a92 0x144c52d80b11021 0x13ec249883f1806 0xdf438640b189be)) (q (w 0xf8c1528a5b0ee6 0x1b5c303863f1c2e 0x152426f86b90652 0xbd41e385208177) (w 0x1e8c3a385010aba 0x323c38082510f32 0x2c347918dc70b1e 0x137c003847b0d72))))) (q (q (q (q (w 0x18c02d8185138a 0x44e3b9870c819b 0x270c52d82a50806 0x1b54456867f1806) (w 0x2cc06683290176 0x16c031882f000a 0x271426f8549029a 0x11ec35c8ab7086a)) (q (w 0x1c23786710926 0x20ec018818500ae 0x3712018c8371062 0x1fc1e24057896e) (w 0x2164029840d001e 0x11bc47784891792 0x1fe1ea8365096e 0x1fc0038057147d))) (q (q (w 0x2b9c02b86f102ce 0xc6003867b0062 0x1c059ca570fed 0x202414487fe8177) (w 0x4a605d8030819b 0x4a42a48b4d0199 0xc45a688050062 0x18cc01c879a819b)) (q (w 0x236c29084cd0c16 0x26c426f80350036 0x11ec4188839138a 0xc8434d8185000e) (w 0x6e06680311076 0x124c41f82ff05c1 0x6c1908831030a 0xe3a00dc0cd0062)))) (q (q (q (w 0x20ec01ac1850a92 0x20dc066801b0073 0x201412f880c8037 0x14c05280550256) (w 0x30b400f80250326 0x3ec54b848d052a 0x19c45a48a5718c2 0xd9423784b7173a)) (q (w 0x15c378816707aa 0x7e0038ae70cf6 0x1244471817d0d99 0x12dc5ce857f09f6) (w 0x12c5a6836508de 0xf5400f8549169a 0x19ec378816700fe 0xc400d805715ce))) (q (q (w 0x1eb200dc837000e 0x144c0d1401f8ce2 0x3a012c305177a 0x1ff4363895f064a) (w 0x232c25a846f094a 0x342c41f800705fe 0x19c400381d10832 0x11bc2f280070166)) (q (w 0xc7a018c007096a 0x1b1c34c880905de 0x29cc1508375001e 0x1294493848b09f6) (w 0x1ffa029c46f096a 0x14c00783b70d8e 0x249c539835506ea 0x1c23784b5094a)))))) (q (q (q (q (q (w 0x3a029c83f1072 0xc402940558862 0x74420c83791a16 0x19c400d84b50bca) (w 0x28fa018c00708de 0x19c40e884191a16 0x6c25a846f0bca 0x38640e04053800e)) (q (w 0x14c54b80fb096a 0x6c003820d0062 0xa6c34189d280a7 0x30414082a10a6a) (w 0xeec21788ed0242 0x3ec093847b076e 0x13ec539835503da 0xc8423784b50916))) (q (q (w 0x14c493883b1062 0x7441bc84191a16 0x83425a85e5094a 0x1c23786710036) (w 0x2e443540318062 0x1c4ad801a80a7 0x30c4406401b8062 0x28b46164031904e)) (q (w 0x11bc25d83b9189e 0x6e2e7801a80ff 0x12012c17f0049 0x160a581851436) (w 0x323c1dd40a58de2 0x1fe03f87f68173 0x1ae455b80b11389 0x20dc418883b000e)))) (q (q (q (w 0x296a058c1270096 0x24d45e140c19c4e 0x12dc14a82af081a 0x2bdc4e040cd95ce) (w 0x7e00f883e8243 0x382a094c9cf0ff9 0x229a097c1eb13c6 0xe5c00d40318062)) (q (w 0x2cb4702886e8037 0x1a346348021002a 0x5600d8007107e 0x19ec41786f1005d) (w 0x5434d80070976 0x103a00ac007004e 0x86338839d177e 0x8445589a310f9))) (q (q (w 0x1a3402386db0c0e 0x6c003846f0ce2 0x294441402f802a 0x19ec40688731166) (w 0x22ac56d8806814b 0x11c01780210652 0x1c23780a50d1a 0x82017c01b002a)) (q (w 0x229c43588a10d1a 0x6c003846f005e 0xbe4db886e8043 0xc9c455800510f9) (w 0x1600d8129005e 0x1443583271141 0x6c00a867b0de2 0x95a002c0210d36))))) (q (q (q (q (w 0x864de806d06f2 0xc4029823f0c09 0x2d2425480fb019a 0x5400284b700ae) (w 0x6c003846f0ce2 0xee40758984800b 0x1fdc00280070976 0x1c23786710042)) (q (w 0x1c5a388310036 0x1641b883b000a 0x2cec194804b06a1 0x10d412e8c910c0e) (w 0x295c40687ff0d1a 0x20c200ac01b000e 0x11bc33880150042 0x5600d8007000a))) (q (q (w 0x295c43f8ed71011 0x1400a801b000e 0x3ec0668030802b 0x12dc02b8b490952) (w 0x1452b846f0ce2 0x12c5b9402f800e 0xbc00a887b100a 0x1c0028a570036)) (q (w 0x20c42378020802b 0x1c00280bb0ce2 0x5f2002c83b0036 0x1425b84a9019a) (w 0x54003846f0ce2 0x1c00f8005906e 0x11bc3388968802b 0x54010c129000e)))) (q (q (q (w 0x10944c689f0805f 0x311405e8c03023e 0x19c417f818516b2 0x6c003846f08f6) (w 0xc44e788648063 0x142eb8015005e 0x5401887f6805f 0x20c4003802f14ae)) (q (w 0x1641b80050bae 0x27ac43780111155 0x35a424d837906aa 0x6c33880070976) (w 0x1441f868d0fee 0x5609382d08023 0x4633d801b0022 0x54003807f107d))) (q (q (w 0x7c33d801b0022 0x2dca008c831000e 0x295c3fb801580f2 0x2e6200fc01b000e) (w 0x1c1c0a082d5153a 0x21f4581825d1b8e 0xa403c887f0b3e 0x1ffc3468955162a)) (q (w 0xa7452b801f1106 0x1c23786b90022 0x382008c0050036 0x4400fc4b718b6) (w 0x14003846f0ce2 0xbe5b9801a8023 0x1f8459b8423146d 0x205c08a800f076e)))))))) (q (q (q (q (q (q (w 0x316c1bc83550d12 0x126c0728025095a 0x11bc3fe84bb1ad2 0xe7c42c88108063) (w 0x3ec2e38839004a 0x35a448284ad06f2 0x1c23786710976 0x1fdc00d8011000a)) (q (w 0x1400386710062 0x61401740118022 0x45402a40118022 0x19c425d84ad18b6) (w 0x20c2012c00708de 0x19c400f40118022 0x2cc008401f88de 0xbe0038005003e))) (q (q (w 0x4401780150035 0x20c40028007003e 0x20dc0028007003e 0x4625b858a800b) (w 0x129443982470ff9 0x35200fc4b508de 0x3ec00f88e70652 0x840038005041a)) (q (w 0x83407d801b1a26 0xb4200fc007000a 0x6c00f867b004a 0x2a442e3887c803f) (w 0x273c493848b17e6 0x6c00f88651106 0x12d423784a512b6 0x7441bc820d01f6)))) (q (q (q (w 0x1c00280c90ce2 0x3ec00d8d130176 0x20c40028007041a 0x16003800512b6) (w 0x6e00384bb0fed 0x11bc41f896f000d 0x15ac2b483d5000e 0x299200dc01b000a)) (q (w 0x152409388370096 0x20fa00fc0050aca 0xf5400f802197aa 0x1400d856b0ad2) (w 0xaa451e801b800e 0x7c1d68038803f 0x142b28837000a 0x88c2128754804b))) (q (q (w 0xd4c0fd858118be 0x159417f804b1e46 0x15ac2b483d507ae 0x49c01286350036) (w 0x7c002854913c2 0x7e0028565106e 0x11bc25d8b451899 0x159405887f6804b)) (q (w 0x9400d869b075a 0x15ac2b483d5003e 0x6e1cb8007000a 0x189a00fc0250fed) (w 0x1c25d8a6506e2 0x15ac2b483d50a92 0x6145324025800a 0x142a480250fee))))) (q (q (q (q (w 0x15ac2b483d50042 0x5f2010c007000a 0x1c23784bb139a 0x142b5856907aa) (w 0x1c00f80210fee 0x142b5856907aa 0x159441b801b1dae 0x82c418401b800a)) (q (w 0x20c200fc01b000e 0x152453840218036 0x8600380050042 0x25644718451175d) (w 0x12dc1b2853d019a 0x60c41888110fba 0x15a41ea867102f2 0x1c00f80210ad6))) (q (q (w 0x159441b801b000a 0x33f45624005800a 0x144e288411066 0x14420401b9076) (w 0x860a28892803f 0xd3c1a882211b85 0x20c2012cf191c52 0x3894647401b8036)) (q (w 0xbe4168bb50e62 0x160421283b511a1 0xbe01782e08063 0x93c394864f006d) (w 0xbc43a2835b06a2 0x3c643c98df91c52 0x11cc58983cd004a 0x2ed45d987310ef6)))) (q (q (q (w 0x154c23986350926 0xe619880f2804b 0x15d42a980478ac2 0x7c00d87f7004a) (w 0x38a459f83508037 0x109478c87811742 0x962398b130b02 0x6e419801f0036)) (q (w 0x4c42398493005d 0x18c02d801f0062 0x6c41984730262 0x328435b401b9062) (w 0x232a017c2ef0692 0x1b1432c822f1b7e 0x246c4d383310076 0x15845b382711912))) (q (q (w 0x11a018c4930aee 0x15cc02580311bfa 0xc6418801b003e 0x20cc01881850035) (w 0xc633d84070037 0x1a0421a8cbd090d 0x73c4d28dfd1076 0x288460f40478a16)) (q (w 0x494507404b9922 0x183c34b405384de 0x13f42848e9f1922 0x2aba02ac69b086a) (w 0x1aa4303805d04ba 0x15f4368854d1a9e 0x15e21a85a31bfa 0x7c34d867500aa)))))) (q (w 0x1a5a02ac0310036 0x183c02b84fd0a12 0x11c21a84111d3e 0xc433a801b00aa) (w 0x18c83b003e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17114521721),(3,17114497145),(4,140203840405625),(5,8117549285463603519621),(8,968391031363395636),(9,139102516093015),(10,824198867473211417),(13,64987585124560023427915816),(14,544758906216522944908151144581),(15,14429438073),(16,9371900838335818244189),(17,37936842579973),(18,38386973864499875066322976),(19,14295834777),(20,15503646772),(21,5755942663878540451868),(22,100613635866649),(23,77380587498691610012000289),(24,4868310683173741297459263942762549),(26,1004412675650494489),(27,314473646348316744244521140240),(28,38386789356522893033791541),(32,7674638256168252833927),(33,10200817693),(36,10470228001),(37,2555893129225037962889614915371049),(38,1139528365683712054),(39,508950193501446169),(40,123155772538913),(41,64986515060297305875529779),(44,17531453733450004876558340),(48,563012082338471968),(51,9408979012007151460502),(52,4899151889),(56,74355948493304302285168775),(57,1148557009375387700),(58,65287787225962336526418065),(59,14942299579106839281668),(60,12281348129),(61,215419702752330950350376943620),(64,4612194978517433524249),(65,26391030841349),(67,22065220745444640378060825),(68,7379346223155702169641),(69,7379269653164534194229),(70,562980193548214313),(71,1148557009912176828),(72,8120885333),(73,824227458869207081),(74,22065036237469307008917522),(76,6752071343057685315625),(77,5111711973283449530799767854121013),(78,14228070487),(80,123705863938064),(81,463924091624529945),(84,69823015288879),(85,8486403041664314974233),(87,1139528367697231896),(90,11953873010817193541636),(92,14647043595785652609042),(95,309519165997558267717840388125),(96,59544245623418510056718409),(97,633902377621617325143594959038),(101,1139547610023682263),(103,33549831559837081724575750),(104,8523382169133892935827),(105,20771479527182207147364574256085278724),(107,968374535534575763),(109,5192923324204900924559546804740137),(110,9335115471768526487716),(111,990910679572783251),(114,534854480019500388186961190964),(116,309521886191296826383117172780),(118,117659958190103),(119,12913153249393488019533),(120,117108525670534),(122,14363033724),(123,702645114753835061),(124,77077913344507014826090704),(129,5608368711287790272536),(133,752141273166848007),(137,14942241046059001913414),(139,12214247453),(142,633893310382394418246206496801),(144,14646962521644497838084),(145,1974344),(151,37783064338996525166714933),(154,9076798001593970114713),(164,13489799208),(167,572025878998401077),(168,68722228437009),(173,4649007395824112091212),(174,1148554810285105371),(175,1646712),(178,74356907868122318575288452),(197,66498484090637877402304657),(202,4169369527510876241969),(206,12215091253),(210,572017632728244265),(213,774709854475821097),(223,255041642285554043416111022104),(227,4686036006255144190012),(228,77380661308244735986761873),(230,7933032307332046069895),(233,180756777189407977340477317124),(236,136351656091689),(239,16979255381),(246,1013428127953821748),(247,220455974060076),(248,9408875425917187055816),(251,508950193501446151),(255,68727664525357),(259,1974374),(265,1480766946375792021628752140361746),(266,37480869804611960045961244),(267,62129789739025),(269,139102583955577),(270,508939745993400345),(272,69825900978223),(276,572013781216280623),(280,1787959292192882713),(281,7231862353554964619397),(283,8322211925),(286,77380661420850671200747726),(289,4612190463370652401708),(298,563012081197359145),(300,62129789452333),(304,631425893449107672498288910496),(306,3489988632),(310,1080961229026328617),(313,483381),(318,12282388532),(322,1013430326977044532),(323,3800421132488487018521),(329,38387859344250806005465113),(331,572025877320769606),(332,68010268698601747398205585),(333,846774597487591476),(336,11073388584),(337,34155475169369097972744221),(338,222105577119788),(344,77078208559968937301237943),(345,77380661308244735986737297),(346,8117414155484079988869),(349,12282175540),(351,50583239622709),(352,16711606312),(354,4685936913317500477465),(355,16710533160),(356,38388006967750691788636218),(357,16711360552),(358,100065759109161),(359,1116954834894135313),(360,136351656902697),(361,136349642825769),(363,33539064520742),(365,684600473298567201),(367,5192928282312656551857600070910005),(368,3173168776439746789401),(369,1139547610023633044),(371,1139547610023633084),(374,34155733477834273237237789),(387,4612194978517433622553),(390,633902378470289150823752196309),(392,69827377463343),(393,463910897015136263),(395,572025879065714767),(400,12281348136),(401,572010482681225241),(413,5192918373956085552022920720220375),(414,16712081448),(416,9445881502405955821775),(428,38084963779533401053650969),(430,1148557009912299708),(441,5192928282312287594472423474921662),(443,8301994186211859808392),(451,16711753768),(453,508935897702727709),(455,900782054391398432),(456,6612318096553315727870111797805062),(458,2576135918400793430707230954848280),(459,1974312),(462,463901001746030614),(464,8302007728900203028615),(465,508960087763918877),(466,1153060607526371541),(469,572025878662987793),(476,8523395679932774555780),(480,9445746396616157946009),(481,139096341798996),(484,1646632),(485,121502545084448),(486,224306412503116),(496,8302007728900605714585),(504,172882053839338143529790310381859392266264),(506,5839167517),(510,56630687965263),(518,968384434159108228),(521,53332622778385),(523,524924358466898575778549973036),(525,4686035973815725793288),(527,1315080230934831108),(533,436900846203306001),(536,968391028141760564),(541,1148557009912316124),(542,609136020532996767301737037958),(547,21460573363691889757585447),(549,17531379964489209334792196),(550,1148557009107017943),(551,3557007385),(556,1824008432324231172),(558,29139809837073),(564,2089320948200522316165638569402393),(565,2576175538828874190838386907365422),(566,14757823148216879308818),(568,2576175538829316989266697464004652),(569,436895898267099168),(579,4612194978517903646793),(587,628941248031092350388593606804),(589,968391031027605556),(591,4685981958108189401125),(595,10805035056),(600,1013428127551529110),(611,508967238280945737),(615,136903762026520),(616,8855396532612066312278),(617,77380439947315850935247001),(618,123705863905296),(624,1787976884513071108),(627,1139543211977121980),(629,77379554481080116186423441),(631,628947897159993720095716720790),(632,1139537157682937943),(634,9187564039927376830671),(636,9663946777),(651,1112515566226948150),(654,3542202751401538994252),(655,68010194893611054184792209),(657,77380661308244186030014624),(658,9335065932714931200006),(660,1013432526134952140),(661,65289927034751441219412030),(674,1121520016971981000),(683,33551454891329966674599942),(696,572019281995890735),(708,534855081420025464646959177766),(711,4161118240),(715,986407079945412756),(717,1819484489316114470),(722,8302025744948517314766),(723,56629546967087),(724,77380661308242536896782496),(729,4612235519709502054408),(730,4685909891720541560857),(736,2576138397605417973879515526840364),(737,572019281995685929),(738,65289410570969868984828037),(739,463909248217456662),(743,1892392),(744,68723637968928),(745,1480759518735630159382039777918980),(748,463910897484898321),(750,2039848),(755,8302003217600370327684),(762,9335160510514854535318),(781,110621398517234025747955790),(787,10469777441),(813,999917328065290387),(815,554003234219024457),(825,62127776178221),(844,959370085729984564),(846,68727731888181),(852,414377900197355526),(853,499943544405434376),(857,42540468506038256780661755525161254965),(861,76473450434699700238286993),(869,572025878663061551),(873,563012082338471996),(889,10268082216),(890,213856219611140),(891,216055242866692),(892,14362312789),(893,218254266122244),(894,6509764616),(895,213858904293420),(896,222652312633348),(897,3318039),(899,508963389318750249),(902,11953868506118054551622),(903,3350793),(904,563017029201076269),(906,172882053839338143529901008860700159057944),(907,240189082819691435953056456774),(909,3350807),(910,3394583760066339667993),(913,3318043),(914,3350811),(916,1315080231606091780),(917,6510272597),(919,3219749),(920,3252517),(923,391851654649405462),(925,3252519),(926,572019281995743270),(928,563012082338439197),(930,222105442885678),(931,217707194990636),(933,222105241501740),(934,224854020571180),(935,436900846203641888),(939,216060075294796),(940,983142),(941,37478951172067865758367772),(943,9445872506202151641141),(947,563003285104205849),(951,3252549),(953,3318085),(958,3318087),(960,222657145061452),(961,9445746393866841956512),(962,217709342736460),(963,27381252195),(964,62128917299217),(966,33853465129440271045066768),(968,3318097),(970,8302039254097997709509),(971,15053007084392475664460),(974,3318109),(975,117108257234972),(978,572024226576769071),(979,3318111),(983,572019281593229374),(984,572025879736934487),(985,2213848004917117108228),(987,2213848004917117394950),(992,1148541615004664012),(994,69822142816288),(995,140202833862860),(998,68722496970784),(1001,1157565307067269232),(1003,544757998046121431976292982854),(1004,563017030140936269),(1005,2271867587300460226150969687719952),(1016,9298113876332685008950),(1021,572019281996005446),(1033,1135023664799686749),(1058,553996086185402441),(1059,2576175538829759720132764454305838),(1060,7822239228153448603702),(1061,1144053407936053374),(1062,1646704),(1064,67103352950395507508174889),(1066,2576145825246059582091927163838489),(1071,15053106167432971141196),(1072,14295441480),(1088,68010268680586249578455185),(1092,7379269648765816676439),(1095,116556286443604),(1101,4612235519709502054433),(1102,69826370838587),(1103,1842042070140002336),(1119,33854018585813373099032620),(1120,69827377741886),(1121,1946361878),(1122,563012081533165641),(1124,110511187443849),(1125,4026982453),(1129,4685936895723972141081),(1131,572024230469492798),(1134,4685981958111478079561),(1135,69826370789398),(1136,51682885394454),(1138,4612240023311276949550),(1140,1842020079102066713),(1141,6174728277),(1144,3557179421),(1145,68723637919792),(1146,1148557009912430812),(1147,77380661380305078804144288),(1148,633902378359595112352035946518),(1150,3542202753600629358668),(1151,572025878663061566),(1152,4685981958111276752969),(1153,1040449724912705683),(1154,990910129816936500),(1160,3557138473),(1161,86321931657268),(1163,436895896790343705),(1164,9335137992515777699993),(1165,3691421732),(1167,572013783632502857),(1169,140202699579596),(1170,3320765255823988736044),(1171,117107988676660),(1174,15089679859869974413318),(1175,9335025395928627650612),(1181,572010484829167641),(1182,495452590437032015),(1183,37783101318059662709833774),(1185,139103053660317),(1186,46733808074805),(1189,51133398310982),(1190,118207768879236),(1191,100615582834820),(1192,51132458672198),(1193,119861063303365),(1195,117106310848599),(1197,123709488275657),(1199,117108257235078),(1201,62126568054816),(1202,572019278774345760),(1205,69827377725500),(1206,69822679744544),(1208,224858516987950),(1209,69822679760934),(1213,9187478466036428349572),(1215,33854018585810625662386222),(1216,572010484828921881),(1217,4685936918815998140457),(1220,563012079385419817),(1222,3320792278522472734724),(1225,4132561606655657492524),(1226,572010484829143110),(1229,8117535783463230349364),(1233,508967237542551593),(1234,69827377856604),(1235,69822679785510),(1239,8389361717),(1240,508960090381426720),(1243,4612194978515151822873),(1244,62125158744072),(1245,68010268680581851062206621),(1246,4169401049959085973529),(1249,68727664943149),(1250,508960090515644448),(1251,572025879736582199),(1253,4990044759106894406187790411268144),(1256,16711606324),(1259,62126098341920),(1260,6174711827),(1261,8523368657784918974599),(1263,2287643987311497232388),(1265,4132561614353581309996),(1266,53332152868889),(1267,572017632124248097),(1269,508960089106333764),(1272,328801260268757017),(1276,1013427027301343385),(1281,2535578531971291479010751478612009),(1284,1139542655241158743),(1286,68725651234869),(1289,1819516376025833504),(1291,46734747705349),(1293,328793011515498503),(1294,34156250045217882449068076),(1295,27203967239142594794635270),(1298,6509764630),(1300,38387896282777701094899756),(1302,139103053717710),(1303,572010484829126688),(1304,255033179546553311831286497284),(1305,3800421132487614603289),(1308,572025879400980509),(1311,16912924725),(1312,68723033915421),(1316,990910679572783237),(1317,1143997876691714056),(1318,4685909896117984157740),(1319,1144030862041358423),(1320,1144031967324389497),(1321,14363033721),(1322,33854018585804027250196524),(1323,999917329071923353),(1324,563017031214342189),(1325,4649007398023202455628),(1328,53330340814865),(1329,16711360566),(1331,508960090515800137),(1332,16711360564),(1333,69826370822199),(1338,74357239914028594380767382),(1339,77380144799410672321093833),(1340,88520953921552),(1341,328789163828887577),(1347,59927410679853),(1350,69827377405997),(1354,972895730301067411),(1355,118209782145156),(1357,38387490413869084560539692),(1361,139654687866952),(1364,9445818456958974992544),(1366,972894631594598548),(1370,9076811516241478590614),(1371,508960090381426713),(1372,572025879736934494),(1374,77380587521266241387331744),(1375,136903762042976),(1377,68725651185693),(1378,38387564173826530413551648),(1379,463918595878494230),(1381,495452589698654246),(1384,572019282331623472),(1386,131951059410985),(1388,9335065929974743187604),(1390,69827377872958),(1394,1135033560404377661),(1397,138004548583588),(1398,110621398472192531379150926),(1399,3136320334185749331972),(1400,508960089106317320),(1402,9445881522749001294014),(1404,69825498669118),(1405,40878142403238241520247975905333608473),(1408,62126433706001),(1409,62126433837088),(1410,1892424),(1411,3173083187703512612868),(1412,4575283472122610548780),(1413,9408960997608574746814),(1414,34088551653395),(1415,53332421550148),(1416,572010485097168925),(1423,563009333156831302),(1428,314466089750377500405987090461),(1429,69822679752751),(1436,16911884341),(1440,9335065929424986906676),(1442,117108257234996),(1445,1148557009375387855),(1446,12282175528),(1448,463909248687333417),(1451,56631425687559),(1452,22542136057861),(1453,463924644064911433),(1454,4169401060405856100425),(1456,83569393541149),(1457,1153060607123234868),(1458,69825297080375),(1459,8523595835),(1460,47834460512309),(1462,360328107062009881),(1463,572024229395554336),(1464,69827377455136),(1465,40134926139417),(1466,247720521641435143),(1471,572024229395554366),(1473,1121517267924459716),(1478,1837521980522930254),(1479,563012078579982361),(1481,222105241526313),(1484,4648863265240792809516),(1486,7969961829224622252167),(1487,9371936899574268936264),(1488,38386863166017186210103340),(1489,62128917020689),(1490,9335115471767049961629),(1491,572025879736737840),(1492,116004651442244),(1494,314470926228473253214082777141),(1496,68727664812061),(1497,1824027674583752780),(1498,1783495277937418316),(1499,1121517267924459668),(1506,279256165937225769),(1507,13429792697192867651637),(1510,38387933104204405648506956),(1518,9371905340287721914396),(1521,2089231806845254059076751080964100),(1522,1013428677709635731),(1526,68727664902197),(1530,819724959559327847),(1531,508963386433019940),(1533,572010483016982553),(1534,9372080965826292457557),(1537,563003284903239712),(1538,8191327264458147291289),(1540,508963389319012425),(1541,572019281996005438),(1543,463893304023654407),(1544,9076770979996407218326),(1549,120960709206217),(1550,2039910),(1551,563012079989465129),(1554,8523368657785120546951),(1555,4612194978516762697760),(1557,6376087637),(1558,990910679573217413),(1559,508960090381541455),(1563,40133852315653),(1571,77380144799408472895103136),(1572,9076770979996205965462),(1573,1013431426824708302),(1576,117108525670452),(1578,69827377741879),(1579,572024230469492791),(1580,1013428677710028948),(1581,9076798002144061571207),(1586,572025878663061559),(1587,3691421725),(1588,1139528917520195737),(1590,1013427027636887700),(1593,572025879736934462),(1595,860291444220592181),(1597,69823015346224),(1599,5756068781163868618805),(1600,13429792702691700809772),(1601,633901772974231070992236191904),(1603,216195324518277127),(1604,69822679760918),(1605,68723033800733),(1607,1787969185918369801),(1608,62129789599785),(1609,69827176546359),(1615,544997682218082321),(1616,130299711848496),(1618,4648863265240792793127),(1622,32988905971753),(1623,139653010940109),(1625,30829748465705265861550086),(1629,572025879736991852),(1634,13429720619805472890917),(1635,123709689569481),(1642,83568722632727),(1647,118211795820692),(1649,37936372719621),(1654,1004372544080191591),(1655,572025879535558743),(1660,572024230469156911),(1661,9076811514592278274198),(1663,9445746396616225054880),(1664,75264524615086170844102863),(1666,77380144799411771630887057),(1667,1139534415213011092),(1673,40134926082070),(1674,391853303446970393),(1676,463918595274121235),(1677,56628540219439),(1678,495452590436966473),(1681,1139543212782469326),(1684,3557171245),(1685,4649011904371877331020),(1700,62127776063527),(1701,1139534415213011140),(1703,37480869867659605177909324),(1711,123709689569425),(1713,53332622811168),(1720,1148557009912447198),(1721,15053115172981817532478),(1722,508967237542551600),(1725,1819487238497837088),(1726,436896997912944708),(1730,67103352950413652806238343),(1731,29017651170518961356374044),(1732,572024230469533775),(1735,1783478785128718412),(1736,13503521126143398363185),(1737,68725181423645),(1739,508960090381426717),(1742,572019281995808830),(1744,68726724984885),(1746,463904850171043881),(1748,8389492789),(1750,463901001410486280),(1752,1787996129121157170),(1756,77379554490085665703985309),(1757,572008833883758630),(1758,1139534415213011077),(1760,572013783363805225),(1761,224854221955118),(1763,53330475089945),(1764,572013782222954537),(1765,9335137992517053087797),(1770,328789163828871193),(1771,122608030015634),(1772,69827377856572),(1773,69826371108919),(1774,572025879736934455),(1777,124257968168997),(1779,68723436593188),(1781,572024229798355023),(1784,4686022487208381456452),(1786,8523726907),(1787,8389091381),(1788,98531217821736868141146180),(1790,572010485164662857),(1791,283753167957860360),(1792,122602056712224),(1793,62126568210473),(1797,68726724976693),(1801,68727060545581),(1806,463918596079820822),(1807,30829748429675369062522886),(1809,563017031214809165),(1812,222109872152620),(1813,11953868502269360668676),(1814,572019281995743291),(1817,67627347927078),(1818,1121518367771648213),(1820,3800452665382795665449),(1825,50583239729157),(1827,53330475032593),(1828,53332018634781),(1829,47831507476487),(1830,62128782958640),(1833,1783487578738401321),(1836,1639378441399410732),(1837,1013422626637553797),(1838,572025877991931983),(1840,12214304821),(1841,12839492374438441771036),(1844,727939572700690847966047551493),(1846,123709890871453),(1848,1783494178157273166),(1850,247727118711201797),(1853,123709890199580),(1856,30240126869509),(1857,1085491219885859022),(1860,3557064723),(1861,572019281996005431),(1862,9187514462393827377205),(1863,77380439947316950446899353),(1866,418863904819781661),(1867,563000536124137532),(1868,1315105520574857220),(1870,328789163828887559),(1871,62129655382057),(1872,19663732835),(1874,139103322218702),(1876,9445746397715736690721),(1877,2213848004916915970054),(1883,1955562059937267892228),(1885,1974392),(1887,85768417288277),(1892,2039880),(1893,1153060609606656157),(1895,572013781216305193),(1897,12214853695),(1899,53331213230105),(1902,222854899623056136559195734025),(1903,40134926114841),(1905,508967235126427693),(1908,29140413915141),(1910,572010483016982557),(1911,463901001544704022),(1916,1892472),(1922,1819524076029780000),(1923,69827176570927),(1929,222105442828317),(1930,369324308247527443),(1932,3557138464),(1941,1819484488779169821),(1946,571987392802971689),(1949,436891499951816733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2608124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2472386bd042d 0xc60188830808f 0x30ac201822d1249 0x2b417882fb077a) (w 0x1ac21b841308e6 0x61c12d8a611c8e 0x15dc44f8b8c80ab 0x244454d40578aa6)) (q (w 0x2d9c4f3850909fa 0xf3203fc057004a 0x15342168579113e 0xedc76e83bc814b) (w 0x4d450f8ba8815b 0x2940568379070a 0x37f44ec85490a9a 0x2ce18986a88163))) (q (q (w 0x2ca05dc7811726 0x10b405d8af9068e 0x2c40128b670afa 0x1f72058c07f1bfa) (w 0x31a02ac01b00aa 0x193c74e8a1f021e 0x2bb46fc89250456 0x50c48889e70c36)) (q (w 0x1c6c3e48b930ef2 0x2e343c087570e4a 0x15ec5b3850909fa 0x3c52059c057004a) (w 0x1c8c37d810f0286 0xd6c23e805d0e06 0xedc1de874b0e8e 0x24444f384050c32)))) (q (q (q (w 0x945b3857b0166 0x8ca059c4fd00ae 0xfc00781e3032e 0xd5450f83b10066) (w 0x12cc32d846108fe 0x153405280ad06f2 0xfe08d86790a92 0x6c40f381991741)) (q (w 0x2e4c3548e9d00ba 0x79a02ecb670f02 0x28a41a383b50332 0x1743438af9161e) (w 0xfc012857d085a 0x15405989d91bfa 0x18d4249801b0162 0x19e400f81550062))) (q (q (w 0x1fda018c82f024e 0x6c018803f9dae 0x392440840319062 0x1d7a018c03100ab) (w 0x10d412e86450bd2 0x142c27d88b51176 0x1762b9867b0dde 0xd446b9857b0779)) (q (w 0x2f140ee81db1b86 0xcc44d380571236 0x1424002805d1e6a 0x25fc2bd86aa80bb) (w 0x1fc36281dd004a 0xcc44d380571236 0x17431a801f1e6a 0x142427e80310036))))) (q (q (q (q (w 0x7c6fe80388037 0x6e41880310036 0x96308824d1ae9 0x278c3b983631be1) (w 0x2f1c6f387bd0336 0x143c34081eb1c16 0xb0441e403189fe 0x1a3476589228073)) (q (w 0x21d402bc43b0dba 0x20fc27d803910e2 0x1e04782405d8a16 0x1fe28484fd0f5e) (w 0x1b141a686111b85 0x13f43d78b8d032a 0x1b12052c5770a12 0x2b6139834f175a))) (q (q (w 0x252058c2cb0ffd 0x35d4095825101fa 0xbec1ae88af143a 0x9c4145827305de) (w 0x17441e85cb030a 0x17627d84fd0a12 0x25641e82cb0fed 0x2d94052405d80ba)) (q (w 0x3b4c417807f0aee 0x17641d803900ba 0x284a03fc3871061 0x61428484fd0f02) (w 0x17403f883c814b 0x2942a980ac80bb 0xcc40c2850909fa 0x17675d805c80ff)))) (q (q (q (w 0x20f2052c22514a9 0x113421d40ad867a 0x17441940b391ea 0xfbc47a8cae80bb) (w 0x248c42040bb8ae6 0x2ee71a8b830176 0x18241608ddb0ff9 0xd42a485cb100e)) (q (w 0x20ec05d8c1b18d2 0x20f4056805d1c6a 0x15a4691403589f6 0x1765a588f50876) (w 0xbf402e8eed1125 0xb044248ebf1036 0x180c63b40ad89f6 0xd7436e89230d66))) (q (q (w 0x19b42e588f50876 0x1fc16088168177 0x143441182cb0fea 0x13ec05680bb0042) (w 0x8601a883d1066 0x10f202ec05d0175 0xb2c63f80f71836 0x11bc25c8bb7185a)) (q (w 0x20f42e5866d0042 0x3982010c4fb006a 0x20fc41e82ff0582 0x3b5c41840218042) (w 0x306c41940358042 0xd627d850b006a 0x1fda03fcbdd101d 0xd44198bb70f3e)))))) (q (q (q (q (q (w 0x13ec2858513107a 0x2b618e81aa806b 0x220a05dc0571125 0x39c4068ed71836) (w 0x2e7a05ec891176e 0x2edc02b807f1dae 0x20c203fc1550176 0x2e74417403f807e)) (q (w 0x12e42378ecf007e 0x1fc5db8c6901e2 0xfe41984fb017a 0xfc41d83a31021) (w 0x1d6441e80350042 0x13ec02b8840807f 0x15c407407f907e 0x1fc42a87f680af))) (q (q (w 0x20ec03f8ecf14c6 0x1fd4161884880ff 0x17441488551d9e 0x143403f88131046) (w 0x8427d803f08f6 0x17543ac883d006a 0x29dc2a24021907a 0xfe74180358dd6)) (q (w 0x20dc03fc5630f29 0x8f205dcb831c6a 0x15942c983410676 0x20ca05ec6e302ba) (w 0x2ee01084fb0176 0x21fa063c021106d 0x13ac3f685db00d2 0x20c2064c6e7097e)))) (q (q (q (w 0x3363ee85db00d2 0x108c64840d58fee 0x12fc27580d481c3 0x1a455140d58dce) (w 0x3c62b280eb8fe6 0x15c078843b01d5 0x15e37384bf09d6 0xf9455e80ad15d5)) (q (w 0xf5472d85fd1d96 0x3540c684d30782 0x177425f86e70196 0x23f2056c4fb018e) (w 0x20ec12e8ab91c9a 0x32e2e584931072 0x2f625f85cb0179 0x175406580d59082))) (q (q (w 0x20fc28a850309f6 0x31c05d8021015a 0xbfc769834e8177 0x3e42ce81751082) (w 0xd41ea82c108a6 0xd625f84f50dd6 0x20ec6ee82c1105d 0x35401a85cb1072)) (q (w 0x20fc06380bb006a 0x3b2201ac4fb015a 0x2b63fb88111dbe 0x2f42c98d01007d) (w 0xfe25f86e30aca 0x2b601a80ad0bb9 0x2e0a05dcecf102d 0x298a03fce3500fe))))) (q (q (q (q (w 0x1fc44540bd9d9e 0x2f641b85cb017a 0xfc05e807f1125 0x21aa03fc2cb106e) (w 0x22844548ecf0586 0x20fc02e82cb0b96 0x17627d881f0a32 0x3a3416181170175)) (q (w 0x17401f88410b96 0x2b403f82cb09f6 0x8601084fb006a 0x139c37481631551) (w 0x244464040359a0e 0x86010883c80bb 0x1fe459850b1119 0x224a056c3091959))) (q (q (w 0x641b140bb97fa 0x157c2b185a4817b 0x32e1be8558818f 0x278a06ac2cb1079) (w 0x1214350846506ae 0x12c453a40eb8902 0x13041d040f1897a 0x3de26083e081e7)) (q (w 0x3e60d9822103c9 0x61441d80211361 0x2afc07ec8310fee 0x1b74186410f907a) (w 0x20f208bc1f1022b 0x31c4bd411f8bba 0x2b64092cdbd0a62 0x31a094c46f106e)))) (q (q (q (w 0x20fa09ac5631896 0x84094813b935e 0x4a641e80fd021e 0x32442118ea90261) (w 0x124098413f80da 0x158c0668ea509d6 0x1824373806d027e 0x15a066c83d183a)) (q (w 0x33476f88290a72 0xbf415f4057907a 0x208c29c80c8819b 0x20dc02b888d019a) (w 0x43c07e811f0252 0x8409d883d0042 0x20da02bc8310fee 0xac416640c981fa))) (q (q (w 0x172c2b286e30186 0x43c08f80570192 0x32606a8057907a 0x33660e8ecf1081) (w 0x32206ac2c310e9 0x295a066c83d019a 0x33453140fd826a 0x23a066c83d00ae)) (q (w 0x1b742e5854305be 0x268c6d288a0811f 0x2bd46b883290c0e 0x23c76589431246) (w 0x1a3436e80b3022a 0x172c26281f10cda 0x23e531813b053a 0x19e130813300cd))))))) (q (q (q (q (q (q (w 0xca40338c1f107d 0x23c2b286e30186 0x33441d84c50b96 0x32441e80570042) (w 0xe1c41e40219062 0x20f42ed802080af 0x2f405c40219d76 0x1dbc5208c8b04ea)) (q (w 0x1bf2033c51b0f0a 0x2712047cd8f191e 0x13844ef40b382fe 0x311c3e38d048173) (w 0x2f60c886e50996 0x2c4a78be500e9 0x27e4265818d07a6 0x222441d400b81ce))) (q (q (w 0x20d441b8841183a 0x10ea03ac83d0042 0x10d470084350796 0x2d8441d8075107a) (w 0x1b7433588f88193 0x43e1c080cd8d1a 0x32641880c91021 0x35c430389a30595)) (q (w 0x4542a480b2822b 0x20ec41e80c900ea 0x1d641b88311022 0x20fa059c0211069) (w 0x204441d80750e82 0x1d60af88371062 0x230a064c38b0581 0x32208ac02101da)))) (q (q (q (w 0xb02064c83d02ee 0x454064887f16e6 0x36a064c83d02ee 0x14c417182cd026e) (w 0x177441986e70992 0x20d441e883f046e 0xfd441940db8042 0x14bc3e08e8e822b)) (q (w 0x13240c881c91abe 0x5443f041298dc6 0x1ff443a815d0252 0x45460e8bf518ce) (w 0x1d441e80db0bba 0x1d601080c9106a 0xb0c17e80431605 0x20ec03a8039107a))) (q (q (w 0x28ba01cc81102be 0x20da03ac435030a 0x2102064cc1d1112 0x30740648105021e) (w 0x36e41e8021106a 0x36c43a80ed021d 0x20f441a80c9183a 0x20f416088310042)) (q (w 0x15e04a8057107e 0x22bc1ae82ef1605 0x2562e5818500ea 0x172c04a85db10f9) (w 0xe044de40958a7e 0x20d401c80951d92 0x20fc02b883d0042 0x3544074095906e))))) (q (q (q (q (w 0xe7406680c9907a 0x33641e838111ba 0x3ada06acec91079 0x41c6ba80650c1a) (w 0x36e12e81091b5a 0x36c0648ca111e9 0x35446e8435019a 0x20d401c853f0eb2)) (q (w 0x20dc02b825d107a 0x15e41f8021012a 0x20ec02b802101e9 0xe940b18c8280af) (w 0x1324373853905ce 0x15c419883f05c6 0x20f40108835046e 0x3fc04740578072))) (q (q (w 0x61402b8c27144a 0x6141c780b31062 0x20ec41b883d070e 0x23c4db8056811f) (w 0x1c5a047c83b106e 0x133c41e40958702 0x1b4c04a40c9811e 0x11ec058843505fe)) (q (w 0x20d441b883d183a 0x25602b808f0042 0x1dd400b870f00dd 0xcc4f5870d077a) (w 0x10d423d8a49001e 0x13ec2878ba301be 0xbfc60e8a670702 0x20d401c883d0162)))) (q (q (q (w 0x84047883700ae 0x20f41c380c9012a 0x9c406d8eee802f 0x20d460e87f714c6) (w 0x8441b8017107a 0x20f42ed8831011e 0x3842ca40179076 0x210430489010a92)) (q (w 0x14cc17f8b010142 0x1b8c15987dc80df 0x13242998b0100de 0x2cc3ac883105fe) (w 0x47c00b803900ae 0x19f467f406f907a 0x1324299859712a6 0x1fdc073818d13f2))) (q (q (w 0xe400b883d00de 0x5e41d883d0bb6 0x2da441740399066 0x2cc41e80390582) (w 0x109c3058c908073 0x387414380ff143e 0x26bc2818e4b1062 0x5c0598c1d1066)) (q (w 0x1be41e803900ae 0x285c083808d00f5 0x20c417f8463073a 0x8441a87591066) (w 0x5e02b80170072 0x1bc00b8a630fed 0x20ec41e85db107a 0x1eda00bc83d0baa)))))) (q (q (q (q (q (w 0x1a0402e40218622 0x1d1c70f81208073 0x1760fe8ee280af 0x1be30785530d7d) (w 0x154c3be83df1bf1 0x1d44e28f05158a 0x20ec0c28435156e 0xf8c56240759082)) (q (w 0x182455b89c5098e 0x1d4420883b030a 0x20ca03ac7f7106e 0xc2c10e401b8036) (w 0x9346ff8cf880f7 0x13c17f846a811b 0x1a0404685b31bee 0x1410d408f80da))) (q (q (w 0x1d441f80170012 0x2860028834812b 0x25403a8307002e 0x44461b40759076) (w 0x1d441b40958006 0x2b0c283806680eb 0x1d603a87f680cf 0x145a058c4ff16b9)) (q (w 0x173c41c40b38cea 0x3ec1bc8c108193 0x352c1aa812d13e2 0x372066c06d096a) (w 0x120c2f482ef06aa 0x89c23386411c06 0x14946598b070456 0x344c139803b03a6)))) (q (q (q (w 0x6640cb8a7b1066 0x35612e8dd50336 0x35441a86750199 0x20fc03a80c91072) (w 0x35618582e0819b 0x39d43d28df700ad 0x15e3408a591436 0x204429984eb0fb9)) (q (w 0xbfc58084b501aa 0x1a6c00b867b0dda 0x13ec27584f881ab 0x1bb4420896b1022) (w 0x5c33d82ff02ee 0x20d406a84b50d36 0x67c750865681ab 0x2c1c13a8e8908ce))) (q (q (w 0x4ac098805b00c6 0x15c419868114b2 0x15e066807501aa 0x15c06dc5cf115d) (w 0xcb45d3841680af 0x53c44d8311068e 0x3543408a5905fe 0x36c02b8075019a)) (q (w 0x3ba46fb805880af 0x39b4063405984e2 0x3ec55a8c491022 0x296402c80b31a26) (w 0x1b4340807b011a 0x15c03a84b508de 0x20ca02cc841019a 0x34c465407b811e))))) (q (q (q (q (w 0x307a046cdf71d02 0x9d46d8408f9732 0x2c1c7388aef0d3a 0x352401d84270d52) (w 0x9346ea8a7b0336 0x37dc05688c5011e 0x1ec4498a4b011a 0x15c03680cd00b2)) (q (w 0x107c6474057906a 0x18c44e87470e62 0x166304813105c2 0x109c2178bcd1815) (w 0x1ee2b883331e0e 0x1ec170805d00b1 0x1eca02cc6090ae6 0x236098805b00c6))) (q (q (w 0x174694849f051d 0x15c02c8074811f 0x367434380ca80b3 0x2ce30483311926) (w 0x32e2dc84470b75 0x192c145834511ad 0x1e9c05980cb0ca6 0x18246fa89e70e96)) (q (w 0x1824047857300f6 0x210402c805700ea 0xe140dc85be80b3 0x23e304808e8167) (w 0x3244568842f1989 0x1efc0888e8904ba 0x22743a5874d0e06 0x1b4096808f0f6e)))) (q (q (q (w 0x1ec30480b311a6 0x15c03a88410ae6 0x15e00b80a100b2 0x16639d8e690df5) (w 0x124c52880131175 0x5c045884080f7 0x89c479408b875a 0x1643a38e5314f6)) (q (w 0x3454725812d01fe 0x22c02b4059815a 0x22c4ab80088117 0x162004c01700ae) (w 0x15c064806d1bee 0x30246c340598012 0xa2c2f5894b0ca6 0xe040488da9135e))) (q (q (w 0x19a045c2ff002e 0x24452086531812 0x15cc04580170702 0x164004805700ea) (w 0x17d2004c7f71076 0x15e33c8dbd152e 0x296423581f70f6d 0x1666fb88c50d02)) (q (w 0x5a033c2070011 0x22e41a8075803e 0x264a047c01f1069 0x2fb41f18311151a) (w 0x28617f896b0d02 0x2b644a80051151 0x16dc22080ef13cd 0x8c1df83bb06fa)))))))) (q (q (q (q (q (q (q (w 0x1e443d38231191e 0x1d14051874717c6 0x269c586820105e2 0x8a4198891b1196) (w 0x371a011c06904e2 0x112a051c2210666 0x23458382f104ea 0x16c78c812b0046)) (q (w 0x28c0c2813100c6 0x474c8b56811b 0x1cc4647812d0222 0x28c001841e8147) (w 0x1d2c3a387030e62 0x254394400380ce 0x1e843d5872f0e36 0x38cc5ad8559037a))) (q (q (w 0x1b04327864b0d0e 0x8c30b83330d8a 0x19c0048635011a 0x2431a80230006) (w 0x20fa001c06704e6 0x20fa011c811006a 0x12041aa84fb1b96 0x20dc0118833128a)) (q (w 0x20d414586550012 0x234227800305f6 0xe004863500ce 0x18d40018df70141) (w 0x20fa001c08b0012 0x16c71540238786 0x1cb439986f50ee6 0x2b1c01d80ce806b)))) (q (q (q (w 0x194c32a8d1d0b7a 0xee1c0819f051a 0x232c61b82011461 0x37dc68c81051236) (w 0x347406785bc80b7 0xa3c14683090ca6 0x403183bb0032 0x368200ccdf70702)) (q (w 0xec031c309150e 0x37dc02d8019006a 0x5c68c80910702 0xc00b80910046) (w 0x34a46ea400380ce 0x1a1c2ac40198332 0x29ec2db89e70d82 0x1d141a283490f4e))) (q (q (w 0x2dcc1c2837d0f6e 0x3b5c03680f90032 0xa2c3298b568047 0x398c4ec40358f6e) (w 0x338c37d8e2b0882 0x1dcc3c8879d0626 0x9cc3a283490e8e 0x27c41ec844f00d2)) (q (w 0x3b5c5b9802316da 0x4b400c80f9006a 0x3e401a82ff00da 0x23c00c806d025a) (w 0x19c00480170c6a 0x60447440198006 0x247c2a883cd0f1a 0xa1c1ec84690c6a))))) (q (q (q (q (w 0x8e1c08b6d07fa 0x1ec3e98db91121 0x26bc41b802b0786 0x15e4695894b089e) (w 0x108c0488b7302ea 0xa1c1ec84690a92 0x8c1c08b6d07fa 0xc00c8635002e)) (q (w 0x1e02001c00900ce 0x3cec5888bb30e9e 0xe00187f68013 0xeda004c17f0011) (w 0x66216850f1d2e 0x8e34087111329 0x1b2c3a580311419 0x2492015c0170122))) (q (q (w 0x1f6c097806b01f2 0xa5c3c0802b052e 0x5c048891f062e 0x2c7c3cb402b8702) (w 0x5c04889930e1a 0xc63a687750702 0x278c3de83fd0225 0x382c4a8894b178e)) (q (w 0xe0400b8091141a 0x8c03587da806b 0xc5c14b802b0836 0xe0400b8091123e) (w 0x92c2d3834c8047 0x1a9430e865e8057 0x1d341e389510f96 0x8c1c080350062)))) (q (q (q (w 0x24945d9842a8047 0x1445a40318e8a 0x8dc43b40359132 0x1c425403b90f2) (w 0x19e33d82d280b7 0x1704362864b1279 0x2692034c3311926 0x230457c82c908e2)) (q (w 0x14442406b95ba 0x1440e407b90f2 0x337c41a408b9052 0x256287885e811b) (w 0x20c2050c1231075 0x52441840a38792 0xe00180a28167 0x82065c0071081))) (q (q (w 0x18c121402185fe 0xc033801680c7 0x19e11b81028007 0x3c1a066cb4d0005) (w 0x33441740cf8c9a 0x34e0138002819b 0x20d400b80131671 0x20d400b809d019a)) (q (w 0x33600b801f013b 0x6fa06ac0271109 0x9c400181270452 0x20e404e84930662) (w 0x2d34066882f0b9e 0x19ec0ec409d8006 0x3aaa066c09d002e 0x36e04e87c505fa)))))) (q (q (q (q (q (w 0x37625d84c30035 0x204206fc0e70b2d 0x15bc06f862701b6 0xcc00b80050006) (w 0x46c2378c49087a 0x34c0018a570cf2 0x30944af849681a7 0x295c00b800501a6)) (q (w 0xc08d846f1892 0x20ca069c0cd0cf2 0x13bc0e683550906 0x2e741cd80db88c2) (w 0x46c33c8017000a 0xbec01840df8006 0x1f143ee8a611ac6 0x392453c4031813a))) (q (q (w 0xc4053c0a71066 0x3c042813d02ea 0x2d9c26e84f301ae 0x301462485490ade) (w 0xc08d8679000a 0x33406980df002e 0x1f74023884c8063 0x232409e80a7013a)) (q (w 0xc08d803108ee 0x12ba018c0d3019a 0x38c206800f01b6 0x5c002800301b2) (w 0x11c02a8832808f 0xc08d86790062 0x34c00d80d3019a 0x2a200dc837002e)))) (q (q (q (w 0x1d2018c09d0496 0x374001401b8036 0x6e41b80170036 0x27448880310f6d) (w 0x15607b8002808f 0x130428f818b07a9 0x2e92042c003031a 0xf540f981f507ee)) (q (w 0x340798d851bae 0x5cc0b680850112 0x1bb2006c539003a 0x7600b867b0bae) (w 0x246441c87fb1075 0x2a544818379003a 0x14dc007859d0a92 0x1f42e28cc71376))) (q (q (w 0x4f467d800501e2 0x46c00b818d0982 0x6c06686790006 0x3417f883e803b) (w 0x19e467d809d05de 0x634260811b027a 0x16401c400d8006 0x1ed44188833107e)) (q (w 0x9cc48880310dfe 0x9740854039813a 0x372c28e883b00a6 0xafc1aa83571cc6) (w 0x14e44188833128a 0x7bc3cd80390d36 0x9cc488828b008e 0xc08d81550ae6))))) (q (q (q (q (w 0x3404e80310926 0x6c0668055003a 0x179c001400d80ea 0x1f7464f883a803b) (w 0xf5455e86e91062 0x130408c867919f6 0x11c177818d01e6 0x364071800f0066)) (q (w 0xe600b809d0006 0x27c0a981f304d9 0x25c05b804102de 0x2af437480391abe) (w 0x4e41ea8537107e 0x74066867919f6 0x2444010804705de 0xcc0c684c1013a))) (q (q (w 0x3c08c801b01e6 0xc00680d901c6 0x3600b8493011e 0x20cc08d8cfb01f9) (w 0x19e4408883f1b26 0xc00d84c1147e 0x117404e401d801a 0x20e4676883a8043)) (q (w 0x17342eb8ea50532 0xce00184b101e2 0x1aec4928d891075 0xd5c27d85051cb2) (w 0xcc4188945057e 0x193c02b87b51066 0x9cc48888f10dfe 0xc401084d50fba)))) (q (q (q (w 0x19e408d881105fa 0x27400e869b033a 0x34001801b0982 0x3600b8493011e) (w 0x5c00dc9571069 0x24b404a401d801a 0x23844ca8e5d007a 0xb24501865504ea)) (q (w 0x37643ec832d09fe 0x23fc677855112d6 0xc09386cb0d02 0x20d2018c2ff013a) (w 0x2184001400d801a 0xe62cb89528067 0x18a005c5330015 0xbfc1c0802b0032))) (q (q (w 0x20ea015c09d001a 0x74019802b040e 0x9cc025402b906e 0xa740188033086a) (w 0x20dc0158989019a 0xae00e809d001a 0x1f8c01185c90fd5 0xd3412d824b15aa)) (q (w 0x1140fc82b70652 0x197433383770136 0x122c4a7800f0016 0x2f942cb837512a6) (w 0x39c0c689f90a66 0x34009809d019a 0x132c00e82ff002e 0x204400180270056))))))) (q (q (q (q (q (q (w 0x311c29183d48017 0xdda011c6e511ee 0x3c32e866700e2 0xdd45f2848b129e) (w 0xc4fc80e70996 0xca401580cd0a66 0x27400e800b183e 0x146c031400b9022)) (q (w 0x9e185896b0622 0xc445d3832d017d 0x307c1858a3912d6 0x2102018c09d04ba) (w 0x9e005801d004e 0x2f400580210fb9 0x20ec001802b004e 0x2c561801c8007))) (q (q (w 0x1e1474e86fa8043 0x2e6413a8427044e 0x66c13988f10096 0x84283851b1d2a) (w 0x307c12e8b030062 0x262401980cd053a 0x2c00e830b0006 0x340488833013a)) (q (w 0x2e3798003802e 0x3619881b70b11 0x2ca200bc8171042 0x1f1458880091e26) (w 0x5fc4308583085a 0x13ec63484bb002e 0x20fc4828a2d07f6 0x1442080178006)))) (q (q (q (w 0x228200ec5c90016 0x7443588a9001a 0x145a084bb0b92 0x76001883f0016) (w 0x19d44ed839f02c9 0x3546cb88b48043 0x31a424980170116 0x1448284fb107e)) (q (w 0x170c45040178006 0x5c43588a91146 0x840058b41003a 0x10c441f8905145a) (w 0xc00284bb08de 0x29a200bc0030576 0x2594458401d8006 0x20940bf88711d76))) (q (q (w 0x2c5a088a518d2 0x253462486711172 0x11bc4828a2d0862 0x19e4001801d0976) (w 0x28b400b894d1892 0x12ec23789050862 0x1bda00bc003107e 0x1c5438982530106)) (q (w 0xe1413b80c5021a 0x372430b8973055a 0xcc40d28615036e 0x5e00b801a804f) (w 0x274200dc01d1079 0x5c00d402b8006 0xa4c716875a802f 0xc198832317f6))))) (q (q (q (q (w 0x4ac58682128063 0x5dc1a7896d1656 0x182446f40338662 0x237c07d852a807b) (w 0xa8a020c6090662 0x2d8c3fa80511e76 0x201437787af15f2 0x203c19888090cf6)) (q (w 0xc0098803000a 0x316c33a8806808b 0x12d449380c70082 0x11bc0228d070a62) (w 0x4c4018005101e 0x1ffc1cb80031012 0x10600b883f0792 0x5c02083210ff9))) (q (q (w 0xc441140418006 0x1bbc2c78d1b16c6 0x15cc0c282931b8e 0xc600183310cf6) (w 0xc3778b63103d 0x1140f68810808b 0x1433d80330062 0xe5c009808f0006)) (q (w 0x1602080a3107e 0x20bc009c0030641 0x1641f821b000a 0xb42018c0170fed) (w 0x14018867b005a 0x52002c003002e 0x378c32040158006 0x89c306859f03c2)))) (q (q (q (w 0x47a019cb990e0e 0x172c08b4041800a 0x49468340458bb6 0x16002883c808f) (w 0x12e03681b71371 0x14e0c28b731d91 0x9744b689d110d5 0x11c45480511146)) (q (w 0x24bc2ea804500a6 0x5c01880050972 0xc020883f08de 0xc51982c6802f) (w 0x1044e8882e8083 0x5c41a80311d92 0x172c41c8003000a 0xc1324005800a))) (q (q (w 0x361434c800e802f 0x391c2a482ef14f2 0x3945a288c112d6 0x1a045d8846f0976) (w 0x10c45a28aad0006 0xc002846f0976 0xc600b88350662 0x214445081ed15c9)) (q (w 0x1a6c460896b0a92 0x254a020c0030662 0x276c00780d10042 0x10c424d84bb08de) (w 0x241427d80410006 0x20d400180050976 0x12007c031002e 0x65c14d402198ca)))))) (q (q (q (q (q (w 0x6bc4b981e104de 0xbbc17a80a514aa 0x2b746e081c703fe 0xc600183310d02) (w 0xa141ea83fb0c6a 0x142658b4518b2 0x24fc32240418006 0xd4463d811d05ea)) (q (w 0x15242aa861104ba 0x1bb44608add0062 0xfec35c869b0082 0x2d1462c828507aa) (w 0x1401088370996 0x5c00780030662 0xcbc472400f8fee 0x25c400c40218d4e))) (q (q (w 0x18743e187cb0eae 0x153c2a58b51065e 0x6dc71c83811596 0x18d4002808f040e) (w 0x19415280b88033 0x35f457887850f02 0xdec27d87d68063 0x338c4c6854f185e)) (q (w 0x95474f85eb0062 0x20ec12e84350162 0x218400c8b4508f6 0x14007800b011e) (w 0x8c42040198006 0x112426585d909aa 0x132c62c83d5040e 0x8e0018285168a)))) (q (q (q (w 0xc1470180210d49 0x22042ca881109f6 0xb3c26a87dd1abe 0xfec42085671076) (w 0x2d142658c5907aa 0x21840118005050a 0x3c0058019106e 0x3e3fb883d0006)) (q (w 0x7fc1d585d1006d 0x1a041988dc7030a 0x32ec03788468033 0xcdc1e4868110f6) (w 0x31cc3048ab9066a 0xa4c43d4021800a 0x23c05980210792 0x3c00c80048043))) (q (q (w 0x20dc00286811bd6 0x64149800e8033 0x641cb88a28033 0x37741494019811e) (w 0x3c00c8837000a 0x13fc060899a8047 0x2adc4e28c0309f6 0x10d43b3808b030a)) (q (w 0xfec01c40318006 0x13fc26c849114b6 0xc44e28c0309f6 0x22c6288185156e) (w 0x8c05684350ece 0x49c01083ad0032 0x27940018005001e 0x20ea00cc837001e))))) (q (q (q (q (w 0xe0c2ab4021872e 0x1cdc0ff82ad04ee 0xb141988c931912 0x2b92011c1050d02) (w 0x9bc14d85cf18a2 0x7bc3c3846d0cae 0x33e417782f512e2 0x31544e18c73161a)) (q (w 0x11ec3408331138e 0xc00282a10d36 0x173c43e4031811e 0x8e0828023007a) (w 0x8c41883590191 0x15cc01880050792 0x20f400780190042 0x21ec0f688788033))) (q (q (w 0xb42010c0031032 0x3c0938019053a 0x256c628881e801f 0x66001802119be) (w 0x1fdc011c0030575 0x20ba018c00f105e 0x31446364037801e 0x134443f40398006)) (q (w 0x24c0308a4c807b 0x225c16d8c731572 0x1401c8cdf112a 0x1060018c510052) (w 0x24c7148e231765 0x8463986091572 0x14340804110fa 0x8600181550052)))) (q (q (q (w 0xf4010808d00f5 0x314400981270246 0x5400940218006 0xc400780370042) (w 0x6600c881c8043 0xc43f80111131 0x2ae40308bb28023 0x22c41080191c52)) (q (w 0x9745c780930132 0xa400280790022 0x5400981230006 0xc401b80130042) (w 0x48c040883a8023 0xdc0098011000a 0x1ec441d40198062 0xe445140219072))) (q (q (w 0x32940f0403990fe 0xbbc17a829b032e 0xe412e8b030132 0x1f3400c81230042) (w 0x4c13e802900f2 0x14008800f006e 0xca00cc00318a2 0x208417a87b106d6)) (q (w 0x2e3c58180991032 0x1e43e680a104ba 0xc00280130052 0x4400780370032) (w 0xdc00980150062 0x1fda007c83d0062 0x46007800314d2 0x176c4188ed7106d))))))))) (q (q (q (q (q (q (w 0x208a00ac00f0bba 0xcc44b5830512c6 0x21b45fa886e8033 0x38d427d80490032) (w 0x17542a281ed026a 0x49c2e58005002a 0xc00785dd0bb6 0x562ea800e800b)) (q (w 0x66418804b1075 0x22ac450818515f5 0xb6c57d402190fa 0x64432886b10de) (w 0x12e423781270042 0x6600185cb0cda 0xca442086e306e5 0x19b42e5883b12c6))) (q (q (w 0xc09381ed0092 0x177400280150032 0x4441a800f0bb6 0xc163800e800b) (w 0x33541c085c6802b 0x20c42ed800e8033 0x5400280111466 0x20bc00785cb1072)) (q (w 0x144e8800e800b 0x5fc17640058006 0x353a007c87f1032 0x1ebc30488d7108a) (w 0x271c03f4011886a 0x5634d896b0fe2 0x1dfa010c00d1071 0x2d5c1c6810d0e36)))) (q (q (q (w 0xab430a85b104f2 0x6940138dc912e6 0x3caa014c331036e 0x20e2004c17f0012) (w 0x23c2e486350052 0xa600b883d105e 0x23c26185cd0041 0x8641a80170fee)) (q (w 0x223403f80eb10fd 0x2dfc0ff82f500d6 0x20fc1988681002a 0x10240ad4015800a) (w 0x9746ba8487118a 0x5444988b500f6 0x560028007107e 0x272a018c0051065))) (q (q (w 0x19d41ab82d7035a 0x20e4584875b0b46 0x380c3d78e9f0ce6 0x10d4012801104ba) (w 0xcc457c88311076 0x13ec1ca40118006 0x10d474f8673005e 0x1a6c0aa8010804b)) (q (w 0xa401080150062 0x941a84011802e 0x9612e8e030f5e 0x4400780091046) (w 0x542b986ef0062 0x5c010833115f2 0x23c0148005000e 0x226419880248013))))) (q (q (q (q (w 0x2402d803b110e 0x5c01080150d36 0xa400280070dde 0x2641e882f0ae6) (w 0x20fc4c185c909e1 0x1fc4475400f98ca 0x140078867009a 0x1cac449400f8926)) (q (w 0x140038397001e 0x19cc3ad400f8012 0xec63d8b65086a 0xd440d785cd02fe) (w 0x3a2c12e84f11b76 0x3194198883f1412 0xc2a88493000a 0x5604888668023))) (q (q (w 0x2c00a8011149d 0x140038009001e 0x203c6328066801f 0x14003800f0ffa) (w 0x1c72004c83d0012 0x3e2bf85830aa6 0x4600389811125 0x77c47585b50175)) (q (w 0x21d2008c0070022 0x1c00888671276 0x6dc5b78d908023 0x2e4c2cd82d914d6) (w 0x614198896d069e 0x1dc04780158f92 0x18d40c28b7516b2 0x240028011072e)))) (q (q (q (w 0x18241314021905e 0x1d4c09881c300be 0x2ed45d9873b0df6 0x1d6c5b28a6b05ae) (w 0xc0fe850b0a12 0x245c5958101001e 0x25b4095834f161a 0xc404781850662)) (q (w 0x25b412e8014801f 0x2fdc30f4015830a 0x17433982010802 0x275c12e8dc7054a) (w 0x1f246bd8015116a 0x3c5ba8b5900ee 0x20bc0c28005000e 0x1400480110042))) (q (q (w 0x3e00280ca8013 0x29a4004c0091079 0x22008c7f70006 0x175400440158bb6) (w 0xb1c00440219076 0x21c4b140098006 0x24418825d030a 0x20bc00880150042)) (q (w 0x4600181a08013 0x244a00ac0030eb5 0xc01640218006 0xa60018078804b) (w 0xd42001c00300e5 0xb61988c7b02b2 0x2e1cb800b1011 0x21ea017c4c30019)))))) (q (q (q (q (q (w 0x13040064033804e 0x8dc41a802f0066 0xbe00580090062 0x3425e80270ffd) (w 0x140178805015e 0xc411b883f0012 0x74458400b8016 0xc04788b8804f)) (q (w 0x20fc11b88350baa 0x2022001c00b0062 0x2c0018035004e 0x20da001c031046e) (w 0x3400f400b8012 0x3600e883d0982 0x18544b981ff07e1 0x1a0419881a50c2e))) (q (q (w 0x6dc003809114a2 0x2c00680050036 0x1fdc0188003002e 0xbd418188be8007) (w 0x1e0e388c115ba 0xee2001c003040d 0x130415a818b0a52 0x20ea006c51f0042)) (q (w 0x175416840038006 0xe0018397024e 0x294a00bc0ab1069 0xc41d401b800a) (w 0x80400a4003905e 0x560f281e7035e 0x1ed431f8e5908fd 0x249437f842f06ae)))) (q (q (q (w 0x1934343837d0376 0x96446b8d9d0e7a 0x1a43048a6b0662 0x1cf412c88330376) (w 0x182400283311bba 0x7e41c84930006 0x33c2e940218b9e 0x9e72189d90902)) (q (w 0x13044088e7b0019 0xbcc1808026801b 0x380c177800d005a 0x20cc64f84d50fba) (w 0xcc4005801f000a 0x1fdc010800304ba 0x172c41e801f160a 0x854354400d803e))) (q (q (w 0x13c00a81b516ce 0x20cc582806d14f6 0x14701835102ee 0xc12e83310012) (w 0x26010801f001a 0x12f43c189bb07a9 0x1bb4582887d15ca 0x362a480030c6a)) (q (w 0x40328ce30721 0x195c13c800d0ba6 0x3a7c16484dd09ca 0x5d408e877f0f0e) (w 0x384c1a882f512e2 0x2e9c30885491c06 0x19ec56e86ed1182 0x2c24986b90c6a))))) (q (q (q (q (w 0x315c12e83310d36 0xc00486810042 0x477c801e8003 0x20f4004c01b0003) (w 0x223a00ac5dd001b 0x32002c0050b86 0x1be43408c57183a 0x240018015000a)) (q (w 0x20f400780018002 0x2102004c5dd000b 0x129c2d440018002 0x258a006c25d1cda) (w 0xca400687f50086 0x176c2b285cb0186 0x2425f86e3007e 0x2c000801d0006))) (q (q (w 0x12fc0064015800a 0x258a006c03f0dc6 0x2c2c194800d0092 0x1400580010bb6) (w 0x5409380030012 0x201c00c88308003 0x2441a801d0bb6 0xe00080050b96)) (q (w 0x176c0018001002d 0x20bc00285cb0012 0x2001c0130003 0x94002c7f70046) (w 0x145405a40098002 0x1c0422c8b7308ce 0xd0c003400b8006 0x1d2c0058c0f190e)))) (q (q (w 0x1d1c39880110ede 0x1f3434080e916b2 0xc400287c516e2 0x1e00180010052) (w 0x1c12e8c870015 0x1d2c398876f0022 0x2dc43e28b590e8e 0xc401480050f9a)) (w 0x2400780030002 0x802b107a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h28 h32 h44 h58 h59 h64 h79 h92 h114 h116 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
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
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2608124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3929,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1081 21),(R u37 Z1961 37),(R u114 Z2798 114)⟩,⟨⟨Z178,Z4111,Z178,Z178⟩,(R u121 Z1271 121),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨Z520,(R u32 Z1514 32),Z2333,Z3325⟩,⟨(R u32 Z794 32),Z1773,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),Z2009,Z2837⟩,⟨⟨Z333,Z4134,Z333,Z333⟩,Z1353,Z2198,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z559 u79 79),(R Z1548 u96 96),Z2354,Z3446⟩,⟨(R (R Z908 u17 17) u50 50),Z1809,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3752⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3980 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1169 85),Z2035,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z406,(R u92 Z1429 92),Z2256,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z640 u5 5) u15 15),(R (R Z1603 u79 79) u96 96),Z2375,Z3506⟩,⟨(R Z957 u17 17),Z1845,(R u116 Z2626 116),Z3818⟩⟩,⟨⟨⟨Z155,Z4048,Z155,Z155⟩,(R u32 Z1202 32),Z2064,(R u121 Z2940 121)⟩,⟨Z495,(R u85 Z1481 85),(R u37 Z2281 37),Z3293⟩,⟨Z702,(R (R Z1735 u33 33) u50 50),Z2411,Z3608⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R u116 Z2691 116),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3936,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z2811⟩,⟨⟨Z190,Z4115,Z190,Z190⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2164 u122 122),(R u57 Z3118 57)⟩,⟨Z532,Z1518,Z2340,Z3351⟩,⟨(R Z799 u15 15),Z1784,Z2473,Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3960,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1141 21),Z2019,Z2849⟩,⟨⟨Z371,Z4140,Z371,Z371⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2217,Z3192⟩,⟨Z570,Z1553,Z2361,Z3473⟩,⟨(R u114 Z929 114),(R Z1815 u97 97),(R u116 (R u114 Z2583 114) 116),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4024,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,Z2045,Z2909⟩,⟨(R u65 Z434 65),(R u92 Z1436 92),Z2261,Z3251⟩,⟨Z651,(R u32 Z1620 32),Z2382,Z3522⟩,⟨Z971,(R u37 Z1875 37),(R u116 (R u114 Z2674 114) 116),Z3824⟩⟩,⟨⟨⟨Z159,Z4055,Z159,Z159⟩,Z1220,(R u57 Z2076 57),(R (R u121 Z2945 121) u122 122)⟩,⟨Z499,(R u85 Z1490 85),(R u101 Z2304 101),Z3304⟩,⟨Z718,Z1751,Z2420,Z3613⟩,⟨(R u21 Z1044 21),(R u101 Z1934 101),Z2753,Z3909⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3940 u15 15) u79 79),Z35,Z35⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z2815⟩,⟨⟨(R Z270 u5 5),Z4122,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1315 92),(R Z2169 u122 122),(R u121 Z3138 121)⟩,⟨(R Z538 u15 15),Z1532,Z2344,Z3375⟩,⟨Z821,(R Z1791 u33 33),Z2478,Z3694⟩⟩,⟨⟨⟨Z87,(R (R Z3969 u15 15) u79 79),Z87,Z87⟩,(R Z1154 u151 151),Z2025,(R Z2855 u117 117)⟩,⟨⟨Z395,Z4162,Z395,Z395⟩,(R u92 Z1373 92),Z2221,(R Z3206 u122 122)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u32 Z1560 32),Z2367,Z3491⟩,⟨Z942,Z1822,Z2606,Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4031,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1191 32),Z2050,(R u57 Z2926 57)⟩,⟨(R u65 Z446 65),(R (R u92 Z1445 92) u96 96),Z2267,Z3258⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2388,Z3547⟩,⟨Z981,(R u101 Z1891 101),(R u116 Z2679 116),Z3866⟩⟩,⟨⟨⟨Z163,Z4062,Z163,Z163⟩,(R u57 Z1239 57),(R u121 Z2096 121),(R u121 Z3037 121)⟩,⟨Z503,(R u32 Z1501 32),(R u101 Z2316 101),(R Z3316 u96 96)⟩,⟨Z722,(R u114 Z1755 114),(R Z2434 u79 79),Z3637⟩,⟨(R u85 Z1060 85),(R u101 Z1938 101),(R (R Z2776 u50 50) u53 53),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3949,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1111 85),(R u101 Z1996 101),Z2826⟩,⟨⟨Z291,Z4129,Z291,Z291⟩,Z1331,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3155 u117 117)⟩,⟨Z547,Z1544,Z2348,Z3428⟩,⟨Z894,Z1799,Z2485,Z3745⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3974 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),Z2030,Z2863⟩,⟨⟨Z402,Z4166,Z402,Z402⟩,(R u92 Z1422 92),Z2252,Z3211⟩,⟨(R u92 Z605 92),(R Z1579 u15 15),Z2371,Z3500⟩,⟨Z946,(R (R Z1841 u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨Z149,Z4039,Z149,Z149⟩,(R u32 Z1197 32),Z2055,(R u121 Z2935 121)⟩,⟨Z486,(R u21 Z1456 21),Z2274,Z3262⟩,⟨Z687,Z1725,(R Z2404 u15 15),Z3560⟩,⟨Z989,(R u37 Z1906 37),(R u116 (R u114 Z2686 114) 116),Z3895⟩⟩,⟨⟨⟨Z174,Z4104,Z174,Z174⟩,(R u57 Z1251 57),(R u121 Z2109 121),(R u121 Z3041 121)⟩,⟨Z507,Z1507,Z2325,Z3320⟩,⟨Z790,Z1765,Z2444,Z3644⟩,⟨Z1076,Z1957,Z2793,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3930,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1082 21),(R u37 Z1969 37),Z2799⟩,⟨⟨Z180,Z4112,Z180,Z180⟩,(R u121 Z1277 121),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨Z521,(R u32 Z1515 32),Z2335,Z3326⟩,⟨Z795,Z1774,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3957,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z2011,Z2840⟩,⟨⟨Z336,Z4137,Z336,Z336⟩,Z1355,Z2205,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z560 u79 79),(R Z1549 u96 96),Z2356,Z3447⟩,⟨(R u114 Z924 114),Z1810,(R u121 (R u114 Z2516 114) 121),Z3753⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1170 85),Z2042,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z417 1),(R u92 Z1430 92),Z2258,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1608 32),Z2377,Z3517⟩,⟨(R Z959 u17 17),(R u116 Z1850 116),(R u116 Z2627 116),Z3820⟩⟩,⟨⟨⟨Z156,Z4049,Z156,Z156⟩,Z1205,(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨Z496,(R u85 Z1482 85),(R u37 Z2284 37),Z3296⟩,⟨Z709,(R (R Z1737 u33 33) u50 50),Z2413,Z3610⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R u116 Z2692 116),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3937,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),(R u37 Z1973 37),Z2812⟩,⟨⟨Z191,Z4117,Z191,Z191⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z2166 u122 122),(R Z3129 u53 53)⟩,⟨(R Z533 u15 15),Z1519,Z2341,Z3352⟩,⟨Z814,Z1785,Z2474,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3963 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),Z2020,Z2850⟩,⟨⟨Z372,Z4150,Z372,Z372⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2218,Z3193⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u32 Z1554 32),Z2362,Z3475⟩,⟨(R Z930 u81 81),(R Z1817 u97 97),(R u114 Z2586 114),Z3757⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4025,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1187 32),Z2046,(R u57 Z2923 57)⟩,⟨(R u65 Z437 65),(R u92 Z1440 92),Z2262,Z3252⟩,⟨Z654,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2383,Z3524⟩,⟨Z972,(R u37 Z1879 37),(R u116 (R u114 Z2675 114) 116),Z3825⟩⟩,⟨⟨⟨Z160,Z4056,Z160,Z160⟩,Z1224,(R u57 Z2080 57),(R u121 Z3026 121)⟩,⟨Z500,(R u85 Z1493 85),(R u101 Z2310 101),Z3307⟩,⟨Z719,(R u114 Z1752 114),Z2425,Z3632⟩,⟨(R u21 Z1046 21),(R u101 Z1935 101),Z2767,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3943,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1107 85),(R u101 Z1986 101),Z2816⟩,⟨⟨Z284,Z4123,Z284,Z284⟩,(R u92 Z1325 92),Z2170,(R u121 Z3143 121)⟩,⟨Z541,Z1533,Z2345,Z3424⟩,⟨(R (R Z826 u79 79) u96 96),Z1796,Z2482,Z3703⟩⟩,⟨⟨⟨Z88,(R (R Z3970 u15 15) u79 79),Z88,Z88⟩,(R u85 Z1156 85),Z2026,(R Z2856 u117 117)⟩,⟨⟨Z396,Z4163,Z396,Z396⟩,(R u92 Z1375 92),Z2222,(R Z3207 u122 122)⟩,⟨(R u92 Z597 92),(R u32 Z1562 32),Z2368,Z3495⟩,⟨Z943,Z1825,Z2607,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1193 32),Z2051,(R u57 Z2927 57)⟩,⟨(R u65 Z447 65),(R (R u92 Z1446 92) u96 96),Z2268,Z3259⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2390,Z3550⟩,⟨Z982,(R u101 Z1895 101),(R u116 Z2683 116),Z3868⟩⟩,⟨⟨⟨Z164,Z4063,Z164,Z164⟩,(R u57 Z1242 57),(R u121 Z2100 121),(R u121 Z3038 121)⟩,⟨Z504,(R u32 Z1503 32),(R u101 Z2317 101),Z3317⟩,⟨Z723,(R u114 Z1757 114),Z2435,Z3639⟩,⟨(R u85 Z1062 85),(R u101 Z1939 101),(R (R Z2778 u50 50) u53 53),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3950,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u85 Z1112 85),(R u101 Z1997 101),(R Z2829 u53 53)⟩,⟨⟨(R Z296 u69 69),Z4130,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1339 u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3158⟩,⟨Z548,Z1545,Z2349,Z3430⟩,⟨Z897,Z1800,Z2486,Z3746⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3977 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),Z2031,Z2869⟩,⟨⟨Z403,Z4167,Z403,Z403⟩,(R u92 Z1423 92),Z2253,Z3227⟩,⟨(R u92 Z610 92),Z1592,Z2372,Z3501⟩,⟨Z954,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3814⟩⟩,⟨⟨⟨Z150,Z4041,Z150,Z150⟩,(R u32 Z1199 32),Z2057,(R u121 Z2936 121)⟩,⟨Z489,(R u21 Z1461 21),Z2275,Z3263⟩,⟨(R (R Z692 u10 10) u142 142),Z1727,(R Z2406 u15 15),Z3602⟩,⟨Z990,(R u37 Z1907 37),(R u116 (R u114 Z2687 114) 116),Z3896⟩⟩,⟨⟨⟨Z175,Z4105,Z175,Z175⟩,(R Z1256 u17 17),Z2117,Z3052⟩,⟨Z512,(R u32 Z1511 32),Z2329,Z3321⟩,⟨(R u32 Z791 32),Z1770,Z2450,Z3645⟩,⟨(R u21 Z1077 21),Z1958,Z2794,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3931,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1083 21),(R u37 Z1970 37),(R Z2803 u117 117)⟩,⟨⟨Z182,Z4113,Z182,Z182⟩,Z1288,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨Z522,(R u32 Z1516 32),Z2336,Z3327⟩,⟨(R u32 Z796 32),Z1775,Z2467,Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3958,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),Z2016,Z2841⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4138,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1358,Z2207,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z564 u79 79),(R Z1550 u96 96),Z2358,Z3449⟩,⟨(R u114 Z927 114),Z1811,(R u116 (R u114 Z2579 114) 116),Z3754⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4022,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),Z2043,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z420 1),(R u92 Z1434 92),Z2259,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1609 32),Z2379,Z3519⟩,⟨(R Z960 u17 17),Z1866,(R u116 Z2630 116),Z3821⟩⟩,⟨⟨⟨Z157,Z4053,Z157,Z157⟩,Z1214,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨Z497,(R u85 Z1487 85),(R u37 Z2287 37),Z3298⟩,⟨Z714,Z1749,Z2414,Z3611⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u116 Z2693 116),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u37 Z1974 37),Z2813⟩,⟨⟨Z192,Z4120,Z192,Z192⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2167 u122 122),(R u121 Z3132 121)⟩,⟨(R Z534 u15 15),Z1520,Z2342,Z3353⟩,⟨Z816,(R Z1787 u33 33),Z2475,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3964 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1143 21),Z2022,Z2851⟩,⟨⟨(R Z378 u136 136),Z4152,(R Z378 u136 136),(R Z378 u136 136)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2219,Z3204⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u32 Z1557 32),Z2365,Z3488⟩,⟨Z936,Z1818,(R (R u114 Z2592 114) u122 122),Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1189,Z2047,(R u57 Z2924 57)⟩,⟨(R u65 Z440 65),(R (R u92 Z1441 92) u96 96),Z2264,Z3253⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2385,Z3525⟩,⟨Z979,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u116 (R u114 Z2676 114) 116),Z3854⟩⟩,⟨⟨⟨Z161,Z4058,Z161,Z161⟩,(R Z1230 u96 96),(R Z2086 u33 33),(R u121 Z3028 121)⟩,⟨Z501,Z1496,(R u101 Z2311 101),(R Z3312 u96 96)⟩,⟨Z720,Z1753,(R Z2430 u79 79),Z3633⟩,⟨(R u21 Z1050 21),(R u101 Z1936 101),Z2768,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1108 85),(R u101 Z1987 101),Z2823⟩,⟨⟨Z287,Z4124,Z287,Z287⟩,(R u92 Z1326 92),Z2181,(R u121 Z3144 121)⟩,⟨Z542,Z1536,Z2346,Z3425⟩,⟨(R (R Z827 u79 79) u96 96),Z1797,Z2483,Z3742⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3971 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1157 85),Z2028,Z2859⟩,⟨⟨Z400,Z4164,Z400,Z400⟩,Z1384,Z2250,(R Z3209 u122 122)⟩,⟨(R u92 Z601 92),Z1566,Z2369,Z3496⟩,⟨Z944,Z1831,Z2610,Z3810⟩⟩,⟨⟨⟨Z139,Z4033,Z139,Z139⟩,Z1195,Z2052,(R u57 Z2928 57)⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),Z2272,Z3260⟩,⟨Z671,Z1712,Z2394,Z3551⟩,⟨(R Z983 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u116 (R u114 Z2684 114) 116),Z3870⟩⟩,⟨⟨⟨Z172,Z4064,Z172,Z172⟩,(R u57 Z1245 57),(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨Z505,(R u32 Z1504 32),(R u101 Z2320 101),Z3318⟩,⟨Z777,(R u114 Z1758 114),Z2437,Z3641⟩,⟨(R u85 Z1066 85),(R u101 Z1940 101),(R u114 Z2790 114),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3951,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,(R u101 Z1998 101),(R Z2830 u53 53)⟩,⟨⟨(R Z298 u69 69),Z4131,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1341,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3168⟩,⟨Z554,Z1546,Z2351,Z3441⟩,⟨Z900,Z1801,Z2487,Z3747⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3978 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),Z2033,Z2875⟩,⟨Z404,(R u92 Z1424 92),Z2254,Z3231⟩,⟨Z613,Z1597,Z2373,Z3503⟩,⟨Z955,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨Z151,Z4043,Z151,Z151⟩,(R u32 Z1200 32),Z2060,(R u121 Z2937 121)⟩,⟨Z491,(R Z1470 u157 157),Z2276,Z3291⟩,⟨Z698,Z1730,(R Z2408 u15 15),Z3604⟩,⟨Z992,(R u37 Z1908 37),(R u116 (R u114 Z2688 114) 116),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨Z176,Z4107,Z176,Z176⟩,(R u121 Z1265 121),Z2122,(R u116 (R u92 Z3096 92) 116)⟩,⟨Z515,(R u32 Z1512 32),Z2330,Z3322⟩,⟨Z792,Z1771,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3649⟩,⟨(R u21 Z1078 21),(R u37 Z1959 37),(R u114 Z2796 114),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3933,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1084 21),(R u37 Z1971 37),Z2806⟩,⟨⟨Z185,Z4114,Z185,Z185⟩,Z1293,Z2150,(R u57 Z3117 57)⟩,⟨Z528,Z1517,Z2339,Z3328⟩,⟨(R u32 Z797 32),Z1782,Z2472,Z3666⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3959,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),Z2017,Z2842⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2211,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z565,(R Z1552 u96 96),Z2359,Z3470⟩,⟨(R u114 Z928 114),(R Z1814 u97 97),(R u116 (R u114 Z2580 114) 116),Z3755⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4023,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1180,Z2044,(R u116 Z2896 116)⟩,⟨(R (R Z429 u10 10) u137 137),(R u92 Z1435 92),Z2260,Z3241⟩,⟨Z650,(R u32 Z1614 32),Z2380,Z3521⟩,⟨(R Z962 u17 17),(R u37 Z1873 37),Z2646,Z3823⟩⟩,⟨⟨⟨Z158,Z4054,Z158,Z158⟩,Z1218,(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨Z498,(R u85 Z1488 85),(R Z2299 u173 173),Z3302⟩,⟨Z715,(R u114 Z1750 114),Z2416,Z3612⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1933 101),(R u116 Z2698 116),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3939,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1105 85),(R Z1983 u167 167),Z2814⟩,⟨⟨Z193,Z4121,Z193,Z193⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2168 u122 122),(R u121 Z3137 121)⟩,⟨(R Z537 u15 15),Z1525,Z2343,Z3359⟩,⟨Z818,(R Z1788 u33 33),Z2476,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3965 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),Z2023,Z2852⟩,⟨⟨Z384,Z4153,Z384,Z384⟩,(R u92 Z1372 92),Z2220,(R Z3205 u122 122)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u32 Z1558 32),Z2366,Z3489⟩,⟨Z941,Z1819,Z2594,Z3769⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1190 32),Z2048,(R u57 Z2925 57)⟩,⟨(R u65 Z443 65),(R (R u92 Z1442 92) u96 96),Z2265,Z3257⟩,⟨(R (R Z666 u69 69) u79 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2387,Z3545⟩,⟨Z980,(R u101 Z1889 101),(R u116 (R u114 Z2677 114) 116),Z3865⟩⟩,⟨⟨⟨Z162,Z4061,Z162,Z162⟩,Z1235,(R u121 Z2093 121),(R u121 Z3036 121)⟩,⟨Z502,Z1500,(R u101 Z2313 101),(R Z3315 u96 96)⟩,⟨Z721,(R u114 Z1754 114),(R Z2432 u79 79),Z3635⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1937 101),Z2769,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1110 85),(R u101 Z1995 101),Z2824⟩,⟨⟨Z288,Z4126,Z288,Z288⟩,(R u92 Z1328 92),Z2188,(R u121 Z3150 121)⟩,⟨Z546,Z1543,Z2347,Z3427⟩,⟨Z883,Z1798,Z2484,Z3743⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3972 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1158 85),Z2029,Z2862⟩,⟨⟨Z401,Z4165,Z401,Z401⟩,Z1393,Z2251,(R Z3210 u122 122)⟩,⟨(R u92 Z603 92),Z1571,Z2370,Z3498⟩,⟨Z945,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2613,Z3811⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,(R u32 Z1196 32),Z2054,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z455,(R u21 Z1452 21),Z2273,Z3261⟩,⟨Z681,Z1723,Z2399,Z3557⟩,⟨(R Z985 u81 81),Z1905,(R u116 (R u114 Z2685 114) 116),Z3871⟩⟩,⟨⟨⟨Z173,Z4103,Z173,Z173⟩,(R u57 Z1248 57),(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨Z506,Z1506,(R u101 Z2322 101),Z3319⟩,⟨(R u32 Z789 32),(R Z1760 u97 97),Z2439,Z3642⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1941 101),(R u114 Z2792 114),(R (R Z3919 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3952,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,(R u101 Z2000 101),(R Z2832 u53 53)⟩,⟨⟨Z332,Z4132,Z332,Z332⟩,Z1352,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3178⟩,⟨Z558,(R Z1547 u96 96),Z2353,Z3445⟩,⟨(R (R Z906 u17 17) u50 50),Z1808,Z2488,Z3749⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3979 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),Z2034,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z405,(R u92 Z1428 92),Z2255,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z618,(R (R Z1600 u79 79) u96 96),Z2374,Z3505⟩,⟨Z956,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨Z152,Z4046,Z152,Z152⟩,Z1201,Z2061,(R u121 Z2939 121)⟩,⟨Z492,(R u85 Z1475 85),(R u37 Z2278 37),Z3292⟩,⟨Z700,(R (R Z1733 u33 33) u50 50),Z2409,Z3606⟩,⟨Z995,(R u37 Z1910 37),(R u116 (R u114 Z2689 114) 116),Z3900⟩⟩,⟨⟨⟨Z177,Z4110,Z177,Z177⟩,(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨Z516,(R u32 Z1513 32),Z2332,Z3323⟩,⟨(R u32 Z793 32),Z1772,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩,⟨(R u21 Z1080 21),(R u37 Z1960 37),(R u114 Z2797 114),Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
