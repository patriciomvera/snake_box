import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2601229 : Store4 := (node (node (node (node (node (lf 57349) (lf 1499191) (lf 53332690034775) (lf 105565196386356)) (node (lf 7674638256168252833928) (lf 11732696719620923932718) (lf 16040706222) (lf 7674638256168252833928)) (node (lf 119307280507017) (lf 7315529805) (lf 69826438225983) (lf 119307280507017)) (node (lf 3288703013) (lf 117112149942421) (lf 3277117) (lf 3288703013))) (node (node (lf 13221568645) (lf 4094124059) (lf 140202699579599) (lf 123159530176596)) (node (lf 10182836929063844724740) (lf 35738289143856) (lf 2056437) (lf 10182836929063844724740)) (node (lf 990879889287708812) (lf 7449862223) (lf 141304291885280) (lf 990879889287708812)) (node (lf 4228243495) (lf 9076798002144061571270) (lf 3293515) (lf 4228243495))) (node (node (lf 10134610055) (lf 35738221977645) (lf 9445746397716005126304) (lf 10134610055)) (node (lf 14295408773) (lf 1459212463857246212) (lf 16980549813) (lf 14295408773)) (node (lf 15101075617) (lf 6510223439) (lf 3227925) (lf 15101075617)) (node (lf 4362477615) (lf 8255168603) (lf 3285391) (lf 4362477615))) (node (node (lf 9731907717) (lf 12953559213) (lf 8389500973) (lf 9731907717)) (node (lf 100615582834823) (lf 4765294601) (lf 17114816731) (lf 100615582834823)) (node (lf 3691307015) (lf 6107603027) (lf 3326241) (lf 3691307015)) (node (lf 12282405043) (lf 123709890978005) (lf 100065759117336) (lf 12282405043)))) (node (node (node (lf 1204359) (lf 34088551858198) (lf 69825498701903) (lf 105565330604086)) (node (lf 10134659219) (lf 106115691372719) (lf 7382859856) (lf 10134659219)) (node (lf 972865490711134356) (lf 15906513101) (lf 69826371108926) (lf 972865490711134356)) (node (lf 7315234853) (lf 9002984002601856041108) (lf 3277119) (lf 7315234853))) (node (node (lf 13221798021) (lf 8254906427) (lf 53332689952801) (lf 138552827412566)) (node (lf 99516071190675) (lf 106115691421873) (lf 2056439) (lf 99516071190675)) (node (lf 35736342700049) (lf 14966989007) (lf 3187075) (lf 35736342700049)) (node (lf 7449600047) (lf 9076798002144061472918) (lf 3244381) (lf 7449600047))) (node (node (lf 13356032135) (lf 11658630518499585720364) (lf 15906414757) (lf 13356032135)) (node (lf 30238247673875) (lf 1630279) (lf 17114783959) (lf 30238247673875)) (node (lf 160531650748420) (lf 794705) (lf 3211543) (lf 160531650748420)) (node (lf 11215908654132681342992) (lf 9224371956933029675162) (lf 3309947) (lf 11215908654132681342992))) (node (node (lf 11611021453) (lf 139100905971885) (lf 16980484269) (lf 11611021453)) (node (lf 118209782145159) (lf 5369282568) (lf 68727664902236) (lf 118209782145159)) (node (lf 12282290311) (lf 14430150867) (lf 3211559) (lf 12282290311)) (node (lf 12282388627) (lf 14832853205) (lf 123155503644696) (lf 12282388627)))) (node (node (node (lf 2483101701) (lf 105015642742935) (lf 12913288357932669026382) (lf 138550679928886)) (node (lf 1220629) (lf 140200551833775) (lf 1007715) (lf 1220629)) (node (lf 155037179535378) (lf 13758931085) (lf 9445881521099733975230) (lf 155037179535378)) (node (lf 12684992677) (lf 52232641470535) (lf 3178821) (lf 12684992677))) (node (node (lf 2617319431) (lf 16845873339) (lf 53332622835744) (lf 139654889193596)) (node (lf 117110136283283) (lf 869299194305052832) (lf 2056419) (lf 117110136283283)) (node (lf 1297071879269580816) (lf 16040714439) (lf 3260675) (lf 1297071879269580816)) (node (lf 16040468655) (lf 123709622509721) (lf 3244383) (lf 16040468655))) (node (node (lf 1140924421) (lf 12953559227) (lf 6644359207) (lf 1140924421)) (node (lf 47832447000599) (lf 5839052807) (lf 8523849851) (lf 47832447000599)) (node (lf 1482917) (lf 123709085573265) (lf 3162395) (lf 1482917)) (node (lf 11879686289) (lf 68725718605909) (lf 100065222246416) (lf 11879686289))) (node (node (lf 113809185431687) (lf 35738356244535) (lf 1040495) (lf 113809185431687)) (node (lf 13745439023113) (lf 745551) (lf 141304224653501) (lf 13745439023113)) (node (lf 96768164659336) (lf 14430134419) (lf 3195179) (lf 96768164659336)) (node (lf 29140413874196) (lf 139103322218701) (lf 1490998) (lf 29140413874196)))) (node (node (node (lf 4630814725) (lf 1107986125593821334) (lf 123710025162959) (lf 123158187999296)) (node (lf 29138736029701) (lf 35738356260913) (lf 811059) (lf 29138736029701)) (node (lf 119859250946194) (lf 7449747535) (lf 141304359002337) (lf 119859250946194)) (node (lf 1433647) (lf 51682885648406) (lf 3162443) (lf 1433647))) (node (node (lf 4765048839) (lf 1548349) (lf 141302345441489) (lf 4765048839)) (node (lf 99516071190661) (lf 1613893) (lf 1859763) (lf 99516071190661)) (node (lf 12953329817) (lf 8781650092566125265038) (lf 3350935) (lf 12953329817)) (node (lf 12819226767) (lf 123159866687640) (lf 3178861) (lf 12819226767))) (node (node (lf 84122371432583) (lf 16980091067) (lf 6577242150) (lf 84122371432583)) (node (lf 10256777027746147745798) (lf 118211393151111) (lf 8523833403) (lf 10256777027746147745798)) (node (lf 11611185285) (lf 123159329751184) (lf 3178785) (lf 11611185285)) (node (lf 3959857203) (lf 68725718556749) (lf 138548129792016) (lf 3959857203))) (node (node (lf 6493974569610265067656) (lf 69823350956079) (lf 8523735087) (lf 6493974569610265067656)) (node (lf 13745371906056) (lf 1794255) (lf 9445872513899808129212) (lf 13745371906056)) (node (lf 1433773) (lf 50583239802948) (lf 3326251) (lf 1433773)) (node (lf 1098981675319574676) (lf 14832804045) (lf 1835104) (lf 1098981675319574676))))) (node (node (node (node (lf 155653) (lf 34638307680295) (lf 69825498701915) (lf 123157382692916)) (node (lf 1543675923) (lf 11732696719070832541742) (lf 7449976913) (lf 1543675923)) (node (lf 119307817394313) (lf 6241755205) (lf 69827176546398) (lf 119307817394313)) (node (lf 4094042157) (lf 9003002018649834406084) (lf 3326269) (lf 4094042157))) (node (node (lf 13221601413) (lf 8254890043) (lf 1843297) (lf 138552693194836)) (node (lf 10182981044251920580612) (lf 35738289143840) (lf 2007267) (lf 10182981044251920580612)) (node (lf 990895282853200020) (lf 7449731087) (lf 141304291655872) (lf 990895282853200020)) (node (lf 3154436111) (lf 8191327264458147414166) (lf 3342667) (lf 3154436111))) (node (node (lf 13355835527) (lf 68723839311925) (lf 9445746397715736690848) (lf 13355835527)) (node (lf 14295670933) (lf 14295867589) (lf 2007253) (lf 14295670933)) (node (lf 123708011454617) (lf 6510223437) (lf 3277077) (lf 123708011454617)) (node (lf 3288719377) (lf 14967087323) (lf 3252619) (lf 3288719377))) (node (node (lf 10268778629) (lf 139101174472877) (lf 7315497005) (lf 10268778629)) (node (lf 118207768879239) (lf 5436399625) (lf 17114816699) (lf 118207768879239)) (node (lf 1324087980348203014) (lf 5704933395) (lf 3178789) (lf 1324087980348203014)) (node (lf 12550840499) (lf 139103322218715) (lf 105563317338136) (lf 12550840499)))) (node (node (node (lf 9798992004) (lf 30239925518358) (lf 69825364451415) (lf 116560447045686)) (node (lf 10403111059) (lf 140200686117047) (lf 7382859824) (lf 10403111059)) (node (lf 972861642219094152) (lf 14027432077) (lf 141304358756543) (lf 972861642219094152)) (node (lf 7315365933) (lf 9003002017000365523092) (lf 3309887) (lf 7315365933))) (node (node (lf 7231862348606289805445) (lf 4501284810151336230938) (lf 53332555735073) (lf 139652339056726)) (node (lf 117108257235091) (lf 141300197744829) (lf 2023651) (lf 117108257235091)) (node (lf 53328528744465) (lf 16040730831) (lf 3195139) (lf 53328528744465)) (node (lf 4058562945784431820814) (lf 9076798001593970114710) (lf 3277149) (lf 4058562945784431820814))) (node (node (lf 1122313) (lf 11658900736126696767532) (lf 1099008066618687652) (lf 1122313)) (node (lf 47830433718291) (lf 5839118407) (lf 17114783927) (lf 47830433718291)) (node (lf 12148121765) (lf 6510223377) (lf 3227927) (lf 12148121765)) (node (lf 12953460911) (lf 1810525) (lf 83572547584016) (lf 12953460911))) (node (node (lf 13758505101) (lf 16980091061) (lf 139104127393965) (lf 13758505101)) (node (lf 819738705199775878) (lf 5369266184) (lf 68727664902204) (lf 819738705199775878)) (node (lf 1450151) (lf 14698586323) (lf 3227943) (lf 1450151)) (node (lf 1482805) (lf 123709890928845) (lf 138548666662936) (lf 1482805)))) (node (node (node (lf 4630585349) (lf 855784546461073558) (lf 12913288357382577635406) (lf 139650191573046)) (node (lf 29138736029715) (lf 864796144299327662) (lf 1007699) (lf 29138736029715)) (node (lf 155037179789339) (lf 1695823) (lf 9445881521099197104318) (lf 155037179789339)) (node (lf 15906349229) (lf 52232641470487) (lf 3227973) (lf 15906349229))) (node (node (lf 4764803079) (lf 12819325083) (lf 53332488618016) (lf 4764803079)) (node (lf 10268876933) (lf 1153027620231151776) (lf 2056403) (lf 10268876933)) (node (lf 1297089471455625232) (lf 13893165199) (lf 3293443) (lf 1297089471455625232)) (node (lf 12819226791) (lf 123709622493337) (lf 3293535) (lf 12819226791))) (node (node (lf 1677795333) (lf 139101174472891) (lf 7449665575) (lf 1677795333)) (node (lf 47832446984211) (lf 581639) (lf 8389615707) (lf 47832446984211)) (node (lf 1351813) (lf 123709085556881) (lf 3277083) (lf 1351813)) (node (lf 12953460881) (lf 53332555767885) (lf 116557896908816) (lf 12953460881))) (node (node (lf 113811198713999) (lf 69823350956091) (lf 909391) (lf 113811198713999)) (node (lf 18143619768329) (lf 181425459019852) (lf 9445872513900345131228) (lf 18143619768329)) (node (lf 385069) (lf 14698569875) (lf 3244331) (lf 385069)) (node (lf 32988905898004) (lf 15101305037) (lf 1572928) (lf 32988905898004)))) (node (node (node (lf 9463472261) (lf 1107989974220062870) (lf 140202833862871) (lf 138551351017536)) (node (lf 46730922074117) (lf 35738356260897) (lf 679987) (lf 46730922074117)) (node (lf 10403094669) (lf 6375989319) (lf 141304359002305) (lf 10403094669)) (node (lf 3288719399) (lf 47834259308566) (lf 3195211) (lf 3288719399))) (node (node (lf 9597689991) (lf 35738222026805) (lf 9445746397716005191888) (lf 9597689991)) (node (lf 117108257235077) (lf 5704884293) (lf 1728691) (lf 117108257235077)) (node (lf 15100813465) (lf 1712209) (lf 3211529) (lf 15100813465)) (node (lf 16040583343) (lf 123159866671256) (lf 3260781) (lf 16040583343))) (node (node (lf 9731907719) (lf 106115557138605) (lf 7382548518) (lf 9731907719)) (node (lf 10256777044238822162438) (lf 13826056326) (lf 13946306041455445753914) (lf 10256777044238822162438)) (node (lf 12148056197) (lf 123159329734800) (lf 3211553) (lf 12148056197)) (node (lf 3557187603) (lf 12839366271999406669900) (lf 139647641436176) (lf 3557187603))) (node (node (lf 7674566190327676371080) (lf 69823216705591) (lf 8523735119) (lf 7674566190327676371080)) (node (lf 17593863946248) (lf 14631420108) (lf 9335178535360133824700) (lf 17593863946248)) (node (lf 1532077) (lf 50583239802900) (lf 3178801) (lf 1532077)) (node (lf 1098977826827436180) (lf 16980353237) (lf 2064508) (lf 1098977826827436180))))) (node (node (node (node (lf 141838207991812) (lf 34638307581975) (lf 53332690001999) (lf 138550545711156)) (node (lf 3422724115) (lf 106115691405495) (lf 7449976881) (lf 3422724115)) (node (lf 720660063086346376) (lf 7315497029) (lf 69827176546366) (lf 720660063086346376)) (node (lf 7315267629) (lf 8117540287063797563540) (lf 3211583) (lf 7315267629))) (node (node (lf 11074183301) (lf 4228341811) (lf 53332690051153) (lf 139652204838996)) (node (lf 10182981059645083369476) (lf 35738289045536) (lf 2007251) (lf 10182981059645083369476)) (node (lf 990895282853150860) (lf 4058707078566841466894) (lf 141304157438144) (lf 990895282853150860)) (node (lf 7449468967) (lf 9076798002144061571222) (lf 3178845) (lf 7449468967))) (node (node (lf 11208417415) (lf 68723839311917) (lf 9445746396616225063072) (lf 11208417415)) (node (lf 117110136283269) (lf 14295801989) (lf 2007221) (lf 117110136283269)) (node (lf 123708011454609) (lf 663629) (lf 3326229) (lf 123708011454609)) (node (lf 4362477613) (lf 14832853147) (lf 3187075) (lf 4362477613))) (node (node (lf 10268844169) (lf 16980123837) (lf 1639378441399271468) (lf 10268844169)) (node (lf 118209782161559) (lf 5369282628) (lf 2072701) (lf 118209782161559)) (node (lf 12282355879) (lf 6107619411) (lf 3195173) (lf 12282355879)) (node (lf 12148170899) (lf 15101305051) (lf 116558433779736) (lf 12148170899)))) (node (node (node (lf 1089541) (lf 34088551759894) (lf 69825364418639) (lf 117659958689846)) (node (lf 14161240211) (lf 140200686117039) (lf 7382630448) (lf 14161240211)) (node (lf 972865490711134344) (lf 14832738501) (lf 9445881521099734106334) (lf 972865490711134344)) (node (lf 11879686309) (lf 9003002018649834291348) (lf 3326271) (lf 11879686309))) (node (node (lf 1105927) (lf 12819341499) (lf 53332622934096) (lf 138553498501216)) (node (lf 12147925139) (lf 141300197744801) (lf 2023635) (lf 12147925139)) (node (lf 53330676293657) (lf 14027448463) (lf 3227907) (lf 53330676293657)) (node (lf 11879702695) (lf 123709622509781) (lf 3342685) (lf 11879702695))) (node (node (lf 1140924423) (lf 11658900734477227950124) (lf 7449894983) (lf 1140924423)) (node (lf 30238247673863) (lf 647239) (lf 16577650871) (lf 30238247673863)) (node (lf 1417381) (lf 663569) (lf 3277079) (lf 1417381)) (node (lf 11879702673) (lf 53332555817045) (lf 1179664) (lf 11879702673))) (node (node (lf 13758472325) (lf 16980091053) (lf 138554371571884) (lf 13758472325)) (node (lf 1253401) (lf 647245) (lf 68727664771132) (lf 1253401)) (node (lf 1368201) (lf 14295916691) (lf 3260711) (lf 1368201)) (node (lf 32988906012708) (lf 139103322218709) (lf 139648178307096) (lf 32988906012708)))) (node (node (node (lf 2483200005) (lf 1107989974220161190) (lf 123710025195735) (lf 116561118134336)) (node (lf 46730922074131) (lf 1144019871287689390) (lf 1007667) (lf 46730922074131)) (node (lf 14698111123) (lf 5436465223) (lf 9445881518900173848766) (lf 14698111123)) (node (lf 15906218125) (lf 52232641372183) (lf 3293509) (lf 15906218125))) (node (node (lf 2617434119) (lf 16845889723) (lf 141302345490649) (lf 2617434119)) (node (lf 12147957909) (lf 1153027620231053472) (lf 2056371) (lf 12147957909)) (node (lf 1297089473536073744) (lf 16040845519) (lf 3318163) (lf 1297089473536073744)) (node (lf 11745419407) (lf 123159866687700) (lf 3318163) (lf 11745419407))) (node (node (lf 1677860873) (lf 12685107381) (lf 7382777926) (lf 1677860873)) (node (lf 47832446984199) (lf 5839118407) (lf 8389615675) (lf 47832446984199)) (node (lf 99517413499013) (lf 123159329751244) (lf 3293467) (lf 99517413499013)) (node (lf 1466419) (lf 68725987057749) (lf 117657408552976) (lf 1466419))) (node (node (lf 113261375774854) (lf 35738356211759) (lf 909359) (lf 113261375774854)) (node (lf 18143619751945) (lf 1695949) (lf 9445872513900345131196) (lf 18143619751945)) (node (lf 483373) (lf 1744981) (lf 3260715) (lf 483373)) (node (lf 846776247694688404) (lf 16980386013) (lf 1736788) (lf 846776247694688404)))) (node (node (node (lf 10000343173) (lf 4228358203) (lf 140202833862863) (lf 139650862661696)) (node (lf 46732801155093) (lf 35738356162593) (lf 67076786634802) (lf 46732801155093)) (node (lf 12684796045) (lf 7449731143) (lf 141304358772929) (lf 12684796045)) (node (lf 4228259887) (lf 51682885550102) (lf 3244363) (lf 4228259887))) (node (node (lf 10134560903) (lf 68723839311931) (lf 8302034753247350751392) (lf 10134560903)) (node (lf 117110136316053) (lf 5167947781) (lf 2072821) (lf 117110136316053)) (node (lf 12953329809) (lf 6510223439) (lf 3178773) (lf 12953329809)) (node (lf 16040452239) (lf 6376104027) (lf 3309933) (lf 16040452239))) (node (node (lf 10268778631) (lf 12953559221) (lf 1941613) (lf 10268778631)) (node (lf 100615582834835) (lf 14362927238) (lf 17114833147) (lf 100615582834835)) (node (lf 1368103) (lf 1728595) (lf 3244321) (lf 1368103)) (node (lf 3959873587) (lf 12839492374438441861196) (lf 1245208) (lf 3959873587))) (node (node (lf 7674638256168252850316) (lf 69823216672815) (lf 8523735087) (lf 7674638256168252850316)) (node (lf 17593863929864) (lf 5436448837) (lf 9445872510601273245884) (lf 17593863929864)) (node (lf 12483674284) (lf 46734747664404) (lf 3211569) (lf 12483674284)) (node (lf 9002857884217955877012) (lf 16980353229) (lf 2080894) (lf 9002857884217955877012))))) (node (node (node (node (lf 1204357) (lf 34088551858214) (lf 69825498701911) (lf 139650057355316)) (node (lf 3025491222364862709779) (lf 140200686117051) (lf 7315529777) (lf 3025491222364862709779)) (node (lf 7969714099905612644488) (lf 7315628109) (lf 69827176415294) (lf 7969714099905612644488)) (node (lf 4094009381) (lf 9003002018649834406036) (lf 3244351) (lf 4094009381))) (node (node (lf 13221666949) (lf 4228341787) (lf 53332690051105) (lf 123159664394326)) (node (lf 10268876947) (lf 35738154827808) (lf 2007219) (lf 10268876947)) (node (lf 1318945) (lf 14027448519) (lf 3162371) (lf 1318945)) (node (lf 4228243471) (lf 9076770979996205891734) (lf 3195229) (lf 4228243471))) (node (node (lf 13355901063) (lf 68723570810925) (lf 1859683) (lf 13355901063)) (node (lf 1237015) (lf 116561924366468) (lf 16443416757) (lf 1237015)) (node (lf 29140078338053) (lf 6510223437) (lf 3162391) (lf 29140078338053)) (node (lf 4362477585) (lf 14967070875) (lf 3219847) (lf 4362477585))) (node (node (lf 9731940485) (lf 12685058221) (lf 16980484301) (lf 9731940485)) (node (lf 118209782145171) (lf 4698177544) (lf 68726792364093) (lf 118209782145171)) (node (lf 11745419399) (lf 5839151123) (lf 3227941) (lf 11745419399)) (node (lf 12550856883) (lf 139103053766869) (lf 117657945423896) (lf 12550856883)))) (node (node (node (lf 1409359877) (lf 100617327796375) (lf 12913153249393756520526) (lf 123157516910646)) (node (lf 7748434236364146507923) (lf 140200551866551) (lf 7248412720) (lf 7748434236364146507923)) (node (lf 972865490711117960) (lf 15906480325) (lf 9445881521099734106302) (lf 972865490711117960)) (node (lf 12685025453) (lf 1761367) (lf 3350935) (lf 12685025453))) (node (node (lf 1543577607) (lf 12685107355) (lf 53332622934048) (lf 139653010145376)) (node (lf 14295408787) (lf 141300197728433) (lf 2023603) (lf 14295408787)) (node (lf 53330676293649) (lf 14966972615) (lf 3252619) (lf 53330676293649)) (node (lf 12819243183) (lf 119311441764505) (lf 3211615) (lf 12819243183))) (node (node (lf 1677795335) (lf 106115557187765) (lf 7449894951) (lf 1677795335)) (node (lf 47830433718279) (lf 712775) (lf 2056315) (lf 47830433718279)) (node (lf 12148056197) (lf 6510223377) (lf 3293463) (lf 12148056197)) (node (lf 12953460909) (lf 68725987057755) (lf 98965710602256) (lf 12953460909))) (node (node (lf 96216999387271) (lf 1564735) (lf 1957999) (lf 96216999387271)) (node (lf 18143619768341) (lf 745549) (lf 68726725247036) (lf 18143619768341)) (node (lf 1351817) (lf 14698602707) (lf 3162411) (lf 1351817)) (node (lf 32988906012692) (lf 15101305045) (lf 1474612) (lf 32988906012692)))) (node (node (node (lf 4630683653) (lf 1107989974220161174) (lf 140202833862875) (lf 117660629778496)) (node (lf 46732801122323) (lf 1581121) (lf 811091) (lf 46732801122323)) (node (lf 14698373275) (lf 6376005711) (lf 9408965512754617893054) (lf 14698373275)) (node (lf 8707709976289488437388) (lf 51682885648454) (lf 3342661) (lf 8707709976289488437388))) (node (node (lf 4764917767) (lf 9224227824150620029082) (lf 123709890961569) (lf 4764917767)) (node (lf 14295441557) (lf 1153027620096835744) (lf 1859795) (lf 14295441557)) (node (lf 10805780625) (lf 16040714383) (lf 3326211) (lf 10805780625)) (node (lf 16040452263) (lf 119311374647448) (lf 3342687) (lf 16040452263))) (node (node (lf 9739988966106397196292) (lf 139100906021045) (lf 7382777894) (lf 9739988966106397196292)) (node (lf 10256632912558071889926) (lf 5839052807) (lf 8523833435) (lf 10256632912558071889926)) (node (lf 12148121765) (lf 114912791199888) (lf 3326235) (lf 12148121765)) (node (lf 3691421747) (lf 68725987057741) (lf 123154966773776) (lf 3691421747))) (node (node (lf 26940249612297) (lf 69823350956087) (lf 8523735119) (lf 26940249612297)) (node (lf 17593863946260) (lf 1794253) (lf 9445872513900345000124) (lf 17593863946260)) (node (lf 163831125229612) (lf 51132995510293) (lf 3309867) (lf 163831125229612)) (node (lf 1098981675319574692) (lf 139103053717709) (lf 1753174) (lf 1098981675319574692)))) (node (node (node (lf 11074084997) (lf 4094124083) (lf 140202699612375) (lf 117661971955796)) (node (lf 46732801122309) (lf 35738221944865) (lf 2023669) (lf 46732801122309)) (node (lf 846764701211852940) (lf 5302181903) (lf 141304224555201) (lf 846764701211852940)) (node (lf 7449485359) (lf 119311441649815) (lf 3260747) (lf 7449485359))) (node (node (lf 13355786375) (lf 68723570860085) (lf 9445746397716005191840) (lf 13355786375)) (node (lf 12147925125) (lf 5704818693) (lf 16980549845) (lf 12147925125)) (node (lf 15100813457) (lf 663631) (lf 3195157) (lf 15100813457)) (node (lf 1450033) (lf 6376087635) (lf 3342701) (lf 1450033))) (node (node (lf 84122371432581) (lf 139101174472885) (lf 8389501005) (lf 84122371432581)) (node (lf 118207768879251) (lf 5436399685) (lf 16980599003) (lf 118207768879251)) (node (lf 3691372583) (lf 5839167571) (lf 3293473) (lf 3691372583)) (node (lf 3691405331) (lf 12839492372788973043788) (lf 98966247473176) (lf 3691405331))) (node (node (lf 7674638256168252850312) (lf 11732417495893935570990) (lf 140203773255855) (lf 7674638256168252850312)) (node (lf 88520954929289) (lf 6241787981) (lf 2089087) (lf 88520954929289)) (node (lf 1417261) (lf 50583239688212) (lf 3178813) (lf 1417261)) (node (lf 1098981675319459988) (lf 1826911) (lf 100067638165556) (lf 1098981675319459988))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x86a319c2cf072d 0x7fa109c213095e 0x99c0fac1f5094e 0x85a0aac0bf02aa) (w 0x53c0fa421b83c2 0x13442834635817e 0x18e61af83988c6f 0x18ee274849306f1)) (q (w 0xa1e143828d02f9 0x13e231ec4930a0d 0x7ba27cc4fd0942 0x18fe0eb84fd813a) (w 0x14a4320c5630291 0x3da321c0050a4e 0x11c4282464581a2 0xe040a881fc8c8f))) (q (q (w 0x8bc08c43818976 0x822117c121024a 0x2bc0054649892a 0xe342528384815f) (w 0xe360eb8208870b 0x192e25f84dd09e5 0xe92326c35f06f5 0x12b41d4464f8992)) (q (w 0x127c0fc43a38746 0x12b62e0856c8753 0x15b626e851b09ed 0x16ea328c5c70b35) (w 0x50c2fc45bb8b82 0x195626e84f68ca7 0x195e12f84c10ad9 0x146426e826909ed)))) (q (q (q (w 0x196e26885028cb3 0xe5c32ec4930a05 0x19861af837c8cbf 0x141a331c4d10a09) (w 0x146432a466584ee 0x199e09c85f28cab 0x5f22a4c54901b1 0x75c0f84669839e)) (q (w 0x69c0d182068cd7 0xf2c22e84fa8347 0x14d629a854e834f 0x153e30380bd0c49) (w 0xbcc2bb85b50b41 0x5a410c466d82ee 0x19c60f281f88cdf 0x197a339c0b10015))) (q (q (w 0x7d218fc31f0646 0x9bc10b43238296 0x130412f84f68cbf 0x5dc29c85788ceb) (w 0x19de1b483868af3 0xa2c33cc4cb042d 0x19f60b482128cf7 0x19fe13584c109ed)) (q (w 0x14222a5c5c30a95 0xfe417d468188e2 0x7840fc468387d2 0x1a1e0c6817c8d0b) (w 0x7e2344c1e90015 0xa3c0be468b84d6 0x1a3609d85f8851f 0x862347c4d70a0d))))) (q (q (q (q (w 0x126c1be46918996 0x15de2bb81768d27 0x86233fc3f50cfd 0x4541e446898d12) (w 0x37c005411586e6 0x1304345437381c6 0x37400543c983c2 0x99415b468b81c2)) (q (w 0x31433946958272 0x1a5e26884ec8ce7 0x2cc34cc0a70015 0x1a76059810e8d37) (w 0x199234fc49b03dd 0x13742864665892a 0x1a8e2e1852c8d43 0x95e12b826902f9))) (q (q (w 0xbcc00286a30b39 0x1a960eb81ec8d47 0xa92353c407072d 0x126410346a984ee) (w 0x1ab60eb82068d57 0x96612c826d02f9 0x23a29bc5390a6d 0x2b4005408f83ca)) (q (w 0x2b43384539817e 0x1abe05683c88ce3 0xf220f3c1e702f9 0xd7c1cb43c9817e) (w 0x1ace26884e88d63 0x10ca35ac49706f9 0x138c0be46b78692 0x1aee23084ea8d73)))) (q (q (q (w 0x18fa35ec48509d5 0x90c27646bf8486 0x15ce2b981768d83 0x1b0e002852d0a5e) (w 0x14b6297852d0009 0xf54274849306f5 0x7c424d837a8a5f 0x1b1e18284e88d8b)) (q (w 0x19aa364c1e103ed 0x74c15846cb813a 0x1b3e24a81ee8d9b 0x1b063608243013a) (w 0x90c368c1d703dd 0x1b561a482e48da7 0x4b436bc3d50d6d 0x16762ce82f28db3))) (q (q (w 0x5f236dc24f02f9 0x13b236ec26704aa 0x4b435b46df8926 0x6460c881f88dc3) (w 0x141a371c09d03e1 0xf4c1bc46e5892a 0x14a429380048dcf 0x14a6068839a8a4f)) (q (w 0x137428746e986be 0x1bb60eb820a8dd7 0x1bbe04883cb070d 0xf9e1fb83e705f5) (w 0x3f2378c36d0015 0x125427646f38132 0x17142a846f583de 0x7560ea82168aa3)))))) (q (q (q (q (q (w 0xd5237bc2c50709 0x1be603c807f00d6 0xe9237dc3fb070d 0x91c27546fd86d2) (w 0x19442d746ff88c2 0x1c06209865185e6 0x2a0dac1b500f1 0xd24216470380c6)) (q (w 0x1c1e20385fc8e0b 0xa9a36dc25b0db5 0xda41c447098486 0x1c3624b84548e17) (w 0x11c4281470f8736 0xdbc20a83a08e23 0x39c1b883a68e27 0x39c0054715899a))) (q (q (w 0xadc0c681f48e2f 0x944130817c831b 0x1c6e15c844a8e33 0x1c7623d847d0cd9) (w 0x7ea38fc49708b1 0x1c8605c810f003e 0x7d2391c49108a9 0x6b415a4725816a)) (q (w 0x1c9e25a81f8835b 0xe72394c71f0735 0xb2422c472b859e 0x1cbe1d686fc8e5b) (w 0x7600e801f03e9 0x1a1a398c2cf0735 0x7e40ff81e3035e 0x2f41c441ff856e)))) (q (q (q (w 0x128c25c81f68d0f 0x1cd61a682ea8e67 0x128e25184b903f5 0x1a1e26383690d0d) (w 0x12184c3090889 0x8b414a45378a6e 0xa3e148828e8e6f 0x56e262815b03f5)) (q (w 0x143c39cc1b70429 0x1cee26584dd0522 0x78410d81b30431 0x1cde10d87370e7b) (w 0x193a0c8c19103f5 0x9bc109473f8836 0x122a3a1c15d0e83 0x11bc28b474588e2))) (q (q (w 0x1d261a6848e8e8f 0x7e23a5c28f0435 0x1d2a39bc1e10e6e 0x1cec12b474b8996) (w 0xd342e5473b83c2 0x1d361f683868b97 0x1d3e131825302f9 0x1d463a781b10dd5)) (q (w 0xaca3a9c0210711 0x14520ffc25f03fe 0x1a1a289c5130952 0x12bc1d44515875e) (w 0x196626086588753 0x1d4218fc40d063d 0x14cc00242af855e 0x14ae29580048a67))))) (q (q (q (q (w 0x5da002c5310009 0x15c40bb45318ade 0x5de2ba81768adf 0xbca2b8c59905e5) (w 0x167c17945758b36 0x166e2d082f28b33 0x136a179c5a305e5 0x17142a344db8b92)) (q (w 0x14c62e285308a8f 0x14fa2b8c5c50ae1 0x171c2b2453f8b8e 0x167e2e385a68acb) (w 0x15ba295c5c70a55 0x171c2ba456f8b8e 0x15062e185408aeb 0x15aa2b3c5c30acd))) (q (q (w 0x170c2c9456b8b86 0x162e080048b27 0x16620bbc5c102ed 0x16d42aa45998b82) (w 0x157e2da855e8aab 0x16ca2cac5b50b29 0x16d429945a18b6a 0x166e2da859a8a67)) (q (w 0x155a2c6c58f0b19 0x163c2a245578b1e 0x160e2c785828a8b 0xe022b0c58f0ac1) (w 0xaa41574381894a 0xabe24c81f08553 0x13bc2c7c45d0895 0x169e0c984f68b47)))) (q (q (q (w 0x16ce0a881e503f5 0xa4a2dac28f0cf1 0x137435085110376 0x1706168852c8527) (w 0x170e1cc839d06ce 0x2a2e2c1c70549 0x5a400545c781c2 0xaa414682b48b93)) (q (w 0xa2415a42a98e9e 0x1d4615c838a8d0f 0x7da154c2a90565 0xd843514755804a) (w 0xd24175475786c6 0x1a4e34981ee8eb3 0x14b23adc4dd0a21 0x100c347475d8192))) (q (q (w 0xd041a382f28d1f 0x10cc0d3848e8683 0x1d7e002854c834f 0x16f4232476181b6) (w 0x77c10445bd8b36 0xde23b2c0c90ec7 0x100c2174767879a 0xa2c2fe4769879a)) (q (w 0x107c17d476b8be2 0x1dbe24d82088edb 0x9342c0c1770b01 0x150e0028542849b) (w 0x13041fd80c3070d 0x1dce24a82068ee3 0x10ca3bac51b0eb5 0x3343ae4347868e))))))) (q (q (q (q (q (q (w 0x1dde23884888ebb 0x9223bcc13d0b99 0x1482124c5310afe 0x15fe15b82b10516) (w 0x87414081770b11 0x1dee26a84ec8503 0x1c5a3bec4c90a2d 0x67c282471781d2)) (q (w 0x67c284477f833a 0x1dcc3bf4781833a 0x8323b9c19d0336 0x13ba3c1c19d0336) (w 0x8f43bd47858306 0x2962a180a48ef7 0x11522a1c03708b1 0x1a123c3c31b0642))) (q (q (w 0x150a342c4c104be 0x131c3114543806a 0x1e2e1b4838a8f13 0x13ca3c6c2390545) (w 0x9cc151478f88ba 0x1e4e04180a48f23 0xbaa014c0290015 0x6143c247958696)) (q (w 0x1e2626087888f0b 0xe2a3cbc4cd0435 0xe8a3ccc3690186 0x14123cdc2c907fe) (w 0x8f43c8479d89b2 0x12c625885168f23 0xeaa3cfc28f0a21 0xd841bc47a186d2)))) (q (q (q (w 0x199633282088f47 0x1e9620484030b35 0x1e9e20484030b39 0x1d9a209c3bd0825) (w 0x12d40fd476786c2 0x31c16483aa8f53 0x1eb61ea86108f57 0x19923d7c25d03e9)) (q (w 0x1d540fc466584ee 0x1ec60dd84808eab 0x1ece06186dd03f1 0x10c23cac0550f29) (w 0x1ed619e82e50636 0x1ede13a815f040d 0x1d743dcc1610415 0x1eee2bb85730a66))) (q (q (w 0x18602d80610015 0x6e03f801b00f9 0xe823dec1650429 0x90c27547bf883e) (w 0x1f0e19882da8f83 0x1f16002854d01ad 0x6323e3c4710cb5 0x63628e828704b6)) (q (w 0x147c0ffc4c103fd 0x1f2e26586ea8f93 0xaa23e6c3ed0709 0x1412154c28b0996) (w 0x1344238845b0e86 0x1f4601f82da8f9f 0x1f4e1d283a70832 0x10c2154c51b0551))))) (q (q (q (q (w 0xcbc16d47d58692 0x11cc16684548faf 0x1f6e14382b28fb3 0x1f76084803d021d) (w 0x18ca3efc46909f5 0x31c109815d0e3e 0xb3c31b872b04de 0x2cc02f81048e3f)) (q (w 0x1ce60dd873880bf 0x15b23f0c369074d 0x14da2b6c26507f6 0x170c3f1c0cb019e) (w 0xc923f2c59d05e6 0x11dc165831f863e 0x1f9e2b3859c864b 0x144c28887390d71))) (q (q (w 0xeb433b4739851e 0x1cd602a87348fd3 0xa9a3f5c3d70d6d 0xdea3f6c2450f0a) (w 0xe921dfc3bd077e 0x9c1c347ef81d6 0x4b407b40278706 0x1af635e85048fe3)) (q (w 0x8ba3f9c15103e9 0x1074289406d80da 0x16ce26285b2883b 0x13d23fac26509f1) (w 0x11a425e84dd04c6 0x1fe62b381488fef 0x1d3233fc4dd0cfd 0xcbc1d347fb897e)))) (q (q (q (w 0x19408247fd874a 0xe1c18683888fff 0x200e12182a29003 0xe92402c46f08a9) (w 0x462403c3a1008e 0x15407d43c7878e 0x14343d885109013 0x202e04881ee8f63)) (q (w 0x1bee25f80b70df5 0x8ba406c369075e 0x12cc403480f80d6 0xc2427c48118952) (w 0x147c0a1843e8613 0x205623886629027 0xa8240bc25d0fe5 0x12fc2b6481984ee))) (q (q (w 0x1aee12286ba8adb 0x75c40dc2770411 0x201a40fc0d1103b 0x19c08f482186de) (w 0x209616d83a09047 0x19de05e83af0ced 0x209e27d845d091d 0x84a414c15d08b1)) (q (w 0x12fc1c1482b8516 0x1464325482d87da 0x133437e482f87da 0x20c61e584fa8dfb) (w 0x20ce0f084c503f5 0x20ca256c4ad02c5 0x1ac090483382a2 0x20c361483587e6)))))) (q (q (q (q (q (w 0x81c3db820b04e2 0x5440f181f6906f 0x19a60e586689073 0xbca41dc35f0735) (w 0x19b241ec307077a 0x58a41fc27b04fa 0x116622a8459034a 0xd14274830305c9)) (q (w 0x3cc218484188be 0x4bc2e6484385d2 0x211e09685dc908b 0x212604b809f0a6d) (w 0x5f23e5c28f0f95 0x13dc2798193045a 0x13241b787be8327 0x1efe12384ec845b))) (q (q (w 0x15ca425c3b50211 0x624277484d8ff2 0x6f419b8480909f 0x91c42781ec90a3) (w 0x82c01c839a909f 0x2e40ad485381aa 0x215e14487bc90ab 0xe62337c0e90cdd)) (q (w 0x12ec0fd465d8cba 0x117411c84fa90b3 0x10cc24782a70796 0x216e0e3834f025e) (w 0x140a42ec30505c9 0x10ca42fc4d1080e 0x31c1d548618696 0x1314127883890c7)))) (q (q (q (w 0x38402e81049073 0x219e237848890cb 0x13da1a3c3d3068d 0xca4222486987f6) (w 0x21ae17f83de8653 0x21a2436c063021d 0xfc41844869897e 0x12fc1d6874c8613)) (q (w 0x146c3fb474d86d2 0x19de26386768fef 0x19ba3ccc4c70f31 0x4fc41a466f899a) (w 0x1ece26387b2906b 0x1ce2192c40d0649 0xbd41ac47398996 0xcfc19242f586b6))) (q (q (w 0xf341e982f2864b 0xd6e28c86a086b3 0xe6a437c30f09f1 0xb3c438c3670196) (w 0x87410f820690e7 0x674355845690eb 0x174005419d833e 0x21de16784548d57)) (q (w 0xe5c172835d0ea1 0x21e624b837a8ea3 0x104243dc2d50d45 0x82a43ec5750b5e) (w 0xde243fc0d303be 0x282440c3d90d8e 0xba2441c5270a7a 0x1ac616586b1062e))))) (q (q (q (q (w 0x221605e814f0f5d 0x17da443c2cf05c9 0x59c0b848898e0e 0x2c02e866902fa) (w 0x7ec12d824f03ca 0x221405e84c703ea 0xca421f424f82a2 0x34c06a88828653)) (q (w 0xafc3ab488581a2 0x139c22f837b06fe 0x66c0d2848c9117 0x223e1d6882c911b) (w 0x16f220bc41705f5 0x2246244848d030a 0x362449c24509d9 0x22561048207006a))) (q (q (w 0xe8a2d9c0b10b65 0x140a44bc03d007e 0x141244cc4d70816 0x1034336489b8c92) (w 0x76427e489d8816 0xd4c1a882fa89fb 0x10c417f842e913f 0x228e2cc85aa9143)) (q (w 0x15ae2b9856b02c5 0x432452c3490919 0x1ab2453c00b00ba 0xe92454c15f04fa) (w 0x22ae1b884cd01ce 0x163a437c30d10dd 0x41a2c7c4b9094e 0x1bf244bc0e3112e)))) (q (q (q (w 0x16941ed46fd81ca 0x5432148ad8ae2 0x1222457c1ed03de 0x22c623b8503062e) (w 0xb2e20682cb072d 0x22ce20284010b39 0x84c2da816503cd 0x22d6147851683cf)) (q (w 0x82245bc2bb0d45 0x86245cc1d701a2 0x22408748bb81ca 0x27407c48bd821a) (w 0x2306230866c917f 0x14a2461c0bb021d 0x412462c20b0936 0x34c1cc48c78166))) (q (q (w 0x232e072810c9193 0x199620380d10cc9 0x2336068876f0a51 0x9a447c369111d) (w 0x9e1f684bf06d2 0x233e11d82410af1 0x152231ec63d0c65 0x35439445498a56)) (q (w 0x4b4152472985ae 0x234e2b3857291a3 0x235626983d109d1 0x235e24f84af03ed) (w 0x19b2024c04905b5 0x134427548d988ea 0xb3c421839c91b7 0x9dc40a48438692)))))))) (q (q (q (q (q (q (q (w 0x237e04e869291bb 0xb6a470c0b70211 0x14c3ae40438086 0x239604987ba91c7) (w 0x1a8a38fc4070e3d 0x5c3c948e78126 0x1a8e20586a28f27 0xe5a3d1c3d10f45)) (q (w 0x23a616783650816 0x10ca475c1db0ec1 0x23b61a182eb0606 0x13a2477c2730f39) (w 0xd02478c4d3077a 0x23ce2178431079e 0x23d626a823f09d5 0x19b247bc30108c9))) (q (q (w 0x71415048f98306 0x61424448fb848a 0x19b247fc48d11fb 0x2312480c23b0382) (w 0x231606880330062 0x123a113c2270225 0xbfc244490385fe 0xb92482c45f09d2)) (q (w 0xae4483c3170636 0x9e413985769213 0x243639186469217 0x1fd2440c35f1101) (w 0x1bda3fac51f07ea 0x124422b46f78182 0x24462388711121f 0x1ca2489c0d50a59)))) (q (q (q (w 0x6a422b472982c2 0x1d7c44a49158342 0x22560c5848e8ebf 0x14b248bc13911c1) (w 0xc5c2464919813e 0xb5c1cd491b8642 0x196a48ec7e30a6e 0x16ac1ee491f863a)) (q (w 0x16b41ee45998b32 0xe6c1cb87e3077e 0xd7c1bd837d0606 0xbc617883dc9243) (w 0xf44491c4d309d9 0xf941f982fa924b 0x169418d8570924f 0xc0c1df83dd1242))) (q (q (w 0x24861af837b06fa 0x101407b87e306b1 0x24a61af837b084e 0x17e2495c4d509d5) (w 0x9dc282492d8282 0x136e26d849c925f 0x3e2433c8670a2d 0x3f2498c39b05c2)) (q (w 0xdec49484270026 0xdf2494c35f06fa 0x123a498c35f1262 0x16041254933838e) (w 0x24d60d4827e8b03 0x1a5c32d8637043a 0x134444082f2926f 0x10ca49cc40b081a))))) (q (q (q (q (w 0x146433f493b825a 0x177c2f485ed0bd6 0x19fe11e892a8bbf 0xada43dc2bf10f5) (w 0x1272495c25f0a3e 0x1d0c34042238446 0xa240be493d9222 0x7843484289850a)) (q (w 0x2506234844a927f 0x250e26c821d0a0d 0x16724a2c30708c9 0xbc24a3c3d907a2) (w 0xfd42fd42f185da 0x252e18284ee9293 0x21ee15d82d110f5 0x240a4a6c305091d))) (q (q (w 0x246c1de8599060e 0xd044a682f29207 0x132c1458774929b 0x253e28f862e8eeb) (w 0x254628d85190c31 0x253e4a8894f0c39 0xe6a4a8c0d3010d 0x35c1cd495381a6)) (q (w 0x14179854d0636 0x25c04f835f1092 0x1536069876281af 0x18bc30e814303fd) (w 0xaca0ffc94f0bda 0x181a3b1c143031a 0x77424e41ff83fe 0x88e0ee822292ab)))) (q (q (q (w 0x1b6a3e2c0830f89 0x50c3b182b50362 0x13544aa47638a3a 0x1cc404180a092ab) (w 0x255e00b82f30a8a 0x144a329c6530bb9 0xac20c6c18d0ec6 0x9d42bb4763837e)) (q (w 0x256e41f887c92b3 0x137432c84cb0f3d 0x2742f746598a32 0x25762ee837b0f3f) (w 0x2741bd495f86be 0x214e0eb885292c3 0x96c14349639092 0x1f6a4b2c2b5056e))) (q (q (w 0x25940e581cf0db6 0x7ec2c784ee8fb7 0x1fcc0a884c50472 0xdec04888168b1f) (w 0x1e7c2ee496586be 0xadc0e782868f3f 0x25943cf49678566 0x13417449658c9a)) (q (w 0x1584424887b0262 0x219a026c097129a 0xaac25784b508ba 0x1fcc25181fb0896) (w 0x10a43ed8151098a 0xde415c86b7024e 0xaae04883ff06be 0x63628e81430319)))))) (q (q (q (q (q (w 0x8e41bc82b90b45 0x54426287f30946 0x6341af82ab0c5a 0x15ca0c6c3ff0122) (w 0x14b4457888d047e 0x1dac0eb88530d5a 0x6fc3c282b104de 0x49c07685fb009a)) (q (w 0xd7c1bc80170d6e 0x70c09842ab812e 0xc14179866d0ac2 0x13b4277878509aa) (w 0xd7c1bc86b7009a 0x3b415582390bf6 0x100435b84290bde 0x1364b2818d080a))) (q (q (w 0x4c64b3851d0bf1 0x31c082804b05d1 0x21f418d83170736 0x13b427783c1060a) (w 0xd7c098823906f2 0x24402681390bf6 0x213c336404d92ca 0x193402685fc8263)) (q (w 0x97c3f9404d8be6 0x2442ee809d0bde 0xad20c6c04d0c9a 0x94c0e1c2870cd2) (w 0x98e28d896704c6 0x1340c682ab8272 0x48c11986688ac3 0x9941fa86950566)))) (q (q (q (w 0x18bc0a1894f0122 0x24ac41c86688247 0xacc14286688b47 0x19a43434285856e) (w 0x94e14282530e9e 0x1584383812306f5 0x136026835f031a 0x17ca091c44f0445)) (q (w 0x78c149404d809a 0x12f427b418d895e 0x258a149c4dd0447 0x3543c1456186be) (w 0x9d42a682a50a5a 0x1dec3f685768d0f 0x150c22c46878d0e 0x1004202895688b3))) (q (q (w 0x1f6e033802a8f0b 0x22cc0f6884f0ff1 0x13bc2768305092a 0x90c27747ed8486) (w 0x20e62ff86110ff3 0x2204277829b0c91 0x14dc019839a90cf 0x4b404a87e301f6)) (q (w 0x163c2f5492b86be 0x24ee15c82fd1276 0x24ec179892b0bb9 0x5c0488401080a) (w 0x134326835f06f2 0xd7c3c283789257 0x24ac07681eb0c9a 0x163e2c786108f0b))))) (q (q (q (q (w 0xd7c1bc830510cd 0xde415d878490cf 0x12540f6478586be 0x17bc3f685fa9257) (w 0xd7c1bc80170f0a 0x17723c2c04d0c9a 0x21f418d85f10a52 0x1fca3f6c35f0f0a)) (q (w 0x193404884ed0472 0x1fb62fd87ed0782 0xae432680910b1d 0xe6a2c7c35f06f2) (w 0x5c0f5831b110a 0x24ee326835f06f2 0xe429882750419 0x220e05088830a7a))) (q (q (w 0x21443f84510939 0x224c442839b1106 0x163c49d887d0782 0x7ac3c2804d0ef6) (w 0x19341af8379002e 0xf063f685fb01da 0x219c2d885a10d0d 0xbb400b88850822)) (q (w 0xbbe1af837905de 0xf041af82bb06f1 0x12443c3887c8783 0x17fc12184ed124a) (w 0x163e02683c10f0a 0x75c121884f115d 0xd7c1bd809710a6 0x1341e0858f0bde)))) (q (q (q (w 0x20e43fc82ee8b1f 0xdec3c2858f060a 0xd7c02683c106f2 0x22bc0c082a085df) (w 0x1144105458f83da 0x1d240994451872a 0x22bc0c08189054e 0x15da099c1d703da)) (q (w 0x4cc2ffc23b0482 0x14b4299855d0f6e 0x25c099c85303ae 0xbbc3088605013a) (w 0xdec1bc80170f0a 0xbbe1af804d0782 0xf0632680911065 0x274301460585de))) (q (q (w 0x18144af46038bd2 0x1fb60d0845a8d0f 0x17ba41cc92b09d9 0xbc17446058c0a) (w 0x21f418d83170736 0x90c182892501ae 0x1a1c07686050ff2 0x1341af864d06f2)) (q (w 0x17ec17782010f0a 0xbbe23382fa81af 0xe6c228827109b5 0x28444280850a9a) (w 0x13040c681fa810b 0x13c422540a182a2 0x5443f980a10946 0xffc2fe82970982))))))) (q (q (q (q (q (q (w 0xdec1bc82b90122 0xf0406b804d06be 0x6361af895d0143 0xbcc2a085610109) (w 0x10141af88b30b36 0x5c27282bb0802 0x3b41af837b06f2 0x13406b818d0be2)) (q (w 0xf0605085ee860b 0x4ca228c46f0a25 0x17c41e0809706be 0xdec1bc8017060a) (w 0x634076835f009a 0xd3c09b85cc8267 0x43a0c6c1270866 0x1adc42283b500ca))) (q (q (w 0x244211838f06ea 0x6364af864d031a 0xfd4149c2590525 0x14643ad82910a32) (w 0xffc0c685f90996 0x4cc05080d7009a 0x195c2f9404d8bfa 0x35e13587f28143)) (q (w 0x1341ea85fb0122 0x63649485ea8267 0x81a182c9290bc5 0x77413882a30246) (w 0x71422e85790912 0x9ac0d384fb0382 0x195c18289290bc2 0xd7c0c684dd0982)))) (q (q (q (w 0x109c21283d50796 0x48e026840506b2 0x17ec13580b50fe5 0x1341ea81330246) (w 0x2c0b482148247 0xf24364814b051e 0x132c0f0826b0d5e 0x1341ea85fb0982)) (q (w 0x1ba42f841238246 0xef443e831b0bba 0x4ce2fd804d07b2 0xdf404d80951239) (w 0x166420883030b6e 0xd7c2ef86e90636 0x1394091804d077a 0x4ce09181330be2))) (q (q (w 0xbaa050c0a10bf5 0x2841be8085001e 0xc0c2d785a10a7e 0x21f420883d905fe) (w 0x1341de83cb06be 0x4cc09185f101da 0x41402586b0810b 0x20ec063868d016a)) (q (w 0x4cc09180850636 0x28609185f8810b 0x31c10c815d08b5 0x21f418d83211076) (w 0x132c02683d9077a 0xa3c3de413383c2 0xa3c36e8322831b 0x48c09941a78522))))) (q (q (q (q (w 0x5a43484123810a 0x48c32c85fa8267 0xffc02683cb0142 0x70a042c5ef010a) (w 0x14744b3825104c2 0xa4428c82928143 0x132c28c84dd0a22 0x1341ea85f88247)) (q (w 0x946070867c8387 0x14b42a6822712a1 0x15840f8837d0032 0x155c1af885303ae) (w 0x9860f5879e844f 0x21413089290bb9 0xc1606889308527 0x17ca149c2930bf1))) (q (q (w 0xaa633385fb0552 0x123410e81a90505 0x17340e385c5054e 0x5fc4804283826e) (w 0x9bc14782a50546 0x167411385f08647 0xef4202835907a6 0xa0a1a7c085009a)) (q (w 0xaa42c68427084a 0xf4c2ce8227069e 0xef4042840506b2 0xa0e0e18293009a) (w 0x212c1e0c0c70e61 0xdd41c7828306be 0xc8c12842838526 0xa0c05380b30016)))) (q (q (q (w 0xf4c1a782a9084e 0xa4c02683bd080a 0x70e2fc80850386 0xc0c2db884906f9) (w 0x9461de887d0822 0xbc42d682270b51 0xd7c42983bd04a2 0x9460a085f2844f)) (q (w 0x70c12880a10be5 0x149c0c4864084a3 0x7cc24a801909d6 0x33c06588df03de) (w 0x20ec2ee8283813a 0x21f418d82510486 0x70c2118085077a 0x1e1a149c04d07b2))) (q (q (w 0xc0c00c8599055e 0x177404e837d1242 0x1341de835f0526 0xa4e0e18423010a) (w 0x17ca050c1410141 0x108c34642a98eea 0xbc61bb8906855f 0xbc40f7849908a9)) (q (w 0xef443e831b0642 0x1341ec81c30846 0xbc612880850486 0x7142dd89450911) (w 0x166448185ab0642 0x221c1de830307ba 0x184428c84410676 0x108c1e583ff05e2)))))) (q (q (q (q (q (w 0x70c1498251055e 0x48c2fd4251809a 0xf2c1ff825105e2 0x89a091c04d0386) (w 0x70c211804d05e2 0x1b22026c0850246 0x17f2042c4c502a2 0x504129404d809a)) (q (w 0x70e13185f28247 0x18e2113c09f0f89 0x94e2ee825181a2 0x18ca0f3c28f03cd) (w 0x136026826386be 0x4ca149c3d50bf5 0x704152413383c2 0xafc17342af84ea))) (q (q (w 0x1f8c18a82f285e3 0x26c21887691142 0x177418ac40701de 0x13435384070c72) (w 0x974042432386be 0xafc3f285e30bc2 0xdf418184070596 0xd7c191837b079a)) (q (w 0x101c12985ef009a 0x17042ce42cb809a 0x254440840d0816 0x13426885dd0136) (w 0xe6c3f189388647 0xd7c2ee809b0646 0x2142f84323809a 0xc142ee434f84ba)))) (q (q (q (w 0xc162f98323069e 0x17ba191c0890015 0x168c2f54305860a 0x1a14316434f8bd2) (w 0x1f242fd43dd8c1e 0x17e42d185fa89b7 0xb2c18284f1925a 0x24da182c5ef0be6)) (q (w 0x26c2968587128e 0x18e401b80830bba 0xe5c2688503063a 0x94e129835f009a) (w 0x2441ee892d09b5 0x944329834e87bb 0xc14165825307ba 0x894226849c84a3))) (q (q (w 0x24d2112c4d10a06 0x140c18e859b0b16 0x21ea129c35f072e 0xe5c112825301a6) (w 0x18e41ec83d106fa 0xd7c26886370c9a 0xb2c2784225809a 0x8961828251044a)) (q (w 0x130412f87270ce9 0x89611285f284a3 0x17ba091c51f0245 0x2d440b4225844a) (w 0x8962f785f3044a 0xe6c44d84530419 0x3c173425386be 0x22da165c2bf06fa))))) (q (q (q (q (w 0x26c29b4305857e 0x20cc2f8431d812a 0xf76182837c869f 0x102c1af8939063a) (w 0x33c065804d081a 0x12761818598889b 0x94e026827704a5 0x89412980d10bb9)) (q (w 0x113449844db869e 0x101c2cc80910bba 0x1034205864d0606 0x1341af809106fa) (w 0x11e4282444d89b6 0xe6c01782e689b7 0x2d41a742d185a2 0x22141be434f889a))) (q (q (w 0x15341af83050596 0x354112804d04ee 0x10341a78253072a 0x98c02682250816) (w 0x89c39842258bde 0x8941af82d106fa 0x1e7c1be422781da 0x89c11281eb06be)) (q (w 0x2443468104844f 0xb460c481ec84a7 0x242c28284850541 0x134412184eb0dfe) (w 0x31c1ca87ce869f 0x1136026835f0e62 0x1662278c77f0541 0x102c2038303089a)))) (q (q (q (w 0x1136113804d081a 0x194174834d0b99 0x25c129887b0096 0x11341e082250c9a) (w 0x134205840706be 0x122a129c5f1044e 0x1fb444e43c188f2 0x1bfc11f881508e2)) (q (w 0x177449883950506 0x13441bb888104a6 0xa0e1128227009a 0xa0c1cac9610bb9) (w 0xa0e1af822504a6 0x103420584070939 0x89e1418227009a 0x94c113835f0729))) (q (q (w 0x123a113c263044a 0x161413f42538312 0x61c0a442838ade 0x113617f82e4872b) (w 0x34c29b830505e6 0x214c167839b0596 0x102c112822706be 0xb2e131804d081a)) (q (w 0x134205840d0609 0xdec04b885306f2 0x894113835f0596 0x63c147404d84c6) (w 0x63e265821502e2 0xd7c31c8315072d 0x89e0c58248844b 0x1d1a131c8570db5))))))))) (q (q (q (q (q (q (q (q (w 0x78413142cb87fe 0x5fe0bf866c84c7 0xb9218ac12f10c1 0x9ac392449d8602) (w 0x15060a185a28a7f 0x1aaa2abc13d0561 0x1b740fa456180c6 0x101c1124585816a)) (q (w 0x11d40af8456844b 0x162e22f88c08b0f 0x13c22d6c2650c01 0x1b3c3e044f184f2) (w 0x7041e045af8486 0x16de02780f88783 0x16c20b6c16d0d11 0x1a4a208c4110a5a))) (q (q (w 0x2cc45345c18032 0xf4433640a7814e 0x68414045df87b2 0xa9a300c20b0bd7) (w 0x171a302c129038e 0x17c22e3c10d117a 0x584361461181a2 0x44c2a885628c73)) (q (w 0x7c412081488aa3 0x7340be464d83de 0x9c44ac465783a2 0x199e0c385808cb3) (w 0x24f22ccc3450b31 0xa1a33ec399018e 0x1a1e28886858fee 0x137428783350eb5)))) (q (q (q (w 0x6de0db8212866b 0x18fa287c4910e21 0x1baa1cac6cb072a 0xff427946898902) (w 0xc042de44f388ce 0x1a2619a86888b7b 0x13e2348c335082d 0x96612c817d08d6)) (q (w 0x2362235c1c10bfd 0x105c21f469388e6 0x1a463488510882f 0x2152355c3af0df9) (w 0xeb401346af83c2 0x13ce25e84f2804f 0x672358c4cb1169 0x9ec3ce419d82be))) (q (q (w 0x130413586708db7 0x12ec224838a8ce3 0xfec0fc84b509f6 0x9ac06181f50982) (w 0x11262de848c8717 0x4a42dec05501f9 0x1bf60c5848a8dd3 0x15e220bc329082d)) (q (w 0x1b3a392c1c50382 0x12e410b46cf8536 0xb8435347278956 0xd7c096866101fa) (w 0x5d411d88ae85c3 0xd7e063881c82eb 0x12fc26e85a70c95 0x7bc13781d48b4f))))) (q (q (q (q (w 0x11ac15241d58546 0x1986485846b8546 0x1a9e0c48181091d 0x242a3a3c04d0be9) (w 0x1d6e15182a7038a 0x19843ad81730bfd 0x8e414f88268cc3 0x1e160ec81ee8eb7)) (q (w 0x9040f98181054d 0x82c01c839c8f3f 0xc9c17d47bd81aa 0x1f3e16182fa8f93) (w 0xb023f2c12d0545 0x31c3a147ed8b22 0x45608a82fa8e87 0x1fce011802100f5))) (q (q (w 0x102c3fbc3650731 0x149c29e80a28ff3 0x14f400a81ec8a7b 0x209e1b388c8902f) (w 0x14f43e283670731 0x1c0e381810e8f8b 0x204e1ff88130be5 0x2ae05580bb0015)) (q (w 0x205e0eb88170da1 0xbea38dc45d0e35 0x15b42f9483b8652 0x212e12f85ee9093) (w 0x1072429c49b0c65 0xdac37d428d851a 0x11fc146441d8766 0xecc09d8328851b)))) (q (q (q (w 0x54425a81f68df7 0x114212fc25f0cea 0x344466870f04de 0x11441ff839c88a3) (w 0x9ac2d6445181a2 0x2156413853c8b5b 0x1a04388822904fd 0x1e3e267878e8453)) (q (w 0x19f638884930cf9 0x215e38884930c65 0x11bc37584cb0be1 0x1bae325845d0916) (w 0x11c43a288f70919 0x1c443c7874490c3 0xa8c0e286588e23 0x228c1ef478f854e))) (q (q (w 0x1a040d0822890cf 0x14b42ae42299222 0x125c22c839c8abb 0x21aa43dc633059e) (w 0x21ec1b285690b3e 0xe2c2f7459f8c66 0x2dc345810a8717 0x2f605e85ee90f7)) (q (w 0x17ba06bc0d70bdd 0xb3c3a8424f849e 0xd2421683cb016e 0x34c4894751897e) (w 0xb9400982c090fb 0xaa42f8487f85d2 0x1d441ff838f1112 0x21fc2c988b28553)))))) (q (q (q (q (q (w 0xb3c17283031103 0x134441c3490866 0xd9c4a948858ea2 0xb3c394853d1127) (w 0x1d6c36881ed002a 0x12fc02681c307f6 0x2214214812701da 0x70e0eb84dd0ea2)) (q (w 0x15c29d88930a55 0x1ca417282e90026 0x70c1c5475b859e 0xaa40e1c7510e0e) (w 0xb140a987da8553 0x19408280dd0016 0x49c2f8884510ca 0x70c44282a9016e))) (q (q (w 0x166c2ff878e82a7 0xaa616784508387 0xfec3b883810709 0x54c2ee43818186) (w 0xe641b2886a88a3 0x16944418431085e 0x26404988c50a4e 0x114406887f101f6)) (q (w 0x211c424804d09ca 0xe02383c1531092 0xe3c2f7826b0772 0x54e38381530846) (w 0x222422880d10e55 0x95a0a9c153071e 0x132c0f08269031a 0xe060a985f0831b)))) (q (q (q (w 0x54c218859f085d 0x1d8a2cfc4e5009a 0x220c2cf470784ca 0x4b4424459f809a) (w 0x1b323a8c4510b3e 0x19f42edc5db0ed6 0xd425646cd84ca 0x244432e87810b12)) (q (w 0xfec23887110452 0x1d44366861d0a46 0x49c0a98423097e 0x11442cf812b025a) (w 0x9942ed42298702 0x49c20388490c3a 0x4ac09681530452 0x20b20a9c4510b3e))) (q (q (w 0xb9431982b906ba 0x111421f833b07fe 0xb3c1f681430766 0x1bec20e82fa8453) (w 0xfb441784670703 0x11463f1859687f7 0x17b21fdc3fb0bc5 0x54c2fc44ad8a9e)) (q (w 0x16263b787308a9f 0x15cc299887d0f71 0x1d122cfc2710cb2 0xb5c38745db8302) (w 0x15b41fd40cf819e 0x10743e787cc85af 0xfb428c83b30df6 0x8e436880910bba))))) (q (q (q (q (w 0xfee1f684bf0caa 0x119c1f685190701 0x132c3484381905e 0x146423383810bc2) (w 0x178220ec4dd105e 0x11a41fd841d051e 0x153c2fe882f0702 0x1c3c102845a87f7)) (q (w 0x14142488876883b 0x11c420e469188e2 0x8a2366c3fb059e 0x204c33e42298a3e) (w 0xecc1f682290c12 0x153c1fd86cd0bba 0x14ca114c3fb0d22 0x17fc44e82e5057a))) (q (q (w 0x18f41ff843d0676 0x1ca40eb87b7059e 0x5d412082770a9a 0x1ca42a6868d0b1e) (w 0x12322c7c27703ae 0x10f42b5833b038a 0x1c3c22d83ff006a 0x9e4139847110ae)) (q (w 0x43233ec3b3059e 0x20b41ae8731018e 0xba4172804b0572 0x18f41ff843d0676) (w 0x19f41d983ed059e 0xfb40a9858f0d1a 0x153c11483fb0766 0x15d423187448453)))) (q (q (q (w 0x58c2b58569038a 0x1c3c22d803507f7 0x11c444c82cf064a 0x1772139c27904e6) (w 0x12b40ff42298452 0x54c026894f05ae 0x7fc409885683ff 0x153c1d983ed0452)) (q (w 0x1fec0a8885883ff 0xecc25f84ad0c0e 0x118e13b869085af 0xb5c23182730d21) (w 0x8a402681ff0702 0x147c12f41ff8a9e 0x7fe0ff85dc8453 0x22e4368829b0c89))) (q (q (w 0xb5e42485fc84e7 0xe0639585010e1d 0x118e16780d11172 0x14ac1a2805305d1) (w 0x6840b185690aea 0x21dc22d84910a0a 0x11c419280cf1132 0xb3c43982d708c6)) (q (w 0x3441c088cc82c7 0x17cc11485ee85af 0x58c2a783ed097e 0xc84208416383fe) (w 0x1cac387809906ca 0x34413987290a52 0x22ba114c873059e 0x21dc06781c50932))))))) (q (q (q (q (q (q (w 0x1f2c147846f0dd6 0x19542d382390be2 0x21cc1f684bf0a32 0x5d60ec817484e7) (w 0xe06034826d032d 0x54c11482730bf9 0x54e0ff81630a9e 0x22bc2dc829910c1)) (q (w 0x1d12114c1750a62 0x8a40e2824105a2 0x115c24c84910c8e 0x8a6238817507f6) (w 0x7bc32682210aa1 0xc0ed8093010e 0x70422483c08443 0x8840b9c22902e6))) (q (q (w 0x1c3c32e82d50722 0x11c444c80cf103e 0x226416a81728443 0x9e41fd417388e2) (w 0x12442878647081a 0x5d40b9845b08aa 0x33c44c82210196 0x13940a9881f08e2)) (q (w 0x17ba065c1ff02c6 0x32c1c540cf82a2 0x546041853c8197 0x54e26c827b0a0d) (w 0x5c20b1c3310901 0x53c2c281cd036a 0x5ce032813700ce 0x13b20bac0490425)))) (q (q (q (w 0xeb41d041b587aa 0xdc43e941ff86d2 0x8a625283a08443 0x14b2139c69f06f5) (w 0x251c29e42998132 0x4bc21843c18a5a 0x6b60d981ac87f7 0xd5a0d9c04d0bed)) (q (w 0x10ec17b82f9027e 0xba21abc3e3087e 0x23aa208c0fb0f56 0x7bc017805303ae) (w 0x17d221dc0f701fa 0x4a42e644498196 0x112602684488253 0x118e28f81d30d29))) (q (q (w 0x129628f81cb0d29 0xc221abc41506ad 0x50c28f83b10e9e 0x147c1ab84a505f6) (w 0x12f427a44a58762 0xe342e8874908ba 0x12b613783a3018e 0x173a114c49f0451)) (q (w 0x168c09184ad0e92 0xadc0df82b308c6 0xc9c11484f508ba 0x129420c81430886) (w 0x19a411a851f0762 0x147c3a782b70566 0x6b40b842358286 0x18c43680250396))))) (q (q (q (q (w 0x38c06f800b046a 0x106422183270746 0x147c1d88143094a 0x102423b8508804b) (w 0x8d61cf82dc835b 0x3da15bc461115d 0x148a1cfc0fb001e 0x118e27c84fb09ba)) (q (w 0x1d5a252c8550f89 0xdfc1bd802f0026 0x1fa2256c0f701fa 0xa9227ac4c70186) (w 0xc4361450f8f06 0x8341cf80fb03ba 0xc63b2850f0412 0x143e25784bb0741))) (q (q (w 0x14a6306804d0c15 0x119229ec04d0c2d 0x1222232c5790b7e 0x1c64159454f8d26) (w 0x90c0f645518282 0x169e0c885ee8b1f 0xe5a2dfc4210ed9 0x11322e7c365077a)) (q (w 0x121c43f444d8606 0x181e328840e8ba3 0x39435587d7074d 0x18f61d78369099a) (w 0x75c04b809f0ebd 0x194604b89188c8b 0x19560b082d308b5 0x197604b836306f5)))) (q (q (q (w 0x722334c2db0755 0x18ea2b7c56f0afa 0xeaa2bec2bb08be 0xfbc1c2463b81d6) (w 0x1a4620d872e8cfb 0x206227ac3ef09e9 0x1a5626882770d7a 0x1fbc198828b0a25)) (q (w 0x147420d84c905b6 0x15f61ec857c8d3f 0x26e04a809b0a65 0x1af61d684c30711) (w 0x10b2361c3d50859 0x19f2366c3490802 0x1064403467d8766 0x1bee20a88068dd7))) (q (q (w 0x4ca388c4930735 0xf54318413381c2 0x1cbe1eb84328c63 0xcb6040832d00f1) (w 0x161c2c5413d827a 0xf841f587c88b0f 0xa621f0c43f0886 0x61415342998126)) (q (w 0x33407d43eb8316 0x9bc1c6443f809e 0x224045811e8887 0xf161e281188113) (w 0x8223a4c1d70b1d 0xbf416046018c02 0x166619f85988e9f 0x19f21f4c3e9070d)))))) (q (q (q (q (q (w 0x2c41c3467d816e 0x7ca1b6c4c706da 0x1bc23a8c1830302 0x1f7408783870042) (w 0x1bc609d83ef0cfa 0x1b617b83f300d9 0x92203ac1bd00e9 0xb6a0dec27b04fa)) (q (w 0x1d2116c22d1042 0x13c2964075866e 0xebc1d0433780a6 0x9dc0de43f386d2) (w 0x1d5e238890c837b 0xcd23afc5430f71 0x1a1a19ac4c90d0a 0xcd2342c51b0992))) (q (q (w 0x83c1d546878a36 0x1924497420f8976 0xe601c856a8c93 0xa9a2b5c2bb0dcd) (w 0xcf421646e7825a 0x39c10c476d8812 0x1d4a3b7c4cd03d2 0x30405747538176)) (q (w 0x1dc60c182a4815f 0x1ec23c1c12b1011 0x60c01847ab89c2 0x64c0dd86a08f63) (w 0x10f20c9c4dd0a22 0xcdc2ce41bb827e 0x1c059806c887b 0xc4416340b38276)))) (q (q (q (w 0x12d410a40238046 0xe9a163c4cb0a2e 0x19aa188c7fd0fa2 0x1a8637980990022) (w 0xe741cb849708b1 0x1bce1fb84fa88b3 0x7840c885b50e6d 0x179402685e68323)) (q (w 0x13140ab89408e6f 0x89e10e822682af 0x64a348c4c90d21 0x64e1fa84bd0a32) (w 0x133c24888050a2d 0x1acc15e849c8f73 0x1c742bb844d0a66 0x113c10342bd88fa))) (q (q (w 0xaf41c981dd12aa 0x18dc2a685890816 0xaf21c9c729059e 0x1404413863306ca) (w 0xb3c394839304f6 0x1acc180885c857b 0x14741464301889a 0x11e0238234851b)) (q (w 0x1af211ac36f0df5 0x12fc379439386d2 0x9661fe8258889f 0x1b212fc4c104bd) (w 0x1a7c16e4007800e 0x236c0c486a480db 0xf6c35942dd848e 0xff62b885a50b16))))) (q (q (q (q (w 0x127626983bd09d9 0x133400480e70cd1 0xfd413581248013 0x14f629e86148cd3) (w 0x87e10f821d0411 0x201a34fc0b903e9 0x122235ec4c90836 0xc6c48f46f388ca)) (q (w 0xc6418b865a8df7 0x6840d4845a8633 0xba43a782e68e3b 0xe4e162839285cf) (w 0x234a2abc1d30aad 0x167a3a7c64d0482 0x12ec390459f8f6e 0x12843d447218ea6))) (q (q (w 0xd841b183048ea7 0x1cfa3d4c37f06f6 0x1f161d880df06e2 0x100417983410e5d) (w 0x1232397c8f3080a 0x1c4a165c42d0596 0x26c2bb471385b6 0x120435c85168f93)) (q (w 0x1acc11384ec8f97 0x12f43ef422789a2 0x122419f85708f9b 0xcdc45947d191aa) (w 0x67c22d47d385d2 0x18c085419f8336 0x9d429840bb8176 0x16de06685b68faf)))) (q (q (q (w 0x1eaa0ddc3ef0375 0x6142b747ab85f2 0x10a0c2c489091a 0x168c2f740438666) (w 0xc0e18186c68667 0x1eea2b7c0cb0bf5 0x1bac17d45a38192 0x1ef425246c7846a)) (q (w 0x8c6118817c894b 0x131c08080ff0e41 0x40620f87aa81ff 0x11f40af819d0355) (w 0x1d72375c27d0346 0x68433347218d42 0x1d761058209043e 0xe3410581a10c71))) (q (q (w 0x742f7463983ae 0x1b1604e86c4803b 0x18ae315804d0c49 0x1e2a3dec8f50cd9) (w 0x264473478b8986 0x1f7611d84fc8fb7 0x1f7e0f78093115d 0x19821aac32b06a9)) (q (w 0xc2c1aa46618f4a 0xd561a984448617 0x47a222c2450af1 0x2c40fe43c5878a) (w 0x10043fb40b183ca 0x17bc06187ae8fc7 0x1ef637f87bc8f5f 0x82410380350c89)))))))) (q (q (q (q (q (q (q (w 0xdac1f4464583ae 0x10c41de886686d7 0x1fa606885f687d3 0x181a1aac13f06a9) (w 0x11dc2c547ef89ae 0x1fee04e85f48fef 0x105a3f6c5710fd9 0xb44275435586aa)) (q (w 0xbfc34942d1848e 0x1f5a17fc48b091e 0x9742f7441784e2 0x13ae3e7838284bb) (w 0x6a3ebc45f10fd 0x7a433d401b8362 0x1d563aa85ee8363 0xe2625084b30711))) (q (q (w 0x2016029809901f1 0x1f260af81610f91 0xff2404c40d1159 0x1b6c482840d04fa) (w 0x134444c865b0cc6 0x11e43c0848c87fb 0x3f447180f68f03 0x192613b86489027)) (q (w 0x17ba27ac4f50bdd 0x21cc21e40c38186 0x2d605a85ee887b 0x8b240cc2430de9) (w 0x17ba116c2f9083e 0x21c435141e583ca 0x12321cec301073a 0x1f7a351c4790efe)))) (q (q (q (w 0x1bfc11f881f83b2 0x44c043482789a2 0x102c1c881db0126 0x15dc2e1852d0aaa) (w 0xb8c35188270ae6 0x13c26886ff073a 0xb3c16b4325864a 0xe460c4874485af)) (q (w 0xa9c3e081811255 0xbaa0c0c24107d6 0x17ba1cec303068a 0x52c2f7426784ce) (w 0x7de0fb85ee8297 0x17ba0fdc1fb0bdd 0x86c2f7415582aa 0x7e60fc85ee8437))) (q (q (w 0x17ba12dc25b0bdd 0x7d42f741fd83fa 0x155631a85ee83eb 0x17ba05fc0bf0bdd) (w 0x2a42f740ad815a 0x2e605c85ee8153 0x17ba062c0c50bdd 0x131c2f744c18982)) (q (w 0x131626285ee898f 0x17ba0a7c14f0bdd 0x78c2f741e183c2 0x95612a85ee83c7) (w 0x17ba135c26b0bdd 0x1b242f7426984d2 0xf261e485ee8b87 0x17ba31ac6dd0bdd))))) (q (q (q (q (w 0x95c2f745158a2a 0x1b2639d85ee84af 0x17ba36ec74b0bdd 0x56c2f7473b8e7a) (w 0x1cce39985ee82b7 0x17ba251c4a30bdd 0x1e5c2f7473d8f12 0x1d2e3cc85ee8e8b)) (q (w 0x17ba3c4c7b30bdd 0x19d42f746738ce6 0x23e04785ee8ceb 0x17ba3cbc8330bdd) (w 0xea42f746778cee 0x16ce2d985ee8753 0x17ba3ccc8d70bdd 0x24fc2f746af8d5e))) (q (q (w 0x7ae0f586028f67 0x17ba131c2630bdd 0x2142f745398a72 0x69e0d385ee810b) (w 0x17ba128c2510bdd 0x16142f745418a82 0x14fe29f85ee8b0b 0x17ba301c6710bdd)) (q (w 0x6342f7425f84be 0x5ce0b985ee831b 0x17ba1b6c36d0bdd 0x6442f741338266) (w 0x55e0ab85ee8323 0x17ba334c6690bdd 0x1a7c2f746718ea6 0x2c605885ee8d3f)))) (q (q (q (w 0x8b207fc0ff0bdd 0xc8430345ef8762 0x1d4e26885050c6e 0x170604f85c103e5) (w 0x46608c83c70f55 0x23e21e3c8cf1079 0x122c478821d0efe 0x196c33188db1162)) (q (w 0x20ea3bfc4d1120a 0x17d2184c51f0612 0x11400547ab8366 0x86c10a85550116) (w 0x209e26581a703c2 0x7f60f1825503f9 0xeb41b484c309d5 0x1bc61d986f089d7))) (q (q (w 0x11123d0c4c90f41 0x1b1c0054445847a 0xff642f83fc8d8f 0xab628682ad0a2d) (w 0x17ca416c83f0cc5 0x17ec2fc85f10246 0x7ea417c27904fa 0x49224fc49f095e)) (q (w 0x10d41d543c5878a 0x105c32043a7874e 0x27c32286a5086b 0x6940d486ac9067) (w 0x213c26a884c834b 0x65401541a989da 0x1832015c1590896 0x17520acc6110fd2)))))) (q (q (q (q (q (w 0x12ac25841958256 0x12c638b87448957 0x13bc27684830e45 0xb5438683968907) (w 0x14da1cbc40508e6 0xd2c1fd44058066 0x7b40c4848a8697 0xa821fdc241038a)) (q (w 0x18360e2848b0316 0x184633685df1245 0x492374c09d0dd1 0x1b0a092c067017e) (w 0xd2424446c38692 0x1c8e19f84888e1b 0x16602c80e30209 0x19123a2c71b06fd))) (q (q (w 0x223448747e9813a 0xa8a41dc4710d46 0x23f448d47718ee2 0xb43d44317862e) (w 0xdc407383aa805b 0xaec3f34849899a 0xdfc00c814906c2 0x1f9e04e86c506f6)) (q (w 0xd635680350719 0x20640eb884f1065 0x70448d46ad8486 0x14c42b8833d085a) (w 0x20e42b581490ac6 0x6d424984d309aa 0x134e40c809f0486 0x134c2b5c495109d)))) (q (q (q (w 0x12b2269c243036a 0x166217ec37f05fa 0x9740fa44ad8692 0x241c1a580568b33) (w 0x1944295859d0a76 0xf4c1728033012e 0x15e1a487670eb2 0xca2295c15901ed)) (q (w 0xca628f83ed0282 0xca41d680cb0bed 0xca401287aa8653 0x1cdc28f8334804b) (w 0x1dda19ac329004a 0x1fd4220845d0676 0x106428f83f50282 0xca419a85ed0e6e))) (q (q (w 0xca42fa4025804a 0x12a425988628653 0x8e402a84f7117e 0xd4419381ef0b9a) (w 0x252420c809d0882 0x12f401281d709ca 0xc9e19481b30a3e 0x49c0a285bd0b99)) (q (w 0x94194809d064e 0xfc423384f8804b 0x88a0a2c2650a3e 0x51417d83e309be) (w 0x96012851f04ca 0x14ac2f341458a82 0x49c12880910196 0xfb40a282010666))))) (q (q (q (q (w 0x5162fa851f004a 0xeb4437836d0d8d 0x12cc0a2888f004e 0x17d41f686750952) (w 0x9e012884b0a3e 0x9442581410611 0x7d20a2c51f06ae 0xfd40a24223829e)) (q (w 0xccc21b825e828b 0x960a280250a3e 0x1eaa0a2c46f0671 0x960138375004a) (w 0x814013c3670e61 0x1c5c2da42058b3e 0x6342e187550296 0x8520c6c4c103c2))) (q (q (w 0x9460f084cb034e 0xc6423d840d063d 0x11c4487864684bf 0xc2636185e484cb) (w 0x101218fc6ef09d9 0xc9e17582e5001e 0x1902194c6b90595 0x90c2c784170b82)) (q (w 0x334293433383ae 0x1eb430543358192 0x145c23783fa8673 0x75c104826f0666) (w 0xd461a689328667 0x88a1abc0630d15 0x2d42cc42238172 0x2a40f281fa86db)))) (q (q (q (w 0xfb60a7836c87c7 0x2d409c83730209 0xdb21f6c5f707da 0x35a0b7c3ed02de) (w 0x78c11b40d7816a 0xdb63e18516846f 0x7e2111c2230015 0x5ba1f6c4a1096a)) (q (w 0x93c2fa416f809a 0xc7c368416f82de 0xc7e05b86f0849f 0x136a10ec21d0f39) (w 0x117c3bb43f1905e 0x54600a815087f7 0x78410a81650c69 0xf441ec8752880b))) (q (q (w 0x17f42fd804d0d2e 0x1a404483c4881b 0x2a044c17b04ce 0x844202417382e6) (w 0x18c34f8105031e 0x49c0f080b9029e 0x2a40d3418f8996 0x63c00580dd0436)) (q (w 0x4ce2ee81330996 0x5a40aa80ad0015 0x86c10c86dd034e 0x9420aac4cb03c2) (w 0x17d4061878902ca 0x63e0f085f7009a 0x145c21c80750035 0x95408c84e1045a))))))) (q (q (q (q (q (q (w 0x494090822f0c6a 0x6e03380bf0836 0x1ac400f84a10895 0x11fc3f9807b0956) (w 0x7e147841b00e6 0x7c31a8827023d 0xf94493889f08da 0x1c334828f0036)) (q (w 0x2c05f80670112 0x4a40c780e701d2 0x4b40aa85f90996 0x17e200dc1270266) (w 0x1342e9401f908e 0xecc3d540738baa 0x49c05a81090762 0x1a2c07f87aa80eb))) (q (q (w 0x1eaa03ac07501ca 0x43c1d9810501ca 0x1d605a812700ea 0x5cc044c8450bf1) (w 0x3fe03a80e101ba 0x49c05a87ff0111 0x1eaa03ac0ff00ea 0xf241c5800b0cde)) (q (w 0x3fe0f085fb0c06 0x23a08cc1e10cdd 0x155400580ad06e2 0x208a047c04d0bee) (w 0x23c073800b017e 0x49c14b82950466 0x8e402685f70252 0x9bc2728423081a)))) (q (q (q (w 0x6c03a85dd01fe 0x19c00e8078811f 0x6e40d780e70016 0x103411c808f0e76) (w 0x4a4211812704de 0x1342fb811909ca 0x6c03a85dd01fe 0x2c05f815a803b)) (q (w 0x46400e821b01ce 0x760f0804d0bee 0x30c0f0840503f1 0x23e00e85f5098e) (w 0x9bc31b840b1011 0x1a5c46d8307011e 0x13d40fc85f70472 0x742fa84c70186))) (q (q (w 0x17f407f842303c2 0x173c456401d8036 0x236c167830704be 0xea411c808f8d2e) (w 0x17dc02685f50186 0x17f407f801d099a 0x1d400f84230036 0x760a585c28037)) (q (w 0xc9203ac33705d1 0x1f643f340ad80a6 0x1b141398879030e 0x150c07c40bf813a) (w 0xaec2ce87a9066e 0xdfc1df87d906c6 0x1bca07fc87906f6 0x8ec48d83210382))))) (q (q (q (q (w 0x1e7c21d86610e02 0x1341a4812d0862 0xd43d4411f813a 0x131c05841218c8a) (w 0x496257820e8163 0x40202fc13700bd 0x132411641018992 0x4ce26e86848253)) (q (w 0x17ba004c3710011 0x4fc1aa414b8992 0x56e23c87f682ab 0x97a0b9c4d109e1) (w 0x117c2e8418f85aa 0x169c11883ec834f 0xff20d7c4b50942 0x1ec415141b9809a))) (q (q (w 0x1b40ff420f854a 0xeb41b484c90836 0x18c3b7800a80db 0x86626688ba8423) (w 0x52210dc3350eb9 0x14c406c85630006 0x17fc11d82410a6a 0x8240b081ef03e2)) (q (w 0x3660eb82070fd2 0x5b6031805d02d9 0x21fa103c4730e45 0x14dc2ce8597067e) (w 0x8b6029804f066e 0xee040803b00f9 0x92203ec51d0bf9 0x123c10f8183015a)))) (q (q (q (w 0x117c1a2839d11b6 0x11e423b84d1115a 0x56a040c7f90372 0x20434b86b3043e) (w 0x17c42fd81b90ff2 0x147c211829700fa 0x1eac0ac85f706ea 0x206261831e80fb)) (q (w 0x147403e85dd0c56 0x17ec23881b880fb 0x17c428f807d0bee 0x43c010868a80fb) (w 0x50c33e80b7122e 0x1d0c40a40218766 0x17ec167870f08b6 0x17c2056c4710892))) (q (q (w 0x11c422485fb0372 0x3a410940ad815a 0x1ff40ba40e982d2 0x43e26683690fc2) (w 0xce019803701f1 0xde1fc82c30709 0x20aa087c0e5021d 0x12c2070c0e102d2)) (q (w 0x1e6c3ab41598516 0xb1428a415b8d02 0x6e606781fa82eb 0x1220fdc8c30b8d) (w 0xfc3f0421f865e 0x7940dc4231807a 0x29c08441b9898e 0x8ce103859c814f)))))) (q (q (q (q (q (w 0x5e00c80170cd5 0xe62120c23f0f09 0x6c2124c39b0636 0x80c10241b181ba) (w 0x9e423e86628407 0x9464398336840b 0xb6c3d083bb0745 0x97e14580e884ab)) (q (w 0x193a133c2bf0c85 0x22aa13cc3af06e6 0x8440058715043e 0x17602e80630206) (w 0xf9c20f82ef0c95 0x182a081c6870266 0x48e30a80250246 0x132420d86bd1049))) (q (q (w 0xa340d782ac8267 0x1af4198867307c2 0xda41d681ff0266 0x1c4a0d7c41b0992) (w 0xc2c03c4211846a 0x214424681bf00fe 0x8e40ea421f88de 0x22421983cb09f6)) (q (w 0x7441c041d58692 0x79c26e84c903aa 0x53404885f90be6 0x79c0b6810508d2) (w 0x12f426485f101ca 0x5b629280d70a4a 0x142c0ae872d0755 0x12dc22387270432)))) (q (q (q (w 0x57607284c90972 0xd24219826d1061 0x137423484bd024e 0x75607281e70a4a) (w 0x65c2e2816b0e81 0x186409b826d0bae 0x534225802303aa 0x79c29284bd08d2)) (q (w 0x5b40ae812701ca 0x642011c7ab0be2 0x1722054c0dd0152 0x2a40c887b30172) (w 0x197c15140a98996 0x376299846a8173 0xd1c3ea83bf023d 0x17d42ee811f813a))) (q (q (w 0x4de2f9884709ca 0x8e01185250bf2 0x47e096811f0c3d 0x10040a6c44d10cd) (w 0xe5c3ea86e1059e 0x4b4272811f009a 0x9a400e411f8e6e 0xc8c0fc401d8982)) (q (w 0x59412b81690eaa 0x740f3828f042a 0x132c01181e10982 0x104a00ec5250be2) (w 0x10cc2d082fb0626 0xd243ea846b04b2 0x5ec080838f09fe 0x13240bc868904de))))) (q (q (q (q (w 0x1a419682fa8047 0x22412c806503a2 0x8c0bd8179024e 0x17c407281e70be6) (w 0x1eac2fc801d0202 0xd2414984328047 0x5761ea84d28113 0x8c2f985f50bf6)) (q (w 0x1b2404240238bf2 0x35e01180d682d3 0x17c407284c50151 0x1b5c2fa40a98046) (w 0x14a40b5c01b0bf2 0x35c2fd80a90a7a 0x211c04440238046 0x17e409b85f30bea))) (q (q (w 0x57430f40238046 0x4b43f587d28113 0xb3c42188730692 0x17ec044804d0bca) (w 0xbca044c53d023e 0x14e43cb40a98e4a 0x35e2f880230232 0x35c2fd816b0a79)) (q (w 0x742f8802302d2 0x119411d86d0803b 0x11cc103831706ee 0x10cc1de81c30f6a) (w 0x1edc1a383490faa 0xa6c06c402383ae 0x15a06bc1d70f6e 0x9bc14e82cb06ee)))) (q (q (q (w 0x35c36885c10fd2 0x13241c780230692 0x36202bc4dd09ca 0x15a08fc1d70f6e) (w 0xc9a02bc5f501da 0x225209bc09706ee 0x15c2f941698306 0xf543564057803a)) (q (w 0xe3c07685fb02d7 0x7402b85f30bea 0xd8425682ea80af 0x19ac1bf837d0022) (w 0x17e20b6c09f002e 0x94c31c405780ae 0x25c0638271053a 0x1a9436881090fd2))) (q (q (w 0xd2409380d71016 0x1340ae802302da 0x35e29e81d701da 0xd4418a83c7054d) (w 0x1d6c09781c70696 0x187c1cb87b70692 0x14f40eb80ed01ae 0x7402b83b50bf2)) (q (w 0x35e067817080af 0x119423182710f19 0xc8418b848908ba 0x10cc1de83cb0e02) (w 0x1341a387d5055e 0x16411141098692 0x173405a826b0c06 0x13fc42d8109024e)))))))))) (q (q (q (q (q (w 0x1662fd84c109ba 0x33c0aec6710a19 0x173405a8065043e 0x1b0c21983ff024e) (w 0xf5418a84c90692 0x17dc02c84e50a4a 0x7402b85f5009a 0x8a02bc5f90be6)) (q (w 0x1afc0b54023803e 0x372011c38f0046 0x8c2fa40598eca 0xe5410d85628047) (w 0x1b8c1ea816d02d7 0x18542f1863f017e 0x75c02b80890046 0x5b43a74023803a))) (q (q (w 0x1edc31f86bf0fba 0x188430c85e903d6 0x15c00e81d70046 0x17ec26081088047) (w 0x7c00e802309fe 0x1b642ee408980ae 0x1192044c0570112 0x11bc24488ff060e)) (q (w 0x9bc13882750a2e 0x113438040bf87fe 0xe8c22e82c9040e 0xc411c80c709f6) (w 0x132405f87e50ee2 0xf2c1a484ff071e 0x4b43ea83bd07fe 0xe5c0a6403189ba)))) (q (q (q (w 0x1cf4018861f059e 0x4b43ea83bd0c46 0x139c2ca878e8063 0x246c18d8207034e) (w 0xf5c29282a90e02 0x1f541de803109ca 0x2242f286e1025a 0x15c1dd801d09fe)) (q (w 0xe8200ec5f30046 0x144c25988110f86 0x17e2011c4c90a22 0x1e7c2d1401d803a) (w 0x200c0c084348063 0x226248875e80af 0x64a02bc0570e91 0x432084c4c90836))) (q (q (w 0x17ea086c0e50276 0x1342fb814d8212 0x232c2f8416d803a 0x1f142b083b10276) (w 0x1bfc267833282f7 0x31c1c682710c72 0x132402b8127020e 0x5ec36980970122)) (q (w 0x106c3e283b10ac2 0x740d982430b82 0xec4086405782da 0xc4c1e081a8821b) (w 0xe3417d81a102c2 0x2c06380b30dda 0x24404b8897020e 0x3b42e086a50da2))))) (q (q (q (q (w 0x2ce0eb85610762 0x52434987d10ac5 0x19ac1e884e7002e 0xd74048837b06fa) (w 0x15841d8873f020e 0x8fc123857d0f8a 0x19440a4866a820f 0x3429885730ac6)) (q (w 0xe3400581a102c2 0x41c06380e30dda 0x4ec0598247047e 0x52c2b0810d0c12) (w 0x15c29e841b0f8a 0x72006c01d02da 0xfd40aa4057829a 0x17ec37480730a32))) (q (q (w 0x13402b83b70bce 0x15c202bc00d003a 0x1ce0a485630fb2 0x7cc1ec81890932) (w 0x27436085af03de 0x90c49285c10bba 0x1ca02bc00d00ae 0x7cc24a84990dfe)) (q (w 0x15f42e0892503de 0x81c273887880e7 0x1ad422b40b38fb2 0x12240cd819f05be) (w 0x139c2ef869305fe 0x91c05987e707a2 0x186c2be824100e6 0x14f42f1809d0212)))) (q (q (w 0x3600e800d00ae 0x2d409d88970e05 0x3420d87c50762 0x16c03c4057803a) (w 0x18d429c811d00de 0x1ac03882fa80e7 0x1c644f803b00fe 0x1fc034806f02f9)) (w 0x40410884390076 0x132402d807105f2 0x77 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(3,1013422626838839429),(4,999917328602161299),(6,1148534466097618997),(11,37936842579973),(13,100609676443681),(14,140202766663872),(15,123155503390753),(16,1013427027100229785),(17,9445881505704557863102),(18,139103321989175),(19,5838651411),(20,108312969494662),(21,73752813807614341028053125),(22,608036532934787092),(24,88483053418077206098832063926264372822020),(25,39034340671495),(26,34088551882759),(27,118761551667348),(28,2619698896935045136423),(29,631417430045834981083190534279),(33,1630351),(35,14564253847),(36,13826056359),(38,712789),(43,9408807868072874680405),(44,160950945486684018971259224068),(46,968374536004378761),(47,84122707042437),(48,9799082121),(54,631417430045956587618441511046),(56,68010120926460533521055879),(57,6973661981367558348852),(58,1787973037229023250),(62,1157548813655220406),(64,15101239449),(66,12617965620),(68,67623656505351),(71,4686035997458044715068),(77,1824004580007124998),(80,17114603713),(82,3099287203109908037636),(83,118757994471574),(84,3320765255824458596401),(85,117108257235078),(86,1040471),(87,14295408774),(88,959370085729984564),(89,562996687967592468),(90,10268876852),(92,74355690216353873346920480),(93,972894627769270405),(94,117108257234996),(95,42374213577149085900530238369030463543),(97,14295408692),(98,117107988668468),(101,16980287575),(103,1351732),(107,96768164429876),(108,212951378829108201151877464088),(110,19647332203711237718065156),(112,1148524020133732487),(116,118210252169351),(127,427892547839533076),(129,9445881522746920968385),(135,7969961830873151496345),(138,9224371956932157210771),(140,118209782014004),(143,25995041360975122210922520),(144,227806962269929492498805596184),(145,1139534415010627648),(146,8191322751510859112615),(148,140202431152343),(152,2535529008627396288674104045092910),(153,9408852906269715611854),(155,15089855533794372001813),(158,7637821338010592051336),(162,8191291231262276173935),(167,11074052148),(168,3099219650765100589062),(169,69825297080375),(171,1139534963693428788),(172,9408807857626910064692),(173,972895727079383102),(174,633902378211985196391450443828),(177,16040648878),(180,5369208877),(181,20604758097957269598653409611282063364),(182,1148534466097938517),(183,12953264180),(185,572025876515356719),(186,968391028141760564),(187,220455974060076),(191,6382978816356022435886),(194,4058644019374555774992),(198,1148557007630295092),(199,69827377684559),(202,7895855035226115022873),(206,3691388975),(209,30239925592079),(210,61026586763311),(211,11954053169646232191025),(214,69825498570814),(215,77380661308241987006636084),(216,1148524020133732499),(217,1753173),(218,563017030140862524),(219,1076464776828543126),(220,117107921674292),(221,8302034751048126169233),(222,4685756755037546512428),(240,12282388532),(241,12550823988),(242,12013690932),(243,140200014872726),(245,8264825944947502260245),(250,103365100077108),(251,1098981675118133300),(252,1098981675118002228),(253,7969952807179208827016),(254,1098981124422664244),(255,9076811516241478590662),(257,26296534937104782838784004),(258,69827377504303),(259,884815),(263,2398355982997856133142),(265,104465886920854),(270,69826370838587),(271,8818552561520358785104),(272,74357239914028590622204041),(274,4685909891720541315093),(275,38388006873149258003284014),(276,1103503968993730758),(278,27203930336645595900559369),(279,8117549265121833009292),(280,9076770979996406718599),(281,217710550794316),(283,9224227824150619832372),(288,68723436593172),(292,47834259382294),(294,4575067281746565644332),(295,4949442797771026957728874957824053),(296,218258896789513),(298,631417128072765115339161911430),(301,106115557072948),(302,12953559092),(303,1148536115432972423),(304,83568588398613),(305,1107991623890296884),(306,8523333670),(307,3136257265096651325446),(313,414377898989232148),(316,77077212323192368895565956),(320,4648867771589669011500),(321,2361467000100808409132),(322,1153027620096893088),(323,140200686117036),(324,106115691372716),(332,1787958190802116614),(341,140204712665241),(343,35737819275296),(347,37782953523410348447776774),(350,4686036005704381685804),(355,9408911456361728368806),(360,563017027187785773),(363,69824827285529),(366,572025875844210733),(368,38386973832974677137629204),(371,1459212463454093316),(376,46733941866501),(378,15034097808),(382,27808430162463454560198676),(383,3984915604168524562476),(384,69827377602630),(385,68727664648261),(386,3320796782121629925382),(388,7822104103122197266456),(392,9076770979996205498505),(396,69827377635407),(398,1842018978516606982),(404,5172623572860901038506804565901360),(410,1751930493294796804),(411,218254735982601),(412,9298113876332685008950),(416,224306882363473),(423,1819524076835184693),(427,100615582834825),(428,1837521980522930254),(429,9408979023553500029150),(431,680113367083835445),(437,1098998720098902164),(438,77078245480477032143372422),(441,118207768879236),(450,990910679573102740),(452,1130522268021588116),(453,16980287540),(454,34088551882774),(456,69822209957925),(457,1013428127953748101),(459,6510272591),(463,17593863946245),(467,77682560721752317327098006),(479,52232909922324),(480,309513120224451282288920018948),(494,27203967257159738794852358),(497,1098968479300739124),(500,307038449625372706996845379616),(501,59927746158624),(504,572025330585042991),(505,9076798001594171441305),(509,69827377627213),(520,609133602644441458769033109512),(521,12913288357382778961998),(526,495443792464699447),(541,3173110225794890932244),(542,3320805789321354485769),(543,30238717452295),(545,105007051874326),(546,1842040971433844782),(550,6241755206),(551,9335178530960543686844),(552,1463717709329129476),(556,1324109973332475958),(561,76473561164705937688625340),(577,563000536392581180),(590,68725852823612),(591,135800693096500),(593,124805576818740),(594,232759024621528839717696741380),(610,2007092),(611,16443416628),(629,8302025744948517314766),(633,140754468946125),(634,123709488275508),(638,382838957635182617),(647,999917878962077875),(649,1153061708313116862),(650,968391031027605556),(662,218254266122244),(663,563009333559468052),(664,213858904293420),(665,222652312633348),(668,10000318516),(670,117661972824128),(671,139099228020788),(674,3350805),(675,3186967),(676,3172948079714691497988),(677,3252503),(678,47832917008403),(679,3984902087873292353580),(680,1153045212618539182),(683,106115624304785),(686,158880638222340),(687,3318049),(688,10268852361),(690,3219749),(691,3252517),(693,563017579560869933),(694,140204712829121),(695,14295203927),(697,217707194990636),(698,216060075294796),(699,222105241501740),(700,224854020571180),(702,8389304397),(703,76170591646364754343493792),(704,4575080794195117850668),(705,3350845),(706,95668518723636),(707,37782953694567477132345399),(708,47832917008406),(709,4612176960270029504558),(710,3350847),(713,3252549),(714,3318085),(717,222657145061452),(720,3318111),(723,1098976177224319028),(726,139100905013300),(727,563009331411722260),(729,14295392308),(731,30238247649287),(733,3285357),(735,140202699579596),(741,83572548050968),(743,51133398310982),(749,69826236489765),(751,37782363340203724858834988),(757,4648867771589668995111),(767,1819489987679658030),(768,38083524775852071021019158),(770,35738154639377),(771,3542202753600629358668),(774,60477502111789),(776,309510702373046261654355296300),(792,9372080965826292457557),(793,6308946002),(794,12685000756),(795,69827377741886),(796,17531453764975202066907140),(797,4990022472863264961743147158880390),(798,968391030155190406),(799,382838957366747161),(803,8523825214),(804,572017630178107414),(806,10773191302162570969092),(808,1787975784867209222),(809,106113677393944),(810,7382425607),(811,12483698833),(812,1819489987813892140),(813,69827377872990),(814,50583239565331),(816,38386973868998526354497568),(818,4685909891719199383577),(819,4575080794195117850661),(821,30240126828564),(822,3320765255823988736044),(824,137999716352052),(825,117107988676660),(827,990910129816936500),(828,1148522370866495638),(829,1148524020133937302),(831,68726725025851),(832,8523595838),(833,14832804046),(835,1148557007630491841),(838,10805780576),(839,69825498669118),(840,1148541614467752086),(841,499949041762123820),(842,572025876515356727),(843,69827377725500),(844,84122639843460),(845,10268876934),(846,972865490711019653),(848,247727118711201797),(849,69827176300591),(850,32989040255012),(851,5369077797),(852,571992890495336480),(853,999917329071923353),(855,100615582687284),(856,9408965508355497320620),(857,69827377856604),(859,6510313504),(860,140204578291884),(861,68727664549933),(862,9408852906269715611783),(865,68725987065941),(866,414377898519330841),(869,382836208453320729),(870,53332488708183),(871,4538191810746502094868),(872,32989040254996),(873,562985691240636436),(874,6510133316),(877,69826370822199),(879,68725651431484),(880,53332488495129),(882,69825297104947),(883,436884902009765913),(885,69822679760943),(886,30240126844950),(890,563000534983155732),(891,120960776315013),(892,67707446749699107198189704),(893,69827377619015),(894,60477233561645),(895,68727664451629),(896,4649007398023202455628),(898,6510329948),(899,1139516821348810801),(900,562985691106377760),(901,9002984003701568995476),(902,7382859873),(903,60478978572310),(904,67625804152854),(907,118209782145156),(908,12953559214),(909,1099002564899086405),(910,4698136623),(911,824228559186567255),(912,14646962521644095184919),(915,124807321936022),(916,5838921735),(917,6308945942),(919,1837537373954170912),(920,5839142934),(921,124807187562548),(922,4563607569),(924,9445881505702342967468),(930,73752813663463964821594132),(931,1736791),(932,562985691240636452),(933,990910129817288756),(934,1139534415213011092),(936,29140346839060),(938,1098981675117879348),(939,8523399230),(940,6510116872),(941,391857151737528336),(942,37479061866044756433608726),(944,3173083187703512612868),(945,869299194304921649),(946,34088551653395),(948,572010485097603104),(949,106115690905654),(950,69825498677327),(951,118209782268051),(952,35738289020960),(953,69822679752751),(954,1148557008100139191),(955,8523710544),(956,12953329680),(957,68725651284027),(958,9408965508355497582782),(959,69827377873004),(960,69825297252399),(961,53327991848977),(963,6577446991),(965,990910129817288852),(967,1819489987612565536),(968,572025876515348512),(969,3099363781346339233798),(970,53330877554705),(971,12282134580),(972,135802303840308),(976,9408839394920943370390),(977,68725584339012),(978,1824027674583752780),(979,1783495277937418316),(980,414377900196921350),(981,1753300),(983,117110941712436),(987,35737819299887),(988,9408947485158746841158),(989,143617669132005410184198504452),(990,309521886043745401688390279214),(991,563017029805056045),(992,563017030878896181),(994,1148541614467260563),(995,8523849822),(996,25691813736845591649132565),(997,77078097798429254712934572),(998,1139548159443697837),(999,119861063303365),(1002,6510329888),(1003,11954053169646232272966),(1004,802895),(1005,27203708975707365537128454),(1007,2213848007116140519430),(1009,53332421566486),(1010,436884902144081945),(1011,3394583758415394603033),(1012,3173222820734921252885),(1013,68725986926624),(1014,3320792278522472734724),(1015,38387933104204405648506956),(1016,436884899660742676),(1021,116551789518869),(1022,9076770979996205965462),(1024,9002984002601856114836),(1026,29138736037893),(1027,9076798002144061571207),(1030,139102651064473),(1031,66498963782546636447826065),(1033,1787959290783539220),(1034,8523849790),(1035,25389656068923175989297158),(1036,563000535318700052),(1037,571992890495352854),(1038,571992890495377430),(1039,2213875030363172184070),(1040,9076798003793396162695),(1044,11207983174),(1046,314474552969038610054706028588),(1047,572025328839942191),(1050,1013422626436186257),(1051,160948829681991723534728085508),(1052,563000534983155748),(1053,8523481135),(1054,1837528577726980174),(1055,38386715538020300621275180),(1056,68727664648262),(1057,53332622893081),(1059,83569393803297),(1060,999917328065290387),(1061,139101174472756),(1063,563000534513369133),(1064,1958031),(1065,6308945971),(1071,572025879535558743),(1075,4575211414528975290444),(1076,1153060609606721724),(1082,33539064520742),(1083,7382777943),(1084,54432000286740),(1085,7969952807178738925700),(1086,1787976884513071108),(1087,1459212464125739078),(1088,29319956398888114740363334),(1091,5839126596),(1093,37782953636014083765600262),(1096,4575287975722372153420),(1106,7382769712),(1108,69822679785519),(1110,3542193746401240399948),(1111,2213848007116140462086),(1113,1783478785128718412),(1122,391843405828792327),(1123,720660063086248069),(1125,7969961814378463568008),(1128,436884902143983641),(1130,68726725238869),(1134,69827377504311),(1136,972894628239057046),(1138,1176515946436230267910160791019524),(1140,8523571287),(1142,53331481591816),(1143,69826370871355),(1149,68723839320109),(1151,7382630445),(1154,68727664918605),(1156,13221224527),(1162,6577184815),(1170,68725584339004),(1171,15101305038),(1175,572024230267854903),(1182,100615381311582),(1185,69825297096763),(1186,1639378441399410732),(1189,563000536124137532),(1190,15052980062794107363376),(1197,237713202851774116047855476780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601229,get4 s2601229 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601229 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xdbc16d81150c75 0x132417c82f709c2 0x2341d3844080d3 0x20d41a9800b0116) (w 0x1e17d82db000e 0x1be29c81190be1 0x1be03787970be1 0x1c42718117046d)) (q (w 0x16c09f80730076 0xcac03d40718a72 0x1df408d88510902 0x18d40be86b9046e) (w 0x16c03881d1039a 0x173429c841b027e 0xbac15f800480b7 0x82408880f30aa6))) (q (q (w 0x19fc0ee822b090e 0x163b2892509aa 0x6742b982cd00e9 0x140548071867e) (w 0x23ec15182a10eca 0x2442db805b04de 0x18142be806f124a 0x7f432b803a80b7)) (q (w 0xee2e680cf098a 0x1232039c13f0b99 0x24943498611067e 0x114c10540758afa) (w 0x118424a87b90916 0x9c413780750d76 0x18142e6407984ea 0x124c10383dc80f7)))) (q (q (q (w 0x118407780cd0192 0xa9c03a80790d76 0x1d613a8271124a 0xc4c4938069000d) (w 0x132420d80750152 0x9c42be8201124a 0xec302807300f6 0x1bc302807300b6)) (q (w 0x121432a40078bba 0x1842002c67f000a 0x23ec2be800500e2 0xa840e087650546) (w 0x162ee806f000e 0x1e11c80850be1 0x19642b9809b1025 0xee13a829b087e))) (q (q (w 0x15cc04d833701f9 0x16e157843f0aee 0x222c3d488d505fd 0x832034c5b70166) (w 0xa7c03480ef0f92 0x8f401d876500b6 0x17740028007048a 0x5b4006801d00ae)) (q (w 0x162fa85f30366 0x231a003c5fb0556 0x36072800b0ac2 0x17c409c825f0362) (w 0x194415b8232803b 0x75c49286d1012e 0xec04481b48077 0x72c194403b83ae))))) (q (q (q (q (w 0x15e15881bf039e 0x9bc3f480b30241 0xd2401d823900ae 0x15f4264838f07aa) (w 0x5bc07681390bf2 0x1e0028007003a 0x137434384f305f5 0x1409485fb0a36)) (q (w 0x21200ec0070776 0x1b0a02bc4c904c6 0x17e413083d501fe 0x142f880570bba) (w 0x161a02bc01d000e 0x14bc43c83bf0166 0x69432a405b87aa 0x1fa431c85490502))) (q (q (w 0x8fc02d8097013e 0x213c184857d0076 0x10b201dc1d707aa 0x1f9c43c833d0f0e) (w 0xf54427803b013a 0x6742ef403b83ae 0x2cc12387a900d2 0x7ac31f82410b6e)) (q (w 0x249201dc03b0bd2 0x143c18281f90472 0xb2416982cd0452 0x25407a875905d2) (w 0x1adc1ff80ff0122 0x17741ea83490d86 0xa5c27f803b0bf2 0x7402b83bb071e)))) (q (q (q (w 0x5aa003c005000e 0x76365863f03ae 0x17d400280a1000d 0x44007866a800b) (w 0x153a003c0170eb2 0x3e1e783d709ce 0x6ca008c1390d39 0x10f2002c5f5000a)) (q (w 0xe5c44382e90606 0x3da00bc2cf0692 0x714472403b8e42 0x1f9437386d104e2) (w 0x4b435082af03ae 0xad40e5855080af 0x22cc3ea405b8282 0x6dc35840698fd6))) (q (q (w 0x492037c1790522 0x84c33c877d02c6 0xa02037c4b500de 0x7c3ea407182d2) (w 0xf543a2852e80e7 0x1e8c38d88d480eb 0x13b40c584e880f3 0x1fe406852480f7)) (q (w 0x13241f9880706d9 0x113a044c3af06d2 0x24418786d10472 0x12fc1fb88010706) (w 0x23606384428117 0x22c2df83a50112 0x141d783690992 0x1fc002408989ba)))))) (q (q (q (q (q (w 0x8c04683a480ff 0x22e00283690992 0x17ec3698091006d 0xebc04585bf0112) (w 0x17c403f85f3000a 0xcc4014815c806f 0x16fc17d83f3100e 0x19dc05e830d0372)) (q (w 0x4a403f80370a2a 0x141d783690992 0x9bc04980dc8053 0x11bc063877d01ee) (w 0xc1c16484890f42 0x1044029804f089a 0xde264800506d2 0x16ac1f585bb1289))) (q (q (w 0xdc43383df040e 0x1f541ff8037877a 0x17841a486e1025a 0x141ba860f0c12) (w 0x16203fc4dd09ca 0x1f54370843f017e 0x211c2ee80070692 0x16626484dd09ca)) (q (w 0x75c3db80310fe1 0x1642fc4031825a 0x166014807f0be6 0x934226845310e9) (w 0x1174103848910ce 0xa9411c81c108c6 0xef405f82a30ee2 0xdd43ea84330796)))) (q (q (q (w 0x1425f84dd09ca 0x164264801f0692 0x17e401485250be2 0xa42ee40598be6) (w 0x1654166887e8053 0x23fc18386590e02 0x9bc289846f0912 0x1fe1ff83bd09fe)) (q (w 0x104c11e82ed07bd 0x7042d485b10ae6 0x1f944688771066e 0x141ba84ff0eca) (w 0x1fc09687d5077a 0x1f541ff84110be2 0xe3c1ba86e10692 0x16400283690992))) (q (q (w 0x17cc2fc8029025a 0x16635585dc8053 0xebc087407f800a 0x1fe03f80288113) (w 0x39411880b70215 0x1324002863d075e 0x1fc1ff8073011b 0xa404685e90052)) (q (w 0x1adc1a4803680e7 0x4b400283750faa 0xa40c684dd09ca 0xb34116403780e6) (w 0x1fac21d87010126 0xef420885fb0486 0x13fc3ea86b70692 0x141b484c906ea))))) (q (q (q (q (w 0x169a03fc12d071e 0x131c08c87390ce6 0x1494002807f03c2 0xa60398029006e) (w 0x4b401bc3ff0fa9 0x17e4039802900ff 0x8ec01840298be6 0xc609686a10da2)) (q (w 0x1ce02480450755 0x1f1405583930015 0xeb41b486bd0bc2 0x1284267824e811b) (w 0x2341c6826f0efa 0x31c1d683690486 0x13240ff83310d22 0xcc41ad85fb000a))) (q (q (w 0x164264800503fe 0xb141c44059800a 0x18241c6826f0efa 0x18f43e280ab0016) (w 0x31c35e80590bc6 0xda409983310d22 0x132400281ff075a 0x2c411c848280b3)) (q (w 0x1c2c06782c50016 0x19cc26383870796 0xb941b483ad0d7a 0x19cc263870b0572) (w 0x141b483ad0d7a 0xb241ad80590bf6 0xeb409981ff0662 0x141b484c90052)))) (q (q (q (w 0x9e4031801080b3 0x9040074063875e 0xda4031408d8da2 0x16602c85dd000a) (w 0x87c38c8165058d 0x1c5c060838880c7 0xae425a8217008e 0xb2419886d50efa)) (q (w 0xa1c3e540478992 0x35a04ac1cf0396 0x12616d8049007e 0xeac039803d01ad) (w 0xbd40a240738092 0x35c0df81d3114a 0xeac0228041007a 0x141b484c905b2))) (q (q (w 0x11628e81ae8083 0x784131875502b1 0x93c12185ea812f 0x1df425084cf0dfe) (w 0x17c41c686ed04de 0x17ec34880c709fe 0x13240ff833106b6 0xa41d683690266)) (q (w 0xfbc37b409f800a 0x1a4404f8717075a 0xa427a8029000a 0x1be42e6409f800a) (w 0xd2417480550ef2 0xb6c01f82c90bf2 0x1a9c3ef403f8086 0xd2403881610d4a))))))) (q (q (q (q (q (q (w 0x10e37681a103ae 0xe3414b84ff0bf2 0xfc1d580c70be2 0x141b4809f012a) (w 0x17ea01fc0590992 0xfe04f803f0d0e 0x3c43a8808d0d6d 0x1f5c174848f01e6)) (q (w 0xcd41d585910592 0xda41ba84c9018e 0x1c60038349000a 0x13fc03880430719) (w 0x17e404f8059052e 0x1daa01fc03f0be2 0xeb428e80230116 0x27c00284ff007e))) (q (q (w 0x15fc03080628047 0xd243c187790b9a 0x25412a80c70bf2 0x16407684c90012) (w 0x8c3ba825f0516 0x19c09e4009813e 0x1e0c2e681d300c2 0x21241d5800b018e)) (q (w 0x141b484c9008e 0x27c12f828b00b2 0x85a004c0090046 0x17e201fc4c900de) (w 0xfc073806d0012 0x14011828b04be 0x2604f805901da 0x25402480730c75)))) (q (q (q (w 0x8e00283690992 0xcc412d82870ef9 0x53c1d581f50ce2 0x10400580eb018a) (w 0xda426485b30046 0x24022805901da 0x1142fc8005013e 0x8e002809f0012)) (q (w 0x131c01184c9012d 0x2604f8009000a 0x10ca011c8ad0261 0x2424380403f87d2) (w 0x10e2a285968083 0x14014851b0205 0x1e2a022c0090836 0x1142fd40478f9e))) (q (q (w 0x143418046808b 0x11e0048421083e 0x1b441208247001d 0xd2421680470122) (w 0x241ff85f1008a 0x3e004841b0bf2 0xa6004841b0051 0x8bc38c81650edd)) (q (w 0x1772022c06b0aae 0x14014828b0112 0x1fc2f94029801e 0x22023c0090052) (w 0x2bc0224037806e 0x49c09585cd0d06 0x11c12f828b006e 0x108420f82fb000a))))) (q (q (q (q (w 0x17e4014800f0012 0x2002007c0090836 0x131c1b483af017a 0xbec00785dd0053) (w 0x140048421083e 0x30c341880e806f 0x49c09585b30b9a 0xbec1ff80370faa)) (q (w 0x140048421083e 0x2420d85f9001e 0x3e23888908013 0x212201bc0090bf9) (w 0x12c2b082e90592 0xf541de800e808b 0xd2421987d507a6 0x17d401b87d50812))) (q (q (w 0x11e0728104801f 0x1b42024c2770241 0x193202cc66b0cce 0x1a6a031c52d0106) (w 0x24f2033c091005a 0x1ae21385f101ca 0x19402f8699008d 0x1b613b811e80bf)) (q (w 0x3a410b81e90019 0x1b4035400d899a 0x244016406b871e 0x194072804700be) (w 0xe3c02485cd0be2 0x1ac3b6812f024e 0x3c01b8423003e 0x11e40bf8288803f)))) (q (q (q (w 0x142426c85f3035a 0x394006826f0a0e 0xf4c1e681270be2 0x1232006c00f084e) (w 0x7c006402d8ec6 0x61c125400d806e 0x160c09b86d10cd6 0x123438385fa8093)) (q (w 0x17cc0d6847704de 0x54c0248359024e 0x3421583d5084e 0x360078037003e) (w 0x10a42f88045008d 0x19c382812707fe 0x1d62022c0370eda 0x61441f80770576))) (q (q (w 0x9ec13e88ff091a 0x10a420181210a02 0x114382876d071e 0x7c007800d006e) (w 0x1404016400d8bba 0x250c27e401f84de 0x5a437281ee805b 0xd642c6866d04fe)) (q (w 0xb41e983cd013a 0x1e040c284770f02 0x61c3f3402d805a 0x10ac213802c808b) (w 0x34096812b0bfa 0x9ca016c009001e 0xb43b686c5008a 0x3404e80090bfa)))))) (q (q (q (q (q (w 0xbac15f801c805b 0x10ac1ea875d01e6 0x1b2c31f81d7025a 0x1974133837e803b) (w 0x1b2c2db8187003a 0x274007802d0c7e 0x1b6a006c5f5001a 0x1b3c284400f88e2)) (q (w 0x8742c0401d8a06 0x9dc1af815a805b 0x18641ea861a808b 0x1892024c615008f) (w 0xb4c3ed405f8c62 0x641604065859a 0x6404c81f08033 0x106427540198582))) (q (q (w 0xb342074067882a 0x8fc123857280d7 0xdcc2b0801080db 0x162a008c0a701be) (w 0x38c3fe406f847e 0xd041fd40718016 0xa12039c4030f4a 0x1bc36840778a42)) (q (w 0xfec20184090f7a 0x1f1c26888a90692 0x1ddc2c987d680df 0xfec20187a700ca) (w 0x1be03787c70692 0x1eea03fc4251101 0xd24007847111fe 0x24c35280150dd6)))) (q (q (q (w 0x1602044c1d703de 0x1bc1a4800f02d2 0x2241ba81d70dd6 0x1bc00685f680df) (w 0x674452406f85ae 0x1bc2fe4089834a 0x14cc2ff805680df 0x4b404c8093087e)) (q (w 0x75c03780310f6e 0x1eec0c485da8063 0x1a940f780150126 0x1bac02c405783ae) (w 0x16623886db03ae 0x139c39a80ff0031 0x1f1c3bf8135120a 0x15c01d805909a2))) (q (q (w 0x15dc2af85730b26 0x75c37584710db6 0x75c37585730532 0x6623886db0caa) (w 0xeea01dc1830df9 0x148c31684cf10d2 0xa5c46e892f008a 0x15c11c803b0032)) (q (w 0x1bac16b86db0c4e 0x75c018862f08e2 0x15e0a486a48063 0x15a02cc0730f8d) (w 0x15cc2b380070b02 0x15e36d834911fe 0x16402b80631035 0x15cc2bb85790ace))))) (q (q (q (q (w 0x22447f86550db6 0x17b41a4800708e2 0xc60eb80310bd2 0x3e4174803301b5) (w 0x76c3728337080e 0xce2a5834903de 0x1d6409581c91299 0xcc049833711da)) (q (w 0x15ec34781ad0b36 0x15dc2bc85310506 0x13c17440338ae6 0x207c019405785a6) (w 0x15c23888ff1076 0xa0c40a40338692 0x23fc019821d0b02 0xce1a484711076))) (q (q (w 0x1f5438683070cc1 0xcc09684710dc2 0x17742fc80310bfa 0xce00485f68063) (w 0xb3c1cb844d007d 0xdd42fb86b70692 0xfe0188009000a 0x15bc314856d0c2d)) (q (w 0x24002803f025a 0x3cc388403f8062 0x1004128801700d2 0xb3c1a4884305d2) (w 0xc4004803f0bee 0xc06d8804802f 0x5e00b85f88007 0x1772018c55d0269)))) (q (q (q (w 0xf3c3664017802e 0xba400987ec807f 0x1bec41e865a8027 0x16540d384850af2) (w 0x1c243c881730d2e 0x1bfc121834f0f82 0x76c031405989a2 0x15cc2c08567066e)) (q (w 0x10ec0278053043a 0x13e23880fd01ee 0x14e048874d0bf5 0x14c21d4063809e) (w 0x14e23880630076 0xcfc1a287ef0d01 0x18e41d882f07e2 0x27421d803b009d))) (q (q (w 0x108c03180530bea 0xe440f9404f88e2 0x19c0dd40538ea2 0x2443a685d907de) (w 0xec19d834d00a6 0x19e1d6847111fe 0x13e00b804f0bed 0x1412034c1230c45)) (q (w 0x7bc24a81d90506 0xb62388019005a 0x24bc3ab84d700d5 0x115a035c47104ee) (w 0x191a01cc4550072 0x126424881ef0536 0x15dc2d0806b0072 0xb400ec8ef003a)))))))) (q (q (q (q (q (q (q (w 0xb6211806308e2 0x2742fd874d0be9 0x14a016c02d0122 0xb401d80670ff6) (w 0x11c400e402d88e2 0x14cc16982e6803b 0x27404c809301ea 0x23bc2bb8595003a)) (q (w 0xb42fb401d88e2 0xb62fe804f002e 0xa0c41d82e30e39 0x3f421d82430032) (w 0x134437f88150482 0xc6411682e88073 0x24143e3860700ca 0x24c04e847109a2))) (q (q (w 0xb8c3b080fa8077 0xa0c41d871d05a6 0x6401d849d047e 0x27404c809300b2) (w 0x1bfc3e388150072 0xc0a4403989a2 0x156c2ac85650a8e 0x1264169813503e2)) (q (w 0x20ec48a871d069a 0x1bfc40a80190506 0xe120803909a2 0x134437f82050039) (w 0xb4c018401d8072 0xa0c41d871d069a 0x24c01d849d047e 0x7400c80030132)))) (q (q (q (w 0x1f1c26886ff0072 0xb421185fd102a 0x17f2001c033002e 0xb9a00cc003015a) (w 0x15bc002401d88a2 0x5a016c0030032 0x22b200cc0190142 0x117c2e784990fb2)) (q (w 0x1342d7881903de 0x22b2018c243059e 0x127436f84731082 0x1cac398870f0e22) (w 0x72019c2cf009a 0x8fc011401d81e2 0xd9423984751082 0x1c3c38880330936))) (q (q (w 0x8e167804d0e62 0xc621180310be5 0x8c01880990039 0x64167804d0846) (w 0x17740168003002e 0x15409580fc8007 0x6601b85f6802f 0x7630e80090c2d)) (q (w 0x2631380090c5d 0x8e36881870cd5 0xd40a882770fd1 0x9dc40e86d30d4a) (w 0xaf4416402d8486 0x23a41678301031e 0x21dc19086328063 0x51c24884930782))))) (q (q (q (q (w 0x1a94069884f05a2 0x91c0eb87290046 0x80c2a688168047 0x1b4c3a48015106e) (w 0x90c02681d70e52 0x1b7c226807e8067 0x134167872b0e62 0xe603f8852806b)) (q (w 0x13416786f503de 0x22bc01c88388077 0x20c02682cf02a2 0xb92027c0350076) (w 0x14e1a183d71296 0x156121804d011d 0x75c011871105a1 0x15ac3df4023859e))) (q (q (w 0x18e1b1808680b3 0xa032c0050bf9 0x842f940118022 0xa033c5f10006) (w 0x5440f7406b91c2 0x1be00180ed03da 0x1292039c1d701aa 0x7b400a800301da)) (q (w 0x184a00ac1d703de 0x1484159407780ee 0x5409c826f0472 0x101c27f84230c6e) (w 0x4e400840158006 0x69438e81aa8023 0x75c0af81a3033a 0x3b4011803280ff)))) (q (q (q (w 0x32c2fd85f30006 0x1cc01388168067 0x9e394800301da 0x75c300800710f9) (w 0x8c013806d052e 0xc07682cf00fe 0xcc06585fb06ea 0xe34137805a800f)) (q (w 0x50c1d9806b018e 0x1c2fc807d0006 0x1e2fb82010066 0xc0fd835700d5) (w 0xb9c02180a2804f 0x60418001005e 0x13c037803900b1 0xd4029803b0002))) (q (q (w 0x600180ed059e 0xbe2f9824306ea 0x17c4013c13b004d 0xbc2fc80030766) (w 0xbe06585fb000e 0xb1a019c0070be1 0xffc24b846f1052 0xb3c39587310e1e)) (q (w 0xaa01ac28b018e 0x79c39384a7058a 0x158400580350cf6 0x3840d8828b0156) (w 0x8e403b402b8006 0x4c3f58053024e 0xfc1a483970daa 0x1c1ba802b059e)))))) (q (q (q (q (q (w 0xcc01085f90196 0x32c2fd8003005e 0xb7415e40078bee 0x2009c85f0c12) (w 0x1c1ba80130486 0x4e01180308003 0x15400180ed0c12 0x32c2fd80070002)) (q (w 0x15a447485748003 0xb3c23d830108b2 0x5620380150cb6 0x19c00180ed0025) (w 0x1c1ba80150bf2 0x17ec00082970196 0xecc01340018196 0x1c38f85f90006))) (q (q (w 0x17dc06585fb0002 0xdc000c5f70e8e 0x3b401685f0800f 0xe3c00385f30006) (w 0x203400140078002 0x1e00380010bf6 0x4e003800d0001 0xc31083b10089)) (q (w 0x75c13b86eb01b2 0x4c003800301da 0x17cc2f88001071e 0x1e000838f0032) (w 0x4600080110005 0xc000800d075e 0xec42fc4013800e 0x40018011002b)))) (q (q (q (w 0x21ea003c0070026 0xebc03580bb00ba 0xc00380e5001a 0x8842b0400d8002) (w 0xc00380e5099a 0x342fc40118002 0x4434688ca8027 0x400180070026)) (q (w 0xc0068015001a 0xdac3e740018002 0x127c03840038986 0xebc05e80cf0372) (w 0x1e000817506d2 0x9dc32480c702b5 0xe2c2fd400d88e2 0x942f940118002))) (q (q (w 0x2c1e188208027 0x5d424f83e305f6 0x2f400383af0cee 0xa400080cf098a) (w 0x1443f640078002 0x221c3ad805305d2 0xfc1a482cf072e 0x17e411c85f706ea)) (q (w 0x7d400880070102 0x177400080bd019e 0x1e0c3c98016800f 0x9ec0c280010f2a) (w 0x2054238805704ee 0xdd426883490d46 0x5600385f90022 0xf2c1e780410e95))))) (q (q (q (q (w 0x4b437087d50fd6 0x43d740178002 0x1c0418980028043 0xf2c1e783b9070a) (w 0x1b8400b87d50fd6 0x30c010801d025a 0x33c07680150012 0xe0008011000e)) (q (w 0x1cbc2cd84450f1d 0x231405283670492 0xabc3f580fb073e 0x3443f1812d0fe2) (w 0x842f940098002 0x4406783750012 0x17e400080070006 0x6446e80108007))) (q (q (w 0x13d401086168013 0x400480cf0002 0x256c456807a8013 0x1c44420836508e6) (w 0x1cac2c48731083a 0x240688375059e 0x1c00880030846 0x30c3cb40038be2)) (q (w 0x17ea001c0030002 0x1e00080cf0a7e 0x139434b86950671 0x162c24887868013) (w 0x1dec27684ef0e0a 0x24312805f00f2 0x128c0fa81990472 0xc26280b50b0a)))) (q (q (q (w 0x33c003800109ca 0xc00240078002 0x17b2003c5dd000e 0x26000801d02de) (w 0x134435182271029 0xd2421185fb0092 0x33c29f80010006 0x14004800102de)) (q (w 0x262ee80070006 0xc0b7838f0a79 0x1c00485dd0002 0x143328624800f) (w 0x8941704009809a 0x14004860b0c26 0x4600185f48013 0x60c1ea800f0499))) (q (q (w 0xc741a0400f8002 0x10bc219840905fa 0xa8c3b980cd001e 0x9dc3548769041e) (w 0x17c40088019025a 0x2600380030012 0x7d4399809100e9 0x3e00084c5019e)) (q (w 0x1acc23081bd1029 0x1874023861b0d2e 0x400180050846 0x97400785fa800b) (w 0x2400880050002 0xc440ca80fc800b 0xeec0258061007a 0x3b4211816702e2))))))) (q (q (q (q (q (w 0x14e400080cf0006 0x1f34007c17d0396 0x12d425d81e503c6 0x7d40fb87990122) (w 0x13141e585ad0be6 0x5600080cf009a 0xdfc15c8157001d 0x24425d81e503c6)) (q (w 0x7d40fb87990e66 0x131400a85f31096 0x1400080cf009a 0x17c400480070022) (w 0x1e00081f4800b 0x782004c0010989 0x4357400f8002 0x5e00081bc802b))) (q (q (w 0x2d200cc001044d 0x412e401d8002 0x8e00080ce8043 0x6a012c00102dd) (w 0x41f1401b8002 0xa60008084804f 0x462015c0010f2d 0x4131402d8002)) (q (w 0xbe00285f88003 0xb34299833705e1 0xc62ef85770ae6 0x1eaa009c0130bf5) (w 0xec400640338006 0xc2f28069005e 0x25141bc400d805e 0xd1415d85b90912)))) (q (q (q (w 0xb340af866d0a62 0x1d5c132849309ae 0x1b6c13b860d0c8e 0xbc009803588e2) (w 0x74003400d801a 0x17cc01186950472 0x172c00f4007804a 0x194c13780210aae)) (q (w 0x237432d85e3102a 0x34002800708e2 0x237401a85f4800f 0x4c017400d8006) (w 0x12741ed4013801a 0x14c400b80190b4a 0x1b6c002877f08c2 0x11c426889050cb6))) (q (q (w 0x18a002c81504fa 0xc408980c903be 0x195404d83bf01fe 0x11840bb85530aee) (w 0x11c432d86db0efe 0x4c002881504fa 0x160198007001a 0x17c4002800300c9)) (q (w 0x3dc06380b88007 0x2440148239001e 0x16001801b0056 0x2400a80270015) (w 0xb42ee80030046 0x42f940078006 0x60018029099a 0xc2668005000d))))) (w 0xcc00080110366 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h20 h28 h44 h50 h58 h59 h64 h79 h92 h116 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u114 := (R (R (R Z3973 u15 15) u50 50) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u115 := (R u116 (R u114 (R u84 Z2677 84) 114) 116)
  have u120 := (R u116 (R u114 (R u84 Z2686 84) 114) 116)
  have u124 := (R u116 (R u114 (R u84 Z2688 84) 114) 116)
  have u100 := (R u116 (R u114 (R u84 Z2689 84) 114) 116)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u36 := (R (R (R Z3969 u15 15) u79 79) u100 100)
  have u51 := (R (R (R Z3974 u15 15) u79 79) u115 115)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have good : Claims4 f s2601229 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1341,Z2383,Z4035⟩,⟨Z405,(R Z1577 u15 15),(R (R (R Z2855 u115 115) u117 117) u120 120),Z405⟩,⟨Z600,(R u37 Z1908 37),Z3231,Z600⟩,⟨(R u21 Z1077 21),Z2152,Z3602,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1455 21),Z2425,Z4115⟩,⟨(R Z480 u14 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2931 121),(R Z480 u14 14)⟩,⟨(R u78 Z719 78),(R u37 Z1972 37),(R (R Z3311 u120 120) u124 124),(R u78 Z719 78)⟩,⟨(R u21 Z1140 21),Z2217,Z3668,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1511,Z2485,(R u65 Z125 65)⟩,⟨(R u78 Z503 78),(R (R Z1737 u33 33) u50 50),(R u121 Z2979 121),(R u78 Z503 78)⟩,⟨(R u78 Z819 78),(R u56 Z2019 56),Z3415,(R u78 Z819 78)⟩,⟨(R u56 Z1191 56),(R u37 Z2290 37),Z3823,(R u56 Z1191 56)⟩⟩,⟨⟨(R u84 Z179 84),(R u78 Z1540 78),(R u56 Z2768 56),(R u84 Z179 84)⟩,⟨Z546,(R u36 Z1822 36),(R u121 Z3143 121),Z546⟩,⟨(R u51 Z956 51),(R u57 Z2070 57),Z3475,(R u51 Z956 51)⟩,⟨(R u121 Z1265 121),Z2356,Z3924,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2390,Z4050⟩,⟨(R u65 Z434 65),Z1584,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R u65 Z434 65)⟩,⟨(R Z614 u92 92),(R u101 Z1934 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z614 u92 92)⟩,⟨(R u21 Z1083 21),Z2167,Z3610,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1462 21),Z2444,Z4131⟩,⟨Z488,Z1634,(R u121 Z2935 121),Z488⟩,⟨Z794,(R u101 Z1986 101),Z3318,Z794⟩,⟨(R u21 Z1144 21),Z2221,Z3745,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1521 u14 14),(R u114 Z2586 114),(R u65 Z130 65)⟩,⟨Z515,Z1765,(R u121 Z3037 121),Z515⟩,⟨(R (R (R Z906 u17 17) u20 20) u50 50),(R u56 (R u36 Z2028 36) 56),Z3424,(R (R (R Z906 u17 17) u20 20) u50 50)⟩,⟨(R Z1203 u20 20),Z2325,Z3871,(R Z1203 u20 20)⟩⟩,⟨⟨(R u78 Z287 78),Z1544,(R u114 Z2797 114),(R u78 Z287 78)⟩,⟨Z558,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),Z558⟩,⟨(R u84 Z970 84),(R u121 Z2093 121),Z3500,(R u84 Z970 84)⟩,⟨(R u121 Z1277 121),(R u78 Z2362 78),Z3931,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1384,(R Z2406 u15 15),Z4063⟩,⟨Z459,Z1597,(R u57 Z2923 57),Z459⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1938 101),Z3260,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1107 85),Z2181,Z3632,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1482 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4167⟩,⟨Z495,(R Z1653 u92 92),(R u121 Z2939 121),Z495⟩,⟨(R (R Z798 u14 14) u15 15),(R u101 Z1996 101),Z3323,(R (R Z798 u14 14) u15 15)⟩,⟨(R u85 Z1159 85),Z2256,Z3753,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z154 36),(R u78 Z1529 78),(R u51 Z2610 51),(R u36 Z154 36)⟩,⟨Z522,(R u36 Z1774 36),(R u57 Z3106 57),Z522⟩,⟨(R u114 (R u84 Z924 84) 114),Z2046,Z3441,(R u114 (R u84 Z924 84) 114)⟩,⟨(R u84 Z1220 84),Z2335,Z3902,(R u84 Z1220 84)⟩⟩,⟨⟨Z333,Z1554,(R u56 (R u51 Z2811 51) 56),Z333⟩,⟨Z567,(R u37 Z1879 37),Z3199,Z567⟩,⟨(R (R u84 Z1036 84) u92 92),(R u121 Z2106 121),Z3519,(R (R u84 Z1036 84) u92 92)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2369,(R (R Z3965 u15 15) u79 79),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1391 u92 92),Z2413,Z4070⟩,⟨Z473,Z1608,(R u57 Z2927 57),Z473⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1961 37),Z3293,(R (R Z670 u69 69) u79 79)⟩,⟨Z1129,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3661,Z1129⟩⟩,⟨⟨(R u1 Z104 1),Z1500,Z2478,(R u1 Z104 1)⟩,⟨Z499,Z1712,(R u121 Z2943 121),Z499⟩,⟨(R u78 Z815 78),Z2009,Z3328,(R u78 Z815 78)⟩,⟨(R u85 Z1169 85),(R (R Z2274 u100 100) u124 124),Z3810,(R u85 Z1169 85)⟩⟩,⟨⟨Z172,(R u78 Z1536 78),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179),Z172⟩,⟨(R Z534 u15 15),Z1809,(R u57 Z3118 57),(R Z534 u15 15)⟩,⟨(R u114 Z928 114),(R (R Z2062 u100 100) u120 120),Z3469,(R u114 Z928 114)⟩,⟨(R u57 Z1242 57),Z2346,Z3916,(R u57 Z1242 57)⟩⟩,⟨⟨Z400,Z1562,(R u56 Z2815 56),Z400⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1895 101),Z3208,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3525,(R u85 Z1060 85)⟩,⟨(R Z1337 u92 92),(R u78 Z2373 78),(R (R Z3972 u15 15) u79 79),(R Z1337 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1352,Z2385,Z4041⟩,⟨(R u1 Z408 1),(R Z1579 u15 15),(R u56 Z2862 56),(R u1 Z408 1)⟩,⟨Z609,(R u37 Z1910 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z609⟩,⟨(R u21 Z1078 21),Z2164,Z3604,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1456 21),Z2435,Z4122⟩,⟨(R Z481 u14 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2932 121),(R Z481 u14 14)⟩,⟨(R u78 Z720 78),(R u37 Z1974 37),(R (R Z3315 u120 120) u124 124),(R u78 Z720 78)⟩,⟨(R u21 Z1141 21),Z2218,Z3670,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1513,Z2486,(R u65 Z127 65)⟩,⟨(R u78 Z504 78),(R u114 Z1755 114),(R u121 (R u114 Z2980 114) 121),(R u78 Z504 78)⟩,⟨Z822,(R u36 Z2022 36),Z3417,Z822⟩,⟨(R u56 Z1192 56),(R u101 Z2304 101),Z3854,(R u56 Z1192 56)⟩⟩,⟨⟨(R u84 Z181 84),Z1541,(R u56 Z2769 56),(R u84 Z181 84)⟩,⟨Z547,(R u36 Z1825 36),(R u121 Z3144 121),Z547⟩,⟨(R (R Z957 u17 17) u20 20),(R u57 Z2074 57),Z3488,(R (R Z957 u17 17) u20 20)⟩,⟨(R u121 Z1268 121),Z2358,Z3925,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z4054⟩,⟨(R u65 Z443 65),Z1586,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R u65 Z443 65)⟩,⟨(R Z615 u92 92),(R u101 Z1935 101),Z3247,(R Z615 u92 92)⟩,⟨(R u21 Z1085 21),Z2168,Z3611,(R u21 Z1085 21)⟩⟩,⟨⟨Z87,(R Z1470 u157 157),Z2450,Z4132⟩,⟨Z489,Z1636,(R u121 Z2936 121),Z489⟩,⟨Z795,(R u101 Z1987 101),Z3319,Z795⟩,⟨(R Z1154 u151 151),Z2222,Z3746,(R Z1154 u151 151)⟩⟩,⟨⟨Z141,(R Z1524 u14 14),(R u114 Z2592 114),Z141⟩,⟨Z516,(R u36 Z1770 36),(R u121 Z3038 121),Z516⟩,⟨(R u84 Z920 84),(R u36 Z2029 36),Z3425,(R u84 Z920 84)⟩,⟨(R u84 Z1213 84),Z2329,Z3895,(R u84 Z1213 84)⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1545 78),Z2799,(R u78 Z288 78)⟩,⟨(R Z559 u79 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z559 u79 79)⟩,⟨(R u116 (R u84 Z1022 84) 116),(R u121 Z2096 121),Z3501,(R u116 (R u84 Z1022 84) 116)⟩,⟨Z1288,Z2366,Z3938,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1388 u92 92),(R Z2408 u15 15),Z4064⟩,⟨Z462,(R Z1600 u79 79),(R u57 Z2924 57),Z462⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1958,Z3261,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1111 85),Z2183,Z3635,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1487 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u1 Z92 1)⟩,⟨(R u78 Z496 78),(R Z1655 u92 92),(R u121 Z2940 121),(R u78 Z496 78)⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1997 101),Z3325,(R (R Z799 u14 14) u15 15)⟩,⟨(R u85 Z1166 85),Z2262,Z3755,(R u85 Z1166 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1530,(R u51 Z2613 51),(R u36 Z156 36)⟩,⟨Z528,(R u51 (R u36 Z1775 36) 51),(R u57 Z3111 57),Z528⟩,⟨(R u114 (R u84 Z925 84) 114),Z2052,Z3446,(R u114 (R u84 Z925 84) 114)⟩,⟨(R u84 Z1225 84),Z2340,Z3907,(R u84 Z1225 84)⟩⟩,⟨⟨Z336,Z1557,(R u56 (R u51 Z2812 51) 56),Z336⟩,⟨Z570,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3205,Z570⟩,⟨(R u21 Z1044 21),(R u121 Z2109 121),Z3521,(R u21 Z1044 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2370 78),(R (R Z3966 u15 15) u79 79),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1392 u92 92),Z2414,Z4077⟩,⟨Z474,Z1609,(R u57 Z2928 57),Z474⟩,⟨(R u78 Z702 78),(R u37 Z1969 37),Z3294,(R u78 Z702 78)⟩,⟨(R u21 Z1130 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3663,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1501,Z2482,(R u65 Z115 65)⟩,⟨Z500,(R u36 Z1723 36),(R u121 Z2944 121),Z500⟩,⟨(R u78 Z816 78),Z2011,Z3352,(R u78 Z816 78)⟩,⟨(R u85 Z1170 85),(R (R Z2275 u100 100) u124 124),Z3814,(R u85 Z1170 85)⟩⟩,⟨⟨(R u84 Z173 84),Z1537,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),(R u84 Z173 84)⟩,⟨(R Z538 u15 15),(R (R (R Z1814 u97 97) u100 100) u115 115),(R Z3129 u53 53),(R Z538 u15 15)⟩,⟨(R u114 Z929 114),(R (R Z2063 u100 100) u120 120),Z3470,(R u114 Z929 114)⟩,⟨(R u57 Z1245 57),(R Z2351 u14 14),Z3917,(R u57 Z1245 57)⟩⟩,⟨⟨Z401,Z1566,(R u51 Z2823 51),Z401⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3209,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1062 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3545,(R u85 Z1062 85)⟩,⟨(R Z1338 u92 92),(R u78 Z2374 78),(R (R Z3979 u15 15) u79 79),(R Z1338 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1358,Z2387,Z4048⟩,⟨(R u1 Z414 1),Z1580,(R u56 Z2863 56),(R u1 Z414 1)⟩,⟨(R Z612 u92 92),(R u37 Z1911 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z612 u92 92)⟩,⟨(R u21 Z1080 21),Z2165,Z3608,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1458 21),Z2437,Z4123⟩,⟨(R Z484 u14 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2933 121),(R Z484 u14 14)⟩,⟨(R u78 Z723 78),(R Z1983 u167 167),(R (R Z3316 u120 120) u124 124),(R u78 Z723 78)⟩,⟨(R u21 Z1142 21),Z2219,Z3742,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1515,Z2487,(R u65 Z128 65)⟩,⟨Z505,(R u114 Z1758 114),(R u121 (R u114 Z2981 114) 121),Z505⟩,⟨Z823,(R u56 (R u36 Z2023 36) 56),Z3420,Z823⟩,⟨(R u56 Z1197 56),(R u101 Z2311 101),Z3866,(R u56 Z1197 56)⟩⟩,⟨⟨(R u84 Z184 84),(R u78 Z1542 78),(R (R Z2778 u50 50) u53 53),(R u84 Z184 84)⟩,⟨Z548,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3158,Z548⟩,⟨(R u84 Z967 84),(R u57 Z2076 57),Z3489,(R u84 Z967 84)⟩,⟨(R u121 Z1271 121),(R u78 Z2359 78),Z3929,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2399,Z4055⟩,⟨(R u65 Z450 65),Z1588,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u65 Z450 65)⟩,⟨(R Z616 u92 92),(R u101 Z1936 101),Z3258,(R Z616 u92 92)⟩,⟨(R u85 Z1103 85),Z2169,Z3612,(R u85 Z1103 85)⟩⟩,⟨⟨Z88,(R u85 Z1475 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4139⟩,⟨(R u78 Z491 78),Z1642,(R u121 Z2937 121),(R u78 Z491 78)⟩,⟨Z796,(R u101 Z1988 101),Z3321,Z796⟩,⟨(R u85 Z1156 85),Z2250,Z3749,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 Z148 36),(R Z1525 u14 14),(R u51 Z2606 51),(R u36 Z148 36)⟩,⟨Z520,(R u51 (R u36 Z1771 36) 51),(R u121 Z3041 121),Z520⟩,⟨(R u114 (R u84 Z922 84) 114),(R u56 (R u36 Z2030 36) 56),Z3427,(R u114 (R u84 Z922 84) 114)⟩,⟨(R u84 Z1214 84),Z2330,(R (R Z3897 u15 15) u79 79),(R u84 Z1214 84)⟩⟩,⟨⟨(R u78 Z291 78),(R u78 Z1546 78),(R (R Z2803 u117 117) u120 120),(R u78 Z291 78)⟩,⟨Z565,(R u37 Z1873 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z565⟩,⟨(R u116 (R u84 Z1025 84) 116),(R u121 Z2100 121),Z3503,(R u116 (R u84 Z1025 84) 116)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2367,Z3939,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1389 u92 92),Z2409,Z4068⟩,⟨Z463,(R Z1603 u79 79),(R u57 Z2925 57),Z463⟩,⟨(R u78 Z651 78),(R u37 Z1959 37),Z3262,(R u78 Z651 78)⟩,⟨(R u85 Z1112 85),Z2188,Z3639,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1488 85),Z2467,(R u1 Z102 1)⟩,⟨(R u78 Z497 78),(R Z1657 u92 92),(R u121 Z2941 121),(R u78 Z497 78)⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1998 101),Z3326,(R (R Z801 u14 14) u15 15)⟩,⟨(R u85 Z1167 85),(R (R Z2270 u100 100) u124 124),Z3756,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u78 Z1532 78),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179),(R u36 Z159 36)⟩,⟨Z532,(R u51 Z1782 51),(R u57 Z3112 57),Z532⟩,⟨Z926,(R (R Z2058 u100 100) u120 120),Z3447,Z926⟩,⟨Z1235,Z2341,Z3908,Z1235⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1558,(R u56 (R u51 Z2813 51) 56),(R (R Z352 u69 69) u79 79)⟩,⟨Z576,(R u101 Z1889 101),Z3206,Z576⟩,⟨(R u21 Z1046 21),Z2117,Z3522,(R u21 Z1046 21)⟩,⟨(R Z1335 u92 92),(R u78 Z2371 78),(R (R Z3970 u15 15) u79 79),(R Z1335 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1449 21),Z2416,Z4078⟩,⟨Z475,Z1614,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z475⟩,⟨(R u78 Z714 78),(R u37 Z1970 37),Z3300,(R u78 Z714 78)⟩,⟨(R u21 Z1131 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3665,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1504,Z2483,(R u65 Z116 65)⟩,⟨Z501,(R u36 Z1725 36),(R u121 (R u114 Z2977 114) 121),Z501⟩,⟨(R u78 Z817 78),(R u36 Z2016 36),Z3412,(R u78 Z817 78)⟩,⟨(R u85 Z1171 85),(R u37 Z2278 37),Z3816,(R u85 Z1171 85)⟩⟩,⟨⟨(R u84 Z175 84),(R u78 Z1538 78),Z2753,(R u84 Z175 84)⟩,⟨Z541,(R (R (R Z1815 u97 97) u100 100) u115 115),(R u121 Z3132 121),Z541⟩,⟨Z936,Z2064,Z3471,Z936⟩,⟨(R u57 Z1248 57),(R Z2353 u14 14),(R (R Z3919 u15 15) u79 79),(R u57 Z1248 57)⟩⟩,⟨⟨Z403,Z1571,(R u51 Z2824 51),Z403⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1906 37),Z3210,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3546,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1339,(R u78 Z2375 78),(R (R Z3980 u15 15) u79 79),Z1339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2388,Z4049⟩,⟨(R Z429 u137 137),Z1583,(R u56 Z2875 56),(R Z429 u137 137)⟩,⟨Z613,(R u37 Z1913 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z613⟩,⟨(R u21 Z1081 21),Z2166,Z3609,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1461 21),Z2439,Z4124⟩,⟨(R u78 Z486 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2934 121),(R u78 Z486 78)⟩,⟨Z777,(R u101 Z1985 101),Z3317,Z777⟩,⟨(R u21 Z1143 21),Z2220,Z3743,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1518,Z2488,(R u65 Z129 65)⟩,⟨Z512,(R (R Z1760 u97 97) u100 100),(R u121 Z2982 121),Z512⟩,⟨Z900,(R u56 Z2025 56),Z3422,Z900⟩,⟨(R u56 Z1202 56),(R u101 Z2317 101),Z3868,(R u56 Z1202 56)⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z1543 78),(R u114 Z2796 114),(R u78 Z284 78)⟩,⟨Z554,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3178,Z554⟩,⟨(R u84 Z968 84),(R u57 Z2080 57),Z3491,(R u84 Z968 84)⟩,⟨(R u121 Z1274 121),Z2361,Z3930,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1381,(R Z2404 u15 15),Z4056⟩,⟨Z455,Z1592,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z455⟩,⟨(R Z617 u92 92),(R u101 Z1937 101),Z3259,(R Z617 u92 92)⟩,⟨(R u85 Z1104 85),Z2170,Z3613,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1481 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4140⟩,⟨(R u78 Z492 78),Z1647,(R u121 Z2938 121),(R u78 Z492 78)⟩,⟨Z797,(R u101 Z1995 101),Z3322,Z797⟩,⟨(R u85 Z1157 85),Z2253,Z3752,(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1527,(R u51 Z2607 51),(R u36 Z150 36)⟩,⟨Z521,(R u51 (R u36 Z1773 36) 51),Z3105,Z521⟩,⟨(R u84 Z923 84),(R u56 Z2031 56),Z3428,(R u84 Z923 84)⟩,⟨(R u84 Z1219 84),Z2332,Z3901,(R u84 Z1219 84)⟩⟩,⟨⟨Z332,Z1553,Z2806,Z332⟩,⟨Z566,(R u37 Z1875 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z566⟩,⟨(R u116 (R u84 Z1031 84) 116),(R u121 Z2102 121),Z3517,(R u116 (R u84 Z1031 84) 116)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2368 78),(R (R Z3964 u15 15) u79 79),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1390 u92 92),Z2411,Z4069⟩,⟨Z469,Z1606,(R u57 Z2926 57),Z469⟩,⟨(R u78 Z654 78),(R u37 Z1960 37),Z3263,(R u78 Z654 78)⟩,⟨Z1128,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3641,Z1128⟩⟩,⟨⟨(R u1 Z103 1),Z1496,Z2474,(R u1 Z103 1)⟩,⟨(R u78 Z498 78),(R Z1658 u92 92),(R u121 Z2942 121),(R u78 Z498 78)⟩,⟨(R u78 Z814 78),(R u101 Z2000 101),Z3327,(R u78 Z814 78)⟩,⟨(R u85 Z1168 85),(R (R Z2273 u100 100) u124 124),Z3757,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z162 u20 20),Z1533,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179),(R Z162 u20 20)⟩,⟨(R Z533 u15 15),(R u51 Z1785 51),(R u57 Z3117 57),(R Z533 u15 15)⟩,⟨(R u114 Z927 114),(R (R Z2060 u100 100) u120 120),Z3449,(R u114 Z927 114)⟩,⟨(R u57 Z1239 57),Z2343,Z3909,(R u57 Z1239 57)⟩⟩,⟨⟨Z370,Z1560,(R u56 Z2814 56),Z370⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1891 101),Z3207,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2135,Z3524,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1336 u92 92),Z2372,(R (R Z3971 u15 15) u79 79),(R Z1336 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1452 21),Z2420,Z4114⟩,⟨Z479,Z1620,(R u121 Z2930 121),Z479⟩,⟨(R u78 Z718 78),(R u37 Z1971 37),Z3306,(R u78 Z718 78)⟩,⟨(R u21 Z1133 21),Z2205,Z3666,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1507,Z2484,(R u65 Z118 65)⟩,⟨(R u78 Z502 78),(R u36 Z1727 36),(R u121 Z2978 121),(R u78 Z502 78)⟩,⟨(R u78 Z818 78),(R u56 (R u36 Z2017 36) 56),Z3413,(R u78 Z818 78)⟩,⟨Z1182,(R u37 Z2287 37),Z3817,Z1182⟩⟩,⟨⟨Z178,Z1539,(R u56 Z2767 56),Z178⟩,⟨Z542,(R u36 Z1819 36),(R u121 Z3137 121),Z542⟩,⟨(R u51 Z954 51),(R u57 Z2067 57),Z3473,(R u51 Z954 51)⟩,⟨(R u57 Z1251 57),(R Z2354 u14 14),Z3923,(R u57 Z1251 57)⟩⟩,⟨⟨Z404,(R Z1574 u15 15),Z2852,Z404⟩,⟨Z596,(R u37 Z1907 37),Z3211,Z596⟩,⟨Z1076,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3598,Z1076⟩,⟨(R Z1340 u92 92),Z2382,Z4034,(R Z1340 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
