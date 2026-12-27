import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2722803 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (lf 1008911880453062800) (lf 125358017388676) (lf 1044961022799544484)) (node (node (lf 95118293082253) (lf 3506535) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 7449862223) (lf 69826572574767)) (node (node (lf 6641530511650192507012) (lf 117658213859356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 29140480991253) (lf 1540282755446358038) (lf 17114783927)) (node (node (lf 119859250946194) (lf 139653412798566) (lf 119859250946194) (lf 119859250946194)) (lf 35738356211759) (lf 1826911) (lf 3227907))) (node (node (node (lf 13221568645) (lf 3375433) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 126458200121478) (lf 131407143526599)) (node (node (lf 7674638256168252833928) (lf 3359091) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 62128917192783) (lf 1080995317645164718)) (node (node (lf 47832446984211) (lf 139650057355316) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036711958) (lf 136903762043093) (lf 140754200363224)) (node (lf 8117414157133615939724) (lf 140200686117047) (lf 8523604047) (lf 3326223))) (node (node (node (lf 4765048839) (lf 3391829) (lf 4765048839) (lf 4765048839)) (lf 11879620745) (lf 181425459019852) (lf 8121032807)) (node (node (lf 29139004465171) (lf 3383707) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446929) (lf 1728595) (lf 141303419347121)) (node (node (lf 963870385950048390) (lf 131954281152576) (lf 963870385950048390) (lf 963870385950048390)) (lf 8254890043) (lf 8255152219) (lf 14093884496544365527102)) (node (lf 1318945) (lf 1441187619047604256) (lf 12986944728738600452128) (lf 3522847))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 13745036271621) (lf 13745036271621)) (lf 12483674284) (lf 15906513101) (lf 1941613)) (node (node (lf 86321931657363) (lf 85772107743256) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 1531274456545771588) (lf 2023651)) (node (node (lf 720660063086346376) (lf 136353804124246) (lf 720660063086346376) (lf 720660063086346376)) (lf 11658630518499585654812) (lf 53332555767837) (lf 141304358969569)) (node (lf 35736342700049) (lf 1613893) (lf 9445746396616225063072) (lf 3326251)))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 1204359) (lf 1204359)) (lf 1315079681447600132) (lf 6912925767) (lf 61029942616135)) (node (node (lf 918828892453732493) (lf 3309933) (lf 918828892453732493) (lf 918828892453732493)) (lf 1433647) (lf 14966989007) (lf 13503584177088541343790)) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 119311441748167) (lf 9372063017957162926262)) (node (node (lf 51129505521685) (lf 2031736) (lf 51129505521685) (lf 51129505521685)) (lf 69823350956079) (lf 53332690001999) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3490121) (lf 11074183301) (lf 11074183301)) (lf 12282355879) (lf 7047094343) (lf 9076870068535266394310)) (node (node (lf 82814444134824463330082835) (lf 3408249) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226791) (lf 7584096337) (lf 62129856946257)) (node (node (lf 47832446984199) (lf 123157516910646) (lf 47832446984199) (lf 47832446984199)) (lf 100617327796375) (lf 136903762043033) (lf 8255135803)) (node (lf 4228128795) (lf 864796144299327662) (lf 140202833862871) (lf 3277077))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (lf 127555161342116) (lf 14631420108) (lf 8121098345)) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (lf 11879702673) (lf 6107619411) (lf 8892402629997261095088)) (node (node (lf 10330320810210796666888) (lf 117661971955796) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685107355) (lf 104576584825608357357961242) (lf 141304358887647)) (node (lf 6509830173) (lf 141300197744817) (lf 123710025179297) (lf 3309861))) (node (node (node (lf 84122371432583) (lf 3514795) (lf 84122371432583) (lf 84122371432583)) (lf 3288702989) (lf 13758931085) (lf 1639370194458083372)) (node (node (lf 117108525670547) (lf 116558433779736) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 119311307530389) (lf 2056403)) (node (node (lf 972865490711134344) (lf 126458870415456) (lf 972865490711134344) (lf 972865490711134344)) (lf 103916399665309) (lf 12839366271999406604316) (lf 141304358772929)) (node (lf 88521223381137) (lf 5704818693) (lf 15504023779) (lf 3211569)))) (node (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (lf 15369347237) (lf 56630687883271) (lf 61029808136231)) (node (node (lf 95667176464518) (lf 3285391) (lf 95667176464518) (lf 95667176464518)) (lf 7449485359) (lf 16040714439) (lf 132507192058031)) (node (node (lf 1677910023) (lf 100067638165556) (lf 1677910023) (lf 1677910023)) (lf 103366241173668) (lf 122609976533143) (lf 3080313)) (node (lf 85837127663781805736230924) (lf 8523341883) (lf 6510338127) (lf 3482023))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (lf 15503646887) (lf 5436383241) (lf 9076870068535266164902)) (node (node (lf 10403111059) (lf 3506553) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 132506252353743) (lf 13577312605488510992432)) (node (node (lf 118207768879239) (lf 136351656640566) (lf 118207768879239) (lf 118207768879239)) (lf 1107989974220161174) (lf 136904298930329) (lf 16846119099)) (node (lf 6375858209) (lf 1144019321196298414) (lf 1008928926708973774) (lf 3473689))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (lf 127555161325704) (lf 7315529805) (lf 136905372803303)) (node (node (lf 46732801155093) (lf 105562780467216) (lf 46732801155093) (lf 46732801155093)) (lf 12953460909) (lf 14698586323) (lf 1007715)) (node (node (lf 1261025489527668744) (lf 131955623329876) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1548349) (lf 16846151899) (lf 140203773386943)) (node (lf 4362346513) (lf 141300197728417) (lf 141302345474209) (lf 3227943))) (node (node (node (lf 9731907717) (lf 3375461) (lf 9731907717) (lf 9731907717)) (lf 7315365933) (lf 1695823) (lf 130307497500845)) (node (node (lf 117108525703317) (lf 131951596797976) (lf 117108525703317) (lf 117108525703317)) (lf 12282405043) (lf 990910679573217476) (lf 1728691)) (node (node (lf 3959660571) (lf 126459138850916) (lf 3959660571) (lf 3959660571)) (lf 103915996946589) (lf 123709890977949) (lf 141303419248833)) (node (lf 123705863938193) (lf 55531042021381) (lf 13134568226422340206660) (lf 3391797)))) (node (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 127008023044231) (lf 13208364209916567142438)) (node (node (lf 7674566190327676371080) (lf 3408241) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228243471) (lf 8781650092566125265038) (lf 140203773452495)) (node (node (lf 47830433718279) (lf 125356405981236) (lf 47830433718279) (lf 47830433718279)) (lf 103366241058964) (lf 9076770979996205891734) (lf 1153058410315186392)) (node (lf 103914386137229) (lf 8523341871) (lf 8523604059) (lf 3457287))) (node (node (node (lf 4764803079) (lf 3490125) (lf 4764803079) (lf 4764803079)) (lf 1035927981531652230) (lf 1477237857080344584) (lf 66527500755045)) (node (node (lf 1220629) (lf 3309947) (lf 1220629) (lf 1220629)) (lf 35737416622097) (lf 1080987069898670284) (lf 141303419363565)) (node (node (lf 819738705199775878) (lf 117660629778496) (lf 819738705199775878) (lf 819738705199775878)) (lf 1531963) (lf 1117015867454570648) (lf 1720444884832075870)) (node (lf 10551960982613844508694) (lf 11806208975238779502624) (lf 53332555735073) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3244381) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 163831125229612) (lf 7315496973) (lf 16175145189)) (node (node (lf 46732801122309) (lf 126453501706256) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607917) (lf 14698569875) (lf 811059)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 35738221977645) (lf 53332555817045) (lf 9445881521099197104318)) (node (lf 35736342732825) (lf 1153027620231151776) (lf 8302034753247350751392) (lf 3195179))) (node (node (node (lf 9887797121270329483268) (lf 3359079) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906250925) (lf 5436465167) (lf 69826572574823)) (node (node (lf 99516339626117) (lf 98966515908636) (lf 99516339626117) (lf 99516339626117)) (lf 12282388627) (lf 990910679573102740) (lf 16712130775)) (node (node (lf 120407060603027) (lf 139653278580836) (lf 120407060603027) (lf 120407060603027)) (lf 1564735) (lf 123709890863261) (lf 1157561459784024256)) (node (lf 123708011454617) (lf 125907840311429) (lf 128108474179749) (lf 3408183))))) (node (node (node (node (node (lf 141838207991812) (lf 3359035) (lf 141838207991812) (lf 141838207991812)) (lf 1351717) (lf 1630279) (lf 1062975421309026468)) (node (node (lf 112710479126669) (lf 3539303) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 7449731087) (lf 69826438291535)) (node (node (lf 7822122132367603810436) (lf 123155772080156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538661720085) (lf 1540278906820018198) (lf 16577781975)) (node (node (lf 1286173) (lf 136355548954736) (lf 1286173) (lf 1286173)) (lf 4362592311) (lf 53332690034775) (lf 3252619))) (node (node (node (lf 10000375941) (lf 3408201) (lf 10000375941) (lf 10000375941)) (lf 56628540137479) (lf 5436399685) (lf 131407143526567)) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 6510223437) (lf 1144046262788145326)) (node (node (lf 3691175943) (lf 105565330604086) (lf 3691175943) (lf 3691175943)) (lf 1396146124410372118) (lf 119311441764505) (lf 2056315)) (node (lf 8117414155484147122316) (lf 140200686117039) (lf 123710025195735) (lf 3358995))) (node (node (node (lf 79187223900077411688054791) (lf 3473749) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15637815461) (lf 1695949) (lf 66528037642341)) (node (node (lf 46731190509587) (lf 3408255) (lf 46731190509587) (lf 46731190509587)) (lf 11215908654132681342992) (lf 5839167571) (lf 141303419314385)) (node (node (lf 1253401) (lf 136352327729216) (lf 1253401) (lf 1253401)) (lf 94905178124558541550665754) (lf 6241869851) (lf 141304358985967)) (node (lf 2214830105) (lf 1441187618913386528) (lf 1585320401457250336) (lf 3178789))) (node (node (node (lf 1677795333) (lf 3440993) (lf 1677795333) (lf 1677795333)) (lf 1417261) (lf 14027432077) (lf 62129722662989)) (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497320592) (lf 1531274456545771540) (lf 2023635)) (node (node (lf 7969714099905612644488) (lf 1753174) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11658617006051033448476) (lf 53332555702301) (lf 141304358969537)) (node (lf 53328528744465) (lf 5704884293) (lf 1859683) (lf 3440943)))) (node (node (node (node (lf 9798992004) (lf 3326269) (lf 9798992004) (lf 9798992004)) (lf 1315106069726666756) (lf 5839052807) (lf 57731273252903)) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (lf 3288719399) (lf 16040730831) (lf 13503584176538181550126)) (node (node (lf 1677910035) (lf 136349911810076) (lf 1677910035) (lf 1677910035)) (lf 1387141674136010772) (lf 122610110881991) (lf 2039929)) (node (node (lf 51131384602653) (lf 139654620758136) (lf 51131384602653) (lf 51131384602653)) (lf 8523358271) (lf 69825498701911) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3539273) (lf 13221666949) (lf 13221666949)) (lf 11745419399) (lf 5436399625) (lf 9076870068535266394278)) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (lf 11745419407) (lf 6510223377) (lf 62129856716849)) (node (node (lf 100615582834835) (lf 125356540198966) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 136904298930389) (lf 1702429936633724986)) (node (lf 2214780943) (lf 1144019871287689398) (lf 140202833862863) (lf 3375385))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (lf 1044931881714614408) (lf 1679437) (lf 132506789404901)) (node (node (lf 46731190542357) (lf 3539327) (lf 46731190542357) (lf 46731190542357)) (lf 16174686383) (lf 5839151123) (lf 9445818464107209818288)) (node (node (lf 1261025489527685140) (lf 123159530176596) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16845873339) (lf 14967087323) (lf 141304358887615)) (node (lf 2214797329) (lf 141300197744801) (lf 141302345490593) (lf 3326245))) (node (node (node (lf 9731907719) (lf 3539297) (lf 9731907719) (lf 9731907719)) (lf 7315267629) (lf 15906611405) (lf 132507057823949)) (node (node (lf 117110136283283) (lf 123155503644696) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 117112149942421) (lf 2056371)) (node (node (lf 972865490711117960) (lf 131956428636256) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557138605) (lf 12839352759550854397980) (lf 141303956250849)) (node (lf 106113677893785) (lf 6778560517) (lf 15436906723) (lf 3244337)))) (node (node (node (node (lf 4630585349) (lf 3440961) (lf 4630585349) (lf 4630585349)) (lf 12148056197) (lf 12027736550504854511622) (lf 13208364209916567371846)) (node (node (lf 113261375774854) (lf 3309935) (lf 113261375774854) (lf 113261375774854)) (lf 4228243495) (lf 13893165199) (lf 140203907735759)) (node (node (lf 3691192343) (lf 105565196386356) (lf 3691192343) (lf 3691192343)) (lf 103366241173652) (lf 9076798002144061571270) (lf 25233924200)) (node (lf 103914654638235) (lf 4228309039) (lf 8523620447) (lf 3514795))) (node (node (node (lf 1006706695) (lf 3260747) (lf 1006706695) (lf 1006706695)) (lf 15503515783) (lf 7046995977) (lf 9076870067985174806694)) (node (node (lf 12013723795) (lf 3539321) (lf 12013723795) (lf 12013723795)) (lf 16040452239) (lf 132506252353741) (lf 13577312605488510795824)) (node (node (lf 118209782161559) (lf 1490998) (lf 118209782161559) (lf 118209782161559)) (lf 1107986125593821334) (lf 1117015867454570708) (lf 139654822838458)) (node (lf 4228079639) (lf 1581121) (lf 1144037465621479630) (lf 3490073))) (node (node (node (lf 11208417415) (lf 3539287) (lf 11208417415) (lf 11208417415)) (lf 385069) (lf 6241755205) (lf 16175145191)) (node (node (lf 29139004465157) (lf 117657408552976) (lf 29139004465157) (lf 29139004465157)) (lf 11879686289) (lf 14295916691) (lf 1007699)) (node (node (lf 88520954929301) (lf 136353669906516) (lf 88520954929301) (lf 88520954929301)) (lf 35738222026805) (lf 14967070875) (lf 9445881521099734106334)) (node (lf 6509830161) (lf 141300197630113) (lf 141302345441489) (lf 3309863))) (node (node (node (lf 10268778629) (lf 3391845) (lf 10268778629) (lf 10268778629)) (lf 7315234829) (lf 5436465223) (lf 131957301805228)) (node (node (lf 99516071190661) (lf 136349643374616) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 990910679573217428) (lf 1126035161941164210)) (node (node (lf 6107144219) (lf 131956697071716) (lf 6107144219) (lf 6107144219)) (lf 864795044787683500) (lf 121510733455517) (lf 1157564758855909600)) (node (lf 123708011454621) (lf 11953940565911115702276) (lf 13134568226422340206628) (lf 3506485)))) (node (node (node (node (lf 4630814725) (lf 3293509) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 126458200178887) (lf 131407277777123)) (node (node (lf 7674638247921714299016) (lf 3457393) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449600047) (lf 1712209) (lf 140203773452463)) (node (node (lf 47832447000599) (lf 126455917625396) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 9076798002144061472918) (lf 140754200477928)) (node (lf 6936696433977169445004) (lf 106115691405495) (lf 69825364418639) (lf 3178761))) (node (node (node (lf 1543626759) (lf 3359055) (lf 1543626759) (lf 1543626759)) (lf 11879637157) (lf 1477237857751449608) (lf 7047274597)) (node (node (lf 15944596496403) (lf 3342715) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446959) (lf 1080978823360118928) (lf 132507192107217)) (node (node (lf 963853893275631750) (lf 123158187999296) (lf 963853893275631750) (lf 963853893275631750)) (lf 4228358203) (lf 1117015867454554264) (lf 1720444884832075838)) (node (lf 10551960982613844508686) (lf 1441187619047702576) (lf 1585320401457348688) (lf 3359007))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (lf 1433773) (lf 100344827939109294114897932) (lf 16712016101)) (node (node (lf 83417800140907063963435012) (lf 131951059927056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953460881) (lf 981902380739747986) (lf 679987)) (node (node (lf 119307817394325) (lf 125358687682646) (lf 119307817394325) (lf 119307817394325)) (lf 35738221977629) (lf 53332555816989) (lf 9445881518900173848766)) (node (lf 53328528777241) (lf 9445602264933595480224) (lf 9445746397716005191840) (lf 3244331))) (node (node (node (lf 86321394720901) (lf 3408231) (lf 86321394720901) (lf 86321394720901)) (lf 12684992677) (lf 6375989319) (lf 62129856897103)) (node (node (lf 117108525670533) (lf 100066027552796) (lf 117108525670533) (lf 117108525670533)) (lf 12550824083) (lf 1761367) (lf 16712130743)) (node (node (lf 120409073885339) (lf 131956831289446) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244535) (lf 121510330736797) (lf 3162371)) (node (lf 123708011454609) (lf 125908377182341) (lf 130307497435301) (lf 3424567))))) (node (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 5839118407) (lf 1062977070777794724)) (node (node (lf 95118293049477) (lf 3178861) (lf 95118293049477) (lf 95118293049477)) (lf 15906218125) (lf 100949364644900102929432590) (lf 69826438291503)) (node (node (lf 7822230218758660702340) (lf 125354795368476) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1387141674136125476) (lf 1540282755446259734) (lf 16577781943)) (node (node (lf 51129237069845) (lf 1966192) (lf 51129237069845) (lf 51129237069845)) (lf 69823350956087) (lf 69825498701915) (lf 3260675))) (node (node (node (lf 11074117765) (lf 3424585) (lf 11074117765) (lf 11074117765)) (lf 1324087980348203014) (lf 7047012421) (lf 127008828350631)) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (lf 11879702671) (lf 7583965261) (lf 1144045712428351662)) (node (node (lf 5838659591) (lf 116560447045686) (lf 5838659591) (lf 5838659591)) (lf 1396149973036613654) (lf 136904298930391) (lf 8523833435)) (node (lf 8117414157133615890572) (lf 140200551866551) (lf 140202833862875) (lf 3490067))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (lf 15637717129) (lf 1794253) (lf 7584161893)) (node (node (lf 46732801122323) (lf 3441023) (lf 46732801122323) (lf 46732801122323)) (lf 11216124826914795126800) (lf 6107603027) (lf 9445818464107210014928)) (node (node (lf 18143619768341) (lf 1572928) (lf 18143619768341) (lf 18143619768341)) (lf 12819341499) (lf 6376087635) (lf 141304358985951)) (node (lf 2214830097) (lf 106115691421857) (lf 1585320401323032608) (lf 3195173))) (node (node (node (lf 1677860873) (lf 3473761) (lf 1677860873) (lf 1677860873)) (lf 3288703013) (lf 14832738501) (lf 62129722662957)) (node (node (lf 117108257235091) (lf 100065759117336) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 1531270608053633044) (lf 2023603)) (node (node (lf 972865490711134356) (lf 139652339056726) (lf 972865490711134356) (lf 972865490711134356)) (lf 106115557187765) (lf 51132995575837) (lf 141304358904033)) (node (lf 53330676293657) (lf 6778626117) (lf 6913040483) (lf 3457327)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (lf 12148121765) (lf 6912794631) (lf 61029808365607)) (node (node (lf 9961593105863934074886) (lf 3211631) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228259887) (lf 14027448463) (lf 140203907735783)) (node (node (lf 30238247673875) (lf 1277980) (lf 30238247673875) (lf 30238247673875)) (lf 103915996995749) (lf 135804250415303) (lf 25233924200)) (node (node (lf 51131384569877) (lf 2080894) (lf 51131384569877) (lf 51131384569877)) (lf 4228341815) (lf 6510338135) (lf 3416479))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (lf 15503581351) (lf 7047012361) (lf 8781695141208057757862)) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 7583965201) (lf 62129722499121)) (node (node (lf 118207768879251) (lf 126456051843126) (lf 118207768879251) (lf 118207768879251)) (lf 855784546461073558) (lf 123709622493337) (lf 17114816731)) (node (lf 4228128791) (lf 1144019871287689390) (lf 140202699612375) (lf 3408153))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (lf 127554490237064) (lf 5436448837) (lf 136904835916005)) (node (node (lf 29138736029701) (lf 83572547584016) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783057) (lf 12470404365078758055954) (lf 9445818464106941382832)) (node (node (lf 1261021641035644936) (lf 125358553464916) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819325083) (lf 16846135515) (lf 141304358756543)) (node (lf 4362346521) (lf 106115557105825) (lf 123709890961617) (lf 3162407))) (node (node (node (lf 10268778631) (lf 3309923) (lf 10268778631) (lf 10268778631)) (lf 4094009381) (lf 14832738445) (lf 132507057823917)) (node (node (lf 86321931657349) (lf 125354526933016) (lf 86321931657349) (lf 86321931657349)) (lf 3959873587) (lf 121510599237829) (lf 1859795)) (node (node (lf 1269787) (lf 1835104) (lf 1269787) (lf 1269787)) (lf 106115557138589) (lf 12839366271999003951132) (lf 141303956250817)) (node (lf 123705863938201) (lf 55531042086981) (lf 1876069) (lf 3309873)))) (node (node (node (node (lf 2483134469) (lf 3506497) (lf 2483134469) (lf 2483134469)) (lf 15369412773) (lf 127008023109831) (lf 13208364209916567371814)) (node (node (lf 44531361898505) (lf 3342703) (lf 44531361898505) (lf 44531361898505)) (lf 3154436111) (lf 16040845519) (lf 140203907735727)) (node (node (lf 5838675991) (lf 117659824472116) (lf 5838675991) (lf 5838675991)) (lf 99517749035156) (lf 8191327264458147414166) (lf 25233924200)) (node (lf 103914654638221) (lf 69823216672815) (lf 69825364451415) (lf 3547567))) (node (node (node (lf 1543577607) (lf 3293515) (lf 1543577607) (lf 1543577607)) (lf 127005875364007) (lf 7047094281) (lf 1908841)) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (lf 8781505959783715618958) (lf 132505178579089) (lf 13577312605488242360368)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (lf 1107989974220062870) (lf 1008925627905638552) (lf 2089087)) (node (lf 6375858199) (lf 35738356260913) (lf 1843297) (lf 3522841))) (node (node (node (lf 13355901063) (lf 3359067) (lf 13355901063) (lf 13355901063)) (lf 483373) (lf 7315497029) (lf 16712016103)) (node (node (lf 46731190509573) (lf 123154966773776) (lf 46731190509573) (lf 46731190509573)) (lf 16174686381) (lf 14698602707) (lf 1007667)) (node (node (lf 88520954929289) (lf 1736788) (lf 88520954929289) (lf 88520954929289)) (lf 35738222026781) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (lf 6510092321) (lf 869299194305052832) (lf 123709622460577) (lf 3326247))) (node (node (node (lf 10268844169) (lf 3457381) (lf 10268844169) (lf 10268844169)) (lf 11879686309) (lf 6376005711) (lf 130307430383788)) (node (node (lf 117108257235077) (lf 1245208) (lf 117108257235077) (lf 117108257235077)) (lf 12148170899) (lf 972894631594852500) (lf 17114800375)) (node (node (lf 10404369013426366930962) (lf 136354743648356) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 864795044787617948) (lf 123709890928845) (lf 1157564758855778496)) (node (lf 106113677861009) (lf 125908377247941) (lf 13134550210374361710628) (lf 3522869)))) (node (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (lf 1026919682631049348) (lf 117661570228358) (lf 131407277777095)) (node (node (lf 7674638256168252850316) (lf 3482023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449468943) (lf 6510223439) (lf 131407143362735)) (node (node (lf 3691175955) (lf 131953475846196) (lf 3691175955) (lf 3691175955)) (lf 34638307581975) (lf 9076798001593970114710) (lf 140754200477912)) (node (lf 8117288054694580748428) (lf 140200686117051) (lf 6376054863) (lf 3211529))) (node (node (node (lf 2617434119) (lf 3277139) (lf 2617434119) (lf 2617434119)) (lf 11208532105) (lf 1477237857751433224) (lf 66528037642343)) (node (node (lf 29138736029715) (lf 3416479) (lf 29138736029715) (lf 29138736029715)) (lf 35737416605713) (lf 1080987069898670224) (lf 132507192107185)) (node (node (lf 963870386017198226) (lf 125357211287616) (lf 963870386017198226) (lf 963870386017198226)) (lf 4094124083) (lf 6376104027) (lf 1720444884831944766)) (node (lf 10551960982613844475918) (lf 1441187619047702560) (lf 12986944728738600452128) (lf 3440927))) (node (node (node (lf 1140924423) (lf 3318163) (lf 1140924423) (lf 1140924423)) (lf 1532077) (lf 14027432133) (lf 16712081641)) (node (node (lf 83418980732527781374738436) (lf 1179664) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16174817457) (lf 1744981) (lf 1666398938913718322)) (node (node (lf 119307280490633) (lf 126458199326806) (lf 119307280490633) (lf 119307280490633)) (lf 35738221912093) (lf 51133398294557) (lf 9408965512754617893054)) (node (lf 35736342732817) (lf 1153027620231053472) (lf 9445746397716005126304) (lf 3260715))) (node (node (node (lf 95117487743109) (lf 3424615) (lf 95117487743109) (lf 95117487743109)) (lf 11611185293) (lf 7449731143) (lf 62129856897071)) (node (node (lf 117110136348821) (lf 105563585773596) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 52232641470535) (lf 17114783975)) (node (node (lf 102265051635858) (lf 136354877866086) (lf 102265051635858) (lf 102265051635858)) (lf 4362592315) (lf 1008927827197264028) (lf 3187075)) (node (lf 864779649611399312) (lf 125358554316997) (lf 1062977070778040516) (lf 3473719))))) (node (node (node (node (node (lf 1204357) (lf 3277117) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 6912860231) (lf 1892455)) (node (node (lf 918828891648401540) (lf 3244397) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 14027448519) (lf 13503521126143398363182)) (node (node (lf 7822230220957683957892) (lf 126454307012636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1387141674136125460) (lf 12617996332616565440534) (lf 16577650871)) (node (node (lf 51131384569883) (lf 139654083887216) (lf 51131384569883) (lf 51131384569883)) (lf 4362592303) (lf 6510338139) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3457353) (lf 13221601413) (lf 13221601413)) (lf 1324114368627269638) (lf 4765294601) (lf 131407143297191)) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 62128917192781) (lf 1974385)) (node (node (lf 5838921751) (lf 117659958689846) (lf 5838921751) (lf 5838921751)) (lf 11437260579116744491030) (lf 123709622509721) (lf 8523833403)) (node (lf 2214813719) (lf 140200551833775) (lf 123710025162959) (lf 3178773))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (lf 96768164659336) (lf 1794255) (lf 8121032805)) (node (node (lf 15944596496389) (lf 3473791) (lf 15944596496389) (lf 15944596496389)) (lf 12953460911) (lf 5704933395) (lf 9445818464107210014896)) (node (node (lf 18143619751945) (lf 139650862661696) (lf 18143619751945) (lf 18143619751945)) (lf 12685107379) (lf 8255168603) (lf 141304358953199)) (node (lf 4362346525) (lf 141300197744829) (lf 141302345490653) (lf 3227941))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4094042157) (lf 15906480325) (lf 1639371844329504812)) (node (node (lf 99516339626131) (lf 105563317338136) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 1531274456545656852) (lf 2056419)) (node (node (lf 972861642219094152) (lf 125359358771296) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557187741) (lf 12839366271999406669852) (lf 141304358904001)) (node (lf 53330676293649) (lf 6778691653) (lf 194620404039779) (lf 3178801)))) (node (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (lf 11611185285) (lf 56630687948871) (lf 56631493189671)) (node (node (lf 113811198697607) (lf 3244399) (lf 113811198697607) (lf 113811198697607)) (lf 3288719375) (lf 14966972615) (lf 132507192058063)) (node (node (lf 47830433718291) (lf 139648446742556) (lf 47830433718291) (lf 47830433718291)) (lf 103915996881045) (lf 119311441649815) (lf 25233924200)) (node (lf 85837127663781805736280084) (lf 69823216705591) (lf 69825498701903) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12282290311) (lf 7047094341) (lf 9076843046387410583718)) (node (node (lf 14161191059) (lf 3473785) (lf 14161191059) (lf 14161191059)) (lf 12819226767) (lf 62128917192721) (lf 13577312605488510992464)) (node (node (lf 100615582834823) (lf 131953610063926) (lf 100615582834823) (lf 100615582834823)) (lf 1107989974220161190) (lf 136903762026649) (lf 17114816699)) (node (lf 6375612439) (lf 1144019871287656622) (lf 140202699579599) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3473751) (lf 11208351879) (lf 11208351879)) (lf 127555161342088) (lf 6241787981) (lf 15638257893)) (node (node (lf 46730922074117) (lf 85771570872336) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607919) (lf 14430150867) (lf 9445818463007429755056)) (node (node (lf 1261025489527685128) (lf 126458065109076) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16845889723) (lf 14832853147) (lf 140204578824383)) (node (lf 6509830169) (lf 141300197728433) (lf 123709890896033) (lf 3211559))) (node (node (node (lf 84122371432581) (lf 3342691) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 15906480269) (lf 132507057627309)) (node (node (lf 99516339658901) (lf 126454038577176) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 119311307415701) (lf 1859763)) (node (node (lf 1946378259) (lf 139653010145376) (lf 1946378259) (lf 1946378259)) (lf 106115557073053) (lf 123709890978005) (lf 141303956119745)) (node (lf 106113677893777) (lf 46734412128261) (lf 55531981545509) (lf 3375413)))) (node (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (lf 15369281669) (lf 118211393151111) (lf 13208337187768711561254)) (node (node (lf 6493974569610265067656) (lf 3375473) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449468967) (lf 16040714383) (lf 132507191861423)) (node (node (lf 30238247673863) (lf 123157382692916) (lf 30238247673863) (lf 30238247673863)) (lf 846776247694688404) (lf 9076798002144061571222) (lf 141303956185305)) (node (lf 121508719763613) (lf 8523341879) (lf 6376087639) (lf 3383707))) (node (node (node (lf 2617319431) (lf 3342667) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 1477237857751449668) (lf 62129454243941)) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 132506252353681) (lf 13577312604388730732592)) (node (node (lf 118209782145159) (lf 116561118134336) (lf 118209782145159) (lf 118209782145159)) (lf 9076653868811560468630) (lf 1117012018962530456) (lf 69826438225983)) (node (lf 10551816850932691550222) (lf 35738221944865) (lf 53332690051105) (lf 3326235))) (node (node (node (lf 13356032135) (lf 3178845) (lf 13356032135) (lf 13356032135)) (lf 483375) (lf 7315628109) (lf 136905372803301)) (node (node (lf 46732801187861) (lf 125353990062096) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766673) (lf 14430134419) (lf 811091)) (node (node (lf 119307817394327) (lf 139652204838996) (lf 119307817394327) (lf 119307817394327)) (lf 33539064504349) (lf 1810525) (lf 9445881521099733975230)) (node (lf 18143888220177) (lf 1153027620231151792) (lf 9445746397716005191888) (lf 3162411))) (node (node (node (lf 684626317392527492) (lf 3539301) (lf 684626317392527492) (lf 684626317392527492)) (lf 12685025453) (lf 7449747535) (lf 1957999)) (node (node (lf 117110136316053) (lf 139648178307096) (lf 117110136316053) (lf 117110136316053)) (lf 12550856883) (lf 990909030104334484) (lf 16712130791)) (node (node (lf 102814874558611) (lf 1867876) (lf 102814874558611) (lf 102814874558611)) (lf 851282596235411612) (lf 123709890928797) (lf 1157564758318907584)) (node (lf 123705863905425) (lf 117111747289221) (lf 13134568226422339960868) (lf 3359031)))) (node (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 126457663250566) (lf 128108608413863)) (node (node (lf 7674638256168252850312) (lf 3539313) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91277957943850287122137102) (lf 7583965263) (lf 140203773255855)) (node (node (lf 5838659603) (lf 1474612) (lf 5838659603) (lf 5838659603)) (lf 1396149973036711974) (lf 123709622509781) (lf 136905708339416)) (node (lf 8117414157133615939732) (lf 106115691372719) (lf 8523604055) (lf 3178765))) (node (node (node (lf 4764917767) (lf 3375445) (lf 4764917767) (lf 4764917767)) (lf 15637733541) (lf 745549) (lf 7584161895)) (node (node (lf 46730922074131) (lf 3359103) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446957) (lf 1080987069898653840) (lf 141303419363505)) (node (node (lf 963870386017198214) (lf 126456722931776) (lf 963870386017198214) (lf 963870386017198214)) (lf 4094124059) (lf 6241869907) (lf 1720444884026638398)) (node (lf 10551960982613441822734) (lf 11806208975238779502624) (lf 1585320401457348640) (lf 3490079))) (node (node (node (lf 1677795335) (lf 3375457) (lf 1677795335) (lf 1677795335)) (lf 1532079) (lf 14832771277) (lf 1117024664621465828)) (node (node (lf 83418980840616371454885892) (lf 139647641436176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16174686353) (lf 51132995510293) (lf 2056439)) (node (node (lf 119307817394313) (lf 131955757547606) (lf 119307817394313) (lf 119307817394313)) (lf 33538661785629) (lf 53332555767885) (lf 141304358969585)) (node (lf 53330676293661) (lf 1153027620096835744) (lf 9445746397715736690848) (lf 3309867))) (node (node (node (lf 112709673787525) (lf 3457383) (lf 112709673787525) (lf 112709673787525)) (lf 15906218149) (lf 5302181903) (lf 69826572574799)) (node (node (lf 117110136283269) (lf 116558702215196) (lf 117110136283269) (lf 117110136283269)) (lf 33538661834773) (lf 1540282755446358086) (lf 17114783959)) (node (node (lf 119859250954395) (lf 1884262) (lf 119859250954395) (lf 119859250954395)) (lf 69823350956091) (lf 995415378645057692) (lf 3195139)) (node (lf 1008894837687255184) (lf 116561924366468) (lf 1062977070778040484) (lf 3506487))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x263e0e383830779 0xcd24c8c40909fd 0x218a196c32d0dca 0xcc219ac7af115a) (w 0x84c18c499385e2 0x130c280499581f2 0x9ec13e819a932f 0xe741d182609333)) (q (w 0x266e369873c873b 0x22644cec8bd10e5 0x1e5c4248504933f 0x14124d0c14f0f56) (w 0x34418349a38b1a 0xc4a4d3c2e7134b 0x16bc28949a986da 0x230442449ab8dfe))) (q (q (w 0xc8a4d7c821135b 0x1fda4d8c6170db2 0x26d63d589b39182 0x344173814b0642) (w 0x26e63e1820a936f 0x26ee001877b0efa 0x26f637286ef0c55 0x1cea4dfc11b0295)) (q (w 0x1ba43a949c18cf2 0xd240c049c38dc6 0x1eaa4e2c19d034a 0x1b5419049c7935a) (w 0x1ffc4e5c73d1393 0x21443c78793118a 0x1b6c28049cd909a 0xac074800a939f)))) (q (q (q (w 0xc824e8c4f109e6 0x275609389d385ce 0x2a4ebc6ff0a2d 0x22fa4ecc0e301e6) (w 0x49c28149db9182 0x273428049dd8986 0x277e26181270b3e 0x145628a86e30a35)) (q (w 0x1b6c1ad80c9060d 0x268e08a89a28a37 0x27864b6876f1289 0x229a4f1c5e50c25) (w 0x1c444f2c8bf1182 0x27a607b84f293cf 0x27ae42488c1107d 0x22863cb88a10db9))) (q (q (w 0x2512408c8bd1021 0x20ba4f6c98d0ec6 0x230442f49ef916e 0x170c4f9c8bf13e3) (w 0x27de4f584e493eb 0x17024fcc7690bb5 0x170a4fdc78d10c2 0x18f435a49fd90be)) (q (w 0x1e4c43385c293ff 0x26221dcc3b9102a 0x22744274a0193da 0x26cc3f74a0390fe) (w 0x17d2503c31f140b 0x22f44204a098dae 0x1c42506c8611417 0x218c507c78f1156))))) (q (q (q (q (w 0x27c64f888489423 0x21842e24a138b7a 0x1cfa50ac8410f1a 0x217c50bc797117e) (w 0x219e43488669433 0x20443f84a1b902a 0x232443385c09023 0x27ee4fd8840943b)) (q (w 0xc22503ca070611 0x287e42287930fe6 0x13fc510c6d30e71 0x28964fa873c9447) (w 0x139a513c8bd10c1 0x22a438849fb93f6 0x13944208a298f1a 0xe1439e4a2b8986))) (q (q (w 0x283e5078812945b 0x203c1e04a2f8782 0x28ce45f87971463 0x98251ac9b3101d) (w 0x1b941894a37841a 0x28ee16882609473 0xc24514ca290fe1 0xa5418f4a3d85ce)) (q (w 0xb741ef42958532 0x28fe17383088533 0x2592520c3790781 0x1c7a521c6f50df2) (w 0x1b442fa4a458df6 0x292607b891e948f 0x217441a4a4b92aa 0x293612c84410fbe)))) (q (q (q (w 0x1c72527c69504c1 0x8bc1994a518df2 0x295637d871c94a7 0x3ac52bc2f50625) (w 0x296e075800a94b3 0x11fe23f84831445 0xc62511c2dd07ad 0xde41984a5d841a)) (q (w 0x9643c587e094bf 0x281e1738a068fc3 0x29863f888bd1151 0xcc2531c4cf09e5) (w 0x299e1d08a658e02 0xcb2534c99b09fd 0xbe41984a6b845e 0x29be33c873e94db))) (q (q (w 0x15ce2b9857b0891 0x982538c2f10625 0x22f43f84a7384ea 0x29de43487f294eb) (w 0x287c2724a79908a 0x210a53dc2e7143f 0x139453ec875113a 0x190c4764a7f8bea)) (q (w 0x1c143184a8191e2 0x8a41964a838462 0x2a1e1d28260950b 0x139a519ca330e7d) (w 0x21a44224a89942a 0x7b40f5893a908b 0x22ae45688aa9517 0x2a3e3878a8d9026)))))) (q (q (q (q (q (w 0x282c4544a918782 0x21e646088789527 0xcca54ac7250e79 0xcca54bc6e30de2) (w 0x1b6c2724a998e02 0x1f7e3ef82589537 0xec254ec6f50e39 0x1b3254fc3450552)) (q (w 0x5e42aa4aa18ee2 0x2a4c386417989b2 0x2a9633b873e9547 0x2a9e168820d04a1) (w 0x1402554c2dd07b9 0x1e343fc4aab9336 0x28fc17387f10642 0x2abe3838332955b))) (q (q (w 0x4bc558c12b0015 0xef255ac9351567 0x1fdc1914ab7946a 0x15cc4e84ab98f2e) (w 0x296e07f8a5a9577 0xef255ec385063d 0x2e40b34abf901e 0x2b0e076816a9583)) (q (w 0x1bca562c4670ce5 0x1b6c18347318e62 0x11044f7888c958f 0x133c55d49ef8d0e) (w 0x29a255dc057083a 0x1e3c3c988c510a2 0x162c18f87fb0ffe 0x22b4426478f870a)))) (q (q (q (w 0x13fc564c8c514d3 0x1b5436d8a2d1597 0x1c7a3c7c58b0f1e 0x2092566c61f0dee) (w 0x2b3e4318825915a 0x2b4e2e18ad18876 0x1fee46288ad0ff5 0x1e0256ac73d063e)) (q (w 0xc3ed8ad7914a 0x180413f867295b3 0x9fc1284adb8bfa 0x20c256ec67304f2) (w 0x2b5e220800315ae 0xc1256fca370629 0xbc418a4ae185ce 0x2b962c584fe95c7))) (q (q (w 0x2b9e42088bd1045 0x14d438f4ae9886e 0x171450684e095d7 0x2bbe179826095db) (w 0xc4a578c3850781 0x1b6418f4af386a2 0x2bde173831e95eb 0x1cf257cc2ab0125)) (q (w 0x164c5124afb93e6 0x1e22512c38b03aa 0xbd405b47898f16 0x1e7c45a882c8f17) (w 0x1b04562479f8882 0x17fc128860104f2 0x1b5c2f846c1842a 0x1e34420887309c2))))) (q (q (q (q (w 0x2b1617b86f290e7 0x1ffc57ec86910a1 0x295e0738a5695ff 0x982580c9950016) (w 0xe1457b4b0385ee 0x158406b84e2960b 0x2c2637b871a960f 0x289c3f84b0b8c3e)) (q (w 0x2c361018308944f 0x24f2587c39b07b1 0x28342df4b1187ce 0x289e51383069627) (w 0xef258ac4c309fd 0x1712408c3071022 0x19bc2244b178952 0x19be36686c7090e))) (q (q (w 0x2c6636682790d89 0x1c6258dc9f10b7d 0x2bfc2824b1d8a42 0x1b1458c8674963f) (w 0x2c8e39782609643 0x1414592caff0645 0x162c593c11b05ce 0x20a643488289653)) (q (w 0x53a3dac7950f69 0x12bc2e14b2b8212 0x2cbe1f384e0965b 0xa598c0cb11f1) (w 0x2b923c0c7830f02 0x1e0e26184e313d6 0x2cce15482a107ad 0x19d259ac49b0d89)))) (q (q (q (w 0x2cde36386cd08c2 0x1cc259cc49b0d99 0xf9c48c4b3b89aa 0x2cfe084814a967b) (w 0x2bca5a0c3e71255 0x126c3644b438172 0x8d45818330968b 0x2d261788310968f)) (q (w 0xc7c400c7951001 0x2d3617a800a9697 0x9825a7c313132a 0xdc41b48b51845a) (w 0x2d560688a3e96a7 0x9623cac7950fe9 0x119c1ff47f595b2 0x18045abc02115b3))) (q (q (w 0x2d6610a86c10bfe 0x1bca5adcacf0b89 0x10da5aec72f05f6 0x1f6c12c4b5f8952) (w 0x20c641884408fb7 0x9825b0c36d1601 0xda41304b6386ca 0x2d3e5a7836986e2)) (q (w 0xc6418982131699 0x2d9e1b488fc96cb 0x2b7e375834b15bd 0x219444dc89d1135) (w 0x2dae567843696d3 0xf9c3228b6d8b8a 0x191421b4b6f8952 0x1d7c4c24b7187ce))))))) (q (q (q (q (q (q (w 0x2dbc5bac98d16e7 0x1c6c4f681e512ee 0x9741d44b778806 0x3445a7891e8753) (w 0x24cc089814b0172 0x15c4868231045a 0x2dc441387910f62 0x27b45ba84a903ca)) (q (w 0x44c0a547918806 0x2c2c3c8897696f3 0x187c37b8b770ac2 0x19c633885fe8f23) (w 0xffc5bbc02115b9 0x2dee2ff860108ce 0x8440058b5d04c1 0x1c7c2848b7b042e))) (q (q (w 0x263438d875f045a 0x189430f80570dee 0x2d762b08a888a13 0x142626e85090f21) (w 0x1eb23c8c4a91511 0x208a5bdc7f1117a 0x2a6c1844b7d933a 0x1e363c687f11082)) (q (w 0xc4a3f8c829086d 0x9ec18948418052 0x2e06068830896ff 0x2e0e0898397136d) (w 0x209a5c2c56116dd 0x2e1e3d88827913a 0xa1a598c0d11661 0x2b9c27242878102)))) (q (q (q (w 0x2e2e36a8a2c9713 0x1e5c3fb88bf157a 0x22fe0f285c310be 0x6925c6c1cf1705) (w 0x164c45f4b8f80f6 0x54419a85c4917f 0x2e4e08983249723 0x34457b89b502a1)) (q (w 0x7940ed88fc936b 0x2e5e36a873c972b 0x13825ccca0b0f59 0x1fdc5c94b9b8abe) (w 0x24cc1c2821f0fef 0x1df43bd8002973b 0x247c1728b428ef7 0x2d644bb477d85ce))) (q (q (w 0x1df427283e71687 0x137436d82e7123e 0x2e045ac891e8efb 0xf9c4bb86010406) (w 0x2d925cfc4dd07c2 0x24325d0c0570172 0x2e8427385611602 0x80c1284ba180ae)) (q (w 0x247c4da8b8100b6 0x79410f8b9f1742 0xd443be8933070a 0x20fc1e083bd056e) (w 0x2e743cb87ef101e 0xe140f286250c3e 0x22fa3bec5091266 0xf0415b86cd0936))))) (q (q (q (q (w 0x22fe1c281e5101e 0x1df445f87970fed 0x187c10f8933070a 0x8c428489850c4e) (w 0x25143b68b0a8efb 0x24ca3bec9850efa 0x76c5b747f78462 0x2d6448689770ac2)) (q (w 0x22fe26e840316c2 0x247c4998b830a11 0x189402b88bf039e 0x187c37b871b0efa) (w 0x26d61cb8b92917f 0x1bdc45f87770e35 0x1a9c39a861f0b6a 0x23d411885090efa))) (q (q (w 0x24342b084e28a13 0x25145b0890c8efb 0x243245fc1e503b6 0x2e4065831316a6) (w 0xc8c17288bf0296 0x1e5c3c987ab0ffe 0x46c281884910a2 0x15c10f84031266)) (q (w 0x258c47a82310986 0x271c28147938a12 0x1fdc261811b137e 0x2c9c3fb485183ca) (w 0x1c6c10f89ed0b16 0x247c06888510dee 0x23d430f84030f26 0x16fa284c50912c6)))) (q (q (q (w 0x2c9428147938ac2 0x214608485048fef 0x1eba45fc1130645 0x271e40987af915a) (w 0x2d861e08b258296 0x2b925c1c3830649 0x18c0a84b938986 0x1e5c42489a2973b)) (q (w 0x2e7e17383228f2f 0x2e8605c855709e5 0x7942548a270b85 0x2e8e064835b05ce) (w 0x2a5d2c58d12c9 0x1bc417a84f70042 0x83413b831504a2 0x2a5d3ca5b16ca))) (q (q (w 0x1bcc1098ba989a6 0x2e9c5778a5b062a 0x110c2238b4f0afa 0x1c7c56f8521083a) (w 0x187c37b822d16ca 0x16d402b8a5b0c4a 0x140c36d832295df 0x2d961fd8600969f)) (q (w 0x271e1e189c7029d 0x2c0611683691601 0x2bbe2848aef12a9 0x25525d3c0cd02a1) (w 0x148438f45098a12 0x142430f86f71757 0x258c5948932975b 0x2ebe02b841c9653)))))) (q (q (q (q (q (w 0x87c2018bad1651 0x100c4d14b2991ea 0x2ec62c685c2975b 0x2aee5d785211575) (w 0xc1a5d9cbab0839 0x4240a587b314ee 0x3245d185810a2e 0x133c55d890d06b6)) (q (w 0x142437b84150a42 0x29de47a81e505ce 0x29dc4b1858d164d 0x23d410f840316ea) (w 0x29de4a289331652 0x2ca453b83b313d9 0x2aee4f885c294ef 0x2ca62c58b278a0a))) (q (q (w 0x2c9a5d1cb87029d 0xb941984bb58b1a 0x134c17c86f2976f 0x12a40e78b289773) (w 0x1d8c3b68921123a 0x2ca648a89110236 0x1d7c48e84a91769 0x244c0f2878f1242)) (q (w 0x2454488811b1652 0x100c10f823114ee 0x1c6c20a8aef11ea 0x14245d9861f0dee) (w 0x142637b80570c3e 0x1bdc489c52f0e3d 0x12e248ac5090c3e 0x7a404b809f0106)))) (q (q (q (w 0x248650d85c4923b 0x23044108b711685 0x25544f68b931092 0x77c5c249ed8952) (w 0x2c045ac890d12ee 0x187c02b840313da 0x25124f6c9550c4a 0x26145ba876d0f1e)) (q (w 0x100c10f893313da 0x1bcc09584da8f1f 0x9841a2834b1326 0x8d4571831304f6) (w 0x27644b1878f05e2 0x14a420e8447123e 0x187c02b86f70e3e 0x1c6c48a85090c4a))) (q (q (w 0x1e0a312c61f0dee 0x24323c7c0d70ac2 0x14a438f49158ac2 0x142430f86f713db) (w 0x286e03780988c3f 0x27c04b84630971 0x2bbe03a809e94ef 0x2bda580c39713bd)) (q (w 0x49c3fb4b298706 0x2b3429789550986 0x14241738403043e 0x258c31282311266) (w 0x285458345098c3e 0x1c8230fc4c30ac2 0x16c21d46258a52 0x2d0e2678516959b))))) (q (q (q (q (w 0xdca155c2ab012d 0x212458a4b598692 0x7542df4b859182 0x2d8e1b58b629767) (w 0x2bba5ddc27b06e9 0x164c2df4aef85be 0x28165028306977b 0x13e25dfc5310e3d)) (q (w 0x133c27a4bc187c2 0x2f1646088709787 0x2c2c4c6876112d9 0xe2c39e4b0b8a12) (w 0x11843634bc78b3e 0x167c2824bc98d9a 0x1b5c3094bcb8812 0x2d8a5e7c503179b))) (q (q (w 0x2f461ee83d9059a 0xf641ef82d70739 0x29462928a5097a7 0x1ce25eac4ad0875) (w 0x5cc5264bd78cf2 0x22b4462417182e2 0x2f6e3b5871a97b3 0xeb25eec6f70ca2)) (q (w 0x4ea5efc25b04ba 0x9825f0c007000a 0x2b9c21e4be38d36 0x2f9e2d3851297cb) (w 0xf6413b836704c1 0x21045a44be987ba 0x168c289484185e2 0x135c28c4beb89aa)))) (q (q (q (w 0x2a5f6c707026a 0x9d418c4bef826a 0x16a43ab4bf187be 0x138a5f9c7070742) (w 0x9825fac99713d6 0x13925fbc36706de 0x2e1c0a44bf99622 0xcca5fdc43b170f)) (q (w 0x1a8a5fec05500ae 0x1a145264bff8922 0x1b5c30b4c018d06 0x30164d784389807) (w 0x141a603c5e90c55 0x1ff442783270db6 0x302616783dc864f 0xf741ef839f17ed))) (q (q (w 0x9845fb8b0e9817 0x2c3e60582d9059e 0xc9a606c6d10c25 0xc9e1cb81270b3e) (w 0x21f253eca7d0be1 0x227443f4bd997b2 0x303e25885de90ff 0x304625885a70bbd)) (q (w 0x304e2d185710bb5 0x18ca4f5c9eb09c1 0x167c4c64c158806 0x21d260cc963182f) (w 0x740b24875913a 0x193438f4c1b82d2 0xd145dd4c1d8dee 0x18ca5ddc3150626)))))))) (q (q (q (q (q (q (q (w 0xa841ee4c1f80aa 0x308e11a832e9843 0x1414612c9ad114d 0x30a62048c278e1a) (w 0x14024f2c9e50e19 0x130c615c70d184a 0x30be1cd8260985b 0x30c638083a1065d)) (q (w 0x17d2619c51f1685 0x7c18c4c3587c2 0x1da45f94c37803a 0x1c3454984e297e7) (w 0x30e6204895e9527 0x140c2fa8bc51091 0x2f162f2840907ce 0x18ba539c2a314e5))) (q (q (w 0x30943864c3b8096 0x30fe07b84f4987b 0xc42620c6e70ea9 0x12b421e4c438dde) (w 0x311e3778314988b 0x1d52624c4cf187d 0xe741ee8c4b854e 0x1e263c48002989b)) (q (w 0x180a627c5a90a29 0x3084197460384f2 0x8dc1994c51873e 0x3064616896298a7) (w 0x186262ac1090266 0xd141d64c578812 0x2a1e1d38a8698b3 0xc5262dc25f06e9)))) (q (q (q (w 0x6140dc4c5d8436 0x20fc3de84e509c2 0x212442688c1115a 0x1ef626183e70a02) (w 0xcca424c2ad065d 0x213617889930552 0x308a62fc5e50c29 0x1c144c94c238e0a)) (q (w 0x264c4268c5898c3 0x2dfe5bf831498b3 0x1c32631c5a913ad 0x140a04c659152) (w 0x2e2421c4c67800e 0x87c1bc832c9713 0x31ae33c86b098d3 0x205a636c5cb02d1))) (q (q (w 0xa8419648179032 0x31c6543899298df 0x1024639c5e50c2d 0x31de564850098eb) (w 0xc4a63cc59f178e 0x31c262cc2f118b2 0x1c044c94c718e02 0x2c8c3aa4c7b8742)) (q (w 0x124027809698fb 0x320605786f298ff 0x4f609f80090279 0x4fe00480050205) (w 0x1cfa641c053065d 0x22b443e4c8597b2 0x96c12f837690fb 0x321e3758754915b))))) (q (q (q (q (w 0xf72644c5e90c51 0x2fd2637c39f18de 0x8427a4bf58986 0x1b8c07a816b1917) (w 0x1f0640c87c0991b 0x2c8a647c38b145d 0x32463ad87570d2a 0xf7a649c1271265)) (q (w 0x1d6a64ac36b05b2 0x25da3acc7590dbe 0x13c57c475b87ce 0x325e37d899295f3) (w 0x1c6a58ec6f91639 0x1be45d54c998df6 0x31262918c489757 0x31d24d4c0ef1351))) (q (q (w 0x4545e54c758c76 0x2e0e0938b829797 0x11fa5a3c705168d 0x1e1c001447f8b36) (w 0x1dfe3bf80028f0f 0x10a001c7850005 0x1e8c05440438f32 0x2a63d280a88f0b)) (q (w 0x9623ccc7d704b1 0x1f7412c47a38fb2 0x1e963f2829e84b3 0xd0a14fc7e3053d) (w 0x20141a147d79006 0x1f6641684408687 0x11023eec82f0881 0x20d422047e39066)))) (q (q (q (w 0x110641b84408fcb 0x121222dc83908b5 0x20f426644859076 0x152642a8548899b) (w 0x179a401c86f0bcd 0x228c36e45e790da 0x201645d872a8dbb 0x1eea395c8b90e55)) (q (w 0x23043c247bb9182 0x1f5e46087d68f0b 0x1522242c8c10909 0x22f41a145499182) (w 0x1b7645e86dc8687 0x1e92021c89d0085 0x21a43d947a5913a 0x1efe43487be8f67))) (q (q (w 0x116a054c8690151 0x20643dc445b90d2 0x1f3645a87cc8f73 0x1f623ccc8b50f31) (w 0x22dc3e247d9916a 0x1dfe45b877e8f8b 0x1f723d1c8b70f45 0x22943e347dd916e)) (q (w 0x1f4645287d08f8f 0x962001c8910005 0x22443f142599122 0x206642e881a8fc7) (w 0x1f923c3c85d0f0d 0x20343d047e590ba 0x1f2e40687ca8f43 0x1f523dbc80d0f6d)))))) (q (q (q (q (q (w 0x203440547d5901a 0x20365a3832c9017 0x1b0240dc6411851 0x18ec5e246c18cb6) (w 0x20be36c8308905b 0x2a42419ca8f0785 0xd6c48648358716 0xbac17487f4906f)) (q (w 0xe0c09383209073 0x20f6382862e9077 0x200419048558462 0xcba434c8cb10bb) (w 0x19b41ba486d9776 0xc6418a85ff05e6 0x21be32c8215188e 0x224633584b30d89))) (q (q (w 0x2752171c2a305c5 0xdd4189489d872e 0x228e375872f16fe 0x22963878a61060d) (w 0xbd418a48b585ce 0x299245cc215116f 0x2a341de48bb950e 0x23061c58711117b)) (q (w 0x1c3a546c35b1065 0x2d1e1c588bd917a 0x17d413584551499 0x102448d4bc58be6) (w 0x194c34686c69853 0x132c20587809937 0x1f9264ec5010a0a 0x25e264fc59d0b2e)))) (q (q (q (w 0xb9c41d4ca187ce 0x32961608a909947 0xc52653ca8f131d 0x32ae1788ca98426) (w 0x24aa656c64712f1 0x191c4a64caf8c8e 0x25dc3218984929b 0x32ce117800a9963)) (q (w 0x12c42eb4cb5952e 0x2ea44f44cb78b56 0x32ee32389769973 0xe0c1738a0513a9) (w 0x32f61d183dc940b 0xf6416682d7185d 0x31fc1994c2f87be 0x2c5a63fc707026e))) (q (q (w 0xa41884cbf83ca 0x131c2628ad69983 0x331606584e69987 0x2a22663c4a90879) (w 0x139a664c5610196 0x332e0a88b999732 0x17d25adcb5b0879 0x2e436b83190406)) (q (w 0x2674666c4e709c2 0x160428e4ccf9416 0x282c54d830699a3 0x148438e4cd394ea) (w 0xb341304cd58df2 0x4343c04cd785ae 0x336e2c28a9499b3 0x337625084a70881))))) (q (q (q (q (w 0x146266fc6630d5d 0x161c2df4ce18dd2 0xe5c08989ca99c7 0x1f94444866899cb) (w 0x336c4f985be99cf 0xc82674c5590b0a 0x33b60868ceb85de 0x16fa677c55909c1)) (q (w 0x33ce2ac8cf18b0a 0x52a671c55919c5 0x138a67ac0bf0216 0x217c50589db1336) (w 0x112267bc5bf10c2 0x1b6c1904cf98b5a 0x282c4d984e319f7 0x44c0a587ad0f56))) (q (q (w 0x96612c880699fb 0xc3d4480786c6 0x33c62ad8cf08f53 0x33fe1cb85930e7d) (w 0x184a680c0bb0f0d 0xc7a681c5e50cf2 0x129c2e24d058daa 0xe461c8873c9a0f)) (q (w 0xc8266cc11719b1 0x276c3d54d098226 0x20044ed89ca9a17 0x1dca686c86b10be) (w 0x343e1ef83d50742 0x1d72688c0b909e5 0x4dc5f74d138dfe 0xa34148873a9a2b)))) (q (q (q (w 0xa34148873e9a2f 0x1f6444286669a33 0x346e1358451110b 0x345a68ec26b1109) (w 0x3416146828b1a0a 0x324268fc26b0ccd 0x1d9c1d083d706d6 0xa3414583249a43)) (q (w 0x37e3d480de9a47 0x317a3d4c03f0c2d 0x22ba692c2910516 0x179438985f310ea) (w 0x11ec24086129a4f 0x34ae1b6890c9a53 0x22ca3d4c03d0f51 0x1c4c0a78d2d8f6a))) (q (q (w 0x34c63c087ea9a5f 0x1b32699c4511a3d 0x17942f84d358d1a 0x34e624e88309a6f) (w 0x216c05f80bb0ad5 0x34ee41887e30f02 0x222a68ec4571a39 0x347e68f8d3d8fc2)) (q (w 0x34fe1bf87270e79 0x26144a287671319 0xa3414781bc9a83 0x351622b85f09a87) (w 0x1ea26a3cd2d0e29 0x133c27b4d498bca 0x170c23b87389a97 0xb40054d4d8b1e))))))) (q (q (q (q (q (q (w 0x3546255843c9a9f 0x1de26a9c44d09c1 0x35563ab875d0d1a 0x2a6abc7071325) (w 0x20a44584d5981fe 0x357638a843d1ab7 0x14526afc3790e79 0x80c2fb4d618b02)) (q (w 0x113422888729ac7 0x35862018d6088a3 0xf026b2c88f0d0d 0x1c9c39d4d67870e) (w 0x13d4232857c9ad3 0x1c4c43f88ae9ad7 0x1a4411a862a9adb 0x348416c8c909adf))) (q (q (w 0x34863b387010742 0x2b3e2e18acf0879 0x14726b8c6e70eb9 0x2b442e24d73899e) (w 0x35d669f8a4c95a3 0xc826bbc4c509c1 0x2e2e4d989db1716 0x35e63b3839d1921)) (q (w 0x1ec63d888270879 0xb64167839d18f9 0xfac21c42d98ece 0x35ee4ed873c98fb) (w 0x10026bec4030a29 0x35fe27984f508ca 0x26326c0c00701d6 0x1a443184d838b26)))) (q (q (q (w 0x144c02a81389b0b 0xf8421c4d878a2e 0x13d423284489b13 0x1b9c3154d8b89e6) (w 0x19443af868d0ea6 0x1d4c37386289b1b 0x19446c6868d0a12 0x20044414d8d8ebe)) (q (w 0x163c2c287e49b1f 0x163c2c288309b23 0x15840658cf69b27 0x33be2628cee99ef) (w 0x3656267852109e5 0x1d726cbc75f1639 0x121c25c4d998922 0x33f60658cfc9b37))) (q (q (w 0x33f26cec6eb0629 0x100c28e4cfd8ac2 0xcd42e14d9f8212 0x1bb43174da182a2) (w 0xdb418c4da38a3a 0x203c4d983209b4b 0x2e2e1c28b8a9b4f 0x28c26d4ca0d09cd)) (q (w 0x138a518c3851716 0x36ae2df8a0d941a 0x1a82660ccc10625 0x135c0054dad8562) (w 0x16fc4f987389b5f 0x2c863498b209b63 0x1d526d9c0830349 0xda41894db58d2a))))) (q (q (q (q (w 0x122c3514db781fa 0x35460328d509b73 0x127421b847b0b85 0xae615c8d669b77) (w 0xf02508ca110b89 0xe0c1904d679a4a 0x170a6dfc1131b7b 0x8e41254dc19a52)) (q (w 0xe04110831e9b87 0x371e11183229b8b 0x1f7c3ed878719b2 0x11dc23986129b93) (w 0x2a6e0cdc11b97 0x10da6e6c06b00e2 0x16442e14dcf8806 0x374e114832e9ba3))) (q (q (w 0x8226eac5ad0a25 0x33c2734dd784de 0x22ac3864dd987e2 0x37762df8ddb90c6) (w 0x1cd43148b0b0c55 0x124420f4b0b8dea 0x11226f0c61d1bbf 0x37962ba8de38ade)) (q (w 0x144420e4de789e2 0x602288c055091e 0x14a438e4de98162 0x219c4584deb8df2) (w 0x37be25585c29bdb 0x77c3c94df183c6 0x37d636989909be7 0xc4a6fbc1090659)))) (q (q (q (w 0x1b744614df981de 0xeac12f83ae8dbb 0xebe3b08a9c8757 0x2fc26fdc4c31525) (w 0x2fc63b4839d06d6 0x1cfa6fec6410e19 0x1c146294dff9192 0x31964ce8c6498a7)) (q (w 0x1da41d08c6f17d1 0x1bf434682d898df 0x38061f3843885b3 0x169c701c04b083d) (w 0x30ea702c5170a32 0x14c41d74c3b8092 0x2a763b18a9c9c0f 0x217c704c9ad0a01))) (q (q (w 0x383636985009c17 0x2c9a705ce0b0b7d 0x376c2e14e0f880a 0x384e09985169c23) (w 0x384270ac6490e19 0x5aa70bc6490952 0x26b44cb4e1980de 0x4cc54b85189c37)) (q (w 0xdbc6268bf69c3b 0x387e2048b26989b 0x107a710c4a90b1a 0x389628b8e23891e) (w 0x1be426b8e278a32 0x19ec20386129c53 0x1ad45b485c49c57 0x38be1f38a889c5b)))))) (q (q (q (q (q (w 0xf62718cddb0f25 0x38d664a8e33873a 0x171271bc127132d 0x11c0b54e399bb6) (w 0x164c70b4e3b82ca 0x27ac4c84e3d8392 0xdbc1ea49eb87ce 0x300e60189909c7f)) (q (w 0x390633682190bfd 0x1bdc721c6510e35 0x18a4284862a9c8b 0x19e457e8dfe8a13) (w 0x7545d84dff9322 0x391e453870c9763 0x1c6a724c5e90bfd 0x39363af8e4b8cae))) (q (q (w 0x393e076806f02c1 0x394632685e90bf9 0x1462424c2b11091 0x320c64b4e53899e) (w 0x3822641c2f10df6 0x170c512885f0da6 0x33161f38cc4944b 0x8d434d8c871861)) (q (w 0x2bee57d85be9c13 0x1bdc32685e90a11 0x1bdc326871a9cab 0x396633f87389caf) (w 0x1e2272dc26f1109 0x121272ec10f0232 0x26b433f840508fe 0x280c309447f93b6)))) (q (q (q (w 0x185a730c5051cbf 0x21245914e639406 0x399654387590eae 0x1d5a733c3e714fd) (w 0x147c5314e698ec6 0x39b60328c449cd7 0x2f3e4d68879179d 0x139270dce1b0f55)) (q (w 0x1945ea4e6f94fa 0x39c607c8c5c97ab 0x139a739c1371ca5 0x18dc2f94e7587ce) (w 0x16247074e778bca 0x39e608d85029c1f 0x29ca73dcc250e21 0x39f61ef83d9069a))) (q (q (w 0x1c4473fc9b3114d 0xb9c741c3211d03 0x3a1e2f486f29d0b 0x145a744c2e7060d) (w 0xac2794e8b8272 0x2e640a54e8d89e2 0x3a3e0398ac29733 0x52a748c655083d)) (q (w 0xbd46a74e938f6a 0x52a74ac3190626 0x7940a54e978192 0x3a6e1c183c09d33) (w 0x3a76065856109cd 0x3a7e2c583851399 0xc1a750c58b1be5 0x1a543ac4ea394f2))))) (q (q (q (q (w 0x2cb60e98b2c9d4b 0x27a2753c8a70e21 0x12dc2ee4ea98a5a 0x3ab673d85029d57) (w 0x1d4a757c2150631 0x1d62758c6fd0d1a 0x35c1834eb38b56 0x3ade45887109d6b)) (q (w 0xc6275cc7030a31 0x356c38a4e7d9cfa 0x30f661e8e789ab7 0x214a75dc7c70415) (w 0x1e5443b4ebd90ba 0x145c24785189d7f 0x3b0e0fc81649d83 0x148428b4ec58a62))) (q (q (w 0xb9c6844ec78df2 0x13cc23284f49d93 0x35ae6b584f29d97 0x26aa766c02102d5) (w 0x16bc7634ecf882a 0x3b4e6d383bc9da3 0x1c8276ac1cf0b7d 0x3b2276bc5310ede)) (q (w 0x3b6e4008ed9872e 0x10e276ec57509f1 0x15428b4edf9052 0x105c28a4ee18a26) (w 0xe0c0ea83c09dc7 0x133c2908ee09dcb 0x1efc3ff4ee78df2 0x44c6df83830372)))) (q (q (q (w 0x14943b587189dd3 0xffc3004eeb8df2 0x3bbe02985189ddb 0x267e2f8899f0d5d) (w 0x1d5a778c065029d 0x93a6d6c7531b5a 0xd6c1834ef380da 0x3a0e36a8e829deb)) (q (w 0x1bca77bc2dd1de5 0x1ba47704ef985ca 0x7641de4efb8dbe 0x3ade3d98eb69dfb) (w 0xdb40cf4eff829e 0x7341de4f0183e6 0x20ea782c3831e07 0x1c44783c8b31002))) (q (q (w 0x22cc0898e929e13 0x16a42eb4e938e26 0x3c3626984f29e17 0x3b8a787ca0f0785) (w 0xa143394ee38262 0x3c4e2f486009e23 0x139278ac05b02c5 0xe141dd4ea39d46)) (q (w 0x169439685549e2f 0x122424587588aab 0x3c660fc85de8913 0xb9c78dc3850641) (w 0xb0425686b49e3b 0x3c8614186729e3f 0x1c7a791c4d51dc1 0x19743904f258caa))))))))) (q (q (q (q (q (q (q (q (w 0x3ca64fa873e9e4f 0xc52795c5350e41 0x20c0504f2d89de 0x3cc60ef83bc9e5f) (w 0x152c799c41f0a25 0x3cd6765857d088e 0x3cde0f580ef033d 0x36f279cc1d50779)) (q (w 0x148c5314dbd8212 0xde419b4a6381ee 0x3cf626a85169e77 0x58279fc2310499) (w 0x1c1c19b4f418172 0x3d1614b86889e87 0x185a6afcd5f0659 0x14bc38e4f47843e))) (q (q (w 0x3d2e1d0832c9e93 0xcca7a6c35b168d 0x3dc18a4f4f8462 0x1240258e1c9ea3) (w 0x11142d94f538e0e 0x3d5e37d89129eab 0xc1a5a1c7071685 0x16042ec4f5985ca)) (q (w 0x85407183149eb7 0x199e13786669ebb 0x18027afc21515c5 0x12c459044ef89de) (w 0xc8a590c7650886 0x10646d74f61939e 0x36be38185150a2e 0x3d8e07080ed0015)))) (q (q (q (w 0x3d9610a82f30621 0x93a51dc2c71475 0xcba7b3c22d0596 0x130c7564f698e0a) (w 0x2c1c0e48b129d5b 0x1bf43144b138ac2 0x115c29e84409ed7 0x2b163828ac49edb)) (q (w 0x3dbe34686fd0c61 0x3dc61c783951499 0x8927b9c52b0e31 0x3dd63098617052e) (w 0x38aa7bbc5e910a9 0x3643c44e2b8c7e 0x3ac3c54f79818a 0x19244bd4f7b89a6))) (q (q (w 0x273c1904f7d8c82 0x26b44d9811b1eff 0x3a5e0e18e969f03 0x375241cc839060d) (w 0x170a6eac6ff09aa 0x3dda7c1c4ab03a6 0x3aec3ed4f778c9e 0xacc24b86a09d77)) (q (w 0x31343758c509f0b 0xe843b483d917ee 0x1042814c4d8e02 0x229c40089ad0646) (w 0x265a628c1291166 0x275409387ff15fa 0x14044f3899a9f0f 0x3e262cf838b1cf6))))) (q (q (q (q (w 0x20b27c5cd470295 0x280c282482d8986 0x31727c6c40918ea 0xd3c6404f8f81e6) (w 0x3e4613b82469903 0x374a568c4a915a1 0x14bc61f4f93873e 0x3e5e07f8ca89f2b)) (q (w 0x17d2529c13714a5 0x34b40a84f9987ce 0x741264f9b8e22 0x3adc0a54f9d8426) (w 0x3e7e1cf8a849d6f 0xef27c4c1151f11 0x16046154fa1838e 0x8d46034fa38eba))) (q (q (w 0x28865108500980f 0xc527d2cf5302d1 0x188428e4fa78de2 0x83412446218de6) (w 0x321664286149f53 0x3eae33b85810eb1 0x3eb632e875f0e35 0x2f5a7d7c525075d)) (q (w 0x7e41ee4fb18b02 0x1bd43b0871a9f67 0x244c3728f509f6b 0x3ede3b1871a9ea3) (w 0x3d926c2c22d1b09 0x75c0a84fb986ca 0x2d8c1ce8c089f77 0x2aa2604ce35192a)))) (q (q (q (w 0x124420e4aa98742 0x1b40b04e358c56 0x194c1274fbd825e 0x3f0671a88549f7f) (w 0x3f0e37b86511225 0x2c2a7e2c1cf0b85 0xbdc1974fc78d1a 0x3f2e29981649f93)) (q (w 0xef2683c55f1a0d 0x113c2b54fcd8716 0x11cc3698ae49f9f 0x1c146034d4d9a9a) (w 0x390e3af8e42980f 0x3f1a53cca7909c5 0x1cc0b54fc78ca2 0x1b3c24586a49fa3))) (q (q (w 0x18f438746a58d8e 0x2d1633b8b449fa7 0x3f560b483cb0659 0x3c42740ce811651) (w 0x1ab4699446f88de 0x3b1e2678ec69a67 0x390a788c6f51f6d 0x1d9465b4e438dfa)) (q (w 0x31ce31c8c72996f 0x35227dbc63918bd 0x1bf46c64d498c72 0x142637b85089b1b) (w 0x39a2768c4cf1da1 0x1c1c7394e698dea 0x294e3838a529ce7 0x3cda7b3c6531ecd)))))) (q (q (q (q (q (w 0x194c6c24f3786da 0x340e31b8d029b0b 0x346a693c6391a4d 0x1c1c70e46ad8d5a) (w 0x38760048e289a37 0x302215cc1d10571 0x1c147044c098ece 0x38a60e68ee89c13)) (q (w 0x3322626c1eb1899 0x7cc6374cc983b6 0x11fe2cd847e98df 0x1882732c7011cc9) (w 0x1bf46aa46218e06 0x33de0ed8cf69aab 0x12f2512c58b1449 0x18c225ec4bf0886))) (q (q (w 0x393225fc62d0dc2 0xbd47ae462d8dea 0x36062698d808c63 0x3822228c44f08a1) (w 0x162c6ff4e09874e 0x11fe24f847e9bff 0x39362ac855f0881 0xc22680c0c71a01)) (q (w 0x1d947554ee9840e 0x3d762f586f29d57 0x3d864d989ad1ec1 0x393259cc6771671) (w 0x2cbc2728fd79ef2 0x132c08785029fb3 0x197464c4fdb8812 0xc2475f85f49fbb)))) (q (q (q (w 0x3f7e29b85da9d7f 0x2aca70dce1b0295 0x34c41624fe181e6 0xcec19e831e9fc7) (w 0xa3457a86149fcb 0x17e42004af58522 0x3dc61f8ecb005a 0x3fa6036800a9fcf)) (q (w 0x17947f5c4090c25 0x3fbe08d814c9fdb 0x9327f8c10f0a01 0x2a7f9c06d045e) (w 0x3fde0988ff5825a 0x44c3898e7f0641 0x3fee20485029ff3 0xf947fec6630be1))) (q (q (w 0xbbc1914fff8dae 0xa5c34542ef8242 0x1dec3d380da8d17 0x38660798e1881b7) (w 0x400609680e302c9 0x5aa801c1091f19 0x3cd2802c52d03f2 0x319c1238b63045a)) (q (w 0x5ac7468167079a 0xbc43728073000a 0x3dc109831906da 0x22279acf970de2) (w 0x226276802f08da 0x31d44bc83271255 0x10dc41488271102 0x126c4b1897f0812))))) (q (q (q (q (w 0xab43aa865f0d96 0x2d8c31a821f045a 0xf841fd83f70cea 0x91c128808909ee) (w 0x7d41e283cd07a2 0xbc437586e500e6 0x84c18c836d06d6 0x148c7cb86f101ee)) (q (w 0x162c40d40898a5e 0xc9e4c4896312fe 0x28ec276c2ad048d 0xbc4633500796c6) (w 0x148c04481611f2e 0x22607b80731e6a 0x197a633c57d09ed 0x18cc123824d05ba))) (q (q (w 0x401c005805300aa 0xc5462386e505ea 0x100427b4f3586ca 0x1ccc222854d200f) (w 0x1c22399c3651812 0x194c39986f31812 0x402e0e48e16a013 0x24325d2c5931749)) (q (w 0x2e944c489852016 0xf72807c6fd201b 0x2b7c158869b0ee6 0x197c80786f30c66) (w 0xc341b682432012 0x40262c68e168487 0x4032807c3651475 0x186c15a900d873a)))) (q (q (q (w 0x90c2f58b631ece 0x13402a900f1de6 0xdac291812f00a6 0x56479a815706da) (w 0x90e07b80890a5e 0x24344b181c92011 0x2e9230dc989130a 0x1c247ae50119812)) (q (w 0x1ccc5b18c091ece 0x90c005812b0c36 0xc340ab836d0a46 0x22429781591e6a) (w 0x404440d424381ee 0x194c4c4896312fe 0x14c30d900f1de6 0x22412184d30016))) (q (q (w 0x4241b6852f0a46 0x28ec123424382ae 0x18c410a800b00a6 0xd9404481590486) (w 0x91c1158b628487 0x2c0368161079a 0x22407b8631042a 0x206c4bf430d8486)) (q (w 0x26245d28c930e13 0x258c02886330e67 0x3cd61158755056a 0x16430e84910835) (w 0x8ac7798f350566 0x1ba4376800b196a 0x106c02c4cb58dc6 0x401a34bc2b30d2e))))))) (q (q (q (q (q (q (w 0x3cd62d884450a96 0x3cd43ac873312c5 0x197c34b82b5011e 0x186a047c22b065a) (w 0x8ac779808f1ece 0x14bc2918cb50016 0x22451d8b6306da 0xf441e2830d06ca)) (q (w 0x23e07b824302c2 0x5fc222854f200d 0x23c30dc4d31ef6 0xdb41b2808901ee) (w 0x319a047c30d0486 0x1a6c25f46978802 0x1d1c3a186f28e67 0x12a425588da8e87))) (q (q (w 0x1b430d800a8e8f 0xdb4121830d011e 0x23e04480f706ca 0xbd4121cef30015) (w 0xc3616380f70626 0xbd430dc22b0015 0x1d72633c0f70626 0x16045d28cb58d36)) (q (w 0x17d41f587889ebb 0x13242658fff0882 0xc42808e0f0dae 0x24c44b081270952) (w 0x37744c1800b12ea 0x217c4d68861133a 0xe747ae43eb8b7e 0x307a1f5c3eb174a)))) (q (q (q (w 0x5841ea81410562 0x3cd465a87728283 0x155c27b84010886 0x5040e083cb07d6) (w 0xc3431a82450cbe 0x148c04482c718ce 0x1b945388eaf0a5e 0xbd437886ef0dd6)) (q (w 0xc6410682030626 0xbcc13080f7011e 0x23c18c820d0626 0x28ec1ef414181ee) (w 0x28ec80683d6861b 0xc4c179830d03d6 0x3dc0478319041a 0x5060a085230a5e))) (q (q (w 0x58408483271319 0xbd4005806d1ece 0x1d9c29780f70626 0x219c6f7430d8a46) (w 0xc9e38688dd1162 0x8ac77986351312 0xc340e081f50016 0xbd40448767174a)) (q (w 0xbcc13085230a5e 0x8340a082dd0626 0xc3604780f70632 0x106c22184470d2d) (w 0x141202cc00b00b2 0x3d9c02c43eb93e2 0x7ac0ab815f055e 0xc3414c83d71666))))) (q (q (q (q (w 0x8340a082dd04c2 0xc6437882f505e6 0x3dc0478eaf0626 0x2aaa02cc5230112) (w 0x23e093859f072e 0x91a02cc05912d9 0x1b8c7f341418456 0xf4412782471e92)) (q (w 0x1bc46bf430d879a 0x3dc757841b8626 0x5ac18689888d2f 0x1a5c07b823f048a) (w 0x90a11fc08900b2 0x9040b542438112 0x36041214241879a 0x3dc02c8241042a))) (q (q (w 0x90e6c0800a8483 0x90411e816700a6 0x1a5c07b8215047e 0x98211fc08900b2) (w 0x2c0368a3b0282 0x8fc18a814185ea 0x3dc34b836b06ca 0x50211fc0590112)) (q (w 0xc6418a836b06ca 0x90a0a0c08901ee 0x59c02982150112 0x16407b8141047a) (w 0x258c2c68ddc8487 0x22407b841a861b 0xd960a0821500b2 0x1b8c2c087571749)))) (q (q (q (w 0x30ac4b1441b8dd2 0x155c4f484c10836 0x8fc4b68131061a 0xf441e281c10c6a) (w 0x9140b3810902d6 0x50412183650482 0xc321e8c05901ee 0x32e40058557025a)) (q (w 0x5ac0b381c107a2 0xd941208635048a 0x25b411f81410486 0x16607b808900b2) (w 0x2260e481d3119d 0x50637e8be30c65 0x1b5c2fa86670be1 0x48409480da847f))) (q (q (w 0x16a428e42418236 0x15e42ee42438dfe 0xa5c35a430d8966 0x1b4c72c43658516) (w 0x106e1188c3087a3 0x1abc35a826b19cd 0x1a5e4fa8bd68ccf 0x3602266c5450999)) (q (w 0x14522a2c0eb1172 0x14524bac05300ae 0x29324c1c0470096 0x17d42f984550cca) (w 0x4542cb850093d3 0x2cce741873a93eb 0x1c4432387f11161 0x269617489a48fe3)))))) (q (q (q (q (q (w 0x4545f1c1cd029d 0x170c22785be983f 0x319e43988a89857 0x3c0a65ac49b0d9d) (w 0x8bc1274cb98716 0x7544084e0f80da 0x39661c58593172e 0x3bce3c387d3044d)) (q (w 0x3f3c781c7e310b5 0x6ec01d87889e6b 0x34c0c280c10372 0x6e401d81ba830b) (w 0x3f3c0628f7902ea 0x1f643db8857030a 0x170c61584770882 0x219c40787bb0b7e))) (q (q (w 0x152c2d9403b902a 0x75401d83bc830b 0x1cf43938cdb0e7e 0xee72c838b0b26) (w 0x197432a8c3912f5 0x30e632a8a448b67 0x18aa72cc9bd0665 0x3d262f482310c9e)) (q (w 0x11027aec4ab11b9 0x3f3e2728f7b9ef2 0xec46588170779 0x1b2201dc1d50716) (w 0x1e6a13fc27f04ea 0x1bd449a4fe78ef6 0x892803cc990e36 0x1cfa112c7db0fa2)))) (q (q (q (w 0x12a435a500d8b36 0x404632d8a44a01f 0x5a2809c58b0e7d 0x1794733501580da) (w 0x127420284369ccf 0x40660f783daa02f 0x135c38381350a2d 0x93c00f8248a037)) (q (w 0x7e429385e0a03b 0xa1414181a4a03f 0x40865a884be850b 0x1bc437181330661) (w 0x2d0e0998b42a047 0x1bc66b807d012d 0x166c20284fe99af 0x102c7bc88028b37))) (q (q (w 0x45470d48038812 0x18ba812c1cd1c37 0x1c0c813c2330832 0x40ae05280daa053) (w 0x40b62c485831061 0xcc4581c2291605 0x22ea817c6fb065a 0x1d72818c32d1606)) (q (w 0x28d44c75033950e 0x40d61ad8eb4931f 0x3d3a81bc3e315ad 0x46c1904f4f8e0a) (w 0x8c4319503985ce 0x40f610f862aa077 0x107281fc7051e91 0x20044ea50418096))))) (q (q (q (q (w 0x4116325862aa087 0xcca823c1271859 0x2ac0b550498266 0x158471c504b82d2) (w 0x413e068814ca09b 0x1be477384cf1e65 0x35f66be8618a0a3 0x414e3b186f50ea9)) (q (w 0x5aa82ac0f52009 0x102421b505781ea 0x26b44ed808ea0b3 0x417637e8754a0b7) (w 0x3d8282fc403097d 0x46c28250618236 0xcdc2018850a0c7 0xc8c36d8e7890a3))) (q (q (w 0x419e0768160a0cb 0x1072834c1210a01 0x42442e506b825e 0x4b40728166a0db) (w 0x41c60998168a0df 0x162c0f2811b1461 0x162c74f85049463 0x41d60e68834a0e7)) (q (w 0x20044ed8b97063d 0x39e283bc8b3114e 0x22cc400811b19f6 0xf0283cc8a7135a) (w 0x145a83dc38b039a 0x30d427b507d952e 0x41fe18184e6986b 0xcba840c3811499)))) (q (q (q (w 0x4cc196508385e2 0x421e669887aa10b 0x42261a983590fc1 0x26b44ed899b1321) (w 0xde40848336a117 0x300e2048c02a11b 0x1f6a847c1e50781 0x4544cb50918f8e)) (q (w 0x425654b851ca127 0x37da84bc6e50621 0x15c7774df786f2 0x26b443c8c029ddf) (w 0x426602b841e9807 0x291284dc67d1499 0x2adc81c509d8a52 0x27b637c89ec956f))) (q (q (w 0x3a7c4e788690e7d 0x427e2c5811b070a 0x12a42048109164d 0x1e1c3e950a18b1a) (w 0x184456a50a39eea 0x162c74f9073139e 0x2b5608d8385213e 0x1a5e2c981cf0d2d)) (q (w 0x427e254858b0b75 0x10da852cf970801 0xe2c39f4b7d96fa 0x170c42f89db214f) (w 0x592854c6790b26 0x198c52650ab81e2 0x273c43450ad8cca 0x2b2e5658bd690d3)))))))) (q (q (q (q (q (q (q (w 0x231436b887d1fd5 0x102433c8bd71596 0x1a603481689597 0x1392857c051083d) (w 0x42ce06890b187ce 0x1f6a6e4c0bd1b91 0x162c8314cd999b2 0x42d6086814aa0c7)) (q (w 0x375e2fa8dd70be1 0x334a85bc0bd15ad 0x13fa85cc0d107ce 0x42ee20484c90b2a) (w 0x128c1f28d450b89 0x18c02f8d30a17b 0xdfc6b44d31858a 0x430602a841ca17f))) (q (q (w 0x1aba861c2bf0775 0x1712862c6b504d6 0xdc83250c78abe 0x1e22864c11b0072) (w 0x1e8c3e750cb8082 0x433622786b68f47 0x10da867c3790779 0x89a868c47508f6)) (q (w 0xdfc3ef47a38f46 0x30344e0437f8712 0x49c5c58e468713 0x87c30c50d38b3e) (w 0x87c19250d5865a 0x3c1e7838712a1af 0x33cc44250d985ce 0x43763688614a1b7)))) (q (q (q (w 0x293286fc67917ae 0x1cc83350e188ee 0x49c4e7883aa1c7 0x2004872c9ad0b1a) (w 0x1ad2873c8b3114e 0x4a43c050e98536 0x43b60938f60a1d7 0x43be149829b0c29)) (q (w 0x1ada878c0f502cd 0x7ac85550f384e2 0x43d61f38ccea157 0x2c1a504c3e71411) (w 0x1e0287bd0350db6 0x11d435a50f981b2 0x4547c544758902 0x351427050fb839a))) (q (q (w 0x216c2b450fd87da 0x15e422447e38fc6 0x30b287fc57110b7 0x18344505101822a) (w 0x440e1c2873a8c1b 0x532395c72b1141 0x130c2728503084e 0x354e6a985c4a20b)) (q (w 0xccc38287011301 0x96612c8360a20f 0x44261ac82050615 0x12fa7efc7651fbd) (w 0x101456b4aa5954a 0xd04450510b87d2 0x437c6348a6ea21b 0x443e11b862ea1bf))))) (q (q (q (q (w 0x44461cd839f04c1 0x159456b51138662 0x2a6288ac0d50aba 0x24cc4c6911785e2) (w 0x11cc23e86aea233 0x44761f18440a237 0x11021c8c7270721 0x1cf423e911f8e4a)) (q (w 0x11f43f151218e7e 0x448e39e873f0e4a 0x442c40187251141 0x31426183e707c6) (w 0x44960e487929007 0x448423981ad0b85 0x1c9c19d873ca24f 0x157c8938e4ca253))) (q (q (w 0x1a342f48f6aa24f 0x10143ec512b8c96 0x15a6229856910ae 0x101420487e50bcd) (w 0x179c3f2872a8bcf 0x1c0419b472b880a 0xdf41c387da8fb3 0x6b40d387d690af)) (q (w 0x15041a088048faf 0x447688e84e08683 0xbac395910d060d 0x139426185e72216) (w 0x15642af8e4d1ef2 0x442a2f3c4050986 0x3de2395c3e30816 0x1cac2208503024a)))) (q (q (q (w 0x442e06284c307c6 0x4332896c59d0b2e 0x11d429e87e308ae 0x4336092850288eb) (w 0x24cc4b68c4d1219 0x31364c6894511ea 0x4172054c1210151 0x1a34822512f8d1a)) (q (w 0x1d5a822c6fd0bd2 0x2a898c7010742 0x102c8665133825e 0x44d65598c70a19b) (w 0x26341788c5d16fe 0x247c47a89771266 0x44560619114a26f 0x10f2675c12119d5))) (q (q (w 0x2fc41ec5139801e 0x6241de513b83f2 0x113c89c418d831a 0x4436176910ca27b) (w 0x2d8a89fcb630631 0x7e489d83dd054e 0x7e4481513b8ed2 0x44ec3ac514183d6)) (q (w 0xe043ef4bf197e2 0x450e88a84e4a277 0x2d2289fc213227d 0xbc4732820d06d6) (w 0x8c43298f6ea28b 0x452605c8dfaa28f 0x2cba628c2e718a1 0x31447bc514b9546)))))) (q (q (q (q (q (w 0x453e1b5839ca29b 0x38ca8a8c3dd07be 0x454416382d116c6 0x452e261914aa2a3) (w 0x23d475780cb1a55 0x37ec8a580b912ee 0x4556168839ca2a7 0x247a8abc3d907be)) (q (w 0x454c8acc8f501a2 0x84433685fea2a7 0x454c6fd515b8cb2 0x17602e843aa2a7) (w 0x2fc63b481f917e1 0x2fc48aec58d12d9 0x45025f8c5810172 0x442c270515f81ae))) (q (q (w 0x22a44538a0b135a 0x130c2ce85970e26 0x2fc68a98bf1123e 0x1964108866d0c09) (w 0x37ec5f8898ca217 0x1a543a94bf1928a 0xc541b486e50dd6 0x454e10a8eaf10de)) (q (w 0x45861ce8a3b07b9 0xf7c1ec839b1475 0x4536261914c87b3 0x140a8b1c7a91ee9) (w 0x45460f87890072 0x140a8b2c4c3017e 0x49c5c18ceb2196 0x16742cb84410706)))) (q (q (q (w 0x20045f889330b2f 0x6445389ad1166 0x1c344548a0b09c2 0x13825f8cdfb0986) (w 0x2fc42618a0b07c6 0x3c4a5f8c70d1152 0x183c11350cb8c9e 0xd4c1ac87de8c1f)) (q (w 0x23ac0688916a2cf 0x2c1b48994a2d3 0x451c4bf516b8452 0x3d7a8b6c4030812) (w 0x2fc48a589772292 0x138c89684e097e3 0x22a44538a0b135a 0x130c5f8870d123e))) (q (q (w 0x44b6205850297e3 0x2b328a5c5e50be9 0x35c4714acd8936 0x1d62598cb3111c2) (w 0x4a4896516f8cee 0x45c603a816aa25b 0x7b40fb8ca5119d 0x130c61e51738382)) (q (w 0x53c03288dc987b 0x1ed408d81c103e2 0x3c028bac7131166 0x3c0669587691cfa) (w 0x1abc44a86110d15 0x3c044a28b8322ca 0x33c8ba8fdf130a 0x26b444d84e50172))))) (q (q (q (q (w 0x114c40087b51416 0x229c4578457089e 0x1c4c3f188b31152 0x25b44868c3d08f6) (w 0x13ec26e893311ea 0x155c2c0870b0986 0x3e2a23dcbf10a7a 0x32c08d868b8386)) (q (w 0x11ee23d893311ea 0x11ea61ec3511179 0x1da473e447b8b1a 0x39f60778f3706da) (w 0x140c06a872b09c9 0x282c4d6859719d6 0x22cc45488a71002 0x432a2cbc3830e26))) (q (q (w 0x1da48a84f01842a 0x3f7e0fc89449e6f 0x7b448685650b2e 0x49c5f8853d0986) (w 0x243473e8944a2cb 0x10489c80da9cfb 0x2e0c67584e50a06 0x200450589ad1052)) (q (w 0x22cc45488a71162 0x114c73e83830e26 0x155c26187e3089e 0x251206dc1270286) (w 0x36c2b285971e6e 0x4574499812722ca 0x14f4261847b0b3a 0x374a06dc58d17e2)))) (q (q (q (w 0xdc45b3847b950e 0xda22cbc70105e2 0x11ee538837108f6 0x45125b3c70105e2) (w 0xda452e4b838ed2 0xc6252ec3a7150e 0x2a1c1068e7d9f22 0xbc454c832f02aa)) (q (w 0x8bc54c4f918e02 0x8340398e7ca28b 0x459609791449cfb 0x251487d80b916cd) (w 0x43ec4a24b679706 0x2d9c48680cb1706 0x35b47db4b6791ea 0x4241958fa30cee))) (q (q (w 0x8225c1c21f0e02 0x267427285f501aa 0x1d6c63a887b1416 0x17945c18c7104c6) (w 0x3e4410f823112fe 0x7b44518f5f0986 0x50c18d913703f2 0x54c8a2800a9adb)) (q (w 0x1f246b680e301e6 0x7b44868565193e 0x2fc48ae8b6705e2 0x45aa0a9c0db0b02) (w 0x3ef44c9832f0256 0x1c0417880ef14ba 0x2a1c73e800a993f 0xbc454c832f0256))))))) (q (q (q (q (q (q (w 0x16c76f4a998e02 0x31d420481611102 0x87c118897f1706 0x3ef445183e71532) (w 0x50c18d84c3226e 0x45940054a99993e 0x3cdc54c80e301e6 0xbc48ae8b6702a6)) (q (w 0x458206dc58101b6 0x1da48ab836706de 0xd9e2c6891682a7 0x30a206dc0db123d) (w 0x91a54cc4031eee 0x1bbc59e82110c06 0x1b41968333150e 0x2acc00583e1045e))) (q (q (w 0x2e407080ed09ca 0x4bc53546038e02 0xb2c16a826094d7 0x11d6160847496cf) (w 0x9945c1c3871499 0xc2c41988bd05d2 0x1c344598795206a 0x327e0e3835b01ae)) (q (w 0x54a6b6cf7909c9 0x26b4882415383e6 0x22a445387b51416 0x34438981151166) (w 0x1a2a73ec8f501b6 0x7b447e468b822a 0xb445914edf83f2 0xf6489883dd115a)))) (q (q (q (w 0x313279bc7690742 0x39f40a1915d0b6a 0x45b423a89849f23 0x10f43bf879d00ce) (w 0x36406290cd086e 0x1f8c227845309ca 0x14f426189330b3a 0x22a450581430b6a)) (q (w 0x22c441488a7135a 0x3e4438988af1136 0x2fc406d915d1cfa 0x39f47ef915c88eb) (w 0x327e2ce8c9e9cfb 0x159406d853d1cfa 0x251273ecbf108ea 0x16044998f379e6e))) (q (q (w 0x36c0c1915d05fa 0x159464f8e7d08ea 0x36c5f8853d08ea 0x1f3c30788a088eb) (w 0x3148a6877f100a 0xe3422984e501b2 0x1f8c19185030726 0x14f42ce812713aa)) (q (w 0x31448ae85b517e2 0x22cc40082e70986 0x229c4d688a91416 0x183e06d84750e26) (w 0x1f0c45085ef0415 0x2a43c4877b100a 0x6c1ab818706be 0x35c51f830709ca))))) (q (q (q (q (w 0x22c43ca8a0b0c1e 0xb9c45988a9114e 0x36c23a871318a2 0x2a65f8853d0986) (w 0x139206dc2151691 0x2a44c6418795d2 0x11d688088f48153 0x1c3445888671765)) (q (w 0x201620d86a08c1f 0x38fa574c0a908e9 0xf9c2f34bf185a2 0x38fe2488752993f) (w 0x16fc73ec1c11f95 0x37ec45880b910ce 0x1c2c27d84dd0e1a 0x2a1c8184f918b6a))) (q (q (w 0x30b40848f909f47 0x3e8c0f58bf09f23 0x424499890d0742 0x3e442b08945185a) (w 0x2fc60548ae9208e 0x1e242f783411141 0x101464f8fd88683 0xd022f3c4c30bce)) (q (w 0x139418483071dd2 0x3bc52e89928683 0x24cc486891f0e02 0x327e1068b4894bb) (w 0x30b4093810914b9 0x2ba45f8860f0ac2 0x282c2f34a5d8152 0xfc45987951152)))) (q (q (q (w 0x229c4d684ff185a 0x183c52e84c30e1a 0x2a2f3c0a917e2 0x451252ec0e701f2) (w 0x18c40054bf185e2 0x1b403a807311ae 0x290615b8a40a063 0x3d3c866c2f90015)) (q (w 0x3ef40b08c2900e6 0x7b426189110c06 0x311c32786008c07 0x2d042048215125a) (w 0x2dfc638510187c2 0x138427f910105e2 0x22a44538a0b135a 0x452408484c30e1a))) (q (q (w 0x1d944c25101985a 0x30b40939100a28b 0x24ca880c91f0152 0x2bf427f5149a266) (w 0x25fc63a84091102 0x44dc88c821f0462 0x42426181431266 0x44de57480a9185a)) (q (w 0x3cc4998cb32231 0x30b4084913701c6 0x2a482380a915d2 0x10143959142a233) (w 0x23e489bc55d0986 0x282c4d684ff0c06 0x130c38688a9114e 0x42448b8125023e)))))) (q (q (q (q (q (w 0x2ba48809119185a 0x30b409380a90bce 0x3ddc4b346038152 0x179c4b648f992d2) (w 0xd641028304922f 0x44660238246a203 0x25fa8a1c0d111e9 0x3d3a8a6c75b1eee)) (q (w 0x50c626515d85f2 0x179c05480d7208e 0xf722f3cae90c06 0x31363b483a105a2) (w 0x16ac17b88050ea9 0x3cdc45683771646 0x455c1d08aa9189a 0x2512402c9330e02))) (q (q (w 0x30b40848fa3189a 0x26ea554cfdf1266 0x139400d826d0682 0x282c51f830709c6) (w 0x22a445381210f2a 0x1c4c6288c2d1166 0x130c2f38aa905ce 0x2ba448b86030152)) (q (w 0xef415e88568bcf 0x2422554c1d11066 0x10248b98907228e 0x23ec7d1826310ae) (w 0x2aa2626c40303da 0x2374554c2b922ce 0x424626816100ea 0x2e438988b3102e)))) (q (q (q (w 0x3643c0878701ae 0x13fc09380c5007e 0x130c38988a7135a 0x2ba42f380a9185a) (w 0x24ca48bc603122e 0x100c2048ae9a29a 0x26b427f84c309ca 0x130c48b80a9114e)) (q (w 0x313638988a91416 0xd0400d83591375 0xb9c0908a3f060e 0x245c27184e5189a) (w 0x282c4d684ff007e 0x22cc45488a70f2a 0x180c2f38713185a 0x2a64c680a90986))) (q (q (w 0x28ba1a0c2f11e9d 0x21522f3c3810576 0x89a301cf4f0dde 0xbbc67589178526) (w 0x31361f4843885df 0x3da2628c59f0151 0x314423a4f378462 0x44543c4911c88eb)) (q (w 0x3e42061c0d50186 0x7e44b681eb122a 0x444a06acc5108ea 0x24cc1788fbd1562) (w 0xc64109820d1472 0x2ac66498c2c9473 0x2a1251cd0471471 0x2d8c558839f18aa))))) (q (q (q (q (w 0x35405487351472 0x2ba206ac47518a2 0x157439584090242 0x139427f8403121a) (w 0x22a44538a0b135a 0x130c3868c2d1bf6 0x11d406a80b901de 0x35648f894518a2)) (q (w 0x44e21cfc3e9206d 0xfbc34384e5094a 0x1f543ee877f112a 0x184414b82270f9e) (w 0x1cfc83b872508fa 0x282c1c28a2d0242 0x22c441489db1152 0x26b426184ff007e))) (q (q (w 0x2a4616870d114e 0x2fc067878887df 0x28e6340873a88eb 0x2a16119864f0499) (w 0x448a558c44f0879 0x30c270902b227a 0x2f1c1c58725073e 0x20a44ed88a91416)) (q (w 0x29427f803f1162 0x26b4261859b185a 0x50c054870d114e 0x40c2061c0d518a2) (w 0x2b3c2558bc7148e 0x59c0e0800f002e 0x14cc7e5902b09be 0x30c2da8ea10c1e)))) (q (q (q (w 0x267438584fb09ba 0x22c443389db1152 0x30b427f803f0212 0x26b4261814318a2) (w 0x2a406a870d114e 0x47c89b91228187 0x183e01f85338716 0x183c2da8e7d0b85)) (q (w 0x37ec27284530846 0x1c2c27d84dd0186 0x219c4ed88a91416 0x26b426184ff1162) (w 0x30b4084870d114e 0x30e05480d518a2 0x13fc01f89db0a65 0x114c61688a7135a))) (q (q (w 0x22a450584c309ca 0x2a405c8dfb0e1a 0x2e427284231762 0x219c4548a0b0186) (w 0x130c62884ff1162 0x35438688a7135a 0x23941a088ee8187 0x30b408484091f12)) (q (w 0x229c4d684c309fe 0x35462880a90e1a 0x85478940c38186 0x31441f780c28847) (w 0x2ffc7a440c381aa 0x1cf21f7c7051eee 0xcb42fa83790da2 0x40ac1188919002e)))))))))) (q (q (q (q (q (q (w 0x267489b8c291532 0x424061891113b6 0x229c4d684ff007e 0x130c27280a509c2) (w 0x30b438688a91416 0x14ce0a180a918a2 0x30c2998f8911c5 0x2cf206ac0a901aa)) (q (w 0x26b426184ff1532 0x30c488870d114e 0x276c0478c5101aa 0x2a438688a7135a) (w 0x30e3b88b0e811f 0x435206ac7711289 0x19c558453386f2 0x50c1c58aa92242))) (q (q (w 0x229c4ed88b3102e 0x183e38688b11052 0x1024471c23112fd 0x4482488c379065a) (w 0x58402d89111562 0x1e243ce860f1dbe 0xfc3bf87870f02 0x2e406280d701b2)) (q (w 0x276c41484e509fe 0x22c40848a0b135a 0x1c3461688a9114e 0x314404780a90986) (w 0x102460284fe8c1f 0x180e32986029223 0x2a2c0f48aa911a9 0x1e043c491271206)))) (q (q (q (w 0x36401f8fcb0f0e 0x13fc05c80c501ae 0x26b44ed886709ca 0x22c408488171416) (w 0x30b445988a9114e 0x130c27d84dd0e1a 0x314404780a90e16 0x1392307c9330c1e)) (q (w 0x1c344548a0b2286 0x183e307808f0986 0x15a447187251abd 0x47c89b45698b6a) (w 0xfc08484090ad2 0x282c4d689db09fe 0x1c3461688a9114e 0x183c62880a90986))) (q (q (w 0x156408f872a8ad3 0x183c1f3840911f2 0x26b427f84030ad2 0x30b4261870d114e) (w 0x300439f456998a2 0x15a62b489328c1f 0x1522395c7d11061 0xe7c89086d50366)) (q (w 0x13841f1859b1006 0xfc7bc89db018a 0x130c27189ad09fe 0x2a43868c2d114e) (w 0x23c2b48aa318a2 0x1526136820a8367 0x22722b4c44f086d 0x166e38988b31002))))) (q (q (q (q (w 0x23e0d9808f0152 0xf6460582c717ed 0xbc443640a983d6 0x3fec5018c748367) (w 0x195471a862e87b3 0x21b65ff862a9007 0x238e48580cb11e5 0xbc44c5870108f5)) (q (w 0x23ce7478ab288f7 0x59247ccbfd0c5d 0x3ed2485c1ed0a62 0x1d8473249198cb6) (w 0xbc423d8b7f131a 0x25ba523c08f123e 0x8a419783a7174a 0x11ec37d831306d2))) (q (q (w 0x2da435a4a9985e2 0x291c54c83669547 0xd9e2c0808f09f6 0x2a523c08f1311) (w 0x2a662f586f3016a 0x325c64182310696 0x3d7c5dd81b306ea 0xbc45bf83130df6)) (q (w 0x2e45238ae30426 0x32c47b4aa98766 0xc6c62c8ab5121e 0x2aa448f4ab58172) (w 0xd9e05c859f06ce 0x1b44554c75b0be9 0x2aa44bb4ae992ee 0x3d7c5748bc69553)))) (q (q (q (w 0x2bf44648ae30406 0x4244cb884b133a 0x2e437d873518b2 0x247c1b38a470766) (w 0xcbc1d3898c86cf 0x1bec18983690452 0x2ba6178808f08f6 0x32ac4c5913511c5)) (q (w 0x2cf605c82f116fe 0x320c19782311531 0x2ad44518c71150e 0x1bec5718b7f0426) (w 0xbc47af8ae9167a 0x2ad61d980b9011e 0x247a59ec1d51c15 0x25121b3c367156a))) (q (q (w 0x2ad6178831306da 0xbc45bf911318b1 0x2b8c1098ab29853 0x32c69588fc985b) (w 0x2ad46148c2d11ea 0xbc44c486fb0626 0x30b648f87350172 0x30c45598229227d)) (q (w 0x11ec4a188e318f6 0x11ee17880b91316 0x60c1b68597128d 0x32c55988e68b2f) (w 0x238e4a388fd18e2 0x238c4c5cf9316c5 0xc4c5bf82130b2e 0xbc423d86fb15c6)))))) (q (q (q (q (w 0xd9c616891f0172 0x114c3f14367811e 0x3a842b08a0c88f7 0x1b445e245978986) (w 0x83418848e38906 0x2f165f08102941b 0x2134616c12b2291 0x37e457183690426)) (q (w 0x1bec178831b01de 0x1cfc2a188e298a3 0x6e40de8bc70722 0x1f044ce88c9077e) (w 0x214c4258afd102e 0x30645fa8997039a 0xcbc1bc88f512ee 0xd441b482890452))) (q (q (w 0x3d7c57183130406 0x314437d82f109f6 0x446409d48e38e6a 0xda4114832f0546) (w 0x315618786fb05e2 0x1e8451280950119 0x120c22984410fc6 0x139439f8543053a)) (q (w 0x23240a481b9037a 0x2bf43da87c11416 0x2fd44cb88531096 0x23d4261859f039a) (w 0x4ec0188c8306f2 0x13ec08488e301ce 0x291c628818306ce 0x8bc52e8c28811b)))) (q (q (w 0xbc439a808d0666 0x3152046ca470df6 0x328453f409581ce 0x260432a862f0bc6) (w 0x2ff454389791cce 0x83409d8c83045e 0x2545a480db0406 0x1bec17884c309f6)) (w 0x48381ce 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(29,572010483352567861),(33,128450951049373550557331463),(44,1008923427472842905),(46,12101532530699875262471),(52,7969714099905612619911),(68,85771571437601),(70,3712129139217501356532973508763700),(71,66527433515093),(74,5050849886774577378680583014768789),(84,1153027619761135769),(97,8892344059559316553885),(106,141303419248704),(109,125906699346101),(111,25389360799403214108672004),(158,117659959230615),(159,954848893111279751),(160,77077544414117043620905126),(169,140202833617053),(184,2878034374362090676251),(188,9224371956933029240979),(194,1144037465621504206),(195,31435207625812043773804564),(198,11806335077677747380245),(217,74356022280282247464714388),(274,2140065532221906542598),(287,901327947130241644526205239364),(288,26296165952668867930267652),(289,9408852905719624155286),(300,2361457992901016780828),(319,8892402627796626940069),(322,8744747577974843482260),(323,71333560125763489279221905),(330,1396146124410445839),(332,1153054008711544992),(335,126941269622481847775969294),(341,53199193175658590463164552),(348,175926222905361),(364,1148550411634352305),(369,8855301951524280041616),(375,93702598165064096694820870),(390,77380144799411770892746909),(403,5313207285964377669664),(406,104465886920854),(410,2892057),(416,127005875413142),(417,126035017979635242799349786),(434,13577312602188096593959),(435,6751976753173402910741),(436,103915996954781),(447,1819524072808636460),(452,7748766872050630666602952947974206),(456,210015244501051),(462,140200686117036),(463,3320796782121629925382),(468,864796144030826669),(469,139650863194294),(471,140204444491992),(476,240188780329896536974230421536),(488,14093884491595489370191),(492,3800484190580791099414),(501,1589822351347335190),(503,9372026980363983577262),(525,1148544911525994674),(529,1044962122512498869),(544,224306412503116),(552,15385052987366054699085),(557,129661279064764051601522700),(567,16108069005),(570,1842018978516606982),(573,3542193746400837672988),(575,1860056472676393039),(577,2776691893986616827397361442005856038737846292),(578,124825649582289029129879566),(580,1153061706366836926),(606,131956429430928),(607,1071984270166769830),(614,14757823148216879308818),(630,1076457079710187656),(631,70126147164367078200475797),(644,9187550532977523703905),(648,14966907031),(650,999917878962077846),(653,11363568183911840456729),(665,886420382019098321365909422143),(674,118761551470739),(676,1315106070867517444),(682,9408852908469007302810),(692,12101532537847171039300),(697,121510330744989),(715,38386973832974677137661972),(717,4686017987457581506613),(729,1121524414682103879),(755,4464621008333423632416),(769,1085494517078352022),(774,124826092380720636409298983),(775,7748194936498224836865985079623724),(781,96218475806852),(783,29319661241973535297241117),(784,619042261483807790925434208406),(786,1153058409375522969),(790,140204444623077),(792,125906229338259),(819,7464206541841990624533795696132172),(823,633898146676441616215547707565),(824,8560320698774472466596),(837,4464580488029660192788),(843,38387896287281850679427097),(850,633902075796053850299794063534),(854,490941842843090993),(864,9482747976103174250632),(878,1724945734069534770),(900,1035894441057640470),(917,162184005533772),(920,9076816018191502762162),(921,9408884439712303276198),(929,9482775003198496850098),(931,131951059804241),(940,1153061708313116862),(941,15301517381),(957,213856219611140),(958,12544488584996383768596),(959,216055242866692),(960,218254266122244),(961,38386973855493776128655380),(962,124824616366432827151122451),(963,222652312633348),(964,224851335888900),(965,7748447747163028619411),(966,15384967400829044949012),(967,38386973832974677473402909),(968,34155733486841473364394004),(969,12986944728738130296861),(970,3547445),(971,1860039978257006617),(972,213858904293420),(975,147890354372684),(977,3763397025106856566790),(978,128452426897000134244352014),(980,13208337187768711176199),(983,3449113),(984,1265568675265019912),(985,3514649),(986,3547417),(987,3350811),(988,3547421),(989,3383583),(990,250092300902524068196025344022),(991,3514655),(992,3547423),(994,3219749),(995,3252517),(997,3350821),(998,3186983),(1000,3252519),(1002,3350823),(1003,124826092151012864009969687),(1004,9408695262138332397718),(1005,217707194990636),(1006,216060075294796),(1007,222105241501740),(1008,224854020571180),(1009,3542193746400837730332),(1010,222657145061452),(1016,544991085618315332),(1018,2140029502323630850052),(1019,26297162157928486757777430),(1021,3137847),(1024,3547447),(1025,75264709109550704324034694),(1026,5192928275964061779741942173138998),(1027,2250764014361342476316),(1029,3350845),(1030,1040435979809554582),(1032,19647332235247982129446932),(1035,3547457),(1036,3318085),(1037,544992186069606422),(1042,3449161),(1043,3481929),(1044,3514697),(1046,3800484190580992409622),(1047,1387163114612752404),(1048,217709342736460),(1049,4464580475937112850464),(1050,4686017987456105054240),(1051,85766269542453),(1052,762589200042650530362150666244),(1053,1396163717603188786),(1054,8560329705973257527462),(1056,103366375415941),(1058,3514709),(1060,1108016912255041711),(1062,1107986125795221654),(1064,6937193211099269804917620864696407),(1066,1044962122311188663),(1067,217707664891948),(1069,1013431426824650909),(1070,1950092727203282966),(1075,3514721),(1076,115767265224433358701256726),(1078,5152341178370962201361576002699430),(1079,8892362073407935971476),(1081,126034501659974905484714052),(1082,3481957),(1084,3383655),(1086,3449191),(1087,3481959),(1090,4132561614353581309996),(1096,77380144857964065217847501),(1101,3481969),(1102,1396185709312139317),(1104,1860053722890649650),(1105,9408969986663605567636),(1106,4464580473187864035348),(1109,3449209),(1110,103915929854108),(1114,4464580473187998277652),(1115,99516809379987),(1116,125906229297299),(1117,1148518522240204950),(1118,4464580475937247166496),(1119,1396146124410372121),(1120,572023677492101152),(1145,7969817686545802666135),(1148,609136625549358419929361334407),(1157,9187491944945446731924),(1160,31435871762645741942112264),(1161,1121531562716471449),(1162,85768417288277),(1163,1324114369768120326),(1164,140204444524769),(1166,4868332964280174423327107244474504),(1168,1445708812874547232),(1190,1026937271394050132),(1210,999917878961823879),(1217,999917878961578119),(1221,9076667382909313130674),(1223,1400655222267109405),(1224,1540287703718486098),(1225,1107989974220185750),(1226,103366241001605),(1227,1540282755446382614),(1228,6383316631413488566420),(1229,1720444882952806462),(1230,3416421),(1231,279807698323500494243930701892),(1232,28412966809682178847457288),(1233,1540284404713701401),(1234,11363577188362718978073),(1235,11363577188362450542617),(1236,869294245831483545),(1237,9408812373322977894598),(1238,3383639),(1239,2810185),(1240,886458763716739087168616841238),(1241,3383607),(1242,1396185707164516377),(1243,25691961310803128658108438),(1244,1747451633954234372),(1245,3689546993467687747588),(1246,1071984270166614182),(1247,10330568524683647590420),(1248,14093884496544566927422),(1249,1153061708313116883),(1250,66498963579883003948712076),(1251,19647258394216945212899336),(1252,1396183508611162134),(1253,115463853326531619990200342),(1254,12655038443398636167190),(1255,1540282755446104086),(1256,8117540287063797244038),(1257,1396149973036736534),(1258,1396163717401862197),(1259,9408839395470833500310),(1260,99516071190662),(1261,3383679),(1262,1540278907021344823),(1263,572004987136622647),(1264,141303955062848),(1265,13208364209916567396422),(1266,25703686248),(1267,3137657),(1268,59152937982236026147248892085931458596),(1269,31133566520768538924982354),(1270,136904768675993),(1271,33854018585810625662386222),(1272,2892119),(1273,3137889),(1274,1540281106178916377),(1275,1544781406935744532),(1276,77077323035185857238147232),(1277,240188780772708476631948460052),(1278,1855536379099480096),(1279,111225640025578959729721392),(1280,141295700869184),(1281,2941271),(1282,3210026235790281318420),(1283,2287643992259098345492),(1284,13134550210373489418276),(1285,3416405),(1286,103366241173677),(1287,2629753),(1288,544988887400448032),(1289,12654903335411828523040),(1290,1535780805421957152),(1291,1860056472475123774),(1292,1589840494832894014),(1293,62870046267194771252543621),(1294,14130642861308592652320),(1295,25692699239112873404039188),(1296,115465033918161135642271766),(1297,1153054008711561404),(1298,38386973832971928358617110),(1299,1589803657367797780),(1300,2531449),(1301,544983389372448788),(1302,14093884496543291547703),(1303,544971293200875552),(1304,38386973832963681350451225),(1305,38387453479834795660148768),(1306,2629943),(1307,102266729513125),(1308,14093884496544566591535),(1309,12953534641),(1310,544965795038658580),(1311,1387138925356941332),(1312,1441256895997812768),(1313,136905774579798),(1314,136904768684215),(1315,136346421878869),(1316,117108257234996),(1317,84122639433780),(1318,3320765255823988736044),(1319,1148550412171165868),(1320,140754200305879),(1321,118209782366343),(1322,140754200232119),(1323,103366241001619),(1324,117110606307475),(1325,117110136283270),(1326,99516339626118),(1327,1107986125593690175),(1328,3088693),(1329,990910129817165977),(1330,1148522370866495638),(1331,1148524020133937302),(1332,3449175),(1333,104465886814343),(1334,1107989974219931795),(1335,14093884491596093440062),(1336,103366375415956),(1337,105015844151461),(1338,3416373),(1339,594278926303732231058777817224),(1340,1391662868097286164),(1341,25692699239113973116993556),(1342,12581165904211053658180),(1343,257522057164249056065618214932),(1344,8855464059666629992472),(1345,1071984270166769847),(1346,1040457419010932871),(1347,140200551833772),(1348,29319845709414273399390228),(1349,725165861937872960),(1350,36573843258872980180303901),(1351,21542936680),(1352,4464580475937247068192),(1353,4464580490782197825556),(1354,1720444882952871998),(1355,116010759012502),(1356,619044377067125629631910166660),(1357,1531270607113969684),(1358,140204444418241),(1359,1144019321397624999),(1360,72846562326919316090921136),(1361,13023910283276955811888),(1362,945856316234855744563084771390),(1363,1044941228570157192),(1364,13135108658377423233060),(1365,115465033918152339079282710),(1366,2287643992258964013076),(1367,968374537145335958),(1368,12101532537847171022856),(1369,100615582834820),(1370,824258248148418624),(1371,215421214167891416914290016281),(1372,1860016886029533206),(1373,1544788004810915872),(1374,11437553318590417354790),(1375,1855518784765788192),(1376,972861642218995733),(1377,7969714102104837128325),(1378,9224412492627606724791),(1379,1387154318989631508),(1380,3137879),(1381,38387896287282400838008919),(1382,1477295585937391686),(1383,31435650401713008196976648),(1384,34155991763780351859884040),(1385,31435650401713008331194376),(1386,314473646016451012195346997273),(1387,3320765255821304053764),(1388,130306356584580),(1389,8855482116403384385732),(1390,1080994218267738248),(1391,1130507422466949268),(1392,1387141674270367780),(1393,100617461989524),(1394,12618144956902162448454),(1395,2793801),(1396,453140764064730983749097545813),(1397,75264709114053204440154264),(1398,29319845709415373716619296),(1399,8892267480221696008334),(1400,11806488200064608370720),(1401,99517748903997),(1402,886458763716739078921877053478),(1403,1396149973036736550),(1404,13825794191),(1405,38387896215219308503482400),(1406,3514711),(1407,2810167),(1408,69824827531319),(1409,100617327837351),(1410,11437553318590417379366),(1411,12544222866021097578525),(1412,140754200363239),(1413,9408961004756541432034),(1414,1387199398496583700),(1415,9445818439364641030301),(1416,1026926273861558336),(1417,3579091735399373381661),(1418,1540282755446382662),(1419,1585329197751697440),(1420,9445818464106941382829),(1421,1544788004811014176),(1422,1153058409375523029),(1423,1400671166997774358),(1424,9408924972660719100111),(1425,140204578291884),(1426,1445673074249875476),(1427,29319919505397767626555414),(1428,1396151622304178214),(1429,1261090910939324424),(1430,1585329197751713809),(1431,1531279404817883218),(1432,810733705034899477),(1433,115457101791187840623108118),(1434,9445818464107210014801),(1435,77380144857964065150337196),(1436,9445818460804647608401),(1437,9076816018191838306482),(1438,29319919527919614859681814),(1439,1261090910939324436),(1440,1026920776303419446),(1441,8191327264458348617881),(1442,8892393620595224207441),(1443,4686017987456105152544),(1444,103366375415972),(1445,1950092727203282982),(1446,99517815898244),(1447,103374594950228148538884118),(1448,127006076666023),(1449,1040435429919482013),(1450,11363577185613537116185),(1451,130306356584585),(1452,864795044384964763),(1453,31435650392705808942235656),(1454,29319587432472643843104788),(1455,12101573076292473503812),(1456,19647332181193240051105812),(1457,106115557138606),(1458,8560320698775009263749),(1459,16174760113),(1460,3023201),(1461,1589827848435712068),(1462,31435650392705809076748320),(1463,34155881083315910609518624),(1464,12101573074642400837702),(1465,141304358969456),(1466,141303955308656),(1467,8855504636049312227461),(1468,1261038134381191188),(1469,2531609),(1470,1607842246945194052),(1471,99517749108884),(1472,11363577184513824161817),(1473,27203708975713965157335084),(1474,1860038328989687878),(1475,12138101729434332725256),(1476,31435207625806546081054728),(1477,15237582613718174720022),(1478,4685909890619016650777),(1479,66497856775238581375606917),(1480,29319845686869884097691656),(1481,12618144956902162473030),(1482,864776896871931929),(1483,1720444882952634419),(1484,27808430103891370167156756),(1485,12544222866021097775172),(1486,1261025489527668741),(1487,1396146124611698710),(1488,972894631594008597),(1489,1481701871268839432),(1490,139652338819167),(1491,10330415389651463372805),(1492,117112149426308),(1493,136904768676053),(1494,1540340480477945881),(1495,117661570228391),(1496,1585320400987488321),(1497,1585320401457348673),(1498,3579060207452397240342),(1499,1107989974219931699),(1500,9224480046622218576019),(1501,7084410011351044554900),(1502,1585336894333091872),(1503,1121531562716569753),(1504,990910679572709445),(1505,972895731307806868),(1506,64685353471515028584833170),(1507,1720444884831887425),(1508,9445818464106941358256),(1509,1540300898461999129),(1510,13208364209916567248966),(1511,124825649627337670324174870),(1512,9445602264933125587089),(1513,9445881489759759761553),(1514,12101573076290661195793),(1515,14093884496544566927454),(1516,3137895),(1517,1121531563320606945),(1518,136905372786913),(1519,139650863194285),(1520,117657945956485),(1521,1261043631469543432),(1522,1535784652907249672),(1523,74357239914028594649227462),(1524,9445602264932655825053),(1525,9076811514592278274246),(1526,972895730301067411),(1527,968374535333134468),(1528,1148518522441351303),(1529,9408965501208202059959),(1531,106115557081245),(1532,102767107247278954608328724),(1533,257515709270439689015296950280),(1534,1107994922022486151),(1535,1144046262788087982),(1536,38387490413869084560539692),(1537,15237479035876493942822),(1538,1544791851490902024),(1539,8781695141208258961583),(1540,1148550409084117152),(1541,9445602261084499345565),(1542,13208422760010325221446),(1543,77380144799411771631329440),(1544,77380144799408473029337248),(1545,77379554476576516559077533),(1546,9076870067985174544455),(1547,17046429783),(1548,17047404639),(1549,972865490711134341),(1550,136904701681880),(1551,1261055728781828104),(1552,9445602264932722991264),(1553,1040435979809603759),(1554,3088727),(1555,4464580491881843572758),(1556,9372053975570247237780),(1557,1585320401457225760),(1558,824242854582845494),(1559,9445602263833748177041),(1560,1148524020133937318),(1561,9076811516241478590614),(1562,7221082576900328431826064871538724),(1563,103366240837765),(1564,136904701575351),(1565,9076843046387410083975),(1566,6973414252596089569312),(1567,7969952822025031950489),(1568,9445881518900173889726),(1569,124807187701924),(1570,12101573076290526912520),(1571,124806717800596),(1572,968391031027835033),(1573,77380661420849018577494191),(1574,12101532533448654258181),(1575,9408852906269715513494),(1576,1121496924677185689),(1577,1040432131183132807),(1579,13208364209916567281702),(1580,76775866208404963610247316),(1581,864795044049420444),(1582,1031423832416747653),(1583,13208364209916567396390),(1584,1040435979809628310),(1585,9408852906269715611798),(1586,23958855784),(1587,113945243463828613737652292),(1588,100615380787239),(1589,111225861386506744800010288),(1590,77681785949494568201404552),(1591,9408852893623183974550),(1593,13208413748962578186278),(1595,1724930340168548374),(1596,4686022481711024578582),(1597,1148524020133961878),(1598,12101532542244747280389),(1599,532369531816794499237045960839),(1600,74357276694911356073320595),(1601,1121500773102297223),(1602,314470019275912684102266372134),(1603,9445881518900173586611),(1604,9076870068535266418886),(1605,7969952822021810364549),(1606,9113664467040757555333),(1607,572023677492002848),(1608,77380661402831873436532908),(1609,12214525975),(1610,9445818439364506919072),(1611,1121500773102297238),(1612,140754200363191),(1613,9445881516151260635312),(1614,14648255077280829849604),(1615,103366375415981),(1617,1396163717603188789),(1618,36574175475913290428973073),(1619,4464580475937112907805),(1620,99517748904069),(1621,100617461858437),(1622,1144039658134380649),(1623,1026920778719633462),(1624,131956697145449),(1625,100616522317956),(1626,9445818463007429492817),(1627,9408924968811891458255),(1628,1441221704109490201),(1629,15301812329),(1630,9445881489758954578080),(1631,12987016787981905698841),(1632,103366241173637),(1633,3136320334185749331972),(1634,12544240884268098887705),(1635,12101573076292473487368),(1636,3579051200253008257049),(1637,27808430103891370167140360),(1638,7221379674952900441184299689615428),(1639,1032498818955718821412696924228),(1640,9076766473646993752159),(1641,15384967400829514850324),(1642,140754200223957),(1643,477901076598062975933941399685),(1644,17531453733450004876681220),(1645,1720444883154198590),(1646,1837530776884428881),(1647,111225344864159682825683021),(1648,9261373529272213880982),(1649,1585320401255964704),(1650,14094708658023879335961),(1651,4021840617514677665836),(1652,4685909893919564873760),(1653,1396163717401862163),(1654,1396149973036507155),(1655,1531277205727518788),(1656,12987079838376621506589),(1657,12987079838376621940768),(1658,1261054627055607827),(1659,38386973864499874327928857),(1660,1148540514956067020),(1661,1396161518378606614),(1662,29319587351400703724855321),(1663,1720444884026662967),(1664,1823973793681547270),(1665,13208440776058035019846),(1666,14094708658021262041135),(1667,12987016787981436035104),(1668,1396149973036711961),(1669,3137817),(1670,13023973324872827199510),(1671,614090803299736137216784990368),(1672,990910679573217301),(1673,9408965508355497582782),(1674,118209782145156),(1675,1720444884831576111),(1676,1720444882952527919),(1677,7969961822626344386713),(1678,4132561616003654074417),(1679,33853944681723146380099628),(1680,9408924967160811806901),(1681,1396146124343336982),(1682,13208337187768912715823),(1683,544994935452770340),(1684,13208337187768711766095),(1685,106115557138460),(1686,3088665),(1687,4464580457792821968904),(1688,277313379838514087694780465161),(1689,200118431785009),(1690,77380661380308928101482672),(1691,13134568226422474448964),(1692,1783478784793124940),(1693,230284051016056423103342886916),(1694,200664764760108),(1695,1720444882952659003),(1696,141295700803648),(1697,10551960975468025610262),(1698,107598235323386772811522116),(1699,18858582120),(1700,13208413748962577801223),(1701,990910129817288852),(1702,7748752081750438496603893685411872),(1703,108312969494662),(1704,12101532540045589946385),(1705,871612549930657685208952315936),(1706,631424987049895369756034728126),(1707,968378385771700374),(1708,959366236432646278),(1709,22079807592),(1710,544992734885740552),(1712,972895727079120967),(1713,13134824933800324931652),(1714,14610325770565971460142),(1715,7261894951168312449307894763348000),(1716,1720444884026376251),(1717,67707889651730002742575252),(1718,123625209224417008475873286),(1719,74357830281905344559374511),(1720,9408947493957323702462),(1721,9076798001594171441302),(1722,7748194933777994114737284432904236),(1723,1531274456948449348),(1724,9408947495606255362220),(1725,1860056473280430142),(1726,7261652348774667755357265938145318),(1727,8412688192243149996164),(1728,1026939476591943827),(1729,17046446175),(1730,1108018014988058799),(1731,609133602681357536392912240786),(1732,1477288986652753928),(1733,8043753310768959438996),(1734,9408961006405741690977),(1735,2941239),(1736,1824027674583752780),(1737,1783495277937418316),(1738,1121517267924459668),(1739,9408961006405808742613),(1740,77078245480477032680317118),(1741,1080987069898653895),(1742,138000857333908),(1743,9076798001593969074199),(1744,29319919473846178935898120),(1745,609136625549340423124380074134),(1746,869294244891959444),(1747,1445689568937787414),(1748,1589821251701473300),(1749,29319919527918515347783700),(1750,633902378359595187678180262094),(1751,8523395679932774531204),(1752,38387896273767753061204000),(1753,66498484090639526938181777),(1754,77380661420849022000152751),(1755,959366238379032733),(1756,1144046262788169902),(1757,106397573658627413702639648),(1758,1396198901975277618),(1759,1396151622304153625),(1760,886471457437845056170932953120),(1761,574473698178451860763951825030),(1762,11437445232199360462895),(1763,11437445226701466550279),(1764,421967249968925371922678417641454482661380),(1765,13208337187768711651407),(1766,9799082121),(1767,1477290086164463684),(1768,1585320400517718048),(1769,1107989974220161199),(1770,1148538315999994054),(1771,881501563393400308432514744324),(1772,12544240884268098854917),(1773,23690420328),(1774,4464580493531580956704),(1775,131407076188294),(1776,131407277514886),(1777,1013431426489106636),(1778,123709890928846),(1779,8302007727800893161668),(1780,119859250946199),(1781,140754200223897),(1782,3088737),(1783,1585320401456857105),(1784,1585320401456799761),(1785,12986944728738130567197),(1786,1540298699438800983),(1787,100616454529047),(1788,846776247694631065),(1790,25233924199),(1791,38387564200849228427837502),(1792,12101532542245754421256),(1793,126457663250569),(1794,609136020865042665328319053961),(1795,140204444491929),(1796,9445881510650816422063),(1797,29319919527919614859411478),(1798,1540298698834763798),(1799,1044935730676310151),(1800,4464580493531580858400),(1801,74357129233564152391721113),(1802,25233924209),(1803,544997683829129248),(1804,7969808679346279424133),(1805,3468379745756368805908),(1806,9187514495383337353363),(1807,31133418946813199999303702),(1808,4169428084752130506774),(1809,126458804101254),(1810,609136020532996765652402487430),(1811,74357424381469331744276614),(1812,3468280650073100206105),(1813,1612350795918622799),(1814,279807698175895011507852148768),(1815,30528956027997586645581844),(1816,36573843403010710727557149),(1817,9445881489759759859872),(1819,1540282755446382647),(1820,4464580493531446640672),(1821,972865490711117959),(1822,572023680713629725),(1823,77380661420849020725223623),(1824,8892375604550803300525),(1825,140204444623079),(1826,140754200436967),(1827,27649843304),(1828,1062977070912282788),(1829,1153058410315260133),(1830,1837521980522930254),(1831,5903665252851260727429),(1832,1121526065091354820),(1833,9076770979996407218326),(1834,1121527164602982497),(1835,140754200355045),(1836,74357719601440899416244374),(1837,4132561614353581309989),(1838,1842020078028251140),(1839,12654961887705280823366),(1840,272378244514564324466885181462),(1841,12654934865557425012774),(1842,9445881505702342967468),(1843,31435871794169839821815828),(1844,9408965514402811355326),(1845,1013430876867567764),(1846,12101573076290526978065),(1847,267426484283635822124312592404),(1848,1031423832416821381),(1849,7969961830873688367239),(1850,1531279404817883156),(1851,13134590746619634556964),(1852,12617964804669589348377),(1853,2809977),(1855,3088695),(1856,544971292731154470),(1857,554009278781251606),(1858,544969643463712790),(1859,9224480049372071608498),(1860,1387141674270367764),(1861,4990022473165680938130737076519046),(1862,990910679573217413),(1863,972865490979594373),(1864,1121524414145945734),(1865,4464580470437675474964),(1866,887312492832915590),(1867,1261037034668236822),(1868,10330613566177009647636),(1869,1441187618577842208),(1870,12544222866020157857817),(1871,103670074941846170930438166),(1872,106390158035979087915786269),(1873,25692699239116721896177684),(1874,9445881516150320775343),(1875,3375225),(1876,8302025742199402438809),(1877,77077913344508114605703313),(1878,544983389372465174),(1879,125906699329684),(1880,9445881521099398504670),(1881,9445881514501254799550),(1882,11363577188362316300317),(1883,544953148775776276),(1884,8523368657784919343254),(1885,3689610048812018343940),(1886,1544768760739938326),(1887,257522057164172478927826354196),(1888,9076770979996205965462),(1889,8302007716801951219860),(1890,9187491964736656031892),(1891,1121518367436087446),(1892,1396149973036736537),(1893,972894631594926228),(1894,7969880736940317376645),(1895,9408879927867479834831),(1896,9408960992110882447510),(1897,19647332235249081641074710),(1898,1585320401457348633),(1899,1121523865665151129),(1900,1396185707164639257),(1901,1950128461331210265),(1902,8302007727800557535380),(1904,9076798002144061571207),(1905,8191327264457945718919),(1906,1441205211435032624),(1907,1121518367436087431),(1908,11363649242107861958661),(1909,1121528813937500375),(1910,70126147164364328817426564),(1911,9076770979996205637767),(1912,1261025489527685137),(1913,3763342978061292322820),(1914,11363487112521276694548),(1915,8892375584755567239303),(1916,1126035161941164083),(1917,1130525566757953671),(1918,11806208975238779346969),(1919,544953148775776264),(1920,127008962543797),(1921,191870819483724),(1922,1441187618913443865),(1923,4464580488032076357682),(1924,544983388030165042),(1925,77380661308244735987212496),(1926,990910679572709523),(1927,544971293066657824),(1928,140204444549313),(1930,7969714099905612644361),(1931,11806488200064943972400),(1932,77379554490087314971697305),(1933,11437553318590417354774),(1934,11437553318590417379350),(1935,13577312605488242237457),(1936,131957301805245),(1937,9076798003793396162695),(1938,136905708331224),(1939,140754200436952),(1940,38387453493361538668937248),(1941,77380439978843247753199768),(1942,8006846303024618815652),(1943,62871706577752443885592712),(1944,11806353092076257116189),(1945,609136020754362200886062203014),(1946,28110846098320300186370076),(1947,127006345191602),(1948,1441205211435089980),(1949,9076622340864584368191),(1950,9076798003793396162710),(1951,1044962119425228936),(1952,720660063086247957),(1953,7932955736241568268438),(1954,13503584177088541343783),(1955,13208620915095327490118),(1956,1108016365720871095),(1957,1148524020133838998),(1958,38387859353240412939878429),(1959,127005875388566),(1960,9187523500931043066009),(1961,7969961814377993674887),(1962,1144037465621381325),(1963,1121523864859762841),(1964,1387207095547764756),(1965,8302025743848535490655),(1966,9664471121),(1967,125906363785364),(1968,15237433991081509568534),(1969,86321931657350),(1970,125906699378869),(1971,132506654728328),(1972,1040435979809603750),(1973,9408911461862038323398),(1974,1837528577726980174),(1975,9408924972660920205478),(1976,38386715538020300621275180),(1977,9445854497302006997205),(1978,886453928013460644046087569414),(1979,127008962560183),(1980,1842018980395655174),(1981,27203967239144242988359686),(1982,131956831363177),(1983,103374594981762692249214998),(1984,15237433991081979469849),(1985,193520556818449),(1986,131957436235919),(1987,3468379745758382317621),(1988,572023678968537113),(1989,4464580457792821968916),(1990,3800484194429417340950),(1991,1031423832416788613),(1993,1107991623487602863),(1994,9187437930889862357145),(1995,117110136520837),(1996,13134550210374361849892),(1997,544953148775759880),(1998,1044934630493560965),(1999,106115154436246),(2000,1441187619047702557),(2001,140200014872726),(2002,65289927183388373549236359),(2003,116010624778388),(2004,1044934631164846246),(2005,1153061705090981983),(2006,140204444664049),(2007,140204444491991),(2008,14094316844858177626215),(2009,9445746381771072995481),(2010,140204444549345),(2011,13208413752811003355174),(2012,125907034923189),(2013,10330307299411780313096),(2015,1085494515601817736),(2016,609136625549358436972127109254),(2017,1121528813870293145),(2018,1585320401457250329),(2019,1148554810352263394),(2020,1107989974488637606),(2021,614085967227608350223638904980),(2022,1441221704109490208),(2023,6896242120141338596753062549168134),(2024,972865490711117957),(2025,206716307120231),(2026,636366469308212113727013699720),(2027,29319882602901320300142598),(2028,6896269358449091032442938132439046),(2029,1540287703248216083),(2030,140754200436919),(2031,123705863905344),(2032,824258247880007829),(2033,277313379838514083846355468292),(2034,1396149423549374502),(2035,145686498689028),(2036,84122438541444),(2037,13208364209916567371863),(2038,13208364209916567396439),(2039,10330568524683177787400),(2040,12617996332616565071891),(2041,1044935729871003783),(2042,968358042658717828),(2043,118207768879236),(2044,4464580474287509880857),(2045,1540287703248683030),(2046,107598567378292548068548676),(2047,13134590744420476936269),(2048,7969961813278951940243),(2049,5571380636553549897766),(2050,8301994206003069091976),(2051,1153058409374793782),(2052,544997683829071904),(2053,544997683829129245),(2054,14093884489945752133694),(2055,13577312605488242499632),(2056,136904567357623),(2057,14093884489946423287870),(2058,972865490711134343),(2059,12101532540046865457220),(2060,77378373754336014173970577),(2061,999917878961954963),(2062,127555161342085),(2063,77379554481079565961142425),(2064,8781695141206178611372),(2065,968389931113570457),(2066,3468379745758583398420),(2067,9076843046387410722951),(2068,1044962122311327879),(2070,1783478785128718412),(2071,1121500773102223510),(2073,77078245480485829779841196),(2074,11363577191111095369757),(2076,11437373172956055117849),(2077,9076870067985174806711),(2078,9076870068535266394151),(2079,130857387729079),(2080,117661570228361),(2081,1950106471568433205),(2082,1148550411634647206),(2084,9076766458802244731033),(2085,972865490711109768),(2086,36573843403005762589687837),(2087,10330559516384411435016),(2088,75264118773202451481403598),(2089,9408965514403885097150),(2090,8301994206003068993669),(2091,7969952794534355206277),(2092,12101532543345400348740),(2093,227057674674231),(2094,9445881521099197178046),(2095,1071984270166507591),(2096,15237433991081509568537),(2097,103367843486942513972305945),(2098,846844681832268992830538719254),(2099,5903665252851260653701),(2100,12617996332616565317651),(2101,7896134314484615553175),(2102,1950141655940522034),(2103,7969961830870668173448),(2104,7969961814378463568008),(2105,38386973832966430800666646),(2106,4686017987456105054233),(2107,13909417040410885677094),(2108,13909236883231651323929),(2109,1441221704109391897),(2110,74357129233564150579642518),(2111,102762089250996398223433765),(2112,222852783929048802568889098284),(2113,1107989974220185766),(2114,968378385771577497),(2115,13245145088279206862868),(2116,1842007985816510510),(2117,15237582618667923464254),(2118,9076622340864583655447),(2119,11806353092076257017881),(2120,161082346160172),(2121,1540282755446382617),(2122,74357129229051205103435926),(2123,135802303979684),(2124,126457663250599),(2125,279808000370424894123485380652),(2126,1121523864993980569),(2127,12987079847173117673559),(2128,5571425673649536557088),(2129,7261360160768925103067105236926468),(2130,8412674676495593414834),(2131,1720444884026638401),(2132,38387564200849227957936160),(2133,7969952812676565639318),(2134,34156176249234388490338350),(2135,126457663250575),(2136,1531279404348096532),(2137,12544240880419607060505),(2138,10330424396850718212115),(2139,222852783928994738480156295172),(2140,15385039467769401614361),(2141,1540300898462031959),(2142,881519697280694527872081698848),(2143,1720444884026400827),(2144,117661570228375),(2145,11806425149670295044141),(2146,13577312605488242360365),(2147,12986944723789992796192),(2148,103374594950219900188172295),(2149,127008962543780),(2150,100617327526020),(2151,1441256888481579040),(2152,1477237858758156356),(2153,4686017987457581588535),(2155,1396207697866973206),(2156,4464580488032076357685),(2157,58488607957887477777472231329696677920),(2158,13208422760010325221414),(2159,7748766888976957276835357435682910),(2160,33551012273072582468943916),(2161,720662262310944901),(2162,15238406774100727439415),(2163,1697910391671627831),(2164,111225344837124888371527727),(2165,14647106637931078631428),(2166,1860038328989442086),(2167,13208337187768711503919),(2168,7969952790685863182469),(2169,111225344837124888237309997),(2170,126037453485805520191979605),(2171,102770058298488782395449373),(2172,14647097629632178044934),(2173,4464580488032076111892),(2174,881516070503235683983752314957),(2175,123709890871453),(2176,11363649248705133297709),(2177,14093884496544365289527),(2178,846853755896435892686703214612),(2179,6752310062980900307046),(2180,11363649248705133256724),(2181,132506520682669),(2182,15237452002731642806327),(2183,74357498236005667501957255),(2184,106115691372716),(2185,9076667379610442629270),(2186,3431477246561202905094),(2187,1148518522441482390),(2189,13577312604388730724423),(2191,1837538475210555468),(2194,1585320401457291293),(2196,1720444882952626235),(2197,1148550411634647238),(2198,1540278906819895303),(2199,9445881521099398504638),(2200,9445881521098123124919),(2201,824242854582960260),(2205,14905261980171605827628),(2208,869283249036984348),(2209,83568588398613),(2210,141304358772848),(2212,689133765914558518),(2213,13134550211474074664996),(2215,1148524020670898357),(2216,1153061705292882080),(2217,633902378027477223259587911828),(2218,140200686117041),(2219,1153061705292939424),(2220,98966247743509),(2221,132506520928429),(2222,127005875159187),(2223,58336611337101117405700117),(2225,886453928013460644046087569431),(2227,1819489987679658030),(2228,8264952076524132671509),(2231,1153061707239112815),(2232,972865490711117969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722803,get4 s2722803 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722803 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120c3d0ccb30665 0x23457480e701f2 0x1bec178836718a2 0xecc5dd408d948e) (w 0x2a62471c08d05e2 0x2a66114823115be 0x84c4718c83065e 0xbc47af8ae30626)) (q (w 0x2f12471ca470df6 0x238c574c0ab1fc2 0x238e04684fb09ba 0x26025e2c76b1fb9) (w 0x1bec0d94bf59cce 0xc4c7af86fb1532 0x6ce571821305e2 0x25e4127865517e9))) (q (q (w 0x11c1a28a8714e6 0x80c0d98c83045e 0x3d7c571831316fe 0x2a0d9c2f10986) (w 0x4bc0814a999082 0x2f7a081c0ab000a 0x24645754bf58766 0x4541ec4aeb8cb6)) (q (w 0xf6647a897f12ee 0x13740718bf515d6 0x2bae37d84c309f6 0x74128865b07b1) (w 0x9dc57587a101e6 0x130c187834504c2 0xccc5dd821f0682 0xecc64b86fb109a)))) (q (q (q (w 0x320400543d985e2 0x36c10685eb04c2 0x2eec1ec88411692 0x325c4268333045e) (w 0x1bec04688e30682 0x23617883b3148e 0x265c4258a0b17f1 0x42426183418b3e)) (q (w 0x4444641813a87b3 0x120c10684fb07b2 0x13ec04a8b4901b6 0x3e43d080e701de) (w 0x291c37d8ab501ce 0x25604682f106ce 0x130c7af83410365 0x13ec26e8ae90212))) (q (q (w 0x44446e941b3948e 0xbc41898b7f16c6 0xbc44c543418df6 0x2ac0818a9907b3) (w 0x1bec26e81b30682 0x327c8894103948e 0x1bec081894507b2 0xbc40468095148e)) (q (w 0x4072046c91f06ce 0x93a04ac65d0596 0x98416a8103a082 0x21541588bff0922) (w 0x1bbc1968655137a 0x6ce37d833305ee 0x18aa1a0c6551611 0xb2c12843678d22))))) (q (q (q (q (w 0x1e867318e788907 0x49c420c58d1679 0x2cbc2548a1491c7 0x162c74f89969317) (w 0x1ecc57e9104942b 0x2a663fc87ff1416 0xf5255ac6791819 0x38ec5a64ae983de)) (q (w 0x7b40778e8f062a 0x1dac3904aeb8a62 0x20fa5a6c65d167b 0x130c05c84e520b6) (w 0x44b4806911497eb 0x2bf44638b2f09ca 0x21ec440887f1416 0xe1420486791a06))) (q (q (w 0x1c7432a89e112fe 0x2fd418a86e50e3e 0x1d6c4c6890d130a 0x16d42f684c315d6) (w 0x2bae2988b4d1c0e 0x1c7c37b882d12fd 0x5940b58109048a 0x80c29881ed01de)) (q (w 0x19544f08b0897eb 0x20b43de897f038e 0x24346498c19072e 0x2bac1018bf5131a) (w 0x13ec2da8e071266 0x24ca3deca47011a 0x19742414aeb811a 0x195434d8b0a8907)))) (q (q (q (w 0x2fd60398fe89617 0x1c6c6ff865512fd 0x2fd42418777130a 0x1b9417a8945070a) (w 0xc6418a836d06d2 0x2fe639a80ef12da 0x29a4606cc93132d 0x1db44a28a2d118a)) (q (w 0x28b632e858b1612 0x399c488800f0481 0x21c2534c4c3105a 0x28b43688aa920b6) (w 0x93a516c2030bda 0xbd45a88a3b17ea 0x2c243bb89a905e6 0x29a44bf8a2d0caa))) (q (q (w 0x162c5fc8203041a 0x17b43ad84c30e6a 0x9024d4c18312da 0x13942fa8ffb002e) (w 0x2084505899d135a 0x179420484371046 0x2c2c1b442418986 0x37e2516c319188e)) (q (w 0x29a61b4826105e6 0x1ccc554840316f9 0x29a4585822d0bc6 0x19545168203041a) (w 0x2614254824112fe 0x26a44c686f51f5a 0x17b43ad818301de 0x1db458449a992da)))))) (q (q (q (q (q (w 0x16cc4c2894512fe 0x2b9484f8ea11322 0x158426184fb0b16 0x26140e4898a8b67) (w 0x16cc4c686f51f5a 0x20fc50589ad10c2 0x26a44868561165e 0x130c3de8aeb12da)) (q (w 0x19ca2d9ca47011a 0x119c38d83750eda 0x17fc37282f30506 0x3abc62383150c02) (w 0x17fa3dec2150cb6 0xda418c498b95b2 0x1b8436049a981de 0x196c2988bbf0e42))) (q (q (w 0x185c2f186c0945b 0x20fc37a88790e36 0x15843c184e3131a 0x25fc2048a2d12da) (w 0x2e4079800b150a 0xa844d4890d0f7a 0x2fd4128824d043e 0x25dc32d82150c62)) (q (w 0x16ce52384c30b66 0x17c4354c6a9086d 0x205c44f47839fda 0x28b633b862a8f7b) (w 0x220457e8e7911e9 0x25fc20489851a06 0x130c3b58a699266 0x19742618a68950b)))) (q (q (q (w 0x291c0468a850e36 0x34ea534c9770b66 0x10142ca81471562 0x39e44cb83bd019e) (w 0x203c59784e5225a 0x26cc505882715fa 0xc843fc87fd0ffe 0x23d44f0811b070a)) (q (w 0xd4417284c307ce 0x9320a3c319062a 0xc943fec05b043e 0x27841c2811b029a) (w 0x211c40087b511ea 0x16cc26183e709ca 0x2e452386551612 0x16cc0468933028e))) (q (q (w 0x29a432a8b090b6a 0x2f6a0a3c977148e 0x21fc3c14a698cba 0x212c427899d104e) (w 0x46c2f284091ff6 0xf9c47a897f130a 0x1e0e4998a690986 0x1e0c32a8fb51319)) (q (w 0x291c046814712ee 0x280c7f641478b66 0x12a466482408f07 0x25b447a897f130a) (w 0x25dc120c93307ce 0x14d438f865d0caa 0x23427d84dd028e 0x2cd20a3c5b3148e))))) (q (q (q (q (w 0x10247f684370cee 0x25fc2048e789407 0x20fc4d6893311ea 0x1bdc26183e709ca) (w 0x23437283150172 0x25dc52381470b66 0xc941b28226828f 0x21dc4ce88011132)) (q (w 0x110433184a50bee 0x1e1c20285950fa6 0x44b473c899708ea 0x46c41683e70986) (w 0x2aa243bc0cf017e 0x20044ce83210db2 0x2172542c8531096 0x139453f88470db2))) (q (q (w 0x26341c28a8510ee 0x19545848fb513c2 0x261408d882d12fe 0x130c1f3893311ea) (w 0x80c2d98a47011a 0x29a44bb85b5028e 0x46c416485d948e 0x80c49988f512fe)) (q (w 0x16cc046882d8dee 0x25dc523885d028e 0x197432a824090bb 0x291c046882d0e3e) (w 0x13ec42e8535028e 0x51e4bb85b309ba 0x17fa120c6f71e49 0x108c1a086c116ae)))) (q (q (q (w 0x108e10a865b0bd2 0xa0c2338a690ce5 0xc6430085ff0dca 0x85432d8c47062a) (w 0x17fc0158ad88d83 0x16c0a6402b8c02 0x21fc30b821f049a 0x39e4429884f0f6a)) (q (w 0x25fc20489330236 0x2e410a84c311ea 0x196c360802b0bc6 0x108e26e8423042a) (w 0x1b84372802b0629 0x1c7c2118534905b 0x51c32d8215105a 0x291c04684fb09ba))) (q (q (w 0x1b746b4408d8b66 0x1cea0a3c72705da 0xe144ef44238daa 0xc641798a368b67) (w 0x21761b486dd8626 0x285243bd0c9029d 0x88430a49df8236 0x29f4270467d8cfa)) (q (w 0x28de3de83c0942b 0x27a2046c08d123d 0x208480b4a698da2 0xd947794a7d88fe) (w 0x2a1615d83c094ff 0x2aa6896840b1809 0x53a558c0371de5 0x1d8438c47b18f62))))))) (q (q (q (q (q (q (w 0x14c45a64ad98dea 0x854416871a95d7 0x198450a4b098cb6 0x21e41f385e51406) (w 0x2cbc4218827107e 0x1bd47d64a038986 0x2b3656686cc942b 0x2fdc1b78695166d)) (q (w 0x9845a88366966b 0x12445b38102966f 0x3d3c30182f7137a 0x7340a541038462) (w 0x2df602f814c96af 0x7b47478ab31215 0x14c405c80d7121a 0xf9c8438fec97b7))) (q (q (w 0x2f6c61c897f0cf2 0x16cc298898d1266 0x16cc4994bdb931a 0x2f6e5ed808c8b67) (w 0x242c5fcc0e117e9 0x242e0f6853102d2 0x3a3c4858ab30b65 0x14c45ed883703da)) (q (w 0x4092485c98d011a 0x2f6e06884fb1832 0x261448588f5011a 0x242e52387610ed6) (w 0x6ca602c677097d 0x10246814c398462 0x2f6e5ed88f498a3 0x1072485c90b12ed)))) (q (q (q (w 0x21148824c558d32 0x1fbc3f989ad0f66 0x200e11888028fe7 0x2f6a638c01b19a5) (w 0x16cc32d8a450a62 0x291c3b0898d011a 0x1b8430045b39216 0xcb43a589bc9217)) (q (w 0x2eca5edc2311e9e 0x31d64338bb38b1a 0x1cfc23b829d1499 0x157c2ac8a25037a) (w 0x1f04464835906a6 0xec42081d50716 0x4244cb885315fa 0x264214ec58b0986))) (q (q (w 0x2ff400547838f06 0xd4c60087829083 0x157c2ac803b06b2 0x1e0e2c589770986) (w 0x25fc3c184c313d5 0x26342c5829d1872 0x16cc4b6808d09f6 0x170a3c1ca4712ee)) (q (w 0x265c4d6885f0952 0x27ae084858d03aa 0x2ec2640c65517b5 0x10245b8882710ca) (w 0x32044bf8c978952 0x25b43c18b7313d6 0x1e0e52389770b66 0x102c55480370fed))))) (q (q (q (q (w 0x405c4d789969553 0x3de43c08e4d205a 0x26be2af80c501b2 0xc8480b837b2101) (w 0x210c1028801104e 0x26bc2728a7b108e 0xf9c554855f0ab2 0x24cc64984c305ce)) (q (w 0x130c49988e3011a 0x25dc2d9896d0f06 0x12a420481868f07 0x40920c3c4c307ce) (w 0x185a471c0d10b1a 0x2b724d7c439006e 0x17fc005846700e6 0x3fcc37782f90c02))) (q (q (w 0xa744f58b749553 0x94402d8910853b 0xb54885821107c2 0x30ac1ac8c009223) (w 0x1cfc0ea803b0722 0x2444817837919b6 0x26b457e885f1192 0x1ddc4c6858b15ca)) (q (w 0x10244b6865b0766 0x2ec4601885e9223 0x2aa4199821f0b1a 0x2dcc7d184a90422) (w 0x25b432d89110ebe 0x2f6c61c49118df6 0x13ec14e891112fe 0x1e0c32d808d0986)))) (q (q (q (w 0xa7652385b312da 0x23414e88e311e9 0x3e1a14ec5b312da 0x1e0e499858d0706) (w 0x2342d9896d053a 0x16ce32d871e853b 0xf3c5fb82292039 0x17be2f784e4879f)) (q (w 0xa7404789e11311 0x244614e894491c7 0x3e0c2ab8b8f11b9 0x3b438b83cf213e) (w 0xc6c09591491d1e 0x7ac2c5876d130a 0x10dc01c8fd8879f 0x1d6c4bb8a7d198e))) (q (q (w 0x209c4258a0b0986 0x25fa38bc4a9109e 0x33fc6ff86771caa 0x2342618717072e) (w 0x24cc57e88c9130a 0x217c583890d079e 0x265c42589ad1416 0x1db404684c30212)) (q (w 0x162c47a8a471222 0x238c047829d1402 0x26443688e5e879f 0x162c4f5cacb0812) (w 0x30e44bf8a7d8cf2 0x1db44c2876309f6 0x19a43938d3c9553 0x1abc39c826b1a32)))))) (q (q (q (q (q (w 0x427c33b855f201e 0x217c46485ed1caa 0x26b457e87171136 0x25fc254858b109e) (w 0x38dc38bc4c314fa 0x2aa44998a7d8b16 0x130c5008985079e 0x238c14e808d011e)) (q (w 0xf3e52389110eda 0x42438bc717132d 0x1db4500858b130a 0xa740468a471222) (w 0x437a554c8e3011e 0x213c57e887f1192 0x2aa461c897f2126 0x28042c5898509f6))) (q (q (w 0x1d8c3b683cf011e 0xa744718a471222 0x24cc08d87169553 0x28044c2858b1552) (w 0x23c488876d079e 0x291c471829d011a 0x28ec1e48fc8853b 0xf3e3c088568793)) (q (w 0x200a38bc4b30bc1 0x328c49948038df6 0x52c3d589b31fba 0x23d40688115039a) (w 0xa740468aeb128a 0x196c64c48e3948e 0x2aa62988a549223 0xb9c4ee8aff1075)))) (q (q (q (w 0x102455489dd9266 0x14c4390865512fe 0xa74046894511ea 0x19e47f64aa9948e) (w 0x3fb43548e6e95bb 0xd044bf85e50812 0x20fc4218879104e 0x24444bb875b09ca)) (q (w 0xe0c4db46a98986 0x24cc08d8b8f839a 0x3444a289850d52 0xa7404688e31552) (w 0x196c38d46a9948e 0xa747ee8a4691c7 0x2aa464b89849553 0x24441a0897712fe))) (q (q (w 0x291c4a286a912da 0x1aa44b68783053a 0x455a354c08d128a 0x16c5c44aa997ee) (w 0x7e476281690172 0x8145264b898a62 0x7ac5fb83de992f 0x32863308cb4993f)) (q (w 0x40b2554c1eb1551 0xb1c1ee4cb58fa2 0x1c82554caa90746 0x4547fd4d3d8cb6) (w 0x42457e8ffa9abf 0x102456e8b891102 0x196c4bf89770eb6 0x2bac76b89850caa))))) (q (q (q (q (w 0x2a44864add8986 0xd044bf84090f1e 0x37e61a0897e9713 0xaa41588acd049d) (w 0x209c0f58c9f07ba 0x26443c7884f121a 0xb741a0897f0812 0x24cc53e89850cba)) (q (w 0x2b744b6858b1712 0xa7404684c311ea 0x25fa3c7ca470d52 0x20fc4d683411796) (w 0x80c3f98b8094fb 0x24cc48582e70236 0x1d6c32d89110e36 0x130c53e84e507c2))) (q (q (w 0x1e3c0688a47053a 0xb9c751478f811a 0x2434402835101ae 0x7e40a9875b22ae) (w 0xecc17e84c31232 0x20167ee89848fe7 0x25fa488c1eb1551 0x246632e8e431406)) (q (w 0x24644c281871bf1 0x2444486856101ae 0x25fa0c3c7f312da 0x26b426183411abe) (w 0x130c3ad84e5107e 0x25dc0c388f501a2 0x1e3c4c686f511c6 0x23414e8a470d52)))) (q (q (q (w 0x10442078ad6830f 0x1aa611187f4853b 0x30123c7d0fd0fc5 0x276c86f47f38806) (w 0xb041e0491190f2 0xd64105491983ce 0x982501c3070612 0x265a523c2d30592)) (q (w 0x11ec2714a7d9d7a 0xdec89d447b89ca 0x2b361c58a6e9553 0xcec56bc26d04b1) (w 0x2e267eb84e095bb 0x1f8a602c85f1761 0x19e44f547e3894a 0x2d5e08a8b5693d7))) (q (q (w 0x170a4f8c9f11321 0x33fa5b4c6af16d2 0x31de2c5812718ee 0x437a028c0510839) (w 0x21e44ed85010212 0x2ac1994d5f935a 0x167c1cb8a7c9bf3 0x37ee156832c94fb)) (q (w 0x31da6ffc7950615 0x29f263bce550cee 0x29a253ec2e7024e 0x1cfc39e86810cfe) (w 0xbdc7b44a698722 0x397e51d824e9c6b 0x265a731c69b0c55 0x301a733c1091cf6)))))))) (q (q (q (q (q (q (q (w 0x21b431742a7854e 0x2d542a489a690db 0x9845a88e628a93 0x190449f4e638dfa) (w 0x39663828e589cdf 0x1b1e15682a10d8d 0x39223f9c21f0fe5 0x1e1c8b34e498c96)) (q (w 0x2bfe57f89909cfb 0x459a750c2e72069 0x1a6c6034ea38576 0x3b1633d909a9d7b) (w 0x2d0a76fc2f11f2d 0xbc47c74b438a46 0x3c963228ffe9e27 0x35ba7c3c52320dd))) (q (q (w 0x9ac68f4d6f8e0a 0x27d626489f49a3f 0x40ca635c63d18d5 0x14848284f8f8e02) (w 0x368e3818da29f23 0x30a7d6c70720f9 0x1d8c64c40c383e6 0x2cb62c98b2c9f7b)) (q (w 0x2e3a512c1d51449 0x88457a4b8f8226 0x2b2e31f8aca95eb 0xbba7e4c0c90d15) (w 0x18fc4f540018002 0x51e1c7814685df 0x2cd2081c6530205 0x7d466b49eb8ece)))) (q (q (q (w 0x232c36c8b4a966b 0x2d2e33c8a6f190a 0x542642c4870c51 0x239266bc1e100ca) (w 0x167c5664fd79932 0xe144ea87fb1fb3 0x1b7c37583369fc3 0x40c24890c09fdb)) (q (w 0x1ac2081d03f1eee 0x363c30b4fff84e2 0x405e0ec814aa01b 0x293255ccab90f55) (w 0x1b643fb50258e4a 0x24623d0c11b0f42 0x24660f384af1242 0x31e2490c0d7120d))) (q (q (w 0x1ebc43b4c79822a 0x203c40989b3135a 0xafc15d87e090ef 0x38de73d8e36a057) (w 0x2b9483b87f30e7d 0x229c4ed89ad0b16 0x2b9430490a6a05f 0x398a304c4c30b16)) (q (w 0x25c2818cb670cde 0xde439f50338c82 0x12fc3778677066e 0x140420181090c5e) (w 0x1c144d689db15ca 0x36473e4ae58b16 0x40de32089809cfb 0x246a823c6411259))))) (q (q (q (q (w 0x439c388491b8c82 0x40ce3239032a0a3 0x1a447b390412041 0xbdc731505b84be) (w 0x8c45438f690dde 0x3c261738f08a0df 0x3c7283ec649125d 0x81c41c50818212)) (q (w 0x170a843d1090616 0xcd40a54aa39546 0x163408a85c3066b 0xa427c5093839e) (w 0x351e6a38150a137 0x170a84fc379176d 0x3a8c1e04d4d9a9a 0x43061bf8ea3877a))) (q (q (w 0x435603d80fb0349 0x439e13782650d6d 0x6ce1188c810365 0x1954401805510a9) (w 0x441615182609007 0x26b44ed86771441 0x170c201885f097e 0x3f0288ac58b164e)) (q (w 0xef27e0c2310e0a 0x42360ec9017211a 0x423288cc2bf06fd 0x2d927acc35b1eb2) (w 0x44762f4908d842e 0x19dc25f89bd10a1 0x1b4c4cd873906f2 0x26b4382858b15ca)))) (q (q (q (w 0x459c843485193b6 0xd541ae87de95cb 0xef488c83c2a243 0xf94252845aa233) (w 0xd7c3ef43e58cc6 0x3c94418445b86ae 0x140464e84c92247 0x44b60e78e16a24f)) (q (w 0x430488c825322cd 0x2f1c2cf8e0ca183 0x2a1c17b8336a233 0x18cc3778f68a26b) (w 0x266c201867706f2 0x276c28085051442 0x13fa89bc705135a 0x1cfc4cd8677182a))) (q (q (w 0x19dc82f9078a273 0x46c4ed8b330e22 0x2cce08d89b321ae 0x132c779505f9d4e) (w 0x9b419d87a2a1af 0x3fbc74482932192 0x1e544d690390646 0x22cc45388010f6a)) (q (w 0x46c1738a3d0e22 0x3d843f98a20a193 0xe5486b47f3a0c6 0x26b47c08f610a02) (w 0x9941e14f818236 0x1fca86bc3590616 0x162c08d89ad13b6 0x276c4cd902e8fe7)))))) (q (q (q (q (q (w 0x1412817c58b114e 0xfd4224513b8082 0x13243928c78a27b 0x2146118885098f3) (w 0x11f46b2513f8ca6 0x32762828a21193a 0x359602f840b1341 0x53a8a3c8511d4d)) (q (w 0x424634514d839e 0x4586226843898d3 0x266a6b2c1191ac9 0x327451085010536) (w 0x3d8489d8f80993b 0x32627b0c9ad0236 0x2aaa0d9c6550366 0xe1478e8e9f0ff6))) (q (q (w 0x276c64e47fb8b16 0x7847784c9d935a 0x5e60bc844883c3 0x16c27c0c2e71b7d) (w 0x32fa2d8c443088a 0x1726f6ce151bda 0x1324280405d895a 0x37289dc5950a03)) (q (w 0x41a206ec77b0f4e 0x33c469c47a78996 0x446269ccc2b0b86 0x4ac8ae50698212) (w 0x457607a800aa233 0x2f7c171516581ca 0x45ae888880c85c7 0x116c06080d30f0d)))) (q (q (q (w 0x45b6323893c81a7 0x2752613c127184d 0x45ce1cb8127163e 0x30d626086d71869) (w 0xb9c0938b1f1075 0x20044d68f7e963f 0x3dfe38988b3114e 0xec2872c9b321c9)) (q (w 0xea28bac25b04ba 0x87c80143a984b6 0x10ea801c32f0662 0x1b5c8064ba39746) (w 0x1e8436d87f70646 0x1fde2d28eb08f43 0x45ca806c3a31d65 0x12cc2eb51738b3e))) (q (q (w 0x1e8608d87a0a2ef 0x40327d5cfab179d 0xde48b7469f8d3e 0x46c4539079179e) (w 0x45be0558100a01b 0x141e3a086d30a0d 0x3fea3a0c52f0e41 0x39828bcc83b0db6)) (q (w 0x93a8bdc6770b02 0x1604282517d85be 0x46c453900d135a 0x45fe2b185c4a01b) (w 0x21a455551818946 0x21a61cb8127139a 0x2736872885f1765 0x2aae3888c751161))))) (q (q (q (q (w 0x243a19cc3391499 0x1b4c6af4c758392 0x1b4c1774d5f97ae 0xafc55442ef9596) (w 0x45fa565c3c3077a 0x3c0c2b5517f894e 0x276c4d68d4c8ad7 0x1ce414d86869a9b)) (q (w 0x62c0c488b48d0f 0x16fc2ad8cdc8313 0xe6439f4f038b86 0x46160e488faa307) (w 0x2b2c89083811509 0x2acc0b34a858fca 0x449e2029126a30f 0x46263c38dc515c9))) (q (q (w 0x43aa8c5ce171281 0x448456541218242 0x46368bf8a84a1d7 0x1e22806c4092019) (w 0x184a8c7c0cd017a 0x357a27ec6d709fa 0x1c426afce4713b6 0x23c2817c385205e)) (q (w 0x24128c8c8ef0c7a 0x19244c351938c8e 0x3d660648f58a32b 0x38d672f839b1c69) (w 0x37d28cbc3851179 0x276c4d68bc70b3e 0x21a62cf8868978f 0x3e2a6fac59f05dd)))) (q (q (q (w 0x33ec7fd51998192 0x3e861ad8fa099f7 0x3fc263ec06318f9 0x34048754ff18996) (w 0x428a8cdc1d9202e 0x1862851c4091fb6 0xc7643c8bcf063a 0x26b45e787370a09)) (q (w 0x46c38a88a720f2 0x467e2c08990a33b 0x45e64d6811b22f1 0x1f4c3bf8d011739) (w 0x70c0a747d38f9e 0x18a45d7862aa343 0x449e8938504975f 0x20ec65382e515e5))) (q (q (w 0x3dc38788b31002 0x2bce1c28b329077 0x2cce6808b9d0f0d 0x420a5cecd7b114d) (w 0x3726bdc2310e0a 0x17ec18b40a5814a 0x26b443c90a281bb 0x17c031885f0bf7)) (q (w 0x420e2048ad30b86 0x428e16287990fcd 0x46c56a8e9f1c19 0x2a545344ad58b16) (w 0x1c9c1c7873c94d3 0x383624886a0952b 0x3fb428e82ad0c4e 0x1c043ab87590dd2))))))) (q (q (q (q (q (q (w 0xb241558246a347 0x7a403d82131352 0x19bc13042ab80ea 0x1cb43978d6f0c52) (w 0x1a3416c905d0dce 0x401a337c3a10ece 0x3e2a4d4c6551902 0x42641964c81839e)) (q (w 0x133c28f8512a00f 0xde42c0873ea34b 0x38127d6c32d1f5a 0x1a3c64451a789ae) (w 0x6c40da814a9913 0x46ae20f851ca353 0x14728d4d1a90e75 0x2b1c27151ad8982))) (q (q (w 0x46c6068814aa35f 0x46ce4b6876b1309 0x1e28dac0d71021 0x2ff420e407988b2) (w 0x18bc199868f0a1e 0xaa461044598c56 0x1ef63de86b29843 0x34da22dc45b1071)) (q (w 0x367c21d4c6598ca 0x22c43da8829029e 0x72c4684d9f9166 0x169489851b7839a) (w 0x46e64ce8d36a263 0x46ee80e8077049d 0x351a8dec3e71a6d 0x1b2a8dfc64900ca)))) (q (q (q (w 0xe6451c51c18922 0x470e73f8af69473 0x33828e2c4870891 0x1409c46df8dbe) (w 0x163c33f873e99c3 0x416631f9058a38f 0x3daa8e4c50f0841 0x52a8e5c699082a)) (q (w 0x1e828e6c14f001e 0x24ea208c2230822 0x84125518ba316 0x41128e7c2170c02) (w 0x3b2a8e8d12b00ae 0x311c5b251d38de2 0x4c6614c478436 0x54427384e3006a))) (q (q (w 0xe430b51d58296 0x475e6a4814f006e 0x348a735c0fd1cd5 0x39fe51787111cfe) (w 0x53c17680370fe9 0x39fc1908325239a 0x22cc4008ced0f6a 0x279c68247f58e22)) (q (w 0x1b94378851293cf 0x476e0478938a3b3 0x19a63f0888b0cd1 0xbba253c4a719bd) (w 0x193430047e18b16 0x20341588e589117 0x91a66fc25b046a 0x7cc5f451dd841e))))) (q (q (q (q (w 0x3cfe32a8f3e97d3 0x2a8efc5251699 0x8c41268ff300e6 0x146c7fd51e1a232) (w 0x1eb43d58a75135a 0x1b728f1c0c9202e 0x19d436451e596c6 0x36366c6898ca3cf)) (q (w 0x177a67cc5af19f1 0x14f427f51e98a4e 0x114c2b451eb8992 0x47b60ea88bc8ad3) (w 0x4cc5a18e230a31 0x388e29184cf0e0e 0x372e6e58407086d 0x43e28f7cecb0801))) (q (q (w 0x131c27150f9818a 0x1f0c8868798a3e3 0x16ec0d88e38a21b 0x1ba434991aaa3e7) (w 0x46ae37f87570eb2 0x47a28fac487083d 0x1fd28f4c7690b52 0x28dc80751f78226)) (q (w 0x47e68688a4c946f 0x35a26d4cda90b75 0x226c33351fb871e 0x1d746f0851ca3fb) (w 0x28d651a908e9bc3 0x30ca847c57709f1 0x15dc73551ff8b52 0x48061738ff89cd7)))) (q (q (q (w 0x3a2c24883a10eb1 0x1da42d486ff083e 0x3b6e76d88b29d17 0x149428952038e1e) (w 0x229c70a52058df2 0x47de15f91f6a40f 0x1e1a4f2c9e514dd 0x13d205fc0bf019e)) (q (w 0x2d8c18952098a42 0x196c56d520b85e2 0x483e28f84f0a41b 0x3352896c5932259) (w 0x19e47f552118ec6 0x423e296908e9fd7 0x3daa4fcc1f913f1 0x1b9c396872f2062))) (q (q (w 0x1d94758868d0ca6 0x40c611782469ed7 0xbc463d80531861 0xc1c06c820aa427) (w 0x48561a982e9060a 0x1dfa5f8c12f17e1 0x40e406f5217817a 0x43bc6b34ceb99d6)) (q (w 0x21f414f4d678bca 0x32d43d3429f8c2a 0x282427040018002 0x59a504ca0b133a) (w 0x290c294871f048a 0x14bc8f78f949487 0x43459990ea996b 0x43ae32e917c9f2b)))))) (q (q (q (q (q (w 0x17ee031805f0bf5 0x426a644c4151911 0x123404b509b805a 0x48660f791ef8142) (w 0x53a725c76d1c95 0x486e08d8ae116f6 0x2fda90ec66b0bf9 0x127459342cd859a)) (q (w 0x2ae40a7521f8b12 0x482255cc05f0446 0x15d48e25209899e 0x47162ed85df0ade) (w 0x14642a5848f2279 0x488638184cf1b5e 0x2f9e381841517cd 0x38e26f2cde52135))) (q (q (w 0x15d438b52238392 0x17c08b8d2e8e2f 0x489e1bc89d2a44b 0x3bfa914c5e91079) (w 0x2c40cd522b8396 0x153c0c040b18156 0x6c60d88504a45b 0x6760ce8b590349)) (q (w 0x1f8a1f9c44d07e5 0x168c79e47e3893e 0x222e2f4888a96b3 0x423a917c2dd0491) (w 0x994185508f81e2 0x2b4005523184ce 0x381c4ab52338052 0xebc4b652359296)))) (q (q (q (w 0x48d4297898d075f 0x1b046288976a46b 0x231448f8a4b10fa 0x2bac4c28fd91fc2) (w 0x3f64120897e9fb3 0x13d42e88ecc9fb3 0x14c41204ecd9d1a 0x314432d8976a46f)) (q (w 0x25fc53788c510fa 0x295452291b3246e 0x167c1c58fd91266 0x31b27ecc531246a) (w 0x31b62988ec71ea6 0x13740fc8fd91289 0x3945fa52378b6a 0x48dc91cc16902ca))) (q (q (w 0x231c28352378a62 0x19e4440887f15fa 0x25dc4c2840918a2 0x30641cb8d3d15d6) (w 0x1bdc91b897f0212 0x27846f5871d12c6 0x16d491a85311c0e 0x71c408450789ba)) (q (w 0x2e41c28c5185ce 0x20dc2da9235121a 0x3c426e8a4b0a0e 0x34f65a689848a0f) (w 0x196c5d58fe112c5 0x16d426e92351a7a 0x48de298824112fe 0x34f291dcbf502d5))))) (q (q (q (q (w 0x16d426e92351fc2 0x34f6298824112fe 0x48247658ecd0801 0x34f44b18a51099e) (w 0x34f62838531246e 0x5ac27980211751 0x7b42bb908f1c76 0x4cc6368e229c77)) (q (w 0x29541208fd912c6 0x14c42da8d3d1266 0x3f644b14c6d89ba 0x2fd40b585d11b2a) (w 0x14c42da871d0a8a 0x13746368a4b123e 0x3b2c8528c3e9a7b 0x1b0469e86e30dca))) (q (q (w 0x31b4525891f0a62 0x196c6bf46c189ba 0x24cc64686e30a0e 0x295476b81f90e3a) (w 0x16d4360894513c2 0x1d9469a45078a62 0x292e32c86ce8d83 0x4b428c4c3f8cd6)) (q (w 0x110c223857c98db 0x34f63218714991b 0x24a766c3f51db9 0xd141d842b38566) (w 0x3b5e68685c08763 0x90276ec2b104c1 0x2ffc72c4fd98a52 0x40266fc50f19be)))) (q (q (q (w 0x45bc6bf4101800a 0x423e25984489fc3 0x17842d190a58962 0x72c3d845e18bb6) (w 0xa0c76e516f895a 0x3b761a286cf0d9a 0x178460887171bc5 0x99473b45e18a3e)) (q (w 0x2dda73bc66518d6 0x85c2ff860108ce 0x39ce20c8e7296ef 0x310637a8c410a11) (w 0x327a244c4890bbd 0x3c9a65ec1eb197a 0xb3461752098eda 0xbec05b42cd9816))) (q (q (w 0x145c2a886f29817 0x1bca056c0ab015a 0x13d42a692210166 0x1c0c26780ad09e6) (w 0x1c0c64440ad8bd2 0xcd619a85c48167 0x107a056c0070159 0xaca2a6cdd51e46)) (q (w 0x17c3c042b3892e 0x148c289455180c6 0x1c1c7094c89899e 0x44ac8e8841c9bab) (w 0xc843e789169c27 0x4246974f238646 0x48863b38eb0a257 0x122c24389c31355))))))))) (q (q (q (q (q (q (q (q (w 0x21e44ed8388a46b 0x3f9c03343898cf2 0x1c447418b9c9fcf 0x371a5cec3970226) (w 0x164c8534dc78f52 0x16c084914c9d07 0x3f162c98fc4a14f 0xca637883290a39)) (q (w 0x144c8a6c4030c25 0x440a91bc4c10dae 0x10411249c99392 0x2e762c98b9ca47b) (w 0x40627aac4431ea9 0x34fc307501985c2 0x2e6e1f18b9a8c1f 0x1cf2059c64b0165))) (q (q (w 0xe0c8f646878d0e 0x37763238ddca47f 0x10dc21e80390825 0x163c24e85baa483) (w 0x17a43279028a487 0x491e1cb8f28a48b 0x3ae2924c6ff1af1 0x7948cb4eb98832)) (q (w 0xbe409a8332a32f 0x3d4645524b8e0e 0x22668dc88989917 0x2828dcc75f19a9) (w 0x1002926c1f505c2 0x2ac005524f9eaa 0x3b9e7738ec724a3 0x17da929c5750891)))) (q (q (q (w 0x164c76a525584da 0x40600481009dab 0x495e2d185a70891 0x465c92cc2670781) (w 0x205c0f283850fea 0x3bc292dc7151166 0x1945d14ef183c6 0x36b63968daca4bb)) (q (w 0x1fd292fc3fb1a95 0x11e452647f584ce 0x49863a6832c88f3 0x14847468ee71b29) (w 0x7c42ec5263899e 0x499624e8dd08bb3 0x2c1a527ca4f1f1d 0x21ac3ca80d7158e))) (q (q (w 0x4412563c8611416 0x14343ae5267869a 0xac4351450d8a16 0x18dc44c86b08d47) (w 0x11a41ff46b18cf2 0x2f646814469804e 0x33490b4899959a 0x1d74375832e97b3)) (q (w 0x1cbc5b352178e02 0xefa934c6cd0ea6 0xefe307835d057a 0x4412307c58b1a99) (w 0x2b8a6a6c34504ee 0x84c11886551f3a 0x3b0470185189f3b 0x3340088a3c9c07))))) (q (q (q (q (w 0x144419b5105974e 0x194c11889bd097e 0x87c516526b8e0a 0x110c24391e6945b) (w 0x36dc1658d8520b6 0x19745d585090dde 0x1d48be42cb8dee 0x13fc36b9162a0b7)) (q (w 0x45f643c89ad0a0a 0x366620e848f1b31 0xf3e0858111079d 0x479e08581110f01) (w 0x159a936c6d71d7d 0x1cc221fc56d087e 0xac419b44d989b2 0x159e3828235180e))) (q (q (w 0x31822b6c34514e1 0x2be057856d016a 0xd3c53880ab18c1 0x1c1405786f30696) (w 0x2d22057c2f10bd2 0x98410c85ff0506 0x2d605785e9046a 0x1c1405a82f11bf1)) (q (w 0x17fc14183168adb 0x212413047318432 0x2d4315856d0e62 0xbc42f48705015e) (w 0x86c0158c5c815f 0x15b67c48944816b 0x17a410c802b0e61 0x8dc47c484985e2)))) (q (q (q (w 0x2c17885e90e0a 0xbc42f480b5015e 0x44f490e8448816b 0xcdc1a786f309a2) (w 0xbc4313841d00aa 0x17a46b78e4104c2 0xd3e3478705016a 0x3dda313cb650015)) (q (w 0x86c313434f869e 0x18ac11b86278016 0x1c1405a80af0bd2 0x1cc4275860091f3) (w 0x1d3c54386f30432 0x1542b3833717fe 0x17a43138237107a 0x1c1405a80af05e2))) (q (q (w 0x2d647c834f11f2 0x8662f480af0c4d 0xd3e3828419221d 0x98411a83670ce5) (w 0x17fc1fc84491676 0x2124005821b0c02 0x86405782f10e0a 0x3ddc20a85e9069e)) (q (w 0x3e401740af816a 0x8663978140816b 0x314a10dc12f18a5 0x22ec62c4235826e) (w 0x2ba2b3c2f116fe 0x20dc4a240af8c9e 0x1d3c19b483d860a 0x44d413043378de6)))))) (q (q (q (q (q (w 0x193c8658ebd0422 0x23e689e88498e0a 0xbdc2ff82111cc5 0x1c14424833708ce) (w 0x136c81f864f0bd2 0x8dc20c805511f2 0x136e00583378892 0x21261f38c670e29)) (q (w 0x2d3a47cc2f714e5 0x22cc4008039006e 0x3eea538c8a7135a 0x2d4c3154a738192) (w 0xac4168eaf10de 0x2d3e32985e9042a 0x2d4e6398f4513c5 0x33aa5b2c1f11d55))) (q (q (w 0x26fc19291cd0082 0x1ed4400811b20f2 0x1bfc8ff49bf9166 0xc8448b8322980f) (w 0x2fc26390b0922f 0x18c3e187c90ef6 0x178c60a4c5380be 0x3166327911c982b)) (q (w 0x1e234fc7690d3d 0x1548e4407984e6 0x2cd612e8b3484e7 0x311a506c36b1419) (w 0x7e48f44c4781fe 0x319e396913098c3 0x48d2636c4d718d9 0x197482d4ceb8b5e)))) (q (q (q (w 0x38063238e009bf3 0x3faa337c7010cdd 0x353476e4e638c7e 0x3b760978fa49d57) (w 0x32d210cc6e70431 0x101490f4cb581ee 0x28261f38a089e8b 0x39fa79ac44f1e69)) (q (w 0x1c1481d4e7f8702 0x116638284589f4b 0x2ae27ddc06522dd 0x3a2c2104ab9822e) (w 0x3fae31c91d69d17 0x24a81dc1df2319 0xa960508099054a 0x3ea282dc64112fd))) (q (q (w 0x35ec1cd91111476 0xa140ce4d7b8462 0x2d44917428588de 0x17a472082151f72) (w 0x3cde8888f3688df 0x1fde3b2872d0fed 0x32427d4c8691265 0x18aa865c701150e)) (q (w 0x1bf43738b230542 0x1fdc8528b188543 0x42963b286350d1a 0x12cc1ff802104a1) (w 0x19b488582110d9e 0x18d4852903305aa 0x1a3493550a58eca 0x1d948658a8720b6))))) (q (q (q (q (w 0x442e26e808f214a 0x443e0478e37208d 0x443c7098e37195d 0x23c27d85810b56) (w 0x12c424c510fa216 0x19ac11d8eeca23b 0x281a11dc6c50d9a 0x85448f81691662)) (q (w 0x17342e785710406 0x11241ff85550c02 0x1b8488e823b0966 0x15c027834d0ea6) (w 0x2c8c002804900a6 0x87c154823904c2 0x1d641bc89c309ba 0x26cc4ea40578eca))) (q (q (w 0x15c411dc83d0fde 0x7b447a45cd85ce 0x2e406881a50b9f 0x1fbc0938aac8fdf) (w 0x15541a6837302fa 0x80c10a891b0b9a 0x21c39687531216 0x12cc25b844907fe)) (q (w 0x411c81986350962 0xde44e1910b1ed6 0x443c3b28759073a 0x2426e808f214a) (w 0x17342aa417d800a 0x1fbe53c8a3e86e7 0x2e406885cf0335 0x13742ab857f0fde)))) (q (q (q (w 0x14dc0f6823a8b9f 0x11242e78cb70bba 0x85448d82e706e6 0xffc04386010406) (w 0x19ac16f92670dc2 0x1b1436692691d56 0x1c2c27d800502fa 0x411c81986350986)) (q (w 0xde44e1910b1ed6 0x443c3b28759073a 0x5f626e808f214a 0x1b3415782df0121) (w 0x8ea048c4b10932 0x17340bc423b85ce 0x85c48d800b0476 0x411c8198203042a))) (q (q (w 0x211a0bcc08f0892 0x246c2ab84e12086 0x353493383170aaa 0xac1f083ff239e) (w 0x1b840bc86e50c02 0x244224872d0ea6 0x15c0be84211122 0x1d644e18379073a)) (q (w 0x1d9431a84c309f6 0x443c7b590472066 0x23c88584dd214a 0x246320890680af) (w 0x251406b88371409 0x68a0bec08f0122 0x1bb4015860108d2 0xd141a685710aaa))))))) (q (q (q (q (q (q (w 0x5f47b2891a8477 0x411c81986350476 0x3dac34984492216 0x9841a2839d221e) (w 0x137485280570d2a 0x7b4082423b811e 0x2d9404381a10346 0x246c004817d0b9a)) (q (w 0x80c10a821702f2 0xe741a683450476 0x442c823903306f2 0x112434a8b2304c2) (w 0x443c7b580570d26 0x21e04784dd214a 0x175c0be81f90a6d 0x1c2c2a7817b0bba))) (q (q (w 0x242082c4dd09f6 0x155c2b887ef01ae 0x17f435d81050aaa 0x85410b891b07fe) (w 0x40cc31a84c30406 0x1a54130910b208e 0x3dac02b86930892 0x21c64886e30dc2)) (q (w 0x23c88784dd214a 0x146e141058eca 0x17fc1ff80210d7a 0x324437081051216) (w 0x442c3b28635010e 0x42948878f6b2066 0x15c34a808f09ba 0x7b40be891a80af)))) (q (q (q (w 0x175c29b815b22a6 0x411c27d870b0bba 0x12cc61f82dd2216 0x3dac02b90330eca) (w 0x21e04784dd221e 0x85448d80d70fdd 0x119404886050406 0x19ac04385570af2)) (q (w 0x3dac819904700ae 0x18d4261910b221e 0x2419b4057811e 0x110c2f48f771f82) (w 0x19244c24087888a 0x15e0478057020b 0x17a478082151315 0x5ee082808e82f3))) (q (q (w 0x5ec27d81031265 0x247c02b898d14fa 0x23c31a84dd02f2 0x40e0478cbb000a) (w 0x1a1a0bdccbb011d 0x5f644a84410b2a 0x17fc01086bd04a1 0x3c0410a8179169e)) (q (w 0x5f20d1c46f0bd2 0x2c044c6417da23e 0x13ec7e0893300ae 0x23c31a817b0bd2) (w 0x15e047905b0206 0x1c6a081c25b18b5 0x8ee32e817b8eda 0x11d2157c593248d))))) (q (q (q (q (w 0xcde0a8814f022e 0x42d21b9c4a3218d 0x18c02f878908ea 0x44441974337866e) (w 0x24dc02b89388843 0x4c400544459286 0xcf419d832088df 0x1bfc2d48ee0867b)) (q (w 0x15560748f0c8a6f 0x24b22b8c6571dd5 0x15443ed45958e0e 0x173e8ad82608b9b) (w 0x173a2eec1371e85 0x38422e7c6ef05ee 0x12be25781d30b1a 0x17f6149829b0c31))) (q (q (w 0xfce21d83f30871 0x255435dc05712c5 0x1b1629685270d7b 0x5c23f7c2e71b79) (w 0x17940dc835d1c56 0x3c14089844b0442 0x11245a58977038e 0x169c31a865b121a)) (q (w 0x205c5d58e6b0b46 0x247c462887d0f82 0x29bc46588011db2 0x26141c2824112fe) (w 0x5c62c0852b169a 0x46c19086d91cc5 0x200443e817112c6 0x25fc53788cb118a)))) (q (q (q (w 0xe145a68241130a 0x25520b8c5810a56 0x27dc7fd483d99aa 0x20dc8da487d8986) (w 0x7e40f68945121a 0x42c244ac2e70382 0x2e3c49948c58986 0xbbe60c82ee9217)) (q (w 0x25fc4c28e07131a 0x4540d98bc511ea 0x61a48dc9631926 0x2bac4c2898b8c7e) (w 0x9044fbc97f1387 0x3c72502c9630a62 0x281e48f91591532 0x25dc2f48b7702f2))) (q (q (w 0x27840c3898d0c8a 0x6cc1a08fb51266 0x1a9c4c5897f0caa 0x255450288f50b6a) (w 0x53253cc9631236 0x2c248ac887d0866 0x1ed447a863b12ee 0x25542618ffb10a6)) (q (w 0x21f476c808c90fb 0x25fc7fd88531002 0x28545ee8933131a 0x29e44c291b3178a) (w 0x25542618a0511ea 0x21f648d89630b6a 0xebc4c682ef12c5 0x27221d7c24112fe)))))) (q (q (q (q (q (w 0x220c43f8801118e 0xebc4c2487f870a 0x16d443e852b169a 0x141c4e18954875f) (w 0x21f61a0897f12c6 0x262c4c28bc50279 0xd044bf83af12aa 0x4f2441c96310fa)) (q (w 0x21f4441852b14aa 0xbbc4bf413d875e 0x16d48d9852b0482 0x258c09e8761131a) (w 0x5e4503893285df 0x25dc2f48b771006 0x61c4bf86350c8a 0x50c17789551316))) (q (q (w 0x46cc4f083af0212 0x1d844c6876b0b6a 0x255209ec963027a 0x14c4283824113ee) (w 0x4f64b1813d11ea 0x424201887f13c5 0x1be40b88517240a 0x3ebc4c686790a4a)) (q (w 0x5c626791df130a 0x100c7d08389101d 0x171c2bb9205121a 0x149476f8e8d123e) (w 0x3ebc4c6838b099e 0x1462177c5b513c2 0x160444c84031a2a 0x24cc1778d7f1dce)))) (q (q (q (w 0x3ebc4c684cf02e2 0x29444f091df130a 0x9044bf86350b6a 0x1be438f865b12ee) (w 0x34ea0b8c13d0a4a 0x42c459781b90a86 0x112c66187c11416 0x7341c588cb1186)) (q (w 0x2c5668449001a 0x42409b85810b4e 0x2fac28c920517da 0x1be42018407081a) (w 0x6e67d7898d0a4a 0x314c66190b31bad 0x10e4331849f00be 0x20a48de8c7d16e2))) (q (q (w 0x21ec4408a0b133a 0x4562177c5e513c6 0x5221d7c0b91956 0x4241b2842b039a) (w 0x87c3328a97044a 0x226c62f90bf237a 0x1ed443c89db10ea 0x42c4423883f1086)) (q (w 0x1304529800b075e 0x24cc0dc8bed0de2 0x50c2da8a5113c2 0x1d6c177840d0806) (w 0x263433c817112aa 0x18d432d89771f5e 0x25fc8ef89850e3e 0x4f437c85250482))))) (q (q (q (q (w 0xebe2a390ac8373 0x19f48818a6f237a 0x210c43c89db10ea 0x19e40a390b1107e) (w 0x232a225c3850bca 0x1304881851920da 0x14c61c286db0da6 0x1f7c15f86650d61)) (q (w 0x2fc486885d0512 0x112c05c80cb22b2 0x10340dc8531028e 0x1d6c1778403080e) (w 0x27840a1817112aa 0x19e431a85b514a2 0x477c4c28faf131a 0x1c7c32d89770bca))) (q (q (w 0x1494120897f0df2 0x32a448f4147827a 0x172c44a800b23b2 0x2fd40b3816b0262) (w 0x23d4283895518da 0xe1429286f9028e 0x26342da8a5113c2 0x45c20b8c13d1f5e)) (q (w 0x5c449941b983ee 0x340c10f84031a36 0x3c7c44b887918be 0x29444f081b911ba) (w 0x196c4bb86350b6a 0x25fc33c86f90e3e 0x3ebc4c685250482 0x23d409e91df130a)))) (q (q (q (w 0xebc5664171828e 0x346c499867d2206 0x38ac85f821f0806 0x21e44ed8c5f1a06) (w 0x3c7c16088970d62 0x2042177c5e50cf2 0xd6c62843af85ce 0x3a3c70c890d123e)) (q (w 0x4c4499800b070a 0x1d40b4904b0266 0x2e417788dd03ee 0x141c4aa875b02e2) (w 0x25fc4bb814711ea 0x26144f086350cb6 0x294438f8241131a 0x1be42928faf23be))) (q (q (w 0x10f209ec5b5027a 0x2c9483d41478eb6 0x26c20b8c109039a 0x22cc453880110f2) (w 0x3ee451d824885df 0x1844510444b842a 0x93c5538b508a0f 0x18d46bd90328a63)) (q (w 0x151e0ed91988a87 0x1af22e3c76d1fb9 0x5545fa85452002 0xbcc18a45cb8d8a) (w 0xc64123827706ea 0x1af61d980f30426 0x87c1a8898f0649 0x3cc10986bd0632)))))))) (q (q (q (q (q (q (q (w 0x25144998383121a 0x42402b89630266 0x3cc0b581ed03f2 0x8c422c46bd8d8a) (w 0x1d8631f898488b3 0x397c2488cdf2081 0xbdc4de8a4510aa 0x21ee1188fbd0dde)) (q (w 0x3e4c1f7864512ed 0x3ef43b0897f10f6 0x171c37d8635130a 0x1ed4435860e87df) (w 0x15c4c445c78f56 0x10cc0a8460f827a 0x1c4445987b51456 0x34ea3b0c989011e))) (q (q (w 0x16fc01f84730ab2 0x13fc61585c3132e 0x33c307896d0986 0x3bfc2168eac807f) (w 0x110243dc08f1cba 0x160c43d8e4d1aa6 0x1d84067803f0b12 0x22c450589ad10ce)) (q (w 0x130c38888a9114e 0x73c4c4860f12da 0x24ca01fc60f12da 0x18d48a3476194fa) (w 0x183c4b68989011e 0x276c304487b931a 0x183c4b688a7135a 0x25fc3888989011e)))) (q (q (q (w 0x18264c4898d10f6 0x229c4bf860b1709 0xe14388902f20ee 0x23c31a86091266) (w 0x25b44c4898d0b16 0x2e47af46098c1e 0x72448f8dab0a86 0x24342a1c5611626)) (q (w 0x18244a28fa90152 0xfc47a808f0986 0x25b44c4898d0b16 0x150c64940a98c1e) (w 0x26342c5808f0986 0x2a43ba896d1312 0x26342c589970c1e 0x150e307896d121a))) (q (q (w 0x150c4d6885f2249 0x25b44c6858b121a 0x39ec4c445438c1e 0x93c1178c928c13) (w 0x3f2c0708bf50016 0x18244cb810921c6 0x1dcc16e854303d6 0x26342c580a90eea)) (q (w 0x183c4b684dd09f6 0x23d44c4808f0c6a 0xd6484840a9807e 0x2fc44ec45439406) (w 0x383c13a8fa28c13 0xc6c00591491fe6 0x25b482889888c17 0x416a3bac9450c1e))))) (q (q (q (q (w 0x40ca43dc63523c2 0x83c108860b2232 0x3e8a43dc63510f6 0x24cc2c6887b1cce) (w 0x23c307896d0eea 0x2a401f88f51312 0x21f610b82508eeb 0x40cc5fa860b05ba)) (q (w 0x3e8c837812b1efa 0x38da43dc63510f6 0x24cc307896d0b1a 0x23d4054877510f6) (w 0xfe4c4808f007e 0x25b42c0858b1b19 0x404a054c03f0c1e 0x3dbc25f898d0cee))) (q (q (w 0x26b44ed8b150806 0xfc328860f12da 0x3bc3be40a98152 0x165c48647758172) (w 0x25b405c80ef0b2f 0x1a34620477d8c1e 0x34470d487b8ebe 0x25fc72b897690ff)) (q (w 0x1392440c63f0c8a 0x4a423f84251712 0x282c4d68b15132e 0x162c2e1886110be) (w 0xecc1f789331402 0x1c2c307896d0986 0x8440ce447f807e 0xa1472885ff08d2)))) (q (q (q (w 0x29ec499419d8bd2 0x384015860b0406 0x1e0a234c4dd0172 0x25b427d81570366) (w 0x2bb2305c03f0c1e 0x1374234819d0aae 0x17a45bb88f505fa 0x483404389dc833b)) (q (w 0x182c0ce83e1084a 0x25fc4bb85e9183a 0x130c27d863f0c8a 0x25b430f890d0c6a) (w 0x251430786a70eee 0x61c01f888108fe 0x183c4b684a911ea 0x2e40708596810f))) (q (q (w 0x1d820cec60f12da 0x23d40ce81610256 0x126c64e89fc833b 0x584050863b0212) (w 0x85c014802512ee 0x2dd42c58187001a 0xb7c128860f12da 0x261432e88f500ea)) (q (w 0x2bfc5824029807e 0x8bc119893312fe 0x87c0ce80290016 0x23d426180751bf2) (w 0x162c4c2876d128a 0x25b401f808716ea 0x35b40be40298c1e 0x2e4c4c88405084a)))))) (q (q (q (q (q (w 0x282c4d689db1736 0x12ac2e1886110be 0x4a40bec58b0986 0x676307896d0ff6) (w 0x3d744bf89f10b85 0x25b426184fb0366 0x2892234c03f0c1e 0x24cc23481091eba)) (q (w 0x162c01488dd033a 0x1db45ba8187128a 0x261401f860f12da 0x201401f4029810e) (w 0x2e4c21485bc833b 0x20fc50589ad10c2 0x284c5c944298b16 0x10a42708425085e))) (q (q (w 0x10a214c58b0986 0x22c7bc821f0252 0x2bbc22084e51bf2 0x127421a842f1eba) (w 0x15642618abb0936 0x24cc0c384290abe 0xfc014858b033a 0x25b447a8087130a)) (q (w 0x212c505884f0c1e 0x10142128fce8087 0x212c50580430816 0x10a42af85590986) (w 0x3034307896d030e 0x183c4b6858b033a 0x61a014c0870052 0x390c4bb897f0c76)))) (q (q (q (w 0xfc014898d0c5a 0xfa014c087130a 0x10e0438985142a 0x3d74512812502f9) (w 0x7ac0f4894511ba 0x25b42148561121a 0x10c4c681870c1e 0xa647a80870052)) (q (w 0x25fc3ad84a920b1 0x197432a865b130a 0x10e01f860f12da 0x183c4b681c90051) (w 0x25fc63b8976810f 0xfbc31f86451266 0x25b426181871402 0xecc01f870b0c1e))) (q (q (w 0x5f46108c9e82fb 0x237403a82db049e 0x183c4b681c103a6 0x7544a2417d930a) (w 0x183c4b688f502fa 0x25b40ea802882fb 0x37e446e419d8c1e 0xb7464f8c2103a6)) (q (w 0x5f40ce89450eda 0xfc47a860f12da 0x21c48680290382 0xa431a81868053) (w 0x208c50588c48053 0xfc32d804312ee 0x25fc60e89768087 0x14d40c3863f0c8a))))) (q (q (q (q (w 0xfc30784dd09f6 0x21e4c280290286 0x28544c6858b10fd 0xfc307896d03ca) (w 0x3caa0bec0870052 0x21c0be89450eda 0xa40a180d10086 0xfc30784dd09f6)) (q (w 0x13ec0a185348053 0x25da021c60f09ba 0x25fc58480878c76 0x137411d876d0dee) (w 0xa4046803f123e 0x17a45bb817882fb 0x18fc322897f12ee 0x5f40c3c9850c6a))) (q (q (w 0xa4046891f09ba 0x23426e818682fb 0x25fa0c3c029123e 0x8f431d885f0152) (w 0xc544bb81e70b86 0xbd431888dd1eba 0x23d45fa807501c6 0x251404689df070a)) (q (w 0x28544c6858b02fa 0xfc014891f030e 0x159a054c60f12da 0x291429a815902ba) (w 0x13ec05489330df6 0x5f4046863509ba 0x183c01f8029123e 0x18d40218a448153)))) (q (q (q (w 0x10e01f8029011a 0x30a40ceccab1859 0x23d43be83ef8636 0x5f44a286fb0086) (w 0x247c0c38a15131a 0x23d2021c03f0052 0x10c49989df0efa 0x247c0c38a15131a)) (q (w 0x183c4b6803f0052 0x25fa021c17d128a 0x120c7b38215010e 0x15840ef8428810f) (w 0x10c043885d121a 0x61c50a898d0152 0x247c046817d128a 0x183c4b6803f0052))) (q (q (w 0x1b8c1098cb48053 0x197443789131ea2 0x59a01fc13d00b2 0x26142a28bf52142) (w 0x25144bf81df007e 0x14bc4b680590482 0x24340148955027a 0x25140ef9008807f)) (q (w 0xa44aa896d00b2 0x32ac8a44043930a 0xe0c54840879266 0x7044a282c1010e) (w 0x2fd40b3816b200a 0x1b140dc854511ba 0x4144c2802912aa 0x10e4c480431312))))))) (q (q (q (q (w 0x2552043c19d1265 0x32ec046c0291076 0x10c4378087128a 0x2a601f8989121a) (w 0x2a402c85cb2009 0xfc4c4802912aa 0xd2408182608153 0xbd43c58a5916fe)) (q (w 0x29ac005417d89a6 0x24cc1788cab1776 0x21bc65d817d011a 0xfc0218989128a) (w 0xa44aa80a9121a 0x2363628ec28087 0x2624054804300b2 0x10e0148955007e))) (q (q (w 0x28fa054c03514e1 0x34d2069cae101a6 0x2d8c5a4417d8ece 0x6768168f02830f) (w 0x1016268856f1d51 0x258c212ce3b0085 0x14b407b857514c6 0x14b407b84248853)) (q (w 0x10964b68a6312c6 0x26144379033168d 0x3f3440988ab1fa6 0x26aa217c94512fe) (w 0x10bc4c686ff1c7e 0x7e42e8810315be 0x7145f3813d1312 0x169c48681b911ba)))) (q (q (q (w 0x10be1a8804312c6 0x10bc0b285cb02d5 0x133c2d38ee31d2a 0x15dc02189631892) (w 0x26242148449084a 0x25b409e852d080a 0x15145fa440581ee 0x59a212c0f702d6)) (q (w 0x10a607b854517ea 0x21e21480f7010d 0x476404d8fc31b35 0x24c2a582771f22) (w 0x40c6468d6b06ea 0xc540cb82f30402 0x119401680271d2a 0x312426781311fee))) (w 0x10142da80f714c6 0x9e212842902aa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,846844682385792929826500698131),(1,220453289377796),(19,75263602232841539411157145),(20,712789),(21,8560320698774942154901),(29,572010483352567861),(31,9187293786012086599767),(33,815237304729894999),(40,117661570228367),(43,123703179010133),(44,1008923427472842905),(46,12101573076290661130247),(52,7969714099905612619911),(60,1207024624592855044),(67,972894629648343094),(68,85771571437601),(70,8301904112020087799929),(71,66527433515093),(72,1035913684323213340),(74,1121528810111811717),(82,25388475337674377253666820),(84,1697904891965546503),(86,69823915677937673894011027),(87,127008962437301),(88,6936696433976968110220),(89,1085494519158989007),(90,59244043621148172366184581),(95,1824004580007124998),(97,1085491218207924381),(105,93089317490890625937285126),(106,141303419248704),(109,125906699346101),(110,71637304308265030409142420),(111,25389360799403214108672004),(128,810733705035423879),(129,105565801275548),(130,16107118697),(144,1787976884513071108),(158,2040033),(159,954848893111279751),(160,77077544414117043620905126),(163,12102090990248815886344),(169,140202833617053),(184,5571488703150309974036),(188,8560329707623464476804),(189,1121531563320606913),(190,77077913376038258994585776),(194,1144037465621504206),(195,869295345544577188),(196,36573843384974869593858077),(198,11806335077677747380245),(206,8276203673190637081293222075170845),(209,8892375605650516508853),(216,12617964798072049639446),(217,1121523315171057814),(220,1013428673683030161),(240,1261043631469543441),(268,9408970008105223291046),(269,1040432131183157383),(274,2140065532221906542598),(282,1040449723704950919),(285,136905708413121),(287,901327947130241644526205239364),(288,16711999704),(289,9408852905719624155286),(300,2361457992901016780828),(313,126458401448087),(319,8892402627796626940069),(322,594282855829226881257624019092),(323,71333560125763489279221905),(330,1396146124410445839),(332,1153054008711544992),(334,31133160660864922755940356),(335,2231322579063310801896093310566414),(336,77078282337941882249027756),(338,62871743399174749788635270),(339,8560329707621518287023),(341,815237854485684357),(343,4685968444012919971872),(345,16040190086),(348,175926222905361),(357,41377110018849269175301585575139844193),(358,9445602261083425579153),(364,1148550411634352305),(369,9372026958920956649616),(375,113945095885355379520225302),(390,77380144799411770892746909),(398,1022571721747150195295640870967),(403,5313207285964377669664),(404,74357129229051205103542439),(406,104465886920854),(410,29319845686869884097708052),(411,15090697706923012390937),(412,6899487650419889782828),(414,1396149423549374486),(416,17181909223),(417,126035017979635242799349786),(423,8560329705974398378119),(434,13577312602188096593959),(435,74357830281905344559308966),(436,103915996954781),(441,1585320400853245984),(447,1819524072808636460),(452,124826276857169123924820030),(456,210015244501051),(462,140200686117036),(463,3320796782121629925382),(468,105565935550637),(469,139650863194294),(471,19647332235249081842401300),(472,1144019321397625006),(476,240188780329896536974230421536),(479,4259877915452591575301201934765641463891206161),(484,9482734445510197125286),(487,2398360480549699772420),(488,14093884491595489370191),(492,1107991623890297013),(498,15827815377532200001548),(501,1589822351347335190),(503,9372053975570247262356),(505,812186592599971418775486529540),(514,117110136316000),(520,3837386685925652897799),(525,1148544911525994674),(528,9076667379610442629286),(529,1720444884026376243),(530,972894629648400537),(532,972894629648343190),(543,1567305453124878364),(544,224306412503116),(546,9150598488138068787264),(549,1044961020584829094),(552,15385052987366054699085),(556,72846340961487382308642994),(557,8194856066959439054046973088808964),(567,968358042658816132),(570,1842018978516606982),(572,27203819656174557982982159),(573,841828244254526122352854663188),(578,124825649582289029129879566),(580,633902377437149884405962490016),(595,111225344864159682825822285),(599,4464621029776719274001),(606,131956429430928),(607,1071984270166769830),(614,14757823148216879308818),(620,9076816018189959184531),(621,5172586446448372684998147017162884),(630,1076457079710187656),(631,70126147164367078200475797),(638,108202919607636519708975187),(640,1540282755714834454),(643,7748727257969004527485739950465046),(644,9187550532977523703905),(646,77078245444445487419154622),(648,14966907031),(650,999917878962077846),(653,11363568183911840456729),(664,70126220802707540757840008),(665,886420382019098321365909422143),(667,9408852906269715611783),(673,51177306239630269639748556199158775812),(675,36573843402988166981034006),(676,762659319474357768217977626628),(678,631423777459952433327488295118),(680,218254735982601),(682,990910679572783251),(691,9076662876011016405140),(692,1477237858623922246),(693,3431499767861163425820),(694,864760955564384281),(696,1121528813736173783),(697,121510330744989),(714,1112515566226948150),(717,4686017987457581506613),(728,123160269340877),(729,136905708314840),(739,10367642179909597126688),(742,2140029502324100710409),(743,1085493416560058542),(748,68010268698602297355378833),(750,7932955736241568268423),(752,9445818456958974992544),(755,4464621008333423632416),(759,102762421355449467036540948),(765,1022569908321504767205248802825),(766,13208337187766832455727),(769,1085494517078352022),(772,1148518522441375893),(774,124826092380720636409298983),(781,96218475806852),(784,619042261483807790925434208406),(786,1153058409375522969),(787,70126147164364877029589126),(790,140204444623077),(792,125906229338259),(819,7464206541841990624533795696132172),(820,4021840609816753848364),(823,9408924972660920164535),(824,8560320698774472466596),(830,108203030288100962167349295),(835,945896811412547764048678862926),(837,4464580488029660192788),(843,38387896287281850679427097),(847,1148541613930717359),(849,1144046262788145343),(850,633902075796053850299794063534),(852,255033179546521786635035754500),(854,490941842843090993),(856,38387564223370526038982704),(861,123709420413013),(862,557127727217142490549334253653),(864,77077913376038260135559344),(867,9445818463007429484711),(878,103366241140884),(879,1130522268155822230),(900,1035894441057640470),(907,77380144799408472895103136),(917,162184005533772),(920,70126147164347284642439316),(921,9408884439712303276198),(928,1153058409375506585),(929,9482775003198496850098),(931,131951059804241),(940,1153061708313116862),(941,15301517381),(954,102765373077730825821921362),(957,213856219611140),(959,216055242866692),(960,218254266122244),(962,124824616366432827151122451),(963,222652312633348),(964,224851335888900),(965,7748447747163028619411),(966,15384967400829044949012),(967,3969995446639476106742808559564879400465448988),(968,34155733486841473364394004),(969,12986944728738130296861),(970,3547445),(971,1860039978257006617),(972,213858904293420),(975,147890354372684),(976,31435871731111196889497625),(977,3763397025106856566790),(978,128452426897000134244352014),(979,1540282755446136851),(980,13208337187768711176199),(983,3449113),(984,31435023095294520595759112),(985,3514649),(986,3547417),(987,3350811),(988,3547421),(989,3383583),(990,11843318662559812943920),(991,3514655),(992,3547423),(994,3219749),(995,3252517),(997,3350821),(998,3186983),(1000,3252519),(1001,89168609517391311655813126),(1002,3350823),(1003,124826092151012864009969687),(1004,9408695262138332397718),(1005,217707194990636),(1006,216060075294796),(1007,222105241501740),(1008,572019281996030039),(1009,4169396557355917385756),(1010,222657145061452),(1015,1396198901975277621),(1016,544991085618315332),(1017,1022608598670229528097451335705),(1018,2454332512987560175262018752946198),(1019,1148550411634614491),(1021,38386973832963681350492182),(1022,127554354995209),(1024,3547447),(1025,9187519004480456024215),(1027,2250764014361342476316),(1029,3350845),(1030,1040435979809554582),(1032,19647332235247982129446932),(1035,3547457),(1036,3318085),(1037,544992186069606422),(1042,3449161),(1043,3481929),(1044,3514697),(1046,9113736533434378395812),(1047,1387163114612752404),(1048,217709342736460),(1049,4464580475937112850464),(1050,4686017987456105054240),(1051,85766269542453),(1052,762589200042650530362150666244),(1054,140754200223828),(1056,9076694401208206639236),(1058,3514709),(1060,4464598511778850898005),(1062,1107986125795221654),(1064,124830151204892791280509015),(1066,1044962122311188663),(1067,217707664891948),(1069,1013431426824650909),(1070,99517480542356),(1075,3514721),(1076,8523538487),(1078,628947897750361596845895303334),(1081,126034501659974905484714052),(1082,3481957),(1083,97019507005258390101475335),(1084,3383655),(1085,77078208564476386293039201),(1086,1044961019443609733),(1090,4132561614353581309996),(1093,1121523316177797284),(1096,77380144857964065217847501),(1101,3481969),(1102,1396185709312139317),(1104,1860053722890649650),(1105,9408969986663605567636),(1106,4464580473187864035348),(1109,3449209),(1110,103915929854108),(1114,4464580473187998277652),(1115,99516809379987),(1116,125906229297299),(1117,1148518522240204950),(1118,4464580475937247166496),(1119,1396146124410372121),(1120,572023677492101152),(1137,140754200477925),(1145,7969817686545802666135),(1148,860288146155643045),(1157,819701865788121113),(1160,1022593786340566717746348089438),(1161,1121531562716471449),(1162,85768417288277),(1163,93702598165046504173256710),(1164,4169401060404111065105),(1166,4868332964280174423327107244474504),(1168,8486204891529061244949),(1190,1026937271394050132),(1210,999917878961823879),(1217,999917878961578119),(1224,1540287703718486098),(1225,1107989974220185750),(1226,103366241001605),(1228,6383316631413488566420),(1229,1720444882952806462),(1230,3416421),(1231,279807698323500494243930701892),(1232,28412966809682178847457288),(1233,1540284404713701401),(1234,11363577188362718978073),(1235,11363577188362450542617),(1236,77078208519413446548111414),(1237,9408812373322977894598),(1238,3383639),(1239,886464203882927368394072686599),(1241,3383607),(1242,1396185707164516377),(1243,25691961310803128658108438),(1244,1747451633954234372),(1245,3689546993467687747588),(1246,1071984270166614182),(1247,933433086857085603257308643353),(1248,14093884496544566927422),(1250,66498963579883003948712076),(1251,19647258394216945212899336),(1252,945879886451019090203496603670),(1253,115463853326531619990200342),(1254,436899747228819511),(1255,1540282755446104086),(1256,8117540287063797244038),(1257,1396149973036736534),(1258,1396163717401862197),(1259,9408839395470833500310),(1261,3383679),(1265,13208364209916567396422),(1266,38387859393794253418905662),(1267,11437553349376742924335),(1268,59152937982236026147248892085931458596),(1269,631422266376491898638158921885),(1270,136904768675993),(1271,33854018585810625662386222),(1273,3137889),(1274,188022595969049),(1276,77077323035185857238147225),(1277,240188780772708476631948460052),(1279,111225640025578959729721392),(1280,141295700869184),(1281,762659319474267695125717221380),(1284,15385052987366524493860),(1285,3416405),(1286,106115020243117),(1287,2629753),(1288,544988887400448032),(1290,17114800369),(1291,1860056472475123774),(1292,1589840494832894014),(1293,62870046267194771252543621),(1294,14130642861308592652320),(1295,25692699239112873404039188),(1297,1153054008711561404),(1299,1589803657367797780),(1300,2531449),(1302,9076843046387409870887),(1303,544971293200875552),(1304,38386973832963681350451225),(1305,38387453479834795660148768),(1306,11474311698749485088793),(1307,279807698175894996663237214240),(1308,1720444884832100399),(1309,12953534641),(1310,544965795038658580),(1311,1387138925356941332),(1312,1441256895997812768),(1313,616559125415038340758349267030),(1314,136904768684215),(1315,12483698833),(1316,117108257234996),(1317,9445818463007228428464),(1318,3320765255823988736044),(1319,77078245457959033134047404),(1321,118209782366343),(1323,103366241001619),(1324,117110606307475),(1325,117110136283270),(1326,99516339626118),(1327,1107986125593690175),(1328,3088693),(1329,990910129817165977),(1330,1148522370866495638),(1331,1148524020133937302),(1332,7748761920290473498058605715767332),(1334,1107989974219931795),(1335,14093884491596093440062),(1337,10330415388002196004872),(1338,3416373),(1339,594278926303732231058777817224),(1343,7464206540028528018035522840608772),(1344,8855464059666629992472),(1345,1071984270166769847),(1346,6490650874821122007319212233850909),(1347,140200551833772),(1348,29319845709414273399390228),(1349,725165861937872960),(1350,36573843258872980180303901),(1351,21542936680),(1352,4464580475937247068192),(1353,4464580490782197825556),(1354,1720444882952609847),(1355,116010759012502),(1357,1531270607113969684),(1358,140204444418241),(1359,1144019321397624999),(1360,72846562326919316090921136),(1361,279807698175895012607363776544),(1362,945856316234855744563084771390),(1364,1819489987813892140),(1365,544988887400505409),(1367,968374537145335958),(1368,3763342978061292347396),(1369,100615582834820),(1370,108203546882508916916019270),(1371,215421214167891416914290016281),(1372,3800277004653611393031),(1374,11437553318590417354790),(1375,1855518784765788192),(1376,972861642218995733),(1377,7969714102104837128325),(1378,9224412492627606724791),(1379,13023838211936069525533),(1380,3137879),(1381,122113314206227216806109216),(1382,14093884491596093440065),(1383,31435650401713008196976648),(1384,34155991763780351859884040),(1385,31435650401713008331194376),(1386,38387195238940657437827097),(1387,2361457992901016723484),(1388,1148554809748234456),(1389,8855482116403384385732),(1390,2361467001749538906140),(1392,1387141674270367780),(1393,100617461989524),(1394,1000348642757232654570198564870),(1395,2793801),(1396,7121298999746992775313),(1397,136905372737689),(1400,11806488200064608370720),(1401,8377209640306520402260713070321689),(1402,108210298305266000844955695),(1403,1396149973036736550),(1404,13825794191),(1405,38387896215219308503482400),(1406,3514711),(1409,100617327837351),(1410,11437553318590417379366),(1411,12544222866021097578525),(1413,1148554809681133743),(1414,1387199398496583700),(1415,9445818439364641030301),(1416,1026926273861558336),(1419,1585329197751697440),(1420,9445818464106941382829),(1421,1544788004811014176),(1422,1153058409375523029),(1423,3468379737512246435893),(1424,9408924972660719100111),(1425,140204578291884),(1427,29319919505397767626555414),(1428,1396151622304178214),(1429,1261090910939324424),(1430,1585336895406874641),(1431,1531279404817883218),(1433,122414069556793613960232966),(1434,7121222419309793493125),(1435,74357830281905344559399084),(1436,9445818460804647608401),(1437,9076816018191838306482),(1438,1121528813937500376),(1439,1261090910939324436),(1440,1026920776303419446),(1441,999917329071923353),(1442,8892393620595224207441),(1443,4686017987456105152544),(1444,103366375415972),(1449,60819442221795472521859221434713882694),(1450,11363577185613537116185),(1451,1261055728781828116),(1452,9076811514592278274198),(1453,31435650392705808942235656),(1454,29319587432472643843104788),(1455,12101573076292473503812),(1456,19647332181193240051105812),(1457,106115557138606),(1459,16174760113),(1460,279807698323500492044639010848),(1461,1589827848435712068),(1462,31435650392705809076748320),(1463,34155881083315910609518624),(1464,12101573074642400837702),(1465,141304358969456),(1466,141303955308656),(1467,1080991469287522437),(1468,1261038134381191188),(1469,2531609),(1470,1261021641035644935),(1471,99517749108884),(1472,11363577184513824161817),(1473,27203708975713965157335084),(1475,12138101729434332725256),(1477,15237582613718174720022),(1478,4685909890619016650777),(1479,382841706145816601),(1480,29319845686869884097691656),(1482,864776896871931929),(1483,1720444882952634419),(1484,27808430103891370167156756),(1485,1531277205324841037),(1486,572023679639543833),(1487,1396146124611698710),(1488,972894631594008597),(1489,31435023104301719850500104),(1490,139652338819167),(1491,10330415389651463372805),(1492,117112149426308),(1493,136904768676053),(1494,1540340480477945881),(1495,74357719601440902302318798),(1496,1585320400987488321),(1497,1585320401323089985),(1498,3579060207452397240342),(1499,1107989974219931699),(1500,9224480046622218576019),(1501,7084410011351044554900),(1502,1585336894333091872),(1503,1121531562716569753),(1504,990910679572709445),(1505,972895731307806868),(1507,1860056472005304385),(1508,9445818464106941358256),(1509,1540300898461999129),(1510,13208364209916567248966),(1511,124825649627337670324174870),(1512,9445602264933125587089),(1513,9445881489759759761553),(1514,12101573076290661195793),(1515,14093884496544566927454),(1516,1769943792292634630),(1517,9482774999350541475990),(1519,139650863194285),(1520,117657945956485),(1521,1261043631469543432),(1522,1535784652907249672),(1523,8523409190731657134287),(1524,9445746381771072979101),(1525,9076811514592278274246),(1526,972895730301067411),(1527,968374535333134468),(1529,9408965501208202059959),(1530,10268852361),(1531,106115557081245),(1532,86321931657353),(1533,257515709270439689015296950280),(1534,1107994922022486151),(1535,1144046262788087982),(1536,38387490413869084560539692),(1537,15237479035876493942822),(1538,1855536378629718081),(1539,1148541614467752086),(1540,1148550409084117152),(1541,7748474768760792842387),(1543,77380144799411771631329440),(1544,77380144799408473029337248),(1545,77379554476576516559077533),(1546,9076870067981147463751),(1547,17046429783),(1548,17047404639),(1549,972865490711134341),(1551,1261055728781828104),(1552,1153027619224346784),(1553,1040435979809603759),(1554,3088727),(1555,4464580491881843572791),(1556,9372053975570247237780),(1557,1585320401457225760),(1559,9445602263833748177041),(1560,1148524020133937318),(1561,9076811516241478590614),(1562,881479806750249125659288428580),(1563,103366240837765),(1564,9372067512759623278742),(1565,9076843046387410083975),(1566,6973414252596089569312),(1569,124807187701924),(1570,12101573076290526912520),(1571,1044961021927006341),(1572,968391031027835033),(1573,77380661420849018577494191),(1574,12101532533448654258181),(1575,9408852906269715513494),(1577,12545105580344356315145),(1578,9408915964910768808070),(1579,13208364209916567281702),(1580,127008962683013),(1582,1031423832416747653),(1583,13208364209916567396390),(1584,9408852905719489896601),(1585,9408852906269715611798),(1586,4464598511778985189444),(1587,9445881507354026451127),(1588,100609542119447),(1589,111225861422538290866479152),(1590,9076770979995400216723),(1591,9408852893623183974550),(1592,126033652911562739270451205),(1593,13208413748962578186278),(1594,1144000075715584033),(1596,572007186294120473),(1597,1148524020133961878),(1598,12101532542244747419653),(1599,532369531816794499237045960839),(1600,4464580493526949871636),(1601,1121500773102297223),(1602,74357719601440902302277839),(1603,9445881518900173586611),(1604,9076798001594171441305),(1605,7969952822022145908869),(1606,123160135065756),(1607,572023677492002848),(1609,12214525975),(1610,9445818439364506919072),(1611,250091091644622525645818544165),(1612,140754200363191),(1613,9445881516151260635312),(1616,9445818460804647592017),(1617,1396163717603188789),(1618,36574175475913290428973073),(1619,4464580475937112907805),(1621,100617461858437),(1622,1144039658134380649),(1623,1026920778719633462),(1624,131956697145449),(1625,100616522317956),(1627,9408924968811891458255),(1628,1441221704109490201),(1629,15301812329),(1630,9445881489758954430617),(1631,12987016787981905698841),(1632,103366241173637),(1633,3136320334185749331972),(1634,12544240884268098887705),(1635,12101573076292473487368),(1636,3579051200253008257049),(1637,27808430103891370167140360),(1638,7221379674952900441184299689615428),(1639,1032498818955718821412696924228),(1640,9076766473646993752159),(1641,15384967400829514850324),(1642,140754200223957),(1643,1261043631469527057),(1644,17531453733450004876681220),(1645,1720444883154198590),(1646,1837530776884428881),(1647,5152326320672602181024429347627174),(1648,819738705199775877),(1649,1585320401255964704),(1650,14094708658023879335961),(1651,4021840617514677665836),(1652,4685909893919564873760),(1653,9445881502405955821775),(1654,1396149973036507155),(1655,1531277205727518788),(1656,12987079838376621506589),(1657,12987079838376621940768),(1658,1261054627055607827),(1659,38386973864499874327928857),(1660,140202699579596),(1661,103374595022295088895549462),(1662,29319587351400703724855321),(1663,1720444884026662967),(1664,1823973793681547270),(1666,14094708658021262041135),(1667,12987016787981436035104),(1668,1396149973036711961),(1669,3137817),(1670,13023973324872827199510),(1671,614090803299736137216784990368),(1672,990910679573217301),(1673,9408965508355497582782),(1674,118209782145156),(1675,1720444884831576111),(1676,1720444882952527919),(1677,7969961822626344386713),(1678,4132561616003654074417),(1679,4132561606655657517102),(1680,9408924967160811806901),(1681,1396146124343336982),(1682,13208337187768912715823),(1683,544994935452770340),(1684,13208337187768711766095),(1685,106115557138460),(1686,3088665),(1687,4464580457792821968904),(1688,277313379838514087694780465161),(1689,200118431785009),(1691,13134568226422474448964),(1692,119696643221686665118744605),(1693,230284051016056423103342886916),(1694,206716307120229),(1695,1720444882952659003),(1696,141295700803648),(1697,10551960975468025610262),(1698,107598235323386772811522116),(1699,4464580457792821952520),(1700,13208413748962577801223),(1701,990910129817288852),(1702,12819341489),(1703,108312969494662),(1704,12101532540045589946385),(1706,631424987049895369756034728126),(1707,968378385771700374),(1708,959366236432646278),(1709,22079807592),(1710,544992734885740552),(1711,453124442237842974866498371671),(1712,972895727079120967),(1713,13134824933800324931652),(1714,423386195876323335),(1715,886461786031288140784654999584),(1716,1720444884026376251),(1717,67707889651730002742575252),(1719,8892375605650314944687),(1720,9408947493957323702462),(1721,9076798001594171441302),(1722,7748194933777994114737284432904236),(1723,1531274456948449348),(1724,9408947495606255362220),(1726,7261652348774667755357265938145318),(1727,8412688192243149996164),(1728,1026939476591943827),(1729,17046446175),(1730,1108018014988058799),(1731,609133602681357536392912240786),(1732,1477288986652753928),(1733,8043753310768959438996),(1735,2941239),(1736,1824027674583752780),(1737,1783495277937418316),(1738,1121517267924459668),(1739,9408961006405808742613),(1740,77078245480472634096861318),(1742,138000857333908),(1743,62644859323837023775130256414750220296),(1744,29319919473846178935898120),(1745,70126220933327874010955926),(1746,869294244891959444),(1747,1445689568937787414),(1748,29319919527918515213860884),(1749,29319919527918515347783700),(1750,633902378211994207992644591822),(1751,8523395679932774531204),(1752,38387896273767753061204000),(1753,66498484090639526938181777),(1754,77380661420849022000152751),(1755,959366238379032733),(1756,1144046262788169902),(1757,106397573658627413702639648),(1759,1396151622304153625),(1760,886471457437845056170932953120),(1762,11437445232199360462895),(1763,886458763716739102561779728391),(1764,421967249968925371922678417641454482661380),(1765,108210962388052657274740804),(1766,9799082121),(1767,1477290086164463684),(1768,1585320400517718048),(1769,1107989974220161199),(1770,8191327264458147291289),(1771,881501563393400308432514744324),(1772,12544240884268098854917),(1773,23690420328),(1774,4464566982732698845216),(1775,131407076188294),(1776,42374213577182033815137242367451644038),(1777,1013431426489106636),(1778,8302007727800624390277),(1779,8302007727800893161668),(1780,119859250946199),(1781,140754200223897),(1782,4464621025928092852249),(1783,1585320401456857105),(1784,1585320401456799761),(1785,12986944728738130567197),(1786,69826572509271),(1787,100616454529047),(1789,1076464776828543126),(1790,25233924199),(1791,1950091627557322772),(1792,12101609103439419719688),(1793,74357424381469331744276617),(1794,609136020865042665328319053961),(1796,9445881510650816422063),(1797,29319919527919614859411478),(1798,1080995317645107374),(1801,9408924972111030304974),(1802,25233924209),(1803,544997683829129248),(1806,9187514495383337353363),(1807,31133418946813199999303702),(1808,4169428084752130506774),(1809,8486470664936548933766),(1810,609136020532996765652402487430),(1811,74357424381469331744276614),(1812,3468280650073100206105),(1813,1612350795918622799),(1814,279807698175895011507852148768),(1815,30528956027997586645581844),(1816,36573843403010710727557149),(1817,9445881489759759859872),(1818,8560329687830308896904),(1820,4464580493531446640672),(1821,8302007727797335957652),(1822,572023680713629725),(1824,8892375604550803300525),(1825,140204444623079),(1826,140754200436967),(1827,27649843304),(1828,1085497268072390820),(1829,1121531563320582337),(1830,1837521980522930254),(1831,5903665252851260727429),(1833,9076770979996407218326),(1834,1121527164602982497),(1836,8781695141205171814550),(1837,4132561614353581309989),(1838,1842020078028251140),(1840,272378244514564324466885181462),(1842,9445881505702342967468),(1844,9408965514402811355326),(1845,1013428127954018461),(1846,12101573076290526978065),(1847,1035933475532513344),(1848,1031423832416821381),(1849,8523368657785120546951),(1850,1531279404817883156),(1851,911231467998003576728762228781),(1852,12617964804669589348377),(1854,210469453973824877519932899334),(1855,4464404830053214715926),(1856,544971292731154470),(1857,1720444884026662977),(1858,544969643463712790),(1859,9224480049372071608498),(1860,1387141674270367764),(1861,42373807876991340754215504991204032646),(1862,990910679573217413),(1863,972865490979594373),(1864,1121524414145945734),(1865,4464580470437675474964),(1866,887312492832915590),(1867,1261037034668236822),(1868,10330613566177009647636),(1869,1441187618577842208),(1870,12544222866020157857817),(1871,103670074941846170930438166),(1872,11363577191111229612061),(1873,122113314206227216940310560),(1874,9445881516150320775343),(1875,3375225),(1879,125906699329684),(1880,9445881521099398504670),(1881,9445881514501254799550),(1882,11363577188362316300317),(1883,544953148775776276),(1884,8523368657784918950023),(1885,3689610048812018343940),(1886,9408884439714383716527),(1887,257522057164172478927826354196),(1888,9076770979996205965462),(1890,34156250045217882449068076),(1891,1121518367436087446),(1892,1396149973036736537),(1893,972894631594926228),(1894,8449622214436684669076),(1895,9408879927867479834831),(1896,9408960992110882447510),(1897,19647332235249081641074710),(1898,1585336894333091865),(1899,2576106208444534829790038247866390),(1900,1396185707164639257),(1901,1697926882198462489),(1902,7969961814378463568007),(1903,117110270763141),(1904,9076798002144061571207),(1906,1441205211435032624),(1907,9187478466036428349572),(1908,11363649242107861958661),(1909,1121528813937500375),(1911,9076770979996205637767),(1912,1261061223655587857),(1913,3763342978061292322820),(1914,11363487112521276694548),(1915,8892375584755567239303),(1916,1126035161941164083),(1917,1130525566757953671),(1918,11806208975238779346969),(1919,544953148775776264),(1920,127008962543797),(1922,1441187618913443865),(1923,4464580488032076357682),(1924,544983388030165045),(1925,77380661308244735987212496),(1927,544971293066657824),(1928,140204444549313),(1929,1031424932129742981),(1930,7969714099905612644361),(1931,11806488200064943972400),(1932,77379554490087314971697305),(1933,11437553318590417354774),(1934,11437553318590417379350),(1936,131957301805245),(1937,118486167762956760960385030),(1938,1603343596529541197),(1939,140754200436952),(1940,38387453493361538668937248),(1942,8006846303024618815652),(1943,62871706577752443885592712),(1944,11806353092076257116189),(1945,609136020754362200886062203014),(1946,3431499767861364768796),(1947,1040437629077045420),(1948,1441205211435089980),(1949,9076622340864584368191),(1950,9076798003793396162710),(1951,1121523313090527368),(1952,720660063086247957),(1954,436896997912608790),(1955,13208620915095327490118),(1956,1108016365720871095),(1957,1148524020133838998),(1958,38387859353240412939878429),(1959,127005875388566),(1961,7969961814377993674887),(1962,139653010940109),(1963,1121523864859762841),(1964,53175367506875337320618076055888175129),(1965,8302025743848535490655),(1966,9664471121),(1967,125906363785364),(1968,1022576859608056048777141886980),(1969,86321931657350),(1971,132506654728328),(1972,1040435979809603750),(1973,1148550411634614494),(1974,1837528577726980174),(1975,9408924972660920205478),(1976,38386715538020300621275180),(1977,9445854497302006997205),(1978,886453928013460644046087569414),(1979,127008962560183),(1980,1842018980395655174),(1981,27203967239144242988359686),(1982,131956831363177),(1983,36573843389496062011432982),(1984,1396151622304178201),(1985,193520556818449),(1986,131957436235919),(1987,968391028141875336),(1988,572023678968537113),(1989,4464580457792821968916),(1990,3800484194429417340950),(1991,9408965508355497320620),(1992,9187514498681872752846),(1994,435607954930726939330844252388614507520006),(1995,117110136520837),(1996,13134550210374361849892),(1997,544953148775759880),(1998,1121523313090666629),(1999,106115154436246),(2000,1441187619047645213),(2001,140200014872726),(2002,1071983720075411639),(2003,116010624778388),(2004,12214853719),(2005,68626588210661664615649895393501167638),(2006,945851479941213921694813511790),(2008,14094316844858177626215),(2009,9445746381771072995481),(2010,140204444549345),(2011,13208413752811003355174),(2012,125907034923189),(2013,4169432572404678443025),(2014,1148554809747972279),(2015,1085494515601817736),(2018,1585336894332993561),(2019,1148554810352263394),(2020,4464580488031270838297),(2022,1441221704109490208),(2024,972865490711117957),(2026,636366469308212113727013699720),(2027,9445854489600055492632),(2028,136904701567129),(2029,1540287703248216083),(2031,123705863905344),(2032,4624924244112600478662396315099268),(2033,277313379838514083846355468292),(2034,1396149423549374502),(2035,885524789128048197636),(2036,84122438541444),(2037,7261795921103104352266216754323463),(2038,1130507972356915350),(2039,10330568524683177787400),(2040,1540282755445891091),(2042,968358042658717828),(2043,118207768879236),(2044,4464580474287509880857),(2045,1540287703248683030),(2046,107598567378292548068548676),(2047,111225344864159680141066285),(2048,7969961813278951940243),(2049,609123930057148818479163097175),(2050,8301994206003069091976),(2051,8486430124843791212694),(2053,544997683829129245),(2054,933484170281939972124926468121),(2055,13577312605488242499632),(2056,136904567357623),(2058,972865490711134343),(2059,10330469431197724491796),(2060,77380144655278989489971345),(2061,999917878961954963),(2062,127555161342085),(2063,77379554481079565961142425),(2064,8781695141206178611372),(2065,968389931113570457),(2066,38387933023129165116063788),(2067,9076843046387410722951),(2068,1044962122311327879),(2069,1842034374364053553),(2070,1783478785128718412),(2072,824255499839012999),(2073,126459139006569),(2074,11363577191111095369757),(2075,1144040757646008425),(2076,11437373172956055117849),(2077,7140200496266264110435793509998621),(2078,9076870068535266394151),(2079,130857387729079),(2080,117661570228361),(2082,1148550411634647206),(2084,9076766458802244731033),(2085,972865490711109768),(2086,36573843403005762589687837),(2087,10330559516384411435016),(2088,544988887064780855),(2089,9408965514403885097150),(2090,8301994206003068993669),(2091,7969952794534355206277),(2092,12101573075742046683204),(2093,15436030057),(2094,9445881521099197178046),(2095,574473998380517170498087870489),(2096,15237433991081509568537),(2097,103367843486942513972305945),(2098,846844681832268992830538719254),(2099,5903665252851260653701),(2100,14094852786408309579841),(2101,7896134314484615553175),(2104,7969961814378463568008),(2105,38386973832966430800666646),(2106,4686017987456105054233),(2107,13909417040410885677094),(2108,13909236883231651323929),(2109,1441221704109391897),(2110,1080963974248079414),(2111,102762089250996398223433765),(2112,11437661439067005837365),(2113,17282053276058650089243089997308100633),(2114,968378385771577497),(2115,762601591975086493424551100422),(2116,1842007985816510510),(2117,15237582618667923464254),(2118,1044961022799683717),(2119,1085491219885859022),(2120,161082346160172),(2121,436896997979660308),(2122,74357129229051205103435926),(2123,135802303979684),(2124,126457663250599),(2125,990910679572848773),(2126,1121523864993980569),(2127,1107986123713929267),(2129,4132331908230449299472),(2130,77077913344502613893128297),(2131,1261090917986344985),(2132,38387564200849227957936160),(2133,7969952812676565639318),(2134,34156176249234388490338350),(2135,126457663250575),(2136,1531279404348096532),(2137,12544240880419607060505),(2139,222852783928994738480156295172),(2140,15385039467769401614361),(2141,1540300898462031959),(2142,881519697280694527872081698848),(2143,1720444884026400827),(2144,122113314269304000203890720),(2145,11806425149670295044141),(2146,13577312605488242360365),(2148,36573769570976976991363092),(2149,9445881516150320717996),(2150,100617327526020),(2151,1441256888481579040),(2152,1477237858758156356),(2153,4686017987457581588535),(2154,66498779238544706290983045),(2155,96725429056282854917668884),(2156,4464580488032076357685),(2157,58488607957887477777472231329696677920),(2158,13208422760010325221414),(2159,7748766888976957276835357435682910),(2160,33551012273072582468943916),(2162,1860039978256965687),(2163,13577312602188096577573),(2164,111225344837124888371527727),(2165,1121528809507659912),(2166,1860038328989442086),(2167,13208337187768711503919),(2168,7969952790685863182469),(2169,111225344837124888237309997),(2170,126037453485805520191979605),(2171,102770058298488782395449373),(2172,1787975784867209222),(2173,4464580488032076111892),(2174,881516070503235683983752314957),(2175,123709890871453),(2176,11363649248705133297709),(2177,14093884496544365289527),(2178,84629271732816998652125189),(2179,6752310062980900307046),(2180,11363649248705133256724),(2182,1022627029881942045809036345388),(2184,106115691372716),(2185,9076667379610442629270),(2186,4706091006520444807941596649881622),(2187,1148518522441482390),(2188,127005875183763),(2189,13577312604388730724423),(2192,1819489987679600669),(2193,119696790732591058767208526),(2194,1585320401457291293),(2195,881516675298186882426222067716),(2196,1720444882952626235),(2197,5571461702991948750856),(2198,572023680713629721),(2199,9445881521099398504638),(2201,824242854582960260),(2203,1022608294668062850242652594198),(2204,63477573991950504935607605853692813374),(2205,1540300897656692758),(2206,1031444175731146949),(2207,124830483246286118052438103),(2208,869283249036984348),(2209,83568588398613),(2210,141304358772848),(2213,13134550211474074664996),(2214,13208765033582005379170),(2215,1148524020670898357),(2216,1153061705292882080),(2218,140200686117041),(2219,1153061705292939424),(2221,132506520928429),(2222,959350843269857414),(2223,58336611337101117405700117),(2224,12101532531250101272584),(2225,886453928013460644046087569431),(2226,117108257235078),(2227,1819489987679658030),(2228,8264952076524132671509),(2229,1040437629076996246),(2230,1026926276277772352),(2233,572004986129932341),(2234,139650796011693),(2235,77380144799411771899838669),(2236,124833028320454756947910681),(2237,591802740230241978953385951254),(2238,1022627332334852472087108960310),(2239,12987016787980898795549),(2240,1585320400316006429),(2241,1720444884026638383),(2242,819740900598399009),(2243,7969817682696907849860),(2244,3457034750764152313174613684825386224296443908),(2245,72543814182980427578867744),(2247,1842001386330562566),(2248,8855473066865884733464),(2249,1026906485068472348),(2250,1144046255204147305),(2251,314473343821889584590508974105),(2252,36573843204818238504640534),(2253,53174799185879753336284697128371142662),(2254,314473343821916618283572191257),(2255,1540353675020132434),(2256,1261023840260243464),(2257,633902377990552206066352316566),(2258,9076811516241478590662),(2259,609136020865042665324292497545),(2260,945870819507426048421440725012),(2261,5192928280801130306443336580513926),(2262,9076798001593164415059),(2263,102770058275970783923052564),(2264,10330559516384881221654),(2267,105562780213273),(2268,1148554810352132309),(2269,8560081975005315989638),(2270,13134568226422474448981),(2271,4464620990189468286993),(2272,77380144848943670346965168),(2273,1697891148070559782),(2274,77379554490087315307290784),(2275,14093884491595690663998),(2277,9408884439714182652111),(2278,1261025489527685125),(2279,8560320698772526252165),(2280,1148550411634647175),(2281,972894631259168916),(2282,6896712539471997906047565113270292),(2284,999917878962077875),(2285,7896071221203576725568),(2286,792728653314195589),(2288,1044962119425228953),(2289,31133049881308641494245398),(2290,106115020210324),(2291,218254736023556),(2293,1540282205959020614),(2294,4464580493529634553916),(2295,7637744768020833730696),(2296,1531274456545263635),(2297,106389936706580898820784191),(2298,126457864577158),(2299,299615644059822122798770552857),(2300,6652887870241228230243547026407468),(2301,1720444884026351671),(2302,8620303889250135838698789019435084),(2304,4464580474287509905433),(2305,4686017987455434006553),(2307,27649843313),(2308,136905372664001),(2309,869295345544577172),(2311,8302025743299115630788),(2312,1148554808607285441),(2313,1148524020133961863),(2314,762659319474357773715938648108),(2315,9408911456361728368806),(2316,62569032400989367489888392),(2317,215419702752330945951726510088),(2320,9408965510005369061569),(2321,4464580493531446640669),(2322,4464580470437675474951),(2323,1396220891536728086),(2324,8560329707622524969126),(2325,544949300283711496),(2326,121508518387858),(2328,1387137825576951828),(2329,98417364869254),(2331,7261711771709979369254528056352851),(2332,972894628239057046),(2333,972865490711117970),(2334,2619698896935045136423),(2335,4464580493529634537527),(2336,812187197062890234389511913540),(2337,1585336894333091919),(2338,127008962699399),(2340,9408924967162288283820),(2341,118209782268051),(2342,72845455346594921403482248),(2343,9371972933319761895556),(2344,83023128215684),(2345,1013431426824708302),(2346,107598382910851808959635501),(2347,123710025162956),(2348,11806208975238846586912),(2349,314473343821889584590173184022),(2350,31435023104301719850500113),(2351,8449599695888791535749),(2352,9482774994399517786262),(2353,1121518367771648213),(2354,193520556695584),(2358,257522056610770156716539805716)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722803 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a541fd8cbb1879 0x3dc62481311fee 0xb48288962805b 0xe0c21284290382) (w 0x10142da8059128a 0x3d7470f402d810e 0x258c2c6803f03d2 0x2624120802712fe)) (q (w 0x10a40848059005a 0x70420285b501ee 0x43942024027884a 0x3a9c013852312c6) (w 0xb6013852f1312 0x16d401680591289 0x3dc1f7402d880a 0x141201fc02d1266))) (q (q (w 0x26b48458c0318d2 0x16672384090b16 0x1c144bf8087a0b6 0x148c4b1898d007e) (w 0x2624202802d1266 0x1c2201fc0270a5e 0x2a1c0848c230b1a 0x10146db803f1176)) (q (w 0x148c4b1852f1312 0x24cc1788b7f004e 0x258c02180f7005a 0x9e07b80270a46) (w 0x1bfc09986090acd 0x9c4aa802912c6 0x32ec0d1905a805b 0xfe0138635020a)))) (q (q (q (w 0x80c091914b044d 0xc6412b833d1fca 0x1f5440580ef06c6 0x36ec2b08e4d121a) (w 0xbf44bb875b199e 0x22a44ce88b31002 0x1c4445888671052 0xd4401f802712aa)) (q (w 0x139c2c8839e8087 0x131c2b08df30062 0x3cc3ba890d0016 0x18c475780b901de) (w 0xef413383510086 0x7541c18ce3145e 0x22a450588b3102e 0x255438888b110ce))) (q (q (w 0xb44998043804e 0x10c4a2402d928a 0x3bc0f4819e8087 0x170c48685571eba) (w 0x9c4aa8df30b7e 0x22ac01f870c81ef 0xd341a280f710c6 0xcc44268bdf04c2)) (q (w 0x24cc09982f10e0e 0x255401489630086 0x164c4a281d5004e 0x3fda021c02d131a) (w 0x402c6a040f78426 0x25b402183b31a56 0x1d543ae85810b52 0xa44b186ff0e6a))))) (q (q (q (q (w 0x1af20cfc02712aa 0xb47fb896d00e6 0x258c3a683c713ae 0x68e01389550052) (w 0x25b402183c522a1 0x67c0d187530b52 0x255401489630dfe 0xf3427641a3804e)) (q (w 0x1af44b6804316c6 0x2fd4005816702d6 0x3e9c18c8d9d0346 0x5fa0d1c02712aa) (w 0x275c1a481930aa6 0x68c096878b2002 0x9c4aa802912c6 0x2fd20bfcfa70632))) (q (q (w 0x34aa0c9c167116e 0x25b40218d831c62 0x64c7fb81550d7a 0xfc01489630382) (w 0x68e18c802712aa 0x68c0b5900117e9 0x2554014896302fe 0x12a4911417f804e)) (q (w 0x45446958d410ac2 0xfc4c6802d0766 0x51a0d1c02712aa 0x1d45fa8f5d0c62) (w 0x9c4aa803f00b6 0x10c8928d2a828f 0x1c3445888671b06 0x9c4aa81a30e6a)))) (q (q (q (w 0x360c3c941a3807e 0x70401389551a56 0x89c276819e844f 0x10c5b183c5079a) (w 0x67e18c81a31b3a 0x25b40d1815f1bb6 0x258c18c817f0a4e 0x9c4aa803f0052)) (q (w 0x3d74826890c82ff 0x10c0e081f503d6 0x68e0138955007e 0x68c0b08d5b028d) (w 0xa44b18ff7007e 0x5fc109802712aa 0x17dc2b28d1e828f 0x20d465282b906aa))) (q (q (w 0x329c40b899d1412 0x24cc1c188b31152 0x7b4925890d0e1a 0x23744c6823d0382) (w 0x318c0b38165128a 0x25b4293808d0372 0x25dc3ad84d7028e 0x84c10a8ff70016)) (q (w 0xa44b1817f0406 0x2360138955007e 0x10c50481eb1229 0x67c101821512ee) (w 0xfc45488b110ce 0x59c293896d02c2 0x258c046813100da 0x1c3401389550052)))))) (q (q (q (q (q (w 0x8e4123408d807e 0x51e1008103148e 0x110c2c08e910a25 0x2d416083fd0772) (w 0x51c155819511ba 0x4c47fb81550706 0x64c499835105e6 0x2b8c18c8fa7062a)) (q (w 0x12a432d8fd90df2 0x25b44f6865d130a 0x2a746f58a01027a 0xa44b18529131a) (w 0x2344c4802712aa 0x3dc52140b58382 0x9c4aa802912c6 0x48ea07bc08d1312))) (q (q (w 0x3dc18a80b505ea 0x258c04689890a52 0x2d601389550052 0x3de0b28fd11fed) (w 0x24cc07b81c1055d 0x2d439a867907de 0x19744bf89850952 0x27b47ec852912da)) (q (w 0x2344c4813d0df2 0x9c4aa802912c6 0x26143ad8790811b 0x25b432e865b0ac2) (w 0xa44b1813d13da 0x243405c802712aa 0x38e205ac08d01de 0x10a07bc9850952)))) (q (q (q (w 0xfc71c8f5d03ea 0x15840e080b51312 0x3bc486802712aa 0x13045494043811a) (w 0x2e401489630a6e 0x56c07980e30016 0x2d44c4803f011a 0x25b401389550382)) (q (w 0x168466141478086 0x138c1f183e91336 0x229c50589db09ce 0x26341c5870d1152) (w 0xfc01880b9028e 0x25540e080b51312 0x3cc071800b004e 0x25b40fc8945011a))) (q (q (w 0x448465341478086 0x37543f286851266 0x3ae42c085a112fe 0x1b4c260899b0e76) (w 0x19644c241558716 0x25d4201824d0712 0x25fc1df85810a2a 0x42c44bb8215248a)) (q (w 0x205c50589db02aa 0x1c3445988a9114e 0x258c7fb80b90716 0x262401f8bf50052) (w 0x38c00581c1016a 0x7e44a2815b01e6 0x10c4b681f711ba 0x24340a3855d0aca))))) (q (q (q (q (w 0x9c4aa808d01de 0x26148a2917682ab 0x105c2248383194a 0x313c2d48b591266) (w 0x5544c686ff0c12 0x251446e81470aae 0x10c4b681f903ee 0x56c05a8989007e)) (q (w 0xa44b18ff70382 0x38c005802712aa 0x3da021c08d01e6 0x15840168c090392) (w 0x149c4b680ef121a 0x5a42948989007e 0x2fd40798ff70086 0xa44b1808d01c6))) (q (q (w 0xe7a016c02712aa 0x490c05ac4c5098e 0x282c433877509ce 0x263438688a91162) (w 0x26242b0803f005a 0x5a4293852912da 0x2fd400580310086 0x3cc071890d1fee)) (q (w 0x258c04680b901de 0x9e01389550052 0xb627380b509c5 0x272a01fc2f1155d) (w 0x135c6314043872e 0x40c2046c527025a 0x2d67cf800b008e 0x18416291c72075)))) (q (q (q (w 0x1e1c68087e71a8e 0x336c4f391210f32 0x20044ed886715e2 0xd7408b810d102e) (w 0x22cc45388b106aa 0x79438a919724b6 0x44c92d4061870a 0x3de31c8c6481df)) (q (w 0x330a0a3c3971a11 0xf9c27390b108ae 0x5fe1188e3482ab 0x27405080450565) (w 0x37f43cb88a68327 0x458421d41958812 0x223444787dd0aa2 0x46c43b419f8d12))) (q (q (w 0x6e61fb84f88347 0xe2c0ea859315f5 0x8f61bc8a6c844f 0x9de2c683eb1765) (w 0xc6c4d4850f1eed 0x101c5b642ab8e6a 0x45471042c5893a 0x1a84591875c8693)) (q (w 0xd5685f8a4c869b 0x2c09b84190c05 0x8c416e924b203a 0x1d4428e435d8ca6) (w 0x7821b1c7051f4a 0x375a1bace151a5a 0x42c40318c530dae 0x1da463343b982a2))))))) (q (q (q (q (q (q (w 0x9845918ac4877f 0x53c0888474878f 0x1104418855102a2 0x12742e143cd99ea) (w 0xdcc93283cc87d7 0x79c6f743cd99c6 0xa2c148861883cf 0x229c43c85fd145e)) (q (w 0x45428243ef8e2a 0xa768e6829c87f7 0xff66fe8c251ff5 0x268c08a8ff10539) (w 0xf3214ec58d039e 0xfbc3cc43cd839e 0x10961c08798880b 0x2214c26b0cd1))) (q (q (w 0x4843c484cb1ff6 0x42c420191ac8003 0x20a44548a0b16e2 0x194c0be41219162) (w 0x7641dc442f85ba 0x94402482388773 0x18c21e44358492 0x11fe08b8b7c88d3)) (q (w 0x120e03281cb1a5d 0x3292265c5770bb1 0x822270c38303a2 0x111c6d6420998a6) (w 0x151624990ae89db 0x1ce41af84771ee1 0x1e544ed8e891336 0x1c4422688b3114e)))) (q (q (q (w 0x2c1c27386d3098a 0x219c2dd884501ae 0x99c870444d8ac2 0x336c1c88c2b0b86) (w 0x219c7e68e831a32 0x229c458881713b6 0xe2c0ea8a2f1166 0x152e2d58c0e88ef)) (q (w 0x37222a9cc09123d 0x16944fc455d871a 0x165e5b1891e8acb 0x256a2e5d1c30e25) (w 0x3ac05a45d18c8e 0x28ec7af8edf030e 0x1b943ae40b59f72 0xc546ce8677131a))) (q (q (w 0xde42c084fd233a 0xff440d84090172 0x16c4bf8fef19f6 0x46c22582470c9e) (w 0x20047dc8a3b042a 0x21e44d688b30f6a 0x9c47a8713114e 0x2d8c075861a830f)) (q (w 0xb9418883151f2e 0x20040c3821f0646 0x23d408d87131166 0x22e20c3c215004e) (w 0x944024800b01d6 0x61c31a8c470896 0x61e10a8fb91476 0x2d8c8f28a591ab1))))) (q (q (q (q (w 0x61c05a893289fb 0x306440d40b5842a 0x2834888832d0212 0x25fc27d82f11862) (w 0x1e04891819e830f 0x120463e87370992 0x20a428285031fb6 0x41e44ce89ad179e)) (q (w 0x88445488a71162 0x46c20887a10e26 0x2d44bb81871266 0x23d44bf905b0812) (w 0x193c2254187804e 0x112e65d87128823 0x13f2208c411030d 0x3cda240c233045a))) (q (q (w 0x2432264c2f1141a 0x479405c80fd0d16 0x23d424084111976 0x18c7f74503804e) (w 0x7041ea8d2b018e 0xde40208ef3239a 0x3dfc28290610f4e 0x9c47a811b0c0e)) (q (w 0x124c02840c7935a 0x1a6c3ae82b50432 0x160460b86fd0746 0x96c14482c7018e) (w 0x22cc45387b50a06 0x32ec26489330896 0x14627d84810822 0x25fc65d84090f41)))) (q (q (q (w 0x61c01388f5043e 0x13f205ac0b500a2 0x2d44998229045e 0x3902028c051030e) (w 0x1d5a05ac5e90c96 0xd0a063c6fd0e5a 0x61e39382ed071e 0x86662184ef0631)) (q (w 0x269a1a1c56112a9 0xd2c130438f9452 0x162c4e78ed28697 0x1fea208c1e51d3e) (w 0xf447b8444b8236 0xe4c55844c99336 0x13f675c800a89df 0x6e2281cab517ad))) (q (q (w 0x4c475c45d98aea 0x180e451891e8bfb 0x258c304c02912a9 0x183e014895e8c17) (w 0x94230cc5ad09d9 0xaa411c461b85b6 0x382c3698afa8553 0x3b6c388461f8b16)) (q (w 0x88457a87a48c63 0x19a61ca82950d0a 0x176e0f985770bb5 0xc8419e829315ad) (w 0xa4c35446898646 0x1a2e17389d30646 0x3cf2350c39713a5 0x2f0a354c6ff0b5a)))))) (q (q (q (q (q (w 0x16a486546bd9d2a 0x1c2669788f48d8b 0x247a235c46b0ce9 0x11c1964675986e) (w 0x348448f47378092 0x258c028860a8e73 0x1d4601388f480a3 0x5e2167c2cf07ad)) (q (w 0x1ef41e141798c9a 0x1dd606690b68ec3 0x26923becae709cd 0x14a4305478386a6) (w 0x11623c5ca451eae 0x17a43268d6f0b9e 0x136626c844888b3 0x6ca2e7c78b11e9))) (q (q (w 0x122c25c41b39006 0x6cc1558cde8973 0x17a411890111eee 0x116480842ab8c9a) (w 0xfe61fc844888b3 0x31a326c13d12d9 0x116415545a58b4a 0x143c0d942ab9266)) (q (w 0xcbc0d9c6ef10aa 0x8c437b8bdb0e96 0x116632a8c99148a 0x1bdc19781b30659) (w 0x6ce32a8a450462 0xf243c5c13d0eed 0x116437b82310793 0x2723cbc6551932)))) (q (q (q (w 0x1e665ef827d0796 0x98410e83450db9 0x1dc00580ab0f32 0x4074124824f008e) (w 0x36e464c82310f2e 0x1bbc7a786a3092e 0x6cc1588bff10aa 0x1e5e32a82ab08b2)) (q (w 0x2c17180251435 0x564097817f049e 0x1e5c8f0911902ae 0x125c42a86ef1e9e) (w 0xac43518bff1b72 0x1954522823108b2 0x26417142b18366 0x21040bf824f004a))) (q (q (w 0x478488c815702b2 0xf2464c40258462 0x26637b82310caa 0x46ec3cc8f370f15) (w 0x1bdc01280990492 0x121c0d98c990462 0x2914287841d0926 0x1da012c0550caa)) (q (w 0x195479f824905a6 0x191456840998462 0x250449e893b02af 0x5fe13b895e82b3) (w 0x5fc0ab827712b5 0x70402d81590c9a 0x26413a8999049e 0x14d427b8557191a))))) (q (q (q (q (w 0x8c400584012232 0x110c2018655148a 0x83c8f04099883a 0x2ac04c415797c2) (w 0xe946f481570016 0x947de8f8f1f6a 0x1bb4084841d088e 0x144402a850f0dce)) (q (w 0x2a0c3158e59137a 0x8c452281b30562 0x9632a82ab0dee 0x1cca04ccb1b0a09) (w 0x1d8c1a04157845a 0x96012893282b3 0x493a0bfcd912181 0x498c27881b39d1a))) (q (q (w 0x9de3da8b3e84eb 0x13f2155c4630971 0x9ac16142b19a2a 0x446c741900f0732) (w 0x2074209867f238e 0x2dc42a8877f0fd6 0x276c412889b19ea 0x194031805f0f6a)) (q (w 0x21ac42f886310ca 0x19142c98fc5159e 0xd060e783e70952 0xac40058237152d) (w 0x66e916819a846f 0x4172158c1e91205 0xb2a1e4c68d0dce 0x391401242cb8d22)))) (q (q (q (w 0x118e2b98e8c88b3 0x124e3478415097d 0xd3c35f901d0015 0x193401286510a12) (w 0x125e499924b08b2 0x116425cc76d1289 0x194484e44fd804a 0x2a287c933004a)) (q (w 0x492c1788f9d046a 0x407211ac9330462 0x3440058171056e 0x247c4aa8a531e9e) (w 0x8d45d5924b0dde 0x143c47a8231092e 0x94499865112c6 0x429c875417189fa))) (q (q (w 0x1eac42f8df111ba 0x1d7c118913f1872 0x5c427d85cf0b16 0x9422c89330ca2) (w 0x30ec00541718c9a 0x11640b88b74846b 0x245a012c0250d4e 0x19440bd41718212)) (q (w 0x4342e644598dee 0xf0474c81510702 0xd4c1ac88170f6a 0x12a43598761113e) (w 0x219c1e6449783ca 0x143e116836689fb 0xc5a288c1131f75 0x14022e6c2f501d6)))))))) (q (q (q (q (q (q (q (w 0xb1c12445018b06 0x1ae42ff4651845a 0x133c29084f08d1f 0x247c07e8da48d23) (w 0x1ae629082408d67 0x222c1fa8f210431 0x6e2399c5e90bfe 0x39e20dcc4490ae6)) (q (w 0x26744d68ebb1e4a 0x9942c485830fca 0x268456587ad0f56 0x68c0a7921b138e) (w 0x46c77980370082 0xdec1c080cd017a 0x1e1a2c1c1e5156e 0x203c0a78acb00be))) (q (q (w 0xc8c3ff89b30f66 0x2f4173811b0b06 0x940f28607019a 0x2adc1bc887b130a) (w 0x26344a281e50caa 0x28d481c4583804a 0x3cd23b0c0250706 0x2c7c5d889f508e6)) (q (w 0x2bf443389cd0b1a 0x1d841da90390ffe 0x944a280d10b06 0x43943d543b58192) (w 0xed4012811b1d32 0x1bbc18943b5928a 0x2ed2081cb0b0206 0x3f442e81570806)))) (q (q (q (w 0x182c25480250236 0x1954721898509f6 0x160e8728c0482af 0x340436e83511595) (w 0x53c05c805f0206 0x9440b87b51d32 0x4734000410383ca 0x204c0d189b30f5e)) (q (w 0x40b45428441101e 0x32fc2e191810ab6 0x2434081885310d6 0x26147a284a902ae) (w 0x7941da891f1c86 0x2634012811b128a 0x5e2000c98d02b2 0x40e32a85e916ee))) (q (q (w 0x4a6094840b0a09 0x160a0abc2150431 0x244c47a41798952 0x68e4aa86550dee) (w 0x68c10cc4dd0c15 0xed632290f48347 0x39f22adc8171e71 0x3c7418283090246)) (q (w 0x160e17388010f2a 0x2c14084821f1b45 0x1c67046dd9e3a 0x68c7ec88f4800f) (w 0x1d8634c8eb28347 0x247a237c46f1b5d 0x4b46d746bd8d7a 0x333448f446f88de))))) (q (q (q (q (w 0x5ac6458ff68f2f 0x133c0f590ab01e2 0x2f4c8a78bd08f33 0x1ef6189891e8f4b) (w 0x1f562e1853d0ad5 0x3723eec1df16b9 0x12fa06ec6f109d6 0x44c5f144eb8832)) (q (w 0x68c08980248fcf 0x24ec29289388fd7 0x2cdc1a38f2c8ff7 0x2d40ab8f01042a) (w 0x8cc00541578bd2 0x479443680ff01d6 0xd1e3288b631886 0x261448684a91991))) (q (q (w 0x116432681a307ce 0x1164081895512ee 0x12a44c24651923e 0x12fc33b81cf055e) (w 0x265400582330832 0x14d4328836d14ae 0x16d412081a30286 0x263432a84590c9a)) (q (w 0x12fe012891f02b2 0xb1c3778c3b0a61 0x4794189800b04be 0x84c1b680fd14ae) (w 0x116432a8159068e 0x14844b143478dee 0x445225fc241097e 0x120448684a903b6)))) (q (q (q (w 0x19540008347130a 0x9408d891f08b2 0x50c25f84fb0a6a 0x19342da82410346) (w 0x1ddc0ab82ca868f 0x442e873504b6 0xd1c37b86550e36 0x50c27d853501fa)) (q (w 0x90432685b50346 0xd1c4a24157923e 0x204c3d787e68597 0x295c1a883bd08b3) (w 0x25402d804b0016 0x1bdc1168d851ece 0xe140d181e5123e 0x21ec4c680250596))) (q (q (w 0x13aa04ac64d0caa 0x120632a800b0466 0x368c3d58581142d 0x93c02d804702a2) (w 0x1afc00582330832 0x39c29a84810cee 0x217405c80fd01f2 0x16d41208143012a)) (q (w 0x79448f86f70e36 0x9416583850346 0x193432a887b131a 0x8543478e54812b) (w 0x247c38d864d0bd2 0x14d225fc6550dee 0x13ae07e8a5d2052 0x14c642e869b0eed)))))) (q (q (q (q (q (w 0xe0c5b044eb89d6 0x424023824f056e 0x16d43bb87490c42 0x3f452e853503ca) (w 0x1bb431185310172 0x9427586e70dde 0xd1c2da82410286 0x195437b891f0e36)) (q (w 0x14c60d1864d012a 0x3e407384810a69 0x247c0d1814301fa 0x120632685b50482) (w 0x40843bb850d12c5 0x120442e8b7f04be 0x14c428486e70dde 0xd1c32685b50482))) (q (q (w 0x1bdc48f871b02ae 0x2802286c0950caa 0x24f429089370682 0x1c2c28689391282) (w 0x193412081a30c0e 0x1bdc38d8157068e 0x39520abc0950caa 0x68c0a185e909d6)) (q (w 0xd1c32685b50482 0x195437b891f0e36 0xeaa04ac157012a 0x16c22c41578e96) (w 0xa8c1a8824f077a 0x1bbc42e8313045a 0x7940ab85090902 0x1bdc32a871b0596)))) (q (q (q (w 0x247c0d180250636 0x2541bc83470c9a 0x15446c985be812b 0x282c08684a310c2) (w 0x39d45cc8ccb1512 0x32c486415787ce 0x25dc48a8b9502ae 0x10ac839894482af)) (q (w 0x1eac42f814f0b86 0x258c08d87f30b16 0x26340ab89550a42 0x90401284bf1c86) (w 0x68c1a38095172a 0x1e2a0abc6550c9a 0x195437b871b068e 0x1ccc08142cb82ae))) (q (q (w 0x195448f8241042a 0x25543ad8cc88207 0x1bdc38d8b730952 0x408189630a42) (w 0x195416581a30e6a 0x2434120864d02ae 0x28642df4095812a 0x55e1a987a28207)) (q (w 0x18c5d38b7b1dd1 0xb2e9368a1e8483 0x1a42120c0cd0481 0xd4c40841b38366) (w 0x1e8c144886c8627 0x2632144c607043e 0xbec26c4341971a 0x64348000868f))))) (q (q (q (q (w 0x19446e86550c35 0x921d5c1a300b6 0x251404a81a3171e 0x1ec410183aa88b3) (w 0x191408981cf0596 0xb9c72189850952 0x68c012809501a2 0x25dc3ad84590682)) (q (w 0x2540d18955004a 0x5644c642cb8d72 0x68c4aa8025171a 0xd020acc6b9012a) (w 0x2544aa80251f8e 0x125a1a0c1a30bd2 0xd4c5268ce70576 0x341c2ac926506b2))) (q (q (w 0x29d443589a7197e 0x1fac0a587ad0f6a 0x25140f28341130a 0x17b472a867702b2) (w 0x1ae44aa80d10596 0x2560d18025012a 0x3dba0acc1c116f1 0x25432642cb843e)) (q (w 0x4012409592c6 0x632681a3012a 0x175c2ef81ed0afd 0x1092012c4470886) (w 0xdb448f409586f6 0xd063d2891e8347 0x22fa1b6d13d09e1 0xeae110867d1b1e)))) (q (q (q (w 0x10961f882071d7d 0x36c2157c679055d 0x101c24244598da6 0x7bc1708f2e8903) (w 0x47cc0d789d285c3 0x125e69190e8890b 0x247a25fc2f914cd 0x1ba427a44d99982)) (q (w 0x18c066814c89d7 0x120e08984828a13 0x1b6436b85ef1701 0x22a450588b30f2a) (w 0x164c23b450d81a2 0x14c6204917c88ef 0x276c4e445358f9e 0xe1445988a71002))) (q (q (w 0x177e735891e8aff 0xf3207ec0fd123d 0xfaa2f7c7ad10c2 0x16b42a643eb8b12) (w 0x12a45b5454d888e 0xbd617a891e8c37 0x2e6a311d08b157d 0x3d42ec46519416)) (q (w 0x345c35a46558a5a 0x19048ce468f8d02 0x9bc63546b98812 0x76406490d68d7f) (w 0x31843b48cea8ddb 0xdc61b8891e8def 0x247a106c20d123d 0xc5448f43118622))))))) (q (q (q (q (q (q (w 0x1cce4c9891e862b 0x247a1b5c36b123d 0xc6448f4317862e 0x3e607c891e8633) (w 0x247a083c2fd020d 0x38c48f40e781ce 0x3ae075891e81c7 0x247a079c0f3123d)) (q (w 0x84c48f40ff81fe 0xbc6178891e8427 0x247a1bbc2fd06ed 0x85448f42f385e6) (w 0x87617e821c842b 0x247a187c30f123d 0xda448f47499692 0x1d2e571891e86d3))) (q (q (w 0x247a3c5cc95123d 0x312448f47a598f6 0x1fae5bf891e8f63 0x247a3f9cbbb123d) (w 0x310c48f480398ba 0x207617e88ac900b 0x247a41dccab123d 0x360448f48419aae)) (q (w 0x212e695891e908b 0x247a426cdb7123d 0x3a5448f484f9906 0x21be738891e90bb) (w 0x247a43bcf5f123d 0x296c48f487b94c6 0x220684b891e90ff 0x247a441cf13123d)))) (q (q (q (w 0x30a448f488ba22e 0x225617e9168911f 0x247a1ecc3d9123d 0x20b448f40db81b6) (w 0x225e52b891e905b 0x247a44cca0d123d 0x482c48f489f988e 0x22ae52c891e9147)) (q (w 0x247a456c2fd1fc1 0x159c48f48b7a426 0x189e313891e8acf 0x247a398c731123d) (w 0xbf408048b994ba 0x2be057891e8203 0x247a142c2fd0509 0x9c48f403f807e))) (q (q (w 0xbf66ce891e804f 0x247a3a8c751123d 0x173448f405180a2 0x2d605a891e8b9b) (w 0x247a1dac3b5123d 0x448477e40dd81ba 0x7641c28af113ce 0xfc454d8ee89177)) (q (w 0x139436d8b8087e3 0x1532461c0130022 0xb9c75a48c58a4e 0x29a487e8c96918f) (w 0x22a44ce8a0b0c86 0x19fc39e86d11336 0x229c4ed873f0d02 0x364638830a922b))))) (q (q (q (q (w 0x246e45987951152 0x247e06581c31d6d 0x12224c5c06514e5 0x12262d583a10ed2) (w 0x1bca4c7cbc90891 0xdb24c9c72f05e6 0x38ea1b6c51f099e 0x1bfc6b949958a5a)) (q (w 0x19e42bf870e932f 0x1d4c1e5875c8aff 0x1cb42d687528797 0x16347c649998dfe) (w 0x30ac41849a1824e 0x51606681450f02 0x6924d1c1c91779 0x282c8d7419b8336))) (q (q (w 0x6a419049a594ea 0x117c4fc41a7834e 0xb3a0d4c5a918c2 0x161c3f242cf8ece) (w 0x26a62e285bf0946 0x276c4e08d692049 0xaec15f849f094a 0x46f4358899f10e2)) (q (w 0x19e431d85e507ce 0x2b8404a89b88d63 0x25606c87950ab6 0x33fa2adc8752295) (w 0x172a438c5bb13e6 0x1c4214dc2970536 0x330c85949b188ee 0x20dc2bb896c9373)))) (q (q (q (w 0x117e22f857c9387 0x261446e84af12d9 0x1c7c4b044af92c6 0x271e51e89328e3f) (w 0x27260e083df1729 0x418483185071ec1 0x276c4d6858b0236 0x1b846b84507819a)) (q (w 0x272e3b38db48dc3 0x21024e6cf210631 0x27d414e48419a2a 0x21e45e684fe853b) (w 0x162433d840f135a 0x13fe01c8788881f 0x2b321c8c5930721 0x10ac1f74589943a))) (q (q (w 0x27660688cd6939f 0x1aba4eec26515c1 0x149c6ea49df893e 0x279e1c189d293c3) (w 0x22ee0ec8b331175 0x19e4347836521b9 0x226c45389db10f2 0x496445e468f915e)) (q (w 0x345c14590dc93db 0x135c09a851c93e3 0xf44e949f38e0e 0x1ed427e403d95ee) (w 0x1c444fbc8b31162 0x1b4c7d8923693f3 0x100c70049fd8cf2 0x1f8e25487e2940b)))))) (q (q (q (q (q (w 0x1e7486881e700cd 0x31487c877f1062 0x36ec1db86b483cf 0x282c0aa8cd308fa) (w 0xede32284a9086e 0x33bc1db80d103cd 0xe43318a0b0c8a 0x79e32284a9086e)) (q (w 0x452a1dbc0d907e1 0x9c492a43f18406 0x282c83f8a0884e3 0x104e2098e00940f) (w 0x11ce21e84731c01 0x1e462b081df0f21 0x28fa1dcc0cb0771 0x26e2506c71314c2))) (q (q (w 0x14341038a071a8a 0x22a44ce8a0b07ce 0x122e2458c84840f 0x1262286c9fd09c5) (w 0x33b445d44998cee 0x489440b88010f6a 0x372c10348bb9166 0x22a41f390b916aa)) (q (w 0x371c45888290f2a 0xb9c2f288b31002 0x3802103c8a710f2 0x27524fec0370082) (w 0x156c4214a07871a 0x156e73a83e70c76 0x284e8c880af1501 0x21e44ed90dd1381)))) (q (q (q (w 0x745e149c18cf2 0x28662f4915a942f 0x3daa4d4d2651351 0x18ec8de4a1b8b52) (w 0x10dc00784fe943b 0xe0466c44ff887a 0x1cc4172831f0646 0x45c3bd473184c6)) (q (w 0xdc48b4117821a 0x1f3408b8b9f209e 0x24323e6c5490f86 0x315431743438686) (w 0x1e543e649178c56 0x1c4445988010f6a 0x249402b89268f9b 0xb9c3e64a1f9252))) (q (q (w 0x116622c8daa8f9b 0x1bfc92480c709d9 0xfc61f383f089db 0x38c510c2f50629) (w 0x4cc254892e944b 0x28a63a381f502c2 0x14a4515c6f90b65 0x290e37c823a946b)) (q (w 0x1ef2034c1f500d1 0x312c1eb4a458dd6 0xe72523c39d04c2 0x71446a4a51841a) (w 0x86a0e2c0891206 0x306c005421b85e2 0x40998edd1c3a 0x12340494a558a52))))) (q (q (q (q (w 0x96c16b8b350142 0x407a037c06f03ea 0x3872049c5790966 0xb5e2948001025a) (w 0x2a246c1312029 0x724486848d1d1e 0xb5c52a8933055e 0x44bf85290952)) (q (w 0x123601489630c9a 0xd0c6c180d708b1 0x12340e081eb121a 0x9c26e87350cf2) (w 0x1236326800112fe 0x14a42468a9d1319 0x2612246c02912c6 0x14a42468579a412))) (q (q (w 0x380a246c02912c6 0x29562678c8b1fee 0x4cc7118eef1fa9 0x155c13a4a57899e) (w 0x23244338a350b82 0x12a452b893319fe 0x1db44c28679027a 0x360c4bf898d19aa)) (q (w 0x243426781c92422 0x255452a864d0f32 0x429486f9091a 0x26343f0857884eb) (w 0x25fc326852f153a 0x9d44b180010c16 0x1236078899484eb 0x3df2297c2751311)))) (q (q (q (w 0xc9a2bcc6351dee 0x25b46c185790382 0x17f44eb897503f2 0x14bc098816900d2) (w 0x416c2c083268af3 0x5a40e080690bfa 0x1a62bc852f0262 0x4c40b481f912d9)) (q (w 0x1e5451f406980d2 0x7e41cb896e864f 0x472c37392208a5f 0x11842bcc4490b5e) (w 0xb6464d842f0ca6 0x10be34687671332 0x18ac201821f20c9 0xb2a230c11b0c52))) (q (q (w 0x41e419282cb8806 0x46c23086e106f2 0x22cc40086fd0d1a 0x2f22192c8a7135a) (w 0x35a2314c7551482 0x149c37b433b8676 0x1bb414688388def 0xd440b8795077a)) (q (w 0x3e6c75b8f0f1166 0xd6064835b0e22 0x2512052c0170149 0x66a146c90d202e) (w 0x9741b880810162 0x7540e688ea8163 0x9760e687508337 0x37421b8c2f114a5))))))))) (q (q (q (q (q (q (q (q (w 0xd648448a4d19ba 0x15948ba46ed83aa 0x1c322b2c56f0a5a 0x1e66324875593ee) (w 0x4852464c9251262 0x29343e58f7915ca 0xe488d8e4d0fca 0x15642af8cc7086e)) (q (w 0x1adc15f86af0522 0x1f2c90a49318952 0x15642af8e4d149a 0x26563b28f0a8f97) (w 0x28724fbc7071e75 0x73c749415582aa 0x22f418184e49483 0x222455485f7047e))) (q (q (w 0xdcc6dd87e5110a 0x22c44338829133a 0xf9c4548a0b19de 0x22cc3ca82e72202) (w 0x47c848898e2a 0x29568af802694a7 0x393a194c6e50651 0x1bfc30c4a5783d2)) (q (w 0x6e607d81b88c33 0xb822a6c6ff0a99 0x149c0d442e1896a 0xb3e1d182ce8353) (w 0xb3225ac3a31395 0xbc421042cd83de 0x1b163b286c48843 0x3a6a462c6ff1189)))) (q (q (q (w 0x1403749cb839a 0x29660008d5480df 0x1042424c6471091 0x3642124411870a) (w 0x296e0e38f4c884b 0x245a148c29113e1 0xe7427649178dfa 0x95612a921489db)) (q (w 0x8da4f8c63916a5 0x191c23942379a2a 0x297631e8d5e88e7 0x3faa067c0cf1185) (w 0xd2c52248c38bca 0xef21a5c6eb0fd6 0x1802530ca2f0fea 0xb741274a63842a))) (q (q (w 0x29a6085855094cf 0x288a535ccb31245 0x321c1974a238742 0xd141bb4a718e02) (w 0x29e632c8a6294e7 0x16c50e8ca10879 0x2eaa53dc25110ea 0x8c41964a7d8cba)) (q (w 0x16a474591a49503 0x2a0e28f84cf0dfe 0x3bca542cd172145 0x10602084090a12) (w 0x3340a680110611 0x8c4329824a829b 0x6fa549c2df0a13 0x22cc1df87c11832))))) (q (q (q (q (w 0x3204389894512da 0x6fe4b1811521f6 0x2a6665d922920b5 0x2a6e13082f70665) (w 0x92a553c9b11289 0xd9c54d82d50422 0x17a402a804b06cf 0x32ec82d8a990e0a)) (q (w 0xd9a54dc105045e 0x25121b3c7050bd2 0xadc16e91b7191e 0x23d410b824b1526) (w 0x26341b381331a2a 0x48ac46e4367a08a 0x4cc68a88f500e2 0x922549c05b0212))) (q (q (w 0x2ab616e916b0422 0x7c557d24b0015 0x1cfc2c08c32803f 0x229c8a189db12aa) (w 0x26c43888f9b12da 0x2ac61c588f5039a 0x2ac4557c073155d 0x16c5498aad128a)) (q (w 0x19dc248841d06ce 0x41142f4898d0c56 0x416c54c8705015e 0x413a1b3c1051976) (w 0x412201bcd49006e 0xd4c8434a938e0e 0x278c14b8037044a 0x229c43c87b518e6)))) (q (q (q (w 0x1c4c45987952212 0x5562038154806f 0xbac02f87d322c5 0x76481a8d470db2) (w 0x50c8a18945051a 0x21e445987950f6a 0x8960c18713114e 0x437c33c86d12351)) (q (w 0x1f3c4c689851eea 0x25b43bf8c6f0186 0xa3618d83cd19ea 0x280c13684050f85) (w 0x101636c882f114a 0x1f143bf82eb1405 0x1f3c2028f748f8b 0x25143c180370f8a))) (q (q (w 0x424031805f051a 0x50c8a18f8b1a8e 0x22cc3ca87b50636 0x219c45389db10f2) (w 0x24340e687131162 0xde4a28933044a 0x22cc3ca80cf1899 0x22c441488a91416)) (q (w 0x37148488a02844b 0x269c173820706b2 0x450c1d98783006e 0x22cc3ca88010286) (w 0x47c201bc713044a 0x1dec0a586890316 0x11ea08bc47f022e 0x1c9439f818b8b42)))))) (q (q (q (q (q (w 0xa3651c86810da6 0x25fc02d8231048d 0x6bc33c8203209e 0xba4894833b1702) (w 0x282c4ed828d04b2 0x22a445387b50f2a 0xde406887111166 0xe844c6911104c6)) (q (w 0x24344b680c3130a 0xf540e7864d1312 0x25140e0835105b6 0x197c73981be851b) (w 0x41410885d30116 0x93c12380a1012e 0x604005822f00d6 0x68405c80e902da))) (q (q (w 0x25542bb90d5034a 0xe6c1bc82cd051a 0x19344c491110102 0xf540e7896d0186) (w 0x24340e0835105b6 0x22e418c40e9928a 0xbc41068c7f02db 0x19344c480e900a2)) (q (w 0xf548888081039e 0x704486835105b6 0x72c46e40e9928a 0x75c6a340e981d2) (w 0x446ff41818196 0x1c4401a8f9b1166 0xd9a01ac0c906b6 0x69611881a19536)))) (q (q (q (w 0x1e1a01ac1d90069 0x24fa0dfc0bf23e2 0x72e00088ef04ea 0x75e11482a30659) (w 0x2d842e18d4308f1 0x2e0a146c1bd19c6 0x1eec2e1828d0942 0x1ed44358ce30f56)) (q (w 0x1c7a146c1cf0296 0x258429584f10dc6 0xa8e1fa86350aea 0x257a1b3c4cf241d) (w 0x1904324895d1c26 0xfd41b384430546 0x15440642a38aea 0xd9e42a9111083a))) (q (q (w 0x19ac16e87711495 0x19ec4ef43f58966 0x284022809c880b 0x3ea43b4898c808b) (w 0x193c2ff409d92c6 0x59223cc5e9083b 0x1cc82a447b81ca 0x412c89981688ba7)) (q (w 0x11ee095847a8dc7 0x2a38fcfe90dc5 0x1c7a39bc6e30e6e 0x444223dc47b0ba6) (w 0x1bbc89c471f8102 0x424196833306f2 0x26b43828231226e 0x167c72387bb93b6))))) (q (q (q (q (w 0x2274499459f8c92 0x1c3445988010b3e 0x167e6fa897f0c92 0xcb48118eef1c4d) (w 0x14523e2c1330e0e 0x4242c086d1229a 0xe5c4e989e50e76 0x276c43c88b31002)) (q (w 0x1cee33c870f114e 0xcb23e9c06d00d1 0x401a09bc22f026e 0x1c1c2678e531d82) (w 0x21561ac90c2901b 0x3bca44ec07502d1 0x394005496181b2 0x4cc350892881cb))) (q (q (w 0x138446a46a18212 0x302a4efca8b03d2 0xe0c1d7417782ee 0xcb43a6871c875f) (w 0x4cc6ea85192132 0x3b0438ec6f50002 0x280e3af8f2693cb 0x2032525c65b1755)) (q (w 0x1cc878480d8266 0x4bc1178f4a9533 0x2a6e7128e52825f 0x3422420c3a11081) (w 0x229c40089db0846 0x108e38783971166 0x3eb42c0821f1af9 0x19e443c89db21be)))) (q (q (q (w 0x133c7a98068955b 0x1f4e26787d280d3 0x2a4c12782f716cd 0x2ad677a89029563) (w 0x276c5378d610711 0x2e47b18ab494df 0x2ade10a8314956b 0x4262371d0570dc5)) (q (w 0x133c54d448f891e 0x2aee0258e529537 0x2aea50bc021142d 0x8c45574abb808e) (w 0x211417a8ab6957f 0xccc47c824e956f 0xb5412848f9865a 0x14cc1c44ac58cba))) (q (q (w 0x3efa1c4c67910f2 0x1f403745338462 0xb4403991dc80df 0x1bc417c83c70016) (w 0x106c09782310dde 0x6c00c8a3e9597 0x1bbc6cc81408033 0x8c412d825f0dd6)) (q (w 0x1bf4565841b025e 0x4ac25f4a3f8742 0x6d40d788bc897f 0x229c4d683fd1322) (w 0x2a1c4274acb8e22 0x213e109820d0016 0x92247cc8f90499 0x4702566c32f1a9a))))))) (q (q (q (q (q (q (w 0x15844fd4ad1890e 0x34474949fb81ae 0x24dc4738adf839e 0x265c29d851495c7) (w 0x372c72d4ae5883e 0x2b9e2f28a1d2296 0xa7a576c203048d 0xa6c692822121de)) (q (w 0xd5c3c087db052a 0x282c4d2887923e2 0x22a445382051002 0x1c4c50684251166) (w 0xa5606b85e505ce 0x196429d8977004e 0x1344998bc90dbe 0xad42ee84490a8a))) (q (q (w 0x8ac4cc86eb0b5e 0xe8c34a84b51d4a 0x182c37f80310e16 0x416c4bf82dd09ba) (w 0xad61d08136853f 0x165c4e480cb1d25 0x26ea25ac90d0ea2 0x139c8f8835f07d2)) (q (w 0x28344548a0b134a 0x12d406b82950e26 0xc44bf905b053e 0x24cc16e890d0686) (w 0xa5626e860b056a 0x8cc4cc8493131d 0xb7414a868d0ca6 0x23d214ac4dd0c16)))) (q (q (q (w 0xde480c429f8226 0x120c76488dd0927 0x2b840648351121a 0x22cc3ca8801141a) (w 0x1a2a25ac6410e26 0x12d405e838d040a 0x16f225ac1131d92 0x13dc4f885571a52)) (q (w 0x375c1f08431084e 0x243468087c91126 0x219c25a855303de 0x22c4400899d10f2) (w 0x237445988a9114e 0x1c4c69780b9001e 0x73c0898e930906 0x10c62f2864112aa))) (q (q (w 0x1b3225ac27b0439 0x26da2eec69319d6 0x1bac44c46cd8226 0x1a4c2d783cb2492) (w 0x22922a9c5530dfe 0x151c0648109176e 0x1a541148a708dbf 0x1b7e36f890c9133)) (q (w 0x263e1eb8a510631 0x275a167c81d059d 0x16f240ec5231fee 0xd440fa8ac71eba) (w 0x49241eb83dd0b02 0x32f448681c9073a 0x80c50649bb85ba 0xaa44e4c933048e))))) (q (q (q (q (w 0x16044fd49d78742 0x1964099875b2356 0x91c1288f5d0472 0xf5c1ee827b03ea) (w 0x243406b81c913ae 0xb7465e82cf20b6 0x196473a897684f7 0x80c45482491416)) (q (w 0x24cc11c8a0d0e26 0x9ec039800b097e 0xb3c48680d720b6 0x2afa11cc2dd197a) (w 0x406a13dc53300da 0x2c167cbed091e 0x1b4039815f155e 0x2a640848b9e82bf))) (q (q (w 0x3e1c123800b043e 0x194c287448f8a46 0x275e10182488a1f 0x423a365cb670d95) (w 0x149c4628995196e 0x19b416a86ce932b 0x1e7c03c46cf8cb2 0x63c0c88173002a)) (q (w 0x1144104843c802b 0x37646bb826f15ce 0x25dc3ad8a0910e6 0x9203cc99d1416) (w 0x85430240258962 0x14dc79941918cb2 0x242a104c6ff0b52 0x19ac0c8426f8d8a)))) (q (q (q (w 0x7b41864191a27a 0x149c012890d0892 0x182c4aa914301ae 0x11463258890861b) (w 0x1a343608b190541 0x192e00e80768543 0x186630c81a90891 0x24cc4bb82070e25)) (q (w 0x1b064bf895511ea 0x1e7e47a92011265 0x112425d806f09d9 0x149c63081a908de) (w 0xd0225dc5a90dee 0x84433844ed83f6 0x1cbc224869b04c2 0x17a43ab80c70eb2))) (q (q (w 0x186637b86188ce3 0x471434f834b0795 0x82429b849110fe 0x1bfc267851f234a) (w 0x1244104434b8b52 0x133c28f91a50eb2 0x195422443cb8b52 0x7e425f84890e6e)) (q (w 0xefe1df83a10a5a 0x378a244c1f907bd 0x1a7e43f84f31d96 0x16963b085a50891) (w 0xf7408085c923a5 0x1d5c5f982d10276 0x1bac17c82f704c2 0x106c7048153065a)))))) (q (q (q (q (q (w 0x16941df86fd0462 0x231422441018742 0x112209dc1a90dee 0xd141bb85650a96) (w 0x32f42448fb30e2e 0xb74296802703f2 0x2f2425884488353 0x1fdc32982dd02fa)) (q (w 0x14b478c417d8d1a 0xdde24188dc868b 0xefe29681f908f5 0xa0c14081930d95) (w 0x30bc1ee839b2222 0x23740c9c1fb096e 0xb74061890d1316 0x304c04984488503))) (q (q (w 0x3eca049c1f91822 0x12241df8249153e 0x25a1cdc65305ba 0x27fc15b809f0556) (w 0x3a8a155c6771f0a 0x338c70b87e5036a 0x6d60ea926506e6 0x11ee183909f1179)) (q (w 0x9f48f78af9012d 0x1d41698251049e 0x9f617c8bf4812f 0x38e09580e30acd) (w 0x159c44580f31965 0x2392071c70101c6 0x1c2c494892f1192 0xb4e52f88bc81e7)))) (q (q (q (w 0x120e117806b048d 0x152e1e787871d45 0x15964a783cd11dd 0x239a2e4c4030ad1) (w 0x152a365c937079a 0x351c86b8111019e 0x22540cd8cf51f16 0x252c49d896b11d6)) (q (w 0x1bde1e68948819f 0x3a8a39bc70b0ef1 0x468c1bc92650fca 0x385c71c85810a7a) (w 0xdcc45988170952 0x261438a88b110ce 0x4cc7be81d50ec3 0x1cdc499894512aa))) (q (q (w 0x476c49b487392da 0x21ce439860a9117 0x9a071c13301c5 0x46c447a487390e6) (w 0x22cc3da87610212 0x25540ea8f7d0e2a 0x219c45987b50d96 0x33c7be87151162)) (q (w 0x1ed440b80f30e6e 0x22a450588b30f2a 0x182c7be88730e2a 0x1ed41e68750819f) (w 0x1b2e45888671166 0x25523b0d02b0881 0x25b47be87150d96 0x422422040cf819e))))) (q (q (q (q (w 0x371491f8ce324ca 0xdcc459880105ce 0x21ce38988b110ce 0x21cc4bd81b513cd) (w 0x219c4598801102e 0x7547be87131162 0x15ac3088568836b 0x42247b685870d5e)) (q (w 0x499470b8e3906b6 0x20a459481d5247e 0x22bc44d88b110ce 0x22cc40082e71b8a) (w 0x253c4a884a90e26 0x13fa0dacf7d036a 0x331a357c0c509be 0x21ce3c4839f0022))) (q (q (w 0x28f43448123023a 0x158472686af116a 0xb9c71c8ce324ca 0x219c41488b31002) (w 0x1a2625487131162 0x1abc862867b0881 0x47cc34585590abe 0x20a440081ad071a)) (q (w 0x22bc44d88b110ce 0x3a24062891b0952 0x1a2e38988b30f2a 0x3934240c67b0901) (w 0x6ac0d78f790b76 0x3a2434589d3007a 0x22cc3ca8801114e 0x12a438988b110ce)))) (q (q (q (w 0x224613390f28d17 0xe361c6839304b1 0x21ce2ac88731c99 0xe7c43986af0f19) (w 0x16ec2ac84811c9a 0xf40d581af023a 0x1a2c448838d13a6 0x229c45486890392)) (q (w 0x219c41488b31002 0x1c4c457889b1162 0x24fc4a081ab8952 0x3df406781b5126e) (w 0x22cc4008484836b 0x38e438988b110ce 0x13143f1843c871b 0x28f427384e50022))) (q (q (w 0x22cc3ca80d90032 0x22c441488a91416 0x1ab421e40d98e26 0x28741f384730e52) (w 0x19c12a87d70776 0x1f0c3ed8ea322ce 0x1dec3c087870f36 0x88c4e98855023a)) (q (w 0x229c594838309c2 0x20a4454899d102e 0x3644008dc51162 0x1c4c4598795206a) (w 0x24ec4b5825585ce 0x50c0da894b12d2 0x197a21ec0cf1efa 0x11ce123824f042a)))))))) (q (q (q (q (q (q (w 0x9a240c2fd0ea5 0x45c3e1443d887a 0x3642a141178a92 0x37141c78783040e) (w 0x25ac4758895206a 0x6d44a589691276 0xb9c45988010f2a 0x10f40678f7d0e26)) (q (w 0x14541cf8dce836b 0xcf41118109023a 0x159415f88071fca 0x205c772923f24ca) (w 0x20a445987b51002 0x385c29e85810bce 0x219c25485c50ac2 0x1c2c29d87151162))) (q (q (w 0x3df4067843d036a 0x6d621e819b0c16 0x1ed40da83cd11e1 0x1c5445888671166) (w 0x29820dacf7d087a 0x47da242c3830226 0x14560f28ee50706 0x205c0da88e912a2)) (q (w 0x33c7be87151166 0x1d5447341b5887a 0x10f47be81b5126e 0x3bec6ef8512836b) (w 0x1bfc3ab87590dd2 0x24ec24288ea8a27 0x3df438688b3102e 0x10f40da893b0336)))) (q (q (q (w 0x2b9c4bb40cf819e 0x9441f0865919de 0x3b4042820f005e 0x4dc17c8bf50016) (w 0x267450586a714ca 0x20a445388791152 0x4cc7d182d51162 0x7a432c8096805f)) (q (w 0xae469288dd12ee 0xd4c6719265149a 0xbc1bc88bd0782 0x21e440b897f121a) (w 0x22cc3ca90f7114e 0x219c1b988a91416 0x3e8c13187151162 0x9c499860b0266))) (q (q (w 0xbe82d81d5019e 0x3a2441982650129 0x1c44459879515c2 0x137c105882e810b) (w 0x1f2c6dd8dc107d2 0x229c43c88b30f2a 0x1c4445888671052 0x459c3ed87c71352)) (q (w 0x3714042835906a6 0x1a9c173897f1112 0x22c443388b31002 0xbc06780270e22) (w 0x23d2017d05b03aa 0x22c443387b5079a 0xbc38a80859166 0x16ea017c95520b6))))) (q (q (q (q (w 0xbc4a24095871a 0x20dc45e402f92da 0x7040f68379019f 0x4cc378816914ca) (w 0x149c2d4893313c2 0x3df40dac08d17ea 0x261215cc02f0c16 0xae40a18f7d04aa)) (q (w 0x58a12ac97f128a 0x130412142b98fde 0x3adc213810909ca 0x450c0e684031f36) (w 0x22a450588f5006e 0x42e44bb40378e2a 0x95401b424391ea 0x243212ac02f1efa))) (q (q (w 0x10f647a838d806a 0x2514305825512fd 0x1ccc2a8912a84ab 0xde415f8cf510ae) (w 0x24cc12e88bd1e1e 0x1c5445987b50dfe 0x22cc40b88f51e0a 0x14ee4c28f7d0e2a)) (q (w 0xee4101816d1219 0x25dc3ad85e51f32 0x5b6499837101b6 0x205c242c1cd0909) (w 0x152638a85439166 0x23d43da816d1efa 0x282c4ce853b06a2 0x9c38a88b31152)))) (q (q (q (w 0x954305897f1efa 0x34bc08880be82db 0x1ed467a85511a8e 0x215c3ef87151166) (w 0x251205fc1cd070e 0x704169416d82da 0x4cc4f090710de2 0x5b44aa42558a4e)) (q (w 0x2345fa825482db 0x413a12ac6ff0b52 0x1f0c3bd805f0f52 0xc2c36c82eb0416) (w 0x23d406890b9060e 0x1e543da891b04aa 0x22a445388791166 0x25fc36282630e2a))) (q (q (w 0x1d94462830c84ab 0xe3c45a88f50b52 0xbc0b682551266 0x25fa12ac60b20b6) (w 0x416c01781b5006e 0x2654012885a806f 0x16a43b28527118a 0x237416a8286804b)) (q (w 0x335c137866d0422 0x1ed401b831b0d82 0x23d482d87151166 0xd4441b80252286) (w 0x182c017816d04aa 0xde1be80be804b 0x42c46e584c51a39 0x1d6c05c85e5143a)))))) (q (q (q (q (q (w 0x36c18c807912ee 0xdc45e83c106a2 0x98c106875112fe 0x1a9c49986c504ba) (w 0x267450588b3102e 0x20a445388791152 0x1d4201bc7151162 0x22cc40b8037090a)) (q (w 0x5b4017905b0e2a 0x964aa860b004a 0x2f3c1f7859d033d 0x4540e683fb13ea) (w 0x22c441484090c82 0x37f445389ad1fb6 0x960128944805f 0x378201bc2d11c65))) (q (q (w 0x1bc46e8f830b02 0x83c16886eb04a2 0x2c5fa8fa314ca 0xad425f81332046) (w 0x1bfc4b689330742 0x1c344588867004a 0x38ac1cf406f9efa 0x26140d5897e80f3)) (q (w 0x3df41d9806f12da 0x419a037c025004e 0x2fe099800b17ea 0x1034091822305dd) (w 0x25fc0428dfc8247 0x1be037896d010b 0xd0c14a82391375 0x1d9c16e8cbd004e)))) (q (q (q (w 0x1be4b6802500de 0x2120b6cadf11e9 0x247a037c96d00de 0x54c8d1890d0212) (w 0x23d42d489330742 0x455a042c7690c32 0x6ae3b481f30346 0x2d544d382e7022d)) (q (w 0x7ce0c484e6822f 0x45c882801901b2 0x1ed44009143040e 0x22a450588b30f2a) (w 0xdda103c8f50e1a 0x25fc47a820709da 0x1da430c83b3130a 0xf6c3978a3a840f))) (q (q (w 0xde476442398eae 0x5661a881590472 0x1bc7be82070109 0xa044994085804a) (w 0x23d438a88b30f6a 0x16a492490a50ed2 0x94037813b010a 0x8e609d88f4840f)) (q (w 0x8e40688159071d 0x1c4445988010f6a 0x16a43b486ff040e 0x91a0acc02500de) (w 0x263c09f82a90c96 0xdac10684ed07ae 0x1da401387390356 0x49240ac802505ba))))) (q (q (q (q (w 0x9403785a9010a 0x440078a0c804b 0x2552037c019198e 0x7ac5614025804a) (w 0x4fe0e488fe810b 0xb44163839d17d1 0x182a0acc769197a 0x19dc8624025804a)) (q (w 0x81e2508dd08357 0xdf437687610785 0x81c3f28ea3070e 0x338c45988171a0e) (w 0x75411cc8b110ce 0x257c137c71104ab 0x2ecc227829c8503 0x26b445987b51762))) (q (q (w 0xa1e4588867114e 0x3ff214ac48511e1 0x3534123429d87da 0x73c47a42a98656) (w 0xbae16d8ae885a7 0xbc41ec84d91081 0xcae4f18976861b 0x20047fc855d1481)) (q (w 0xe3e173870d1166 0x331c0f389311091 0x20a4433889b076e 0x22c445787951416) (w 0x2d0470a88b31152 0x248c49789291256 0x1c4411c868883cf 0x131c08e87848473)))) (q (q (w 0x19c3ce877f018a 0x331c0d381d30072 0x24f406c84a90fe2 0xb9c11c826f1622) (w 0x20a44598801114e 0x222201cc7111162 0xe44a0897303aa 0x158473a893c8073)) (q (w 0x104a11cc0d721ee 0x1e6c1b28067093e 0x1e243bd8ef3103e 0x13844fe89d3023a) (w 0x19e1db8b290706 0xf6e49d896712d6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,220453289377796),(3,100065759912069),(10,386578881419803489127048415357296200286224),(12,1387146622072692741),(15,7932924201697455186054),(18,140203169316985),(19,1253428),(20,712789),(21,8560320698774942154901),(22,12544200348022692020230),(23,38085627934386445668065305),(26,544971292596740121),(27,9445881489759759900832),(28,326708959136503051853495526226979956424728),(29,572010483352567861),(30,1396149973036736519),(31,968374536339898420),(32,5679290112049692235091568884891666),(33,14094708658023879335958),(34,7674638256168252833927),(40,117660697174068),(43,123703179010133),(44,55313042265356743398400087),(46,12101573076290661130247),(48,314473343821889584590173216793),(51,18481871948381024773085206146135268454000569260030547135471640),(52,65289927318514506325500039),(55,6653392957636123169234918427762693),(60,7261382443689632330001091821453318),(66,7969862720892540354693),(67,69519986708195835284037719),(68,85771571437601),(70,1148541614467260563),(71,66527433515093),(72,1035913684323213340),(73,633898146196754211055391187097),(74,871546361500310723139864027189),(75,1044930232044429457),(76,29319919527919614054105110),(78,1157548813655220406),(82,25388807397082652425232390),(84,1697904891965546503),(86,69823915677937673894011027),(87,127008962437172),(88,52291945363584463420923956),(89,1085494519158989007),(90,1085494519158644788),(95,64986515033279558147260550),(97,1085491218207924381),(99,9445881510652762874046),(103,47152571545446475060650016),(105,93089317490890625937285126),(106,141303419248704),(108,299615645498771743339813502981),(109,125906699345972),(110,71637304380335269904613428),(111,25389360799403214108672004),(113,9408807857077154422836),(114,959350843269759108),(115,86321663205428),(116,6751796594891167072281),(117,117107988783156),(119,38387859353258005931417625),(121,72543814273085959123705910),(123,544994935452770372),(124,86321663090740),(126,117108525670452),(127,117107988668468),(128,633902377658524322439152197685),(129,38387453493361539474243616),(130,16107118697),(131,7822122130718134927413),(139,3791548685066145057777750157552548302603583492),(144,62644859323837021561561511514679672852),(145,1697914241035984903),(148,1540282755446136839),(151,1148524020133732487),(155,118210252169351),(157,9408875429215654650009),(158,2040033),(159,954848889419759649),(160,77077544414117043620905126),(162,479133691420899604187727744184777600811014),(163,1396185707164614681),(166,93097618525725993520513029),(169,140202833617053),(170,7221379649260275209736745771909124),(171,252559415309527806868046798854),(172,1148541612990898329),(175,8486470648442398122121),(182,45943645725849439615508533),(184,93702598385748724773437446),(187,7748474770410060284051),(188,508960090045816887),(189,1121531563320606913),(190,9445881516150925041857),(191,6490685544094246522600269032103968),(192,36573843348931777044553736),(194,1144037465621504206),(195,15385156547615750807578),(196,36573843384974869593858077),(197,6896333731029271388227696033234964),(198,11806335077677747380245),(200,72846230222468997331918900),(201,77380144799395826497880209),(202,544992186270933017),(205,123155503390753),(206,8276203673190637081293222075170845),(207,446471403013109606222046237047682249203730),(208,1044935730004959337),(209,106115556941876),(210,1044962119424876649),(211,1396146124410331163),(212,633902378027459203913343221913),(213,13577880060690558484525),(216,12617964798072049639446),(217,42208039750730754218902029171422830802),(218,5172571586934262432195860826079285),(220,8043753310768690602117),(223,122416283436329223074136068),(226,123155772473377),(229,136896043286552),(235,100617193644182),(240,1261043631469543441),(243,39881464817592281522322572702395056181),(249,56494644249938186804563926871577960468),(259,1585329197751590944),(260,77077507516135194125549774),(262,11611185204),(265,11074052148),(266,15369281588),(268,1753173),(269,1040432129505288244),(270,1026915284114505781),(274,113945095804290586093232133),(275,572024229395660865),(282,74357498236005664011919492),(283,8523368657783106977924),(284,841892322414748955449886154781),(285,136905708413121),(286,1107986123714617407),(287,901327947130241644526205239364),(288,3726481021159518445573),(289,15385611461757394976821),(298,13909353991666913517621),(300,2361457992901016780828),(302,4362502177),(311,4464621025927623090229),(312,13134550210372348387373),(313,126458401448087),(314,16711688345),(315,1950141653927010324),(317,8892371093251708813465),(318,100617327681673),(319,8892402627796626940069),(320,594275900852880876898697617461),(322,594282855829226870262306340917),(323,13909308955670774030361),(324,42207978933214922353553953089818779654),(326,153823748644470053112328726358045485088788),(328,115465624213968196416708655),(330,96722920690939385891790903),(332,1153054008711544992),(333,4464612022574645682223),(334,107598567378292548068614221),(335,10200997911),(336,633902378396466153429483135184),(337,77077470622645396767055958),(338,62871743399174749788635270),(339,8560329707621518287023),(340,7047507517102942773384),(341,4103663827317230641896198571792462583180353616),(343,38387564200849227957854240),(344,8264866508684256870428),(345,16040190086),(346,1148536115432972423),(348,6288081815591667270581642435420213),(354,31435871776159289401966624),(357,9408924972660919164967),(358,1153027619761135761),(359,8486475169635688046739),(361,10201341985),(363,136903627317395),(364,1148550411634352305),(368,8892253987565024190600),(369,9372026958920956649616),(373,869299194304897169),(375,113945095885355379520225302),(376,12282388532),(377,12550823988),(378,12013690932),(382,137999716352052),(390,9408947481310657962036),(391,103914923008052),(392,103366039732276),(393,19647332230744382502076436),(394,97867541938228),(395,846774597487591476),(396,103365100077108),(398,1022571721747150195295640870967),(402,7647099842843056255253486848368665),(403,1950088878778253332),(404,8191322751510859112615),(405,13208895637971199123526),(406,104465886920854),(410,29319845686869884097708052),(411,15090697706923012390937),(412,6899487650419889782828),(413,1720444884026368059),(414,1396149423549374486),(416,9445881489757880590388),(417,116558702321757),(418,77379554490085665704255641),(419,9076816011044274528403),(420,4169428084752130506777),(421,633902377621630835392586981428),(422,5172623587974540044265836049186988),(423,8560329705974398378119),(426,7748194938613697393195801131728940),(430,1085494518219284663),(433,5172586445541567657836582169665686),(434,13577312602188096593959),(435,574474002033391397287658709164),(436,103915527053364),(437,106115557072948),(438,69219305198682468769243342),(440,118209782014004),(441,1585320400853245984),(442,4464621008331410161681),(443,648584873774604313),(447,1819524072808636460),(452,1022593786340566717746348089414),(454,702628066685788185),(455,20106683061890598924688727867601920004),(456,210015244525627),(461,5192925804921088642680633773293721),(462,140200686117036),(463,3320796782121629925382),(468,105565935550637),(469,279805884750276584673319968793),(471,2398346975800010735636),(472,1144019321397625006),(474,126037453179559095659307060),(475,12545173134338767101957),(476,484618588364569441975596128627738789781529),(479,1013427027100229785),(483,77077544414123640489361580),(484,9445881516150925058238),(485,633902378211949169247122006206),(486,1585421006972559385),(487,2398360480549699772420),(488,14093884491595489370191),(492,1107991623890296884),(493,1240297431049317211688477160556803852590680808460614888488878446387224),(498,15827815377532200001548),(501,1585320400987480096),(504,13134824931601234567253),(505,812186592599971418775486529540),(506,1085493419378843841),(508,1031444175261311109),(510,544992185599803414),(514,13577312604388730921039),(519,124825760307802113252712527),(520,314466089639638480372145266710),(525,1148544911525994674),(526,1062976521022226596),(528,9076667379610039926836),(529,4686017990757257240601),(530,31435797993682744155455493),(532,4021840609816753872942),(535,1148550411634532545),(536,1569466269516650366905444008113538048086288853851328159750),(538,8560325178182897877156),(542,702645112874213429),(543,1567305453124878364),(544,224306412503116),(546,9150598488138068787264),(549,38386973832963681350492185),(550,8701468193310130233541125275557917),(552,77380144857963515462033613),(556,314470019017617731374547206164),(557,8194856066959439054046973088808964),(559,1008927827197304988),(560,56830784975920724559473047126954926105),(561,7969952822025702842501),(564,12101532530699741110277),(565,130307430523052),(567,8523395679932774555780),(569,74962256289187071876202548),(570,1842018978516606982),(571,1697926886628008001),(572,129757876101284),(573,419268753519518949203853868964687586263060),(575,1261038133911388167),(576,633902378211985196391450443828),(577,824255499839086727),(578,1441218405574565913),(580,9445746381770938777753),(581,9076843046387410673871),(582,123709353599129),(583,51511946082145930707019894731108180021),(585,77380144655277887897870399),(587,7464694291124163338986240199745558),(588,8191291231262276173935),(595,111225344864159682825822285),(599,8855446079354524606568),(602,1026924629963341877),(604,141303956250688),(605,633902377990592743962234593433),(606,131956429430928),(607,1148524020133732499),(612,7748194939520539385906407246585900),(613,68010268680586249578455185),(614,14757823148216879308818),(620,103366039478324),(621,5172586446448372684998147017162884),(624,4464621029774571528209),(629,1130522268021588116),(630,9445881507352281227316),(631,30829932937645752548663300),(638,1932198178280087577),(639,123624766588126532854784018),(640,1540284404982276118),(641,945894393560867997995703713862),(643,1022576859423557065250334515221),(644,8892371075659052908680),(646,34897343887490741308534833741171049772243174989844),(647,1108018014988288175),(648,4169432572406691733521),(649,77380661330763833635692734),(650,96718530190196260257325081),(653,11363568183911840456729),(663,76773910713905063569907767),(664,124832438029156795909070902),(665,1085494516071661704),(666,124836053590995242981187638),(667,9408852906269715611783),(673,1697923584334684185),(674,15436669071),(675,36573843402988166981034006),(676,544992733879001113),(677,435580206322729554350711811637375020351492),(678,1148544363515281623),(680,218254735982601),(681,9408924963313460715572),(682,990910679572783251),(685,3800484193329771479060),(691,9076662876008936013876),(692,1477237858623922246),(693,3431499767861163425820),(694,864760955564384281),(696,1121528813736173783),(697,121510330744989),(700,631422266376505423182681440449),(703,314473344153962524005728968726),(705,8782597820843223771426556039430162),(708,2576145825246059586599376894042144),(714,1112515566226948150),(715,106115557081140),(717,4686017987457581506613),(719,572023680713547829),(722,9445881510652964077758),(728,123160269340877),(729,136905708314840),(739,10367642179909597126688),(740,1477290086164570189),(741,4464580474287509905446),(742,959370085729984564),(743,136904768413720),(744,1026938370905677910),(745,1013427027099984005),(748,8302007727800557142149),(749,77379554490087315307241629),(750,633902378027490730761478856880),(751,1013428127953821748),(752,9445818456958974992544),(755,4464621008333423632416),(759,228704928833561),(765,1022569908321504767205248802825),(766,8523368657784918974599),(769,9408969986661927780404),(772,1736791),(773,1753300),(774,124826092380720636409298983),(775,131955757547605),(781,13023910279977951084612),(783,38386973855493774584840214),(784,619042261483807790925434208406),(785,314467903286721401288892317728),(786,1153058409375522969),(787,70126147164364874680680500),(788,435603970127299843849701376510081590894624),(790,140204444623077),(792,572023676820955161),(806,2039904),(808,1878054376632369229),(810,1013427027905290373),(819,7464206541841990624533795696132172),(820,8620910540316525224013882622099503),(823,9408924972660920164535),(824,5192928282312361408478013262774462),(826,103363288014900),(830,108203030288100962167349295),(835,945896811412547764048678862926),(836,2454451367926380978411559193059360),(839,113945944480637461352546351),(840,1121517267924459716),(843,38387896287281850679427097),(847,68010047306144916779876404),(848,767590532135623275130986954805),(849,1144046262788145343),(850,633902075796053850299794063534),(852,1148538315999994006),(855,1012734087889991113291355037717),(856,314470926117851349312487301182),(857,959372834509135924),(860,4686017986907825692697),(861,123709420413013),(862,65289927318511755197464628),(863,911162256773433676025727131685),(867,9445818463007429484711),(869,207264452091956),(870,3136225745947647541273),(871,1153054011127627949),(878,51512290927688938728386912515430735925),(879,40877614981344063859167261761556881433),(880,1148548762098712766),(881,7969952807179208827016),(891,106395803266655519723143193),(900,5608355191139367829512),(907,77380144799408472895103136),(910,631424683637776780089636610201),(911,7121303500596565909645),(917,162184005533772),(920,28319181421465475892164679513610378353809356431364),(923,1157557060663509113),(924,9408924967160811806772),(925,4381532826993512918885066319781941),(928,1153058409375506585),(929,9482775003198496850098),(931,131951059804241),(932,103366375276596),(933,100616321007668),(936,426008),(938,544992736026730521),(940,1153061708313116862),(941,15301517381),(944,34155475169369098644045873),(954,27203708975707365537128454),(958,1481734860644581396),(959,216055242866692),(960,218254266122244),(961,11363577191111498047513),(963,222652312633348),(965,9445818439363969941556),(967,3969995446639476106742808559564879400465448988),(968,34155733455306929922613268),(969,12986944728738130296861),(970,3547445),(971,7221379674950059629081201264328756),(972,544997683829055513),(975,6715299456501070413877),(976,31435871731111196889497625),(977,3763397025106856566790),(978,1148524020133707828),(979,1540282755446136851),(983,3449113),(984,968391031027605556),(985,3514649),(986,3547417),(987,3350811),(988,3547421),(989,15238051037011849756759),(990,103366039601204),(991,3514655),(992,3547423),(994,8486475169636157939865),(998,299612320805193850519906623492),(1000,3252519),(1001,7969961830873352577159),(1002,7139648368963634072378130643025948),(1004,9408695262138332397718),(1005,217707194990636),(1006,29319587432472646057697300),(1007,222105241501740),(1008,572019281996030039),(1010,222657145061452),(1011,1261043633482833928),(1013,97868145918004),(1015,1396198901975277621),(1016,544991085618315332),(1017,7084410009700300652596),(1018,2454332512987560175262018752946198),(1019,1148550411634614491),(1021,9187455935386055524416),(1022,127554354995209),(1024,3547447),(1025,1031422181135917108),(1026,124807187562548),(1027,2250764014361342476316),(1029,3350845),(1030,69521204589672050697101465),(1032,19647332235247982129446932),(1035,3547457),(1036,3318085),(1037,544992186069606422),(1038,77077212323192368895565956),(1042,3449161),(1043,3481929),(1044,3514697),(1046,9113736533434378256436),(1048,217709342736460),(1049,4464580475937112850464),(1050,4686017987456105054240),(1051,85766269542453),(1052,762589200042650530362150666244),(1053,100615247142964),(1054,140754200223828),(1058,1026939476591665204),(1061,106115556081692),(1062,959364588843016244),(1063,9408960974515474677812),(1064,124830151204892791280509015),(1066,11806425149670294986797),(1067,217707664891948),(1070,887312490618208308),(1075,3514721),(1076,8523538487),(1078,628947897750361596845895303334),(1079,1031422181739896884),(1080,38387453493361539474391095),(1082,3481957),(1083,125906363514932),(1084,3383655),(1085,990910129816936500),(1086,1044961019443609733),(1087,117107988676660),(1088,135802303840308),(1089,1031424930250530868),(1090,4132561614353581309996),(1093,7896161332229927927872),(1095,9372053975568166846516),(1096,13577312602188096708653),(1098,8264825944947502260245),(1099,103364630306868),(1100,9445881516148173234351),(1101,3481969),(1102,972865490711134353),(1103,1044961021926613044),(1104,1860053722890649650),(1105,869295345074602036),(1106,4464580473187864035348),(1109,117110606028852),(1110,4624924244112600370573806167687221),(1114,4464580473187998277652),(1115,1148524020133584948),(1116,86321663098932),(1117,62642445466996748249463738898611150873),(1118,4464580475937247166496),(1119,1396146124410372121),(1120,572023677492101152),(1121,886449697400281292996817920007),(1123,11363577188362450542621),(1137,140754200477925),(1145,7969817686545802666135),(1148,9076843019995104592008),(1157,819701865788121113),(1160,1022593786340566717746348089438),(1161,1121531562716471449),(1162,513166913265659655461827211709876946812981),(1163,77077581330138584218648710),(1164,4169401060404111065105),(1165,1697903792789823493),(1166,4868332964280174423327107244474504),(1167,544982286102372374),(1168,8486204891529061244949),(1190,1026937271394050132),(1200,252565459643446445787341537286),(1210,999917878961823879),(1217,999917878961578119),(1221,1261037034668236817),(1223,77380661164111953040408628),(1224,1540287703718486098),(1225,9408947487359112798260),(1227,9408839394920943370390),(1228,1153061708313092311),(1229,1720444882952806462),(1230,3416421),(1231,279807698323500494243930701892),(1232,3800484196078684921894),(1233,1585336894333091869),(1234,15384998935372755279892),(1237,9408812373322977894598),(1238,3383639),(1239,886464203882927368394072686599),(1240,69827109331009),(1241,3383607),(1242,1396185707164516377),(1243,25691961310803128658108438),(1244,6896269354822055292146674128961540),(1246,1071984270166614182),(1247,933433086857085603257308643353),(1248,124826276857169123924754470),(1249,8154420200081172439093),(1250,66498963579883003948712076),(1251,819721656191975444),(1252,450663373160873052295295049748),(1253,1441187618577842201),(1254,8855504620653464682548),(1255,299612925378766113375397347337),(1256,8117540287063797244038),(1257,1396149973036736534),(1258,1396163717401862197),(1259,127555161341989),(1260,10330559522983360274449),(1261,3383679),(1262,11363464595622852960301),(1263,4543658415366607735971136334987319),(1266,5172631017427647945612366500274326),(1267,1396151622304178198),(1268,59152937982236026147248892085931458596),(1269,631422266376491898638158921885),(1270,96718530149646271223537696),(1271,33854018585810625662386222),(1272,7424248318090267641827968351322182),(1273,999917328065290387),(1274,188022595969049),(1275,7932924208294592167999),(1276,66526963736601),(1280,141295700869184),(1281,140204444623064),(1282,12101960395206544760840),(1283,1396163717200535605),(1284,15385052987366524493860),(1285,3416405),(1286,4464580470439084851220),(1287,2629753),(1288,544988887400448032),(1289,72542301369822399038914584),(1290,17114800369),(1291,972895731307323525),(1292,132506655170733),(1293,1148550411634614487),(1294,1603340847884836949),(1295,7896161326732369723446),(1296,90169886793780),(1297,9445881516148374601911),(1298,90170222338100),(1299,1589803657367797780),(1300,4868310677429609781965477886173238),(1301,136904567357655),(1302,9076843046387409870887),(1303,544971293200875552),(1304,38386973832963681350451225),(1305,38387453479834795660148768),(1306,136904567349401),(1307,279807698175894996663237214240),(1308,1720444884832100399),(1309,12953534641),(1310,544965795038658580),(1311,9408879926766491590809),(1312,4464580493528963162132),(1313,136905372655809),(1314,138001326964788),(1315,633902378359595161836838142124),(1316,117108257234996),(1317,136904567349461),(1318,3320765255823988736044),(1319,77078245457959033134047404),(1321,1121518367436087502),(1322,7121168376110976245781),(1323,707149264204210309),(1324,77078245412924138787963070),(1325,4686017987456105095197),(1326,55313042265361691200700503),(1328,792318197547042701465830498326),(1329,1044961022799544372),(1330,1148522370866495638),(1331,1085495066498482312),(1332,218254736023561),(1333,7084301905715446415414),(1334,1107989974219931795),(1335,8377170021390408568896684271919166),(1337,860291444220592181),(1338,3416373),(1339,594278926303732231058777817224),(1340,1085493419445878836),(1341,4739354847693342189129569081396702922932920388),(1342,136905372655829),(1343,7464206540028528018035522840608772),(1344,127006345191574),(1345,5172583969359257645680422563233926),(1346,945824577910313283531749818384),(1347,140200551833772),(1348,29319845709414273399390228),(1349,725165861937872960),(1350,36573843258872980180303901),(1351,21542936680),(1352,4464580475937247068192),(1353,968374537145335961),(1354,1720444882952609847),(1355,116010759012502),(1356,972894627769270405),(1357,74357424381469331945603206),(1358,140204444418241),(1360,72846562326919316090921136),(1361,279807698175895012607363776544),(1362,945856316234855744563084771390),(1363,105561640083553),(1364,1819489987813892140),(1365,544988887400505409),(1366,8377170021391626157596037717229671),(1367,7932924201696649879686),(1368,72846340889406145347920008),(1369,100615582834820),(1370,6247536801309224674467570570928178),(1371,972894627433701428),(1372,3800277004653611393031),(1373,9076770979996406718599),(1374,11437553318590417354790),(1375,8523364136589280223366),(1376,972861642218995733),(1378,1121528809977577608),(1380,3137879),(1381,36573843430028460000026684),(1382,74357498046830842310082724),(1383,31435650401713008196976648),(1384,9445818463005751959728),(1385,31435650401713008331194376),(1386,38387195238940657437827097),(1387,2361457992901016723484),(1388,1148554809748234456),(1389,8855482116403384385732),(1390,2361467001749538906140),(1392,1387141674270367780),(1393,4300346250892885441751816742559797),(1394,42374172972746025171570090558960615558),(1395,487343506729503988438316275665339182317636),(1397,136905372737689),(1398,96768164429861),(1400,11806488200064608370720),(1401,8377209640306520402260713070321689),(1402,108210298305266000844955695),(1403,1396149973036736550),(1404,13825794191),(1409,100617327837351),(1410,11437553318590417379366),(1414,1387199398496583700),(1415,9445818439364641030301),(1416,1026926273861558336),(1419,1585329197751697440),(1422,1153058409375523029),(1423,3468379737512246435893),(1424,9408924972660719100111),(1425,140204578291884),(1427,29319919505397767626555414),(1428,1396151622304178214),(1429,1261090910939324424),(1430,1585336895406874641),(1431,1531279404817883218),(1433,122414069556793613960232966),(1436,9445818460804647608401),(1437,9076816018191838306482),(1438,1121528813937500376),(1441,999917329071923353),(1442,8892393620595224207441),(1443,4686017987456105152544),(1451,1261055728781828116),(1452,9076811514592278274198),(1453,31435650392705808942235656),(1455,12101573076292473503812),(1459,16174760113),(1460,279807698323500492044639010848),(1463,34155881083315910609518624),(1464,12101573074642400837702),(1465,141304358969456),(1466,141303955308656),(1472,11363577184513824161817),(1475,12138101729434332725256),(1477,15237582613718174720022),(1479,382841706145816601),(1480,29319845686869884097691656),(1482,864776896871931929),(1483,1720444882952634419),(1484,27808430103891370167156756),(1486,572023679639543833),(1487,1396146124611698710),(1488,972894631594008597),(1489,31435023104301719850500104),(1490,139652338819167),(1492,117112149426308),(1493,136904768676053),(1494,1540340480477945881),(1495,74357719601440902302318798),(1500,9224480046622218576019),(1503,1121531562716569753),(1504,990910679572709445),(1505,972895731307806868),(1507,1860056472005304385),(1508,9445818464106941358256),(1509,1540300898461999129),(1511,124825649627337670324174870),(1514,12101573076290661195793),(1516,1769943792292634630),(1519,139650863194285),(1522,1535784652907249672),(1523,8523409190731657134287),(1525,9076811514592278274246),(1527,968374535333134468),(1529,9408965501208202059959),(1530,10268852361),(1531,106115557081245),(1532,86321931657353),(1533,257515709270439689015296950280),(1534,1107994922022486151),(1536,38387490413869084560539692),(1539,1148541614467752086),(1546,9076870067981147463751),(1551,1261055728781828104),(1552,1153027619224346784),(1555,4464580491881843572791),(1557,1585320401457225760),(1562,881479806750249125659288428580),(1565,9076843046387410083975),(1570,12101573076290526912520),(1579,13208364209916567281702),(1580,127008962683013),(1583,13208364209916567396390),(1590,9076770979995400216723),(1593,13208413748962578186278),(1594,1144000075715584033),(1596,572007186294120473),(1600,4464580493526949871636),(1604,9076798001594171441305),(1606,123160135065756),(1609,12214525975),(1612,140754200363191),(1616,9445818460804647592017),(1617,1396163717603188789),(1618,36574175475913290428973073),(1619,4464580475937112907805),(1622,1144039658134380649),(1623,1026920778719633462),(1624,131956697145449),(1627,9408924968811891458255),(1628,1441221704109490201),(1629,15301812329),(1630,9445881489758954430617),(1631,12987016787981905698841),(1633,3136320334185749331972),(1634,12544240884268098887705),(1635,12101573076292473487368),(1636,3579051200253008257049),(1637,27808430103891370167140360),(1640,9076766473646993752159),(1642,140754200223957),(1643,1261043631469527057),(1645,1720444883154198590),(1649,1585320401255964704),(1650,14094708658023879335961),(1652,4685909893919564873760),(1654,1396149973036507155),(1655,1531277205727518788),(1656,12987079838376621506589),(1657,12987079838376621940768),(1658,1261054627055607827),(1659,38386973864499874327928857),(1660,140202699579596),(1662,29319587351400703724855321),(1663,1720444884026662967),(1664,1823973793681547270),(1666,14094708658021262041135),(1669,3137817),(1670,13023973324872827199510),(1671,614090803299736137216784990368),(1672,990910679573217301),(1673,9408965508355497582782),(1674,118209782145156),(1676,1720444882952527919),(1677,7969961822626344386713),(1678,4132561616003654074417),(1679,4132561606655657517102),(1683,544994935452770340),(1688,277313379838514087694780465161),(1689,200118431785009),(1691,13134568226422474448964),(1692,119696643221686665118744605),(1693,230284051016056423103342886916),(1694,206716307120229),(1695,1720444882952659003),(1696,141295700803648),(1699,4464580457792821952520),(1701,990910129817288852),(1703,108312969494662),(1704,12101532540045589946385),(1710,544992734885740552),(1713,13134824933800324931652),(1714,423386195876323335),(1715,886461786031288140784654999584),(1717,67707889651730002742575252),(1722,7748194933777994114737284432904236),(1724,9408947495606255362220),(1727,8412688192243149996164),(1729,17046446175),(1731,609133602681357536392912240786),(1732,1477288986652753928),(1733,8043753310768959438996),(1736,1824027674583752780),(1738,1121517267924459668),(1739,9408961006405808742613),(1743,62644859323837023775130256414750220296),(1744,29319919473846178935898120),(1747,1445689568937787414),(1748,29319919527918515213860884),(1753,66498484090639526938181777),(1759,1396151622304153625),(1762,11437445232199360462895),(1765,108210962388052657274740804),(1766,9799082121),(1769,1107989974220161199),(1771,881501563393400308432514744324),(1774,4464566982732698845216),(1778,8302007727800624390277),(1779,8302007727800893161668),(1782,4464621025928092852249),(1787,100616454529047),(1789,1076464776828543126),(1790,25233924199),(1792,12101609103439419719688),(1794,609136020865042665328319053961),(1798,1080995317645107374),(1802,25233924209),(1803,544997683829129248),(1808,4169428084752130506774),(1809,8486470664936548933766),(1812,3468280650073100206105),(1813,1612350795918622799),(1814,279807698175895011507852148768),(1815,30528956027997586645581844),(1820,4464580493531446640672),(1822,572023680713629725),(1828,1085497268072390820),(1829,1121531563320582337),(1830,1837521980522930254),(1833,9076770979996407218326),(1836,8781695141205171814550),(1838,1842020078028251140),(1840,272378244514564324466885181462),(1842,9445881505702342967468),(1844,9408965514402811355326),(1846,12101573076290526978065),(1847,1035933475532513344),(1849,8523368657785120546951),(1850,1531279404817883156),(1851,911231467998003576728762228781),(1852,12617964804669589348377),(1855,4464404830053214715926),(1856,544971292731154470),(1858,544969643463712790),(1859,9224480049372071608498),(1862,990910679573217413),(1865,4464580470437675474964),(1867,1261037034668236822),(1868,10330613566177009647636),(1870,12544222866020157857817),(1872,11363577191111229612061),(1873,122113314206227216940310560),(1880,9445881521099398504670),(1883,544953148775776276),(1886,9408884439714383716527),(1888,9076770979996205965462),(1890,34156250045217882449068076),(1891,1121518367436087446),(1892,1396149973036736537),(1894,8449622214436684669076),(1895,9408879927867479834831),(1896,9408960992110882447510),(1898,1585336894333091865),(1899,2576106208444534829790038247866390),(1900,1396185707164639257),(1901,1697926882198462489),(1902,7969961814378463568007),(1904,9076798002144061571207),(1906,1441205211435032624),(1907,9187478466036428349572),(1908,11363649242107861958661),(1909,1121528813937500375),(1912,1261061223655587857),(1913,3763342978061292322820),(1916,1126035161941164083),(1919,544953148775776264),(1922,1441187618913443865),(1923,4464580488032076357682),(1924,544983388030165045),(1928,140204444549313),(1930,7969714099905612644361),(1931,11806488200064943972400),(1933,11437553318590417354774),(1934,11437553318590417379350),(1936,131957301805245),(1937,118486167762956760960385030),(1938,1603343596529541197),(1939,140754200436952),(1940,38387453493361538668937248),(1944,11806353092076257116189),(1946,3431499767861364768796),(1952,720660063086247957),(1954,436896997912608790),(1955,13208620915095327490118),(1956,1108016365720871095),(1957,1148524020133838998),(1961,7969961814377993674887),(1962,139653010940109),(1963,1121523864859762841),(1964,53175367506875337320618076055888175129),(1965,8302025743848535490655),(1966,9664471121),(1969,86321931657350),(1972,1040435979809603750),(1975,9408924972660920205478),(1977,9445854497302006997205),(1979,127008962560183),(1980,1842018980395655174),(1981,27203967239144242988359686),(1982,131956831363177),(1984,1396151622304178201),(1985,193520556818449),(1986,131957436235919),(1987,968391028141875336),(1988,572023678968537113),(1989,4464580457792821968916),(1991,9408965508355497320620),(1994,435607954930726939330844252388614507520006),(1996,13134550210374361849892),(1997,544953148775759880),(2000,1441187619047645213),(2001,140200014872726),(2002,1071983720075411639),(2004,12214853719),(2005,68626588210661664615649895393501167638),(2009,9445746381771072995481),(2010,140204444549345),(2011,13208413752811003355174),(2018,1585336894332993561),(2020,4464580488031270838297),(2027,9445854489600055492632),(2029,1540287703248216083),(2031,123705863905344),(2033,277313379838514083846355468292),(2035,885524789128048197636),(2038,1130507972356915350),(2042,968358042658717828),(2043,118207768879236),(2045,1540287703248683030),(2047,111225344864159680141066285),(2049,609123930057148818479163097175),(2050,8301994206003069091976),(2054,933484170281939972124926468121),(2055,13577312605488242499632),(2059,10330469431197724491796),(2067,9076843046387410722951),(2073,126459139006569),(2074,11363577191111095369757),(2075,1144040757646008425),(2076,11437373172956055117849),(2078,9076870068535266394151),(2079,130857387729079),(2080,117661570228361),(2082,1148550411634647206),(2089,9408965514403885097150),(2092,12101573075742046683204),(2093,15436030057),(2095,574473998380517170498087870489),(2096,15237433991081509568537),(2100,14094852786408309579841),(2101,7896134314484615553175),(2104,7969961814378463568008),(2106,4686017987456105054233),(2107,13909417040410885677094),(2108,13909236883231651323929),(2109,1441221704109391897),(2110,1080963974248079414),(2112,11437661439067005837365),(2113,17282053276058650089243089997308100633),(2114,968378385771577497),(2116,1842007985816510510),(2117,15237582618667923464254),(2118,1044961022799683717),(2119,1085491219885859022),(2121,436896997979660308),(2122,74357129229051205103435926),(2124,126457663250599),(2125,990910679572848773),(2132,38387564200849227957936160),(2133,7969952812676565639318),(2134,34156176249234388490338350),(2136,1531279404348096532),(2141,1540300898462031959),(2142,881519697280694527872081698848),(2143,1720444884026400827),(2146,13577312605488242360365),(2148,36573769570976976991363092),(2149,9445881516150320717996),(2150,100617327526020),(2151,1441256888481579040),(2152,1477237858758156356),(2153,4686017987457581588535),(2154,66498779238544706290983045),(2155,96725429056282854917668884),(2156,4464580488032076357685),(2157,58488607957887477777472231329696677920),(2159,7748766888976957276835357435682910),(2163,13577312602188096577573),(2166,1860038328989442086),(2171,102770058298488782395449373),(2172,1787975784867209222),(2175,123709890871453),(2177,14093884496544365289527),(2178,84629271732816998652125189),(2179,6752310062980900307046),(2182,1022627029881942045809036345388),(2184,106115691372716),(2185,9076667379610442629270),(2195,881516675298186882426222067716),(2198,572023680713629721),(2199,9445881521099398504638),(2205,1540300897656692758),(2206,1031444175731146949),(2208,869283249036984348),(2209,83568588398613),(2210,141304358772848),(2213,13134550211474074664996),(2218,140200686117041),(2222,959350843269857414),(2225,886453928013460644046087569431),(2226,117108257235078),(2227,1819489987679658030),(2229,1040437629076996246),(2230,1026926276277772352),(2233,572004986129932341),(2234,139650796011693),(2236,124833028320454756947910681),(2237,591802740230241978953385951254),(2239,12987016787980898795549),(2240,1585320400316006429),(2241,1720444884026638383),(2242,819740900598399009),(2243,7969817682696907849860),(2244,3457034750764152313174613684825386224296443908),(2245,72543814182980427578867744),(2247,1842001386330562566),(2249,1026906485068472348),(2250,1144046255204147305),(2252,36573843204818238504640534),(2253,53174799185879753336284697128371142662),(2255,1540353675020132434),(2256,1261023840260243464),(2258,9076811516241478590662),(2259,609136020865042665324292497545),(2261,5192928280801130306443336580513926),(2264,10330559516384881221654),(2268,1148554810352132309),(2271,4464620990189468286993),(2275,14093884491595690663998),(2277,9408884439714182652111),(2278,1261025489527685125),(2279,8560320698772526252165),(2280,1148550411634647175),(2281,972894631259168916),(2282,6896712539471997906047565113270292),(2284,999917878962077875),(2289,31133049881308641494245398),(2291,218254736023556),(2293,1540282205959020614),(2294,4464580493529634553916),(2298,126457864577158),(2300,6652887870241228230243547026407468),(2301,1720444884026351671),(2302,8620303889250135838698789019435084),(2305,4686017987455434006553),(2307,27649843313),(2308,136905372664001),(2312,1148554808607285441),(2315,9408911456361728368806),(2316,62569032400989367489888392),(2322,4464580470437675474951),(2323,1396220891536728086),(2324,8560329707622524969126),(2328,1387137825576951828),(2329,98417364869254),(2332,972894628239057046),(2334,2619698896935045136423),(2335,4464580493529634537527),(2336,812187197062890234389511913540),(2337,1585336894333091919),(2341,118209782268051),(2342,72845455346594921403482248),(2343,9371972933319761895556),(2344,83023128215684),(2345,1013431426824708302),(2347,123710025162956),(2350,31435023104301719850500113),(2351,8449599695888791535749),(2352,9482774994399517786262),(2353,1121518367771648213),(2354,193520556695584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722803 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a450582390071 0x193c38888b30f2a 0x13ec30383db0c6a 0x1e54400864f0c6a) (w 0x20a44548a0b1166 0x1c44457889b1162 0xe631a864f03ce 0x248c497826f1251)) (q (w 0x18bc20c82b283cf 0x247211ccaf90c56 0x9bc4a242b380ea 0xf44f6815687b7) (w 0xe0c772923f0516 0x200440b8b2903aa 0x25041f6c7111166 0x940f383db0c0e))) (q (q (w 0xf4133815687b7 0xe0c772828b077a 0x25040abcb2903aa 0x22cc40088170c92) (w 0x79c30383db0e22 0x2ad40b0428b804a 0x18bc08480750832 0x138410f89d311aa)) (q (w 0x20041738b290706 0x25ac32489df0f2a 0x3a8448186fd0bd2 0x259a1edc7951276) (w 0x25ac32483db00ce 0x226c145893b11d6 0x20043ca8a0b1052 0x22cc45488b1115e)))) (q (q (q (w 0x181c01c81e70e22 0x53201cc4fb004a 0x1e543da82e70226 0x1c420a6c7111166) (w 0x2b8c49d41e78a86 0x1f342f68cb103ce 0xe40a180f3029a 0x183a01cc0250c0e)) (q (w 0x3ce4b6803904de 0x5364a086491115 0x23e201cc03901e6 0xd3c1188133157e) (w 0x23c2079c64f0bd2 0x23c470a826f84aa 0x17da145c6fd01e6 0x2a4444282b715da))) (q (q (w 0x754677926506e6 0x98c12a897307ce 0xcb47d18bf506f2 0x267450581332496) (w 0x1c5445888671152 0x32c438a826f1962 0x25b401282310516 0x20a44588d3c84df)) (q (w 0x24f41b1840316e2 0x3cc1968a970dde 0x239c25481331526 0x1bf413789411276) (w 0x9be01280390462 0x41438a82551309 0x1e6449d425592da 0x95613782551282))))) (q (q (q (q (w 0x245c61d805511f1 0x1bf42f4864f2452 0x23c140426f8462 0x5344b6826f1962) (w 0xe6012803904aa 0x53635483f90c01 0x53408489e70369 0x16a4293846f042e)) (q (w 0x942f4864f2396 0x23d438a88b31002 0x1fba12ac6490072 0x22cc10b814d1002) (w 0x23c4388852708de 0x193c8e58255125e 0xe42d480250bd2 0x7b407682b8829b))) (q (q (w 0x2fd40da8ea1121a 0x16a4046852708de 0x1c5445987951002 0x239403388ec84ab) (w 0x200402b860704aa 0x22a450588b30f2a 0x22bc44d88b11052 0x5344c28cb10e2a)) (q (w 0x25144858039004a 0x3cc47a40678c16 0x17c2a5414d8dfa 0x33d46a38f8b21ae) (w 0x205c32480d1039a 0x385445987950f6a 0x3854324822504ab 0x193c9148403130a)))) (q (q (q (w 0x19c012814d0462 0xc6c0da88f4829b 0xedc12a41b59962 0x1e544548a0b12ee) (w 0x32c438a88b3036a 0x261401c8067029a 0x3e6a01cc60b128a 0x271c3e681e50022)) (q (w 0x19e068893312da 0x8c410f8e811265 0x5360128039208a 0x6d611889bd1525) (w 0x24cc4b68cbb07d9 0x194c3468607036a 0xe40a688f5004a 0x41141188066829b))) (q (q (w 0x19e01286070bda 0x19c4b68cbb0ea9 0x19e4a28039029a 0xe945fa8b670a65) (w 0x26f472c8f690256 0x53634686530462 0x423a033c0670c15 0x3ac437382a12396)) (q (w 0x6d63fb87650b52 0xe432980670d76 0x450c7c54039804a 0x424169810511ea) (w 0xe841189085065a 0x25b401c80251266 0xd0c0f583d480cf 0x80c5708a0906a2)))))) (q (q (q (q (q (w 0x199419c4225848e 0x98414d847d0cc6 0xb44163900f0d6e 0x331c02d8225056e) (w 0x25dc3ad87f119de 0x282c45987950952 0x226c45888291152 0x89601c8711115e)) (q (w 0x1e5403784a914fd 0x226c45888291166 0x1a2212ac711115e 0xb9c19185cb035a) (w 0x6b638888b31002 0x18d41d98225043e 0xa0601c80250c9e 0xf44e9811d04a9))) (q (q (w 0x261414083790b96 0x9445988010c0e 0x5b2140c7110c6a 0xa0603382810c6a) (w 0xd0c46e82db0565 0x8e4344809503a6 0x12a445888670766 0x17a48e587110c92)) (q (w 0xe403382810dfa 0xecc0d64095804a 0x455412741ad8c92 0x16c0d6821f044a) (w 0x192404a875b198e 0x19c38888b11052 0x2564c280390502 0x254033864902d9)))) (q (q (q (w 0x19e305896d130a 0x1a343b389990af1 0x1a343298bc90c16 0x9403382dd0ece) (w 0x5f425d40678072 0x1bac5f940958ed2 0x182c499816d8836 0x6b6012803900ce)) (q (w 0x127c3e781710241 0x131c7928cc30efe 0x1d6c4bb84e51dd2 0x22cc3ca880105ce) (w 0x486454899d1416 0x6c06c81f32209 0x11fc09085ed022e 0x200451e8985020a))) (q (q (w 0x282c45987950f6a 0x23d48a187111152 0x1da40be85a9035a 0x25430386fd0766) (w 0x9401c80670c16 0x19e32488f08073 0x180401584671399 0x17a432782150bfe)) (q (w 0x3660f38944812b 0x205c08bc4851251 0x5c6178841a8243 0x25b401c86cb0e21) (w 0xc7c1bd8730835b 0x22cc1258801043e 0x24cc3398e1504f2 0xb944c289450ea2))))) (q (q (q (q (w 0x8439684d50de6 0x119c1ff8449001a 0x17fc300802b2396 0x17a4057864f042a) (w 0x7ce01280390dfa 0x3da445c80b1150d 0xbc411883710666 0x121449942258dfa)) (q (w 0x23740f882250473 0x20a41dc8e6d121a 0x205c3da8a0b133a 0x385445988a91162) (w 0x25143ad875112ee 0x6b40f98cb1130a 0x7ce30580250072 0x7cc32981b50c15))) (q (q (w 0x14420dac1ad004a 0x261449988dd0eb6 0x13b404a8cb10ea2 0x6d40b8876902fa) (w 0x25540128039035a 0x42f433b8c14804b 0x28fa01cc4a70ad2 0x2561d08231210a)) (q (w 0xe4c09487a71de5 0x26b44ea858d21da 0x176205805c8253 0x5c6324806f0251) (w 0x473477f80bd09dd 0x29047648113117e 0x1ed440082e7039e 0x181c0d6c7111166)))) (q (q (q (w 0xe9c6fd8f8e836b 0x383419441f384b6 0x7cc1968a651a26 0x89657c921683e7) (w 0x2a320f9c6eb03e5 0x121447a41c7838e 0x7a46d94281928a 0x66e0cd8e168517)) (q (w 0x502159c99304c1 0x22fc28e821f0162 0xb9437786f105e6 0x2f9c22440b18dfe) (w 0xaa0a0c6e90e5a 0xbcc59d402b900a 0xdcc93287e48573 0x754419431f99c6))) (q (q (w 0xe844a2432992da 0xc7c3ef43399266 0x1144224431f86fa 0xd8e34687650fee) (w 0x145c7708e8d1fe9 0x489a1bdc5810aae 0xdec70b43b78212 0x148c26786ff1422)) (q (w 0x7541bdc4a9004a 0xf5649789291246 0x1bfc28983b70a2d 0x26121dbc025099e) (w 0xdee4b681d506f6 0x20c0b1812d1389 0x23f403a857301e2 0x3e0c0e081c911a2))))))) (q (q (q (q (q (q (w 0x16bc1bd918b1276 0x219c1db858119f2 0x1c4445988b11002 0x1cdc01285230a9a) (w 0x353c240408387aa 0x11246448ee10922 0x29242328ab719f2 0x1cdc04187b110f6)) (q (w 0x148c26786ff0a9a 0x6ac3ae4083804a 0x3b2424b8379071e 0x226c45988010226) (w 0x20c20b1c711115e 0x4248f3851d0b92 0x10ac59589968357 0x194698437b8806))) (q (q (w 0x20e04188f487ab 0x1c5445988170471 0x20e0418f7d0473 0x251214ac295125d) (w 0x148c40640838106 0x66e0cd88f087b7 0x941f7cb4311e9 0x70406743f98106)) (q (w 0x59c0b4837901e2 0x4cc1ed80e31576 0x1bfc0128e230a46 0x16040cd80e39efa) (w 0x38c475808307f2 0x497c68a40e38106 0x1e1c8b388388337 0x3e6c088810b00c6)))) (q (q (q (w 0x1e5440b90d71f16 0x3a8a1fcc7151166 0x15443c382bf10ae 0x52c22b80bd0d6e) (w 0x81c0d580350ad6 0x20a445987b5102e 0x385c29e88af1136 0x17c4588867162e)) (q (w 0x7942548d9f00c6 0x1bfc26e83fb8e2a 0x1faa1ffc025099e 0xbc41b88e6510fe) (w 0x1de44c2802507fe 0x38c7be80830e16 0x5444e783f887ff 0x102e38a88b30f6a))) (q (q (w 0x26140f285811c2d 0x152a071c0e307fe 0x205c86b8f8b0216 0xffe38a88b30f2a) (w 0xffa071c0e312d9 0x3e2c0a8811100c6 0xffe38a88b30f6a 0x3dc28e819b1279)) (q (w 0x114c2b484570806 0x6ac0a580b91a76 0x2c5c2ab84cf040e 0x18c5a188e71282) (w 0x2c5c6cf853d00be 0x12a426786ff2316 0x22cc3da893b1282 0x1c4c45888671052))))) (q (q (q (q (w 0x945a188e7127e 0x239c49d81cf1efa 0x38c01280831686 0x5a40e0918a81ef) (w 0x388c29181331576 0x66e37f802511ce 0x16040cd81cf2315 0x20c071893b01ee)) (q (w 0x4244f389328107 0x1bfc291851701c7 0x22cc4008025099e 0x5aa07bc8f50e22) (w 0x1af40058197142e 0x3b8455b84650afa 0x1ec443d8a490a9a 0x65e26786ff0a46))) (q (q (w 0x3de4a280f70ea1 0x205c0a182811265 0x416c11c419b9166 0x14c28e40f781ee) (w 0x38c60341aba132 0x22cc40083ef004a 0x3df44a280250e2a 0xa0641d8d1481c7)) (q (w 0x38e04180e30ea1 0x148c64487d3083d 0x2f02209c6ff11ea 0x1cc0428b5f191a) (w 0x1f4c40e840322ca 0x261447a85231912 0x133c37f841312da 0x22c441480e3004a)))) (q (q (q (w 0x2392209cf7d0e1a 0x147c3b4813b076e 0x1c3445988010826 0x38e0718f7d004a) (w 0x13c427580fb0af9 0x1bac19882731a2a 0x12445af8d1307c2 0x110c26786ff0806)) (q (w 0xfbc071413b888e 0xe741a640e3804a 0x11ca139c2d1058e 0x12e20f90990096) (w 0x14740d5804708e5 0x12f424c434d8096 0x11cc15b82db201e 0x1474029804d008e))) (q (q (w 0x133c37f870b082e 0x1d42026cf7d004a 0x1da41a5405381c6 0x66e0cd871481c7) (w 0x23721a5c2951281 0x251421e83750996 0xdd6084851f0286 0x3a5c46d84cb1211)) (q (w 0x1ed41ba894103c2 0x14c7be87151166 0x46942438c070212 0x9428f84cf0412) (w 0x466a0f0c6ff0106 0x25fc48682ef0442 0x1ed440b89451266 0x42421c805f1166)))))) (q (q (q (q (q (w 0x147c5e183e10bbe 0xa0438a88b11052 0x22cc40b834b1efa 0x78443f82810e2a) (w 0x147c29b91a50806 0x133c37f8083180e 0x14c0a18f7d004a 0xc266860c8107)) (q (w 0x385c05e90c50e46 0xb4c520838f02c6 0x229c0a1802509ba 0xb9c25488af1136) (w 0x1e54458882900de 0xe11187151166 0xa0b1c1ef14ed 0x50c3cf88bf0726))) (q (q (w 0x25fc38a88b31002 0x13ec499896d05ce 0x26147be80530dfe 0x176c74b88fa8007) (w 0x147c3b48109076e 0x20c0128003180e 0x1c5445987b51002 0x892001cf7d00a6)) (q (w 0x16c0f781630556 0x3a5c0a788dd121a 0x25fc16984a91de2 0x22cc3da814312da) (w 0x3df438a88af1136 0x9cc57281090742 0x14c0a186ff0e16 0x58e0418003056a)))) (q (q (q (w 0x16c16d807b2431 0x151c0a788dd121a 0x2c08482d31de2 0x25b409d89f30a3a) (w 0x50c01284cf0dfe 0x22c441488b30f6a 0xe847be80530e2a 0x58c0418003056a)) (q (w 0x1bfc0f983308277 0x2a0c09d898482c7 0xe8415a8163026a 0x14c0a180250006) (w 0x45fc69d40038106 0x164400780df10ce 0x22c46cf81230a7a 0x385c71c8c810146))) (q (q (w 0x147408981390e2a 0x12c1a6893312fe 0x137437f870b04e6 0x50c7be8025099e) (w 0x73c25480830006 0x4604425404b80a6 0x352c0268d3b10ba 0x3c433889b00be)) (q (w 0x367c29e85570172 0x38e47c588b1115e 0x24cc08987151c2e 0x1bfc0e7804b08e2) (w 0x38c0298f7d099e 0x12a401280830006 0x20c00180e312da 0x1bfc186400f804a))))) (q (q (q (q (w 0x12c00789848097 0x23d2001c0830006 0x2962007c90d0a8e 0x2d7c1bc83e109d6) (w 0x22c4400882913a6 0x9449987111166 0x25041f6892e809b 0x4244b68607009a)) (q (w 0x11bc28b840301ea 0x133c37f85231912 0x952026c0250006 0x200467685cb007a) (w 0xa029c7151166 0x20e47a8933036a 0x45c49d40a3809a 0x22cc40b88f50146))) (q (q (w 0x922026c04d0e2a 0x98410885ff04f2 0x1d3c0058e8705f6 0x147431584190d36) (w 0x274c57b8109043e 0x133c37f88b31002 0xde42f4802518b2 0x472c3bc86710e22)) (q (w 0x18d483e8cb10bd2 0xc37f870b009a 0xf4c0638448809b 0x274c24783f706f2) (w 0x155c400909b09f2 0x24cc3888e391166 0x42476785fd0e8e 0x70437f84cf0a2e)))) (q (q (q (w 0x3d4039816b03ea 0x94291800308de 0x25b4041804d12da 0x1ce291846e809b) (w 0x932026c1050099 0xde410f875d0c3a 0x22cc40089d3173e 0x37940a089330e1e)) (q (w 0x2342378bf50caa 0x147c5f386ff234a 0x301c0848003099e 0x20e47a8025009a) (w 0x20040418f811289 0x20e499870f1166 0x15d46f3845d0bad 0xde404187690b4a))) (q (q (w 0x1c3c459880113a6 0x133c28f8be71266 0x13460381090006 0x2b40054083804a) (w 0x32c41518c590892 0x147c29b8be70106 0xc26784fb009a 0x1064866404d804a)) (q (w 0x1bfc68a851d0fb2 0xfbc02640838462 0xfec4a2408d804a 0x133c26e86ff12da) (w 0x2364c2808d004a 0x38e2051c05b048d 0x1c5445888670faa 0x15cc0e28708815b)))))))) (q (q (q (q (q (q (q (w 0x373400e80211a96 0xb44107824700b6 0x1a6434d8109078e 0x492c90b832d0dde) (w 0x2341d0841b0106 0x2d0c0018231099e 0x2432010c025009a 0x345428f84cf08c6)) (q (w 0x1e547ac8025180e 0x1c5445988170f6a 0x5b44a288f50462 0x2d0c010851f17ce) (w 0x942678003009a 0xbe431040218dfe 0xd3c315800b0e9e 0x31642f48d150106))) (q (q (w 0x8c401086351962 0xc26786ff009a 0x1363a88021804a 0x22cc40b85151265) (w 0x50c09082950e2a 0x20e38a88b3102e 0x132046cf952335 0x2c2041c9450106)) (q (w 0x212c48687bd03de 0x23742b491810806 0x14f402f80b91a76 0x367c0a58ef1239a) (w 0x44c1038e171c72 0x8426786ff039e 0x20a445987b51002 0xc38a88b110ce)))) (q (q (q (w 0x24cc4b684a9004a 0x1364c28083009a 0xfc00580ff0501 0x20e11883712496) (w 0x147c29b8be70d3d 0x409c00540b1899e 0x44f43968e8705ea 0x8542f491cb0c02)) (q (w 0x13431a8cb118b2 0xc01080830162 0xe01284cf0dfe 0x24ea010c0f71289) (w 0x20dc653404d81ee 0x20e4998945121a 0x23d41bb84930f3d 0xb7465e836f1266))) (q (q (w 0xc37f8d790ece 0x23d4089800e8163 0x22cc40083b70a46 0x2c401289330e1e) (w 0x844b680030ece 0x24cc1f689448043 0x25b4001842f0c0e 0x2a3c53040218042)) (q (w 0x251416981130706 0x843a880271266 0x6ac123404d809a 0x2c3a9806b0d26) (w 0xc440ff80ff0dd6 0x1e2c455898f0d66 0x1d9c6bc836b041a 0x133c37f804d05ba))))) (q (q (q (q (w 0x940108003032e 0x2c60cd8750809b 0x134001842f0042 0x3a12026d05b0043) (w 0x31641c1881d053e 0x133c4998cbb128a 0x1340128003085e 0x8b415940c78042)) (q (w 0x37e82285e9016a 0x8402680c71976 0x9400184cf0dfe 0x3fb48468d148043) (w 0x1a541148a4f0dc2 0x497a026c65904be 0x284468a855701f6 0x1bfc201837b0a3a))) (q (q (w 0x945a188f5099e 0x1d0c2f18612818f 0x9843ae82f70cee 0x2a1c865804d1646) (w 0x9400184cf0dfe 0x184c5a28436809b 0x17fc30285e307c2 0x13416a866d0422)) (q (w 0x22cc3da8659018e 0x22c441488a710f2 0x27c2026c0030e26 0x2b45ec837b111a) (w 0x230c6b390bd07f2 0xd402689770bca 0x1a9c26e8735087a 0x267445987b5102e)))) (q (q (q (w 0x499445388791152 0x23d438988b110ce 0x1360128b430006 0x46ac1b78109001d) (w 0xce46bc82b51446 0xb4c02689451a82 0x1a9c37f873512fe 0x945a1831b0006)) (q (w 0x542026c96d0042 0x14242f9805b0606 0x126c364827f0cc2 0x219c93290bd015a) (w 0x22a445887b5133a 0x47b401a87151166 0x23d41698977128a 0xde416a865312da))) (q (q (w 0x1b9c2f186e11f1e 0x10bc11890450c56 0x1bfc026868d0ca6 0x945a1800309ba) (w 0x69482d804d8042 0x136010804d0c6a 0x159c18a82131a29 0x31e1b882f110fe)) (q (w 0x94010804d0e72 0x22b2010c0030dfe 0xa0c1d48489000e 0x1774568865908d6) (w 0x1d4c2bb872f16ce 0x8241e58693196e 0x469428f8c07099e 0x26a026c7650dfe)))))) (q (q (q (q (q (w 0x7f4456807d00e2 0xe845a18b670d9e 0x301c02683a5150e 0x15143b283cb0bc2) (w 0x1bfc8d2853723ea 0x286c1048cb70aee 0x180a026c51f099e 0x15dc026855310fe)) (q (w 0x8243498cb70ea6 0x1d9428f85371436 0x133c37f80030042 0x44c8d04003804a) (w 0x9429188f48043 0x23d4078828a809b 0xd4441b88dd0aae 0x219c1de8f830b7e))) (q (q (w 0x1c4445988b1102e 0x25b44a2838303aa 0x16a42c080251266 0xc2d785ad0892) (w 0x3e1c8ae816a80fb 0x3e0c46e807503ea 0x1f4c38888b110ce 0x13403e896d11ea)) (q (w 0xc2d48581004a 0x13406c8932809b 0x243402d82e080fb 0x237474b8eff130a) (w 0xb4c7c181131c2e 0x1ed4433807d12da 0x24cc38888b31162 0x16a42c0804d0286)))) (q (q (q (w 0xc2d785ad0892 0x4cc54083da809b 0x20dc07891d280fb 0x416c84c91ed1526) (w 0x1f40a6851906f2 0x133c37f85230266 0x16bc2d68449004a 0x16040ea8e17130a)) (q (w 0x13400185a912da 0x38e89e8d4a81b3 0x221c1948d330be5 0x22843c082ff0602) (w 0x38c4bb85e51186 0x33405e85410a7e 0x16fc2058f350172 0x21e443385c324ca))) (q (q (w 0x229c45887b5133a 0x25fc38a88b31152 0x16bc01284dd20b6 0x25b42c081d50b5a) (w 0x2a071c0030b52 0x142c20c81b90aaa 0x38c32982311ede 0x23d421e80350af6)) (q (w 0x75470b898501b2 0x16b42248581004a 0x16a4026896d0b5e 0x2fdc36f40d98006) (w 0x2264511905b06a2 0x385c4c28d41085e 0xce403e88f505a6 0xc6c4b680d9128a))))) (q (q (q (q (w 0x1bfc0128735009a 0x13600185a90b02 0x10bc3b3843112fd 0x32ec4bb80b1244a) (w 0xb4c70b89850322 0x25b401389330ea2 0x9426784dd0e6a 0x16b422485a90b02)) (q (w 0xe02680030b5e 0x134001804b018d 0x2a001c6ff004a 0x23f2025cd1514da) (w 0x3dba026c1d50392 0x360c70b407d8462 0x2632058c9850006 0x29c0ba40d98006))) (q (q (w 0x552053c1bd0376 0x125431940e3881a 0x2a4c54b86ef0a3a 0x105438181330462) (w 0x2ac49258bf481ef 0x58207dc6530462 0x164c06c41178266 0xdfc68c8a908243)) (q (w 0x1c3445389db1aea 0x10344d741238fca 0xc1436a86d90d0e 0xf0c7bc84df04ca) (w 0x205c091835921ae 0x276c43c88b30f2a 0x11042df8829114e 0x170c24e87e51126)))) (q (q (q (w 0x22c4433837319e6 0x196410e41238e1a 0x29ac2418ab10273 0x248c08b80e10016) (w 0x4ee16f81e900ea 0x5065068ad71169 0x10c0dd811d02e9 0x204045813b072e)) (q (w 0xb7c050809f00f6 0x60c468807503d2 0x44444e4408b8722 0x66400582eb009e) (w 0x3fdc0b080b901c2 0x493404f807b0102 0xb740f588dd00ea 0x1f04400808b009f))) (q (q (w 0x33cc45389db1166 0x22c443385c30936 0x1edc09188f50e1a 0x170c255849d0882) (w 0x1a9c67983730242 0x1c3445888670162 0x2552040c95501b2 0x2432040c0810eaa)) (q (w 0x22c443381210f26 0x2064aa80810e1a 0x4dc19882f9017d 0xc4005408b8e0e) (w 0x2e407080ed005a 0x27e0ea8080805b 0x245449f80f31279 0x1c1c43c894121be))))))) (q (q (q (q (q (q (w 0x276c39e87270266 0xdbc68740b1914e 0x1c2c058911105a2 0x22c1bc85590b6a) (w 0x24cc2db81c10266 0x36404f870d0102 0x2fe1cb91c68163 0x22d4506826d06c1)) (q (w 0x502070c80b0d5e 0xa6c08480751e82 0x74c67f804311b6 0x22cc40081c1017e) (w 0x276c54a80e11c9a 0x20a42dc85b7114e 0x2fe0c1870d1162 0x4861ca829b0e7d))) (q (q (w 0x36404f80bf0161 0x295c09d40b18102 0x4cc04588d117be 0x704001892303a6) (w 0x44443618096817f 0x22c587804f11ba 0x2fc49981d30266 0x2c4040809f0382)) (q (w 0x4744b081408117 0xa6c3419077007a 0x200467f83970086 0x229c4ed8a951166) (w 0x10e54a80e11c9a 0x60c2dc85b70116 0x22c441488a713b6 0x27c04080d90e1a)))) (q (q (q (w 0x250403a8a288117 0x13c05f40978e8e 0x126c25584a9012e 0x282c01685930b76) (w 0x22c443392431152 0x3dea016c0d90e1a 0xe5c0a08cdb007a 0x2a54090804f8946)) (q (w 0x20040c185930b76 0x490c45389db1166 0x36438688b110ce 0x27c040808b005a) (w 0x255404081cf11ea 0x22e0018c74805b 0x25e040802d0b26 0x138c083823d1335))) (q (q (w 0x45c05080b90046 0x23d4383813300ea 0x704044804d05b6 0x229c4ed88a91416) (w 0x22c443385bb0936 0x25c8c283430e1a 0x73c040802d0116 0x16dc02140238102)) (q (w 0x229c4ed81890b72 0x27c38888b11052 0x20401680230116 0x16ec24e804e8087) (w 0x25c2268a950242 0x229c4ed88b31002 0x10c38888b110ce 0xb4011809f0116))))) (q (q (q (q (w 0x204016813f0102 0xb638180f28047 0x40dc49a88f7195a 0x8bc7b140438006) (w 0x13638388f9022e 0x10e01189b10085 0x1c1c8b680f31cdd 0x1b455f905a809f)) (q (w 0x4cc02781eb009a 0x13601186351266 0x23d200fc01f0491 0x10e4fc8043009a) (w 0x24447d802d11c1 0x1e5450590f72326 0xe3438888b31152 0x13602788e6805b))) (q (q (w 0x1c1c7be80f31961 0xb7413d905a809f 0x24cc02688f5009e 0x27e40118043005a) (w 0x19dc81e9076805b 0x276c2c98cff072e 0x32ec2f48043914e 0x36482d87030c6a)) (q (w 0xb601687110046 0x13600189b112ad 0x24dc16e801f14cd 0x17a4118834f009a) (w 0x24940218710803f 0x253c38185e9003e 0x2534324864112a2 0x8c31a802d12ae)))) (q (q (q (w 0xcec12c401f8006 0xb944fb8b968047 0x30048c18a4c805b 0xc1c56e83088087) (w 0x8bc54b89e4809b 0x2fd40b380ed0016 0x13e29482d70266 0xa32036c2e90625)) (q (w 0x1f6c2c88da114d2 0x157c2ac82bb0ec2 0x13f2040c1e50952 0x22640988150f5e) (w 0x2241e088550101 0x22486b831e8103 0x29d41c381e501a2 0x46c43da886b0f5a))) (q (q (w 0x1b4040408b83ca 0x2c0a036c0d103ca 0x206198832d04c6 0x347d18263079d) (w 0x22c09b804b0212 0x23d2036c06d06f2 0x24cc37c806d009e 0x13e4c4898d130a)) (q (w 0x88c84490f91021 0x203c4d98b291b8a 0x39343f288311d46 0x754173855f0ab2) (w 0x1e5486b406d8706 0x1f04053408b902e 0x10c51988cb051e 0x1edc2c982530d0a)))))) (q (q (q (q (q (w 0x12743418f288087 0x186c2e140918b1e 0x9dc72940978952 0x25c2e1840310d6) (w 0x18fc477409f8952 0x2c61be8760814f 0x2fe2f482110839 0x38668a926119a9)) (q (w 0x24ca04fc1e5013d 0x20dc1ed81df075e 0x3c43bb874d121a 0x18fc04f88f519aa) (w 0xf8405c897f130a 0x1a442908d950b02 0x42da855724c6 0xcaa04fc3b30df2))) (q (q (w 0x23d442f8a3510f2 0x2e3c10384070cf6 0x44bf863f00da 0x42a4027406d83aa) (w 0x25541a181d500da 0x25fc4c284a9013e 0xdfa027c9890002 0x2b3a036c3790102)) (q (w 0x221c24e85910aa2 0x2874263823f110a 0x282c4ce90d709ca 0x34404485ef14ea) (w 0x20c2040c63b03ca 0x54421b8551080e 0x27e3d6882319ea 0x18b44bb875b0101)))) (q (q (q (w 0x15644c6800112fe 0x2dd458e89550abe 0x23d2040c65d0d4e 0x1a9c5ba80810c4a) (w 0x10c52640818cba 0xd641a980911c9a 0x157c2ac803b0716 0xd0c4aa818303aa)) (q (w 0x25fc32e80811756 0x10e4c4804f0002 0xe144d9908114dd 0x20610b824a809f) (w 0x473a021c0430c99 0xd3c436800b054e 0x8c4383864f0bd2 0x48e0fb889c820f))) (q (q (w 0x2512021c0431311 0x26e209dc0431486 0x103403188611416 0x25c56785c3080e) (w 0x10a204bc63f0952 0x2da455187270732 0x19e40e786971e52 0x16cc927413f8b26)) (q (w 0x498c34885211d1a 0x1cd437c8557099e 0x12a431f813e8283 0x1d6c04b413f8bda) (w 0x157c09f82d312ee 0x23d4000897f12aa 0x5043268593130a 0x3e143ac40978276))))) (q (q (q (q (w 0x101c20687748277 0x506908898c827f 0xde40e086cd12a9 0x288c1eb83df1266) (w 0x197416e8e4b13d6 0x26343b183430df2 0x4447158cc28297 0x282c43c81492162)) (q (w 0x20ac41188210f6a 0x179431b80651cda 0x1d6c169897711ba 0x344aa855f01a2) (w 0xad416683a10096 0x2614000897f0686 0x26343b188e30296 0x132025c6f90282))) (q (q (w 0xeac04f89b714ea 0x18dc25481cf0226 0x3443ad89770bca 0xb9c4aa85590abe) (w 0x2614471804b1266 0x26340c187630296 0x25140a0834312fe 0x10c47a86f90002)) (q (w 0x492a025c64d012e 0x47ea026c1070462 0x12c4c440979a16 0x8a43618a668097) (w 0x1ec0388bf70142 0xb740f782cd21aa 0x168c2d3836c80e3 0x4dc38f804480f7)))) (q (q (q (w 0x8c4702404585b6 0xfa4234409fa496 0x41e09e89888143 0x1494515404b8096) (w 0x1f4c2e980e48293 0x1dc404940e58a4e 0x9d44a240938a4e 0x10c02589890297)) (q (w 0x19e42c984588087 0x1e1c5548ea28097 0x54423f810d00c6 0x12a40f283350116) (w 0x32fc43587b5102e 0x373409a809e82ab 0x27e383851f099e 0x2861f4877d0141))) (q (q (w 0x91a0b1c7710325 0xb8c20c81672466 0x1a4711416d97ea 0x12248ba8a7280d3) (w 0x1dc40fc82dd07ba 0x128c86d8d3682eb 0x2a24162887510c2 0x18ec10288431416)) (q (w 0x6262ad8e7507ce 0x16220c8c59310e1 0x5920c9c1d50b26 0x2120cbc16917f2) (w 0x65c0968ff717ea 0x1a143288a4c810b 0xd4c04886d310c2 0x33a42df810306b2))))))))) (q (q (q (q (q (q (q (q (w 0x164c01d838b044e 0x164c76b403b83aa 0x163c2c291fc8207 0x4b61f383e310ca) (w 0x1ad43f683650585 0x21e444d8d9118be 0x5fc1e841998cc6 0x199a0bfc4e323aa)) (q (w 0x23bc05386791c56 0x138c36b84c502fe 0x282c43c89db1136 0x217c43288170f6a) (w 0x17141f1886b10c2 0x79471784a91512 0x3f9a053c4a901a2 0x4b454440c5818a))) (q (q (w 0x4b62548b1708b2 0x2fea0bfc00112fd 0x66e206811100be 0x1b5c26284c700f2) (w 0x217c505887909c6 0x34458b8a8910c2 0x1e60e784a90c7e 0x2e020d5cbe509cd)) (q (w 0x224436d87c90416 0x269444d84e3037e 0x17c21987951416 0xfa4435886110ca) (w 0x2a2458b8b9107ce 0x6e64aa81b58952 0x14844aa81cf0369 0x6d64c280431312)))) (q (q (q (w 0x25520ddc76311c5 0x14840da81bd81a2 0x14944b688f51312 0x140c0a041b59312) (w 0x394c76384030b02 0x217c084887913b6 0x18d437c8b17066a 0x26140e784a91756)) (q (w 0x431414882c28283 0x1dfc33c87e91c5a 0x21e44ed889b131a 0x217c432805f00ca) (w 0x12a40e785c516b6 0x33405e8bab0c6a 0x50405c84f507c2 0xecc4aa84cf02fe))) (q (q (w 0x5fc4c44141930a 0x6fc03c8984837f 0x26240da80430282 0x664421407991ea) (w 0x36a44cf8205107e 0x78c2f2855b1cea 0x29c025893d1622 0x34431f84a90cf2)) (q (w 0x29e32d87188097 0x44c6804b1079 0x29c4c285b50eee 0x1be4021817f0eee) (w 0x1e42da81b51312 0x1e40c988e68097 0x23bc47888f70952 0x12c02189890002))))) (q (q (q (q (w 0x1e60aa89328097 0x29e5af84031355 0x5064c481b51455 0x12c0da8a9d1311) (w 0x426400280e082ab 0x3b447638a9b00f2 0x419a81091ca6 0x1e60f284a90df2)) (q (w 0x38631f864512e1 0x13d46c583e1014d 0x218c41280790172 0x15342678945197e) (w 0x6e203cc00101c2 0x1e44a281e5037a 0x2624021814102aa 0x23d44c2804b036a))) (q (q (w 0x252c44a8e748097 0x29e326898880f3 0x494c03d404b8096 0xe5c08141418b4e) (w 0x241c49087908207 0x754084810282ab 0x23640aa81e9032e 0x24b41f383851232)) (q (w 0x40e5894f12e2 0x12a451a85290286 0x64c0c889228207 0x12a413a81030cf2) (w 0x276c28689708207 0x217c1f38a0b10f2 0x2e42e28a8910c2 0x255483881670382)))) (q (q (q (w 0x1be400081030266 0xb5c5fa8a350a52 0x18d44c2898d0952 0x10c3bb872119aa) (w 0x262402582750a52 0x289c2e0410392da 0x2e40788581106e 0x5a40b38ec70382)) (q (w 0x369c77241558a52 0x7a446e82c10706 0x2c07a8d6b02d6 0xb9c0aa81090262) (w 0x2fd425484cf0a52 0x4cc768871c81eb 0x24ca098c4cf0a52 0x153416b814b01ea))) (q (q (w 0x261409885290002 0x246420680c481eb 0xe0c5b78a8916b6 0x25541f3842503aa) (w 0x50c17389770bca 0x2b0454440c58952 0xf9c49981d50266 0x25fc062897712aa)) (q (w 0x425480e1128a 0x9d416b8bf5146a 0x193407a89850a52 0x12c4c480430206) (w 0x2512025c989027a 0x16f2062c6f91c96 0x21d44308a1d1942 0xb4c6c188431416)))))) (q (q (q (q (q (w 0x25dc4aa80d11cea 0xb743b688f51756 0x3d60bf89450cba 0x210c101882714f5) (w 0x3441f38e750ab6 0x12c06280f48207 0x1a9207ac0431312 0x80c33082490d8e)) (q (w 0x210c43a914b143a 0x252c03c863b07ce 0x2eac292896712d2 0x416e92090eda) (w 0x2cf449d40798cba 0x31407a80790ff6 0x12c32e804309f6 0x18ec08140799312))) (q (q (w 0x6ec47a897712aa 0x25143af865d05ba 0x19746cb86f902fe 0x12c4c4804300f2) (w 0x362c0038ed080f3 0x14842a684cf1afe 0x195c5d540078002 0x255401d898c818b)) (q (w 0x1934062817f01eb 0xee01d88e8818b 0x2554068818912ed 0x26340f286a702fe) (w 0x31632680c514fa 0x44778a7d0075 0xec77588ea8077 0x10c32e80c511ee)))) (q (q (q (w 0xee03c804b1312 0x43440087952311 0x39d41208b99108e 0x2ae406889770eb6) (w 0x24cc4aa81e505ce 0x4245628fa2818b 0x332c5cc820300b6 0x3444bb875b0ab6)) (q (w 0x18b44bf80c512aa 0xec8dc81e50002 0x10c4c4804b00f2 0xee47a89890c9a) (w 0x197448980f512fd 0x19340a586f90002 0x12c01d85291406 0x1e8a01dc0431312))) (q (q (w 0x1a741b3404380ba 0x8c4436862b04b6 0x12e2f4864f0e0a 0x264203cc7690201) (w 0x1eac53a89ad0a36 0xdfc84540c58f5a 0x34e4435885f0116 0x3140a88b330aa2)) (q (w 0x46406481e50b16 0x44ea045d1e3021e 0x1eac2e38f35135a 0x424c1c58b570c3e) (w 0x3160f28029022a 0x8c4199827d11f1 0x20207ac7050ca6 0x4ac5fa40818cb2))))) (q (q (q (q (w 0x40e3f0898c8203 0x44b1898512fe 0x17fc1688672821b 0x1dfc29a412b84a2) (w 0x218c41290590026 0x2b4c08f812510be 0xec4b140138b86 0x251c13a88f6823f)) (q (w 0x4c60a588f4824b 0x43c72e87810339 0x24da087d17f0232 0x1b8a08cc8e904ea) (w 0xd220a5c1f700ea 0x9d4326813105a6 0x26244b1817f128a 0x4a098c9850076))) (q (q (w 0x2c7c254863f0812 0x7542c684091c42 0x26244b1817f12da 0x4f44c281310076) (w 0x78c92e40139312 0x55637a81ba8263 0x47c0df840922e5 0x4c32e8c991266)) (q (w 0x262400984b91312 0x4c50a898c82d7 0x2c7a0b5c16b1312 0x6fc204864d0b1a) (w 0x24cc0b5811f1312 0x2624009865d1932 0x24cc225864c82ff 0x2dd44c4811f02d6)))) (q (q (q (w 0x4c4c4817f0d4e 0x346456490ba8313 0x217c8b383c1028a 0x422c0488623101e) (w 0x3343c3810900da 0x162c0f28d65017a 0x51663c8f3480db 0x1b47a28099164e)) (q (w 0x162c204808b018a 0xa4326897f03ca 0x1bec08f816b0002 0x5fc5ba89890312) (w 0x1b600986a71312 0x239a045c7411fad 0x22c3b689231eae 0x72c092840922e6))) (q (q (w 0xec03689630232 0x22e4c480130cba 0x26047ab88691259 0x3ea204cc00111de) (w 0x1b44b188f51eae 0x2624009865d0076 0x3d5c58f8934818b 0x26420480c511ee)) (q (w 0x2e944c480130cba 0xec03689630116 0x26240098a1512aa 0x23dc8b988e48117) (w 0x3dcc56c84090df6 0x4575865d11de 0x14ac009876b12c6 0x262401d806d12da))))))) (q (q (q (q (q (q (w 0x2bac47440998116 0x2624045896d0132 0x258c014806d0026 0x3b644b740138076) (w 0x1b65ce80128077 0x22e00991950359 0x1c4445385072191 0x1b404540998026)) (q (w 0x1c4445988010076 0x18c4009403b8026 0xee01d88f48117 0x22c4414806f071d) (w 0x1c4445987950c82 0x2bd480740c58026 0x21e445988010536 0x1c44457889b114e))) (q (q (w 0x31208cc0130c82 0x22cc3ca8ae121ce 0x190438888af1136 0x31608c84a90026) (w 0x4640628891071d 0x1b44c384a900de 0x22c441488b30f2a 0x1c44457889b0c82)) (q (w 0x99c7ff406d8026 0x1b4045896e80df 0x25fa01dc8f50076 0x44b4009406d8f76) (w 0x80c0518150818b 0x4663ca87b50612 0x4a025c04d0095 0x17c21d404d9362)))) (q (q (q (w 0x26340628984823f 0x15448f38efe818b 0xaec06680bd0fb6 0x20d41ff885506a6) (w 0x205c324838b168e 0x4960098e151166 0xb32062c0c512d9 0x38f446688e10ee6)) (q (w 0x23c438588e7165a 0x1c34458886711d6 0x239400988f700ce 0x23ac4d8803b018a) (w 0xee00980c511ee 0x125c12a8041023d 0x432408d80bd0646 0x24cc4b182e700a6))) (q (q (w 0x200425486490006 0x22c441488b30f6a 0x4c70a88af1136 0x490427f881e80a7) (w 0x544031810e80cf 0x1ed432480c90a8e 0x385445888671166 0x3ddc4bb40c58026)) (q (w 0x2b42b480390806 0x192458b83eb018a 0x20a4454899d0952 0x22bc44d88b110ce) (w 0xb4c11880131c2a 0x14c380897f12c6 0xec001802509ba 0x2b2029c9850026))))) (q (q (q (q (w 0x102420780c50ad2 0x12a441488a70c82 0x37f44588867162e 0x9426e89630026) (w 0x4c029803b0006 0x3c8a01dc985039e 0x432408d922517b2 0x6c2029c01305ce)) (q (w 0x2f45cf82930082 0x2004864811b2072 0x229c4d688b30f6a 0x25b2020c0131c2a) (w 0x3eac40d403b8076 0x23d2056c4090026 0x3b644c6403b8076 0x38544598801018b))) (q (q (w 0x1c0c2ca410f8026 0x176468a8932823f 0x4242248f8b0172 0x2fac8d28e530b4e) (w 0x91a0b5c51f0026 0xb6c92582371bca 0x24cc46e8be70462 0x2f5421d805b12fe)) (q (w 0x43c08f816b0806 0x385445888290c92 0x5fe267851f0026 0x24340c4c57709e5) (w 0x46640c9c0b90323 0x133c28f80131f16 0x492c03f82368333 0x8c40fd809f054a)))) (q (q (q (w 0x25fc49988dd0832 0x4245ac8ec10892 0x31408f816b0332 0x19240bf849b095a) (w 0x4c70a88b31002 0x263203fc4cf0a3e 0x1fe03f8945024a 0x39cc486857713a1)) (q (w 0x147c4bf89330386 0x1fc01d810f099e 0x22c4c6407f8076 0x1b6c16d81188117) (w 0x1d6c8df84e511ba 0x2554118804b01a2 0x22c4a2897f1266 0x38544548a0b1166))) (q (q (w 0x255a045c07f0026 0x3441ff409f824a 0x22c04f80130c92 0x70c074408b80fe) (w 0x24cc4aa804b0486 0x22a4087894512fe 0x22c0e680131c2a 0x116a025c96300fe)) (q (w 0x42c08880631666 0x1ed40648e9702a2 0x18c41c407f8f2a 0x1e543da815100be) (w 0x1fc011819300c7 0x49433c88a713b6 0x147c0098e151166 0x1afc185408b899e)))))) (q (q (q (q (q (w 0x132a04fc0132462 0x25dc46e857700f6 0x12b404f80c9121a 0x431473b806f0936) (w 0x267445987950c92 0x3854457889b1152 0x1ee28f86790026 0x184c215813f02a1)) (q (w 0x28e425286d10e4a 0x22cc3da86490d1e 0x385445389db10f2 0x18a062c6790026) (w 0x1fc4aa802301a2 0x229c4ed88b30116 0x4c09286791c2a 0x6f404f4063818a))) (q (q (w 0x1924031806f00f6 0x22bc44d88b30f2a 0x258c33c80131c2a 0x1852031c04b0076) (w 0xba403dc613247a 0x8e01183070db2 0x22943f2880906c1 0x127c25286d50e4a)) (q (w 0x8c12b868f1472 0x276c43c87950c92 0x200476c8679114e 0x8e0098e151166) (w 0x1fe28f84cf0321 0x1924011806f013d 0x22bc44d88b30f2a 0x8e33c80131c2a)))) (q (q (q (w 0x2e4068807f12a9 0x7340e189630046 0x2634025803b00c6 0x4c00189628047) (w 0x1ae44c640238046 0x18e36b85fa8097 0x4c011859f1319 0x1924020805280df)) (q (w 0x4c70a88b31002 0x1fe5ab89448083 0x1fa045cfc90025 0x1ed4045890d02a6) (w 0x4c3248e151166 0x1fe011806f0076 0x7c41e38285017d 0x2f5426d88dd09a2))) (q (q (w 0x245c20186990012 0x193c7bb8ebd1e92 0x20a432485e918b2 0x1bf42bb8e151162) (w 0x8c4009802500f2 0x215c13486b68013 0x10fc252866307ca 0x1e1c42c84411d46)) (q (w 0x17c2a8859d231e 0x4540e68c1f224e 0x2514004897713ea 0x16d4020893300f2) (w 0x22cc3da88171162 0x229c4d688a9133a 0x23c70a88af1136 0x2f406680b90c92))))) (q (q (q (q (w 0x25fc01280c9121a 0x1fc01d801309f6 0xff2004c06f0046 0x45e408a8c1f00c6) (w 0x20044538153128a 0x2400988b30f6a 0xec03f80c9121a 0x8c03786491c2a)) (q (w 0x3b6c6fe40098026 0xee14883f88047 0x2647a80091309 0x276c2f381af0241) (w 0x1060098e15114e 0xd4c0c381a70779 0x215401e80410f46 0xb9c55e83851e36))) (q (q (w 0x22cc40088171152 0x62a020c0131c2a 0xd52031c6d30e4a 0x168403384a50d56) (w 0x2572033c2bb0b32 0x1be0098969003e 0x4c46a801f11a5 0x24cc901801280f3)) (q (w 0x249c001893480ff 0x23e06c89628117 0x1fe03f809f8026 0x424284802d1619) (w 0x1ed40a88f8b00b6 0x229c4ed88b30f2a 0xb611880130e2a 0xd7405fcaa712d9)))) (q (q (q (w 0x4c03f800912fe 0xb40318a84818b 0x316062896280c7 0x23742c084b70995) (w 0x22cc3da8cd7005a 0x344428f80130e2a 0x41ec0e68577056e 0x147c2678945087a)) (q (w 0x4c38a88b3102e 0xb6004897f06ba 0x41ec0e6835900c5 0x1e0c46e82df1972) (w 0x251401a80d113b2 0x1a9c1ae802d12aa 0x1e543da88170012 0x276c4548a0b1166))) (q (q (w 0x16d40098715114e 0x258c03f80c512fe 0x416c009402d813e 0x200476c8932806b) (w 0x69400987111166 0xb401a80130c6a 0xd60d28932805b 0x24ca016c02d013d)) (q (w 0x229c4bf809910a2 0x2372031c0130e22 0x30c48681631316 0x3ea42b6807f85ba) (w 0x25fc329806312da 0x1c4445987b50012 0x24ca031c013005a 0x2662f48f4908c2)))))))) (q (q (q (q (w 0xde43738d41225d 0x14c81c846103ca 0x22cc40086530d4e 0x1bf438888a7135a) (w 0x14e009897f0d1a 0x14c4998bad00f9 0x1bf434680991976 0x200445389ad131a)) (q (w 0x25fc32987111166 0x1b9c31440538026 0x2ebc2248945039a 0x45143fb8b2102fa) (w 0x1a3404c805312da 0x26b4031898d0dfa 0x22cc45388171002 0x13ec4bf87110ca6))) (q (q (w 0x4c00486a7005a 0x251c0018938805b 0x19bc1ae896480a7 0xc4b740638ca6) (w 0xde41e4407d92b2 0x3162a88d388133 0x3a6009801f0ded 0x42c06480c51a8d)) (q (w 0x219c320800f121a 0x4c0168dfd1162 0x2a007c593039e 0x34540228cdb047a) (w 0x60c03881ef1e6a 0x24cc7ae8707001e 0x229c4ed800912c6 0x3b542ab81cf24ca)))) (w 0x3a426e8fc50936 0x22c443388011db2 0xb46fe88b30f6a 0x3e4b689450026))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,17114521721),(3,631424684080498639506322423956),(4,16107372597),(7,67705454280622077458685977),(9,983093),(10,386578881419803489127048415357296200286224),(12,1387146622072692741),(15,968390476238168117),(16,1261038134179864584),(17,4686017986905678192665),(18,17114497145),(19,1253428),(20,712789),(21,70126147101300737210228788),(22,83569729249305),(23,38085627934386445668065305),(26,1044962115263995958),(27,9445881489759759900832),(28,275402814836147663111431975637805144387789321331646496),(29,4259929638372728666083243486512535222018580500),(30,1396149973036736519),(31,968374536339898420),(32,38387564205355575357661237),(33,54500639996989122417567968629432311825),(37,9371490981630051803161),(38,69825498456117),(39,68625776815223275156389486424987459637),(40,117660697174068),(41,864760405808562240),(43,123703179010133),(44,55313042265356743398400087),(46,12101573076291801980935),(48,314473343821889584590173216793),(49,8892371081157080498262),(51,285876298435543744882348489752136434080675074595266578),(52,69521204589672050898428057),(54,15237834833441732673623),(55,8486511196778003087413),(57,8523395679382884524164),(60,8265096187313490665488),(61,7261375016351812576077789421486124),(62,1008875593884500054),(63,84633699717083601545109529),(64,8892362064610836152453),(65,7084369465206677241909),(66,7969961819876021739673),(67,69519986708195835284037719),(68,176478126514201),(69,819724409534857270),(70,53174799185879753336284698777907044358),(71,8456708182),(72,4685936918815461326880),(73,8892344071654615523481),(74,1148544911525994649),(75,1265581321661931575),(76,9445881516150925058111),(78,1157548813655220406),(79,8456421429),(80,31435465893739871569346565),(81,96768164659209),(82,25388807397082652425232390),(83,983136),(84,1697904891965546503),(86,8377269068684285231402574584127510),(87,127008962437172),(88,34155475169369098644086833),(89,1085494519158989007),(90,1085494519158644788),(95,123158188253305),(97,1085491218207924381),(99,9076766475295858810932),(103,47152571545446475060650016),(105,93089317490890625937285126),(106,141303419248704),(108,14429438073),(109,125906699345972),(110,71637304380335269904613428),(111,77078097884011394145861684),(112,126459138941033),(113,881516070466342188688567599108),(114,8302003224200124506261),(115,86321663205428),(117,117107988783156),(119,38387859353258005931417625),(121,9076838541687533265049),(122,1085494516071473302),(123,1040449725315604633),(124,86321663090740),(125,1085494518219202713),(126,117108525670452),(127,117107988668468),(128,100615582834825),(129,1143976434672083031),(130,16107118697),(131,1843320),(134,1144051210657644641),(139,7932924198398115086472),(145,1013428673683046545),(148,1022632167964316928860767035396),(149,594281345004146891881612345480),(150,2576145827361938038852809100886036),(151,1148524020133732487),(152,31435650338657112969887761),(155,118210252169351),(156,8892380076810255237173),(157,77380661375804228358357135),(158,2040033),(160,8449622218285310992597),(162,2576096302808305219029455037759513),(163,1396185707164614681),(164,136904567431383),(165,8302007727799080788113),(166,1148550411634270361),(170,140204444524737),(171,96725503009916526566760501),(172,1148541612990898329),(175,8486470648442398122121),(177,8892344059559316684945),(182,190087290032199336372671585734834399396080757278654608),(184,562200974789527107962677000163423376826421),(186,628946386039509089019940249653),(187,7748474770410060284051),(188,508960090045816887),(189,1121531563320606913),(192,36573843348931777044553736),(194,1144037465621504206),(196,8302007727800892760212),(198,11806335077677747380245),(202,544992186270933017),(203,972865490979594390),(205,31435871699565106763563015),(207,446471403013109606222046237047682249203730),(208,1044935730004959337),(209,106115556941876),(212,633902378027459203913343221913),(213,31435465893739874455027720),(217,42208039750730754218902029171422830802),(227,4464580475936643088413),(235,100617193644182),(243,66524816007193),(262,11611185204),(265,11074052148),(266,15369281588),(268,1753173),(269,1040432129505288244),(270,1026915284114505781),(282,74357498236005664011919492),(284,819721659614765081),(285,136905708413121),(302,4362502177),(311,1148544913942167735),(312,13134550210372348387373),(323,13909308955670774030361),(324,42207978933214922353553953089818779654),(328,115465624213968196416708655),(332,1153054008711544992),(334,107598567378292548068614221),(336,633902378396466153429483135184),(339,8560329707621518287023),(340,7047507517102942773384),(343,38387564200849227957854240),(344,8264866508684256870428),(348,9076816018191838306356),(357,9408924972660919164967),(359,8486475169635688046739),(361,10201341985),(364,1148550411634352305),(376,12282388532),(377,12550823988),(382,137999716352052),(391,103914923008052),(392,103366039732276),(394,97867541938228),(395,846774597487591476),(396,103365100077108),(398,1022571721747150195295640870967),(402,7647099842843056255253486848368665),(403,1950088878778253332),(406,104465886920854),(411,15090697706923012390937),(412,140200550858806),(414,1396149423549374486),(416,9445881489757880590388),(417,116558702321757),(418,77379554490085665704255641),(419,9076816011044274528403),(433,9408924972111030395086),(436,103915527053364),(440,118209782014004),(452,1022593786340566717746348089414),(461,5192925804921088642680633773293721),(462,140200686117036),(463,3320796782121629925382),(472,1144019321397625006),(474,126037453179559095659307060),(476,484618588364569441975596128627738789781529),(479,1013427027100229785),(486,1585421006972559385),(490,33851730937318614220554249),(492,1107991623890296884),(493,8486470664937018941593),(501,1585320400987480096),(504,13134824931601234567253),(505,812186592599971418775486529540),(506,1085493419378843841),(514,13577312604388730921039),(520,314466089639638480372145266710),(528,9076667379610039926836),(529,4686017990757257240601),(538,8560325178182897877156),(544,224306412503116),(546,9150598488138068787264),(559,1008927827197304988),(570,1842018978516606982),(571,1697926886628008001),(572,129757876101284),(573,419268753519518949203853868964687586263060),(577,824255499839086727),(580,9445746381770938777753),(581,9076843046387410673871),(582,123709353599129),(599,8855446079354524606568),(602,1026924629963341877),(604,141303956250688),(607,1148524020133732499),(612,7748194939520539385906407246585900),(620,103366039478324),(640,1540284404982276118),(647,1108018014988288175),(663,76773910713905063569907767),(664,124832438029156795909070902),(673,1697923584334684185),(676,544992733879001113),(680,218254735982601),(685,3800484193329771479060),(691,9076662876008936013876),(693,3431499767861163425820),(696,1121528813736173783),(703,314473344153962524005728968726),(705,8782597820843223771426556039430162),(715,106115557081140),(717,4686017987457581506613),(719,572023680713547829),(728,123160269340877),(742,959370085729984564),(743,136904768413720),(744,1026938370905677910),(745,1013427027099984005),(751,1013428127953821748),(752,9445818456958974992544),(766,8523368657784918974599),(769,9408969986661927780404),(772,1736791),(773,1753300),(787,70126147164364874680680500),(788,435603970127299843849701376510081590894624),(790,140204444623077),(806,2039904),(820,8620910540316525224013882622099503),(826,103363288014900),(830,108203030288100962167349295),(848,767590532135623275130986954805),(849,1144046262788145343),(856,314470926117851349312487301182),(857,959372834509135924),(860,4686017986907825692697),(878,51512290927688938728386912515430735925),(881,7969952807179208827016),(907,77380144799408472895103136),(917,162184005533772),(925,4381532826993512918885066319781941),(932,103366375276596),(933,100616321007668),(936,426008),(940,1153061708313116862),(941,15301517381),(944,34155475169369098644045873),(963,222652312633348),(967,3969995446639476106742808559564879400465448988),(968,34155733455306929922613268),(970,3547445),(971,7221379674950059629081201264328756),(976,31435871731111196889497625),(977,3763397025106856566790),(978,1148524020133707828),(985,3514649),(986,3547417),(988,3547421),(989,15238051037011849756759),(990,103366039601204),(991,3514655),(994,8486475169636157939865),(1000,3252519),(1001,7969961830873352577159),(1005,217707194990636),(1006,29319587432472646057697300),(1007,222105241501740),(1011,1261043633482833928),(1017,7084410009700300652596),(1018,2454332512987560175262018752946198),(1019,1148550411634614491),(1022,127554354995209),(1024,3547447),(1025,1031422181135917108),(1027,2250764014361342476316),(1035,3547457),(1036,3318085),(1037,544992186069606422),(1043,3481929),(1044,3514697),(1046,9113736533434378256436),(1049,4464580475937112850464),(1050,4686017987456105054240),(1051,85766269542453),(1058,1026939476591665204),(1061,106115556081692),(1062,959364588843016244),(1063,9408960974515474677812),(1067,217707664891948),(1075,3514721),(1076,8523538487),(1078,628947897750361596845895303334),(1079,1031422181739896884),(1082,3481957),(1083,125906363514932),(1084,3383655),(1086,1044961019443609733),(1087,117107988676660),(1088,135802303840308),(1089,1031424930250530868),(1095,9372053975568166846516),(1099,103364630306868),(1101,3481969),(1103,1044961021926613044),(1105,869295345074602036),(1109,117110606028852),(1114,4464580473187998277652),(1115,1148524020133584948),(1117,62642445466996748249463738898611150873),(1118,4464580475937247166496),(1120,572023677492101152),(1121,886449697400281292996817920007),(1123,11363577188362450542621),(1137,140754200477925),(1145,7969817686545802666135),(1148,9076843019995104592008),(1160,1022593786340566717746348089438),(1165,1697903792789823493),(1167,544982286102372374),(1210,999917878961823879),(1217,999917878961578119),(1225,9408947487359112798260),(1230,3416421),(1232,3800484196078684921894),(1233,1585336894333091869),(1238,3383639),(1241,3383607),(1242,1396185707164516377),(1247,933433086857085603257308643353),(1248,124826276857169123924754470),(1249,8154420200081172439093),(1253,1441187618577842201),(1257,1396149973036736534),(1258,1396163717401862197),(1259,127555161341989),(1261,3383679),(1262,11363464595622852960301),(1268,59152937982236026147248892085931458596),(1270,96718530149646271223537696),(1271,33854018585810625662386222),(1274,188022595969049),(1280,141295700869184),(1282,12101960395206544760840),(1283,1396163717200535605),(1285,3416405),(1287,2629753),(1289,72542301369822399038914584),(1290,17114800369),(1292,132506655170733),(1294,1603340847884836949),(1295,7896161326732369723446),(1296,90169886793780),(1298,90170222338100),(1302,9076843046387409870887),(1303,544971293200875552),(1304,38386973832963681350451225),(1307,279807698175894996663237214240),(1308,1720444884832100399),(1309,12953534641),(1311,9408879926766491590809),(1314,138001326964788),(1315,633902378359595161836838142124),(1317,136904567349461),(1321,1121518367436087502),(1322,7121168376110976245781),(1325,4686017987456105095197),(1326,55313042265361691200700503),(1329,1044961022799544372),(1331,1085495066498482312),(1337,860291444220592181),(1340,1085493419445878836),(1347,140200551833772),(1349,725165861937872960),(1353,968374537145335961),(1356,972894627769270405),(1357,74357424381469331945603206),(1358,140204444418241),(1360,72846562326919316090921136),(1362,945856316234855744563084771390),(1365,544988887400505409),(1366,8377170021391626157596037717229671),(1367,7932924201696649879686),(1369,100615582834820),(1370,6247536801309224674467570570928178),(1374,11437553318590417354790),(1375,8523364136589280223366),(1381,36573843430028460000026684),(1382,74357498046830842310082724),(1386,38387195238940657437827097),(1389,8855482116403384385732),(1392,1387141674270367780),(1395,487343506729503988438316275665339182317636),(1400,11806488200064608370720),(1401,8377209640306520402260713070321689),(1403,1396149973036736550),(1410,11437553318590417379366),(1424,9408924972660719100111),(1427,29319919505397767626555414),(1431,1531279404817883218),(1436,9445818460804647608401),(1441,999917329071923353),(1443,4686017987456105152544),(1452,9076811514592278274198),(1455,12101573076292473503812),(1465,141304358969456),(1466,141303955308656),(1475,12138101729434332725256),(1477,15237582613718174720022),(1482,864776896871931929),(1486,572023679639543833),(1487,1396146124611698710),(1488,972894631594008597),(1489,31435023104301719850500104),(1492,117112149426308),(1493,136904768676053),(1495,74357719601440902302318798),(1500,9224480046622218576019),(1503,1121531562716569753),(1505,972895731307806868),(1507,1860056472005304385),(1509,1540300898461999129),(1511,124825649627337670324174870),(1519,139650863194285),(1527,968374535333134468),(1530,10268852361),(1533,257515709270439689015296950280),(1534,1107994922022486151),(1552,1153027619224346784),(1555,4464580491881843572791),(1557,1585320401457225760),(1562,881479806750249125659288428580),(1565,9076843046387410083975),(1570,12101573076290526912520),(1579,13208364209916567281702),(1580,127008962683013),(1590,9076770979995400216723),(1593,13208413748962578186278),(1606,123160135065756),(1609,12214525975),(1612,140754200363191),(1617,1396163717603188789),(1618,36574175475913290428973073),(1622,1144039658134380649),(1623,1026920778719633462),(1624,131956697145449),(1628,1441221704109490201),(1629,15301812329),(1631,12987016787981905698841),(1633,3136320334185749331972),(1634,12544240884268098887705),(1636,3579051200253008257049),(1640,9076766473646993752159),(1642,140754200223957),(1645,1720444883154198590),(1650,14094708658023879335961),(1652,4685909893919564873760),(1654,1396149973036507155),(1656,12987079838376621506589),(1658,1261054627055607827),(1659,38386973864499874327928857),(1662,29319587351400703724855321),(1663,1720444884026662967),(1664,1823973793681547270),(1666,14094708658021262041135),(1670,13023973324872827199510),(1674,118209782145156),(1676,1720444882952527919),(1677,7969961822626344386713),(1678,4132561616003654074417),(1679,4132561606655657517102),(1683,544994935452770340),(1695,1720444882952659003),(1696,141295700803648),(1704,12101532540045589946385),(1710,544992734885740552),(1713,13134824933800324931652),(1715,886461786031288140784654999584),(1717,67707889651730002742575252),(1727,8412688192243149996164),(1729,17046446175),(1731,609133602681357536392912240786),(1732,1477288986652753928),(1759,1396151622304153625),(1765,108210962388052657274740804),(1769,1107989974220161199),(1771,881501563393400308432514744324),(1774,4464566982732698845216),(1782,4464621025928092852249),(1787,100616454529047),(1790,25233924199),(1792,12101609103439419719688),(1802,25233924209),(1803,544997683829129248),(1809,8486470664936548933766),(1812,3468280650073100206105),(1822,572023680713629725),(1828,1085497268072390820),(1833,9076770979996407218326),(1840,272378244514564324466885181462),(1844,9408965514402811355326),(1847,1035933475532513344),(1849,8523368657785120546951),(1851,911231467998003576728762228781),(1852,12617964804669589348377),(1855,4464404830053214715926),(1865,4464580470437675474964),(1868,10330613566177009647636),(1870,12544222866020157857817),(1880,9445881521099398504670),(1883,544953148775776276),(1888,9076770979996205965462),(1890,34156250045217882449068076),(1894,8449622214436684669076),(1902,7969961814378463568007),(1904,9076798002144061571207),(1907,9187478466036428349572),(1913,3763342978061292322820),(1916,1126035161941164083),(1922,1441187618913443865),(1923,4464580488032076357682),(1924,544983388030165045),(1928,140204444549313),(1930,7969714099905612644361),(1931,11806488200064943972400),(1934,11437553318590417379350),(1936,131957301805245),(1938,1603343596529541197),(1939,140754200436952),(1944,11806353092076257116189),(1954,436896997912608790),(1955,13208620915095327490118),(1957,1148524020133838998),(1961,7969961814377993674887),(1962,139653010940109),(1965,8302025743848535490655),(1966,9664471121),(1969,86321931657350),(1972,1040435979809603750),(1979,127008962560183),(1982,131956831363177),(1988,572023678968537113),(1989,4464580457792821968916),(1996,13134550210374361849892),(2000,1441187619047645213),(2002,1071983720075411639),(2004,12214853719),(2009,9445746381771072995481),(2010,140204444549345),(2011,13208413752811003355174),(2029,1540287703248216083),(2031,123705863905344),(2033,277313379838514083846355468292),(2045,1540287703248683030),(2049,609123930057148818479163097175),(2050,8301994206003069091976),(2054,933484170281939972124926468121),(2059,10330469431197724491796),(2073,126459139006569),(2074,11363577191111095369757),(2075,1144040757646008425),(2079,130857387729079),(2080,117661570228361),(2089,9408965514403885097150),(2093,15436030057),(2095,574473998380517170498087870489),(2096,15237433991081509568537),(2100,14094852786408309579841),(2101,7896134314484615553175),(2104,7969961814378463568008),(2106,4686017987456105054233),(2108,13909236883231651323929),(2109,1441221704109391897),(2113,17282053276058650089243089997308100633),(2114,968378385771577497),(2117,15237582618667923464254),(2122,74357129229051205103435926),(2133,7969952812676565639318),(2134,34156176249234388490338350),(2136,1531279404348096532),(2143,1720444884026400827),(2151,1441256888481579040),(2152,1477237858758156356),(2153,4686017987457581588535),(2156,4464580488032076357685),(2175,123709890871453),(2177,14093884496544365289527),(2179,6752310062980900307046),(2182,1022627029881942045809036345388),(2185,9076667379610442629270),(2206,1031444175731146949),(2208,869283249036984348),(2210,141304358772848),(2225,886453928013460644046087569431),(2226,117108257235078),(2227,1819489987679658030),(2229,1040437629076996246),(2230,1026926276277772352),(2237,591802740230241978953385951254),(2243,7969817682696907849860),(2250,1144046255204147305),(2255,1540353675020132434),(2259,609136020865042665324292497545),(2278,1261025489527685125),(2280,1148550411634647175),(2284,999917878962077875),(2293,1540282205959020614),(2298,126457864577158),(2300,6652887870241228230243547026407468),(2301,1720444884026351671),(2307,27649843313),(2312,1148554808607285441),(2315,9408911456361728368806),(2322,4464580470437675474951),(2323,1396220891536728086),(2332,972894628239057046),(2341,118209782268051),(2344,83023128215684),(2347,123710025162956),(2353,1121518367771648213),(2354,193520556695584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722803 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ca011c0230025 0x24011804580fe 0xb46fe88b30f6a 0x23c4a2800f0026) (w 0xec83a400f8026 0x276c43c8641039a 0x3c0098dfd114e 0x230c1f94023805a)) (q (w 0x20643c38551081a 0x1ed432087df0fb6 0x20a445388791166 0x28ba01dcdfd1162) (w 0x190401d82910732 0x37f445389db10f2 0x73465c83530026 0x4c6fe88b3102e))) (q (q (w 0xee05e80cd01a2 0x205c01d83591971 0x8c0098dfd1166 0x3e04f802d001e) (w 0x8e4b680451289 0x37f445389ad1795 0x654009403b8026 0x8c806804a808b)) (q (w 0x22cc3da86a71a82 0xbc00986411bfa 0xec00986a7008a 0x260168009001e) (w 0x22d4459826d064d 0x3c5a007c0130e1e 0x23d2011c35913ba 0xbe488940098012)))) (q (q (q (w 0x1d62016c707026a 0x185c33b86d7233e 0xc1a017c40918ae 0x256a01dc2e906ae) (w 0x261a022c9790006 0x2a92025c95f0006 0x2c1436e821f0b02 0x276c4598801070a)) (q (w 0x296c0094071914e 0x243c001890080ff 0x3160128956817b 0x1742064c2dd1541) (w 0x240098cb101f6 0x3460099033019b 0x12444af906b01e9 0x1c1481f8f7701e6))) (q (q (w 0x3444bf80e98012 0x4a068c0130c92 0x29cc244410b9976 0xb743b8848d1f66) (w 0xa84758410f8012 0x2c76683468223 0x133c13085fd22ca 0x2cc2938c591432)) (q (w 0x45638185e90a1e 0x1dc47d983b10911 0x168c0a0411985ba 0x3d6a039cc5900e6) (w 0x19dc224873f0966 0x18ac5ac81ed21fe 0x40d410f8109121a 0x1e544ed8b051e3a))))) (q (q (q (q (w 0x1c4445988a71002 0x24cc4aa838505ce 0x45408c8945011e 0xc2f480b30a1e) (w 0x2429387030026 0x18ac33b91fa822b 0x2c1401e821f0512 0x4544c241198046)) (q (w 0x18d44b1896d022b 0x19244bf810b01a2 0x12d41cd40d18026 0xb743b885d30912) (w 0x45940c48082823f 0x2429384cf0bfa 0x24ca041c0130766 0x3c52090c00901f6))) (q (q (w 0x243470081ed1ec6 0x106403f897712aa 0x3c7403881090806 0x194c29380830242) (w 0x22c441488b31002 0x4c00480fb0e1e 0x1c600980d1011e 0x4c001809302e9)) (q (w 0x1c44a2800901f6 0x3b7455f907080e3 0x258c03889848107 0x65a038c96d12fe) (w 0x872049c00911e6 0x75c0b0824701da 0xbdc17c83ad17ea 0x24196833317be)))) (q (q (q (w 0x346c0b6832c81f7 0x4cc92581231526 0x149c00980030462 0xecc49981218012) (w 0x258c4bf80710d4e 0x4940688040824b 0x7e4041412580e2 0x20e00485270242)) (q (w 0x3946368a0512a9 0x5a40b2805b17ea 0x25dc1cb89d30212 0x20a4499894503f2) (w 0x1c3c45988b11002 0x494009852701a2 0x258c04180090e06 0x23c4bf80710d4e))) (q (q (w 0xd6c15840e58026 0x148c65288bd00f2 0x2ad408b81670382 0xde43518fa50832) (w 0xcb417286ef17ea 0x4cc07b8a932496 0xc35380090462 0x4c38688b30f2a)) (q (w 0x1e4020892880f3 0x1f44b4896300e2 0x106068801301ca 0x91c20c820f0015) (w 0x1a8c5fa82d11f4a 0x4214925916b0dde 0x8c409980f71526 0x1e600480130006)))))) (q (q (q (q (q (w 0x45946bf86a11531 0x2429184cf0fa6 0x1e8c3698a3881ef 0x2bdc007803b2162) (w 0x45042978a55007a 0x22cc3ca88010012 0x229c4ed88a91416 0x47e2090c0130e1a)) (q (w 0x3c9426284c91472 0x3c01d90b10da6 0x282c459879501ae 0x229c4ed88a9133a) (w 0x4c38688b11052 0x3344264403b87ce 0x10642608f25098a 0x2e47b1800f2162))) (q (q (w 0x267450587030012 0x1c3445389db1152 0x311446a400f8026 0x58206bc05b00ea) (w 0x22007c009001e 0x3c48141258d42 0x35c09281210076 0x24a407b894b07ce)) (q (w 0x20a4020893b00f2 0x1c3445988b11002 0x39403e896912ce 0x1c435389630006) (w 0x3e06880090026 0xee25885ab0221 0x25fc32780e90229 0x24ca020c00f12c6)))) (q (q (q (w 0xe1408c40718106 0x20043ca89db00e2 0x1c3c45988a7102e 0x1c0c32780130006) (w 0x21400440718bd2 0x258c0388944810b 0x34400780410d4e 0xf41448af680e3)) (q (w 0x231c1cb835706be 0x1c40fc8085121a 0x22cc400879512aa 0x17a403989330e1e) (w 0x34432787030106 0xc02086a7001e 0x4c00489630a4e 0x25b4009808f12fe))) (q (q (w 0x2455980f4801f 0x194c01a80128083 0x24cc83480f4806b 0x1c3c45389ad13b6) (w 0x4c0078009006a 0xefc4a24035930a 0x1ce004896d00e3 0x25b4039811f1245)) (q (w 0x2502039c0090e6a 0x25b4039892f077e 0x40453340738012 0x1114329823101ea) (w 0xd40398951143e 0x25b402b84fb0e16 0xd6009800f0012 0x22039c869001d))))) (q (q (q (q (w 0x1cc01a4083823e 0x1ce304800e806b 0xd4007859f0025 0x4c0a68cac806b) (w 0x3460098caf0012 0x35e004814d1319 0x1c5c15081c10c51 0x1a3459084490966)) (q (w 0x24d43fb87650dfa 0x1c3c459881701ae 0x314296865301a2 0x4a068c0130012) (w 0x3444c240e59962 0xb9c0858f0681a3 0x25b402b803501a2 0x2432068c013001e))) (q (q (w 0x237416081c7091a 0x314296814b01ca 0x1a9c009800900ae 0x4c3538cb081d3) (w 0x3c441b88b481eb 0x3de00480130172 0x24cc17380f51e0d 0x4c01a80d101d2)) (q (w 0x6a2068c00f12da 0x34403840e98ed2 0xd40098057018a 0x24cc004800f12da) (w 0x45b40748cac80e3 0x251a07ac0090026 0x2644ea40838106 0x1bf43468b21175e)))) (q (q (q (w 0x22cc40080830eca 0x13ec32980f50e1e 0x4c18d8057018a 0x7e401b84888107) (w 0x17446b40378ed2 0x3045cf83931de6 0x2004482812713aa 0x1c3c45888291166)) (q (w 0xe4c021405d8026 0x23744e98b9f140e 0x1d402e82050212 0x2e400b900502ca) (w 0xdc1a888b515c2 0x26144a281f902b2 0x20043ca8829131a 0x39438788b31162))) (q (q (w 0x14b406880710106 0x25b402b8035018a 0xd6009800f0012 0x3c7d48c590081) (w 0xa9c1274037806a 0x3ddc43684912082 0x193c3828231207e 0x167c4c240418bd2)) (q (w 0xde0078013006e 0xee3b2803b06c5 0x35c01d8f091269 0x102021c0130c9e) (w 0x10c499804184de 0x13ec01a896d006e 0x41486c4057801e 0xd4009804300ae))))))) (q (q (q (q (q (q (w 0x10e01b800f12da 0x286401d810f128d 0x48e400440578c9e 0x8cc02a862e80bb) (w 0x1c67ef800880ab 0x459402a86fd1319 0x16ac245834480ab 0x12b46ae40838dfa)) (q (w 0x20c8ca898711be 0x134c279856f0892 0x16c5fa807507c2 0x154766900515b6) (w 0x1c44a2805d013a 0xdc02180570082 0x244b684fb0a5a 0x17a43278013001e))) (q (q (w 0xd64bf8073006a 0xde0998abf02cd 0xd6c7d080b11065 0x17142c380390ad6) (w 0x1140ea92650b86 0x12c25482310e0a 0x22cc40b84dd01ae 0x219c41488a9133a)) (q (w 0x1c54457889b1162 0x459401b40398026 0xe2021c5231ce6 0x4c026808b019a) (w 0x1c1407980408073 0x24009808b01ae 0x181c01a8039009a 0x163470b89848073)))) (q (q (q (w 0xd449980d703aa 0x10600980390c0e 0x1042c587bb1265 0x181c01a8711114e) (w 0xd201cc0130072 0x22cc40b880102ae 0x4c01c86070e22 0xc1405283068073)) (q (w 0x212020c0090286 0x240f589630a46 0xc1c00b8128808b 0x200445382e7060a) (w 0xd438888b30f2a 0x229a00bc0130c0e 0x22cc3ca880102e2 0xd438888b11052))) (q (q (w 0x324c913404b8026 0x26146a082d907ae 0xc6c00b83510096 0x181c38888b31002) (w 0xe44a2898d0026 0x28fc4a24017813e 0x2427d898d1266 0x2592025c0170072)) (q (w 0x14c04a806300f2 0x4c00b804b0116 0x21a400bc0390012 0x1c3431a81a08097) (w 0x24cc3dd8231114e 0x181c01a858b0096 0x212025c013002e 0x219c4d1405583d6))))) (q (q (q (q (w 0x13cc38885571162 0x18e01c894480af 0x18c02580451219 0x1c60258962808b) (w 0x158c932829713dd 0x268c0e48af719b6 0x276c433839719fe 0x22cc45388b11002)) (q (w 0x1a9c00980350e22 0x1ce3038017008a 0xd40228e3d002d 0x12c4af80130c0e) (w 0x15c009407380e6 0x148c26787d322ca 0x5c303803500e6 0x5e022800900c6))) (q (q (w 0x10e49c80431245 0x1f4c8b280371265 0x5c02180710a46 0x5e00480390096) (w 0x181c01a801f0c16 0x251200bc013002e 0x1c4445988011946 0x5c4bf40378026)) (q (w 0x4c2c68c268073 0x5c01c905b0812 0x3a481b40398026 0x5c00480131efa) (w 0x274c1bc80ac8087 0x22cc4538801131a 0x42404e80430e1e 0x25b40fc852d00ba)))) (q (q (q (w 0x2401b8039006a 0xd64b180130636 0x24371810100b9 0x47ac1f5872a806f) (w 0x2aac0ea85311856 0x229c4d684090b1a 0x4c38688b110ce 0x1f448b180ac8073)) (q (w 0xde436b8857228a 0x3e8456582bd0582 0x7b44868837038e 0x14b40a5803711ba) (w 0x205c43c803912da 0x102438688b3114e 0x25fc4998945131a 0xd400b800920b6))) (q (q (w 0x87c01740378026 0x229c43c89ad1e96 0x1d9c1d080130e1a 0x19dc7a39216805f) (w 0x3fec5e785810dae 0x21e44d684091036 0xe6009870d114e 0x5840fa802f095d)) (q (w 0xe48b28bf50212 0xefc0978339097e 0x416c4bf8933131a 0xecc0098035002e) (w 0xbe4b18009006e 0x5c82d859b1265 0xba01ac013005e 0x1c3c453897f178e)))))) (q (q (q (q (q (w 0x2514009801720b6 0xefc02c896c806f 0xd44bf905b006e 0xbc00980170012) (w 0x364017c60b12c6 0x11dc4a240358026 0xde01a80130e1e 0x10407b89c309e5)) (q (w 0xe1403f8f1d007a 0x22cc3ca880105ce 0x148c26e80130e1e 0x24cc01784cf0012) (w 0xde01a8037128a 0x4c01b801f005d 0x1b4c30891028073 0x6400884e50872))) (q (q (w 0x468b383030f0e 0x23041dd81d11fc5 0x149c02780111236 0x244aa896d0b06) (w 0x22c441488a91416 0x1e5440b802313b6 0x3c1738669160a 0x22bc453887909f6)) (q (w 0x3c7408e8385007a 0xbc38788b31002 0x24cc01c80370026 0xbc27d808f128a) (w 0x190400740118026 0xbc27d804d0033 0x5c73780130022 0x4481b80110026)))) (q (q (q (w 0x4c0178003002e 0x2dc2a78d6a8023 0x2a6c00586e509e6 0xc840848a992156) (w 0x16d41738017072e 0x148c3e99165099e 0x24009802f003e 0x4438788b31002)) (q (w 0x15400440238026 0x416c0114037805e 0x8e01a80170026 0x34c16e865913ad) (w 0x45940fc896b1afe 0x133c3e98a9900ba 0xa6201ac009005e 0x25b44c281f901aa))) (q (q (w 0x231c1a880398766 0x87c084803512aa 0x1cec57b8321007a 0x21e43348795072e) (w 0x13ec00782e7114e 0x1c3c45788b31002 0xbc01b890d0026 0x149c4b640358012)) (q (w 0x19040178009006a 0xbc27d8013001e 0xbc27d8023011e 0x4649980110026) (w 0x80416485f90905 0x13c407883ad0802 0x461c47c82f71eaa 0x57c1178bfd030a))))) (q (q (q (q (w 0x2d0c7298a991d82 0x133c02e8e2307b6 0x5c2da801f0a46 0x4cc38380130006) (w 0x8e01780090022 0x91c47c8bdf0271 0x8bc09b896b006b 0x3b47b18ca5056e)) (q (w 0x59c41a838b11aa 0x57c54581ed03d2 0x5c00180930382 0x4409987070026) (w 0xde011802f0012 0x8bc47c865901f5 0x4c00181171ec6 0x2400881330e0e))) (q (q (w 0xd409b403d805e 0x4c0018005045e 0x2400881330e0e 0x8a41d64005805e) (w 0x135c92581770662 0x259a01ac70705f2 0x106040824707e2 0x38a021c65910f9)) (q (w 0x17947cc8c730606 0x10410f804312ce 0x1401a800b001a 0x56c41a88bd056e) (w 0x44099803d0382 0x148c4a584fb001e 0x24293893b0716 0x22a44ce8a0b0046)))) (q (q (q (w 0xdc38688a710f2 0x16009802f0006 0xc5fa815d0069 0x2400881330026) (w 0x87c84a400d805e 0x24444e084030b02 0x34002896b0712 0x1c3449d88a70716)) (q (w 0x1c1c00980370a4e 0x3c00480110266 0x1601784fb0046 0x4c49d8a5b1205) (w 0x233c0e880ce801b 0x48c009838b00fe 0x24008802f0266 0x5c8d38bf4806b))) (q (q (w 0x2400881330e0e 0xd44a24037805e 0x149c0118005001a 0xbc0048005001a) (w 0x2e423d40058046 0x1c1c83881670382 0xbc00480110266 0x7b4049400d8026)) (q (w 0x4c011807d0a4e 0x4401784fb0012 0x255c291800c806b 0xb9417c903517ea) (w 0x22cc3ca80110012 0x4c01780030e1e 0x149c091400d86b6 0x3cc40ee807d11be)))))))) (q (q (q (q (q (q (q (w 0x341988379117a 0x205c01a80bd06b6 0x14029870f1166 0x1c1c009800309f6) (w 0xbc00480110266 0x4c0118018800b 0x16002802f09f6 0x4c006c069003d)) (q (w 0x4401780170012 0xf1401c4019800a 0x2400b87c520e2 0x8e0028011005e) (w 0x3d4c5fa82cf155d 0x1c344538aad0046 0x5c27d8019001e 0x2400881330026))) (q (q (w 0xdc838400f805e 0x44017800903f2 0x344b74019800a 0x5c0048019001e) (w 0x44009802f0006 0x7c4b6400d800a 0x3400485230a4e 0x1a2006c013005e)) (q (w 0x1904037400f8a46 0x5c0048013001e 0x14008802f09f6 0x149c00c4005801a) (w 0x16004802f000a 0x18446c44009804e 0x2af453c83d523f6 0xb943778d05100e)))) (q (q (q (w 0xc5c57889ed19da 0x205c40089db1052 0x22cc45388b106a2 0x19046fe8061117a) (w 0x1a9c00488f503ca 0x1410a808f070a 0x3e00282b8801b 0x143c53c913d04c2)) (q (w 0x1c0c2f480b50166 0x3f44864011800a 0x416c4bf8061001a 0x258c00488f50022) (w 0x31a006c005011e 0x34009c9330e0e 0x3600289630766 0x3408280ef0025))) (q (q (w 0x23d41d98963011e 0x1042006c0050012 0x46c51883850fea 0x21c499401783ca) (w 0x24cc057897f002e 0x3400488f5002e 0x14040cf4017800a 0x26b418e88291fb6)) (q (w 0x41e445388b10702 0x3d1432084091bfa 0x37a00cc1e50236 0x474437e8c591752) (w 0x23d400c897f000a 0x5c4c6800d0012 0xa1c6fe40198d4e 0x7e49980af12fe))))) (q (q (q (q (w 0x3400488f50032 0x403438a4019800a 0x5c4c6863d0047 0x1c2c00c8779130a) (w 0x23d400685b50766 0x3745d040178012 0x4147908ded1f16 0x11e453184670a72)) (q (w 0x5c4bf85e90c9e 0x7942da870b042a 0x46c00c898509f6 0x1400488f5001a) (w 0x2447a800d003e 0x22ec38a400d800a 0x416a00bc38503b2 0x4a008c1050022))) (q (q (w 0x177c4868011002e 0x2447a8963011e 0x14006896d0766 0x1ae482f897e8027) (w 0x23d400983850cb2 0x18f42bf40178012 0x193c57992068033 0x5c4c2801912fe)) (q (w 0x2447a80130236 0x25fc82d8022802f 0x25b432c87650076 0x2447a8013001a) (w 0x1522006c017131a 0x30ec12540138c7a 0x9e42e686270466 0x298c23386731e42)))) (q (q (q (w 0x17a432784790dfa 0x344c2801312fe 0x23d410a8017131a 0x37da006c0050012) (w 0x21fc1de8f8b045e 0x36c43b83510172 0x1c54459881704ba 0x3449980af20b6)) (q (w 0x36002800911ea 0x12443f8a210015 0xb7444f824904a2 0x4e00282150cb2) (w 0x23d400bc6790845 0x26144b18011011e 0x2400689450026 0x4ac45582348023))) (q (q (w 0x316453184671e42 0x1c0c2f4864f08f2 0x36a00cc005042a 0x44499870707b2) (w 0x2514009801912fe 0x460028963001a 0x251400884fb00a1 0x28a006c005001a)) (q (w 0x292c4c440118456 0x63465f4019801a 0x1ecc433880f202e 0xe0c6df87ff1366) (w 0x344c4401f8226 0x2b34117887e801b 0x1bec17880db10ee 0x8e002865b042a)))))) (q (q (q (q (q (w 0x10243d087fd1745 0x18b44c284a90c7e 0x25fc0f28ad5131a 0x196c10a864d0002) (w 0x2612013c0050236 0x251400981550206 0x258c0118933004e 0x193400488f50032)) (q (w 0x36006800112fe 0x220412382c70b2d 0x14770898312ea 0x6602d80208027) (w 0x26fa010c0050d65 0x1c4426e81cd0706 0x9e00287508047 0x2552017c00d0c15))) (q (q (w 0x2e740134035801a 0xe6012898c806f 0xee4998037001a 0x68c015c02b0631) (w 0x1432c8215001a 0xee01d8988807b 0xf32020c1cf055d 0x44c6868b8b0f56)) (q (w 0x2dd4021c3851b06 0x258c37c8a1511c6 0x5ec4a280350052 0xd401489630df2) (w 0xec01389330cae 0x340154045930a 0x1410a865b000a 0x140f783408057)))) (q (q (q (w 0x16d439a87768097 0x224782404d8d4e 0xec013802b06a2 0x1dda027c933006a) (w 0x4b2029c0050346 0x212c06581db0c7e 0x1341a180050cf2 0x1a9c2da873500a6)) (q (w 0x20b4471802b006a 0x14006865b042a 0x20b4471870b1402 0x14006865b042a) (w 0x114027800112fe 0xc4201dc0270076 0x1418a4045800a 0x13e00287bc809b))) (q (q (w 0x3f2029c0050631 0x140754055800a 0x16600280fe80af 0xbca02ec00505e1) (w 0x141874061800a 0x1a6002874880c7 0x1d2a037c00506d1 0x142cb4071800a)) (q (w 0x1d600287a480e7 0x1fca03cc0050ce9 0x14401407d800a 0x206002879680ff) (w 0x2112041c0050c05 0x144034085800a 0x22e002884c810f 0x21ba049c00509b1))))) (q (q (q (q (w 0x144414095800a 0x276002888e8133 0x225a04fc0051059 0x1445140a3800a) (w 0x2b600288aa814b 0x159a058c005116d 0x146eb40b5800a 0x2be00280ae816f)) (q (w 0xfa05ec0050841 0x1417e403f800a 0x14600280508183 0x39a063c00510fd) (w 0x141da40cd800a 0x34600281a2819f 0x264a069c00501f1 0x1410a40d7800a))) (q (q (w 0x3760028a1281b3 0x86a06fc0051489 0x1410940e3800a 0x39e002825c81cb) (w 0xee2074c0050419 0x1451240eb800a 0x36e00280da81db 0x213a077c00510ed)) (q (w 0x141b840f1800a 0x1600283d881e7 0x3432d809f177d 0xec4b640f581b2) (w 0x1c9429e873c81ef 0x3ee0f3802681f3 0x3f607b85711312 0x984335800f0891)))) (q (q (q (w 0x2cc381850f1c92 0x3644be85e91432 0x2ce069800a801f 0x922069c0fd005d) (w 0xb740648435055a 0x94400c890c8193 0x3644a282dd007a 0x1c4445987b50cb2)) (q (w 0x1fa00cc0d3004e 0x1dc2ea91d9003a 0x12461084b723ea 0x94421a92570192) (w 0xb741fa86070492 0x644a1800f0ee2 0x9c0a180d90cb2 0xbc07b857101a6))) (q (q (w 0x13a007c933130a 0x3df400b401981a2 0x25fc013800f0d4e 0x5e07b81491312) (w 0x20042118a2d1369 0x9c3248e151166 0x17a4327800f0e06 0x3dc0a48989002e)) (q (w 0x3144a9400f805e 0x29c007808e802f 0x3c00b80290076 0x3d447b4017801a) (w 0x196c01d896d1f6a 0x205c7828946803b 0xd4447188530ede 0x130c015809f1ff6))))))) (q (q (q (q (q (q (w 0x25944ab89810236 0x7407b81491f6a 0x36400b80010cb6 0x3e499800f001a) (w 0x42440b90cf0661 0x1743888eb71166 0x3bc05c80db06a2 0x33da00bc00f01ce)) (q (w 0x25b44868d830716 0x2dcc5ba822900de 0x52432d8c99159a 0x17438380171312) (w 0x9c00780db01b2 0x76006860b006a 0x36404c80ed0015 0x334005402b801e))) (q (q (w 0x3c077805d012a 0xf600289448077 0x7600e800f01b6 0x3400e87070c15) (w 0x2d1c47b401d801e 0x34012801701ba 0x7435380db06a2 0x3cc015870701ce)) (q (w 0x101200bc989001e 0xf841cf86050cc2 0x63c74e817302de 0x21943dc8a0b1136) (w 0x32fc0cd886b10c2 0x24342b084a90c7e 0x2bc2e7864d12fe 0x39c07780b906a2)))) (q (q (q (w 0x36401a80f30076 0x3c00b865b01b6 0xf200bc02f003a 0x5c00780db0e0e) (w 0x2622006c00d0c16 0x2a007c933173a 0x13200bc0ad0126 0x2d200ec05901ca)) (q (w 0x7468a800b00ae 0xae383805d01e6 0x99c69f8d19010d 0xd605f8988805f) (w 0xee16880e9048d 0x5a01ec0e500a5 0x17438380f3000a 0xf2007c00f002f))) (q (q (w 0x9a01ec00b00b2 0x3e4aa8035001e 0x3a4072802d0015 0x15400c402d81e6) (w 0xf6056803c8033 0x2ca007c00f12d9 0xb40298049819a 0xb6068893301e6)) (q (w 0x73c2c98ddd12ed 0x9c26e802d0686 0xd40078037001a 0x3e4c4896312da) (w 0x2512016c63b15cd 0x2eac39a89550086 0xde00780270cba 0x1c404e80e517dd))))) (q (q (q (q (w 0x10e37c80f30092 0x3c02180371265 0xb201bc9630e6a 0x209c43a886119e2) (w 0x210c50584a310f2 0x32c74e87dd107e 0x25dc4bf890d172a 0x9c4aa84b90eb6)) (q (w 0x1c6c00686a70002 0x3c32e86f91756 0x8bc063402d806e 0xb60168962806f) (w 0x11043b08097066d 0x33a40488663146e 0x7941c286b10cf2 0x25544bb897f130a))) (q (q (w 0x40068027128a 0x335438d86351266 0x258c39a86f90086 0x2614065879080af) (w 0x9c4aa875b121a 0x33544a28071801a 0xb43bb896300ae 0x3c326800f0e6a)) (q (w 0x498c6468a52805b 0x1be411d898480af 0x24cc254804080ef 0x1cd4021802712fe) (w 0x3c01680770002 0x133c39a81b28083 0x10e00680570a42 0x1cd40218c8d0309)))) (q (q (q (w 0x10e020800f00ae 0x25543ad8cc91219 0x10c2548027001a 0x3c01680770082) (w 0x3e4b1800f0c9a 0x9c4a28ad512fd 0xb601a8001001e 0x93a020c1830289)) (q (w 0x1f4063822f00d6 0xb7c42f85bf0082 0xde47ae849d2116 0x179431d90032106) (w 0x25fc0f2805d0df6 0x162c4a289771266 0x197427d82190002 0x9c4c2800f001a))) (q (q (w 0x13ec3058035005a 0x1444c44035801e 0x10e38889888083 0xd402bc4fb0081) (w 0x344bb406b801e 0x2c9c59c8e6080ef 0xb4c20485e50c76 0x1db416e865d12fe)) (q (w 0x1dc4c280010012 0x3c013811b0b16 0x24ca004c03500d6 0x1ac4c2823b0df6) (w 0x229a004c009006a 0x26240218a5d00da 0xb449980090b16 0x13ec086402d801e)))))) (q (q (q (q (q (w 0xb401ac6a70e6a 0x3a016c00f0012 0x3c01a802d00ae 0x9a004c96d0012) (w 0x358c029400f8a86 0x3e402490d11a3a 0x3ac040890d005e 0x3cc01589550eb6)) (q (w 0x282c3da83b31266 0x229c4ed88a9133a 0x41d41c588b11052 0x22cc40b8cb906a2) (w 0x3ec00680770e1e 0xb603b8647004e 0x2f0c3e483e1016d 0x33b436c80b90f0e))) (q (q (w 0xe5c0a38e93239a 0x22cc3da88010226 0x147c38788a9133a 0x17840e092250012) (w 0xd600480d512aa 0x16842cc878f165d 0x339448f86d90db6 0x242da8113028e)) (q (w 0x267450588b31002 0x1c3c45389db1152 0x1dc0168027006a 0x248a01ac0770c8e) (w 0x5c49940438056 0xd401689550086 0x23740328180802f 0x24cc0618163121a)))) (q (q (q (w 0xb4004894505ba 0x191c0138017006a 0x5e4c2896300ee 0x5c016c1070011) (w 0x2c0318012802f 0x361c372801d1afe 0x4e0068085099e 0x251201acf89002d)) (q (w 0x5a020c4fb0082 0xd4020404390d2 0xd60168027002e 0x10c64c80291249) (w 0x1dac32e8f270a56 0x26140048017006a 0x340f3892a802f 0x190c007870e8053))) (q (q (w 0x24cc00b80270052 0x1ed450580ea801f 0xa61f388b31152 0x1ea007c00f0059) (w 0x17946b38e77217e 0x21e4454899d0cf2 0x22bc44d88a713b6 0xba01ac0170e1e)) (q (w 0xa41388eb700ce 0x42483d8cb919ea 0x25fc11883330eb6 0x26744ed8829006a) (w 0x22a445388b10f6a 0x32c44aa870f1166 0xecc353802b12ee 0x39c02e8027002e))))) (q (q (q (q (w 0x3c006831b0e0e 0x242da80a7141e 0x108c013400f92c6 0x5c33c80770c6e) (w 0x2512015c9330053 0x4c01e402f801e 0x1d6c4aa40138a3e 0x6c77980310026)) (q (w 0x16644f490ad0be2 0x19fc36c82ed0b02 0x26d46728ced0d02 0x50c1cb8423028e) (w 0x26744598801004e 0x1c3c45389db1152 0x2403b80170c86 0xac4b1802f001a))) (q (q (w 0xea009c9891266 0x251400280bd00f2 0x6e383803f1a2a 0x25fc00b86791f6d) (w 0x21e400d821f0462 0x190c009870f114e 0x258c03b80171312 0x26004813d001e)) (q (w 0x1c3c45988170069 0x5c03b864301ce 0x1c2c00480410052 0x5c32190d2801f) (w 0x24020800900ee 0x3e2447a40138e16 0x24c055800b01c6 0xde445e8351009e)))) (q (q (q (w 0x1047b4833301ce 0x1c2c03b86430462 0x24cc382805d002e 0x24007897f0026) (w 0x18e411c4009805a 0x11d2007c02700ee 0x3a640db84410066 0x16442c3829d0fce)) (q (w 0x38a44ce87b30f7e 0xcf419f87f90ffe 0x4e1c1811305da 0x4c15d82bf010d) (w 0xe0c67e8f051396 0x4e2f281e50112 0x2ee2007c00f1311 0x23a005c00b0106))) (q (q (w 0xdc05a40178012 0x2634380805d0666 0x3b1468f401b8012 0x9ac22a837d00f6) (w 0x349c2fa88bd1066 0x134027820306a2 0x4247c580b913ea 0x21e46b380170036)) (q (w 0x229c40b899d135a 0x18e438788b31152 0x39c18d80770bca 0x3c02e83b3004e) (w 0x1741d38dd2801f 0x31c00540178e02 0x3c01c400b8e02 0xaa4034400f8012))))))))) (q (q (q (q (q (w 0xcbc0238a8701d2 0x22c005822f0666 0x5c380805d003a 0x3e00789888017) (w 0x249a00dc0091319 0x7600d800301f6 0x1412011c0230049 0xc942c090610596)) (q (w 0x46c45389ad0ca6 0x74011801a8053 0xa44b94023804e 0x109c05b8971011a) (w 0x1b6436d8e79085a 0x340477987c90646 0x39fc8e680bb0152 0x8c0ec9017029e))) (q (q (w 0x200440b800f0236 0x22a44ce88b30f6a 0x7438888a7135a 0x24cc00680270036) (w 0x2c012401d9312 0x3400485eb1302 0xaa402380c68047 0x2a1c0748045009a)) (q (w 0x441c7b4801b004a 0x3c1d980230462 0x2624004801d00ba 0x1e00680068013) (w 0x24343a28ef9003d 0x1c02a80591dce 0x50c2f584cf19aa 0x3449980010dea)))) (q (q (q (w 0x1c0bc8962800f 0x2450a89851266 0x24326801b004e 0x28544c2400792aa) (w 0x76004800f8036 0x3844bf801312ed 0x9c000801d001a 0x1e4998009000e)) (q (w 0x1c009c64d0011 0x1a405180f0800f 0x1c00b800900de 0x6c0058954803b) (w 0x2400085eb0766 0x1c2003c00d000e 0x137400d8a15003a 0x25140098009000e))) (q (q (w 0x6c0018051000f 0x260748a468007 0x6406880210dd6 0xe00189888017) (w 0x2a009c8231aa1 0x1d8c37a801900c2 0x22005c003000e 0x13c02980df00c2)) (q (w 0xc00387630dea 0x39a48bd90528013 0x1c0018f110c6a 0x3e00780028033) (w 0x26841ce821f0075 0x35c02d8a3b07ae 0x2405c84e917f6 0x18d43b186f50bd6))))) (q (q (q (q (w 0x25fc2048a9d1e22 0x48444b1811b0002 0x24340ed8003000e 0x3fea006c00d0016) (w 0x20844ce89ad186a 0xf841018b5f1046 0x3c4431a84f70182 0x1ba420480070006)) (q (w 0x18c0088bfa803b 0x3c4431a80b9018e 0x1c03982c70006 0x102425481308023) (w 0x16c409d401f8236 0x11b400f88dd0136 0x74122857d08be 0x6439680110182))) (q (q (w 0x3403983a3058e 0x102408d85e503b6 0x24cc4b1897f121a 0x18d43b18a150002) (w 0xc00392111e22 0x1dc01384a90016 0xc38580a70036 0x292005c00f12aa)) (q (w 0x2c4002809324a2 0x1c02e801700ea 0x3542002c0030dea 0x237405c8065170e) (w 0x12c0e781130012 0x18d43b1834301a2 0x137400380031e22 0x2c03b83e7004e)))) (q (q (q (w 0x2372004c01b000a 0x34402580cf0026 0xc78886350ec6 0xf9c013800f000e) (w 0x6c002800b00ee 0x19948868014801b 0x287414e80b71986 0x209c43a8dcb0cfa)) (q (w 0x19402f87b910f2 0x6ac423883f1086 0x76c662855b0142 0x24006890d0196) (w 0x18d4000897f0bca 0x12a400380031e22 0x1dc1f38027001e 0x24cc00d80050016))) (w 0x1c2c053801b000a 0x1813d0006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h20 h28 h44 h58 h59 h62 h64 h79 h92 h100 h122 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u84 := (R (R (R Z4032 u20 20) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u36 := (R (R (R Z4112 u62 62) u100 100) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have good : Claims4 f s2722803 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z827 u79 79),(R (R Z1761 u97 97) u100 100),(R Z2591 u122 122)⟩,⟨⟨Z287,Z3791,Z287,Z287⟩,(R u85 Z1110 85),(R u37 Z1972 37),Z2815⟩,⟨⟨Z506,Z3951,Z506,Z506⟩,Z1296,(R (R Z2193 u44 44) u59 59),(R u121 Z3038 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4153,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1558,Z2382,Z3321⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,(R (R Z1815 u97 97) u100 100),Z2632⟩,⟨⟨Z405,Z3833,Z405,Z405⟩,(R u85 Z1156 85),Z2019,(R Z2855 u117 117)⟩,⟨⟨Z528,Z4049,Z528,Z528⟩,(R (R Z1364 u28 28) u59 59),Z2252,(R (R Z3104 u92 92) u122 122)⟩,⟨Z721,Z1586,(R u15 Z2402 15),Z3390⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u84 Z1027 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u36 Z2655 36)⟩,⟨⟨Z465,Z3881,Z465,Z465⟩,Z1202,Z2064,Z2900⟩,⟨⟨(R Z564 u79 79),Z4075,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u21 Z1456 21),(R u37 Z2284 37),(R Z3237 u59 59)⟩,⟨Z777,(R (R Z1631 u28 28) u64 64),(R Z2459 u64 64),Z3467⟩⟩,⟨⟨⟨Z152,Z3759,Z152,Z152⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1934 101),Z2753⟩,⟨⟨Z486,Z3918,Z486,Z486⟩,Z1228,(R (R Z2138 u44 44) u58 58),(R u121 Z2936 121)⟩,⟨⟨(R Z612 u92 92),Z4130,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1524 u62 62),Z2342,Z3296⟩,⟨Z794,Z1712,Z2487,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z904 u17 17) u20 20),(R u36 Z1773 36),Z2600⟩,⟨⟨(R Z297 u69 69),Z3816,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1129,(R u101 Z1986 101),(R Z2830 u53 53)⟩,⟨⟨Z512,Z3957,Z512,Z512⟩,(R (R Z1312 u28 28) u58 58),Z2198,Z3050⟩,⟨⟨Z684,(R (R Z4165 u62 62) u126 126),Z684,Z684⟩,Z1562,Z2387,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3658,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z967 84),(R u36 Z1824 36),Z2641⟩,⟨⟨Z429,Z3859,Z429,Z429⟩,(R u85 Z1166 85),(R u36 Z2028 36),Z2862⟩,⟨⟨Z532,Z4056,Z532,Z532⟩,Z1381,Z2259,(R u57 Z3124 57)⟩,⟨(R u15 Z727 15),(R Z1600 u79 79),Z2414,Z3417⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u84 Z1037 84) u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u36 Z2664 36)⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,(R u84 Z1214 84),(R u57 Z2076 57),Z2908⟩,⟨⟨(R Z587 u44 44),Z4114,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u85 Z1481 85),Z2299,Z3245⟩,⟨(R u15 Z781 15),Z1641,Z2468,Z3495⟩⟩,⟨⟨⟨Z172,Z3763,Z172,Z172⟩,(R u21 Z1079 21),(R u101 Z1938 101),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z492,Z3929,Z492,Z492⟩,(R u57 Z1242 57),Z2147,(R u121 Z2940 121)⟩,⟨⟨(R Z616 u92 92),Z4134,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1532,(R Z2353 u62 62),Z3300⟩,⟨Z814,(R u36 Z1727 36),(R u121 Z2516 121),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z922 84),Z1785,Z2613⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z3823,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u21 Z1133 21),(R u101 Z1996 101),Z2839⟩,⟨⟨(R u15 Z517 15),Z4034,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1336 u92 92) u122 122),Z2214,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z697,(R u15 Z1569 15),(R u15 Z2391 15),Z3335⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,(R u84 Z971 84),(R u36 Z1831 36),Z2645⟩,⟨⟨(R u65 Z443 65),Z3863,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1170 85),Z2045,(R Z2881 u64 64)⟩,⟨⟨Z547,Z4062,Z547,Z547⟩,(R Z1390 u92 92),Z2268,(R u121 Z3150 121)⟩,⟨(R u15 Z734 15),(R Z1605 u79 79),(R Z2430 u79 79),Z3436⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u84 Z1041 84) u92 92),(R u37 Z1908 37),Z2678⟩,⟨⟨Z475,Z3903,Z475,Z475⟩,(R u84 Z1219 84),(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4120,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1500,(R u101 Z2316 101),Z3257⟩,⟨(R u15 Z785 15),Z1648,Z2477,Z3501⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3775,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u21 Z1085 21),Z1958,Z2798⟩,⟨⟨Z498,Z3936,Z498,Z498⟩,(R u121 Z1265 121),(R Z2164 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R u15 Z621 15),Z4141,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1543,Z2359,Z3310⟩,⟨Z818,Z1732,(R Z2562 u58 58),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,Z927,Z1811,(R Z2619 u59 59)⟩,⟨⟨Z401,Z3827,Z401,Z401⟩,(R u21 Z1143 21),Z2009,Z2849⟩,⟨⟨Z521,Z4042,Z521,Z521⟩,(R (R Z1340 u92 92) u122 122),Z2220,(R Z3099 u122 122)⟩,⟨Z714,(R u15 Z1573 15),(R u15 Z2398 15),Z3345⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3677,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z988 u81 81),(R (R u36 Z1842 36) u44 44),Z2649⟩,⟨⟨Z459,Z3871,Z459,Z459⟩,Z1190,(R Z2058 u100 100),Z2887⟩,⟨⟨(R Z559 u79 79),Z4069,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1447,(R Z2274 u100 100),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u15 Z747 15),(R Z1627 u28 28),Z2450,Z3458⟩⟩,⟨⟨⟨Z139,Z3745,Z139,Z139⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1915 37),(R u84 Z2686 84)⟩,⟨⟨Z479,Z3911,Z479,Z479⟩,Z1223,(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨⟨Z600,Z4124,Z600,Z600⟩,Z1511,Z2330,Z3261⟩,⟨Z789,(R Z1655 u92 92),Z2483,Z3519⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3784,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1106 85),(R u37 Z1962 37),Z2811⟩,⟨⟨Z502,Z3944,Z502,Z502⟩,(R u121 Z1277 121),(R Z2169 u122 122),(R u121 Z3028 121)⟩,⟨⟨Z651,Z4147,Z651,Z651⟩,Z1553,Z2370,(R Z3316 u126 126)⟩,⟨Z822,Z1757,Z2583,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3589,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z883,Z1765,(R Z2592 u122 122)⟩,⟨⟨Z288,Z3792,Z288,Z288⟩,(R u85 Z1111 85),(R u37 Z1974 37),Z2823⟩,⟨⟨Z507,Z3952,Z507,Z507⟩,Z1305,(R (R Z2194 u44 44) u59 59),(R u121 Z3039 121)⟩,⟨⟨Z671,Z4162,Z671,Z671⟩,(R u15 Z1559 15),Z2383,Z3322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3653,(R u65 Z66 65),(R u65 Z66 65)⟩,Z956,(R u36 Z1819 36),Z2633⟩,⟨⟨Z406,Z3835,Z406,Z406⟩,(R u85 Z1157 85),(R u36 Z2022 36),(R Z2856 u117 117)⟩,⟨⟨(R u15 Z529 15),Z4050,(R u15 Z529 15),(R u15 Z529 15)⟩,(R (R Z1365 u28 28) u59 59),Z2253,Z3105⟩,⟨Z722,Z1588,Z2409,Z3401⟩⟩,⟨⟨⟨Z113,Z3712,Z113,Z113⟩,(R u84 Z1028 84),(R u101 Z1889 101),Z2658⟩,⟨⟨Z466,Z3882,Z466,Z466⟩,(R Z1203 u20 20),(R u57 Z2067 57),Z2902⟩,⟨⟨Z565,Z4076,Z565,Z565⟩,Z1470,(R u37 Z2285 37),Z3239⟩,⟨(R u15 Z778 15),(R (R Z1632 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3488⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3760,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1076,(R u101 Z1935 101),Z2765⟩,⟨⟨Z488,Z3923,Z488,Z488⟩,Z1232,(R (R Z2140 u44 44) u58 58),(R u121 Z2937 121)⟩,⟨⟨Z613,(R (R Z4131 u62 62) u126 126),Z613,Z613⟩,(R Z1525 u62 62),Z2344,Z3297⟩,⟨Z795,(R u36 Z1723 36),Z2488,Z3539⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3604,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z906 u17 17) u20 20),(R u36 Z1774 36),Z2604⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,(R u21 Z1130 21),(R u101 Z1987 101),(R Z2832 u53 53)⟩,⟨⟨(R u15 Z513 15),Z3958,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1314 u28 28) u58 58),Z2201,Z3052⟩,⟨⟨Z687,Z4166,Z687,Z687⟩,(R u15 Z1563 15),Z2388,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3660,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z968 84),(R u36 Z1825 36),Z2642⟩,⟨⟨(R u65 Z434 65),Z3860,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1167 85),(R u36 Z2029 36),Z2869⟩,⟨⟨Z541,Z4057,Z541,Z541⟩,Z1384,Z2261,(R (R Z3129 u53 53) u62 62)⟩,⟨(R u15 Z729 15),(R Z1602 u79 79),Z2416,Z3432⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u84 Z1038 84),Z1905,Z2674⟩,⟨⟨Z472,Z3886,Z472,Z472⟩,(R u84 Z1215 84),(R u57 Z2080 57),Z2909⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4115,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u85 Z1482 85),(R u101 Z2304 101),Z3246⟩,⟨(R u15 Z782 15),Z1642,Z2471,Z3496⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3764,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u21 Z1080 21),(R u101 Z1939 101),Z2791⟩,⟨⟨Z495,Z3931,Z495,Z495⟩,(R u57 Z1245 57),Z2152,(R u121 Z2941 121)⟩,⟨⟨(R Z617 u92 92),Z4137,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1537,(R Z2354 u62 62),Z3307⟩,⟨Z815,(R u36 Z1728 36),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3616,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z923 84),(R Z1791 u33 33),(R Z2615 u59 59)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3824,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1140 21),(R u101 Z1997 101),Z2840⟩,⟨⟨(R u15 Z518 15),Z4035,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1337 u92 92) u122 122),Z2217,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨Z700,(R u15 Z1570 15),(R u15 Z2392 15),Z3337⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3666,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u84 Z972 84),(R u36 Z1834 36),Z2646⟩,⟨⟨(R u65 Z446 65),Z3864,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1171 85),Z2051,(R Z2883 u64 64)⟩,⟨⟨Z548,(R (R Z4063 u62 62) u126 126),Z548,Z548⟩,(R Z1391 u92 92),(R Z2270 u100 100),(R (R Z3155 u117 117) u126 126)⟩,⟨(R u15 Z736 15),Z1606,(R Z2432 u79 79),Z3437⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1044 21),(R u37 Z1910 37),(R u84 Z2680 84)⟩,⟨⟨Z476,Z3908,Z476,Z476⟩,(R u84 Z1220 84),(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨⟨Z592,Z4121,Z592,Z592⟩,Z1501,(R u101 Z2317 101),Z3258⟩,⟨(R u15 Z786 15),Z1652,Z2478,Z3505⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3776,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u21 Z1086 21),(R u37 Z1959 37),(R (R Z2803 u117 117) u126 126)⟩,⟨⟨Z499,Z3937,Z499,Z499⟩,(R u121 Z1268 121),(R Z2166 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u15 Z622 15),Z4144,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1548 u126 126),Z2362,(R Z3311 u126 126)⟩,⟨Z819,(R Z1737 u33 33),(R Z2563 u58 58),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3639,(R u1 Z45 1),(R u1 Z45 1)⟩,Z929,(R (R Z1812 u97 97) u100 100),Z2621⟩,⟨⟨Z402,Z3829,Z402,Z402⟩,(R u21 Z1144 21),Z2011,Z2850⟩,⟨⟨Z522,Z4043,Z522,Z522⟩,Z1341,Z2221,(R (R Z3100 u92 92) u122 122)⟩,⟨Z718,Z1580,Z2399,Z3351⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3680,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u84 Z1016 84),(R (R u36 Z1843 36) u44 44),(R u36 Z2650 36)⟩,⟨⟨Z460,Z3872,Z460,Z460⟩,Z1191,(R Z2060 u100 100),Z2888⟩,⟨⟨(R Z560 u79 79),Z4070,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u21 Z1449 21),(R Z2275 u100 100),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u15 Z748 15),(R (R Z1628 u28 28) u64 64),(R (R Z2456 u44 44) u64 64),Z3460⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,(R u85 Z1060 85),Z1931,(R u84 Z2688 84)⟩,⟨⟨Z480,Z3914,Z480,Z480⟩,(R u84 Z1225 84),(R Z2112 u97 97),(R u57 Z2928 57)⟩,⟨⟨Z604,Z4125,Z604,Z604⟩,Z1512,Z2333,Z3262⟩,⟨Z790,Z1656,Z2484,Z3521⟩⟩,⟨⟨⟨Z284,Z3786,Z284,Z284⟩,(R u85 Z1107 85),(R u37 Z1969 37),Z2812⟩,⟨⟨Z503,Z3945,Z503,Z503⟩,(R u121 Z1280 121),Z2170,(R u121 Z3029 121)⟩,⟨⟨Z654,Z4150,Z654,Z654⟩,Z1554,Z2373,Z3317⟩,⟨Z823,Z1758,Z2586,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,(R u36 Z1770 36),(R Z2593 u122 122)⟩,⟨⟨Z290,Z3810,Z290,Z290⟩,(R u85 Z1112 85),Z1983,Z2824⟩,⟨⟨Z509,Z3953,Z509,Z509⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),(R u121 Z3040 121)⟩,⟨⟨Z678,(R (R Z4163 u62 62) u126 126),Z678,Z678⟩,Z1560,Z2385,Z3323⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z957 u17 17) u20 20),(R u36 Z1821 36),Z2636⟩,⟨⟨(R u1 Z408 1),Z3854,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1158 85),(R u36 Z2023 36),(R Z2858 u117 117)⟩,⟨⟨(R u15 Z530 15),Z4054,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R Z1366 u28 28) u59 59),Z2255,(R u57 Z3117 57)⟩,⟨Z723,Z1592,Z2411,Z3408⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u84 Z1031 84),(R u101 Z1891 101),(R u36 Z2659 36)⟩,⟨⟨Z469,Z3883,Z469,Z469⟩,(R Z1205 u20 20),(R u57 Z2070 57),Z2906⟩,⟨⟨Z566,(R (R Z4077 u62 62) u126 126),Z566,Z566⟩,(R u85 Z1475 85),(R u37 Z2287 37),Z3240⟩,⟨(R u15 Z779 15),Z1635,(R (R Z2461 u44 44) u64 64),Z3489⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3761,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1077 21),(R u101 Z1936 101),Z2766⟩,⟨⟨Z489,Z3924,Z489,Z489⟩,Z1235,(R (R Z2141 u44 44) u58 58),(R u121 Z2938 121)⟩,⟨⟨(R Z614 u92 92),Z4132,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1527,Z2347,Z3298⟩,⟨Z796,(R u36 Z1724 36),(R u57 Z2490 57),Z3540⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,(R u84 Z920 84),(R u36 Z1775 36),Z2607⟩,⟨⟨(R Z323 u5 5),Z3820,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1131 21),(R u101 Z1988 101),Z2837⟩,⟨⟨Z515,(R (R Z3959 u62 62) u126 126),Z515,Z515⟩,Z1319,Z2204,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z690,(R (R Z4167 u62 62) u126 126),Z690,Z690⟩,(R u15 Z1565 15),(R u15 Z2389 15),Z3331⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z969 84),(R u36 Z1828 36),Z2643⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1168 85),(R u36 Z2030 36),Z2875⟩,⟨⟨Z542,Z4058,Z542,Z542⟩,(R Z1388 u92 92),Z2262,(R u121 Z3143 121)⟩,⟨(R u15 Z730 15),(R Z1603 u79 79),Z2420,Z3433⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u84 Z1039 84) u92 92),(R u37 Z1906 37),Z2675⟩,⟨⟨Z473,Z3895,Z473,Z473⟩,Z1216,(R Z2086 u33 33),Z2910⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4116,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1487 85),(R u101 Z2310 101),Z3247⟩,⟨(R u15 Z783 15),Z1646,Z2472,Z3498⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3773,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u21 Z1081 21),(R u101 Z1940 101),Z2792⟩,⟨⟨Z496,Z3932,Z496,Z496⟩,(R u57 Z1248 57),Z2154,(R u121 Z2942 121)⟩,⟨⟨Z618,(R (R Z4139 u62 62) u126 126),Z618,Z618⟩,Z1538,(R Z2355 u62 62),Z3308⟩,⟨Z816,Z1729,Z2541,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3618,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z924 84),Z1808,(R Z2616 u59 59)⟩,⟨⟨Z360,Z3825,Z360,Z360⟩,(R u21 Z1141 21),(R u101 Z1998 101),Z2841⟩,⟨⟨(R u15 Z519 15),Z4040,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1338 u92 92) u122 122),Z2218,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨Z711,Z1571,Z2394,Z3339⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R u1 Z90 1),(R u1 Z90 1)⟩,Z980,(R u36 Z1837 36),Z2647⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1180,Z2053,(R Z2884 u64 64)⟩,⟨⟨Z554,Z4064,Z554,Z554⟩,(R Z1392 u92 92),(R Z2271 u100 100),Z3211⟩,⟨(R u15 Z743 15),Z1608,Z2435,Z3439⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1046 21),(R u37 Z1911 37),(R u84 Z2682 84)⟩,⟨⟨Z477,Z3909,Z477,Z477⟩,(R u84 Z1221 84),(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨⟨Z596,(R (R Z4122 u62 62) u126 126),Z596,Z596⟩,Z1503,Z2325,Z3259⟩,⟨(R u15 Z787 15),(R Z1653 u92 92),Z2479,Z3506⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3780,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R (R Z2804 u117 117) u126 126)⟩,⟨⟨Z500,(R (R Z3938 u62 62) u126 126),Z500,Z500⟩,(R u121 Z1271 121),(R Z2167 u122 122),(R u121 Z3026 121)⟩,⟨⟨(R Z643 u5 5),Z4145,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1550 u126 126),Z2366,(R Z3313 u126 126)⟩,⟨Z820,Z1755,(R Z2565 u58 58),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z934 u81 81),(R (R Z1813 u97 97) u100 100),Z2626⟩,⟨⟨Z403,Z3830,Z403,Z403⟩,(R u21 Z1145 21),(R u36 Z2016 36),Z2851⟩,⟨⟨(R u15 Z524 15),Z4046,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1358,Z2222,(R (R Z3101 u92 92) u122 122)⟩,⟨Z719,Z1583,(R u15 Z2400 15),Z3352⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3703,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u84 Z1018 84),(R (R u36 Z1844 36) u44 44),Z2652⟩,⟨⟨Z462,Z3875,Z462,Z462⟩,Z1196,(R Z2062 u100 100),Z2889⟩,⟨⟨(R Z561 u79 79),Z4071,(R Z561 u79 79),(R Z561 u79 79)⟩,(R u21 Z1452 21),(R u37 Z2278 37),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u15 Z749 15),(R (R Z1629 u28 28) u64 64),(R Z2457 u44 44),Z3463⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3756,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u84 Z2691 84)⟩,⟨⟨Z481,(R (R Z3916 u62 62) u126 126),Z481,Z481⟩,(R u84 Z1226 84),Z2117,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z606,Z4126,Z606,Z606⟩,Z1514,Z2336,Z3263⟩,⟨Z791,(R Z1657 u92 92),Z2485,Z3522⟩⟩,⟨⟨⟨Z285,Z3787,Z285,Z285⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z2813⟩,⟨⟨Z504,Z3946,Z504,Z504⟩,Z1288,Z2181,(R u121 Z3036 121)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4151,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u15 Z1556 15),(R Z2379 u126 126),Z3318⟩,⟨(R Z824 u79 79),(R (R Z1759 u97 97) u100 100),(R Z2588 u122 122),Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,(R u36 Z1771 36),Z2594⟩,⟨⟨(R Z296 u69 69),Z3813,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u101 Z1985 101),(R Z2829 u53 53)⟩,⟨⟨Z510,Z3954,Z510,Z510⟩,(R (R Z1311 u28 28) u58 58),(R Z2196 u59 59),(R u121 Z3041 121)⟩,⟨⟨Z681,Z4164,Z681,Z681⟩,(R u15 Z1561 15),(R u15 Z2386 15),Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z959 u17 17) u20 20),(R u36 Z1822 36),Z2639⟩,⟨⟨(R u1 Z417 1),Z3858,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1159 85),Z2025,Z2859⟩,⟨⟨(R u15 Z531 15),Z4055,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1367 u59 59),Z2256,(R u57 Z3118 57)⟩,⟨(R u15 Z725 15),Z1597,Z2413,Z3412⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u84 Z1036 84) u92 92),(R u101 Z1895 101),(R u36 Z2661 36)⟩,⟨⟨Z470,Z3884,Z470,Z470⟩,(R u84 Z1213 84),(R u57 Z2074 57),Z2907⟩,⟨⟨Z576,Z4078,Z576,Z576⟩,(R u85 Z1478 85),(R u37 Z2290 37),Z3242⟩,⟨(R u15 Z780 15),Z1636,Z2464,Z3491⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3762,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨Z491,Z3925,Z491,Z491⟩,(R u57 Z1239 57),(R (R Z2143 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨(R Z615 u92 92),Z4133,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1529,(R Z2352 u62 62),Z3299⟩,⟨Z797,(R u36 Z1726 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z921 84),Z1782,Z2610⟩,⟨⟨Z345,Z3821,Z345,Z345⟩,(R u21 Z1132 21),(R u101 Z1995 101),Z2838⟩,⟨⟨Z516,Z3960,Z516,Z516⟩,Z1331,Z2205,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨Z694,Z1566,Z2390,Z3333⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,(R u84 Z970 84),(R u36 Z1830 36),Z2644⟩,⟨⟨(R u65 Z441 65),Z3862,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1169 85),Z2031,(R Z2880 u64 64)⟩,⟨⟨Z546,Z4061,Z546,Z546⟩,(R Z1389 u92 92),Z2265,(R u121 Z3144 121)⟩,⟨(R u15 Z731 15),(R Z1604 u79 79),Z2425,Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u84 Z1040 84) u92 92),(R u37 Z1907 37),(R u84 Z2677 84)⟩,⟨⟨Z474,Z3896,Z474,Z474⟩,Z1217,(R u121 Z2093 121),Z2911⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4117,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u85 Z1488 85),(R u101 Z2311 101),Z3252⟩,⟨(R u15 Z784 15),Z1647,Z2476,Z3500⟩⟩,⟨⟨⟨Z178,Z3774,Z178,Z178⟩,(R u21 Z1083 21),(R u101 Z1941 101),Z2795⟩,⟨⟨Z497,Z3933,Z497,Z497⟩,(R u57 Z1251 57),Z2158,(R u121 Z2943 121)⟩,⟨⟨(R u15 Z619 15),Z4140,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1540,Z2356,Z3309⟩,⟨Z817,Z1730,Z2551,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z925 84),Z1809,(R Z2618 u59 59)⟩,⟨⟨Z400,Z3826,Z400,Z400⟩,(R u21 Z1142 21),(R u101 Z2000 101),Z2842⟩,⟨⟨Z520,Z4041,Z520,Z520⟩,(R Z1339 u122 122),Z2219,Z3095⟩,⟨Z713,(R u15 Z1572 15),(R u15 Z2395 15),Z3341⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R u1 Z91 1),(R u1 Z91 1)⟩,Z982,(R (R u36 Z1839 36) u44 44),Z2648⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,Z1182,Z2057,(R Z2885 u64 64)⟩,⟨⟨Z558,Z4068,Z558,Z558⟩,Z1393,(R Z2273 u100 100),Z3231⟩,⟨(R u15 Z745 15),Z1620,Z2439,Z3449⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1050 21),(R u37 Z1913 37),Z2684⟩,⟨⟨Z478,Z3910,Z478,Z478⟩,Z1222,(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨⟨Z598,Z4123,Z598,Z598⟩,Z1506,Z2329,Z3260⟩,⟨Z788,(R Z1654 u92 92),Z2482,Z3517⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3783,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1104 85),(R u37 Z1961 37),Z2806⟩,⟨⟨Z501,Z3939,Z501,Z501⟩,(R u121 Z1274 121),(R Z2168 u122 122),(R u121 Z3027 121)⟩,⟨⟨Z650,(R (R Z4146 u62 62) u126 126),Z650,Z650⟩,(R Z1551 u126 126),Z2368,(R Z3314 u126 126)⟩,⟨Z821,Z1756,(R Z2567 u58 58),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,(R (R Z1814 u97 97) u100 100),Z2630⟩,⟨⟨Z404,Z3832,Z404,Z404⟩,Z1154,(R u36 Z2017 36),Z2852⟩,⟨⟨(R u15 Z525 15),(R (R Z4048 u62 62) u126 126),(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1363 u28 28) u59 59),Z2250,(R (R Z3102 u92 92) u122 122)⟩,⟨Z720,Z1584,(R u15 Z2401 15),Z3372⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3707,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u84 Z1019 84),(R u37 Z1875 37),(R u36 Z2653 36)⟩,⟨⟨Z463,Z3880,Z463,Z463⟩,Z1197,(R Z2063 u100 100),Z2894⟩,⟨⟨(R Z563 u79 79),Z4072,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u21 Z1455 21),(R u37 Z2281 37),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u15 Z750 15),(R Z1630 u64 64),(R (R Z2458 u44 44) u64 64),Z3465⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3758,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1066 85),(R u101 Z1933 101),(R Z2694 u100 100)⟩,⟨⟨Z484,Z3917,Z484,Z484⟩,(R u84 Z1227 84),Z2135,(R u121 Z2935 121)⟩,⟨⟨Z609,Z4129,Z609,Z609⟩,Z1517,Z2340,Z3295⟩,⟨Z793,(R Z1658 u92 92),Z2486,Z3524⟩⟩,⟨⟨⟨Z286,Z3789,Z286,Z286⟩,(R u85 Z1109 85),(R u37 Z1971 37),Z2814⟩,⟨⟨Z505,Z3950,Z505,Z505⟩,Z1294,(R (R Z2191 u44 44) u59 59),(R u121 Z3037 121)⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R (R Z4152 u62 62) u126 126),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1557,(R Z2380 u126 126),Z3319⟩,⟨(R Z825 u79 79),(R (R Z1760 u97 97) u100 100),(R Z2589 u122 122),Z3578⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
