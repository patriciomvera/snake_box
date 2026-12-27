import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2722804 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 57349) (lf 57349)) (lf 125906229502117) (lf 56630687883271) (lf 57731273252903)) (node (node (lf 774704907479523460) (lf 100065759117336) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449468967) (lf 6510223439) (lf 1859795)) (node (node (lf 117110136283269) (lf 138553766936676) (lf 117110136283269) (lf 117110136283269)) (lf 11437260579116744491030) (lf 14564384921) (lf 9445881521099734106302)) (node (lf 85837127663781805736230924) (lf 69823350956079) (lf 69825498701903) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (lf 1035927981531652230) (lf 1477224662940811272) (lf 9076843046387410583718)) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 5704933395) (lf 140753999036632)) (node (lf 100615582834835) (lf 16845873339) (lf 14967070875) (lf 3162371)) (node (lf 855771900466610318) (lf 17114325179) (lf 14967038159) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3391859) (lf 9597689991) (lf 9597689991)) (lf 483375) (lf 7315497029) (lf 139104127393965)) (node (node (lf 29138736029715) (lf 123157516910646) (lf 29138736029715) (lf 29138736029715)) (lf 12282405043) (lf 119311307530389) (lf 17114816699)) (node (lf 1253401) (lf 68723839311925) (lf 68725987057693) (lf 3383707)) (node (lf 53330676293649) (lf 141300197744817) (lf 141302345474209) (lf 3408193))) (node (node (node (lf 1677860873) (lf 3441023) (lf 1677860873) (lf 1677860873)) (lf 11879686309) (lf 6376005711) (lf 131407076245678)) (node (node (lf 83418980732527781374738436) (lf 125358553464916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464594523139899412) (lf 122610110881991) (lf 1153060609606910140)) (node (lf 972865490711134344) (lf 139101174472885) (lf 123709890928797) (lf 3162395)) (node (lf 123708011454621) (lf 6778560517) (lf 13134568226422340206660) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 126458200178887) (lf 13208364209916567371814)) (node (node (lf 13892722831) (lf 123155503644696) (lf 13892722831) (lf 13892722831)) (lf 11879702695) (lf 53331750395921) (lf 2089207)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 15101272217) (lf 9408965512754617893054)) (node (lf 8117288054694580748428) (lf 11732696719620923932718) (lf 12913288357932669026382) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (lf 15637733513) (lf 745549) (lf 15638257893)) (node (node (lf 5570224147) (lf 139648446742556) (lf 5570224147) (lf 5570224147)) (lf 106114751783057) (lf 14698586323) (lf 17181769944)) (node (lf 14429659287) (lf 12550824091) (lf 1810525) (lf 3227907)) (node (lf 999903581619536014) (lf 17114325167) (lf 1843297) (lf 3359031))) (node (node (node (lf 10134610055) (lf 3187075) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 14027432133) (lf 1957999)) (node (node (lf 46732801122323) (lf 138550679928886) (lf 46732801122323) (lf 46732801122323)) (lf 12282388627) (lf 990910679573217476) (lf 68726792364093)) (node (lf 1261025489527685140) (lf 33538661785629) (lf 68725718491165) (lf 3244301)) (node (lf 12953329821) (lf 141300197630113) (lf 9445746397716005126304) (lf 3547567))) (node (node (node (lf 10268778631) (lf 85771570872336) (lf 10268778631) (lf 10268778631)) (lf 12684992677) (lf 7449862223) (lf 1007667)) (node (node (lf 99516339626131) (lf 139652204838996) (lf 99516339626131) (lf 99516339626131)) (lf 103366241173652) (lf 122609976533143) (lf 2089087)) (node (lf 10537361555) (lf 103915996946589) (lf 139103053717709) (lf 3326235)) (node (lf 1351717) (lf 117111747289221) (lf 13134568226422339960868) (lf 3424597)))) (node (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (lf 12282355879) (lf 4765294601) (lf 128108608413863)) (node (node (lf 44531361882121) (lf 138548666662936) (lf 44531361882121) (lf 44531361882121)) (lf 11745419407) (lf 123709085556881) (lf 17114783975)) (node (lf 47830433718279) (lf 1107989974220062870) (lf 6376087635) (lf 17249067233)) (node (lf 10805797015) (lf 106115691372719) (lf 123710025162959) (lf 3326251))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96768164659336) (lf 1794253) (lf 1941613)) (node (node (lf 14161191059) (lf 117659824472116) (lf 14161191059) (lf 14161191059)) (lf 12953460881) (lf 981902380739747986) (lf 8389615675)) (node (lf 12282159251) (lf 35738222026805) (lf 68725718605909) (lf 3318163)) (node (lf 35736342732825) (lf 1441187619047702576) (lf 1585320401457348640) (lf 3506487))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 14832738501) (lf 1648378493358686254)) (node (node (lf 29138736029701) (lf 123158187999296) (lf 29138736029701) (lf 29138736029701)) (lf 33538661834789) (lf 990910679573102740) (lf 14020088513050138345532)) (node (lf 119307280507029) (lf 106115557187765) (lf 123709890978005) (lf 3277079)) (node (lf 15100813465) (lf 9445602264933595480224) (lf 6913040483) (lf 3457353))) (node (node (node (lf 10268844169) (lf 123154966773776) (lf 10268844169) (lf 10268844169)) (lf 15906218125) (lf 14027448463) (lf 1666398938913718322)) (node (node (lf 99516339658901) (lf 139652339056726) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 9076770979996205891734) (lf 1720444884026638398)) (node (lf 981886983818403986) (lf 7084401006900703232156) (lf 9298167940976811344076) (lf 3490077)) (node (lf 1315106069726666756) (lf 125358017388676) (lf 130307497435301) (lf 3359063)))) (node (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (lf 15503646887) (lf 5436383241) (lf 131407143297191)) (node (node (lf 7674638247921714299016) (lf 105563585773596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452239) (lf 123159329734800) (lf 16577781943)) (node (lf 10256632912558071889926) (lf 8254873627) (lf 104576584825608357357961242) (lf 17249050817)) (node (lf 14966595735) (lf 140200686117039) (lf 140202699612375) (lf 3244337))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (lf 127555161342088) (lf 6241787981) (lf 1639370194458083372)) (node (node (lf 14161240211) (lf 1474612) (lf 14161240211) (lf 14161240211)) (lf 3959857203) (lf 1531274456545771540) (lf 17114833147)) (node (lf 14429642887) (lf 68723570860085) (lf 68725987057749) (lf 3449251)) (node (lf 53330676293661) (lf 1441187618913386528) (lf 141302345490653) (lf 3211583))) (node (node (node (lf 13745036271623) (lf 3539325) (lf 13745036271623) (lf 13745036271623)) (lf 3020201997) (lf 15906480269) (lf 131407143362735)) (node (node (lf 46731190509573) (lf 138551351017536) (lf 46731190509573) (lf 46731190509573)) (lf 11363464594523139899412) (lf 1540282755446358038) (lf 141304224653501)) (node (lf 119307280490633) (lf 139100906021045) (lf 121510733455517) (lf 3424537)) (node (lf 88521223381137) (lf 5704884293) (lf 1876069) (lf 3195211))) (node (node (node (lf 95117487743109) (lf 138548129792016) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 16040845519) (lf 2023603)) (node (node (lf 117110136316053) (lf 138553498501216) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973036711974) (lf 14564384981) (lf 141304358887647)) (node (lf 51131384569877) (lf 35738356244535) (lf 53332690034775) (lf 3227941)) (node (lf 12148056197) (lf 6912925767) (lf 1062977070777794724) (lf 3490135))))) (node (node (node (node (node (lf 141838207991812) (lf 3277149) (lf 141838207991812) (lf 141838207991812)) (lf 125906229436549) (lf 127008023109831) (lf 61029808365607)) (node (node (lf 918828892453707908) (lf 105563317338136) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243471) (lf 53331750412305) (lf 1859763)) (node (node (lf 6641530511650192507012) (lf 139653278580836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105015642841255) (lf 15101272277) (lf 9445881521099733975230)) (node (lf 103914654638229) (lf 69823216705591) (lf 69825364451415) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (lf 11879637157) (lf 1477237857080344584) (lf 9076870068535266164902)) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (lf 1369121227842879504) (lf 6107619411) (lf 17181884648)) (node (lf 118207768879251) (lf 12819325107) (lf 14698569883) (lf 3187075)) (node (lf 999887088542466190) (lf 12819292335) (lf 17114587351) (lf 3424565))) (node (node (node (lf 10134560903) (lf 3506547) (lf 10134560903) (lf 10134560903)) (lf 163831125229612) (lf 5167947789) (lf 138554371768524)) (node (node (lf 46730922074131) (lf 125356540198966) (lf 46730922074131) (lf 46730922074131)) (lf 12550840499) (lf 121510599237829) (lf 1144052860663316666)) (node (lf 18143619768341) (lf 35738221912093) (lf 68725718556749) (lf 3178761)) (node (lf 10625756950164750401552) (lf 106115557105825) (lf 141302345441441) (lf 3440961))) (node (node (node (lf 9739988966106397196292) (lf 3506559) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12685025453) (lf 7449747535) (lf 139654017433774)) (node (node (lf 86321931657363) (lf 126458065109076) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136010772) (lf 122610110881943) (lf 1153060609606779068)) (node (lf 972865490711117960) (lf 106115557073053) (lf 139103322218701) (lf 3195163)) (node (lf 123708011454617) (lf 55531042086981) (lf 13134568226422340206628) (lf 3178833)))) (node (node (node (node (lf 9798992004) (lf 3408225) (lf 9798992004) (lf 9798992004)) (lf 56628540137479) (lf 117661570228358) (lf 13208337187768711561254)) (node (node (lf 13892706439) (lf 125354526933016) (lf 13892706439) (lf 13892706439)) (lf 12819243183) (lf 6510223377) (lf 2023655)) (node (node (lf 30238247673875) (lf 2064508) (lf 30238247673875) (lf 30238247673875)) (lf 1107989974220161190) (lf 1008925627905638552) (lf 17249067261)) (node (lf 8117414157133615939732) (lf 106115691405495) (lf 12913288357382577635406) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (lf 11879620745) (lf 745551) (lf 15638257893)) (node (node (lf 10134659219) (lf 100067638165556) (lf 10134659219) (lf 10134659219)) (lf 12953460909) (lf 14295916691) (lf 2056315)) (node (lf 100615582834823) (lf 16845856923) (lf 53332555817045) (lf 3252619)) (node (lf 999903581216882830) (lf 9371810785588751548590) (lf 53332690051105) (lf 3408183))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (lf 12483674284) (lf 14832771277) (lf 69826438291535)) (node (node (lf 15944596496389) (lf 139650191573046) (lf 15944596496389) (lf 15944596496389)) (lf 12550824083) (lf 990910679573217428) (lf 1711436586065690716)) (node (lf 1261021641035644936) (lf 68723570810925) (lf 105180088500219139439820828) (lf 3178773)) (node (lf 15100813469) (lf 869299194305052832) (lf 9445746397715736690848) (lf 3375433))) (node (node (node (lf 84122371432581) (lf 100065222246416) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 14027448519) (lf 811091)) (node (node (lf 117108525670547) (lf 123159664394326) (lf 117108525670547) (lf 117108525670547)) (lf 99517749035156) (lf 9076798002144061571270) (lf 1720444884832075870)) (node (lf 12550643867) (lf 139100905971885) (lf 121510330736797) (lf 3375389)) (node (lf 55528894341157) (lf 125907840311429) (lf 130307766132933) (lf 3473749)))) (node (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (lf 11745419399) (lf 7047094343) (lf 131407143526599)) (node (node (lf 26940249612297) (lf 139648178307096) (lf 26940249612297) (lf 26940249612297)) (lf 16040452263) (lf 123159329751244) (lf 17114783959)) (node (lf 47832447000599) (lf 9076653868811560468630) (lf 8255168603) (lf 17249067201)) (node (lf 10805797007) (lf 12953575607) (lf 15101321431) (lf 3457327))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (lf 127555161342116) (lf 1794255) (lf 68726792429645)) (node (node (lf 12013723795) (lf 123157382692916) (lf 12013723795) (lf 12013723795)) (lf 864788446912544912) (lf 1744981) (lf 8523833435)) (node (lf 14429642899) (lf 35738222026781) (lf 51133398294557) (lf 3326211)) (node (lf 53328528777241) (lf 1441187619047702560) (lf 12986944728738600452128) (lf 3522871))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (lf 3288702989) (lf 15906480325) (lf 1648386740299874350)) (node (node (lf 46730922074117) (lf 125357211287616) (lf 46730922074117) (lf 46730922074117)) (lf 33538661834773) (lf 1761367) (lf 1711436585126035516)) (node (lf 119307817394327) (lf 106115557187741) (lf 139103322218715) (lf 3326231)) (node (lf 12953329809) (lf 1153027620231053472) (lf 194620404039779) (lf 3490121))) (node (node (node (lf 684626317392527492) (lf 125353990062096) (lf 684626317392527492) (lf 684626317392527492)) (lf 8707709976289488437388) (lf 14966972615) (lf 2056439)) (node (node (lf 117108525703317) (lf 125359358771296) (lf 117108525703317) (lf 117108525703317)) (lf 34638307680295) (lf 9076798002144061472918) (lf 14093884496544365527102)) (node (lf 1286173) (lf 9298023808194401697964) (lf 8265136760400524181660) (lf 3522845)) (node (lf 12148121765) (lf 1630279) (lf 1062977070778040516) (lf 3408215)))) (node (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (lf 15503515783) (lf 7046995977) (lf 9076870068535266394310)) (node (node (lf 7674638256168252850316) (lf 116558702215196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8781505959783715618958) (lf 1728595) (lf 16577650871)) (node (lf 10256777027746147745798) (lf 94905178124558541550665754) (lf 14967087323) (lf 141304224555201)) (node (lf 14966841505) (lf 17114341567) (lf 14967070935) (lf 3309873))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (lf 127555161325704) (lf 7315529805) (lf 1639378441399271468)) (node (node (lf 7748434236364146507923) (lf 139650057355316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 1531270608053633044) (lf 16980599003)) (node (lf 14429905047) (lf 68723570860061) (lf 53332555767837) (lf 3482023)) (node (lf 35736342700049) (lf 106115691421873) (lf 141302345490649) (lf 3277119))) (node (node (node (lf 1140924423) (lf 3359103) (lf 1140924423) (lf 1140924423)) (lf 7315234853) (lf 8707854109071898083468) (lf 140203773255855)) (node (node (lf 46732801187861) (lf 139650862661696) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136125476) (lf 1540278906820018198) (lf 141304224522429)) (node (lf 720660063086346376) (lf 139100906021021) (lf 139103053766813) (lf 3473689)) (node (lf 106113677893785) (lf 6778626117) (lf 59930162520101) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 139647641436176) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 16040714383) (lf 2056419)) (node (node (lf 99516339626117) (lf 139653010145376) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973036711958) (lf 119311441764505) (lf 141304358887615)) (node (lf 85837127537679366701088780) (lf 69823350956091) (lf 69825498701915) (lf 3309861)) (node (lf 15369412773) (lf 5839052807) (lf 1892455) (lf 3539287))))) (node (node (node (node (node (lf 1106053) (lf 3211615) (lf 1106053) (lf 1106053)) (lf 1026919682631049348) (lf 118211393151111) (lf 61029808136231)) (node (node (lf 9731956871) (lf 116558433779736) (lf 9731956871) (lf 9731956871)) (lf 7449600047) (lf 6510223437) (lf 1728691)) (node (node (lf 7822122132367603810436) (lf 1884262) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 100617327796375) (lf 123709622493337) (lf 9445881521099197104318)) (node (lf 121506840682645) (lf 69823216672815) (lf 69825364418639) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (lf 11208532105) (lf 1477237857751449608) (lf 1908841)) (node (node (lf 1812111379) (lf 1277980) (lf 1812111379) (lf 1812111379)) (lf 12953460911) (lf 5839151123) (lf 17181884632)) (node (lf 10268893319) (lf 12819325083) (lf 16846119067) (lf 3195139)) (node (lf 999903581619568790) (lf 140200551833775) (lf 17114587343) (lf 3506485))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 7315628109) (lf 130307430383788)) (node (node (lf 29139004465171) (lf 126456051843126) (lf 29139004465171) (lf 29139004465171)) (lf 12148170899) (lf 121510599237781) (lf 2072701)) (node (lf 18143619768329) (lf 68723839311917) (lf 51132995575837) (lf 3211529)) (node (lf 10805813401) (lf 141300197728433) (lf 8302034753247350751392) (lf 3506497))) (node (node (node (lf 84122371432583) (lf 3539327) (lf 84122371432583) (lf 84122371432583)) (lf 11879686285) (lf 6375989319) (lf 1007715)) (node (node (lf 99516071190675) (lf 1736788) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 135804250415303) (lf 1139548160517701820)) (node (lf 1270064574820999186) (lf 139101174472877) (lf 123709890863261) (lf 3244315)) (node (lf 123708011454609) (lf 55531042021381) (lf 13134550210374361710628) (lf 3375445)))) (node (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (lf 1324087980348203014) (lf 126457663250566) (lf 13208364209916567142438)) (node (node (lf 13892968591) (lf 126454038577176) (lf 13892968591) (lf 13892968591)) (lf 16040468655) (lf 12396644407632502292496) (lf 2023639)) (node (node (lf 47830433718291) (lf 2080894) (lf 47830433718291) (lf 47830433718291)) (lf 1107989974220161174) (lf 6376104027) (lf 141304359002337)) (node (lf 8117414157133615939724) (lf 12953575611) (lf 123710025195735) (lf 3260715))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (lf 15637815461) (lf 181425459019852) (lf 1908967)) (node (node (lf 10403094675) (lf 105565196386356) (lf 10403094675) (lf 10403094675)) (lf 11879686289) (lf 14698602707) (lf 8523849851)) (node (lf 118207768879239) (lf 9224227824150620029082) (lf 68725987057755) (lf 3260675)) (node (lf 1318945) (lf 1581121) (lf 1585320401457348688) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3309947) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 15906513101) (lf 69826438291503)) (node (node (lf 29139004497941) (lf 116561118134336) (lf 29139004497941) (lf 29139004497941)) (lf 837769598330101906) (lf 972894631594852500) (lf 1711436586065690684)) (node (lf 1261025489527685128) (lf 68723570810909) (lf 105181121531399715726917660) (lf 3227925)) (node (lf 10805780625) (lf 1153027620231151792) (lf 9445746396616225063072) (lf 3408201))) (node (node (node (lf 9731907717) (lf 105562780467216) (lf 9731907717) (lf 9731907717)) (lf 12684992653) (lf 14966989007) (lf 811059)) (node (node (lf 117110136283283) (lf 1753174) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 8191327264458147414166) (lf 1720444884832075838)) (node (lf 14698127515) (lf 139100905971869) (lf 139103053717661) (lf 3391773)) (node (lf 55528894275589) (lf 125908377182341) (lf 130307766132901) (lf 3490133)))) (node (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (lf 15503581351) (lf 5436399625) (lf 131407143526567)) (node (node (lf 6493974569610265067656) (lf 98966515908636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226767) (lf 114912791199888) (lf 17114783927)) (node (lf 47832446984211) (lf 4228358203) (lf 6376087579) (lf 141304358772929)) (node (lf 10805764239) (lf 140200686117047) (lf 15101321423) (lf 3178801))) (node (node (node (lf 1543577607) (lf 3342701) (lf 1543577607) (lf 1543577607)) (lf 1044931881714614408) (lf 14631420108) (lf 68726792429613)) (node (node (lf 14161207443) (lf 125356405981236) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 51132995510293) (lf 8523833403)) (node (lf 118209782145171) (lf 68723839311931) (lf 68725718605853) (lf 3350935)) (node (lf 35736342732817) (lf 11806208975238779502624) (lf 1585320401457250336) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 13758931085) (lf 140203773452495)) (node (node (lf 46732801155093) (lf 126456722931776) (lf 46732801155093) (lf 46732801155093)) (lf 29140480991253) (lf 52232641372183) (lf 141304224768237)) (node (lf 119307280507017) (lf 139101174472891) (lf 123709890977949) (lf 3375385)) (node (lf 15100813457) (lf 1153027620096835744) (lf 15504023779) (lf 3539273))) (node (node (node (lf 9887797121270329483268) (lf 126453501706256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 16040714439) (lf 2023651)) (node (node (lf 99516071190661) (lf 126458870415456) (lf 99516071190661) (lf 99516071190661)) (lf 34638307680279) (lf 9076798001593970114710) (lf 141304358985967)) (node (lf 33537051025429) (lf 9298023808194401632412) (lf 9298167940976811278492) (lf 3244321)) (node (lf 11611185285) (lf 5839118407) (lf 1062977070778040484) (lf 3424599)))) (node (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 7047094281) (lf 9076870068535266394278)) (node (node (lf 7674638256168252850312) (lf 117658213859356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450033) (lf 5839167571) (lf 16577798361)) (node (lf 10256777044238822162438) (lf 12819341499) (lf 16846135515) (lf 17248821441)) (node (lf 10403111055) (lf 12819325111) (lf 17114587355) (lf 3326257))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (lf 385069) (lf 5436448781) (lf 139104127590605)) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 12544200348022960848916) (lf 16980598971)) (node (lf 118209782145159) (lf 35738221977645) (lf 68725987057741) (lf 3514795)) (node (lf 53328528744465) (lf 106115691421857) (lf 141302345490593) (lf 3350935))) (node (node (node (lf 1677795335) (lf 3383707) (lf 1677795335) (lf 1677795335)) (lf 7315365933) (lf 1695823) (lf 139654017630414)) (node (node (lf 46732801122309) (lf 117661971955796) (lf 46732801122309) (lf 46732801122309)) (lf 1387141674136125460) (lf 1540282755446259734) (lf 139104127525053)) (node (lf 972865490711134356) (lf 106115557138605) (lf 123709890928845) (lf 3490073)) (node (lf 123705863938201) (lf 6778691653) (lf 59930430971941) (lf 3260747))) (node (node (node (lf 112710479126669) (lf 85772107743256) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 8781650092566125265038) (lf 2056403)) (node (node (lf 117108525670533) (lf 126459138850916) (lf 117108525670533) (lf 117108525670533)) (lf 1396146124410372118) (lf 15101272279) (lf 141304358756543)) (node (lf 85837127663781805736280084) (lf 35738356211759) (lf 53332690001999) (lf 3326245)) (node (lf 15369281669) (lf 6912794631) (lf 61029942616135) (lf 3391835))))) (node (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 127008023044231) (lf 13208364209916567371846)) (node (node (lf 11745239183) (lf 117657945423896) (lf 11745239183) (lf 11745239183)) (lf 91277957943850287122137102) (lf 5436448785) (lf 1126035161941164210)) (node (node (lf 7822230218758660702340) (lf 138553901154406) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105015642742935) (lf 14564368537) (lf 9445881518900173848766)) (node (lf 6936696433977169445004) (lf 11732417495893935570990) (lf 12913153249393756520526) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (lf 15637815463) (lf 1477237857751433224) (lf 7047274597)) (node (node (lf 1812127763) (lf 138548935098396) (lf 1812127763) (lf 1812127763)) (lf 11879702673) (lf 14430150867) (lf 16510681304)) (node (lf 12282175639) (lf 16845889723) (lf 9224371956933029675162) (lf 3219847)) (node (lf 999903581619568782) (lf 17114325175) (lf 9371954918371161194702) (lf 3522869))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 7315496973) (lf 138554371571884)) (node (node (lf 46731190509587) (lf 1490998) (lf 46731190509587) (lf 46731190509587)) (lf 12550856883) (lf 119311307415701) (lf 68727732019293)) (node (lf 10330320810210796666888) (lf 68723839311901) (lf 68725718556701) (lf 3178765)) (node (lf 10805813393) (lf 141300197728417) (lf 9445746397716005191840) (lf 3522881))) (node (node (node (lf 9731907719) (lf 83572547584016) (lf 9731907719) (lf 9731907719)) (lf 15906250925) (lf 7449731143) (lf 1007699)) (node (node (lf 117108257235091) (lf 138552693194836) (lf 117108257235091) (lf 117108257235091)) (lf 103366241173668) (lf 119311441649815) (lf 1153060608667254972)) (node (lf 1270064576834265106) (lf 139101174472861) (lf 139103322218653) (lf 3277083)) (node (lf 8265006124671490523280) (lf 125908377247941) (lf 13134568224772871192612) (lf 3391829)))) (node (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (lf 1324114368627269638) (lf 126458200121478) (lf 13208364209366475784230)) (node (node (lf 927837190414786694) (lf 1245208) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226791) (lf 123709085573265) (lf 2023607)) (node (node (lf 30238247673863) (lf 139654889193596) (lf 30238247673863) (lf 30238247673863)) (lf 1107986125593821334) (lf 6241869851) (lf 141304359002305)) (node (lf 8117414157133615890572) (lf 140200686117051) (lf 15101321435) (lf 3309867))) (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (lf 15637717129) (lf 1695949) (lf 1908965)) (node (node (lf 12013707411) (lf 116560312827956) (lf 12013707411) (lf 12013707411)) (lf 106114751766673) (lf 14430134419) (lf 8389615707)) (node (lf 118209782161559) (lf 1548349) (lf 53332555816989) (lf 3293443)) (node (lf 18143888220177) (lf 35738356260897) (lf 12986944728738600452128) (lf 3473719))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 14027432077) (lf 69826438094895)) (node (node (lf 46731190542357) (lf 117660629778496) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 990909030104334484) (lf 1711436586065559612)) (node (lf 1261025489527668744) (lf 68723570745373) (lf 105181121517887267174711324) (lf 3211543)) (node (lf 12953329817) (lf 1153027620231151776) (lf 1859683) (lf 3424585))) (node (node (node (lf 10268778629) (lf 116557896908816) (lf 10268778629) (lf 10268778629)) (lf 15906349229) (lf 16040730831) (lf 679987)) (node (node (lf 86321931657349) (lf 138552827412566) (lf 86321931657349) (lf 86321931657349)) (lf 103366241058964) (lf 9076798002144061571222) (lf 1720444884831944766)) (node (lf 12550627475) (lf 139100905906333) (lf 139103053652125) (lf 3440925)) (node (lf 1315079681447600132) (lf 116561924366468) (lf 128108474179749) (lf 3539285)))) (node (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (lf 12282290311) (lf 7047012361) (lf 127008828350631)) (node (node (lf 7674566190327676371080) (lf 100066027552796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040583343) (lf 123159329751184) (lf 16577781975)) (node (lf 47832446984199) (lf 4228341787) (lf 8255135771) (lf 17249050849)) (node (lf 12819112087) (lf 12953575599) (lf 17114603743) (lf 3211569))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (lf 127554490237064) (lf 1679437) (lf 68726792233005)) (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (lf 3691421747) (lf 1531274456545771588) (lf 13946306041455445753914)) (node (lf 12282159239) (lf 33539064504349) (lf 53332555767885) (lf 3416479)) (node (lf 53328528777233) (lf 1441187619047604256) (lf 1585320401323032608) (lf 3440955))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 15906611405) (lf 140203773452463)) (node (node (lf 29139004465157) (lf 1572928) (lf 29139004465157) (lf 29139004465157)) (lf 33538661720085) (lf 1540282755446358086) (lf 139105067180221)) (node (lf 119307817394325) (lf 103916399665309) (lf 139103053766869) (lf 3408153)) (node (lf 15101075617) (lf 1613893) (lf 15436906723) (lf 3162443))) (node (node (node (lf 86321394720901) (lf 1179664) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 13893165199) (lf 2023635)) (node (node (lf 117108257235077) (lf 1835104) (lf 117108257235077) (lf 117108257235077)) (lf 34638307581975) (lf 123709622509781) (lf 141304358985919)) (node (lf 51129505521685) (lf 1564735) (lf 1826911) (lf 3178789)) (node (lf 15369347237) (lf 6912860231) (lf 1044961022799544484) (lf 3473751)))) (node (node (node (node (lf 9463472261) (lf 3424613) (lf 9463472261) (lf 9463472261)) (lf 127005875298439) (lf 1477237857751449668) (lf 8781695141208057757862)) (node (node (lf 7674638256168252833928) (lf 123155772080156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 6107603027) (lf 17248887001)) (node (lf 10268893331) (lf 12685107355) (lf 16846151899) (lf 1157564759124213952)) (node (lf 12819062935) (lf 140200551866551) (lf 140202699579599) (lf 3375413))) (node (node (node (lf 4765048839) (lf 3359091) (lf 4765048839) (lf 4765048839)) (lf 483373) (lf 6241755205) (lf 139104127590573)) (node (node (lf 15944596496403) (lf 116560447045686) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 1531274456545656852) (lf 17114816731)) (node (lf 7896026202252887867526) (lf 35738221977629) (lf 53332555702301) (lf 3547567)) (node (lf 53330676293657) (lf 141300197744829) (lf 141302345474265) (lf 3375425))) (node (node (node (lf 1677795333) (lf 3408255) (lf 1677795333) (lf 1677795333)) (lf 7315234829) (lf 5436465223) (lf 139654017630382)) (node (node (lf 83417800140907063963435012) (lf 123159530176596) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387137825643986964) (lf 119311441748167) (lf 1153060609606910172)) (node (lf 972861642219094152) (lf 106115557138589) (lf 139103322218709) (lf 3522841)) (node (lf 106113677893777) (lf 5704818693) (lf 59930162274341) (lf 3293515))) (node (node (node (lf 95118293049477) (lf 98966247473176) (lf 95118293049477) (lf 95118293049477)) (lf 3154436111) (lf 1712209) (lf 2056371)) (node (node (lf 117110136348821) (lf 1867876) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973036613654) (lf 123709622509721) (lf 9445881521099734106334)) (node (lf 85837127663780156267462668) (lf 69823350956087) (lf 69825498701911) (lf 3211559)) (node (lf 99517413499013) (lf 56630687948871) (lf 61029942616103) (lf 3490139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x135a488c3f909ad 0xc42489c3ff0afa 0x2032184c3090cf2 0x16c4188c759108e) (w 0x245606a85390292 0x3ec0ff836905dd 0x245e160830c83ff 0x246607d81f905dd)) (q (w 0x136248dc6ad0ddd 0x199c25b491d893a 0xe64125491f8d96 0x199c377438f871e) (w 0x248e429881c9243 0x1d543a087f109b9 0xb72493c14d124b 0x13aa494c2b701aa))) (q (q (w 0x1fc2495c6930b3e 0x24be3e5892d90ba 0x1d54498c85d0f51 0xadc0a482fb1267) (w 0x214249bc0d5126b 0x24ee405893990a6 0x14f42d8893d8d96 0x1ddc0f8493f8c66)) (q (w 0x250600187210e46 0x250e33c86830c39 0x1bfa4a2c1130291 0x1d524a3c6770cfa) (w 0x252e26c8949925a 0x1ec4377866905f5 0x1fe439c873d10c2 0x19bc26c494d8fea)))) (q (q (q (w 0x2546075800a929f 0x254e26484cb005a 0x255636f867d0995 0x1b7a4abc2b705f5) (w 0x127425c49598d72 0x4a434984ee92b7 0x257e07a800a92bb 0x217442d496181ca)) (q (w 0x47c092800a92c7 0x13b433b84f292cb 0x13ce06682dc89db 0x5c24b3c66f067e) (w 0x25624b4c2c9058e 0x19cc36f496b8e16 0x25be0e8816092db 0xe5e1c683970495))) (q (q (w 0x1db24b8c1cf02c1 0x1c3c371476d90a6 0x3e426549738d72 0x25de42e87e492eb) (w 0x211c3b749798fe2 0xb640c0897b8f46 0x1d0441f867085b3 0x1f024bec7e5107f)) (q (w 0x1c2c46c497f90a6 0x1c6446d49818e26 0x1f624c0c981121e 0x1ae437149839096) (w 0x25ce1b08972930b 0x216c4c3c85d1011 0x12ea4c5c5b51313 0x211c3d1498d92f2))))) (q (q (q (q (w 0x1cf440785b4931f 0x25c446849918f8a 0x1fda4c9c16103a2 0x1e7a4cac82d107a) (w 0xe4c46549979262 0xe9c18449998736 0x17924cec2191337 0xe9c186499f8cd6)) (q (w 0x214c3f349a18d2a 0x234a4d2c80b1347 0x261c3f849a78c5e 0x1cdc40585b6930f) (w 0x1fc426b49a98fce 0x261c26b49ab8e82 0x1d0442d86f0935b 0x26c6408880e935f))) (q (q (w 0x59a4d9c97f0f41 0x22f218cc5170632 0x1baa28bc8db1342 0x211c3f449b58d5a) (w 0x60425e876f136f 0x1cf43d282de897b 0x164c27749b98fda 0x26f633386ea9377)) (q (w 0x1b824dfc6ad0dd9 0xdfc37749c18d72 0x1efa4e2c6ad1387 0x212c3b149c790ba) (w 0x1d043df83b68ec7 0x1d3c08c49c990b6 0x145428785b28233 0x16ce49887be8a1f)))) (q (q (q (w 0x226a3a7c1f30495 0xba24e5c89501f2 0xaac12549cd8cf2 0xa0c13f82f8939f) (w 0xa0e0e281a284ff 0xeda4e8c2b705bd 0x1cf43b849d38b66 0x27560fd82e68ee3)) (q (w 0x275e45c80f911c9 0x10b43c788070fbd 0x1a3435249d98486 0x277610b830e93b7) (w 0xba24efc68f0d49 0x278e07689e1858a 0x1b8a4f2c0ed0015 0x1cd43c849e786c2))) (q (q (w 0x129c26547918486 0x27ae34a830c93d3 0xc224f6c92109ad 0x85c02a49ef842e) (w 0x27ce1b686e293e3 0x25724fac6bd0495 0x3cc457495d8b46 0x132a457c9cb01e2)) (q (w 0x15ac21a49cb8ada 0x1cd43a949f78ab2 0x27e6130824a8ea7 0x1e924fdc8530f41) (w 0x27fe3f689fd9022 0xadc4dcc9b90975 0x208441e87ea9403 0x28162f284bb1407)))))) (q (q (q (q (q (w 0xb24503c1690175 0x86434c86229413 0xe7e1cf824a9417 0x1bc24e3c9c710b5) (w 0x26a425f49c99392 0x283640887ec9353 0xc32507c70b0d45 0x21744134a118726)) (q (w 0x284e35986ee904f 0x285633b8685061d 0x12ea50bc6bb0a4d 0x1e3c1214a198cde) (w 0x1cc612687310f1f 0x27ca50dc6890d49 0x7cc11d4a1d8ace 0x19cc3714a1f8556))) (q (q (w 0x288e49084d89443 0x602512c7370f55 0x1a6c1874a278a82 0x4ac090800a9453) (w 0x28ae2d983b28243 0x28b63a087a905f9 0xb74517c98f10a9 0x3342a0834d0d9e)) (q (w 0x28ce42388549463 0x279251aca2f0d9d 0x150436749e58202 0xbe4498884e946f) (w 0x28e6356837f0d9e 0x239251dc37f05f1 0x28fe3678a3d8a72 0x290614782890795)))) (q (q (q (w 0x290e07780e30015 0x29161bf8a2b05f1 0xecc4bfc97f10a1 0x42405e815e948f) (w 0x292e07781629493 0x169a526c4530c8d 0x68423985218a42 0x6e452245a78352)) (q (w 0x19bc16e4a4f867e 0x10b44c1883694a3 0x29561c08a538ca2 0x1cf443087f913d9) (w 0xbe43d687b10e72 0x1fd24f6c37f0afe 0x29664308a57908e 0x19a433789c309ae))) (q (q (w 0x1a9a4f6c57f13da 0x1f3a52dc6110d16 0x297640687cf908e 0x29862da8a5f884a) (w 0x1eb2531c6b90dfd 0xbe43d6c861108e 0x21143944a658dde 0x29a6001878b14cf)) (q (w 0x17cc2fb826b0c8d 0x99c135823a94d7 0x1a1a537c64714db 0x131c1774a718d86) (w 0x7ec2fa85f70db2 0xd641b5824a94e7 0xc53387da86b3 0x71c4b44a67885a))))) (q (q (q (q (w 0x25a618681a90356 0x16dc53ac93b0d9d 0x29e63a782ea94ef 0xbaa53dc2b705b5) (w 0x15fc26b4a7d8582 0x1f9c42987cc94ff 0x2a0e28586a69503 0x2a160b6855b0a4d)) (q (w 0xeda543c2c30495 0x18f42fa4a8986fe 0x2a3635e86869517 0xcbc1744a8f8596) (w 0x2a4e33682f89523 0x92a54ac2b705f1 0x9ca1adc35b06de 0x26243774a978056))) (q (q (w 0x68c19283aa9533 0x1cd439943ab8352 0x1d1c42487d68e67 0x99c5264735885a) (w 0x2a6e2fa823b0bee 0x19ac2f04a9d83f6 0x1cdc3f3881d096e 0xe74134824a903b)) (q (w 0xb0448b82eb05d2 0x3ec074800a953f 0x2a8e496884e9543 0x1ec43fcc8110ff1) (w 0x278607489e0954b 0x92a553c9190016 0xebc48d4aa9858e 0x213c43085b10d9e)))) (q (q (q (w 0x1fd43a087391012 0x1ab424e84d70fe2 0xdfc54a47f58a72 0x2ab635d86869557) (w 0x2abe29d80db0971 0x1844558c68b0d45 0x2ad635686ce9567 0x1bfa55bc93b0b6d)) (q (w 0x26b42d84ab98b46 0x2aee1ee88d2935b 0x1b3a55ec49d09ad 0x26cc1d94a47948e) (w 0x16c2560c2dd157f 0x261c2d84ac394ea 0x2b1e239840a958b 0x1b32564c6c10495))) (q (q (w 0x2a9417e497f92fe 0x44c15b84dd1597 0xee2567c57f159b 0x20443e94ad1853a) (w 0x22f456688ac8fa7 0x1d7e39f875e959b 0xf4c569c363072d 0x12fa56ac1c907aa)) (q (w 0xf7425b4ad787ba 0x2256067889495b3 0x12fc56dc9b710a9 0x17dc31883d70d96) (w 0x199c25c4add8bea 0x21543f68adf8d9e 0x1e8c3d287390e7a 0x1cac394800295c3))))))) (q (q (q (q (q (q (w 0x2b96197892895c7 0x2b9e39c87e90971 0x1b3c16e88550cde 0x25e453f4ae995c2) (w 0x692575c49d0972 0x16a42854aed82d6 0x3541a08ae895df 0x2bce3c8883a95e3)) (q (w 0xc3257ac4410d95 0x2be610e8af79552 0xb9a57dc0bd097d 0xc9c3434afd8582) (w 0x92c57c82c715ff 0x1cfc3d94b01843a 0x2c0e162800a8f67 0x92a582c2e91232))) (q (q (w 0xeb438f4b07842a 0x2c2e0b5818c9613 0x22e44e8c0d513a1 0x215439c87a3118e) (w 0x17dc31881e90d96 0x1e8e29c86ad0be6 0x274439fc73f0f4d 0x2b7425f81e90fde)) (q (w 0x14e435688b901aa 0x1e8e46387a307ae 0x1ca400181ed11fd 0x42c121878b0e56) (w 0xbf44e88385021e 0x1cf43d487a505f2 0xadc3f287ed0e82 0x1ab457483390696)))) (q (q (q (w 0xf2a39ec53901aa 0xf7447f47a78562 0x81c39e84bf0fdb 0x90a39ec53901aa) (w 0x1cf44634a6994d2 0x184410c87a31172 0x1b2a39ec88f0c2e 0x114c1f747a38c62)) (q (w 0x17dc587c025161b 0x2c460fd8a9d0bea 0x1b1425986170c22 0x29742db4b138e7a) (w 0x2c463628b10962b 0x19a458bcae105b9 0x2bc41a080d51633 0x14e458dc8d715e3))) (q (q (w 0x243258fc8b9163b 0x2c4458f8b218e26 0x223c30b86111626 0x235a588cab30966) (w 0x2c7e4868b138e26 0x223c1678af10e7a 0x90a591cab30a72 0xdf45494b258f16)) (q (w 0xcd40f782430bca 0x1abc36586cf04ba 0x1ddc402878b0b16 0x1ca439187270e56) (w 0x42c00187210e4a 0x17420e8219118e 0x16c40a7814900be 0x1d5c40588551042))))) (q (q (q (q (w 0x1cdc39c873b0f52 0x1fa43f584810e82 0x12fc4d487e50fce 0x14e410388ff07ba) (w 0x2b6c25c458b837e 0x2c7c269858a8e4f 0x1ca63ed842c8b17 0x92a395c35f154d)) (q (w 0x1e4581473b86a2 0xe5c0f9827305ce 0x21dc15881d30796 0x22940d989a90916) (w 0x1b2c19786310e56 0x1fa439c8855147e 0x1cf438f87ed097e 0x16a42c586e90d5a))) (q (q (w 0x1b14259888f00a6 0x2c8c5888ab30a72 0xda41ab824a8b17 0x2c0a39ecb050e57) (w 0x1e2e17782e903f2 0x29e23edc72b1149 0x1e2a190c67f0642 0x1f6e02982150fb6)) (q (w 0x214425b86670d9d 0x107a3f4c7370fce 0x1f6a3f6c5b714ba 0x162c45c80cf017a) (w 0x240a2c5c88f1646 0x242a3edc9010e16 0x29e64868a3f8e16 0x29e45594b038d46)))) (q (q (q (w 0x2c460128a6e960b 0x2c12584af151d 0x26a2547c1fd03ee 0x214c3ab4b1f8a76) (w 0x248c3e64b238f42 0x1f9c50c82de964f 0xac1744b298f42 0x2cb613482e89657)) (q (w 0x7cc1628a8d0495 0x2a545128b28951b 0xf7454688b901aa 0x231c547837f11fe) (w 0x8640f4820711ae 0x265c51d4a25842a 0x2a546c2b713a2 0x185c029868b144a))) (q (q (w 0x231c54688b8944b 0x86451281f911ae 0x2acc38c86a709be 0x1844103868b03d2) (w 0x2896447858b160a 0x8ea546c0d505bd 0xedc02b8a8f853a 0x1d043aa87bf029e)) (q (w 0xdfc15b8a3b0f52 0x235c46381bf01aa 0x2c1410c8a25040e 0x22e4308888f0b16) (w 0x2cbe38c86a29653 0xecc15a832f05cd 0x1ce43d487c31476 0xdfc3aa87590e82)))))) (q (q (q (q (q (w 0x1e2c1b688a48e73 0x1a1a598c0bd019e 0xab412586bd0586 0x15c030823b10ee) (w 0x6fc39c8b31029e 0x1a9c46b88c709be 0x185c02982071652 0x2894447858b160a)) (q (w 0x184459782150432 0x274c51d47398d16 0x20f43e849d386fe 0x2252512c75b0fa3) (w 0x2dc166489581aa 0x2c1654084ba816f 0x216c51d86691385 0x5ac1964b298f52))) (q (q (w 0x2cce18885b69663 0x18fc2fa4b35829e 0x6fc0d98898966f 0x2cee33486ee9673) (w 0xa59ec9a30ead 0x242a390c7230e42 0x1e7a2c5c58b0e72 0x252426d4723925a)) (q (w 0x1ce624e8113128a 0x16c24a4c53b0b61 0x2b2c26d4b3f8366 0x44c5a0c2b71597) (w 0x1fd62bf87f49687 0x5225a2c10909b9 0x12e25a3c4b9167a 0x1a2c5414b49967a)))) (q (q (q (w 0x2a0e25986110b52 0x2a0a5a5c5a90e3d 0x74c1e5458b8b16 0x1d043f884da9507) (w 0x1d625a6c4b90fca 0x2d3e3e18759908e 0x2d4e1db8b518292 0x2d562bf8ac514fd)) (q (w 0x53c25f84190b6d 0x2d6635c870096af 0x53a5adc49d14fd 0x162c4724b5d80be) (w 0x2d862bf88ec96bf 0x2d8e05e85290995 0x11445b2c5570869 0x2d925b3c4cd0996))) (q (q (w 0xb426485698ad2 0x13bc5b380ab0016 0x1a2c20184f9094e 0x2d962bb8b6100a6) (w 0x1efc1d9833f1171 0x231c1bf8b290e82 0x1c645b288a51672 0x2ca638c88d7040e)) (q (w 0x15b44a984a711d9 0x231a4a9c0531652 0xfcc4a98acd13da 0x8645af8b65040e) (w 0x254e4478ab30e32 0xfcc46389ed11d9 0x22b456788ce93db 0x254c27c89ed117a))))) (q (q (q (q (w 0x223c10383f30432 0x29e45af8ab30e32 0x1e2a467cab30d8a 0x14c4f2821506b2) (w 0x2a467cb5f119e 0x1a1416284cf004a 0x7cc13182eb0476 0x2a4a9c9e50f16)) (q (w 0x1a1c0fc8acd8956 0x254c54389e505d6 0x10bc219873d0aea 0x1a9c19084f90816) (w 0x184434582150f16 0x254e02989e50c2e 0x254a543c8090b61 0xbf24a9c8cf0b52))) (q (q (w 0x17da594c4db0cde 0x19bc26d4b6587da 0x1ea43f88b2896cf 0xee45a7814c8f53) (w 0x1ea608987a89653 0x2da6356837f148d 0x162e2c5895311c9 0x254e10a872b154d)) (q (w 0x53a553c3a70e11 0x28ac54a4b6b81a2 0x2dbe27c86a696db 0x2dc65af86110d16) (w 0x23b25b9c1690315 0x81c4478b71159e 0x26a567c8c707e6 0x19a43674b7180f6)))) (q (q (q (w 0x1cdc3d0885105ba 0x1d8642487608e6f 0x1a2c0298b6f0815 0xd045b647a18c22) (w 0x1ea420188ec90a3 0xfcc367884f0e82 0x1f7c3988ac88e83 0x14f4296842d042a)) (q (w 0xde438486ab0e82 0x1a2c428837706fa 0x223c0df8619040e 0x1c7c239845d0682) (w 0x2d7c46785a90f42 0x27f416e4731918e 0x29e23a0c1490eba 0x2c8446b8acf0e62))) (q (q (w 0xe4c2d34731959e 0x13744c385b48f43 0x2146512814c8f53 0x1b0a467c2b50619) (w 0x2c0418682470dee 0x1a1a123c67f0cfa 0x281a37bc4ab0592 0xe8438449fd81d6)) (q (w 0x22e2512cac90496 0x1a8c2c582190e62 0x1a9a2c5c6110d16 0x184434587318a0e) (w 0x2e42584acf8b16 0x2d7e28086a69603 0x2db62c586110d16 0x102a5bac4b10d0d)))))))) (q (q (q (q (q (q (q (w 0x81c4f64b7796be 0x235a4f6cb6d0432 0x27b43518b798e32 0x1a2c58186110d16) (w 0xadc52749ed8c22 0x27b64f6890a949f 0x2c5a581c1cd02c1 0xb6a58bc34d01b6)) (q (w 0xc0c5ba4abf957e 0x71414185a702d2 0x1b0c58086868607 0x169c0d18325016e) (w 0x2c040e78b4a9603 0x1404205843308ee 0xb3c36285a900a6 0x2d7c56386a70966))) (q (q (w 0x2bcc3284b4b80a6 0x1a2c10c8b4a95e7 0x27b42c586170c22 0x6e43d088cc9697) (w 0x15041a68ac3035a 0x11dc12383031136 0x1404205843308e6 0x14c34587310d4e)) (q (w 0x162c2d486170c22 0x226a123c9ed0d8a 0x73c0e288cd149e 0x102c21984771602) (w 0x1cc435388bf0a02 0xb3c2d48053040e 0x11cc0298b768607 0x184434582470606)))) (q (q (q (w 0x1ab4362858b0c2e 0x13ba123cb4b13da 0x2d7c46e4303894e 0x2d2c123857f159e) (w 0x91e2c586110d16 0x1a1a3d0c2cd14e1 0x2bfa195c32b0652 0x1e8419581a70646)) (q (w 0x11dc093811f0962 0x14040a9840b0866 0x14c3458acf0d4e 0x1b142c586170c22) (w 0x54e12382cf13da 0x54c02984e9158d 0x7145804153848e 0x2b2c58b81091152))) (q (q (w 0xb3c36283f3040e 0xadc47488f1093a 0x23a429c85a91196 0x10cc23984770432) (w 0x1cc435385010816 0x1844029868b02a6 0x54e4f6858b0c2e 0x91e21689831009)) (q (w 0xdca274c2910129 0x994512431f863e 0x1c404e80970512 0x2a1b9c1ad04cb) (w 0x56c0b487a180de 0xadc56581090346 0xfcc10383a710d6 0x21aa4c1c0531486))))) (q (q (q (q (w 0x6a408481271682 0x11dc1b988691306 0x81c205847308d6 0x23b424e805307e6) (w 0xdce0e081b9035a 0xdca435c291011d 0x1a2c2c581530c32 0x11dc0e6826486e7)) (q (w 0x14c205847308d6 0x1a2c2c581530c32 0xf742f988fe84cb 0x1b4c25b863107ae) (w 0x204442988570fce 0x122c2db880f1016 0x14e430b861110ee 0xdcc13289ed0682))) (q (q (w 0x136a132c8ed093a 0x1f9e1808373954a 0x54c389826511ad 0x99639888e482a7) (w 0x54c2c586110d16 0x162c308868b16be 0xefc3c541539172 0x290439e43bf80a6)) (q (w 0x12c4195817106be 0xefc0d381a9023e 0x1b142d4871f039e 0x11cc21989610e62) (w 0xefe029840b08ee 0xefa39dc35d0e75 0x1a2c30881530c2e 0xefe4f68b6d0b16)))) (q (q (q (w 0x1e8239ec26906e9 0xbac11d87a1858a 0xefe58983be901f 0x92c1348263101d) (w 0xc8438f8709063a 0xefc1d6878b042a 0x54c4b0840b08e6 0x1844029868b16da)) (q (w 0x1b142c585a90c32 0x1aa20a9cab313da 0x12745a142698a12 0x162e4cb82dc877f) (w 0x140c47883bf11d1 0x86446586a709fa 0x18441f9868b040e 0x17d21dfc15311f6))) (q (q (w 0x1424353478b88a6 0x1a2c1df8893101f 0xefe0a988fb0c22 0x22a406781b10e71) (w 0x23a410c89531196 0x296c27e850311e2 0xefc45d880f1126 0x184402983f30d16)) (q (w 0x54c47d871d11b6 0x2b6c25b43bf9566 0xee2308c3dd0da6 0x129c26648bb96a2) (w 0x260e2a38b1692a7 0x2acc1df871111ed 0x217440d43bf82a6 0xd342a38ae890bb)))))) (q (q (q (q (q (w 0x256c56d86ce93db 0x28961a680db0a8e 0x1bca520c4030a15 0x181a521c6070cca) (w 0x1cea527c4db0cd6 0x296e1e983cf0552 0x33c538c54712b5 0xf54157838e954b)) (q (w 0x13f44ed4ab3879e 0x2b1e2a384b893b7 0x1a92567c84710c1 0x17543104aff8a06) (w 0x109a580c68b0c52 0x1c744ed4a819502 0x28ce519881e93b7 0x2bf2589c59109d5))) (q (q (w 0x13aa58bc2c11656 0x12e2595c4ad0b1a 0x92a5a0c91d12f2 0x1c0a5a1c35306c6) (w 0x2d240a34b4b8b2e 0x2db655d84ba9693 0x151c393c7270d9d 0x145a5bbc6ad16eb)) (q (w 0x33c5bb4b7b8212 0x2dfe0f083d496fb 0x2e060288053061d 0x108a5c1c4750cc5) (w 0x19344ec4b27964e 0x19ac3054b858c96 0x24be4978422970f 0x2d3624e83f91699)))) (q (q (q (w 0xf4c1ea83911685 0x207e423881e9713 0x17825c5c8111045 0x2b3c4154a039406) (w 0x216e4bb885a959f 0x2d32416c83d1059 0x164c2e549778a8e 0x2e3e4bc84b6971b)) (q (w 0x572410c83d1041 0x1a9a5c8c1610042 0x1cf25c9c68b0c52 0x1cf617582e9063a) (w 0xf4a5cac0f105dd 0xd7439d83970512 0xf541578396972f 0x21c14d4b99879e))) (q (q (w 0x1cec5cb83970552 0xba25cbcb9906ba 0x2e1c26d4b9b8cfe 0x2e7e1c5824a973b) (w 0x2e8634a83950615 0xbba5d1c4f70605 0x23b25d2c0210046 0x21743f84ba787f2)) (q (w 0xfe41ee84db0bca 0xa2c4fc47f18ba2 0x27e6023862090bb 0xb9a5d4cadb0d95) (w 0x1a0c1754bab8d06 0x1cce3998002975b 0xe7a5d7c21f061d 0x9241ba439f874a))))) (q (q (q (q (w 0x2ece10182ea9763 0x1c045dac2930615 0x2ede34a86b9074a 0xb0448b828f061d) (w 0x19cc35e824b1773 0x2ef62e886089777 0x108a596cb2d05d5 0xddc1844b05960a)) (q (w 0x1f243e34bbf840e 0x2f0643283b50f8f 0xe8c18482910351 0xfe42e8860a9787) (w 0x2a7e5dc8a9e978b 0x2f1e1ca8695122d 0x2ede1608bb706b1 0x1d725e4c71d13bd))) (q (q (w 0x12c04a4b8b9716 0x2c43434bcb808a 0x75c1cb83d2979b 0x240028104979f) (w 0x2f4e027830a97a3 0x132a415c8471055 0xa3456448478abe 0xd941aa824a97ab)) (q (w 0x2f6606d8ac697af 0x2f6e5eb828d16b1 0xc225a0c49d1681 0xd1c4514bdd8726) (w 0x49c4d04bdf920e 0x1c1a5f1c2c117c3 0x2402382c7050ce6 0x12c435470787ba)))) (q (q (q (w 0x2f96347891690d7 0x1a8a05bc329016d 0x1a345b743298d1e 0x2f163138bc496df) (w 0x2dea57cc69915f1 0x36c4f64b7b8226 0x2e660e98b9893db 0x2e5a5edc3c517b5)) (q (w 0x1cbc0014b9783a6 0x1c9639280028e5f 0x90a001c72d0005 0x1e24121472d8f0e) (w 0x90e3c682428f0f 0xc6a143c793050d 0x1edc18d47898f6a 0x1e363eb842c8637))) (q (q (w 0x10b23c9c7d90859 0x1f7c21647b58fba 0x10b63f0842c8f6f 0x14623ebc7fd0a31) (w 0x20542e945198ffe 0x1f7640c85d28fb3 0x19c22e9c8170ba5 0x210c33847df9082)) (q (w 0x1ade42686b68ce3 0x1f5a3c4c8530f11 0x214c3ef47d790a6 0xa1e41e82868fbf) (w 0x14623aec8110eb9 0x1f243b945199022 0x1cb6424872c8ee7 0x1c923c6c8490f19))))))) (q (q (q (q (q (q (w 0x212c3c347259096 0x1e4e42587928f0f 0x1de23a6c8450e99 0x21143c04779908a) (w 0x1f2642287d88f03 0x90a001c8390005 0x20e43da42439072 0x1cbe403872e8f6b)) (q (w 0x1df23dbc8070f6d 0x1ef43b4477d8f7a 0x1e163de87848ed3 0xc223cec7bd0f39) (w 0xeec5ed47bd95f2 0x1f663178a9c8777 0x229a3f0c6270fe1 0x29a23f8c33f0682))) (q (q (w 0x18823fec2bb0572 0xbea3ffc2190d32 0x204643288078f66 0x1b8a40ac73d0615) (w 0x2066322881784de 0x132c26884530cfa 0xba241cc55f12aa 0x19fc3608b2d06ea)) (q (w 0x20f616282ea86eb 0x22da420c39f13d5 0xfec571484387f2 0x211626c84dd094a) (w 0xb04424c1f905d5 0x213610b800a9097 0x114c40cc8190dbd 0x253448e48538992)))) (q (q (q (w 0x2be61318bd4953b 0xf4c1e787030e0a 0x2f5634985a30736 0x2f5c1dd839907a5) (w 0xaa41578b9e8777 0xf4a5cfc3d5079e 0xeec1e74bdb8722 0x2f9e01582e68777)) (q (w 0x2fa6250849f14cd 0x26a25f5c0cf097d 0x12fa5f6c53b019e 0x2fc60a78bef967a) (w 0x109a5f9c53b019e 0x7a42f24b15962a 0x12dc05e866b05de 0x9ac3224bf5897e))) (q (q (w 0x268c4918bf497ef 0x2fe622b8bf697eb 0x19e437086e305ce 0x15dc27a4bfb8ce6) (w 0x268c50c82dc97fb 0x99c4fa4a1993f6 0x2ba24fac6e70dc6 0x13e43524ae99632)) (q (w 0x1ae43814b198d1a 0xabc154824a97ff 0x30060858ae2855f 0x592509c57b1425) (w 0xb0c5984c03814e 0x19242bb86fe980b 0x29a615e8a68980f 0x1aec2cd84ad1509))))) (q (q (q (q (w 0x12bc09980ba950b 0x2ee0748169058a 0x4743a8c0030ea1 0x302e4c485b09813) (w 0x3036295857b1426 0x303e08582bf05f5 0x1a6c160813b1421 0x304629584b69423)) (q (w 0x14ac609c57b0b61 0x1a4c2d18bfe982b 0x30663498bfe982f 0x306e38785a30736) (w 0x20a609c52f1825 0x71c44c4c1d88aa 0x115c3714c1f90da 0x308e08084ca9843))) (q (q (w 0xbe2612c0bf0e5d 0x43c6004c278cd2 0x30a64b187549803 0x1eea615c5390b6d) (w 0xe2618a83890486 0x1c223ddc6b10d9d 0x9ec3764c2d8d26 0x1c3c4e04c2f84f2)) (q (w 0x1e34417863a9863 0x30ba61ac2551867 0x309e13c8277184e 0x2ffa3f1c78d0fc5) (w 0x1d4c2164c37874e 0x30e612886d28ea7 0x236a3ddc3350f75 0xf43054c3b8b46)))) (q (q (q (w 0x9ec13b8bbc987b 0x12fc1f18be8987f 0x11a43034c418972 0x30f2622c4651887) (w 0x168c3814c3d8076 0x311e35c83a70d26 0x243a3cccae30f31 0x17442f04c498b46)) (q (w 0x313624087289897 0x178261ac4451869 0x129c2674c4f888a 0x314e31886de98a3) (w 0x16042da84630dd5 0x315e1bd83b298ab 0x2a62cc5a31195 0x122c2134c5b805e))) (q (q (w 0x30c05484b898bb 0x30e612a8c388153 0x1bb262fc5df0d95 0x11442ba4c618d6a) (w 0x4e40054c63899a 0x1edc419863898cb 0x315e19a8c5698cf 0x29762da8a5d084d)) (q (w 0x12da52fca5f0b6d 0x1f0c1d94c69893e 0x2d3c0a74c6b8eb2 0x31be35e86e498db) (w 0x1bba1f0c3e10845 0xe143c74c7192c6 0x31d632486ea98e7 0x132c266845107e1)))))) (q (q (q (q (q (w 0x31e600380ed18ef 0x2b0a605cc0b1235 0x114421a4c7b8d5a 0x291a63ec4cb099a) (w 0xeca523c541068e 0x15ec3db497f92fe 0x15ec3944c7f8b02 0x127c6084c818b02)) (q (w 0x129c27c84ca9823 0x321643286f09907 0x2702643c13b1341 0x11ac24949c18e16) (w 0x296c14b873a9913 0x296e0e98b99172e 0xbaa5cbc5410b61 0xc442da4c8b8cfe))) (q (q (w 0x1a043104c8d829e 0xcbc3f44c8f89ea 0x296c43b4c9197ea 0x1efc49882fa9927) (w 0x325e4d284b8992b 0x2f9c1744c998b62 0x326e14b866097cf 0x270260ccc1914c6)) (q (w 0x12bc0054c219842 0x16c44c486ea993b 0x32861608c86993f 0xba2651c0870135) (w 0x252652c0ff0e56 0x18462e4ca7810a 0x30fe61f83b698bb 0x32a61ed86330bc1)))) (q (q (q (w 0x12da655c45307e1 0x247a656c823141a 0x24e44d1863307c6 0xdf410482f8923f) (w 0x32c610582fc995f 0x1e3c592872f1802 0x118c22f86069967 0x32de41b8652996b)) (q (w 0x32e604e801f0135 0xc2a65dc2a10771 0x16642754cbd8422 0x330612d81ee997f) (w 0x330e1f280d3097d 0x199438486490c11 0x1872662c6cf0d56 0x1a24374861b077e))) (q (q (w 0x331e1a086cc877f 0x10d2664c4750819 0x1a92665c55d0aa2 0x16d2666c68d0a02) (w 0x6e44a44ccf8916 0x334607882e89293 0x6940d18295011d 0x33563ef885e99a7)) (q (w 0x1a9266bc6610e01 0x1c4450d4cd98e2e 0x337634a8b5899b7 0xeea66fc55f09a1) (w 0x2eba1ddc3950d2a 0x18c42fc4baf8d32 0x27e602289f899c3 0x286a671c50919b5))))) (q (q (q (q (w 0x24b426c4a1b8e26 0x199c26c4ce59012 0x339667285b099cf 0xeea674c6671585) (w 0x1c6435243bb8e1e 0x33b6496891c99d7 0x33be27784730819 0x33c634684af09e2)) (q (w 0x734679c12502c1 0x4b40b04cf580ca 0x574021816299ef 0x2b0c3338ce499f3) (w 0x2ade55b86d299f7 0x2442047c08f0351 0xf2a5c7c3dd171e 0x2e1c4884cfd86c6))) (q (q (w 0x186c0a9861c970f 0x18a42ea85f282a7 0x21c144809499ff 0x2ed614b8bb49a03) (w 0x2c02681c4a709e1 0x2f4c5f24d05843e 0x2faa5e9c2c10d1e 0xabc56a4beb87ba)) (q (w 0x2a642d84d0786a6 0x18a42ea81529533 0x18a43514d098d16 0x1c6458c4d0b8d16) (w 0x343e12d8c329a1b 0x181a0a3c0cd028d 0x15ca688c4dd132a 0x341c5cc4d13885e)))) (q (q (q (w 0x34563448bfe9a0f 0xf2a68bc3dd1409 0x1c0a68cc1d3055e 0x13dc4f44d1b8e26) (w 0x24b44138a4e89ef 0x33b66768754949f 0x1bb268ec55f0dcd 0x128c6724d1f959e)) (q (w 0x348e29685791a43 0xd1461ccc390771 0x303c1048a689a4b 0x136a534c2ff05f6) (w 0x17543434d278226 0x34ae15b82dc9a53 0x34b6264802d0995 0x5225f9c1b317e5))) (q (q (w 0x6cc29d8bef97de 0x1bc5254d2f819e 0x34c60d985b69497 0xbbc17482c518b5) (w 0x34d606681489a67 0x133a69bc1bf0291 0x14ec25f4d399a66 0xdfc4a64d3b819e)) (q (w 0x15fc4a44d3d8afe 0x34fe4ff82dc9293 0x1d26a0c92d14fd 0x7ec1774d438e8e) (w 0x129c27d895c9a8b 0x351e06d82dc92bb 0x5726a4c69709e1 0x73c0b14d4b839e))))))))) (q (q (q (q (q (q (q (q (w 0x353e1bb82fa9a9b 0x1fea6a8c77903e1 0xea45a54807900e 0x354e38b86890d72) (w 0x172a50ec7171439 0x73c1e74d55891e 0x13bc23984f09aaf 0x14240f1815c9ab3)) (q (w 0x1a3427c84ee9ab7 0xb744bd817c9abb 0x20fc3cf82dc9abf 0x26ee27e89ba9ac3) (w 0x7346b1c07102b5 0x34563858d149acb 0x211a6b3c68b0d41 0x114426648478a06))) (q (q (w 0x318c2654d698996 0x1a2438986a298c7 0x35b664a83b29ad7 0x1c743544d6f8682) (w 0x1c443544d718a12 0x2b3e56786069ae7 0x1a826b3c6291acd 0x1a243514d758d12)) (q (w 0x1442774d778e22 0x114c3224d7989d6 0x4e420284ec9af7 0x129c27c8d789afb) (w 0x1a345af4d7f8d1a 0x360602784f096bf 0x1a826c1c1cb0b8d 0x255466f86770bd6)))) (q (q (q (w 0x337e030814c92ab 0x361637f8c9b0e05 0x15fc4e24d878d12 0x362e03482389b13) (w 0x5c26c6c40509e9 0x272a292c6bd0a4a 0x129c27d8d8f81e6 0x364e1cb83ca9b23)) (q (w 0x35e26cac67d0dc5 0x1f7a6cbc6730cfa 0x4940ad4d99856e 0x367602280729b37) (w 0xf4a6cfc4ab0995 0x191a6d0c233051e 0x17542fb4da384e2 0x369e69f84ba9b4b))) (q (q (w 0x1b7a6d4c4490b99 0x112422684c90cfa 0x36b603e818c9b57 0x36be2b281cb0b89) (w 0xadc6d8c37f05f5 0x191a6dac1131b67 0x12b46bc4db784de 0x36ee31686a69b73)) (q (w 0x32126dec6890d4d 0xb41774c858f66 0x17d454583ef0db2 0x2a2e0fd8b6f0bee) (w 0x52a6dfc98b0de1 0x6e41d94b3d967a 0x370e20684ea9b83 0x27a26e2c21b046d))))) (q (q (q (q (w 0x13ba4f4c0f909f6 0x86411b4dc7895a 0x372e34786a69b93 0x1a92553c695154d) (w 0x141c3524dcd8e16 0x17842948c529b9f 0x374616a87de98a7 0x13226e9c6850619)) (q (w 0x8641874dd58abe 0x376607c82ea9baf 0x1cc26edc1d102b9 0x1a6c1814ddd8d1e) (w 0xc3415a82dc8607 0x378631286a69bbf 0x378e0fd80e505d5 0xcb26f2c1dd02b5))) (q (q (w 0x7ec53e416f82de 0x37a626385f69bcf 0x25126f5c3410765 0x253c17e494581aa) (w 0x30161d08c049bdb 0x13b427784071939 0x16ac5324c9d8d2e 0xdfc3568a451472)) (q (w 0x37be14686629473 0x37c60fd82c305cd 0xc2a4e7c2a5139d 0x1a5c2054df38d32) (w 0x10b26fac61d0c3e 0x27626fbc4450a1a 0x1a826fcc383070a 0xa041064dfb8a06)))) (q (q (q (w 0x1ffa6fec6070c16 0xd6c6374dff8baa 0x3743994c6f8496 0x14e43f44e018192) (w 0xc9619281709c07 0xbea66ec39f19b9 0x24b44988113129e 0x381e18e824a9c0b)) (q (w 0x382637186df04de 0x354452856d11c9 0x1ecc3f74e0b819a 0xac01082309c1b) (w 0x1ff63fe82dc9c1f 0x32fe34984ad197d 0x28da0d1c3250345 0x1b3a192c6ad069a))) (q (q (w 0x18ac6ff4a378696 0x35466a88b249bff 0x1982708c25b0da5 0xb6a709c29908f6) (w 0x24e44fd834b1c22 0x1f8624e87e09c23 0xfe45e2899509b9 0x15041a38ac29c2b)) (q (w 0x2ece07a8bb29c2f 0x522193c3271799 0x98c7074bcd98d6 0x383e1c88cbc98d7) (w 0x179270cc3f90c15 0x4044244e1b87ba 0x387609e89dc9093 0xbaa4dec9bd09b1)))))) (q (q (q (q (q (w 0x184c27a4e1f8d0a 0x1eb43764e218d0e 0x336a712c37f1c47 0x1c7c3524e2789fa) (w 0x38ae05e8adc9c53 0x38b63ef87f31a4d 0x376639886791bb1 0x38be356857f0dd5)) (q (w 0x16da4adc53912b5 0x73c6c94e318916 0x38d60d7814e9c67 0x38de30e84750815) (w 0x38e6095806902b5 0xb6a71dc2c70615 0x142c6e54e3d8e7e 0x39062b386e29c7f))) (q (q (w 0x1732721c67d099d 0x10e42a74e4588da 0x117c3338a7e8a9f 0xb1c5984e4798aa) (w 0x392e13386449c93 0x58a726c53915d1 0x19fc1864e4f80de 0x374e6e984ee9ca3)) (q (w 0x368a729c02f07dd 0x129c6ae4da388b2 0x37363448dcc9abb 0x36aa0a9c68b02a5) (w 0x1a344dd4dab8896 0x346e3448d1a9377 0x3872694c68b1a51 0x1ae41ba4e1d8d36)))) (q (q (q (w 0x247e2a1891e86eb 0x3082678c00919e1 0x6e45234c218d72 0x30663498c18948f) (w 0x2fb26d0c2a51b41 0x1a5c7104bed8366 0x2a2e3178a8a9c43 0x125e24c842f092d)) (q (w 0x126630f86750c45 0x31e230fc2c51bc5 0x1c2c61046238956 0x14ac29b842c9843) (w 0x30960658c2498f3 0x1f226f1cdd10975 0xa1418a8b25170a 0x1b2c48d86eb04ba))) (q (q (w 0x24e43ef87d710c6 0x29448e87f30ff2 0x29624e82bf022a 0x97414283151649) (w 0x218c365891b0dd6 0x136c3f987f91272 0x1d3439083fb022e 0xc54639474d8e96)) (q (w 0x218c365891b04ba 0x1f5e3f987f91272 0x213c365825d1649 0xbd418a8385107e) (w 0x37c0ba851898e7 0x218c3ef82d3085a 0x1f7463986ef10be 0x1f5c26b83f507f2))))) (q (q (q (q (w 0x44c571872f0e66 0x18e20bac74d022e 0xe14169c72d105e 0x1b2c48d825d062a) (w 0x1fcc3fc893910c6 0x12740528175123a 0x2961ec83df07ba 0xbd439987dd107d)) (q (w 0x246c1fd83f9022a 0x24b44b184d709b2 0x1b3c05284b882eb 0xf7c0ba884f0fca) (w 0x2bca052c49d07ba 0xfe418a838504ba 0x1bac36586cf07ea 0x258c42b84d71236))) (q (q (w 0x12dc3f28a0d125a 0xb7a052c49d014a 0x2a0425b417583da 0xbd624e83dd04bb) (w 0x1b9a28cc70d14c5 0x24b46f6474d88a6 0x43426d47d79262 0x30da3eec3f9094a)) (q (w 0x33b40a44c378d2a 0x33b607a812098e7 0x2b1a6f6c1131699 0x19a433786cf15b6) (w 0x395e3cc82a29cab 0x9ec13c8a930c11 0xbc2f783f09527 0x3966034800a8bdf)))) (q (q (q (w 0x174472dc3f90c0d 0x1a410b82369cbb 0x4b4091800a9cbf 0x4341ff8a669cc3) (w 0x1622731c91d09ae 0x136a2c4c793100a 0x7140b8480587f2 0x12da732c1a90356)) (q (w 0x24e44d1854315ea 0x1c843a580de95eb 0x48c072815c81bf 0x39a60848e149ccf) (w 0x39ae07c806f1a99 0x39aa736cda30061 0x195c24c4e6b8a0e 0x39c624588769cdf))) (q (q (w 0x2a739c2130461 0x8bc6a64e75823e 0x39ac6c5800a9cef 0xf0c11581629cf3) (w 0x7ec3118e789cf7 0x39e607c85071cf6 0x1a44e78e730495 0xd741a882c50016)) (q (w 0x39ac07c82ef05d6 0x3e41128d4c9ce7 0x33e2112ce730a0e 0xba4162800b039e) (w 0x35362838e6b01f2 0x39e2735c6490535 0x39cc1128d4d1cee 0x28e2112c0f90a0e))))))) (q (q (q (q (q (q (w 0x171a51cc2b70682 0x1c2c5314d4d9c8a 0x32ee0dd8cba9c8b 0xdfc15b8c950761) (w 0xa541368e06992b 0x69414181890316 0xbe401d811a84db 0x16144ec411b85f6)) (q (w 0x123c21a42958b06 0x1c3461b4e078922 0x39ce34084ce986f 0x39de2da84390b61) (w 0x372a4ddc13b1375 0x39ee47f8e798c5e 0x39f627c8507110d 0x39fe03482170471))) (q (q (w 0x3a06316862f11f9 0x3a0e46e85011109 0x2392742c64b1209 0x3a264478e878a0e) (w 0x3a2e3978783041d 0x153e2a787b51005 0x3a3644b8e791141 0x30f439787830419)) (q (w 0x39f4741420d8146 0x18b45d389049cfb 0x3a3e4a1830e9d07 0x1872748c0d51581) (w 0x3a4e2ea82190c56 0x3a5643287c70765 0xca435186891195 0x3a663448e449d2f)))) (q (q (q (w 0x336274dc8cb1192 0x14ac64c4e9d89fa 0x1a40b04c998af2 0x345e2e88d169d3f) (w 0x3a86344868b1211 0x299a751c11318e5 0xf8c051803d08be 0x135c48e85ad0036)) (q (w 0x295c4d884b9096e 0x217c43088631346 0x107a00dc57f093a 0x2e5a22fc48107ea) (w 0x2d0c5bf4b978372 0xe147118a9496ff 0x1d32711c2090c9a 0x18cc4ec474d88a2))) (q (q (w 0x8e401182329d4b 0x3aa633f86de9d4f 0x354755c0cd1135 0x289433489829d5b) (w 0x9c4137818e9d5f 0x3ac6583849884e3 0x5c2593cb270bc1 0xc0a05cc0b90a46)) (q (w 0x20042a54303825e 0x644a045238f1a 0x17a22a5c2db05ba 0x1c9408c42d785ae) (w 0x91412483708233 0x86c20386209d67 0x15e43944eb58d2e 0x9ec3284eb78afa))))) (q (q (q (q (w 0x3aee1088aa89d73 0x3af63478309061a 0x21061848ebb1081 0x351a75fc39f0e11) (w 0xf645334ec1867e 0x375e34c8dd69d87 0x3b1633d86830659 0x3b1e15b811305f5)) (q (w 0x102a729ce530be9 0xa041074ec9808e 0x1ab42bf80a49d97 0x58405581629d9b) (w 0x2e2e5c585e09d9f 0x370a768c75f0295 0x370e3468d7f094e 0x3b4e38986890e01))) (q (q (w 0x1f5a76ac0f702c5 0x44c26e4ed78226 0xc4c1f98b449db3 0xbf43378d26968b) (w 0x3b76077815a9db7 0x137276fc12f02c1 0x1ca2770c57f1a7a 0x2b8c06f85330a8a)) (q (w 0x14ce50a84ee81bf 0x8da2a2c01903dd 0x1a245074ee383d2 0x3b9614289d8941f) (w 0x3b9e198833d0f21 0x24b44b189211221 0x26ce4d983b09dd3 0x2e1a775c53915e1)))) (q (q (q (w 0x45c5ce4b8787f2 0x6fc1db4b9d8802 0x38c08f8d649ddb 0x1abc29886ca9ddf) (w 0x4ec50a84f49de3 0x3bce33c82e6942b 0x2e1a6c0c0531b01 0x10325c3c92d104e)) (q (w 0x14046e54ef580a6 0x28ae5158ec69def 0x1bc277cc0f905d1 0xdfc69e894f1022) (w 0x1e0a77dc57f0226 0x299277ecdfd0e5e 0x34f4770894f0c0a 0x44c1bf8efb0afe))) (q (q (w 0x3bfe0f482e29df7 0x20ac488866b1cb5 0x15fc717886114ae 0x396e2bf85ac9c5f) (w 0x2042780c0d51431 0x2714408c94d129e 0x2b624a6c37f0226 0x3c163658f0395b6)) (q (w 0x12ea026c04d0819 0x3c2606a8f0787ba 0x3b62785c32f05b9 0x42c0a44ed98afe) (w 0x179466085e09e1b 0x160432586ea9983 0x3541ee8a189e1f 0xf742988c689e23)))))) (q (q (q (q (q (w 0x128c2c184d698d3 0x1f8c2464f1387f2 0xb2409889fc891b 0x1743cc47e38956) (w 0x30223ccc2a300be 0x150c36540a98152 0x434088873293fb 0x3c5e0df8dea9e2b)) (q (w 0x107a59fc541167d 0x14dc2db4f1987b6 0xe401b8eda9e37 0x1e1c3bf40398226) (w 0x1184232841e9db7 0x2e8e09d8ba29e3b 0x2e8a76dcedb041d 0xdec3c74ba38d36))) (q (q (w 0x127457a4f1f8702 0x38661038e189e43 0x3b72791cc151865 0x45c5714edd80de) (w 0x2e761058b9c9e4b 0x3c9e13e82850c11 0x267a08dc7510235 0x374571475187ba)) (q (w 0x30de2cb8c36933f 0x313e1f18c4f096d 0x310e73183ff1885 0x161426b84671369) (w 0x2b8c62187289cc7 0x310e413892d093a 0x200e3da88030a99 0x3c1a794c79d0545)))) (q (q (q (w 0x18d43664f2b893a 0x3cbe78a8c789e5b 0x1b32798c6ab0dd5 0xdfc3764f338d62) (w 0x1ade35b883e9e6b 0x104626d84110295 0x12ea79bc16b0341 0x1cca208c49d0822)) (q (w 0x10b279cc42d07f6 0x3c842164f3b87ea 0x3cf62c185850d5a 0x3cfe19e81eb05c5) (w 0x3cca796c3451e59 0xfd45334f33866a 0xe441254f4187be 0x3d0e18683918716))) (q (q (w 0x1bbc23386b30859 0xc543774f458de2 0x30dc4814f478d6a 0x1e327a4c8c311e6) (w 0x10fc2a6880107ea 0xfe43db85d28a9b 0x1edc35b480187ea 0x1ca235bc3f51002)) (q (w 0x3d027a5c5430a62 0x20fa7a0c3d907f6 0xe5438142d185a2 0x195c28c4f4d8d2a) (w 0x5dc1d945198d22 0x28c08c417782f2 0x5e673a815c8233 0x3d3e0ed81e3113d))))) (q (q (q (q (w 0x1e3a7a8c1370611 0x7244524f5386fa 0x7244344f5591ae 0xe3a60fcc1f03a6) (w 0x3d5e1e983d506ba 0xaac39d838f079d 0x20127abcf57054a 0x75c44f4f5992f2)) (q (w 0xaac1c74f5b8392 0x152a7aec3cf07aa 0x368439d4f5f9c22 0xe9c4204f6183f6) (w 0x268433f87029083 0x3d8e34a8127074e 0x144c622cc450b11 0x273c1e545138cca))) (q (q (w 0x3d9e4e783d29ecb 0xe2c4e7438f871e 0x2f6a1c5c3d5079e 0xe2c1aa8bd7139e) (w 0x3da61d4824a97b7 0x49404581a30351 0x22ac06a88808347 0x3db661e8dfc9ed7)) (q (w 0x1b4a7b7c0770061 0x19a416d4f718682 0x3dd63158da49ee7 0xb6c2a5824f0761) (w 0xcc419e878e9eef 0x3dce7b986ce9ef3 0x844005872b1231 0x268418581370262)))) (q (q (q (w 0x229c1608695074e 0x158e2b184349ef7 0x136a7bec1bb10d1 0x17927bfc11707f6) (w 0xea45ff4f818ba2 0x3e0e17583590cf2 0x22e27c2ce130351 0x21fa7c3c88f01aa)) (q (w 0x21fe44a887d01b6 0x3e260e281d1113d 0x3e2e0e281cd10d1 0x2b8a7c6c55b0869) (w 0x7ec7ba4f8f9efe 0x14e42a185889f23 0xd8c1c745898a1a 0xd8e38a8f5d06a6))) (q (q (w 0x5321c7c0870129 0xe94704405980b2 0x27be09589ee8e2b 0x62c03d816b0495) (w 0x39927c9c35b031e 0x384e70986610866 0x3d321b1c1cb06c5 0x7ec57e4e658cfe)) (q (w 0xe8c1ce824a9f2b 0x3e662e88dfc9f2f 0x33f27b2c16b1ec9 0x37408c4cfd8556) (w 0x3e6e0f98afc8233 0x19fc10c85a519ad 0xe9c4d0899b1ec6 0x83c54a4cd78d2a)))))))) (q (q (q (q (q (q (q (w 0x9b60b4826c9ec7 0xf327cecaa110f9 0x26644f54f9f86ca 0x375a4ccc10916f6) (w 0x9f41074b7b8582 0x34c7bf87329f43 0x75c5ed4fa38186 0x1a46cd4fa58e36)) (q (w 0x9b608f826c9b37 0xf547d3c2ab072d 0x273c5e74fa99aae 0x3b0a5e7c36506aa) (w 0x4dc0054ec387be 0x1cca7d6c1311f57 0x2a7d7c0c301a6 0x18ac11b4fb18262))) (q (q (w 0x17446274fb38436 0x36927dac9231346 0x2e0c7494da583f6 0x241a749c6991bfe) (w 0x56a7d2c8d51f4a 0x3ede05e80db1f12 0x92a7dcc25b05b5 0x3d92576cf9715da)) (q (w 0x30bc1d84f659686 0x3745718f4a9f77 0x3ef625d84b70192 0xe1e3c387b9070d) (w 0x1ee675382050465 0x1ca27dfce9f0015 0x95c0f84fc18f02 0x2a5476586f09f87)))) (q (q (q (w 0x3f1e1528b429f8b 0x76c1c5c38b1712 0x3f2e284815c9f93 0x376a7e6c22f02c5) (w 0xb0440a4ddb824e 0x3f3e2848dda902b 0x2cb43958f971979 0x3f46160868f05d2)) (q (w 0x3f4e40289951789 0x38de3168e370c41 0x18847eacb830c39 0x3f663e684229faf) (w 0x29f454f81f91f59 0x3f2a7edc0bd0d1e 0x18bc6bb4fcb83ba 0x3f7e31786a69fbb))) (q (q (w 0x2e0a736ce6d0bf1 0x3f8e1848fe1852e 0x175c34380b50015 0x72438e838a816b) (w 0x3f6e7ed88b89fcb 0x200a707ce0f0e75 0x1cac7cd4fe7887e 0x325a7f4c3a31f2e)) (q (w 0x127464bc9490a76 0x1ab41a38b749fd7 0x209c42b8cc496eb 0x2d043f28a0d0aee) (w 0x3eaa662c547158e 0x3f467e880e901f6 0x3f467e88fe917c9 0x102a7f4c84d061d))))) (q (q (q (q (w 0x1a9c24c87171482 0xb045968f969fdb 0x86419080b49fdf 0x2f4c18580b58422) (w 0x29f417481f91fde 0xc8634782c11bce 0x31ae1838c6b1f2d 0x3fbe24e8b751149)) (q (w 0x8441ac8ff19216 0x41458b8c6b0616 0x12cc19080ab19da 0x3f4434782c11fb6) (w 0x2c45dd86869fe7 0x3e5408281f30bae 0x3fc41ac8b1715fa 0xc3c10b8a9f12c2))) (q (q (w 0x12cc7f98b7b1772 0x3f4434782c11fb6 0x2eee095800a8163 0x240c7f8cd171211) (w 0x18b47f68e969fe7 0xe7c1ac8bb51fe6 0x134c259830b102a 0xba46f382f1093a)) (q (w 0x4840f482c1165a 0x2d43478a7d03f2 0xb041748de70d1e 0x3fc205aca7d03f2) (w 0x217448182390c5a 0x85c021831d073e 0x2cb40f480b517a6 0x12746f38a7d05d2)))) (q (q (q (w 0x2ac4af40b58582 0x20546358104902b 0x2c5c00548158156 0xb04185881512bf) (w 0x242240ac0ab0d1e 0x2ed6454890f12ee 0x136c03a83f50e69 0x1b4c22386af04be)) (q (w 0x24b442b81810d9e 0x1f9450680610ee6 0x151c5638b490fde 0x127444688a30362) (w 0x3a347ee850a8e6b 0x33142698fd31142 0xcbc24e84b30e6a 0x14ec7ee88f88e6b))) (q (q (w 0x12747e98b4d1202 0x2ed439a8f7b120e 0xd64005800d01ea 0x2ac084868f05e2) (w 0xc1c10c8211040e 0x3f6c1d680b5102a 0x257c2598fd10162 0x3f4405880b50156)) (q (w 0x41239acfdb075a 0x205605580050256 0x3f6c25980b50e6a 0x2d60588fd1075a) (w 0x1cd617483590e79 0x1d9c304827b0485 0x1b3c3dd83190cca 0x209c42b83b502fa)))))) (q (q (q (q (q (w 0x1f9450687c70ee6 0x6c42a38ac70fde 0x224c454890f1212 0x90e1268377093a) (w 0x1cf605080e5074e 0x224c121810d1769 0x1cf47f480f5074e 0xcbc18e83590496)) (q (w 0xc3c39a820716f6 0xeb45f2868f1772 0xc9c00542438582 0x3e540f985d70496) (w 0x90c193cb1715fa 0x2ee418782170e6a 0x2c405a8b7b17ca 0x3f6c1d6868f1fa2))) (q (q (w 0x25dc46c40b18582 0x84410c835911aa 0x41458b8c6b0616 0x22641908ced0156) (w 0x42434782c10966 0x1cec1c88cbc816b 0x1a3c16082e9165a 0xc861608e0e8487)) (q (w 0x90c055881512be 0x2d634784b3016a 0x215c36786ad0a2d 0x23642a38ac7141a) (w 0xc9c24e832f06b2 0x2dec17888990e6a 0xc3c10b8bb917ca 0x3d0a121c2c10d1e)))) (q (q (q (w 0x2d412183211f36 0xb040588fd10d1e 0x2612058c8b91fb6 0x1c5c28540b58e16) (w 0xc9e0e28e388487 0x8e21c8c7171c81 0x3f843ff45179d92 0x1a0c184862d1286)) (q (w 0x2b7239ac68f061e 0x182c39ec6650b9e 0x257e3168ab0902b 0x2ad24bbc1f7166d) (w 0x26161a385471e06 0x3cf43fc8fa30975 0x12743d587b11346 0x2cf659e84ba9693))) (q (q (w 0x2b261258ac91809 0x200a5bdc1c11c61 0x34f448e480387c6 0x3d6456c4bb58afe) (w 0x1fe42084c05893a 0x1ec44d1875d18d7 0xdb45ca4cc58f56 0x33b631f824a972b)) (q (w 0x37c45d58b370495 0x8dc11d828906b2 0x383e7c182ee9be3 0x39d2718c3f90e71) (w 0x1b3a71ccfcb1b36 0x33e43d04e419e06 0x25ba3d0c2eb02c6 0x25be0058069024a))))) (q (q (q (q (w 0x1e84746c0e501ea 0x235a3d0c5a91f12 0xcbc77986a50e3a 0x1e844c285471c82) (w 0x2434284849d0d5a 0x24123d0c90b19c6 0x366c0bc49858fc2 0x7e4746817983a2)) (q (w 0x3a923d0c5090f42 0x9d435786b10c6a 0xcbc3958e410c22 0x231a746c0f105de) (w 0x14e47664ea58162 0x1e84781c8f71d9b 0x195c1df4f599d4a 0x1f3422f4f7b8c5a))) (q (q (w 0x23dc29c8e031d1a 0xbbc197849d07ba 0x3dec4824e8d81e2 0xba4161824b121a) (w 0x173c2e88e41065e 0x1fac41085e50cca 0xf7447b853915b2 0x2b227c1c0f1093a)) (q (w 0x7cc7c14ac98e56 0x1e847ac8e8d03d2 0x3a0c72c823a9d1b 0x98c00680130846) (w 0x9d43be824b03de 0x18cc2f289d9085a 0x199435786b10c6a 0xb0c1628e410c22)))) (q (q (q (w 0x134c17782eb065e 0x127456c87eb1042 0x14e464887cd08be 0x18b46e24f5987ba) (w 0x1744005890500d2 0xcbc17382b5107e 0x3e0e56c87e51c82 0x8dc005821b1209)) (q (w 0x3a0c75086a702b2 0x7bc009842307f2 0x179421686350efa 0x199435785e11952) (w 0x3d6407280f51f06 0x2b643f5882109a6 0x32443e6845f093a 0x235a0f7c3dd0a72))) (q (q (w 0x24141a3862d1ad6 0x1744720890d114a 0x7bc0f485e50cca 0x14e456c87eb1042) (w 0x3c0c24e83dd11ee 0x7be75287a11d1a 0x33423bec06f1cb1 0x1e86395824b0586)) (q (w 0x39d20f7c1ef1215 0x29342fa4c919496 0x23fc31785f71d1b 0x3c41778bad06d2) (w 0x3c0e0fd88fe9d4b 0x2932752c1ef1d4a 0x2eb42fb85f504de 0x9be0fd862f1a8a))))))) (q (q (q (q (q (q (w 0x231410383f91029 0x1a44138fb3046e 0x3d4563800b0fca 0x187c2a3826f017a) (w 0x230c44b862f03f6 0x9bc47f4815893a 0x2dd40928992949b 0x2284005890300d2)) (q (w 0x2c342fa4993893a 0x203c33a85f71a8b 0x142467189930c5e 0x3d824c9c4b30b52) (w 0x8ec5d581cf078a 0x2dd40348add11a2 0x1ab444f800b0a8e 0x182a7acc49d1d9a))) (q (q (w 0x81c3ec83f90b9e 0x3ecc11b882711ea 0x2c56380690fca 0x3d86317849d113e) (w 0x3ecc11b8e191211 0x25a70cc00b00d2 0x17e41f78c1d0892 0x98c36982b30c62)) (q (w 0x2c109804b065e 0x1f6411d82371756 0x35ac353815902ae 0x18bc07a80e50d12) (w 0x209c42b873d1c32 0x14e425c87e5141a 0x23fc3178f591ec2 0x2f407280f51326)))) (q (q (q (w 0x205424e84b3149a 0x3c0c05881ef1d4a 0x1cac177404b83de 0x19d43ec415781e2) (w 0x1f6239ec62f101e 0x1f94413860b0b9e 0x1cf447c853b0972 0x2c7d9890707f2)) (q (w 0x229c13780bd01ea 0x8dc103828902ae 0x7ec30f877d0476 0x7bc02589010c5e) (w 0x142466c404b893a 0x178422f8d0e83df 0x3ed43e88c110bca 0x1fcc3fb89a31246))) (q (q (w 0xf7448285d11222 0x1cf647b857f093a 0x17842bb89ab1035 0x1b7c21786311b0e) (w 0x383a40ac70b1032 0x1f944968abd0aee 0x1c2c40a852915b2 0x23ec1ee85d107f2)) (q (w 0xbac33f849d11ea 0x14ec40a88a89327 0x343a40ac49d0a52 0x17942f08579090a) (w 0x208455e8913083e 0x1f943f5892d0fa2 0x17441fc881515b2 0x1b1424e83dd120a))))) (q (q (q (q (w 0x264e39e8993102b 0x19fc5ca86c50c5a 0x26ae175867903de 0x85411b80691c6d) (w 0x19fc0f789ab1326 0x2eb417583590cf2 0x2e5436284d305de 0x25be284896e9327)) (q (w 0x8dc4d5c21b0015 0x293631686a702b2 0x3d407286c50e7a 0x383c345873c9c1f) (w 0x3914486473d8d8a 0x397455e86490aee 0x24b4413890507f2 0x12741ee84bb0fca))) (q (q (w 0x3d40728a4d017a 0x1a2c40a88fa949b 0x1cf452686730d12 0x264c07280f512de) (w 0x371447e473d972a 0x1cf447f48159d02 0x38dc1468d8a8e7b 0x334410a86830c3a)) (q (w 0x37a3d0c36d0f42 0x108c56c8f1d0022 0x24b43e98a0d157a 0x45408b881b1046) (w 0xfe468b87e10bca 0x461ee849d0ba2 0x7a40a080df920a 0x308432289c08fa7)))) (q (q (q (w 0x293665685e49327 0x12c39e87d3118d 0x7cc3d047d38162 0x192430e47a18c5a) (w 0x7bc47b4cad8dda 0x25244d28ad883df 0x127445288d70a76 0x1b140f78a791293)) (q (w 0x1e8431686a30e32 0x12c39e87d309a6 0x209c1068bc483df 0x1f842f280d91036) (w 0x231444b85d11a2e 0x2c406f83dd093a 0xdb434581e90282 0x12c4e6835904ea))) (q (q (w 0x37e025873d03de 0x2c1bf821b1959 0x31d20f7c8fb11a2 0x7bc53c81530afe) (w 0x241431686a30e32 0x19942e787e512c6 0xf7468b8a050976 0x231c4c986c5093a)) (q (w 0xddc6ab41ef92de 0x258c46a86ef0e32 0x19943f28feb0afe 0x12ec75088a311ea) (w 0x12741ee8d17140a 0xb944b781ef0d16 0x37c05e80f101ca 0x1cf40fc81f303d2)))))) (q (q (q (q (q (w 0x37e47f80b10096 0xbbc5d686d90be9 0x8360fd8df083df 0x37c317861f0efa) (w 0x1ab4716404b8096 0xfe42e8890b111e 0x37e17582b5120a 0x24b4172cd27111d)) (q (w 0xf741fc84bb0fca 0x1b66482861f893a 0x127446380df017a 0x1b6636c88c681bf) (w 0x23fc02580b101bd 0x25345a482fa81bf 0x235c447837f0226 0xad41ee873d9216))) (q (q (w 0x81c11b47d385d6 0x44c0a582ff00ae 0x1ecc46b888f06fe 0xf7425d87ef0ebe) (w 0x2f4316804b093a 0x12c05888c70fa6 0x37c3168ab10e3a 0x24e425a86ce8fa7)) (q (w 0xbec3d58cc51692 0xbbc175832f056a 0x126225ac1130d5a 0x8cc023872b051a) (w 0xad4103881505ce 0x228417d82ff1542 0x12d405e8b75198a 0x234c089837f129a)))) (q (q (q (w 0x1f4c46189011116 0x17ec3168ab10e3a 0x12c058849d01be 0x2d2c3d98d4e81bf) (w 0x223c0898d270ff6 0x19fc48283f9093a 0xb9225ac2eb056a 0x1f94496890507f2)) (q (w 0x127425a80bd0976 0x18443a42e587ba 0x243438882e4896b 0x35dc48642e5918e) (w 0xb9617287d38c5a 0x19fc17d83771695 0x10d240ac2eb056a 0x123c2488d870d7e))) (q (q (w 0x6b443985970b92 0x52c39c852900c2 0x1d7c40a80bd1bda 0x20141fc87fb0f66) (w 0x35dc089862d1d02 0x230c481888b0e22 0x2c424e80df05ca 0x265472e40df8096)) (q (w 0x241429c8c0485cb 0x223c08985c991ee 0x23fc40ac8c71216 0x37c28586a70c5a) (w 0x12c05884d30966 0x12c05886d881bf 0x19e417580bd0d16 0x95453446d981be))))) (q (q (q (q (w 0x2aec019837f0762 0x1b341af8aa107be 0x268c49c88a10976 0x1fcc2a387c70f66) (w 0x44c4028ded0ff6 0x240c44588fd0d5a 0xcbc24e88c31202 0x3bcc17586d9017a)) (q (w 0x37c33c86890d16 0x223206fc04b0162 0x44c4c240118022 0x24b47c746d98022) (w 0x29342c2881b1e96 0x1cf4336894d0bca 0x30c1ee849d11ae 0x1cf2439c88f01a6))) (q (q (w 0x1c744398a050cda 0x127436c862d1562 0x1b6239ec3dd0096 0x242c025873d0fa6) (w 0x37c0f480b1118e 0x1cf63d582fa8db3 0x3dfc1fd805d125d 0xba439582751d16)) (q (w 0x2d2417f82fb056a 0x1fea3e9c113093a 0x1b6447f48739da2 0x150c2988c428db3) (w 0x44405180d31036 0x1f8468b85e5149a 0x127444088c50ba2 0x1f4c4a640a387ba)))) (q (q (q (w 0x228c1af88d506fe 0x33c06180d3139a 0x3b2c18047d3817a 0x10b46fc87850dda) (w 0xfd42c186350c66 0x3dfc693891d0bd2 0x1ecc49689631042 0x1fbc3f287eb0cda)) (q (w 0x1ab43e984bb140a 0x4408987e11d42 0x1a2c0f4849d0146 0x44c3f0401187ba) (w 0x444648891120e 0x2052008c68b03d2 0x2c400886a70c5a 0x134c36c850b01be))) (q (q (w 0x4647f804b0966 0x1c5c051c95f1209 0xc06025888e81bf 0x2f43188ea905d5) (w 0x268c49184bb0bc2 0x30143f981e90a52 0xc040898d270fc2 0x1c5c06f85d107f2)) (q (w 0x36ea06fc3dd093a 0x31e447b43018d16 0x107c72e8faf08c6 0x268c3e8882d0976) (w 0x3f4c3f987f70416 0x223c0898d27180a 0x142c180890507f2 0x12cc1ee88c701be)))))))))) (q (q (q (q (q (w 0x12c058849d09a6 0xdb45cd40118022 0x2f406788a1143a 0x4600888fe81bf) (w 0x36943ec8b0f0be9 0x118e0fd862f0baa 0x17dc2fa802d1619 0x8dc02b814a805b)) (q (w 0x1d7c416860b040e 0x44c69387fb0fee 0x223c48283f9118e 0x173c05e81fb093a) (w 0x7ec317826f005a 0xbaa137c4b308c6 0x17a633a8679005a 0x1a8c285871704dd))) (q (q (w 0x18bc0fd85e90d4e 0x2c426984b30022 0x335463040118096 0x1d3a025c6b5057a) (w 0x2c617482ef0586 0xe40a6426f8e56 0x1d3e0898bb48db3 0x10d2008c0111171)) (q (w 0x186a2aac5550aca 0x12da2b2c2150cc6 0x314c25b47d39406 0x44c5da88ac902b) (w 0xa0437648ab9156 0x2b644bc8f7e915b 0x215c3654901893a 0x12dc3e98a0d0cca)))) (q (q (q (w 0x1c223e9c63307c6 0xdc745465b8cb6 0x25be1f78a6a925f 0x210a4bcc6b91695) (w 0x349c10383f31602 0x1f943d9892d05fe 0x360a421c1130fde 0x218c52149858ace)) (q (w 0x135c3fb87f9105a 0x26961ff85850c96 0x1a3c47b85090d49 0x14245e44a03918e) (w 0x7ec2f486a29487 0x146c2b94a698c5e 0x23dc671890c94d7 0x2c360d88e309577))) (q (q (w 0x2c3e4848fdd11f9 0x23ec468850b1435 0xf3c31f83969693 0x2e6e0eb8bcf0dc2) (w 0x1f843f989a31bc5 0x17441ee849d100a 0x12ec16a85e48fc3 0xb564d189230fbe)) (q (w 0x268c3fc8f7f1f79 0x2a743d587b10b0a 0x179615b837f05f6 0x2af2621c1ed1401) (w 0xfd44e28a5994b2 0x12742f24c538b0a 0x1ff41c08fba8bcb 0x1cfc1718f3f03da))))) (q (q (q (q (w 0x28643e0885f0fde 0x1a46794c618976 0x292c71c80e30016 0x16a44f68f89114a) (w 0x24324f6c0110a12 0x52a4f6c9ed0d5a 0x1d5c0888a4b80ba 0x12741ee8f1118c2)) (q (w 0x24344478c758d5a 0xd0438882cf1f0e 0x32b638889ed0022 0xdfc49489971d8d) (w 0x265e486888f118e 0x5e60e88e4f02f1 0x5847e580e30ef9 0x1262668c1dd0a12))) (q (q (w 0x86439a4cd58c92 0x281416887e499e7 0xffc68842d18976 0x32b448543ff8b0a) (w 0xf5c6704a0591fe 0xd0449c8f01198e 0x1fcc39f8eff195b 0x338606a83410ff6)) (q (w 0x1f224a7c94f05b9 0x1f7c3fc8729100a 0x1ec41ec85850b06 0xbec2f28a9d0f56) (w 0xdfc35682b7093a 0x353e4fd8f5e8bcb 0xb6c3dd837d1aa1 0x1cfc49c8e1105f6)))) (q (q (w 0xd043fd87f30f66 0x1cfc7bb4d51856e 0x14c47614d578f8e 0x1fbc42c8fbd156a) (w 0x45c08a8c531aae 0xd0424e837f0bca 0x2e7470045e5856e 0x1fe43db82dd0ba6)) (q (w 0x3cf43ef8f21105a 0x1ec42c2858313f6 0xbec54e87ab0f5e 0xd0424e86ad06fe) (w 0x5d3856e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(8,57180443811892),(13,948300457214053257685785829461),(22,8560320698774942154901),(28,103374594950219900188172295),(37,38387453497858540018556983),(38,126457663250575),(44,10330320810210796642311),(71,549707644132965457773498335366),(81,2097254),(82,314474553411778489919564587063),(84,6896247072203837765527830072967172),(88,103366241140884),(90,140204712886460),(91,100067639189659),(92,116010960257179),(93,118209647976595),(111,626466576951970492645053243413),(140,25691666153874806527926278),(141,6287759921559154487898967522721796),(144,100615582834820),(163,84626762872026988114264072),(169,1071984270166999137),(171,815247201072816281),(183,9224227824150620029075),(186,11363649242107861958661),(187,11806335077677747380245),(188,123709554892948),(209,549711271537550547573542109319),(247,77682819007702241287372948),(255,99517413433477),(262,1139538264442970248),(274,117110941851801),(289,9482765983903808913560),(291,192970331111500),(302,31435465893740974772355080),(306,135255500726356),(308,140753059455129),(310,67103500276666613709832339),(311,99517480542356),(312,8744747577974843482260),(319,1396146124410445839),(321,8191061518541202309262),(323,128452426897000134244352014),(330,38386900045993434027507756),(343,106115355779217),(360,20272836556412256590050347215369969684),(361,4021840609816753848364),(362,8458066893528130193255825274339381),(363,881445952805698018997334089749),(364,1866130252360779871084523250941964),(370,12654961887705280847959),(378,31435797966662248050589704),(384,1892568),(385,8191327264458348617881),(388,104465886920854),(392,2892057),(396,155039394127890),(397,126941712344346214680379418),(399,9298023808193998979227),(400,1107991623890297013),(402,14020097521897922011165),(403,824245053740449927),(404,17181769911),(405,1108009767241474203),(428,139100905971886),(429,139100905914525),(433,140202833617053),(441,1400667318371532822),(442,9408969986663605567636),(451,2361467000100808409132),(452,4648867771589669011500),(453,1153027619761160349),(455,6494042131851214160008),(456,1139548159779242141),(459,12953575596),(463,140200551833772),(469,628940642424331266672850813070),(477,1148557006153900192),(479,1148548762434330850),(496,12101532542244747280389),(511,314470019275912684101796749334),(520,846853755896435892686703214612),(534,224306412503116),(559,12101532540046865457220),(561,1135034115060039861),(582,3542180230654153293840),(587,15034097808),(588,1071984270166769830),(602,1035907085977722889),(606,1866192158128120523177374324523020),(628,53199193175658590463164552),(630,999917878962077846),(633,11363464594523139842073),(635,1013430876867567764),(647,12986944727088527310875),(649,886403153830017610771864477772),(651,8560253133784543002790),(652,9408979015306290380975),(656,9371954918370892693659),(657,29017651170518961356374044),(658,1139548704904274066),(665,74357129233564150579642518),(674,1315079681447600149),(677,762601289559132622183368638470),(678,307038147393944828785136803868),(679,307037240588872628475169177628),(682,123709890871453),(689,1139534415615705294),(690,628947897455209185316794056871),(692,139103053717710),(708,4649142508761272459342),(709,1400652473018236948),(723,628941247698974383220416757902),(729,2629943),(740,69521499332191684022411286),(745,21104029991807750468116703928354512918),(754,314474552600090221629185384501),(756,9113736533434378395812),(759,128106796458149),(776,37782916814591228576940092),(783,45942981629546489631399956),(785,1026939476591943827),(813,77078245480477032680243375),(824,1927607717301207090),(859,562167408009590360131198339197857029374002),(876,6937351691901245574968838457573383),(891,9224480046622218576019),(898,1153061708313116862),(899,1135032458745126981),(906,77380661434362018496241847),(912,213856219611140),(913,2810165),(914,216055242866692),(915,37783433282889047305846804),(916,217709342736460),(917,103915996954781),(918,213858904293420),(919,222652312633348),(920,135255501217945),(921,224851335888900),(922,1144041311227396246),(923,15385147558008749203476),(924,26297272838392927807021076),(925,106115557138606),(926,1873531533537984534),(927,3547445),(928,18135842874288826065534996),(934,1153060606586691772),(935,38386973832974677137874969),(936,13134550210373489418276),(937,153387912511564),(940,3449113),(942,3514649),(943,3547417),(944,3186971),(945,3219739),(948,3350811),(950,3416349),(952,3514653),(953,3547421),(956,3252517),(958,10268852361),(960,3252519),(962,3350823),(963,216057927548972),(964,126035017979635242799349786),(965,8560320698774472663204),(966,213861052039244),(967,222105241501740),(968,224854020571180),(969,216060075294796),(972,14811038588906117376638985),(974,3350833),(976,626472017339668350684147982489),(977,1711498158918287452),(979,869299194304921745),(980,29319919505397767626555414),(982,3137847),(985,3547447),(986,220458121805900),(987,222657145061452),(988,8560316169884131492006),(989,1711436584052072507),(990,1040435979809554582),(995,3547457),(996,218259904036963),(999,3449161),(1000,3481929),(1001,37782769240638638900527181),(1003,15237433991081509568534),(1004,1135033015346831496),(1005,1157550457016516708),(1006,1540287703248216083),(1007,1878068121400131634),(1008,36876037982436770821087254),(1009,117110270566547),(1011,215426352397781691466688806934),(1012,15385147558010427047996),(1014,31435650392705809076748320),(1016,1134992872366907445),(1018,38388006895679902000398401),(1020,3514711),(1022,762589200042650530362150666244),(1023,1044962122311188663),(1024,3689794720588882346055),(1025,2515268883758393949904499894689820),(1026,1540287703248683030),(1027,1544768760739938326),(1031,135255501316249),(1032,115759333124481663594061846),(1034,484618587878160562652850987331594278813764),(1035,9445872513899875238061),(1036,9445872513899271258316),(1038,126034501659974905484714052),(1039,3449189),(1040,3481957),(1043,3383655),(1045,3449191),(1046,3481959),(1052,77380587534781988810170516),(1054,99516809379987),(1055,1860053722890649650),(1056,140200014872726),(1057,6916868705788084304188312807440409),(1058,14648255077280829849604),(1059,1139534415078768788),(1060,117110136520837),(1061,100617461858437),(1062,100616522317956),(1064,1481701871268839432),(1065,5192923331761314540496532849467602),(1069,3137877),(1070,105015844151461),(1077,113260906021007),(1081,1544748417559986184),(1087,810733705034899477),(1098,810733700538114069),(1109,3894673308481768392367968931446809),(1110,14093884496541143916583),(1111,689132662241525788),(1117,19647258394216945212899348),(1127,1107989974219931699),(1152,3726656681889508024327),(1160,1540287703718486098),(1161,12618036870511105556559),(1162,309514329740841444447195701270),(1163,1107989974220185750),(1164,103366241001605),(1165,1720444885033271358),(1166,1540282755446382614),(1167,1878069770868924493),(1168,1720444882952806462),(1169,3416421),(1170,1265563178176659478),(1171,28412966809682178847457288),(1172,11363577188362450542617),(1173,9408812373322977894598),(1174,3383639),(1175,3763342978061292347396),(1176,3383607),(1177,2547993),(1178,18740379584583234373206036),(1179,25691961310803128658108438),(1180,3416445),(1181,3121505),(1182,1589839396126687324),(1183,37783433323428041827393568),(1184,3689546993467687747588),(1185,1071984270166614182),(1186,84628017489329076144701465),(1187,1153061708313116883),(1188,58034195297665882289528917),(1189,1265563178176757782),(1190,38388006882169101775986713),(1191,846844077627690166491336065044),(1192,959353042293014660),(1193,972895731307806868),(1194,5192923325414011229630964409458836),(1195,1396149973036736534),(1196,1153061709319864540),(1197,12544348973408069525524),(1198,140202162692249),(1199,2097383),(1200,99516071190662),(1201,3383679),(1202,10268893316),(1203,11363568183911840456729),(1204,609133602755031907851511668878),(1205,140204713017564),(1206,1153060609405583580),(1207,76170886956420412948971652),(1208,972883632652992648),(1209,1148557007965921461),(1210,8117540287063797440665),(1211,1139538264443338925),(1212,9445881522749001441470),(1213,2531613),(1214,1535794549719973938),(1215,37783433354935644885319712),(1216,141295700901952),(1217,562996686222671901),(1218,9445872500154973225117),(1219,2892119),(1220,3137889),(1221,1724931989905735712),(1222,1544781406935744532),(1223,3449141),(1224,1445708813008764960),(1225,1148557008502751404),(1226,2941271),(1227,628928551689967703585095909429),(1228,5172467588787402351493090816237591),(1229,140200014823574),(1230,140203236188310),(1231,14647097629632178044934),(1232,140200014921878),(1233,3416405),(1234,38387232159450403762200638),(1235,128105990357056),(1236,29319845709414273399390228),(1237,127004801384580),(1238,29319919527919614859722784),(1239,1860056472475123774),(1240,3514721),(1241,1391648023146627120),(1242,1720444885033402462),(1243,3449173),(1244,25692699239112873404039188),(1245,123709488251063),(1246,115465033918161135642271766),(1247,1720444885033402430),(1248,140204713017532),(1249,14093884496543291547703),(1250,14093884498192558989367),(1251,3137857),(1252,38387453479834795660148768),(1253,9335025395928627650708),(1254,135802303979668),(1255,12953534641),(1256,11363577185613537116185),(1257,38385793097219529056239648),(1258,125906699329714),(1259,84122639433780),(1260,3320765255823988736044),(1261,15101255873),(1262,1107986125593690247),(1263,17181638839),(1264,103366241001619),(1265,117110606307475),(1266,117110136283270),(1267,9445872513898734166197),(1268,990910129817165977),(1269,1148522370866495638),(1270,76775091269481591336525909),(1271,104465886814343),(1272,7305734894393693896839),(1273,9445872513898734067869),(1274,9445872497403912134830),(1275,121510330744989),(1276,9076843046387410083975),(1277,3416373),(1278,14020088513050138288205),(1279,2793781),(1280,25692699239113973116993556),(1281,140747756798006),(1282,636377350932049847644314050625),(1283,7748434238013413949587),(1284,7748456756011550802067),(1285,1071984270166769847),(1286,3514709),(1287,17114833128),(1288,118210453495989),(1289,1720444883154198590),(1290,9076798001593164685478),(1291,9335052421375286984858),(1292,15384967400829514850324),(1293,17114529985),(1294,1139548159779184797),(1295,1044941228570157192),(1296,1153060609405452476),(1297,115465033918152339079282710),(1298,4612235505416387600413),(1299,703187724824897537175839735820),(1300,968374537145335958),(1301,215421214167891416914290016281),(1302,1860016886029533206),(1303,3121461),(1304,37783433305389451108917273),(1305,3121509),(1306,1391681012522254396),(1307,14020088513049064284205),(1308,38388006895667805359087654),(1309,11437553318590417354790),(1310,116556621946973),(1311,17249067132),(1312,69823731201487537983512728),(1313,123708011634841),(1314,38385793119740276106379296),(1315,4612235510912603635741),(1316,972861641278545941),(1317,1261021641035644935),(1318,257522057164280582913217036324),(1319,124825649627337670324174870),(1320,1387154318989631508),(1321,4095636601008770613294),(1322,314470321433522053673241813055),(1323,3449175),(1324,1724930340168572998),(1325,140750441848977),(1326,31435650401713008196976648),(1327,31435650392705809076453384),(1328,31435650401713008331194376),(1329,9445881522749001547998),(1330,38387896201690914952200230),(1331,3320765255821304053764),(1332,140752858022069),(1333,8265145769249046364316),(1334,130307698565256),(1335,1135037413796184200),(1336,12544348967910376710164),(1337,636377653311096785368728117429),(1338,1589839396126556220),(1339,37783433305410893599178784),(1340,17248010364),(1341,1387141674270367780),(1342,100617461989524),(1343,12618144956902162448454),(1344,1535784652907249672),(1345,869299194305052817),(1346,139102919516317),(1347,1855536379099578400),(1348,11806488200064608370720),(1349,9482765990501684011189),(1350,11363577184513824161817),(1351,127554355789873),(1352,99517748903997),(1353,886458763716739078921877053478),(1354,1396149973036736550),(1355,71333560125763488272449669),(1356,38387896215219308503482400),(1357,9298203974172413296776),(1358,38386863152510234679238678),(1359,1107986125795016852),(1360,99516339626118),(1361,3121495),(1362,12544348967910376710169),(1363,1148555359906676919),(1364,100617327853740),(1365,11437553318590417379366),(1366,9335160511064878760114),(1367,12544222866021097578525),(1368,17181769959),(1369,9445881489759759761553),(1370,1711437685778513980),(1371,37782916796576829731733536),(1372,9445881521099734106327),(1373,10268688480),(1374,1540282755446382662),(1375,19647332235247982129479712),(1376,19647332235247982129446932),(1377,37783433305411993916112928),(1378,1544788004811014176),(1379,12544348966810663755796),(1380,1148517422460141725),(1381,26297162157928486757777430),(1382,117112149426308),(1383,14130701413602044952646),(1384,1441249191900184608),(1385,106115691421853),(1386,140750441808029),(1387,1531279404817883156),(1388,1531279404817883218),(1389,3121493),(1390,4706086072895540145821421006397460),(1391,114860497212360430753120276),(1392,11400650838089163833364),(1393,218254266122244),(1394,11364045576467592421401),(1395,1896066026362781716),(1396,4612100396326377136148),(1397,38386973855493776128655380),(1398,67102135280663800793243798),(1399,977398781111894113),(1400,4612100396326712680473),(1401,4095636594410358423596),(1402,15385147574503101579341),(1403,9076653868811292082326),(1404,1148555909729329329),(1405,1531305793096949828),(1406,103366375415972),(1407,140753998979285),(1408,127008962560166),(1409,972861642219069576),(1410,31435207625806546081054728),(1411,127006076666023),(1412,1157564759124213825),(1413,8117414171977224265868),(1414,255041945365604211558688432148),(1415,1035951617809891428),(1416,9298226493818341466245),(1417,74357239914028594649227462),(1418,31435650392705808942235656),(1419,103366375415941),(1420,17181630677),(1421,7084112724841128697881),(1422,7084112727589907767321),(1423,29319587432472643843104788),(1424,17248559230),(1425,2531609),(1426,217707194990636),(1427,32644834507279762436161544),(1428,19647258394216945212899336),(1429,9076811514592278274246),(1430,99517749108884),(1431,139104731594945),(1432,9224227824150620029085),(1433,1265564827779727392),(1434,29319845686869884097691656),(1435,9335097462319832473764),(1436,864776896871931929),(1437,1720444882952634419),(1438,25692699239097478362071048),(1439,12987070831177568067609),(1440,3468402264857574031380),(1441,106115557081245),(1442,6937193211099269804917620864696407),(1443,27808430166941764950343700),(1444,67707742059729473814396992),(1445,9445881521099733999806),(1446,3800443658184345960468),(1447,2629913),(1448,1445673074249875476),(1449,19647332181193240051105812),(1450,38386973855493775927328800),(1451,7140250064340488503568602849550356),(1452,9445881522749001547966),(1453,12618144956902162473030),(1454,1261025489527668741),(1455,15571017881),(1456,117656267792479),(1457,972894631594008597),(1458,8560320698775009263749),(1459,1540278906014556182),(1460,38388006873149807557795872),(1461,10330415389651463372805),(1462,102767107247278954608328724),(1463,15571017941),(1464,62870636653085369849487502),(1465,8117414157133615890579),(1466,38388006841633956350369812),(1467,38388006841633956014825492),(1468,17249050688),(1469,1585320401322909713),(1470,38388006841633956014825497),(1471,9445746381770133455005),(1472,1107994922022486151),(1473,139654017376430),(1474,38387490413869084560539692),(1475,15237479035876493942822),(1476,9445602261084499345565),(1477,10367556615365907464260),(1478,9445746394417134698656),(1479,31133566520768538924982354),(1480,972865490711134341),(1481,15504023768),(1482,1139510222534189209),(1483,12987070831177568362525),(1484,140750441906321),(1485,9445872513899338408129),(1487,9445602263833748177041),(1488,1148524020133937318),(1489,1013431976379195575),(1490,103366240837765),(1491,14362140743),(1492,1535796200598241372),(1493,124807187701924),(1494,124806717800596),(1495,1040432131183132807),(1496,9298023808193663434908),(1497,1031423832416788613),(1498,38386973832974677137874966),(1499,9445881522745175892149),(1500,1107986125795221654),(1501,824242854582960260),(1502,13208364209916567396390),(1503,100615380787239),(1504,14130498728526183006240),(1505,999899734335553686),(1506,1612345298226176038),(1507,1148524020133961878),(1508,123709555220663),(1509,6494006103054195196039),(1510,19647332235236435579551764),(1511,1153060607928836285),(1512,954848893111279751),(1513,104465887043719),(1514,1153061706769375392),(1515,139101174472878),(1516,12544348966810663952413),(1517,1153060605781270688),(1518,106115154362518),(1519,9298194926832661831741),(1520,140200014921881),(1521,140200014946457),(1522,104465887043734),(1523,103366241173637),(1524,3136320334185749331972),(1525,12544240884268098887705),(1526,3579051200253008257049),(1527,27808430103891370167156756),(1528,27808430103891370167140360),(1529,3579051193653321211912),(1530,1032498818955718821412696924228),(1531,130307430383781),(1532,130307430523045),(1533,9445872512250003554485),(1534,9076766473646993752159),(1535,9445881522749001416894),(1536,1787959290313760772),(1537,1270064574820999191),(1538,3800484193329906098198),(1539,9445881521099733065823),(1540,3173083187703512612868),(1541,38388006895683750760792096),(1542,4685909893919564873760),(1543,1396149973036507155),(1544,1531277205727518788),(1545,12987079838376621506589),(1546,12987079838376621940768),(1547,1153061709319692478),(1548,77380661434351023514378446),(1549,140204712845505),(1550,887303695062114436),(1551,88514981232656),(1552,140204712763580),(1553,8117540287063797440645),(1554,1823973793681547270),(1555,14094708658021262041135),(1556,3137817),(1557,12987070831176964505632),(1558,9408965508355497582782),(1559,1720444884831576111),(1560,1148557009039663292),(1561,4575283472122610548780),(1562,4575283473772683313201),(1563,140204712927415),(1564,940931148534558564588571697184),(1565,1004420927289540672),(1566,13208337187768711176199),(1567,7261894951168312449307894763348000),(1568,841829755485587614731245502468),(1569,250089580634885929502739955717),(1570,7261414630433069708267479666212940),(1571,1153061709319692471),(1572,1135029716073300092),(1573,13134568226422474448964),(1574,1783478784793124940),(1575,881516070503235683983752314957),(1576,990910129817288852),(1577,38388006850642805812371511),(1578,115465402853049207104331808),(1579,11806488233050628382752),(1580,1004420926618452022),(1581,108312969494662),(1582,12101532540045589946385),(1583,114852565098902885035974693),(1584,172883715171506303967441663159300023025670),(1585,623989487689483388551901184148),(1586,118207634620548),(1587,4021840617514677665836),(1588,1531292599561445461),(1589,1062255322732092060519150829588),(1590,1445673074249859080),(1591,9335115471767049961629),(1592,1860056473280430142),(1593,28412966877236173258014740),(1594,21104029984376181149613623697842839572),(1595,8412688192243149996164),(1596,1837521980522930254),(1597,38388006895683750760775712),(1598,8043753310768959438996),(1599,1824027674583752780),(1600,1783495277937418316),(1601,120960709206164),(1602,1400689310483333182),(1603,140202162446514),(1604,123159329734855),(1605,138000857333908),(1606,29319919473846178935898120),(1607,609136625549340423124380074134),(1608,7969714102104837251206),(1609,140750441848848),(1610,38385793119740276307787798),(1611,314466089639728564459991703572),(1612,29319808824936074953621524),(1613,131407076245695),(1614,8523395679932774531204),(1615,38387896273767753061204000),(1616,140202162446517),(1617,7674638264415596716172),(1618,959366238379032733),(1619,6493974569610130817159),(1620,13134644787616005505101),(1621,130307430326404),(1622,69290715366342895626193168794906959897),(1623,11437445232199360462895),(1624,11437445226701466550279),(1625,51509674068472335329081600336944316420),(1626,13208337187768711651407),(1627,1765480330611507246),(1628,7674638256168252850309),(1629,11806208974138261053457),(1630,1107989974220161199),(1631,1148538315999994054),(1632,881501563393400308432514744324),(1633,12544240884268098854917),(1634,11474266673745844420628),(1635,14020088513050138124341),(1636,131407076188294),(1637,123709890928846),(1638,17181630617),(1639,1585320401456857105),(1640,123705595469974),(1641,67102983767830900373586054),(1642,1044962120431878255),(1643,9445881484261262041238),(1644,139104731537624),(1645,17114603736),(1646,9445881522748464226476),(1647,1261025489527685137),(1648,6957440967446366780303296170467353),(1649,17114603673),(1650,29319919527919614859411478),(1651,1540298698834763798),(1652,37782510954696409440813088),(1653,139104731463873),(1654,1139541013222080686),(1655,609136020532996765652402487430),(1656,1035946675980648595),(1657,139653480374422),(1658,118757524643975),(1659,7969961801733609947271),(1660,972865490711117959),(1661,309514329740872988338164072470),(1662,869299193298288797),(1663,129757876101316),(1664,6457112614906776092808),(1665,9076770979996407218326),(1666,1040457421293019271),(1667,140750441652369),(1668,130857387728993),(1669,17181761765),(1670,139102651064513),(1671,4575283472122610548773),(1672,272378244514564324466885181462),(1673,8265136760400524206236),(1674,140204712902846),(1675,31435871794169839821815828),(1676,869299194305134737),(1677,1148555358832697534),(1678,9445872506202488479932),(1679,1616862093402554430),(1680,29319919527921814218211350),(1681,4612122917624860639254),(1682,114859759342597481028755488),(1683,12617964804669589348377),(1684,1126026915805282482),(1685,1387141674270367764),(1686,990910679573217413),(1687,3579051193653321211926),(1688,12986944727638283100185),(1689,887312492832915590),(1690,10330415389651731947542),(1691,10330613566177009647636),(1692,66498779337639292866560134),(1693,12544222866020157857817),(1694,103670074941846170930438166),(1695,1535760461839351828),(1696,15237582615368918777926),(1697,14315015698960621871108),(1698,70126147164364328347664516),(1699,11363577188362316300317),(1700,8523368657784919343254),(1701,972883632652992660),(1702,9445746396616225054880),(1703,8458074319959107873375138548432902),(1704,6957176009288884284522139803107332),(1705,140204712927407),(1706,77379554490087314904318097),(1707,8782530966036362604872121761021958),(1708,9076770979996205965462),(1709,1013416029299327124),(1710,122060220833942),(1711,227799103071384259407772860436),(1712,36875853429412795251048468),(1713,720660063086346385),(1714,84122707067025),(1715,140752992379096),(1716,972894631594926228),(1717,17114661057),(1718,19647332235249081641074710),(1719,309504657153557798708773650454),(1720,127558449897625),(1721,140203303641304),(1722,140754603016408),(1723,17114661089),(1724,9076798002144061571207),(1725,130307430326444),(1726,999917878962151559),(1727,122060220833927),(1728,9076770979996205637767),(1729,9445746397716005191837),(1730,77380661420849021262217422),(1731,9445881521098660233422),(1732,115457101809195093984813111),(1734,74357129229057803783684231),(1735,9335025395928627650713),(1736,1139528917520195737),(1737,869298093988085920),(1738,1153060607593439420),(1739,1130525566757953671),(1740,15385134050509878386741),(1741,87971199090823),(1742,752184710319382660),(1743,990910679572709523),(1744,9445777906967457857696),(1745,16913375373),(1747,25692699239116721896177684),(1748,77379554481080115515662496),(1749,9445872495206566863053),(1750,66498484090639526938230929),(1751,8302034751047790600349),(1752,11437553318590417354774),(1753,11437553318590417379350),(1754,93696436884977388666396697),(1755,138554371571901),(1756,9076798003793396162695),(1758,17114661080),(1759,38387453493361538668937248),(1760,11806353092076257116189),(1761,8486502191785355944142),(1763,9076798003793396162710),(1764,1044962119425228936),(1765,15571026103),(1766,17114833112),(1767,140753998880921),(1768,126035018141776923609833493),(1769,74357129233564151049543830),(1770,9335065929974743187652),(1771,127005875388566),(1772,1044952223686361241),(1773,1013428675696337044),(1774,127557644509337),(1775,762645420148287538240942415892),(1776,16510550121),(1778,8301741982433502462088),(1779,125906363785364),(1780,70126147164367078200475797),(1781,11806479192865823432736),(1782,31133234447846164322787348),(1783,139654017433777),(1785,1040435979809603750),(1786,71939646596776409689276550),(1787,1837528577726980174),(1788,38386715538020300621275180),(1789,1153056760108163285),(1790,886453928013460644046087569414),(1791,127008962560183),(1792,1842018980395655174),(1793,15385147560759206117436),(1794,15237433991081979469849),(1795,123709689569425),(1796,9445872513898734149806),(1797,1139532205316579349),(1798,2793783),(1800,15385147558008279416877),(1801,4848065414793214095374973951721618),(1802,3800484194429417340950),(1803,37783433305411992103944221),(1805,13134550210374361849892),(1806,118209782366343),(1807,116010624778388),(1808,619042261483807790925434208406),(1809,4686022490505305563183),(1810,11474446838077608960055),(1811,17114603735),(1812,9372081031805513957568),(1813,4706086072895540253909463344054357),(1815,38388006954236044213231703),(1817,869298093988085913),(1818,10330307299411780313096),(1819,9076838540038198575238),(1821,1107989974488637606),(1822,1950091627557437476),(1823,8560298174179735691416),(1824,37783433323425292444385340),(1825,1130524467044843668),(1826,1148557009711120606),(1827,7748752081750438496603893685411872),(1828,9224227824150620070045),(1829,130307430383793),(1830,4612122914324513988628),(1831,972865490711117957),(1832,1130538759152394390),(1833,71335183677961896250147013),(1834,37782326446705681365180436),(1835,14811038588902268951642116),(1836,84122438541444),(1837,12987079838376689066064),(1838,13208364209916567396439),(1839,1044935729871003783),(1840,118207768879236),(1841,115465033918169381509677135),(1842,9445881505703014097075),(1843,7969961813278951940243),(1844,5571380636553549897766),(1845,7010555477762455486575),(1846,623991905946860888497117528197),(1847,9408884439712303276198),(1848,9664471121),(1849,1022438075987951764),(1850,84122774061188),(1851,1585320401457225760),(1852,15369699511),(1853,14497013860),(1854,119302783664152),(1855,1044935730676310151),(1857,15638118471),(1858,126452360929359),(1859,14563876948),(1860,14563311640),(1861,3763342978061292322820),(1862,76170886956420411942076580),(1863,74357719601440899416244374),(1864,210469454010749894714980565017),(1865,1144041314314543278),(1866,1724914395572043808),(1867,140753058644022),(1868,140204713033950),(1869,8781650078267037679670),(1870,139104731537623),(1871,972865490711134343),(1872,16576921702),(1873,28412966877248818111520788),(1875,127555161342085),(1877,7822122094977765023765),(1878,954848886466486293),(1879,562997787881807901),(1880,8781695141206178611372),(1881,864795044384989340),(1882,1044962122311327879),(1883,1783478785128718412),(1884,1648378493358686257),(1885,100617327837351),(1886,104465886970006),(1887,77078245480485829779841196),(1888,11363577191111095369757),(1889,3320796782121629925382),(1890,1022421581635739802),(1891,11437373172956055117849),(1892,117661570228361),(1894,4686035998007800537143),(1895,972865490711109768),(1897,1148555359906439358),(1898,7969952794534355206277),(1899,15237433991081509568537),(1900,103367843486942513972305945),(1901,3763397025106856566790),(1902,720662262310944901),(1903,7969961814378463568008),(1904,38386973832966430800666646),(1905,127554490007589),(1906,33551012259561783922475052),(1907,1842007985816510510),(1908,15237582618667923464254),(1909,4612122914324849532953),(1910,11806353092076257017881),(1911,86321931640977),(1912,1711436585126027349),(1913,135802303979684),(1914,126457663250599),(1915,127557778727065),(1916,959370086871089305),(1917,314473646016451012195346997273),(1918,7261360160768925103067105236926468),(1922,37783433354955438108090450),(1923,1531279404348096532),(1924,12544240880419607060505),(1925,1387212592636117012),(1926,10330424396850718212115),(1927,14093884496543895789647),(1928,15385039467769401614361),(1929,1540300898462031959),(1930,1842020078028251140),(1931,96718677692073663508422681),(1932,12101532542245418934342),(1933,12986944723789992796192),(1935,1819524072808636460),(1936,15385147574503235821645),(1937,58488607987598038720321357927275659296),(1938,14647106637931078631428),(1939,13208337187768711503919),(1940,1841999188716781584),(1941,1531279404482338836),(1942,14020088513049668362285),(1943,240188478356786131135161884676),(1944,1720513054888542302),(1945,1711436585125814331),(1946,14093884496544365289527),(1947,7010605009111415439502),(1948,27204041026120539034501124),(1949,1837518131829506119),(1951,11363649248705133256724),(1952,3320805793169309999122),(1953,9076667379610442629270),(1954,123324527485173324740878398),(1955,1720444882952626235),(1956,9335079391288017813558),(1957,1783494178157273166),(1958,9445881521098123124919),(1959,869283249036984348),(1960,104465886920839),(1961,14905261980171605827628),(1962,10805051420),(1963,1153061705292882080),(1965,106113677393948),(1966,1153061705292939424),(1969,767611684168092490135570333702),(1970,7121298992049337639067),(1971,1153027620231135392),(1972,140200551858348),(1973,6715425574331791884309),(1974,886453928013460644046087569431),(1975,59243416400319521383055493),(1976,14020088505352482988085),(1977,114859316620739711664037924),(1978,127008962543780),(1980,1819489987679658030),(1981,140203236540591),(1982,5756032705080064180249),(1983,1540278906819895303),(1984,13134550211474074664996),(1986,8818579617206003564694),(1987,98966247743509),(1988,88520954478620),(1989,88520953921552),(1990,1139532215585702045),(1992,127008962543797),(1993,76472675441732034132869265),(1994,125906699346101),(1995,12819292332),(1996,886453928013460645695355011078),(1998,6678405983748827086872),(1999,9445872482560639369389),(2000,1324114369768120326),(2002,8486515684436188381248),(2003,12953575601),(2004,1153027620096704665),(2005,100615448576132),(2006,12282159236),(2007,1842018978516606982),(2008,100615448477828),(2011,46246947236024010383204373),(2012,11363685274753373192237),(2015,7969714099905612628100),(2016,162184005533772),(2017,1315106070867517444),(2018,63476925073653995207123740383540322310),(2019,106115557105821),(2020,1153027619761135769),(2021,1013396238090027156),(2022,8597155606588611043476),(2023,123707340300436),(2026,628947897455209185316324098214),(2027,76775866388575340004229286),(2028,1873554624288948232),(2030,17114636513),(2031,16510656728),(2033,9372022459169083015318),(2034,123708011634845),(2035,37480242601799905253564444),(2037,38386973832974677137661972),(2039,47152793000963047921557524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722804,get4 s2722804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b43ae8a0d0821 0x24a4208c79f0f4a 0x362e10c8e36973b 0x35826d2c68f0baa) (w 0x2c00687330576 0x20040988137085a 0x338426d83f507f6 0x42435683410bb2)) (q (w 0x14c42a180d5093a 0x223c008862f15e2 0x20063178dcb0a12 0x72c28481251921) (w 0x114c13886469923 0x175401685f70bea 0x201417188c503d2 0x2bc467084110a52))) (q (q (w 0x72c64888811ed6 0x12742598a25112e 0x4241a0862f059e 0x4435688010ba6) (w 0x191e48681090bb2 0x18c425d8adb198d 0x20062fb85f507ae 0x4c50c87570295)) (q (w 0xfec15d8a67003a 0x136c16e82e307ea 0x338420885430a62 0x127444780d515e2) (w 0x1ab400883410c5e 0x36ee1678f869ac3 0x1e046fe4dc58022 0x161441485cf1e96)))) (q (q (q (w 0x7dc26b8cad1002 0x22944828aed174e 0x2894178849d09a6 0x378e00886ad19c2) (w 0x378a6f8cf971d79 0x2ba43178bc31d26 0x223c08880110682 0x31126b0cd611b8a)) (q (w 0x200426b88290b9e 0x35424e8ce1195a 0xfe457885310a86 0x209c28984d69003) (w 0x19a416e879f125a 0x2f0c57681f71002 0x3abc2a183f91152 0x33cc06a8af1161e))) (q (q (w 0x16ec2848d611126 0x16a424e8dcb0b86 0xd0431787110bb2 0x3bc7df45138022) (w 0x3f2c0ee85bb81c6 0x1ab42f28a25112e 0x265c2ec80110a12 0x2e72400c0110682)) (q (w 0x224c4cbc0d50226 0xadc4c188a919a2 0x191c28988011196 0x1c4450280110682) (w 0x19d42fb45139216 0x1f3422f842c8c8f 0x240470186af1c02 0x14e43e983dd1c82))))) (q (q (q (q (w 0x2472400cae9093a 0x14e42bf8ab51546 0xd0440088c6940b 0x23fc400c5390022) (w 0x49c578c8f71547 0x4645734b0f8a26 0x1fd455a803d10aa 0xf629c8341093a)) (q (w 0x1f7c16d85db0d99 0x2c2208cc9fb1272 0x1bec4a14ae78a26 0x2e7610c8dd70612) (w 0x24122e4c99d0b91 0x31163168e831eda 0x2e744828ba71ed9 0x117c2168785188a))) (q (q (w 0x199435787cd1052 0x134c1ee8e411c06 0x127429c87d305e2 0x23dc00883410b92) (w 0x1e1602b8a5e8b93 0x2b9c57885c911fd 0x23da2e4c513161e 0x347c5de47d38a26)) (q (w 0x1196232858895e3 0xf61a0803d1409 0x1f4c0088eeb111d 0xb9448845898b92) (w 0x17265c0800a85cb 0x2e3a502c0db1fd5 0x18b45ce4b0f893a 0x162451f8ae69703)))) (q (q (q (w 0x2abc4ff8ec08b13 0x26344884ae7856e 0x142a5c7c49d07ba 0x372c26984b3024e) (w 0x71476e4bbd8c5e 0x114c0378a6e988b 0xb242fb85f50016 0x7dc4d08e5f0d06)) (q (w 0x2ef43178b091082 0x12cc28585130b12 0x16243178dcb09a6 0xa241104a6f8a26) (w 0x25925dec23b046e 0x4945de8cad83fa 0x17546568a9a99c3 0x1a9c0aa8ce11537))) (q (q (w 0x18bc2898b090d12 0x3bac4478a6f0b12 0x232a584c0110fa6 0x355c4324ce1807a) (w 0x2ed41bf8d890076 0x2ba406482b71472 0x353a51cc5390682 0x16dc52f880b07f6)) (q (w 0x21ec02b81c10916 0x22a40e28d6502b6 0x2ba405e80c91472 0x127467082b715ce) (w 0x347e77585390682 0x5b40b484b11a51 0x6960e281a5016e 0x12c637c86f50df6)))))) (q (q (q (q (q (w 0x122c0e0878502b5 0xfe44528877038a 0x2f46b2849d15ce 0x14e4008834115d2) (w 0x6944524785920a 0x342437c86f50df6 0x347c4638ae70f0a 0xb3c24e84d30966)) (q (w 0x2c2444780110bb2 0x4453787d31dd6 0x32b411b41a58b12 0x4241fc8acb040e) (w 0x1bd454d89068deb 0x243c34486a702aa 0x18bc24e8109176a 0x31e425b46f5856e))) (q (q (w 0x32bc50987911d86 0x268c431833d0662 0x1fcc3fc8d570f66 0x269408a81170ff6) (w 0x12741bf8ee116b6 0x1e161fc8011056e 0x12cc68484b10e3d 0x229c1d682cf09a6)) (q (w 0x162437a849d15ce 0x144c47c8a6f1192 0x29e2258c1a50022 0x176425889070f0a) (w 0x144c47c8a6f1192 0x1ada258c589034a 0x2d1c3aa83790a6e 0x1ce464c8bb5126e)))) (q (q (q (w 0x3540df8113128a 0x232415b84b11122 0x17640d288f914de 0x144c008849d0b12) (w 0x1c74258c8d7034b 0xd345be451391ee 0xe4c67e8df08b13 0xe2613e83888d6f)) (q (w 0x73c35b8a251149 0x49c389890d0d5a 0x1bd62588011111e 0x1bd44638ecd1219) (w 0x242c25887130a26 0x44c35b88c68deb 0x2d047aa88a50212 0x215c486857f064a))) (q (q (w 0x35429c84b9141a 0x1bd448586b7893a 0x69400884b10e26 0xf0471d41a58a26) (w 0x4643d544b1939e 0xd0424e85d305f6 0x4661bf82b70d5a 0x1f8460286c70bc1)) (q (w 0x1fcc49185d107ba 0x335a289c49d100a 0x362a2e9c841048a 0x31b41d945e18d1e) (w 0x178609b85e08deb 0x4623e9c95f11a9 0x119425c41198226 0x24b45068d27123a))))) (q (q (q (q (w 0x2d1a232c79f0f4a 0x18bc19448f98226 0x27b64f6888e928b 0x223a537c62d0d51) (w 0x277a4f6c9ed19c6 0x32446684a9b8a12 0x5e405e8da70fe2 0x1c1c54d88c9056e)) (q (w 0x224428486a90c5e 0x4424e89ed11b2 0x31d447f47f1834a 0x441a080d5121a) (w 0x268408485129123 0xf746d382b5120a 0x441a080d511fe 0x6944a2895f093a))) (q (q (w 0x1fc40d289451122 0x265c463489191ae 0x2b9e2cb8d8293db 0x27b6008834113d9) (w 0x1192584c16d0311 0x235a232c113093a 0x242c44887f113da 0x243401e88f68fe3)) (q (w 0x144c08485d2807b 0x223c01e89050022 0x6944af82f10022 0xf60d2894511fe) (w 0x15e47b68ca91f81 0x209c41088918afa 0x144c2e883f9161e 0x2b6446a87e50fd6)))) (q (q (q (w 0x2344469853912be 0x1fc4008849d007a 0xf60d2894505e2 0x12cc4f6c50b0d49) (w 0x5040d2868f09a6 0x23da01ec7f1007a 0x179447d48019002 0x230431786a30d12)) (q (w 0x18bc35145e591e6 0x3384461868916fb 0x4246a8880498db 0x28e424e89091a3e) (w 0xd0429c8ae901ba 0x2df45514c758022 0x2a8e0d28c750d12 0x142c449862f1ae9))) (q (q (w 0x134c2598aa31116 0x20042f28c6d1472 0x6944af8011034a 0x46423289288bcb) (w 0x179406a8eeb1182 0xf43f880110682 0x3adc0f68ae28233 0x2c3c6548a4d022a)) (q (w 0x24041ee85d10a26 0x14e456c87eb1042 0x443e98465893a 0x1fc4468803d117a) (w 0x236a2f2c119034a 0x269c35186891d9a 0xf445e81a50bca 0xf63f8811911a2))))))) (q (q (q (q (q (q (w 0x46617e834b0711 0x223a01ec03d1215 0xe2c44f43899536 0xe2447b438b9e9e) (w 0x17965a18f5c8713 0x58405e80571609 0x223c28481e31ab6 0x4241fc83dd093a)) (q (w 0x1f4e47b80a30a26 0x423f8c1091239 0x1f4e01e81a50fa6 0x1792400c62d1209) (w 0x69405145e583b6 0x144c4488b0e91b7 0x442e8846507f2 0x1fac41087e5104e))) (q (q (w 0x236c29c849d15b2 0xa941e944658fa6 0x228a1ccc5e50732 0x2f7446345e592be) (w 0x2f146938109040e 0x209c49683f90a26 0x12741ee84bb0fca 0xe341e7451381aa)) (q (w 0x3a9c102435386a6 0x9141478da10fa7 0xd4c4e78b7f07a6 0x17921a9c2cf03c2) (w 0xd4e24e83530b12 0x44c76381191251 0x1fbc39f87b3056e 0x127425d88c70233)))) (q (q (q (w 0x38da2f2c01101aa 0xd4c2f248918d16 0x2004354850b0652 0x134c25983dd0a26) (w 0x176401e83ad034a 0xd4e00884650282 0x119637483ad0d6d 0x23fa289cfc91141)) (q (w 0x35c447b45e58c5e 0xf41a985e5111e 0x236e31786a88d6f 0x231a289c5131185) (w 0x1aa42858513128a 0x12cc7668a250bca 0x4435685a909a6 0x1adc1a9803d034a))) (q (q (w 0x17961a988fe8a27 0x18bc35186891219 0x144e28981a50bca 0x12747f285891141) (w 0xddc7ad83ce8b13 0x265c17d832f069a 0x179615b8113198a 0x35447985891186)) (q (w 0x25142f288c68b13 0xd4c01e81a50b12 0x1626008851301aa 0x135c4cc85771cc9) (w 0x257c47e83f9100a 0x1f9408c892d1186 0x240c1b188a117b2 0x4661d6849d11e6))))) (q (q (q (q (w 0x17961bb81ad079d 0x331417d8739065e 0xadc08983f9132e 0x3a5c5a48d771212) (w 0x12cc08c862f12be 0x3540a083ad09a6 0xf40d280110b12 0x240a08cc51306a6)) (q (w 0x142c354862f1436 0x50408c85a908ca 0x134c25983530a26 0x242c01e81a50022) (w 0x4660ed8398807b 0x108a0d2c3f319a9 0xcf43e889410026 0x280425d8da70fd6))) (q (q (w 0x1dfc7e24353856e 0x1e7c392893112c6 0xadc50082df07be 0xcf40f8439986fe) (w 0x12e2232c2dd05be 0x268c76084bb1006 0x153426d451393f6 0x1fe476084bb0972)) (q (w 0x1eac3d889fb1346 0x153615b849d05f6 0x35022c4c3e51885 0x1bc47e287e50c0a) (w 0x6e24e801b096e 0x248c31d82d70761 0x217c11e82770f8e 0x26947e28e8b10ca)))) (q (q (q (w 0x2aac00d853718f2 0xdfc01e86c5093a 0x1c943bf8e01106a 0x32406e8bb5022e) (w 0x14dc7a2401b8022 0x1fe443284b716b6 0x1eac3d887b31346 0x216c60842d7893a)) (q (w 0xdfc16b801b1426 0x445da81171c02 0xb5e403891c8037 0x2d6c37886051f89) (w 0x2aac35bc92d12c6 0x200e40988090f66 0x1c94555877f0d6d 0x1fbc3f281ed0f66))) (q (q (w 0xdfc24e84bb1402 0x1ade5da8115022e 0x19b433482d118c1 0x12e41f28f2e85a3) (w 0x16c21f2c49d0976 0x1cfc40581751e5e 0x3541f287ef1346 0x100456543e5837e)) (q (w 0xf7400d48078416 0x1ade1ee86b68037 0x2d6242dc3791ea5 0x240634886570752) (w 0xd544ccc3971ecd 0x28060e78fa906ca 0x15362c1837f0a99 0x117a51cc1270ba5)))))) (q (q (q (q (q (w 0xb443f583e50fa2 0x44424e83dd0976 0x3540df857f18e6 0x1fec39f892885a3) (w 0x3a8c48e82d7075e 0xebe08982b701aa 0xf9629d81b3168d 0x153212ec52904b9)) (q (w 0x1c5c47b445f8226 0x1b1453c4a4d807a 0xf4526857f1547 0xfe424584249597) (w 0x56c482887700ae 0x49c0e28cf31aca 0x2c1644788c7114a 0x2f4526803d0e16))) (q (q (w 0x1fdc3e8801101b6 0x2c125a4cacb123a 0x2e9c26b87f70fa2 0x134c4638cf3120a) (w 0xf43858b7f893a 0x36c05e8acb149a 0x2d265a481090022 0x37c400581f71cbd)) (q (w 0x2c140a880ef01c6 0xf7447f862f1b96 0x1c2c44788c7114a 0x29345a0853b007a) (w 0x268c25d87f70fa2 0x1274565891d0fe6 0x217472f41519692 0xc3c31782c71cfe)))) (q (q (q (w 0x2e3c4f7821711fe 0x3bc07189050016 0x22945bf868f19e6 0x44502888f118e) (w 0x2b2c526803d0e16 0x235c0a881091692 0x1b1453c803d0e32 0x36cc46b40ef807a)) (q (w 0x1c6448e87fb0f66 0x440778acb007a 0x29846068f4082a3 0x15c0e0848b14ba) (w 0x2b2c6b2815b10ee 0x3bc0e2837f022a 0x445268a05114a 0x3b8a48ec1510212))) (q (q (w 0xe6648283990436 0x1a7c1cc8b8f0f09 0x38c005806902c2 0x714622891d017a) (w 0x424565849d114a 0x3bc0a88115022e 0x223c0088a4d140a 0x29e401e871911ae)) (q (w 0x39ea071c03d0d8a 0x134c25982d10a16 0x231c0a08a4d0e2e 0x4456580e3075e) (w 0x2e3c3ed40ef807a 0x372c180862f1212 0x232c26984b30a16 0x1c5c36283af01de))))) (q (q (q (q (w 0x3540a0803d0e16 0x38e0088acb01c6 0x38e0718b790079 0x257c354850911e9) (w 0x2014741888f01df 0x36cc3d887f909b6 0xe24463849d09a6 0x974136415181aa)) (q (w 0x2c438889f090e 0x1bc03480710a12 0x3e247db815d00ae 0x10b444780db017a) (w 0x54408481171c02 0x160c2c28577093a 0x15fc0718389118e 0x36ca0a8c01101aa))) (q (q (w 0x3dfc08b87fb0f66 0x32424e81511d86 0xe2446385830b0a 0x4406a857f01c6) (w 0x97628488f682a3 0x36c05e8f8902ba 0xdfc16b8109111e 0xe2446382b702a2)) (q (w 0x9b600880d501c6 0xb4640083291189 0x1fdc3e886e91609 0x257c168849d1222) (w 0x6c3c289048733 0x2f4071895f0732 0x54400880d501b6 0x121c031401b84da)))) (q (q (q (w 0x1d0c2168423083e 0x144c39087330f9a 0xadc76183530b12 0x45c08a84d502a3) (w 0x12742c285830a9a 0x6c01e86c50022 0x3be40080ee84db 0x1f7c37986031555)) (q (w 0x1fe435987b310c6 0x2af40a887fb0fe6 0x45407783f9134a 0xdfc13682d7022e) (w 0x12740a08a03056e 0x38c01e86c50022 0x9b446340ef8036 0x231a0a8c0e30712))) (q (q (w 0xd4e400826d8652 0x6c47f3439981c6 0x1d7c4d181490976 0x20145a687fb0fe6) (w 0x17442324513893a 0x1dec3c18dfd0cda 0x1f44211805f0e5e 0x1f943f5873f104e)) (q (w 0x44476184bb0fde 0xe641fc8513021a 0x6c3628011093a 0x5442c18585007a) (w 0x1b14008815108be 0x223a0a8c03d0036 0xebc1a940ef81de 0xe664a288fe86a7)))))))) (q (q (q (q (q (q (q (w 0x12ec1ee845f918e 0xfe426b87f31346 0x54407783af06a6 0x6c0718011093a) (w 0xe645c782d081df 0x38c0a8c8c712be 0xb46077857f0036 0x28a1a9c57f0d6d)) (q (w 0x4416883530f0a 0x6e077801b01c6 0x231a051c95f1189 0x248c40a40ef8712) (w 0x1f843f986ab1346 0x17441ee849d100a 0xb54355881485a3 0x23d216ac9a31246))) (q (q (w 0xe264af8909186e 0x146470485530ac5 0x231435c8bff0caa 0x1b1446588c11d36) (w 0x15dc1c483999d42 0x20a43c18f6c88cb 0xb5408681110e5e 0xf742e882d103da)) (q (w 0xfe406a849d1a2e 0x1194077845f0a27 0x4401e80e30036 0x23042cb839888bf) (w 0x2d2a1c4c3891196 0x1a2435c8d531c12 0x3d244a288cb1182 0x268c25c85130a52)))) (q (q (q (w 0xe241fc84d70fe6 0x127407780d508be 0x6c071803d0022 0x223451c890881df) (w 0x27b2051c0a312be 0x12cc75080a30282 0x2432051c5a909a6 0xb4616881090ba6)) (q (w 0xb444a28a391205 0x12cc34786a50a16 0x231c05185a909a6 0xb4631786a08147) (w 0xf400880a301dd 0x1b8a051c01b01c6 0x192472240ef86b6 0x20a455e8e5d0aee))) (q (q (w 0x17441ee82d50fe6 0xb561fc8689093a 0x283a1c4c95f1211 0x38c00d83891002) (w 0x6c4864389807a 0xe665be88fe8037 0xe2400880e305aa 0x6e01e801b0d12)) (q (w 0x3e3201ec50b13bd 0x280446b42d58ade 0x2db21c4c88f01c6 0x7a411b83cf0c5e) (w 0x27441038057065e 0x268c17e814b1252 0xddc3d9875f0e7e 0xb5c0d687fb0fe6))))) (q (q (q (q (w 0x35424e8c7309b2 0xf3a22fc113056e 0x72456a84659f4e 0x1ce22b1c3670aa7) (w 0x117c1fc8ded0b56 0x15fc0a8445f81aa 0x232a0a8c45f01aa 0x5442858dcd13be)) (q (w 0x50426984b308be 0x158c45141518b52 0x35424e811307ca 0x544462895f11aa) (w 0x5042d4803d12be 0x3cc20a8c4b309a6 0xcbc12b86e3170a 0x1cfc431892913a2))) (q (q (w 0x14ac29b87fb0ff2 0x2d0426c83830a52 0x35424e857f05ae 0x1cfc5724257856e) (w 0x136429487fb0dc6 0xb5e06a849d1682 0x2f3c22fc46507a9 0x1794763446583ae)) (q (w 0x265c6628739065e 0x44c06a80e307f2 0x28845be45638022 0x265c4698529065e) (w 0x5042b1861f1bda 0x44071838901aa 0x117e0eb845e8ac7 0x235447a8997065e)))) (q (q (q (w 0x441c481510ac6 0x23022b1c0e312be 0x158c232803d807a 0xe240a0801102a2) (w 0x162625984d301c6 0x22f41948513134d 0xe2400885630b12 0x3e94462451381c6)) (q (w 0x50401e895f0d8a 0x158c28984b309a6 0x44071838902a2 0x38e08b8806807b) (w 0xe420a8c28b13e9 0x11ec1d5438986ce 0x2c021c8c65908f2 0xa4c14b82990b4e))) (q (q (w 0x1a3c46243ab8cc6 0x2ffa289c6a31562 0x1ae4380856388f2 0x169e3408a068b13) (w 0x17ca1c8c3910755 0x5a431f8b3718b6 0x11ec23c828315da 0x49c2ea86290cb2)) (q (w 0x102c1498b008507 0x3412141c2830cc6 0x49c141821f1fc6 0xd9c15783d0843f) (w 0x1af41bb88a310ea 0xf940d681bd04ae 0x44c75182d7153a 0x95e06a857f093a)))))) (q (q (q (q (q (w 0x2fea141c8731009 0xc2216bc71906c2 0x146c21a43ab8526 0xf96149866087a3) (w 0x235c01e8625165d 0x52c20b8d268817 0x1fbc3f2875f125a 0x142a2d5c3dd0976)) (q (w 0x1aa42d484d30966 0xf43128a010e32 0x97444745d38e32 0xf431285d30d52) (w 0xb5c45b425d8e32 0x2314750871904ae 0x16aa2e9c68f0d16 0x23d41c488a3019e))) (q (q (w 0x127446281130ba6 0x1a3c3458673007a 0x189c2ec825d0816 0xd844ea4389807a) (w 0x19e412b88b70b57 0x1a3c4628ea10e32 0x2e6c47a42578d16 0x1a2c33988fd04ae)) (q (w 0x6b439c42578e32 0xcbc1bb8601079e 0x104416e8ec705fa 0x35408982b7198a) (w 0x1c6412b868f118e 0xf4205825d0712 0x95e16b88b4807b 0x19e412b85ab1171)))) (q (q (q (w 0x235c2058389007a 0x95e32b861c807b 0x24a212ec6450dc9 0xb8a16bc9d11f86) (w 0x2c1c12b43899646 0x1b8a12bc6910496 0x1a64747440b8ab6 0x156e724824a8823)) (q (w 0x227a2d5c9c71675 0x81c0d245d38362 0xe861d08f688bcb 0x2d62300c9631385) (w 0x49c0b046038cc2 0x19b635e8cec8c3f 0x1b9431f8f970ab5 0x18f42b786de8ab7))) (q (q (w 0xe461c88d088adf 0xf4661083d10dc5 0x1a86371890106b5 0x1b9a35bc44d1031) (w 0x19b61ad86e30cda 0xdc2301c5890c05 0x1adc36f4739863a 0x87e0e2821e8d6f)) (q (w 0xe4446381091769 0xeb426981c5043e 0x87e47b8d09007a 0x2a9a1c8c5670cd9) (w 0x1d0e1d381271f0a 0xb722d5c5ab1581 0x1e1615b837f1366 0x21223edc0291839))))) (q (q (q (q (w 0x1a3474e47e18582 0xc0e27d83029003 0x3afa403c2c11765 0x13e46e148158d2a) (w 0x21ce34b8c8e9093 0x14ca43ac69b1429 0x151c72a45338d36 0x68e00481a2917b)) (q (w 0x2a4a052c6ad0149 0x7247b248f58412 0x12e1c1804a9213 0x32aa48ec36d13c1) (w 0x133c2f88d39000a 0xba433f86e50d0a 0xdb407f82ef0ada 0x265e69683f0928b))) (q (q (w 0x132422986a90bd6 0x157c36f85030cee 0x269638b8aff0ce6 0x68a4d3c6271cb9) (w 0x1c6c23241a38866 0x156e1ad855a88cb 0x14665ff85191c11 0x1c6e1b680f11399)) (q (w 0x22924a4c94911ed 0x26ce24e88f7192e 0x6a4a4c94911fd 0x25dc12549c78c4a) (w 0x27362ad867b0d7a 0x44c5da854d075d 0x105e20b801a875f 0x2cf43f2892d1a4e)))) (q (q (q (w 0x44c24e83dd1e0e 0x24344e38a0e8a9b 0x4ac6d249d5807a 0x283c486412b99e6) (w 0x6ec030814e93db 0x28066e588c693df 0x2804285871704d9 0x9b60a084d30966)) (q (w 0x1274141841b0975 0x257c45b42838226 0x22cc42187170506 0xdfc4558011116a) (w 0x9b417883af0a9a 0x271c1d6849d0d8a 0x15fc3f8426d807a 0x241446388f719e6))) (q (q (w 0x1f94289892d0e2e 0x271c24e8f070c4e 0x33ca141c6e9007a 0x9144e643af824e) (w 0x2bac29481271be2 0x2294095890507f2 0x271c26988f71fd6 0x142c47f803d0dd2)) (q (w 0xa0c26989c71402 0x4ae463803d0966 0x1c5c28483291101 0xf44e38a010256) (w 0x4ae01e801b04da 0x4ac45c835311ed 0x87c4d94353807a 0x1ba401e88ff120a))))))) (q (q (q (q (q (q (w 0x2aac2ff86f0843f 0x1fec3fc87b310c6 0x22e447b857f16b6 0x4ac1bf821f07f2) (w 0x9b44478353007a 0x4ae01e801b13aa 0x4ac38b8269111d 0xf44e389d504da)) (q (w 0x1a9c0ac82428257 0x7ec53485e903de 0x2e544524159841a 0x8f461985e703d2) (w 0x14dc3c988370ca2 0xfd420986650b5a 0x29fc50989c30de2 0xf74362857f1fd6))) (q (q (w 0x202c3f5882112c6 0xf41bf86271346 0x127478387e5125a 0xa0c2a6888f11ee) (w 0xf44e38a0f121a 0x56447f803d0036 0xf44e384b309a6 0x189c2a6888c83df)) (q (w 0xf400d803d0506 0x23f458688a0841b 0x287410688c31116 0xca4134895f0ce6) (w 0x24340f787170d46 0x271c0958a0f02b2 0x4ae26984b3007a 0x7be3708e4b07a9)))) (q (q (q (w 0x1d52106c1b10291 0x16ac1d9421f945a 0x6e40df887c847b 0x16941d4865a8487) (w 0x18a432a83be84db 0x37c44542838baa 0x24b43ac86d881bf 0xd4e3df87c31262)) (q (w 0xdfc3268c85195d 0x106e7c3812a877f 0x2412289c6270035 0x106c37488c7075e) (w 0xb242d343af93aa 0x3b746f8800b12ee 0x22940e28327024e 0xebc31388c711fe))) (q (q (w 0x4ac06d841b017a 0xc9e01e80a30c4a 0x70424588030b69 0x359439788770f06) (w 0x15fc5da8109022e 0x32406e837f11ee 0xc9c09580bd007a 0xc9e45c841b13aa)) (q (w 0xc9c38b89c704d1 0x23da193c41b007a 0x28021d7c88f0e9e 0x142c01e80a30c4a) (w 0x2432051c4d30966 0x142c6e6803d075e 0x28e05184d30966 0x1e821d7c6270021))))) (q (q (q (q (w 0x25244828b950e36 0x134c0ac890d075a 0x28c01e8a0f0966 0xebc47f40a3864e) (w 0x134c0ac82cf0146 0xf44e383270966 0x223406788a28147 0x56428980de82b3)) (q (w 0x9a43518673143a 0x12cc534803d0256 0xc9c051871712be 0x2c201ec03d138e) (w 0x1a0c18640a386b2 0xddc37840df8cea 0x126434186490626 0x13641f981090c42))) (q (q (w 0x1a64496896314fe 0x315452a412b8afe 0x219473b89210dd6 0x5220acc6671026) (w 0x9a6252810d1296 0x1ff2189c9250291 0xc9e79f82e303da 0x37ea1d7cf1f0765)) (q (w 0x239447b841b8e2e 0x1ae438586a08a27 0x169e35d88188a9b 0x272a2d5c48f0b89) (w 0x16222f3c0eb0956 0xc440a44651872a 0x196e01584d08623 0x1aee35c881712b1)))) (q (q (q (w 0x16d236cc377119d 0x119c772471b9c8e 0x1dc07e818e88cf 0x67470380968e9f) (w 0x11b404e47a182da 0xf523f8c0890352 0x38fa0a8c3cf02a2 0xca23fec4d30c5a)) (q (w 0x2e0439a48038c5a 0x205e40187358432 0x2a8c40148378212 0x1d7c40985b10afe) (w 0x15b459c88370292 0x9ac10248378a52 0x3e5a135c2331d4e 0x1b94185826b04ce))) (q (q (w 0x178433d86830baa 0x1a64269862d0e6a 0x1ff441b88030432 0x9ae145824a84cf) (w 0x98c3418df3063a 0x18b439a82330bc2 0xb8c0f488030432 0x99e2698267065e)) (q (w 0xddc2bf89210255 0x1a0c0df830b1302 0x1cd408485e10292 0x86434c84d30c5a) (w 0x1e943ae880312c6 0x99e36282670f3e 0xf4133862d0a25 0x562133c8b90d32)))))) (q (q (q (q (q (w 0x5662bf84d90946 0x200a133c267118d 0x18b420d428b8e2e 0xa2c45f85138d16) (w 0x257a133c03d04ce 0x99e133828b8e32 0x1ff62ea81fd16c9 0x192424c89431689)) (q (w 0x199c49086eb06ee 0x24b434c857f0256 0x159c44d412b92c6 0x7d46e446998abe) (w 0x4dc098800b1f2e 0x1dc0e587a08dd7 0x200e7bc83268f43 0xd0e19983430f1d))) (q (q (w 0x20de19b83490f1d 0x1462421c44907e1 0x1ae4348870d0b2e 0x1a4615c82dc8a33) (w 0x3a2a133c267111d 0x17944de470d894a 0x19122f2ced90fae 0x92c637816b1b5a)) (q (w 0x2dca0b5c2ad054e 0x1a2c20d464581d6 0xf428988e49157 0x22d628988cc9167) (w 0x5ac2ea8fd51601 0x18b43458235054e 0x1d3c322800b0436 0xb7416f832f03d2)))) (q (q (q (w 0x227c4fd816b8ada 0x34dc10687ab10e2 0x15c37482b71b66 0x44c0a481ad0296) (w 0x13641c2870c8c8b 0x44c4968e050fae 0x1c343cf816a8e1b 0x2344436857f1672)) (q (w 0x1ba415b85fb0c8a 0x5240d6814b00ae 0x6fc466416b8226 0x17c030816b11be) (w 0xf40a5814900ba 0x6944de416b8226 0x2344316857f1db2 0x258c17e8db3040e))) (q (q (w 0x5ac3aa8931125a 0x99c15b81131166 0x22ac28c88e882d7 0xf410686990c5a) (w 0x1a2c38b8978834b 0x3b1c1bb851311d2 0x22d40d287551262 0x15320d2c03d0226)) (q (w 0x227c46f88fb0ada 0xf4089820d1a6e 0x10d47858c208a27 0x1c2c68a85890b3a) (w 0x10fc210451991f6 0x121410785b707f6 0x15f459289d90f02 0x93c1dc443f8af2))))) (q (q (q (q (w 0x21122a6c33d05c6 0x83c0008039087e 0x15340898b250f02 0x44c17e85fb037e) (w 0x3b1c1be8379056e 0xddc15b868b0a32 0x1f443e288131d8e 0x1d7c4fd8931125a)) (q (w 0x1d5c3aa875b0eba 0x99c0b581a50a26 0x5ae2b686a08073 0x179201cc03911ad) (w 0x15fc089892d12c6 0x22e41458038834b 0x83e2c485688073 0x223a133c03f09b9))) (q (q (w 0x15b407740398072 0x10fe1f3843481df 0x3ce2095c2190255 0xf6e213842507b6) (w 0x44402e83fb124d 0x1f5c133870c884f 0x227a133c92d0226 0x1baa289c8970256)) (q (w 0x1a0c7398df3004a 0x8647d681371122 0x134c46083290e6a 0x231a28cc62d1156) (w 0x2f431685190256 0x18b445588f68257 0x15c3758df28a33 0x6fc2f0814d0d06)))) (q (q (q (w 0x134c46b8219102e 0x205c084828b0c5a 0x4ac3aa8519118e 0x15fc543412b8072) (w 0x227c59c85130a33 0x22ac09585290ada 0xa2c3168039019a 0x20e2095c03d11ca)) (q (w 0x23dc38b85031ace 0x562289c039017a 0x36cc69e81bf0f66 0xa2c08985fb11ae) (w 0x34f43d68a2282b3 0x17962bf837f1b66 0x4ae09581590a25 0x4ae095803d11c9))) (q (q (w 0x10d20acc1bb19bd 0x4ac45c440b8816 0x5ae35c816a8257 0x3a62289c12b1219) (w 0x22922d2c6550b4a 0x144c385816b019a 0x3084205416b8072 0x1ae448085a506b6)) (q (w 0x5ac474889b0e16 0xe4066812b007a 0x382095c8b90073 0x3e4a070c7210e96) (w 0x304c626416b838e 0x223a205ce770b6a 0x3dc005412b8256 0x21404b451381ce))))))))) (q (q (q (q (q (q (q (q (w 0x31406b872e8b4b 0x1a661f88dd48c8b 0x1942322c645106d 0x35c0ba46518d2a) (w 0x1c3625484c88d43 0x1cd60a48b231a55 0x44c0d980cd0e81 0x24b44a7474b856e)) (q (w 0x5243ab875513f6 0x19dc342830a8eb7 0x1eb62428f188f03 0x1fc40d085210351) (w 0x7cc17341a1810e 0x133c05782cc8a43 0x81c73447d78d0e 0x53a3f8c30b061a))) (q (q (w 0xe2619f80cd0712 0x1322212c8510849 0x44c39a48378cfa 0x157c69686988e6b) (w 0x21162518a668d33 0x3b1a428c0ab0205 0x141c4ef458b8b16 0x1aa628386a89123)) (q (w 0x375234cc67d0d31 0x36ac34c48ab8cfa 0x106a35bc55f0d6e 0x2554423441b8ce6) (w 0x22aa423c5030abe 0x157c68e86e30bd6 0x140c2af86e30836 0x121429f85b68837)))) (q (q (q (w 0x21f40db88668a7f 0x17ae41b86e2836f 0x1c6e4b1892d0e35 0x3c9241bc4850859) (w 0xa0465b48ab822a 0x1e4e4d38bc50f26 0x1cca459c1131a69 0x137245ac0d10182)) (q (w 0x14fc75b85b5082a 0x113422485f2916f 0x17c1f044498926 0x233e068872e87c3) (w 0x1006088840109b9 0x23f61fc87dd1df9 0x1cba480c2b11505 0x23f2490cc2516ba))) (q (q (w 0x202447ec92d104e 0x16d4492c05d00be 0x1e524a4c3f914c2 0x339a4a5c2a30e5a) (w 0x15fc0898efb1a7a 0x6e40e08868929f 0x5740358e7490d3 0x73467a851302c6)) (q (w 0x256623a866092ab 0x55c15384e90461 0x1c40ec807703f2 0x18b45c08e9683b3) (w 0x25e677a830889d3 0x270461085ed17ed 0x17b61948bb715fa 0x12e24c0c13b1ba5))))) (q (q (q (q (w 0x3540a449a794a2 0x15041a68ac29367 0x3d2c29a80e09383 0x16aa070cae30e52) (w 0x111c03a45ab8b2a 0x11062208638888f 0x272e1c2820915e1 0x151c16e8a2f0da1)) (q (w 0x31aa368c34d01b6 0x2f624e6c75d141a 0x53a4eac0db1a7e 0xd9437349df806a) (w 0x2806030886e8dcf 0x3552501c3dd1895 0x5425f45918b22 0x204c3af80d3029e))) (q (q (w 0x1d2a502c80b1346 0x139c2074a07869a 0xd1419a8294942b 0x53c01a8c40943b) (w 0x8d2510ccc30292 0x288e0fe85f7004a 0x28b635e835502dd 0x28be1018bad16c9)) (q (w 0x12e401a801517d1 0x28e60a4814f097e 0x1efa27bc0ff09ed 0xa5c2084a4d98e2) (w 0x876122821d0f7a 0x1ef65c38bbf1dd1 0x24b45278c0709b9 0x20142888792949f)))) (q (q (q (w 0x248c49688271952 0x10943ab875508c2 0x189c2e88927029a 0x2d0c1e7451187f2) (w 0xe4c3f84a5583c2 0x162e15b858a94d3 0x27ec49689671009 0x33410687570eaa)) (q (w 0x2c639d80b09507 0x2a1e344870b0c05 0x148a549c4911b5d 0x91c2c34523888a) (w 0x32d41fb841e848f 0x32406e811a8b0f 0x3244cf411b856e 0x82c1fe860c933f))) (q (q (w 0x2a7625084b887fb 0x3c7a235c46b0819 0x10cc3614aa398fe 0xbec2d98eec8d87) (w 0x1c8e3918d269563 0x171a55ec56109a1 0x15442e34acb8896 0x13de2b084f695cb)) (q (w 0x35ba576c5310d9d 0x34c3974af1856e 0x15943104b058186 0xb0439d82e88acb) (w 0x2cbe3898b18961b 0x1a241ca8e511e99 0xf4c57c83ce9677 0x15842644af98e0a)))))) (q (q (q (q (q (w 0x14b42be89d8967b 0x140c66d4b418a7a 0x2af62828abc968b 0x136a5a4c58d1af1) (w 0x13c5d04b4b8cce 0x3792027c2c1178e 0x3043924b5b81e2 0x17447938c3e96bb)) (q (w 0x2b9e3888ae696cb 0x1c8e24e87231251 0x17be6b485ef0999 0x19bc3934b6d85de) (w 0xb8657082e10cd2 0x1c9e4fd89391ee5 0x2d024eac34d13a9 0x16dc2da827906f2))) (q (q (w 0x20e2570c3b90766 0x12da41cc503108e 0x12de4d189230ea2 0x1d4602f805d11f9) (w 0x16da423cfad1be1 0xe2247ec4850a7a 0xbc32d43898362 0x27c23880948cb7)) (q (w 0x5325a0c1df08e3 0x2dce0898a7b1646 0x2afa5bcc2a91685 0xa8442d4abf8682) (w 0x15f424087a88543 0x82c10f814c96ff 0x9ec3074b8180ba 0x1ebc558866b105a)))) (q (q (q (w 0x824657837d0fce 0x3f1c2a9466b8226 0x4cc63247af95aa 0x2ac62d0843e8fcf) (w 0x10fa554caa91e85 0x3274278851b08e6 0x13aa239c697094e 0x146e34b861b08f2)) (q (w 0x2b5602e803b0299 0x15ac2ac8b410869 0x1a5c2018b128ad7 0x44402c82a29627) (w 0x1e3c3c3872f0f2e 0x1661dc83b304f2 0x63e0c4831f031d 0x211218fc58d1b8d))) (q (q (w 0xfb47b744a5894a 0x21160798abc8b1b 0x2af625580ed0995 0xadc0d880cd1581) (w 0x271423486ec9683 0x31401d896301c2 0x35b42a487bf0032 0x2da41d98abf1582)) (q (w 0x2d0435682b7148a 0x1df200cc34706fe 0x9456640c581ce 0x211467c81630996) (w 0x17e2422c1dd0ac2 0x20e04187db08b2 0x15d621784330ae9 0x208a3edc57f18f5))))) (q (q (q (q (w 0x2ccc4f748239362 0x14041804a458916 0x8745c18410957f 0x1f9c64e421d89ce) (w 0x2b3600281028fcf 0x2faa2e3c5930b8d 0xaac1024adb95b6 0x17dc2298b109667)) (q (w 0xf4a588c1fd0bea 0x29d42d64b8f83a6 0xe4c4c04a758a72 0x1ee612287b89303) (w 0x44c408c8111235 0x2de45cf4b958afe 0x2f0448d4b799712 0x13bc28f86869713))) (q (q (w 0x1a1a057c0ab015e 0x133428e84730166 0x1a5c25380af0996 0xc442db40af8baa) (w 0x11ce01584ce8623 0x132e65f8db90819 0x147609d869b09e9 0x147e02f805d15c5)) (q (w 0x13aa34bc9471255 0x251e34684f9094e 0x15c25cdc91313b1 0x112c6448433128e) (w 0x15c661e8cb08897 0xc16342830509e9 0x2e7e2c084810b59 0x2cce11c8b33046d)))) (q (q (q (w 0x2e862ea862b1d69 0x2c625d9c4071a91 0x2ac0054bb58e3e 0x2ede6bf8d5d0157) (w 0x2b325d9c1391765 0x15645844acd8012 0x2c260de8cde8ab3 0x2c2a5dfcc810815)) (q (w 0xaa615482af1686 0x3612585c0610849 0xa5c5314bc18d7e 0x2f1635c87031c12) (w 0x13e46968bb71905 0x4e46c64bcf894e 0x2fc28f872897b3 0x270635689c097bb))) (q (q (w 0x36c528ca51155d 0x202c4d188130e7e 0x1384272870897ef 0x2fee14b866289cb) (w 0x2ffe2ea862b12ed 0xfbe014845507dd 0x25c25aec0d116b9 0x15fc38d4c078252)) (q (w 0xc74131826a8e37 0xabc1c68f3684d7 0x33444e4c11838e 0x385a458c8b1110e) (w 0xd1c44d4c1d8372 0x12b45564c25919a 0x260c06d88bc955b 0x260e21f85f2917b))))))) (q (q (q (q (q (q (w 0x23b461bc49d13a9 0x30f6472890b114a 0x116622c845519fd 0x1b4c13c843b13b1) (w 0x34943dd83b90766 0x7960f285908f77 0x1b9a2c8c0cd1c69 0x1b0412b46e78c82)) (q (w 0x3e8417e46c18cf6 0x34c5714c3f85f6 0x1b32620cf4b0186 0x310e1a283b104aa) (w 0x311648d82851369 0x31360e885090c3d 0x1274089837305fd 0x1946387865086e7))) (q (q (w 0x33aa315c62b0ff9 0x97c223470f8d1e 0x111e0288a1484bf 0x14823fec5931745) (w 0x73c6cd452186ba 0x106e38b841a942b 0x28b2517c101145d 0x12b45a4438d871a)) (q (w 0x2cf62818b3c945b 0x2cea41cc7171071 0x1c2c2f64b3b8e26 0x163607e858c8bdb) (w 0x1a5a28dc4030a35 0x11b422546978b3e 0x22f61a688bc8897 0x2dfa1ffc64b07fd)))) (q (q (q (w 0xf7425b4b4987ea 0x77e0ef82a8896f 0x2912154c4390a9d 0x43c5c04439837a) (w 0x368c138818e8a9f 0x2dfe1a28cba948b 0x35120b6c16d0869 0x2e062ea8f9103f6)) (q (w 0x1b3a5d1c2451761 0x3eba286c6af0a1a 0x2ec60a7814d021e 0x3c3262ac4851e35) (w 0x17c02e87331f5e 0x3d472747339762 0x13ce1a684f29763 0x316e2b0850315cd))) (q (q (w 0x6c41bf8e951e69 0x31960758d9e98c3 0x2b2e2c98acb1719 0x6a423e82970cbd) (w 0x171a202c139080a 0x13f438b85670396 0x197e73985f68b8f 0x2012572c58f15c9)) (q (w 0x5824c6c49d131a 0x19fc4d04b8d8252 0x31b630289bc98d7 0x287e11c8a1f160d) (w 0x167635f859d0e05 0x17d41f781f7031d 0xfbe2ea8a4519fe 0x398235fc1410a15))))) (q (q (q (q (w 0x29160e7815d1c9e 0x12e424f84a11d85 0xb045144c71897e 0x14c42a1848c9453) (w 0x31162bf8c44891b 0x3c12639c1bf1855 0x253263ac6330a86 0xaf46b64c7b8afe)) (q (w 0x44c1a94c85866a 0x24b45b382fa86a7 0xfa42684b679262 0x323e582878e9913) (w 0x1efc3e289b10e35 0x17862f088168e37 0x10b240bc80b18a9 0x139c6ff4c918e66))) (q (q (w 0x13a637482f109d2 0x1fb240bc91f102d 0x26b21fbc48107ee 0x3bc2251c5790946) (w 0x1fb641a842d0c72 0x16d264bc5411a61 0x7046674c998902 0x25e66ac8978993b)) (q (w 0x183613b827b0c19 0x14f42d6843b0d95 0x16b63c887ec8877 0x292a3f6c0450441) (w 0x10cc5e04a4b821e 0x32b60738d4a9783 0x223a026c4770099 0x68a23bc8a5019e)))) (q (q (q (w 0x254227849308da 0x1960428065013a 0x27616280e505d1 0x22e20d1c73b1171) (w 0x36a4264444f86c2 0xe0c3c4446d8aba 0xbba2aec6b5057a 0x239a35acbab1bd2)) (q (w 0x19dc54f4cb18a76 0x2d0c0ef838e996b 0xe3e2ca843483bf 0x2622cac1c70f4d) (w 0xdd445c409980ee 0x1e9e2cc8bc086eb 0x8ea4a8c0fd12a1 0x3547264bc18562))) (q (q (w 0x13cc5918590996f 0x33161478220997f 0x2a62579cb8515e5 0x333e2bf8ce50cce) (w 0x193410488f5050d 0x254a13fc38504fe 0x2fe417742879a66 0xd861b08c3112e6)) (q (w 0x225645c88951d55 0x23d602280430611 0x226a508ca111171 0x198a5fcc5390a82) (w 0x115c67f4cd58e26 0xb74060854a99af 0x242c77588e48a97 0x872670c88f19bf)))))) (q (q (q (q (q (w 0x39e46ff85e109d2 0x87631485d50432 0x1c7a1f5c3eb0869 0x331a274c8eb0256) (w 0xf44754ce58cd2 0x87610e88c699cf 0x1a0c3ff84e70bc1 0x2e7437d830b0bc3)) (q (w 0xca46e582190d16 0x17841844b9d8c5a 0x372c10c868b0616 0x2d4477645e18c5a) (w 0x11e410c887496a3 0x178414b8b8317f6 0x4ac4764875973a 0x98412e4ced8e3e))) (q (q (w 0x33b405182e7098a 0x3e5a051c50b0e3e 0x1a0c13582e704c2 0x2e7414b8b830ffe) (w 0x21f212ec62d0bc2 0x2f32130c89316ee 0x21fc13088bd1efa 0x2c010806d0316)) (q (w 0x4dc098819f0dd6 0x375c0848377093a 0x170c2f0826b0d06 0x22e41a08dcb0b7e) (w 0x18b419487171216 0x18b46e5850311ca 0x97446b818b91da 0x1a2c258826b0146)))) (q (q (q (w 0x10bc6e583290432 0x1ffc341867b17f6 0x2e742f082971706 0x28e43a862d043a) (w 0x3a9c11c80431f61 0x1a0c6eb82190146 0x178414b8b830ffe 0x375c093862d173a)) (q (w 0xa5c5c187ff0d06 0x28e2f0862d173a 0x21a444388b116a1 0x62c38f84e90256) (w 0x7c596818711ae 0x3e5c2e4802100da 0x4c40cf81970dd6 0x86414e84b104d6))) (q (q (w 0x49c08483770652 0x18b46e585e109ce 0x3a9c7d8412b8d16 0x14431682190256) (w 0x18742088943074e 0x8642f080a31416 0x1372028c62d0d16 0x85473740a3958a)) (q (w 0x62e389895e8257 0x1a5a028c051118d 0x1e420cfc6550806 0x339416e4219868a) (w 0x9762818bc8843b 0x2fc2130c95510ed 0x10462a380cf0362 0x320a258cfaf1e75))))) (q (q (q (q (w 0xe4c7a844c58ada 0x16fe4fb8d2c89d3 0x242a2e1c71d14dd 0x170a2e4c03d12b6) (w 0x943ec45c389fa 0x1a8c5c08f911516 0x178631485d50d16 0x187610a82a50465)) (q (w 0x251a34bc4f90601 0x1322201c4030b42 0x3dea264c4a709f2 0x1bae07f826f175a) (w 0x3dd41f38db70d69 0x145a3ecc5d50bea 0x854095826d054e 0x3fc0f9826f0d82))) (q (q (w 0x145e316868b0dd6 0x32223ffc5bf18ed 0x16243ac43513ee 0x1efc16d83b9049e) (w 0x1ec449889fb0eba 0x34406081bf0f56 0x37dc36748b18682 0x24b45a58791198e)) (q (w 0x1d54127857d1272 0x2dcc59489270eae 0x3a2c01b803f029a 0xdf41bc88b105fa) (w 0x6fc08983411456 0x242c06880c1056e 0xe42fd805111ae 0x242a01fc141059e)))) (q (q (q (w 0x93e0a082cf0072 0x93c458c3411a55 0xfc69b875713f6 0xfe46b80510226) (w 0x2b843ca848b0545 0xdf43af88130e5a 0x1d743e283b306f2 0xdf60fd87d8849f)) (q (w 0x22ec127c24f00a1 0x1440898d37037e 0x5042698aee8e5b 0xba43418f7a8f2b) (w 0x1e5445280ff04de 0xc04396832f068e 0x289c28b88a48e5b 0x22ec12988e510ee))) (q (q (w 0x172439683451976 0x1d743b689a30f8a 0x44c2698d370eae 0x30e2129c1bf00a2) (w 0x1d5c3ae89390f8a 0x24ec29f45c9868a 0x147c39486370da6 0x150405f85c9029a)) (q (w 0x5622e4c345037e 0x21da396cb7f169e 0x1724452872d0a2e 0x44c69184d31692) (w 0x142c0df88b900a2 0xc040a084d30b52 0x17261bc8c848a2f 0xfcc29e85770145)))))))) (q (q (q (q (q (q (q (w 0xea436089d90e12 0x7cc13a86570256 0x18b434586eb04de 0x4ae02881131a46) (w 0x17241dc824f00b1 0x1660288113037e 0x26c457188b70299 0x1f141a9892d0eb2)) (q (w 0x2fc02c87bf0f86 0x14408983470196 0x4ac4524059837e 0x17242858b4900b2) (w 0x16a412980bd0a2e 0x144089814109a6 0x242c45c8301037e 0x18b446b803f141e))) (q (q (w 0x9f4497403f921a 0x24340c5803e80b3 0x177471e87ee807f 0x335a095cad90c22) (w 0xfbc588896f08a2 0x2f409588ff0baa 0xd0461e8ae9038a 0x18b402882cf056e)) (q (w 0x4ae46b84b30d8a 0x3c47778d9b0015 0x21dc4528f8b03b2 0xc6406c817c83b3) (w 0x136c3b381151156 0x15e475b84130f6a 0x16dc29f86cf0afa 0x7640dc8347172e)))) (q (q (q (w 0x215c496880d16f6 0x1f9450689b70ee6 0x118c47f8ad90fde 0x223c00d812b1172) (w 0x12cc24e853911ae 0x62c362805109a6 0x4ae132888e8037 0x6e316868b0036)) (q (w 0x4aa0ecc5a30fcd 0x223a095c62d0d16 0x23dc316868b101e 0x3b3400d890c849f) (w 0x23b4127812b00a2 0x93e01e88ec8037 0x242a01dc03b0235 0x4ac00d824f849e))) (q (q (w 0xbec01d82f88037 0xc8c68a403b856e 0x34a2095c599155a 0x1ee2129c6bd0596) (w 0x9965c18def0c32 0x6e00d8abf111d 0x237a132c2650ac9 0x1adc2e6427d99ce)) (q (w 0xa1c45c42f98abe 0xd4e3c58f74850f 0x380a1f7c2e91171 0x104e29c8bf5065e) (w 0x2c7a228c70b1789 0x5a40d545178372 0x198c14c809a8bbb 0x5a459c409b9bde))))) (q (q (q (q (w 0x14660d285188c23 0x308c080865b1c3d 0x196e20384988c33 0x5b40c480770929) (w 0x18a42ea835282db 0x342c38b84628313 0x22e400d81410a16 0xd4e45c85e10602)) (q (w 0x23da2f0cbfd14c9 0x1a8a35bc30109fa 0x1afc00d46c18c5a 0x12c235fc6b70602) (w 0x31a47958d271efe 0x1d544d1891f125a 0x2b62258c49d0eae 0xfd424e8f2b1882))) (q (q (w 0x2a4472046eb87f6 0x3d2c61f82b50cd2 0x30c5828ae30f06 0x22e42fd80bd01a6) (w 0xfec1fa849d0226 0x6c37587ef0f66 0x105c0a540c380a2 0x6c08984b10186)) (q (w 0x294c79a40c380a2 0x2434356894d0b0a 0x18b41378d7704ea 0x50402885fb08ee) (w 0x3cac05e88b90036 0x268c48f886318d2 0x30c26d87f30ff2 0x14400d849d0226)))) (q (q (q (w 0x1b02061c8ed11ae 0x1a2c061890b0e2e 0x1adc1a986bf11fe 0x167c53140c391ca) (w 0x140c47b43538caa 0x29ca061c3010186 0xdf418043f58baa 0x3b44d5437d9172)) (q (w 0x2eac0588fd70202 0x257a1fdc61d0e76 0x30e06188f70e3a 0x19240f98bab02a5) (w 0x37e448086ed072e 0x1b2c3678635065e 0x258c4058857182a 0x1f944d18a0d10ee))) (q (q (w 0x2fac40b848b0902 0x14e445281b317da 0x18b4061801b0d5a 0x14445c818b121a) (w 0x23fc145890b07ba 0x22e4145846311ca 0xf2c59889ce882f 0x1484258c1c9072e)) (q (w 0x2c75a867b0d06 0x105c1af89e11232 0xc0400d81410a16 0x22e431680c30b52) (w 0x1a0c4fc8a1e882f 0xba40058249054a 0xd7c07f89e10162 0x18b40c583fb03f2)))))) (q (q (q (q (q (w 0x13e447640b18d16 0x294a1fdc301082e 0x24fc6678c9f070a 0x6cc2a08d231692) (w 0x44c2fd86ad114a 0xfc2bf80b100a2 0x5041fd84d30a16 0x30c2d483010036)) (q (w 0xdf448588ff1172 0x134c285862d0516 0xc0400d814107f6 0x1c7a058c0c30b52) (w 0x18b4351803f0dd2 0x142c4a280b10d16 0x16a400d814109a6 0xdf645c83010186))) (q (q (w 0x18b4005821b0cb5 0x1d542bb89ae87f7 0x15c021814f10e6 0x105e10d84070472) (w 0x3fc5508eb50a15 0x14861b6871e89b7 0x1c7c203891d0015 0x3a9c31082391d92)) (q (w 0x85414686590cae 0x148226dc4db04de 0x148613782e90cae 0x1be432ac1391c41) (w 0x15232bc5a90e3e 0x37bc5a9847b0212 0xdfc20b829d0456 0x1c2c1b6890d05ce)))) (q (q (q (w 0x3fc550850b0cae 0x18543098521017a 0x136c33d86830d02 0xc040a080510c92) (w 0x22e435180b10b52 0x30c0df862d0d16 0xfec28544178036 0x50407f80fb01d2)) (q (w 0x16a418088b90036 0x139447643fb8186 0x924758836d0e3e 0xfec1378b2d05d2) (w 0x105c0a9867b0d06 0x2c406185a90602 0x1a2c45c86a306fa 0xdf605888d70c5a))) (q (q (w 0x198c55084790ca9 0x19ec14b85210df6 0x142a20bc6810d06 0x136c137841701fe) (w 0xea438f4297852e 0x1a0c13782e906da 0x1a8c14b815307f6 0x6c0a0868b0c5a)) (q (w 0x30c2d483011172 0x3482137c37d0162 0x16c214bc5790a5e 0x1214405851f1902) (w 0x2fc44d489a30216 0xba61ee8ad717de 0x1efc3aa81770291 0xdfc08981a50a32))))) (q (q (q (q (w 0x2ce446b88a511da 0x11dc29d82e882ef 0x50445288ff11ca 0x24340bb84f91672) (w 0x30c058826f0c5a 0x5de18080510036 0x17541fa8a8b0a15 0x6c0a0871f02ee)) (q (w 0x2c406185a90602 0x18b434588b90d46 0x7ec3ec846282ef 0xdf631688b90602) (w 0x215c69280750979 0x12043e08be90e92 0x43c02f851f141a 0x2b5c28b8e030216))) (q (q (w 0x205c5f78bf10872 0x11dc29d83dd068e 0x14447f88e5147e 0x1a2c3518b390282) (w 0xfc1be88ed09f2 0x5dc507801b0dd2 0x30c058826f0c5a 0x235c13788a50602)) (q (w 0x1c2c1e840b18162 0xcfc5a040c38d72 0xb3c01c88ec82ef 0xe600d81410162) (w 0x18a42ea8e5319fd 0x18fc5838b0084df 0x10c450b826f09c2 0x2dc342803909f2)))) (q (q (q (w 0x14417880b1059e 0xa6427081aa86fb 0x25ac3318bfb0aca 0x2cc1be84350c7a) (w 0xbc434580b7059a 0xe402880b1059e 0x2ce68486290baa 0x258c5468f351199)) (q (w 0xadc3ab875513f6 0xcc456a8eda816f 0x2a241d98a3b04a2 0x3cd443287c70f66) (w 0x184446b82b706fe 0x34a435580b70356 0x137c27384e10016 0xa2c5d082750532))) (q (q (w 0x24343318bfb0aca 0x33fc4b581e907d6 0x2ab421a863d0312 0x14434585fb0166) (w 0x192427c80b10036 0xe431485d51a12 0x2de4d18c708167 0x235c1bf81771149)) (q (w 0xa2c5ff8257121a 0xb5431485d500a2 0x2ce058801b0166 0x5dc00585dd113d) (w 0xdfc51184e709c2 0x37bc5fd85650532 0x23441258df5121a 0x2ffc5d08257160e))))))) (q (q (w 0x6c028868b0516 0x13f405986290baa 0x227a059c0b10072 0x234416a837f02ee) (w 0x198c2708d090a4e 0x4ac195890d0aca 0x6c028868b095a 0x18a42ea84fd0162)) (q (w 0x2cc14586bd0492 0x12bc129412b8072 0x10d40c481fd0016 0xe40598ba10256) (w 0x167 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289377796),(8,57180443811892),(12,38388006751547119590703133),(13,1892376),(22,8560320698774942154901),(28,16980435158),(29,767548819398283230912360677397),(30,16979255381),(31,1040400789665407001),(37,4685968444562810036279),(38,15436669071),(39,1148524020133961863),(40,1892406),(44,3763419539254957645828),(50,67706339872994892100804743),(65,70126146921143557438939268),(71,549707644132965457773498335366),(76,62870636581019528467644549),(77,76775608026058168688844940),(78,103366240968851),(81,29319919527919614054105110),(82,38388006882171852031696951),(84,6896247072203837765527830072967172),(85,83023128215684),(87,571997517233665424539738333316),(88,1892404),(89,1139537714687451342),(90,140204712886460),(91,15384998935373962969094),(92,116010960257179),(93,118209647976595),(97,1148557008167354556),(98,117108257235081),(111,124807321936022),(112,2535531480880623379406947543465988),(113,3800421137435417001991),(119,9445872513898264248477),(140,1153061705292685465),(141,6287759928510736227634058669236230),(144,100615582834820),(163,84626762872026988114264072),(168,9445872497404247769248),(169,1071984270166999137),(171,815247201072816281),(172,1261043631469543441),(181,9335043388883103547537),(182,544756791260619565993779429509),(183,9224227824150620029075),(186,11363649242107861958661),(188,123709554892948),(197,17114652865),(199,5111711971772587458231506138464396),(207,9445881510652360188111),(208,42207532655818064223487422742362464392),(209,106115557081140),(210,1022608598670229528097451335705),(219,5756068777312087449624),(236,1148544913069760644),(239,544751954929953648937278734472),(242,77379554463065167384551569),(247,633901773896604295776607633568),(255,99517413433477),(262,10330469431197724491796),(263,77380661434359819540275390),(268,15089999637986056552494),(270,940927521757171778295085572116),(271,1265541735216627734),(274,117110941851801),(286,314465182133603519358027694100),(289,702645111263600673),(291,3542202753600629358668),(295,14362312789),(302,123709353894071),(303,1207024624592855044),(304,118761551241232),(306,5152341178068730746459020032852148),(307,1022576859608056048777141886980),(308,3468379716618840866835),(309,12819341489),(310,1148555360443424943),(311,1062976521022111948),(312,8744747577974843482260),(318,1139533865390080096),(319,8620910540316525224013882622099503),(321,140203236565199),(323,65289927318511755197464628),(325,16980435137),(330,38386900045993434027507756),(331,3579078225696647258134),(336,14905261980171404451857),(340,37480131907821365780660252),(343,106115355779217),(360,140753999012056),(361,4021840609816753848364),(362,139103053660317),(363,762659319474357768217977626628),(364,1866130252360779871084523250941964),(368,37782326446705681499455508),(370,33249297426095927156465746),(372,2576116112871543500057357624483860),(378,31435797966662248050589704),(380,77380587534781988810170528),(384,1892568),(385,999917329071923353),(386,74357129229051205103542439),(388,104465886920854),(392,29319845686869884097708052),(393,28412966809682178847457300),(396,155039394127890),(397,126941712344346214680379418),(399,9076811514592278274198),(400,1107991623890297013),(402,14020097521897922011165),(403,762601591975086493424551100422),(404,17181769911),(405,1108009767241474203),(417,1819489987679600669),(425,77380661434359820211380431),(428,139100905971886),(429,139100905914525),(432,9408979013654875119764),(433,140202833617053),(441,26297272838396777641328665),(442,9408969986661927780404),(451,2361467000100808409132),(452,2398315440155648008200),(453,77379517465976632725209116),(454,1139516821147631763),(455,123710025187532),(456,9445872502354197463197),(459,12953575596),(460,17181884516),(463,140200551833772),(464,17114325164),(469,1076464776828543126),(471,122113314269277611589206048),(477,1148557006153900192),(479,38387195225417763256680495),(493,54500457447871422539462124349494984708),(496,12101532542244747419653),(498,131407076245671),(503,103366039601204),(507,31435871776159289401966624),(510,13208364209916567019527),(511,38387232159456451411697686),(512,12618036868861837647879),(513,127008023158991),(514,5152301558848911588035202412298375),(517,119696643221686665118744605),(520,37782068115730203068801032),(521,1032496701269499159556506951748),(525,1139536614907355324),(530,31435023104301719850500104),(531,423386195876323335),(534,224306412503116),(540,3579082717201176887313),(541,114860939934234693262360653),(543,1031444175731146949),(544,1639370194458026028),(547,126458401448087),(548,8560320698775747829966),(549,9298167940976609992911),(551,139101174472756),(552,1148557009710989532),(556,127008962617485),(559,140752589430972),(562,16980385985),(563,33551012250551835888664620),(565,126457864577158),(566,77379554463064068074348704),(568,7637744768020833730696),(569,8117526774614708232325),(571,85772108210197),(582,37782474056700813969571856),(587,15034097808),(588,1071984270166769830),(593,3579082731498989207584),(594,3210107310480587538436),(600,9224241334948898111645),(602,1035907085977722889),(603,15385052987366524493860),(606,1866192158128120523177374324523020),(610,1139528917520195732),(612,120960709206212),(613,631423777459952433327488295118),(628,106115154362503),(630,999917878962077846),(633,11363757328498918924313),(635,1013428127954018461),(646,1711436584253612092),(647,12986944727088527310875),(648,2555893126203498307696430466383880),(649,117108257235078),(653,70126220951342823417462991),(654,999917328870719671),(655,218254735982601),(657,32946770778245046251143196),(658,1139548704904274066),(665,8191327264456335212694),(671,1585320400316006429),(674,1315079681447600149),(677,762601289559132622183368695814),(678,96725429056282854917668884),(679,3800277004653611393031),(681,140750441906333),(682,123709890871453),(684,8080633258976881049740),(685,76473782494107423305220253),(686,15385156547615750807578),(689,77380661434359820748185790),(690,76775866388575340004491462),(692,139103053717710),(693,547233879785268492816664854664),(695,9445872513899338244253),(696,886458763716739102561779728391),(698,1135030266232430748),(707,108210962388052657274740804),(708,9445881522749001294014),(709,26296424243129542303227924),(710,69218862224589580804358277),(712,10330415388002196004872),(714,869299194304897169),(718,1153061708849963198),(722,7674566190327542120583),(723,9445872501804106473676),(725,8302025743848468381841),(726,7707625164623737894349496530616364),(729,2629943),(733,7969714102104837243029),(735,7969952822025702842501),(737,127008694264001),(739,139103322169501),(740,4611978784842451255318),(745,8264843959344669401113),(752,334873576312386454023856961161947146240038),(754,38386973832963681350492182),(755,1139529467276009619),(756,9113736533434378395812),(757,77380587498748243787415740),(758,140204712583349),(759,8597155632980245651604),(768,15237582629113283747895),(769,77380661434359820144066734),(774,13208337187766832341039),(780,990910679572979845),(782,1044962120096407716),(783,972878135564640392),(785,1026939476591943827),(789,127008962683013),(802,2250741493063529701382),(803,1112516666678870180),(808,1148557007093506231),(815,70126147137343280272146580),(821,2089328375840462830992616904319001),(822,9445872502353861918877),(824,1927607717301207090),(840,1387141674538803220),(843,15503909077),(844,76473819383094722090934476),(848,11363649242107862032389),(852,140753059356825),(858,70126147123832480853303460),(861,1153061709319733421),(865,1144052860663226554),(872,37783433354946639397535773),(876,1107986123713929267),(883,9445872497405053116589),(890,19647332235236435579535368),(891,9224480046622218576019),(898,1153061708313116862),(899,1135032458745126981),(902,990912329042010308),(903,139102718009527),(906,77380661434362018496241847),(909,11843381705806361255968),(912,213856219611140),(913,26297272838395678129823769),(914,216055242866692),(915,15385147558008749203492),(916,217709342736460),(917,103915996954781),(919,222652312633348),(920,135255501217945),(921,15090697706923012390937),(922,26296350433634148407255060),(923,15385147558008749203476),(924,7084410015749225414812),(926,1873531533537984534),(927,3547445),(928,18135842874288826065534996),(929,77078245408419437031456921),(933,29319661129369800717606937),(934,1153060606586691772),(935,66498779238544706290983045),(936,1022569908321504767205248802825),(937,153387912511564),(940,3449113),(941,232759023736076107084845989908),(942,3514649),(943,3547417),(944,3186971),(945,3219739),(948,3350811),(952,3514653),(953,3547421),(956,3252517),(958,10268852361),(960,116011228913830),(962,38385793119740276307787796),(963,216057927548972),(964,126035017979635242799349786),(966,213861052039244),(967,222105241501740),(968,224854020571180),(969,886403153092134329877170602060),(972,14811038588906117376638985),(974,3350833),(976,68007870329103000978653317),(977,1711498158918287452),(979,9445881518899636953303),(980,29319919505397767626555414),(982,12101532542246559785030),(983,17181450397),(985,3547447),(987,222657145061452),(989,63144820480369490933441471402379542560),(990,1022593786340566712798478581847),(995,3547457),(996,218259904036963),(999,3449161),(1000,3481929),(1001,70126110063690805182513317),(1003,41543364900656515875497789603230171316),(1005,38388006895682650913603616),(1006,1540287703248216083),(1007,1878068121400131634),(1008,117110270763141),(1009,117110270566547),(1011,1040453574210543748),(1012,15385147558010427047996),(1014,1035927981531652233),(1016,609123930057148818479163097175),(1018,38388006895679902000398401),(1020,3514711),(1022,123709488275639),(1023,68916741670855888661094548),(1024,16980386007),(1025,1000348642757232654570198564870),(1026,1540287703248683030),(1027,1031424932129742981),(1031,135255501316249),(1032,38388006882169101574660118),(1034,9408965508355497320620),(1035,4612140935321771155488),(1036,9445872513899271258316),(1038,126034501659974905484714052),(1039,3449189),(1040,3481957),(1041,2924897),(1043,3383655),(1045,3449191),(1046,3481959),(1051,1837521980321570894),(1052,139103322153108),(1054,99516809379987),(1055,1860053722890649650),(1056,140200014872726),(1057,125358352932996),(1058,8302007727797335957652),(1059,12282331268),(1060,1035949974516048078),(1061,100617461858437),(1062,100616522317956),(1064,6641530511650326749316),(1065,5192923331761314540496532849467602),(1069,1819489987813892140),(1070,105015844151461),(1076,702640713217089569),(1077,113260906021007),(1081,70126220933327874010955926),(1082,65894427121817113412665477),(1087,810733705034899477),(1096,140751784042649),(1098,954862087518232597),(1109,1787976884513071108),(1110,14093884496541143916583),(1111,689132662241525788),(1112,11363757335096324431892),(1113,84628017354219986402648089),(1114,1842001386330562566),(1118,68725181423645),(1127,14942101404230292226054),(1133,17181745368),(1146,104465886683271),(1148,227807264501402406704774324244),(1150,1585335794821341216),(1152,106115624304785),(1156,869299193365373083),(1160,1540287703718486098),(1161,12618036870511105556559),(1162,309514329740841444447195701270),(1163,1107989974220185750),(1164,103366241001605),(1165,1720444885033271358),(1166,139100368904339),(1168,122414069556793613960232966),(1169,3416421),(1170,874017103607259134217353895945),(1171,28412966809682178847457288),(1172,11363577188362450542617),(1173,9408812373322977894598),(1174,3383639),(1176,3383607),(1177,2547993),(1178,18740379584583234373206036),(1179,25691961310803128658108438),(1180,3416445),(1182,1589839396126687324),(1183,37783433323428041827393568),(1184,3689546993467687747588),(1186,139102516584605),(1188,17282053276058650089243089997308100633),(1189,261235719509737488),(1190,38388006882169101775986713),(1191,38387195238940657437827097),(1192,117108525670534),(1193,972895731307806868),(1194,118761551241361),(1195,1396149973036736534),(1196,131407076188334),(1198,140202162692249),(1199,2097383),(1200,99516071190662),(1201,3383679),(1202,10268893316),(1203,11363568183911840456729),(1204,609133602755031907851511668878),(1205,140204713017564),(1206,1153060609405583580),(1207,76170886956420412948971652),(1208,972883632652992648),(1209,1148557007965921461),(1210,8117540287063797440665),(1211,1139538264443338925),(1212,4990042280206309504224483861782678),(1213,2531613),(1214,1535794549719973938),(1215,37783433354935644885319712),(1216,9076798002144061431991),(1217,71335183677961896652873934),(1218,9445872500154973225117),(1219,2892119),(1220,3137889),(1221,1724931989905735712),(1222,3800421139085556629524),(1223,3449141),(1224,1445708813008764960),(1225,1148557008502751404),(1226,2941271),(1227,68916889258320926755881157),(1228,1153027619962585248),(1229,140200014823574),(1230,140203236188310),(1231,1787975784867209222),(1232,140200014921878),(1233,3416405),(1234,16980386005),(1235,102770058275970783923052564),(1236,29319845709414273399390228),(1238,29319919527919614859722784),(1240,3514721),(1241,10330559516384881221654),(1242,1720444885033402462),(1243,3449173),(1244,25692699239112873404039188),(1245,123709488251063),(1246,115465033918161135642271766),(1247,1720444885033402430),(1248,38388006895683748143300637),(1249,14093884496543291547703),(1250,14093884498192558989367),(1251,128098943803457),(1252,38387453479834795660148768),(1253,314473646274736963223181254703),(1254,15827698275141298602004),(1255,12953534641),(1256,11363577185613537116185),(1257,38385793097219529056239648),(1258,4612068869479248314397),(1259,84122639433780),(1260,3320765255823988736044),(1261,15101255873),(1262,1107986125593690247),(1263,10330320810210863775751),(1264,103366241001619),(1265,117110606307475),(1266,117110136283270),(1267,9445872513898734166197),(1268,990910129817165977),(1269,1148522370866495638),(1270,16980443262),(1271,1261043631469527057),(1272,7305734894393693896839),(1273,9445872513898734067869),(1274,9445872497403912134830),(1275,121510330744989),(1277,3416373),(1278,14020088513050138288205),(1279,2793781),(1280,954842291477094409),(1281,13134568226422474448981),(1282,13023815693936053395461),(1283,37782510923150869070585881),(1284,7748456756011550802067),(1286,3514709),(1287,17114833128),(1288,118210453495860),(1289,1720444883154198590),(1290,106113140949127),(1292,15384967400829514850324),(1293,17114529985),(1294,314474552415622775944287592494),(1296,6896712542192339286123809593303060),(1298,4612235505416387600413),(1299,703187724824897537175839735820),(1300,968374537346662550),(1301,215421214167891416914290016281),(1302,9076811514592278274183),(1303,1044961021927006341),(1304,37783433305389451108917273),(1305,3121509),(1306,1391681012522254396),(1307,14020088513049064284205),(1308,6896712539471997906047565113270292),(1310,116556621946973),(1311,17249067132),(1312,69823731201487537983512728),(1313,123708011634841),(1314,972895729965277332),(1315,4612235510912603635741),(1316,972861641278545941),(1317,1261038133911388167),(1318,1445725307562344510),(1319,68626588210679803741823939762308300822),(1320,841892317581220102634742194196),(1322,9445746381771072979101),(1323,3449175),(1324,1724930340168572998),(1325,140750441848977),(1326,31435650401713008196976648),(1327,31435650392705809076453384),(1328,31435650401713008331194376),(1329,9445881522749001547998),(1331,3320765255821304053764),(1332,609124836751513529451044126807),(1333,8265145769249046364316),(1334,130307698565256),(1336,12544348967910376710164),(1338,37783433305411993446514748),(1339,37783433305410893599178784),(1340,17248010364),(1341,1387141674270367780),(1342,100617461989524),(1343,12618144956902162448454),(1344,1535784652907249672),(1345,31133049881308641494245398),(1346,139102919516317),(1347,1148557008636985518),(1348,11806488200064608370720),(1350,11363577184513824161817),(1351,127554355789873),(1353,8302034751047588880529),(1354,1396149973036736550),(1355,71333560125763488272449669),(1356,38387896215219308503482400),(1357,140752589349017),(1358,1531274456545263635),(1359,1107986125795016852),(1360,99516339626118),(1361,38386973868998526354579500),(1362,12544348967910376710169),(1363,1148555359906676919),(1364,9076667379610174193814),(1365,11437553318590417379366),(1367,12544222866021097578525),(1368,8449613208337075839173),(1369,9445881489759759761553),(1370,1711437685778513980),(1371,37782916796576829731733536),(1372,9445881521099734106327),(1373,10268688480),(1374,990910679572979859),(1376,19647332235247982129446932),(1377,37783433305411993916112928),(1379,12544348966810663755796),(1380,1148517422460141725),(1381,9445746394417134674080),(1382,810733705035423879),(1383,14130701413602044952646),(1384,1441249191900184608),(1385,106115691421853),(1387,1531279404817883156),(1388,1531279404817883218),(1389,14056873898312282120217),(1390,4706086072895540145821421006397460),(1391,114860497212360430753120276),(1393,218254266122244),(1394,9445746396066469290144),(1395,1148541614803320989),(1396,4612100396326377136148),(1397,38386973855493776128655380),(1398,14020088513048997437500),(1400,37781330218940160975044630),(1401,314470320990746151607964385324),(1402,15385147574503101579341),(1403,9076653868811292082326),(1404,77380661425339424266764448),(1405,1531305793096949828),(1406,103366375415972),(1407,140753998979285),(1408,127008962560166),(1409,972861642219069576),(1410,1824004580007124998),(1411,127006076666023),(1412,1261061223655587857),(1413,31435023104301719850500113),(1414,869295345544577172),(1415,3800484194429753286741),(1416,1135034664815968389),(1417,8523409190731657134287),(1418,31435650392705808942235656),(1419,103366375415941),(1420,17181630677),(1421,7084112724841128697881),(1422,7084112727589907767321),(1424,17248559230),(1425,2531609),(1426,217707194990636),(1427,32644834507279762436161544),(1429,9076811514592278274246),(1430,99517749108884),(1431,140202162692289),(1433,70126110122239798958686340),(1434,29319845686869884097691656),(1435,9335097462319832473764),(1436,864776896871931929),(1437,1148539963723669654),(1438,1013427028241186973),(1439,12987070831177568067609),(1441,106115557081245),(1442,17114603733),(1443,27808430166941764950343700),(1444,436896997912608790),(1446,3800443658184345960468),(1450,38386973855493775927328800),(1451,7140250064340488503568602849550356),(1452,9445881522749001547966),(1453,8301850071023783952520),(1454,1769943792292634630),(1455,15571017881),(1456,117656267792479),(1457,972894631594008597),(1458,886461786031288140784654999584),(1459,15237402456538739040278),(1460,38388006873149807557795872),(1461,10330415389651463372805),(1462,70427898945374173921714324),(1463,15571017941),(1464,62870636653085369849487502),(1466,38388006841633956350369812),(1467,38388006841633956014825492),(1468,9445602261083425579153),(1469,1585320401322909713),(1470,17181884645),(1471,11806479192864682352657),(1474,38387490413869084560539692),(1475,15237479035876493942822),(1476,314474552378630200908149293088),(1477,10367556615365907464260),(1478,972895727750684808),(1479,1153027620231053457),(1480,972865490711134341),(1481,15504023768),(1482,38388006895679900456771609),(1484,140750441906321),(1485,56826586148181901351099326660969087020),(1487,1585336894333091919),(1488,127008962699399),(1489,1135012671898640540),(1490,103366240837765),(1491,14362140743),(1492,1535796200598241372),(1493,124807187701924),(1494,124806717800596),(1495,1040432131183132807),(1496,972877036053012613),(1497,1040450275608510599),(1498,9372081019710282047680),(1499,999917329071644804),(1500,1107986125795221654),(1501,824242854582960260),(1502,8560325178182092259462),(1503,119696643221686663910785053),(1504,1044941227429077128),(1505,999899734335553686),(1506,9445881522749001416924),(1507,1148524020133961878),(1509,6494006103054195196039),(1510,19647332235236435579551764),(1511,122060556394709),(1512,954848893111279751),(1513,104465887043719),(1514,1153061706769375392),(1515,139101174472878),(1516,9076798001593970188423),(1517,1153060605781270688),(1518,27203708975694171397595145),(1519,9298194926832661831741),(1520,140200014921881),(1521,140200014946457),(1522,104465887043734),(1523,103366241173637),(1524,3136320334185749331972),(1525,12544240884268098887705),(1526,3579051200253008257049),(1529,3579051193653321211912),(1530,1032498818955718821412696924228),(1531,13023838211936069525533),(1532,954848891298914397),(1533,139654017433791),(1536,1787959290313760772),(1537,1270064574820999191),(1538,3800484193329906098198),(1539,972895729965277320),(1540,3173083187703512612868),(1541,38388006895683750760792096),(1542,4685909893919564873760),(1543,1396149973036507155),(1544,7121240435907661799566),(1545,12987079838376621506589),(1546,12987079838376621940768),(1547,1153061709319692478),(1548,77380661434351023514378446),(1549,140204712845505),(1550,4612235510914549817373),(1551,88514981232656),(1552,140204712763580),(1554,7822284264151601283133),(1555,14094708658021262041135),(1556,3137817),(1557,12987070831176964505632),(1558,9408965508355497582782),(1559,1720444884831576111),(1560,1148557009039663292),(1561,4575283472122610548780),(1562,4575283473772683313201),(1563,4612077878327770497053),(1565,1004420927289540672),(1566,9298122900028573261874),(1569,114859759342613973703311405),(1570,14093884498192760496175),(1571,1153061709319692471),(1572,1135029716073300092),(1573,13134568226422474448964),(1574,123707340300424),(1575,881516070503235683983752314957),(1576,990910129817288852),(1577,38388006850642805812371511),(1578,1585320400853245984),(1579,11806488233050628382752),(1580,1004420926618452022),(1581,140202833780893),(1582,12101532540045589946385),(1583,114852565098902885035974693),(1584,314473646274561299195126587417),(1585,623989487689483388551901184148),(1586,990910679572783251),(1587,4021840617514677665836),(1588,1531292599561445461),(1589,140204578365590),(1590,7748727257969004527485739950465046),(1591,9335115471767049961629),(1592,12544200348022692020230),(1593,106390084249001693230407705),(1594,4612235513112969232461),(1595,8412688192243149996164),(1596,1837521980522930254),(1597,38388006895679900658098201),(1598,8043753310768959438996),(1599,1824027674583752780),(1600,1783495277937418316),(1601,120960709206164),(1603,140202162446514),(1605,138000857333908),(1606,29319919473846178935898120),(1607,25691813696313194063241222),(1608,693273625967052098186632232985),(1609,140750441848848),(1610,38385793119740276307787798),(1611,12987070831176628543513),(1612,1585320401457242144),(1613,131407076245695),(1614,1585320401457127441),(1615,38387896273767753061204000),(1616,140202162446517),(1617,7674638264415596716172),(1618,959366238379032733),(1619,6493974569610130817159),(1620,13134644787616005505101),(1621,130307430326404),(1622,7969952812676297179283),(1623,11437445232199360462895),(1624,9298113844446847803421),(1625,51509674068472335329081600336944316420),(1626,950360138837049492),(1627,4612122914324513988633),(1628,7674638256168252850309),(1630,1107989974220161199),(1631,37780887443024900887027720),(1632,881501563393400308432514744324),(1633,12544240884268098854917),(1634,1035932929870848134),(1635,14020088513050138124341),(1636,131407076188294),(1637,123709890928846),(1638,17181630617),(1640,123705595469974),(1641,67102983767830900373586054),(1642,1157556509699743918),(1644,139104731537624),(1645,17114603736),(1646,9445881522748464226476),(1647,9298113829601293017113),(1648,9298113859840010362933),(1649,17114603673),(1652,37782510954696409440813088),(1653,139104731463873),(1655,609136020532996765652402487430),(1656,1035946675980648595),(1658,118757524643975),(1659,7969961801733609947271),(1660,972865490711117959),(1661,309514329740872988338164072470),(1664,6457112614906776092808),(1665,9076770979996407218326),(1667,140750441652369),(1668,130857387728993),(1670,139102651064513),(1671,4575283472122610548773),(1672,272378244514564324466885181462),(1673,8265136760400524206236),(1674,140204712902846),(1676,869299194305134737),(1677,1148555358832697534),(1684,1126026915805282482),(1685,1387141674270367764),(1686,990910679573217413),(1687,3579051193653321211926),(1693,12544222866020157857817),(1697,14315015698960621871108),(1699,11363577188362316300317),(1701,972883632652992660),(1702,9445746396616225054880),(1708,9076770979996205965462),(1710,122060220833942),(1711,227799103071384259407772860436),(1713,720660063086346385),(1714,84122707067025),(1717,17114661057),(1718,19647332235249081641074710),(1720,127558449897625),(1721,140203303641304),(1723,17114661089),(1725,130307430326444),(1726,999917878962151559),(1727,122060220833927),(1728,9076770979996205637767),(1730,77380661420849021262217422),(1731,9445881521098660233422),(1735,9335025395928627650713),(1736,1139528917520195737),(1737,869298093988085920),(1738,1153060607593439420),(1739,1130525566757953671),(1740,15385134050509878386741),(1742,752184710319382660),(1751,8302034751047790600349),(1752,11437553318590417354774),(1753,11437553318590417379350),(1754,93696436884977388666396697),(1755,138554371571901),(1757,83568588398613),(1758,17114661080),(1759,38387453493361538668937248),(1760,11806353092076257116189),(1766,17114833112),(1767,140753998880921),(1768,126035018141776923609833493),(1772,1044952223686361241),(1773,1013428675696337044),(1774,127557644509337),(1775,762645420148287538240942415892),(1776,16510550121),(1779,125906363785364),(1781,11806479192865823432736),(1783,139654017433777),(1787,1837528577726980174),(1788,38386715538020300621275180),(1789,1153056760108163285),(1792,1842018980395655174),(1793,15385147560759206117436),(1795,123709689569425),(1797,1139532205316579349),(1798,2793783),(1800,15385147558008279416877),(1801,4848065414793214095374973951721618),(1802,3800484194429417340950),(1805,13134550210374361849892),(1806,118209782366343),(1807,116010624778388),(1809,4686022490505305563183),(1810,11474446838077608960055),(1811,17114603735),(1812,9372081031805513957568),(1813,4706086072895540253909463344054357),(1815,38388006954236044213231703),(1817,869298093988085913),(1824,37783433323425292444385340),(1825,1130524467044843668),(1831,972865490711117957),(1835,14811038588902268951642116),(1836,84122438541444),(1837,12987079838376689066064),(1841,115465033918169381509677135),(1843,7969961813278951940243),(1845,7010555477762455486575),(1846,623991905946860888497117528197),(1848,9664471121),(1850,84122774061188),(1852,15369699511),(1854,119302783664152),(1858,126452360929359),(1859,14563876948),(1860,14563311640),(1861,3763342978061292322820),(1862,76170886956420411942076580),(1864,210469454010749894714980565017),(1869,8781650078267037679670),(1871,972865490711134343),(1875,127555161342085),(1878,954848886466486293),(1879,562997787881807901),(1881,864795044384989340),(1882,1044962122311327879),(1883,1783478785128718412),(1884,1648378493358686257),(1885,100617327837351),(1888,11363577191111095369757),(1889,3320796782121629925382),(1890,1022421581635739802),(1894,4686035998007800537143),(1895,972865490711109768),(1897,1148555359906439358),(1898,7969952794534355206277),(1899,15237433991081509568537),(1900,103367843486942513972305945),(1901,3763397025106856566790),(1903,7969961814378463568008),(1907,1842007985816510510),(1908,15237582618667923464254),(1909,4612122914324849532953),(1910,11806353092076257017881),(1913,135802303979684),(1914,126457663250599),(1915,127557778727065),(1916,959370086871089305),(1923,1531279404348096532),(1924,12544240880419607060505),(1927,14093884496543895789647),(1928,15385039467769401614361),(1929,1540300898462031959),(1930,1842020078028251140),(1931,96718677692073663508422681),(1935,1819524072808636460),(1936,15385147574503235821645),(1937,58488607987598038720321357927275659296),(1940,1841999188716781584),(1941,1531279404482338836),(1942,14020088513049668362285),(1945,1711436585125814331),(1946,14093884496544365289527),(1955,1720444882952626235),(1958,9445881521098123124919),(1963,1153061705292882080),(1969,767611684168092490135570333702),(1976,14020088505352482988085),(1978,127008962543780),(1980,1819489987679658030),(1983,1540278906819895303),(1984,13134550211474074664996),(1989,88520953921552),(1994,125906699346101),(1995,12819292332),(1996,886453928013460645695355011078),(1998,6678405983748827086872),(1999,9445872482560639369389),(2005,100615448576132),(2006,12282159236),(2008,100615448477828),(2012,11363685274753373192237),(2017,1315106070867517444),(2022,8597155606588611043476),(2023,123707340300436),(2028,1873554624288948232),(2030,17114636513),(2031,16510656728),(2039,47152793000963047921557524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722804 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3545558e0d0975 0x274a095c8df11a2 0x9415b81bf151e 0x7f47ba83d70256) (w 0x126c5d084af0016 0x1444868b01040e 0x50427e8a410516 0xe427c86290036)) (q (w 0x235c05982830162 0x71c500412b8516 0x5240a680d5112a 0x69c3d881ad0eba) (w 0x13d4191810905fa 0x1af4095832b1a52 0xa4c23c847b0496 0x2c0430d863f040e))) (q (q (w 0x2cc2178a4104de 0x50434585d50c52 0x14405882b7059e 0xe427c84fd0036) (w 0x4ae27c88e48167 0x2c8c0ba41778072 0x36fa0c4c05f16d6 0x1ca459284810c9e)) (q (w 0x62429b8c011902 0xcc4606893705d2 0x3541bf8ac1067a 0x235c47f82b7037e) (w 0x2c405981770516 0x13f447b80510036 0x168c5e241778072 0x1e945068ad70a52)))) (q (q (q (w 0x1c2c01c868b1252 0x2c406a8177121a 0x2292129c01b00a2 0xcbc19f86e305aa) (w 0x1c2c1a986b904a6 0x1a2c01c8177121a 0x306c46b42538162 0x94c01c8177121a)) (q (w 0x13e447280b311fe 0x3440c440398072 0x5de1988ac08167 0x18020c4c5771ab9) (w 0x26e43cf85770cce 0x340f681750fce 0xe41804253856e 0x1ab47128db28073))) (q (q (w 0x1d9c18c8a3084af 0x42c087800f0006 0x53c0a48a2702fa 0x15043d2875d0ee2) (w 0x14415b84f3069a 0x6c0d980b1019a 0x28344d88b5684df 0x2f02141c01b0eba)) (q (w 0x15c03088790c5a 0x1c1a145c0390036 0xa2c5f983d71eea 0x3b044e888d903d2) (w 0x239c29d82830f4a 0x14415b81b304de 0x2c400d80cd0072 0x2b2c0f284348507))))) (q (q (q (q (w 0x21bc27e831f0e3a 0x79646688df11ba 0x59c12083171ec5 0x1d943bf825f02fe) (w 0xf7c60087250e92 0x12fc333849f0da2 0x6c40f2854713aa 0x424085810f035a)) (q (w 0x17ec65f814b029e 0x24c41a680cd0d16 0x28343b8875d0f3e 0xa0c48584f30f4a) (w 0x14405882b70072 0x3a2c54a417f8036 0x1d940b38241062e 0x43c0a28c0102fa))) (q (q (w 0x1e7c498834d019a 0xadc27987a50ee2 0xbf402c8956828b 0x127c2508015028a) (w 0x17ec2a389d5097e 0x28343cf8931019a 0x2c415b84f30f4a 0x243202cc01b00a2)) (q (w 0x23340d880191ae6 0x237427e862d0b86 0x242c0bf805911be 0x14405880390506) (w 0x332c5e740598036 0x5162c984a71626 0x5fe47b805911da 0x5fc28184f911d5)))) (q (q (q (w 0x9bc477417f80b2 0x16434b817f0072 0x13e420185be80b3 0x2ecc005417f894e) (w 0x129c27c8c7701d6 0xe448540eb82fe 0x9061ec8df883cb 0x97e0588b1d0035)) (q (w 0x1ca46fc8c0112ad 0x1b2c3388633093e 0x202c3d986ad173e 0x5d450688571346) (w 0x1cfc4e881eb056e 0x14e406a8ad70fde 0x97e12f81e482eb 0x226427c8b9301d5))) (q (q (w 0x1322075c25f119a 0x10fc21a898308ae 0x18ac28d800b015e 0x18a42ea84f9094e) (w 0x2be12f88e51742 0x2c400d803919bd 0x22940bf81d884bf 0x1441bf890d09f2)) (q (w 0x31dc0bf88a483b3 0x129c0ec8ac1017a 0xd04057825f09f2 0x14415b80eb037e) (w 0x2c402c81e50036 0x384412084be815f 0x268c15b80d50a72 0x24240e481a681d7)))))) (q (q (q (q (q (w 0x15ec075817f9136 0x219437689b506ee 0x3ae35687ab0f66 0x69e44d89090355) (w 0x32dc0ecc34b1649 0x2c0068c01034e 0xe141c184f5095e 0xbf454a810906ee)) (q (w 0x1964310820701d6 0x1174520847908f6 0xb3c0a08eb504ca 0x69e32485a9056e) (w 0xb5c4e88c5f097d 0x1d5c4fd89a31272 0x1de400080370296 0xd2c06a8b251db6))) (q (q (w 0x5fc3568539196e 0xbf41bb83850706 0x21cc075810905f6 0x117423c847b0cb2) (w 0xde32482b70bf6 0x914075c7d30c39 0x185401b8cd51bde 0x14434581a70c26)) (q (w 0x79405882cf0036 0x18b448683010d2e 0x85415280ea806f 0x2e7c76140eb848a) (w 0x127c0a584bf021e 0x20fc3ae8a0d1362 0x14e4546879f0f4a 0x8cc0f488e501aa)))) (q (q (q (w 0x15c03980a10562 0xb3c0a08b330016 0x23a050c6ad056e 0x3a9c15883c10792) (w 0x139c27084070142 0x23e16780eb0932 0x84321845704e1 0x7d403f823b04e6)) (q (w 0x173c0ba88fe80ff 0xddc09985e08143 0xaac03f83cb0016 0x226c5a181c90962) (w 0x81c30b821b0142 0x3ac35682b7011e 0x1a04341867b059e 0x2d0c44a407f8b9e))) (q (q (w 0x15c00f814b04e6 0x34aa00fc1f50476 0xb3c1978b43112a 0xf2c0c88ec4811f) (w 0x7c5838397011e 0x1eac3d889fb0eba 0x42409982fd0016 0xadc16785a109ea)) (q (w 0x7e10d82070d02 0x125c762819d08f9 0xac41e089cf078a 0x12642d0801f09ea) (w 0x1fc2178a410c86 0x1a2c01b81530d02 0x3ac18085a90282 0x14405882cf0c5a))))) (q (q (q (q (w 0x1a5c00d890d03ca 0x7e0c5895f0072 0x6b40a78061183d 0x37bc3ae83cb075a) (w 0xb7c21787a517f6 0x2c440f4832f12de 0x24343568add196e 0xadc06a85390316)) (q (w 0x2c40f2803900a2 0x18a42ea801b0d2e 0x334a01bc01f1a12 0x11242b2809b09c2) (w 0x11640e4813302d2 0x2c44005896f085e 0x226c5d083010316 0x16a401c868b006e))) (q (q (w 0x342431485d50d2e 0x7e02c80af003e 0x395a01bc5c311ed 0x309c7968253021e) (w 0x21641ee8db3181e 0x6ec47f893112c6 0x3a443c2879f0e7e 0x1ab415b80d51252)) (q (w 0x235c472837f0682 0xe4485801b00a2 0xde27e80370162 0x1c440cf855515cd) (w 0x229427e8037121a 0xde47b84fd028a 0xdc47b84fd1725 0x7e4768059003e)))) (q (q (q (w 0x117a01bc71d16f9 0xb3c075871d1686 0x187202cc62d0162 0xcbc5a182db03d2) (w 0x229458488771202 0x14408982b711ae 0x79400d826f0162 0x1b3203fc01f0c5a)) (q (w 0x1fa047c34b1f72 0x18b40d287550f3e 0x14463d8b9506ee 0x1fe0f2801f0036) (w 0xdc6fd80591879 0x14405882b70e3a 0x7c269868b0072 0x20ec0478f28806f))) (q (q (w 0x3ae40dd89fb1272 0x2bc43d5858504f6 0xdfc6da894d04ae 0xdc46b8341192a) (w 0x2c415b85fb11ee 0x79435680510226 0x6c00f890d00fe 0x1ba401f40378c5a)) (q (w 0xfe00f801b006e 0x24a41a0836311ad 0x30f406a89cd0f4a 0x23dc3888dfb11ca) (w 0xadc345862d007e 0x7c08984d30072 0x2c40f280510036 0x1544386401b806e))))))) (q (q (q (q (q (q (w 0xde076883c803f 0x13ba01cc56118c9 0x261201fc4af0266 0xdfc57840518e2e) (w 0xadc1bf8ac080b3 0xf4538890a80ff 0x2863468b2a8137 0x169a057c35f1171)) (q (w 0x1c4c55940b18862 0x2c62ab80b081d7 0x167c495847514c5 0x2f9c45c41338d26) (w 0x52e10482fe828b 0x54e104820b191d 0x2dc404a804708d5 0x10d204ac04d00f6))) (q (q (w 0x28e20bfc3e90ab2 0x5fc628418b81aa 0x5fe0e389f700ee 0x22e20cec50d0f75) (w 0x3fc45c419f89ee 0x69629684a281ff 0x19bc15c82791735 0x15342968f170772)) (q (w 0x1cdc49687c505ba 0x1d5c3aa875d13f6 0x22e20d3c1bf0682 0xd0457440f181e2) (w 0x8565f288b883cb 0x1d5c0d3853d0e6d 0x10cc2cc84ca8437 0x94e16288b88483)))) (q (q (q (w 0x53a12fcce91359 0x2ada0d3c1bf034e 0x22e2132c6330912 0x3342a6426f962e) (w 0x216456f42718362 0x1dcc0c042838fde 0x22e2141c5470506 0x7cc45c428b86d2)) (q (w 0xa6617388b883e7 0x22e2162c2eb1171 0x245c45c41ff83fe 0xb9e1a888b8859b) (w 0x22e2174c35d1171 0xbb445c40f981f2 0xbb617788b885d7 0x40a177c9191171))) (q (q (w 0xb3c0834103859e 0x3ee07d88b8820f 0x22e2074c0e91171 0x3b445c40e581ca) (w 0x3d607a88b881db 0x22e2080c1011171 0xb0445c41f983f2 0xbf616783708583)) (q (w 0x22e2161c2c31171 0x7ec45c430186ae 0x80610088b883f7 0x812101c2031171) (w 0xdb445c4205859e 0xc7e1b588b8862f 0x22e2191c9751171 0x2bf445c432b93e6))))) (q (q (q (q (w 0xd4e54f88b886a3 0x22e21abc72b1171 0x2f1c45c435d94fa 0xd8e5d288b886bf) (w 0x22e21b4cbe31171 0xd6445c436b965a 0xdb65dc88b886b3 0x22e21b8cbab1171)) (q (w 0x2ec45c437d975a 0xea65fa88b88177 0x22e21e0c6231171 0x329445c43d192e6) (w 0xfd652d88b887d7 0x22e21fdcbd31171 0x328445c44039926 0x105e4f388b8880f))) (q (q (w 0x22e2218c9611171 0x27a445c443f9bce 0x11666ec88b88893 0x22e2112c2251171) (w 0x1f8445c445f9cce 0x11d677988b888c7 0x3aca23dc8071171 0xc8445c4499859e)) (q (w 0x128e167887e8643 0x22e2256cf9d1171 0x278445c44b19592 0x136e7ca88b88997) (w 0x22e226fcf571171 0x17a445c415782ae 0x13964a288b889c3 0x1f5a273c91d1171)))) (q (q (q (w 0xb3c39c44ef859e 0x143651788b889ef 0x214228bc5ed1171 0x2d6c45c4519859e) (w 0x148677c88b88a37 0x63a293cabd1171 0x2db445c418f859e 0x14be58688b88a5b)) (q (w 0x22e22a8c9e31171 0x279445c404f809e 0x156655088b88aaf 0x22e2167c2cf1599) (w 0x28a445c45659762 0x16fe64588b88b4f 0x22e22e1ce1f1171 0x32d445c45cf9096))) (q (q (w 0x177635a88b88bab 0x22e204ec09d1171 0x104c45c436186c2 0x178630c88b88827) (w 0x2a3201bc0371171 0x5400984bb0cde 0x17b600d88e28bd3 0x91a2fdc2b71a8d)) (q (w 0x1ab4376891b08d2 0x1646030859088d3 0xc3a300c6ad1461 0x17da114c1610452) (w 0x1414422461186fa 0x86619a82188c27 0x307205fc0bf04d1 0x24e410e42698cce)))))) (q (q (q (q (q (w 0xf4485421d93f6 0x185e33c82c48c2b 0x18664fd89a3134d 0x186e15b833f1ad9) (w 0x1b3c66384450c71 0x185c352461d8682 0x188433b85ee8c43 0x188e07c8dcf0d52)) (q (w 0x1b8416a826d06b5 0x3e02314c6b90dbe 0xa34384462b9042 0x18b65f48f08851b) (w 0x18f61a685410e6d 0x10d2307c8270c1d 0x31b413344a98952 0x15fc0898ed71db2))) (q (q (w 0x26f2133c963125a 0x190e4b1892d0afe 0x195635c86fd0e29 0x34aa228c68908a1) (w 0x3544f74657865e 0xee06a803a8cb3 0x13f40508a2d0819 0x121420f40a18d1a)) (q (w 0x3abc30a441f87b2 0x6c21980a08cb7 0x198e19f807e8143 0x1a6c257813509e9) (w 0x12be1bf8dc0826b 0x67623083410339 0x1c9a175cafb05d5 0xd047b88e030bbe)))) (q (q (q (w 0x12fa230c9390a72 0x6c447c45df8d92 0x18542a3849d019e 0x306468984508cd3) (w 0x1a3400d870b0f4e 0x1a2e22e84348d03 0x128e75684a31109 0x239234bc1f905d9)) (q (w 0x44c18946a9934a 0x1b8c3a686988d6b 0x1922afc55f0bd6 0x12643714065839a) (w 0x158a24cc6b90c06 0x158e66e8695073e 0xf74313862b0fd5 0x22b454a45eb95ae))) (q (q (w 0x180e1c2893112c6 0x5fa315cecd0c29 0x2d8c367417f81fa 0x1ade3578aec8d33) (w 0x1c8235fc6271405 0x229a360c10b021e 0x235a364cbf91962 0x38c3e446d199c2)) (q (w 0x1adc39485db01c2 0x366453d8cc7156a 0x1ab44fd89391e42 0x37415b849d0682) (w 0x24c21040e18192 0x1ca476181c3090e 0x22ac2c184d50eea 0xec46d98f7f1386))))) (q (q (q (q (w 0x1f343f9885f0766 0x32407087c10f56 0x289424e834101ba 0x24e6298ecd0d5a) (w 0x12ec6638c430881 0x1f0442c882f1e0e 0x27ec39f878d141a 0x34ac29885430f4a)) (q (w 0x1ab4629809303ca 0x2d1a049c49d0682 0x30045df40e18cde 0x53c0a4853f00be) (w 0x15ca0e1c75d1362 0xfba219c42f0866 0x15bc17e4487889e 0x91412480c3086a))) (q (q (w 0x2a1c2c48d150b3a 0x1c2c34486b90036 0xfec7d882148187 0x140407a8a448493) (w 0xf1c22f42fd91da 0x2c2808ccd013a 0x3a7a04ec8ed05fa 0xbf628081cf025a)) (q (w 0x113c1e884571861 0x27417e88ec88af 0xbf634283ee813b 0x117e07282530589) (w 0x3f7a25dcb911cb1 0x15ce28084d58d1a 0x16261ee848b1351 0x13c22cec0f50d2d)))) (q (q (q (w 0x4b40af804705fa 0x1ade33f83ee85fb 0x2c4e7825302dd 0x1a5c50a83971c66) (w 0x5be17686b703e6 0x33e40b180230015 0x14247e6862084a7 0x78e38e81e31ae2)) (q (w 0xb9c17481cf1331 0x159473a462182de 0x5bc31083c71a96 0x7e411d4565942a) (w 0x55608f81550016 0x35947388a7511c9 0x28542b2869f02aa 0x274356857f044a))) (q (q (w 0xf14227890b065e 0x18820aac16f0c42 0x78c47b81551642 0x189400888e482ab) (w 0x55407c809d1ae2 0x78e4eb815482df 0x1854112cbf915d5 0x3c405e88f70acb)) (q (w 0x5bc0f1815501f2 0x137a310c09d07f2 0x137e310890d039e 0x1c4c47b82251219) (w 0x3c405e83f909be 0x18540b7815501f2 0x159204ec09d03c6 0x6c482415587f2)))))))) (q (q (q (q (q (q (q (w 0x346a04ec09d02df 0x30da0f1c71315f2 0x1c4c1cc4225856e 0x78c2bb8b0f0d12) (w 0x14e40b7839b039e 0x17ec67188c08733 0x24b448885771676 0x1fbc3f281090e7e)) (q (w 0x36c2a38ac7169a 0x5bc24e809d069a 0x46445243998732 0x225a08cc3990e26) (w 0x23021ccc7af1536 0x396a1c5c3990716 0x24147388911130e 0x24342bf88c716f2))) (q (q (w 0x14e408c849d0036 0x76e45281db0716 0x2e7c6228f470b59 0x202443186cf146e) (w 0x24b43fc893915ea 0x15fc53f8b0f0fe6 0x243448283f90d5a 0x127404e801b0a72)) (q (w 0x1c7447b438b8232 0x2dda0edc1db0716 0x76c06d834d093a 0x290c4654399813a) (w 0xe6608c839911f6 0x283442b83251219 0x2740ed8aaf0232 0x8940edc399093a)))) (q (q (q (w 0x1ebc4544225813a 0x46447d871d044a 0x17444be41198716 0x229447f80db0136) (w 0x27415b87af093a 0x1c740ed81190d5a 0x6c4828d710c5e 0x12ea04dc38b11ee)) (q (w 0x73c0948c0719e2 0x33c204ec5010036 0x466280801b0246 0x26c04ec09d11d9) (w 0x26c30a809c8137 0x27642986de8137 0x34aa04dc09b11c9 0x48e4fd89390d32))) (q (q (w 0x47c0928e4f0015 0x4960798612823f 0x58c4b880f712c9 0x3de0e7809b0a0e) (w 0x1bc00589651959 0x26c28380f700d2 0x1b7c1e386e48137 0x73e0f9835081ef)) (q (w 0x76e35c86931571 0x8962a081b314ed 0xb04185821106ad 0xe664b184688717) (w 0x12c403b80231a01 0x4c41ae836b0016 0xfec10a830b095a 0x90c1d386950582))))) (q (q (q (q (w 0x6e40e0836910ce 0x271c6bb435d835a 0x12ec5a288848977 0xd74444813b110e) (w 0xda434a83a7059a 0xd7616089a0859b 0x3eb41d3838b05dd 0x12c2177c695113e)) (q (w 0xe2c1858211039e 0xda61d386950582 0x118c44e84bb1135 0x4ec09b81310016) (w 0x6c41ae82ef06d2 0x2222166c2cd037e 0xc3a177c2430ba6 0x49c16080450d1e))) (q (q (w 0xda624e8b7486bb 0x31321c5c08513e1 0x10c47e7435d86ba 0xdac7cb435d86ba) (w 0x227a218c2c111ea 0x55c4348871036a 0x1ac011861706da 0xd740d680f502b6)) (q (w 0x2824005406b824e 0x3c40ad85d50862 0x56e347835281eb 0x227c0da8d6510e1) (w 0x6b4093806b01ea 0xda4485443186ba 0x387446f827d11d6 0x2f407c80e50016)))) (q (q (q (w 0x23ec07a889f0862 0xd7416681ad0582 0x227207ac06b024e 0x33d4451850102aa) (w 0x21a4454800b175e 0x3c407c80e5115e 0x49c16682c1017a 0x3d40ad81b900d6)) (q (w 0xb0470e406b824e 0xd8c3d0818681cb 0x6fc43840f580ee 0x704444415590ce) (w 0xa240d041878376 0x21745e541a18612 0xd5c03d800b06a2 0x3e5c1ce80fb01d2))) (q (q (w 0x8540ad830f06da 0x5540d682c10d1e 0xc2a13ec06b030e 0x3e5c1ab80231a02) (w 0xdac1f782c500ee 0x9f47d6868f01f6 0x6b4160818702aa 0x15540b6415580d6)) (q (w 0x3ec65c848f0922 0x4dc144800b010e 0x1a3c18540878262 0x21e16083a3010e) (w 0xd5c00580fb01e9 0x6b40438131026e 0x173c005408782aa 0x1ac09b8131095a)))))) (q (q (q (q (q (w 0x6ec43b40f582e6 0x2132043c08701ea 0x56c18780fb01d2 0x21e04382c10d1e) (w 0x2292035c06b111d 0x1ae043806b0362 0x21e2cc859f0869 0x3a605e8569099d)) (q (w 0x7a07ac2cb0719 0x16846be401f8a06 0x55655286148263 0x21220adc7f50c29) (w 0x6c543416d8036 0x9f633c8304830f 0x902165c0fd10e9 0x7542d542418d26))) (q (q (w 0xb3600d8d8683ab 0x1852182cf210c29 0x189c17240a5814a 0xd7632689ca85cb) (w 0x18521b1c0770ad5 0xd0410e436998a6 0xdae29c848c843b 0x10120efc1d303bd)) (q (w 0x34c2f4408b8116 0x46e06a811a86db 0x301435f86c71ba1 0x3e044c680110ba2) (w 0x127440287f31246 0x461ee86150c4e 0x1e4a10dc3410435 0x177c788438d883e)))) (q (q (q (w 0x268c06a83dd0d7e 0xd045b4439d9246 0xf2c1088b42880b 0x107e09d83930612) (w 0xebe0dd8b7f075d 0x121429e8637156d 0x1f943a88fd88863 0x1236089801088c7)) (q (w 0x27a247cc2f1295 0x124603c82ad00da 0x7fc2df826d0961 0x2a7439740fb81f6) (w 0x1064287426d960a 0xd4001876702ce 0x120c03a4003814e 0xc640823f0b5e))) (q (q (w 0x34ec557844317d2 0x24a43a387a5141a 0xd4604872115c6 0x2fdc30c8757029e) (w 0x24a2001c0a701aa 0xc604818112f6 0x18643ab814f006a 0x12f2001c0a701aa)) (q (w 0x5400782d90cde 0x263c528400f8026 0xc0be876f136e 0x18643ab814f001e) (w 0x1604379400381aa 0x2a5416b82811442 0x24c44b189b7131e 0xe1406a876b0ede))))) (q (q (q (q (w 0x320432786f2801f 0x219469d84430316 0x4e3d587b31346 0x235438c8b990969) (w 0x2a54104801b120e 0xd3419f832f0026 0xcdc1a48b25070a 0x1bca009c0d5029e)) (q (w 0x1ecc4b18a950502 0x14540c587ef0fca 0x5ec0b3842b0852 0x1d9406a800f0026) (w 0xcdc1a48b25070a 0x1d404885ae801f 0x16da009c7491902 0x202c0bd8013087a))) (q (q (w 0x12e43f789a30ee6 0x53c00786670632 0x3e3b2834901aa 0x199c1408c810de5) (w 0x2abc54a894107c6 0x24c44b182df1a76 0x1d5c3aa89fb1346 0x2c943bb8385001e)) (q (w 0x43c15b8c010d82 0xd2419b80d50216 0x1a844ff8cc2801f 0x3c0014013856e) (w 0x26c46a400f8366 0x3dc200ac01b111a 0x8432f40758a72 0xa9c65140238046)))) (q (q (q (w 0x3b3c5dd81608123 0x85c09e83088217 0x129c4bc8d02827b 0xaec16f41678d36) (w 0x3f45db417b8182 0x62e3178b6e82fb 0x36f2097c12f02cd 0x33bc68141678c5e)) (q (w 0xa061f68952847f 0x1162085ced50215 0x18d45c242d783f6 0x2a16cc5490a6a) (w 0xc6626285e701fa 0x340a11fc4a7047d 0xb5a023c043008e 0x151c72042d78c5e))) (q (q (w 0x5762dd815c866f 0x26844cd82c91099 0xdfc04986148833 0x10a619c86908127) (w 0x1bc117845f0015 0x1114169422f80d2 0x2c1cf83fa85a7 0x329a1fdc1f903e6)) (q (w 0x9ac119442b80ce 0x19344df443d8616 0x1f7428f44438702 0x18d40f585e2888b) (w 0x12b604681aa88b3 0x1afc7c085871a1d 0x7cc11d44b58ba2 0x11610980450496))))))) (q (q (q (q (q (q (w 0xcbc1b385fb1151 0x119623288cc8977 0x1ca25ec20b18e1 0x11411944c58042) (w 0xe3e572838e808b 0x7dc03d82ad04e5 0x73e18f81ce89bf 0x55a18fcee70859)) (q (w 0x3324275415783e6 0x1c0c382867d1b2e 0x1de4418450f8d26 0x1ac44041f183e2) (w 0x49c6354515837e 0x15560e885970e86 0x1e220f8c1f10c39 0x1e1c0b286b1057a))) (q (q (w 0x59615187970ec6 0x143a0abc1570961 0x2a287c39b0b46 0x18fc26f456580da) (w 0xf5c34182ea89bf 0x8c2175c5f90bea 0x2ef2183c30704d6 0x2952029c23700a6)) (q (w 0x15ae0f083d3054a 0x11c4139844d0925 0x58204fc07b013e 0xb0c14c42738efa) (w 0xe941d58814889b 0x256413e43ab848a 0xeac18489eb185a 0xdc401645998cfe)))) (q (q (q (w 0xafc250883e805b 0x380c22086d2857f 0x2322220c5391272 0x120405b459f874e) (w 0x1b6c17e8286816f 0xa1e27d844901f2 0x2dc2224c0610f31 0x22423783a1055a)) (q (w 0x2266c287030dfe 0x4ba237c0670ac9 0x1f4215412f89f6 0x5fe0bf84350016) (w 0x13ee34985990619 0x13ea2b2c1fd0b19 0x3f0c0bd44fb8276 0x320431687790a3e))) (q (q (w 0x5ee02e836d0b02 0x2aa209ec3930279 0xaae15582a50276 0x377a1b6c21117ad) (w 0x1636126833d1f2e 0xe1a2ccc97718dd 0x138c6e64387850a 0x9140c344e388a2)) (q (w 0x61e27183a71082 0x61a0bbc2b902ed 0x2a5c08341878a52 0x5ac320818d015a) (w 0x71c1d18f9706b6 0x93475d407d80fa 0x2432083c30d0612 0x31642284187830e))))) (q (q (q (q (w 0x61e29481871196 0x243c2cf8c4909f5 0x14e40c3801b1192 0x53c20a860c830f) (w 0x21844ec875f1056 0x2724378848110ca 0x8f419e8b851b7e 0x11c211ec1bf02ee)) (q (w 0x25421a813508de 0x21dc0e3807d00f6 0x3e5c12689d9053e 0x21da03ec29d150a) (w 0x1347bc8969053e 0xc2415a827d1582 0x4ec34d807d061a 0x152a03ec177150a))) (q (q (w 0x5ec28f86bf0576 0x16340a78c3300ba 0x27ec4d189230eb2 0x1f477687c10f86) (w 0x15dc2c08c7f1902 0x1a6c25986c5047a 0x3540a0813b120a 0x1904345407d837e)) (q (w 0xd6c12686e513b2 0x19fc16382110496 0xdec1c0830d0612 0x1df430f413586ee) (w 0x223c2808119038a 0x4ec542813500fa 0x14ac294801b0d36 0x1f617881870a6e)))) (q (q (q (w 0x4d609d8a850269 0x71403885011719 0x5ee2d1845082ef 0x14040c3c11904e5) (w 0x32ba13ec1c50252 0x3de414ec7331266 0x1fc2c08c7f18f2 0x14ac06a81bf047a)) (q (w 0xa7e1bf82b70a6e 0x243414f827d111d 0x231c00d890502f6 0x252a03ec07d0a52) (w 0x36fc1df89c90906 0x153213ec37f0b02 0xea14fc7c70e7e 0xae61bf83b30b66))) (q (q (w 0x1604240864b1b7d 0x4743ac89de86b7 0xecc5e682bb0f86 0xae403f411d9582) (w 0xd6c3a9811c8573 0x5ee0bd890c823b 0x31e44ec829d111d 0x2e1447f827d0ae6)) (q (w 0x14dc29589050c4e 0xae419e83310036 0x14a426982b702f6 0x1b542cc417b918e) (w 0x3b9c13a855b0cf6 0x14a41ad811d18f2 0x4d417885370a56 0x36ec447862711fe)))))) (q (q (q (q (q (w 0x14ac2948905121a 0x1a8c26986250a6e 0x18940bd8ef7141e 0x1f603e868d0036) (w 0x476447817710ed 0x1f603e81c1037e 0x327419e83311295 0x1f1c4d883b3076e)) (q (w 0x15ec509886510c6 0x5de03e88e4826b 0x1ae4043856f0139 0x129c362890d14f2) (w 0x2b3a0bdc4f9179e 0x8f409a8a130c9a 0xc244634135837e 0xfcc09a837706fe))) (q (q (w 0x4e447f84f10ba2 0x36042bb843707ce 0x2414253868d09f2 0x2a1455841358036) (w 0x3644447813507e2 0x13e42538d2d02f6 0x320c05e84c9179e 0x5dc27c8319026b)) (q (w 0x2dbc47241778a52 0x1f603e81770c4a 0x6e425781c30f89 0x5ee033838a82ef) (w 0x13da0e0c19b1dbd 0x1c2c04384990c82 0x6c4b58451016a 0x14ec452423d8d1a)))) (q (q (q (w 0x8fa13ac07d11ca 0x231a13ec519059e 0x229419f890d00fe 0x5840d6819b025e) (w 0x39c3be800b025a 0x34b405e823d04fa 0x129c5e784f91906 0x1f400d868d04ea)) (q (w 0x2ed203ec3ad0a52 0x2f3c1d685a90b46 0x242c03e8a3d0a52 0x2cc600407d80fa) (w 0xddc0838f1e80ff 0x4b67cb8af6820f 0x13e46418d2d04f9 0x8f6346801b094e))) (q (q (w 0x9d65e7859311ed 0x1714276821708d5 0x239213ec13b0a66 0x9d603e852904ea) (w 0x27a14ec36f09bd 0x5a4237800b0056 0x71c0b5818d0856 0x1ec156836f048a)) (q (w 0x5a603e88f680f7 0xf7c0f8416b8b8e 0x7c61cc879e831b 0xeca122c12902b9) (w 0x6c13e42b9949a 0x24a213ec4fd0b26 0x223c463837f03e2 0x72c13e84d30682))))) (q (q (q (q (w 0x13f4573890c83e3 0x77412241f183e2 0x150c0b484fd03e2 0x9d40b5890b0a62) (w 0x23920b4c07d0a52 0x844096416b847a 0x7c606f830912ee 0x91647b88011215)) (q (w 0x91612285471149 0x5a403e852902d6 0x16f43be8cf682d7 0x320c6e780e70a26) (w 0x1a3447280e7979e 0x1a3407342758a02 0x9d447b40e78a02 0x14a40b4816b048a))) (q (q (w 0x33ac46b407d80fa 0x5a6346807d09f2 0x25e026846b012d 0x5461b381c902a1) (w 0x22920b5c06114b9 0x14a4472853b02a2 0x1f40b488d70e32 0x5a638c8b7c82a3)) (q (w 0x235a0a8c15111ed 0x6f40b5424580fa 0x23dc4478e7110ee 0x189422a81c90b4a) (w 0x2dbc7ef884307e2 0x15dc1eb8951008e 0x13e46418d2d047a 0x14a42538bcf0992)))) (q (q (q (w 0x242a023c2450d1a 0x19c662416b947a 0x7a42ca82330476 0xac449489d1065e) (w 0x11c0b588f680cf 0xf94380404782a2 0x5464f583090cfe 0x8f6240898b1e1d)) (q (w 0x91628f8c010299 0x1d3c03b806d03bd 0x72420f406d8392 0x11e4ed804683bf) (w 0x235a13ac4fd09a9 0x235a023c07d008e 0x11e03e80470136 0x24c4659801d13a1))) (q (q (w 0x76250834913f6 0x1f634d82ab03bd 0x1d541c183850039 0x24d43a08b470eae) (w 0x3340d98d2f0292 0xdb41e6401d856e 0x4ec1c981df8612 0x1e346a1818084fb)) (q (w 0x16043b984850916 0x270442c8a770af6 0x6061a683250d5a 0x24d2155ca351a55) (w 0x300203fc2b700fe 0x31fc48a85b1140a 0x762198cb250f1e 0x121464041d98672))))))))) (q (q (q (q (q (q (q (q (w 0x2b8c0ec8ac314ee 0x1ab415b8e230a9e 0x2c2460081d8867b 0x204c404875f0c06) (w 0x1ab42458a770b6e 0x28144d180a88693 0x14fc55140a99016 0x204c1388dc10b62)) (q (w 0x1d743af89fb0f8a 0x9c619f81bf0eae 0x302415d80a71abd 0x8340a7803500be) (w 0x33419f81bf04e2 0x9dc242831e806b 0xecc54485b7173e 0x1f144098aab1426))) (q (q (w 0x1d743af893112c6 0x29e1bf81bf0eaa 0x204c2d8819d0b6d 0x1d743af89390f8a) (w 0x1d5c4d9419d8eae 0x6cc06a86190006 0x127c1ec8c668007 0x24e425c84bf0d96)) (q (w 0xf7c13642719346 0x180c506878f097e 0x9b606a879f0f4a 0x9de34d85931301) (w 0x27604e81330ad1 0x202c2428f231895 0x268c4d483f71042 0xf7431381eb0fd6)))) (q (q (q (w 0x602099c5eb15ae 0xa0c1708259002e 0x3c3c4c48b9e802f 0xd6c01d84bc8303) (w 0x7201dc37f1556 0x23944528013001e 0x3e47f888f120a 0xb74438832f1731)) (q (w 0x1fbc3af873f0b22 0x237c44f88f317d6 0xadc251800f1112 0x2e6443d400f8036) (w 0x2fcc39f80610976 0x22a45f583dd0fde 0x224c48188fb11d2 0xc22007c719001e))) (q (q (w 0xe4c13e8013844e 0x134c00788c70276 0x1a8c5be84f909fa 0x3e46b868d0e32) (w 0x761b387190aa5 0xa007c00f11ae 0x239444788a5067e 0x7c2001c90d11ee)) (q (w 0x2a20f5cf970276 0x268c01d814f00ba 0x204c40587b30ebe 0xee0df83110b6e) (w 0x29c3998c0d0859 0x231a053c1bf06fe 0x121424080a703d6 0x21dc317829d0076))))) (q (q (q (q (w 0x6fc099843911fe 0x4ac44789051b76 0x1a3400d804709a6 0x243427e88f70d8a) (w 0x11c269800f0006 0x5a001c4fd09f2 0x229448581b3069a 0x13e447284a3111e)) (q (w 0xd2c138400f808e 0x26a453b880b07ba 0x1d7452540179856 0xce41a587a504da) (w 0x231c34f82ab00ce 0x6f443b807d1a0e 0xcc201dc6ad0036 0xaac71183390696))) (q (q (w 0x1f446340678d5a 0xec00b848500ce 0x36ec48586ad0302 0x3c447890511ae) (w 0x13e400d804711ca 0x23dc00184f919c2 0x12fa001c90d09fa 0x22459c400f9502)) (q (w 0x6fc60d8c3b10da 0x1a3400d81ad037a 0x5e38586b90dd2 0x1fac47f88210d7d) (w 0x18a463886310c7e 0xe8464d868108ba 0x153c60b81db0b46 0x2414385868d056e)))) (q (q (q (w 0x311c463403b8036 0x5c38588e50076 0x13f427c8047002f 0x74c5ea403b8006) (w 0x1f4462e887700cf 0xf743138ad70fd6 0x1b443898b7d11fe 0x11c472803b120a)) (q (w 0xc27c868d0036 0xee3898b7c8007 0xc044c0d511c9 0x13f447b888f09f2) (w 0x31dc23780988007 0x5b401f844b009a 0x6c5e784eb02fa 0x129c3468fdf19d6))) (q (q (w 0x31940bf404d8562 0x1342d0859b13ee 0xddc2ca40998562 0x22941a4807f10ee) (w 0x1804059832f03b2 0x1ab415b82ab06ba 0x4f409d823e80ff 0x6c03f80a7918e)) (q (w 0x3f7c47f8b6f0c4a 0x1a34675890b121a 0x229404c887680ff 0x1fc0d681b3037a) (w 0xcf4053407f8b52 0x13204cc0d10182 0x2640de88770b42 0x243448588a50ffe)))))) (q (q (q (q (q (w 0x129c03f80bd019a 0x16a400d816f11ca 0x1363468fdf19d6 0x215c192807d1149) (w 0x2b5c0ba8a0d118e 0x243448588ff0ba2 0x11c02680d502de 0x1a340018fdf19d6)) (q (w 0x15b409a404d911e 0x5dc01a407d8632 0x189c03e88a5067e 0x11c26984d511fe) (w 0x2f47058c82806b 0x3f7c47f4035806a 0xd447280d50266 0x1b1448688d7037e))) (q (q (w 0xc026816f0d1a 0x2c643684035808e 0x1342d480350e3e 0x129c04e4035911e) (w 0x22400b404d8d72 0x11c38582d1009a 0xd42d480030d1a 0x6c389850e802f)) (q (w 0x15d407e8280809b 0x2f3c6bf816d0016 0xec36885a3007e 0x16c203ec5a90d1a) (w 0x52440581090312 0x71c04b407f8e6e 0x3564084815910ee 0x9401480051256)))) (q (q (q (w 0x133463b8c6318fa 0xd040ce807f017a 0x1b4446b84a7037e 0x5c485807d009a) (w 0x9042d4868d008e 0x223c00d8003006a 0x1a3466c88f6802f 0x1cf2014c0170006)) (q (w 0xdfc15581230286 0xd0415b86ad080a 0xd43fe88c6806b 0x23dc48689db11ae) (w 0xd6253890b111e 0xd4026ce2711ed 0x11c00180170052 0x9fc2148cb2806b))) (q (q (w 0x35435682b7057e 0x9dc58d407d904e 0x11640f6807d118e 0x1ecc39f88211c36) (w 0x12fc3f787e50fd6 0x23fc31385d107ba 0x243447280d51fbe 0x11c447890511ee)) (q (w 0x242c001868d0036 0x13401a80170052 0x7041814003802e 0x29246b64017825e) (w 0xdfc0dc833f1582 0x231c46b88a5056e 0x129c6c78017121a 0x26c08c877d0036))))) (q (q (q (q (w 0x4ca00bc0030a02 0x5840af81ad017a 0x243447288ff0252 0x11c3628017120a) (w 0x1df42b985010036 0x1a3471480030232 0x23dc001809b0a02 0x22f408e88a4802f)) (q (w 0xf74701880b16f6 0x239446b88ff0682 0x50404d895d1216 0x23dc2808dcd0ae6) (w 0x5e0018047002e 0x17046bf851302c5 0x1a3457f80e70b72 0xa608c877d0a02))) (q (q (w 0xdfc45885710235 0x31344634035856e 0x1ecc39f8827006a 0x17443678859109e) (w 0x23fc35683410c4e 0x241448688e511ae 0x15cc04d801b09a6 0x336448581190efa)) (q (w 0x338c01485010d1a 0xe0018047002e 0x8ea00bc33f095d 0x15aa014c2330fda) (w 0x1d6a01ac55315a6 0x109c5a4842d116a 0x13610d8148808f 0x10b428f88b5034d)))) (q (q (q (w 0x6fc0d2857d1d6e 0x1fe4200407d87f2 0x1e3c659872f0f62 0x99c427879f011e) (w 0x1ab415b80d10182 0x2e541c183850afe 0x24b44b3891080ff 0x2263ab875513f6)) (q (w 0x202414f8f1f1dd1 0x248428f840b1026 0x6fc2bf8089029e 0x2a0c0868111019a) (w 0x17c10d8b6a8113 0x10b40238f15116a 0x1f6c11e84270a7a 0xd040df86ad0afe))) (q (q (w 0x1360df804c80bf 0xee46fb82550f21 0x2ad4366844318ae 0x1d7449c89630f8a) (w 0x25e35687570eaa 0x24e4060808f02c9 0x1eac2c5827b13f6 0x36d41bf8c9504ae)) (q (w 0x1ab41a082b70226 0x2ad429186cc811f 0xc9c16940998d5a 0x1cdc10e87c50a9a) (w 0x53c3ab875d13f6 0x96c0c6409d8682 0x87450c8f1105c6 0x29e1a089fb1272))))))) (q (q (q (q (q (q (w 0x1f1440182790771 0x1d5c3ae872f13f6 0xe240a786f503da 0x27d2054c0cd067e) (w 0x2ce1e482a50786 0xf3c1e982a517ad 0x6e44c8801681cf 0x35c3598a668237)) (q (w 0x198c15c871b090a 0x6e419f80170236 0x45c08a837f0afe 0xab41d040178bca) (w 0x73404280650352 0xc41f4849280cb 0x124403c81f508e2 0x9a44d64031855a))) (q (q (w 0xee203cc1b90a82 0x35e1a08deb0542 0x1a8442d88ab0c35 0x35c3e089fb1c22) (w 0xadc1328eb70f6e 0x15f42bc8541067e 0x376c062810a81af 0x1552062c50503a2)) (q (w 0x3042085c127133a 0x6d400c4085810a 0x8e414881aa8033 0x14640818073015a) (w 0xb3c26386470056 0x8ec6ce8232815b 0x2b426783ed0be2 0x25b43718bd7077a)))) (q (q (q (w 0x2cc35186730cee 0x29da056c62f0e32 0x1ab4452834d0a82 0x23dc081ce711216) (w 0x281c4654115835a 0x243c47888a911f6 0x45600181151126 0x21f416d864505bd)) (q (w 0x327c14288c70226 0x19bc333873f1532 0x15fc5aa88130f52 0xfcc47b8e710b6e) (w 0x6440c9803300aa 0x92c07a832d0016 0xf34152822b0446 0x7a40fe890d072e))) (q (q (w 0x17cc32389770dba 0x130c33986750cf2 0x18bc0568b7d0a52 0xc476850b035a) (w 0xce0f381150e32 0x1b5c22d80270101 0x6aa013c4c109de 0x133c25580b9027e)) (q (w 0xd545eb8213004e 0x1b9c4358397079a 0xa4c23e4027885e 0xb3c2078221011a) (w 0x9c40c84351c86 0x2c400d85d70006 0x3e7c10240278e32 0x390c377802b06ee))))) (q (q (q (q (w 0x44c462402b8d56 0x13645d3801b002a 0xd54277849b09ae 0x24b44b1802b0dc6) (w 0x24342bf85b51012 0x1c641d680270462 0x6c2eb800311da 0x12b2013c69d1ce2)) (q (w 0x5c409f8221198a 0xfc435e8007000a 0x2312003c819086a 0x5600d80151166) (w 0x204c404875f170e 0xae1d6857f0b6a 0xac74d874b1125 0x10bc3a6865d065e))) (q (q (w 0x6b400d8207000e 0x1c6400188ed0d8a 0xfc43738204800f 0x9c0038231005e) (w 0x1c6405881ad0c4a 0x812003ce710166 0x2064320845308e6 0x8ec339867712da)) (q (w 0x2cc38c80070d46 0xb3c2624007914a 0x545d38a7e804f 0x204c404875f125a) (w 0xc476857f0b6a 0x224c3a588ca802b 0x126c6ca832f002a 0x5600188ed099e)))) (q (q (q (w 0x1041cb85250355 0x1b9c07b80090086 0x941f88cab00e6 0x22940038027002a) (w 0x1c641d681ad1ce2 0x223c45988c6800f 0x16dc004c8130ebe 0x142c0198006802b)) (q (w 0x229400a8529092e 0x45447688f71ce2 0x1e0d681e70006 0x262bf80090b69) (w 0x197433f842f1031 0x654108829b0616 0x2cc1e681df17ae 0x4c0ef40158726))) (q (q (w 0x224c03081468027 0x65423e86490c86 0x1d7c0098109088e 0x15a42db88131012) (w 0x6c5be80150a52 0x1c643518393035a 0xc47688a50d1e 0x40c48640159ce2)) (q (w 0x23dc0d68015004b 0x125c0f3850b000e 0x3232003c00310ee 0x244498061019a) (w 0x23b447b88a51ce2 0x15dc0018877035a 0x4c3514015800e 0x23da009c68f0e32)))))) (q (q (q (q (q (w 0x66c00a8013004a 0x6b40f380070332 0x4e0898a82800f 0x235c447808902dd) (w 0x22940e98015921a 0x23dc00188ed000e 0x22944e0890c800f 0x945b0890c804b)) (q (w 0x39c2012c0031216 0x22940d6800903a6 0x1c387800311da 0x23b44528015121a) (w 0x23da003c8f70006 0x1e0d68007004a 0x327431287bd1011 0x231c43b8ddd024e))) (q (q (w 0x24144728017039a 0x26c46b857f007a 0x1c47688f7114a 0x94486801b0006) (w 0x231a003c1ad11ee 0x235c38c86b517b6 0x223c5d380cd0112 0x23b42bf801b120a)) (q (w 0x6cc44740098006 0x22940038009002b 0xd941cb4009921a 0x23da013c0e71732) (w 0x229400a80250012 0x39c4530400991ee 0x187c4aa862500ae 0x239400b88c71bba)))) (q (q (q (w 0x3a1c46b8905174e 0xf404d801b0afe 0x2294486800311da 0x229404d88d70372) (w 0x229446b81b9004a 0x1c004809b11ee 0x15dc68d88d6800f 0x24d435a8a8306ee)) (q (w 0x2e9c46380cd0226 0x23b400d8905111e 0x1262004c0030d72 0x54200ac3a7041e) (w 0xe5432883bb0332 0x1c2c344801b1e9a 0x2447280150d72 0x1c38586890036))) (q (q (w 0x2600188ed007a 0x6e40db80271105 0x1c2c00481ad0366 0x1a92004c8a5000e) (w 0x1c38586891d12 0x23b40048141007a 0x224447240098006 0x2600488f6802b)) (q (w 0x21da00bc00311d9 0x59c4aa88ff01ae 0x141c04d88d70372 0x1e461e8a07111e) (w 0x281c447809b11ae 0xadc482890b174e 0x2400b80070006 0x542012c8c70036))))) (q (q (q (q (w 0x192423c8d110212 0x1fc433f8f4d1da6 0x297c4928c96804f 0x2e3a015c1b30a82) (w 0x17440158e710562 0x2414344803b11fe 0x1a8c31287130036 0xbc43448713072a)) (q (w 0x223c00d8905174e 0x202c29f807c8057 0x1e431e810d0222 0x2e9c01588d71506) (w 0x33400d89050006 0x1c485888f0366 0xae0048017004a 0xb2438483ab1c25))) (q (q (w 0xe9c093867f058e 0x235c03c857717c2 0x26c482890b174e 0xc01280170056) (w 0x2400386890036 0x9a003c8f7114a 0xfe4344801b0ba2 0x1192004c3950e26)) (q (w 0x5c30a8025934a 0x21da013c0071216 0x6b40d783d30562 0x162c38e873506ee) (w 0x9c1a688c711ae 0x9e0038017019a 0x9630a80251215 0xf3c1e982631551)))) (q (q (q (w 0x15dc0eb83931786 0x2d3449681091222 0x12740aa85470fca 0x235c38e825d11ca) (w 0x9c3478025120a 0x1c00d80cd002e 0x9604d888e802f 0x5e00b802791ae)) (q (w 0x24144768013118d 0x4e00b801b0006 0xae48586150d51 0x1e7c1d986d909e5) (w 0xbe0d8833f0f7e 0xce2e887510151 0xf6001802b11d9 0x1a9c47f86250065))) (q (q (w 0xbc47285031cf2 0x1a3c17881b10cb6 0x2a0c088810d0212 0x23b401e801b120a) (w 0x5c00380030026 0x2aec00c82608027 0x14242d482b7187a 0x23b4447802b0d8a)) (q (w 0x1c00b80030026 0x2dd4085890c8033 0x314472849d01b6 0x223c0158019118e) (w 0xc00b801311da 0x242a003c8a5000e 0x4e00388d7003a 0x18bc33682a70469)))))))) (q (q (q (q (q (q (w 0x1dc018818e802f 0x47c0ae401981fa 0x126c172401d838a 0x192447f8d7b099e) (w 0xddc05e8b590186 0xcbc2bb8a2b0eb6 0x2d4228896b0d76 0x44c4868a790d12)) (q (w 0x6c48283ad129e 0x6fc485861511ca 0x4dc2b2800a8057 0x3e6408388ff0fc6) (w 0x20b4431877f0dde 0x1fe45ae872f0d66 0x15c20e8e710fee 0x109c06880c10552))) (q (q (w 0x28c49387a909ba 0x23940b9857f0626 0x6fc5a488c70c2a 0x1d6c3c080e8805f) (w 0x19542b18d7b0422 0x2df4077832f0aee 0x2d4228896b0d76 0xbc4868a790d72)) (q (w 0x1a3c0df801b120a 0x242c2b6802b118e 0x156a017c61511ca 0xe8c0fb8b370cf6) (w 0x1a3c31781f11f2e 0x4b47cb81a08063 0x39c423781c700f6 0xce374857f1292)))) (q (q (q (w 0x243453c86bb1081 0x23fc2e886270066 0xbc08487e30062 0x6fc00d8905174e) (w 0x15b401588c70d1e 0x242c003861511ca 0xc476801311ee 0x3a24079801c8027)) (q (w 0x1c4728013111e 0x4e00188ed0c2a 0xae2af818305f1 0x12542f8846f002d) (w 0x35342e6856f167a 0x84c339867712da 0x106c1c882d10306 0x179c38b85670056))) (q (q (w 0x1c41c89510a06 0x185447280131216 0x1eba009c00311da 0x8c73640178e26) (w 0x8e07e81fd07da 0x1f8c005821709d1 0x1b423783628057 0x1b4015402f8562)) (q (w 0x1f8c017802a8063 0xce0de8b0a805f 0x6201ecfab0831 0x71c3f1803d08de) (w 0x6600986c5000e 0x37c02b8109124d 0x7f41f685f71cda 0x5c48640418c5e))))) (q (q (q (q (w 0x22d441b40558afe 0x1ad42a78b490f52 0x39c2036c2b70226 0xc629487a90062) (w 0xc478a800d0055 0x231c356823d085a 0x3629e81a500da 0x1a8c47f86250011)) (q (w 0x6c48287130076 0xd2c1c340098d1e 0x2b0c54c8c9f0672 0x2448686ad001a) (w 0x24140d2806d118e 0x2646b80550036 0x1fec2ca873f0cad 0x2e5403f8ed906ee))) (q (q (w 0xbc38988c7121a 0x240de88770f5e 0x2600d890511ae 0x2b8c03e84311649) (w 0x19ac2e480d10182 0xadc08987350a9e 0x8a006c1bf0682 0x23fc0ce862f0a52)) (q (w 0x24143628511029a 0x23fa011c1bf0036 0x12142b28ab70c66 0x18403e88770a7a) (w 0x304011805700ba 0xd0400d8905009a 0x19943074023837e 0x2a9c53b88090c92)))) (q (q (q (w 0x19fc29e848511fa 0x266c4d0807d040e 0x8c084810d0222 0x3446387e3007a) (w 0x17c48683410aee 0x2e9c00481bf034a 0x6c48280070026 0x2982006c00311da)) (q (w 0x10403088ff0c4e 0x106443b8e7101fa 0x11c0848019074e 0x1b4294853d118e) (w 0x17c486800d04be 0xeb41a081bf034a 0x1b140038ba70012 0x23b400d89050026))) (q (q (w 0x72004c8f70006 0x223c07984b31d12 0xd2004c009000e 0x34b4421400d8e3a) (w 0x173457f8677167a 0x158428181e10e3a 0x235c281871d11b6 0x160c0dd808e8033)) (q (w 0x76089894d00b2 0x5cc00e8c5b1219 0x7600c8125111e 0x11fc42a87cf07b5) (w 0x171404c8b6b0182 0x160c2c28097029e 0x6ec1a085a90aee 0x233c04e402380c2)))))) (q (q (q (q (w 0x4341c0837b020e 0x109c49382b90212 0xd040dd80610046 0x265c00f40238d5a) (w 0x17145498e070952 0x5ea00fc5610a06 0x163c165800b026e 0x21dc0ea8409003e)) (q (w 0x243431281cb0046 0x39e466d86a711fe 0x223c00e88c70d1e 0x15842598173024a) (w 0x24145d385030072 0xc47680190036 0x2600980070012 0x243200ec6890075))) (q (q (w 0x354575850b1436 0x235c01383f90136 0xc476801b120a 0x1b1447b816b11ca) (w 0x108200fc0090026 0x3adc7618063090a 0x24444898b7b0af2 0x12743e687f31016)) (q (w 0x1102011c7250e8a 0x20d401184611c22 0xadc0718e01133e 0x3247758341093a) (w 0x3e2c6b1402381ba 0x20145bd810910ee 0xae24e87f31016 0x7f40fb81211081)))) (q (q (q (w 0x2b6447f862f0bf2 0x380c03a83d70c62 0x231c01589a31272 0x24340f280bd0046) (w 0x1c0b98ba702b6 0x12740b5801b120a 0xd0400188ed11ca 0x1b1447b801f19c2)) (q (w 0x235a00fc0090026 0x147c210400d801a 0xdac08887291d86 0x19643ee88051cc6) (w 0x1d5c3e687f310be 0x1ab424e8ba7014e 0x35457485310a86 0x6c482834111da))) (w 0xc00488e5001a 0x8e00f80070026 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1761333),(3,1278005),(4,1744949),(6,15100780608),(7,31435465893739874455027720),(8,463926292795531286),(9,1015861),(10,140749770530900),(11,17114341533),(12,123709353599040),(13,231),(14,17114636481),(15,1835061),(17,8523259929),(18,1581080),(19,524312),(20,8560325178182897877156),(22,70126147101300737210228788),(25,31435650338657112969887761),(27,117108995416116),(31,1108007568621101203),(34,8560127016499953066036),(37,4685968444562810036279),(39,1148524020133584948),(40,1139534415682797725),(41,8560325187529149284488),(50,631417128072499373823954657415),(51,1153061706769375377),(53,100609676443681),(60,37782510954693659789369373),(65,70126146921143557438939268),(66,7121240435907661799559),(67,140202699579596),(69,628943061382923777836328419463),(72,936844940499099788),(73,38386604889075007904718872),(74,69520577224711166858862737),(77,1581209),(79,4543725269871864853119043906969736),(80,15101288663),(81,29319919527919614054105110),(82,4685896383670572982327),(85,83023128215684),(87,106115556941876),(91,126034095777553291514380294),(93,118208037281844),(95,3468379716619109343251),(112,27808430027330176501858324),(114,118209782014004),(117,1148524020469334161),(118,117107988783156),(120,86321931657268),(122,139101174456467),(124,117108257234996),(125,77078097730852168343265332),(127,117108525670452),(128,117107988668468),(131,122110584403403015448961087),(140,14429659283),(152,118761685901447),(162,103366039478324),(165,11437445230550092996630),(169,255041339906525182220868722709),(171,1148513573028438068),(174,972865490979594390),(179,17114636504),(180,139104731570369),(181,138552692973661),(182,122060220833998),(188,123709554892948),(192,4686022490508124454991),(195,972895727750684822),(197,15369691349),(207,1013428127953821748),(209,106115557081140),(210,4612122917624860950560),(225,1062190940680545106213036302356),(231,139100503253044),(241,1148539963723727008),(247,633901773896604295776607633568),(249,11611185204),(252,11074052148),(253,15369281588),(255,95118292983860),(256,125905692565556),(257,125905155432500),(262,10330469431197724491796),(266,104465886789684),(268,1842040971433844782),(271,1265541735216627734),(274,37783433305404295186980889),(276,609136927227217343841404395670),(279,128103373414452),(286,38387896242242555669504032),(288,1148544363515281623),(289,702645111263600673),(290,119996218021148796307783684),(291,3542202753600629358668),(292,104465886642228),(295,14362312789),(297,7969736621752241520786),(302,123709353894071),(309,12819341489),(311,103366375022644),(313,972865490711134354),(314,15369773271),(323,77682819070744941636558900),(325,103915459944500),(326,77078245480477031539286191),(330,38386900045993434027507756),(331,3579078225696647258134),(332,103366039732276),(343,106115355779217),(348,38387896201692564689485856),(352,12282388532),(353,12550823988),(354,97867541938228),(358,1153061709118423246),(362,139103053660317),(363,125908376821812),(364,2576175538225296837350347172691997),(371,106115557187636),(372,106115557072948),(373,6896603643066257636832965005320244),(374,103365100077108),(375,1008892088639037473),(378,31435797966662248050589704),(382,609131789255612997773428842548),(384,103916399468596),(386,1878068120661958733),(387,7047507517102942773384),(395,139100905775156),(397,126941712344346214680379418),(400,1107991623890296884),(401,8117540287063797211188),(404,17181769911),(405,9445872513898733871156),(411,37783433323421443952181277),(417,1819489987679600669),(424,103366375276596),(425,1107986123714625588),(427,103915527053364),(428,139100905914420),(429,4685936918815461326880),(430,38387896246749454301323311),(431,1148524020133707828),(432,9408979013654874849332),(436,4685864854624353656887),(440,124807187562548),(441,26297272838396777641328665),(442,9408969986661927780404),(446,124805576818740),(454,3992279861939832372856339339055387019471077446),(455,77379554494590914934702240),(459,12953575596),(462,126035128844769811512074265),(463,140200551833772),(468,1032498816114906718314271637556),(471,1000352270494192412866270928913),(480,1026939476591665204),(488,1148557007965921332),(496,12101532542244747419653),(501,959364588843016244),(503,103366039601204),(506,140750441553972),(507,31435871776159289401966624),(509,1148518521367576628),(510,13208364209916567019527),(511,38387232159456451411697686),(513,140750440792080),(515,140202162446388),(517,119696643221686665118744605),(520,37782068115730203068801032),(521,1032479775533247790653549084724),(523,9445872513898734166068),(530,31435023104301719850500104),(534,224306412503116),(537,1008927826794635420),(540,3579082717201176887313),(541,114860939934234693262360653),(542,74357498046830842310082724),(543,125906363514932),(545,14093884498193162969135),(546,14648255082228632199177),(548,1807988108997328781321),(550,103366643712052),(551,139101174472756),(555,1148557006959288372),(559,90170222338100),(561,69126772340013132237780397129657139225),(563,33551012250551835888664620),(564,945824578020921707974638534718),(566,77379554463064068074348704),(567,9799082121),(570,135802303840308),(571,85772108210197),(573,1031424930250530868),(579,1139516820543406132),(582,3800484190580992565273),(583,115457101795662852075651088),(594,3210107310480587538436),(600,1148513574035103796),(602,487343506729533698999259124791936761299012),(603,15385052987366524493860),(613,103364630306868),(621,125906699345972),(624,9113736533434378256436),(626,139102516387892),(627,139098758209588),(646,1044961021926613044),(648,2555893126203498307696430466383880),(650,5608247083309310836769),(651,140204712583220),(653,8301741982433502363700),(654,999917328870719671),(655,218254735982601),(656,959370086669557812),(659,990910679572701236),(662,70427898945374173921443892),(663,869295345074602036),(671,1585320400316006429),(674,1315079681447600149),(680,117110606028852),(683,117107988676660),(684,86321663098932),(686,15385156547615750807578),(692,139103053717710),(697,15369691289),(698,1135030266232430748),(707,108210962388052657274740804),(708,30528956027997583424258065),(718,103364361756724),(723,968374536339898420),(735,137999716352052),(737,116009483796532),(740,4611978784842451255318),(750,70126147123832480853164084),(752,990910679572586548),(758,14227914836),(759,8597155632980245651604),(776,8560320682279046381620),(778,8322211925),(785,1153040266158088244),(789,572010484829167671),(803,1112516666678870180),(820,3210116310531607601177),(824,1927607717301207090),(832,77078356061862283672453276),(863,1603340847884836949),(865,1144052860663226554),(868,1135023664799686749),(891,9224480046622218576019),(913,26297272838395678129823769),(916,217709342736460),(919,222652312633348),(920,135255501217945),(921,15090697706923012390937),(936,1022569908321504767205248802825),(940,3449113),(942,3514649),(943,3547417),(944,3186971),(948,3350811),(956,3252517),(968,224854020571180),(969,886403153092134329877170602060),(974,3350833),(977,1711498158918287452),(982,12101532542246559785030),(983,17181450397),(985,3547447),(987,222657145061452),(995,3547457),(999,3449161),(1000,3481929),(1007,1878068121400131634),(1012,15385147558010427047996),(1016,609123930057148818479163097175),(1020,3514711),(1022,123709488275639),(1024,16980386007),(1026,1540287703248683030),(1031,135255501316249),(1032,38388006882169101574660118),(1035,4612140935321771155488),(1038,126034501659974905484714052),(1039,3449189),(1040,3481957),(1041,2924897),(1043,3383655),(1045,3449191),(1057,125358352932996),(1059,12282331268),(1146,104465886683271),(1150,1585335794821341216),(1165,1720444885033271358),(1168,122414069556793613960232966),(1169,3416421),(1171,28412966809682178847457288),(1174,3383639),(1176,3383607),(1180,3416445),(1182,1589839396126687324),(1183,37783433323428041827393568),(1188,17282053276058650089243089997308100633),(1190,38388006882169101775986713),(1191,38387195238940657437827097),(1201,3383679),(1202,10268893316),(1215,37783433354935644885319712),(1225,1148557008502751404),(1226,2941271),(1233,3416405),(1234,16980386005),(1240,3514721),(1243,3449173),(1245,123709488251063),(1247,1720444885033402430),(1250,14093884498192558989367),(1255,12953534641),(1259,84122639433780),(1260,3320765255823988736044),(1261,15101255873),(1262,1107986125593690247),(1270,16980443262),(1271,1261043631469527057),(1278,14020088513050138288205),(1286,3514709),(1287,17114833128),(1288,118210453495860),(1293,17114529985),(1294,314474552415622775944287592494),(1305,3121509),(1311,17249067132),(1315,4612235510912603635741),(1319,68626588210679803741823939762308300822),(1323,3449175),(1324,1724930340168572998),(1332,609124836751513529451044126807),(1333,8265145769249046364316),(1334,130307698565256),(1339,37783433305410893599178784),(1340,17248010364),(1348,11806488200064608370720),(1353,8302034751047588880529),(1370,1711437685778513980),(1373,10268688480),(1384,1441249191900184608),(1388,1531279404817883218),(1389,14056873898312282120217),(1390,4706086072895540145821421006397460),(1401,314470320990746151607964385324),(1407,140753998979285),(1409,972861642219069576),(1415,3800484194429753286741),(1418,31435650392705808942235656),(1420,17181630677),(1426,217707194990636),(1427,32644834507279762436161544),(1431,140202162692289),(1434,29319845686869884097691656),(1439,12987070831177568067609),(1442,17114603733),(1444,436896997912608790),(1455,15571017881),(1458,886461786031288140784654999584),(1459,15237402456538739040278),(1460,38388006873149807557795872),(1463,15571017941),(1466,38388006841633956350369812),(1469,1585320401322909713),(1470,17181884645),(1474,38387490413869084560539692),(1476,314474552378630200908149293088),(1477,10367556615365907464260),(1489,1135012671898640540),(1491,14362140743),(1492,1535796200598241372),(1499,999917329071644804),(1502,8560325178182092259462),(1503,119696643221686663910785053),(1511,122060556394709),(1512,954848893111279751),(1516,9076798001593970188423),(1518,27203708975694171397595145),(1519,9298194926832661831741),(1525,12544240884268098887705),(1526,3579051200253008257049),(1536,1787959290313760772),(1537,1270064574820999191),(1541,38388006895683750760792096),(1542,4685909893919564873760),(1543,1396149973036507155),(1545,12987079838376621506589),(1546,12987079838376621940768),(1550,4612235510914549817373),(1552,140204712763580),(1554,7822284264151601283133),(1555,14094708658021262041135),(1556,3137817),(1559,1720444884831576111),(1562,4575283473772683313201),(1569,114859759342613973703311405),(1575,881516070503235683983752314957),(1578,1585320400853245984),(1579,11806488233050628382752),(1582,12101532540045589946385),(1584,314473646274561299195126587417),(1585,623989487689483388551901184148),(1588,1531292599561445461),(1593,106390084249001693230407705),(1594,4612235513112969232461),(1595,8412688192243149996164),(1596,1837521980522930254),(1597,38388006895679900658098201),(1598,8043753310768959438996),(1599,1824027674583752780),(1600,1783495277937418316),(1601,120960709206164),(1603,140202162446514),(1608,693273625967052098186632232985),(1612,1585320401457242144),(1615,38387896273767753061204000),(1620,13134644787616005505101),(1630,1107989974220161199),(1632,881501563393400308432514744324),(1633,12544240884268098854917),(1638,17181630617),(1640,123705595469974),(1649,17114603673),(1661,309514329740872988338164072470),(1665,9076770979996407218326),(1670,139102651064513),(1672,272378244514564324466885181462),(1676,869299194305134737),(1693,12544222866020157857817),(1717,17114661057),(1723,17114661089),(1737,869298093988085920),(1751,8302034751047790600349),(1752,11437553318590417354774),(1755,138554371571901),(1766,17114833112),(1776,16510550121),(1795,123709689569425),(1802,3800484194429417340950),(1811,17114603735),(1813,4706086072895540253909463344054357),(1815,38388006954236044213231703),(1824,37783433323425292444385340),(1845,7010555477762455486575),(1848,9664471121),(1852,15369699511),(1854,119302783664152),(1858,126452360929359),(1860,14563311640),(1862,76170886956420411942076580),(1900,103367843486942513972305945),(1908,15237582618667923464254),(1914,126457663250599),(1929,1540300898462031959),(1941,1531279404482338836),(1942,14020088513049668362285),(1945,1711436585125814331),(1946,14093884496544365289527),(1995,12819292332),(2005,100615448576132),(2030,17114636513),(2031,16510656728),(2039,47152793000963047921557524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722804 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xe7431384631e55 0x2df447f85d107ba 0x6c4828ba70e46 0x2394006834101aa) (w 0x4c00188ed0012 0x24343888689000e 0x231a006c01f0046 0x4404988ff1cf2)) (q (w 0x424013801b120a 0x23fa009c88f02ba 0x4c48681670022 0x6c482815d0212) (w 0x3444781dd0a12 0x2400f88ed11ca 0x39aa001c003000e 0xfe470a8d11040e))) (q (q (w 0x15f43c940078ba2 0x1f441c640098af2 0x362bc857d104e 0x1a3c0e881270451) (w 0x7e0d981c28027 0x1eda011c51f0815 0x14fc6098c7f1932 0x18ac466402b8372)) (q (w 0x33343468286805f 0xc16b40318006 0x10f410b8556806b 0x1a3c16084db087e) (w 0xe6001862f03f6 0x10f201dc035111d 0x136c1248359051e 0x18bc0fd868f0582)))) (q (q (q (w 0x2024011403d8006 0x3b64089892d124e 0x6cc05f83f9118e 0x8e45289050afe) (w 0x1394286803d11ee 0x23b401d801b0c5e 0xc48589a50316 0xf431789ec807b)) (q (w 0xdc42fa403d9216 0xde00180368083 0x8cc11b826b11e9 0xf9c6db4047842e) (w 0x19d4323804d8bea 0x7ec3178fdf08ea 0x156001803d0d8a 0x1b14308837d0099))) (q (q (w 0x23b2026c003007a 0xb9c02240598316 0xa94022405d878a 0x132022c2e70346) (w 0x7ec01a82ef01fe 0x2b4201ac0030c5e 0x2e8c3ae80290f8a 0x13405e80ff0292)) (q (w 0x6c01e86c50226 0xd401d832f00b2 0x1540fd85dd0a06 0x231c001862f075a) (w 0x243201ac0270053 0x8c00ec8d7003a 0x16401a80290036 0x1542ee804d01fe))))) (q (q (q (q (w 0xd600181fb0c5e 0x140c005804511a1 0x15401b85dd0a1a 0xd400181fb0c5e) (w 0x97446b40298052 0xe4014403591ee 0x3fc057852c8053 0xc02e40378006)) (q (w 0x2c0378bbc8073 0x98c53680408077 0xf600181fb0476 0xbaa020cc151921) (w 0xc4d189390f46 0x123c2448af2808b 0x2a246398f35184e 0x1f043d5880b10be))) (q (q (w 0x302c6068581008a 0xdfc1978335068a 0x1ab40fd81bf16d2 0xdc471540458006) (w 0xb4176404d85da 0x136001804c805b 0x1560a480e1043d 0x223c4728b5f049d)) (q (w 0x1e202cc0290c5e 0xacc45280650aee 0xf411b828902ae 0x1a438f89650476) (w 0x2e9c01d86a3000a 0x15cc22f84e111da 0x1b142d481fb0c5e 0x223c02c8027075a)))) (q (q (q (w 0xc014801b120a 0xc180844c800b 0xb6197802c8077 0x26c4020cc550081) (w 0x6fc3e187c50eb2 0x16401683b280b3 0x2df453c837f06b6 0x1a3401481fb0c5e)) (q (w 0xc0df861511da 0xa4472801b120a 0xb40b488d6805b 0x1854476868d1216) (w 0x1d5a016c02911ca 0x1760a78b35016e 0x16fc1ab826b0519 0x17405e847705da))) (q (q (w 0x82c119823700ae 0x17e0018141040e 0x18e02a810f00b9 0xdf4308828b1d19) (w 0x239405e847705da 0x170a032c0030052 0xa9c27a84b117a2 0x2ef411d803d00a6)) (q (w 0x18c43b810900ae 0x17c032843900aa 0x1a9c486850b0b46 0x7ec317804509c2) (w 0x6c48281410b52 0xa447285390d8a 0x14463802d037e 0x20c048403d8006)))))) (q (q (q (q (q (w 0x2ef4010847f1ce2 0xe41e3837d14ee 0xcbc05782e90346 0x194356804d15ba) (w 0x18bc00e84e10d46 0x1b140a0801b03f6 0x14463802d0a72 0xf446b802911ca)) (q (w 0x254278401d8006 0xabc3428139072e 0xec14c85591a32 0x8600180af05da) (w 0x2c1e581390109 0x132c1008203072e 0x8201cc003015e 0x1a3401c804d0d3e))) (q (q (w 0x243431586ad11da 0x2294057840301d6 0x6b40de81b310ee 0x14e401e88d7003a) (w 0x1446388e5005a 0x16001801b0052 0xb1200ec0030531 0xc0ff40218006)) (q (w 0xe600183ee805b 0x3fa01dc00305d9 0xc076403d8006 0x1360018100808b) (w 0xb0a029c0030581 0xc22740558006 0x18e001831680bf 0xcaa032c0030645)))) (q (q (q (w 0xc4eb406d8006 0x1ce001835080df 0xd4a03ac0030429 0xc1ab40778006) (w 0x1ee001826e80f3 0xd6203ec00306bd 0xc05d407f8006 0x20e00183a88103)) (q (w 0xf02042c00306e9 0xc1e840898006 0x23e00183ea811b 0x512048c0030805) (w 0xc20340938006 0x25e0018416812b 0x132a04cc00308f5 0xc270409d8006))) (q (q (w 0x2a600184e6814f 0x67a056c0030a2d 0xc27240b18006 0x2d6001851a8167) (w 0x149a05bc0030a41 0xc29740b98006 0x2fe00185508177 0x3302027c003009d)) (q (w 0xc2d340c18006 0x31600185c28187 0x104a064c00306c1 0xc50840cd8006) (w 0x35600183f481a3 0x3e206bc00301e1 0xc2f040db8006 0x2be00180ae81bb))))) (q (q (q (q (w 0x7ea06fc0030ab1 0xc22b40e18006 0x39e001848681c7 0x7e2074c00305f9) (w 0xc03540eb8006 0x3b600181f280d7 0x117a077c0030c45 0xc11740f18006)) (q (w 0x3de00184da81e7 0x167207cc003087d 0xc0e740fd8006 0x40600183fa81ff) (w 0x3ea081c0030a89 0xc07240fb8006 0x42e001832081cb 0x203a001c0030a29))) (q (q (w 0x384014862f014e 0x436447800511ee 0x20ba002c00511ed 0xc6c31c8c030ec2) (w 0xaf419a8f3305f6 0x1ecc1828c43052a 0x295c10487bf109e 0xdcc5b387fb0fe6)) (q (w 0x1ab41bf83f9100a 0x160c334849d0226 0x9d4002410f929a 0x24142ec810e8223) (w 0xa447286150036 0x38431780a6821f 0xa446b871d16fa 0x43c7ee890c822b)))) (q (q (q (w 0x1408888ed022a 0x2bc01c4005821a 0x1600288c68073 0xa428580a71fbd) (w 0x36c2053c62f01c2 0xcd42ae87691806 0x4364ec842d057a 0x165c1cd81d703c5)) (q (w 0xa601488e4821f 0x10f4108807f1215 0x384029869b0c5e 0xa4127800501ee) (w 0x264078800a8223 0x11c447800501c2 0x1407b80e10c5e 0xca4643871e8133))) (q (q (w 0x1b141d680530c5e 0x3c613a80050222 0x3c404c8141014d 0x243406f8fee8133) (w 0x18bc6bb804711da 0x44401480f10132 0x3e405e80f701c2 0x1a3c0854029800a)) (q (w 0x1407b802911ae 0x5340008c00800b 0xd0c2248b251242 0x1ecc3af8c0f184e) (w 0xecc1998a8904a2 0x40c2f1400186fe 0x309c33287b1003e 0x20cc1a1863b185e))))))) (q (q (q (q (q (q (w 0x2094015853f0ef6 0x2a2412880011026 0x61bf81bf0766 0x14fc0658245177d) (w 0x7e60789b1003e 0xa605f80930015 0xae022804d0015 0x4ec34d80e500ee)) (q (w 0x1340758020808b 0x24c43ac801e8043 0x7e3df87c30f8a 0x20a023c77b0181) (w 0x176c0234099865e 0x248c25b881d0e5e 0x202c06c80c700b6 0x122c5bd8589162a))) (q (q (w 0x11e1ee81b90a76 0x27643998c29185d 0x1ab440b8c57085a 0x1641d983b704a2) (w 0x3e5a02dc1bf06fe 0x204186800b005a 0x39434d80530276 0x2bc0e48d92805b)) (q (w 0x31e075803a814f 0x42c01440cb8016 0xa6029869b01ca 0x31e005804d018d) (w 0xe2065c0df0195 0x2fc0634039807a 0x39c0498104817f 0x17c04d805501ea)))) (q (q (q (w 0x32a441188fc80ab 0xd3c19d8790818f 0x18cc49e88fc81b3 0x18cc5d48d3a81c3) (w 0x12d2072c54107c6 0x202c02040e78c4e 0x211a020c0830eae 0x1ee039807b01da)) (q (w 0x10b442b80d90d9d 0x202c60980e681b3 0x121441387d11042 0x39e3f287eb1346) (w 0x4ec63f8107148d 0x21f44408817183a 0x1ab43468e7d1116 0x3bd2075c0050006))) (q (q (w 0x1d4061831d0d86 0x4ec03d851d0d0e 0x30745ba85770936 0x230c45080cf00a6) (w 0x6c2eb86e911c2 0x1ee00286ad0d1a 0x202c1ee86270199 0x30742d8889b1146)) (q (w 0x110c12682a28187 0x1f1c4b18f97076a 0x213c03a81070f36 0x4ec63f848b10b2) (w 0x30940708225156a 0x1a342f688bf1136 0x33e00d86ad0186 0x26dc40f8cc30181))))) (q (q (q (q (w 0x1de410c8ab510aa 0x16042bd8c81085a 0x30442f84428183 0xf742e88627019a) (w 0x228c56d8ab48183 0x33c40b80c117be 0xc075807b0186 0xe35686c90036)) (q (w 0x1dc18782170055 0x30600288fe80f7 0x3034605858100b5 0x6fc06088e50a72) (w 0x242c44788d706fe 0x2c6466688c700b7 0x242a061c8ed005a 0x1a9446b805b0006))) (q (q (w 0x30c3468b19199a 0xe374871f11da 0x20ac79685870219 0x21843d989390f9e) (w 0x150c234886510be 0xdfc1ee85d10a62 0x16e356862706ba 0x123c12280d313dd)) (q (w 0x1d5c42f8a89181e 0x20c59287c10f56 0x2da41978335068a 0x20e1bf83dd0d5a) (w 0x23da04cc0990fd1 0x4c405f40038006 0x223a061c6db0ad2 0x218c00040cf8062)))) (q (q (q (w 0x2f4452801f0386 0xdfc5b786251906 0x13e40618b188003 0x90c36280cf0002) (w 0x23b446380b30062 0x23b402280c111ae 0x35c07440018006 0x1cca00fc68d0a02)) (q (w 0x6fc63c8c351716 0x164544804107ba 0xf74313835b181a 0xdfc0df85d111ca) (w 0x32c00f888f0d8a 0x406080630152 0xb4463800311da 0x235c00d890511da))) (q (q (w 0x21dc0948b02803f 0x2d7c313804701e6 0x223c47288a50a02 0x7c47680010182) (w 0x2fb2018c01b120a 0xf7429d8beb01ce 0x6fc48288e5114a 0x304362801b0062)) (q (w 0x235c00f80030002 0x15d40b6400191ee 0xbdc0a44003979e 0x4e468183f30c16) (w 0x2f4015875f104e 0x302c63188131012 0xc2bb859b167e 0xdc45285410366)))))) (q (q (q (q (q (w 0xa45b784f9118e 0x26c447890b094e 0x23fc2e8862711ee 0x1400d868d120a) (w 0x11bc076809e8007 0xac40578081014e 0x283406c401f83a6 0x6cc69d80e51826)) (q (w 0x231c1ae801f114a 0x202c62e887701a2 0xf740c080cd0f9a 0x189c00188e502d6) (w 0x23dc47f89050d5a 0x26c00d890b111e 0x1032001c001000a 0x2f4404b84f50866))) (q (q (w 0x7401d867f0d0a 0xe5c0cb819b01da 0x1544e783cd07aa 0x1a3404d801b0f5e) (w 0xc686871900be 0x2fa000c8ed0002 0xe108821700fe 0x4240248197000d)) (q (w 0x1894116807f02be 0x1cc405b825300d2 0x19dc34280c50016 0x23fc03280b901ba) (w 0x1e002801b120a 0x14a42d88ee91011 0x3a241bf81b9000e 0x235c447806f114a)))) (q (q (q (w 0x15fc48580b3120a 0x4269824f0036 0x24144a788d6800f 0x239400d8001000e) (w 0x1e00084d3049e 0xc07f8f970615 0x242c46380530d1e 0x134c12788e5000e)) (q (w 0x1c7c07740038002 0x1b14374888f1d12 0x19c2003c4b30006 0xf8448d82f3094a) (w 0x248c3e888631952 0x82c3f987f70ff2 0xfe470a83ff1db2 0x234c46a85d10c4e))) (q (q (w 0x15fc003811318f6 0xc356801b0002 0x1da46014007800a 0x137421683350aba) (w 0x3c4c796864b170a 0x23843138e2f07f2 0x26c421d862b0bda 0x2184431893914ae)) (q (w 0x15fc4e28c1d10be 0x401780050d5a 0xa8a003c003000e 0x8644278b891e5a) (w 0x122c2168ee90f3a 0x8f40d283770c9a 0x1fc47178949018e 0x545d38625111e))))) (q (q (q (q (w 0x14c347806b0652 0x235c463871f0ba2 0x1ba425988ff120a 0x6c000857f09a6) (w 0x1c00186ad0d8a 0x5ac5874007800a 0x1c47f890511ca 0x15fc00d80030d8a)) (q (w 0x119a001c0050002 0x327c0518315069e 0xa5c67d893f1816 0x1ab42bf81b30a82) (w 0x563428c76800f 0x7e029868f14d1 0x6c48580b30045 0x18ac472802505e2))) (q (q (w 0x1292011c0030002 0x1f443ef8ca907c2 0x1fcc3fb82b51246 0x3b641ff820b0072) (w 0x17443138e15114a 0x23fc4828007174e 0x1ab4089857f09a6 0x2394012801b000a)) (q (w 0x4001862b0046 0x231c00f8904800f 0x1400d857f11fe 0x23dc0008003000e) (w 0xe029807a8003 0x36c000850502f1 0x7440948186800f 0x1afa00fc00109fe)))) (q (q (q (w 0x223a011c6cb1466 0x27f200fc8ed003e 0xcbc06540258c66 0x127c21a8e410116) (w 0x21dc2348e071526 0x2640dd863310be 0xf7402d80830046 0x231c050837f06ba)) (q (w 0x3042d486e9005a 0x6c48288d7003e 0x72c0b9868d007e 0x242c35680b111ca) (w 0x276c2c984fd00a2 0x91a014c8ed0002 0xae42a485351d0a 0x16a41bf8b6918c2))) (q (q (w 0xd1c35681b10002 0x239405e8b74805b 0x1ff409d80770936 0x242c01688c71376) (w 0x235c346801f1002 0x6c476800113b6 0x13f46f08029114a 0x7e00088ed0d1a)) (q (w 0x1ecc4d18c690219 0x2c9c3ea87cd0c6a 0x42405a80570846 0x17441ae83f90022) (w 0x31d41ee81730002 0x1854060849d0d5a 0x26fa014c01f06d2 0x258c5b382ff0c0a)))))))) (q (q (q (q (q (q (w 0xebc151402d9262 0x28743db83b10f36 0x1f9440d8f2d189e 0xd7401687bf109e) (w 0xdfc08980c10ba2 0x160c2c2849d0d5a 0xdca017c01f129a 0x52a018c5ff0bfa)) (q (w 0x12c43282950f66 0x3cb401280311e6a 0x44c2e8802d109e 0x127406086ad06fe) (w 0x96017801f129a 0x246a016c9dd01bd 0x228a017c61514b2 0xfe42a3888d19a2))) (q (q (w 0x204401780a50212 0x2017c01b0002 0xb646304031934a 0xd1c2e4897f16d2) (w 0x1ab400d89050362 0xdfc00f81130182 0x36bc2bb8810806f 0x134406e83f11086)) (q (w 0xdc4528561007a 0x140c00f811306fe 0xc44858007111e 0x3eaa003c0050002) (w 0x140c01080030112 0x231c34780530002 0x1092001c005000e 0x6bc03085cb08fe)))) (q (q (q (w 0x75c048846d071e 0x24141fc80c10c4e 0x16a401a88c70226 0x7c00c88a5004e) (w 0x2bfc281801b0cee 0xc46b80010e3a 0x287419b88a48007 0xbc63a835d0052)) (q (w 0x2414060888f0c4e 0x1854356849d0036 0xdfc00f800311ca 0x185400d8905004a) (w 0x1e00f800311ca 0x42848013101d 0x1c463868f00a6 0x42401680768003))) (q (q (w 0x6c48280c10022 0x1c463868f00a6 0x1e00f800311ca 0x1c452847716e9) (w 0x239424e86150002 0x1d2000c01f0006 0x42408988c70726 0x446b80270022)) (q (w 0x6c482800311ca 0x52000c0c1003e 0xe00280b701fa 0x1e19a83790765) (w 0x2e00580850ded 0x1a5402983a51979 0x1a54015800a8027 0x3b418380728017))))) (q (q (q (q (w 0xc3c1858043073e 0x84047800b042e 0x2e009869500a6 0x57a00ac62705e9) (w 0x448640198a0e 0x6606d8018803f 0x30842198a6b0599 0x8638586b90dc6)) (q (w 0x1982012c01911c9 0x2e8c06e87090aea 0x25940cb8199010a 0x37340b180db038a) (w 0xeb406d85070006 0x7c67186890036 0x73443b40038032 0x455d88a5008e))) (q (q (w 0x35c0608b5f0c4a 0x464139815f11da 0x6601288ed0a02 0x1fac313800d161d) (w 0x2b644828ba70fca 0x185424e85390182 0x9400c84d311ee 0x400f8ce30036)) (q (w 0xe00188e4801b 0x241200cc1290019 0x23b400288ff0022 0x3408480030032) (w 0x5448240038036 0x239429c800511fe 0x23b447b890b1ce2 0x3cc5af8731141e)))) (q (q (q (w 0x338c001805700e2 0xe00f86890036 0x31dc63180fb18f9 0xc447400d8bde) (w 0x5343d68bdc8007 0xa5c3aa87cb041a 0x2e9c0898a4f1692 0x23dc17788a511da)) (q (w 0x269435c80b31632 0x24144858a3f0c4e 0x50400d88ff118e 0x32008c0050d12) (w 0x9045b784a70d12 0x36002801b09f2 0x239400f80110005 0x1342d18bb68023))) (q (q (w 0x362d486c5001a 0x1ca43c989950889 0x44c0d28b490a22 0x31c00688ed174e) (w 0x23fc48285d10c4e 0x1400081bf0036 0x231c008801f0006 0x345a288f6801b)) (q (w 0x2f62006c8e5003e 0x3b4043801d0d0a 0x264c61080cb05aa 0x1a3403180a900da) (w 0x46002870b0d72 0x242c00885a30d01 0x3412785a90966 0x54c02e4011803e)))))) (q (q (q (q (w 0x182401184150c6a 0x194c35783fd0c0e 0x31cc5b2883b085a 0x202c41480070e66) (w 0xfdc06687c10eae 0xf7448285d10c4e 0x14e40df80c1102e 0x6c00888c70002)) (q (w 0x23b2003c00d0006 0x241447b8e27091a 0x231c060801b003e 0xe001800d000e) (w 0x1e4039809d0201 0x2392003c0030026 0x175c1d6801f0016 0x2e00280030036))) (q (q (w 0x16c4004809511d9 0x189c04c880b1052 0x30448283dd102e 0x242c364806b0036) (w 0x2b400584b3000e 0x260008003003e 0x23b43f287510821 0x189c447854717d6)) (q (w 0x22941ee8e270ba2 0x30447b89051576 0x242c00382f10036 0x24001801f015a) (w 0x646b80010016 0x44c43b8e710065 0x2cbc4768ba701aa 0x231c447890511ee)))) (q (q (q (w 0x1c4c04d801b11ca 0x400f8d6b0c4a 0x840c281ee8007 0x1ae4071808d0192) (w 0x400f871300be 0x2ac05d4005800a 0x1f4027810b0126 0x1a2400080530026)) (q (w 0x39c4030800e800f 0x5c033809108ee 0x142c6b586250e26 0x5ac04d888f1436) (w 0xf7425988f7000a 0x1c00180c10002 0x43c00f4003803e 0x10006))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h56 h58 h59 h64 h79 h92 h100 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u84 := (R (R (R Z4030 u20 20) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have good : Claims4 f s2722804 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R u1 Z3 1),(R u1 Z3 1)⟩,Z927,Z1785,Z2604⟩,⟨⟨(R Z294 u69 69),Z3924,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1142 21),(R u36 Z2016 36),(R u121 Z2942 121)⟩,⟨⟨Z505,Z4146,Z505,Z505⟩,(R Z1367 u59 59),(R u124 Z2259 124),Z3259⟩,⟨Z697,Z1562,Z2390,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z988 u81 81),(R (R u36 Z1840 36) u44 44),Z2644⟩,⟨⟨Z406,Z3953,Z406,Z406⟩,Z1196,(R u57 Z2074 57),(R u124 (R Z3099 u122 122) 124)⟩,⟨Z541,(R u85 Z1482 85),(R u101 Z2317 101),Z3317⟩,⟨(R u79 Z771 79),(R u79 Z1595 79),(R u79 Z2426 79),Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3835,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1050 21),(R u37 Z1911 37),Z2799⟩,⟨⟨Z462,Z4056,Z462,Z462⟩,(R u121 Z1265 121),Z2147,(R u121 Z3144 121)⟩,⟨Z565,Z1513,Z2345,Z3341⟩,⟨Z797,Z1641,Z2477,Z3615⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3883,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z481,Z4116,Z481,Z481⟩,(R Z1313 u58 58),Z2201,(R Z3206 u122 122)⟩,⟨(R Z616 u92 92),Z1539,Z2368,Z3441⟩,⟨Z819,(R u36 Z1728 36),(R Z2562 u58 58),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,Z954,(R (R Z1812 u97 97) u100 100),(R Z2616 u59 59)⟩,⟨⟨(R u79 Z335 79),Z3931,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1156 85),Z2026,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R Z1388 u92 92),(R u124 Z2268 124),Z3263⟩,⟨Z719,(R Z1577 u15 15),(R Z2406 u15 15),Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1025 84),(R u37 Z1875 37),(R u124 Z2675 124)⟩,⟨⟨(R u1 Z421 1),Z3960,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1216,(R u121 Z2096 121),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨(R u79 Z545 79),(R u85 Z1490 85),Z2329,Z3321⟩,⟨(R u79 Z775 79),(R u79 Z1599 79),Z2435,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3866,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),(R u101 Z1932 101),Z2806⟩,⟨⟨Z469,Z4063,Z469,Z469⟩,(R u121 Z1277 121),(R Z2164 u122 122),Z3178⟩,⟨(R (R Z588 u28 28) u44 44),Z1517,Z2349,Z3375⟩,⟨(R u79 Z806 79),Z1652,Z2485,Z3620⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3896,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨⟨Z491,Z4123,Z491,Z491⟩,(R (R Z1337 u92 92) u122 122),Z2214,Z3211⟩,⟨(R u79 Z645 79),Z1543,Z2372,Z3449⟩,⟨Z883,Z1756,(R Z2567 u58 58),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z967 84),(R u36 Z1822 36),Z2630⟩,⟨⟨Z366,Z3938,Z366,Z366⟩,(R u85 Z1167 85),Z2052,(R u121 Z3036 121)⟩,⟨Z521,(R Z1392 u92 92),(R u37 Z2287 37),(R u124 Z3296 124)⟩,⟨(R u79 Z751 79),Z1584,Z2413,Z3525⟩⟩,⟨⟨⟨Z87,Z3813,Z87,Z87⟩,(R (R u84 Z1036 84) u92 92),(R u101 Z1891 101),Z2753⟩,⟨⟨(R u65 Z441 65),Z4040,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u84 Z1225 84),(R Z2112 u97 97),(R u57 Z3112 57)⟩,⟨(R u79 Z550 79),Z1501,Z2335,Z3326⟩,⟨Z789,(R (R Z1628 u28 28) u64 64),(R (R Z2458 u44 44) u64 64),Z3578⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),(R u101 Z1936 101),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z473,Z4070,Z473,Z473⟩,Z1293,(R Z2169 u122 122),(R Z3183 u58 58)⟩,⟨Z595,Z1527,Z2356,Z3427⟩,⟨(R u79 Z810 79),Z1656,(R u57 Z2490 57),Z3656⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3909,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z497,Z4132,Z497,Z497⟩,Z1341,Z2220,(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z669 u69 69),Z1547,Z2376,Z3456⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z1761 u97 97) u100 100),Z2586,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z971 84),(R u36 Z1831 36),Z2639⟩,⟨⟨Z402,Z3946,Z402,Z402⟩,(R u85 Z1171 85),(R (R Z2063 u100 100) u120 120),(R u121 Z3040 121)⟩,⟨(R Z533 u15 15),(R u21 Z1467 21),Z2299,(R u124 Z3303 124)⟩,⟨(R u79 Z757 79),Z1588,Z2420,Z3547⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u84 Z1040 84) u92 92),(R u37 Z1907 37),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u65 Z450 65),(R (R Z4046 u56 56) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1242 57),(R (R Z2140 u44 44) u58 58),(R u121 Z3132 121)⟩,⟨(R u79 Z556 79),Z1507,Z2341,Z3333⟩,⟨Z793,(R (R Z1632 u28 28) u64 64),Z2464,Z3608⟩⟩,⟨⟨⟨Z146,Z3879,Z146,Z146⟩,(R u21 Z1082 21),(R u101 Z1941 101),Z2851⟩,⟨⟨Z477,Z4077,Z477,Z477⟩,(R Z1309 u28 28),(R (R Z2193 u44 44) u59 59),Z3199⟩,⟨Z606,Z1533,Z2362,Z3434⟩,⟨Z814,(R u36 Z1723 36),Z2541,Z3663⟩⟩,⟨⟨⟨Z285,Z3916,Z285,Z285⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨⟨Z501,Z4139,Z501,Z501⟩,(R (R Z1363 u28 28) u59 59),(R u124 Z2252 124),Z3245⟩,⟨Z690,Z1554,Z2383,Z3491⟩,⟨(R u84 Z923 84),(R u36 Z1773 36),(R Z2593 u122 122),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3746,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z929,Z1808,Z2607⟩,⟨⟨(R Z298 u69 69),Z3925,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1143 21),Z2020,(R u121 Z2943 121)⟩,⟨⟨Z506,Z4147,Z506,Z506⟩,Z1378,(R u124 Z2261 124),Z3260⟩,⟨Z709,Z1566,Z2394,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1016 84),(R (R u36 Z1842 36) u44 44),Z2645⟩,⟨⟨(R u1 Z408 1),Z3954,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1205 u20 20) u56 56),(R u57 Z2076 57),(R u124 (R (R Z3100 u92 92) u122 122) 124)⟩,⟨Z542,(R u85 Z1484 85),(R u101 Z2320 101),Z3318⟩,⟨(R u79 Z772 79),(R u79 Z1596 79),(R u79 Z2427 79),Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3840,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1912 37),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z463,Z4057,Z463,Z463⟩,(R u121 Z1268 121),Z2154,(R Z3155 u117 117)⟩,⟨Z566,Z1514,Z2346,Z3351⟩,⟨(R Z799 u15 15),Z1646,Z2480,Z3616⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3885,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z486,Z4117,Z486,Z486⟩,(R (R Z1314 u28 28) u58 58),Z2203,(R Z3207 u122 122)⟩,⟨(R Z617 u92 92),Z1540,Z2369,Z3443⟩,⟨Z822,Z1729,(R Z2563 u58 58),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3759,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z956,(R (R Z1813 u97 97) u100 100),(R Z2618 u59 59)⟩,⟨⟨(R u79 Z344 79),Z3932,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1157 85),(R u36 Z2029 36),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z515,(R (R Z4163 u56 56) u120 120),Z515,Z515⟩,(R Z1389 u92 92),(R Z2271 u100 100),(R u124 Z3291 124)⟩,⟨Z720,Z1580,(R Z2408 u15 15),Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1027 84),(R u37 Z1879 37),(R u84 Z2677 84)⟩,⟨⟨(R u65 Z434 65),Z4034,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u84 Z1219 84),(R u121 Z2100 121),Z3105⟩,⟨Z546,(R u85 Z1493 85),Z2330,Z3322⟩,⟨(R u79 Z776 79),Z1601,Z2439,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1933 101),Z2823⟩,⟨⟨Z470,Z4064,Z470,Z470⟩,(R u121 Z1280 121),(R Z2166 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨(R (R Z589 u28 28) u44 44),Z1518,Z2351,Z3412⟩,⟨(R u79 Z807 79),(R Z1653 u92 92),Z2486,Z3652⟩⟩,⟨⟨⟨Z178,Z3902,Z178,Z178⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨⟨Z492,Z4124,Z492,Z492⟩,(R (R Z1338 u92 92) u122 122),Z2217,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u79 Z647 79),Z1544,Z2373,Z3451⟩,⟨Z901,Z1757,Z2579,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z968 84),(R u36 Z1824 36),Z2632⟩,⟨⟨Z370,Z3939,Z370,Z370⟩,(R u85 Z1168 85),(R (R Z2058 u100 100) u120 120),(R u121 Z3037 121)⟩,⟨Z522,Z1393,(R u37 Z2290 37),(R u124 Z3297 124)⟩,⟨(R u79 Z752 79),(R u79 Z1585 79),(R u79 Z2415 79),Z3540⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,(R (R u84 Z1037 84) u92 92),(R u101 Z1895 101),Z2770⟩,⟨⟨(R u65 Z446 65),Z4041,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1232 u120 120),Z2117,(R u57 Z3117 57)⟩,⟨(R u79 Z551 79),Z1503,Z2336,Z3327⟩,⟨Z790,(R (R Z1629 u28 28) u64 64),(R Z2459 u64 64),Z3579⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1079 21),(R u101 Z1937 101),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z474,Z4071,Z474,Z474⟩,Z1294,Z2170,(R (R Z3184 u58 58) u64 64)⟩,⟨Z598,Z1529,Z2358,Z3430⟩,⟨(R u79 Z811 79),(R Z1657 u92 92),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3658⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3910,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1128,(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨⟨Z498,Z4133,Z498,Z498⟩,Z1352,Z2221,(R Z3237 u59 59)⟩,⟨Z671,Z1548,Z2377,Z3458⟩,⟨(R u84 Z920 84),Z1765,(R Z2588 u122 122),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z972 84),(R u36 Z1834 36),Z2641⟩,⟨⟨Z403,Z3950,Z403,Z403⟩,Z1180,Z2064,(R u121 Z3041 121)⟩,⟨(R Z534 u15 15),Z1470,(R u101 Z2304 101),Z3306⟩,⟨(R u79 Z760 79),(R u79 Z1589 79),(R u79 Z2421 79),Z3550⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u84 Z1041 84) u92 92),(R u37 Z1908 37),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z455,Z4049,Z455,Z455⟩,(R u57 Z1245 57),(R (R Z2141 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨(R u79 Z557 79),Z1510,Z2342,Z3335⟩,⟨Z794,Z1634,Z2467,Z3610⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3880,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1083 21),Z1957,Z2852⟩,⟨⟨Z478,Z4078,Z478,Z478⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3200⟩,⟨(R Z612 u92 92),Z1536,Z2365,Z3436⟩,⟨Z815,(R u36 Z1724 36),Z2548,Z3665⟩⟩,⟨⟨⟨Z287,Z3917,Z287,Z287⟩,(R u21 Z1133 21),(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨⟨Z502,Z4140,Z502,Z502⟩,(R (R Z1364 u28 28) u59 59),Z2253,Z3246⟩,⟨Z693,Z1557,Z2385,Z3495⟩,⟨(R u84 Z924 84),(R u36 Z1774 36),Z2594,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z934 u81 81),Z1809,Z2613⟩,⟨⟨(R u79 Z331 79),Z3929,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1144 21),(R u36 Z2022 36),(R u121 Z2944 121)⟩,⟨⟨Z507,(R (R Z4150 u56 56) u120 120),Z507,Z507⟩,Z1381,Z2262,Z3261⟩,⟨Z710,Z1571,Z2399,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1018 84),(R (R u36 Z1843 36) u44 44),Z2647⟩,⟨⟨(R u1 Z411 1),(R (R Z3957 u56 56) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u84 Z1213 84),(R u57 Z2080 57),(R u124 (R (R Z3101 u92 92) u122 122) 124)⟩,⟨(R u79 Z543 79),(R u85 Z1487 85),(R u101 Z2322 101),Z3319⟩,⟨(R u79 Z773 79),Z1597,(R u79 Z2428 79),Z3569⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z465,Z4058,Z465,Z465⟩,(R u121 Z1271 121),Z2156,Z3158⟩,⟨Z570,Z1515,Z2347,Z3352⟩,⟨(R u79 Z804 79),Z1647,Z2483,Z3618⟩⟩,⟨⟨⟨Z172,Z3886,Z172,Z172⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R u57 Z2923 57)⟩,⟨⟨Z488,(R (R Z4120 u56 56) u120 120),Z488,Z488⟩,Z1331,Z2204,(R Z3209 u122 122)⟩,⟨(R (R Z640 u5 5) u15 15),Z1541,Z2370,Z3445⟩,⟨Z823,Z1732,(R Z2565 u58 58),Z3707⟩⟩⟩,⟨⟨⟨⟨Z35,Z3760,Z35,Z35⟩,(R (R Z957 u17 17) u20 20),(R (R Z1814 u97 97) u100 100),(R Z2619 u59 59)⟩,⟨⟨(R u79 Z346 79),Z3933,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1159 85),(R Z2035 u56 56),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z516,(R (R Z4164 u56 56) u120 120),Z516,Z516⟩,(R Z1390 u92 92),(R u37 Z2278 37),Z3293⟩,⟨Z721,(R u79 Z1582 79),Z2409,Z3522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1028 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u124 (R u84 Z2682 84) 124)⟩,⟨⟨(R u65 Z437 65),Z4035,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u84 Z1220 84),(R u121 Z2102 121),(R u57 Z3106 57)⟩,⟨Z547,Z1496,Z2332,Z3323⟩,⟨Z777,Z1606,(R (R Z2456 u44 44) u64 64),Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3871,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R u101 Z1934 101),Z2824⟩,⟨⟨Z471,Z4068,Z471,Z471⟩,(R Z1282 u81 81),(R Z2167 u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨(R (R Z590 u28 28) u44 44),Z1519,Z2353,Z3415⟩,⟨(R u79 Z808 79),(R Z1654 u92 92),Z2487,Z3653⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3903,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u85 Z1110 85),(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨⟨Z495,(R (R Z4129 u56 56) u120 120),Z495,Z495⟩,(R Z1339 u122 122),Z2218,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u79 Z648 79),Z1545,Z2374,Z3452⟩,⟨Z903,Z1758,Z2580,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z969 84),(R u36 Z1825 36),Z2633⟩,⟨⟨Z400,Z3944,Z400,Z400⟩,(R u85 Z1169 85),(R (R Z2060 u100 100) u120 120),(R u121 Z3038 121)⟩,⟨Z528,(R u21 Z1449 21),(R u37 Z2291 37),Z3300⟩,⟨(R u79 Z755 79),Z1586,(R u79 Z2417 79),Z3545⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3817,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u84 Z1038 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2771⟩,⟨⟨(R u65 Z447 65),Z4042,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,Z2135,(R u57 Z3118 57)⟩,⟨Z554,Z1504,Z2339,Z3328⟩,⟨Z791,(R Z1630 u64 64),(R (R Z2460 u44 44) u64 64),Z3591⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,(R u21 Z1080 21),(R u101 Z1938 101),Z2849⟩,⟨⟨Z475,Z4072,Z475,Z475⟩,Z1296,Z2188,Z3186⟩,⟨Z600,Z1530,Z2359,Z3432⟩,⟨(R u79 Z812 79),(R Z1658 u92 92),(R u121 Z2516 121),Z3660⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3911,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨⟨Z499,Z4134,Z499,Z499⟩,Z1353,Z2222,Z3239⟩,⟨Z677,Z1550,Z2379,Z3471⟩,⟨(R u84 Z921 84),(R u36 Z1770 36),(R Z2589 u122 122),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,Z980,(R u36 Z1837 36),Z2642⟩,⟨⟨Z404,Z3951,Z404,Z404⟩,Z1182,(R u57 Z2067 57),(R u124 Z3086 124)⟩,⟨(R Z538 u15 15),(R u85 Z1475 85),(R u101 Z2310 101),(R u124 Z3309 124)⟩,⟨(R u79 Z761 79),(R u79 Z1591 79),(R u79 Z2424 79),Z3551⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1044 21),(R u37 Z1909 37),Z2796⟩,⟨⟨Z459,Z4050,Z459,Z459⟩,(R u57 Z1248 57),(R Z2142 u58 58),(R u121 Z3138 121)⟩,⟨Z558,Z1511,Z2343,Z3337⟩,⟨Z795,Z1635,Z2471,Z3613⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3881,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1085 21),Z1958,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z479,Z4114,Z479,Z479⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3204⟩,⟨(R Z614 u92 92),Z1537,Z2366,Z3437⟩,⟨Z816,(R u36 Z1726 36),Z2554,Z3666⟩⟩,⟨⟨⟨Z288,Z3918,Z288,Z288⟩,(R u21 Z1140 21),Z2009,(R u121 Z2940 121)⟩,⟨⟨Z503,Z4141,Z503,Z503⟩,(R (R Z1365 u28 28) u59 59),(R u124 Z2255 124),Z3247⟩,⟨Z694,Z1558,Z2387,Z3496⟩,⟨(R u84 Z925 84),(R u36 Z1775 36),Z2600,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,Z1811,(R Z2615 u59 59)⟩,⟨⟨(R u79 Z334 79),Z3930,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1154,(R u36 Z2024 36),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z509,Z4152,Z509,Z509⟩,Z1384,(R u124 Z2265 124),Z3262⟩,⟨Z718,(R Z1574 u15 15),(R Z2404 u15 15),Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1022 84),(R (R u36 Z1844 36) u44 44),(R u36 Z2650 36)⟩,⟨⟨(R u1 Z417 1),Z3959,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u84 Z1214 84),(R u121 Z2093 121),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨(R u79 Z544 79),(R u85 Z1488 85),Z2325,Z3320⟩,⟨(R u79 Z774 79),(R u79 Z1598 79),Z2429,Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u37 Z1915 37),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z466,(R (R Z4061 u56 56) u120 120),Z466,Z466⟩,(R u121 Z1274 121),Z2158,Z3166⟩,⟨(R Z587 u44 44),Z1516,Z2348,Z3372⟩,⟨(R u79 Z805 79),Z1648,Z2484,Z3619⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3895,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u57 Z2924 57)⟩,⟨⟨Z489,Z4122,Z489,Z489⟩,(R (R Z1336 u92 92) u122 122),Z2205,(R Z3210 u122 122)⟩,⟨(R (R Z644 u5 5) u15 15),Z1542,Z2371,Z3446⟩,⟨Z829,Z1755,(R Z2566 u58 58),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z959 u17 17) u20 20),(R (R Z1815 u97 97) u100 100),(R Z2620 u59 59)⟩,⟨⟨(R Z349 u69 69),(R (R Z3936 u56 56) u120 120),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1166 85),Z2046,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z520,Z4167,Z520,Z520⟩,(R Z1391 u92 92),(R u37 Z2285 37),Z3294⟩,⟨Z723,Z1583,(R u79 Z2412 79),Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1031 84),(R u101 Z1889 101),(R u124 (R u84 Z2688 84) 124)⟩,⟨⟨(R u65 Z440 65),Z4039,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1222,(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨Z548,Z1500,Z2333,Z3325⟩,⟨Z788,Z1609,(R Z2457 u44 44),Z3577⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),(R u101 Z1935 101),Z2826⟩,⟨⟨Z472,Z4069,Z472,Z472⟩,Z1288,(R Z2168 u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨(R (R Z591 u28 28) u44 44),Z1520,Z2354,Z3424⟩,⟨(R u79 Z809 79),(R Z1655 u92 92),Z2488,Z3654⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3907,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨⟨Z496,Z4131,Z496,Z496⟩,(R (R Z1340 u92 92) u122 122),Z2219,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u79 Z656 79),Z1546,Z2375,Z3454⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z1760 u97 97) u100 100),Z2583,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z970 84),(R u36 Z1828 36),Z2636⟩,⟨⟨Z401,Z3945,Z401,Z401⟩,(R u85 Z1170 85),(R (R Z2062 u100 100) u120 120),(R u121 Z3039 121)⟩,⟨Z532,(R u21 Z1461 21),(R u37 Z2296 37),(R u124 Z3302 124)⟩,⟨(R u79 Z756 79),(R u79 Z1587 79),(R u79 Z2418 79),Z3546⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u84 Z1039 84) u92 92),Z1905,Z2773⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1239 57),(R (R Z2138 u44 44) u58 58),(R Z3129 u53 53)⟩,⟨(R u79 Z555 79),Z1506,Z2340,Z3331⟩,⟨Z792,(R (R Z1631 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3593⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,(R u21 Z1081 21),(R u101 Z1939 101),Z2850⟩,⟨⟨Z476,(R (R Z4075 u56 56) u120 120),Z476,Z476⟩,Z1305,(R (R Z2191 u44 44) u59 59),Z3193⟩,⟨Z604,Z1532,Z2361,Z3433⟩,⟨(R u79 Z813 79),Z1712,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3661⟩⟩,⟨⟨⟨Z284,(R (R Z3914 u56 56) u120 120),Z284,Z284⟩,(R u21 Z1130 21),(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨⟨Z500,(R (R Z4137 u56 56) u120 120),Z500,Z500⟩,Z1358,Z2250,Z3241⟩,⟨Z684,Z1553,Z2382,Z3488⟩,⟨(R u84 Z922 84),(R u36 Z1771 36),(R Z2591 u122 122),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3778,(R u65 Z62 65),(R u65 Z62 65)⟩,Z982,(R (R u36 Z1839 36) u44 44),Z2643⟩,⟨⟨Z405,Z3952,Z405,Z405⟩,Z1190,(R u57 Z2070 57),(R u124 Z3095 124)⟩,⟨(R u79 Z539 79),(R u85 Z1481 85),(R u101 Z2316 101),(R Z3314 u120 120)⟩,⟨(R u79 Z762 79),Z1592,Z2425,Z3563⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3833,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1046 21),(R u37 Z1910 37),Z2797⟩,⟨⟨Z460,Z4054,Z460,Z460⟩,(R u57 Z1251 57),(R (R Z2143 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨Z562,Z1512,Z2344,Z3339⟩,⟨Z796,Z1636,Z2473,Z3614⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3882,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1086 21),(R u37 Z1959 37),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨Z480,Z4115,Z480,Z480⟩,(R (R Z1312 u28 28) u58 58),Z2198,(R Z3205 u122 122)⟩,⟨(R Z615 u92 92),Z1538,Z2367,Z3439⟩,⟨Z817,(R u36 Z1727 36),Z2560,Z3668⟩⟩,⟨⟨⟨Z290,Z3923,Z290,Z290⟩,(R u21 Z1141 21),Z2011,(R u121 Z2941 121)⟩,⟨⟨Z504,(R (R Z4144 u56 56) u120 120),Z504,Z504⟩,(R (R Z1366 u28 28) u59 59),Z2256,Z3258⟩,⟨Z696,Z1560,Z2388,Z3500⟩,⟨Z926,Z1782,Z2601,Z3739⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
