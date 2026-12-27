import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 57349) (lf 57349)) (node (lf 128105521160357) (lf 16644751446) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744825) (lf 9076843046387410583718)) (node (node (lf 92918464454789) (lf 3408225) (lf 92918464454789) (lf 92918464454789)) (lf 62125695672361) (lf 745539) (lf 110621361574202983892762670)) (node (node (lf 47830836387863) (lf 13423018008) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973036711958) (lf 1728595) (lf 16577650871)) (node (node (lf 1466531) (lf 123156577386536) (lf 1466531) (lf 1466531)) (lf 68723570745373) (lf 16980353181) (lf 141304224686273))) (node (node (node (lf 1409359877) (lf 3408183) (lf 1409359877) (lf 1409359877)) (node (lf 1925295) (lf 16644882534) (lf 1925295) (lf 1925295)) (lf 581699) (lf 136904835899593)) (node (node (lf 1171471) (lf 3506535) (lf 1171471) (lf 1171471)) (lf 97318390276241) (lf 7315497029) (lf 62129856716849)) (node (node (lf 1261021641035644936) (lf 105563585773596) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288719529) (lf 1761367) (lf 17114816699)) (node (node (lf 125905692598437) (lf 12080472116) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971869) (lf 69825364418591) (lf 3293443))) (node (node (node (lf 1105927) (lf 3506497) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 15369543813) (lf 2056427)) (node (node (lf 1543675923) (lf 3391859) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 6375989319) (lf 132507057660081)) (node (node (lf 119857237680274) (lf 1597470) (lf 119857237680274) (lf 119857237680274)) (lf 9150449853405433495704) (lf 16711950489) (lf 1139548160517701820)) (node (node (lf 30239724199943) (lf 117660629778496) (lf 30239724199943) (lf 30239724199943)) (lf 69823350956063) (lf 1859683) (lf 3408153))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 110514274869385) (lf 132507057627309)) (node (node (lf 10182836931262867980292) (lf 3441023) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101716973740197) (lf 53331750412305) (lf 2023635)) (node (node (lf 8117414157133615939724) (lf 1638563) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1548349) (lf 68725987057755) (lf 9445881521099197104318)) (node (node (lf 8486285992611741450374) (lf 2031683) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866551) (lf 1062975421309026468) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1106053) (lf 1106053)) (node (lf 8560118005452542083208) (lf 126458870415456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171361) (lf 136904835916005)) (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 1794253) (lf 140203907735759)) (node (node (lf 47832446984211) (lf 126454038577176) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091751) (lf 1761491) (lf 1153058410315186360)) (node (node (lf 55528357437477) (lf 15771959336) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472891) (lf 53332690034775) (lf 141303956119745))) (node (node (node (lf 2483200005) (lf 3522871) (lf 2483200005) (lf 2483200005)) (node (lf 3288703013) (lf 2031851) (lf 3288703013) (lf 3288703013)) (lf 1630403) (lf 136905372803241)) (node (node (lf 1187857) (lf 3342701) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 15906513101) (lf 1657386792661942320)) (node (node (lf 153933305774088) (lf 123155772080156) (lf 153933305774088) (lf 153933305774088)) (lf 136901614297257) (lf 1540282755446259734) (lf 68726792364093)) (node (node (lf 125906229502117) (lf 105565330604086) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 1144037465621479638) (lf 3449251))) (node (node (node (lf 4764803079) (lf 3227973) (lf 4764803079) (lf 4764803079)) (lf 3288719399) (lf 47834057990151) (lf 62129722662957)) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (lf 12282388627) (lf 14027448519) (lf 9445818464107209818288)) (node (node (lf 51129237069845) (lf 15301640222) (lf 51129237069845) (lf 51129237069845)) (lf 4094124059) (lf 6376104027) (lf 1720444884832075870)) (node (node (lf 88859811084653856798556166) (lf 15772155968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 34638307647519) (lf 1876069) (lf 3522841))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 128106595147913) (lf 8855504637150434525356)) (node (node (lf 10537345173) (lf 92368640737296) (lf 10537345173) (lf 10537345173)) (lf 103916265447589) (lf 12396644407632502292496) (lf 2056371)) (node (node (lf 10551960982613777399830) (lf 1925283) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 33539064504349) (lf 68725987057693) (lf 141304359002353)) (node (node (lf 26940786663433) (lf 14362935382) (lf 26940786663433) (lf 26940786663433)) (lf 1144019321196298414) (lf 1612349146651181126) (lf 3211559)))) (node (node (node (node (lf 1204359) (lf 3326257) (lf 1204359) (lf 1204359)) (node (lf 483373) (lf 138553498501216) (lf 483373) (lf 483373)) (lf 141300197695649) (lf 132506789404873)) (node (node (lf 86321394720901) (lf 3424613) (lf 86321394720901) (lf 86321394720901)) (lf 91880723694654925561987088) (lf 1925327) (lf 140203773452463)) (node (node (lf 100615582834823) (lf 16644243480) (lf 100615582834823) (lf 100615582834823)) (lf 9076653869361651925158) (lf 1810643) (lf 8389615675)) (node (node (lf 29140078338053) (lf 139649252048936) (lf 29140078338053) (lf 29140078338053)) (lf 106115557138605) (lf 69825498701911) (lf 9482770504547611443392))) (node (node (node (lf 10000343173) (lf 3244351) (lf 10000343173) (lf 10000343173)) (node (lf 7315365933) (lf 138554572243056) (lf 7315365933) (lf 7315365933)) (lf 1459208065340948484) (lf 9150666052578913616040)) (node (node (lf 97317584773257) (lf 3342703) (lf 97317584773257) (lf 97317584773257)) (lf 8855301943827497320616) (lf 15906611405) (lf 132507192107217)) (node (node (lf 1269787) (lf 131951865233436) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 1761481) (lf 14020088513050138345532)) (node (node (lf 8412490009117514285188) (lf 125356540198966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244535) (lf 1585320401457348688) (lf 3178761))) (node (node (node (lf 4764917767) (lf 3260743) (lf 4764917767) (lf 4764917767)) (lf 3154436111) (lf 113812943986823) (lf 68726792429613)) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 14966972615) (lf 1007699)) (node (node (lf 51131384569869) (lf 16912449566) (lf 51131384569869) (lf 51131384569869)) (lf 12685107379) (lf 8255135771) (lf 14093884496544365527102)) (node (node (lf 127005338443943) (lf 139650862661696) (lf 127005338443943) (lf 127005338443943)) (lf 96111964126363120197550110) (lf 13134568224772871192612) (lf 3490077))) (node (node (node (lf 22541666164741) (lf 3490135) (lf 22541666164741) (lf 22541666164741)) (lf 1450033) (lf 14027399305) (lf 69826572574823)) (node (node (lf 10537312389) (lf 85772107743256) (lf 10537312389) (lf 10537312389)) (lf 846777897163571364) (lf 132505178595473) (lf 1126035161941164210)) (node (node (lf 106113677893777) (lf 17046986878) (lf 106113677893777) (lf 106113677893777)) (lf 35738221977629) (lf 14832853149) (lf 141304358969569)) (node (node (lf 1333088032240467976) (lf 1638507) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1441187619047702576) (lf 131407277777095) (lf 3375401)))) (node (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 1433773) (lf 131956697071716) (lf 1433773) (lf 1433773)) (lf 9445602264933595480224) (lf 128108608430249)) (node (node (lf 112711552966797) (lf 3359079) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783057) (lf 5436448837) (lf 9372022478413690945710)) (node (node (lf 963870386017198226) (lf 10940022812) (lf 963870386017198226) (lf 963870386017198226)) (lf 9076653868811560468630) (lf 1810629) (lf 17114833147)) (node (node (lf 88255274378863047984037892) (lf 13423247412) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472877) (lf 69825498701855) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 11879686285) (lf 139654889193596) (lf 11879686285) (lf 11879686285)) (lf 13490495621) (lf 1007723)) (node (node (lf 7674638256168252850316) (lf 3457393) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 1695823) (lf 141303419347177)) (node (node (lf 10404224882845128286226) (lf 11274616862) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614182553) (lf 2040009) (lf 139104127525053)) (node (node (lf 56628003282983) (lf 16644489270) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211743) (lf 193520556818512) (lf 3457297))) (node (node (node (lf 13355786375) (lf 3195211) (lf 13355786375) (lf 13355786375)) (lf 7449468943) (lf 127008023044231) (lf 132507057823949)) (node (node (lf 15944596496389) (lf 3539325) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136125460) (lf 14966972559) (lf 679987)) (node (node (lf 103914386137229) (lf 12215148598) (lf 103914386137229) (lf 103914386137229)) (lf 16845889723) (lf 14832853147) (lf 140204578824383)) (node (node (lf 100617059360903) (lf 15033172035) (lf 100617059360903) (lf 100617059360903)) (lf 140200686117051) (lf 130307497435301) (lf 3440927))) (node (node (node (lf 110510650499207) (lf 3277149) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622097) (lf 630851) (lf 69826572574767)) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 132506252353737) (lf 16712130743)) (node (node (lf 303139) (lf 11274838056) (lf 303139) (lf 303139)) (lf 68723839311901) (lf 15101304989) (lf 141304224751857)) (node (node (lf 101716705222823) (lf 16913072252) (lf 101716705222823) (lf 101716705222823)) (lf 175926223011888) (lf 131407143297191) (lf 3506473))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (node (lf 6789194545579406164104) (lf 138552827412566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 9076870068535266164902)) (node (node (lf 110510650499205) (lf 3440993) (lf 110510650499205) (lf 110510650499205)) (lf 35737416605713) (lf 12175328519692063703106) (lf 140203907735783)) (node (node (lf 30238247673863) (lf 117657945423896) (lf 30238247673863) (lf 30238247673863)) (lf 1396146124410372118) (lf 6107619411) (lf 17249018089)) (node (node (lf 1859747) (lf 125355600674856) (lf 1859747) (lf 1859747)) (lf 95509714830349899919622172) (lf 139103053652125) (lf 141304224555201))) (node (node (node (lf 2483101701) (lf 3424567) (lf 2483101701) (lf 2483101701)) (node (lf 1532067) (lf 139653412798566) (lf 1532067) (lf 1532067)) (lf 680003) (lf 136904835899561)) (node (node (lf 9961593105863934074886) (lf 3539303) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132503030833321) (lf 7315628109) (lf 62129722499121)) (node (node (lf 153933305790484) (lf 13087506460) (lf 153933305790484) (lf 153933305790484)) (lf 106115288719513) (lf 1540282755446358086) (lf 16846119099)) (node (node (lf 99517145063557) (lf 131953475846196) (lf 99517145063557) (lf 99517145063557)) (lf 139100905906333) (lf 140202833862875) (lf 3326211))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (lf 15906349229) (lf 8412634141899923931268) (lf 1941613)) (node (node (lf 1812111379) (lf 3539315) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 7449731143) (lf 9445818464107210014928)) (node (node (lf 119859250946194) (lf 1638430) (lf 119859250946194) (lf 119859250946194)) (lf 9150449853405299277976) (lf 16711753881) (lf 1153060608667254972)) (node (node (lf 56628540203047) (lf 123158187999296) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148511) (lf 6913040483) (lf 3424537))) (node (node (node (lf 13355901063) (lf 3178833) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 14027399367) (lf 139104127590605)) (node (node (lf 99516339626131) (lf 3473791) (lf 99516339626131) (lf 99516339626131)) (lf 101716973740181) (lf 62128917192781) (lf 2023603)) (node (node (lf 8117414155484147122316) (lf 15033720928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738222026805) (lf 53332555816989) (lf 9445881518900173848766)) (node (node (lf 8486322024707295297670) (lf 2031811) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833775) (lf 1062977070777794724) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123400) (lf 15033262176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 128108608659657)) (node (node (lf 6198790635083801870468) (lf 3539297) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62126769446953) (lf 1925325) (lf 140203907735727)) (node (node (lf 47832447049751) (lf 10201423896) (lf 47832447049751) (lf 47832447049751)) (lf 101717107859607) (lf 1794259) (lf 2056315)) (node (node (lf 29139809902597) (lf 131952670539816) (lf 29139809902597) (lf 29139809902597)) (lf 103916399665309) (lf 69825498701915) (lf 9482770506747171700960))) (node (node (node (lf 4630683653) (lf 3178813) (lf 4630683653) (lf 4630683653)) (node (lf 4094042157) (lf 16912449643) (lf 4094042157) (lf 4094042157)) (lf 1728707) (lf 132506789159081)) (node (node (lf 44533509398537) (lf 3211631) (lf 44533509398537) (lf 44533509398537)) (lf 106114751733905) (lf 14832738501) (lf 1657386792527724592)) (node (node (lf 10268893333) (lf 125354795368476) (lf 10268893333) (lf 10268893333)) (lf 136901614297241) (lf 14967038151) (lf 1711436586065690716)) (node (node (lf 125905692565637) (lf 13087719478) (lf 125905692565637) (lf 125905692565637)) (lf 9298010295745849426076) (lf 1144037465621446862) (lf 3514795))) (node (node (node (lf 1543626759) (lf 3293509) (lf 1543626759) (lf 1543626759)) (lf 4228259887) (lf 56630687883271) (lf 68727060930637)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 14966989007) (lf 9445818464106941382832)) (node (node (lf 33537050976269) (lf 15435874334) (lf 33537050976269) (lf 33537050976269)) (lf 4228341787) (lf 6241869907) (lf 1720444884832075838)) (node (node (lf 88859811120685952352403462) (lf 131954281152576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672815) (lf 1603340847750594628) (lf 3195163))) (node (node (node (lf 13745036271623) (lf 3408215) (lf 13745036271623) (lf 13745036271623)) (lf 16040583343) (lf 14027399365) (lf 9298240007368015970476)) (node (node (lf 99516071190661) (lf 13422952464) (lf 99516071190661) (lf 99516071190661)) (lf 103916265447573) (lf 12396716465226540220432) (lf 1859795)) (node (node (lf 10551960982613777399822) (lf 2031651) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 68723570860085) (lf 12839492374438441861196) (lf 141304359002337)) (node (node (lf 26940786647049) (lf 15034024032) (lf 26940786647049) (lf 26940786647049)) (lf 1581121) (lf 1612349146651181094) (lf 3227943)))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 1335431) (lf 1335431)) (node (lf 876589) (lf 139653010145376) (lf 876589) (lf 876589)) (lf 7121298999747529801888) (lf 132506789404841)) (node (node (lf 95117487743109) (lf 3457381) (lf 95117487743109) (lf 95117487743109)) (lf 91882494582086001678942224) (lf 1794243) (lf 131407143362735)) (node (node (lf 118209782145171) (lf 138548666662936) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651925142) (lf 1728709) (lf 8523833435)) (node (node (lf 55528894341157) (lf 100067638165556) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 53332690001951) (lf 9482761497348356702400))) (node (node (node (lf 11074084997) (lf 3277119) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307602444) (lf 139654083887216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 13758963909) (lf 893035)) (node (node (lf 6493974569610265067656) (lf 3375473) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320592) (lf 14832738445) (lf 132507192107185)) (node (node (lf 17044376608787) (lf 16644276252) (lf 17044376608787) (lf 17044376608787)) (lf 136901614280873) (lf 2040023) (lf 1711436585126035516)) (node (node (lf 8412526040113556504708) (lf 126456051843126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244511) (lf 1585320401457348688) (lf 3211529))) (node (node (node (lf 4765048839) (lf 3293511) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 127007083520135) (lf 110016824881924623630434348)) (node (node (lf 15944596496403) (lf 3441021) (lf 15944596496403) (lf 15944596496403)) (lf 29140480991253) (lf 16040714439) (lf 1007667)) (node (node (lf 10478164998020038606868) (lf 17046683678) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12685107355) (lf 104576584825608357357961242) (lf 141304358887647)) (node (node (lf 100616656707719) (lf 1638467) (lf 100616656707719) (lf 100616656707719)) (lf 96114251527134608856825886) (lf 1603340847750348836) (lf 3522845))) (node (node (node (lf 22541666230281) (lf 3539287) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622121) (lf 15638012041) (lf 62129856897103)) (node (node (lf 12147990677) (lf 10200793112) (lf 12147990677) (lf 12147990677)) (lf 846777897163571348) (lf 132505178579145) (lf 17114800375)) (node (node (lf 123708011454621) (lf 98967321215016) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311925) (lf 139103053766813) (lf 141304358969537)) (node (node (lf 1333091880732508168) (lf 1925320) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 175926223028284) (lf 131407277777063) (lf 3408169)))) (node (node (node (node (lf 873787397950718084) (lf 3506485) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1532077) (lf 16644866148) (lf 1532077) (lf 1532077)) (lf 9445602264933327044768) (lf 136905372803301)) (node (node (lf 918828891648401540) (lf 3408231) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607919) (lf 6241787981) (lf 1974385)) (node (node (lf 963870386017198214) (lf 92369446043676) (lf 963870386017198214) (lf 963870386017198214)) (lf 106115288719541) (lf 1810581) (lf 16980599003)) (node (node (lf 88255274414894044026257412) (lf 117659824472116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472861) (lf 69825364451415) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 125907571875973) (lf 1941739)) (node (node (lf 7674638256168252850312) (lf 3482023) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 5436465223) (lf 132507057856721)) (node (node (lf 10404369013426366930962) (lf 12080021534) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 7084382990303170461848) (lf 1646745) (lf 1153060609606910172)) (node (node (lf 30239321546759) (lf 138550679928886) (lf 30239321546759) (lf 30239321546759)) (lf 69823350956087) (lf 193520556802128) (lf 3522833))) (node (node (node (lf 10134610055) (lf 3244363) (lf 10134610055) (lf 10134610055)) (lf 91277957943850287122137102) (lf 7896134315035445444742) (lf 132507057823917)) (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (lf 1387137825643986964) (lf 16040714383) (lf 1666398938913718322)) (node (node (lf 6936696433977169445004) (lf 12886237248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12550824091) (lf 14967070875) (lf 9445881521099734106334)) (node (node (lf 127005875364007) (lf 15301640259) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372719) (lf 1062977070778040516) (lf 3490079))) (node (node (node (lf 92919001325703) (lf 3293533) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446959) (lf 745549) (lf 69826438291535)) (node (node (lf 30238247673875) (lf 100065759117336) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 132505178546321) (lf 17114783975)) (node (node (lf 319523) (lf 13087604776) (lf 319523) (lf 319523)) (lf 33538661785629) (lf 139103322218653) (lf 141304224751841)) (node (node (lf 128104984289447) (lf 17047289982) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421857) (lf 9076870068535266394310) (lf 3522857))))) (node (node (node (node (node (lf 155655) (lf 3309867) (lf 155655) (lf 155655)) (node (lf 8560118009301034123428) (lf 139652339056726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744801) (lf 9076870067985174806694)) (node (node (lf 92919001325701) (lf 3473761) (lf 92919001325701) (lf 92919001325701)) (lf 62126769446957) (lf 1695949) (lf 132507192058063)) (node (node (lf 47830433718279) (lf 123155503644696) (lf 47830433718279) (lf 47830433718279)) (lf 1396149973036613654) (lf 5839151123) (lf 17249018041)) (node (node (lf 1351717) (lf 126455112319016) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 9298167940976811278492) (lf 141303956250849))) (node (node (node (lf 4630585349) (lf 3473719) (lf 4630585349) (lf 4630585349)) (node (lf 1053944579064430754) (lf 16107044971) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 811075) (lf 128108474212521)) (node (node (lf 113811198713999) (lf 3178861) (lf 113811198713999) (lf 113811198713999)) (lf 106114751766673) (lf 14027432133) (lf 1657386792662171728)) (node (node (lf 1261021641035644936) (lf 13423050780) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136902151184567) (lf 1540282755446358038) (lf 9372081034554964132026)) (node (node (lf 125906229469349) (lf 16644472884) (lf 125906229469349) (lf 125906229469349)) (lf 7084401006900703232156) (lf 140202833862863) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 1630279) (lf 68727060930661)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 5302181903) (lf 9445818464107210014896)) (node (node (lf 1286173) (lf 14362001438) (lf 1286173) (lf 1286173)) (lf 4228358203) (lf 1117015867253129368) (lf 2089087)) (node (node (lf 56628540137479) (lf 126456722931776) (lf 56628540137479) (lf 56628540137479)) (lf 69823216705591) (lf 15504023779) (lf 3473689))) (node (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (lf 11745419407) (lf 15638012103) (lf 139104127590573)) (node (node (lf 10537312403) (lf 3506559) (lf 10537312403) (lf 10537312403)) (lf 103915996995749) (lf 53331750395921) (lf 2056419)) (node (node (lf 8117414157133615890572) (lf 15302156388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738222026781) (lf 68725987057741) (lf 9408965512754617893054)) (node (node (lf 1384489) (lf 16912449603) (lf 1384489) (lf 1384489)) (lf 864796144299327662) (lf 1892455) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034107016) (lf 131956428636256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115288670369) (lf 128108608659625)) (node (node (lf 7379382255801213173892) (lf 3375461) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695639569) (lf 1695939) (lf 132507191861423)) (node (node (lf 47832446984199) (lf 15771828248) (lf 47832446984199) (lf 47832446984199)) (lf 105015642742935) (lf 1728659) (lf 8523849851)) (node (node (lf 55528894308389) (lf 16644374568) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 53332690034719) (lf 9482770506747171569856))) (node (node (node (lf 4630814725) (lf 3277117) (lf 4630814725) (lf 4630814725)) (node (lf 7315267629) (lf 17046683755) (lf 7315267629) (lf 7315267629)) (lf 1859779) (lf 9150666052579048063144)) (node (node (lf 10035389090457605734408) (lf 3285391) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 132504104607913) (lf 15906480325) (lf 132507192107241)) (node (node (lf 10805780631) (lf 126454307012636) (lf 10805780631) (lf 10805780631)) (lf 106115288703145) (lf 14430036119) (lf 1711436586065690684)) (node (node (lf 125906229436549) (lf 13423263798) (lf 125906229436549) (lf 125906229436549)) (lf 9298023808193998979228) (lf 1843297) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3342661) (lf 4764852231) (lf 4764852231)) (lf 7449485359) (lf 12027736546106338197510) (lf 68727060930605)) (node (node (lf 14161207443) (lf 3375485) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 16040730831) (lf 9445818463007429755056)) (node (node (lf 51129237020685) (lf 16107044894) (lf 51129237020685) (lf 51129237020685)) (lf 8254873627) (lf 8255152219) (lf 1720444884831944766)) (node (node (lf 100617059377319) (lf 16644571200) (lf 100617059377319) (lf 100617059377319)) (lf 69823216672799) (lf 1603340847750594596) (lf 3277083))) (node (node (node (lf 22541666164743) (lf 3424599) (lf 22541666164743) (lf 22541666164743)) (lf 16040452239) (lf 15638012101) (lf 9298226494919463764140)) (node (node (lf 12147957909) (lf 131951059927056) (lf 12147957909) (lf 12147957909)) (lf 101716973625493) (lf 132505178595529) (lf 1859763)) (node (node (lf 10551960982613777367054) (lf 2031779) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 68723570860061) (lf 12839492372788972978204) (lf 141304359002305)) (node (node (lf 10920688686960707141640) (lf 15302459492) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 35738356260913) (lf 1612345298024710182) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 876591) (lf 126459138850916) (lf 876591) (lf 876591)) (lf 9445602264933595545776) (lf 136904835915977)) (node (node (lf 95118293082253) (lf 3506533) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 1053962173398220994) (lf 8855513644349823500462)) (node (node (lf 118209782145159) (lf 139648178307096) (lf 118209782145159) (lf 118209782145159)) (lf 9076626847213796245654) (lf 1728661) (lf 8523833403)) (node (node (lf 55528894275589) (lf 105565196386356) (lf 55528894275589) (lf 55528894275589)) (lf 139101174472885) (lf 69825498701903) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3309887) (lf 13221568645) (lf 13221568645)) (node (lf 11879686309) (lf 16913465468) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 909419)) (node (node (lf 7674566190327676371080) (lf 3408241) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 15906480269) (lf 141303419363537)) (node (node (lf 32437673631771) (lf 139648446742556) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280857) (lf 1843401) (lf 141304224653501)) (node (node (lf 1368103) (lf 15772074038) (lf 1368103) (lf 1368103)) (lf 69823350956091) (lf 193520556818524) (lf 3326221))) (node (node (node (lf 10134560903) (lf 3342663) (lf 10134560903) (lf 10134560903)) (lf 4228243471) (lf 127008023109831) (lf 110016824868412175078228012)) (node (node (lf 29138736029715) (lf 3473789) (lf 29138736029715) (lf 29138736029715)) (lf 33538661720085) (lf 13893165199) (lf 811091)) (node (node (lf 10478164998020038557708) (lf 11275624488) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 16845873339) (lf 14967087323) (lf 141304358887615)) (node (node (lf 127005875314855) (lf 1638595) (lf 127005875314855) (lf 127005875314855)) (lf 96114251522628260181950494) (lf 130307497681061) (lf 3359007))) (node (node (node (lf 9740061023700435124228) (lf 3359067) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 26941189333009) (lf 8560226109437932765320) (lf 62129856897071)) (node (node (lf 12147925125) (lf 10939990040) (lf 12147925125) (lf 12147925125)) (lf 828761849185206420) (lf 114912724066449) (lf 16712130791)) (node (node (lf 1008894837687255184) (lf 100066832859176) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 35738221912093) (lf 15101305037) (lf 141304358904001)) (node (node (lf 1333091880732491784) (lf 16107765872) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1441187619047702576) (lf 128108608413863) (lf 3424553)))) (node (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 1925293) (lf 139653278580836) (lf 1925293) (lf 1925293)) (lf 9445602263833815416992) (lf 132506789388489)) (node (node (lf 918828892453732493) (lf 3424615) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030849681) (lf 7315529805) (lf 62129856946257)) (node (node (lf 1253401) (lf 98966515908636) (lf 1253401) (lf 1253401)) (lf 101717107974313) (lf 1613973) (lf 16980598971)) (node (node (lf 99517413531813) (lf 123157382692916) (lf 99517413531813) (lf 99517413531813)) (lf 103915996946589) (lf 52232909938719) (lf 3252619))) (node (node (node (lf 13221798021) (lf 3440961) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 15369609413) (lf 1958123)) (node (node (lf 7674638256168252833928) (lf 3539313) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 7449747535) (lf 141303419347153)) (node (node (lf 10404369013426501148690) (lf 12214255646) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9150449853405433594008) (lf 2039961) (lf 1153060609606910140)) (node (node (lf 56628540153895) (lf 139650191573046) (lf 56628540153895) (lf 56628540153895)) (lf 35738356146207) (lf 15101206689) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3260747) (lf 11208351879) (lf 11208351879)) (lf 11879702695) (lf 8486466157489704943750) (lf 139104396091597)) (node (node (lf 29138736029701) (lf 3383707) (lf 29138736029701) (lf 29138736029701)) (lf 11363464594523139899412) (lf 1712209) (lf 2056439)) (node (node (lf 8117288054694580748428) (lf 1597603) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16845856923) (lf 16846119067) (lf 9445881521099734106302)) (node (node (lf 127005875298439) (lf 15436636262) (lf 127005875298439) (lf 127005875298439)) (lf 140200686117047) (lf 1062977070778040484) (lf 3522847))) (node (node (node (lf 110512261111943) (lf 3318163) (lf 110512261111943) (lf 110512261111943)) (lf 62125695688721) (lf 647235) (lf 69826438291503)) (node (node (lf 47830433718291) (lf 105563317338136) (lf 47830433718291) (lf 47830433718291)) (lf 34638307581975) (lf 8855446076609906966728) (lf 17114783927)) (node (node (lf 1351843) (lf 13423149096) (lf 1351843) (lf 1351843)) (lf 68723570810925) (lf 16980353229) (lf 141304224751809)) (node (node (lf 101716705222821) (lf 123159664394326) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389105) (lf 9076870068535266394278) (lf 3162411))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3326251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560081976655523119240) (lf 125359358771296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171377) (lf 132506789404901)) (node (node (lf 110512261111941) (lf 3490145) (lf 110512261111941) (lf 110512261111941)) (lf 62125695672337) (lf 1679555) (lf 132507192058031)) (node (node (lf 47832447000599) (lf 125354526933016) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957927) (lf 6107586579) (lf 16712016057)) (node (node (lf 29140078370853) (lf 11275165736) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187741) (lf 1826911) (lf 141303956250817))) (node (node (node (lf 2483134469) (lf 3506487) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 2031723) (lf 1417261) (lf 1417261)) (lf 1614019) (lf 136905372803273)) (node (node (lf 113261375774854) (lf 3309933) (lf 113261375774854) (lf 113261375774854)) (lf 132504104607917) (lf 14832771277) (lf 1657386792662171696)) (node (node (lf 153933305790472) (lf 117658213859356) (lf 153933305790472) (lf 153933305790472)) (lf 101717107875993) (lf 1540278906820018198) (lf 2072701)) (node (node (lf 125905424130181) (lf 139650057355316) (lf 125905424130181) (lf 125905424130181)) (lf 9298023808194401697948) (lf 1008928926708973774) (lf 3416479))) (node (node (node (lf 2617319431) (lf 3178821) (lf 2617319431) (lf 2617319431)) (lf 1433647) (lf 56630687948871) (lf 62129722662989)) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (lf 12550856883) (lf 7449862223) (lf 8892402629997261095088)) (node (node (lf 33537051025429) (lf 15033171998) (lf 33537051025429) (lf 33537051025429)) (lf 4094124083) (lf 1794139) (lf 69826438225983)) (node (node (lf 88858040197222780681601030) (lf 12885778496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705567) (lf 8634112179769926238370) (lf 3490073))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452263) (lf 13490512009) (lf 130307497500845)) (node (node (lf 12147925139) (lf 3539327) (lf 12147925139) (lf 12147925139)) (lf 99517816152213) (lf 62128917192721) (lf 2056403)) (node (node (lf 10551960965571011592206) (lf 15436374118) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 68723839311931) (lf 53332555702301) (lf 141304359002361)) (node (node (lf 22542605918217) (lf 16913031292) (lf 22542605918217) (lf 22542605918217)) (lf 1144019871287689390) (lf 61029808136231) (lf 3326245)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 385069) (lf 16644833376) (lf 385069) (lf 385069)) (lf 141300197695665) (lf 136905372803303)) (node (node (lf 9887797112474236461060) (lf 3391845) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62126769446929) (lf 1794255) (lf 140203773452495)) (node (node (lf 100615582834835) (lf 131951596797976) (lf 100615582834835) (lf 100615582834835)) (lf 7010591510958326464662) (lf 14698569875) (lf 8389615707)) (node (node (lf 55528088969221) (lf 138549740404776) (lf 55528088969221) (lf 55528088969221)) (lf 139100906021021) (lf 53332690001999) (lf 9482770506746634698944))) (node (node (node (lf 9463472261) (lf 3211583) (lf 9463472261) (lf 9463472261)) (node (lf 4094009381) (lf 16644964464) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 8855486620552901755048)) (node (node (lf 97316510998665) (lf 3309935) (lf 97316510998665) (lf 97316510998665)) (lf 132504104607889) (lf 13758931085) (lf 141303419363565)) (node (node (lf 10268893321) (lf 10469859356) (lf 10268893321) (lf 10268893321)) (lf 136902151184565) (lf 122609976533143) (lf 1711436586065559612)) (node (node (lf 6641602578041397330052) (lf 123157516910646) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1564735) (lf 53332690051153) (lf 3383707))) (node (node (node (lf 2617434119) (lf 3227975) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 127007486189767) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661834789) (lf 14027448463) (lf 1007715)) (node (node (lf 51131384569877) (lf 2031646) (lf 51131384569877) (lf 51131384569877)) (lf 12819341499) (lf 6241869851) (lf 1720444884026638398)) (node (node (lf 96218610196615) (lf 138551351017536) (lf 96218610196615) (lf 96218610196615)) (lf 69823216607263) (lf 1603336999258325028) (lf 3391773))) (node (node (node (lf 13745036271621) (lf 3473751) (lf 13745036271621) (lf 13745036271621)) (lf 8781505959783715618958) (lf 13490495625) (lf 1957999)) (node (node (lf 99516339626117) (lf 16644177936) (lf 99516339626117) (lf 99516339626117)) (lf 103915996881045) (lf 114912858284177) (lf 1728691)) (node (node (lf 88521223381137) (lf 16912769148) (lf 88521223381137) (lf 88521223381137)) (lf 35738221977645) (lf 16980353243) (lf 141304358969585)) (node (node (lf 1333091880732508196) (lf 15436677222) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1441187619047702576) (lf 13208364209366475784230) (lf 3326247)))) (node (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 10994736881380318609442) (lf 15301697636) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 9445602264933595545760) (lf 136904835915945)) (node (node (lf 112710479126669) (lf 3539301) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 1679437) (lf 9372026984762365821102)) (node (node (lf 963853893275631750) (lf 10469228572) (lf 963853893275631750) (lf 963853893275631750)) (lf 9076653869361651826838) (lf 14161584277) (lf 8255135803)) (node (node (lf 88253503491431971867082756) (lf 12080144436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557073053) (lf 53332689936415) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 12685025453) (lf 17047683198) (lf 12685025453) (lf 12685025453)) (lf 15369576645) (lf 876643)) (node (node (lf 7674638247921714299016) (lf 3441009) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 8707854109071898083468) (lf 141303419363505)) (node (node (lf 50029859676187) (lf 1335326) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184553) (lf 2040033) (lf 141304224522429)) (node (node (lf 30239724216359) (lf 131953610063926) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211759) (lf 1585320401457348688) (lf 3211535))) (node (node (node (lf 11208302727) (lf 3162443) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 127007486173319) (lf 139104396091621)) (node (node (lf 29139004465171) (lf 3506557) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136125476) (lf 16040845519) (lf 811059)) (node (node (lf 103914654638229) (lf 12080930868) (lf 103914654638229) (lf 103914654638229)) (lf 12819325107) (lf 16846135515) (lf 141304358756543)) (node (node (lf 127004935774343) (lf 14362001475) (lf 127004935774343) (lf 127004935774343)) (lf 106115691405495) (lf 130307766132901) (lf 3408159))) (node (node (node (lf 92918464454791) (lf 3178845) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688745) (lf 647245) (lf 69826572574799)) (node (node (lf 6641530511650192507012) (lf 92369177608216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846776247694688404) (lf 132505178579089) (lf 16712130775)) (node (node (lf 1008911880453062808) (lf 105564391079976) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 68723839311917) (lf 16980386013) (lf 141304358772929)) (node (node (lf 101716168335525) (lf 2031816) (lf 101716168335525) (lf 101716168335525)) (lf 175926223028272) (lf 127008828350631) (lf 3457321)))) (node (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 1532079) (lf 15435915366) (lf 1532079) (lf 1532079)) (lf 565315) (lf 132506789388457)) (node (node (lf 918828892453707908) (lf 3457383) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766697) (lf 6241755205) (lf 62129856946225)) (node (node (lf 1261021641035644936) (lf 100066027552796) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614297269) (lf 120960373522580) (lf 17114816731)) (node (node (lf 95119098552453) (lf 125356405981236) (lf 95119098552453) (lf 95119098552453)) (lf 139100905971885) (lf 69825364418639) (lf 3260675))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185293) (lf 125907840311429) (lf 1925347)) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 5436465167) (lf 141303419347121)) (node (node (lf 120409073885339) (lf 12885426206) (lf 120409073885339) (lf 120409073885339)) (lf 9150418326558640242840) (lf 16711950537) (lf 1153060609606779068)) (node (node (lf 56627600613383) (lf 13423345728) (lf 56627600613383) (lf 56627600613383)) (lf 69823350956079) (lf 17248821409) (lf 3375385))) (node (node (node (lf 13355835527) (lf 3293515) (lf 13355835527) (lf 13355835527)) (lf 12819243183) (lf 13490512069) (lf 139104396091565)) (node (node (lf 29139004465157) (lf 3408255) (lf 29139004465157) (lf 29139004465157)) (lf 1387141674136010772) (lf 62128917192783) (lf 2023651)) (node (node (lf 8117414157133615939732) (lf 1638435) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9224227824150620029082) (lf 1810525) (lf 9445881521099733975230)) (node (node (lf 6715398561535624495238) (lf 16107044931) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117039) (lf 1044961022799544484) (lf 3178789))) (node (node (node (lf 84122371432581) (lf 3375457) (lf 84122371432581) (lf 84122371432581)) (lf 35737416605737) (lf 745551) (lf 110620845065368920025317422)) (node (node (lf 30238650343447) (lf 13087473688) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973036711974) (lf 8265082710607389065360) (lf 16577781943)) (node (node (lf 1368227) (lf 117659019165736) (lf 1368227) (lf 1368227)) (lf 68723570810909) (lf 14832738461) (lf 141304224686305)) (node (node (lf 101716168319113) (lf 15772336214) (lf 101716168319113) (lf 101716168319113)) (lf 106115691389089) (lf 8781695141208057757862) (lf 3195179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x148a51dc3b907e5 0x24ca51ec4470b1e 0xd841b887410b02 0xc3c3718316947f) (w 0xc5e4638882861f 0xb0418948838f86 0x3bc0d182f89483 0x290e386874c81df)) (q (w 0x8fc0ad4a45879a 0xf7c1124a47847a 0x1b443a643d987b2 0x223e468888e9493) (w 0x21a42944a4b916a 0x49c526c7bf0f5e 0x26a528c593149f 0x164c2944a53895e))) (q (q (w 0x295e46e886894ab 0x1efc52cc8dd103d 0xadc091830114b7 0x297e2cc8a4494bb) (w 0x2204530c8d1119d 0x16d4532c72b14c7 0x29a6327856514cf 0x29ae0368071000d)) (q (w 0x85c1e581b705fd 0x1e743ef88010332 0x1c3ca879b0f2e 0x1b8c37685fc94db) (w 0x29c6338874a94df 0x5740b283530285 0x149452b87be82bb 0x1d34369830086a7)))) (q (q (q (w 0x1eac470882714e7 0x29d643688710f52 0xc0253bc6d90a49 0x1cea53cc10b056e) (w 0x237446d4a7b8e32 0x1d3453fc8cd14fb 0x2a0638685a10e5e 0x7fe17b81ff05e5)) (q (w 0x1a943958a611169 0x2a1606d82d89507 0x2952543c6d906e2 0x1d9c53d4a558202) (w 0x1df43bd89c29513 0x28443c489ce9517 0x1b7439d47899516 0x2a362e185e89517))) (q (q (w 0x2694547c5391331 0x2a4e29c89be9523 0x14ec4fb4a95939a 0x240254cc53d152f) (w 0x2a764888a9b8a72 0x23443e74a9f9532 0x1db439f47cf9102 0x234441d4aa18e32)) (q (w 0x1dcc3b389ce9547 0x28e43be89d0939f 0x232c42c49cf939e 0x28e638c873e93a3) (w 0x21fa552c3951541 0x2aa646d8aa791ba 0x22fc36d4aab8b72 0xcd44c648bf8f5e))))) (q (q (q (q (w 0x231c40b43318662 0x28dc3b689cc866b 0x21ba40bc9cf146a 0x204a4e7c89f1176) (w 0x2a9c4344aad94b2 0x204a557c523154f 0x22244434ab18f5e 0x16e455ac8411567)) (q (w 0x2ae65518814956f 0xd362a8834d0279 0xb6a2a8c8810b6d 0x1d2255dc7a7102a) (w 0xce44d24abd8da2 0x1cf2198c33112e6 0xeec3a64abf8e32 0x2b0e46e88389583))) (q (q (w 0x1f2a562c76b1471 0x296441c47cb9196 0x20f419a82de958f 0x6741124ac987de) (w 0x2476076891c9597 0x892566c6e305e5 0x94417f4acf853e 0x207c17f425584aa)) (q (w 0x157c321874095a3 0xae43a483d495a7 0x23744594ad58da6 0x2b6632b874295af) (w 0x16e23e8c7ab0fa1 0x21f442f4adb90fe 0x2b7610b8483100a 0x18f456fc68b0449)))) (q (q (q (w 0x2b8e16282f295c3 0x39c00d4ae581ce 0x2ba61ca873e95cf 0x201e10b87a5100d) (w 0x148a575c6fd0625 0x1b5c2e74aed9492 0x2bc61d0873e95df 0x2472579c71d0449)) (q (w 0x8d4112491d81d2 0x2bde468881495eb 0x278e4b689e30035 0x2be62c1865d0e85) (w 0x180a57dc8891035 0xc3a57ec1d50dfe 0xf841124aff839a 0x2b0e56188da87c3))) (q (q (w 0x2ae41fc4b0187ee 0x1bcc3b387089607 0x2c1e1998708960b 0x822584c2ad0419) (w 0x1d0a585c17d02fe 0x237444c4b0d8c86 0x2c46389874c961f 0x2c4e37086ef0629)) (q (w 0x85a58ac6fd0629 0x2b5c46d4805900a 0x83258bc6a915af 0x149258cc29f033a) (w 0x250400d4b1b9492 0x15a40aa4941926e 0x2c7e3808314963b 0x2c8622a844f13d1)))))) (q (q (q (q (q (w 0xc0a591cac707e5 0x234a592c7af103e 0x1cbc16c8335866a 0x2c9e06d856906fe) (w 0x2b9a594c8c711a5 0x2c0c16f4ae781ea 0x1cba595c18d0516 0x29fc3964b2d8ad2)) (q (w 0x2cc633686c6965f 0xfcc551caa3119d 0x205446887f29667 0xa2c16b81ef166b) (w 0x231c41e4b37831a 0x10dc2ef4b398fea 0x2cf639186f09677 0x27444554b3f8a16))) (q (q (w 0xefc4e8c67f0906 0x23844388aec9683 0x208c41387a90f56 0x2d0e1dd859105fe) (w 0x23845a2c8c710d9 0x1b645608523168f 0x2d0e2c88b430da6 0x1d6a5a4c3c107ed)) (q (w 0x231c4114b4b8e32 0xbfc5a6c8e11047 0x23143cd4b4f8e9a 0x19aa5a8c0071002) (w 0x2d4e2ed85df0482 0x19ac11d82410419 0x2d5e1cf822496ab 0x22dc5acc8c70fe9)))) (q (q (q (w 0x2d5a5adc1ef116f 0x2d761798b57871a 0x1cba532ca650b61 0x2b2c17a4b5f94c6) (w 0x2d862208b529597 0x17325b1c2b705ad 0xb0417a4b658d9e 0x2da62c8852296cf)) (q (w 0x176a5b5c2c30449 0xadc17f4b6d8cc6 0xe3c1d1822496df 0x2dce0c685ce96e3) (w 0x16e45bacaa90e99 0x1e8a5bbc3c10b32 0xb1406747a38f4a 0x2de6071801a8f4b))) (q (q (w 0x21c25bdc2c70de1 0x2dfe4138b7d9112 0x7ba071c0e315c5 0xb1c1124ae3831a) (w 0x2e0e1dd8b6e9703 0x1c342cc83cd169d 0x2e1e53185ba970b 0xfca5c4c3d7082d)) (q (w 0x16d25c5c5b5156a 0x2ccc3974aaf955e 0x2e3655c83f29667 0x198424a4b8f85b2) (w 0x10a436586c50992 0x2e465af85b48cc3 0x2e4e365823b0d85 0x29545cacaa70b69))))) (q (q (q (q (w 0x77c19b83e4972f 0x1d8c39082630612 0x14e422d84d10eb6 0x1940bf84290e12) (w 0x14ae29587629733 0x14a25ccc5331731 0x1bd45cc4b9b96fe 0x77a5ccc5f90bea)) (q (w 0x8925cec25d03f2 0x2a8c3964b9f8e42 0xdcc5d1c3f91743 0x2e9e29c89e8974b) (w 0x14a45d4cb7f0605 0x26b25d5c107056e 0x16445d58bad8a72 0x14e44fd4baf888a))) (q (q (w 0x2ebe5488baf1763 0x2eba5d9c5911755 0x2ed60da8325065e 0x2a545dbcb431759) (w 0x16e25dcc1b5088a 0x221c3a4872d0d3a 0x1e9c3d588db119e 0x20e441d88410f5e)) (q (w 0x14e44be48878e1a 0x221c1fc828b1777 0x1cb2443ca9106e6 0x16444434bbd8c9a) (w 0x4045284887952a 0x2efe13883f894a3 0x1b0c13886431745 0x132422789f50d96)))) (q (q (q (w 0x116a5d1c5f90bea 0xdcc5d18bc18a72 0x2a5403284291522 0x1c345dc831f110e) (w 0x221e5d88ba7176a 0x26b25d1c69f0e59 0x2eac4ca4bb59686 0x16445db8bc39352)) (q (w 0x2eac2c98952976f 0xcdc5db89bd134e 0x2e9c44381d50666 0x58a443c1b5088a) (w 0x1eb43e44ba781a2 0x221e29988868f93 0x2ede14586451749 0x221e5cc88871535))) (q (q (w 0x16e25ccc0f9024d 0x221c3844bc589ce 0x16ea443c5f50dea 0x1e6c0034bc789ba) (w 0x1ebc5684bc98f3a 0x2f2e3e0812895a3 0x2f36131825d0829 0x19b2067c55d019d)) (q (w 0x2f3e36286cb0952 0x2f464f6864513e9 0x22c25e9c073024d 0x190c3634bd5900e) (w 0x2f6607c812297af 0x5fc0ed8b810625 0x2f7616082f097b7 0x1bc218bc3170fe9))))))) (q (q (q (q (q (q (w 0x8945ed82c706b2 0x1fea3fac1db02fe 0x1eb441447fb8f5a 0x2f7e162801a9053) (w 0x892077c2f301de 0x19144c54be183a2 0x2f8e4bb89830f0e 0x85a5f2c7ad1039)) (q (w 0x6a45ee4b5196a2 0x2fa618f8b6697cf 0xbfa5f5c801042d 0xebc3b24bed8dae) (w 0x2fc6368872a97df 0x2fce4be81d51359 0x120a5fac6cf0b95 0xe141124bf790b6))) (q (q (w 0x26b45c2894297f3 0xe741c5822497f7 0x3be19980ef17fb 0xbe417981a317bd) (w 0x2ffe551873297bf 0x190437483551595 0x22e645d88b89597 0x16ec3558c01910a)) (q (w 0x77c38e8b7a9807 0x2e4c12e81f9044a 0x1f020fcc17f0d96 0x2b8a602c81511a2) (w 0x223c3f94c078516 0x1aac3d688bc9813 0xec17947ad9086 0x303611e82f29817)))) (q (q (q (w 0x303e3be83370e11 0x23aa608c6d31581 0xc7c5ee4c1389ce 0x305e44185ba982b) (w 0x177260cc31f1481 0x3fc1824c1b8cca 0x307e369874c983b 0x1a610ca5b024d)) (q (w 0x30723cac7970f2a 0x20ec1fc4797879a 0xbcc01d8b789847 0xb0418f8bfd182a) (w 0x309645d87f696f3 0x2ea42934c278f8a 0x30ae07c85289853 0x30b607c83af1831))) (q (q (w 0x2e7a5cbc593172d 0x76c5bc4b9f8c82 0x3bc0ef4b7982fe 0x2e144a240ef82fe) (w 0x30be0818126970b 0x20f43e1c8c70f85 0xfdc619c1231863 0x30de163835e986b)) (q (w 0x2da261cc3b90609 0x1d7261dc591172a 0x5fc5ce4c3d8e32 0x30fe3698748973b) (w 0x14cc620c4291781 0x31160328b211887 0x14e45dccbb913f5 0x98c0ed8c3d188a))))) (q (q (q (q (w 0x2f52622c6f50bf2 0x1d3412b867f076a 0x1b2c4fa4bd58e92 0x10a429c845b0992) (w 0x17e42fa80650a42 0xfdc1e08942988f 0x3126227897d0516 0x19421488391782)) (q (w 0x4a460282da9783 0x1c53580dd0316 0x85c400879d0f36 0x25f4400ca9112be) (w 0x8941138c41089e 0xefc320871d0c6a 0x4143788749076a 0x1b4436c85051492))) (q (q (w 0x148c29484230a02 0x2f043d7886911b6 0x14842fb84450b22 0x5fc0ef8307063e) (w 0x17d437a870900ca 0x311c5d88bc19536 0x31140ef8309187a 0x17d4384806502fe)) (q (w 0x311e54a86f50bf2 0x3104625c44f13f5 0x30f42908a931782 0x5fc62281df0612) (w 0x17e42fa870900ca 0x36c5644bc18dea 0x27b449283c1031a 0x2dc454889fb1286)))) (q (q (q (w 0x1b9c288873f06c2 0x27d436181f90cae 0x5fc0ef8309187a 0x20e41fc4ac984e2) (w 0x1cfc43483610f5e 0x1404373851116d2 0x2b244c8898b03f2 0x10a422d84910992)) (q (w 0xc2461e8521088a 0x9c4032817f03be 0xc7c54d85f70a72 0x1940bf8c4503be) (w 0x1bd42fc85f50e12 0x7e654a8bc1188e 0x27ec2c88bb51785 0x10a422d84d11696))) (q (q (w 0xccc29c8521088a 0x1940da81f903aa 0x1bd43848a9b0bf2 0x14cc4f441f98bea) (w 0x7e45e0c5391593 0x14e45d789e883f3 0x77c1318c3d0a66 0x7e4607832f064a)) (q (w 0x6d40bf86f50e12 0x2a6c2fc85f500ca 0x14a46168a4883f3 0x164443488db16d2) (w 0x16642c88944975f 0x295449c4bc38a66 0x30b63d78869181f 0x1b641da83bf1001)))))) (q (q (q (q (q (w 0x21a446d8b691492 0x3122622c10501fa 0x89c3fa4c479072 0x2da42948501188a) (w 0x111462387af10d2 0x274c4f884910bee 0x20023fac1d512fa 0xb441da83bf06de)) (q (w 0xfdc1fc806d01aa 0x1efc41c81270246 0x3e429488690f5e 0x27c44e9828b0fea) (w 0x7542228a9112fa 0x1fd6032842908b6 0x27d2400c77d1525 0x14e44f488010fea))) (q (q (w 0x1de437a87050a66 0x1fd654d81f91786 0x1ebc4348a551285 0x27245a189fe9003) (w 0x1a842dc49b5936a 0x26b45a189e89393 0x2ecc4e049ff888a 0x14e44ff89a9132a)) (q (w 0x6d422287f50a66 0x2ec40fc877d1536 0x2f7a3fac1f90ece 0x5fc0e8833316ae) (w 0x27fe3b38bb0932b 0x2d0e214853308b5 0x5fc0ef82c116b9 0x76c5da8a9496bb)))) (q (q (q (w 0x11544f4870516ba 0x6d422285391686 0x5fc0328ae70efa 0x7e43fa89ff0852) (w 0x14e44f94b4383ca 0x26d25a1cb4313e7 0x2eec0ea89950a66 0x1fd457389ff1686)) (q (w 0x111421481f90efa 0x7e603281b502fe 0xb1428f80350035 0x8dc17a820d0dde) (w 0x1fd65738bdf033a 0x1bc40d1850d0035 0x1fd45b58ae705ea 0x123c24880ef0b0a))) (q (q (w 0x14cc29c845b090a 0x7441998bdf1596 0x17dc2fa86f503aa 0x10a40bf806515ce) (w 0x140461d899081df 0xd541a786f10eca 0x246c11e8569044a 0xb045bc8be905e6)) (q (w 0x1bd4222842903be 0x17dc2fc806502fe 0x2b045f147f59312 0x1ea446688e10e5a) (w 0x21a443681ad0f5e 0x2da400d870d0b22 0x1d94280850d1322 0x265622284290de2))))) (q (q (q (q (w 0x1eac4138c391271 0x25dc607810710e2 0xbd44ca87250ee6 0x263c2148ae7088a) (w 0x1eae1b089751312 0x1ea44708a5f1271 0x26442c8852910da 0x11143d586e90eca)) (q (w 0x116c268848f131e 0x25fc4ba81070852 0x1eae43f85b48f53 0x147c294855f1729) (w 0x6c4c8803d0b22 0x1ba437782c50eca 0x41c3d482f305f2 0x87c13181db12ea))) (q (q (w 0x25fc22d84d10fea 0x6d437a84450a66 0x2b9c54d85f70bf2 0x14e4214817f00ca) (w 0x16b4077898f110e 0x1b6418147a983f2 0x1c143d447f58a4e 0x7e4077898f110e)) (q (w 0x1c143b147a98b5a 0x7e42fc86f50e4a 0x10a422d84d1091e 0x11042ef486d80ca) (w 0x1d945dc89e890e3 0x17e437a832f10da 0x13440ed8263043e 0x88429c842908b6)))) (q (q (q (w 0x2fec4fd486d80ca 0x1ba43b2898993f2 0x134457382f5056a 0x2a024c7c42908b6) (w 0x24944a18569079a 0xe4c4fc89fb1642 0x6b433686c70f1e 0x1bc43b2850d0036)) (q (w 0x1344264848506c2 0xb94384842908b6 0x76c29c886d131e 0x864110826304ba) (w 0x17e42fb81f90b5a 0x5fc0da80650bea 0x21a43fa42e58dea 0xa2c4fa47f5903e))) (q (q (w 0x1fd43d7883907f2 0x1dbc4df89e9020e 0x1c2417287250ee6 0x6d437a844510da) (w 0x1ea40fc8a9b0bea 0x116c2478361043e 0x19411085390852 0x14cc29c81db135a)) (q (w 0x1d8c5dc8b2085cb 0x13442fc86f50e0a 0x1ea6032842908b6 0x6c3c781ad1661) (w 0xbe437482c50eca 0x1bd43d4870905e6 0x5fc57385f90bea 0x98c10c85ad03f2)))))))) (q (q (q (q (q (q (q (w 0x121417281db04ba 0x14cc22d84d10992 0x19411085390852 0x1dcc15a89888443) (w 0x8841978bcd05e6 0x6d40ed853905ca 0x10a40bf806515ce 0x30c4093422183f2)) (q (w 0x7b23d4c3f905cb 0xfe454a41ed9672 0x27ec5d787af1072 0x19b4363827113d2) (w 0x1e3c286801b035a 0xd541a787650de2 0x13242688225070a 0xd8422d84850922))) (q (q (w 0xbcc11e85330a72 0xc7c1608be90e12 0x2b9c077822103be 0x16b437a84450852) (w 0x17e42fa806502fe 0x1eaa077c1f90bee 0x37409442218ad2 0x207e07f8b248923)) (q (w 0x21b65018bb31375 0x2e124c4c0651881 0x14cc43682b71766 0x11140da8a9b03f2) (w 0x263e22789ac90db 0x21b6299886d1312 0x265616c86d30e5d 0x1e9e3d38815119e)))) (q (q (q (w 0x2622132c265014d 0x233e4c788158a66 0x7ac138820d12f9 0xb5c1fc8069030a) (w 0x1efc4098839024e 0xadc08387f50f5e 0x111438289e906e6 0x115454d85f5036a)) (q (w 0x11564678815089e 0x26263e38afb05b1 0x280c5d5859312a1 0x6d422284550a66) (w 0x115646781f91536 0x115440a844f137d 0x233e625881488ab 0x115643684550ee6))) (q (q (w 0x21b62948aa70b71 0x11145908b971285 0x29ac06a8122931f 0x1e743d7879b0f7e) (w 0x2954528885b10d2 0x274c59089430906 0x15844be895f13e2 0x12e4222898f0aca)) (q (w 0x1e7608089428f37 0x14e422d879b1642 0x2a6c03284290a66 0x27e222ac45503aa) (w 0x7e422a879b8a72 0x1ebe0b1891688ab 0x216e4bf85911321 0x25fe28682c90de1))))) (q (q (q (q (w 0x113c07784551331 0x3bc44389f881df 0x19462181f9089e 0x235c40d899481df) (w 0x3be29e80ee83f3 0x1fc203fc07f0169 0x1de4365445591ba 0x263e5c682d6910f)) (q (w 0x1caa4cac37f1721 0x150c22d49b58c8a 0xd741ad86f08a87 0x19341be872c86b7) (w 0x280e14483f886bb 0x23522a1c4d10a85 0x1b4c3fb872d1176 0x19141b98b37180e))) (q (q (w 0x2b2e1c88bf894d7 0xeb257dc23d0751 0x1a9a1d3c3a70436 0x9dc1d6c74915ae) (w 0x150c3b14b218cf2 0x284a2a1c4290a56 0xce40ef45418a82 0x150c13187090656)) (q (w 0xce6032817f0a82 0x1d8c2a0c4d11885 0x1940bf81df04c6 0x19142ee8a068a87) (w 0x2374466872d0c86 0x270c08383730fea 0x24144d789fd133a 0x28323fac4450a6e)))) (q (q (q (w 0x14dc5084b318a6e 0x198459887f5166f 0x1c2c38f8719173e 0x1fd60bf81b50c82) (w 0xc12598caad05b1 0x1d6a563c3f7158e 0x1945ce87f50a82 0x7dc19b81d1160e)) (q (w 0x17dc2fc80ef0a86 0x150629986f50bea 0x29ac50386670bb5 0x26744e18a11141a) (w 0x117c29f8b931302 0x134424a845b08c6 0x1d8c320871f173e 0xc7c61e852b0eba))) (q (q (w 0x7540ed83250612 0x1bd40bf81b50a82 0x17dc2fa80650852 0x1bd438480ef0bf2) (w 0x14dc509452b8bea 0x17e407783390a56 0x1c2219cc6f50bea 0x190c353452b863e)) (q (w 0x150645b81f28a7f 0x49a2a1c7fb03dd 0x17d63fb88bb0f8a 0x113c4f545f783e6) (w 0xce4467877101de 0x30cc1fc4339902a 0x1fde1bc83f88feb 0x1d3240ac8dd1119)))))) (q (q (q (q (q (w 0x1732467c5a10782 0x29ae16d899d8dae 0x2114463881d1122 0x1b1240ec8d911a6) (w 0x1d425a1c6cb0952 0x45a5b5c5e90d9e 0x17a25bcc0170026 0x2e362938b858daa)) (q (w 0x106c20b82991595 0x107415283d8972f 0x8d41784b9d882e 0x2ebe11d873d0dd2) (w 0x236a5d9c6710e91 0x2c5c3a44bb5902a 0x2ee646388e0962f 0x2f0e10c821b07cd))) (q (q (w 0x1bd430485c50c01 0x2c004811697bf 0x2ca6594889097c7 0x2fe61608c0b1829) (w 0x8925fdc07311d5 0x24fa1c3c387072e 0x6c4178493f8202 0xc52605c21b0586)) (q (w 0x278a607c06300ca 0xbcc5ee80c50076 0x134c34b4c338582 0x311611f81649877) (w 0x311e33d867d15b9 0x2b9a624c6d50bd9 0x17142fe4ae78852 0xc4c13181e09897)))) (q (q (q (w 0x1a9a626c6ef1626 0xa6c20d4c4f9496 0x10741ed838698a3 0xe1c5c44c538836) (w 0x314c153829b044a 0x315636785e89713 0x2252448c8c71121 0x2ac446d4c579112)) (q (w 0x2ac6321873c91b7 0x2c5a5dccbb91139 0x22ec44f4b178e1a 0x115622a8898913f) (w 0x181244cc6450e59 0x316e3378c59888a 0xf743ae85f30621 0x224e45d88928be7))) (q (q (w 0xbd4179834f15f5 0x317612e841a95f7 0xf5c1ed82a70449 0xc4262fc417083a) (w 0x14042934c6183b6 0x3126624852698c7 0xc42632c3d70449 0xbe2633c6fd07ba)) (q (w 0x1cf2634c0310066 0x20544344c6b8cae 0x21a612f8af4902b 0x21a257ac0590c01) (w 0x107417982f90586 0x31b6372875c90d3 0xbd2637c6ed05e1 0x9843ae4c718dda))))) (q (q (q (q (w 0x187427c86ca98e7 0x31d625a809e89f3 0x17f23d1c7a3000d 0x8ec2f04c778df6) (w 0x31ee14d8aca98f3 0x31761ed8c5d0621 0x2b2a63ec1dd0629 0x31fe20e841b07b6)) (q (w 0x2a021f3c34f07cd 0xf8c1f04a818782 0x320610f83a887c3 0xc42641c1ad05e9) (w 0xf8c3ae8c8584ce 0xc52643c6fd0e32 0x32261608a4104c6 0x892645cac30e9d))) (q (q (w 0x323636e871d1912 0x3182647c5c30bd5 0x32241f34c618dfe 0x303417a43e79482) (w 0x6d41d7830e981b 0x324e33886a69923 0x3256145828911d9 0xfd4421c8451085)) (q (w 0x325e01b816487eb 0x16844678b470a49 0xac264cc70d168f 0xf9c1794c9b846a) (w 0xa2447743e78582 0x327e1208742993b 0x29061ee86fd1481 0x32861608c8716ad)))) (q (q (q (w 0x1f1a651cb9f0eb9 0x4408c4c5798ae 0x18418841198236 0x32965dc874e8237) (w 0x176a44ec8c71139 0x892463c659086a 0xeaa653c3990712 0x1d721d5c219043e)) (q (w 0x21143ee4ca98dd2 0x2cbe5978a428fbb 0x233a655c70d0e95 0x1a2c5cf4cad8e1a) (w 0x2492657c7630ebe 0x1d7a658c9f906f2 0x1b4c3858301075e 0x32b41e08b009967))) (q (q (w 0x31fc63d8c5e996b 0xe44153841c98f7 0x1ba431d873c98ff 0xe5420b82f310d2) (w 0x1d8436e876290d3 0x252c08589b28ec3 0x32de2d08a428ec7 0x32e601b823f0361)) (q (w 0x992529c03914a5 0x5f465c426580ba 0xb2e0c082ca9973 0x1a62392c6410e49) (w 0x10a422e46998c7a 0x1a5631e869488bb 0x116a2e3c42d0b8d 0x109c221445b8852))))))) (q (q (q (q (q (q (w 0x77e0bf81de8887 0x7820f1c17f03c5 0x18f434b41e182fe 0x19a631d86688d2f) (w 0x19b2335c63b0cd5 0x5f40d8466d8c76 0x6be0be81ae8363 0x30620d9c17d0365)) (q (w 0x1be42954c198df2 0x290618d8a408a57 0x195231ec63d1875 0x18cc32946558c66) (w 0x71e0bd81c68ca7 0x7220e5c17b0395 0x1084226417b82f6 0x65e0bc81968393))) (q (q (w 0x1a02218c41f0861 0x18d433f444d8c6a 0x6660bc81988cff 0x2c620cdc1790335) (w 0xc7c5fc4681865a 0x2fe60858c389633 0x2f6a5d7c39f175d 0x8743304bdb8dfe)) (q (w 0x18ee31d8b54843b 0x3132330c2231815 0x15a44ca4b558dc2 0x17ce37e85f2932b) (w 0x2b52605c635188d 0x5e45364ad5856e 0x1e863d0800682f3 0x1a3ccc799000d)))) (q (q (q (w 0x1ff410b40078f3e 0x1ff63ff82168f3f 0x8ca10bc803042d 0x202c12d42339012) (w 0x1ffe42b848284b7 0x120a401c8590905 0x217c241480990ba 0x120e43084829017)) (q (w 0x1b6a2a9c8750aa5 0x230c36d48579182 0x1f5646e87d48db7 0x8ca2a9c8dd0aa5) (w 0x234442b423391a2 0x1ee645d87b890af 0x1f1a12dc8bb04b5 0x22243ed47c79112))) (q (q (w 0x1f4e42287d28fb7 0x1e7a3ddc8450f75 0x23243ff479f9192 0x1f8646587e08fff) (w 0x1ff23ccc8cb0f31 0x232c40147fd9196 0x1f8e46287e29007 0x21223f5c8c50fd5)) (q (w 0x23144274845918a 0x213e45688509093 0x85a003c8ad000d 0x22b44044217915a) (w 0x212e43e884a9013 0x21ea428c87d10a5 0x21f43d0485390fa 0x202e43e880a8f43))))) (q (q (q (q (w 0x1fba3f3c8370fcd 0x20dc3da47ef906e 0x204641b88108f6b 0x6a246c48d0035) (w 0x109c00d442b8856 0x10a6214801a884f 0x6a216c42d0035 0x124c00d4487890e)) (q (w 0x20de4bd801a8927 0x6a42cc9d50035 0x26ac00d485d93ce 0x21864ee801a90bf) (w 0x6a43ac8ff0035 0x6424a401b9246 0x21ee4ae84948033 0x1252007c00f0929))) (q (q (w 0x25a443d4015802a 0x171e0c185c6892b 0x20da216c1830859 0x258442c483792aa) (w 0x21764b7885c90b3 0x218242fc95910bd 0x23d443a486192ce 0x6e48c801a90eb)) (q (w 0x29aa43dcbdb061d 0x6342e9487d831a 0x63457782d69113 0xaec15c8b50915b) (w 0x2bdc44788ac9177 0x5400c89e2915b 0x1732460ca29001e 0xfe4367883b111e)))) (q (q (q (w 0x230e0c68645176e 0x2244462c99d05ad 0x1cb446c88d317ca 0xc02464c18d0c8a) (w 0x1802465c3b90216 0x23760ea88d18dfe 0x23fe47388290601 0x19a4491c2430e7d)) (q (w 0xace12f82b292bb 0x1c8460683a905e5 0xf8457543a98dd2 0x8b42508adc92d3) (w 0x25ee2e685cf0c66 0x2d2c3af826b07c9 0x68c17a49ab8e32 0x25764ae873a93ab))) (q (q (w 0x27764a183b91359 0x279e34181d50bf9 0x7d445bc8b70d55 0x29ae146807309ce) (w 0x1b3c40c88930b99 0x19140c688c905ae 0x2bbe2c0874294db 0x105c14c82a518c9)) (q (w 0xf6c20d4bb7883a 0x30ee2c0873e97b7 0x230a623c42f0a3d 0x29b2461c28b06e6) (w 0xbc2464c8c90da6 0x19841618a6d8076 0x2ebc12f82250cc3 0x2ebe434841d082e)))))) (q (q (q (q (q (w 0x1ffc0c788470861 0x159426f85cd0b96 0x1ccc35586cf0e1e 0x223c53088b91132) (w 0x19141fc883b107e 0x1b3c3954c4d8516 0x31964478a610b9a 0x32ee0c280f305f1)) (q (w 0x12c465ec2410cd1 0x1cf439f82f1197f 0x2bca660c6dd0dc6 0x2bce3a1873f0476) (w 0x330e0dc81bf16a1 0x2eba662c7190ebd 0x9040d84baf872a 0x1ba417882f30076))) (q (q (w 0xbca663c7430e7e 0x892330c2c30cc2 0x2f22152c2a50532 0x162c5884cc981f6) (w 0x137c27184829623 0x333632386a49997 0x323a667c0d90251 0x2b4c3554cd1837a)) (q (w 0x16342da4ad38b76 0x1aa43a385b88b1b 0x334e14583f88e8f 0x3356041807913c5) (w 0x1d1e44588bd0e8d 0x229e40588a70ca9 0xc0266bcaa90b69 0x336e07d8cd9857e)))) (q (q (q (w 0x254a2c5c58b0b69 0x2f7266ec93d07ba 0x12c43344cdf8636 0x338e36c830099c3) (w 0x1ef2672c71d0e7d 0x158c2c547bd800e 0x339e07f81268b17 0x27da674c3cd129d)) (q (w 0x12c439f4ceb8a62 0x12c42b788c099db 0x33be38c8abf0e7e 0x2802678c3c1129d) (w 0x34c3d04ceb99d6 0x170c33885e899e7 0x33de3b68cc499eb 0xc4a67cc0950165))) (q (q (w 0x138c2dd4cfb8636 0xf1e1e3874c99fb 0xc02664c1031991 0x16644a74cff81fe) (w 0x340e53e87be9a03 0x21fc4148a7d14e5 0x19142e54a739116 0x10944ed89e51a0b)) (q (w 0x1cb451549e5883e 0x2262683c6330c72 0x85c4194d098e1a 0x1062685c34507a6) (w 0x1a8c2dd4d0d875e 0xdb4388872e9a1f 0x34463b68abe86db 0xbe417b82c10681))))) (q (q (q (q (w 0x13ac3ff88629a27 0x194e11686529a2b 0x345e21887a31099 0xbca68cc41f0056) (w 0x173268dc2c10636 0x204424146378c6e 0x3863de80e09a3b 0x323a028c0510bd9)) (q (w 0x17a23dec24d0492 0x346a263c4c1098e 0x13c0284d1f872a 0x348624c843080a3) (w 0x1b2a329c49d0ca5 0x170c2e54d238d06 0x349e1ca8abe9a4b 0x34a618d839517b9))) (q (q (w 0x11fe23f847b09d5 0x2f2443c80d30ad9 0x1cfa695cbf71012 0x1d22696c2f70dd2) (w 0x1d32697c6390c6a 0x1cea698c3b50e2a 0x12f43a44d338c86 0x18da69ac5950b72)) (q (w 0x2fd439646378c66 0x33ee1608cfa9a6f 0xfca69cc03d084d 0xfca69dc3670766) (w 0x197c0d84d3d8e52 0x30be0368c2e9a7f 0x7d26a0c02903e1 0x33ea0c7c18f00e2)))) (q (q (q (w 0x30940f94d438e02 0x309c0fa4d458f8a 0x1b3c69a4c278252 0x35261d7874c9a8f) (w 0x1d2a69cc17d1a71 0x3fc1814d4b8e2a 0x353e3448b4a9a9b 0xe7c6a8c65f157d)) (q (w 0x35563b48a389aa7 0x49a458c8b10cfd 0x9fc4024d579106 0x76c2fe4d5984e6) (w 0x1da46a94d5b8d0e 0x357e1ed84149abb 0x358641c8a7d0e99 0xf526b1c5311401))) (q (q (w 0x18444fb43d59066 0xfdc59c81f29acb 0x35a637287649acf 0xfca6b5c84307e5) (w 0x35b61b28d619ac2 0xfca698cd3115b9 0x4a26b7c7c3107a 0x29f43a74c319862)) (q (w 0x322e64583f69ae3 0x28a6b9c71d0e81 0x304418040a38f6e 0x32ba3dbca5914fa) (w 0x328a608c77507b2 0x1dd4153829b07b2 0x173c60481f09947 0xe4c0798d1a9813))))))))) (q (q (q (q (q (q (q (q (w 0x35de2be88c09aeb 0x172a610cc210609 0x193c24c872b1652 0x334426185ec9af3) (w 0x2d0a6bdc1bd0b86 0x1a0c65186110d06 0x19bc3a44d7d8eea 0x49c52d87969aff)) (q (w 0x17ec13382249b03 0x197c372871d0c02 0x36026c1c7430e7e 0x13cc4604d8181fe) (w 0x2d3452f4d8589da 0x1cf23cbc7971b0f 0x335c5214d898e3a 0x362e2998cea99af))) (q (q (w 0xc7c5ee8b190361 0x363e34386029b1b 0x1cf2618cc3107ed 0x36461128b570cbe) (w 0x34e26c9c70d1721 0x3c2214d95802a 0x1d6c37285fc9b2f 0x3666307876f0d06)) (q (w 0x3bc3ad86e50bf5 0x1dbc3078d990d06 0x366e41488a29b33 0x2cce2b483791665) (w 0xc125d0cba107e5 0x2b443f84d9d94b6 0x35c66b8887e95a3 0x2afa6cfcab50b69)))) (q (q (q (w 0x2e6418a4da18ece 0x359c41e81b50f86 0x19143554b9987ee 0x368e27285ba9acf) (w 0x8926d2c5690b69 0xbc26d3c2a70536 0x1efa6d4c18102fa 0x354c1ec481f903e)) (q (w 0x36ae44185b89aa7 0x3d400d4dad8252 0xe4c17c4daf81e6 0x36ce157841c9b63) (w 0x36d641c8a590601 0x1caa6dbcc010b6d 0x1c3c3954db98e16 0x19345ff83f89b77))) (q (q (w 0x2a8c1fc4bff86ee 0x36be0738dae9b7b 0x77a3dbc3bb0f6d 0x36fe30085fb04ce) (w 0xfda2e3c63f0b8d 0x18fe1dd87b71072 0xbca6e0c1bd158d 0x9ac34a4a6d94da)) (q (w 0x33b66768da09b87 0x1c92558c3611561 0x2aa43a445578aae 0x1c343a44aa98b6a) (w 0x371e04b81649b8b 0x372632e857d14f5 0x363618f8ca11b19 0x372e0798bfd05e5))))) (q (q (q (q (w 0x33aa6c5cd8b13d1 0x90460a4dcd9782 0x1c646508d8d0e7a 0x322a6c6c31f0ece) (w 0xbc26e7c5990782 0x1b8c39e8a6d1a7e 0x133434b46e38dba 0x37463de83f69a7f)) (q (w 0xc026e9c64f0b95 0x110a6eac0ff0772 0x131c2dc4dd7895a 0x3fc1dc816c898f) (w 0xedc0e182fe9bb3 0x33240e2830285ff 0x33264028beb0f42 0x131c25e84bb0bd1))) (q (q (w 0x165e2cb85b8898f 0x30e24f3c61313cd 0xce42fe4c3981fe 0x1bcc3a285fb0673) (w 0x37761b9872c9bb7 0x18c268852f08b5 0x377e2c98b908a5f 0x147a6f0c56914cd)) (q (w 0xbc04f4de38bb2 0x16da017c0b90176 0x1c3454145b789ca 0x1c341d64a838ce2) (w 0x134422e43ad8ce2 0x379e37e8c3c9bcb 0x2f6a6f4c6570e75 0x317c1c48ca71b4e)))) (q (q (q (w 0x31f637f8c7c9bd7 0x37b637d86831945 0x1b3257ac05715e9 0x1b442924def8cb2) (w 0x16d455385249be3 0x37d632185ca9be7 0x329c20a86b31a21 0x26526fbcc3d0d16)) (q (w 0x7826fcc5990e1a 0x37ee03282670bf2 0x37aa6fec76d1879 0x139c3554deb8f02) (w 0x3806338874e9bff 0x105a701c3c10b32 0x3302702cc7f07b2 0x2ca439946e38dc6))) (q (q (w 0x381e3688df29653 0x2e1c3994e099722 0xbd460681b0970f 0x3836285851e9c17) (w 0x383e32d81a90bb9 0x1c22708c6f50e11 0x385637a8e138c1e 0x3be2fd80ef0bf9)) (q (w 0x177270bc5930b71 0x295c2924e198b8a 0x387630d87089c37 0x17142ed4e1f8ede) (w 0x9ac6424e218c12 0x37cc3688dde990b 0x388e0ee8bde9bbf 0xb0437c811b1831)))))) (q (q (q (q (q (w 0x38963bc8e1c8237 0x2ddc43f86d11c35 0x15405b4b778b72 0x354e6a98df69c37) (w 0x76c3488ca918cd 0x389e03081e09953 0x38a61cd85811541 0x3ba5bacb750b69)) (q (w 0x38ae37a86090b8a 0x38b637a86090e11 0x17a629489cf0bd1 0x2a2e32b8a8b1c49) (w 0xa960b882a50839 0x2fda682c5c31a09 0x273c2f647e38fc6 0x6c463480b6939f))) (q (q (w 0x2b5c3524c6984d2 0x331256bc6711766 0x2c3c5c64e2f8de6 0x9740f04b8d94ae) (w 0x38ce5dc874a9c63 0x17321cec39d17cd 0x140c6f94be78b86 0x38de2b085891c6b)) (q (w 0x1bc271cc1070a4d 0xf340b44e3b8b8a 0x297c2cc88e70fba 0xbcc1628d3894bf) (w 0x36c0914e3d85f2 0x38f671e851e9c7f 0x39062c883bb14e9 0x23341f88ba30e95)))) (q (q (q (w 0x215c45f883b11be 0x109421182b706e6 0x2ba245fc3bb0e1a 0x164c6f94ba38efa) (w 0x17ea722c10b1c87 0x1bec3478e47889e 0x1bec341875a9c93 0x109420f8b729c97)) (q (w 0x393612081ae884b 0x1cfa727c39b0e85 0x16043a04e518736 0x39561cc873c9ca7) (w 0x275a72bc6650e32 0x150c44b49d78a66 0x39661978a6c8a87 0xbca72dc53913a5))) (q (q (w 0xadc67f4e5d865e 0x38be3b38e2e99ff 0x397e40c88930b9d 0xfca212c88f0849) (w 0xa241fb4db59b6a 0x2b063868ac09cc3 0x209a67fc3cd19fd 0xee40b48e638fb6)) (q (w 0x1772732c0ff1baa 0x292c3524e678cae 0x199c0d745cb8b96 0x39a617485dc9497) (w 0x370e3ad8dc30ebd 0xc02735c2b705b1 0x2782736c1691cc6 0xe4c0af4e5b9cb6))))) (q (q (q (q (w 0x362632b8d889cdf 0x177a738c2450cd5 0x13343b04e738b8a 0xddc5de4e758996) (w 0xadc1dd8300977b 0x19aa73cc1071cef 0x2aac3a74e7b8486 0x39fe04b80bc9cfb)) (q (w 0x1b2a740c32f0e11 0x164c2da4e8389da 0x177c72685da9d0b 0x2b12744c6eb1d0f) (w 0x7541044e8b8af2 0xa2c42183f89d1b 0x195c3b4873a9d1f 0x1de43844e918e32))) (q (q (w 0x15dc3b58a7a9d27 0x3a5e0ea83149d2b 0x108c21085930a45 0x3a6e3078e929d33) (w 0x72a2d2c5a51a9d 0xc741794d4f8fd6 0xc740d28b669d3b 0x3a8628e85de9d3f)) (q (w 0xc0a751c37307e5 0x98434b4ea594ee 0x69416182f09d4f 0x2b3e14a8ace9d53) (w 0x2dc434382970d89 0xa5c1054eab8e86 0x1bfc1884ead83a2 0x3ac637d85fa9d5f)))) (q (q (q (w 0x3ace25185490905 0x180a75ac6ff16f5 0x2b7275bc6830df6 0x6ba75cc3c50796) (w 0x176c11e8ebb807a 0x1b9475fc5dd1d7b 0x1de432b8ad90e76 0x3b0e2e288dc9d83)) (q (w 0xb0418f80f305e9 0x3b1e3868aa89d8b 0x3b261cd87810e85 0x35ce1128b711ae5) (w 0x3c00a801910e9 0x39c3d24875921a 0xf846f3490d8a1a 0x41c53b83009bcf))) (q (q (w 0x892765ca5714b2 0x1cfc39d8243069e 0x31c17182ca9d9b 0xb8e45d82d8818f) (w 0x22ee386837f1659 0x1a52596c60d1d85 0x722761c26d09b6 0x164458d4ecf8976)) (q (w 0x1b1a769c3bb1da3 0x257a76ac443094a 0xde45c8495f8a72 0x35bc0914ed78ad2) (w 0x1cc1448c309adf 0x3b662cc85b49863 0x25aa4eac0f513a9 0x32c08b495f92be))))))) (q (q (q (q (q (q (w 0x25ae188835f03a6 0x275618e82c113a9 0x149276dca7d1491 0x76c6254edd8b0e) (w 0x2af655e85249897 0xbd276fc0730251 0x1bec61e4ee18dde 0x32942f54ee38d06)) (q (w 0x18a43b78708994b 0x1bcc3b887089dcb 0x1c342c88bb28ee3 0x1c342c887489dcf) (w 0x3bae3b98e809dd3 0x2f3a6c7c1d11b1d 0x3aa2776c7750d06 0x3142777c32d070a))) (q (q (w 0x381463f8acb07b2 0x31fe269845a98a3 0x10dc28f4e058bfa 0x3bce70288dc9de3) (w 0x1fc2741c6891d05 0x1a0c6ed4ef5964a 0x3be616383109def 0x2c3277dc2ab0415)) (q (w 0x9143344b0d86c2 0x14647104efd896a 0x3c06373851e9dff 0x329a55dcabb1041) (w 0xf041f94f038d16 0x3c1e24d856c9e0b 0x34d425d86d116d1 0x312e37f8c4a9e13)))) (q (q (q (w 0x3c2e37e83dd1bf9 0x316e2948c5b1579 0x384a786c23b0cd1 0x183c77b4e138ede) (w 0x2be61cd8af89def 0x39c25dccbb91765 0x1a8c3294e71896a 0x46e18f811a8ca7)) (q (w 0x3b8a72bc76d1cad 0x1bcc7754ee38ed2 0x384e37d8e129dd7 0x366257cc78115f1) (w 0x1bd40774d998df6 0x279e37d89e681df 0x2a2a787c6f51c75 0x184c7564a8b8ef2))) (q (q (w 0x3ace3198eb29d5b 0xea26c7c6131b1d 0x1c6467643a98e32 0x31ee18d8c7a99db) (w 0x35f2453c633114d 0x126c6bc4d7d8df6 0x31463ba8c509af3 0x2ffa654c6ff1951)) (q (w 0x16445bb4bff850a 0x354e3ba8d5296ef 0x3aaa6fbc76d1bed 0x123c2d54eab8c26) (w 0x1b7c30145a98b52 0x1bcc70f45ab8bfe 0x180e3b38cec8bff 0x32a2245c48b1af9))))) (q (q (q (q (w 0x186c7604ca987c6 0x263404488ee99db 0x263403e89e29afb 0x3b060ce8d289c3f) (w 0x33ca5b9c5c316e5 0x378a679c95f01b2 0x1cfc3a18d2d0dce 0x378e07983a10b02)) (q (w 0x1a346cac0191b29 0x8040fe846b0d96 0x12b40d886690886 0x147c1798225007a) (w 0x1c7438d817d0482 0x1d0c32086e70dd2 0x3cc1d08af11a5a 0x2fec48041fd8b02))) (q (q (w 0x190677e81648403 0x1445a84af18e86 0xb5c12583450182 0x2dbc18181ef05b6) (w 0xadc41487fb17ca 0xb5a5a8c95f037a 0x2f945a881ef0456 0x2d460de82b70ff6)) (q (w 0x1ef412b8ad103dd 0x1e82568ccd1037a 0xc0c01580510182 0x223c52c82db0b9e) (w 0xadc3f987f115ee 0x6f40c685c31cb6 0x8416d405192be 0x396c15b8be516a2)))) (q (q (q (w 0x94250843096a3 0x2d4444b85cf0b9a 0x2014425805103e2 0xadc56885c3037a) (w 0x257c6688635031a 0x1c5c28386da80a3 0x2fdc42284308a0f 0x345a38bc4a10db7)) (q (w 0x8b402887170a0e 0x225c2e785cd0942 0x18d46bd8e5b16a2 0x7c402481ef19a2) (w 0x257c2e181bd0bda 0x141e0ca82da845b 0x1c5e0df806d03e1 0x212e37c83290e11))) (q (q (w 0x2b4632f82a90d99 0x1d0a5a8c6291d25 0x146c1794d17895a 0x295c7524d2d998e) (w 0x18a44254d7b94b2 0x397e72f82da9e23 0x9341258bed0bd5 0x3c4e37e86f097db)) (q (w 0xe7c3a14f158e32 0x30468c4f178cbe 0x3c664af8129024e 0x82278dc0fd0a49) (w 0x147a03dc07b03a6 0x3c7e5738f1d88be 0x3c8608482bf0605 0x146401f84b30139)))))) (q (q (q (q (q (w 0x12ce221851e813b 0x28162cc85931409 0x28144a2859112a5 0x3c8e34885aa940b) (w 0x2492792c5691265 0x2a9c2944f278ad2 0x16841e68b1a954f 0x2d9444c4f298216)) (q (w 0x2ca65948be696cb 0x27d2541c6451505 0x1d9c5a54f2b89ce 0x92412986a89e5b) (w 0x3cbe447887c8493 0x3a72555caab1765 0x42c1824e9d8582 0x166c3a44f31879a))) (q (q (w 0x168455e4f338e26 0x16742924f358202 0x21540e4459d8202 0x166c2cf8adc9e6f) (w 0xfd446c4f3992be 0x3cee375851e87eb 0x16d279ec101024d 0x2f5279fc5b90936)) (q (w 0x257c6054bd592be 0x330e4af8cc29817 0x1e524bdc95f12f5 0x257c003479592be) (w 0x1e664af8798800f 0x2f223d1c95f0f45 0x257c3d04bc992be 0x20164af88048f43)))) (q (q (q (w 0x2faa403c95f100d 0x257c3cf4beb92be 0x1ff64af87fc8f3f 0x34c210bc95f042d) (w 0x257c56e4d3192be 0x35664af8d5895bb 0x34aa68cc95f1a31 0x257c0704d2b92be)) (q (w 0x342e4af8d0a81c3 0x3ae2664c95f1991 0x257c1714eb992be 0x257e2aa85a685c7) (w 0x6ca7a0c1d30415 0x14f44874f439786 0x3d1e3bc8f109e8b 0xf042cc8c1f171d))) (q (q (w 0x3d2e79f84829e93 0x1fb63d087ed02f5 0x3c1c7a6c80910f1 0x2ae655c82d69e9f) (w 0x5a40b5804b0f45 0x3c1c06f814901ae 0x12f424187ff10ee 0x18d42da85b91e7e)) (q (w 0x210455988390faa 0x1d3c1f989e10097 0xf042cc8b111486 0x30c0b440d79e92) (w 0xa0c56e41498182 0x1be4749416b9a2a 0x275a141c8fb1226 0x20e40258a571d32))))) (q (q (q (q (w 0x2c447a480d707e6 0x16641e0874f1486 0x35e53783148097 0x17140ea860d0bf9) (w 0x1b1c26d80b69227 0x239a4ebc65f047e 0x12e1e0804b1ad6 0x35ae12082350d8d)) (q (w 0x32962e186711949 0x1ec603a87950f61 0x3a660cc87a10fc9 0x212c38486f31379) (w 0x2fac3f581c69e93 0x3cb63798f2c9ea3 0x288a7a9c5910e9d 0x120a7aac6f30dea))) (q (q (w 0x5c420c4f578f46 0x12ae2558d169eb3 0x37f268bc18d05b5 0xcc1024f039e06) (w 0x90c0b24f5b8416 0x5fc5f04f5d848a 0x3a627afc5ab17c3 0x3a6616b82d90052)) (q (w 0xe927b0c1ab0bc5 0x2f727b1c219043e 0x16245fb4f65863a 0x7345c04f678b1e) (w 0x1d925c0c30f12d2 0x1bfc74b4f6987c2 0x3dae07a851e9d2f 0x3db637286ed06bd)))) (q (q (q (w 0xc027b7c5211b99 0x244a7b8c2b7020e 0x28145214f738dfe 0x16602c845a9eeb) (w 0x28a27bbc6070bf9 0x1942fd49f393e6 0x21240e44a298bfa 0x6f45b74f7997ee)) (q (w 0x3df60de8c1c9ef7 0x2b727bfc70d14e1 0x1bcc3ae4f818c9a 0x8c40284f838ee6) (w 0xadc7bd82d7078a 0x1fc45878a5915ee 0x6343f9888f0b9a 0x389c1894f858b86))) (q (q (w 0x150c2e64f878622 0x33ec71383108a87 0x1f1c71f4e278582 0x3e2e7c281ee9f13) (w 0x35ea7c6c6fb0eb9 0x41c2944f8f820e 0x3cde3d18f369f23 0x30ae18c84451855)) (q (w 0x1a9a7c9c6ff0c0a 0x1b6471c4f958c8a 0x3aec2ed4f978606 0x141442b4f998bba) (w 0x3e7608485249f37 0x18fa6fec6fb1bf9 0x14a231fc591020e 0x38e27cfc5911c82)))))))) (q (q (q (q (q (q (q (w 0x29f45764ce399c6 0x8c42e64aed94ae 0x95c56e4231845e 0x6f40c68f8a9f43) (w 0x3e8e1bb8adc9f17 0x31227d2c67d17d5 0x7ba624c44b021a 0x19d456e4fa79986)) (q (w 0x3eae16a83f89f53 0x11565718455191d 0x48a591cb231ee1 0x23fc3a74fad8f7e) (w 0x41c1dd8e4114ee 0x30474c4faf8b22 0xadc7bd82d90602 0x2e0c5de8899038a))) (q (q (w 0x2f94414870d06e6 0x3dfc46f8a6111ce 0x179c5a740c18776 0x16447208f9f14ee) (w 0x2d3e08383bb1f5e 0xfe25c1c5910b61 0x29dc47f4bbd9b3e 0x2b046cfca7511ff)) (q (w 0xb5a7bfc3bb020e 0x3546644fb1831a 0x3ed601d81ae9f67 0x389a7c8c5911f21) (w 0xae416b4e278636 0x165433d87489f6f 0x3ee606e84308b2b 0xfe27ddc7a11ab1)))) (q (q (q (w 0x9fc0fa4fbd9ab2 0xed46a54fbf8312 0x3f0e03887a09f83 0x6ec5e44fc58252) (w 0x29dc16d4fc797d6 0x16e42b08cca9f93 0x4143d14fcb8b6a 0x1c45e44fcd81fa)) (q (w 0x1c441b5872c9f9f 0x2b727e9cadd1fa3 0x18c22d4fd589be 0x3f663868bb29faf) (w 0x3e5a7edcccb0b71 0x3e5e0838049008e 0x3f761df83b51009 0x393a7efcc5514e1))) (q (q (w 0x178a7f0c7830af6 0x592230c46908c2 0x1b3c2f540398072 0x3f8e3388bb308d3) (w 0x164c0858a771195 0x368e2b28da29fcb 0x3122086c10d1791 0x95c2f54c49838a)) (q (w 0x4140924fe7849e 0x14c0f94fe980da 0x149a7f5c1c90092 0x3fb67e687a30896) (w 0x167c29184c31b89 0x3fc6328872c9fdf 0x7c27f9c07303e9 0x20bc1e94ff580a6))))) (q (q (q (q (w 0x3fe613f8bea9fef 0x288a7fdc7110e59 0x3ff618a86ff0dfa 0x20b27ffc37105bd) (w 0xb7a416c383042e 0x3fc2800c36f0326 0x6e456e500386ee 0xf741895005888e)) (q (w 0x324470043238646 0x27cc6464c919fc6 0x401e0ee8600991b 0x1b743858d490625) (w 0xf6c0bf8224a013 0x27cc189831507ae 0x35060108d40a017 0x4036010802903e9))) (q (q (w 0x1a92807c6111d6d 0xb7a808c4bb0986 0xf1a809c18706de 0x61c0bc43c78e2a) (w 0x1d320bcc18d056e 0x3ac280ac715068a 0x405e30386830b8a 0xc62191c6fd0645)) (q (w 0xe6c4d450198dfa 0x256c1f049a9923e 0x2faa80dc9f307ba 0x406280ec28104ee) (w 0x18742f1501fa036 0xdac7db50218cae 0xecc1de8bea9f6f 0x51e0a383eea047)))) (q (q (q (w 0x2b7a1f7c6d30e55 0x1b7c6578b4b069e 0x40842ed817d047a 0x1c6463586570c3a) (w 0x1247fa4adf93e6 0x13c02281f09feb 0x33da022cff50a4e 0xc42027c6fd07ba)) (q (w 0xb7a7fac18102fe 0x3e32812c18706f6 0x1a0c7bb50278d06 0x1d7a7bbc6fb0b8a) (w 0x176a814c6fd07ba 0x181c2ed502b8dca 0x33660848cd8a05b 0xfca817c665035d))) (q (q (w 0x17148165031829e 0xf664f983d8a05b 0x2d82112c9f30449 0x27cc43d4b6193e6) (w 0x2f3e4f98bce90f7 0x2ff25b8c9f316e1 0x27cc5a94bfd93e6 0x2b2e4f98aca96a7)) (q (w 0x2d721c3c9f3070d 0x27cc6294b5d93e6 0x31ee4f98c7a98a7 0x317a1f0c9f307c1) (w 0x27cc6534c5f93e6 0x2d5e4f98b56994f 0x2e5a650c9f31941 0x27cc4b44b9793e6)))))) (q (q (q (q (q (w 0x3e4f9800e92d3 0x2eda5d7c9f3175d 0x27cc5ce4bb793e6 0x2bce4f98af2973b) (w 0x6200ac9f30029 0x27cc6c1401993e6 0x328e4f98ca29b07 0x30426c8c9f31b21)) (q (w 0x27cc6cb4c1193e6 0x372e4f98dca9b2f 0x37da6a9c9f31aa5 0x27cc6d34df793e6) (w 0x36364f98d8c9b4f 0x37b2628c9f318a1 0x27cc6f54ded93e6 0x2e264f98b889bd7))) (q (q (w 0x3b32152c9f30549 0x27cc6f34ecd93e6 0x2b3e4f98ace9bcf 0x35ca755c9f31d55) (w 0x27cc6ca4d7393e6 0x3bb64f98eec9b2b 0x3d7a7b4c9f31ed1 0x27cc5f04f5f93e6)) (q (w 0x3c0e4f98f0297c3 0x7ba4f9c9f31701 0xa2c3554b818372 0x40d61db8804a067) (w 0x218242ec01910b9 0x40de0078019002a 0x177281cc39107b1 0x40ee30f81a10cb6)))) (q (q (q (w 0x187c0d0865b0bc5 0x3c00c8836a07b 0x105c1eb8ace906f 0x2b3c5ed503f883a) (w 0x2f6e81f8389194e 0x27cc11282c712d5 0xdcc399496b8dfa 0x41060248526a07f)) (q (w 0x39ca821c6d305ad 0x5442e4e738c1a 0xdbc402485d801e 0x410c397504586c6) (w 0x41263458b56a08f 0x412e0c0817d05e9 0x2b7a826c5c30b9d 0x19142e94adf8ed2))) (q (q (w 0x5fc5bc83148ba7 0x1dac5b88a3896f3 0x41460358126a09f 0x414e14b82a30449) (w 0x3d9282ac1011c7d 0xa7c4b54f65834a 0x25ae1ee8415052a 0x117426884d30eb5)) (q (w 0x30f426b85a6a0af 0xf844f95059998a 0x6400a801a93e7 0x2d5c39f401b801e) (w 0x5fc58a8958a0b7 0x12a423a4b158302 0x417e6538414a0bb 0x3e449f8cdd15d5))))) (q (q (q (q (w 0x9ec1f8493f8202 0x41861648e9699bb 0x184c34182a30d89 0x20de00a8836a0c7) (w 0x1aa2832c3d70449 0x1bb446e50678cea 0x41ae30c90699d2e 0x3c8466c824f02f5)) (q (w 0x41b60ea8eae82f7 0x832837d0530415 0x6947778625159e 0x41961ed90649ddf) (w 0x1bfc596863d1225 0x119c163906e9227 0x18ac0ea906b1d2e 0x60474b8966a0d7))) (q (q (w 0x41a63099068a0df 0x37a430f86572055 0x3d6c0d982048c3f 0x41c62768698a057) (w 0x5f44ab8be912d9 0x38167028600a0e7 0x18f42fe50758c2e 0x41e61f18ecca0ef)) (q (w 0x1aa201fce71007d 0x164c4a7507b9802 0x41fe08287a0a0fb 0xb04606900b07cd) (w 0x32660808c98a103 0x3f8a51cc7671471 0x21bc5be889f11ca 0x421602c820aa107)))) (q (q (q (w 0x134c11282a320d6 0x29bc46e826b0c7a 0xb1c376830f0c2e 0x1e82835c6f9062a) (w 0x185c7085087803a 0x422e34385fca113 0x82a4e7c9cf1c71 0x48a846c297039e)) (q (w 0x2ec477508f820e 0x424e6be89f6a123 0x89262ac67118a9 0x2d5c7548c6f1836) (w 0x976104820d04ba 0x26d2209c1710825 0x1a446ed4bf597ea 0x12b43354c1b8c2e))) (q (q (w 0x2f247b34ea98bba 0x694585825ca12b 0x425e11486a684bb 0x2c1a84cc88d17cd) (w 0x89284dc6f30ece 0xbcc17c82c3033a 0x21b25fecbfd213b 0x427e2c784df088e)) (q (w 0x1df45d186dd0e11 0x3e063258f809747 0x1a9a850c2530e95 0x2302851c6ab097a) (w 0x9ec1fb50a58d12 0x227c4728b6aa14f 0x19ec291886f16fa 0x278a5b5c4470b3e))))))) (q (q (q (q (q (q (w 0x10d42f150a983a6 0x1bcc77250ab8cb2 0xe5c3458bce9dcb 0x414c84250ad870e) (w 0x41a41638a6f09a6 0x148a829c1d51d2e 0x19bc2d55069888a 0x167c22385e8a10b)) (q (w 0x42be7e684828bd3 0x18940d3843b0bc5 0xfe0d3843b007e 0x177a858c1d520e9) (w 0x1d5453750b38dbe 0x42d60ea8e97061e 0x42de2dd8ab507f1 0x323a85ccc050245))) (q (q (w 0x303c2144e339c66 0x42f630b90b4a177 0x342a85fc60d1d19 0x3dc4685c303049e) (w 0x430e16489e2a183 0x3242862c4e70b75 0x21bc5be889f11ca 0x2b3c2018ef8a18f)) (q (w 0x42c637c90b0a193 0x3d9a865c6231095 0x5fc10250cd8fd6 0x1bd483a50cf82fa) (w 0x2374233820aa0eb 0x111c7ab50d183aa 0x111484250d38896 0x2adc14783f6a10b)))) (q (q (q (w 0x16445074ab789ce 0x1c9c4e688170f06 0x21ac8208124a1ab 0x1eca820c1050f82) (w 0x9e464547e18fc2 0x37fe1478dfea1af 0x413a81ac3b12069 0x8bc416457b8af6)) (q (w 0x419420a422f868a 0x413e19082ad0cbe 0x25ae190871912d5 0x43666c78b711b05) (w 0x1cfa86dc1010245 0x30042dc50dd96e2 0x35fc07746a58d4a 0x4386587822ca1bf))) (q (q (w 0x14920bcc18b02f1 0x97c5794ba99752 0x28247168a06a1c7 0x439e5be8522a1cb) (w 0x240448486151c21 0x149407c8c90a1d3 0x43ae52b8b0f14fa 0x2856307861b1429)) (q (w 0x43b64d686211361 0x225c44687fb21c1 0xadc2e1818d0b9a 0x43be72b83d8a1c3) (w 0x3312878c39b1541 0x43ce38c875d09ae 0x36fa1abc3570de1 0x220c76f4c7f98fe))))) (q (q (q (q (w 0xd8416f50f5978a 0xcbc1ca86e2a1ef 0x2f347c346e38efa 0x2c3443e50f98622) (w 0x99c34a4b0d85be 0x43f634285aaa1f7 0xf620bcc17905b5 0x197c1f050ff8cbe)) (q (w 0xe641ca8ebaa203 0x6ba881c5db0bba 0x43fc55f5105847a 0x1a1436550ff9dc6) (w 0x1c744608d851b4e 0x3aec72a896d0e36 0x195c2ed85dd086a 0x230272ac60b0b8a))) (q (q (w 0x2a842588ebb8aaa 0x43cc3488ca7157e 0xf64662ccc51bfa 0x177a72bc96d1cae) (w 0x177a817c5db205e 0x3aba883c43b035a 0x2b3c1055109858e 0x1a446fe4b0b9616)) (q (w 0x442e34885fc9bfb 0x10ee21d81a71ce5 0x44365878a7d1fc5 0x1802887d0651371) (w 0x4044a75077a0ee 0xe641ec8dfca223 0x19a43a04dfd994e 0x3b067609064a227)))) (q (q (q (w 0x64007801510b1 0xc840e6902aa22b 0x445e60282dea057 0x369a88cc687194d) (w 0x113c87e4d899b12 0x418e32f9062a1fb 0x1bec1128be12215 0x2db621a8b6ca217)) (q (w 0x1a1c34284950449 0x1b9438d871d01de 0x89288dc65d0cbe 0x356c3a1911d8cbe) (w 0x447e39f86e50e3a 0x403a6b2c60f1ac9 0x118e5c9830908c6 0x448632f82370d89))) (q (q (w 0x391a06bc6ff01ad 0x307c16d4e478d0a 0xe8c3458de6a247 0x1a34361512596e2) (w 0x44a65618c1ea24f 0xf843448ebb0ebd 0x1cfc32f865d1bce 0x1da438c896d157e)) (q (w 0x1ab46f34abf8dfa 0x1b7c75f8c6a8d5b 0x186c3bc86570dba 0x3e6411a85dc9d77) (w 0x1c6c2b987409d7f 0x42160da90848ae7 0x892356c65f0d59 0x44ae372871d1ab6)))))) (q (q (q (q (q (w 0x437a70cc6071c31 0x16aa86fc6e50e16 0x1a446f343098612 0x1a5634a8c3ca25b) (w 0x18da627cc4f17cd 0x301a31bcd2f176a 0xc5447381b50ff6 0x1125dac6e92012)) (q (w 0x3f72022c7f310d6 0x2d3470050099016 0x3f6a898cf7b225f 0x2dfc2924fdb900e) (w 0x44d60368126a267 0x330a34ad0f30d29 0x8f42f0513781fa 0x44ee13d9044a273))) (q (q (w 0x312a89ececb0f7d 0x353c811513f8d22 0x45061dc8d4f877a 0x12da7d4c6731f51) (w 0x10d42c184f5012e 0x11c6a745838cc6 0xfdc60381f506de 0xa2c42187fb07f2)) (q (w 0x61c16b4663831a 0x44a68948b8e9a9f 0x29f457b8c1f05b1 0x307e1f888391076) (w 0x43f2855c61d2155 0xc9c03d50fd8c22 0x16963b585a480f7 0x356a5d1c32f1745)))) (q (q (q (w 0x18447234d5b8dfe 0x1676281859c9c8f 0x3cda7b4c6fd1ed1 0x6045bc4f378842) (w 0x3bbe1968eee96f3 0x2ff285ec3292179 0x21c01f4bfda096 0x450e3b9884a807f)) (q (w 0x42725edc32117b5 0x183c88d509d9b52 0x44963b49124a237 0x3de2356c6b90d59) (w 0x103c8644f798842 0x434630c90d0a193 0x434a7c0c6331f01 0x1e0482750d38842))) (q (q (w 0x3ea631a8fa8a09f 0x2fb204ec51b0139 0xaa44eb4bed8386 0x24fe17d893e93af) (w 0x25aa0bdc00502f5 0x184c829496b8eda 0x8b60c6822ca0a7 0x42b2802c4212009)) (q (w 0x34bc5ea50ad8eea 0x436630990d897ab 0x19a28a2c3a101c5 0x110c237846d211a) (w 0x36a41618225095a 0x38f400482410362 0x1d04377851f0bb2 0xbe42c082f30dd2))))) (q (q (q (q (w 0x7f22ecc3a101e6 0x13c44eb41fd9bc6 0x24fe3a2893e89e3 0x42b24ebc1011c85) (w 0x1bd474d4de38736 0x3a6e6078e229c7b 0x2de2846c6271d25 0xbec8398b150256)) (q (w 0xf843328da08257 0x3e1c0958d8d1942 0xc7c1668767190e 0x4472095c2c10df2) (w 0x2dc439f87430e3a 0x13b434686ca962b 0x41ce22884748d1b 0x8b2856caad1ef5))) (q (q (w 0xc6288ecb0f184a 0x3f5a8a3c6dd0dd2 0x3dcc596905309a6 0x19dc3388f369faf) (w 0x45260dd8f36a0a7 0x379a8a5cd9b0bd9 0x1da44b68abf2092 0x2c943df4abf9aba)) (q (w 0x448e57b9122a093 0xfdc331883b11ce 0x45360c683c10516 0x448a8a7c18b05b5) (w 0x448e41c883b14fa 0x11d2894d12907e5 0x1b5c614515180ae 0x11d24e7c107139e)))) (q (q (q (w 0x25028a9c12700d2 0x1a240078019002a 0x45563b386f31696 0x19828abc5870b26) (w 0x3d9c5575159871a 0x2f243d188551d9e 0x18243478dda90ab 0x44cc798515b8b8a)) (q (w 0xf92899c5a10216 0x19e4645515d869e 0x20e40a38168a2bf 0x51e4138a590fb6) (w 0x29c25a3c101168d 0x3b2c41c446988d2 0x3e5c0934a7187ee 0x296452b87c322c3))) (q (q (w 0x201a8b1c839107a 0x42728b2c28504f6 0x448439e516796ae 0x3b8c34183e10cbe) (w 0x1802890c7190ed2 0x1bb41895069a0d2 0x3af470c51698dbe 0x418c1f04e198b8a)) (q (w 0x279a75ec7691dc6 0x3de24f3cebd0306 0xebc3a74ebd8976 0x16ac376866f0632) (w 0x149422280f90c02 0x1bfc52b8a7d16d2 0x339411250638b22 0x1a0c63b4ce596ae)))))))))) (q (q (q (q (q (q (q (w 0x31de0bf818312e2 0x1a1c75680591ebd 0x3c2164ead843e 0x1cfa8b5c0150032) (w 0xb1c885516d8dca 0x7541f08eaf0dda 0x244e1358912a217 0x84610883631d31)) (q (w 0x28da0e4c8510391 0x14e4507516f8a72 0x3cfc68a85b8a2e3 0x1f1c5598d351dbe) (w 0xb6c409881b14fa 0x263450d818d22e7 0x18028baca27134a 0x60c4b690fd1886))) (q (q (w 0x45de308801302fe 0x45e686d810106a5 0x2a7c8bc8539129d 0x45dc890916f0b22) (w 0x45d28bdc6110dfe 0x1b4421185030a72 0x2a7c2c8917b0db2 0x1bfc8bb912122de)) (q (w 0x23ba8bac69b0c22 0x14d48b8517780e6 0x253a8bad17522f7 0x418c409517da2f2) (w 0x2c541b081db05be 0x45fe37f8581223e 0x3cfc2dc858b1d79 0x295c559904116d2)))) (q (q (q (w 0xb7c409881b15ee 0x17948bf892506e2 0x45ca75ec9f10b22 0x3af436c86d10a06) (w 0x25f44f689f1031a 0x164434d899913a6 0x1d2469a8b409d7b 0x239c79f8d2f1492)) (q (w 0x2d0621186d11116 0x3af68908ebd13f5 0x3af675e877913ed 0x27aa820c537146d) (w 0x45ce4fb91218a6e 0x283a8bfc537129d 0x3af48b951818efe 0x2bdc4478b0c9d7b))) (q (q (w 0x436c4a74b0d831a 0x45d46b28ebca307 0x45d4480917512c2 0x26e419d8e3c9d7b) (w 0x2ed275ec3eb1d7a 0x1c640918a3701f2 0x1604586873f0f82 0x2cac1b083711266)) (q (w 0x286c517907d134a 0xfac29c8343131a 0xd4c0914bb58dfe 0x21cc57b8fc886a7) (w 0x436c08086630f82 0x28b40c68a0512a6 0x17942908a33143a 0x254e89183f68cc7))))) (q (q (q (q (w 0x3f4516d0b905b5 0x34d45ea4a338576 0x404c16d86d317ab 0x1f2457b8a7d1116) (w 0x448e0c687c10f7e 0xdbc6ac8fdd12a5 0x308a8bac18d06c6 0xb7c1da8af71ab2)) (q (w 0x1c43d091752252 0x289489181291fd2 0x634519859113be 0x2abc1b8856c93bf) (w 0x108421184790902 0x1b403888530f42 0x2cac31b8c2722ea 0x63451989df0516))) (q (q (w 0x404a23cc5910e4e 0xefc7ee90451606 0x164451989530f42 0x2012240c07100da) (w 0xd4a31bcfdd22be 0x307a1a9c50501fa 0x1e847ee863706c6 0x1b40388481030e)) (q (w 0x61e2c883530516 0x1f1c4208b491291 0x18da4efca190516 0x4a2581c36306de) (w 0x285c50c89df030e 0x1794331847913b6 0x254c1e089388cc7 0x277e42d89910046)))) (q (q (q (w 0x12450cca4d0245 0x277c3d04a4d820a 0x26444c389791606 0x141a4efc98b10b6) (w 0x236e36c8a4911b6 0x1e8446d91791271 0x277c13d83ed208a 0xd4c4c5898712f2)) (q (w 0x148442d8a4d1322 0xb7c0ca82e287db 0x3ccc56e42e3a002 0xfe426f86a1050a) (w 0x2acc41d8f3f0b72 0x204c40d8af714fa 0x44a41da83bf05c6 0x261c4bc8a4d07da))) (q (q (w 0x262c290885b1322 0x1a862a5852287db 0x236e428880b1d9e 0x14924efd13b1605) (w 0x202c46d854b020a 0x29367ee912891b7 0x16e426f88db13be 0x222c80085b51e7e)) (q (w 0x1efc3e48af714ae 0x262c1f681290f82 0x261c4c1899110b6 0x14843b3866312f2) (w 0x2bdc79743ed8bca 0xfdc1278ae28cc7 0x4114331883b0fe6 0x1b403886430f42)))))) (q (q (q (q (q (w 0x1c645198c27147e 0x6341458b2b10b7 0x263450d8a2f0f22 0xfac1f68a2713c2) (w 0x414c57643ed8b5a 0x16441fb8c8b1072 0x260c1e0893a9307 0x268c145806d00e2)) (q (w 0x137c46d493b934e 0x2b4c2da8f3f0c6e 0x22e444590df202a 0x1f240c48a5714fa) (w 0x4a461387bf0f8a 0x26842f283611276 0x16441a9828b132e 0x1a8246dc9a3134e))) (q (q (w 0x3f3426f8ccb1e6e 0x2d64559818f0b72 0x20f4420810514ae 0xfe43fa8bbd1072) (w 0x269c2c8835311b6 0x267c4cb87670516 0x26944d189731342 0x3af45da85e507da)) (q (w 0x1a8623c89ec87db 0xdc439f85811249 0x27b459588db86c2 0x27da4b9c7191277) (w 0x27ec4fa89730ece 0x26642f2897d0d42 0x198a1f6cebd07da 0xfdc241883b0c8e)))) (q (q (q (w 0x277c7ee859b0b3e 0x276450987a10f46 0x2cac1b7828b1416 0x309c03680710a6a) (w 0x260e145818d1466 0x24ca4c3c535141d 0x265e1b083711d16 0x26024cfd17b22e5)) (q (w 0x267a4d1c98d0a6e 0x1d9c49d43ed87da 0x1a844fa89fb0e32 0x28da350c5e50c2a) (w 0x2cac0c6828b10b6 0x278450d8a2f08f2 0x1a862f286a1144e 0x263442dc61512f9))) (q (q (w 0x18544cc46a18d42 0x1a86350893b934a 0x260a4cfc6152241 0x28bc5078b2b132e) (w 0x1a844cf8a1b0c62 0xfb449d86a11346 0x11c0e543ed9d7a 0xb6c34e8ad48397)) (q (w 0x2bdc3318a7d0e8e 0x6343f987f10ff6 0x301c0e581f48c63 0x1ff441987e90c62) (w 0xdbc4a983bf042e 0x634595914d06c6 0x2452318c5910516 0x23c42c086311472))))) (q (q (q (q (w 0x242c595836106e2 0x1c6c4ae46318bca 0x18c429b89048d3b 0x23e447b8907121e) (w 0xfb675e83ed1222 0x26f458286151359 0xcec29b89af08f2 0x25d44d8899311f6)) (q (w 0x179475e83ed1372 0x3ccc7ed43ed87d6 0x2bdc53e888b2026 0xefc3e087bf0f92) (w 0x61c6458129076a 0x3bfc67641878b22 0xa2c0c344798cae 0x236c3ce87f4830f))) (q (q (w 0x61c4fd87190ece 0x27d414589d313e2 0x38ac337853908f2 0x1a8629c91728c63) (w 0x2302318c3ed0c62 0x1c743a3ceb50a16 0x312c2fd8225089e 0x9045b686ff12da)) (q (w 0x171421b85db1676 0x1d1c11247f18c16 0x28dc38c913f1c92 0x28bc3f8866f030e) (w 0x2cec2ed82410cae 0x17143058b6d086e 0x27dc4b689e1144e 0x14d44fb47479372)))) (q (q (q (w 0x1d1c47cca0f0fe7 0x26321f6c3ed0c62 0x2a441f686319776 0x41ec2dc43ed953a) (w 0x29f461f82da8e8f 0x243e445887f17ca 0x43ca49dc3251359 0x41544a1495387ba)) (q (w 0x16442da888b0f92 0x249488a895313f6 0x157c2c0856f0afa 0x1f043ce81229307) (w 0x1df44f68983161a 0x14e44cc89bf135a 0x270a4c1c6f507da 0x1c2429b89af064a))) (q (q (w 0x1e2639387890dea 0x1a824c9cb0d1795 0x220c09149839306 0x4044cfc5b9132f) (w 0x216c70849a38b26 0x25d44bb83250efa 0x1df449d870890b7 0x260c30485391526)) (q (w 0x216e37a83ed10b6 0x2a8249dc5811c9d 0x1df487449779bfa 0x216c47d88fd064a) (w 0x447a42dc3ed0bca 0xb7c2da83610abe 0x1f043e48af71116 0x25b46b291830dfe))))))) (w 0x23f6517818d20fa 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(23,515044718053547161499015979150),(28,66498188942734347585355909),(31,76171182104311845520310405),(34,15348082927576656674823),(37,4685909879624235917343),(39,1148557008100139191),(40,886396201694690895436865437737),(44,963883583378350217),(61,8560113501852780404871),(63,62870046267194771252543621),(78,66799497952345728448790661),(81,14462598659849064669190),(96,314474553079777614694311190581),(99,837771247731761301),(103,75868175800576053846638739),(107,71939646596753318401589398),(112,19949194611137382822494212),(113,846777897163399315),(119,9187550532977523703905),(134,119989097627488584571437060),(140,117659959230615),(141,1121500773102297223),(149,631425893781149059775532015784),(163,6308062139110387334531966749032469),(164,10551960982613777358867),(174,66498963579883003948712076),(181,152464114477142015958780054190553332850734),(188,28320028710927873761723731219455199240286527176710),(189,93702598165064096694992915),(195,1416251146015577951320248078331387962582048788),(199,10920927381589449711621),(203,10773132750418941878276),(204,10773348923201055662084),(205,10773348927599370608644),(215,810742502202318980),(216,1026915284316102788),(217,1026919682631049348),(227,10846928735012546469894),(228,1824013929413140486),(229,10847144912193109417993),(239,819750800968704134),(240,1035923583082487942),(241,1035927981531652230),(246,11843025890646184722440),(252,15790975927630359339028),(254,140754468380829),(255,6936791021115222950025),(256,900803498021822473),(264,51177306242107358681032419525148164102),(267,1806001728584532012),(270,633898146676441616215547707565),(272,1855551772463710237),(274,102266259734690),(278,7261835529744121302002566739337220),(279,307041168638461097597651427356),(280,1603336999258267693),(281,126034501461787381667758092),(292,1657386790648406055),(298,1396146124410445839),(301,128452426897000134244352014),(302,76473118411300978417803400),(306,13825794191),(321,616566985904869154411413684248),(338,633883637721724649017456173201),(345,8855301951524280041616),(357,837769598330101906),(369,51177428023221085793878941840464576518),(370,176473294159880),(383,11437445232199360462895),(388,71939646596761015520010423),(391,855785096552431766),(395,2892073),(401,9408708772937214402710),(408,101715093651496),(410,3121461),(412,616568497283720817802066059390),(422,1270082716897075218),(425,423386195406520339),(427,9224480046622017315003),(429,1108009767241474203),(430,14020088513050473570349),(438,1711436584052023325),(451,869298643609600157),(462,8449437548707872874653),(467,1135012671898681500),(468,77078282130749907755303060),(469,1135011022027219100),(470,38388006967749042118574128),(483,1720444882952609823),(490,120897230824728158263427102),(492,1148524020670759074),(496,1148522920622260386),(499,628947895979257966596365402260),(502,5132021612429883136207713720516628),(503,1711436585126035507),(506,1715907196317302832),(521,58337681405931764137042065),(530,1878056574447427625),(531,887298196832829572),(532,896305396087570564),(533,950348591616016516),(534,124804368744580),(536,178125984538628),(541,1040457421494231173),(545,1026932878649892996),(550,13503584176538181550126),(554,33249260523574189116170278),(557,963883583378350214),(558,1035945575865442438),(560,8707894637619850805385),(561,348491517758056674844917658781403451941037),(564,945894393560868001294238335014),(572,76473745654668521815572648),(575,1513271053555212304),(576,11601851317853579094846516602816652825531158528009),(577,15053020595190753755202),(579,923326993851793540),(581,77077913371520365246292130),(582,932334193106534532),(584,1261037034399662085),(585,986377388634980484),(586,119860593524899),(597,1153060606586691772),(601,68916889231294380517785732),(611,13209454080476299665487),(632,626470506219255790949660500104),(636,77380144857962415681773744),(643,11363649242107861958661),(661,1153058409375260853),(663,122608969900183),(671,1657454962584436784),(672,1661854653530554376),(673,32644723813277031559643172),(680,1873550777609060432),(681,124826092304153396034289690),(683,1144052860663341242),(697,1139540462795194525),(701,9408979012004332454045),(705,9335083938325132976273),(709,1585336894333083677),(710,1585320401323122719),(714,14093884496543895789647),(715,1585320400517718047),(718,1540281106178498585),(722,9408979023553701355727),(724,139653010940118),(725,1071984270166769830),(731,12986944728738600427537),(739,15436906723),(741,34156213174253781957345348),(745,13134644792563807584292),(748,139100570427549),(756,38387453520385335926317078),(761,5192928283521324121560996096958642),(762,163279154626568),(763,1771072099553237975048),(767,1148554810352246968),(769,1148557009912176828),(783,77380587593330983257538729),(792,1376296),(795,8194407950801318875095517500932140),(797,623994324093810174514053849224),(798,1144046262788087982),(799,38386973832963681350451225),(800,594282856124500891624589729940),(809,1639378441399312433),(810,13429788191944442740780),(816,8412562077158187901096),(817,15385071001762416369684),(820,1080994217999302828),(821,1135039063399170220),(822,1135037413527748780),(831,13503521126143398363182),(832,8560158544446727987336),(838,77380144830928721678827695),(842,633902378470275652120437309614),(843,1144046262788145326),(844,1144045712428351662),(846,77380587588826833874542796),(848,2039904),(850,4169459615997507649616),(854,77078356138431724882682018),(877,32039854985043497856811012),(881,76473745681688467896443048),(907,10920936384940078211079),(914,1144052860663316666),(931,4169459609949992255536),(944,1153061708313116862),(945,1035927976699158551),(952,1148554809748234424),(964,76473745614136116242808886),(970,1751936540138848260),(971,38388006895662306659917849),(972,1769950938648330244),(973,16913473660),(974,109957001453591),(975,1751958533056086060),(976,1823994134176776196),(977,1842008532686258180),(978,7748447747163028619411),(979,15385147558008749203476),(980,2398346971949840908296),(981,226505905651804),(982,1445717610041311280),(983,66497856748212035271245852),(984,19948751844240868136501252),(986,3350797),(987,15237582613718174720022),(988,3481873),(989,3547409),(990,1612345298225864751),(993,3449113),(995,3514649),(996,3547417),(997,3219739),(999,2892061),(1000,3514653),(1001,3547421),(1002,3383583),(1005,3514655),(1006,3547423),(1008,2400521),(1009,10810269458237556883522),(1011,3350821),(1013,3252519),(1014,252559716987521837668862312452),(1015,3350823),(1016,76473708747669575514529975),(1017,2031841),(1018,2398346971949840908308),(1019,1441220604597764125),(1021,3547433),(1022,1769972931565568044),(1023,14352044320389790793794),(1024,15237911378141716725785),(1025,14499618272979467206722),(1026,1819512527466643500),(1027,1842030525603495980),(1028,14794766178158820032578),(1029,14942340130748496445506),(1032,3350833),(1034,2924887),(1035,141295700901952),(1038,14056905428455328612372),(1039,10367317894894614470681),(1041,3449143),(1044,3547447),(1046,307041168638452088749129302044),(1051,981897982156013608),(1057,3547457),(1058,3252549),(1060,3252551),(1061,1153058409375260841),(1063,3285319),(1064,3318087),(1065,3318109),(1066,1182078346846582415396479841600976602513063940),(1067,1878068121400131634),(1068,109960961769604),(1069,5132066193685544403935230737956884),(1070,1135026966690889852),(1071,819735405523927094),(1072,1035908187637710950),(1076,633901771793477300343650123924),(1078,3579091736498750930966),(1080,1044961022799282309),(1082,981897982155882520),(1085,8523251547150365327510),(1086,107605761626495690282967060),(1089,2892057),(1091,76473745654672370307825840),(1092,13134568224770857803817),(1095,3416421),(1096,3449189),(1097,3481957),(1100,14020088513050473963580),(1102,3449191),(1103,3481959),(1107,307042076661112988414421516332),(1110,15385039458423552778281),(1112,15053047628335000698926),(1115,1337631218984419376),(1116,3481969),(1117,14020097521897922011165),(1119,38388006967726499579748405),(1120,136354073264332),(1121,4612194980714980483113),(1122,107605761626495690752827428),(1123,8892375604550803497161),(1124,4612194980714644938793),(1125,11437373174605322534943),(1127,14093884496542821785631),(1128,8560329705973257527462),(1133,77380587633847426582290485),(1134,8560329705973257527465),(1148,2031712),(1150,23386847579160553970993893359331344559323182473236),(1151,115767265224433358701256726),(1158,99516138307731),(1159,106692389549433386508255252),(1161,628946084324734182053226406057),(1166,84122639171612),(1169,9445872513899875238061),(1181,1153060608667033757),(1183,631405037375556232685008658455),(1184,80273342496798),(1193,77380661434359818600587447),(1198,77380587633869427754893516),(1199,1008928926910300366),(1204,77075810226508334890238102),(1205,5172640911275706999898107370815640),(1209,42540468506032815138206957419362590740),(1211,9408979015305954599074),(1213,59152694578462176571797440854736879652),(1215,1126035161940942995),(1219,16644644960),(1220,1265544484197122068),(1223,2398355985748044693540),(1225,5192923322689352590770411141234696),(1226,4612235510914549719069),(1227,194065480204308),(1230,1603340847750209572),(1231,3579091732646768853012),(1233,3579060207449779937300),(1236,9334903781686459678748),(1237,633902378470275642222282490038),(1242,14020088513050473963612),(1252,12987016795678822875185),(1255,31133049957879182753316889),(1256,2271904730338006202848682145497134),(1258,100617462030469),(1259,3579082729299630088217),(1262,109963377123391),(1263,1000293939306801620495058313269),(1265,136349240836228),(1266,1603420021110743107),(1267,9408979020804250853545),(1273,77075810226505036154028182),(1279,141304224751742),(1281,1441187618913329169),(1282,139652338819167),(1290,1121528814003601508),(1292,3468379737509561810964),(1300,9076870068535266394247),(1302,1955580071587468197908),(1305,3209972179398599802899),(1308,1148557009912299708),(1309,1441187618913443871),(1310,12618036870511105556559),(1311,76473782579684604398510133),(1312,1148524020133961878),(1313,1720444885033271358),(1314,14093884498192558907423),(1315,6383316631413488566420),(1316,1720444882952806462),(1317,71637304344289428509073540),(1318,8194407948685255838305009107566612),(1319,3468379737509561810952),(1320,3579060201952221798408),(1321,108313439240333),(1322,12618009843414641926169),(1323,3383639),(1324,3383607),(1325,2547993),(1326,2287643992258225815572),(1327,38388006895662306190114838),(1328,3416445),(1329,3121505),(1330,37783433354953239219109968),(1331,4612235516962065334364),(1332,4612235513113774637133),(1333,34156139337704901708029969),(1334,846777897163571333),(1335,1071984270166614182),(1336,28412966787180675398500377),(1337,13023973324872827199510),(1338,12655038443398636167190),(1339,1540282755446104086),(1340,11437373172956055117855),(1341,1153061709319864540),(1342,3383679),(1343,3137917),(1344,38388006873161902521286687),(1345,38388006967746293205270608),(1346,11363464594523139842073),(1347,11363568183911840456729),(1348,1148557009912430812),(1349,9335174030110769250488),(1350,1612349146651205702),(1351,16711581748),(1352,1474612),(1353,16711680064),(1354,1572928),(1355,2031769),(1356,153),(1357,16711352344),(1359,24),(1360,1148557007965921468),(1361,3121473),(1362,1148557007965921461),(1363,1589822351347335190),(1364,4686022494356415168604),(1365,38387896287281850679541840),(1366,2548021),(1367,3579091739247999860806),(1368,1153060609605869629),(1369,3514721),(1370,2892097),(1371,4169401061503622692881),(1372,1445688469291941924),(1373,1400648624526098452),(1374,115465033918161135642271766),(1375,9408979024653212639413),(1376,14093884498192558989367),(1377,3137857),(1378,1148557008301686972),(1379,2398355982998929981462),(1380,16711745622),(1381,869298644079460514),(1382,1112492474403037332),(1383,869296994543542434),(1384,77380587593332631719485585),(1387,38387896287284599861264464),(1388,9445872508951536042172),(1389,226505905651792),(1390,262470492037476332793191841836),(1391,77078356138427326098120900),(1392,9408924976506190790818),(1393,10920927384338698674214),(1394,103366442524819),(1395,896315842521899142),(1396,9445872513898734166197),(1397,9408695262688423854230),(1399,1153060608666992797),(1400,5192923328738667914020240177209492),(1401,77380587498732848208527522),(1402,9076843046387410083975),(1403,3416373),(1404,1139543210634780829),(1405,623979815286658158755778363540),(1406,8781695141206178586793),(1407,7010591510958125162646),(1408,210560839303216),(1410,1148557009912398008),(1411,9445854497302006636713),(1412,72846340790327503502999688),(1413,70124818818631641123307656),(1414,1032519373351505834276999733268),(1415,3383655),(1416,1720444883154198590),(1417,950360688727212182),(1418,77380587593326032367927453),(1419,38388006967750141026107440),(1420,1121499673590669445),(1421,115465033918152339079282710),(1422,85838345315539249942134796),(1423,7932928714643804045462),(1424,38387896287284599256899625),(1425,26296534932603932728795161),(1426,1860016886029533206),(1427,37783433305389451108917273),(1428,37782916823603376103587876),(1430,1040457421293019305),(1431,38388007008281438160666684),(1432,1400652473018236948),(1433,4612235510912603635741),(1434,2531625),(1435,138555176222816),(1436,2629929),(1437,1044961022799585444),(1438,9076816018191502762162),(1439,1108009767845454002),(1440,8762315419401186631636537515335745),(1441,9445818464106941358256),(1442,3449175),(1443,38387896170176713347817497),(1445,9445881522749001547998),(1446,3137847),(1447,314473646016451012195346997273),(1448,9335174032860353331369),(1449,76171182117838041390874820),(1450,569516195697485668369336287366),(1451,1139514621721690274),(1452,3449129),(1453,1661854653530554404),(1454,626453277144609765429198618758),(1455,1589839396126556220),(1456,76171182117838041390874757),(1457,1387141674270367780),(1458,940942028867029695485570416676),(1459,828762948898160788),(1460,12618144956902162448454),(1461,4685936913318104653886),(1462,9335097462319832735945),(1463,1396149973036736550),(1464,1139514621251829917),(1465,13134545706772720951337),(1466,4686022487209388245054),(1467,38386973832971928358608918),(1468,9076761955752708694168),(1469,9224480046622017282231),(1470,3514711),(1471,2810167),(1472,10920936388789107236900),(1473,12987079838376689066064),(1474,1612349146651058246),(1475,4612172460519632535612),(1476,633898145016018457555637633181),(1477,3579091739246523301948),(1478,15237506057473788264470),(1479,2398355985748044693524),(1480,4612235510914550038588),(1481,9445818464106941382829),(1482,188572754493532),(1483,633883637795502616463772221585),(1484,40877493286893088974928084159380529160),(1485,1400671166997774358),(1486,633902376256405123706014400657),(1487,1148555905367113890),(1488,4612235516959917588540),(1489,9335174025162362724533),(1490,4612235516959917514800),(1491,8117414155484147056661),(1492,28412966863738020437475350),(1493,28412966809694825110355993),(1494,16711598134),(1495,5192923325110599020957758645354656),(1496,17047691390),(1497,14093884496544566927454),(1499,633883637721715641268445642897),(1500,13245334269153927553118),(1501,16711483432),(1502,3579091739246523285552),(1503,175933739245628),(1504,2039894),(1505,139650863194285),(1506,1585329197751713809),(1507,193528073035868),(1508,1787965337157812228),(1510,9445602263833815408807),(1511,633901471333153050184327233708),(1512,1080989268317282413),(1513,1261030437330010129),(1514,63477776521383864667660945580599287852),(1515,8892402627796626964589),(1516,153941761531924),(1517,77380587377132908953485472),(1518,846777897297813668),(1519,1121523316177813670),(1520,1040433780048076967),(1521,117657945956485),(1522,3547445),(1523,1603340847884836900),(1524,1121496924677243028),(1525,1783483730447679532),(1526,13209264929289064030255),(1527,9408965512754617892927),(1528,1711436585126035539),(1529,1040441476292984872),(1530,940942028867029695485570678852),(1531,14610298737421724516418),(1532,11437373174605322436639),(1533,900799093062967305),(1534,6789217066326523355284),(1535,563012082002829357),(1536,3023201),(1537,4169450602750603296816),(1538,2531609),(1539,89464680070542517336350758),(1540,30528992813375150933442568),(1541,314470321470415540720478142508),(1542,828761849185280148),(1543,9076694401758298259591),(1544,77078097884006443927306402),(1545,900799097895395409),(1546,1121499673590669476),(1547,154487894016080),(1548,1121500773102297238),(1549,9408961000907847622825),(1550,11437260579115939127321),(1552,2287643984011888607240),(1554,3481897),(1555,1771072098453726330888),(1556,26297162157928486757777430),(1557,6937193211099269804917620864696407),(1558,124827789418116226006450201),(1559,1261038134985170951),(1560,2398355975300804935697),(1561,74960337620641672521244806),(1562,2398355979149095649300),(1563,9224227824150620070042),(1564,11437274089914821238809),(1565,1153060609606516893),(1566,9445881522749001547966),(1567,1720444884026638387),(1568,1121513968785481862),(1569,136903023714438),(1570,66497856833789775383339156),(1571,120960373129285),(1572,13209409044479287418887),(1573,8781695141208258961583),(1574,2535581006945598197911548173189161),(1575,34156213174254881670037540),(1576,77077913200372033191690400),(1577,633883637574137181230851162269),(1578,13208440781556264263750),(1579,2924825),(1580,9076870067985174544455),(1581,63477573991950504935607605853692813334),(1582,633899656173292975843179880608),(1583,633898145016036472505312231584),(1584,8523251547150365376687),(1585,1540347076876484630),(1586,15385147566807594008612),(1587,9408708773487305965734),(1588,20828717869472982687118714755260691850276870693004),(1589,9445872513900143747260),(1590,9445881518900173889726),(1591,1022420481855627428),(1592,1022418282630906004),(1593,77380661420849018577494191),(1594,1067447680156934276),(1595,1085495069048594558),(1596,8449626707038779580580),(1597,77380144655275140729553056),(1598,8523224525002509566087),(1599,40878608940755437874414784485063458950),(1600,9298023808193663434908),(1601,8449437547608159715461),(1602,9076874545743393079471),(1603,77380661434325732129390767),(1604,9076626847213997645974),(1605,4685968442362645954608),(1606,626473526762809314453939830934),(1607,1612349146651205670),(1608,7748766889280406320438368174661726),(1609,13577375657532561612848),(1610,1080943079768596521),(1611,66497856797758229383905413),(1612,38388006850641155605127193),(1613,8855301943827497287845),(1614,1116971876787560489),(1615,9445872497403912102053),(1616,633902378470018916152197423266),(1617,77078097884015240020369570),(1618,38387564200851427920691238),(1619,1139516821281816738),(1620,77380661335251488196714671),(1621,1720444885033402430),(1622,14093884498192089227295),(1623,633902378211998707192077582498),(1624,1135017067729657917),(1625,767600205018338591858888204310),(1626,4686035992508765700127),(1627,14093884498192089202719),(1628,125355601207437),(1629,846777897163399205),(1630,1080994217999302821),(1631,1080994217999442085),(1632,633901773785977887723682726069),(1633,2150190453584585897409895756611588),(1634,5192928284428571956169065000059042),(1635,633901773084911518939671339176),(1636,3456759802610970293228846808983953707041439748),(1637,123314603042287727034376258),(1638,13577312605488041033805),(1639,1261023840260128773),(1640,13208364209366676987945),(1641,1441214007528095785),(1642,1117003218305556617),(1643,4686035998008270356542),(1644,1396163717401862163),(1645,1396149973036507155),(1646,11806425149670295044143),(1647,869298094457921700),(1648,1080994217999442092),(1649,846844681832268996679970267158),(1650,77380587498728999716487330),(1651,1261038134314082312),(1652,136347965186103),(1653,2031702),(1654,76473745654667421699965096),(1655,9445881522749135503548),(1656,136347965202495),(1657,14942159953224739758086),(1658,13208440776058035019846),(1659,9408979023552426025150),(1660,53199119357155448965939336),(1661,9076667383459068944534),(1662,1585329197751697485),(1663,11437553313092724842521),(1664,136347965464671),(1665,3137817),(1666,13134644792563942072388),(1667,208924121587772),(1668,14020097521898996146236),(1669,421971072472991200474520751223060037877782),(1670,9445602263833278414911),(1671,12987016794579311231025),(1672,1148557009039663292),(1673,614076294861681134167680811156),(1674,277330608654923736974124138512),(1675,11363649242107862130708),(1676,342311506240749574),(1677,869298094457921684),(1678,11252991316006586122306),(1679,1139516820879220884),(1680,178126320082948),(1681,77380661380308928101482672),(1682,1603340847884836932),(1683,9445881522748330090677),(1684,1139516820879220900),(1685,168797668150216573936684183442075429158916),(1686,633901773084767401552370876584),(1687,210015244607582),(1688,519972560299795235629690440237428496515116),(1689,1153060609606778989),(1690,14094897809210108289103),(1691,114861087508179586625601596),(1692,108312969494662),(1693,1441220604597854239),(1694,11806479217057159716926),(1695,1144046262788169902),(1696,1333088032240345093),(1697,7932969250889076744342),(1698,1265537886321950728),(1699,14094897809208564785231),(1700,1720480069539807326),(1701,1720444884026376251),(1702,11437229051169768464409),(1703,11363464594523139973161),(1704,9445881522748665594029),(1705,631425893670518123384370798754),(1706,1148557009375428796),(1707,194065480204296),(1708,14905446628855839596585),(1709,8892375605650314944687),(1710,1148557009375109293),(1711,77378373745326616365891759),(1712,4686022485558174400572),(1713,16644644950),(1714,16175145191),(1715,13577366650332836921392),(1716,9408947493957323702462),(1717,8892402627796626940069),(1718,38387896201692564689477661),(1719,2398355985746165415956),(1720,1589840494832894014),(1721,76473265944715673285705885),(1722,106115154485405),(1723,1139547059999424718),(1724,4612235513113841639501),(1725,15237433991081509568534),(1726,1117003217700716560),(1727,1720506457818873950),(1728,4685720713594532995080),(1729,42540427923886377474907663916414238882),(1730,1117025213370474697),(1731,11474446839726003904543),(1732,633901773564567400001813487778),(1733,1638486),(1734,631425893781140035533712720034),(1735,9076883578782177681577),(1736,633901773896662832675353378978),(1737,4686035998008270356540),(1738,981897982156251301),(1739,8412697195593711812805),(1740,9408961006405741690977),(1741,2941239),(1742,1265545583842869270),(1743,115759333124481663594061846),(1744,1148557009912430780),(1745,1585335794821341201),(1746,1585335794821480477),(1747,1085473625552068770),(1748,103366442524835),(1749,154487894032464),(1750,3579091732646768836616),(1751,99515802632220),(1752,7121271974300132548756),(1753,77380144655277889709932689),(1754,2398355985748178911254),(1755,1661881595122647120),(1756,1711505855499567196),(1757,1711436585126035547),(1758,209461327659056),(1759,609136625549358428175966994566),(1760,31132238211059700178690070),(1761,633902378359595187678180262094),(1762,1720444885033402462),(1763,66498484090639526938181777),(1764,1153061709319905485),(1765,6789217068525882196125),(1766,86),(1767,4685968444011913281567),(1768,108210667235642776568184879),(1769,13134644785966536564804),(1770,11437274089915626545177),(1771,1067478469435760772),(1772,86441664383096057816621070),(1773,9408961004756541432034),(1774,14020088513050138124341),(1775,309514329740872988338164064278),(1776,4612235516962065334301),(1777,5172611206156221633643797888123037),(1778,1035950524204638342),(1779,77380661434355418943291554),(1780,9445872513900143747292),(1781,76473450290564718738555040),(1782,9408924972108614082722),(1783,77380144830940816776732848),(1784,1540298698834763798),(1785,3579091739247999860758),(1786,1603411766250586180),(1787,631425893670518123384773476514),(1788,4686035998005518393373),(1789,131404995559591),(1790,9408979015304142626978),(1791,13577312604388260847633),(1792,14093884491596093440062),(1793,115457101755155197662339103),(1794,609136625549358436973267959942),(1795,4538335942979625869334),(1796,37782510954696409709248534),(1797,68915560935102388437680260),(1798,120960977502356),(1799,8892375604550803300525),(1800,1153058409375654072),(1801,1148554810352263352),(1802,1153058409979633848),(1803,1585320400987488287),(1804,596758434119240263244606505128),(1805,62870636553997930703454343),(1806,9445854497302611009720),(1807,9150490364358582894632),(1808,1121526065091354820),(1809,9187519006128649724039),(1810,9335174032860353700024),(1811,609136019684333933426464112808),(1812,140204712665245),(1813,1121527164602982497),(1814,1153058409308528824),(1815,1148557009912316094),(1816,1035925232349929606),(1817,38387896273771052065603622),(1818,3579091739248268337174),(1819,563003285842878486),(1820,12617964804669589348377),(1821,9224480049372071608498),(1822,1139547611097522360),(1823,1261037034668236822),(1824,103670074941846170930438166),(1825,3579082729299630088214),(1826,3579082729299630284831),(1827,9076883578784056991945),(1828,9408884439714182586569),(1829,9445881521099398504670),(1830,1067452079008948356),(1832,9445872513898734166173),(1833,1139548160517439645),(1834,42540427928838137595146679223640817832),(1835,633902378470284662618294362305),(1836,9187347846801680384133),(1837,67),(1838,9187347846801680384148),(1839,30528992813381748808515604),(1840,1441187619047546897),(1841,2547999),(1842,28412155085398837223964697),(1843,9335137996365948010660),(1844,71335183677961894706487477),(1845,1387141674270367764),(1846,28412044404934394966654998),(1847,66498041337256560517398676),(1848,138554573168781),(1849,1040457421158686884),(1850,1153061706366836926),(1851,11437553318590417379350),(1852,93696436884977388666396697),(1853,1135039063399170237),(1854,4685968444013859700798),(1855,62871706577752443885592712),(1856,9445854497302006735029),(1857,77380661380308926490812592),(1858,1585320401323089951),(1859,70126147164355531113824388),(1860,70126147096801536703266948),(1861,1148557008301424797),(1862,70126220762173494038659208),(1863,1950120765420961833),(1864,1148557009375502556),(1865,9335174032860353724600),(1866,140204713017569),(1867,8523224525002509721750),(1868,51177306242105847302383458256748167174),(1869,616568497025452864129841119367),(1870,846777347407683732),(1871,1031424932129874068),(1872,1044961022799282325),(1873,1441220604597878837),(1874,103374594981762691779313686),(1875,1144046262788145329),(1876,623994323909329235073576566948),(1877,5192923329041194566386265514852509),(1878,40047699464041621140919992578110488745),(1879,8523251547150365376678),(1880,9408911461862038323398),(1881,15053034108739421585474),(1883,9408924972660920205478),(1884,2576128490155799620174094440783916),(1885,76473745681695617137934504),(1887,71335183677961894102442152),(1888,76471679394125893476884642),(1889,131957436235919),(1890,1121496924677243037),(1891,4686036005155297280092),(1892,9335137998564367016093),(1893,15237433991081979469849),(1894,77380587633858430155210914),(1895,1468229559052197894),(1896,115465033918153988346724374),(1897,945889557857517472536567668758),(1898,4888650045273936086626141507813508),(1899,4612235510914549817373),(1900,1585336894333091871),(1901,1860056471401291838),(1902,1540353673946349590),(1903,1261030437329993745),(1904,950360688592978068),(1905,1148557009375518910),(1906,1148554810351878313),(1907,115457101809203891151839319),(1908,14093884498193632993367),(1909,1148554809747972277),(1910,5172638443557316751253578446143660),(1911,69218419633349396719222920),(1912,1031445275041407124),(1913,40878466961410820634091620507504132230),(1914,1337599329254555670),(1915,1148554810352263394),(1916,9076653871010986516646),(1917,70124818809616195329859720),(1918,131957302001805),(1920,138003474841748),(1921,631425893670518123384773517474),(1922,1441221704109490207),(1923,12839492372788973019164),(1924,945892588104301574292467490895),(1925,1148557009173881015),(1926,1080994217999302833),(1927,9224493560170953719986),(1928,1153058409979240617),(1929,9408965501757622247602),(1930,9408979012556504359090),(1931,9445872508950931742893),(1932,10330518992783858008070),(1933,12617996332616565071891),(1934,990907380232937620),(1935,66498668616648501276983430),(1936,1396163716931960851),(1937,9408884439712303276198),(1938,1116978477884252253),(1939,900805695770468445),(1940,14094852773211485429791),(1941,1080973868241920017),(1942,1148557009912447198),(1944,11437553330685045162015),(1945,1720444884026613847),(1946,115465033918161135172050969),(1947,3763487110841554223108),(1948,2576128491667288936085707345477676),(1949,124809335308436),(1950,1261055726500126728),(1951,193520556818509),(1952,70124486763723117422510215),(1953,76775202125622708045914244),(1954,136905304703000),(1955,1139547611097129129),(1956,77380439978821254500040758),(1957,1010265461440143036158426333250),(1958,12876304794493026664514),(1959,2515281262251981717995589676318748),(1960,262460819745340580137078677510),(1961,14093884489946423287870),(1962,136905774579814),(1963,262470492037476332790507159556),(1964,77378373754336014173970577),(1965,8560118009301034123397),(1966,8744747577974843482260),(1967,71939646596761015184359593),(1968,8707908163811694452869),(1969,864795044384989340),(1970,1031427681043259561),(1971,119687567288493311217205314),(1972,77078245444448234050519202),(1973,990907379897245829),(1974,1022421581635739802),(1975,215),(1976,11437373172956055117849),(1977,1071983720276615337),(1978,115461787683026678271713342),(1979,1148550411634647206),(1980,32040297760945562395926534),(1981,11437445230550093045801),(1982,93695551328666361425813529),(1983,38388006882169101775986713),(1984,309519165997544756919495245870),(1985,9408965514403885097150),(1986,89767428043307229095829545),(1987,609136019573626447386241253544),(1988,1932073379146440726),(1989,38387195256937462955900969),(1990,9445881521099197178046),(1991,15237433991081509568537),(1992,103367843486942513972305945),(1993,56829324605287432133439569433671221335),(1994,13577366650333441073200),(1995,103374594950219900188172295),(1996,71335183677961894102401192),(1997,15385134050510213890067),(1998,12617996332616565317651),(1999,38386973832966430800666646),(2000,2251609936497372893390938420232236),(2001,20771337592410081520240230993746149422),(2002,119688342114800850189107244),(2003,402911936794586905668454704529741002719236),(2004,279808000370424893023302664236),(2005,11806208970290171781141),(2006,226501073223700),(2007,38387453493357689371549721),(2008,11363649245956354228265),(2009,28317776302989068642130713966038496449290116964356),(2010,810742502202318997),(2011,1387177408666705956),(2012,11953832471272177737749),(2013,2150098845719447346883892655210500),(2014,122113314174702019414540329),(2015,10920927390935567114248),(2016,1720444884026400827),(2017,122406174390860263425384454),(2018,1002816059063685925770140729350),(2019,17613609726801645310645872814238875652),(2020,846844077627690162641904517140),(2021,1010265462141191375150966882370),(2022,15089828501747556081668),(2023,119988322751631005075972102),(2024,1711436585125765173),(2025,517249969098023311461261407400700556984364),(2026,18777495616067495222851165422361100332),(2027,4888632711997101698080451721502882),(2028,14093884498193834369118),(2030,14905541226988472623148),(2031,945894393560868001294238400574),(2032,1139540463197888669),(2033,115465624213973144219402278),(2034,103374594995273491332653087),(2035,1612345298024652847),(2037,98538375230493961503506473),(2038,8296352310013454361379438493581316),(2039,115465033918169381509677135),(2040,14020088513049668321325),(2041,10920688686960572833809),(2042,1107989974287311011),(2043,118479379190005248588890142),(2044,119687567144357779625852969),(2045,1711436585125773371),(2046,55617340012335922936791142),(2047,11363487112520337170452),(2049,14020088513049668362285),(2050,17614360255194815450199064448174727207),(2051,74357498236005667501957255),(2052,2576128490155799620174094575067180),(2053,74356059178275094828253334),(2054,1333091880732368901),(2055,9408924972109151125670),(2056,1657386792527716423),(2057,11363487112520941248532),(2058,1720444882952626235),(2059,1148550411634647238),(2060,9408695262138332397718),(2061,1148522920622260288),(2062,14610330271413866733609),(2063,77075773310498890396647488),(2064,9335137994714801275044),(2065,14610298723676822274079),(2066,11363433064927097757716),(2067,9445881521099398504638),(2068,9445881521098123124919),(2069,4706083587042524787242653369860265),(2070,1085497268072390852),(2071,626467786025566774630070681732),(2072,11806335077677747380245),(2073,13577312604387119996969),(2074,14905446628856175190060),(2075,1035947774888738918),(2076,9408708777335999340706),(2077,1085493419445690537),(2078,1085493417432424617),(2079,14020088505352482988085),(2080,17047494782),(2081,1387176309222187044),(2082,14905446628856040955950),(2083,114859316620739711664037924),(2084,1265541735216627734),(2085,101167217795220),(2086,1603338098971279396),(2087,626470506403660189539518193826),(2088,1261021641035620359),(2089,38387564236863727164506116),(2090,10330568523584068886553),(2091,633902378359595182179548192902),(2092,633902378470275643323539177662),(2093,77380587633858429484122274),(2094,71637415024765417651994760),(2095,633901771793504323591621427362),(2096,8523224525001905586323),(2097,8377209640308586640280944152076370),(2098,869299743725289634),(2099,13577312601638340788271),(2100,6937193221074420643400537814523986),(2101,42208039758155370701052577470511071382),(2102,8523251547150365376681),(2103,6789226070776596316262),(2104,76775681952659249403863214),(2105,70125372315538792245166215),(2106,616563963369094323334083297414),(2107,628947897750361596845895303334),(2108,633902378470293655521213210786),(2110,136345952182359),(2111,122406949266701350246432772),(2112,76775866172376166591283348),(2113,12655038453846748413990),(2114,1044962114592628775),(2115,1824030971037630470),(2116,1153058409308160169),(2117,74357830281905344559308966),(2118,9335174032860353470648),(2119,1261055728110739476),(2120,74961075454363176883257360),(2121,136348636086288),(2122,2150175607069896720337864199553028),(2123,13577312605488510509093),(2124,1855542427017584676),(2125,9408979025202364457129),(2126,6936804533563708219540),(2127,4169428084752130891798),(2128,14093884496541143916583),(2129,1657386792527716400),(2130,9408956502806651158732),(2131,1441214007528112175),(2132,9150409312211687325828),(2133,1085493418036633764),(2134,11400551742402673942569),(2135,2150158273491163044391430960373764),(2136,616563963369094323335022846086),(2137,1112516666678870180),(2138,636378257774015576790543966358),(2139,3579082725450198777904),(2140,169876224393236),(2141,609126650177158998776142250116),(2142,77682892871240829436764310),(2143,69823915520293541906776200),(2144,28317999314527931696611639795903146108757618139158),(2145,1116993324915409028),(2146,1585329197751697425),(2147,849282484289657082271209676894),(2148,636375536251859229494211821730),(2149,1153058409173934249),(2150,89162190343223924555874370),(2151,1044936280432255139),(2152,69823804916390844010201257),(2153,262474421489161483201370275844),(2154,9482766000938252165184),(2155,38387453479834795660140561),(2156,42540427923886377437964624076519784605),(2157,1261055726500126740),(2158,77380587633858429014261917),(2159,945862059296734858826667008094),(2160,32644797613767974375989252),(2161,77380587498734498214191266),(2162,77380439942792452984569952),(2163,1932095923027591238),(2165,8377090783555639134358773678399570),(2166,1121524412534521910),(2167,9408979014204631015586),(2168,1148557007965921437),(2169,9445881522749001294014),(2170,34155733495824480477544465),(2171,1387212592636002324),(2172,42540285907390561996526975170991505576),(2173,1080995317645164711),(2174,1085494517682479270),(2175,633902378470253129172015087778),(2176,77078356138431722064109730),(2177,626468995062080380993931813032),(2178,851279296895164548),(2179,8560320698774204096645),(2180,8523251548799699968166),(2181,631419546256306113692793381026),(2182,15237582624166085640230),(2183,9150454360302924611638),(2184,136345280520215),(2185,626473226597592430477972045996),(2186,119860593524936),(2187,1265544484197007380),(2188,76473450497756140792160418),(2189,76473819477679111768170593),(2190,8621046651157975999391358970568708),(2191,42540427923886377474907663915743109282),(2192,16711745632),(2194,77078356138405333248000157),(2195,77380144848956864553672879),(2197,5132071149981424160061995609325730),(2198,633902378470208066786254225570),(2199,11474446833129337110590),(2200,314470925933343354736255344681),(2201,4685864852973475381279),(2202,1261030437330010119),(2203,144296839149656700434263349706304727998468),(2204,8707894651363545030829),(2205,122105677222655503727239217),(2206,10367493555622657843225),(2207,9408884439714383716527),(2208,262474118335261271873208705030),(2209,9408961001455388909737),(2210,1139511872942481555),(2211,1130507972356915350),(2212,252563344687385440337195581444),(2213,1400676115538296870),(2215,11363433067675876753413),(2216,70125372288515545213755527),(2217,693316547372101469488722157590),(2218,631425893781198603771828600862),(2219,5172640921855578944076717627269207),(2220,9335079424828760301736),(2221,1148554809681158351),(2222,864796144500654254),(2224,846844688952788766475218501639),(2225,11843201538727361036295),(2226,15089945617330784911409),(2227,76471347307691621823561876),(2228,1022421581367271574),(2229,124809201172684),(2230,1153060608063275196),(2231,17047298174),(2232,15034032224),(2235,1116971875176751113),(2236,3468379744107034255380),(2238,9150008446759169368084),(2239,1843230),(2240,1157564209100103776),(2241,1261144240944259092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x286a4c1ce550a89 0x1484517898311fa 0x16b44c68911134a 0x2bdc52b8fc891fb) (w 0x40409187c10f7e 0x41f450d818d129e 0x2d4136863c9307 0x243c2dc84dd08ea)) (q (w 0x19bc0c28033006e 0x10dc3f88b3b205e 0x28dc2e289a50c16 0x157c780873e934f) (w 0x253c43d8e850812 0xec5f1890f20ca 0x176c33781850482 0x1fc459d89a7205e))) (q (q (w 0x23bc4fb860b086e 0x171472b8a3721ea 0x26944b685211306 0x41f448886ff131a) (w 0x2b8a204c8fd0d36 0x1a7c33c87e90396 0x243c3cc87fb0cc6 0x1b4038888b1102)) (q (w 0x72e0c68dad0b72 0x239432490150705 0x21ac5be8663115a 0x140c42a85230ac6) (w 0x20ac4238ccb1a42 0x1c43ca87a31e6e 0x138c1a9872700da 0x1a8c331438389be)))) (q (q (q (w 0xe0c0948c270f82 0x289c50d818d0396 0x21ea0e5c35313c2 0x40bc2ed824117c6) (w 0x10dc59d8411080a 0x72c2e289a70c16 0x26942f2852113ee 0x205c87a88ef0eda)) (q (w 0x28bc4c690d50e4e 0x27344dc84090f02 0x72e42d891107da 0x2cec817803b192d) (w 0x17142c0860b086e 0x106414c8af28707 0x216c0e588f887db 0x1c644918a7a8397))) (q (q (w 0x1a7e3d18cca8813 0x1fa60c0817f0629 0x2da23f8cf090b71 0xc62415c4210846) (w 0x130c79b4855856a 0x23f661d88f090b7 0x284a487c4c31f41 0xfda3bfc77f0ed2)) (q (w 0x248e7ee83f32276 0x260e04880f102c9 0x269e2e2860b1675 0x10724dec4cb0175) (w 0x37c2505c41721c6 0x215254ec8cf0b42 0xdc45c582d9075e 0x21564e6893320fa))))) (q (q (q (q (w 0x2154569c6171095 0x41aa42ac1d50dfe 0x179419490bd20de 0x21544a78ad583aa) (w 0x157c29080f90202 0x2b4c83e48558b02 0x2bb44ff894e95db 0x222c2da8e850b22)) (q (w 0x157c42a81230f92 0x3a5c194894e90ab 0x27fe37480f90202 0x1efc52b8a7d18b5) (w 0x27fc5698a370246 0x45b439f8aed0e32 0x23724ffc1d50dfe 0x2c0e30b90b100c6))) (q (q (w 0x8147ad82410365 0x21041fb8a949657 0x2cac13881230f8e 0x17143a08311075e) (w 0x3e458186e50dda 0x185c1948ad50a72 0x2d260ea86ff0a42 0x332a5daced1146d)) (q (w 0x140c5a04bcb8a9e 0x1e442c885250d36 0xf5260fc9cd146e 0x10cc78643d5842e) (w 0x22430c8475040e 0x23bc4fb8b2d030a 0x1374273844505b6 0x164c70b8a5514ee)))) (q (q (q (w 0x279c3a08a2f129e 0x295c4458c1f0e32 0x444409187bf0f92 0x179442a89ff1692) (w 0x35da42ac1cb03aa 0x1b648be49ff8ade 0x2bb45698b4985b2 0x308e12f822495db)) (q (w 0x1bb40c18eaf069e 0x14e41028b03046e 0x75430b832915aa 0x30ec83e8b489877) (w 0xd8416f818515da 0x21560e5852110aa 0x2b52576cad32305 0x2bb48c1852117b2))) (q (q (w 0x72c42a881b0f8e 0x394c1388b2a90ab 0xdc4420892907ee 0x30ec0918d6f0f8e) (w 0xebc5f18bc30366 0x1b9437685c50622 0x14e48358b0301f2 0x185c1948ad3160a)) (q (w 0x215450789631386 0x72c0ea86ff0a42 0x19bc55e48559522 0x21fc2d58a5714fa) (w 0x164443685b9088a 0x2f6688d873e95db 0x215642a8bad1371 0x44443bdc77b15a5)))))) (q (q (q (q (q (w 0x1f0457b8b489877 0x1bfc7794b498246 0x3c1451b4c5b83aa 0x1bfc88f89e706c2) (w 0x233c51b49e792da 0x15dc39f8ac50e16 0x1d7c2c38b48919f 0x35bc51b83af0e32)) (q (w 0x210446783611e0a 0x436c3df87c714fa 0x273437f8c3b129e 0x1efa467c77b134a) (w 0x168486d91791db6 0x1dac51b894f0782 0x1dee3bd89cd119e 0x21543bd85371371))) (q (q (w 0x1df4569477b8396 0xab482786cc90ab 0x23bc6be8efa919f 0x233c51784e713ee) (w 0x25ac51b8aed09ba 0x75419081e50a42 0x316a467c85512da 0x40ac04480770b8a)) (q (w 0x329c20581751616 0x233c1cd83990712 0x25b40ea832117b6 0x233e2908855141e) (w 0x2bb410584e72125 0x1e0440b90c9145e 0xfac0f28727119e 0x25b40ea86ff0642)))) (q (q (q (w 0x27da467c855141e 0x404467896b8c32 0x2b1642a88cf929e 0x3f5c1cc902b194d) (w 0xc8429a911f055a 0x2bb63c185770dfe 0x17f446e8c850c79 0x1bfc39f916d0dd2)) (q (w 0x1548614b4983aa 0x2c2c57f83111eb6 0xe2465383fb0816 0x1bfc1908aed1692) (w 0x2f6c2bb897703aa 0x25ac42a896d0f06 0xe262908855158a 0xfee19b877d2111))) (q (q (w 0x72c3bd83891372 0x15bc2be801a8397 0x102e1428fdc8713 0x1dee120823b040d) (w 0x19bc2d58a6f1855 0x1b445248749075e 0x295c37f859120c6 0x10a446e474994fa)) (q (w 0x244c7b9442d885a 0x15ec204912c90ab 0xb8a489c5770ed6 0xdd440242e3a08a) (w 0x102c1fc496b86ca 0xdec402440b87e6 0x942e74ac586d2 0x102c107904495db))))) (q (q (q (q (w 0x248e3d0820f9246 0x2d261f082c70631 0xebc30286ed1d5d 0x2af452484450cde) (w 0x295c53e85250a52 0x31642914bdb8dfe 0x30ae3a78a490cde 0x1fb20e5c1cb153d)) (q (w 0x421455e4c3b8a0a 0x45fa62ccf911af6 0x14dc4e64c5ba1b6 0x14941e58c3a992f) (w 0x396c52b8ecb1af6 0x232c8bf4c3b820e 0x325c62d87bf14b2 0x8a41fc4c5b856e))) (q (q (w 0x72a64bc36f05be 0x232c4a74d6fa11e 0x35bc3df8a59056e 0x45bc4fd4d778396) (w 0x39560838e771c9f 0x15b4767884f10f1 0x16e42818a8700a6 0x149429485b51e7e)) (q (w 0x251c72a8e2f0b0e 0x232c1d78c5b1aee 0x295c4458f710606 0x1efc3e48af714b2) (w 0x17943938d6f0f82 0x213e0e582b7020e 0x41c52b8a7d18b1 0x213c54a48798b22)))) (q (q (q (w 0x232e82a894e909f 0x253a62cc3372111 0x1efc52b8a7d1e52 0x316e3c18c59211e) (w 0x14c50d85071875 0x21e46bd8f910c1a 0x1f043df8af714ae 0x17945078591211e)) (q (w 0x316c15b81e5020e 0x48c52d8f709877 0x25dc4ff90f3075e 0x30ec40b8a370df6) (w 0x213c1f583fb12da 0x296e0e581070e4e 0x2a4261dc3b91645 0x14e44f54a5b94b6))) (q (q (w 0x35be30a894298b7 0x5e26bbcb051761 0x16441e285250a0a 0xadc18181bb1cb6) (w 0x28dc37d8cc482f3 0x3dc41d78179102e 0x1efc57b8a5914ae 0xfac08387270f82)) (q (w 0x283c091896d144e 0x296c083898d0fe6 0x14dc662c84f0396 0x395e2bb89769cab) (w 0x5e62c88d2f02f1 0x3b2a75ac5391285 0x296452b8a7d02f2 0x423c3e087bf15ee))))))) (q (q (q (q (q (q (w 0x44520bcc1070b22 0x25dc879856f0afa 0x1bd429c896113f6 0x29647b883af0efa) (w 0x316c0bc81230f7e 0x72c52d81071776 0x2a4472a884f198a 0x1e843f5817a82f3)) (q (w 0x5e448841cb97d6 0xd841b888fc909f 0x5e454d884e91fb 0x213e2c090dc82f3) (w 0x247a4bbc5a1129d 0x5fc0ea81d1162a 0x134c00a845a94b7 0x2f8421e86010bfa))) (q (q (w 0x1b9c38e871b0a3e 0x331630685c50dba 0x1b943738f1d11b9 0x35fc7c94e558c32) (w 0x352437286e90e16 0x35263858a5714fa 0x15de2bb85351989 0x3cec30c850120d1)) (q (w 0x257425685450a3e 0x12b62c0873b0a42 0x147a39dc0db1265 0x3316373871b1b2e) (w 0x7d2462c18d1189 0x3e45ed4d7f8512 0x1f1c79e894e9d7b 0x109a767c1f50ff2)))) (q (q (q (w 0x10f424a80150032 0x10ac28f4ed18882 0x540078d970032 0x76c58a4d97892a) (w 0x37403689229db7 0x18342564ef381aa 0x1bfc0ea8d490e92 0x12b652b85910b5a)) (q (w 0x140c3898b47129d 0x16e410784df1016 0x12b441c887f1e7e 0x278449989cd145e) (w 0x12b62c889b9144e 0x2caa6a4c1d50e91 0x2c5452d8657052e 0x247c19e85811d56))) (q (q (w 0x253a19ec61312b2 0x24cc4e6858113ce 0x184c19e8d491072 0x5e406d80d1095a) (w 0x41fc093433d91f2 0x20e43df8ef3041e 0x2a72256c0d501ba 0x295c53e894f0202)) (q (w 0x2734517898d095a 0x3b6a256ca2713c2 0x44445ed495982fe 0x29bc308854493cf) (w 0x97c6b286ca94b7 0x16e426e8a5b1d5e 0x2c5434389e710fe 0x25b4499858112b2))))) (q (q (q (q (w 0xcf41a184ad1372 0x16b40bc80db0a42 0x352219ec8f90b22 0x41449144ad8c26) (w 0x148a491c0d501ba 0xc3a211c4210846 0x1fcc3c8495980c6 0x109a4f3c33d0e8a)) (q (w 0x46044f34a5b8882 0x1abc3a049e7867a 0x422c2fe8b2b96e2 0x16aa6a4c6e70dd6) (w 0x395422f8d8f1656 0x16046a4851f0a8a 0x1bfc0ea896d1266 0x26e430985ad0a42))) (q (q (w 0x16b43c880db01a2 0x1b479b4b2b8e8a 0x2af43e484c3024e 0x295c53e8c1f0a52) (w 0x307e2c885ad0e8a 0x218c43b847f1e0d 0x16d42dc806d0f2a 0x1efc43f812717a6)) (q (w 0x1a6c2c88727183e 0x27843a285ad0f22 0x36c2f2898d2222 0x279c59580d501ba) (w 0x15da19ec179067a 0x5cc39f8af10cca 0x5cc50545779fc2 0x294c83283ec90c7)))) (q (q (q (w 0x21de1cd81651eba 0x28bc50d818d14d5 0x39547238ef1131a 0x5c4507854511de) (w 0x12ac460887702e6 0x190c373871b0a3e 0x160449d916d0e7e 0x25b449986ff0736)) (q (w 0x36c06885211372 0x302243bc33d02f2 0x286c0368053031a 0x10bc2a28ef120a6) (w 0x2af428086d50a3e 0x160429085250a52 0x222a217ca7d14ae 0x9ba3ddc0ad0f76))) (q (q (w 0x76c3498299014a 0x19042b98d731182 0x25483289f70706 0x23bc0b88165012e) (w 0x444421787bf17a6 0xe6c2c088cf131a 0x25b449990d5145e 0x21dc3c187811372)) (q (w 0x37406a833d07d6 0x25e0bc80d101b6 0x14a455e806d10b5 0x41489a40a5824e) (w 0x25e04b89a484df 0x2df419eca9d129d 0x39dc41488e7104e 0x3b4a1c1c9cd020e)))))) (q (q (q (q (q (w 0xe0c4d2442f820e 0x1e0c2bb4383812e 0x2ed22bbc5810736 0x3dc453a882911ce) (w 0x33a42c881070e8a 0x14842bb8641941e 0xe6c3c1886290b7 0x25b42c086410f07)) (q (w 0x344499885b067e 0x36c04b838305f6 0x5cc01c409782f2 0x230472385451bae) (w 0x1b74373871b0a3e 0x24ec56c916d0e7e 0x24cc1cd858115f2 0x148406d80970f02))) (q (q (w 0x26941c1817901a2 0x1e2454e89468073 0x29f452b86170a6e 0x16ac29c8bf2812f) (w 0x14a455e84450cde 0x185c0f280970b22 0x212a04bca7d14ae 0x24f41c1c61715aa)) (q (w 0x148404b80f90202 0x3a345f18f42812f 0x1bb42e280691d5e 0xe0c29c8b03024e) (w 0x1d14290832903aa 0x3e401c83fb0c2e 0x25c3df8bad0706 0x310a04bc0390a42)))) (q (q (q (w 0x3cec26484430012 0x422c32e8657110e 0x3eac0fa4641852e 0x1f143e38c251082) (w 0x1a8401c485b824e 0x3bcc145885a90c7 0x1f1c3e488411682 0x34bc06a80dd014a)) (q (w 0x140c294842114fa 0x26fc52b85910a4a 0x1e742f2853912fa 0x274c77940a58a72) (w 0x14e44fa897d13e2 0x2a543df8839024e 0x274c4914877814a 0x14e44a689bf13e2))) (q (q (w 0x29441c88770202 0x218c04b803902f2 0x76c4278924814b 0x29f43a490df02fe) (w 0x1b2a3a4c59101b6 0x2fec58a8687053a 0x13744be8961124a 0x16d42dc81270abe)) (q (w 0x1e7414ec59101b6 0xcec3a487bf10fe 0x38f43bc860f0a72 0x5e401c8863014a) (w 0x76c5794097812e 0xe6c2c08bdb082a 0x26b44b08925064a 0x29241d7877d0a72))))) (q (q (q (q (w 0x164453e8a570a4a 0x36c29c879d0d42 0x5c45e288ea814b 0xc941cd85811416) (w 0x26b44b089f5124a 0x1a842c880a510fe 0x2963be853901b6 0x16043a4cbd91d91)) (q (w 0xc943c4891f1352 0x1df40528e3d0c1e 0x36c01c809707d6 0x2d3458d409782f2) (w 0x16441dd8e771c82 0x2941fd8a94814b 0x45247c84789820e 0x16440838a571af6))) (q (q (w 0xfa41358e2a90ef 0x23ac0b883ed15e2 0x12e443b87bf17a6 0x1c6c28f84ab222a) (w 0xe6c39f86e70e3a 0x2eec4b089250b02 0x1e2454a877d0a72 0x3442f28863014a)) (q (w 0x37406d80390e8a 0x41c17d817901aa 0x74432043e9812e 0x183c37a8eab21b2) (w 0x160458a86870a72 0x132466243ed8ef2 0xa6c39f8d830d96 0xcec23c8af90736)))) (q (q (q (w 0x160458a868707da 0x38f437a892912c6 0x14e429b860f0ef2 0x256c1f6892088f3) (w 0xe6c3a444ab87f6 0xa72320c7790b02 0x21e43df887f0956 0x183c29c8479014a)) (q (w 0xe406883e90ef2 0x41c17d817901b6 0xd9431b4039812e 0x25e205828b06ea) (w 0xfe41f983b51ab1 0xe601c8a90853b 0x283c4b68913146d 0x5e406d80391266))) (q (q (w 0x395c49443e99372 0x15ea23cc9351232 0xee461e89370d22 0xd844e68b23075e) (w 0x28dc37d8e8b0ed6 0x36c01c8933141e 0xcfc3c144ab82f2 0x160450989710aee)) (q (w 0xbec25584791c52 0xe4068852107d2 0x28da1f4c17901b6 0x95c29f44798072) (w 0x1024896884e8957 0x6a29fc7190b02 0x392c2d2865d0b46 0x24a438c86fb1d2a)))))))) (q (q (q (q (q (q (q (w 0x365a00dc77f126a 0x3a4432e85a30a6a 0x1bec74a8e4b0b4a 0x160450790410e32) (w 0x5e406d80d10036 0x6e01c83e90efe 0x19a21f4c44518c5 0x3c8c5b88e530ef6)) (q (w 0x147c778845f0866 0x11bc30c85810e32 0x147a2bbc5810a3e 0x2f8c80c44338866) (w 0x17f422984290eaa 0x1bbc375850d11ba 0x1bec0ea86190aee 0x23ba2bbc96d0a7e))) (q (q (w 0x1b43d0457b94d6 0xfe409383bd208a 0x168e42187c907ee 0x137c79b806d10b5) (w 0x21cc4458a551c2e 0xa2c4a781010b46 0x17942908577131a 0x289c06a80dd01a2)) (q (w 0x27344fb8a2f13c2 0x11e40bc873b1c52 0x12452a45778036 0xa2c5be81270f62) (w 0x3b2c53888270f7e 0x164c1dc8dd5156e 0x26e408382b7129e 0x278451789cd0aee)))) (q (q (q (w 0x37423c873b1c52 0x6e00d817901aa 0x28ea23cc55f1d09 0x253c76583611072) (w 0x161c39f89cd1372 0x1604714853f075e 0x1c643b48ee31c96 0xe44b68a371266)) (q (w 0x6e00d817901b6 0xcea2bbc0391762 0xfb671e864107da 0x49a29fc9610a7d) (w 0x14fc49245a39b56 0x14fe3b3853901b6 0x251c4d78c3b1385 0x121424485a68b4b))) (q (q (w 0x2f8400990748c6f 0x3844348833b109e 0x14e42e286091c56 0x1cfc1c784091c52) (w 0x1cee38c87670b02 0x25743078c7707d9 0x26ac2d286370e76 0x38a439f8361071e)) (q (w 0x14e429f89250b02 0x14dc2bb87190ece 0x36c01c80d10a42 0x6e00d86f502f2) (w 0xe600d8a8f134a 0x166c0bcc5030a49 0x15de2828f9c8a7f 0x26aa01cc039153d))))) (q (q (q (q (w 0x137481945a58c6e 0xa3c474473b8c86 0x43c83047498516 0x2f0c159476b864e) (w 0x22b40688c468567 0x201c458477b961a 0x1e0e832887a8eff 0x1e260fa8b3505bd)) (q (w 0xbda42dc6fd12a5 0xaec68c48638362 0x6f46bd487785be 0x6f48248122910f) (w 0x8b2458c107056e 0x309444f8d1701be 0xadc410882515ee 0x1f0457b8a86919f))) (q (q (w 0x23a606d905522f2 0x39aa489cdfd21fd 0x116a48cc123180a 0x31dc302861109a2) (w 0x1816009817f0306 0x36c490c9890245 0xb62491c2b7020e 0x1efc57b8a5714ee)) (q (w 0x36c71f89538f82 0x48a4b1c10112b7 0x181c70c495392a6 0x1ff406f90248c0f) (w 0x96433f88ab0f32 0x131402686d10ea2 0x239c0b685290a4a 0x4d457b87db16fa)))) (q (q (q (w 0x208441388290266 0xf340858a791cda 0x1bbc188404d856e 0x42c44340df8dc2) (w 0x3dc47c488268267 0x36c45842598216 0x42c5cd8a78898b 0x1644026467f879a)) (q (w 0xe941a88f14809b 0x142c74884090b8e 0xcb420a48878ade 0x41c5e948ab855a) (w 0x296452b8fe49163 0x19f433d80a292db 0x239c3a8879902da 0x1c403680730fb6))) (q (q (w 0x209c41486d10a0a 0x6f47be91331b02 0x3c0a051c101079a 0x1bc23a8c39907b2) (w 0x60c24a89898a16 0x197c6d049a58302 0x1d46379875107b2 0x544d5842b06ad)) (q (w 0x26942d38019001e 0x3ec21abd0590e32 0x375c28f49af9026 0xb2c1d2800b01ca) (w 0x102453d86f106a2 0x171c1ab856f0a16 0xcec71e908d0bfe 0xd5e6e486f30e32)))))) (q (q (q (q (q (w 0x221e771888720b1 0x36c080859312a5 0x3c00a88751282 0x3b342b783890032) (w 0xd5c8928f63110e 0x269429e85ad0a42 0xd8438c86f31b92 0xe941a886f086af)) (q (w 0x142c74884090b8e 0x1c6477190590ade 0x25067b1915d110f 0xb2c28f800b1bad) (w 0x55c05940c7818e 0x3d7c1f6805902b2 0x142c06386f10b8e 0x1b2c2d3826909fe))) (q (q (w 0x1a2c14b89ab187a 0xe8c1c78e9114f6 0x14e44a08581162a 0xd5c3148f111dca) (w 0x269429e85ad0a42 0x31e38c86f31b92 0xf848aa825910bd 0x3c00a8875075e)) (q (w 0xe2482c85a70032 0x1cfc32f85810ade 0x14844d280c71b42 0x372437987190b5a) (w 0x8dc36440c78a7a 0x3ec44f641598cbe 0x25f47bd882115ee 0x25b44d74357856e)))) (q (q (q (w 0x27144a58985142a 0x183c31482b706ae 0x1b2c31389ad0c4e 0xd5e1d783e504be) (w 0x14045f388150a49 0x1bc44308101031a 0x23d44aa860512ca 0x340098183126e)) (q (w 0x3c4489280170302 0x3a4453d864306ae 0xd3c0ac83a50b02 0x1c643a2852106c2) (w 0x161c37990f30a7a 0x31c3448f2d0996 0x1cfc427888686af 0x416461e856f0d16))) (q (q (w 0x132c0ac43898e32 0xafc0618e6482b3 0x246c49188f6871f 0x245c49188f2874b) (w 0x24b4491890887cb 0x2494491890087db 0x23ec4b1891e89ff 0x26ba302c4ff127a)) (q (w 0x6f4083892b1af6 0x205615b83a51246 0x24b450f804d1309 0x259a427cf551296) (w 0x25c44aa89651f16 0x3cc242fc2711b4e 0x23c44838861919e 0xf9440a81bd122a))))) (q (q (q (q (w 0xd841cd83ed074a 0x9621f6c521140a 0x350468b4259879a 0x2f9c44b87fb17ca) (w 0x6f415b818d21c2 0x14e44be89ed102b 0x1cf42c08643109e 0x1b7434d83ed0e7e)) (q (w 0x26a2427ce5b0dea 0x38fa43ac36112b6 0x190c48f8be718ae 0x21d439f873d0b02) (w 0x26cc4ba8101031a 0x213c49e88fb1362 0xfac36e86f90dea 0x4462427c521140a))) (q (q (w 0xf3422285ab12e2 0x35ec53c8529036a 0x21d60858a5914ae 0x221e4958a170099) (w 0x21d44098fb1143a 0xe941f285e50c1e 0x1a6c1b0839b07da 0x396c15b8521140a)) (q (w 0x246c12c88f6874b 0x23c212cc9911272 0x6f448a88f310c2 0x24d4051891687cb) (w 0x396c2908a05098a 0xfb41f2890687db 0x23cc02688f087cb 0x13672d890b122a)))) (q (q (q (w 0x38fc1f6cc051a2d 0xadc492886181b6 0xfb40934875820e 0x2874443894887db) (w 0xf9429c804d10ea 0x1a32026ce5b04b2 0x20dc58a897d0c4e 0x28c483425992aa)) (q (w 0x281440a8a1d1292 0x3cda051ce5b0a42 0x48c61780d501ba 0xf3425c8ecb0f7e) (w 0x24243b190370cfe 0x9640518a231296 0x190c38e871b10be 0x190457c8ec90e7e))) (q (q (w 0xbec1d2804d0b02 0x1362908a050d36 0x25d4192908d12f9 0x96636c8b688147) (w 0x23ec192908d1201 0xf9652b8a76874b 0x415408087bf10c2 0xf961f287be8c4f)) (q (w 0x189c33fc5391249 0xc9484689428d1b 0x1484502868d127a 0xc9484689ec8d1b) (w 0x28c1d2868d1362 0x43e2051c84f009a 0x26b41928b7920ca 0x1cfc32f86e90a72))))))) (q (q (q (q (q (q (w 0x1604320839b1d92 0x1484427804d0146 0xd843728c6a809b 0xc9428c86050bb6) (w 0x3aec71285810a72 0x13467686570c36 0x13629e8521140a 0xadc40a8ab11f61)) (q (w 0xe9688b81288147 0x3942302c37101b6 0x14642ed46418b02 0x1d8e32b8a8b0d1b) (w 0x37a241bcd7b1f59 0x1a1428c8ed10e36 0x213e32b8e2b1c42 0x30a418186d52295))) (q (q (w 0x21d629e88f690bf 0x77c28d800910c5 0x77e1318b5719ca 0x354a431c53d1535) (w 0x1bcc19783951b52 0x5a409a8d58910f 0x48c3ed8cf3028e 0x30843df882700da)) (q (w 0x164c1dc896d1872 0x27c449281bd1286 0x2a540fe853912fa 0x218c4438e5b020e) (w 0xba428c85e2826b 0x3a4432b861b18d6 0x3bdc4b341478e32 0x15bc25947db8306)))) (q (q (q (w 0x134422d91150012 0x77c09185ab01a2 0x25b437686eb0f7e 0x183c77b8ee30d06) (w 0x14844f789431b32 0x2a5429c8d5d1b92 0x1f6c17d8887020e 0x51e0a385fe83bf)) (q (w 0x51c431813503bd 0x179409589ac826b 0x36344d6412b8a42 0x51c09a812b0fb6) (w 0x1b6442f412b8a72 0x366c6684135939e 0x3cb41d7866f060a 0x1cf20a3c1bd1c5e))) (q (q (w 0x31a40ba41df997a 0x1cf46c8865f0d76 0x397417c86e91972 0x3a046d3851b082a) (w 0x2ebc3719159198e 0xcbc6d4853d03fa 0x1b7c3b144b3872a 0x186c371ce250d77)) (q (w 0x1d8e54a832f0966 0x397417c86e903bd 0xcbc663857d0a36 0x3ed428f41df872a) (w 0x5645a547db8bc2 0x56634486fd1bce 0xbc242fc1071231 0x5f40c08395065a))))) (q (q (q (q (w 0x4d608381348303 0x31407b4887837a 0x23c65988f70919f 0x39a2302c18d0c09) (w 0x2a2c56c8ced0dca 0x23d630d86571bd2 0x20564be88151331 0x436a24ac4950855)) (q (w 0x338a47bc3b9227a 0x16ac52c8a57088a 0x308409381b50f7e 0x3c5c67248fb820e) (w 0x28e85680a2920f 0xfda484c5670b75 0xe54663490b84e6 0x29d447f8b1a922b))) (q (q (w 0x131a47fc3cd0216 0x21fc74249178b86 0x3f1248fc96d1237 0x3daa495ccf306a6) (w 0xefc48544398872 0x2b6437291029217 0x34aa49ac6571bd2 0x41c4d6493781b2)) (q (w 0x25c2c5880a9273 0x1b4487540979e7e 0x774757493d9766 0x25266d489569283) (w 0x34ca076c0ed0a3d 0x223c3bd88c50dce 0x16862d088fe8ef7 0xfe41f982852069)))) (q (q (q (w 0x23fe2718908918b 0x22b24aacf4d0ad9 0x21de0c68fb110ee 0x3f32456c1db1e45) (w 0x1c4667496380e2 0x259e038849092cb 0x25c633984471519 0x1fc653e8a570fe1)) (q (w 0x149a4c2cd191a2d 0x26967e687a30a0a 0x12ec4708b4516d1 0x26a62c885b91a6a) (w 0x26ae1ba827f07f1 0xb620f9c07103e5 0x164c4a149af958a 0x1bc41738ef09363))) (q (q (w 0x16d42b18cca9367 0x19c479949c58b72 0xf3e1e7874e939f 0x23144b583b7214d) (w 0x424086474f9016 0x4360238bc88213 0x1d3a462c96b1189 0x41c71f49e791fe)) (q (w 0x37406a87a2942b 0x12ec2b18d2a943f 0x16e42da8f3f0a52 0x3d9c27289089447) (w 0x1e643d980751446 0x1ece01080d31792 0x2426312843708e9 0x24f212ec62504b9)))))) (q (q (q (q (q (w 0x1414070493d94fa 0x14a401080490f66 0x108c09381230a4a 0x12440ca8aec8847) (w 0x3b043c088aa8f67 0x189459d48ab872a 0x12a425285da9447 0x18d421144fd89fa)) (q (w 0x3ebc5398a750f7e 0x41c2c883bb10f2 0x45a40fb83188847 0x43da0fbc6ed0dbe) (w 0x1b9479d874101a2 0x292650285249477 0x294e58583d72211 0x1f6a53dc3b51985))) (q (q (w 0x33cc4b547dba272 0x2a3606a83529517 0x2a3e082844b0a51 0x231254ec5051e35) (w 0x2e32462c12319e6 0x842558c1050896 0x458446242118572 0x2b561468ff2956f)) (q (w 0x33921ebc3d7186d 0x27da576cb57193e 0x1e044e64af18a7a 0x1df44df4af38ef2) (w 0x20544f64af993ee 0xeec051481593de 0x27b44be899913f6 0xeec89840a393de)))) (q (q (q (w 0x26644fd89f50b22 0x1de44f789eb12fa 0x2492595c9f70ece 0x240432184c51276) (w 0x25f44f789bf102a 0x13164cc8af915e2 0x18bc02687511bed 0x26b419286f90e12)) (q (w 0x27dc4f58961137e 0x1364cc84c515f2 0x13fc43f8ecb11f9 0x157c2c091570b6a) (w 0x123c8798d55075e 0x1bcc38c80c706ae 0x18bc4f58dc907d6 0xfac17d833b160a))) (q (q (w 0x31e0268af113ee 0x2d3a052c1070149 0x24044fd80a30e16 0x13406389ef13d6) (w 0x26640268b2b15e2 0xe248808da08147 0x31e379852106ae 0x250a1abcaf70ef5)) (q (w 0x1e841c4d0450096 0x274c4f880d501ba 0x160458a8993048e 0x13164b08605124a) (w 0x160458a82470711 0x36c06a89250f42 0x274c4b089f113d6 0x4114526438993f6))))) (q (q (q (q (w 0x28cc139827f0f42 0x131403883890902 0x24040c689d313e2 0xe264f589fb0b22) (w 0x414036844b149d 0x27ec2c883890903 0x25844fb83eb018e 0xd5a063c9eb1202)) (q (w 0xfe4492883b0b02 0x1c644b988db01b6 0x29ea1abc28b13da 0x115406a80dd0c92) (w 0x61e0c38c4f1916 0xd5c4fd85910ce2 0x27c406389f50516 0x63405189ad13a6))) (q (q (w 0x24044f6897d13de 0x28e02689eb15e2 0x1644338828b030d 0x1d9c3bc89fb13ea) (w 0x25f4480818d0146 0x27ac4f689f113a6 0x2bc402689f713de 0x14dc4fb404d9332)) (q (w 0x2632026c04d0147 0x41c7cf40c790ea 0xd5e28d8906830f 0x37c21c4c8410e9d) (w 0x16440838b4f1c82 0x3cfc1da8adc898b 0x2c6c7df890b0b16 0x29f461288411116)))) (q (q (q (w 0x1f143e387c914ae 0x293c09384470f7e 0xd5c1f344ff8b22 0xed47de43579912) (w 0x242c4958b1b12d6 0x210c3e48a5714fa 0x17a2302c88b10fe 0x16e479f8d15097a)) (q (w 0x1b403986050b16 0x1be41ab80f909fe 0x164426289ad063e 0x1d8c259812b13f6) (w 0x274c4b089f10d36 0x24944be89ed0b86 0x27dc29e890103fa 0x1efc462435793d6))) (q (q (w 0x29c46bd83b71072 0x112c4fd81470b0e 0x6f40838887098a 0x14ac4df89ad0516) (w 0xd5c31789f503be 0x7f429e89251202 0x27c44f589f7009a 0x25f44f789ed13a6)) (q (w 0x20e443f809686af 0x176449e8925012f 0x26b43a3831f09be 0x14f414589010c7e) (w 0x27ec4fa85910ce2 0xd5c57c87670ef2 0x27ac4f889d312fa 0x28c02689f713de))))))))) (q (q (q (q (q (q (q (q (w 0x242c4b583f2809b 0x15dc0848e4086af 0xfcc3d0836517d6 0x164448589ab06ae) (w 0x31c21189748213 0x259408440c7859a 0x20e43df81270092 0xeec43c8107030e)) (q (w 0x27c44928901135a 0x396c0fe8727018e 0x183c29e80390a56 0x27dc62d8779009a) (w 0x316c09589fa818f 0x1de429e8039018e 0x1692063c04d13ee 0x1c644ae873f071a))) (q (q (w 0xebc2c38a708213 0x445434790f31696 0x26b4084856f0afa 0x27ec4fa8d8d0516) (w 0x14844b0897d1202 0x31c1f589f70dea 0x27dc29e804d0072 0x4ae29e80388213)) (q (w 0x32220c3c04d13ee 0x20e45ab81db1d7a 0x34b41b083f912c2 0xa2c2c8804d0582) (w 0x240431f89ac86af 0x2eec1c6c9f50516 0x27d2259c53d0847 0x1bd42598bbb06ae)))) (q (q (q (w 0xebc7574357809a 0xd5c18f84228967 0x31c08481870a7a 0x4264fb8c5b13ee) (w 0x2d7458c80e710b1 0x3fd418881db16ae 0x1bd418f82c10236 0xeec4ba41878072)) (q (w 0x1c142ec43579322 0xe361c689fa8847 0x1341d7818706ae 0xd5e1c6897c830f) (w 0x2a741c6c7a31389 0x20e44208a571566 0x2e641fb807100da 0x27ec4fa85910516))) (q (q (w 0x274c4be89251202 0xd5c160831f13e2 0x1bd401c8423030e 0x27ac29e8767009a) (w 0x31e4fb8109018e 0x77c4df410995f2 0x27dc08480c70072 0x4264fb853d009a)) (q (w 0x4243bc87630255 0x14dc02689f7018e 0x16844dc404d93ee 0x892063c94f146e) (w 0x1c846ad85fb043a 0x37b47c686e50e3e 0x4261ee87750d06 0x185c19490bd1e91))))) (q (q (q (q (w 0x61e07a8c828257 0x175c12086ad0cd1 0x328460a8da10c06 0x37744e341df8a56) (w 0x2b0c3a5421d9342 0x108e3bc884e86af 0x121427986991ad5 0x6dc7e344ff8432)) (q (w 0x16965308732836f 0x1a142968c0f08b5 0x180e2fe8601062a 0x18161e581c31c65) (w 0x2bfa1c2c3851b4d 0x19418c46998642 0x197c1cc87428d5b 0x1c8629b87f28733))) (q (q (w 0x1d467ad808d0415 0x1d8e2ee823f1f31 0x248a3bdcbcd0621 0x84091481586fe) (w 0x112c09a484f824e 0x213c3d14135838a 0x20f452c87c319b6 0x398c5fc48599072)) (q (w 0x21d602180471bb2 0xe3c427812701c2 0x164c4b688f70f7e 0x2ac2dc48c5820e) (w 0x3b2c3df887f024e 0x43409348db820e 0x1f2466d8305109e 0x120c6d1888b1052)))) (q (q (q (w 0x2fac40388db0b1e 0xfdc1bb836704f2 0x4360838e3707e6 0x49c6d180471ead) (w 0x336c182858f109e 0x296476587c31566 0x43441c883d1082 0x2f2086c1071c6e)) (q (w 0x1e4246dc4fb0552 0x23f63a187410e32 0x1bd42e286090bf5 0x405c0328f769257) (w 0x25ce1be8d4e9277 0x34524bac5610905 0x195213cc27904f6 0x33324c8c8071152))) (q (q (w 0x2474179499389c6 0x2476166836106f2 0x177a4ccc78718f5 0xd442f949a18c12) (w 0x105c11b8225173e 0xd461ee8ca90836 0x76c43d826b01ad 0xdcc02545f38432)) (q (w 0x106c1638da690f7 0xe1c20b49c79f0e 0x31408b4a7b82e6 0xca430b8e8c95e3) (w 0x23c615b88f095f3 0x82403d80850859 0x1ee3b5832703aa 0x4272193c6291611)))))) (q (q (q (q (q (w 0x1b1a57fc32d1596 0x186c7434b098cda 0x1bcc3b386949637 0x5fc0098e048d2b) (w 0x1da4635417f8306 0xcd445d41838e32 0x255c1ca89489657 0x5c00689e29293)) (q (w 0x2044148400d8026 0xa463388dce8027 0x36ea408c84d0861 0xebc75149578ac2) (w 0x223c4ce85069663 0x2582283c19515ee 0x36006899d8a72 0x206259ac28b184d))) (q (q (w 0x2d0615b8813223a 0x36d25a7c28f07f1 0x3c525aec2b706e6 0x99c34b4b718582) (w 0x39725bcc6010bf6 0x3f8a5c6c2c11596 0x2094414889f11ce 0x2e6e29c89e29733)) (q (w 0x2b725d7c0fd0f61 0x9f41438bb58b1e 0x368c35585b90ac2 0x2ed2143c4e7218a) (w 0x410a5dac5650ac2 0x2f361ae837d0326 0x12342498b9b2229 0x147a243c00d090e)))) (q (q (q (w 0x124e2af85691b5e 0x2e6e26f8589215d 0x31125ecc2c11e25 0x8f67ae85e1047a) (w 0x149a5f9c23518f1 0x182c4fb4bfb8da2 0x262638f89889813 0x80a60fc5a1146d)) (q (w 0x11d2614c31d03a6 0x90425481af0066 0x3712617cb530bb6 0x3fc5e94c398cee) (w 0x29040308c66988b 0x382623c2c10636 0x315e72d8cd91ee2 0x318e2e18fe71ba1))) (q (q (w 0xc0cb87e100e9 0x2a8c6694003800a 0x1d61bc80058e66 0x1f8657b8a61208d) (w 0x16e412583b11769 0x2a8e1fc83f30b76 0x5ee0bd90cd0aed 0x2ed606a818d1465)) (q (w 0x16ea2fac5f503e9 0x170c2a14c698aca 0x133c0594543837a 0x31de0b884cf817a) (w 0x220263cc7871c39 0x30140934c7b8fc2 0x31e2602c10716c6 0x176a63cc6f9064a))))) (q (q (q (q (w 0x327e30d8c838cb2 0x7ba14cc299070d 0xdcc4c74ca18516 0x32e68248126931f) (w 0x235416b86d31131 0x2f9c44b889317ca 0xb1c1124cbd8c8a 0x15c40074cc5a016)) (q (w 0x32c0ad4ccd8afe 0xdfc16f4ccf818a 0xdac0db4cd181b6 0x338e2608f7899b7) (w 0x33a61c0864d0e65 0x1aa43258f6709d1 0x22bc433844d0d4e 0x13047f588511092))) (q (q (w 0x93c29381bd03d2 0x315c54e85051e42 0x1c4036810701c2 0x4148288292889b) (w 0x20143fe87a1101e 0x13061fc83f30496 0x2682293cd0b0601 0xe5473d46a98b8a)) (q (w 0x3d5419c892a901f 0x16446c943398b8a 0x21467038aa89093 0x3a92457cecb1235) (w 0x246e0de90831732 0x14b42f9863d01ad 0x24ae00480f68be7 0x43e24d0c1711b65)))) (q (q (q (w 0x2d7c2d84b9986c2 0x2f4c2738daa96bf 0x1bcc63680ee98af 0x33b615e81b698db) (w 0xe1c1cb8687179d 0x342e6cf8a42872f 0x2eda695c591020e 0x37ba14ccc530532)) (q (w 0x329c6c44bb789e6 0x19648164ca78536 0x265e4cb85ba9a5b 0x116a699c1a71445) (w 0x304249dd0171276 0x1dd47254d358dfa 0x352632d902c9a83 0x2d3a6a7ca3d15b9))) (q (q (w 0x3f7a55ad0c5156a 0x35763388b0f14fa 0x16e2653c781194d 0xabc7ac4d738b32) (w 0x360e3b48dc89b03 0x362603e84511211 0x10dc28680e50a3d 0x364e3888adc9b23)) (q (w 0x405456e837707a1 0x1c343a68dc504ae 0x24aa3a6c80b106a 0xef47d1492b8022) (w 0x365e69d83f707f2 0x1d7c766826b1695 0x366e3b48b4b8e32 0x34da570cae11ed1))))))) (q (q (q (q (q (q (w 0x1a5a69bc88f14c2 0x16443f84d9f84d6 0xd3c11b8c228fe3 0x240c06d8926846f) (w 0x1324584499b9336 0xa5c6c78ead090a 0x14cc07786ed1b96 0x1bd419985390c52)) (q (w 0x308e01284309613 0x363e37f8453200d 0x1e92287c50f1679 0xc2e16082f30616) (w 0x76c625826b0631 0x231c22d47a58dfe 0x134c31e81130032 0x4446885fd0632))) (q (q (w 0x1bc45cf83590e46 0x1bfc2e282c10a1a 0x231e10d821f002e 0xd5446380e70615) (w 0x1bfc28686f106b6 0xbda185c2c10b8a 0x1774121835581ce 0x17140ed82250352)) (q (w 0xd6e18580170582 0x1d642ee865b1b3d 0xc54378822505da 0x31406487a50632) (w 0x134c18580170582 0x17141ad85fd11a2 0x90c17b40c98dfe 0x62121c1a90bba)))) (q (q (q (w 0x3c7a463cb6d0e36 0x116c37888c70aae 0x44fc3d28113019a 0x134c0648243044a) (w 0xc2c1ad88d10bfa 0x171437f8011002e 0x320c00a40178582 0xd64378850b1da2)) (q (w 0x17e422d80630632 0x356c70782250582 0x1a1437f800d0b8a 0x7740d689e28193) (w 0x177c4388426819b 0x1abc29580cc8617 0x32430081dd0616 0x1bfc00685c5002e))) (q (q (w 0x7741858d390bb6 0x5c2e280c90c02 0xc2a064c6ff001a 0x17ec0ee8429035a) (w 0x3400b85c50bfa 0x6b424340cd8dfe 0x145c2ef430b8616 0xf8437881a90486)) (q (w 0x1e9418c863d0eb2 0xc2c0ee88d100c6 0x3400b82c10b8a 0x278a121c0cd0dfe) (w 0x10dc2ed86af0a56 0x90c0648d8f220e 0x32600b85c5019a 0x342e280170615))))) (q (q (q (q (w 0x1bfc22c9006802f 0x17140648017019b 0x3261728cd2802f 0x5c121c6091811) (w 0x1c942478696802f 0x2b2c0d48cde85cb 0x2c043a54359a0ca 0x1a3c4c4801486b7)) (q (w 0x30344b483e68a2f 0x90c30043e78582 0x121c0ee85c50dfe 0x155e76885da8487) (w 0x17c434882250cce 0x451c18c875d058e 0x171437f83dd0eee 0x6845a482248be3))) (q (q (w 0x1bfc3068e73227e 0x5842de84b68bf3 0x199c49587db0132 0xb1c1f0851f0286) (w 0xd0c607830f1626 0x1bfc76885750bf2 0x18c2f880170b8a 0x3429b81dd002a)) (q (w 0x388204cc4870486 0xe0c76886a91c9a 0x116400b80990a8a 0x121c121806308a6) (w 0x155c52586a88133 0x58630485c51da2 0x90e25a84af1c41 0xc6418782c10685)))) (q (q (q (w 0x12be14487f688b3 0x2f2225bc4371a91 0x17c64b2857584de 0x121a19cc6090671) (w 0xbe40d682f3058a 0x290c12b8dc48bf3 0x1d2e3b6885a8ccf 0x1a6219cc5e50671)) (q (w 0x604455469987b6 0x5f60be8aec8303 0xc9a3acc7691aa1 0x18745db4327866e) (w 0xd661ed83588eef 0x244a060c8bf0181 0x1da40ac47a58eda 0x77e3b381de82b3))) (q (q (w 0x2642084c6fd0211 0x18d43bf47db8c66 0x8b615b822c8eff 0x44aa2f4c67b0bd1) (w 0x1e0449a467b8dba 0xf9e82583e690b7 0x20da438c0d51465 0x126c7a74837820e)) (q (w 0x85610a82789157 0x180a13cc593115d 0x2bdc43b46038dfe 0x5ae10a816a90ef) (w 0x121a10acd2f0e99 0x41b221dc2c90876 0xf5a3a6d0650642 0x4fe3918387027e)))))) (q (q (q (q (q (w 0x34b210ec6330439 0xf8465743d7886a 0x22fe1f08ef8915f 0x121a457c6fd115d) (w 0x86464048c7801e 0x244e3c38e8091a3 0x24d66568ac31e09 0x262618d90650621)) (q (w 0x2a124c8c70d1369 0xd141804a3386fe 0x8472f4347868e 0x2d8c0f88b41004a) (w 0x170c15b81bd1f0a 0xc945c44a4b831a 0x38e46718524950b 0x3cec2ef4aed820e))) (q (q (w 0x892580c1a70882 0x2cf637682c72076 0xd4462e81e118cd 0x37411643518222) (w 0x30944108af71a2e 0xc0c116c825113e 0x2d2622d8b78904b 0xcb4105868117c1)) (q (w 0x75486886028d03 0x43442f980588c07 0x23745678b0b09a6 0xca437682c714de) (w 0x1fc202cc1d52286 0x2b3e3df87c91116 0xf82585c1a70419 0x246a231c68308c6)))) (q (q (q (w 0x31b248dc1070b22 0x7825b6c76f0d06 0x348a5c4cdfb22a2 0x142c71d4b9f8eea) (w 0x89442e82c70e46 0x25bc37f8d5b1c8e 0xf5e1eb84b70b8a 0x17144d38437185d)) (q (w 0x10d482e85da8e47 0x25be7b389c490bb 0x2ede0708bc90f46 0x2c7a5f0c8431cc1) (w 0x6145944b1f8582 0x191417982f506c2 0x106c0fd83509653 0xf7437e8709025a))) (q (q (w 0x7ee1918c670ee6 0x4a2191c1d514a5 0x31a21a8c12312c6 0x163c2c484831996) (w 0x12d433649639f96 0x1644333466d848a 0xed41fa8ffa94a7 0x40406443f586ce)) (q (w 0xd444268c229813 0x303e1378d191e32 0x312e33a81b90bd5 0x255e32289571995) (w 0x36d262ec5911efd 0x258a634c367057a 0x70442ccab310b2 0x9ec1fb8ac71082))))) (q (q (q (q (w 0x216442041c1820e 0x41c8b14859820e 0x32066428f86958f 0x320e1e0859916e9) (w 0x2b52656c7c917a5 0x3fbc6984317862e 0x295c53e890b2006 0x220443f884314c2)) (q (w 0x400a657c70d1116 0x337e1bb827f1b7a 0x294a671cac31215 0x1fc2691c90b1586) (w 0x1fc641c88411566 0x34b61bc8569216d 0x2a9e2c98aa71d09 0x2cb249dd15b1275))) (q (q (w 0x1d1417d812b0a5a 0x16242818aae8257 0x18340d0807a9a93 0x23401a8f609aa3) (w 0x42fc150823b08c2 0x442c0d08d51040a 0x754596860d00c6 0x6862588b52806b)) (q (w 0x1c643c944618bb6 0x354642790d28c1b 0x15942d8849d0e55 0x40454e8d50893b) (w 0x3bc22d8c59314aa 0x2cf41894d518a1a 0x21c58546998d32 0x368608085289617)))) (q (q (q (w 0x31d2391c60b0e45 0x15c0f14c75848a 0x105c1c2841a9b53 0x19846d343858f0e) (w 0x105e1568395194e 0x2a4256ccad9198d 0xe545484cc79596 0x36be3cd8a349b57)) (q (w 0x173c2e684a1181d 0xae01586da8943 0x36ce6378ea105f1 0xe54434851b1415) (w 0x164453b8db490d3 0x24405b4dbb9c82 0x3a5c01a88548123 0x2eca01ac1d51d5e))) (q (q (w 0xea4548485598aa 0x315615f8cec8753 0x33b608586d11c85 0x14e44fa89611331) (w 0x24940798e6e9333 0x2dd4098855f0ad2 0x28144fc870d14be 0x14dc299886913d6)) (q (w 0x3fc62889fb075e 0xcbc3c383851286 0x267429c89ad1202 0xe162f38f908263) (w 0x4c4434c53913e9 0x4c629e8a911332 0x20924ccc70d165d 0x9ac8384825837a)))))))) (q (q (q (q (q (q (w 0x26761fe86c50d9a 0x3dea40fc81f1889 0x27ea52fc2b7045a 0x271c1ee89431bf2) (w 0x385449283ab13f2 0x2a1462f8f111bd6 0x1e1c16683250df2 0x1efc45843ab92c2)) (q (w 0x271e2c881071af6 0x26b43cbc7971285 0x6f43cb4a858756 0x21a41d589ad13de) (w 0x1e5e29c897d0262 0x27a21cbc407072d 0x2cbe29984079a56 0x2f4c3df88791591))) (q (q (w 0xbf420c82af11d6 0x17241cb8b2f075e 0x249439389610f0e 0x359415b870d164e) (w 0xe5e3598ebe85fb 0xe5c20c83af165d 0x38ac2e28687070e 0x359454282fd13da)) (q (w 0x2c9c49287971c2a 0x25843c382cd0e1a 0x21a41d589ad056e 0xbf629c897d0262) (w 0x445219cc6830671 0xf647c18e750e3e 0x1b143658b430cb6 0x1bcc4b087871946)))) (q (q (q (w 0x423c56447978c36 0x36c519881b0f8e 0xadc4b08387124a 0x23ac40f8942950b) (w 0x25f415b8419055e 0x5942b89114903f 0x2494068809509ee 0x308451981230402)) (q (w 0x3fc3668af70f8e 0x250c32d8821104e 0xebc1fe83d91ef6 0x1a2c3448a85103e) (w 0xce44f781bd0f2e 0x1e1c4f685ff0c36 0xeac4d682b712c2 0x297a1fec9fb12fa))) (q (q (w 0x1a2c4f783871a1a 0x5b23cbc9610d06 0x2cc6cc80a10b0e 0x250c04a89ef01fe) (w 0x25841d783d914be 0x2d044f740a1855e 0x1b941b08ef71f62 0x1c40508f830832)) (q (w 0xabc3cb82b700d2 0x339c4a140a18f0e 0x31144a140a18142 0xebc60e89428f2f) (w 0x35406e81b70832 0x345c4b98fb706c2 0x1f6457b88231f62 0x23ac15780a10fae))))) (q (q (q (q (w 0x27c44e987870f2e 0x2860c689fb056e 0x14cc265895f1eb9 0x3bb45cf8d990d8a) (w 0x27bc6b286831bda 0x25cc7db80d100a2 0x1efc57b8b0f1a2e 0x16b43c380a10f82)) (q (w 0x27ec39382b712c2 0x250a028c18d0b92 0x249443080a181fe 0x25f417e83fd00a2) (w 0x14f41d589ad056e 0x146098853910d2 0x27ec1d786f7080d 0x18a4772841b0e12))) (q (q (w 0x1e1c0288337055a 0x14e443483ab135a 0x248c49240518262 0x1bdc1b0839b13d2) (w 0xcdc1568b51083a 0x133488a42fd8f0e 0x15bc2be86c50d9a 0x186c42d8ca70cae)) (q (w 0x2b244b08787009a 0x1444fc82fd07fb 0x4c429c83ab135a 0x35344a1405190d2) (w 0x2a7a098c1bd045a 0x14629c912100a2 0xbf64be818d19a1 0x39ac1d5cf111359)))) (q (q (q (w 0x101e06d878706fe 0x105402b826303c5 0x6141b08327040a 0x26b415b82db05b2) (w 0x101c4fc8f4707f6 0x18a415683370f0e 0x28409141e381b6 0xeac40d87c701b6)) (q (w 0x1902050c78703c6 0x78e3c38e930dba 0x27ec08383cd1a15 0x3b944f48a05135a) (w 0x78c4fc85331e22 0x24940b989eb1286 0x1e1c19b86290142 0x24940b882008143))) (q (q (w 0x2bdc3e38a33024e 0x6f41818821104e 0x25ea0f1c2b7020e 0x223c52b8fb70b3a) (w 0x1efc223827515ee 0x2f4c52885f50f82 0x250c47582010202 0x6342e189d302e2)) (q (w 0x224c3e384a084eb 0x249417e88191036 0x170c0c68bb504ea 0x78c4d68c7913da) (w 0x38544f589e913de 0x274c3c385370a66 0x14f402880a112fa 0x27bc09889ec83c7)))))) (q (q (q (q (q (w 0x2844be860f0c36 0xc944d682b700a2 0xc0c0838ac88263 0x27b415b81bd045a) (w 0x2e7c2de89ea845b 0x361c67f427596da 0x33fa1d5c943064f 0x24944a182fd155a)) (q (w 0x27ec1d589eb02e6 0x27b411689ef04ea 0x28ca116c0a112fa 0x3fc15b80db2172) (w 0xbf64588ac884eb 0xce44f781bd1a99 0x1efc52c8cff13f6 0x24940b888eb05fa))) (q (q (w 0x8b44a182b704ea 0x10341ff89ad0262 0x2844be81e3064a 0x2841fe413180a2) (w 0x14e409889f900a2 0x2dd2050c53d1536 0x4c62c88df30da2 0x2e620f1c5a11285)) (q (w 0x15a45ba8b91075e 0x249402689f90e1a 0xb046ba8c791e22 0x16440f189ad0df2) (w 0x1e1c70a853713d6 0x6f441b422d865e 0x45c0738e0a84eb 0xb045208c4717c6)))) (q (q (q (w 0x193c24c8d2485fb 0x16cc433847f1a2a 0x15a405480d30be2 0x27c44e9892502ea) (w 0x2a64f589430b26 0x2a4458817111d5 0x111c3df887f111a 0x6f44438f8f04ea)) (q (w 0x250c2c982fd135a 0x25f44fc8e1513de 0x14dc4f585ff13da 0x25843798d531dca) (w 0x8b42908a9b13f6 0x1e1c29e80510a72 0x2f040508a91065e 0x2cac668405190d2))) (q (q (w 0x2a615b88248143 0x19f40e18bed04b5 0x2912116c3cb04aa 0x28ba12accff169a) (w 0x34c84a425b80a2 0x2a9465f82f885fb 0x2a4219cc3951a22 0xc6c54843ab93aa)) (q (w 0x101e15d8f9a87fb 0x103608a8113090d 0x11fe02b8055061d 0x2b62250cd751521) (w 0x1e0418d8181072a 0x143408b90808303 0x3cfc4aa431b8dc2 0x1ff441783d0872b))))) (q (q (q (q (w 0x1e1c3b986968997 0x171475486a88b7b 0x3a0234bc1af0c12 0x96416b46f78efa) (w 0x239c4708be5168a 0x411414e42599dd2 0xf5c4fc429d9216 0x2cf430143d78c12)) (q (w 0xca486586b7219e 0x180e2e286091ab6 0x1ade0ee89591c45 0xb244c78d39075e) (w 0x61400b8a91056a 0x1f5e37a8e9a8f2f 0x281476b85190f5d 0x1ebe08980c50196))) (q (q (w 0xc4c1d783571d45 0x1e5c3eb84270f5e 0xf4727870d10f6 0x176c2ee86070ec6) (w 0x19bc37a86af0e0a 0x171407786031dee 0xd5e00b8a910c12 0x147428980cf12fd)) (q (w 0x1c3443d87af1b2a 0x1d8c7278d39094a 0x1bd42ee86cd0c0e 0xe5c54886851dee) (w 0x171407780170c06 0x143c00c40cf8c12 0x196c32c822514b6 0x1a146ad86f5019e)))) (q (q (w 0x33e30485c501de 0x393c0b18259124d 0x17743038763030a 0x15745d08b330c86) (w 0x144c7688e3b0e16 0x11141d7851d0a32 0x33471180630632 0x19bc37a80cf03ba)) (w 0x180c1b986851dee 0x2a4430485c501de 0x67c357002e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15717659148632993046855689),(2,37783101313557161721692201),(3,1805979735667294212),(6,163),(7,119860593524869),(9,123615026459538941398024208),(10,119860593524871),(11,127008962437301),(12,119860593524883),(13,76473081297118850762317849),(21,32039854985043497856811029),(23,515044718053547161499015979150),(26,594281042772502825494090424482),(28,1139537711398584407),(31,76171182104311845520310405),(34,15348082927576656674823),(37,4685909879624235917343),(38,1139536063473451095),(39,1148557008100139191),(40,16711688304),(44,5050914272654343720800708505968802),(58,37783101313557161721536541),(61,70126220757662197494333593),(63,62870046267194771252543621),(72,62870636581019528467644549),(75,560806444472314431148010424366628035960861),(76,5172586446448372684989348843765892),(78,66799497952345728448790661),(80,38388006895661207014055961),(81,1843400),(82,38386973832963681350492185),(84,31133566345106709893292054),(96,38388006967746290789048373),(99,139654621216855),(100,34154552751081375735660552),(102,8560329705974398378119),(103,338961285132431384728069834368717983326273),(107,71939646596753318401589398),(111,950363987329343654),(112,19949194611137382822494212),(113,846777897163399315),(118,990907379897245849),(119,9187550532977523703905),(132,77077913376038257987870882),(134,20771337609743961784390301034488209425),(140,117659959230615),(141,1121500773102297223),(149,77078208519438739678093481),(152,4685909894469454905366),(153,124825391327875843876003871),(154,463918594066161671),(159,66195809909387146512580765),(163,5172640921854877449831331848855574),(164,10551960982613777358867),(172,77078356138415229255475362),(174,66498963579883003948712076),(176,5050891988826462662457761843183748),(181,18611342099260499994968268333807779889),(188,1540282755714834454),(189,465557787682868470582723969438175038078995),(190,9445872497403442348197),(191,9076843046386605293731),(192,9335137989766461972661),(193,1148557009375502524),(195,1031425481885761669),(199,10920927381589449711621),(203,10773132750418941878276),(204,10773348923201055662084),(205,10773348927599370608644),(208,623994324093810188260768194756),(215,810742502202318980),(216,1026915284316102788),(217,1026919682631049348),(219,2150098843603716459575852614696964),(224,170159960956085298319662338306328173600793),(227,10846928735012546469894),(228,1824013929413140486),(229,36997716954740925359774937684648262051865944965124),(239,77078356174431381488050338),(240,1035923583082487942),(241,109959686316087),(246,11843025890646184722440),(249,10920688686960707051525),(251,8375677594009993519254),(252,15790975927630359339028),(253,631424682789086926265262555289),(254,140754468380829),(255,6936791021115222950025),(256,900803498021822473),(263,122113314269304002955452469),(264,6247229765882245932743214602797062),(266,519972560685161018099072178292426002579486),(267,1806001728584532012),(270,14020390286112150470763),(272,1855551772463710237),(274,102266259734690),(278,1052357243690982082456530075695),(279,307041168638461097597651427356),(280,1603336999258267693),(281,126034501461787381667758092),(283,105016045478050),(286,567044850418962585529831628948),(289,1121523316177870989),(292,1657386790648406055),(298,38388006882151508784439321),(300,2576175537922622588514282166984740),(301,16107708528),(302,76473007604735746594119816),(306,13825794191),(311,1261055727171215367),(314,31133308234805965547053076),(316,29319845718411576177057817),(321,616566985904869154411413684248),(323,500954132675016962066740764821359937667089),(328,38387564200849226951163935),(332,633883637574137173534135525521),(334,122113314269300151913193513),(338,633883637721724649017456173201),(345,9372026958920956649616),(357,837769598330101906),(369,67132261031769992436841700808414363654),(370,76776087835077566113726638),(382,144295842390971137499199812168315419279364),(383,11437445232199360462895),(388,71939646596761015520010423),(389,70126147164347283568476294),(391,855785096552431766),(395,13023910245339240800273),(397,5152261941441964641189320545435782),(401,70126220802706441380372616),(403,38388006895662307666550809),(408,101715093651496),(410,3121461),(412,631425893449098647704700362900),(414,115465034463106035932995606),(419,1396149423549374486),(422,1270082716897075218),(424,123622995624126564679229460),(425,423386195406520339),(426,846776247694688403),(427,42706500281338654534039435572908138561),(428,8449478085502700003490),(429,4686022494354267422768),(430,14020088513050473570349),(438,1711436584052023325),(449,9187518997881305768086),(450,6936898554770341732061924385153049),(451,869298643609600157),(452,71115989949248703876587916558055432221),(454,58488323989294119294436829104760209412),(455,28412155085388391460806675),(458,58488547095799759462933123253595029532),(460,9445872508950931841197),(462,8449437548707872874653),(466,2213847999418284015624),(467,1135012671898681500),(468,77078282130749906077515828),(469,100616656429108),(470,38388006967749042118574128),(483,1720444882952609823),(487,14093884489946221633567),(490,311992928758686608703401328670),(491,76171514199764864521920636),(492,1148524020670759074),(496,1148522920622260386),(498,1265563178176503830),(499,74356022284786947610296468),(500,1540347084392816662),(502,250079908047615778067237208072),(503,1711436585126035507),(506,4686036004053637881904),(509,1139547610426122409),(510,106115288719412),(515,15385134050510213914643),(516,1153061709319733421),(517,122113314269304002955452476),(518,118209782145156),(521,58337681405931764137042065),(523,76473450290564718604460194),(529,9335174030110903541857),(530,1878056574447427625),(532,896305396087570564),(533,950348591616016516),(534,574474000446768720772995268740),(535,945889557857517472536567668761),(536,178125984538628),(537,990907380501389460),(540,990907380232790149),(541,69823915596854736243204230),(545,1026932878649892996),(550,1240298252897607266446453319758320352343140350508621340749926712344585),(554,33249260523574189116170278),(556,5030646706240392600735480630411414),(557,963883583378350214),(558,1035945575865442438),(560,76171182117838041391014084),(561,42540468476323464265271964066251202722),(564,945894393560868001294238335014),(572,1585388571379556383),(575,855785096552194183),(576,3800452665380647936007),(577,15053020595190753755202),(579,9798992004),(581,77077913371520365246292130),(582,932334193106534532),(584,1261037034399662085),(585,63475837468670134038831197),(586,65894242622850078675615876),(590,114860939934234693262360653),(592,106115154288692),(597,13577871053488552017967),(598,1022611318753575902177330470999),(599,11806479192864413949969),(601,8523224525002509697087),(603,1085494519158874285),(608,239478005787934450217542915456459301486161680180330500),(610,38387195238940657437827097),(611,13209454080476299665487),(613,262462633466165444101101944862),(615,7637744768020833730696),(632,626470506219255790949660500104),(636,77380144857962415681773744),(638,594281345004146902877802709192),(639,628946386297930151885490462885),(643,15385071001762416197637),(651,631423777792034362898391646343),(659,51510140682738183577860895747749429270),(661,1153058409375260853),(663,122608969900183),(671,1540300897656692758),(672,1661854653530554376),(673,32644797613767974040444964),(680,1873550777609060432),(681,124826092304153396034289690),(683,8707908163813708087502),(697,1139540462795194525),(698,983009019209995691254668738564),(699,1540282755446136851),(701,614061784984505345747435421721),(705,9335083938325132976273),(709,1585336894333083677),(710,1585320401323122719),(714,14093884496543895789647),(715,1585320400517718047),(718,1540281106178498585),(720,69824827285535),(721,3579091732646768853000),(722,1878069771338743868),(724,139653010940118),(725,1071984270166769830),(728,56830176156968597781785874137180528665),(731,12986944728738600427537),(734,9482747981599390310574),(739,15436906723),(741,34156213174253781957345348),(745,13134644792563807584292),(748,139100570427549),(756,4685936919365754150934),(760,983009019209995691254937231378),(761,5152326320672602172008432993231014),(762,1771072098453726347272),(763,1771072099553237975048),(764,8449455563656137965702),(767,1148554810352246968),(769,75264524678141514033324201),(770,38387896273771052065546287),(774,77682892880257378365997248),(783,77380587593330983257538729),(787,250092300902379941463010287641),(792,1376296),(795,123160269340877),(797,623994324093810174514053849224),(798,1144046262788087982),(799,38386973832963681350451225),(800,1153060609606557853),(809,1639378441399312433),(810,13429788191944442740780),(816,8412562077158187901096),(817,15385071001762416369684),(819,1720444885033271343),(820,1080994217999302828),(821,1135039063399170220),(822,138554371768461),(829,626473528865958842727098843298),(831,16711385116),(832,574474000815780173888225616008),(838,1062977070778040541),(842,77078356174462170967818414),(843,5111783786803857670274693641601156),(844,40878649498135518818456321110381445270),(846,77380587588826833874542796),(847,2292174757820739162940198124306436),(848,2039904),(850,4169459615997507649616),(852,1121523316177797284),(854,74356280566225577106915463),(859,75264155698201500560318599),(861,76473745681695617339662520),(877,32039854985043497856811012),(881,9335174030110970650808),(891,9335174032859749425333),(907,10920936384940078211079),(912,225),(913,623994323872435733182329290920),(914,1144052860663316666),(925,13577871106268465733673),(931,4169459609949992255536),(932,756683909819277361),(933,1148557007093506231),(934,69822587350213886613987490),(935,53171412006152339592386521244270780445),(936,4706014259679983407852216439144582),(940,1148557009375166637),(944,1153061708313116862),(949,1040432130579177619),(952,1148554809748234424),(955,9445818459157327061168),(957,5192905983371837441557511305314479),(959,33854018585804027250196524),(961,69822587354720235020370070),(964,18135842865286575351300104),(970,1751936540138848260),(972,1769950938648330244),(973,16913473660),(974,109957001453591),(975,1751958533056086060),(976,1823994134176776196),(977,1842008532686258180),(978,9408979020804250935458),(979,15385147558008749203476),(980,2398346971949840908296),(981,226505905651804),(982,1445717610041311280),(984,19948751844240868136501252),(985,107604728577300715888910341),(986,3350797),(987,15237582613718174720022),(988,3481873),(989,13023761630398553096200),(990,1612345298225864751),(993,3449113),(995,3514649),(996,3547417),(997,3219739),(999,2892061),(1000,3514653),(1001,3547421),(1002,3383583),(1005,37480722248663321169739820),(1006,3547423),(1008,15385147558008749203492),(1009,10810269458237556883522),(1011,3350821),(1012,1107986675685154966),(1013,3252519),(1014,252559716987521837668862312452),(1015,3350823),(1016,1445725305884565583),(1017,2031841),(1018,2398346971949840908308),(1019,1441220604597764125),(1021,3547433),(1022,1769972931565568044),(1023,14352044320389790793794),(1024,15237911378141716725785),(1025,14499618272979467206722),(1026,1819512527466643500),(1027,1842030525603495980),(1028,14794766178158820032578),(1029,14942340130748496445506),(1031,8855504620655411175605),(1032,224305472905220),(1034,4612077861835095908377),(1035,141295700901952),(1038,14056905428455328612372),(1044,3547447),(1045,1540300898059345987),(1046,307041168638452088749129302044),(1057,3547457),(1058,3252549),(1060,4686035998008136097852),(1061,1153058409375260841),(1063,153933305790469),(1064,38387453493361539474448406),(1065,3318109),(1066,115465624213973144219402310),(1067,1878068121400131634),(1068,436943330606093884218115532847272180260870),(1069,76473450466229845700911272),(1070,70126147164360480325681288),(1071,3210003715043230949396),(1073,2039832),(1076,16712073328),(1078,3579091736498750930966),(1080,391842307055493139),(1082,232759023920552554471440326663),(1083,126034243279434541378641926),(1084,1022608598670229528097451335705),(1085,4686035998006323879967),(1086,107605761626495690282967060),(1089,2892057),(1091,3800421130838347161625),(1092,13134568224770857803817),(1095,3416421),(1096,3449189),(1100,14020088513050473963580),(1102,3449191),(1103,3481959),(1107,307042076661112988414421516332),(1109,307041169708493862060008423452),(1110,9408884439712303341743),(1111,77380661380303427321823394),(1112,10330568524684251570193),(1115,1337631218984419376),(1116,3481969),(1117,14020097521897922011165),(1119,631423775873361286408464285858),(1120,136354073264332),(1121,4612194980714980483113),(1122,1967609153070722035388248335024153),(1123,981897982155833478),(1124,4612194980714644938793),(1125,10331293621817249603609),(1127,6641530511650326749316),(1128,1135012671898640540),(1133,72845197002109745213046920),(1134,8560329705973257527465),(1140,28412966787175725985407001),(1144,26296424243129542303227924),(1146,77380587629366377950445736),(1147,28412966787176825497002004),(1148,2031712),(1149,589329584920166268654061821960),(1150,626472622134718654160500687036),(1151,1585329197751574557),(1155,77380587593326032837787810),(1156,8449545644995675234440),(1157,1441221704109383721),(1158,99516138307731),(1159,2251609936497299083896645445173292),(1161,9187586566722411831477),(1162,633901773084911521688450408616),(1163,13209454080476500992079),(1164,2213857015963387609108),(1165,314470925933356879279032705049),(1166,55617266225352479594782781),(1167,3579082729298489434143),(1168,2213848007114865426452),(1169,3210003715043230982169),(1173,810733705035423879),(1178,4686035992508765798431),(1179,168797668150216573936684183444274720972806),(1180,900819986870902807),(1181,77078208564475836403204296),(1182,1022594089789506730268404990039),(1183,631405037375556232685008658455),(1184,8523251547150365376647),(1188,1139516820946182196),(1193,28412966764657727445843988),(1194,307041169708493860410606764060),(1195,8276163990502839726534314276036674),(1197,28412966764657727714304022),(1198,77380587633869427754893516),(1201,1010265462141191375150966825026),(1202,1261030437598470149),(1203,1261037035473543173),(1204,77075810226508334890238102),(1205,14905446628856040898589),(1206,15237447501881062907935),(1207,67798660490777699302040510613112242205),(1208,13208377720165559361615),(1210,1010196854899879905402200621122),(1211,136347965448279),(1215,1126035161940942995),(1217,8117414157133615865989),(1218,6247232244784786599469680049668102),(1219,16644644960),(1220,609124836751527081486377599138),(1224,14020097521898996146268),(1225,13577312605488041173069),(1226,4612235510914549719069),(1227,3579082725447514112020),(1228,4686036004055584063548),(1229,7896017197252722999317),(1230,42540448193915069576445252782882545849),(1231,3579091732646768853012),(1232,77380144655277889709908113),(1233,3579060207449779937300),(1234,1012738318503066872746860396548),(1235,127008962584740),(1236,106390158148574576292544591),(1237,1441187617906696221),(1239,1000348642941646050462498267156),(1240,109957673115735),(1241,5071211536631588105248280392671397),(1242,14020088513050473963612),(1246,67405252188283597323616392),(1250,1010265461698437987236542169117),(1251,314466089639593433929370247185),(1252,12987016795678822875185),(1255,14093884491596093415511),(1256,2271904730338006202848682145497134),(1259,3579082729299630088217),(1262,109963377123391),(1263,1000293939306801620495058313269),(1265,136349240836228),(1266,1603420021110743107),(1267,479170744036687511012086748975743252226077),(1273,77075810226505036154028182),(1279,139104865722574),(1281,1441187618913329169),(1282,139652338819167),(1285,633901772789642016570379354272),(1290,10330568524685056909337),(1292,3468379737509561810964),(1295,15089733919008555704326),(1297,1031448572972048548),(1300,9076870068535266394247),(1302,1955580071587468197908),(1305,11363757328498918924313),(1308,1148557009912299708),(1309,762647537465770515498914979876),(1310,12618036870511105556559),(1311,76473782579684604398510133),(1312,1148524020133961878),(1313,1720444885033271358),(1315,6383316631413488566420),(1316,103372529486863891299975190),(1317,38387195256940211869229097),(1318,8194407948685255838305009107566612),(1319,3468379737509561810952),(1320,3579060201952221798408),(1321,14093884498192760496175),(1322,12618009843414641926169),(1323,3383639),(1324,3383607),(1326,2287643992258225815572),(1328,3416445),(1329,3121505),(1330,37783433354953239219109968),(1331,4612235516962065334364),(1332,4612235513113774637133),(1333,34156139337704901708029969),(1334,846777897163571333),(1335,1071984270166614182),(1336,28412966787180675398500377),(1337,13023973324872827199510),(1338,12655038443398636167190),(1339,1540282755446104086),(1340,11437373172956055117855),(1341,633893309312767021187264168093),(1342,3383679),(1343,3137917),(1344,38388006873161902521286687),(1345,38388006967746293205270608),(1347,11363568183911840456729),(1348,1148557009912430812),(1349,2150098845719558013830939430526982),(1350,423386197285609491),(1351,12618036868861837647879),(1352,1474612),(1353,16711680064),(1354,1572928),(1355,2031769),(1356,153),(1357,16711352344),(1358,1540282755445891091),(1359,24),(1360,1148557007965921468),(1361,3925366737142386083887481836387264635949473836),(1362,1148557007965921461),(1363,3579082729298824781846),(1364,4686022494356415168604),(1365,38387896287281850679541840),(1367,3579091739247999860806),(1368,15237506057473787895815),(1369,3514721),(1370,4169401060404111048721),(1371,255944016192933683448195731963161951190520345867264022),(1372,1445688469291941924),(1373,1400648624526098452),(1374,115465033918161135642271766),(1375,9408979024653212639413),(1376,14093884498192558989367),(1377,3137857),(1378,14905446626656480772125),(1379,1445703312832929799),(1380,16711745622),(1381,869298644079460514),(1382,1112492474403037332),(1383,1265581320789745743),(1384,77380587593332631719485585),(1385,1153058409308151977),(1386,10920981420936351916049),(1387,38387896287284599861264464),(1389,226505905651792),(1390,262470492037476332793191841836),(1391,77078356138427326098120900),(1392,631424986791600399434116333730),(1393,10920927384338698674214),(1394,103366442524819),(1395,896315842521899142),(1396,9445872513898734166197),(1397,9408695262688423854230),(1398,56826647007790112698964401251512688646),(1399,1153060608666992797),(1400,963853893275656326),(1401,141304224686144),(1402,9076843046387410083975),(1403,3416373),(1404,9187518980837935972488),(1405,623979815286658158755778363540),(1406,8781695141206178586793),(1407,7121258459653295325332),(1408,8560320695473521459333),(1409,616563963369094323335022846103),(1410,1148557009912398008),(1411,9445854497302006636713),(1412,2810232856300132929046583392310570332368117857),(1413,70126147051758943091368069),(1414,1032519373351505834276999733268),(1415,3383655),(1416,1720444883154198590),(1417,950360688727212182),(1418,77380587593326032367927453),(1419,38388006967750141026107440),(1420,1121499673590669445),(1421,616566985794377865346520776836),(1422,85838345315539249942134796),(1423,7932928714644005372054),(1424,38387896287284599256899625),(1425,26296534932603932728795161),(1426,1860016886029533206),(1427,37783433305389451108917273),(1428,3732411555168788437774706762621020),(1430,1040457421293019305),(1432,1441256892508151861),(1434,34154552665510234036535304),(1435,138555176222816),(1436,2629929),(1437,1044961022799585444),(1439,1108009767845454002),(1442,3449175),(1443,38387896170176713347817497),(1444,42207978933214922353554038862598701190),(1445,77380661434359819607441570),(1446,3137847),(1447,1441214007528095761),(1448,9335174032860353331369),(1449,76171182117838041390874820),(1450,569516195697485668369336287366),(1451,1139514621721690274),(1452,3449129),(1453,1661854653530554404),(1454,4611978786491718869014),(1455,37783433305411993916276796),(1456,76171182117838041390874757),(1457,1387141674270367780),(1458,940942028867029695485570416676),(1459,828762948898160788),(1460,12618144956902162448454),(1461,4685936913318104653886),(1462,77078208564476386293039201),(1463,1396149973036736550),(1464,9408979012556504359093),(1465,13134545706772720951337),(1466,4686022487209388245054),(1467,38386973832971928358608918),(1468,628947897750361596845895565510),(1469,9224480046622017282231),(1470,3514711),(1471,2810167),(1472,10920936388789107236900),(1473,12987079838376689066064),(1474,1612349146651058246),(1475,4612172460519632535612),(1476,4848070368971887026478075889385639),(1477,3579091739246523301948),(1478,75262753538481367301767316),(1479,2398355985748044693524),(1480,4612235510914550038588),(1481,9445818464106941382829),(1482,188572754493532),(1483,633883637795502616463772221585),(1485,153825244086837302079562842845804893495300),(1486,633902376256405123706014400657),(1489,9335174025162362724533),(1490,4612235516959917514800),(1491,8117414155484147056661),(1492,28412966863738020437475350),(1493,28412966809694825110355993),(1494,16711598134),(1495,1764733055693061634021262897496068),(1496,17047691390),(1497,14093884496544566927454),(1498,3726634145196720463891),(1499,3925084980185476490402000250748499459504652292),(1500,13245334269153927553118),(1501,16711483432),(1502,3579091739246523285552),(1503,175933739245628),(1504,2039894),(1505,139650863194285),(1506,1585329197751713809),(1507,193528073035868),(1508,1787965337157812228),(1509,1010193228122421061514877747227),(1510,114859316620751259287593005),(1511,633901471333153050184327233708),(1512,1080989268317282413),(1513,1261030437330010129),(1514,63477776521383864667660945580599287852),(1515,8892402627796626964589),(1516,9408965501757622247605),(1517,8377207150223629689048501349703702),(1518,846777897297813668),(1519,1121523316177813670),(1520,1950094376940412945),(1521,117657945956485),(1522,3547445),(1523,1603340847884836900),(1524,1121496924677243028),(1525,1783483730447679532),(1527,9408965512754617892927),(1528,1711436585126035539),(1529,1031448572636569773),(1530,940942028867029695485570678852),(1531,14610298737421724516418),(1532,11437373174605322436639),(1533,1540298698364862486),(1534,6789217066326523355284),(1535,563012082002829357),(1536,3023201),(1537,4169450602750603296816),(1538,26296350433634148675690504),(1539,89464680070542517336350758),(1540,279800745413419528413704822792),(1541,314470321470415540720478142508),(1542,828761849185280148),(1543,693272718940605455992835219474),(1544,77078097884006443927306402),(1545,900799097895395409),(1546,1121499673590669476),(1547,154487894016080),(1548,1121500773102297238),(1549,9408961000907847622825),(1551,1144050650632871967),(1552,2287643984011888607240),(1553,178125984538633),(1554,3481897),(1555,1771072098453726330888),(1556,55315034761450421757214855),(1557,63477573991950504935607605853692813374),(1558,124827789418116226006450201),(1559,343044507402265591544174252189366915236005),(1560,2398355975300804935697),(1561,74960337620641672521244806),(1562,2398355979149095649300),(1563,9224227824150620070042),(1564,14093884498193834295375),(1565,26296534923593984560586777),(1566,9445881522749001547966),(1567,1720444884026638387),(1568,1121513968785481862),(1569,136903023714438),(1571,1148524020133961863),(1572,13209409044479287418887),(1573,13208377720165357707305),(1574,2535581006945598197911548173189161),(1575,34156213174254881670037540),(1576,77077913200372033191690400),(1577,633883637574137181230851162269),(1578,262463237633895815541051154436),(1579,34155733495824480477560849),(1580,1153058409308233897),(1581,16711942240),(1582,38388006895679900658098201),(1584,8523251547150365376687),(1585,13209309965288424874031),(1586,15385147566807594008612),(1587,9408708773487305965734),(1588,4611978786491987320854),(1589,9445872513900143747260),(1590,633902378322665666335762530401),(1591,1022420481855627428),(1592,1022418282630906004),(1593,77380661420849018577494191),(1594,130302598029444),(1595,62569032400989367489888392),(1596,1121528813735911607),(1597,13023964316573926596644),(1598,8523224525002509566087),(1599,40878608940755437874414784485063458950),(1600,609138741132487128346504085672),(1601,4686022487209253806111),(1602,9076874545743393079471),(1603,77380661434325732129390767),(1604,9076626847213997645974),(1605,4685968442362645954608),(1606,626473526762809314453939830934),(1607,1612349146651205670),(1608,7748766889280406320438368174661726),(1609,13577375657532561612848),(1610,1080943079768596521),(1611,11807303351597028188180),(1612,38388006850641155605127193),(1613,8855301943827497287845),(1614,1116971876787560489),(1615,9187564042126802657476),(1616,10920981434130827100196),(1617,77078097884015240020369570),(1618,38387564200851427920691238),(1620,77380661335251488196714671),(1621,1720444885033402430),(1622,1950081180317696017),(1623,32245796141091950107607795907161994896838085845033),(1624,1135017067729657917),(1625,767600205018338591858888204310),(1626,4686035992508765700127),(1627,14093884498192089202719),(1628,2029367048981818032136),(1629,846777897163399205),(1630,37783101291044111051563044),(1632,633901773785977887723682726069),(1633,2150190453584585897409895756611588),(1634,609124836788429574634028155030),(1635,869298643609600052),(1636,3456759802610970293228846808983953707041439748),(1637,123314603042287727034376258),(1638,121509860581509),(1639,6936696433976968110220),(1640,11363757328497979400217),(1641,1441214007528095785),(1642,1117003218305556617),(1643,4686035998008270356542),(1644,1396163717401862163),(1645,170158797070203461017491916287379673071620),(1646,11806425149670295044143),(1647,4612235513111626752041),(1648,1080994217999442092),(1649,1724948480633724969),(1650,77380587498728999716487330),(1651,1261038134314082312),(1652,14020088508101261893661),(1653,2031702),(1654,4538335941879778435103),(1655,9445881522749135503548),(1656,136347965202495),(1657,14942159953224739758086),(1658,13208440776058035019846),(1659,9408979023552426025150),(1660,53199119357155448965939336),(1661,9076667383459068944534),(1662,1585329197751697485),(1663,11437553313092724842521),(1664,136347965464671),(1665,3137817),(1666,13134644792563942072388),(1667,208924121587772),(1668,14020097521898996146236),(1669,38388006882169101574660118),(1671,12987016794579311231025),(1673,614076294861681134167680811156),(1674,277330608654923736974124138512),(1675,11363649242107862130708),(1676,342311506240749574),(1677,869298094457921684),(1678,11252991316006586122306),(1679,1139516820879220884),(1680,178126320082948),(1681,38388006895679900658032681),(1682,1603340847884836932),(1683,9445881522748330090677),(1684,1139516820879220900),(1685,38388006895679900456771609),(1686,4612122911576070422557),(1687,210015244607582),(1688,519972560299795235629690440237428496515116),(1689,1031448572972048517),(1690,77077913330981370322059426),(1691,15385147566807593812028),(1692,108312969494662),(1693,1441220604597854239),(1694,11806479217057159716926),(1695,1144046262788169902),(1696,9408965510005369061569),(1697,7932969250889076744342),(1698,1265537886321950728),(1699,14094897809208564785231),(1700,436899747497435206),(1701,1720444884026376251),(1703,3813571725788089097428966604677465285943738412),(1704,1031445274436993171),(1705,631425893670518123384370798754),(1706,1148557009375428796),(1707,194065480204296),(1708,14905446628855839596585),(1709,8892375605650314944687),(1710,15237582624166085443646),(1711,77378373745326616365891759),(1712,4686022485558174400572),(1713,16644644950),(1714,16175145191),(1715,13577366650332836921392),(1716,9408947493957323702462),(1717,8892402627796626940069),(1718,38387896201692564689477661),(1719,136904835915806),(1720,1589840494832894014),(1721,1585336894332993567),(1722,106115154485405),(1723,1139547610493157502),(1724,4612235513113841639501),(1725,15237433991081509568534),(1726,1117003217700716560),(1727,10920765248154238066696),(1728,77380144655278989489971345),(1729,140204713058509),(1730,1117025213370474697),(1732,8449545648294411444359),(1733,1638486),(1734,631425893781140035533712720034),(1735,8560329705973458854023),(1736,1031445274437066899),(1737,2535605765745977991584529250631724),(1739,53171655395067583412431608611286155295),(1740,9408961006405741690977),(1741,77078356160951921304895650),(1742,1265545583842869270),(1743,1144046262788145343),(1744,12617996332615759814681),(1745,1585335794821341201),(1746,1585335794821480477),(1747,1085473625552068770),(1748,1035927981531652233),(1749,139101174472756),(1750,3579091732646768836616),(1751,2064508),(1752,7121271974300132548756),(1753,8560320677882342318244),(1754,2398355985748178911254),(1755,1661881595122647120),(1756,1711505855499567196),(1757,314466089639638481471992684566),(1759,609136625549358428175966994566),(1760,31132238211059700178690070),(1761,633902378359595187678180262094),(1762,1720444885033402462),(1763,66498484090639526938181777),(1765,6789217068525882196125),(1766,86),(1767,4685968444011913281567),(1769,13134644785966536564804),(1773,9408961004756541432034),(1774,14020088513050138124341),(1775,309514329740872988338164064278),(1776,4612235516962065334301),(1777,5172611206156221633643797888123037),(1778,1035950524204638342),(1780,9445872513900143747292),(1781,76473450290564718738555040),(1782,9408924972108614082722),(1785,3579091739247999860758),(1786,1603411766250586180),(1788,4686035998005518393373),(1791,13577312604388260847633),(1792,14093884491596093440062),(1793,115457101755155197662339103),(1795,4538335942979625869334),(1796,37782510954696409709248534),(1797,68915560935102388437680260),(1798,120960977502356),(1801,1148554810352263352),(1802,1153058409979633848),(1803,1585320400987488287),(1805,62870636553997930703454343),(1806,9445854497302611009720),(1807,9150490364358582894632),(1808,1121526065091354820),(1809,9187519006128649724039),(1811,609136019684333933426464112808),(1812,140204712665245),(1813,1121527164602982497),(1814,1153058409308528824),(1816,1035925232349929606),(1818,3579091739248268337174),(1819,563003285842878486),(1820,12617964804669589348377),(1823,1261037034668236822),(1826,3579082729299630284831),(1827,9076883578784056991945),(1828,9408884439714182586569),(1831,2080894),(1833,1139548160517439645),(1836,9187347846801680384133),(1837,67),(1838,9187347846801680384148),(1843,9335137996365948010660),(1845,1387141674270367764),(1848,138554573168781),(1852,93696436884977388666396697),(1853,1135039063399170237),(1854,4685968444013859700798),(1855,62871706577752443885592712),(1856,9445854497302006735029),(1857,77380661380308926490812592),(1858,1585320401323089951),(1860,70126147096801536703266948),(1863,1950120765420961833),(1864,1148557009375502556),(1865,9335174032860353724600),(1867,8523224525002509721750),(1868,51177306242105847302383458256748167174),(1870,846777347407683732),(1871,1031424932129874068),(1873,1441220604597878837),(1875,1144046262788145329),(1879,8523251547150365376678),(1880,9408911461862038323398),(1881,15053034108739421585474),(1882,2039838),(1883,9408924972660920205478),(1884,2576128490155799620174094440783916),(1887,71335183677961894102442152),(1889,131957436235919),(1890,1121496924677243037),(1891,4686036005155297280092),(1892,9335137998564367016093),(1893,15237433991081979469849),(1895,74956610765771158812041224),(1898,4888650045273936086626141507813508),(1899,4612235510914549817373),(1900,1585336894333091871),(1902,1540353673946349590),(1903,1261030437329993745),(1904,950360688592978068),(1905,1148557009375518910),(1907,115457101809203891151839319),(1908,14093884498193632993367),(1909,1148554809747972277),(1910,5172638443557316751253578446143660),(1911,69218419633349396719222920),(1912,1031445275041407124),(1914,1337599329254555670),(1915,1148554810352263394),(1918,131957302001805),(1920,138003474841748),(1922,1441221704109490207),(1925,1148557009173881015),(1927,9224493560170953719986),(1931,9445872508950931742893),(1932,10330518992783858008070),(1935,66498668616648501276983430),(1936,1396163716931960851),(1938,1116978477884252253),(1939,900805695770468445),(1941,1080973868241920017),(1942,1148557009912447198),(1945,1720444884026613847),(1946,115465033918161135172050969),(1948,2576128491667288936085707345477676),(1949,124809335308436),(1951,193520556818509),(1952,70124486763723117422510215),(1954,136905304703000),(1957,1010265461440143036158426333250),(1958,12876304794493026664514),(1960,262460819745340580137078677510),(1961,14093884489946423287870),(1965,8560118009301034123397),(1970,1031427681043259561),(1971,119687567288493311217205314),(1972,77078245444448234050519202),(1973,990907379897245829),(1974,1022421581635739802),(1975,215),(1976,11437373172956055117849),(1977,1071983720276615337),(1978,115461787683026678271713342),(1980,32040297760945562395926534),(1981,11437445230550093045801),(1984,309519165997544756919495245870),(1985,9408965514403885097150),(1987,609136019573626447386241253544),(1991,15237433991081509568537),(1992,103367843486942513972305945),(1994,13577366650333441073200),(1995,103374594950219900188172295),(1996,71335183677961894102401192),(2002,119688342114800850189107244),(2003,402911936794586905668454704529741002719236),(2004,279808000370424893023302664236),(2007,38387453493357689371549721),(2008,11363649245956354228265),(2009,28317776302989068642130713966038496449290116964356),(2011,1387177408666705956),(2012,11953832471272177737749),(2013,2150098845719447346883892655210500),(2015,10920927390935567114248),(2016,1720444884026400827),(2017,122406174390860263425384454),(2022,15089828501747556081668),(2023,119988322751631005075972102),(2024,1711436585125765173),(2025,517249969098023311461261407400700556984364),(2026,18777495616067495222851165422361100332),(2028,14093884498193834369118),(2030,14905541226988472623148),(2035,1612345298024652847),(2038,8296352310013454361379438493581316),(2040,14020088513049668321325),(2043,118479379190005248588890142),(2044,119687567144357779625852969),(2045,1711436585125773371),(2046,55617340012335922936791142),(2047,11363487112520337170452),(2050,17614360255194815450199064448174727207),(2052,2576128490155799620174094575067180),(2054,1333091880732368901),(2055,9408924972109151125670),(2056,1657386792527716423),(2057,11363487112520941248532),(2058,1720444882952626235),(2061,1148522920622260288),(2062,14610330271413866733609),(2063,77075773310498890396647488),(2064,9335137994714801275044),(2065,14610298723676822274079),(2066,11363433064927097757716),(2067,9445881521099398504638),(2068,9445881521098123124919),(2071,626467786025566774630070681732),(2072,11806335077677747380245),(2073,13577312604387119996969),(2074,14905446628856175190060),(2076,9408708777335999340706),(2078,1085493417432424617),(2079,14020088505352482988085),(2084,1265541735216627734),(2086,1603338098971279396),(2091,633902378359595182179548192902),(2093,77380587633858429484122274),(2095,633901771793504323591621427362),(2098,869299743725289634),(2099,13577312601638340788271),(2105,70125372315538792245166215),(2107,628947897750361596845895303334),(2108,633902378470293655521213210786),(2110,136345952182359),(2112,76775866172376166591283348),(2113,12655038453846748413990),(2115,1824030971037630470),(2119,1261055728110739476),(2120,74961075454363176883257360),(2123,13577312605488510509093),(2124,1855542427017584676),(2125,9408979025202364457129),(2126,6936804533563708219540),(2127,4169428084752130891798),(2128,14093884496541143916583),(2129,1657386792527716400),(2130,9408956502806651158732),(2132,9150409312211687325828),(2133,1085493418036633764),(2135,2150158273491163044391430960373764),(2137,1112516666678870180),(2138,636378257774015576790543966358),(2141,609126650177158998776142250116),(2144,28317999314527931696611639795903146108757618139158),(2146,1585329197751697425),(2147,849282484289657082271209676894),(2148,636375536251859229494211821730),(2153,262474421489161483201370275844),(2155,38387453479834795660140561),(2157,1261055726500126740),(2162,77380439942792452984569952),(2163,1932095923027591238),(2166,1121524412534521910),(2167,9408979014204631015586),(2168,1148557007965921437),(2169,9445881522749001294014),(2171,1387212592636002324),(2173,1080995317645164711),(2174,1085494517682479270),(2178,851279296895164548),(2179,8560320698774204096645),(2182,15237582624166085640230),(2183,9150454360302924611638),(2184,136345280520215),(2185,626473226597592430477972045996),(2192,16711745632),(2194,77078356138405333248000157),(2195,77380144848956864553672879),(2199,11474446833129337110590),(2203,144296839149656700434263349706304727998468),(2208,262474118335261271873208705030),(2209,9408961001455388909737),(2210,1139511872942481555),(2215,11363433067675876753413),(2217,693316547372101469488722157590),(2221,1148554809681158351),(2226,15089945617330784911409),(2227,76471347307691621823561876),(2228,1022421581367271574),(2229,124809201172684),(2232,15034032224),(2235,1116971875176751113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196c0078b3f0449 0x33c7108b1b193e 0x180c3428d5b0dea 0x5c30485c501de) (w 0x96443d8944819f 0x34e40c28e4f019a 0x196c22285db0bba 0xb1c183822517be)) (q (w 0xd5c71680cf0592 0xdcc6ad8ef70cde 0x2a4430485c501de 0x33e1eb800d002e) (w 0x17146c780cd13d1 0x200441c40cd8c12 0x3a621abc37319a6 0x204a1cbc2d901aa))) (q (q (w 0xd5c4bc8397185a 0xd5e4fa83730b92 0x18242e28d8f13f1 0xe0e5818382872f) (w 0x1c7c8ad81610031 0x171437a897f05ca 0x5c34b821b0432 0xad41ab839687af)) (q (w 0x18f404c84890a2e 0x388c22b80cd088a 0x89c1eb84870082 0x2a7c08e86970432) (w 0x5c54886f50706 0x33c30485c501de 0x3363358f988133 0x2621abcc7b0b69)))) (q (q (q (w 0x2ae204cc5330a72 0xdcc5d283f90da6 0x614321874913f2 0x5c54886a9034e) (w 0xe5e04c843f1c42 0x80464a81ed1405 0x28c44c588ed06e6 0x1aa40d38185072e)) (q (w 0x14f40da80171522 0x121422d8601087e 0x171430486f50012 0x7b604c8533019e) (w 0x326c0f68265016d 0x14cc22d860103b6 0x13f435481a70066 0x1bd42428243087e))) (q (q (w 0xfac2d686090b8a 0x2d8404c8009019e 0x26406786090b8a 0x4ac2f940998a72) (w 0xca40ea8b2d0706 0x27a2067c6090b8a 0x5c04c812b8072 0x2eb429e85390a66)) (q (w 0x2eb463c89bf0133 0x26454941ed8a72 0x2d841eb848c8133 0x16f431e84851c46) (w 0x1df400686090b8a 0x90e1928e2d0ee6 0x9ac5ef86b708b5 0x14e412181db0d26))))) (q (q (q (q (w 0xd2121c3250a66 0xc94006860900b2 0x12140048b4880b3 0x1aa45a98241035e) (w 0x18242e286f51c42 0x26402c8242872f 0x18242e280ef03da 0x1c944bf4059975a)) (q (w 0x334243848f0436 0x10f422081dd08b6 0x90c1cb85fd0bf6 0x18242e286f50a72) (w 0x1dcc3be8c79002e 0x26629983251c5a 0x1c92077c6d31bb9 0x144c0668f0f0436))) (q (q (w 0x310c1cb8485091e 0xc1c30485c50a72 0x179429b878f21ca 0x17ec00b80990b92) (w 0x1bd430485fd03ba 0x190c5d241ed8b8a 0x171431e82191f32 0x26041458a910c12)) (q (w 0x284c38689c3141a 0x144c3784243966e 0x2d4c066821b05ca 0x2de40ed8307090a) (w 0x1e3c87282430c02 0x1bd42f281ed0a6e 0x26430485c50b92 0xf5c24340cd802e)))) (q (q (q (w 0x18242e2843d16c2 0x1aa461789ea83db 0x18242e28e2303da 0x2462041ed802e) (w 0x38843548241035e 0x27aa121d15b002e 0x376c0f6824308be 0x14dc30485c5019a)) (q (w 0x3365d680590a66 0x14f401c853713f9 0x16400b8533019a 0x1a3447a40cd975a) (w 0x18242e287790cae 0xdcc49a894683db 0x14cc4e189fd1426 0x26400b8a910a6e))) (q (q (w 0x7b459b85c51dee 0x7b619a8ddc8133 0x1645d680990199 0xd46c7843a80b3) (w 0x3dcc301800d019e 0x18245d680590652 0x14b41c140358b8a 0xc4402cc6ed11ba)) (q (w 0xca437a90b50eaa 0x26630b884b03aa 0x1bd41888059061d 0x16630b81d50652) (w 0x444a066c12b0f1d 0x459c178851b046a 0x14dc006878f019a 0x3437a90c9046e)))))) (q (q (q (q (q (w 0x121442581d50652 0x237437686e51b3e 0x26402c826b0c7a 0x14cc30b80350a72) (w 0x8fc20280b8819b 0xd3c84e40b99786 0x31405c82250366 0x82c02a808d085a)) (q (w 0x340668f5b040a 0x136c69f884b03aa 0x23743768e971b3e 0x26402c826b0c7a) (w 0xca430b80350a72 0xacc01b807e819b 0x444191820b085a 0x1ec3b5812d025e))) (q (q (w 0x23743768e97019a 0x367c31e8d3f09b6 0xca4006809904d6 0x14e402c861703aa) (w 0xdc05a82b280ff 0x4bc85d83230416 0x3403d876b025a 0x266c61a409983aa)) (q (w 0x14dc3c780391206 0x43241388059075e 0x185c29c884b001a 0x1e3a066c6f503aa) (w 0x270401c80cf8a6e 0x2c40578ccf019a 0x31474e81b315f2 0x2f8c08b82b31786)))) (q (q (q (w 0x185c42590c901f2 0x3411b86f503aa 0x135404c853900b2 0x18c296845b0992) (w 0x185c194853900b2 0x451406740cd8dea 0x1e3a017c329005e 0xbc2df8177228a)) (q (w 0x10a405c874d0366 0x3347ad82050ea2 0xca400686f50132 0x121402c884b03aa) (w 0x14b422d84d50992 0xbe03185390c2e 0x2be410282a10119 0x2360ea83290c2e))) (q (q (w 0xdcc09387e10f81 0x250a04cc905166e 0x26205cc9e9154e 0x1a44df80b9030a) (w 0x157c04682350416 0x10a4221876b0a3e 0x185c0ea8329001a 0x14e422d8485088a)) (q (w 0x2f8c0cf807a811b 0x30340468a9080f7 0x1dc403d8429018a 0xbc8a18f69160a) (w 0x14b437286eb01f2 0x35c537852f00c6 0x14e403f8afd0bfa 0xd437a832903aa))))) (q (q (q (q (w 0x14a2017c617001a 0xbc5d6407b972a 0x1fe3b98c58805f 0x23614688b715a9) (w 0x17c204ccb2115b9 0x162453340b9953a 0xddc40340cd8e1e 0x1b440f682d8819f)) (q (w 0xb6206bc3730db2 0x381c76b40ef81de 0x32a45788b8c825b 0xc7c5208773188e) (w 0x1b4476b80e0825f 0x1f246f9884f0246 0x21fc52b8a9d1116 0xf8c63041ed8b6a))) (q (q (w 0xa861ed8c608487 0x31b212dc25b1395 0x230c4f642b38612 0xb96548812b13f2) (w 0xc941958869137e 0x25f401a8bad063e 0x258a183c539005e 0xd444b143098f46)) (q (w 0xc1e29983068647 0x2b2a1a7c0532281 0xe0e1608b190542 0x1e0a1cbc03513d9) (w 0x260c04a84870196 0x57e0b8816502be 0x234c69088910ba5 0x57c2af89b514ca)))) (q (q (q (w 0x37406a8bc90082 0x57e422864501a2 0x255c6b983d11485 0x198c40e888111be) (w 0x85c4198807031a 0x1644322870d1642 0x57c464837d06d6 0x16443868b2117d6)) (q (w 0x5c414c877313f6 0xdac1bf88eb124a 0x2324535836106fa 0x27a400d89f90c8a) (w 0x6344df89f113a6 0x3408e82e5072e 0x14cc1838869175a 0x24020afc035059a))) (q (q (w 0x14f447942178a7a 0x14e40af821685cb 0x2dd20afc02f1776 0x1c3408d83af1e4e) (w 0x39c72784870b22 0xe0c6ba8daf1c16 0x85e29c804d0582 0x27ec4fc8cb51285)) (q (w 0x3410b89bf0516 0x37345dd8539009a 0x7ec09742179522 0x15a403a412f8582) (w 0xe0e322892503f7 0x14e46e589ed137e 0x3409782c10486 0x346c6879b1776))))))) (q (q (q (q (q (q (w 0x14cc0af8a91042e 0x2eb40178035060e 0x29845b2402f90d2 0x316a097c645111e) (w 0x26a2017c537005e 0x1a1c584415f995e 0x90e5698bac842f 0x14ac299812b13f1)) (q (w 0xbc70a832b0c1e 0x2f52095c539175a 0x1e82183c88111be 0x201456e80dd0892) (w 0x29847db82df043a 0x29a42b0830715ee 0x2ed45c88cdf1a46 0x6342c8870d06e6))) (q (q (w 0x57a10ec4211522 0x3ec43bf86d908fa 0x18d41838af71f6e 0x87412c8cdf14d2) (w 0x2e442b08d23031a 0x1644548870d06e6 0x87629c89ec82bf 0xd42f28a9502be)) (q (w 0x4ac5e08a9f0d36 0x2eb42958e15064a 0x966017860f0d42 0x2ec412c82431775) (w 0x2db423189428487 0x1a84307800d0486 0x90e5d6802f1c2a 0x2e4c22284dd10d9)))) (q (q (q (w 0x1a0c5b683e10566 0xbc70a8bad0c1e 0x90c5e081010b26 0x345d886a1153e) (w 0x96443d8a9484b3 0x3854192812b0486 0xbc307852b1522 0x382a095cbad0d42)) (q (w 0xb0407983e717c6 0x4ac3c38a928487 0x1de44fc4259805e 0x2cc2159c02f0256) (w 0xbc25680591072 0x2b2412c8bad0d42 0x21ec17240598566 0xb9635082590566))) (q (q (w 0xb9402c815f12f9 0xd42f282cd13da 0x4ac3c386a10d36 0xacc5648259005e) (w 0x372c0ce821680b3 0x1a8401a82431d8a 0x5fc09587870ef2 0x1bd45d6831f0582)) (q (w 0x249429e802f0c1e 0x164429082591dae 0xacc3868ac90d42 0xd629c80591522) (w 0x1667518ac31485 0x4ac3b780351761 0x183c489402f805e 0xb141aa40358dea))))) (q (q (q (q (w 0x57e2c481788257 0x8120bcc32f1b61 0x2fd20bfc1d1052a 0x746322888f14c2) (w 0x5e654880f302f1 0x1aa421e8e7b1b65 0x130210bc5c50bba 0xfe4114880712c6)) (q (w 0x2acc41c82d71a0e 0x296457b8a610f8e 0x37406a8821104e 0x3acc397424386e6) (w 0x341c5fd88071bba 0x8a42c78a6114ae 0x1ea452787c10f7e 0x11c0298127180a))) (q (q (w 0xec412183030fda 0x396c1b98b23076e 0x37406a82b7020e 0x6c2f281e50f36) (w 0x2a54017811d059a 0xb3400d89508453 0x48c3df896d023a 0x39aa121c02f020e)) (q (w 0x2bdc121825986e6 0x41c11481230f82 0xa4a114ca95005e 0x2a8c40689631e56) (w 0x222c72d879f100e 0xfcc1d883b70f92 0x85a121c7c71082 0x226450b8217834a)))) (q (q (q (w 0x14e41218639144a 0xccc30b81e5005e 0x48c3fa87c114c2 0x702121c02f020e) (w 0x396c4b18807076e 0xbcc3768c1a8383 0xace19980f317fa 0xacc498892f0381)) (q (w 0x90c1b0837906ce 0x185c84d83331c26 0x41c09187c91116 0xa144a64243805e) (w 0x25b412183770fea 0xbc08381230f7e 0x21a2121c3331c26 0xace54883331c26))) (q (q (w 0x258c2b2817b0f45 0x295c5308ab30e66 0x2104563802114b2 0xfe43d488391076) (w 0xddc15982850c9a 0x79472d85e50426 0x7020bdc02f020e 0x2b1c42c8ab30762)) (q (w 0x31a2109ce5b1082 0x33643d842b38762 0x3e5c4278e5b021a 0x222c41487c9024e) (w 0xacc0e0887f14ae 0x72c81a410d820e 0x213c7cb810d076e 0x20a43e48a57024e)))))) (q (q (q (q (q (w 0x396c0e0888b10fe 0x27c2086c1070566 0x5ec08681cb8a72 0x21a42f2802f03ca) (w 0x2a441998e130486 0x8a4548909b0f36 0x1fc5d88617152a 0x1c3c5af410d9762)) (q (w 0xd747e9417b8ac2 0x90e1dc8db48453 0x396c1808c550609 0x1854304804c85cb) (w 0x396c1be8cda8603 0x40e45cb42d785ae 0x12240b04307973a 0x3a0401c41618a2e))) (q (q (w 0x2452195c6f50efa 0x3afa1aac77d065e 0x243454843978476 0x109e3868c8287af) (w 0x2722214c7671695 0x295c576442d94e6 0x1428288390aca 0xddc32687a319a6)) (q (w 0xacc72d81c112c6 0x1b403881071c6e 0x1fdc22681228877 0x1f243fd8a571172) (w 0x21fc44288431052 0x396c039843b1116 0x70221dc28b020e 0x3243e483771116)))) (q (q (q (w 0x326159843b024e 0x4c2007c00f0929 0x7ec49741c18776 0x10fe3198a2b144a) (w 0x11065e88de11249 0x11264df8c5d13f1 0x2ec05a8239013d 0x113600a88c68473)) (q (w 0x11320e0c1070381 0x75c243444d8032 0x2bfc83b80f501ce 0x5fc5658c6f001a) (w 0x2bd4340417f801a 0x121c10f82950dda 0x3cc0718aff1cba 0x5fc0d1800d0726))) (q (q (w 0xcbc01a861700fe 0x3cac47640358dea 0x176438281fc80ff 0x3cc54840e39522) (w 0x3e00a800e81e7 0x562c485631c69 0x1efc0bfd0310245 0xccc10b44579072)) (q (w 0x27a210bc6171522 0x14e429989f918ba 0x2ec43508863005e 0x1bd41998e1316a2) (w 0x108c026445b9522 0x7b469e85cc809b 0x1b40f58839111a 0x161c47d8ecb14e2))))) (q (q (q (q (w 0x36644f685c1075e 0x24ec77b868316da 0x13422489f91762 0x14cc4be89e9020e) (w 0x1a840178e5b0a72 0x21a422d860f10c6 0x25f2026c051152a 0x14e454a89f10192)) (q (w 0x13454885e51dd6 0xbc43181070d42 0xd8465d40c99762 0x31341c1843b0bea) (w 0x41c5488e5b0516 0x3c9a1c1c9ed13e2 0x250c4758e85054a 0xd841a38661050e))) (q (q (w 0x27c4083800d1cb6 0x1efc52c869b17a2 0x1f2444587c51172 0x1b4476e8cb2850f) (w 0x296452b82871132 0x41c3e087bf14c2 0x15a4676428793da 0xc1c0b889250882)) (q (w 0x22c44a188eb0b26 0x25f41c189bf050e 0x185430487030e0e 0x1bd42f28bb10192) (w 0x13434d800d1522 0x32601788630d42 0xbc06485a11d69 0xd601a8a908193)))) (q (q (q (w 0x1e3c01a85390881 0x85c3a285910e1a 0x32430b8b07021a 0x16b454888630dea) (w 0x1a8402687270d36 0x35c42da40359782 0x2a5448f8eb48193 0x85e0178bc10d42)) (q (w 0x43410b83011dd5 0x1a8454888631762 0x85e01a879b1782 0x2a5419585a11add) (w 0x2f043cd82170382 0x1a84431811d005e 0x38b41aa4217806a 0x2a4419783fb0efa))) (q (q (w 0x2a52143c2170abe 0x21fc4e442a59f5e 0xa9454a87b70c7e 0xa1c5e081070b22) (w 0x1343508863005e 0x25742908636850f 0x416c3488e2b1b9a 0x2ec43b387191696)) (q (w 0x85c2af879b050e 0x13434d800d006a 0x1bd454886a10b5a 0xb3400d8bc0806b) (w 0x136431811d006a 0x85e2b7857d0899 0xa1e06e807107d9 0xa9644484990d55)))))))) (q (q (q (q (q (q (q (w 0x20a45f282d70605 0x1444df42d7856e 0x1f341a68b268603 0x3ec081801f000e) (w 0x48c58e815301fe 0x206c3e387d10252 0x396c519837f0ad2 0xd406d802f056e)) (q (w 0x220c86240fb90c6 0x39aa183cedf0207 0x432195c72d066a 0x27ac0178bc103c6) (w 0x78e29b88630a72 0x31943e38565181d 0x225c41088271112 0x2ed40db82d70606))) (q (q (w 0x41c15b8e5b050e 0xdf41b59121031a 0x27c40f1897d1192 0x218c01780350c8a) (w 0x334a0dbcbc10a72 0x5820f1c3730426 0x8645ef907709a6 0x2434b821b0596)) (q (w 0x4401a82cd009a 0x148429c860918fe 0xbec37a85c51782 0x5c467c4161805e) (w 0x209c3e38bd311d6 0x5840da805d0606 0x89c1cb81e3137e 0x31fc0048af50d2e)))) (q (q (q (w 0x27ac07d8e2b124a 0xbec37a81e50a6e 0x13401a82b7059a 0x218c5e081070a42) (w 0x17144f8869b005e 0x6dc29c89ed0c12 0x16e41ae8fd480bb 0xf14466887f1e7e)) (q (w 0x21e42c88d2b0796 0x27ac71b810d0e1a 0x182402e897d0a6e 0xd472d89f113da) (w 0x218c5e081070a72 0xcaa02ec1b7005e 0x23c207dc0db06fe 0x27e20b0c0db06fe))) (q (q (w 0x17629c804d00ba 0x26fa026c04d0f35 0x14dc02889eb18ba 0x2f0429c8863005e) (w 0x1365d8804d00ba 0x384c19d810d2241 0x1343a2805113ea 0xb3429c8bc100ba)) (q (w 0xbec431811d006a 0xccc548402f805e 0x3f6453f8d08806b 0x1aac24d8fa8809b) (w 0x44bc73c405d8d4e 0xeec5ae410d8776 0x19240c98c4e836f 0x6f465041e3850a))))) (q (q (q (q (w 0x39f45e580c88427 0x3c140b48349100e 0x9ec14288430fba 0x16647018dcf11ce) (w 0x2a4210dc6710782 0xcbc54842878726 0xb5e244869c8597 0xcae0d4839105e1)) (q (w 0x2142197c56f05ad 0x39fa199c591020e 0x2a4219dc171055e 0x29b454843478926) (w 0xd3621985448693 0x8565218eb90429 0xd5632490970b99 0x2a421aec66f17ad))) (q (q (w 0x15846a443839652 0x3d9c00f8bc88727 0x369458e810501fa 0x22043e881230252) (w 0x36c3d381f90f82 0x92c6a7401f8ad2 0x3a8c1fc86d90572 0x210416c8c970ac2)) (q (w 0x1f1c57b87a714ae 0x7e61b987c10f7e 0x1e9a1cbcc191521 0xfb63e081f90aca) (w 0xfee271864b170d 0x4a2162c2c51521 0x15845c841f983f2 0x112c0f644238e1e)))) (q (q (q (w 0x2e1a0f6c59300f6 0x1cca219c64f09ca 0x1f24530888b1a1e 0x10ee3fa81230f82) (w 0x2a421ccc7810731 0xbc4548419d833a 0xbd617a8a9085e3 0x2a42179c2f31521)) (q (w 0xe44548431f863e 0xbde17b8a908723 0x3da17cc2f91521 0x39c54840f7859a) (w 0x3ae0758a9081cf 0x2a42175c2eb1521 0xbb454840f581ea 0xcb61968a9085db))) (q (q (w 0x2a420d1c1a31521 0xc7454841ff83fe 0xb061608a90863b 0x2a42170c2e11521) (w 0xb0c54842e785ce 0xe2e1c58a908587 0x2a420d2c1a51521 0x6b454841a98352)) (q (w 0xd0e1668342835b 0x6ba19fc2cd067d 0xb340d941af859a 0xe9e16683a68367) (w 0x2a42174c2e91521 0xe8454842ef85de 0xe7e1cf8a908743 0x2a42220cbdd1521)))))) (q (q (q (q (q (w 0x2fa45484449982a 0x118e2958a9088b7 0x2a4223eca411521 0x2bec5484493981a) (w 0x12665ab8a90892b 0x2a42252cc331521 0x31c454844ad9912 0x13266608a908983)) (q (w 0x2a4227eccfb1521 0x347c548450f9a86 0x14ae6948a908a33 0x2a42296cd131521) (w 0x2a94548452f9a36 0x15f66e58a908abb 0x2a422decd531521 0x3144548411b8236))) (q (q (w 0xe761ce8a908b7f 0x2a422e0ce5d1521 0x2ba454845f39cb2 0x18061668e888bf7) (w 0x2a42301ce9f1521 0x3b14548460796ce 0x183e78b8a908c13 0x2a4230acf1f1521)) (q (w 0x2b9c54841fd83fa 0x18ce7758a908c2f 0x2a4231cce271521 0x3234548463d9ed6) (w 0x19868408a908c9b 0x2a42340ceef1521 0x2b3454846859eca 0x1a4e5d18a908d1b)))) (q (q (q (w 0x2a4234bcabf1521 0xb3481745d98bb2 0x1aa68838a908d3b 0x2a4200dc2cd0035) (w 0x97454846af99ca 0x1ade4d98a9084bb 0x2a420bec17d1521 0x247454846f5920e)) (q (w 0x77e0ef8a908e07 0x233a01cc2cd0071 0x2f645484705859a 0x3b60768a908e0f) (w 0x4412392c80f1521 0x30a4548472d859a 0x1d265c68a908e5f 0x2a423a6cae51521))) (q (q (w 0x2dc45484751988e 0x5e00b8a908eab 0x2a421acc3591521 0xc2c54843e787ce) (w 0x1d8e166892a8617 0x2a422fcc5f91521 0x26245484187830e 0x1dc658f8a908ed7)) (q (w 0x2a42166c2cd0e45 0x36cc54847239dc2 0x4ae0958a908f07 0x2a4221cc4391521) (w 0x6045484417882e 0x1e1e6938a908303 0x2a4218dc31b1521 0x1bdc54843398672))))) (q (q (q (q (w 0xcae1958a908def 0x1e5e2b8857f0899 0x1d823d7c0dd229d 0x183637d87650c1a) (w 0xe2e161838b05ed 0x42422efc4c10bbd 0x33a3e8c4dd09ce 0x15941fd40cf86ce)) (q (w 0x155425388c08faf 0x242c5458ede8fb3 0x2ef444588430f92 0x4022144c2890b6a) (w 0x53c76f8c31159e 0x1f862b3856306ea 0x20f452b87c30171 0x26ac7ee40b99072))) (q (q (w 0x202c5fb80b907e6 0x1fb62b385630b22 0x9bc5e48cf306a5 0x25941da8fdd17d6) (w 0x2b3c1f989ab1216 0x1fb62c887ed0fe2 0x222c2c58f3f1a61 0x1efc3e48acf14fa)) (q (w 0xd4a400c90b1356 0x3b8c510480d81a6 0xfcc68a83af122e 0x355450d83611406) (w 0x27845138a2f1d22 0x1d042558806901f 0x27141fb836106ca 0x158c407828b19a6)))) (q (q (q (w 0x16d42dc8f3f0abe 0x369451a87191356 0x2c3c45c888b146e 0x1efc3e287c91002) (w 0x278451380b90be2 0x247c4dc40b9901a 0x4b451a44ab8d2e 0x4b647481010956)) (q (w 0x253a255c6d11dad 0x3e419e412d825a 0x3ba19eca7d14ae 0x1d92077caf714c2) (w 0x329234bc75b080a 0x176a1e6c599079a 0x10d621a86590c3a 0x36d201bc0370135))) (q (q (w 0x178a04dc2b706e2 0x105232cc625034a 0x1b12400c7750536 0x253a407cc3d046e) (w 0x419a40cc3731502 0x15a43d3481d84ee 0x195c2ab47a786fe 0x1a622abc58522d6)) (q (w 0xc848328b0b0e0a 0x40f430e853b001a 0x362234cc2ad086e 0x3c300842b09da) (w 0x187421b800d0a1a 0x207e2c88dac8857 0x26344888c171dbd 0x155a411ca0f11de))))))) (q (q (q (q (q (q (w 0x3a2abc5810ade 0x3bc2412c50d0a16 0x41ca41bc57101ca 0x1dda246c48d00fa) (w 0xc42425c2ad0eea 0x161c6084851881e 0x15c02a831890b3 0x18c356486188ea)) (q (w 0x196c0d485e28d5b 0x220e0798f3a90f7 0x3a4436184d70aad 0x195c6c18adf0ed2) (w 0x155e29a861d086e 0x3cea449c6df1ad1 0x48c13c80d10abe 0x10ae285842a916f))) (q (q (w 0x34d457083a7186d 0x1c7c2b885550ab2 0xd7453343a787c2 0x21421aec70d1552) (w 0x1bb4718878d20ca 0x176c36386c30dbe 0x379434488928d87 0x1ab6356886090a3)) (q (w 0x1fb2428c85108b9 0x3dd472747e18fc2 0x16c2430c3af07c2 0x152c2b287c9168a) (w 0x326421388e711c2 0x2a544a78a051486 0xebc1f09065146e 0x289c54f800d0d5a)))) (q (q (q (w 0x42cc43d8535141e 0x28044d38a21086e 0x2cec37685390a62 0x1efc45b44278c3a) (w 0xebc083894f12da 0x28dc5028d0a9127 0xebc44989cd07b2 0x21ec29a8a0f001a)) (q (w 0x26e408384370c3a 0x2a7c29885391402 0x22de03e86809127 0x1efc51b88591f1d) (w 0x31d242cc8b1138e 0x17c05b80bb02e2 0x23bc157807908ea 0x22dc4c681bd10b2))) (q (q (w 0x14d45078a9f001a 0x42cc43d85311402 0x288430e84370bc6 0x14e44dc8009134e) (w 0x1f042b485a480bf 0x3cc1b081231266 0x190c2ef878301a2 0x15a446245a58bc6)) (q (w 0x11d4222894f154e 0x2a542d2834100fa 0x109c4dc810700be 0x283c4f08a9f0a76) (w 0x14c429c8a010a6a 0x278a02fc61d086e 0xeae30183ab01ce 0x2acc213ce85129d))))) (q (q (q (q (w 0x1ccc301c8d70b4b 0x4ac461c36110b3 0x2316375834713c6 0x231407a88c305ed) (w 0x190c37685311402 0x283c02f83470bc6 0x1bac21b85350a72 0x27202fc61d1676)) (q (w 0x28da04ec439199a 0x3cec3ec875b1092 0x278c09580e706c2 0x230e37586e5068e) (w 0x22dc3e488b11319 0x31742dc89cd1116 0x224c3ae8a370b22 0x42cc00689b91186))) (q (q (w 0x137437285311402 0x23bc2f186bd0d62 0x14d429c8a0f153e 0x13ec2768471013a) (w 0x21ec59d86eb00be 0x24ca449c4370c3a 0x89425780d10716 0x13f40ec8a951dbe)) (q (w 0xebc09380f90632 0x210c3e48a7d1486 0x16442dc888b10fe 0x1d721c5ca9f00e6) (w 0xe2c4c644af87c2 0x12bc51b88c50e5e 0x1af4477809d1126 0x13b423886c10d62)))) (q (q (q (w 0x190c02f84dd09f6 0x178c37286ed0dd6 0x283c00690b31676 0x14c429c8a010a6a) (w 0x17e21b861d10f6 0x3e429783611c11 0x156414483d7139a 0x39c41b8f3b1266)) (q (w 0x278421b834713c6 0x6944c681ad144e 0x13b44128d8500be 0x21fc52b8a8f09e6) (w 0x137427d88ef0b72 0x14d45078591153e 0x5c51085311402 0x7643b5409d8a72))) (q (q (w 0x2a520ecc2c10c72 0x218404e81d91afe 0x222c43f87fb14fa 0x21ec00685910b72) (w 0x5c0c284370c3a 0x283c26e85311402 0x13ec47780730a6a 0x14e402f81a5131a)) (q (w 0x220a04ec6df153e 0x1ad445741d98ae2 0xbb42df42899ed2 0x4b479d8175139a) (w 0x15a414485870fb2 0x27451b81d91266 0x2a7c29d800d0dca 0x187443d8535141e)))))) (q (q (q (q (q (w 0x14c4500805f086e 0x14e46c284ed09f6 0x24cc2b48822813b 0x76650780d101e6) (w 0xd841bc852f1399 0x16ec4408a610e66 0x3bc42af85711266 0x2742ed864303b2)) (q (w 0x13cc2768d85104a 0x283c29d84dd09f6 0x10dc30e85390a6a 0x299a04ec05f034a) (w 0x253a0ecc70d0b22 0x36e4383428993ae 0x220453081d9146e 0x1444213838b9402))) (q (q (w 0x280429a8a0f0abe 0x28021ebc5310a72 0x14e45078531084e 0x14341c544af8a6a) (w 0x218437e86ad13c6 0x21fc0ec8a7d146e 0x176c32182c1095e 0x6b42988a01013a)) (q (w 0x10dc30e887b00be 0x14d429c8a0f001a 0x28dc64c894e8717 0x14344f186ad07c2) (w 0x3cc77886e10a02 0x2a7c1c585691266 0xf5c1608535141e 0x280404e85db0c86)))) (q (q (q (w 0x17c0d685390a62 0x3421b861d10f6 0xf5e2b481d88717 0x1dd46408ca30d95) (w 0x24cc1eb8a370dfa 0x2734250835907fa 0x342ed86430716 0x14d4507861d086e)) (q (w 0x5c160805f034a 0x27429c85311402 0x320414d86c68717 0x5c1ac83fd0c72) (w 0x38c4363429b8582 0x56a1ebcc810622 0x2c40658933015e 0x11d422c812d0116))) (q (q (w 0x3da44288e310b0e 0x10dc00686c30d8e 0x283c54f861d0a76 0x1b7c2988a010a6a) (w 0x14e44f18a950dca 0x11640658f6c8117 0x9847188225015f 0x78405740b18dbe)) (q (w 0x1e343a9868b15c2 0xba404580b10d9a 0xd1c4f180e707ae 0x14e4507853b0d5a) (w 0x1c9c21b887b0a6a 0x1b941608017035a 0x1b7c2ea829b0dd6 0x17c0d2809d0716))))) (q (q (q (q (w 0x32d2045c00d0c3a 0x1e344a786cd04e2 0x2a5404583e1146e 0xe2c36f85d50536) (w 0x280429a800d013a 0x10dc30e887b0a62 0x14e402f81a50e4e 0x27683e8a008117)) (q (w 0x2be29a8a0f0a62 0x1f248a940b18a72 0x1ec4458445025b 0x18742b4815b8b6a) (w 0x4b214dca01020e 0x278c007887308a2 0x140428684350a4a 0x157c7788f3b1c1a))) (q (q (w 0x24cc079810702b6 0x187405881ad0536 0x17c04589b9086e 0x14d450785311402) (w 0x2f1a096c539153e 0x23bc5e987c91116 0x6944c6812d09f6 0x22c4dc810700be)) (q (w 0x14e450785311402 0x24ca02fca9f0a6a 0x157c2b48ef101e6 0x13cc276882500be) (w 0x14d429c8a0f025a 0x3bc4177874080bf 0x1cdc89384988117 0xed480a83f2825b)))) (q (q (q (w 0x26ac05c890b17d6 0x29f40968c6b15e6 0x16d4445887f1086 0x24cc2ab8a370b22) (w 0x157c4ff858109da 0x1b94375898d0116 0x195c81085db0cb2 0x10dc006805f146a)) (q (w 0x283c5138a9f0c3a 0x14c429c8a010a6a 0x31ac7ff8af280bf 0x222c5f290f701b6) (w 0x36c51b85910b6a 0x13b449986e50aae 0x27fc2c085db030a 0x187421b86572042))) (q (q (w 0x280429a8a0f153e 0x157c02f85310a72 0x190c301903e8117 0x1d742aa90a4825b) (w 0xa6e1ec87751822 0x273414d81d9146d 0x1b94321865b025a 0x42cc8558b3b0bc6)) (q (w 0x283c30e8437001a 0x157c2988a010a6a 0x17c29c808b146a 0x2a3c438908683b3) (w 0x1dfc40281af14ae 0xdf4156887f04ae 0x16d45ba8aa906d6 0x278434d884906ba))))))))) (q (q (q (q (q (q (q (q (w 0x16443868185144e 0xa6e46084b91b0a 0x361414d823506b9 0x265449985710afe) (w 0x157c51b870d0b22 0xebc0b089b886bb 0x15c43af90291266 0x1b7c3728d850fb2)) (q (w 0x8d42ed86cd1d06 0xd743ba84370cb6 0x17c0458a3503b2 0x14d450785311402) (w 0x58630e8539153e 0xe9c49988151371 0xe921c5ca350ae2 0x1ddc4c682af22ee))) (q (q (w 0x16141bf80db1096 0xe9e3ba8a351266 0x161c0adc10102b5 0x23043448761129e) (w 0xe2c6c283a70afe 0xd743ba816107b2 0x2a7c30e8437001a 0x14c45008535141e)) (q (w 0x22c51a855f00be 0x5860ec81850a72 0x2a541b9907d06ad 0x28d40ec818502c2) (w 0x14d4507855f0116 0x17c29885391402 0x3cec21a88248117 0x58604584371de2)))) (q (q (q (w 0x3440ecd11112a5 0x2f8c1a18b5486bb 0x391c21580091a66 0x3cec0b086e1086a) (w 0x34058835d1de2 0x14c4500853b086e 0xdcc29c8a9f0116 0x3d9a058ca9500be)) (q (w 0x2acc5e485b91b46 0xe9440d806b00de 0x23bc0b080d105be 0x278426e84fb09da) (w 0x2a544388373144e 0x280429a8a0f153e 0xd7602f85310a72 0x3bc423a8a5707d1))) (q (q (w 0x2d8c06880691026 0x26e40838919180a 0x14c4500861d086e 0xdcc29c8a9f0116) (w 0x2c41ae8a9500be 0xfcc1d781f68163 0x20ec4dc872d067a 0x13143a08a3f0076)) (q (w 0x1b9479d881315ee 0x176c51d8a21146e 0x28d432b801b1d22 0x14ec21b8a950162) (w 0x14d45078a9f0c3a 0x17c29885391402 0x187a0fbc1850116 0x28da1aec85b0f02))))) (q (q (q (q (w 0x24cc38280a113e6 0xc8420a841b02ae 0xadc51640a1a0ca 0x34405089b9020e) (w 0x343bb842b1de2 0x14d45078a9f0a76 0x28d40c285311402 0x14e430e808b06ba)) (q (w 0x69c21b903d00be 0x3d02050c1f7055a 0xc840f289e31c3e 0xe2e2d0894e82af) (w 0x24cc6c881571372 0x28dc3868591132a 0x69c15680a10eea 0x14c45008535141e))) (q (q (w 0x7dc1ae8a3500be 0x14e421b861d0116 0x13744d1894e8143 0x10044ce41578d5a) (w 0x55e19f815707ba 0x40465b8d030245 0xebc1ee8a37129e 0xadc55d8f7a834f)) (q (w 0x69e1d781a71372 0x10547c38775018d 0x1cb46c889e302ae 0x1bb436f82350432) (w 0x28840d3865b0bb6 0x3bc406881af096e 0x14ec050898d0c02 0x1874045835d146a)))) (q (q (q (w 0x17c0c281f7086e 0x14d450785311402 0x26e2063c539153e 0xdfc0f0885f0632) (w 0x31c49987630e0a 0x176c36f86ed034e 0x12dc32d80d11442 0x18040d78ef10432)) (q (w 0x6142988a01153e 0x22c0fb835d146a 0x17c29d84370c3a 0x31e29c80a1131a) (w 0x2fdc3e488710ae9 0x2da42b0856510e6 0x37946088a370536 0x13b47238475088a))) (q (q (w 0x140428584350972 0x3bc479d81610dc2 0x7401d81ab0066 0x2844c680c70012) (w 0x6140fb835d146a 0x2a7c30e8437001a 0x14d45078a2713c2 0x17c29885391402)) (q (w 0xcfc20a403b8116 0x1a2c35986ad070e 0x2863ba875d0d62 0x137427d91771b59) (w 0x31e13a89b90d5a 0x1d7480f868b1711 0x28dc4dc877507b2 0x15a41bf884910be)))))) (q (q (q (q (q (w 0x34407280c51266 0x1dd482b415787d6 0xc44248475146e 0x1d8c07b856906fe) (w 0x2820b0ca011266 0x9d488740a187b2 0x28451b8591018e 0x55c0b080f113c6)) (q (w 0x26340688a211402 0x28dc1ec875c8143 0x1ac44778073103e 0x28426e84fb0d7a) (w 0x14d45078a9f001a 0x269c85985311402 0x1bb43729021146a 0x3cec06885e30cb6))) (q (q (w 0x10dc30e803b1676 0x263402f853b0116 0xd4424140a18a72 0x15941f6886b147a) (w 0xdcc07780d70ac2 0x26340508a95025a 0x283c51389e1153e 0x17c2988a010a6a)) (q (w 0x408451a89a71442 0x3442f186430a72 0x187401d8b3b1e76 0x3f32050c08b086e) (w 0x7e409184830046 0x15941f6886b147a 0xdcc07780d70ac2 0x2a7c54a80b1025a)))) (q (q (q (w 0x14d45078a2713c2 0x288402f85311402 0x14e48108a35134e 0x3cec06885e30c86) (w 0x10dc30e803b1676 0x364485440b18116 0xc8434c83111616 0x17c29c800d20ca)) (q (w 0x2cec79d86ed2166 0xec2f1865b0116 0x284156861d086e 0x48c0da9048818f) (w 0x36440788e1f040e 0xadc42f837f1266 0xab406389b9020e 0x280402f8a9f0162))) (q (q (w 0x14e48108a350a62 0xec59d8f3b01a2 0x79404584370c3a 0x29f455e403b8142) (w 0x164c0ad405f94ae 0x11c45008a0f129e 0x14c42af857908e6 0x20c03c84871b22)) (q (w 0x22e29d8911086e 0x28040808d571d09 0x157c29d89110a62 0x2860348579141e) (w 0x261c058c4e71345 0x23bc01d8a2f01a2 0x244404585311402 0xdc59d40c78a76))))) (q (q (q (q (w 0x3cec0ae8473047a 0x10dc0508d91018e 0x253c24784850116 0x1f43968286806f) (w 0xcc25a89e302ca 0x11cc4128b3b0bb6 0x364421b8ef11e76 0x253a01bc0370f2e)) (q (w 0x34429a8a0f0162 0x23bc2988a01006e 0x244401d8a2f0116 0x6f42fb40378a76) (w 0xd0c18a89b9020e 0x1f402b8e1f192a 0x1a4008807900aa 0x253a02bc911139a))) (q (q (w 0x27341b989111812 0x22c55a8d7c8117 0x157c2c08a3506e6 0x278a045c9cd00d2) (w 0x364479d80f100ae 0x14d45008a0f0116 0x28bc29d84370a62 0x288437686df0076)) (q (w 0x16045a940578b8a 0x79470f8d910afe 0x176c0198241035e 0x10dc02b84731676) (w 0x39ec0ff40578076 0x22e01d84370cb2 0x2862ea8e7b0a59 0x2842f181851d9d)))) (q (q (q (w 0x22e045898d0516 0xb142bf858116a6 0xec51784371b22 0x2734034853b1222) (w 0x15c07985311402 0x1bb404540a188e6 0x10dc2bf858116a6 0x14ec488803b145e)) (q (w 0x14c450089cd00d2 0x22e239805701e6 0x614321857b1c3d 0x2cec2ed86a900f2) (w 0x2840458f3b0616 0x3429a8473141e 0x14ec4888a2f086e 0x15e01d805701e6))) (q (q (w 0x280408085930b45 0x1a429d89110a62 0xec51784e7129e 0x5cc507817111de) (w 0x434a01bc057006e 0x167453b8d7d0f5e 0x4042c98a510162 0x2fc4a78069144e)) (q (w 0x295c57b803101ee 0x1f2444588ff0f7e 0x1e9c51a801b1442 0x36c03481290f82) (w 0xec51780371266 0x3542018c53b1222 0x21c86284870abe 0x28bc3188d7d00fa))))))) (q (q (q (q (q (q (w 0x43bc67b40578076 0x1b7c2c38591146e 0x11cc2af869d0b6a 0x34005850d1de2) (w 0x22e02b81e5086e 0x158c2c788a70d55 0x139c8628bc5051a 0x28466a88ee8143)) (q (w 0xc402b90250116 0x22e457b89e10b92 0x1f2444588ff0f8a 0x4a43e087a7146a) (w 0xdc49980db00d2 0x14ec488803b145e 0x334c5a78d7c8063 0x210401889cd06e2))) (q (q (w 0x1a406d81290f8e 0x14ec48880371266 0x1ea2018c03b145e 0x4ac4dc8361020e) (w 0x6941d5828f1c3e 0x26346be807d010e 0x14ec488803b145e 0x534862405780d2)) (q (w 0x2acc76f808b815a 0x20fc42087c30f72 0x286273828b107a 0x53c0a587bb2189) (w 0x1ee405640b189ce 0x4a418387c502a2 0x139c0508b4f0162 0x23fc5db40a18516)))) (q (q (q (w 0x1fe40828ab3015b 0x2cd40fa85f501b2 0x289c4f0812b030a 0x2fc4e6828b1222) (w 0x4a413780ac8163 0x21043e18ab312ca 0x2c41b08cd3107a 0x20c03c89e3017e)) (q (w 0x273402b80a111de 0x24cc0348a2713c2 0x28bc29d8911006e 0x109a02bc0310076) (w 0x2862868ef10abe 0x23bc273828d0115 0x1ee405084870106 0x2edc020826f0f8a))) (q (q (w 0x1a451389e111fe 0x344018803b145e 0xdc49980d901a6 0x28da045c53b1222) (w 0x28d451080a19dce 0x26e428c801708fa 0x29f409380f9020e 0x22c445887f0f92)) (q (w 0x1a401d8a2f01a2 0x15c018853b1222 0x1ccc35181f48117 0x181c2b481850b76) (w 0x2b628c83fd146a 0x92c15e8281100d 0x308418185f70906 0x31e08381bd213e))))) (q (q (q (q (w 0x1bec57a84671b7d 0x17143058879146e 0x41c00a80c71442 0x79451389e11372) (w 0x222c47f87bf14b2 0x1a404581290f92 0xdc499853b1222 0x2b2063c03b145e)) (q (w 0x278c073874d06c2 0xb041fe818708fe 0x309444580c706b2 0x1f043e287c914c2) (w 0x1a4006808b0252 0x14ec48880371266 0x15c018803b145e 0x278c07385de806f))) (q (q (w 0x22dc04381a5065a 0x15c01b86310c4a 0x358c21b800d0062 0x6f46a2811e8063) (w 0xff41874037820e 0xc44c3405786b2 0x28d42b48dde8063 0xb04179851906c2)) (q (w 0x143a045c5930202 0x25941c640ad881a 0x20343df887f151e 0x27842c8893d2106) (w 0x6d451b8987144e 0x24cc4c6805712d2 0x5c1958a210942 0xb040c380ad1402)))) (q (q (q (w 0x2444018868106b2 0x3401d8a2f0a76 0x1efc49e8a3680af 0x34457881230ea2) (w 0x14d450785930116 0x280402b80f9129e 0x24cc5108187015a 0x128400b82c106b2)) (q (w 0x14ec488803b145e 0x34c5db4057801a 0x423c4b288ff0117 0xda056c7bf10fe) (w 0x1e64679828100e2 0xf4c41788350ffa 0x3c8436b82bd1fce 0x296458783050606))) (q (q (w 0x4d448d81bd015a 0x17143058460806f 0x12c439240c79442 0x14343a680e71de2) (w 0x39244ff40d78076 0x21e405640d98aba 0x3642ec8a371266 0x104229885d16a6)) (q (w 0x1aa42ed80d713c6 0x278421b85c50c16 0x15c4dc8a271222 0x34340898d0a76) (w 0x35e01d8a2f0062 0x1adc413855f0b49 0x1ba437686ef0606 0x1a3417982f9056a)))))) (q (q (q (q (q (w 0x6f408380f3050e 0x1a044c680d71442 0x15c4dc8031001a 0x4ca06cc53b1222) (w 0x24cc01b80ad0b26 0x35c510813501b2 0x278401d8a2f020e 0x26e41f58a271222)) (q (w 0x1a044c6853b00ae 0x261c6b18031001a 0xd84747898c80af 0x38e417981a510e6) (w 0x1bbc28085150e46 0x210444589e681af 0x24cc3e387c90b12 0x34407981231432))) (q (q (w 0x41c84f80d71de2 0xec5178a2713c2 0x14c45008057139a 0x14ec4888535141e) (w 0x24cc0fd8a3481af 0x3cc321898d0e7e 0x176c3c881a505de 0x1b7c37e90b31de2)) (q (w 0xb0485d8b130dba 0x288423280d71372 0x24031845300ca 0x28bc21b800d0022) (w 0x283c02b89cd0076 0xc2a004c4450a6a 0x185479d850d08ca 0x10dc00680090c2e)))) (q (q (q (w 0x11d439d85da8013 0x20fc45c8031086e 0x273401d8a2f19a6 0x2922008c36100ae) (w 0x2c4c06f80f907c2 0x28840da81bd1372 0x2d64008860b03de 0x334c41c883d14ae)) (q (w 0x6941b0898d0516 0x1c8c1798493030a 0x1bbc28086eb0a2a 0x273401d8a2f001a) (w 0x283c2988a0100ae 0x2e6a008c0090a6a 0x34b421d8bbd0c96 0x28d42b4837903f6))) (q (q (w 0x175c59a88fd00e2 0x283c51389e1030a 0x18e51789cd0516 0x41c0de8b250159) (w 0x110417889b9056a 0x283c51389e100c6 0x23fc4b74063945e 0x2acc2f8835100cb)) (q (w 0x20f442080fd0f86 0x18c1b08cd30fea 0x1894510898d0516 0x28bc51389e10c16) (w 0x280402b89cd0076 0x244429a8a0f0a62 0x3cc49980d10a76 0x3bc407389e30082))))) (q (q (q (q (w 0x26e2031c4370c7a 0x42cc07c8107095a 0xd8417784990fea 0xd9489b40d781a2) (w 0x26ac669812303de 0x22f442187c90ff6 0x190c59a86ab00e2 0x35c3c188fd030a)) (q (w 0x27841458d2d146a 0x283c4e68a2f144e 0x35e079893301a2 0x196412e84a90c75) (w 0x3ac206cc03b086e 0x18fc51b86fb0a2e 0x5c42e82e71372 0x35c51085c5134e))) (q (q (w 0x137406c898d0516 0x39c4f1806308ea 0x34008863d1de2 0x244401d8a2f086e) (w 0x15c4e680310a76 0x14c45008535141e 0x41f45de40098012 0xb04179801186c2)) (q (w 0x16ec27190d2802f 0x162452c8ab31e42 0x334c5de88391082 0x84a031c1bd0516) (w 0xbcc0c282b51dea 0x1c4031836105f2 0xa2c44381bd0bee 0x85c0d04063820e)))) (q (q (q (w 0x17143058e490bb6 0x18c31f8a21146e 0x289c21b80171372 0x273414580090abe) (w 0x283c01d8a2f00ae 0x146c29d89110a6a 0x18ea00bcd630012 0x189432c825d0962)) (q (w 0x10dc0048017131a 0xbda004c0310076 0x15e73d80178a36 0x1ce400b40638962) (w 0x288c3768063002f 0xec21b81a50cb2 0xec00b805680c7 0x23447740178962))) (q (q (w 0x114423a84dd09de 0x22c41fe89b880af 0x222c03987c90162 0x137427785bb11de) (w 0x18c4c6855f0012 0x14d4507853b1222 0x1a7a046c03b145e 0x2c4601806d00e2)) (q (w 0x26e405b83fd04e2 0x2884535888711de 0x111422784d51a92 0xc2c05f808d08ea) (w 0x28044998c7500ae 0x19ac29889ff0b02 0x6b40d482e90baa 0x10dc0068017030a)))))))) (q (q (q (q (w 0x24444f0803b145e 0x240188a270a76 0x263429a8a0f0abe 0x5e258864300c6) (w 0x15e37682e11675 0x26e41fe8f690f21 0x111426884d3110e 0x16ec18b88ee811b)) (q (w 0x23423a84dd09de 0x283c2af89ff0e7a 0x3b0c059408d945e 0xf64208840f0eca) (w 0x282058c78b0f26 0x1f6404f80b11b86 0x2b5447784ef0f2e 0x222c43f87fb14fa))) (q (q (w 0x157c26e84a70b76 0x28d45178a0f1442 0x20e46ae8a36813f 0x1ab43fb83af07c2) (w 0x28bc3cb845d1266 0x253a050c4451442 0x114482b8a370522 0x27343c9828b0142)) (q (w 0x111444389b907fa 0x23451a809f08ea 0xba451085311402 0x17140c281ad0352) (w 0x176c2f186df0dca 0x10dc0068057002e 0x14ec488803b145e 0x14d450780090062)))) (q (q (q (w 0x3b1a00bc063131a 0x2a5202bc5910ce2 0x4044dc81ed07fa 0x16d443f894f0266) (w 0x157c50789e120fa 0x164c01b408d946a 0x41c05683eb1af6 0x26e41a081bd026a)) (q (w 0x24444c68a2713c2 0x18c046898c806f 0x14d429d89111442 0x182c00485311402) (w 0x41f4507408d802e 0x1fec5c08bea813f 0x2ef4445836506ea 0xa2c04f85b50172))) (q (q (w 0x24cc01b83fd139a 0x14c4500808d0b02 0x244401d8a2f030a 0x157c0048a270a76) (w 0x18c4c68535141e 0x23600b860b1442 0xa2c2af80110a59 0x283c4c689cd145e)) (w 0x14d4031808d07fa 0x146c29d803b0012 0x23 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15717659148632993046855689),(2,37783101313557161721692201),(3,1805979735667294212),(4,1117018615159652404),(6,163),(7,981900731069595794),(8,74961850420298798655529012),(9,123615026459538941398024208),(10,436899197472710678),(11,9150630021582401642548),(12,119860593524883),(13,9335092916379678318617),(15,20771337609743962153329685008660799513),(21,32039854985043497856811029),(23,2040039),(24,136354811420809),(26,136901614182452),(27,337590850074788023596382989482009658032157),(28,1139537709519003701),(29,16175112393),(31,76171182104311845520310405),(34,15348082927576656674823),(37,4685909879624235917343),(38,38388006967746293205286972),(39,1148557008100139191),(40,16711688304),(43,38388006967746292936835159),(44,4686035996357056512053),(46,61146779985817524549330004855967055916),(47,15237582622516214161430),(49,1031445824192978996),(50,8276203673190637121831117018120221),(58,37783101313557161721536541),(61,3579091739247999762454),(63,8855337954478413062225),(69,32154296157679423409373186054131743604908427886596),(70,9150616506384130547764),(72,62870636581019528467644549),(75,560806444472314431148010424366628035960861),(76,11602029745596728857628841806401344117648094756905),(77,2398355982999265452054),(78,136353803935839),(81,1843400),(82,38386973832963681350492185),(84,31133566345106709893292054),(87,16644644959),(92,8052730660229118212312928069328921),(96,38388006967746290789048373),(99,623996742056116366762768367718),(100,4685968444013859799102),(102,4612172460519632625751),(103,15089999660526313381934),(112,19949194611137382822494212),(113,139104932306996),(115,10000425012),(117,84122639835188),(118,990907379897016372),(119,126035128867268016761905172),(121,10537312308),(122,10000310324),(125,37783433354930146722947097),(129,1265573624208392209),(132,77077913376038257987870882),(134,2576145825245948874594892160344089),(140,117659959230615),(141,1121500773101920308),(149,103365100068916),(151,15385147569556372815908),(152,4685909894469454905366),(153,124825391327875843876003871),(154,463918594066161671),(159,66195809909387146512580765),(163,5172640921854877449831331848855574),(164,10551960982613777358867),(172,77078356138415229255475362),(175,1540284404982276118),(181,18611342099260499994968268333807779889),(188,1121502421094473780),(189,4612122919274396909628),(190,9445872497402972512308),(191,792366253381403565750231441430),(192,9335137989766461972532),(193,1148557009375502524),(195,1031425481684066356),(199,10920927381589449711621),(203,10773132750418941878276),(204,10773348923201055662084),(205,10773348927599370608644),(206,95119098552372),(209,92919806599220),(210,125905424130100),(212,125905692565556),(214,125905155432500),(215,774711505958502453),(216,1026915284316102788),(217,1026915284114505781),(219,4686035980413466746902),(224,38386973855493774786355225),(227,10846928735012546469894),(228,1824013929413140486),(229,2039915),(232,15385147569556373078084),(236,74956869195839022714527764),(239,77078356174431381487894580),(240,1035923583082487942),(241,34156213151735781605679149),(249,10920688686960707051525),(253,37783101313559910500605981),(254,140754468184116),(256,900803498021822473),(263,122113314269304002955452469),(264,6247229765882245932743214602797062),(266,4259615217133082459089990270190542307224551454),(267,16980353230),(269,2576145826152975325735737513730070),(270,16711975012),(272,1855551772463710237),(274,102266259734690),(276,4237311749177297981555786200275051154778791982),(278,1052357243690982082456530075695),(279,307041168638461097597651427356),(280,1603336999258267693),(281,126034501461787381667758092),(283,105016045478050),(284,515044717463179285298995593348),(289,2398346975799809400854),(292,1657386790648406055),(298,38388006882151508784439321),(300,11363757335096324431892),(301,16107044928),(306,13825794191),(311,1261055727171215367),(316,29319845718411576177057817),(321,616566985904869154411413684248),(323,106115556941876),(324,9150021960307166560281),(332,633883637574137173534135525521),(334,122113314269300151913193513),(336,8523265057949247488175),(338,7464808181607925262507409217552425),(345,562985691509088278),(352,12282388532),(353,12550823988),(354,12013690932),(357,136902151184436),(358,623994323872435733182329192501),(363,9445872508401713119451),(369,67132261031769992436841700808414363654),(370,767554863178799545422083964932),(372,103916265316404),(373,103916265185332),(374,101715899752500),(376,846777896962129972),(377,846777896961998900),(378,828760198978109492),(379,846774597487591476),(380,846777896022474804),(382,144295842390971137499199812168315419279364),(383,11437445232199360462895),(384,136902620348480),(388,58488567395543243858346433611403673604),(389,70126147164336837134172212),(391,855785096552431766),(397,5152261941441964641173377358282804),(398,101717107875892),(399,136901614297140),(401,479164098140114835557433659434000065962004),(403,38388006895662307666550809),(406,106115288604724),(407,1153060608935755995),(408,101715093651496),(409,38387453493360439627014169),(410,3121461),(412,631425893449098647704700092468),(413,72845455400660107969831048),(414,15238127580613328953409),(415,9150418326557834805301),(419,63475837256996001871011892),(420,846777896961876020),(422,614085967448978313798688637076),(423,262474118556631218402674139167),(424,123622995624126564679229460),(425,423386195406520339),(426,111234309995293603084910637),(427,37782510954696407897251876),(428,8449478085502699847732),(429,4686022494354267422768),(438,1711436584052023325),(449,3732404118460760474107254697328692),(450,6936898554770341732061924385153049),(451,869298643609600157),(452,71115989949248703876587916558055432221),(453,136347965382711),(454,58488323989294119294436829104760209412),(455,28412155085388391460806675),(456,106115557072948),(457,563003285842878534),(458,58488547095799759462933123253595029532),(459,1121500773102043188),(460,1139543211641413805),(462,8449437548707335872564),(463,139100905906228),(464,139100905775156),(466,2213847999418284015624),(468,77078282130749906077515828),(470,38388006967749042118574128),(483,1720444882952609823),(486,314470925933374899175100301343),(487,14093884489946221633567),(490,311992928758686608703401328670),(492,1148524020670759074),(496,1148522920622260386),(498,1265563178176503830),(499,74356022284786945529905204),(502,382498151756759435198178190410558715895828),(503,1711436585126035507),(506,4686036004053637881904),(509,4612194978517769363516),(510,106115288719412),(515,15385134050510213914643),(516,1153061709319733421),(517,122113314269304002955452476),(521,58337681405931764137042065),(523,76473450290564718335901748),(529,563003286044237884),(530,1878056574447427625),(531,1585403414786572375),(532,77078356174465468966076578),(534,2576145827663911225812140891185174),(535,945889557857517472536567668761),(536,178125984538628),(537,37782658542159797596684305),(540,990907380232396852),(543,76171181775497390843240489),(544,846777897297674292),(545,1026932878649892996),(548,1121499673590530100),(550,14631420108),(554,33249260523574189116170278),(555,124522790807472577557241878),(556,5030646706240392600735480630411414),(557,1121496923536261172),(561,1153058409375260724),(564,945894393560868001294238335014),(572,1585388571379556383),(574,1148524020133707828),(575,855785096552194183),(576,3800452665380647936007),(577,15053020595190753755202),(579,9798992004),(581,77077913371520365246292130),(582,4706034073672857895523257934823556),(584,1261037034399662085),(585,828760199582089268),(586,623979815286658157105034461236),(588,1139514621251829812),(590,114860939934234693262360653),(592,106115154288692),(594,74960337620641670507839540),(597,4612122919273859915805),(601,8523224525002509697087),(608,1022418281489924148),(610,38387195238940657437827097),(611,13209454080476299665487),(612,633901773785977887723682725940),(613,262462633466165444101101944862),(615,7637744768020833730696),(632,626470506219255790949660500104),(636,77380144857962415681773744),(639,628946386297930151885490462885),(643,15385071001762416197637),(652,1139516820878950452),(659,51510140682738183577860895747749429270),(661,1139516820879081524),(671,1540300897656692758),(672,1661854653530554376),(673,32644797613767974040444964),(680,1873550777609060432),(681,124826092304153396034289690),(686,1148557007965921332),(697,1139540462795194525),(699,1540282755446136851),(702,6789203555527171481652),(705,9335083938325132976273),(709,1585336894333083677),(710,1585320401323122719),(714,14093884496543895789647),(715,1585320400517718047),(718,1540281106178498585),(720,69824827285535),(724,139653010940118),(725,1071984270166769830),(728,56830176156968597781785874137180528665),(731,12986944728738600427537),(734,631425893670518123384370642996),(735,77077913200372031916605492),(736,9187347846801478811700),(739,15436906723),(741,34156213174253781957345348),(745,13134644792563807584292),(748,139100570230836),(751,70126147029240944149037108),(756,4685936919365754150934),(760,983009019209995691254937231378),(761,9187347846801478688820),(762,1771072098453726347272),(763,1771072099553237975048),(764,8449455563653923258420),(765,9445872513898734166068),(767,1148554810352246968),(770,38387896273771052065546287),(771,828762947757178932),(772,1121496923536334900),(774,5172628539734992374234409397125310),(775,9445872508950931677236),(787,250092300902379941463010287641),(792,1376296),(793,1148554809747972148),(795,123160269340877),(799,38386973832963681350451225),(800,1153060609606557853),(806,626473526762809309505466318900),(809,1639378441399312433),(810,13429788191944442740780),(816,76775866172376164510892084),(817,15385071001762416369684),(819,1720444885033271343),(820,1080994217999302828),(821,1135039063399170220),(822,138554371768461),(829,626473528865958842727098843298),(831,16711385116),(834,1031427681043161140),(841,9335174025162362724404),(842,77078356174462170967818414),(843,77078245480485829779923105),(847,2292174757820739162940198124306436),(848,2039904),(850,4169459615997507649616),(854,4990047229548098434626918186107015),(855,77380587498725151291490356),(861,76473745681695617339662520),(877,32039854985043497856811012),(881,9335174030110970650808),(890,77380587593326032367927348),(891,9335174032859749425204),(897,55617155432282649463857204),(907,10920936384940078211079),(912,225),(931,4169459609949992255536),(932,75262753538477518205648948),(933,1148557007093506231),(934,103366442246196),(935,53171412006152339592386521244270780445),(936,1148524020133584948),(938,9408979012556504358964),(940,1148557009375166637),(944,1153061708313116862),(949,609124836751513567388557918260),(952,7932928714642998607924),(957,5192905983371837441557511305314479),(961,8560320677882342178868),(963,9445881522748330090548),(964,18135842865286575351300104),(970,1751936540138848260),(971,14832746653),(972,1769950938648330244),(973,16913473660),(974,109957001453591),(975,1751958533056086060),(976,1823994134176776196),(977,1842008532686258180),(978,9408979020804250935458),(981,226505905651804),(982,1445717610041311280),(984,19948751844240868136501252),(985,107604728577300715888910341),(986,3350797),(987,15237582613718174720022),(990,1612345298225864751),(993,3449113),(995,3514649),(996,3547417),(997,3219739),(999,2892061),(1000,614071458125209349542170599505),(1001,3547421),(1002,3383583),(1003,563012082338471996),(1005,37480722248663321169739820),(1006,3547423),(1008,172881056634404904272801227465333502320657),(1009,10810269458237556883522),(1011,3350821),(1012,1107986675685154966),(1013,3252519),(1014,172881056634404904272801227475779668123673),(1015,3350823),(1016,1445725305884565583),(1017,2031841),(1018,2398346971949840908308),(1019,1441220604597764125),(1021,3547433),(1022,1769972931565568044),(1023,14352044320389790793794),(1024,77077913200375332196516015),(1025,14499618272979467206722),(1027,1842030525603495980),(1028,14794766178158820032578),(1029,14942340130748496445506),(1030,423386195674996755),(1031,42540468506038256817591281268511187106),(1032,224305472905220),(1034,4612077861835095908377),(1035,141295700901952),(1036,74958086852102267853086773),(1038,13577312601638340780073),(1042,14161658060),(1044,3547447),(1045,1540300898059345987),(1046,307041168638452088749129302044),(1057,3547457),(1058,3252549),(1060,4686035998008136097852),(1063,153933305790469),(1065,3318109),(1066,115465624213973144219402310),(1067,1878068121400131634),(1068,74958012988567528464375868),(1070,70126147164360480325681288),(1071,3210003715043230949396),(1073,2039832),(1076,16712073328),(1078,3579091736498750930966),(1080,391842307055493139),(1082,232759023920552554471440326663),(1083,126034243279434541378641926),(1086,107605761626495690282967060),(1091,3800421130838347161625),(1092,13134568224770857803817),(1095,3416421),(1096,3449189),(1100,14020088513050473963580),(1102,3449191),(1103,3481959),(1109,307041169708493862060008423452),(1110,9408884439712303341743),(1112,10330568524684251570193),(1116,3481969),(1117,14020097521897922011165),(1119,631423775873361286408464285858),(1120,136354073264332),(1124,4612194980714644938793),(1125,10331293621817249603609),(1128,1135012671898640540),(1133,72845197002109745213046920),(1147,28412966787176825497002004),(1148,2031712),(1149,589329584920166268654061821960),(1150,626472622134718654160500687036),(1151,1585329197751574557),(1156,8449545644995675234440),(1157,1441221704109383721),(1159,2251609936497299083896645445173292),(1164,2213857015963387609108),(1165,314470925933356879279032705049),(1168,2213848007114865426452),(1169,3210003715043230982169),(1178,4686035992508765798431),(1179,168797668150216573936684183444274720972806),(1180,900819986870902807),(1182,1022594089789506730268404990039),(1183,631405037375556232685008658455),(1184,8523251547150365376647),(1188,1139516820946182196),(1193,28412966764657727445843988),(1194,307041169708493860410606764060),(1195,8276163990502839726534314276036674),(1197,28412966764657727714304022),(1201,1010265462141191375150966825026),(1202,1261030437598470149),(1203,1261037035473543173),(1205,14905446628856040898589),(1206,15237447501881062907935),(1207,67798660490777699302040510613112242205),(1208,13208377720165559361615),(1210,1010196854899879905402200621122),(1211,136347965448279),(1215,1126035161940942995),(1218,6247232244784786599469680049668102),(1219,16644644960),(1224,14020097521898996146268),(1225,13577312605488041173069),(1226,4612235510914549719069),(1227,3579082725447514112020),(1228,4686036004055584063548),(1231,3579091732646768853012),(1232,77380144655277889709908113),(1233,3579060207449779937300),(1234,1012738318503066872746860396548),(1235,127008962584740),(1237,1441187617906696221),(1239,1000348642941646050462498267156),(1240,109957673115735),(1242,14020088513050473963612),(1246,67405252188283597323616392),(1250,1010265461698437987236542169117),(1255,14093884491596093415511),(1256,2271904730338006202848682145497134),(1259,3579082729299630088217),(1262,109963377123391),(1263,1000293939306801620495058313269),(1265,136349240836228),(1266,1603420021110743107),(1267,479170744036687511012086748975743252226077),(1279,139104865722574),(1285,633901772789642016570379354272),(1290,10330568524685056909337),(1292,3468379737509561810964),(1295,15089733919008555704326),(1297,1031448572972048548),(1300,9076870068535266394247),(1305,11363757328498918924313),(1308,1148557009912299708),(1310,12618036870511105556559),(1313,1720444885033271358),(1315,6383316631413488566420),(1317,38387195256940211869229097),(1318,8194407948685255838305009107566612),(1319,3468379737509561810952),(1320,3579060201952221798408),(1321,14093884498192760496175),(1322,12618009843414641926169),(1323,3383639),(1324,3383607),(1326,2287643992258225815572),(1328,3416445),(1329,3121505),(1331,4612235516962065334364),(1332,4612235513113774637133),(1337,13023973324872827199510),(1338,12655038443398636167190),(1339,1540282755446104086),(1340,11437373172956055117855),(1341,633893309312767021187264168093),(1342,3383679),(1345,38388006967746293205270608),(1347,11363568183911840456729),(1348,1148557009912430812),(1350,423386197285609491),(1351,12618036868861837647879),(1353,16711680064),(1354,1572928),(1355,2031769),(1356,153),(1357,16711352344),(1358,1540282755445891091),(1359,24),(1360,1148557007965921468),(1363,3579082729298824781846),(1364,4686022494356415168604),(1365,38387896287281850679541840),(1367,3579091739247999860806),(1368,15237506057473787895815),(1369,3514721),(1371,255944016192933683448195731963161951190520345867264022),(1374,115465033918161135642271766),(1376,14093884498192558989367),(1378,14905446626656480772125),(1379,1445703312832929799),(1383,1265581320789745743),(1384,77380587593332631719485585),(1387,38387896287284599861264464),(1389,226505905651792),(1390,262470492037476332793191841836),(1393,10920927384338698674214),(1397,9408695262688423854230),(1399,1153060608666992797),(1400,963853893275656326),(1401,141304224686144),(1403,3416373),(1408,8560320695473521459333),(1414,1032519373351505834276999733268),(1415,3383655),(1416,1720444883154198590),(1418,77380587593326032367927453),(1419,38388006967750141026107440),(1424,38387896287284599256899625),(1425,26296534932603932728795161),(1434,34154552665510234036535304),(1435,138555176222816),(1436,2629929),(1442,3449175),(1443,38387896170176713347817497),(1445,77380661434359819607441570),(1446,3137847),(1447,1441214007528095761),(1449,76171182117838041390874820),(1452,3449129),(1453,1661854653530554404),(1454,4611978786491718869014),(1457,1387141674270367780),(1461,4685936913318104653886),(1463,1396149973036736550),(1465,13134545706772720951337),(1466,4686022487209388245054),(1467,38386973832971928358608918),(1469,9224480046622017282231),(1470,3514711),(1471,2810167),(1473,12987079838376689066064),(1474,1612349146651058246),(1475,4612172460519632535612),(1477,3579091739246523301948),(1479,2398355985748044693524),(1480,4612235510914550038588),(1491,8117414155484147056661),(1492,28412966863738020437475350),(1493,28412966809694825110355993),(1494,16711598134),(1495,1764733055693061634021262897496068),(1496,17047691390),(1497,14093884496544566927454),(1499,3925084980185476490402000250748499459504652292),(1500,13245334269153927553118),(1502,3579091739246523285552),(1503,175933739245628),(1504,2039894),(1506,1585329197751713809),(1508,1787965337157812228),(1510,114859316620751259287593005),(1511,633901471333153050184327233708),(1512,1080989268317282413),(1513,1261030437330010129),(1517,8377207150223629689048501349703702),(1520,1950094376940412945),(1521,117657945956485),(1522,3547445),(1523,1603340847884836900),(1525,1783483730447679532),(1527,9408965512754617892927),(1528,1711436585126035539),(1529,1031448572636569773),(1531,14610298737421724516418),(1532,11437373174605322436639),(1535,563012082002829357),(1536,3023201),(1537,4169450602750603296816),(1539,89464680070542517336350758),(1541,314470321470415540720478142508),(1545,900799097895395409),(1551,1144050650632871967),(1552,2287643984011888607240),(1553,178125984538633),(1554,3481897),(1555,1771072098453726330888),(1557,63477573991950504935607605853692813374),(1562,2398355979149095649300),(1564,14093884498193834295375),(1565,26296534923593984560586777),(1566,9445881522749001547966),(1567,1720444884026638387),(1572,13209409044479287418887),(1573,13208377720165357707305),(1577,633883637574137181230851162269),(1579,34155733495824480477560849),(1581,16711942240),(1582,38388006895679900658098201),(1585,13209309965288424874031),(1586,15385147566807594008612),(1587,9408708773487305965734),(1593,77380661420849018577494191),(1594,130302598029444),(1595,62569032400989367489888392),(1598,8523224525002509566087),(1602,9076874545743393079471),(1603,77380661434325732129390767),(1605,4685968442362645954608),(1607,1612349146651205670),(1608,7748766889280406320438368174661726),(1609,13577375657532561612848),(1614,1116971876787560489),(1618,38387564200851427920691238),(1621,1720444885033402430),(1622,1950081180317696017),(1624,1135017067729657917),(1628,2029367048981818032136),(1630,37783101291044111051563044),(1633,2150190453584585897409895756611588),(1634,609124836788429574634028155030),(1635,869298643609600052),(1636,3456759802610970293228846808983953707041439748),(1637,123314603042287727034376258),(1640,11363757328497979400217),(1641,1441214007528095785),(1643,4686035998008270356542),(1646,11806425149670295044143),(1647,4612235513111626752041),(1648,1080994217999442092),(1649,1724948480633724969),(1651,1261038134314082312),(1652,14020088508101261893661),(1653,2031702),(1655,9445881522749135503548),(1656,136347965202495),(1658,13208440776058035019846),(1662,1585329197751697485),(1663,11437553313092724842521),(1664,136347965464671),(1666,13134644792563942072388),(1668,14020097521898996146236),(1674,277330608654923736974124138512),(1675,11363649242107862130708),(1676,342311506240749574),(1678,11252991316006586122306),(1680,178126320082948),(1682,1603340847884836932),(1687,210015244607582),(1689,1031448572972048517),(1691,15385147566807593812028),(1693,1441220604597854239),(1696,9408965510005369061569),(1699,14094897809208564785231),(1700,436899747497435206),(1701,1720444884026376251),(1706,1148557009375428796),(1708,14905446628855839596585),(1711,77378373745326616365891759),(1712,4686022485558174400572),(1713,16644644950),(1714,16175145191),(1715,13577366650332836921392),(1717,8892402627796626940069),(1718,38387896201692564689477661),(1721,1585336894332993567),(1723,1139547610493157502),(1724,4612235513113841639501),(1725,15237433991081509568534),(1726,1117003217700716560),(1728,77380144655278989489971345),(1729,140204713058509),(1730,1117025213370474697),(1733,1638486),(1736,1031445274437066899),(1737,2535605765745977991584529250631724),(1739,53171655395067583412431608611286155295),(1741,77078356160951921304895650),(1742,1265545583842869270),(1744,12617996332615759814681),(1746,1585335794821480477),(1747,1085473625552068770),(1748,1035927981531652233),(1749,139101174472756),(1755,1661881595122647120),(1757,314466089639638481471992684566),(1760,31132238211059700178690070),(1762,1720444885033402462),(1763,66498484090639526938181777),(1766,86),(1769,13134644785966536564804),(1776,4612235516962065334301),(1777,5172611206156221633643797888123037),(1780,9445872513900143747292),(1781,76473450290564718738555040),(1782,9408924972108614082722),(1785,3579091739247999860758),(1786,1603411766250586180),(1788,4686035998005518393373),(1791,13577312604388260847633),(1792,14093884491596093440062),(1795,4538335942979625869334),(1796,37782510954696409709248534),(1798,120960977502356),(1803,1585320400987488287),(1805,62870636553997930703454343),(1806,9445854497302611009720),(1807,9150490364358582894632),(1812,140204712665245),(1819,563003285842878486),(1823,1261037034668236822),(1826,3579082729299630284831),(1827,9076883578784056991945),(1831,2080894),(1833,1139548160517439645),(1837,67),(1843,9335137996365948010660),(1848,138554573168781),(1852,93696436884977388666396697),(1853,1135039063399170237),(1854,4685968444013859700798),(1857,77380661380308926490812592),(1858,1585320401323089951),(1864,1148557009375502556),(1865,9335174032860353724600),(1873,1441220604597878837),(1875,1144046262788145329),(1879,8523251547150365376678),(1882,2039838),(1883,9408924972660920205478),(1884,2576128490155799620174094440783916),(1889,131957436235919),(1892,9335137998564367016093),(1893,15237433991081979469849),(1898,4888650045273936086626141507813508),(1899,4612235510914549817373),(1900,1585336894333091871),(1905,1148557009375518910),(1908,14093884498193632993367),(1910,5172638443557316751253578446143660),(1912,1031445275041407124),(1918,131957302001805),(1920,138003474841748),(1925,1148557009173881015),(1932,10330518992783858008070),(1936,1396163716931960851),(1938,1116978477884252253),(1942,1148557009912447198),(1945,1720444884026613847),(1946,115465033918161135172050969),(1948,2576128491667288936085707345477676),(1949,124809335308436),(1951,193520556818509),(1954,136905304703000),(1957,1010265461440143036158426333250),(1958,12876304794493026664514),(1960,262460819745340580137078677510),(1961,14093884489946423287870),(1975,215),(1976,11437373172956055117849),(1980,32040297760945562395926534),(1984,309519165997544756919495245870),(1985,9408965514403885097150),(1991,15237433991081509568537),(1992,103367843486942513972305945),(1994,13577366650333441073200),(2002,119688342114800850189107244),(2003,402911936794586905668454704529741002719236),(2004,279808000370424893023302664236),(2007,38387453493357689371549721),(2008,11363649245956354228265),(2009,28317776302989068642130713966038496449290116964356),(2012,11953832471272177737749),(2013,2150098845719447346883892655210500),(2015,10920927390935567114248),(2016,1720444884026400827),(2017,122406174390860263425384454),(2022,15089828501747556081668),(2023,119988322751631005075972102),(2024,1711436585125765173),(2028,14093884498193834369118),(2030,14905541226988472623148),(2035,1612345298024652847),(2038,8296352310013454361379438493581316),(2040,14020088513049668321325),(2043,118479379190005248588890142),(2044,119687567144357779625852969),(2045,1711436585125773371),(2046,55617340012335922936791142),(2050,17614360255194815450199064448174727207),(2054,1333091880732368901),(2055,9408924972109151125670),(2056,1657386792527716423),(2057,11363487112520941248532),(2058,1720444882952626235),(2061,1148522920622260288),(2062,14610330271413866733609),(2065,14610298723676822274079),(2067,9445881521099398504638),(2068,9445881521098123124919),(2072,11806335077677747380245),(2073,13577312604387119996969),(2086,1603338098971279396),(2095,633901771793504323591621427362),(2098,869299743725289634),(2108,633902378470293655521213210786),(2110,136345952182359),(2113,12655038453846748413990),(2119,1261055728110739476),(2124,1855542427017584676),(2127,4169428084752130891798),(2128,14093884496541143916583),(2129,1657386792527716400),(2135,2150158273491163044391430960373764),(2144,28317999314527931696611639795903146108757618139158),(2147,849282484289657082271209676894),(2153,262474421489161483201370275844),(2155,38387453479834795660140561),(2157,1261055726500126740),(2163,1932095923027591238),(2166,1121524412534521910),(2167,9408979014204631015586),(2168,1148557007965921437),(2169,9445881522749001294014),(2173,1080995317645164711),(2174,1085494517682479270),(2182,15237582624166085640230),(2184,136345280520215),(2192,16711745632),(2194,77078356138405333248000157),(2226,15089945617330784911409),(2228,1022421581367271574),(2232,15034032224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fcc63b88b111dd 0x209c3358e710f8e 0xad437683030bc2 0x38a43cb857f05ee) (w 0x24cc51b80f3050e 0xdc0de81071236 0x10dc00889b90682 0x14ec488803b145e)) (q (w 0x14d450780090062 0x182c5108063131a 0x466b1808d002e 0x279c4e6832d006d) (w 0x1f1c3e488411116 0x41c847909f002a 0x244451389e11372 0x3ea42ce83d4802f))) (q (q (w 0x190c3538c930cea 0x23fc51a836511fa 0x1fdc1fb89ab19a6 0x295c45c88411116) (w 0x1efc3e287c70f92 0xa2c2d68a2713c2 0x3e9a031ca2f139a 0x26ac669819b06ca)) (q (w 0x23614588410ff2 0x1f940468ab300c9 0xd4407e85f10f42 0x273403189650246) (w 0xbec18e83fd131a 0x269c0208a21002e 0xbb4175893313c6 0x34407980f501ce)))) (q (q (q (w 0x2451389e10b92 0x14c4500853b1222 0x5e01d8a2f0022 0x3f47e685f112dd) (w 0x48a032c8ff12ca 0x9bc47f80650116 0x1374356406592ca 0x6b42eb903313c6)) (q (w 0xd8447e82f70c86 0xfdc6698a35075e 0x221442188b90fee 0x1b842d684371116) (w 0x5c778850d0dde 0xff44e6828b0022 0x22e01d8a2f0012 0x2104046c36119a5))) (q (q (w 0x22c03287c700c6 0xdc17d83fd139a 0x289c29d891113c2 0x442988a010012) (w 0x263401d8a2f1442 0x3e483e8524806f 0x6140f781b508b2 0x334c1d7836105ee)) (q (w 0x27341a0828b07ee 0x30943df8a57131a 0x18e3e388410f8a 0x7c415e8fcf2039) (w 0x6141818f2103de 0xbdc09a8107037a 0x18c1fe82871372 0x1efc3e28a59184a))))) (q (q (q (q (w 0x28844888a2713c2 0x41f45d44063931a 0x48c42780e1057e 0xff44dc8107037a) (w 0x196137850113c2 0x1d0451a8e371b2d 0x137435685d7129e 0xfdc2dc8f3f075e)) (q (w 0x21cc52b884310fe 0x10dc84f907d0a4a 0xd043738a2713c2 0x18c03289cd0516) (w 0xdc37085011266 0x242988a011442 0x28bc4c6853b1222 0xbdc0d689e30076))) (q (q (w 0x5c778850d0dde 0x14c450091110022 0x2eda045c53b1222 0xc8c2d7900d153a) (w 0x2acc8198005092e 0x39ec52b8b591172 0x20f441f88410c86 0x334c2f08a351072)) (q (w 0x22c1b082e90742 0x9bc03289cd0516 0x288401b893300c6 0x24440048a2713c2) (w 0x28bc2988a010a76 0x1b8421b8f3b0076 0x5c77885010dde 0x2092004c98d0022)))) (q (q (q (w 0x28a423a885d099a 0x34305830b08a6 0xde28686e1086e 0xdc00481a51445) (w 0x10dc00b8ef11e76 0x264c380110062 0x28bc6b183fb003d 0x14ec48889e10076)) (q (w 0x28d44c38009144e 0x41f470440118abe 0x28d4190893f002f 0x5a00fc3eb0dda) (w 0x28d400f89b9020e 0x108c13d8d92802f 0x2ffc83e8bbd1722 0x18945a98017139a))) (q (q (w 0xfec51389e1086e 0x28bc51a853b1222 0x382200bc9870076 0x108c0c584831f9a) (w 0x5c4c6907d06ae 0x12e42988a0107f6 0x4449987970afe 0x289c29d891113c2)) (q (w 0x28d44c3803b145e 0x287a008c55f0012 0xa2200bc35104de 0x5c241801f8a06) (w 0xde25c8a2713c2 0x253c031c59d0b61 0x2d4c2e28a2100cb 0x10dc01b898d0c4a)))))) (q (q (q (q (q (w 0x222c3e48009144e 0x2804213887f14ae 0x14ec48889870a62 0x1b4414440378076) (w 0x298401b864b0e56 0x14c450084271102 0xdfc49987970afe 0x28bc29d89110022)) (q (w 0x2451a89870076 0x113c16640118abe 0x15c6b140378076 0x28bc01b808b9442) (w 0x157c51a89870012 0xec3cb8011146e 0x2d4c2e2808a806f 0x28d44c38a2f086e))) (q (q (w 0xec0088a370abe 0x189401b408b8afe 0x34047ec40378116 0x22ec4668a7d018e) (w 0x4451b80371266 0x2401d8a2f086e 0x2aba008ca35130e 0x28d483e8a670da2)) (q (w 0x1b434f4037888a 0x4042c98a5110da 0x27e00b89628117 0x2634438808b129d) (w 0x121c00e80f11602 0x15a42b089331b22 0x190c2228453006e 0x2d4c2ed818510ba)))) (q (q (q (w 0x10dc2e2860b134e 0x28bc0188a2713c2 0x28040048a350076 0x24444c380110a62) (w 0x2e1429140378a76 0x19cc2238a57161e 0x213c18440a18b1e 0x2632056c7c71566)) (q (w 0x278c04580f1007e 0x278402080010896 0x40471b8a21144e 0xec5178a35129e) (w 0xdc29d8911130e 0x446c885311402 0x21b4010869e8003 0x164c0808a511432))) (q (q (w 0x192c5f889d68023 0xf9416d40218aca 0x8486980dd109e 0x405688d70022) (w 0x289c4f08cd11266 0x40471b85931442 0xdc01d8a2f129e 0x14ec488898710e2)) (q (w 0x242988a01146a 0x22e54780ac807f 0xfc409881b14ae 0x278401d8a2f10e2) (w 0x28840048a35144e 0x14ec4888101006e 0x28044c3894f0b26 0x2df4045403f8a62))))) (q (q (q (q (w 0x4792807a8117 0xdc5108a350896 0x164c29d89110202 0x14c45008987129e) (w 0x263426e89088003 0x111406e818b1346 0x2fdc00080111792 0x278404588d70042)) (q (w 0x164c0048031144e 0x253c080909f1c6e 0x280401d8a2f146a 0x14ec48889870a62) (w 0x2a3401f80371442 0x164c29d89110012 0x14c45008987129e 0x3cfc53180208003))) (q (q (w 0x37450c40118b26 0x242426e899e8043 0x3740188021088a 0x14ec4888009130e) (w 0x8629d89112222 0xde29d91111221 0x20b48789015146d 0x9dc14089cd14fa)) (q (w 0x12446138b350f7e 0x2634038818b074a 0x289c0a285810042 0xec51780dd0e4e) (w 0x14ec48880010012 0x222c40389c48043 0x1f241bd836904ee 0x62c4b283a5184e)))) (q (q (q (w 0x289c4f0898d00e2 0x28da01fc91101ba 0x2ecc4e683611542 0x1b643688a8705b2) (w 0x137448484450a46 0x222c2da85b90abe 0x1f2457b8a5714fa 0x261c01887c10f7e)) (q (w 0x6c510803b145e 0x14ec48880010012 0x24cc01f80dd1196 0x244c389110042) (w 0x8629d803b145e 0xfe2da87cf02a5 0x358c4c3907d0041 0x1f2444584268043))) (q (q (w 0x160449980db0246 0x42988a010abe 0x14ec4888009130e 0x295c2c88abc815b) (w 0x3ccc4aa40b194fa 0x21fc5be8f3f11ca 0x19c402f85251be6 0x1232059d09f0b22)) (q (w 0x10dc00686251a66 0x1a9c1b78654818f 0x5c669828b1152 0x160c22680c7131a) (w 0x2f142dc88ef09ba 0x1c9c4f085c91e7e 0x280401d8a2f130e 0x244400080090a62))))))) (q (q (q (q (q (q (w 0x21fc3df88390a76 0x2fbc0b440c79166 0x1b8406387dd0cde 0x151c2a7871910e6) (w 0x28dc0318ef11e76 0x427c79f80d11156 0x436c7428e170436 0x36444a781010b26)) (q (w 0x278421b81450b02 0x28bc4c38727144e 0x400d8a210076 0x21fc3df85311402) (w 0x14ec4888009139a 0x2d3c0828bae818f 0xdc4091812919a6 0x2734063893301b6))) (q (q (w 0x2444010800913c2 0x28bc2988a010a76 0x31e3df88390076 0x35e4e28fcd0245) (w 0x26e40278a370b22 0x289c4f080db142a 0x244401080010012 0x261c2988a010a76)) (q (w 0x21fc3df803b145e 0x444405940d9818e 0x16e426f88ab0a06 0x38a451b85910b6a) (w 0x21fc06380d91266 0x261c3938a2713c2 0x6c510803b145e 0x14ec48880010012)))) (q (q (q (w 0x17a059c5311402 0x662063c5910ce2 0x222c16f88ff0fc6 0x1f24145828515ee) (w 0xdc409187f50f82 0x3444d140d981b6 0x434c28084e31de2 0x164c52a8a9d0a4a)) (q (w 0x289c056815f129e 0xec51789870042 0x2804000801b1442 0x240598a570a62) (w 0x2804888853b1222 0x2b629d89110a62 0xde29880371401 0x34449985811de1))) (q (q (w 0x149409180d90a02 0x222c3e48037213e 0x289c2e48ccb0b72 0x2a743d1803b145e) (w 0x288454789e10042 0x2b42c380010036 0x27344c385311402 0xde29d89110012)) (q (w 0x295c01b859d129d 0x14ec48885311402 0x41c7f383d0806f 0x3d4c02f86cf0e2a) (w 0x28dc3388f351766 0x295c2c38a2f1402 0x17e1f58a7d161e 0x271444587c91195))))) (q (q (q (q (w 0xdc02f8e291266 0x2a743d18bc91062 0x289c4f08a57151e 0xec51789870042) (w 0x4004801b1442 0x14c4500853b1222 0x35a00dc0ad0b0e 0x38a401bc93301b6)) (q (w 0x40048a2713c2 0x6c43f87bf0042 0x14c4500803b145e 0x2b42c3853b1222) (w 0x1d5c83c405f930e 0x3545e440b38e32 0xdbc4a790db2046 0x9bc1458cd307ee))) (q (q (w 0x35e4e68a2713c2 0x160c4aa85470899 0x134401b8727028a 0x17c06b898d1212) (w 0x840188a2713c2 0x1efc41c80010012 0x2f144778f3f0b6a 0x21fc2dc84df09ba)) (q (w 0x280429d89110036 0x28bc05685870a62 0x2b42d489870076 0x264c385ad0a62) (w 0xf1a00dc31f03bd 0x1bcc21440218b32 0xde0298f508063 0x1d0202fc16b1b2d)))) (q (q (q (w 0x2b638586cf1bea 0x352206bcc3b129d 0x1e8c40840d98ac6 0x173c2e680250c8e) (w 0x37e5dc8cf4804b 0x1cfa078c3c314f1 0x2dba07bc73d19c2 0xf2c52c8a7d2142)) (q (w 0x259c3d0829c823f 0x2c3c53e8468825b 0x1a14318414b8ce2 0x37403883a4829b) (w 0x1fec38b812c829f 0x169a0a8c8430f92 0x190c352415385ae 0x85c33785871512))) (q (q (w 0x46c578839682af 0x5762de833882b7 0xbe20b0c20d0c61 0x6943184199850e) (w 0x1fe609807e8337 0x10520d0c6e905e5 0x6961ec822518e6 0x2fda0d3c5a11295)) (q (w 0x8243184137826e 0x42e0858d7a8357 0x10620d6c3451a95 0x253a0efc77507b2) (w 0x18ac31841ed9d6a 0x3e00c800e83df 0x1a5200cc76d0f0d 0x88c09f41f1805e)))))) (q (q (q (q (q (w 0x7de4a48416827f 0x20020fcc4f70675 0x5c414c41ff87be 0x826160876a840f) (w 0x1c0a106c7e91989 0x19f4302421386e6 0x88e31a89d08437 0x36ea11ec41f0db5)) (q (w 0x107c015425d8776 0x9c6017860c8057 0x572077c37301dd 0x1584066415d9292) (w 0x9d63b4880e819b 0xa9213dc5090635 0x18a431842818c8e 0xa3614f86308513))) (q (q (w 0x18c2148c2a30c61 0x674318419f833e 0xa5614a8630833b 0x18c214cc2ab0c61) (w 0x188c318429b855a 0xa8e3098630853f 0x18c2152c6190c61 0xcdc31842ab8652)) (q (w 0xaf61908630855b 0x18c2166c32d0c61 0x2243184297852e 0x21604286308113) (w 0x18c2040c0810c61 0x1f4318407780ee 0x68e0d1863080fb 0x18c216bc31d0c61)))) (q (q (q (w 0x73c31841cd839a 0x75e0eb8630839f 0x18c20eac1d50c61 0x74c3184087810e) (w 0xd601a863083a7 0x18c2102c2050c61 0x82c31842038406 0x7860f281e08417)) (q (w 0x6ba0d8c1e50361 0x7941a041af83ca 0xac60f282b085c3 0x18b2173c1e50c5d) (w 0x79419f42e983ca 0xbae1b983ec83cb 0x163210acd2f0429 0xa6c10542ed8ac2))) (q (q (w 0x1f04137812c85df 0x8c16d43059076 0xbba092c0dd024a 0x67c83242ef857a) (w 0x67e15e81ab1d5e 0xc3c4bf81d3090d 0xc1e15586f922d2 0x2152185c2cd0829)) (q (w 0x319a18bc8e51142 0x66218dc1d5057a 0x1e74480419981e6 0xebc3768c2a863b) (w 0x2f6c07c830f062a 0x29f452b86ff03aa 0x35415d82da8643 0x44408784868577))))) (q (q (q (q (w 0x21c03e8486821f 0x114c0eb85aa8223 0x1c3c0c4805c8653 0x226409780751ff6) (w 0x20ec530828b0c8a 0xde4669883f1172 0x894163819e80eb 0x6ac14682950366)) (q (w 0x4be15281d50416 0x3ae07581a305f1 0x8920cfc28b1b81 0xa440b0432b839a) (w 0xcb60cd86068523 0xa8e0ea82a30415 0x9dc7ca825315c5 0x3f443fe8ff684a7))) (q (q (w 0x22fa19bc645179a 0xa24749433b8dfa 0xc4411b8204867f 0x1c40c587888683) (w 0x52c7e08cc28687 0x3f741f8883914fa 0x4b20a5c6710516 0x206c57b87c71076)) (q (w 0xd0c3d0814b2026 0x64c2e6412d8516 0x1644547414b8ca2 0x173416a87308687) (w 0x1b54368888f14c2 0x83403081e085ab 0xa6c6d382a70676 0x1861ee841503fe)))) (q (q (q (w 0xe4466381cd0411 0x8362c9810a83ff 0x11020d7c03d035d 0x4543b842a7833a) (w 0xa9a08ac2d703a6 0x120a153c2d7073e 0xd466cb833ba2ca 0x80a1aec4df0b2d)) (q (w 0x6741484369836a 0xda60c283688523 0xc3618682370405 0x29ea1cfc2990825) (w 0xe960b9841b052a 0x1b2c27c84fb02e9 0x16fc663868b179e 0xa1c6d58a990eea))) (q (q (w 0x164c5e243918722 0x5be0b78dc6874f 0xb941e183c917d5 0xeae2b28cfc85cb) (w 0x138c6658f791349 0x20424343c389be 0x34ec19d407780ee 0xd4669d83508103)) (q (w 0x8421e3c56f0899 0x3a40b742119132 0x5be0ea8eb681d3 0xf4e3c0839b1b01) (w 0xf3e60583cf15b9 0xb6a1ebc2570995 0xcaa117c2d9045e 0xc4c1878227058e)))))))) (q (q (q (q (q (q (q (w 0x239c6a384c6858f 0x48a16dc88b1146 0x210c107432b9b3a 0x25542b682db10a6) (w 0x90e07f8242841f 0xec414280291f65 0xfe417f8b6304b2 0x210c4148be51d46)) (q (w 0x1c22014c2b706e6 0xadc1214259853e 0xebc1638fdc8487 0x6bc2ed42c7801a) (w 0x195c6f486e51cce 0x32420d7c7790c36 0x1dea16dc89b11be 0x1994112832507b6))) (q (q (w 0x1cfc3a186e90e3a 0xc5a17fc00d0efa 0x1d7201bd10d006e 0x2bac18786e921f6) (w 0xf9600489f687b7 0xfa614a82bd1abd 0x1c54324824b006d 0x1d1c73e887f1566)) (q (w 0x19c42dc8aab0d4a 0xfb6193894e806f 0x2b721f8c4d91379 0x246452e836b0792) (w 0xfce07f8483143e 0xfcc50f837d1231 0x419207fc0ff0906 0xfce0068c53051a)))) (q (q (q (w 0x26ba1fdc4e315b9 0x2bdc52c8b0f045a 0xadc3e087bf0f8a 0x734832905e845b) (w 0x13ec04482ef15a2 0x3415e829b03de 0xdac1be8bea8113 0xf6600683d885df)) (q (w 0x331a112c00d0449 0x341c34401801a 0xf8600683e0870f 0x122a206c00d0931) (w 0x342be440f801a 0x104e0068dec8823 0x193220bc00d1bd5 0x348324419801a))) (q (q (w 0x10a60068de2883f 0x1e92215c00d0cf5 0x3458a4435801a 0x10ee0069124886f) (w 0x1aba227c00d21dd 0x345054451801a 0x566006815888a7 0x6a22cc00d0de9)) (q (w 0x34084401b801a 0x81e00682068213 0xd6222ec00d0e91 0x346cd4359801a) (w 0x11960068b4a88c3 0x82211bc00d046d 0x3413a4209801a 0x2ce00680b284eb))))) (q (q (q (q (w 0x77a018c00d0061 0x340d241df801a 0x1860068060834b 0xe421d2c00d0749) (w 0x341864391801a 0x4be006812e861b 0xd020ffc00d03fd 0x2dcc3ed400d801a)) (q (w 0x9dc0dc85408683 0x1dcc12c41b9903a 0x90c4a14467855a 0x5cc1f983a48487) (w 0x26fc06089ac874b 0xbc4f782ad0556 0x8146d4816087e7 0x28cc19a8d0888d3))) (q (q (w 0x159404c433586fe 0x26638685910ac2 0x8b606d822d1429 0x223409187b31f99) (w 0x26e415e893d0f7e 0x158c4058483045a 0x289c4f080db0ace 0x170c7b78a010b22)) (q (w 0x128c24f85ca845b 0x192238c9551156 0x239c47087c9168a 0x289c23d89cf00cb) (w 0x11ce7b78a01146e 0x289c4f0822d08e1 0x170c3388721141e 0x1b445be8a3c845b)))) (q (q (q (w 0x164422380df062e 0x122c239822c8917 0x280451b8721141e 0x8b60048a1b1ede) (w 0x2bdc53e8c3f1a2d 0x2fdc2f887c10f7e 0x11c406d856706a6 0x312c41644738b22)) (q (w 0x22e443b83550572 0x112c4478857113a 0x37c46f88e111c6 0x1c4c2a58563139e) (w 0x122c116847308f6 0x19c450d85910b86 0x1c845108009141e 0x289c4f08a350072))) (q (q (w 0x3dbc5008a371222 0x1ecc3d1422d939a 0x332c3e4888f080e 0x2b5c47388df0896) (w 0x28845d980df0b86 0x16443868a2713c2 0x3dbc5008a370ac2 0x2f146be43558c8a)) (q (w 0xaf4190812f10fe 0x280451b80090b22 0xfb44dc44739ede 0x2450d835508e6) (w 0x17aa1aaca2f146e 0x23345878ab1038e 0x8a65fb87eb0452 0x172a1f6c7270001)))))) (q (q (q (q (q (w 0x37a246c49f0936 0x123e38684470b3e 0xc5403480f90241 0x75437f87c9025e) (w 0xad44dc88d9057a 0xdfc19a80fb1a12 0x286c322870d01b6 0xad64bb8a3681f7)) (q (w 0x32aa12ac255129d 0x81219acf71169a 0x100c57880cb148e 0x1f47578315083e) (w 0x4bc0438e1f0592 0xaf40ea83a50dfe 0x5ce0b982a51ede 0x8b44e68355130d))) (q (q (w 0xd564888a2f13ee 0xeb4470889d0f79 0x1c342c88ee90452 0x123c2e186450ce2) (w 0xdf404c89868453 0x28dc32288c906d6 0x27845138f6f1402 0x198c7dc8888874b)) (q (w 0x1e7c46f8847111e 0x19dc2cf8b211b8a 0xdac1be83a508ee 0xfb450d86451192) (w 0x27dc116870d06aa 0x28dc5178911144e 0x15aa116cf6f1402 0x128c24643559e9a)))) (q (q (q (w 0x15242c88354874b 0xdc406d8a4c86ab 0xfb61d284711016 0xae46478c631ea1) (w 0x112c4218857113a 0x37c47388df11c2 0xfb4389854b139e 0xe940f18355021a)) (q (w 0x439a201c6710b86 0xc5e06f83170da2 0x7d2238c4470b3e 0x1fec4478407004a) (w 0x115447388df037e 0xa2c0c68713139e 0x11c41aa840307da 0x286c2e181e3074a))) (q (q (w 0x288433889f70012 0x289c4f08a350072 0x28dc4888f6f1402 0xdcc49a894e837f) (w 0x6fc7b78a0106ab 0x6fe5178a37045a 0x31c50f8813045d 0x41c09a89230796)) (q (w 0xd0c50f82d8845b 0x93c49e90831026 0x8b44dc83d1057a 0x1b4c368871513ae) (w 0x289c4f08bb31c02 0x27343908a0f0b22 0xb7a116cf6f1402 0x2a7450f8bc9032a))))) (q (q (q (q (w 0x23845f28b450686 0x3f9a117c59111ce 0x275c1e88813161e 0x1b4438a8a4b1f62) (w 0x2ecc700822d0da6 0x283c2c889e1045e 0x170c7b78a010e42 0x31c4468230845b)) (q (w 0x8c62e181071d72 0x26e415e893d0f55 0x27842c88e010462 0x1c84507848b144e) (w 0x283c5138065139a 0x93c22a40658e42 0x1b444eb83d104ee 0x19c45d98e01035a))) (q (q (w 0x7d20d6c91b0b22 0x2f9c5c180250ca6 0x223c55987170576 0x237c47287fb17ca) (w 0x1940c681ad11ce 0x120c41988a5045a 0x27845fb88090ffe 0x286c24585c3144e)) (q (w 0x1c8450789f70012 0x264a012cf6f1402 0x283a032c4e31b6e 0x1940128721003e) (w 0x27dc2c880091436 0x6fc4888721141e 0x28d401c8a210ce2 0x28dc5178f6f1402)))) (q (q (q (w 0x2ac450f8b8e803f 0x2d3c1ad88390da6 0xb8a012c671051e 0x13a45478249143e) (w 0x8bc5f28b451172 0x329447388e111c6 0x3f7401289771c02 0x200c405848310ca)) (q (w 0x78c51389e117ee 0x28dc33880091436 0x277a012cf6f1402 0x2784405802512ee) (w 0x2450d8471144e 0x967b78a01146e 0x944bb8065130d 0x19c40048a1b1222))) (q (q (w 0x280401c8a21146e 0x28d40df89f71ede 0x3372012c01f145e 0x19643b8f51077e) (w 0x1604321853511f9 0xdc4167893317ce 0x112c15c806506c2 0x78c06f8c8f10ae)) (q (w 0x22740048a1b0b86 0x23844fb8843111e 0x273c08688e711be 0x11ec389859b0a06) (w 0x19c400f83eb004a 0x289c51a80391442 0x280451b8a2f1222 0x19e419a401f9ede))))))) (q (q (q (q (q (q (w 0xdac2cf8f391d72 0x3ce412a402586fa 0x3dc45b183c50326 0x280451389e1023e) (w 0x450d870d1ede 0x11cc50740658e4e 0x1944dc80df82e6 0x233448880fb1266)) (q (w 0x26d446c8be51052 0x1c3439380011436 0x450d88c9146e 0x30e410a40658e4e) (w 0x961be8cff004a 0x374218884505dd 0x37c43e888904a6 0xdfc49980251372))) (q (q (w 0x29f444888b900ca 0x235441487fb17ca 0x26d446c88cd11a6 0x27840008a1b0c8a) (w 0x3dbc5008911144e 0x6fc51b870d0e4e 0x96510801f145e 0x37c4dc82b504a9)) (q (w 0x3dbc50080fb1266 0x45178a371222 0x2324032c01f0e4e 0x1c9c0008a1b145e) (w 0x1145e440df803e 0xaec80e80dd0daa 0x634140887d0b9a 0x286c06f836b00ca)))) (q (q (q (w 0x244451389e10002 0x28843938f6f1402 0x224446c8be514c2 0x1cac46a88b911a6) (w 0x27344fb80250c96 0x7c51b870d145e 0x6446684025837e 0x20bc3e587990272)) (q (w 0x41c08283d10996 0x2a7452186670696 0x29f42a9853f0b3a 0x23644668be514ae) (w 0x166c3868a2713c2 0x26d47b78a010a06 0x1c3439380011436 0x6fc488802513ee))) (q (q (w 0x965178a37003e 0x35e4022c02d0479 0x170c5418d0517ce 0x289c0008a1b0c8a) (w 0x3f642cf870d0e4e 0x23344698a7d1122 0x286a032cf6f1402 0x19406fc9910002)) (q (w 0x7c01289f70e4e 0x1965178a37037e 0x273c46f8a6101bd 0x280401289f700ca) (w 0x7c39381bf1ede 0x7c40c8a2f146e 0x3dbc5008a37037e 0x3dbc2d68544803f))))) (q (q (q (q (w 0x41c15b90c0804b 0x37e7b7809c80cb 0x3de402480531971 0x15942b082b70093) (w 0x3ee127833680a7 0x2f945308f8f1d96 0x43645e88b51166 0x41c322901100a5)) (q (w 0x28043a289b9021a 0x3dc2029ca271ede 0x20a45f28a6101f6 0x2eac294887310d6) (w 0x41c3a28a2700a6 0x14e7b78a011372 0x3ee26184df0d49 0x12608382b70092))) (q (q (w 0x21b402384df01fd 0x14c0248bab14a2 0x289c4f085610aca 0x3dbc50089b9020e) (w 0x12403d40538c8a 0x14c4a780111c6e 0x450d864501be 0x41c51a8a2f144e)) (q (w 0x23e47b78a011372 0xe44fb801f1222 0x1267b78a011442 0xb2415e8111025d) (w 0x9dc2fa40538636 0x3ec7bc8add00da 0x1b450f8cca81f7 0x3ec528886d1432)))) (q (q (q (w 0x15842b2894f0202 0x19144888a2713c2 0xdf41b5818d01be 0x40298a1b1192) (w 0x7c4e689f70092 0x288401c8a35145e 0x109a07dcf6f1402 0x63407d8c651102)) (q (w 0x450d864500a6 0x28d44fb89cd003e 0x28040248a210072 0x12647c8a2f1ede) (w 0x222c550847900c9 0x1f241b0837b14b2 0x36c84789210f7e 0x38a43908933141e))) (q (q (w 0x27343a28a27146a 0x3dbc5008107056e 0x41c84f80fe80a7 0x3ee7038a6680cb) (w 0x253c0088e3700c9 0x14c0838a2713c2 0x261c7b78a01026a 0x7c4fb8049145e)) (q (w 0x240a940659222 0x205c390804f0e96 0x13e4e68745146a 0x223c283823d1a09) (w 0x427c32281230f82 0x22c44a8d24821b 0x191408680d50056 0x308c682410da13e)))))) (q (q (q (q (q (w 0x22043e4888f0242 0x164c086411f9116 0x15842b2894f0202 0x286c5008a2713c2) (w 0x13c51787270002 0x12403289b90abe 0x3dbc488801f13ee 0x27fa000c9f7130e)) (q (w 0x273451a804f0e96 0x286c32280fa8093 0x28bc7b78a010012 0x3dbc50080492222) (w 0x1944dc800101be 0x261c4fb8911003e 0x20ec1a8400193ee 0x7e322802b1a6e))) (q (q (w 0x137c43684c30d49 0x254c4a78645003e 0x19140668a2713c2 0x28d41b980091436) (w 0x44445178f6f1402 0x28d44888565013a 0x47b78a010072 0x191442c8a2113ee)) (q (w 0xdcc4fb80091436 0x28bc5108039146a 0x7e0008f6f1402 0x256a024c2eb0245) (w 0x1a8c1fc404f86e2 0xb4c16885b917ce 0x223c42b887f0246 0x21ac52b88430f92)))) (q (q (q (w 0x15342a5815f10e6 0x13c84f85c312aa 0x1f245f2812480cb 0x140c282888b21a6) (w 0x1ec6f985b50db2 0x37fc3d8406580ca 0x301c093884f153a 0x1f243fd8a571172)) (q (w 0x21fc44285e70896 0x3cfc352886d1116 0x37c032864709c6 0x3dbc5008a2713c2) (w 0x27dc0048a1b145e 0x28426f8ada80cb 0x28048888064813b 0x159408640659ede))) (q (q (w 0x289c4f080df1c12 0x280432280cd06e6 0x159401540df9ede 0x2e1c69b80ef0142) (w 0x258c665888110fe 0x3340ca80df1f9a 0x1941b98645197a 0x27844fb80091436)) (q (w 0x3dbc5008a2f144e 0x23e40008911003e 0x263d683f88003 0x10da00fc13f0449) (w 0x2bcc1cd858107d2 0x28040298c1e80cb 0x37428340539ede 0x111c07f8cc90c9e))))) (q (q (q (q (w 0x167454e81c30296 0x42c0788a551892 0x223c52c8a57161e 0xadc2c987c10f7e) (w 0x13942a840a18b86 0x159432787b105aa 0x2c3c0318c490a4a 0x213c093859314ae)) (q (w 0x404050812301aa 0x15942db87b081bf 0x49c2c98063151e 0x2d8a077c101109e) (w 0xf24664837d0326 0x21cc41480f11ee2 0x37c409887f01de 0x284091884f01aa))) (q (q (w 0xadc01d8a1b00a6 0x4040008a2713c2 0x2884012894f1222 0x5d2029cf6f1402) (w 0x2bcc03284170112 0x1964e682bd146a 0xd8420a83dd146d 0x65433782dd1dd2)) (q (w 0x3cfc26e90d30d96 0x3dbc5008a270b72 0x841be83ce8113 0x2243ba8a3705ba) (w 0x434c0ca844713c2 0x280451385931e7e 0x3cfc86980dd1ede 0x295453b859d153a)))) (q (q (q (w 0x2bdc52b8a7d1116 0x289c3e087bf0f92 0x253c2c989110202 0x2804510829b03de) (w 0x26e403289cd057a 0x42d6802500a6 0x24ca044ca1b1ede 0x28044a78593132a)) (q (w 0x947b785ad00ca 0x8fc46d40a18002 0x58447781b302e2 0x374090806900de) (w 0x28453490d3003a 0x167454e85250da2 0x24440808a2714aa 0xa6c0f7894f0b26))) (q (q (w 0x273415e8a011442 0x16b402989b900ca 0xec0448a1b1ede 0x24ca044c001004a) (w 0x28044a785931b4a 0x42d6802500ca 0xdf47f840a19ede 0x1c3477480211816)) (q (w 0x1bf421480608043 0x3cfc0108a370eea 0x21fc47280a11c6e 0x21ac52b8b7d14c2) (w 0x278401d8a1b0112 0x253c2c989110202 0x2804510829b03de 0x26e403289cd057a))))))))) (q (q (q (q (q (q (q (q (w 0x42d6802500a6 0x2e9c52e40219ede 0x409c6a083af0ab6 0x1b143cb82450e3e) (w 0x3a0c77684291182 0xec3ba840f0d06 0xc9c40a8a371266 0x253c48881011372)) (q (w 0x273414d802503de 0x8401c8a350002 0x58a029cf6f1402 0xe1c20f80cb047e) (w 0x3abc18a80e50f2e 0x37e416489330542 0x81451b80871c3e 0x75408482a321fa))) (q (q (w 0x28d402982bd0dfe 0x7bc14d80210072 0x3dbc50089cd0002 0x189a010c025129e) (w 0x32b447740538b26 0x107c5f383d3112e 0x160476483990c86 0x29dc327898480c3)) (q (w 0x295c5b98be7151e 0x1f043df8af7111e 0x9b41c34065831a 0x21e1578d810d92) (w 0x1c342f48a690905 0x21c3ba8e37146e 0x2ec04a866d083e 0x13ec1578171017a)))) (q (q (q (w 0x2f4c00b806911de 0x18451a8065024e 0x26e443880531266 0x286c05485c3031a) (w 0x289c4f08a210076 0x244408089cd0002 0x3dbc500894f0b26 0x23ea029c021004a)) (q (w 0x105447783af00e6 0x104c34184291342 0x28dc499803b0eea 0x26e40f28327102a) (w 0x844a78911139a 0x28d400080251aca 0x3dbc50080530072 0x2c4529822280c3))) (q (q (w 0x1963df8acf14fa 0x19b43638687003d 0x12e405e88c1012a 0x13ec157817103f2) (w 0x5c03488ef0906 0x29a4032812717a6 0x38dc499803b1436 0x42451b870d1bf2)) (q (w 0xe46b28a3500c2 0x9401080530bca 0x1a6c51389e10b26 0x253c08089cd0002) (w 0x261c4888f6f1402 0x10ec6aa401f93ee 0x961da8fba8043 0x10ca029c0af13ed))))) (q (q (q (q (w 0x1ac50f84830aca 0x14c888804e80c3 0x3dbc500801f1266 0x295c29f40659222) (w 0x4c43df8acf1156 0x4044d183c121b6 0x3f7433e90d680e7 0x1bc5e487a117d6)) (q (w 0x2784039894e80df 0x7c0328145144e 0x1ce7b78a011222 0x10ec4a981071371) (w 0x1cc51b8d5506c2 0x280402989110002 0x1947b78a350b02 0x2802039c9f7130e))) (q (q (w 0x14c4888f6f03b2 0x1ce00f807306e6 0x222c50f815f1e95 0x1f24567844b14ae) (w 0x21e0938a4f0f7e 0x2dca035c06b00dd 0x225c1a18f3f1a32 0x6340a888731116)) (q (w 0x1f740b6406f81aa 0x1ec4547804310e6 0x21c1b7836300d6 0x253c08083c10096) (w 0x278401c8a2100de 0x35406e8053144e 0x27dc039803b1436 0x3dbc5008a370002)))) (q (q (q (w 0x18201cc01f1222 0x28d2021c86d09c2 0x7c51b803906aa 0x27dc4c38f6f1402) (w 0x10ec06b89b88073 0x28042c08d5506c2 0x19400f80011ede 0x3cea025c0391222)) (q (w 0x75480785fd08be 0x1860f786fd0d06 0x10e2118043149d 0x288486985651c11) (w 0x108c513844502de 0x28842e185ee80cb 0x12f4023889f00c2 0x21bc2af85651a2a))) (q (q (w 0x2a9c43680430f62 0x7bc0328a4f0a52 0x34434d8a2713c2 0x108c01c80d501ba) (w 0x1cc01d8a1b00a6 0x26e4080800113ee 0xdcc488894f1876 0x280400f804b146a)) (q (w 0x29dc7d840399ede 0x1f043df8af714ae 0x11e43b88808087 0x2952030c87710d5) (w 0x11c2dc80610976 0x10c13780170906 0xe40c683570aca 0x2784211894f0202)))))) (q (q (q (q (q (w 0x14c7b78a01144e 0x27dc488803b1436 0x12c51a83730002 0x14ec4fb8987003e) (w 0xa34112400193ee 0xe63948098803f 0x11843ad868913fd 0x892021c7690e32)) (q (w 0x3a4420485c716f6 0x30f44ff88250d16 0x1c6437e8ee321e6 0x82023cd830ed2) (w 0x5644ff40218b02 0x11c1f080b30eb2 0x2402021c6fd0086 0x38fa023c0c71272))) (q (q (w 0x27d418e893d0f7e 0x12e480802f13de 0x4a44e280231fd9 0x1efc43f82df150e) (w 0xb6c863893d15ee 0x3f407c80db06e2 0x4b41558591009e 0x274c4f889ef13ea)) (q (w 0x36c02780fd020a 0x24041b88591005e 0x14f40004023937e 0x26b43df8a1480a7) (w 0x12a023c901008e 0x27d40238591064a 0x11c011802f13de 0x2f0449289ef13ea)))) (q (q (q (w 0x27ac4fd8001005e 0x55c785402380a6 0x1c643b390290e96 0x202c5628922808f) (w 0x222c18188ff0386 0x1f2400a909f14b2 0xadc50a81070f7e 0x45c63a8e1a8097)) (q (w 0x9841648a8917c6 0x321c10b83db1d86 0x3c2c26e807f03e2 0x11c1ee83250e96) (w 0x11e3b386f3005e 0x26fc4d8831d009d 0x249402589ad008e 0x27c44f789f51202))) (q (q (w 0x2f04011802f13a6 0x27ac02980011ede 0x55401380068047 0x2f943e987cd05ba) (w 0x3f40828101027a 0xfc44586d30e22 0x369421189951c12 0x274c48080db1362)) (q (w 0x15a41bf8f6f13d2 0x8c4fc89251532 0x14e4000402393d6 0xfe0c5814e804f) (w 0x11e09180c70f7d 0x92011c0270045 0x965c58bbd020a 0x8c013c5370001))))) (q (q (q (q (w 0x12e01789ee8047 0x5c4385807f1555 0x16043be84530e7e 0x27ac4fc85910736) (w 0x12c15689fb1782 0x38a44fc4053937e 0x40118053137e 0x2029c0010a72)) (q (w 0x246c4d6404b8096 0x1c22030c9eb13f6 0x18419282ff05ce 0x1df43208e290dba) (w 0x27e4017839b0b02 0x40298bc10046 0x429e89010096 0x96c0008539137e))) (q (q (w 0x18629c89ee80a7 0x2d1c4a14065805e 0x3cfc10785030e26 0x51449e887f0b6a) (w 0x274c26289ad0b22 0x13144d682ab13e2 0x90a035c06513d6 0x27ec4d68a3906c2)) (q (w 0x2f04011806b0b02 0x19a2039c0530002 0x2a2420482590c6e 0xaac4fd87670062) (w 0x1ac2c080730df2 0x8c7b78bc100a6 0x1132035c9f90002 0x14e4035407389de)))) (q (q (q (w 0xd02035ca9f0002 0x9bc6498d1906de 0x138c1df83b519a6 0x1efc44688b301aa) (w 0x11c3a38c8b1072 0xa2c3388591018e 0x22ac52b815e810f 0x334c5de80091072)) (q (w 0x2a241b085870c86 0x274c4fd8a390062 0x21c29c828b13e2 0x1942c08145213e) (w 0xc429c831c8063 0x1ac0008bc10046 0x2018c053023a 0x2018c0310f36))) (q (q (w 0xc654f803118b6 0x21a2029c3950b69 0x429b80010062 0x1ae5e080008063) (w 0x3e44092815f21a5 0x164454e82b7020e 0xa7c034820a810f 0x287c4f681b50242)) (q (w 0x1b5424182290bd6 0x250c292815f06ba 0x22744e9811d063a 0x298424e80870686) (w 0x2acc2c8870d11be 0x2f944708b4511ca 0x19c477488e70f92 0x2f14475829913e2))))))) (q (q (q (q (q (q (w 0x3ba415688e51566 0x27ac3388591137e 0xc403580010096 0xe1a043c0010a72) (w 0x26c4035408987be 0x287c422811e8133 0x38dc2418bf70896 0x27b42dc886d213e)) (q (w 0x1bcc23381010022 0x274c4fd89f11286 0x1ac04380650132 0x2664df80010062) (w 0x1dcc20e80890835 0x27ec0b88299055a 0x404c807f137e 0x429c80870046))) (q (q (w 0x362a043c00118b6 0x1be412c40899362 0xfcc3c789ad13da 0x1c9c3a280c1009a) (w 0xc2204cc37307d6 0x222c06e80d5151e 0xdcc014885f10e6 0xf5438882108053)) (q (w 0x18c54e824b050a 0x295c75183f9151e 0x210c3e48be514c2 0x1f5c445888110fe) (w 0xfe2014c02906e6 0x35404588410102 0x137c4a1831d0092 0x27c404c80290b72)))) (q (q (q (w 0x224211804b13a6 0x4740008d8b0fae 0x14e4043803106e6 0x429c89eb0002) (w 0xa6000853913ea 0x20f424187c3002d 0x1f24559809e80c7 0x2067ec88e711ca)) (q (w 0x1f5c2118a8d21a5 0x42ba043c9f1007e 0x5ec04e803f0fae 0x81c475807f18ae) (w 0x21c44389ad064a 0x27c404089fb0ee6 0x15a040c9b113a6 0x7cc86940398072))) (q (q (w 0x9dc3e28353184a 0x2b748028017143e 0x5e223844b0906 0x38da043c0111285) (w 0x4740438017063a 0xdf41b589d313e2 0x6e200bc0811362 0x81c56e820100fe)) (q (w 0xe44fd8773010e 0x27c408e8393013a 0x221c4d6832513a6 0x2041b5837d002e) (w 0x108c03140179362 0xdcc669809d0fae 0x274c4d88017137e 0x8c000804b13e2))))) (q (q (q (q (w 0x14e4014806b0062 0x21a40008c5b0002 0x6da00bca9f0002 0x14dc00b4023820e) (w 0x1bcc23340178002 0x1be415587088053 0x2c41c28d7a8063 0x2a5201cc59114ae)) (q (w 0x400b869b00a2 0x239c2178c5a8097 0x39e4413882916fa 0x18e035804b0002) (w 0x1fe1b085811aa9 0x2492040cbb10001 0x277404d8b2300fe 0x5c04085390f36))) (q (q (w 0x1ac08380010096 0x27745ae406380c6 0x1ac08380010a72 0x2031c0630096) (w 0x1a241e3407f975a 0x360c3798f2d08ca 0x9c031807e8103 0x5c1448031004f)) (q (w 0x29459b40318002 0x8c5d640639376 0x5c018877900c6 0x2ec4025800100d6) (w 0x5c00080310ede 0xc43bc879a8047 0xc1a031c001002e 0xc4c3d086e9003a)))) (q (q (q (w 0x16540b5401d858e 0x2df442188e507f2 0x434c436852910e6 0x1c3402480dd01aa) (w 0xdcc42485650846 0x1fe2c88059076a 0x72043c9d313e2 0x21c07c80fd020a)) (q (w 0x1a6c29c89f113a6 0x8c03282ab0df2 0x1641d78001002e 0x1ac02580630b22) (w 0x4018878518b6 0xc43b78bb1002e 0x200ec0170002 0xec50e402380ca))) (q (q (w 0x17fc10e403193f6 0x1fc414e40318062 0x6ba02cc4830f42 0x1de42c08aef0746) (w 0x18e00b86570002 0x20343f6803f0049 0x962c88371009e 0x14e44f680631249)) (q (w 0x162031c001003a 0x3f408285651f9a 0x1fc4248423007e 0xc1202cc59106e6) (w 0x1bc2c08871161a 0x14e40318925031a 0x8c00080170ef2 0x7402580250b22)))))) (q (q (q (q (q (w 0x402c879b00d6 0x8c00e80170d36 0x276a011c04b00d6 0x20ac01d886b084a) (w 0x72c011402593a6 0x5c035801d004a 0x1a8400040238002 0x4482011c023004b)) (q (w 0x8c5d840598076 0x162421140238002 0x59c69d813a80c7 0x21cc25f88430fba) (w 0x120c3e68a5510da 0x287c2b2800721a6 0x124704803f00c6 0x249401089f906e6))) (q (q (w 0x164c0278481151a 0x27c44e98943063a 0x19400e811d0a72 0x8c025806b004e) (w 0x60128001002e 0x2a7a003c6bb1c39 0x73418840018002 0x7614a801e802f)) (q (w 0x25d200fc4f500e5 0x133c3cb40218aca 0x8e04a82a902ca 0x9600083a11ca5) (w 0xe22013c96b0815 0x423c4cb87c70ace 0x3645fb403f820e 0x16444f08a270172)))) (q (q (q (w 0x12e3cd83e48093 0x414f80350dc5 0x9d426b8216809f 0x186c0c18e910102) (w 0x18e3b386f30cae 0x56c20682630019 0x1be4160814d065a 0x414f80350336)) (q (w 0x26fc2af8692801b 0x19c44d684c50666 0xbc4fa89ef13d6 0x13c29c800d0002) (w 0x2f0454f8a99053e 0x12c1f285371ede 0x27ac26289ac801b 0xb2c54a804f93de))) (q (q (w 0x1de430d800708c6 0x429b802f0076 0x131448d825a800f 0x27449e809680d7) (w 0x24944fa89d313e2 0x1bdc2ec8539152a 0x16445d686f9063e 0xe32037c00100d6)) (q (w 0x21fc406896504de 0x176449e89250f7e 0xc7c4fa89d313e2 0x1ac03790ed0c42) (w 0x18400085910b92 0x1c29b8c5b005e 0xf945e08a9f001a 0x18c4fd40078096))))) (q (q (q (q (w 0xa7c6bb400d8076 0x67a031c001006a 0x85a037c2fb13ba 0x26fc2ae844f21e6) (w 0x27d4379876700de 0x34083853913f6 0x26b2006c00100c6 0x429c89fb0036)) (q (w 0x18c006806080c7 0x12c54f8007005e 0x2442003c3e51782 0x39c17a400d952e) (w 0xb340cc404b858a 0x402540638002 0x9bc17e83228097 0x1be6d288ff12ca))) (q (q (w 0x8140d5823708fd 0x1ce00081d305ae 0x130421e8e7b0bb9 0x400387270bbe) (w 0x2065e083e480ff 0x17040d082c30349 0x3cc0bc82870352 0x41f287730596)) (q (w 0x22643183e4810f 0xf9401a85c90061 0x21045df408b8002 0x48c46887c708d2) (w 0x22c03f80d101e6 0x1c3938107009e 0xd8429c8081005e 0x66c3c185370112)))) (q (q (q (w 0xf9401a829f07d6 0xf9429c89ad0002 0xe3c0368fc280ff 0xcac61085931ab2) (w 0x396c4ee89431b82 0xacc4f881bd020e 0xec083800700b2 0xf94040807f153e)) (q (w 0x17202cc3e500ca 0x22cc66985b506ee 0x6f47c7883910fe 0x67c1db8f810516) (w 0x2202ec107213e 0x262d78021019e 0x1460180cf1995 0xedc7c0805d0012))) (q (q (w 0x111c159819f1c6e 0x27c44f588870516 0x1c29b853913ea 0x41c03f83e51cb6) (w 0x18402c8081153e 0xf92002c3e5005e 0x160028021975a 0xf9434d803b0601)) (q (w 0x16441104059800a 0x5e44fd89250072 0x1400389bf0052 0x66c0408089020e) (w 0x27bc00083e50a72 0xa61f2802f0a72 0x21fa01cc53907c9 0x250c03fce85041a)))))))) (q (q (q (q (q (w 0x1bcc04389250ad2 0x1ac01c89bf13f6 0x141f28007037a 0xa402c80810112) (w 0x1401c89ee800b 0x4482002c3e5005e 0x8400283e50072 0x12c0398486800b)) (q (w 0xb040c3819b029a 0x8600083e5063e 0xbcc1b089351285 0xa600082c101e6) (w 0xebc6f980f9072d 0x24946b085690956 0x1c342c880291962 0x27a439385c90062))) (q (q (w 0x1418f803b0a66 0xc04000800707ca 0xc61f2869b0076 0x861f2829f0041) (w 0x21043e18ab300dd 0x32c44928cd3107a 0x24044e989f513e2 0x2fc070403b8e4e)) (q (w 0x46c0368071022e 0xd841f087f50bea 0xf9c17989fb01f2 0x3cc1ce8029030a) (w 0xec14581450c12 0x1be454f89d313ea 0x20429080210582 0x14f418f80310072)))) (q (q (q (w 0x1c00283eb07ca 0x1c2c5c840298002 0x27ec4a18f830b26 0x784133805706c2) (w 0x56c18885690bf2 0x12841ac89250236 0x1c4f7825b137e 0x8416086f9005e)) (q (w 0x14f418f80390a42 0x204014800107ca 0xe489080050062 0x40c458400587ca) (w 0x1e40418486800f 0xa600082f08043 0xbca018c00105e9 0x416540398002))) (q (q (w 0x16600083fc80af 0xbe2035c00105ed 0x407940738002 0x20e00080e68103) (w 0xb12043c00101e9 0x40cb40898002 0x25600082c08117 0x36aa04bc0010585)) (q (w 0x41d040998002 0x27600084408137 0x116a04fc0010891 0x420040a18002) (w 0x2a6000847c814b 0x1252057c0010925 0x420640b18002 0x2fe00084a48167))))) (q (q (q (w 0xea2060c0010991 0x428c40cb8002 0x35e000852a81ab 0x38206cc0010ab9) (w 0x420840db8002 0x37e000811a81bb 0x17ca070c0010691 0x42fd40e58002)) (q (w 0x3be000860881cf 0x7f2078c0010c1d 0x431940f38002 0x3ee000841881eb) (w 0x114207ec0010cc1 0x40be40ff8002 0x41600084588207 0x38a00dc0010035))) (q (w 0x407640e38002 0x426000834681db 0x1d32085c00108b9 0x43a8410d8002) (w 0x47e00087548237 0xf9a001c0010005 0x410441258002 0x4b600083828253))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,1623493642813775675401),(2,229),(3,279803768724214349854148861969),(4,1393950400484740329234902239654751018263380014),(6,2031640),(7,119860929085644),(8,37783101264014817846616089),(9,123615026459538941398024208),(10,436899197472710678),(11,74355948497810652570968104),(12,1148557009039663156),(13,140204713124023),(14,106115355779112),(15,119860794826897),(16,110510717673609),(17,596743924832369291838069285000),(18,139105000063133),(19,1000352270494138392211066568733),(20,103366442500260),(21,3911115110478942609429),(23,2040039),(24,101167016476820),(26,136901613223976),(27,21103786607845174016140741836808831016),(28,103366442500244),(29,4868273528045830392029531049828393),(31,10323037385189537927884459151956447897041645019156),(33,1148557009845362871),(34,3911115110478942609445),(35,314470925933356879277019283476),(36,337581211447613197993055348672295392747545),(37,12349374611),(38,38388006967746293205286972),(39,569520125296690700128210133017),(40,16711688304),(41,7139715221655244075063428449320988),(43,16711688377),(44,12953526455),(46,11419241673963849996318681822447890548284444712985),(47,3568289391559702271137946605895722058870374431),(48,16711991398),(49,106113879220264),(50,2039910),(53,103366039732372),(55,479164098140114835557433659434000065994777),(57,103366442385556),(58,309519165776233361033744687133),(59,80274080735272),(61,3579091739247999762454),(62,110510113611816),(63,3579082729297818206239),(64,1286293),(65,1220755),(66,84121834528808),(67,1220741),(68,1466515),(69,1315075283132653572),(70,1441255792191217705),(72,62870636581019528467644549),(74,1499315),(75,1532083),(76,16980123837),(77,16980091037),(78,103366442541220),(79,136901815623844),(80,136901479923860),(81,1843400),(82,12953559214),(84,140200686051478),(86,107603732989098573951705156),(87,101167016550548),(88,76169411045734638318485652),(89,16980091054),(92,8052730660229118212312928069328921),(95,9150431838457235169414),(96,77380587620358628872519864),(99,124826276857168573766492182),(100,4685968444013859799102),(101,9408969986663806894228),(102,563009333559517271),(103,15089999660526313381934),(106,139101174423700),(107,139101174423716),(108,140204712886465),(109,2435096330065307287556),(110,101167016558749),(111,136901949841543),(112,103366442500229),(113,16980582557),(114,1121502422705258629),(115,1153060609606779073),(116,8117490733720444018833),(117,6936804518167793008680),(118,120960373522585),(119,136901479923869),(120,1153060609002799277),(121,17181941917),(122,140204444549313),(123,77380587633869427754631340),(125,9335183005970855198870),(126,9372053976120137269396),(127,1153060607593136300),(129,1153060607593136293),(130,1153060609002799278),(132,7748515290160644759645),(133,1121502422369681556),(134,12617973907),(135,100615582834820),(136,110510717607976),(138,968374534258720808),(140,117659959230615),(141,140200686051463),(143,1148557008368713911),(146,9076662876560906436756),(148,1107991623487553702),(149,103365100068916),(150,455615737116792050061920739420),(152,4685909894469454905366),(153,124825391327875843876003871),(154,463918594066161671),(155,980480550526275350749570637851),(163,5172640921854877449831331848855574),(164,10551960982613777358867),(173,75263528333258758529654836),(174,631425893670459576589214711860),(188,1121502421094473780),(191,792366253381403565750231441430),(192,9335137989766461972532),(199,10920927381589449711621),(206,95118829191208),(209,90718635196456),(210,5192928283521803565767378060378284),(211,1035897740129394743),(216,1026915284114505769),(224,38386973855493774786355225),(227,10846928735012546469894),(228,1824013929413140486),(230,100617059360808),(231,96218475716648),(232,15385147569556373078084),(233,100616522227752),(234,127005875298344),(235,127004801294376),(239,77077913200374231879483552),(240,1035923583015108649),(246,30),(247,132506789158952),(251,9335137974922450968628),(253,37783101313559910500605981),(255,9076667382909312073768),(257,6789194543930004275240),(261,8560118009300832550952),(262,15237447501880391680031),(265,6789203543979815608381),(267,16980353230),(269,4686022490508392587311),(270,16711975012),(274,12483674284),(281,126034501461787381667758092),(284,515044717463179285298995593348),(286,3911115110478942609412),(301,16107044928),(302,38386973832963681686052886),(306,13825794191),(311,1261055727171215367),(312,631421964366411451708906930366),(316,29319845718411576177057817),(317,628937317583183912767461572660),(321,616566985904869154411413684248),(323,106115556941876),(324,136905372803112),(326,106114751766568),(328,72846340749789057327202344),(331,132503030849576),(332,106114751537192),(333,132504104607784),(336,8523265057949247488175),(338,128108608430120),(339,1139511322648936488),(344,8855301943827497320489),(358,106115287646248),(363,101717106917416),(368,9150449853405433364521),(370,8032601757908981983470255819898884),(371,8855486620552901754921),(372,9150666052579048063017),(374,1585335794821455903),(384,136902620348480),(389,77378373754336014173110312),(390,472950223541218124266982146088),(391,855785096552431766),(395,38387564200851427920896070),(399,136901614297140),(400,1022608294705032899583736995880),(401,479164098140114835557433659434000065962004),(404,8781695141206379520040),(407,1153060608935755995),(408,101715093651496),(409,38387453493360439627014169),(412,631425893449098647704700092468),(413,2292174755704676234238833057022001),(414,15238127580613328953409),(415,9335174032860353331240),(422,614085967448978313798688637076),(423,262474118556631218402674139167),(430,1585329197751590943),(436,6789194527429007564837),(438,1711436584052023325),(453,136347965382711),(455,28412155085388391460806675),(456,5172611206155225509463818109321268),(463,58337681405931762861875240),(467,12987016787981569875985),(469,1585335795895246925),(470,38388006967749042118574128),(481,3813581254192924811505372718707514312801435652),(486,314470925933374899175100301343),(490,311992928758686608703401328670),(491,274854727617041208801543684126),(492,140200686117036),(496,140200551833772),(503,1711436585126035507),(504,8228180198765087563912),(506,4686036004053637881904),(509,18777495616067495222860172621615841324),(527,106115691372716),(531,1585403414786572375),(533,76473819441645366543835308),(534,2576145827663911225812140891185174),(538,1148557009375518913),(540,990907380232396852),(543,76171181775497390843240489),(545,1026932878649892996),(550,14631420108),(555,124522790807472577557241878),(579,9798992004),(581,38387564200851428122222671),(583,38388006967746293205229647),(592,106115154288692),(601,8523224525002509697087),(632,626470506219255790949660500104),(639,628946386297930151885490462885),(659,51510140682738183577860895747749429270),(671,1540300897656692758),(673,32644797613767974040444964),(697,1139540462795194525),(699,1540282755446136851),(709,1585336894333083677),(739,15436906723),(745,13134644792563807584292),(748,139100570230836),(760,983009019209995691254937231378),(762,1771072098453726347272),(763,1771072099553237975048),(795,123160269340877),(799,38386973832963681350451225),(819,1720444885033271343),(820,1080994217999302828),(831,16711385116),(843,77078245480485829779923105),(848,2039904),(854,4990047229548098434626918186107015),(891,9335174032859749425204),(912,225),(935,53171412006152339592386521244270780445),(944,1153061708313116862),(970,1751936540138848260),(973,16913473660),(975,1751958533056086060),(977,1842008532686258180),(986,3350797),(987,15237582613718174720022),(993,3449113),(995,3514649),(996,3547417),(1000,614071458125209349542170599505),(1002,3383583),(1006,3547423),(1008,172881056634404904272801227465333502320657),(1011,3350821),(1014,172881056634404904272801227475779668123673),(1015,3350823),(1016,1445725305884565583),(1017,2031841),(1018,2398346971949840908308),(1027,1842030525603495980),(1029,14942340130748496445506),(1030,423386195674996755),(1035,141295700901952),(1042,14161658060),(1044,3547447),(1057,3547457),(1058,3252549),(1060,4686035998008136097852),(1063,153933305790469),(1073,2039832),(1076,16712073328),(1082,232759023920552554471440326663),(1095,3416421),(1102,3449191),(1103,3481959),(1110,9408884439712303341743),(1112,10330568524684251570193),(1116,3481969),(1128,1135012671898640540),(1147,28412966787176825497002004),(1148,2031712),(1150,626472622134718654160500687036),(1157,1441221704109383721),(1159,2251609936497299083896645445173292),(1165,314470925933356879279032705049),(1179,168797668150216573936684183444274720972806),(1182,1022594089789506730268404990039),(1184,8523251547150365376647),(1195,8276163990502839726534314276036674),(1201,1010265462141191375150966825026),(1205,14905446628856040898589),(1206,15237447501881062907935),(1208,13208377720165559361615),(1215,1126035161940942995),(1219,16644644960),(1224,14020097521898996146268),(1228,4686036004055584063548),(1233,3579060207449779937300),(1237,1441187617906696221),(1250,1010265461698437987236542169117),(1259,3579082729299630088217),(1266,1603420021110743107),(1292,3468379737509561810964),(1313,1720444885033271358),(1320,3579060201952221798408),(1322,12618009843414641926169),(1323,3383639),(1324,3383607),(1328,3416445),(1332,4612235513113774637133),(1337,13023973324872827199510),(1338,12655038443398636167190),(1342,3383679),(1351,12618036868861837647879),(1353,16711680064),(1354,1572928),(1356,153),(1357,16711352344),(1358,1540282755445891091),(1359,24),(1364,4686022494356415168604),(1367,3579091739247999860806),(1369,3514721),(1371,255944016192933683448195731963161951190520345867264022),(1376,14093884498192558989367),(1379,1445703312832929799),(1387,38387896287284599861264464),(1390,262470492037476332793191841836),(1415,3383655),(1416,1720444883154198590),(1419,38388006967750141026107440),(1424,38387896287284599256899625),(1436,2629929),(1442,3449175),(1452,3449129),(1453,1661854653530554404),(1461,4685936913318104653886),(1466,4686022487209388245054),(1467,38386973832971928358608918),(1470,3514711),(1471,2810167),(1477,3579091739246523301948),(1492,28412966863738020437475350),(1494,16711598134),(1497,14093884496544566927454),(1502,3579091739246523285552),(1504,2039894),(1506,1585329197751713809),(1508,1787965337157812228),(1511,633901471333153050184327233708),(1512,1080989268317282413),(1513,1261030437330010129),(1517,8377207150223629689048501349703702),(1520,1950094376940412945),(1521,117657945956485),(1523,1603340847884836900),(1525,1783483730447679532),(1531,14610298737421724516418),(1532,11437373174605322436639),(1536,3023201),(1537,4169450602750603296816),(1541,314470321470415540720478142508),(1553,178125984538633),(1562,2398355979149095649300),(1579,34155733495824480477560849),(1582,38388006895679900658098201),(1586,15385147566807594008612),(1598,8523224525002509566087),(1602,9076874545743393079471),(1605,4685968442362645954608),(1607,1612349146651205670),(1614,1116971876787560489),(1618,38387564200851427920691238),(1624,1135017067729657917),(1637,123314603042287727034376258),(1641,1441214007528095785),(1643,4686035998008270356542),(1647,4612235513111626752041),(1649,1724948480633724969),(1651,1261038134314082312),(1652,14020088508101261893661),(1653,2031702),(1655,9445881522749135503548),(1656,136347965202495),(1666,13134644792563942072388),(1674,277330608654923736974124138512),(1678,11252991316006586122306),(1680,178126320082948),(1693,1441220604597854239),(1712,4686022485558174400572),(1715,13577366650332836921392),(1717,8892402627796626940069),(1718,38387896201692564689477661),(1721,1585336894332993567),(1726,1117003217700716560),(1730,1117025213370474697),(1739,53171655395067583412431608611286155295),(1744,12617996332615759814681),(1760,31132238211059700178690070),(1766,86),(1769,13134644785966536564804),(1776,4612235516962065334301),(1792,14093884491596093440062),(1796,37782510954696409709248534),(1798,120960977502356),(1803,1585320400987488287),(1819,563003285842878486),(1826,3579082729299630284831),(1827,9076883578784056991945),(1831,2080894),(1837,67),(1858,1585320401323089951),(1875,1144046262788145329),(1879,8523251547150365376678),(1893,15237433991081979469849),(1898,4888650045273936086626141507813508),(1899,4612235510914549817373),(1900,1585336894333091871),(1910,5172638443557316751253578446143660),(1918,131957302001805),(1920,138003474841748),(1932,10330518992783858008070),(1949,124809335308436),(1951,193520556818509),(1954,136905304703000),(1980,32040297760945562395926534),(1991,15237433991081509568537),(1994,13577366650333441073200),(2002,119688342114800850189107244),(2007,38387453493357689371549721),(2015,10920927390935567114248),(2044,119687567144357779625852969),(2046,55617340012335922936791142),(2055,9408924972109151125670),(2061,1148522920622260288),(2072,11806335077677747380245),(2086,1603338098971279396),(2110,136345952182359),(2124,1855542427017584676),(2127,4169428084752130891798),(2129,1657386792527716400),(2157,1261055726500126740),(2232,15034032224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743073 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4aa097c00102f1 0x421c412b8002 0x4ee00081f68273 0x6209ec0010301) (w 0x413d40198002 0x52e0008338827f 0x17620a6c0010941 0x418f414f8002)) (q (w 0x54e00086f682a3 0xd20aac001050d 0x419840358002 0x566000815c82af) (w 0x56a0aec0010599 0x40d1415b8002 0x58600082d682bf 0x3aa0b2c0010339))) (q (q (w 0x418540eb8002 0x5be000839082d7 0xa420b9c001054d 0x408a41758002) (w 0x600081fe822b 0x7820bcc1550071 0x384243417b91a2 0x21c243417d821a)) (q (w 0x57c01841818106 0x44c0924183810e 0x4540c184870106 0x20e380809502c2) (w 0x16e41fb80ab024d 0x1edc53988390f7e 0x1e0433440ab8776 0x1404c80e70e82)))) (q (q (q (w 0xa340b2820281cf 0x57c039411382ba 0x5e208ac487010e 0x43408a415f8102) (w 0x5e60028a1a822b 0x34720abc1571221 0xa4c79f853f097a 0x9345398a750b72)) (q (w 0xeec12e80ab0456 0x289c4e6863f1f5e 0x340838e5b0b22 0x1afc10540ab9b9a) (w 0x41408a874100fa 0x452082c1ef0166 0x1b1c365807d0e6a 0x41414b826b0416))) (q (q (w 0x474187854503de 0x5840b980fb0a42 0x74c059811481f7 0x3ea0c3c161039a) (w 0x2ddc09884dd0abe 0xc3c4a783af0202 0x37340c38161139a 0x89438e810481f7)) (q (w 0x1434237851e820b 0x82c03e81110302 0x15140f78105052e 0xcf443f85b50abe) (w 0x273408e859101f6 0x14840c3816102e6 0x28bc51a89b91b9a 0x42207dc00d0156))))) (q (q (q (q (w 0x321403e86e108de 0x1c9c0f78bcf0416 0x7340b08095015e 0x21242a28005052e) (w 0x20406e803906c2 0x58404a8dcd0a42 0x27344dc8ed71266 0x1c9c386878d145e)) (q (w 0x2ac006811d01f6 0x2ae6e685910e8a 0x2a5407dc539009d 0x2a7c6e682fb005e) (w 0x14f414141058156 0x62e7a280350512 0xcfc54a86f901f5 0x373401780350f36))) (q (q (w 0x2ac082818b10d2 0x62e37c89ac81f7 0x4fc08486431da9 0x82c1d780551332) (w 0x3f40e68c850622 0xa5c1b08849135a 0x1d140c180dd0072 0x142c88081023a)) (q (w 0x42404a89ac8213 0x14e414480350316 0x4fe76b89248213 0x1c342c885390212) (w 0x21a46e68a9310c6 0x2ae08280fb0156 0x24ca07dc38b1b99 0xeec41c87bf02fe)))) (q (q (q (w 0x28d43db814f0382 0xbec08382e1139a 0x2fda082c11d0b22 0x42679f80530be2) (w 0x19bc2788c9d1915 0x36147808d6b08de 0x13fc2b98025089a 0x160404d87450cbe)) (q (w 0x21cc5f088ee82ff 0x111426a85230122 0x197435f8475089a 0x383428080251b0a) (w 0xf401981391e02 0x3cc2c8817f0362 0x179467880050b02 0x24604a809b00d6))) (q (q (w 0x1ae42368f010049 0x24607985810122 0x2e2c5de83b51ff1 0xd8405987ed048e) (w 0x13c4477417f8b22 0x2dd4226846f0fc2 0x1d04385871b1e02 0x5fc3a2865f09fe)) (q (w 0x278451385910172 0x1242b38aae8317 0x36145b58475088a 0xcc09c8e0d0a02) (w 0x16440c581b1007a 0x3c02024c0050bca 0x1ae439f418b88da 0x2ef20c5c18b0e82)))))) (q (q (q (q (q (w 0x164413f83750fda 0x5fc0c58048831b 0x278451385910172 0x3241b28fa48093) (w 0x1242af80c99716 0x289c0c685910172 0xed45f5404993c2 0x634024818b877e)) (q (w 0x24cc05c817f00d6 0x289c4f085910122 0x9cc6454049812a 0x158c1b28c0b17d6) (w 0x3242c885670fda 0x6340c5818d0b22 0x12404089330172 0x12651389e10b22))) (q (q (w 0x383432e8e47001d 0xf409c80251e76 0x184437f81b10856 0x25404d806b0b02) (w 0xd34226400f800a 0x9437286e71c8e 0x1604007865f0ae6 0x35b2007c6ff0136)) (q (w 0x2c44084403d8e2a 0x1fc453e87c31566 0x242c41c883d1082 0x1644406803d17d6) (w 0x2e40c6818b031a 0xf651389e10b22 0x1484024800f1441 0xf44998081023a)))) (q (q (q (w 0x28d44dc85451b9a 0x28bc6e6811d0a42 0x37340068105139a 0x3c642e8400f8156) (w 0x2f2429180710daa 0x2a742dc84bb030a 0x2b740358beb04de 0x1f244478b451566)) (q (w 0x15841b083670e52 0x239c46f88e111ca 0x29a45218cd71ac2 0x33c43868cdf0b22) (w 0x26e404a8a2713c2 0x3b5c499808118ba 0x1438685911436 0x12467186668093))) (q (q (w 0x344e68dcd0b22 0x6c2007c00f0156 0x218c0074049815e 0x373417d804e8123) (w 0x2bc5f181b0809f 0x1d1405080af81fa 0x1be404a811d0a42 0x27a050c00502a2)) (q (w 0x1c2c0d88d6106c2 0x37c37880f1075e 0x21c0c085150a36 0x26b404a86f90142) (w 0xbc2e385910ef2 0x13c4fc89f5000a 0x2ac6e680910a72 0x13e54a800f005e))))) (q (q (q (q (w 0x4fa043cc5d1359 0x3ba04fc70d0b22 0x54404f8081015e 0x14e404380950df2) (w 0x14843a28091023a 0x13c00780ab1b9a 0x3e0078a93000a 0x253c1d781010261)) (q (w 0x4f409d855f082a 0x16451a80990f02 0x2444517838b1372 0x13e6e6800f1532) (w 0x1ec1a28381121d 0x38245348cd71552 0x1c342c88569002a 0xd141c083d680f7))) (q (q (w 0x21245548cd70202 0x534499856900f6 0x27845138a1b1372 0x13c38680fb001a) (w 0x373400783eb0b22 0x3e0078051000a 0x41c31f842d1f5d 0xeec0078dcd0b22)) (q (w 0x1ee4e68a9f009f 0x71c4708b45151d 0x9a043cca51c02 0x202c2af80ff048e) (w 0x20e443f858b0b6a 0xdc49e848b09c6 0x9e0b981610b22 0x9a44fb8d7d0175)))) (q (q (q (w 0x157c26e80ff04be 0x16d42dc817711de 0xc84757887f178a 0x289c49980271442) (w 0x3cc0c3817313c2 0x584006811d146a 0x3c34d87910b22 0x27340bc80950e8a)) (q (w 0x9e6e6807b1372 0x28d4079803d1265 0x1e444e68027001a 0x37343a2800f0d36) (w 0x3a429d8442804f 0x1bbc2af88ef01da 0x84c4c88bc501d6 0x24cc5308ab306c2))) (q (q (w 0x3b5c46f88e51332 0x19144e68ac10776 0x1644488817902ae 0x273201bc0050e1a) (w 0x3c6e6803718ba 0x12cc5104037804e 0xe41b0804d1332 0x24cc06e8081039a)) (q (w 0x26e476b809502c2 0xdc0bc8645139a 0x1c340078dcd0b22 0x137c58b4037804e) (w 0x337c1fa8add0cee 0x27341458a69019a 0x191459089e1144e 0x37342c8803702f2))))))) (q (q (q (q (q (q (w 0x9e013870d001e 0x9c54f804f1525 0xf6002821c806f 0x21c3ee825102d9) (w 0x38040f687ef11ce 0xebc07c89c5194a 0x24f4188831510fe 0x249404a86f9030e)) (q (w 0x108429c89ad13e2 0xd401e8065062e 0x2a7c3cd80e30b22 0x37340078027006e) (w 0x322c1d7815a809f 0x26b405089ef0ce2 0x13c29c89bf0516 0x148401b8a9f023a))) (q (q (w 0xbc0078dcd0b22 0xd9c19d4037804e 0x13424783ad13e2 0x27bc322859113a6) (w 0x14e44df8a69019a 0xbc2c8803d0c8a 0x3c01380370e1a 0x14e417340279b9a)) (q (w 0x323c1b4904c806f 0x2b45d988e1113a 0x31c44686710b22 0xac6118120809f) (w 0x23bc4228299009e 0x157c2b38bc517ee 0xccc3df887f00fa 0x19c424580c713ee)))) (q (q (q (w 0x278404c81150b22 0x24cc0838015144e 0x39a015c15d029e 0xccc242871d0abe) (w 0x44c3378ea7003a 0xa9403e83290416 0x27dc0eb815d0e8a 0x45434d802b1442)) (q (w 0x2882015c15d0132 0x253c7578101008e 0x5cc06a841f01a2 0xac4dc8095030e) (w 0x37344888179146a 0x9c0ae8a99001e 0x19c13481028057 0x157c222820302d6))) (q (q (w 0xa6403b8119036a 0x23ac1e68ed9062e 0x43429c894313da 0x1e6c04c877d022a) (w 0x1484063887f178a 0xbec0ae8a990b22 0x1840028a9f020e 0x5cc0944047805e)) (q (w 0x30429c89ad030e 0x5743cd80990efa 0x37340158047000a 0xae013800f0d36) (w 0x137403c851d08e9 0x21fc5e285b911de 0xc5c49e82e9088a 0x1434d85910bca))))) (q (q (q (q (w 0x40c20287d0808f 0x253c43f855f1ae6 0x15402d8bdb0262 0x31f40ee83af01f2) (w 0x16404a85911282 0x11c4fb404f81ae 0x86411a804f1442 0x354070817d0362)) (q (w 0x16451a809901ae 0x5e407d89b9012a 0xac013800f1b9a 0xdc0a94047800a) (w 0x1e6c04c877d0182 0xac023802f00ae 0x14013800f0d36 0x5346f089328057))) (q (q (w 0x3ec0bc86451372 0x9c0078dcd0b22 0x4a023c02b0e1a 0x233427389570456) (w 0x86c0638ad7075a 0x1644497892d009a 0x4e3228e5b0e1a 0x14e44f780c72131)) (q (w 0x3784009812f030a 0x1c342c8803d0c8a 0xfac54f8107005e 0x4c48d81a68027) (w 0x2eb2009ca9f005e 0x19146f0867f029a 0x4c3868591007a 0x3c6e6802b008e)))) (q (q (q (w 0x1a84507400f804e 0x4e3f9800f801e 0x9e00280490061 0xae7df8b391355) (w 0x3e00785370025 0x37c188817b02f9 0x1be40a88095005e 0x1e7c3ef808a8027)) (q (w 0xf600081148063 0x25b447b88392061 0x11e1dc859304f2 0x1efc1c7884f01b5) (w 0x164c023896d11ee 0x4d44a78047820e 0x396c00689b919d6 0x2fe2024c9f7130e))) (q (q (w 0x164c0e28a8f16fe 0x32c4bf404d808e 0xf8c00b404f890e 0x5e37e8161012a) (w 0x13e37e8181009d 0xf840b2830d0139 0x74c18a831100aa 0x2540c180dd009e)) (q (w 0x13e00b86fd02c2 0x17942e38049146e 0x126002800f07d6 0x339a02bc445201d) (w 0x11c4b687bf10ea 0x3b2c22b40478b26 0x295c55b4061820e 0x21fc42188290f92)))))) (q (q (q (q (q (w 0x24da033c1071116 0xdd43fa8077958e 0x137c403833b0e9e 0xec403385b9138a) (w 0x41c00a8061076e 0x1dc01f40618ace 0x1842d7858f0e9e 0x5608380150ace)) (q (w 0x21fc03383b71d95 0x11c4a7403f8b6a 0x26e4675800d00c3 0x1844dc40679cb6) (w 0x19c47c40779cb6 0x21418680ea80cf 0xc3203cc161021e 0x12c014848700aa))) (q (q (w 0x2f8c014c161012a 0xf840b280790106 0x28840ea8ffd1d5e 0x19c04a8161146e) (w 0x12600783eb0092 0x12e0248a9b0a7a 0x27ac5e080471285 0x12c72d89ad0a6e)) (q (w 0x393a025c0490a72 0xfac0278055801e 0x12c024802f0b8e 0x3c51b4049800a) (w 0x25c40228be68097 0x149a022c6451a0a 0x19e674873307de 0x5ac03e817507b1)))) (q (q (q (w 0xa6c0f7816f022a 0x27344fb815d0eea 0x1e6025804904b6 0x28d40a5851b01b1) (w 0x1244e6815d0096 0x2c3c022407b800a 0x220443f8a21111e 0x23bc10583a7054a)) (q (w 0x894066839f039e 0x44088801d07b2 0x22404b811502ca 0x57c0aa8063129e) (w 0x27340ae8a270096 0x1ec3228049001a 0x1450d869b13ee 0x9f40018120803b))) (q (q (w 0x222c60187950f92 0x258c665804101a2 0x1f7c3f3811500e6 0x614045803106c2) (w 0xdb46748733005a 0x15a453081d118ca 0x109a001c645019a 0xc440402d8ad2)) (q (w 0x1ec00e8933005a 0x5742988a01020e 0x344e689b913ee 0x1e434d8a271436) (w 0x760028e5b0092 0x18c37481650349 0xb60ae815f02aa 0xa200ec01d11f1))))) (q (q (q (q (w 0x3abc18a901b02ca 0x60c37e804903aa 0xf2014c161012a 0xa42e3804f0236) (w 0x12c00e81610dfa 0xa629c801d800a 0x27ea018c049137e 0x56201ec00f0052)) (q (w 0x1bcc01a80d90a36 0x1060028031003a 0xd40af80970059 0x7401887730de6) (w 0xc4028801c805b 0x1401489ec8093 0x220474289428097 0x249408385690006))) (q (q (w 0x27ac4f489f113f2 0xa454c89ad1202 0x7401a85331cb6 0x12c01e802d0082) (w 0x31424340038092 0x46c00080e50216 0xc404a80170152 0xf4001801d0de6)) (q (w 0x182000c01d0a6e 0x2a7c6e685391cb6 0xabc01181de8007 0x49c477806902e2) (w 0x55404081071162 0x15c51040178002 0x4cc6d0801d836a 0x5c3df8a571f1e)))) (q (q (q (w 0x429c907d129e 0x253c0de807e802f 0x36421a855f1442 0x8e00089cd146a) (w 0xa600286111dd9 0x28845f381331119 0x89c32881890052 0x140008a1b0e4e)) (q (w 0x12ec6e984ea8053 0x14942d986d51a42 0x223c5be8ab31b42 0xa41728821104e) (w 0x2a7c0838a270b26 0x286c43388ef055e 0x15a44a780050002 0x17c43d1884d0046))) (q (q (w 0x9bc427812301a6 0x5c49981071162 0x2a7c02a8539139a 0x7452a40178002) (w 0x295c2c9820d0266 0x5c3df894f0002 0x2a7c6e68e5b0006 0x14e44dc80550a72)) (q (w 0x26dc023894c8007 0x2a7c6e6800304b6 0x28d2001d1711cb6 0x28c200bc5390086) (w 0x5e00b8a2f0036 0x59c70b84bf1a29 0x295c2b287dd10fe 0x38dc29289d710e6)))))))) (q (q (q (q (q (q (w 0x30c6e685930202 0x436c42780db0a0a 0x289c00b826f17a6 0x40402a853913c2) (w 0x760008a9f1b9a 0xbb479f84bb00bd 0x222c52a8d3b1c2e 0x1f1c3e48a571082)) (q (w 0x37342c9801d0f7e 0x27845138017153e 0x5144a780550a72 0x164c704401d8a72) (w 0xde44a780238202 0x14e400e89330ad2 0x15400b8a9f1b9a 0x9c5f18124802f))) (q (q (w 0x1bf404a801d8102 0x5c00140298002 0x9c2988be2802f 0x164054811b0302) (w 0x404a8539139a 0x9c00b9170804f 0x15454f811d0006 0x274c02689428007)) (q (w 0x2a7c18089ad1b9a 0xc4fb806513d6 0x254379801c802f 0x250a00ec00102a2) (w 0x249465885690046 0x5c00d89f9003a 0x1441808dcd0a42 0x47400189eb13ee)))) (q (q (q (w 0x14d4001c055153e 0x5c0518002802f 0x5e03b8dcc8007 0x5a00ec3fb1805) (w 0xfa00bca9f0a72 0x51c4928587002a 0x373408389f901c6 0xbc4f789f113da)) (q (w 0x7200ac0050002 0x1742a180090312 0xec400a8bd11c6e 0x27bc84f8dc1076e) (w 0x27b44f889f7005e 0x396c145869b002e 0x3734083800300aa 0x260028001153e))) (q (q (w 0x30d200eca111376 0x2544058810101a2 0x5440148013075e 0xfac51a801d012a) (w 0x3734290811d0516 0x454f800300aa 0x5e00b9170803b 0x5a41ae8f3f026d)) (q (w 0x1f543e18ab30be2 0x20e441e884101a6 0x164c14583f7186a 0x2942011c0010202) (w 0x40401585f7069e 0x137c0e440278002 0x1fd44d18a1912d6 0x1ab408b402b81a2))))) (q (q (q (q (w 0xfdc0da83af0632 0x1114421889f0bda 0x7c23a887310de 0x142c28980210a4a) (w 0xba408f897f0a02 0x1a6c2f285c30b8e 0x1c64290811d0516 0x400d86fd012a)) (q (w 0x153c029402d800a 0x2acc0b48e8506ba 0x8c41c88410faa 0x164c001828b07ee) (w 0x2da011c0010202 0xc6410f82650562 0x121424484f50286 0x19a40058be30066))) (q (q (w 0x3bf412081630362 0x26c2c0802500d6 0x1400080950102 0x29c02d83188017) (w 0x11ac11c88ad04ca 0x383409c846d08be 0x1bf404a844d104a 0x23f41208224804b)) (q (w 0x504059835f00d6 0xd34138850d0d22 0x85c01284890c6e 0x2c0bb801b012a) (w 0xac2012c7190dfa 0x2f8c049831903b6 0x13641f88239016a 0x121434784ef04e2)))) (q (q (q (w 0x40bb86fd012a 0xc401580248063 0x24cc013806900da 0x8c1d783bd0016) (w 0x315c477802d1442 0xa2c1f585930202 0x1bf438c8521023a 0x278450d8a27141e)) (q (w 0x373400e80170036 0xc54f80550d36 0x1aa005c0050002 0x1f1c0c28841011a) (w 0x414581270bea 0x6c005894e8047 0x2e02a801d002e 0x27e400a801b1359))) (q (q (w 0x2c4e989eb13ee 0x2e02a8a9f0006 0x20e406d87d50291 0xc14583f7186a) (w 0x46e681010b26 0x6240478232802b 0x2b743da80cf1076 0x137c2718ccb1b2e)) (q (w 0x432281fb0516 0x359c6008e168037 0x541de83b30036 0x315c011806d00e2) (w 0x25414585930202 0x19146e680cd03f6 0xf0a00ac0010006 0x9bc6b383ab008a)))))) (q (q (q (q (q (w 0x1f0c45c8ab3031e 0x295c587888f16b2 0x20ec41e883f1082 0x19146e680cd1072) (w 0x3e5200dc0010006 0x61412b824f16b6 0xd141bb806b07aa 0x6c66983f706c2)) (q (w 0x7ec4998081002a 0x289c50d89e10c8a 0xbec001800b0516 0x3c0008a9f012a) (w 0x27941914015800a 0x210444787c31566 0xfdc068883b107a 0x10fc00983af0162))) (q (q (w 0x148400a81510052 0xa2c1f5869b1b9a 0x1c9c02a8a9f023a 0x5c04a80030016) (w 0x24a2009c0050002 0x544504802900ea 0x27645078531005e 0xfac00b8013140e)) (q (w 0x2c02a8a9f023a 0x4e00280010006 0x4c4f580091359 0x2540a880388013) (w 0x20466983610012 0x27dc6e6803b0036 0x27b44f889d313d6 0xa2c34d800b0026)))) (q (q (q (w 0x454f811d0006 0x302004c721000a 0x136c34b876107fe 0x8405b80bd09b2) (w 0x4ac00388ef003e 0x3bf4120823b0abe 0x36438c8cef01ee 0x28d419780990032)) (q (w 0x28dc50789f7102e 0x1a6c6e689cd1372 0x1400680090006 0x5f2003c00f0002) (w 0x28d404c8e4f0236 0x1c04a89cd00b2 0x174a003c00f0012 0x223c45c90a3047a))) (q (q (w 0x21ac43781e903ce 0xafc28285771752 0x9bc427812301b6 0x41c0018645024e) (w 0xd747bc400b8002 0x4cc4458a550376 0x1efc3e48a57041a 0x164c00880cd0016)) (q (w 0x253c00080030c8a 0x26e450d8a271cb6 0x3782005c005001a 0x15a42c98e450da2) (w 0x332c0f58d668023 0x22143d18c651172 0x48c03780d31102 0x15a4093826f109e))))) (q (q (q (w 0x4e0008645019a 0x1efc5308a5900cd 0x15a400880130f82 0x26e432281070016) (w 0x37345078a271436 0x3400480031cb6 0x2e002800f000e 0x29409682a11441)) (q (w 0x24cc05f81810ad2 0x1640a680a90236 0x273451b8a0f1436 0xc003800b012a) (w 0x14d400780050012 0x2454a400793ee 0x1a6c01b80f48013 0x1c004802f0006))) (w 0x2a8001000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h36 h44 h52 h58 h59 h64 h79 h106 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1030,(R Z4130 u60 60),Z1030,Z1030⟩,Z1639,Z2644⟩,⟨⟨Z179,Z3759,Z179,Z179⟩,Z1195,(R u37 Z1882 37),Z2832⟩,⟨⟨Z519,(R Z3928 u36 36),Z519,Z519⟩,(R (R Z1364 u28 28) u59 59),Z2064,(R u121 Z3041 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4025,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1520,(R u106 Z2374 106),Z3305⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1068 85),(R Z4151 u60 60),(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u37 (R u1 Z1672 1) 37),Z2687⟩,⟨⟨Z300,Z3791,Z300,Z300⟩,Z1220,(R u37 Z1911 37),Z2869⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3946,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1425,Z2170,(R u121 Z3144 121)⟩,⟨⟨Z922,Z4044,Z922,Z922⟩,Z1545,Z2401,Z3325⟩⟩,⟨⟨⟨Z88,Z3618,Z88,Z88⟩,(R u85 Z1109 85),(R u106 Z1758 106),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z408 1),Z3835,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1265 121),(R u37 Z1969 37),Z2901⟩,⟨⟨(R (R Z666 u69 69) u79 79),(R Z3968 u79 79),(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1445,(R u108 Z2268 108),(R Z3209 u122 122)⟩,⟨⟨Z953,Z4069,Z953,Z953⟩,Z1563,Z2488,Z3433⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),Z1848,Z2795⟩,⟨⟨(R Z484 u42 42),Z3883,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1316,Z2020,(R u121 Z2937 121)⟩,⟨⟨Z721,(R Z3994 u36 36),Z721,Z721⟩,Z1500,Z2332,Z3261⟩,⟨⟨Z985,(R Z4097 u60 60),Z985,Z985⟩,Z1592,(R Z2592 u122 122),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1039,Z4134,Z1039,Z1039⟩,Z1644,Z2675⟩,⟨⟨Z186,Z3763,Z186,Z186⟩,Z1199,(R u101 Z1891 101),Z2840⟩,⟨⟨Z528,Z3933,Z528,Z528⟩,Z1372,(R u121 (R u106 Z2093 106) 121),(R Z3100 u122 122)⟩,⟨⟨Z896,Z4029,Z896,Z896⟩,Z1530,Z2383,Z3309⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1077 21),(R Z4157 u60 60),(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 (R u65 Z1698 65) 101),Z2691⟩,⟨⟨Z353,Z3817,Z353,Z353⟩,Z1224,(R u101 Z1934 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z3952,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1429,(R (R Z2195 u44 44) u59 59),Z3178⟩,⟨⟨Z927,Z4050,Z927,Z927⟩,Z1550,(R Z2431 u79 79),Z3333⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1130 21),Z1783,Z2766⟩,⟨⟨(R u65 Z441 65),Z3866,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1277 121),(R u101 Z1985 101),Z2909⟩,⟨⟨Z678,(R Z3973 u79 79),Z678,Z678⟩,(R u21 Z1455 21),(R u37 Z2278 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z959,Z4074,Z959,Z959⟩,Z1570,Z2541,Z3439⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,(R u85 Z1169 85),Z1854,Z2802⟩,⟨⟨(R u106 Z498 106),Z3900,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1325,(R Z2033 u36 36),(R u121 Z2941 121)⟩,⟨⟨(R Z747 u16 16),Z4008,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1506,Z2345,Z3292⟩,⟨⟨Z995,(R Z4104 u36 36),Z995,Z995⟩,(R Z1605 u79 79),(R (R Z2615 u52 52) u59 59),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3551,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1046 21),Z4139,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1651,Z2679⟩,⟨⟨Z284,Z3778,Z284,Z284⟩,Z1203,(R u101 Z1896 101),Z2850⟩,⟨⟨Z546,(R Z3937 u60 60),Z546,Z546⟩,Z1389,(R u108 (R u106 Z2144 106) 108),(R u57 Z3112 57)⟩,⟨⟨Z900,Z4033,Z900,Z900⟩,Z1537,Z2388,Z3315⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3609,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1085 21),Z4163,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R (R Z1734 u36 36) u42 42),Z2699⟩,⟨⟨Z396,Z3825,Z396,Z396⟩,Z1230,(R u101 Z1939 101),Z2888⟩,⟨⟨Z618,Z3957,Z618,Z618⟩,Z1434,(R u108 (R u106 Z2251 106) 108),(R Z3183 u58 58)⟩,⟨⟨Z932,Z4057,Z932,Z932⟩,Z1554,(R (R Z2456 u44 44) u64 64),Z3351⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1141 21),Z1798,Z2771⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,Z1294,(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨⟨Z691,(R Z3979 u79 79),Z691,Z691⟩,(R u85 Z1478 85),(R u37 Z2296 37),(R Z3237 u59 59)⟩,⟨⟨Z969,Z4078,Z969,Z969⟩,Z1574,(R Z2566 u58 58),Z3456⟩⟩,⟨⟨⟨Z155,Z3722,Z155,Z155⟩,Z1182,(R u108 Z1862 108),Z2811⟩,⟨⟨(R u106 Z503 106),Z3918,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1336 u122 122),Z2047,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z817,Z4016,Z817,Z817⟩,Z1512,(R u106 Z2362 106),Z3296⟩,⟨⟨(R (R Z1013 u28 28) u52 52),(R Z4108 u36 36),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,(R (R Z1628 u28 28) u64 64),Z2626,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1060 85),Z4144,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1656,Z2683⟩,⟨⟨Z293,Z3784,Z293,Z293⟩,Z1216,(R u37 Z1906 37),Z2858⟩,⟨⟨(R Z561 u79 79),Z3942,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1393,(R u108 (R u106 Z2154 106) 108),(R u121 Z3132 121)⟩,⟨⟨Z906,(R Z4038 u36 36),Z906,Z906⟩,Z1541,Z2392,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1105 85),Z4167,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u106 Z1753 106),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z403,Z3829,Z403,Z403⟩,(R u57 Z1242 57),Z1958,Z2896⟩,⟨⟨(R Z639 u5 5),(R Z3963 u79 79),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1440,(R u108 (R u106 Z2263 106) 108),Z3204⟩,⟨⟨Z943,(R Z4062 u60 60),Z943,Z943⟩,Z1559,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3395⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1145 21),Z1811,Z2791⟩,⟨⟨Z470,Z3879,Z470,Z470⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z1999 101),(R u57 Z2928 57)⟩,⟨⟨Z714,Z3986,Z714,Z714⟩,(R u85 Z1488 85),(R u101 Z2311 101),Z3252⟩,⟨⟨Z979,Z4085,Z979,Z979⟩,Z1583,Z2586,Z3463⟩⟩,⟨⟨⟨Z174,Z3746,Z174,Z174⟩,Z1190,(R u37 Z1874 37),Z2815⟩,⟨⟨Z512,Z3923,Z512,Z512⟩,(R Z1340 u122 122),Z2054,(R u121 Z3029 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4020,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1516,(R u106 Z2368 106),Z3301⟩,⟨⟨Z1020,(R Z4112 u36 36),Z1020,Z1020⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2639,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1036,Z4131,Z1036,Z1036⟩,Z1641,Z2645⟩,⟨⟨Z180,Z3760,Z180,Z180⟩,Z1196,(R u37 (R Z1888 u5 5) 37),Z2837⟩,⟨⟨Z520,Z3930,Z520,Z520⟩,(R (R Z1365 u28 28) u59 59),(R u57 Z2076 57),(R u108 Z3095 108)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4026,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1524,Z2375,Z3306⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1069 85),Z4153,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 (R u1 Z1677 1) 37),Z2688⟩,⟨⟨(R Z323 u5 5),Z3792,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1221,(R u37 Z1913 37),Z2875⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z3948,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1426,(R (R Z2191 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨Z923,Z4046,Z923,Z923⟩,Z1546,Z2411,Z3327⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1111 85),Z1761,Z2753⟩,⟨⟨(R u1 Z411 1),Z3841,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),(R u37 Z1970 37),Z2906⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R (R Z3969 u36 36) u79 79),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1446,(R u108 Z2269 108),(R Z3210 u122 122)⟩,⟨⟨Z954,Z4070,Z954,Z954⟩,Z1565,(R u57 Z2490 57),Z3434⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),(R u108 Z1849 108),Z2796⟩,⟨⟨Z491,Z3884,Z491,Z491⟩,Z1317,Z2025,(R u121 Z2938 121)⟩,⟨⟨Z722,Z4000,Z722,Z722⟩,Z1501,Z2333,Z3262⟩,⟨⟨Z988,(R Z4098 u60 60),Z988,Z988⟩,Z1597,(R Z2593 u122 122),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1040,Z4135,Z1040,Z1040⟩,Z1646,Z2676⟩,⟨⟨Z188,Z3764,Z188,Z188⟩,Z1200,(R u101 Z1892 101),Z2841⟩,⟨⟨Z531,Z3934,Z531,Z531⟩,Z1375,(R u121 (R u106 Z2096 106) 121),Z3105⟩,⟨⟨Z897,Z4030,Z897,Z897⟩,Z1532,Z2385,Z3311⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1078 21),Z4158,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 (R u65 Z1703 65) 101),Z2692⟩,⟨⟨Z372,Z3820,Z372,Z372⟩,Z1225,(R u101 Z1936 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u108 Z595 108),Z3953,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1430,(R u108 Z2201 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z928,Z4052,Z928,Z928⟩,Z1551,(R Z2433 u79 79),Z3337⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3639,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1131 21),Z1785,Z2767⟩,⟨⟨(R u65 Z443 65),Z3868,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1282,(R u101 Z1986 101),Z2910⟩,⟨⟨Z688,(R Z3974 u79 79),Z688,Z688⟩,(R u21 Z1461 21),(R u37 Z2281 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z962,Z4075,Z962,Z962⟩,Z1571,(R (R Z2562 u52 52) u58 58),Z3443⟩⟩,⟨⟨⟨Z146,Z3718,Z146,Z146⟩,(R u85 Z1170 85),(R u108 Z1855 108),Z2803⟩,⟨⟨Z499,(R Z3906 u36 36),Z499,Z499⟩,Z1326,(R Z2034 u36 36),(R u121 Z2942 121)⟩,⟨⟨(R Z748 u16 16),(R Z4011 u60 60),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1507,(R Z2350 u42 42),Z3293⟩,⟨⟨Z1001,(R Z4105 u36 36),Z1001,Z1001⟩,Z1606,(R (R Z2616 u52 52) u59 59),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1048 21),Z4140,(R u21 Z1048 21),(R u21 Z1048 21)⟩,Z1653,Z2680⟩,⟨⟨Z285,Z3780,Z285,Z285⟩,Z1205,(R u101 Z1898 101),Z2851⟩,⟨⟨Z554,Z3938,Z554,Z554⟩,Z1390,(R u108 (R u106 Z2145 106) 108),(R u57 Z3117 57)⟩,⟨⟨Z901,Z4034,Z901,Z901⟩,Z1538,Z2389,Z3316⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,Z4164,Z1102,Z1102⟩,(R u106 Z1749 106),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z400,Z3826,Z400,Z400⟩,Z1232,(R u101 Z1940 101),Z2889⟩,⟨⟨Z619,(R Z3958 u60 60),Z619,Z619⟩,Z1435,(R u108 (R u106 Z2252 106) 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z934,Z4058,Z934,Z934⟩,Z1556,(R (R Z2457 u16 16) u44 44),Z3352⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),Z1801,Z2777⟩,⟨⟨Z460,Z3876,Z460,Z460⟩,Z1296,(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨⟨(R Z694 u16 16),(R Z3980 u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u85 Z1481 85),Z2299,Z3245⟩,⟨⟨Z970,(R Z4079 u36 36),Z970,Z970⟩,Z1577,(R (R Z2567 u52 52) u58 58),Z3458⟩⟩,⟨⟨⟨Z158,Z3724,Z158,Z158⟩,Z1187,(R u108 Z1864 108),Z2812⟩,⟨⟨(R u106 Z504 106),(R Z3919 u79 79),(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1337 u122 122),Z2049,(R u121 Z3026 121)⟩,⟨⟨Z819,Z4017,Z819,Z819⟩,Z1513,Z2365,Z3297⟩,⟨⟨(R (R Z1014 u28 28) u52 52),(R Z4109 u36 36),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2627,Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3569,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1062 85),(R Z4145 u60 60),(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1657,Z2684⟩,⟨⟨(R Z296 u69 69),Z3786,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1217,(R u37 Z1907 37),Z2859⟩,⟨⟨(R Z563 u79 79),Z3943,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1421,(R u108 (R u106 Z2156 106) 108),(R u121 Z3137 121)⟩,⟨⟨Z908,Z4040,Z908,Z908⟩,Z1542,Z2394,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),Z1754,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z404,Z3830,Z404,Z404⟩,(R u57 Z1245 57),(R u37 Z1959 37),Z2897⟩,⟨⟨(R Z643 u5 5),(R Z3964 u79 79),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1441,(R u108 (R u106 Z2264 106) 108),(R Z3205 u122 122)⟩,⟨⟨Z944,Z4063,Z944,Z944⟩,Z1560,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3399⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3665,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1154,Z1813,Z2792⟩,⟨⟨Z471,Z3880,Z471,Z471⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2000 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z718,Z3988,Z718,Z718⟩,(R u85 Z1490 85),(R u101 Z2317 101),Z3258⟩,⟨⟨Z980,Z4087,Z980,Z980⟩,Z1584,(R Z2588 u122 122),Z3465⟩⟩,⟨⟨⟨Z175,Z3747,Z175,Z175⟩,Z1191,(R u37 Z1875 37),Z2823⟩,⟨⟨Z515,Z3924,Z515,Z515⟩,Z1341,Z2056,(R u121 Z3036 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4021,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1517,Z2371,Z3302⟩,⟨⟨Z1022,(R Z4113 u36 36),Z1022,Z1022⟩,Z1635,Z2641,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1037,Z4132,Z1037,Z1037⟩,Z1642,Z2646⟩,⟨⟨Z181,Z3761,Z181,Z181⟩,Z1197,(R u101 Z1889 101),Z2838⟩,⟨⟨Z521,Z3931,Z521,Z521⟩,(R (R Z1366 u28 28) u59 59),(R u57 Z2080 57),(R u108 Z3097 108)⟩,⟨⟨Z883,Z4027,Z883,Z883⟩,Z1527,Z2379,Z3307⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3577,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4154,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u37 (R u1 Z1678 1) 37),Z2689⟩,⟨⟨Z336,Z3810,Z336,Z336⟩,Z1222,(R u101 Z1932 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z3949 u36 36),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1427,(R (R Z2193 u44 44) u59 59),Z3155⟩,⟨⟨Z924,(R Z4047 u60 60),Z924,Z924⟩,Z1547,Z2416,Z3328⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),Z1765,Z2764⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R u37 Z1971 37),Z2907⟩,⟨⟨Z671,(R Z3971 u79 79),Z671,Z671⟩,(R u21 Z1449 21),(R u108 Z2274 108),Z3211⟩,⟨⟨Z956,Z4072,Z956,Z956⟩,Z1566,(R u121 Z2516 121),Z3436⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1167 85),(R u108 Z1852 108),Z2797⟩,⟨⟨(R u106 Z492 106),Z3885,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1319,Z2026,(R u121 Z2939 121)⟩,⟨⟨Z723,Z4002,Z723,Z723⟩,Z1503,Z2343,Z3263⟩,⟨⟨Z989,Z4099,Z989,Z989⟩,(R Z1600 u79 79),Z2594,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,Z4137,Z1041,Z1041⟩,Z1649,Z2677⟩,⟨⟨Z189,Z3775,Z189,Z189⟩,Z1201,(R u101 Z1894 101),Z2842⟩,⟨⟨Z532,Z3935,Z532,Z532⟩,Z1384,(R u121 (R u106 Z2100 106) 121),(R u57 Z3106 57)⟩,⟨⟨Z898,(R Z4031 u60 60),Z898,Z898⟩,Z1533,Z2386,Z3313⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1080 21),Z4160,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 (R u65 Z1704 65) 101),Z2695⟩,⟨⟨(R Z379 u16 16),Z3823,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1226,(R u101 Z1937 101),Z2886⟩,⟨⟨(R u108 Z598 108),Z3954,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1431,(R u108 Z2205 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z929,(R Z4053 u36 36),Z929,Z929⟩,Z1552,Z2435,Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1133 21),(R Z1788 u36 36),Z2768⟩,⟨⟨(R u65 Z447 65),Z3873,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R u101 Z1987 101),Z2911⟩,⟨⟨Z689,(R Z3977 u79 79),Z689,Z689⟩,(R u21 Z1467 21),(R u37 Z2284 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z967,(R Z4076 u60 60),Z967,Z967⟩,Z1572,(R (R Z2563 u52 52) u58 58),Z3446⟩⟩,⟨⟨⟨Z149,Z3719,Z149,Z149⟩,(R u85 Z1171 85),(R u108 Z1858 108),Z2804⟩,⟨⟨(R u106 Z501 106),Z3914,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1328,Z2043,(R u121 Z2943 121)⟩,⟨⟨(R Z749 u16 16),(R Z4012 u60 60),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1510,(R Z2354 u42 42),Z3294⟩,⟨⟨(R Z1010 u28 28),(R Z4106 u36 36),(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1608,(R (R Z2618 u52 52) u59 59),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1052 21),Z4141,(R u21 Z1052 21),(R u21 Z1052 21)⟩,Z1654,Z2681⟩,⟨⟨Z287,Z3782,Z287,Z287⟩,Z1213,(R u101 (R Z1904 u69 69) 101),Z2855⟩,⟨⟨Z558,Z3939,Z558,Z558⟩,Z1391,(R u108 (R u106 Z2147 106) 108),(R u57 Z3118 57)⟩,⟨⟨Z903,Z4035,Z903,Z903⟩,Z1539,Z2390,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3611,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1103 85),(R Z4165 u60 60),(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1750,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z401,Z3827,Z401,Z401⟩,Z1235,(R u101 Z1941 101),Z2893⟩,⟨⟨Z621,Z3960,Z621,Z621⟩,Z1436,(R u108 (R u106 Z2260 106) 108),Z3199⟩,⟨⟨Z936,Z4060,Z936,Z936⟩,Z1557,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3380⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1143 21),Z1808,Z2778⟩,⟨⟨Z462,Z3877,Z462,Z462⟩,Z1305,(R u101 Z1997 101),(R u57 Z2926 57)⟩,⟨⟨(R Z697 u16 16),Z3982,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u85 Z1482 85),(R u101 Z2304 101),Z3246⟩,⟨⟨Z971,(R Z4080 u36 36),Z971,Z971⟩,Z1579,Z2574,Z3460⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3733,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1188,Z1867,Z2813⟩,⟨⟨(R u106 Z505 106),Z3921,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1338 u122 122),Z2050,(R u121 Z3027 121)⟩,⟨⟨(R Z825 u79 79),Z4018,(R Z825 u79 79),(R Z825 u79 79)⟩,Z1514,(R u106 Z2366 106),Z3299⟩,⟨⟨(R (R Z1015 u28 28) u52 52),(R Z4110 u36 36),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,(R (R Z1630 u16 16) u64 64),Z2630,Z3510⟩⟩⟩,⟨⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨(R u85 Z1064 85),Z4147,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1658,Z2685⟩,⟨⟨(R Z297 u69 69),Z3787,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1218,(R u37 Z1908 37),Z2862⟩,⟨⟨Z565,Z3944,Z565,Z565⟩,Z1422,(R u108 (R u106 Z2158 106) 108),(R u121 Z3138 121)⟩,⟨⟨Z920,Z4041,Z920,Z920⟩,Z1543,Z2395,Z3322⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),(R u106 Z1755 106),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z405,Z3832,Z405,Z405⟩,(R u57 Z1248 57),(R u37 Z1961 37),Z2899⟩,⟨⟨(R Z644 u5 5),(R Z3965 u79 79),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1443,(R u108 (R u106 Z2265 106) 108),(R Z3206 u122 122)⟩,⟨⟨Z945,Z4064,Z945,Z945⟩,Z1561,(R u108 Z2479 108),Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1156 85),Z1817,Z2793⟩,⟨⟨Z473,Z3881,Z473,Z473⟩,(R Z1313 u58 58),Z2011,(R u121 Z2935 121)⟩,⟨⟨Z719,Z3992,Z719,Z719⟩,(R u85 Z1493 85),(R u101 Z2322 101),Z3259⟩,⟨⟨Z982,Z4090,Z982,Z982⟩,Z1586,(R Z2589 u122 122),Z3467⟩⟩,⟨⟨⟨Z177,Z3756,Z177,Z177⟩,Z1192,(R u37 Z1878 37),Z2824⟩,⟨⟨Z516,Z3925,Z516,Z516⟩,Z1358,Z2058,(R u121 Z3038 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4022 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1518,(R u106 Z2372 106),Z3303⟩,⟨⟨Z1026,Z4124,Z1026,Z1026⟩,Z1637,Z2642,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3525,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1038,Z4133,Z1038,Z1038⟩,Z1643,Z2674⟩,⟨⟨Z183,Z3762,Z183,Z183⟩,Z1198,(R u101 Z1890 101),Z2839⟩,⟨⟨Z522,Z3932,Z522,Z522⟩,Z1369,(R u57 Z2083 57),(R u108 Z3098 108)⟩,⟨⟨Z894,Z4028,Z894,Z894⟩,Z1529,Z2382,Z3308⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z4156 u60 60),Z1076,Z1076⟩,(R u101 (R u65 Z1692 65) 101),Z2690⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3816,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1223,(R u101 Z1933 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z3951,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1428,(R (R Z2194 u44 44) u59 59),Z3158⟩,⟨⟨Z925,Z4049,Z925,Z925⟩,Z1549,(R Z2430 u79 79),Z3331⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1129,Z1782,Z2765⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1274 121),(R u37 Z1972 37),Z2908⟩,⟨⟨Z677,(R Z3972 u79 79),Z677,Z677⟩,(R u21 Z1452 21),Z2276,Z3231⟩,⟨⟨Z957,Z4073,Z957,Z957⟩,Z1569,Z2537,Z3437⟩⟩,⟨⟨⟨Z139,Z3691,Z139,Z139⟩,(R u85 Z1168 85),(R u108 Z1853 108),Z2798⟩,⟨⟨(R u106 Z495 106),Z3886,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1322,Z2031,(R u121 Z2940 121)⟩,⟨⟨(R Z746 u16 16),Z4004,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1504,Z2344,Z3291⟩,⟨⟨Z992,Z4100,Z992,Z992⟩,(R Z1603 u79 79),Z2613,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1044 21),(R Z4138 u60 60),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1650,Z2678⟩,⟨⟨(R Z269 u5 5),Z3776,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1202,(R u101 Z1895 101),Z2849⟩,⟨⟨Z541,Z3936,Z541,Z541⟩,Z1388,(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨⟨Z899,Z4032,Z899,Z899⟩,Z1536,Z2387,Z3314⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3608,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1081 21),(R Z4162 u60 60),(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1712,Z2696⟩,⟨⟨Z391,Z3824,Z391,Z391⟩,Z1228,(R u101 Z1938 101),Z2887⟩,⟨⟨(R u108 Z600 108),Z3955,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1433,Z2214,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z930,Z4056,Z930,Z930⟩,Z1553,Z2437,Z3341⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),Z1797,Z2770⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,Z1293,(R u101 Z1988 101),(R u57 Z2923 57)⟩,⟨⟨Z690,(R (R Z3978 u60 60) u79 79),Z690,Z690⟩,(R u85 Z1475 85),(R u37 Z2285 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z968,Z4077,Z968,Z968⟩,Z1573,(R (R Z2565 u52 52) u58 58),Z3452⟩⟩,⟨⟨⟨Z152,Z3721,Z152,Z152⟩,Z1180,(R u108 Z1859 108),Z2806⟩,⟨⟨Z502,(R Z3915 u60 60),Z502,Z502⟩,Z1331,Z2044,(R u121 Z2944 121)⟩,⟨⟨Z814,Z4014,Z814,Z814⟩,Z1511,(R u106 Z2361 106),Z3295⟩,⟨⟨(R (R Z1011 u28 28) u52 52),(R Z4107 u36 36),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,(R (R Z1627 u16 16) u28 28),(R Z2620 u59 59),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4142,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1655,Z2682⟩,⟨⟨Z288,Z3783,Z288,Z288⟩,Z1215,Z1905,Z2856⟩,⟨⟨(R Z560 u79 79),(R Z3940 u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1392,(R u106 Z2152 106),(R u57 Z3124 57)⟩,⟨⟨Z904,Z4036,Z904,Z904⟩,Z1540,Z2391,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1104 85),(R Z4166 u60 60),(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u106 Z1752 106),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z402,Z3828,Z402,Z402⟩,(R u57 Z1239 57),Z1957,Z2894⟩,⟨⟨Z622,(R Z3962 u79 79),Z622,Z622⟩,Z1438,(R u108 (R u106 Z2261 106) 108),Z3200⟩,⟨⟨Z941,Z4061,Z941,Z941⟩,Z1558,(R (R Z2459 u16 16) u64 64),Z3384⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),Z1810,Z2790⟩,⟨⟨Z465,Z3878,Z465,Z465⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨⟨Z709,Z3984,Z709,Z709⟩,(R u85 Z1484 85),(R u101 Z2310 101),Z3247⟩,⟨⟨Z972,Z4083,Z972,Z972⟩,Z1580,Z2580,Z3462⟩⟩,⟨⟨⟨Z173,Z3742,Z173,Z173⟩,Z1189,(R u37 Z1873 37),Z2814⟩,⟨⟨Z506,Z3922,Z506,Z506⟩,(R Z1339 u122 122),Z2053,(R u121 Z3028 121)⟩,⟨⟨(R Z826 u79 79),Z4019,(R Z826 u79 79),(R Z826 u79 79)⟩,Z1515,(R u106 Z2367 106),Z3300⟩,⟨⟨Z1017,(R (R Z4111 u36 36) u60 60),Z1017,Z1017⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2636,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1066 85),Z4148,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 (R u1 Z1666 1) 37),Z2686⟩,⟨⟨(R Z298 u69 69),Z3789,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1219,(R u37 Z1910 37),Z2863⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3945,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1424,(R (R u106 Z2168 106) u122 122),(R u121 Z3143 121)⟩,⟨⟨Z921,Z4042,Z921,Z921⟩,Z1544,Z2399,Z3323⟩⟩,⟨⟨⟨Z87,Z3617,Z87,Z87⟩,(R u85 Z1108 85),Z1757,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z406,Z3833,Z406,Z406⟩,(R u57 Z1251 57),(R u37 Z1962 37),Z2900⟩,⟨⟨Z654,(R Z3966 u79 79),Z654,Z654⟩,Z1444,(R u108 Z2266 108),(R Z3207 u122 122)⟩,⟨⟨Z946,(R Z4067 u36 36),Z946,Z946⟩,Z1562,(R u108 Z2480 108),Z3432⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1157 85),(R u108 Z1846 108),Z2794⟩,⟨⟨Z476,Z3882,Z476,Z476⟩,(R (R Z1314 u28 28) u58 58),Z2019,(R u121 Z2936 121)⟩,⟨⟨Z720,(R Z3993 u36 36),Z720,Z720⟩,Z1496,Z2329,Z3260⟩,⟨⟨Z983,Z4095,Z983,Z983⟩,Z1588,(R Z2591 u122 122),Z3488⟩⟩,⟨⟨⟨Z178,Z3758,Z178,Z178⟩,Z1193,(R u37 Z1879 37),Z2829⟩,⟨⟨Z518,Z3927,Z518,Z518⟩,(R (R Z1363 u28 28) u59 59),Z2059,(R u121 Z3040 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4024,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1519,(R u106 Z2373 106),Z3304⟩,⟨⟨Z1029,Z4128,Z1029,Z1029⟩,Z1638,Z2643,Z3519⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
