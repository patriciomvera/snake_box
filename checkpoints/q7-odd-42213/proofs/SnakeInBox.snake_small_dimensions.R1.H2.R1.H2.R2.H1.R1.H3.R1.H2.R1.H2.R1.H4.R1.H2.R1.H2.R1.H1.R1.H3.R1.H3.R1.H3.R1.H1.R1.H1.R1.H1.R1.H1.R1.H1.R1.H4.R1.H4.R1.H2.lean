import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2695636 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15839568068) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 972861642219094152) (lf 3416479) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1387141674136125476) (lf 100065222246416) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 1794243) (lf 125358687682646) (lf 1794243) (lf 1794243))) (node (node (lf 10134560903) (lf 7584194605) (lf 10134560903) (lf 10134560903)) (node (lf 53328528777241) (lf 3391797) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362575917) (lf 139648446742556) (lf 4362575917) (lf 4362575917)) (node (lf 1531274456545771588) (lf 15772467302) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 46732801122309) (lf 2089143) (lf 46732801122309) (lf 46732801122309)) (node (lf 125906229436549) (lf 3342667) (lf 125906229436549) (lf 125906229436549)) (node (lf 140200686117051) (lf 16644374648) (lf 140200686117051) (lf 140200686117051)) (lf 136904298930329)) (node (node (lf 47832446984211) (lf 1720444884832075870) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906218149) (lf 3359091) (lf 15906218149) (lf 15906218149)) (node (lf 5704884293) (lf 126456722931776) (lf 5704884293) (lf 5704884293)) (lf 6510338135))) (node (node (node (lf 1335431) (lf 843877) (lf 1335431) (lf 1335431)) (node (lf 8117414157133615939732) (lf 3383707) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12617949332) (lf 139647641436176) (lf 12617949332) (lf 12617949332)) (node (lf 14832738501) (lf 139652339056726) (lf 14832738501) (lf 14832738501))) (node (node (lf 92919001325703) (lf 69826572574799) (lf 92919001325703) (lf 92919001325703)) (node (lf 106113677893785) (lf 3359031) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187741) (lf 15033720928) (lf 106115557187741) (lf 106115557187741)) (node (lf 118761551593620) (lf 917611) (lf 118761551593620) (lf 118761551593620))) (node (node (lf 99516339658901) (lf 2039929) (lf 99516339658901) (lf 99516339658901)) (node (lf 92919941079177) (lf 3490133) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356260897) (lf 136351522422836) (lf 35738356260897) (lf 35738356260897)) (lf 6241869909)) (node (node (lf 100615582834835) (lf 141304358969537) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702695) (lf 3187075) (lf 11879702695) (lf 11879702695)) (node (lf 1026932878448541828) (lf 15302418532) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 6376054863))) (node (node (node (lf 873787397950718084) (lf 8121098341) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4362346525) (lf 3424537) (lf 4362346525) (lf 4362346525)) (node (lf 1396146124410372118) (lf 98966515908636) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6510223437) (lf 15033303136) (lf 6510223437) (lf 6510223437))) (node (node (lf 84672462880915) (lf 679987) (lf 84672462880915) (lf 84672462880915)) (node (lf 106113677861009) (lf 3375425) (lf 106113677861009) (lf 106113677861009)) (node (lf 1564735) (lf 917539) (lf 1564735) (lf 1564735)) (node (lf 1540282755446358038) (lf 16643981424) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 117110136316053) (lf 1007707) (lf 117110136316053) (lf 117110136316053)) (node (lf 96768366002312) (lf 3490135) (lf 96768366002312) (lf 96768366002312)) (node (lf 106115557105825) (lf 125356540198966) (lf 106115557105825) (lf 106115557105825)) (lf 6510321693)) (node (node (lf 118209782161559) (lf 3162371) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446957) (lf 3416479) (lf 62126769446957) (lf 62126769446957)) (node (lf 56630687948871) (lf 16643981379) (lf 56630687948871) (lf 56630687948871)) (lf 1585320401457348688))) (node (node (node (lf 11074084997) (lf 893035) (lf 11074084997) (lf 11074084997)) (node (lf 6509830169) (lf 3244331) (lf 6509830169) (lf 6509830169)) (node (lf 1548349) (lf 125354795368476) (lf 1548349) (lf 1548349)) (node (lf 123709085556881) (lf 15772450916) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 29139004497941) (lf 2040023) (lf 29139004497941) (lf 29139004497941)) (node (lf 1368227) (lf 3547567) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 14362673238) (lf 8523358271) (lf 8523358271)) (lf 136903762043033)) (node (node (lf 5838675991) (lf 208915397443644) (lf 5838675991) (lf 5838675991)) (node (lf 1053944579064430754) (lf 3408225) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 565315) (lf 136351656640566) (lf 565315) (lf 565315)) (lf 1008927827197264028)) (node (node (lf 1261025489527685128) (lf 3252619) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106114751766673) (lf 3408255) (lf 106114751766673) (lf 106114751766673)) (node (lf 12175328519692063703106) (lf 126458065109076) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 1585320401323032608)))) (node (node (node (node (lf 1204357) (lf 15839568036) (lf 1204357) (lf 1204357)) (node (lf 972865490711134344) (lf 3449251) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1387141674136125460) (lf 105562780467216) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1053962173398220994) (lf 126458199326806) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 11208417415) (lf 110016382146554406048989228) (lf 11208417415) (lf 11208417415)) (node (lf 53328528777233) (lf 3424565) (lf 53328528777233) (lf 53328528777233)) (node (lf 4094074925) (lf 12080930868) (lf 4094074925) (lf 4094074925)) (node (lf 1531274456545771540) (lf 15435956326) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 86321931657363) (lf 1892567) (lf 86321931657363) (lf 86321931657363)) (node (lf 56628540137479) (lf 3375445) (lf 56628540137479) (lf 56628540137479)) (node (lf 106115691372719) (lf 116560312827956) (lf 106115691372719) (lf 106115691372719)) (lf 14832853147)) (node (node (lf 5838659591) (lf 1720444884832075838) (lf 5838659591) (lf 5838659591)) (node (lf 15906349229) (lf 3391859) (lf 15906349229) (lf 15906349229)) (node (lf 6778691653) (lf 12885819456) (lf 6778691653) (lf 6778691653)) (lf 69825498701903))) (node (node (node (lf 1597575) (lf 8121098343) (lf 1597575) (lf 1597575)) (node (lf 4228128791) (lf 3211529) (lf 4228128791) (lf 4228128791)) (node (lf 12148048020) (lf 116558433779736) (lf 12148048020) (lf 12148048020)) (node (lf 15906480325) (lf 125359358771296) (lf 15906480325) (lf 15906480325))) (node (node (lf 84122371432581) (lf 62129856946225) (lf 84122371432581) (lf 84122371432581)) (node (lf 123705863938201) (lf 3408183) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557138605) (lf 15302156388) (lf 106115557138605) (lf 106115557138605)) (node (lf 120960574849172) (lf 1925232) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 117108525703317) (lf 3080313) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318121808009) (lf 3359063) (lf 97318121808009) (lf 97318121808009)) (node (lf 1441187619047702576) (lf 116560447045686) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 6510321749)) (node (node (lf 118207768879251) (lf 141304358772929) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819243183) (lf 3219847) (lf 12819243183) (lf 12819243183)) (node (lf 5839118407) (lf 15435874371) (lf 5839118407) (lf 5839118407)) (lf 8523604055))) (node (node (node (lf 2483200005) (lf 925797) (lf 2483200005) (lf 2483200005)) (node (lf 6509830173) (lf 3490073) (lf 6509830173) (lf 6509830173)) (node (lf 104465886920854) (lf 116558702215196) (lf 104465886920854) (lf 104465886920854)) (node (lf 7584096337) (lf 136354475212896) (lf 7584096337) (lf 7584096337))) (node (node (lf 1220629) (lf 1666398938913718322) (lf 1220629) (lf 1220629)) (node (lf 123708011454617) (lf 3408193) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592311) (lf 1335408) (lf 4362592311) (lf 4362592311)) (node (lf 1540278906820018198) (lf 17046683760) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 117110136283269) (lf 1007675) (lf 117110136283269) (lf 117110136283269)) (node (lf 96768365985928) (lf 3539287) (lf 96768365985928) (lf 96768365985928)) (node (lf 1153027620231151776) (lf 126456051843126) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 6241820749)) (node (node (lf 963870385950048390) (lf 3187075) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106114751783081) (lf 3441021) (lf 106114751783081) (lf 106114751783081)) (node (lf 56630687883271) (lf 16644595832) (lf 56630687883271) (lf 56630687883271)) (lf 1585320401457348640))) (node (node (node (lf 13221568645) (lf 1941739) (lf 13221568645) (lf 13221568645)) (node (lf 6509830161) (lf 3309867) (lf 6509830161) (lf 6509830161)) (node (lf 4094124085) (lf 126454307012636) (lf 4094124085) (lf 4094124085)) (node (lf 5839167571) (lf 15301738596) (lf 5839167571) (lf 5839167571))) (node (node (lf 29138736029701) (lf 2039991) (lf 29138736029701) (lf 29138736029701)) (node (lf 10773348923200854310916) (lf 3408201) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341883) (lf 15033761888) (lf 8523341883) (lf 8523341883)) (lf 136904298930389)) (node (node (lf 30238247673863) (lf 208915397312572) (lf 30238247673863) (lf 30238247673863)) (node (lf 7315234853) (lf 3514795) (lf 7315234853) (lf 7315234853)) (node (lf 680003) (lf 139650191573046) (lf 680003) (lf 680003)) (lf 53332690034775)) (node (node (lf 119307280507017) (lf 3293443) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751733905) (lf 3441023) (lf 106114751733905) (lf 106114751733905)) (node (lf 1679555) (lf 14227996756) (lf 1679555) (lf 1679555)) (lf 9445746397716005191840)))) (node (node (node (node (lf 1335429) (lf 15369535652) (lf 1335429) (lf 1335429)) (node (lf 972865490711117960) (lf 3514795) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 103366241058964) (lf 116557896908816) (lf 103366241058964) (lf 103366241058964)) (node (lf 6241787981) (lf 14362214486) (lf 6241787981) (lf 6241787981))) (node (node (lf 1677795335) (lf 130307833036972) (lf 1677795335) (lf 1677795335)) (node (lf 53330676293661) (lf 3506485) (lf 53330676293661) (lf 53330676293661)) (node (lf 4094074909) (lf 14228414548) (lf 4094074909) (lf 4094074909)) (node (lf 1531270608053633044) (lf 136354877866086) (lf 1531270608053633044) (lf 1531270608053633044))) (node (node (lf 99516071190675) (lf 1892535) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617059377319) (lf 3391829) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117039) (lf 126455917625396) (lf 140200686117039) (lf 140200686117039)) (lf 1810525)) (node (node (lf 5838921751) (lf 1720444884831944766) (lf 5838921751) (lf 5838921751)) (node (lf 1433647) (lf 3424633) (lf 1433647) (lf 1433647)) (node (lf 5704818693) (lf 14362894422) (lf 5704818693) (lf 5704818693)) (lf 8523620447))) (node (node (node (lf 1335443) (lf 925799) (lf 1335443) (lf 1335443)) (node (lf 1318945) (lf 3375385) (lf 1318945) (lf 1318945)) (node (lf 1396149973036711974) (lf 126454038577176) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 14966989007) (lf 126458870415456) (lf 14966989007) (lf 14966989007))) (node (node (lf 92919001325701) (lf 1007699) (lf 92919001325701) (lf 92919001325701)) (node (lf 123705863938193) (lf 3506487) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557138589) (lf 15435874339) (lf 106115557138589) (lf 106115557138589)) (node (lf 1761367) (lf 16644923512) (lf 1761367) (lf 1761367))) (node (node (lf 99516071190661) (lf 17181909208) (lf 99516071190661) (lf 99516071190661)) (node (lf 96768366002340) (lf 3408215) (lf 96768366002340) (lf 96768366002340)) (node (lf 1441187619047702560) (lf 117659958689846) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 53332555767837)) (node (node (lf 100615582834823) (lf 141303956119745) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819226791) (lf 3375485) (lf 12819226791) (lf 12819226791)) (node (lf 6912925767) (lf 917571) (lf 6912925767) (lf 6912925767)) (lf 140202833862875))) (node (node (node (lf 4630683653) (lf 991333) (lf 4630683653) (lf 4630683653)) (node (lf 2214797329) (lf 3178789) (lf 2214797329) (lf 2214797329)) (node (lf 4228358203) (lf 117658213859356) (lf 4228358203) (lf 4228358203)) (node (lf 6510223377) (lf 139653010145376) (lf 6510223377) (lf 6510223377))) (node (node (lf 29138736029715) (lf 2089209) (lf 29138736029715) (lf 29138736029715)) (node (lf 303139) (lf 3440961) (lf 303139) (lf 303139)) (node (lf 69823350956087) (lf 16643981347) (lf 69823350956087) (lf 69823350956087)) (node (lf 1540282755446259734) (lf 139654620758136) (lf 1540282755446259734) (lf 1540282755446259734))) (node (node (lf 1237015) (lf 8523833403) (lf 1237015) (lf 1237015)) (node (lf 10994736881380318609442) (lf 3318163) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1153027620231053472) (lf 12214689846) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 6241820701)) (node (node (lf 1261025489527685140) (lf 3195139) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106114751783057) (lf 3359103) (lf 106114751783057) (lf 106114751783057)) (node (lf 4765294601) (lf 123159530176596) (lf 4765294601) (lf 4765294601)) (lf 12986944728738600452128))) (node (node (node (lf 13221666949) (lf 7584194661) (lf 13221666949) (lf 13221666949)) (node (lf 6510092321) (lf 3326251) (lf 6510092321) (lf 6510092321)) (node (lf 35738221977629) (lf 10469900316) (lf 35738221977629) (lf 35738221977629)) (node (lf 6107619411) (lf 136354743648356) (lf 6107619411) (lf 6107619411))) (node (node (lf 46732801155093) (lf 2089191) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517145063557) (lf 3244363) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341879) (lf 15436415078) (lf 8523341879) (lf 8523341879)) (lf 123709622493337)) (node (node (lf 47832447000599) (lf 208914457788476) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686309) (lf 3178861) (lf 11879686309) (lf 11879686309)) (node (lf 811075) (lf 116561118134336) (lf 811075) (lf 811075)) (lf 53332690001999)) (node (node (lf 720660063086346376) (lf 3326211) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691421747) (lf 3506559) (lf 3691421747) (lf 3691421747)) (node (lf 1794253) (lf 136353669906516) (lf 1794253) (lf 1794253)) (lf 9445746396616225063072)))) (node (node (node (node (lf 1597573) (lf 7584145509) (lf 1597573) (lf 1597573)) (node (lf 119859250954395) (lf 3547567) (lf 119859250954395) (lf 119859250954395)) (node (lf 12617949348) (lf 9664593936) (lf 12617949348) (lf 12617949348)) (node (lf 7315497029) (lf 136353804124246) (lf 7315497029) (lf 7315497029))) (node (node (lf 9739988966106397196292) (lf 69826572574823) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 53330676293649) (lf 3522869) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557187765) (lf 14362632278) (lf 106115557187765) (lf 106115557187765)) (node (lf 120960776315028) (lf 139653412798566) (lf 120960776315028) (lf 120960776315028))) (node (node (lf 117110136283283) (lf 1761463) (lf 117110136283283) (lf 117110136283283)) (node (lf 127005338443943) (lf 3424597) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581121) (lf 12080513076) (lf 1581121) (lf 1581121)) (lf 6510321755)) (node (node (lf 47832446984199) (lf 141304358969569) (lf 47832446984199) (lf 47832446984199)) (node (lf 7449600047) (lf 3449251) (lf 7449600047) (lf 7449600047)) (node (lf 954875284410613892) (lf 15033983072) (lf 954875284410613892) (lf 954875284410613892)) (lf 6376087639))) (node (node (node (lf 1597587) (lf 991335) (lf 1597587) (lf 1597587)) (node (lf 2214830105) (lf 3408153) (lf 2214830105) (lf 2214830105)) (node (lf 1396149973036711958) (lf 10201464856) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 6510223439) (lf 15772418144) (lf 6510223439) (lf 6510223439))) (node (node (lf 1543675923) (lf 1007667) (lf 1543675923) (lf 1543675923)) (node (lf 123708011454621) (lf 3522871) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557073053) (lf 15436374118) (lf 106115557073053) (lf 106115557073053)) (node (lf 1540282755446358086) (lf 17046683755) (lf 1540282755446358086) (lf 1540282755446358086))) (node (node (lf 117108257235077) (lf 1040507) (lf 117108257235077) (lf 117108257235077)) (node (lf 92919873962120) (lf 3424599) (lf 92919873962120) (lf 92919873962120)) (node (lf 1441187618913386528) (lf 123157516910646) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 6510321741)) (node (node (lf 118207768879239) (lf 141304291852512) (lf 118207768879239) (lf 118207768879239)) (node (lf 1450033) (lf 3391869) (lf 1450033) (lf 1450033)) (node (lf 5839052807) (lf 1597552) (lf 5839052807) (lf 5839052807)) (lf 1843297))) (node (node (node (lf 10000343173) (lf 991345) (lf 10000343173) (lf 10000343173)) (node (lf 4362346521) (lf 3162411) (lf 4362346521) (lf 4362346521)) (node (lf 12819325083) (lf 123155772080156) (lf 12819325083) (lf 12819325083)) (node (lf 62128917192721) (lf 126459138850916) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 46732801122323) (lf 2040039) (lf 46732801122323) (lf 46732801122323)) (node (lf 1351843) (lf 3522881) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 16644333688) (lf 4362592303) (lf 4362592303)) (lf 123709622509721)) (node (node (lf 3691192343) (lf 208915397443676) (lf 3691192343) (lf 3691192343)) (node (lf 1417379) (lf 3375457) (lf 1417379) (lf 1417379)) (node (lf 1153027620096835744) (lf 12214730806) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 123709890928797)) (node (node (lf 1261021641035644936) (lf 3227907) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106114751766697) (lf 3383707) (lf 106114751766697) (lf 106114751766697)) (node (lf 1477224662940811272) (lf 125358553464916) (lf 1477224662940811272) (lf 1477224662940811272)) (lf 1585320401457250336))) (node (node (node (lf 4764917767) (lf 7584194637) (lf 4764917767) (lf 4764917767)) (node (lf 18143888220177) (lf 3375413) (lf 18143888220177) (lf 18143888220177)) (node (lf 4362575925) (lf 136349911810076) (lf 4362575925) (lf 4362575925)) (node (lf 1744981) (lf 15435915366) (lf 1744981) (lf 1744981))) (node (node (lf 46732801187861) (lf 2089175) (lf 46732801187861) (lf 46732801187861)) (node (lf 125906229469349) (lf 3293515) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691405495) (lf 1376368) (lf 106115691405495) (lf 106115691405495)) (lf 136903762026649)) (node (node (lf 5838659603) (lf 2089087) (lf 5838659603) (lf 5838659603)) (node (lf 15906250925) (lf 3342701) (lf 15906250925) (lf 15906250925)) (node (lf 1614019) (lf 117660629778496) (lf 1614019) (lf 1614019)) (lf 69825498701911)) (node (node (lf 972865490711134356) (lf 3350935) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3959857203) (lf 3539327) (lf 3959857203) (lf 3959857203)) (node (lf 1695939) (lf 139652204838996) (lf 1695939) (lf 1695939)) (lf 59930162274341)))))
set_option maxRecDepth 65536 in
private def p2695636 : Prog := (q (q (q (q (q (q (q (q (w 0x6ba1dbc16d035d 0x9920b8c17103ba 0xeee09e83b9849e 0x3621dec19b0361) (w 0x9920a0c141028a 0xb2c0da43bf845a 0xb2a1e0c28d0512 0xbdc15443c385ee)) (q (w 0xf1e0f283ba878b 0xb641e4c2f105dd 0x9cc14a80ba8797 0x98a05dc00104e2) (w 0x8bc0874271844e 0xa1417d82ad04ca 0x9ce16782d10506 0x68a14ac2310361))) (q (q (w 0xbdc17a43cd8336 0x96c13282ed079f 0x6c21e8c24f03d6 0x66c03281eb04e6) (w 0xf5601c810287a7 0xf5e16582f70585 0xb8614482e10465 0xbd41ecc2f705ad)) (q (w 0xa7e1e2829e87b7 0xb641eec2f10589 0xa0c172824a87bf 0xb961ec82ca8497) (w 0x93c13043d9835e 0xf8e17382c687c3 0xad217bc2f70561 0xf14158424b8496)))) (q (q (q (w 0xc44028831287cb 0xf9e07b80d88623 0xfa61a4805106f9 0x5e414d82d5057d) (w 0x9fc14e42bf81aa 0x12c1a1429d81aa 0x362188c3110092 0xbc415040dd81ba)) (q (w 0xcdc1b980108687 0xfae16d82a486e7 0xbd2062c0c50225 0xa6c06a411385ee) (w 0xbd61df81b08537 0xbde05480490109 0x4421dfc3e50299 0x96a154c2890552))) (q (q (w 0x28c0fa43e583a2 0xfbe0c5822487db 0xbec1f8c2e7059d 0x814070822487e7) (w 0xbbc12d40e18402 0xf2c12d42018502 0x6ba1fbc1f907eb 0x3f408643f983be)) (q (w 0xfee1ed8264821b 0xfba13ec27f04f9 0x80c069820501be 0xb6c16840df817e) (w 0xee2168c2ad04ff 0xbec0f9825b0292 0xa2414182d705da 0x66c0d782cb059e))))) (q (q (q (q (w 0x4320a4c1cb049e 0xf2c0fc410d826a 0xf661ec81f2859f 0x7ca1f7c3f503e5) (w 0xb4408843fd85ca 0xb4611082588223 0xbca115c22b04b1 0x8b40d143e387c6)) (q (w 0xa1417982c904b6 0xa1615182a50506 0x9de13c82770001 0x8c414182c70345) (w 0xa1412d810305e6 0x68c1eb83f88463 0x47c11842798336 0x61c12b4283807a))) (q (q (w 0xa9614382ae8547 0xa9a157c0c701b1 0xa140814287850e 0x47c01e8285845e) (w 0xa6406a42838506 0xa9e1f181a28533 0x36215ec2bd02f1 0x8b412d42c7824e)) (q (w 0xa0416282ef0342 0xa84178828e8503 0x44608881b28543 0x6ca0a4c1df0291) (w 0x68c16182890596 0xa4617382908513 0xfe2162c075056a 0x69a164c1df07fa)))) (q (q (q (w 0x7841c442cb838a 0xa4c1f5810285cf 0xb940fb42f380ea 0x4f41e943e3836a) (w 0xb640c981f087a7 0xfba177c2ef05e2 0x9621f5c1250126 0x7c21fec2210246)) (q (w 0x4ac16343ff85ca 0xe141098380858f 0xfae0e883ea8703 0x80a14fc29f0205) (w 0x53a200c2050316 0x4e413242c5858a 0x3d4163440383d6 0xf32202c15502a6))) (q (q (w 0x89c130440783aa 0x4a409780d8844f 0x754153825a8253 0x2bc0ab412f849e) (w 0x66c0b68288854f 0xeee0f583ba8513 0x5540ab81430251 0x96610e82588813)) (q (w 0x5521ebc3d70341 0x4fc06c40e981d2 0x5c00c81048817 0x660b68384802f) (w 0xf4206ec0eb01b9 0x9f400040eb827a 0xf4609c83d084fb 0x6c215bc2b9056d)))))) (q (q (q (q (q (w 0x93c0f5840307e6 0xfce00d81a88573 0x59a201c24f0805 0x57c0b4416782be) (w 0x86e10d822482d3 0x88a06ec0b701b9 0x2d405d42238432 0x2ee13d8000816b)) (q (w 0x352000c2750001 0xb040bc40d5852e 0xbc4171823282f3 0x8ce16d8292844b) (w 0x206ac2e901a9 0xb5405d400185d6 0x5fe0bf80108177 0x420afc15f0021))) (q (q (w 0x604008417b82f6 0x9d61b480108303 0x4213dc36f0021 0xd9c008429386ca) (w 0x3e00781828023 0x60a003c0070305 0xcac13a400b8016 0x9d6199827a8307)) (q (w 0x4213dc3270525 0x1a41b940118652 0xa94087406d80da 0xeec14bc2ff0527) (w 0xb0603280fd027a 0x42a16ac0bf0215 0x8441ab40bd817a 0x8541bb42db86a2)))) (q (q (q (w 0x3d407c840a85c7 0x8c207cc15702a6 0x4ec1324231850a 0xa1602b810e8277) (w 0x1c007800b0305 0xa4415a814c85d3 0x6a40c481688523 0x6260018047034e)) (q (w 0x43a0d4c24f07dd 0x68a158c2b1078a 0x9820d1c1f307be 0x6c2130c1f307b6) (w 0x7d215ac2d70786 0xad40f941f58796 0x93c10082f8856b 0x8b41f742eb8772))) (q (q (w 0xcae03283bc85e3 0x8603f80210109 0xd961f7822d0569 0xeda167c2cf04b9) (w 0xcfa0b1c16307ae 0xfec0f94367842e 0x76c0ce82b486d3 0x45c06e436f838e)) (q (w 0x40a06ec15702a6 0xe403a411781fa 0x52c115826286e7 0xb8415982f905da) (w 0x56c07e811f044a 0x52e09a824f02ba 0x56e0f080930569 0x85c1b6415d80ca))))) (q (q (q (q (w 0x8ae05f8104844b 0xb4a06ec0dd0209 0x3f414242638526 0x3be07780d2850b) (w 0xdaa149c2b10299 0xac61b68237041a 0xace0e0826d0499 0x89611282b106e1)) (q (w 0x342142c13d0509 0x25c0a642b18052 0x53e125814e85a7 0x86a090c12105a1) (w 0x12404440e381c6 0x14408540898152 0x2fc022810a8497 0xb8605f810685a3))) (q (q (w 0x9821b8c0f307cd 0x9f2130c1cb049e 0xa021ddc0370082 0x11c01842818396) (w 0x83c10b83a28063 0x23e0478372878b 0xdce127812507c9 0x7da1ebc12304b5)) (q (w 0x97204dc1950136 0xd0c091810101b6 0x83419640db8792 0x1d2196c331046e) (w 0x14c05e42918522 0x3160a180c480a7 0x6c0b3c18b02cd 0xf360e583cc8037)))) (q (q (q (w 0xcb419a82170661 0xcc60ca81f8865b 0x93219ac12705c1 0x7da126c26d0376) (w 0x6340fe43db8132 0xf7e0168084831b 0xba2044c12d0111 0xa8c0d042e98732)) (q (w 0xa8e1e483dd03a6 0x1ae035804500fd 0xe660de80b30109 0x6040af81d90355) (w 0x8c06741d982f6 0x5a60b481aa819f 0xeaa0d5c1e505cd 0xb3a173c3ad042e))) (q (q (w 0x64c10e809303a2 0x8761d8831f073a 0xeb610b82150735 0x6fc0968119043a) (w 0x5a210ec05105aa 0xc4043817d0386 0x2dc02881d88063 0x64c0ca8306810f)) (q (w 0x14410e810882d3 0x65610a838a82fb 0x5f41c980510456 0xb4401841c3837e) (w 0x14403d80290022 0x31c107838c8063 0x4b4029803101a2 0xe3c0938371058e))))))) (q (q (q (q (q (q (w 0x5f41c981c30652 0xac40434031837e 0x21203dc12d00a6 0x1ea043c1510196) (w 0xc404380bf0312 0x6240ec407b80a2 0xbdc05f80b700a6 0x92c06480810046)) (q (w 0x422011c03100a2 0x92c011807b00a2 0xc60c681fa8047 0x11e02382d50311) (w 0x14e0fb818503e5 0x9f2000c32d0001 0xcb413b407b865a 0x21e19680ba8103))) (q (q (w 0xa7205dc32d0535 0xcb414c40c7865a 0x32e19680d48193 0xeea068c32d057d) (w 0x4e416940d5865a 0xc3c0df837a82fb 0x4e40f283b8830b 0x21e04380ba8313)) (q (w 0x2ee17f82b70299 0x53604e81390312 0x62611a8237074d 0xa9a0c6c07b02f1) (w 0x2e415741c38252 0x40c00980b48173 0x76c15e40138202 0x5840c640b583ba)))) (q (q (q (w 0x3f402e810e83b3 0x7de10683aa83e7 0x34210ec24f04e1 0x8dc1d042718442) (w 0xa0a0fbc2e703ee 0x72412b42778396 0xefc0f9427d84a2 0x3c607880d08507)) (q (w 0x4a0a6c11f0299 0x3f4081810f005e 0x43409082590186 0xa1c152824f023e) (w 0x87417c83c905fe 0x77c0f84013826a 0x436025807e805f 0xb72087c295052d))) (q (q (w 0x19c04040cb8196 0x436054810c8243 0x1da09ac0410101 0x66c0d281b302ea) (w 0x5940b5818c80ef 0x4ee12a813a82eb 0x45612a811504c9 0x6360e981c90579)) (q (w 0x5860b0816f02e9 0x3620a0c1f70281 0x7dc06f40d983ee 0x3860fb80e081bf) (w 0x4a20b7c1f7058d 0x7dc204412983ee 0x6ce0fb840482eb 0x3e2003c1f7000d))))) (q (q (q (q (w 0x7dc00540f983ee 0x3e0fb800e8017 0xdc206ec1f701b9 0x7dc0e1425583ee) (w 0x2e60fb80b88387 0x5020fbc26b0721 0x9660aa81570256 0x3dc0b7814102a5)) (q (w 0x95212cc25901e6 0x55e0ab8153027e 0x402143c11f04b9 0x812080c25b045e) (w 0x9ac12c422f817e 0x23e02c808e8533 0x36214dc1970601 0x76206cc143027e))) (q (q (w 0x2040c6413f82ca 0x6940d080370082 0x5d407981288103 0xc8a0a1c0a902ae) (w 0xae20abc0b70216 0xd120b2c0550336 0xf4c1ac418d846e 0x29e05383308343)) (q (w 0x1da0d2c0990569 0xab41ee823304fe 0x59c10140778556 0x7360e6815c83b3) (w 0x8bc06f801b0405 0x740b3401b817e 0xe9a00ec2050406 0x9a41d340df87a6)))) (q (q (q (w 0x87c138416786c2 0x6960f081a48467 0xeca00ec01d0455 0x1dc0f9422b846a) (w 0xa54081407780ba 0x58e0cd81628207 0xeda065c0cb0445 0xeca138c19307fe)) (q (w 0x584040429587a6 0xf741f881af02d6 0x18c17c82fb0392 0x100c0f583d100be) (w 0x164144405f8572 0x20613183bc80c7 0x44606181730221 0x4420b0c1e1076d))) (q (q (w 0x56409f406780ce 0x7ac09e80808223 0xec2040c0fd00ca 0xe5a09fc39d0426) (w 0x720acc39b0416 0x864119401d817e 0x69602c81a482e7 0x5620d7c2a90519)) (q (w 0x84418e4159842a 0xf0403a41c98632 0x4cc04b82828423 0x1d415081168433) (w 0xd0c1e18102822f 0x1d603a828f051a 0x1d2081c05d022d 0xa7c0f9407580b2)))))) (q (q (q (q (q (w 0xcfc106833c822f 0xd8c106836083e7 0xc6c050830c8467 0x9cc08782f484c7) (w 0x5e2087c13d00ca 0x18409042738322 0xec01a807a80c3 0xee10b8356806b)) (q (w 0x43a03dc2170765 0xa4008410f83d6 0x74409283ee8243 0x61e0c382228507) (w 0x3a2144c1eb0655 0x25418140e981da 0x9440b94095812e 0x4a40a940ed84a6))) (q (q (w 0x3f408b4153815e 0x4860168120822f 0xcba0b9c20d0665 0x5ce19b8173046e) (w 0x92a128c2170665 0x9440b9424b816e 0x92e125832282e7 0x100209ac0370269)) (q (w 0x35c101821b016e 0x84c0c140b7816e 0x24002800d016e 0x84c07082e88013) (w 0x6040bd817f02be 0x43c1da40098012 0x2de11483e0801b 0x35e022804d04f5)))) (q (q (q (w 0x386014802d04f5 0x40203ac03d00e9 0x4a2080c3430792 0x63c1f140f581ea) (w 0x6bc03c410f83ba 0x69a012c0250186 0x77c0d4407983ae 0x63410683468187)) (q (w 0x72c0cd81a28253 0x72c1fa81f082bf 0x5d407a80f882f7 0x3e610b834681eb) (w 0xf6a0bfc19707d9 0x63c0f8418183ca 0x13c1f9418383c6 0x3e607c8348809f))) (q (q (w 0x9d20c6c24f0505 0xd9c1a040098012 0x68e0b98140831f 0x69e1dc80e707c1) (w 0x43a009c14b0025 0x16c012410f82d6 0x1e0038008804b 0xea02dc23d0789)) (q (w 0x52e1e2824507a6 0x5ae11780bf03b1 0x16e02d814b00f5 0x44e201811302f9) (w 0x3320a5c12507a9 0x33605f833504aa 0x8020bec1df034d 0xf620d4c2d9045a))))) (q (q (q (q (w 0x9f20cec1db033a 0x5e616f81790446 0x5e20b0c3c302c1 0x4a407c40c7818e) (w 0x4a607080d281f3 0x3e20b7c16f01f1 0x72c1894179866a 0x77c0af41af83a2)) (q (w 0x39c00f808682bf 0x1041b481230236 0x30c13082b5006e 0x77c0af82c9049e) (w 0x2200fc1cb0336 0x9140ac40878042 0x56c04982f08187 0x46e0cc81fc81cf))) (q (q (w 0xa4a091c11f0225 0xacc1c841598266 0x42608480f882b7 0x4b40358017010d) (w 0x5e05482f70092 0x79409e809306d1 0x3c0058006810f 0x2e056811a800f)) (q (w 0x1a007c11f0431 0x2c0fd803103da 0xa9417f821c800f 0x7ca005c285027a) (w 0x4b407c4031846e 0xc6018818e8237 0x3e2096c1c70339 0x47c11840498092)))) (q (q (q (w 0x66617883d882bf 0x3e2083c10701f1 0x49c07c410b8216 0x4ae09580f8824f) (w 0x3e2028c05101f1 0x11407c4105820a 0x13602680f8808b 0x3e205fc0bf01f1)) (q (w 0x6cc07c40c18182 0x6ce16a80f8833b 0x3e206ec0dd01f1 0xb4407c40898112) (w 0x8e01180f8838f 0x3e2035c06b01f1 0xb8407c4047808e 0x78e14c80f883b3))) (q (q (w 0x3e20f6c25901f1 0x7407c401b8036 0x5ae0b580f8803b 0x3e2066c0cd01f1) (w 0x35c07c40bd817a 0x5e00b80f881af 0x3e61be823706f1 0x6861c381a10769)) (q (w 0xdca03cc1bd00f1 0xec20f9c1d103ea 0xe920fac3a5041a 0x7ee1d8820d048a) (w 0x47414941fd86b2 0x8341c2420181fa 0xe0a10cc2370706 0xe1a10dc237041a)))))))) (q (q (q (q (q (q (q (w 0x76419c42198432 0x12418a41d98232 0x1f6046809100fa 0x1f40ec814f0431) (w 0x2fc07781c701c2 0x42a03ec1c701c2 0x38403e80cf01ae 0x1f619c80bf038e)) (q (w 0x2fc0e382550251 0xd7c193833902f2 0x8b40d2407d80fa 0xf2c0e7821f04ae) (w 0x4ea029c1e100a6 0x19410040cf83ca 0x4e405d40d78266 0x7fc08040bb8806))) (q (q (w 0x72c08f82870502 0x46c08240e18792 0x406079803081df 0x842006c00d070d) (w 0x24406b410b80ba 0x4a611b83a281af 0x332099c20d061d 0x7e205cc1790172)) (q (w 0xf7a09cc1970146 0x17a09dc1b70166 0xbca02fc19b023e 0x8c018414f807a) (w 0x1f603e838082f3 0xe2c11c82150725 0x5440698030834b 0x2140d280c1020a)))) (q (q (q (w 0x4840184151809a 0x652001c00302a2 0x41602681050182 0x30401680f301a5) (w 0x5bc10a838b0062 0xc0dc8393020a 0xc2001c00500fa 0x1f402680030276)) (q (w 0x2cc03580088007 0x6cc1c54005836e 0x4402282150062 0x4603e8003000a) (w 0x1400882390725 0xc2001c07d0006 0x4604180058052 0x8e41c982170721))) (q (q (w 0x2fc018404580fa 0x2cc0db801080d7 0x1f4001806f008a 0x4602480ee8007) (w 0xd5c18e80870765 0x7600e83ac808b 0x4ac1e280b90759 0x7bc0118173003a)) (q (w 0x2a406e8088803b 0x9bc0d780490236 0xc2037c1c503de 0xe7200ec003003a) (w 0x1f400e82390426 0xa601480088113 0x1f404482390761 0x21c1ac4089803a))))) (q (q (q (q (w 0xed4123831f049e 0x22405f80110472 0x4603e8003003a 0x1bc0d781b9002d) (w 0x7bc011807d0022 0x1f411f80310006 0xb6c0d7815c8007 0x66c06181950392)) (q (w 0x73418f401185c6 0x5e0cd839306b2 0x11200ec1e106e9 0xe4418e824f03a2) (w 0x8341c640458766 0x83407c406f846e 0x6ac0d7836880fb 0x8c1ba4089849e))) (q (q (w 0xd3c1e980bf8062 0x682060c003072a 0xdea02dc1ad00b6 0xa2069c37d042e) (w 0xe640de8047009e 0xa402d80d28053 0xc4001826b04da 0x13e02d80028053)) (q (w 0x6b4039804701a5 0x2cc001802100fe 0x11e01882b3009e 0x5bc07480cd05c5) (w 0x11c0de832506fa 0xacc0598109009e 0x78a014c0310052 0x2cc018802902e6)))) (q (q (q (w 0x5c0d983ac8053 0xc01481090236 0xc9200bc235031e 0x1941b240478496) (w 0xdd41a5801d035e 0x5e408d81190006 0x5040148155011a 0x42400b80470256)) (q (w 0x49c12a8030803b 0x42400b8047003a 0x77c1fa817e802f 0xdfc18281af049e) (w 0x46400181790626 0x3aa00ec0bf0236 0xe541a7831703aa 0x46c08c8003008f))) (q (q (w 0x4240148017003a 0x5ec1e9829a809f 0xad2039c24f03be 0x5406481dd00c2) (w 0x94c0768221079a 0xfdc16783dd0502 0x4e40cb80a305b2 0xebc1ad83210612)) (q (w 0x66c02781cb00e6 0x4640018225003a 0x39400b80290236 0x56084817302de) (w 0x761ad815d0641 0x6b40e581ab05d6 0x222023c0470336 0x8c189837f0126)))))) (q (q (q (q (q (w 0x4c402380c10062 0x5cc00a80b1033a 0x46c08c8003035a 0x5600b80290212) (w 0xa4084811b0089 0x2fa00ac015002e 0x97c08d8119008e 0x424001834f027a)) (q (w 0xa40bc40178052 0xcec05c838c808f 0xe4c02380110416 0x5c1ca826903ee) (w 0x4ac08d80030652 0x5e00a80290212 0xc01181b30021 0xc408480290236))) (q (q (w 0x1940e880e68023 0x441ac831f03c2 0x46c08c800304d2 0x4600b8109002a) (w 0xd2c011c24f010d 0x13e0d7837f0626 0xf4c1e7822706a5 0x74127825b05da)) (q (w 0x11c0d7804f0336 0x46c08c826f046e 0x6ac08480150052 0xc0d680170022) (w 0xa4084811b008a 0x2f403640118022 0x5bc01880c50476 0x56008810902ae)))) (q (q (q (w 0xc400881b30185 0x7b40184011802a 0x56059817304d6 0x83c00a82b30769) (w 0x83c15983b0802b 0x5412f805a802f 0x83c00883e90006 0xdda00ec20f03f6)) (q (w 0xc400d835107a6 0x8ec00880510006 0x5c00a801d040e 0x4410783e8802b) (w 0x1240d78022802f 0xd2c00a83750622 0x4402880170476 0x6c11a837e8037))) (q (q (w 0x5e0088051002e 0xeda00dc1af04f1 0x101c16183c303d6 0x124019801b062e) (w 0x5c0cd801100a2 0x6e001816d002a 0xb0a00ec20d0455 0x72011c3cd02c2)) (q (w 0xcc011401b8036 0xc00b819b0022 0x5c1078392802f 0xeb200ac0150036) (w 0x144026803102d6 0x5ac0c740178022 0x1440268017027e 0xa241d340178022))))) (q (q (q (q (w 0xf0c11d823506a6 0xde401984070586 0x5c11b831b00a2 0xc00a80110092) (w 0x4612083568007 0xc5c00ac1430061 0x5e0b982b3069e 0xd4a00ac1730029)) (q (w 0x8dc00a801b841a 0xf5c0be80ca802b 0xa8c17e80cf04ae 0xedc166827f0792) (w 0x66c1a9835502c6 0x760ef824f0396 0x5a41db82e5005d 0x77c00e80f50746))) (q (q (w 0x5cc00180150766 0x72c11a819b046e 0x83418e4015802e 0x7611b80178636) (w 0x5600e80a90029 0xf3c0d8808b04c9 0x64c01782d70786 0x77c106839f003e)) (q (w 0x66c11b8225049e 0x6ac138401d8396 0x51c00e8167003f 0x540cd81ad0006) (w 0x760e58237046a 0x60c0be8115018d 0xb5c17e825b07ae 0xf0c13f83c90546)))) (q (q (q (w 0x77c1fc8163059a 0xe8c1d4816d049e 0x8940e5801d0766 0x8d40cd8003046e) (w 0x8e0378390803b 0x5600a801d04da 0xfc092819b025d 0xa60018015003b)) (q (w 0xa4017c20d074d 0xeca014c235046e 0xc11a8029003a 0x6b400f4015802a) (w 0x37c0e582350336 0xa5400a8235046e 0xe5200ec015046a 0x7600e82350566))) (q (q (w 0x5600e83d30029 0x5412482390431 0xe9c10683b2802b 0x8dc10483a2803b) (w 0x1f400a837a803f 0xf1a00ac0150492 0x862014c13d052e 0x8ec1a982390582)) (q (w 0x92411b8003041a 0x7ca01fc1290067 0x2a4058831d02d2 0xa022c003011a) (w 0x11e0f2824f07d6 0xf0c18382d70135 0x6400481b50056 0x15403880690432))))))) (q (q (q (q (q (q (w 0xd5c07e80288057 0x15404280210056 0x11c18e810d0096 0x92400181e5008a) (w 0xfc0198015037e 0x5602580788007 0xe019800302b5 0xba010c2350766)) (q (w 0xc11a8021046e 0x8612181f48007 0x1a014c20d0619 0x2640294007815a) (w 0xbe01e80768057 0xc2019c0f70061 0xb4018403f81f6 0xc340018360805b))) (q (q (w 0x85c1c94031846e 0x3c2022c3910046 0xa4416281d3026e 0x57c0f481e701fe) (w 0x16403a814f007a 0xb40044047823e 0x4040a94005800a 0x38a004c0af02aa)) (q (w 0x61c12e402d8316 0x1260e583c90502 0x79406780b701a1 0x3f402b8158809b) (w 0x1460e5837a809f 0x5cc0ba803301b1 0xdec005834a80a7 0x70a005c37f01f2)))) (q (q (q (w 0x5cc004405582e6 0x1fc02180048013 0x8e401040058106 0x2bc02980088043) (w 0x7f4010800c8087 0x3411e83a4801b 0xdca006c3b1041a 0x9c2029c1d105de)) (q (w 0x15e0c981f10352 0xfda02dc0910175 0xc6a030c12503a2 0x14c18a4065841a) (w 0xeca029c3850712 0x7440c683a700ae 0x840298017024a 0x18202bc00d046e))) (q (q (w 0x93c1c283150326 0x14e1c4805303be 0x8402981df00ad 0x760068237003a) (w 0x74050813304c5 0x8c0068237002e 0x29400e4023801a 0xc02280170466)) (q (w 0x5e00682370046 0x3200ec0210431 0x3200bc017046a 0x8dc03240238476) (w 0xd72029c31d001a 0x52a02bc30b0006 0x23c07e828f0686 0x34010821a80c3))))) (q (q (q (q (w 0x8dc030801a80cb 0x55401f83068037 0x40c098808d013e 0xd5c1b1811704da) (w 0xe400681250036 0x3411d8017003a 0x6e1068030802f 0xc3a01cc017001a)) (q (w 0xe4001c3630006 0xd4a00bc00d002e 0x34106823701ae 0x8c0108219002e) (w 0x47402d822a8047 0x8410c8023001a 0x8ec1ab4017802e 0x5e00b80528047))) (q (q (w 0xf3c1fe81a70099 0xdbc16c82d70792 0x16404c802b0302 0xe340c981df049e) (w 0x3411b836b073e 0x622015c20d00ca 0xae006802b041a 0x43c1f1803504e5)) (q (w 0x3f402e810b004a 0xea41b6812d0046 0x2640f082370746 0x3411b83a30032) (w 0xac1c88021070a 0x8340a681888047 0x8c022800d0036 0x78416581988037)))) (q (q (q (w 0x47c0cf8185013a 0x5c187804b0006 0x3411b83a30032 0x8c02282190036) (w 0x9b400440238042 0x8c12682328013 0x13a012c00d046e 0xe241338007012a)) (q (w 0x8dc01083830026 0x8c0eb800d0376 0x934007811f002e 0x1e012800d0046) (w 0x34010823b0699 0x8d408983a6801f 0x3c106811f046e 0x1e0068007004a))) (q (q (w 0x8dc00380150051 0x1e0118017001a 0xeca007c24d06c5 0x5418782350226) (w 0x841c2800f023e 0x3400b8023000e 0x3e04b8046800f 0xe8c001803d00c5)) (q (w 0x841c2800d046e 0x1c1c8805106f6 0x6440bb40138036 0x76c05a8111004e) (w 0xb641db8171014e 0xa2c0cd82bb059a 0x36c02440018002 0x4d416f800101c2)))))) (q (q (q (q (w 0x66c07e806701aa 0x10401b8277023e 0x5241d9815f0022 0xdb411b83a30032) (w 0xe141bd80510752 0xe44009800d0042 0x152000c01b000e 0x460d181450066)) (q (w 0x5c00480430016 0x4006826d000e 0x1c006805706ba 0x4c401783528017) (w 0xd8413680090086 0x410682370062 0x2c00e800d002e 0x4e13680428017))) (q (q (w 0x3a00ac00700f9 0x83411b836b073e 0x74005800d002a 0x59411a83a6801f) (w 0xc340e080ab000a 0x3c00a820d046e 0x5c000800b003a 0x2041ab4005801a)) (q (w 0x22005c3630026 0x2c1d9826d0022 0x1c1bd812306c6 0x140068021070a) (w 0x141158001002e 0xdb402f4001801a 0x411580030752 0x1c002838506f6)))) (q (q (w 0xe12000c00d0042 0x410b83a30486 0xec00040038582 0x1ea001c2450006) (w 0xf140008003047a 0x6000820f0002 0x1ac101802d0409 0x403581070002)) (q (w 0x8dc10683968003 0x16000839a8007 0x1400f83b1042a 0xe72003c217000b) (w 0x400380050006 0x50426 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2695636 : (runProg 5 (evenMask 217) (s2695636,get4 s2695636 0) p2695636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h52 h58 h59 h62 h64 h79 h92 h120 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695636 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z2588 u113 113) u116 116) u122 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z615 u92 92),Z3331,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1310 u28 28) u58 58),Z3902,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u101 Z1898 101),Z4125,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R u65 Z116 65),(R u62 Z2768 62),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z790,Z3564,Z790,Z790⟩,⟨(R u62 Z1515 62),Z3960,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2138 u44 44) u58 58),Z4149,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨Z479,(R u123 (R u121 Z3038 121) 123),Z479,Z479⟩,⟨Z929,Z3670,Z929,Z929⟩,⟨Z1583,(R Z4031 u20 20),Z1583,Z1583⟩,Z2268⟩,⟨⟨Z528,(R (R Z3232 u59 59) u64 64),Z528,Z528⟩,⟨(R u85 Z1109 85),Z3833,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u36 Z1723 36),Z4072,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u15 Z2389 15)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u52 (R u36 Z2650 36) 52),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z720,Z3341,Z720,Z720⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z3917,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1936 101),Z4132,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z175,Z2814,Z175,Z175⟩,⟨Z815,Z3572,Z815,Z815⟩,⟨Z1529,Z4000,Z1529,Z1529⟩,⟨(R (R Z2167 u105 105) u122 122),(R Z4154 u120 120),(R (R Z2167 u105 105) u122 122),(R (R Z2167 u105 105) u122 122)⟩⟩,⟨⟨Z497,Z3052,Z497,Z497⟩,⟨Z1018,Z3713,Z1018,Z1018⟩,⟨Z1609,Z4047,Z1609,Z1609⟩,(R u62 Z2335 62)⟩,⟨⟨Z541,Z3297,Z541,Z541⟩,⟨(R u85 Z1156 85),Z3866,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R Z1761 u100 100),Z4088,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u15 Z2400 15)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u52 Z2658 52),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u15 Z780 15),Z3434,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨(R (R Z1365 u28 28) u59 59),Z3944,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u36 Z2022 36),(R Z4137 u120 120),(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u57 Z2928 57),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z820,Z3614,Z820,Z820⟩,⟨Z1553,(R Z4009 u120 120),Z1553,Z1553⟩,⟨(R (R Z2193 u44 44) u59 59),(R Z4162 u120 120),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩,⟨⟨Z501,(R u62 (R u57 Z3111 57) 62),Z501,Z501⟩,⟨(R (R Z1040 u92 92) u116 116),Z3722,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1646,Z4057,Z1646,Z1646⟩,(R u62 Z2345 62)⟩,⟨⟨Z548,Z3317,Z548,Z548⟩,⟨Z1197,Z3875,Z1197,Z1197⟩,⟨Z1782,Z4097,Z1782,Z1782⟩,(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 (R u21 Z2710 21) 37),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z784 15),Z3521,(R u15 Z784 15),(R u15 Z784 15)⟩,⟨Z1500,Z3953,Z1500,Z1500⟩,⟨Z2052,Z4143,Z2052,Z2052⟩⟩,⟨⟨Z471,(R u123 (R u121 Z3028 121) 123),Z471,Z471⟩,⟨(R u85 (R u65 Z868 65) 85),Z3620,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u15 Z1563 15),(R Z4024 u20 20),(R u15 Z1563 15),(R u15 Z1563 15)⟩,Z2259⟩,⟨⟨(R u15 Z519 15),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3759,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4062,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2379 u126 126)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z3322,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1222,Z3882,Z1222,Z1222⟩,⟨(R u37 (R Z1888 u5 5) 37),Z4117,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,(R (R Z2461 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z2589 u113 113) u116 116) u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z616 u92 92),Z3333,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1311 u28 28) u58 58),Z3903,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4126,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u65 Z128 65),Z2776,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z792,Z3566,Z792,Z792⟩,⟨(R u62 Z1518 62),Z3984,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2140 u44 44) u58 58),(R Z4150 u120 120),(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩,⟨⟨Z486,(R u123 (R u121 Z3039 121) 123),Z486,Z486⟩,⟨Z956,Z3707,Z956,Z956⟩,⟨Z1584,Z4039,Z1584,Z1584⟩,(R u101 Z2311 101)⟩,⟨⟨(R u15 Z530 15),(R (R Z3233 u59 59) u64 64),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u85 Z1111 85),Z3835,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u36 Z1726 36),(R Z4075 u120 120),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2390⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u52 Z2652 52),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z730 15),Z3352,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z3929,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1937 101),Z4133,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z178,Z2863,Z178,Z178⟩,⟨Z816,Z3574,Z816,Z816⟩,⟨Z1537,Z4002,Z1537,Z1537⟩,⟨(R (R Z2168 u105 105) u122 122),(R Z4155 u120 120),(R (R Z2168 u105 105) u122 122),(R (R Z2168 u105 105) u122 122)⟩⟩,⟨⟨Z498,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z498,Z498⟩,⟨Z1027,Z3716,Z1027,Z1027⟩,⟨(R (R Z1628 u28 28) u64 64),Z4054,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u62 Z2341 62)⟩,⟨⟨Z542,Z3300,Z542,Z542⟩,⟨(R u85 Z1157 85),Z3868,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u36 Z1770 36),Z4089,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u15 Z2401 15)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u52 (R u36 Z2659 36) 52),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z781 15),Z3437,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R (R Z1388 u89 89) u92 92),Z3950,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u36 Z2028 36),Z4138,(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩,⟨⟨Z459,(R (R (R u57 Z2929 57) u58 58) u59 59),Z459,Z459⟩,⟨Z822,Z3615,Z822,Z822⟩,⟨(R u15 Z1559 15),(R Z4010 u120 120),(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R (R Z2194 u44 44) u59 59),(R Z4164 u120 120),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩⟩,⟨⟨Z505,(R u62 (R u57 Z3112 57) 62),Z505,Z505⟩,⟨(R (R Z1041 u92 92) u116 116),Z3724,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨(R Z1655 u92 92),Z4058,(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u62 Z2346 62)⟩,⟨⟨(R Z564 u79 79),Z3318,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1213,Z3876,Z1213,Z1213⟩,⟨Z1785,Z4098,Z1785,Z1785⟩,(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 (R u85 Z2736 85) 101),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z786 15),Z3524,(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R u62 Z1507 62),Z3954,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2067 57),(R Z4144 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z473,(R u123 (R u121 Z3029 121) 123),Z473,Z473⟩,⟨(R Z906 u20 20),Z3653,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u15 Z1569 15),(R Z4025 u20 20),(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2261⟩,⟨⟨Z520,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z520,Z520⟩,⟨(R u21 Z1083 21),Z3763,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4064,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2383⟩,⟨⟨Z600,Z3325,Z600,Z600⟩,⟨Z1225,Z3883,Z1225,Z1225⟩,⟨(R u101 Z1890 101),(R Z4120 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z2591 u113 113) u116 116) u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z617 u92 92),Z3337,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1335 u89 89) u92 92),Z3907,(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩,⟨(R u37 Z1907 37),(R Z4129 u120 120),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z2803 u120 120) u126 126),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z793,Z3569,Z793,Z793⟩,⟨(R u62 Z1519 62),Z3996,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2141 u44 44) u58 58),Z4151,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩,⟨⟨Z488,(R u123 (R u121 Z3040 121) 123),Z488,Z488⟩,⟨Z967,Z3708,Z967,Z967⟩,⟨Z1588,Z4043,Z1588,Z1588⟩,Z2329⟩,⟨⟨(R u15 Z531 15),(R (R Z3234 u59 59) u64 64),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1129,Z3860,Z1129,Z1129⟩,⟨(R u36 Z1727 36),Z4084,(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R u15 Z2392 15)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u52 (R u36 Z2653 36) 52),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z777,Z3432,Z777,Z777⟩,⟨(R (R Z1363 u28 28) u59 59),Z3933,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u101 Z1986 101),Z4134,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨Z181,(R u57 Z2924 57),Z181,Z181⟩,⟨Z818,Z3578,Z818,Z818⟩,⟨Z1538,Z4003,Z1538,Z1538⟩,⟨Z2170,Z4157,Z2170,Z2170⟩⟩,⟨⟨Z499,(R (R (R Z3104 u92 92) u116 116) u122 122),Z499,Z499⟩,⟨(R (R Z1037 u92 92) u116 116),Z3718,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨(R (R Z1629 u28 28) u64 64),Z4055,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2342⟩,⟨⟨Z546,Z3309,Z546,Z546⟩,⟨(R u85 Z1166 85),Z3873,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u36 Z1773 36),(R Z4095 u120 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2411⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u52 (R u36 Z2661 36) 52),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z782 15),Z3488,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u21 Z1449 21),Z3951,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u36 Z2029 36),Z4140,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩,⟨⟨Z462,(R u123 (R u121 Z3026 121) 123),Z462,Z462⟩,⟨(R u21 (R u1 Z836 1) 21),Z3616,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1560,Z4011,Z1560,Z1560⟩,⟨(R (R Z2195 u44 44) u59 59),Z4166,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩,⟨⟨Z512,(R u57 Z3118 57),Z512,Z512⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3756,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1657 u92 92),Z4059,(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R u62 Z2348 62)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z3319,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1216,Z3880,Z1216,Z1216⟩,⟨(R u36 Z1822 36),Z4115,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2459 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u62 Z2764 62),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z787 15),Z3525,(R u15 Z787 15),(R u15 Z787 15)⟩,⟨Z1512,(R Z3957 u120 120),Z1512,Z1512⟩,⟨(R u57 Z2076 57),Z4145,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨Z475,(R u123 (R u121 Z3036 121) 123),Z475,Z475⟩,⟨Z923,Z3665,Z923,Z923⟩,⟨(R u15 Z1572 15),(R Z4027 u20 20),(R u15 Z1572 15),(R u15 Z1572 15)⟩,Z2262⟩,⟨⟨Z522,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z522,Z522⟩,⟨(R u85 Z1103 85),Z3810,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z4068,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2387⟩,⟨⟨(R Z612 u92 92),Z3327,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u57 Z1239 57),Z3885,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u101 Z1891 101),Z4121,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u52 Z2648 52),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z668 u69 69) u79 79),Z3339,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z3914 u120 120),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨(R u37 Z1911 37),Z4130,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R Z162 u20 20),Z2811,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z797,Z3570,Z797,Z797⟩,⟨Z1527,Z3998,Z1527,Z1527⟩,⟨(R (R Z2166 u105 105) u122 122),Z4153,(R (R Z2166 u105 105) u122 122),(R (R Z2166 u105 105) u122 122)⟩⟩,⟨⟨Z495,(R u123 (R u121 Z3041 121) 123),Z495,Z495⟩,⟨Z969,Z3710,Z969,Z969⟩,⟨Z1606,(R Z4046 u120 120),Z1606,Z1606⟩,(R u62 Z2332 62)⟩,⟨⟨Z532,Z3296,Z532,Z532⟩,⟨(R u21 Z1144 21),Z3861,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R Z1760 u100 100),Z4086,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u15 Z2395 15)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u52 (R u36 Z2655 36) 52),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z778 15),Z3433,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z3936 u120 120),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u36 Z2016 36),Z4136,(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩,⟨⟨(R u1 Z408 1),(R u57 Z2925 57),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z819,Z3579,Z819,Z819⟩,⟨Z1540,Z4004,Z1540,Z1540⟩,⟨(R (R Z2191 u44 44) u59 59),Z4160,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩,⟨⟨Z500,(R u62 (R u57 Z3106 57) 62),Z500,Z500⟩,⟨(R (R Z1039 u92 92) u116 116),Z3719,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨(R (R Z1632 u28 28) u64 64),Z4056,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u62 Z2343 62)⟩,⟨⟨Z547,(R (R Z3311 u120 120) u126 126),Z547,Z547⟩,⟨Z1182,Z3874,Z1182,Z1182⟩,⟨(R u36 Z1774 36),(R Z4096 u120 120),(R u36 Z1774 36),(R u36 Z1774 36)⟩,Z2435⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u52 (R u36 Z2664 36) 52),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z783 15),Z3517,(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R u85 Z1487 85),Z3952,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2031,Z4141,Z2031,Z2031⟩⟩,⟨⟨Z469,(R u123 (R u121 Z3027 121) 123),Z469,Z469⟩,⟨(R u85 (R u65 Z862 65) 85),Z3619,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u15 Z1561 15),Z4012,(R u15 Z1561 15),(R u15 Z1561 15)⟩,Z2256⟩,⟨⟨(R u15 Z518 15),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u85 Z1061 85),Z3758,(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨(R Z1658 u92 92),(R Z4061 u120 120),(R Z1658 u92 92),(R Z1658 u92 92)⟩,Z2368⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z3321,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1219,Z3881,Z1219,Z1219⟩,⟨(R (R u36 Z1840 36) u44 44),Z4116,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u62 Z2767 62),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z788,Z3563,Z788,Z788⟩,⟨(R u62 Z1513 62),Z3958,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2117,Z4148,Z2117,Z2117⟩⟩,⟨⟨Z478,(R u123 (R u121 Z3037 121) 123),Z478,Z478⟩,⟨Z924,Z3668,Z924,Z924⟩,⟨Z1580,(R (R Z4030 u20 20) u120 120),Z1580,Z1580⟩,Z2265⟩,⟨⟨(R u15 Z525 15),Z3211,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u85 Z1106 85),Z3817,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4069,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2388⟩,⟨⟨(R Z614 u92 92),Z3328,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u57 Z1242 57),Z3886,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u101 Z1894 101),Z4123,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2560⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2695636 ok2695636)
