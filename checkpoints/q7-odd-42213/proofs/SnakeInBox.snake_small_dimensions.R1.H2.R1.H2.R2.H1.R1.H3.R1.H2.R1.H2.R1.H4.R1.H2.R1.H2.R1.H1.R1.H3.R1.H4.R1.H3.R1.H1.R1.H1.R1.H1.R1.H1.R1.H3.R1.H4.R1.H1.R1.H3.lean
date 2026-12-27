import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2637238 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7449600047) (lf 69825498701911) (lf 3539321)) (node (lf 113811198713999) (lf 12685107355) (lf 1941739) (lf 116559507521576)) (node (lf 1253401) (lf 1035945575865442498) (lf 141304358756543) (lf 139653412798566)) (node (lf 1368227) (lf 1744981) (lf 3375425) (lf 1368227))) (node (node (lf 9463472261) (lf 97318524493969) (lf 1585320401457348640) (lf 85771570872336)) (node (lf 84672462880915) (lf 103916399665309) (lf 69826572574799) (lf 117659958689846)) (node (lf 1269787) (lf 7315628109) (lf 3449251) (lf 1269787)) (node (lf 30239321546759) (lf 1540282755446358038) (lf 3375445) (lf 30239321546759))) (node (node (lf 4765048839) (lf 103916265447573) (lf 130307497435301) (lf 10201464856)) (node (lf 83418980732527781374738436) (lf 69823216705591) (lf 2089209) (lf 16643981379)) (node (lf 8117414157133615939732) (lf 7449862223) (lf 3244321) (lf 8117414157133615939732)) (node (lf 10920688686960707141640) (lf 1810525) (lf 3211615) (lf 10920688686960707141640))) (node (node (lf 92919001325703) (lf 101717107974297) (lf 991335) (lf 11275624488)) (node (lf 117110136283269) (lf 1630403) (lf 8389615675) (lf 139652339056726)) (node (lf 6509830169) (lf 62128917192781) (lf 3309873) (lf 6509830169)) (node (lf 4094009381) (lf 123709890978005) (lf 3211631) (lf 4094009381)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 12913153249393756520526) (lf 3391869)) (node (lf 26940249612297) (lf 4094124085) (lf 68727060930637) (lf 126455112319016)) (node (lf 1261025489527685128) (lf 4765294601) (lf 141304224751841) (lf 16644923512)) (node (lf 88255274378863047984037892) (lf 1531270608053633044) (lf 3522881) (lf 88255274378863047984037892))) (node (node (lf 11074117765) (lf 3959857203) (lf 141302345441489) (lf 117657408552976)) (node (lf 46730922074131) (lf 139100905971885) (lf 110620845065368920025317422) (lf 12214689846)) (node (lf 12550643867) (lf 14027432077) (lf 3211529) (lf 12550643867)) (node (lf 88859811084653856798556166) (lf 119311441764505) (lf 3490133) (lf 88859811084653856798556166))) (node (node (lf 13355901063) (lf 103366241058964) (lf 1892455) (lf 98966515908636)) (node (lf 99516339626131) (lf 12819292335) (lf 2089191) (lf 126458065109076)) (node (lf 855771900466610318) (lf 14966989007) (lf 3211559) (lf 855771900466610318)) (node (lf 828755251310133384) (lf 68725718605909) (lf 3440993) (lf 828755251310133384))) (node (node (lf 92919001391241) (lf 101716973658265) (lf 925797) (lf 14362632278)) (node (lf 30238247673863) (lf 5704818693) (lf 1711436586065690716) (lf 15033303136)) (node (lf 10805813393) (lf 7583965201) (lf 3473717) (lf 10805813393)) (node (lf 12685025453) (lf 123709890928845) (lf 3457393) (lf 12685025453)))) (node (node (node (lf 1597587) (lf 1450033) (lf 15101321431) (lf 3539325)) (node (lf 7674638256168252850316) (lf 4094074909) (lf 110016824881924623630434348) (lf 123157382692916)) (node (lf 101715094446217) (lf 1477224662940811272) (lf 3187075) (lf 17046683760)) (node (lf 125906229469349) (lf 120960776315076) (lf 3195211) (lf 125906229469349))) (node (node (lf 13221798021) (lf 1482805) (lf 9445746397716005126304) (lf 136349106503696)) (node (lf 46731190542357) (lf 1135011022429913260) (lf 62129856946225) (lf 14228676692)) (node (lf 1286173) (lf 8707854109071898083468) (lf 3408153) (lf 1286173)) (node (lf 100616656707719) (lf 123709622493337) (lf 3424599) (lf 100616656707719))) (node (node (lf 1677795335) (lf 1396149973036711974) (lf 13208364209366475784230) (lf 117658213859356)) (node (lf 99516339658901) (lf 175926021685280) (lf 1892535) (lf 138552693194836)) (node (lf 999903581619536014) (lf 8781650092566125265038) (lf 3162411) (lf 999903581619536014)) (node (lf 1433773) (lf 53332555767837) (lf 3228003) (lf 1433773))) (node (node (lf 95118293049477) (lf 833265998702641304) (lf 991345) (lf 15436374118)) (node (lf 47832446984199) (lf 954875284410613892) (lf 140754468831452) (lf 15301738596)) (node (lf 15100813457) (lf 123709085556881) (lf 3408183) (lf 15100813457)) (node (lf 15906349229) (lf 139103322218653) (lf 3506547) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 7583703085) (lf 17114587355) (lf 3441023)) (node (lf 1543675923) (lf 8389107741) (lf 1067481769849749676) (lf 136351522422836)) (node (lf 7969714099905612644488) (lf 5436448837) (lf 3293443) (lf 7969714099905612644488)) (node (lf 125906229436549) (lf 990910679573102740) (lf 3342667) (lf 125906229436549))) (node (node (lf 2617319431) (lf 1387141674136125476) (lf 1876069) (lf 116558433779736)) (node (lf 29139004465157) (lf 8523341883) (lf 1007667) (lf 15435874371)) (node (lf 86322065875085) (lf 7449747535) (lf 3522841) (lf 86322065875085)) (node (lf 8486285992611741450374) (lf 1117012018962530456) (lf 3440987) (lf 8486285992611741450374))) (node (node (lf 1677860873) (lf 11437260579116744491030) (lf 6913040425) (lf 10469900316)) (node (lf 117110136316053) (lf 581699) (lf 16711884985) (lf 126458199326806)) (node (lf 53328528777241) (lf 62128917192783) (lf 3309867) (lf 53328528777241)) (node (lf 1417261) (lf 68725718556701) (lf 3457383) (lf 1417261))) (node (node (lf 9731956871) (lf 4094124083) (lf 893035) (lf 16643981347)) (node (lf 14429659287) (lf 6912925767) (lf 1720444884832075870) (lf 15772467302)) (node (lf 303139) (lf 6107603027) (lf 3522871) (lf 303139)) (node (lf 3288719399) (lf 1826911) (lf 3408249) (lf 3288719399))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 69825498701903) (lf 3187075)) (node (lf 11745222791) (lf 12819325083) (lf 1958123) (lf 117659019165736)) (node (lf 18143619751945) (lf 963883583311200390) (lf 1153061708313116862) (lf 917611)) (node (lf 1351717) (lf 51132995510293) (lf 3408193) (lf 1351717))) (node (node (lf 10000343173) (lf 97318390276241) (lf 1585320401457250336) (lf 10939924496)) (node (lf 1220629) (lf 139100906021045) (lf 69826572574767) (lf 123157516910646)) (node (lf 1270046982634954770) (lf 14027432133) (lf 3514795) (lf 1270046982634954770)) (node (lf 56628540153895) (lf 1540278906820018198) (lf 3391829) (lf 56628540153895))) (node (node (lf 10134560903) (lf 103366442524836) (lf 15839568036) (lf 136349643374616)) (node (lf 86321931657363) (lf 69823216672815) (lf 2040039) (lf 16644595832)) (node (lf 8117414157133615939724) (lf 7449731087) (lf 3178789) (lf 8117414157133615939724)) (node (lf 6789194545579406164104) (lf 53332555817045) (lf 3318163) (lf 6789194545579406164104))) (node (node (lf 84122371432581) (lf 136901614297269) (lf 8121016361) (lf 12215148598)) (node (lf 1237015) (lf 1613893) (lf 8523833435) (lf 125359358771296)) (node (lf 6509830161) (lf 53331750395921) (lf 3375413) (lf 6509830161)) (node (lf 7315234853) (lf 139103322218715) (lf 3285391) (lf 7315234853)))) (node (node (node (lf 1335431) (lf 11745419407) (lf 12913288357932669026382) (lf 3416479)) (node (lf 44533509398537) (lf 4094124061) (lf 68727060930605) (lf 11275206696)) (node (lf 1261025489527668744) (lf 663623) (lf 141304291885304) (lf 16912449643)) (node (lf 95119098552453) (lf 1531274456545656852) (lf 3547567) (lf 95119098552453))) (node (node (lf 13221601413) (lf 3557187603) (lf 9445746397716005191888) (lf 125353990062096)) (node (lf 29139004465171) (lf 139100905971869) (lf 140203773452495) (lf 12214730806)) (node (lf 14698127515) (lf 15906480325) (lf 3178773) (lf 14698127515)) (node (lf 100617059377319) (lf 136904298930391) (lf 3539285) (lf 100617059377319))) (node (node (lf 7305658333200028598407) (lf 846777897163456660) (lf 7449927751) (lf 100066027552796)) (node (lf 117108525670547) (lf 17114325167) (lf 2089175) (lf 15772319828)) (node (lf 999887088542466190) (lf 16040730831) (lf 3227943) (lf 999887088542466190)) (node (lf 828759099802157192) (lf 68725718605853) (lf 3490145) (lf 828759099802157192))) (node (node (lf 86321394720901) (lf 136901614280873) (lf 991333) (lf 15033720928)) (node (lf 47830433718279) (lf 125908377247941) (lf 1711436586065690684) (lf 136354475212896)) (node (lf 15100813469) (lf 62128917192721) (lf 3506485) (lf 15100813469)) (node (lf 15906250925) (lf 139103322218709) (lf 3482023) (lf 15906250925)))) (node (node (node (lf 873787397950718084) (lf 3288719401) (lf 140202833862863) (lf 3359103)) (node (lf 7674638256168252850312) (lf 8389107765) (lf 139104127590605) (lf 125356405981236)) (node (lf 119307280490633) (lf 12175328519692063703106) (lf 3195139) (lf 138555109113976)) (node (lf 125905424130181) (lf 120960776315028) (lf 3244363) (lf 125905424130181))) (node (node (lf 7231862348606289805445) (lf 33538661834789) (lf 9445746397715736690848) (lf 85772107743256)) (node (lf 29138736029701) (lf 1135011022429847708) (lf 13577312605488510795824) (lf 14362894422)) (node (lf 33537051025429) (lf 1695823) (lf 3424537) (lf 33537051025429)) (node (lf 127005875314855) (lf 136903762026649) (lf 3490135) (lf 127005875314855))) (node (node (lf 13745036271621) (lf 1396149973036711958) (lf 130857387475110) (lf 123155772080156)) (node (lf 117108525703317) (lf 175926021586976) (lf 1761463) (lf 139652204838996)) (node (lf 999903581216882830) (lf 1712209) (lf 3195179) (lf 999903581216882830)) (node (lf 1417379) (lf 68725987057741) (lf 3309923) (lf 1417379))) (node (node (lf 112710479093893) (lf 1116994424628740264) (lf 8121098281) (lf 1925283)) (node (lf 10268893331) (lf 1026932878448541828) (lf 140754468700348) (lf 136354743648356)) (node (lf 88521223381137) (lf 123159329751244) (lf 3424567) (lf 88521223381137)) (node (lf 15906218125) (lf 121510330736797) (lf 3539315) (lf 15906218125)))) (node (node (node (lf 4630585349) (lf 7583703081) (lf 9371954918371161194702) (lf 3473791)) (node (lf 1812111379) (lf 68723570810925) (lf 1135037413930401964) (lf 139650057355316)) (node (lf 7969822190145161576596) (lf 6241787981) (lf 3326211) (lf 7969822190145161576596)) (node (lf 8412490009117514285188) (lf 1761367) (lf 3359055) (lf 8412490009117514285188))) (node (node (lf 4764803079) (lf 1387141674136125460) (lf 59930162520101) (lf 117657945423896)) (node (lf 46732801187861) (lf 4228309039) (lf 811091) (lf 15436636262)) (node (lf 103914654638229) (lf 6375989319) (lf 3162395) (lf 103914654638229)) (node (lf 8486322024707295297670) (lf 6376104027) (lf 3490139) (lf 8486322024707295297670))) (node (node (lf 79790579942186610048679940) (lf 12819292327) (lf 8121098343) (lf 136349911810076)) (node (lf 99516339626117) (lf 680003) (lf 140754200232120) (lf 14362214486)) (node (lf 2214830097) (lf 53331750412305) (lf 3326251) (lf 2214830097)) (node (lf 3288703013) (lf 68725718491165) (lf 3178861) (lf 3288703013))) (node (node (lf 113809185431687) (lf 8254890043) (lf 909419) (lf 16644333688)) (node (lf 100615582834823) (lf 5839052807) (lf 1720444884832075838) (lf 15435956326)) (node (lf 319523) (lf 5704933395) (lf 3391803) (lf 319523)) (node (lf 4228259887) (lf 53332690034775) (lf 3424633) (lf 4228259887))))) (node (node (node (node (lf 1335429) (lf 12819243183) (lf 69825364451415) (lf 3219847)) (node (lf 13892706439) (lf 104466222637210) (lf 1941613) (lf 123156577386536)) (node (lf 1261025489527685140) (lf 1035941177349128326) (lf 141304359002337) (lf 1925232)) (node (lf 55528894341157) (lf 1531274456545771588) (lf 3440961) (lf 55528894341157))) (node (node (lf 11074084997) (lf 97318457409680) (lf 1585320401323032608) (lf 13087408144)) (node (lf 15944596496403) (lf 139100906021021) (lf 69826438291535) (lf 125356540198966)) (node (lf 1270064574820999186) (lf 14832771277) (lf 3547567) (lf 1270064574820999186)) (node (lf 56628540203047) (lf 1540282755446259734) (lf 3424597) (lf 56628540203047))) (node (node (lf 11208302727) (lf 103366442524820) (lf 15369535652) (lf 10940022812)) (node (lf 99516071190675) (lf 12819325111) (lf 2040023) (lf 123159530176596)) (node (lf 8117414157133615890572) (lf 100949364644900102929432590) (lf 3227941) (lf 8117414157133615890572)) (node (lf 828759099802173604) (lf 68725987057755) (lf 3375457) (lf 828759099802173604))) (node (node (lf 92918464454789) (lf 101717107875993) (lf 843817) (lf 1597603)) (node (lf 30238247673875) (lf 5704884293) (lf 8523833403) (lf 126458870415456)) (node (lf 10625756950164750401552) (lf 7584096337) (lf 3391797) (lf 10625756950164750401552)) (node (lf 7315365933) (lf 123709890977949) (lf 3309935) (lf 7315365933)))) (node (node (node (lf 1597575) (lf 12819226767) (lf 140202833862875) (lf 3441021)) (node (lf 6493974569610265067656) (lf 8389107771) (lf 68726792233005) (lf 136350717116456)) (node (lf 119307280507029) (lf 581641) (lf 141304291852512) (lf 16643981424)) (node (lf 125905692598437) (lf 121510599237829) (lf 3408201) (lf 125905692598437))) (node (node (lf 11074183301) (lf 3959873587) (lf 8302034753247350751392) (lf 126453501706256)) (node (lf 46732801122323) (lf 139100905906333) (lf 140203773255855) (lf 136351656640566)) (node (lf 12550627475) (lf 13758931085) (lf 3227925) (lf 12550627475)) (node (lf 96218610196615) (lf 123709622509721) (lf 3359063) (lf 96218610196615))) (node (node (lf 1122313) (lf 1499191) (lf 7449927719) (lf 13087506460)) (node (lf 117110136283283) (lf 4228358177) (lf 2089143) (lf 14227996756)) (node (lf 999903581619568790) (lf 14027448463) (lf 3309863) (lf 999903581619568790)) (node (lf 385069) (lf 53332555767885) (lf 3514795) (lf 385069))) (node (node (lf 95118293082253) (lf 136901614280857) (lf 8120999977) (lf 15302156388)) (node (lf 47832447000599) (lf 125907840311429) (lf 1711436586065559612) (lf 139653010145376)) (node (lf 10805780625) (lf 101553901350691461298487312) (lf 3522869) (lf 10805780625)) (node (lf 12684992677) (lf 123709890928797) (lf 3359091) (lf 12684992677)))) (node (node (node (lf 1089541) (lf 7583703087) (lf 15101321423) (lf 3383707)) (node (lf 7674638256168252833928) (lf 4094009373) (lf 139104127590573) (lf 126455917625396)) (node (lf 119309428007061) (lf 1794255) (lf 3227907) (lf 139654620758136)) (node (lf 99517413499013) (lf 118761551593620) (lf 3260747) (lf 99517413499013))) (node (node (lf 1105927) (lf 33538661834773) (lf 9445746396616225063072) (lf 10939990040)) (node (lf 46730922074117) (lf 1564735) (lf 1007715) (lf 15033983072)) (node (lf 51129505521685) (lf 5436465223) (lf 3473689) (lf 51129505521685)) (node (lf 127004935774343) (lf 136904298930329) (lf 3539287) (lf 127004935774343))) (node (node (lf 22541666164741) (lf 1396146124410372118) (lf 8121016421) (lf 125354795368476)) (node (lf 99516071190661) (lf 175925887369248) (lf 2039929) (lf 123159664394326)) (node (lf 1318945) (lf 6510223439) (lf 3244331) (lf 1318945)) (node (lf 1433763) (lf 68725987057693) (lf 3342691) (lf 1433763))) (node (node (lf 112711552966797) (lf 1116994424628740248) (lf 925737) (lf 917539)) (node (lf 10268893319) (lf 1630279) (lf 139104060407996) (lf 139653278580836)) (node (lf 123705863938201) (lf 114912791199888) (lf 3473719) (lf 123705863938201)) (node (lf 8707709976289488437388) (lf 139103053717661) (lf 3252619) (lf 8707709976289488437388)))) (node (node (node (lf 2483200005) (lf 7583703057) (lf 1843297) (lf 3506559)) (node (lf 1812127763) (lf 68723570810909) (lf 1957999) (lf 13087719478)) (node (lf 7969822190145161576584) (lf 6241755205) (lf 3350935) (lf 7969822190145161576584)) (node (lf 1368103) (lf 52232641372183) (lf 3457359) (lf 1368103))) (node (node (lf 1543626759) (lf 1387137825643986964) (lf 59930162274341) (lf 125354526933016)) (node (lf 46732801122309) (lf 8523341879) (lf 679987) (lf 917571)) (node (lf 6936696433977169445004) (lf 7449731143) (lf 3195163) (lf 6936696433977169445004)) (node (lf 1384489) (lf 104576584825608357357961242) (lf 3178845) (lf 1384489))) (node (node (lf 84122371432583) (lf 855785096552431766) (lf 925799) (lf 138548935098396)) (node (lf 117108525670533) (lf 811075) (lf 8523849851) (lf 136353804124246)) (node (lf 6509830173) (lf 6510223437) (lf 3178801) (lf 6509830173)) (node (lf 4094042157) (lf 105180088500219139439820828) (lf 3244397) (lf 4094042157))) (node (node (lf 11745239183) (lf 94905178124558541550665754) (lf 876643) (lf 98967321215016)) (node (lf 12282159251) (lf 56630687948871) (lf 1720444884831944766) (lf 136354877866086)) (node (lf 811043) (lf 6107619411) (lf 3440955) (lf 811043)) (node (lf 7449485359) (lf 69825498701915) (lf 3449251) (lf 7449485359))))) (node (node (node (node (lf 1597573) (lf 11879702671) (lf 69825364418639) (lf 3375485)) (node (lf 13892968591) (lf 1548349) (lf 68727060930661) (lf 125355600674856)) (node (lf 1261021641035644936) (lf 581701) (lf 141304358969569) (lf 16643981419)) (node (lf 55528894275589) (lf 1531274456545771540) (lf 3506497) (lf 55528894275589))) (node (node (lf 13221568645) (lf 3691421747) (lf 141302345474265) (lf 116557896908816)) (node (lf 29138736029715) (lf 103915996946589) (lf 69826438291503) (lf 126456051843126)) (node (lf 10537361555) (lf 15906513101) (lf 3383707) (lf 10537361555)) (node (lf 56628540137479) (lf 999917878962077846) (lf 3473749) (lf 56628540137479))) (node (node (lf 13355786375) (lf 101167217803412) (lf 129757741613220) (lf 92369446043676)) (node (lf 117108257235091) (lf 17114325179) (lf 2039991) (lf 125358553464916)) (node (lf 10403111055) (lf 14027448519) (lf 3309861) (lf 10403111055)) (node (lf 792726454291169416) (lf 53332555816989) (lf 3408225) (lf 792726454291169416))) (node (node (lf 92919001325701) (lf 136901614297241) (lf 8121098341) (lf 14228414548)) (node (lf 47830433718291) (lf 6778691653) (lf 2072701) (lf 15033262176)) (node (lf 10805813401) (lf 6510223377) (lf 3424565) (lf 10805813401)) (node (lf 11879686309) (lf 121510733455517) (lf 3342703) (lf 11879686309)))) (node (node (node (lf 1335443) (lf 16040452239) (lf 15101321435) (lf 3506557)) (node (lf 7674566190327676371080) (lf 4094074925) (lf 110016382146554406048989228) (lf 116560312827956)) (node (lf 101715631349909) (lf 565257) (lf 3162371) (lf 16912449648)) (node (lf 99517145063557) (lf 119311307415701) (lf 3162443) (lf 99517145063557))) (node (node (lf 13221666949) (lf 3691405331) (lf 9445746397716005191840) (lf 9664593936)) (node (lf 29139004497941) (lf 851282596235411612) (lf 1076488969238724782) (lf 138550679928886)) (node (lf 981886983818403986) (lf 15906480269) (lf 3375385) (lf 981886983818403986)) (node (lf 127005338443943) (lf 136904298930389) (lf 3408215) (lf 127005338443943))) (node (node (lf 22541666164743) (lf 34638307680279) (lf 61029808136231) (lf 116558702215196)) (node (lf 86321931657349) (lf 175926021685296) (lf 1892567) (lf 136353669906516)) (node (lf 999903581619568782) (lf 16040714383) (lf 3457321) (lf 999903581619568782)) (node (lf 10994736881380318609442) (lf 68725987057749) (lf 3539297) (lf 10994736881380318609442))) (node (node (lf 112710479126669) (lf 136901614182553) (lf 827433) (lf 15435874339)) (node (lf 47832446984211) (lf 125908377182341) (lf 1711436585126035516) (lf 126459138850916)) (node (lf 15100813465) (lf 123709085573265) (lf 3359031) (lf 15100813465)) (node (lf 12684992653) (lf 123709890863261) (lf 3391859) (lf 12684992653)))) (node (node (node (lf 1409359877) (lf 3288703017) (lf 17114603743) (lf 3408255)) (node (lf 1204243) (lf 8389107757) (lf 130307497500845) (lf 12080513076)) (node (lf 6789122479188201341064) (lf 1053962173398220994) (lf 3252619) (lf 139654889193596)) (node (lf 125906229502117) (lf 120960574849172) (lf 3293515) (lf 125906229502117))) (node (node (lf 1543577607) (lf 33538661720085) (lf 106993846205060452603936802) (lf 13087473688)) (node (lf 46732801155093) (lf 4228341815) (lf 1007699) (lf 15302418532)) (node (lf 88521223397525) (lf 6376005711) (lf 3490073) (lf 88521223397525)) (node (lf 100617059360903) (lf 1117015867454570708) (lf 3391835) (lf 100617059360903))) (node (node (lf 1677795333) (lf 1396149973036613654) (lf 843877) (lf 126454307012636)) (node (lf 117108257235077) (lf 565315) (lf 3080313) (lf 125358687682646)) (node (lf 2214830105) (lf 7583965263) (lf 3260715) (lf 2214830105)) (node (lf 1053944579064430754) (lf 68725718556749) (lf 3457381) (lf 1053944579064430754))) (node (node (lf 918828892453707908) (lf 4228358203) (lf 991273) (lf 1335408)) (node (lf 12282175639) (lf 5839118407) (lf 2089087) (lf 15435915366)) (node (lf 123705863938193) (lf 5839167571) (lf 3506487) (lf 123705863938193)) (node (lf 1433647) (lf 139103053652125) (lf 3375481) (lf 1433647)))) (node (node (node (lf 4630683653) (lf 91882494582086001678942224) (lf 1585320401457348688) (lf 3539327)) (node (lf 10134659219) (lf 95509714816837451367415836) (lf 69826572574823) (lf 116560447045686)) (node (lf 7969822190145161560200) (lf 7315497029) (lf 3416479) (lf 7969822190145161560200)) (node (lf 30239724216359) (lf 1540282755446358086) (lf 3178833) (lf 30239724216359))) (node (node (lf 2617434119) (lf 1387141674136010772) (lf 13134568224772871192612) (lf 126454038577176)) (node (lf 83417800140907063963435012) (lf 8523341871) (lf 1666398938913718322) (lf 1597552)) (node (lf 8117288054694580748428) (lf 5302181903) (lf 3293467) (lf 8117288054694580748428)) (node (lf 26940786663461) (lf 122060556427418) (lf 3277149) (lf 26940786663461))) (node (node (lf 92918464454791) (lf 101717107974313) (lf 7584145449) (lf 139648446742556)) (node (lf 117110136348821) (lf 1614019) (lf 8389615707) (lf 138552827412566)) (node (lf 2214797329) (lf 5436448785) (lf 3211569) (lf 2214797329)) (node (lf 7315267629) (lf 105181121531399715726917660) (lf 3342701) (lf 7315267629))) (node (node (lf 13892722831) (lf 12819341499) (lf 1007723) (lf 13087604776)) (node (lf 12282159239) (lf 56630687883271) (lf 1720444884026638398) (lf 138553901154406)) (node (lf 1351843) (lf 5839151123) (lf 3277117) (lf 1351843)) (node (lf 7449468967) (lf 53332690001999) (lf 3506553) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe7a38cc2f9073d 0x172217ec2fd07fe 0x92a2e4c5330bfa 0x65606d8195054e) (w 0xe8238dc4dd09f9 0x12dc27e471d86ee 0x54402483508e3f 0x1261028209082a)) (q (w 0x14bc29385ad0749 0x8ea1a8c1090413 0x16b2390c227016e 0x18542b747238c2a) (w 0x414129852f0e4b 0x1822393c0b7044e 0x1cae2e387298c16 0x13ea396c0ed0209))) (q (q (w 0x1c8c297472f893e 0x94a399c3a10e63 0x18642bb84fd0972 0x16c42d985210a46) (w 0x1cde25e83a08e6b 0xe1a39cc22704a5 0x1854309473b86ee 0x4a39fc6070e7b)) (q (w 0x8ea3a0c0f301ea 0x12f41488743815e 0x1d1e0b7811c8e8b 0x135c30986150bed) (w 0x1d2e06c83928e93 0x16423a6c60b0b05 0x18542e2474f8c0a 0x184e21186130ea3)))) (q (q (q (w 0x17b629385ed097d 0x1d4e134826d0d19 0x158a3aac5fd0acd 0x182c2d147578e4a) (w 0x16b23adc5c70eb3 0x1d761cf87518ea2 0x161c3afc5cd0b95 0x15923b1c4230ec3)) (q (w 0x17f42d247658e9a 0x1da625b84f88ecf 0x9bc34c476b873e 0x13f233ec7530cfa) (w 0x1414279476d857a 0x1dc622a86e28edf 0x160229ec6050a79 0x9bc32347738e4a))) (q (q (w 0x36432747758cb6 0x59c0a547778c92 0x1dee113823c8ef3 0x1df634c80d90d9d) (w 0x172c26b85230bfd 0x15642e185968b97 0x1daa3bfc1cf0626 0x13ca19fc33f0686)) (q (w 0x14742ad4343850e 0x182c2fc455b839e 0x1e0626b876b8aca 0x9723c1c71f073d) (w 0x6c402547858362 0x1e2615584f28f0f 0x1ddc06880d30d1d 0x1dde1fa83928d1f))))) (q (q (q (q (w 0x1d86211876105a5 0x15920f3c1e703ad 0x1b0c009478b8c16 0x9bc35646c38cf6) (w 0x17342b5478d84ca 0x1e4611e878f8b52 0x4a3c9c2270712 0xaac1224795824e)) (q (w 0x1e660d5825c8f2f 0xe223cdc5cd0b51 0x6040e4479d8f1e 0x17f42fd479f82fe) (w 0x17e23d1c5850f43 0xddc26b83890eb2 0x1e9e0ba81188f4b 0xe9a3d4c41702a1))) (q (q (w 0x138c27e47ab8822 0x1ebe25e83888f5b 0x10ca2acc559039d 0x1e223d8c16f082e) (w 0x1c7c1d047b387e2 0x19a435987408f6b 0x1dcc168474181f2 0x149c2b782548f6f)) (q (w 0x1ee62fe860c8adf 0x181a3ddc7650475 0xaf412847bd8e4a 0xaf43db82508f7f) (w 0x1d363a686088f6f 0x33c08f47c185a2 0xc4c3a785e08f87 0x16cc3c147c58952)))) (q (q (q (w 0x15dc29085230c32 0xaf420082510ae6 0x1f1e2fe85b08f07 0x1db41cf87c98c32) (w 0x10043c184b9097a 0x18642fe85728f07 0x1f2e27e82510ae7 0x15543e6c5f50a29)) (q (w 0xaa40eb47cf8002 0x1f342c942a38546 0x13b2154c3130002 0x13b23e6c51f0c12) (w 0x89c11c47d18e56 0x1f56200839e8fa7 0x110a3ebc2bd05a5 0x89c12847d98926))) (q (q (w 0xa9415681d68fb7 0xab628e851a854b 0x15dc28dc5cd0b65 0x16ce06482448a3b) (w 0x108427682cd0e35 0x14842e286070c32 0xe7c2d685b10a4e 0x149e1e784dd06ee)) (q (w 0x1f6a2d6c4dd09d1 0x2ec1c345b1857a 0xd9421147dd87a2 0x1f8639584248fbf) (w 0x8ea3aec75d0841 0xddc1cf47e38526 0x1f063e084ec8fcb 0x8ec3f3c76505a1)))))) (q (q (q (q (q (w 0x1fae1b284248fd3 0x1f4421047ed82c2 0x1fbe23a86da8fa3 0x147412a47f18d06) (w 0x1fd624584ea8fe7 0x12c427547f78526 0x14e629285388ff3 0x18323fdc2e70709)) (q (w 0x12dc1c347fd8ece 0x148c30685a909da 0x148e2b3856b0a42 0x145628b85150001) (w 0x12f429085a5070d 0x148c276823b0c1a 0x1a5a290c2930a2f 0x4a40a6456788ea))) (q (q (w 0x149e20085268b4b 0x13a2290c0b70a41 0x14942bc45a9863e 0x1496292856c8af3) (w 0x90a2b6c7cf039d 0xb8c22247cf832e 0x148c11d47ff8306 0x2dc400c4b90a47)) (q (w 0x14861e785210526 0x200e38884690de9 0xe1a2aac555039d 0x164c18948058ffa) (w 0xa9c15081d68b27 0x201e3a684ee8543 0x18241c284b709d9 0x17a22d1c51f0b46)))) (q (q (q (w 0x4ac1df45e98bd6 0x159430585309013 0x20360f682449017 0xa12407c58505a5) (w 0x172421242858252 0x125422148118216 0x205617183889027 0x1efc40bc4b909f9)) (q (w 0x206e3ac85309033 0x143e288850f0001 0x153a288c3d1070d 0x1cc41d1454f8bd6) (w 0x20761bb80ed0e5a 0xe8a40fc3d10841 0x206c08247f38fe6 0xb8c1c24821870e))) (q (q (w 0x209607481089047 0x1614299c5fd0a65 0x209e16981050bfb 0xc0a414c3770fa9) (w 0x17143ef430385c2 0x2cc02b810a8fbf 0x28c1e083929057 0x20be1778444905b)) (q (w 0x1f02418c4bd0745 0x13aa3e0c4dd057a 0x2cc08548338526 0x20de0938140906b) (w 0x13b241cc06d0121 0x1594304823b0972 0x180c29d451f8a3e 0x50403587948a77))))) (q (q (q (q (w 0xe361c7838d028a 0xe3e1d287510845 0x1b5a2b2c2ef0731 0x49c050446f88de) (w 0x19f23a8c0cb0c13 0x9b626a826d0ace 0xdca2b3c063011d 0x19f6049808d0652)) (q (w 0x148a3cac12b0281 0x8e2291c29d0176 0x1d3c2e047e78fce 0x1ac2b3474f8626) (w 0xac614082b08acf 0x96428ec51d0745 0x7b60f682b284b3 0x100441dc4dd0ed9))) (q (q (w 0x1d5e3ab823a907b 0x13b2291c3d90a45 0x2ec1ec873b0ffa 0x1f4049483f853a) (w 0x210e1ec83869083 0x20161ec880509d9 0x211e058884589ba 0x212625284a70efd)) (q (w 0x1762425c3f90865 0x121c27545d98bd6 0x175e2f585d6909b 0x91c122827f03d9) (w 0x213e068824a83db 0x17ee27687b90bf5 0x8e01180250495 0x1b623dcc1290281)))) (q (q (q (w 0x1b6a428c6c906ee 0x8140f3485385f2 0xab6156800083cf 0x91a42ac199048d) (w 0x162c2c4480d901a 0x162e26e84ec8b13 0xe4a423c377108d 0x2ec421485787d6)) (q (w 0x135c3d182d290b3 0x120e24184ae90b7 0xc12180c2e10601 0xb7c17842e185c2) (w 0xbce16f82f285e3 0x6e20ddc1810375 0x120424c41b98302 0x1206240849a860b))) (q (q (w 0x79a0cdc17f0335 0x11e424841e782fe 0x123e23c848e8923 0x12a20bdc17b0351) (w 0x11f421b41a988f6 0x5e60bc8188886f 0xcfa0b9c1730acd 0x11ec4244189880e)) (q (w 0x1261038048867f 0x2103c2df0719 0x144c000438d8a32 0x12662a881ce8003) (w 0x73a24dc553039d 0x15ec13e41cf8aae 0x9f62be827c8953 0xc4a257c58f0625))))))) (q (q (q (q (q (q (w 0x165418945138b22 0x15462cb83128a33 0xd12189c5990625 0x16741a245538b36) (w 0x155e2db83bc868b 0xef22b3c5bb0779 0x174421b43bd8b72 0x15f62ea84368af7)) (q (w 0x12fa21bc5d3086d 0x17cc25f458f8bde 0x12fe2f884be8b23 0x12a22a9c6150aa5) (w 0x182c2ab44a98c16 0x163e305858e8aaf 0x14da1a2c5eb0689 0x17342b345378b9a))) (q (q (w 0x126630184988acf 0x2257c603095d 0x181424d40018c0a 0x144e30285128937) (w 0x1512296c5f50a59 0x17d42a545458bea 0x15ee2fa857a8a97 0x14620e7c5e3039d)) (q (w 0x170c29f45198bc6 0xe362e1838c8a7f 0x4a2a8c5c30aa1 0x19fc00942df85be) (w 0x165e35b80128b2b 0x4a2ccc6b10025 0x1acc009459b8d7e 0x16de34e80128b3b)))) (q (q (q (w 0x4a2dcc6bb0025 0x1ad400945bb8c6e 0x173631280128b87 0xc5a009c64d0025) (w 0x199418b40118022 0x1e00383168ba3 0x1742006c00d062d 0x5f42be43178ce6)) (q (w 0x10de0be84368afb 0x16520bec17d0af5 0x19b42cb457b8cc2 0x165e33385988b2b) (w 0x16722ccc6770b35 0x198c2db459b8cd2 0x16de33885b88b3b 0x170a2dcc6350b75))) (q (q (w 0x188c2e645bb8cd6 0x4e32280128b87 0x15b2103c169040d 0x66a2b6c22b0452) (w 0x66e123880d004a 0x1c00680110d85 0x15e412945cd8e12 0x13ca2e9c61f0ba3)) (q (w 0x91a2eac30503e2 0xbe434a45e38322 0xdfc17d85148bd7 0x91a2f7c3a1074a) (w 0x119c38845f1831e 0xa6432444678dea 0x175427845f38526 0x17d639a871c8bab))))) (q (q (q (q (w 0x1db2301c7a309ad 0xb4121460589ca 0xdec1bc82a8805b 0x42c40d838a8553) (w 0x8ea305c3d10162 0x18563c587590f5e 0x145228bc8010a2d 0xff43d6462381ca)) (q (w 0xd641b083128c4b 0x18de064859686c3 0x94a04ec09d0249 0x19260728645845e) (w 0xf0c326c3fd0841 0x198e25e82528cc3 0x73e14f81cf0afd 0x1da14fc3c70c99))) (q (q (w 0x37c1c943c7865a 0x12e4128457f87ea 0x19960d082548c9b 0x199e03c806d0119) (w 0x1c2a311c0e90c45 0x19a623c847f09d6 0x13a2336c4dd1099 0x1384276467388fe)) (q (w 0x7ec0fe84fa8cff 0x12bc2ed84908d3b 0x193434e449188f2 0x167a326c1fb03f2) (w 0x7e412b459f895e 0x11e433946b183f6 0x19ce0ee84ee88f3 0x42a33fc28d0cfd)))) (q (q (q (w 0x180202ac055016a 0xd542c946b38a72 0x11fc23d84f88d6b 0x108c19c84f88d6f) (w 0xae416843398806 0xc601882de8d77 0x19ca35fc04f1049 0x5fc018467383be)) (q (w 0x1c2e20184fc8063 0x1aea3d1c4e509f5 0x85c2ac46bb851a 0xafc16942138426) (w 0x160439e84fc8f5b 0x20062c482d08f5f 0x42a3d7c7af05a1 0xb0c2ac45fd8bfa))) (q (q (w 0x212626e87d0904b 0x217620183fd0aa1 0x217e20183fd0b25 0x13fa40cc73d1031) (w 0xd8c21248618c3e 0x37c070801290c7 0x1604392825290cb 0x122c40382d490cf)) (q (w 0x3344324807852e 0x203e299880e90cb 0x912434c75b070d 0x137427c402d805a) (w 0x21b6037814490d7 0x912437c07d0121 0x232438c0df0542 0x172c210487380f2)))))) (q (q (q (q (q (w 0xbce19582f28b97 0x21d615d81a504a1 0x21de04980210121 0x135a43cc3230b99) (w 0x57440f487b8bf2 0x21fe068824490fb 0xe82440c61d09fd 0x6dc12e4883896e)) (q (w 0x13743e68616836f 0xf5414e871b0f9b 0x2216031811e87ab 0x1740b680f50239) (w 0x22262308688910f 0x1f723f0c7e109dd 0x11c434547dd8eb2 0x127c28d88809117))) (q (q (w 0x6242a948818e32 0x1cf439184a105ee 0x154e10181b88313 0x21523e7c2a70f9d) (w 0x1cac277488d81b6 0x1cae1e984890fd6 0x19ce14b867305a9 0x223e26e874909f5)) (q (w 0x17da448c0ed0745 0x94c26b88938e4a 0x8ea44bc227112b 0xbc1c94899844e) (w 0x564305489b8722 0x1f0e03387c28c17 0xe2a44ec1610209 0x1cd244fc0b107a2)))) (q (q (q (w 0x13ea450c401057a 0x185c30382cf0ff2 0xa4c2c785ed0b06 0x137416e82db044e) (w 0x100443e47f9857a 0x228e3c7823a90fb 0x2296281820f02a1 0x1d2a453c5f709ad)) (q (w 0x11c435e474b8762 0x21e04381509153 0x22ae13481910495 0x8ea456c4130a05) (w 0x105404348af8176 0x22c620b8502810f 0x4622e8c5d10b69 0x8606781450042))) (q (q (w 0x8ea3d9c5090f65 0x45a459c5ed0ac6 0x215a45ac16d00d2 0x8440e548b7875e) (w 0x22ee22e86b89173 0xa4c45ec86705a1 0x1b0426188ba917f 0x13ea454c6bd1152)) (q (w 0x5ac21748bb857a 0x89c15e82529183 0x231603087469187 0x1e0a463c0590211) (w 0x28c1ca47838346 0xa4411d48c98476 0x12e444a48cb844e 0x23360698776912b))))) (q (q (q (q (w 0x163a024c0490125 0x55c16848cf844e 0x13743a4876c91a3 0x23562ff84d691a7) (w 0x1202301c60305a9 0x103c1df48d783e6 0x236e0ab810491b3 0xb3a451c8a30711)) (q (w 0x10341df48dd857a 0xd241a58502881b 0x237e19183908697 0x1fd20a1c06f0285) (w 0x3b446147f5852e 0x238e0f8848091c3 0x12ca472c29309dd 0x15e443048e78bd2))) (q (q (w 0x23a640d810690c3 0xb42475c183088d 0x6d40e448ed82ba 0x23c61f5839091df) (w 0x23ce1f5850509e1 0x91a47ac16f0235 0x45a47bc191018a 0x97c2f148f982ea)) (q (w 0x23f614982d091f7 0x95247fc0b70e59 0x442cb49018e6e 0x1b2e365800d000e) (w 0x240e06280d50b2d 0xc0a482c1910485 0x13d2181c453099e 0x2f41564907854a)))) (q (q (q (w 0xf3c2d14909815a 0x4be141812e8b47 0xa0e23084710df5 0x1c94076873704a5) (w 0x9fc0eb490b8e46 0x15b62b6823a921b 0x46a097c12f0295 0x19940bc490f876e)) (q (w 0x15541c6854501e2 0x78c27746658ab2 0x83c1a784829223 0xa6c4888238841f) (w 0xe8a488c7290f16 0x15e439182550082 0x244e07886010bee 0x245615e84010f69))) (q (q (w 0x19be337845d0ce9 0x1ace26b86b30215 0x2356082853711a9 0x6ae0d582c904b9) (w 0x19d23b4c7690741 0x19ba33ac67908e2 0x65c409466f8986 0x19be33786748cf3)) (q (w 0x19d615e857309f5 0x1cea48bc32b05e1 0xd9c212473b879e 0x114c1a383029233) (w 0x3ec03081168607 0x24761da84da9237 0x8e248fc3f109e5 0xfd42794921850e)))))))) (q (q (q (q (q (q (q (w 0x1e063c082389247 0x10d2420c2211081 0x12dc3ea49258692 0xe1a19ac339066a) (w 0xb7421b44b78f1e 0x5f616e817c886f 0x235a16ec2dd0af9 0x364481457d865e)) (q (w 0x17c612f85f091af 0x23da46fc32511bd 0x99448d48f784d2 0x201e10c88069207) (w 0x22020c4c4070311 0xd5c0c448818802 0x118c23686ee8313 0xf0c1e6831288db))) (q (q (w 0x248e15589229237 0x5f2444c4771111 0x80413b8555067e 0x13a438d84f903ca) (w 0x163c2ab861d08f2 0x1c742d7851b0e52 0x22a411780ef0136 0x155204dc66f06ee)) (q (w 0x13e40f2820104ee 0x187423c84e90e36 0xe8c2d7851b0e52 0x14b428782fb01e2) (w 0x80633788a90a56 0x1c6c0f282771049 0x1ca430e847909d2 0xcfe33785af0a36)))) (q (q (q (w 0x1adc27481e50aa9 0x163c2f686170c0e 0x19bc12782770586 0x2fc09985668a5b) (w 0x163c23c82350626 0x13f430b861d0e52 0xbdc17c82dd0a5a 0xe34156833f073e)) (q (w 0x22a407880ed0a2a 0x48a100c66f0402 0x12842a883bd0266 0xb0c24c85db091e) (w 0x1c6c27c81e504ee 0x187429f847909d2 0x146c3e3833f0e52 0x26c100871d0b5e))) (q (q (w 0xba417383771152 0x17b204dc66f05ca 0x3bc12782ad05ba 0xe8438d82fb05f2) (w 0x22a4391873d073e 0x26c1c341338cde 0x4cc30385a109da 0x26e1bb82e705d2)) (q (w 0x179c16e84870351 0xb0c0f284bf0ab6 0xbdc17c824f04ee 0x13e435b84e909da) (w 0x183c1cf83a10e36 0x16843cd87230e7a 0x19bc1bb809b070a 0x1c9439189008137))))) (q (q (q (q (w 0xdfc07383a28267 0xee4217420185f2 0x414398871c846b 0x13b43fe8842849f) (w 0x94219fc4b9097a 0xe8213bc27704f2 0x1704205427981ce 0xbe41d1440b8a26)) (q (w 0x3bc1178254890f 0xf5c2d48384845f 0x2fa25fc7290eb2 0x2fe337850f0a56) (w 0x1bc2274c0d51109 0x10ba296c47108d6 0x3c405f4557924a 0x135a05fc0ed01de))) (q (q (w 0x219c16745678bf6 0x170615e82270b53 0x50410681ef1219 0x7be0a68779027e) (w 0x836271840509f1 0x13ea0a5c1710295 0x101c3bf45e7912a 0x1a2fdc66f080a)) (q (w 0x1082398c37106de 0x143a18dc4230636 0x19bc000450f8cde 0xaa633782a88003) (w 0x1452156c66f0559 0x19bc1c645158cde 0x15663378558871b 0x15522adc66f0ab5)))) (q (q (q (w 0x19bc24c45558cde 0x126e337849a8933 0x1dfa2f7c66f0bdd 0x19bc109477f8cde) (w 0x73e33781ce8427 0x15b2311c66f0c45 0x19bc484456d8cde 0x19963378664904b)) (q (w 0x1a9a337c2930b15 0x219e26388438986 0x221631f80690c59 0x225632083b30d99) (w 0x240606180cf0d85 0x24261c6854d02f5 0x187a486c38d0ab1 0xe342a348019002))) (q (q (w 0x130c380454782f2 0x3b412749258982 0x249e1568312849f 0x24a641f84b90a45) (w 0x7c60f981f10289 0x7ce25785bd07b9 0xb8626782e1074d 0x8e411d801d0a8d)) (q (w 0xf7612f8242874f 0x151e1ff83fb0b25 0x2152495c1fd0351 0x22ba496c0d504c2) (w 0xb9449348af8522 0x89c0768252925f 0x1374200809a9263 0x47404f811e8137)))))) (q (q (q (q (q (w 0x24ce0d187da813f 0x41a49ac4dd0e5d 0x35c08f49378a72 0x24ee17a84529273) (w 0xe9249ec0ed0265 0x12f4448493f81da 0x33c08b425584aa 0x250e063811a9283)) (q (w 0x7e1c2801f017d 0x2fe20088a10749 0x1c1219bc337124d 0x1c26261870908e2) (w 0x18042fb85791031 0x3b433188909033 0x17dc39186010af2 0x251607b825c8cc7))) (q (q (w 0x1c14384845d0df1 0x1c163b282ce8df3 0x22d2384c16105a5 0x1de24a3c0c301e6) (w 0x45c09c81490a02 0x140603c80f5011e 0x13fa3bcc4dd09d5 0xaf445087370ba6)) (q (w 0xe9a4a4c40101da 0x24cc11d82530132 0x1fd442681a7044e 0x15e426e82930b62) (w 0x185c394861f0a4a 0x16c2499c2bd126a 0x113c3e54935833a 0x100445080bf0e6e)))) (q (q (q (w 0x2fe07682bd1292 0x1f2e1b28401083d 0xb521c2c3770709 0x1cdc2e945fd8bfa) (w 0xaf4076883b0e6a 0x1cd617383888ba7 0x94249fc401127d 0x129427c4949845a)) (q (w 0xb9c30a44a58806 0x167c1b644f9816e 0x167e07e875086db 0x15c02880010abd) (w 0xd9420f4751843e 0x39c07582ac9297 0x253e17187a4929b 0x95247ec16111f9))) (q (q (w 0xee076803b0072 0x9560bd849b0a91 0xae615f82b90ab1 0x159215fc377097d) (w 0x67412b44bf81ba 0x2506033894092a3 0x1452431c3d310c5 0x6fc3ed495381e2)) (q (w 0x9c17841bf859e 0x255e05e851492ab 0x101c1cf833d10d5 0x14642df83de867b) (w 0x16fe1bb87348a33 0x41a4acc4e109d5 0xddc1c483a30612 0x256614689588613))))) (q (q (q (q (w 0x256e17482f7124d 0x17b623f847d0bd9 0x12ba025c0790095 0xc741ef85bd05ee) (w 0x16f62a8843687bf 0x25761eb83c90b25 0x256e17282fb12b5 0x75a322c0ef0c89)) (q (w 0x1be415241d78df2 0xa8637c82a0854b 0xa8a0f3c6f903cd 0x1be400342a38df2) (w 0x3637c800c800f 0x21c2008c6f90021 0x1be448348718df2 0x1cc637c8730920f))) (q (q (w 0x9720f7c6f903dd 0xaec2ac46f981fe 0x4400685b692bf 0x89c4894961800e) (w 0x258e0c884449227 0x75a4b2c17f048d 0x4bc0a849678596 0x8e2097c0f5010a)) (q (w 0x76c16749698972 0x15624b5c239074e 0x13b24b6c289051e 0xbec1d1496992d2) (w 0x83c0a8496f81e2 0x75c26482c70a06 0xb2e16588a4841f 0x140e32080b70d2d)))) (q (q (q (w 0x194a107c2cb041d 0x232452c16702de 0xa94279497180fa 0x1e1607d878492e7) (w 0x504036812903ad 0x5e24bac2a5028a 0x6441ee49778a86 0xb2416281d687bb)) (q (w 0x25ee09381ee92f3 0x18cc06480db0b71 0xa3c0c282388c67 0x25f603e808e830b) (w 0x1ee615287b903ad 0x45a37cc1b10df1 0x25ea4bfc06101ea 0x7fc0bd497b81e6))) (q (q (w 0x24be174892e83ff 0x260607e80ff0b75 0x260e05480b50559 0x92216bc2d7125d) (w 0x128c27d492f8542 0x25ee007897a930b 0x28c05d88a5022d 0x261e0f18238914b)) (q (w 0x5e21e1c3c312b5 0x78611e823b03c2 0x7fe3ed81ff09fd 0x1b0a4c4c0f711e9) (w 0x190a4c5c0ff01fa 0x46a4c6c65b0162 0x21a24c7c175076a 0x21a61bb887d07a2))))))) (q (q (q (q (q (q (w 0x201626e82991009 0x7b612282a303d9 0x1a5248fc509123d 0x63440949918986) (w 0x3cc07a86c29027 0x23a647483889327 0x26561b783710b99 0xddc1c4881b0e59)) (q (w 0x206e0b189188e5b 0x208248cc4150b99 0x228438e499782ae 0x146c18449998802) (w 0x15c42bb87590a6e 0x199e02f86669337 0x2412427c2ab109d 0x7240e582030546))) (q (q (w 0x267617c881c920b 0x120204dc3cf0135 0x110a4cfc4430656 0x23bc37749a1922e) (w 0x21f43ad87fa9347 0x21f61bb865907a2 0x24123adc75b0f95 0x7123cfc1910f3e)) (q (w 0x1cba3e5c1af0442 0x2422397c4870f92 0x25bc27d80570946 0x14e4391873d020e) (w 0x128e07685ab0b42 0x128a482c9370b69 0x192412982570972 0x16ac2bc80ed057a)))) (q (q (q (w 0x2c43d986548947 0x110c0178916926f 0x245e123802f888a 0x422333c2230ccd) (w 0x49c0a7403b8076 0x269e0768998934b 0x26a61f283ef0021 0x26ae1bb84a30711)) (q (w 0x1cb6396895b1039 0x16410e880f0211 0x146418e89aa901f 0x141438a84070e5e) (w 0xddc0aa8157085e 0xf04375871301da 0x1c3439683bb07f2 0x266c32482530972))) (q (q (w 0xee432180ed037a 0xc761dd83810736 0x17aa396c21505a5 0x168439188910986) (w 0x1cbe0af880e8bd7 0x245a407c3f11181 0x1304388481d8322 0x26760ab899c9337)) (q (w 0x1f9240ec26b1039 0x101c17b883b0f92 0x26ae03085988f93 0x114a4d6c0f30b31) (w 0x12c441949af893a 0x1cde39b823a9363 0x26ce2c4852512d5 0x1c8c29b879b0611))))) (q (q (q (q (w 0x3b439085630ad6 0x26d605d88688613 0x25023c7c78f115d 0x80c0dd49b782ce) (w 0x26e60e581c90377 0x1dfa4ddc57d0289 0x21624dec3d70792 0xb1c2d2478f8f1e)) (q (w 0x162c39f883c8b4b 0x16410e85fc8e7f 0xa4c184485982be 0x230620b88c08613) (w 0x196a4d7c2f5135d 0x1c743e185af0fba 0x1f0e1bb80e31326 0x1c9439e854903fd))) (q (q (w 0x8f417485630002 0x1f7615e82270f26 0x26fe0b1821d05a5 0xe241c383df0745) (w 0x1e2c3ac851b115e 0xddc12985710aee 0x174438e43df844e 0x58c3b189be8ba3)) (q (w 0x113c0ff436b86d6 0x1c8c39e882909fe 0x17142bc85b103ff 0x15240ff49bf8b9e) (w 0x61c2bc80010b62 0xe243c985ab0b42 0x3bc07882bd06ee 0xbfc3f941ff9332)))) (q (q (q (w 0x59c32d42ff834e 0x7fa3f9c715136a 0xadc4af41ff85ce 0x101415e83de92bf) (w 0x228c143814487bf 0x270617882e30056 0x196c05d84b7115d 0x203a25bc3c107e2)) (q (w 0xe6c1c083f90772 0x1c82407c6eb0202 0x174416685b50a4a 0x89c05b824f0e3a) (w 0x202c47f424f81da 0x1c761138157115e 0x1c7432d880f049d 0x156c14787208e3b))) (q (q (w 0x246c15b82bb0f16 0xffc39388210a62 0x230a390c161113a 0x203e2da87278af2) (w 0x60c2bc89350391 0x20861c487930b56 0x130c26d83b50dc9 0x3c440748ff84de)) (q (w 0x131c353480f92de 0xb9c15682dc926b 0xb7645188b305d2 0x1c820ffc40103fd) (w 0x93c05b88a906ee 0x3c417f472181da 0xe1c1e1838885ff 0x15ac391879b0faa)))))) (q (q (q (q (q (w 0xe1a1e1c3770ac6 0x1d6c1c347918f22 0x2414243475b86ee 0x2416292823e9167) (w 0x1c32041c08303ad 0x271637989c388d2 0x191e32384730cb1 0x26ba239c4730e21)) (q (w 0xb1c4b349c7833a 0x1e0e17c8782858f 0x1efc24e819d08a5 0x1f5440b84ff05ea) (w 0x16842bc87230e7a 0xbd615e84010b56 0x146240bc3f10edd 0x5ac21a4519880e))) (q (q (w 0x99c07b811c92cf 0x27261c6896c84cf 0xfdc278419f833e 0x130c31f43f78926) (w 0x272e23286fa8927 0x1a224e6c4750986 0x273434584c308ba 0x175619385d4939f)) (q (w 0x272a4e8c27f055d 0x175427849cb88ea 0x274e10a896c8bab 0x8ea4eac3f112e5) (w 0x1c1611382bd0e0a 0x275e38684750d19 0x17436149d9939e 0x277623a870c93b7)))) (q (q (q (w 0x1e121e3c02b078d 0xb6c154478584ca 0xcfe1ec833e8553 0x4ba4adc2d912b5) (w 0x59c0f740098012 0x7b64b281ec825f 0x9120f7c1690a01 0x136a280c2ab01be)) (q (w 0x199a4efc509075e 0xc54004466782d2 0xc56061897a8013 0x265a0f7c05d03dd) (w 0xaac43f497b81da 0x21f643e86e890ff 0x210e355845d1085 0x164243ec87d0de1))) (q (q (w 0xf7c2bc847f08fa 0xddc113824f1262 0x3b44cc88a9057a 0x1c8c1868890849f) (w 0xb9c39a88e90b42 0x1902186c0ed06ee 0x1174492447d88ba 0x224626087110b23)) (q (w 0x23a60af80590215 0x210a4cbc45710cd 0xc3c1c44843898e 0x264407683771166) (w 0x139c421824f0bd6 0x131c35545eb86ee 0x278626386a49167 0x11a434b81ff0dd1))))) (q (q (q (q (w 0x7fe0de88431152 0x19044f1c45d0925 0x22442f5826f13cb 0x130c37d49e7939e) (w 0x16c422684fe93d3 0x16d428d85790c3a 0x1a5c37484011052 0x210c15e89e905f2)) (q (w 0x60c4d18594889b 0x26dc3ee894700d2 0x38c07880ef0c56 0x26d42e8836b0caa) (w 0x6f41bb8693044e 0x11122cac401057a 0xbd61bb82f5102a 0xba4287854303c1))) (q (q (w 0x1bdc44283c31042 0x3bc3ee818305ea 0x89c2e8836b01e2 0xaf445481bd06ee) (w 0x22a42ca89910802 0xbc401388208b2b 0xe0422287d905c6 0x1f9420282d68ba3)) (q (w 0x1c8c0c4864512de 0x8f418385630e4a 0x89c2e881830f26 0x165437186e70d22) (w 0x279c4f2844d08ba 0x210c15e85eb06ee 0x7fe4e7889103fe 0x142420e88ff0925)))) (q (q (q (w 0x1136137891c860f 0x1424226847d060d 0x273c44885eb03fe 0x60c427865883ff) (w 0x6a40e68491087e 0x107c1e685130bc2 0x13fc17b830b096a 0x1f5431286b70eda)) (q (w 0xb9c273840110d2 0x171c2d385d70e7a 0xaf423484570eb2 0x1cd42d087231152) (w 0xc344f286e906ee 0x2074401899708d2 0x6a6260826b0702 0x1bc2173c4c30ddd))) (q (q (w 0x6a4183c2e708ba 0x18fa0d4c381103a 0xc2e4cb8457061a 0x18f4377899d0ca9) (w 0x130c3d9830b0d4a 0x6a428484c7089a 0xe044e781ff103a 0x7fe20789188353)) (q (w 0x1bf4185c45d0e19 0x10fe2668714861b 0xc3223ec1a91385 0x124e0d4849189a2) (w 0x1c7438a85050dd5 0x1c1c273824f0e42 0x124c356424f8352 0x1a64321824f096b))))))))) (q (q (q (q (q (q (q (q (w 0xbd4186424f8352 0x3bc1e1823d0306 0x89c38386c11332 0xc3217ac1a90de6) (w 0x144e38a83c38992 0x1a64375847d05ea 0xbd60d484930d5a 0xf7e15e83df0be9)) (q (w 0x11143ec802f1381 0x101428c45958702 0x1e4c3c887dd05ca 0xddc09885950306) (w 0x3c40778227037a 0x1dfa28cc4e707be 0x85427184e50312 0xb742b182e50432))) (q (q (w 0xa4445788a30e0a 0x3c422e85190cb6 0x139c38a83df01de 0x1c3420e87070d82) (w 0x89c25b847d0de6 0xddc34c84930d5a 0x276417a824f02de 0x132437e41898352)) (q (w 0x62416ec45d049f 0x1ab20c4c1a90e1a 0x6a425a42e58922 0x3b415e85f485eb) (w 0x6a417a86430e2a 0x46409389da87bf 0x34415581410042 0x21a43ad865b0782)))) (q (q (q (w 0xe041cd83b70312 0x18c40b6899901c6 0xf7c15e870d06d6 0x1c5437582f50802) (w 0x1f644aa40218352 0x11f60c889630f3e 0x11d4248c1a90e19 0xc74251838a8927)) (q (w 0x1e7c3a9864307be 0x1f6417182f1004e 0x1a340c8845d12c6 0x124423486f30926) (w 0x1c1c1bb838109ce 0xbd415e81890d82 0x8420e81a90e2a 0x9e2b7852e8043))) (q (q (w 0x840d482dd0921 0x11a423e86f28043 0x6a6095814c8313 0x195a16ec9370c79) (w 0x173217ac6950176 0x14cc01d431d86de 0x16042c287250e46 0x129c43088748077)) (q (w 0x25b44d943df857a 0x124622e899088fb 0x124e01080b70a06 0x8424989e30a05) (w 0x128e22e87108927 0x25044bf86090b6d 0xbd44cc816701c6 0x16d217ac0a30dca))))) (q (q (q (q (w 0x10043ea83df08fa 0xbfc15e87030dd2 0xe3422b845d044e 0x6f41bb82f905fe) (w 0x2f405688a913b2 0xbd442182270042 0x9bc01084c31086 0xbd644889d90926)) (q (w 0x58c1b389bf0845 0xf7e248869686cf 0x142422642f585ea 0xbd64ec849305ea) (w 0x11f632089a70dd1 0x124637189a70c79 0x200c248846908f9 0xbd41c084c1103a))) (q (q (w 0x278223ec84313b2 0xbd41c0881d132e 0x21fc43e449193b2 0x13041c0881d1006) (w 0x2074173846904d6 0x276417a847d0702 0x220422b86f085cf 0x124415e837705ce)) (q (w 0x13041c0881d1006 0x1b8a173c9d905ea 0x207417386e908d2 0xb9e4ec82f50702) (w 0x11f631f80b10cad 0x1ecc23e845705b9 0xe0440e8021089a 0xbd417385090986)))) (q (q (q (w 0x8542ad42dd93b2 0xd9c31842e78432 0x4641c680690a9a 0x266415e80e301e2) (w 0xbd636081bd0802 0x10043f987c3121d 0xedc37580a30e2a 0x2dc32183810736)) (q (w 0x132417a871486cf 0x1bac051878d02ce 0x1bf41c0839b076e 0x2b44ec870d08ba) (w 0x190c05d865b017a 0xb740108699016e 0xbd4264836685eb 0x117437e80210d32))) (q (q (w 0xbd616e89d90e1a 0x26341b3c2ab0491 0xbd40c481910ea6 0xe0438684690de6) (w 0x27640de80210146 0x16044b542f585ba 0x16c42b887250f16 0xaf4113890912da)) (q (w 0x7dc40783b7871a 0x1344356444d8f72 0x6f41bb844c88fb 0x2f4056867b0d82) (w 0x1bcc22e881307e2 0x5d4172870d08d2 0x2dc32180bb0cb6 0x28c4ec870705ea)))))) (q (q (q (q (q (w 0x113616e86990042 0x1134248c4c90e29 0xb74386845d0dfa 0x18c4194831c889b) (w 0x4ac1dc872f085a 0x5ac3868141028a 0x1c5415e85f507f2 0xaac1f880ed102e)) (q (w 0x97c321898d0d5a 0x28c1c0839b0ea6 0xb744ec81bd0042 0x1c32010c44d05ea) (w 0xe0422680210312 0x1a22010c2dd13b2 0x506236868708aa 0x62634284630dc9))) (q (q (w 0xb7622d84630d15 0x13fa17ac4771115 0x10043ea8819138e 0xc762fb873d0e46) (w 0xa443d287ff047d 0x135c30085250176 0xf8c207842e889b 0x115617a802087c7)) (q (w 0x1bba18ec2bd0639 0x1dc4372446d88c2 0x112e225839e8927 0x82236c46b08d9) (w 0x134414144a78a5a 0x1ba225bc021096b 0x11c435544ff88e2 0x1804292877b0a33)))) (q (q (q (w 0xb8c222818309ae 0x11c434b45338f4a 0x15be28c80208a9b 0x11c42c2c4c90e21) (w 0x135c1bb856f063a 0x8427f8021096e 0x14ca2b7c0210506 0x14ce01084a7096e)) (q (w 0x7dc26483b70e21 0x244c1f881750f72 0x19dc35586590a06 0x10e40de83770e06) (w 0x112426b88a90ade 0x12dc22684551026 0x2b40518021094e 0x842388533017a))) (q (q (w 0x8414180210a9a 0x844a78962876f 0x113622a84a7076e 0x190405883670cb1) (w 0x129c1db80a30322 0x1134010847108aa 0x19c03082de8043 0x23dc134879f12ca)) (q (w 0x258c22680a30042 0x861db84a708aa 0xdfc07387330209 0x826104810481cf) (w 0x1a321b3c4c313b9 0x1dda1b3c3670986 0x172408243b78196 0xb444e982d2889b))))) (q (q (q (q (w 0x3740a244558572 0x1cc404744a780d6 0x4fc0a3c12b028e 0x105403f8150896f) (w 0x81610281d680ff 0x140e26884c30d59 0x20ba299c2190571 0x5ac0a3456f8326)) (q (w 0xa542ac414780d6 0x14cc16a428b8516 0x138c1de453385a2 0x27221dec40506fa) (w 0xb3425c822b130a 0xa122acc23f047a 0x75c15282cf056a 0x5e43e582330432))) (q (q (w 0x15642a1818303c2 0x204c21c81bd0a1e 0x14cc0e6896c83c3 0x8ce1c681cd88aa) (w 0x140c142c4d10a31 0x140e238864088ab 0x3b426b87270c01 0x127449d86628a67)) (q (w 0x3b439e85e709ae 0x150e076872512a2 0x22622acc5330a99 0x14941298105059a) (w 0x135c30085790a72 0x1a6a166c0ed044e 0xb362ac82cd0992 0x11522acc543114d)))) (q (q (q (w 0xdfc48442cd859a 0x4cc4e387688b2b 0x50c18245a7927e 0x8840eb89070252) (w 0x32c41b41438446 0x1b0c04b81e0860b 0x7240e581b50286 0x8f41438183094e)) (q (w 0x1c3438381550476 0x196c261867b07d6 0x187c26182750c62 0x1c942bc878b0b02) (w 0x22a446188db0ae2 0x13411382cd049a 0x11540768105020e 0x7861b786ca8287))) (q (q (w 0x89c11d8287123d 0x236c2b8864f0f16 0x1640a186cf1186 0x3b4083805100ae) (w 0x41e22a8021059a 0x50e29787251185 0x41e22a80ed020e 0x3b444e84c30dd5)) (q (w 0xe841618594847b 0x22a4391890b0266 0x50c11e42c381da 0x115416680ed020e) (w 0xb52083c2cd0922 0x50e147823f03b6 0x169a083c4c3020d 0x100407687230e7a))))))) (q (q (q (q (q (q (w 0x41c2618698847b 0x41e1668367059a 0x1004166c71f0639 0xc762fb873d057a) (w 0x41c1b3c5030c85 0x17dc39e82cc820f 0x1041d242cd8802 0x41e26181068083)) (q (w 0x196a22ac28508f9 0x4416f44a78c8e 0xbbc1758317001a 0x40c0278232862f) (w 0x1a7a027c0a70166 0x11c432c410389a2 0xb6416d839e8467 0x14417d835085b3))) (q (q (w 0xbee23886cc85b7 0x1a622cac0210d9e 0x3ac16d45a78a9a 0x17261fa880885b7) (w 0x60c36189210609 0x1ee442087cb00be 0x11a4379856f1026 0x1e2c1fa867b044e)) (q (w 0x17244ca816b0ae2 0x1b3c32d88c307f2 0x3b439786310042 0x1ed437582bd0e1a) (w 0x187c2bb851b057a 0x245407688c30af2 0x15dc2bc851b0c3e 0x172607685331186)))) (q (q (q (w 0x13c0e081a1033d 0x17042a78581046e 0x230c10d85750e4a 0x14cc383870d0d1a) (w 0x22a407680a30b92 0x13e05380b3015e 0x13c34c82bd0ab1 0x1154126810704ea)) (q (w 0x4cc02082c2809f 0x13a020c72301da 0x15cc3da404f8986 0x100415e88c31142) (w 0x4ce0af88c6820f 0x161402784710921 0x11c4388404f809e 0x13e261804e833f))) (q (q (w 0x24220d0c281055d 0x16c4078821b042a 0x15e42c488c311ba 0x13e02783668383) (w 0x22a4287852b0181 0x5a60b489748183 0xc6c211829f0d69 0x13e261804e846f)) (q (w 0x4a13ac4ff0dd5 0x23a009c59d1196 0x232c355428180f2 0x180429284710cb2) (w 0x2264356429f89ae 0x265409088d8855f 0x1e404984e504fa 0x8642a486310936))))) (q (q (q (q (w 0x7e40bd8211043a 0x1c942c185b1059e 0xabc2b1878b0eaa 0x1c1c0de83eb0892) (w 0xaf411380350e1a 0x1dd414887150d5a 0x444087829f0d86 0x28c06380d701a6)) (q (w 0x48613981bd009e 0x13c14fc3b110ad 0xbd2090c4d10242 0x1494009874700c2) (w 0x1c12157c4d70c02 0xa44462868d0436 0x1c3435686c30cb6 0x35c06982af0e2a))) (q (q (w 0x23d41d880a3018e 0x13c1d884d10242 0x1dac00941218b4e 0x34c07a86c309ae) (w 0x215c05180c701ae 0x484268804f0762 0x2e40e040138b4e 0x3bc29282911132)) (q (w 0x702090c5791186 0x89c44c8239003a 0x15e446180ef0a4a 0x48432983f50686) (w 0x1ba445484490a1a 0x1a8c26b86010dda 0x134400986910dd6 0x130c2ca80138986)))) (q (q (q (w 0x70618e86aa8243 0x2262157c0c70b31 0x1cda161c1051016 0x14c4297878b0e46) (w 0xbcc1c8431b820a 0xbce26c84f11136 0x682161c0ed0585 0x1dbc206874b119a)) (q (w 0x27420d0c3b107d6 0x10ac0ba834b0e96 0xc7620983b10aae 0x17521a1c7571261) (w 0xfac279440d87d6 0xb4410c895e8827 0xcd4211421985aa 0xc4a19ac73d0e46))) (q (q (w 0x35c157442b86ba 0xa2c15d872c855f 0x3dc45a428b8432 0x254a22ac64b0c42) (w 0x29c156449181de 0x132414142ad8166 0xb3616684d689b3 0x135c23881c10e21)) (q (w 0x1e7a0e0c28309b2 0x190413488f71356 0x118431f44e588e2 0x70625a81c089e7) (w 0x23c213cc37f04f1 0xec418e81a1062e 0x12541f5876f0a0a 0x103c4b041a191e6)))))) (q (q (q (q (q (w 0xc7615e8542862f 0x92204cc0990181 0x13fa1bfc4f50882 0x68400944958382) (w 0x14b414181c1009e 0x55c1194013892a 0xc742c082d10343 0xa1c272819f057a)) (q (w 0xdfc0e0c5190556 0x125426483eb11f6 0xbd42b7801312c6 0x7021bfc2830a5a) (w 0x236c32c41c189a2 0x67c18e84710a5e 0x146405184e501da 0xdfc06f81c107ba))) (q (q (w 0xbd4009856f0992 0x19da009c2830a5a 0x12642ae41c188e2 0x1164346431d843e) (w 0x2284441437f8de6 0x2fe20080ed017e 0x125638a82bd08f9 0x47c08d80631359)) (q (w 0xabe0b68887055e 0x61c24d82890471 0x6140bd89090a92 0x1f6c322825301e2) (w 0x61611385790a4a 0x1bda070c0e110a9 0x1aa4381845d09a2 0x25741e580c0830f)))) (q (q (q (w 0x30645485150b26 0x1cf430889b109f5 0x8ec38285630a4a 0x123a1e5c4dd044e) (w 0x11ac36b431f863e 0x139623886da896b 0xe2a11ac1710469 0x14e405a810b0036)) (q (w 0x13d62e387590b9e 0x143e43589af073d 0x5e08480170209 0x14ae339867f0aa9) (w 0xaa2299c95f0b51 0xe2c1c380370036 0x1ac2154c1050216 0xe1e42d84d71126))) (q (q (w 0x42411680391219 0xe1c1298257002e 0x18042bc86490a72 0x1d24326403989ae) (w 0x1a84010869e870f 0x152614982ce8a87 0xd0a2a7c45d0d91 0x1d142434343844e)) (q (w 0x14c4297878b0e46 0x1e022acc0af11b6 0x1a4112455d8526 0x2c0e981c51372) (w 0x6060ea818102fe 0x1400784c70b39 0x9bc0c041d38016 0x19ec0e9824d0892))))) (q (q (q (q (w 0x60422f857a8303 0x19dc00780050016 0x130c33841818c6a 0x60633d818103a7) (w 0x10220eac32103e5 0x7040c042258e9e 0x70605689568303 0x14204c4710d85)) (q (w 0x16da002c00b001e 0x2194123400f88ba 0x120bfc17f0016 0x1e8a002c45d03a6) (w 0x1dcc38441d38582 0xfb41cc456f84a6 0x3e261800e8733 0x1eaa2b9c3e1085d))) (q (q (w 0x13b22bdc3ad01f2 0xa5c4af45958792 0x89c45f459d8432 0x2a405a838c8b53) (w 0xe461f68390816b 0xe62283c5071181 0x3c20443998762 0x10540b78008801f)) (q (w 0x31406a859a8013 0x105606888f88813 0x16de03080670b35 0x17263c5872912d1) (w 0x2322e8c3cf0e2d 0x1f9a1a6c095069a 0xd541c745d58526 0x9c08445d787fe)))) (q (q (q (w 0x1142013c051034e 0x15bc25d85d903fa 0x21d415d82590aea 0x180a0d3c0ed034a) (w 0x15720f2c1e503be 0x59c18a4259844e 0x4fc1588144862b 0xa640ad82d4828b)) (q (w 0xe6606983988563 0x89c0ab80af0fd1 0x20ec1a084fa88a3 0x2ac01f873d0182) (w 0x22f41ed8581003a 0x1f0416885d50fd2 0x114426e82270f6e 0xb82055c299057a))) (q (q (w 0xfb41c942e18822 0xf1c197844687b7 0x1004424407780ee 0x17cc3e6883a865f) (w 0xbce17989de878f 0x4f2208c411085d 0x113421244478252 0x15c0288514889b)) (q (w 0x12ee26e856688a3 0xcc22aec2fd0efd 0x34c3d3407380e6 0xf7e1ef85a68acf) (w 0xe2048c0790121 0xcb4178403983ba 0xc842a8402b8056 0x13ac27684070572)))))))) (q (q (q (q (q (q (q (w 0x1844106886b09f6 0x13742b185250e7a 0xbc62008334841b 0x7a613f81e90409) (w 0xb7a002c0050ced 0x1662102c445105e 0x8140cc800f801e 0x4ac207814a8333)) (q (w 0x32406d800e8297 0x18e4010863a840b 0x148c05d833e84ff 0x1b6c1bb878e85bf) (w 0xcb6366870f0cb2 0x1b7219ac2f513ad 0x1f1219fc6cf0042 0x7f425883410776))) (q (q (w 0x162416784fd09f6 0x19a42fb873d0c02 0x1374419832109ce 0x17e439482930b16) (w 0xb3c0ef84ea8963 0xed413341df852e 0xfa42e6426782de 0x147412b43e187c2)) (q (w 0x53a12bc37701da 0x5c403f414f8252 0xfa6284841280ff 0x159a1c8c3af0721) (w 0x1fe449944fd8762 0xb7e14e82de8a3b 0x175a107c005041d 0xb642f7452385ee)))) (q (q (q (w 0x9e074802685b3 0x1a8223cc4790a55 0x23aa295c6e111ba 0xe0c47285c9090a) (w 0xe0e149872905c6 0x7c62be81f10289 0x1c3a225c44b10d5 0x208c4b1456788e2)) (q (w 0xb7c2fc854d0eb2 0x14b426a833509ae 0x1c00742df87b2 0x15d609581270adf) (w 0x15340c88205125d 0x14b426a8335044e 0x257409183bc8b33 0x10dc0be853f0aa2))) (q (q (w 0x17b4128858f0582 0x6740d7822f0b32 0x112421c800506ee 0x1e842fb85f909ba) (w 0x135c30085790466 0xcd426885191152 0x159c141852d09aa 0x16f42c741238042)) (q (w 0x6444cf422f8bda 0x16642a681d112c6 0x143c202822f044e 0x134445485190246) (w 0x14b421c8335000a 0xb7c11982830892 0x13742fc82bf09aa 0x17dc391873d067a))))) (q (q (q (q (w 0xddc010856709ae 0x258c0c889a08247 0x8bc113828483a3 0x10140e8854d1152) (w 0x48c00181b50a1e 0xafc391873d067a 0x137426b85f90bee 0x159c0cf84390892)) (q (w 0xe0419a852d0506 0x13641bb84d50042 0x1b2423186808247 0x8be01086c683a3) (w 0x3a44c142338dae 0x1d0a128c10b0212 0xebc283429d853a 0x200445d42c187da))) (q (q (w 0xe4a16fc157057a 0x11c17043bd8196 0x15ec1d6816f023a 0x4c36440f981f2) (w 0xa0c37e42e18042 0x155c18b842e886f 0x1bf428483af07e2 0x1b6401086c905c2)) (q (w 0x22dc09d83e8862f 0x1bf41d788df062e 0x1b6401086c905c2 0xebc1f8850912ce) (w 0x8436482e10dfa 0x5ac20843178db2 0xc5c1d5850907e2 0x59c0d44317886e)))) (q (q (q (w 0x159c38941a98832 0x104620785728757 0xc9621783250865 0x1c3c20cc45d0dfd) (w 0x130c20c44378986 0x4ac1f283be8833 0x113e2278768877f 0x6fe2bc8589037d)) (q (w 0xeae38784190755 0xdb61e483d706d9 0x174a158c21d0561 0x8b445e44198802) (w 0x3b401d4463851a 0x1c8c41882528077 0xf643e0450f8e4a 0x11e42ce872c8a7f))) (q (q (w 0x2a40288451071a 0x14e4394889d0212 0x1fac2e785c70b12 0x161c3af82f08153) (w 0x59c08f42f18b02 0xe161e7838488f3 0x1c222a6c2bd11d9 0x188c2aa82150576)) (q (w 0x162440384f50152 0x171c394867f0b9e 0x1d72054c1610fd6 0x1de210ac3fb06fa) (w 0xaec24c41e583ca 0x126620088d286fb 0x13d632c80b10c81 0x46408d806904e5)))))) (q (q (q (q (q (w 0x8be009822e84e7 0x1e52024c36f0091 0x6fc3e943e787ce 0x3cc00741bf8a4a) (w 0x374065800e8ae7 0x37620783be8197 0xefe00980210d99 0x6c18c80e9066d)) (q (w 0x1094085837b06f2 0x144444f881f020a 0x14e40ac83d10162 0x1d7c2fc87590c02) (w 0x1b4a00dc4d70bfe 0x193a082c6e10246 0x97219bc6510246 0x1b22021c0450086))) (q (q (w 0x1b621bcc6d90246 0x8bc36b42e185c2 0x8ec05383a6845f 0x1e176800686f7) (w 0x1b52176c4b91065 0x5ac0a2440f8042 0x15ee1b884348a23 0x16fa138c23104e1)) (q (w 0x163e336860d0ece 0x8ea14bc2970ab5 0x8432842ed85da 0xabc317455b8c9e) (w 0x193c06d8636855f 0x167611387e28b33 0x169e010873b0755 0x118a2dec0cd0491)))) (q (q (q (w 0x15cc08d4463856e 0x6160fc81848b7f 0x1d644cc801f0e75 0x20f439f86170526) (w 0x7e1e783771152 0x22b2207c40f0d89 0x103421a44ab8956 0x13a42df440d87d6)) (q (w 0x211a274c16d110e 0x342b745bf8532 0xfbc4d483e50adf 0x46008856e8bab) (w 0x2a22b7c1770af5 0x1ac1ba40a9879e 0x4fe0018575027e 0x2a2112c3410449))) (q (q (w 0xc3c1c540a99152 0x15ee072889c861f 0x230a1e3c231078d 0x13aa2ebc4dd0cea) (w 0xf7a14dc29b130e 0xfb41de426b84d6 0x16a615e85a8877b 0x176611382bd0fd1)) (q (w 0x112e391873d0895 0x15ba1bec2b706f9 0xffc20f43ef87de 0xb41ef435986b2) (w 0x7960f282b8805b 0xf7a15cc9cf0d19 0xf1410a40df81be 0x8a40fd855c842b))))) (q (q (q (q (w 0xf1447e82d5097a 0x1c8c2c3823b0286 0x14bc29b878b0a3e 0x107e0b082930a62) (w 0xf7a1c1c3830b45 0xa4c28b40d181a2 0x54c09b81508a5f 0x107c1e9851e826f)) (q (w 0x107c08541538a62 0xf143e8441f82c2 0x2bc0a1453789be 0x1e441c414382ae) (w 0x7822aec64f0b32 0xa9c1ef41e186e2 0x90e12183de854f 0xf7a123c24707bd))) (q (q (w 0x9141ef4195832a 0x98e13183de848b 0xf7a06cc0d907bd 0x92c1ef42498492) (w 0x36e06d83de8497 0xf7a064c0c907bd 0x3341ef40c5818a 0x35606a83de819b)) (q (w 0xf7a120c24107bd 0x63c1ef426984d2 0x97e12f83de831f 0xf7a130c26107bd) (w 0x65c1ef41918322 0xaae15583de832f 0xf7a2b7c79707bd 0xa841ef45878f12)))) (q (q (q (w 0x8e01183de8543 0xf7a2f0c80d07bd 0x21541ef42a38546 0x15fe2bf83de8bcf) (w 0xf7a2f1c5e307bd 0x21c41ef419b8336 0x17b63e783de8bd7 0xf7a2f7c8ab07bd)) (q (w 0x235c1ef45f3911a 0x183647b83de8beb 0xf7a30ec92307bd 0x18cc1ef4621925a) (w 0x18964b183de8c47 0xf7a0f6c1ed07bd 0xf741ef45b38b66 0x18ce4b283de87bb))) (q (q (w 0xf7a31ac91707bd 0x19e41ef45018a02 0x48611881208c6f 0x13a0bfc17f07bd) (w 0x10541ef404f8462 0x5161188144882b 0xf7a0ccc19907bd 0x3841ef4205840a)) (q (w 0x7c611881f081c3 0xf7a2f8c5f107bd 0x8c413944098812 0x16f62de83de84e7) (w 0x14422ccc59907bd 0x13a41ef42318462 0xf7e2ae83de89d3 0x144636784c30d91))))))) (q (q (q (q (q (q (w 0x137427d82250e35 0x3fc07e859a844b 0x144401086d889f7 0x15760b589a48a23) (w 0x5dc101820b0125 0xec41ed42038542 0xa5e14682968417 0x15921edc45d0df9)) (q (w 0x294073456581ae 0x1e2c39482ec814b 0xbb625884d681cf 0x196a31cc0210755) (w 0x12e416f4337866e 0x123a16fc2bd117a 0xa4c27688330642 0x1b6422e86da8973))) (q (q (w 0x192e36e86478986 0x25da327c45d0db1 0xa4c1c1437d86fa 0x18921c1c3cf0a5e) (w 0x118436c462585de 0x16dc312859b11de 0x1fbc34181910c1a 0xbc2f746258c96)) (q (w 0xa1c3f786830322 0x1ea429545ef8c4a 0x18a436a878500f2 0x5540ad815d056a) (w 0x162445c82d5059e 0x19443a084d70c02 0x192c06880d50812 0x18342db81910bde)))) (q (q (q (w 0x14ae3f88191048e 0x24f449f844f0081 0x1cf4391840101da 0x17e439481e48083) (w 0x135c300858905a2 0x65e0cb824883cb 0xf161fe83c50841 0xae21f9c3f310d9)) (q (w 0x18443fb42b985ea 0x83626e8525041a 0x21ea17ac0b711d1 0x76c3e943fd8706) (w 0x1086494863883b7 0x1ce2227c2910bb1 0xaa201fc7db007e 0x18e2154c38b0632))) (q (q (w 0x10f42e4401f803e 0xf3c14988e50b46 0x2c44bd43198e52 0x2c631c83d906ee) (w 0x8ba1c5c4570a21 0x3b4104422f88d6 0xfac28482f28413 0x130c1c542f3938a)) (q (w 0x8ce1798233067e 0x8ca12ac03f04a9 0x11c41df422f845e 0xbce09083da8467) (w 0x106c361834902e5 0x5240a8812b024e 0xe2e04d863882e7 0xa842d9802d0d85))))) (q (q (q (q (w 0x97c37c867b0356 0x262c06d85f0805b 0x17c361402d805a 0x86c04682b900ca) (w 0x1344279408d8422 0xf6e41684ec87b3 0x165220dc3dd0571 0xaf4258443d89be)) (q (w 0x1b822cac4d709e7 0x1a822e4c6d30042 0x5f22ecc69f0246 0x164c21d80c105fe) (w 0x1f4c419858b087a 0x1e2c39482bf119e 0x89c1bb829309ba 0xc42060c0ad017a))) (q (q (w 0xb5c0b2835f0112 0x10141ce85410b26 0x230c4b7876d0922 0x16bc30b82d1059e) (w 0x3042c185710b1a 0xddc14980bd015a 0x1f2404d84dd107e 0x20cc0ef831e8113)) (q (w 0x18442ed87350712 0x1494257879b0b06 0xf241eb856b0f16 0x22429788990796) (w 0xddc14984dd0f92 0xa5c34e87ac8113 0xf142a8831303ca 0x162426e816310c6)))) (q (q (q (w 0x1d7c2fb873d0c02 0xae204dc4d70bfe 0x178c37140c18396 0x5f623b846b0572) (w 0x91a0c8c1910571 0x31412241cb818a 0xa5e1c2863883cb 0x1b8c37a838b0d49)) (q (w 0xe1626386ce86bf 0x1a9a030c0610571 0xf6c44c438b88ba 0x82a1cec78b0e52) (w 0x72415c420b81a6 0x15e40c287da8393 0x50c0fd856c830b 0xdc2c4852505a2))) (q (q (w 0x1acc46a86030c02 0xde057829109ae 0x1bf204cc01d0131 0xca0a1c45d08e2) (w 0x48c31341fb8646 0x56c191c6290c62 0x131c0f680d9066e 0x3e402e80430592)) (q (w 0x201202ec2610012 0x1b7438981ed86ee 0xf164448715067e 0x1e1c1e281d10ef9) (w 0xcdc0ad832300f2 0x45c13380a301b2 0x134407c830100ba 0x98426681550012)))))) (q (q (q (q (q (w 0x48c204405d81ee 0x3142fa83ad0d86 0x45c08e826701aa 0x3a07cc0f704c2) (w 0x12d2062c0d5018a 0x7461d681230a56 0x4b40f285e10565 0x744361833f0142)) (q (w 0x18c1da83ad0762 0x18c23b838480c7 0x56c19188b50572 0xec41da83ad066e) (w 0x17407c80c51312 0x176130815501ee 0x165a031c4d11111 0x16dc4a081231206))) (q (q (w 0xec420a815500c6 0x18241308989075a 0x18e02e80f701a2 0x28602185e112f1) (w 0x1b0c062c025048d 0x105430480630142 0x60413080f7131e 0x17602e80d10202)) (q (w 0x55406a80c5022d 0x16ea031c0f704c2 0x34408b80a10c12 0x316080818104c2) (w 0x1baa07cc26102f9 0x17407c812d898e 0x1b540f683aa81f3 0x36426986c5081e)))) (q (q (q (w 0x31432980f90146 0x17426681550dda 0x156a031c06301ee 0x112c2d040c589a6) (w 0x19441bb84010b4e 0x195c34780a309a6 0x3141d580d109a2 0x133406880d90cbe)) (q (w 0x115425340c582ba 0x131c0b1815d049a 0x3461308063018a 0x18b207cc0691111) (w 0x45c0b180f908c2 0x98407b84d102aa 0x5ca07cc063018a 0x18c405082c900fa))) (q (q (w 0x6041d485eb01f2 0x45c0b1805d0202 0x31426381550236 0x133413080f700c6) (w 0x134c48740a181a2 0x3140508261098e 0x3dc02e815500c6 0xc407f81b680bb)) (q (w 0x167c1cb82470592 0xfb406f817f0bd6 0x944be40318262 0x165c31381e100d6) (w 0x5541ec812302be 0x18e07e80ff00ba 0x9401484b70645 0x18c31d859b02be))))) (q (q (q (q (w 0x1740aa80ff01fa 0x1e6416e402589aa 0x941e084ba8053 0xa1c15089790052) (w 0x91c2f086330756 0xde406e856f048a 0x1334018810509a2 0x48c2cc402589a6)) (q (w 0x166a014c0ff09f6 0xa02031c5990246 0x524006813906e2 0x37412d804500fe) (w 0x7841ef400d80f2 0x11bc121812303ce 0x199c2f682b9054e 0x3412e8979058a))) (q (q (w 0xf64005815f0646 0x36c064802900c6 0x134c06e8031004a 0x1354098805d02aa) (w 0x8c0a3813c8017 0x17c40a0402380d6 0x13444c080db0bce 0x6ac15083dc804b)) (q (w 0x134401284930312 0x2c1ec81610cd6 0x131c321400b80ba 0x2c0968161004b) (w 0x175409f402980ba 0x36c43b836f06e2 0x66c047403180fa 0xb406d85e700d6)))) (q (q (q (w 0x131c06e898b132a 0x8a022c2c900fa 0x3fc150800f01b6 0x554022800501fa) (w 0xae2011c0290016 0x179c2f8863d08b2 0x3fc07e86230b72 0x17432184c30c7e)) (q (w 0x18aa022c00b0262 0x18b406d85e708ae 0x3fc07e84c30b86 0x8c022815f0c62) (w 0x131c31840238016 0x174012800b02be 0x16cc36140258016 0xb244bc82a1032a))) (q (q (w 0xc436140458cf6 0xb40dc85530c12 0x81402284d104ba 0x341018244805b) (w 0xdfa006c25d0086 0x344bc85ed0cce 0x1e437e814b132a 0x131c33d802d09a2)) (q (w 0x2c0148023004a 0x55c321400b82aa 0x2c0d0400d8cb6 0x32011c05d07b2) (w 0x174005802313ca 0x195c22e8658804b 0x55c016c4c30053 0x2c011800d004a)))))))))) (q (q (q (q (q (q (w 0x98c19a400b80ba 0x150a005c00b04be 0x1442011c6a10026 0x149c31c402585c2) (w 0x11607e86088063 0x18e202ec83f0c71 0x16fc31c4063857e 0x23e261849480ff)) (q (w 0x122050c0050331 0xa4c07340498102 0x31614983ca8103 0x14ca064c3cf06d9) (w 0x9bc15c40d1844e 0xae206ec4db01b7 0x62c15c40e78446 0x3f611082b881f3))) (q (q (w 0xae2034c0690571 0x19415c406780ce 0x17e02f82b880cb 0xae207fc18f0571) (w 0x97c15c410584ca 0x4e60d682b8825b 0xae209ec1af0571 0x6cc15c4141836a)) (q (w 0x5260c682b8828f 0xae20a5c1930571 0x9a415c41738362 0x5fe13582b882fb) (w 0xae20c0c1c50571 0x71c15c41898386 0x6360de82708317 0xb420a9c29302a5)))) (q (q (q (w 0x111201cc85b0072 0x12343f0418f8322 0xc720c9c35d07a6 0x6448241958d3a) (w 0x135c01b86b30c02 0x660ab80af0522 0x25a201bc7bb0431 0x16ac3cd85250c1e)) (q (w 0x66e07e886e8333 0x6860b9898b04b9 0x27c08e80fb001d 0x3d607a8572813f) (w 0x164c2a8849101a1 0x13b427784df0912 0x8440c440fb8526 0x6b60a5882e8357))) (q (q (w 0x14fa0d7c2ef0729 0x24e404f41b18532 0x35407f824a813f 0x3fe0c8824681ab) (w 0x130c0d9c45d0dc9 0x117437441b58dd2 0x3040dd81c8836f 0x6ee3ce859c8373)) (q (w 0xaf4044c0890c71 0x4a4041800e837b 0x20e0a68151024e 0x191443a818512d5) (w 0x89c0df803f059e 0x14942bc85890576 0xe8c19d83a08253 0x84c4af8948830b))))) (q (q (q (q (w 0x6d413a41bf842e 0x70e02f8872836b 0x3a0dbc1b70dc9 0xc4a0e2c06100ce) (w 0x15142ee41c785ce 0x5f4295417982f2 0x1bc03d801083a3 0x4203dc0910126)) (q (w 0x1ec048c37106de 0x5e60bc84b880f7 0x494270822d0951 0x87c2af853d0936) (w 0x7862428442824b 0x10f42c9848909dd 0x13406041e592ba 0x6ae0ce81aa8183))) (q (q (w 0xd340fa832706e5 0xa0a036c06d012a 0x3cc0e241e7899e 0x238c12540f3823e) (w 0x110c222802f0656 0xa1414141ed8322 0x257c045885a83eb 0xd6c189855104a2)) (q (w 0x135c30085391152 0x238a045c36302c2 0xa9c0cb42038656 0x168c18f84ee832f) (w 0x15ea10bc3cf0e52 0x886454838d016a 0x3a02cc0590ea1 0x3a02fc05f00ca)))) (q (q (q (w 0x26c0ca406581ae 0x22ec0c3409b8d76 0x71206bc47f08f6 0x67a093c14d024e) (w 0x133c0a1414d89b2 0x1aaa0cac70d030f 0x13140ca42238716 0x91622e86cc832b)) (q (w 0x17f2125c45d0c7d 0x8ac1148451038e 0x34c1c941c78b26 0x195c069863e8453) (w 0x96e18b86e48457 0x1c520bcc2e902f1 0x1ac007425f8996 0x17c0bb834d00f6))) (q (q (w 0x254037801080f7 0x17c0bb899500f6 0x1ee07e897080df 0x25638783cf0d99) (w 0x5de37f83cf0d91 0x1292130c5d10da5 0x182a131c3550c26 0x75a132c2e900ae)) (q (w 0x1415241d7800a 0x9a600282a084cf 0xa8a103c005040d 0x14097426b800a) (w 0x9be0028978825f 0x25ca138c00513a9 0x143dc4275800a 0x5a600281688503)))))) (q (q (q (w 0x7a2142c005058d 0x1404141e9800a 0x20e06381c4800b 0x47408d80c30389) (w 0x99c22381d68187 0x3e4036411d80f6 0x1ec08e826701ce 0x128c380406b80d6)) (q (w 0x1ee261854e80db 0x153207cc72903c9 0x13c0a1411d8522 0x13e0ca86dd0e26) (w 0x55c05781c70539 0x1d940e641c78526 0x15440f98157038e 0x15e4470847c838f))) (w 0xc8441981f38c22 0x1b041dd8401038e 0x1c5426e870d0e0e 0xe3c1950dba))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(2,67102393526067036201074820),(3,1031444175261311109),(4,1013423726082072711),(5,12281348129),(6,1116978479696379937),(7,9798992004),(8,14631420108),(9,139102516093015),(11,1261025489527685125),(12,4464589483685653487641),(13,299613529620333006754272223257),(15,4685909891720541560860),(16,16979255381),(17,1139528365683712054),(18,1139537163924963430),(19,3800277004653611393031),(20,15436316700),(21,14228693133),(22,16711385116),(23,125908309803157),(24,572010484829167686),(27,8194373286362901424020454916751380),(28,6490670686697011066948464404537366),(29,11843201538727830822919),(31,1396149973036736519),(32,1022576859423557065249462099972),(33,855785096552194183),(34,100615851245715),(36,68009715093587312283549831),(37,7305658333200229924999),(39,9150269675881072828469),(42,10330559509787811454981),(44,2271793298505211346592743012057097),(46,549486988999696413),(47,80274080735272),(48,84121834545192),(49,1878068120661958733),(50,959350843269857414),(51,84121834528808),(52,84122371432488),(53,5132004275224298196458589742211112),(54,17047535742),(55,5030594720616243816319274286252072),(57,71334740861516989099909253),(59,8449383495065305981060),(61,136903425663060),(63,572004987136352281),(64,1878069771338424340),(65,959350843269783592),(67,8301967182757513920662),(68,2576128489249363464841958659629080),(69,20106723611852411243351437022201061393),(70,5030433766649328198130347639971889),(71,139653479858239),(72,123709689569425),(74,1135023661846896733),(76,25388807397082652425232390),(77,2341892650473401679672524729143324249806092401430430548000),(78,1270064574820999191),(79,65289853400928323191906440),(80,1031441422455193652),(82,3468379716619109343251),(84,37783101304552712588156953),(85,38388006936194704312893469),(88,391859900516638745),(90,14942245541958624911366),(95,4685936918815998140441),(96,828759099465596937),(97,65288783381671362860073000),(98,38388006967723750129573908),(100,2535578531065224425210870703341584),(101,117108525670534),(102,117107988783156),(104,1000287590490664065756553379862),(106,6936804518167793008680),(107,25636626539),(108,117108257234996),(109,136901614051368),(110,1153058408301273128),(111,117108525670452),(112,1031441425005322292),(115,97318390079528),(121,65288783381669163702583336),(122,10268893316),(124,8458745291016961892509838941372476),(125,34712057837009096456689305059443095843228386426884),(126,97318524297256),(127,1031425479670136872),(129,127007820775478),(130,101717107744808),(131,4685909891718528278550),(142,11806488217656794456093),(144,9372085527150213128245),(145,8120885333),(146,2556296108500785316852285253154249161761815697828438229008),(147,549702807322805789792270360616),(148,1072088113765389845125679980591),(150,101717106917416),(151,67103500263154165560295572),(153,153933305790481),(155,8191210138977971642510),(156,96218475716648),(158,127005338427432),(159,544756791260619565993779429509),(160,127004801294376),(161,16644882545),(162,623988277066311086771828523061),(163,127005875298344),(164,125905692565544),(165,125905155432488),(166,1032313),(167,8191210155471317213326),(169,46691668915620048241965111133295812628),(180,9335043388883103547537),(185,100616522227752),(187,9298194957618987671645),(188,517249969381991904215428989820520913764389),(189,10847144907794660253702),(190,101715093651496),(191,136901613223976),(192,828759099600830504),(194,1540278906820091926),(195,16644759665),(196,6789194543930004275240),(197,792724804889280552),(198,833265996822650921),(199,125907235143720),(200,125905154768936),(201,4612122909926467412000),(202,1761400),(203,1031419432960950324),(204,12581242458804897357860),(205,7674633752568625463336),(207,17046683769),(208,614075690251206363318582181928),(211,255044967753962742426009722905),(212,9408825870374407446678),(213,6789140484234083106855),(214,125908376657960),(215,1031443076219043973),(216,4686035991408582852637),(217,126458870505568),(218,1835104),(219,15436873824),(220,69520023849405603923410984),(221,37782068178782248864489492),(222,314468809722822688578870878232),(223,122112945239815046927032358),(224,14647097636781151133702),(225,6493974569610130808872),(226,84122438541352),(227,345768095545088950995485720863915146387481),(228,828753601908244520),(229,828752501658509364),(230,122113314269304002955354144),(231,307041168527758110209454997532),(232,8449572640197643239464),(233,1720444884026351671),(234,2211045119104011747347490360803356),(235,12483674284),(237,11363464595622852960301),(239,14020966716627682312237),(240,15369273453),(242,8032775075259019681438149892390972),(243,1761401),(244,12819341489),(246,9298190454024862859304),(247,636378256888360177224578637959),(248,76171071383292465822990389),(249,943385271859243661664989913113),(250,991286),(253,63173937978606307440132229),(255,1117016417612955768),(256,1540287703248216083),(257,138554371514557),(258,86321663098932),(259,65592084914381524219076742),(260,28412966809694823700963348),(261,123709353599129),(262,51344007512731205387563696612996251701),(263,9445881505701604622486),(265,1819512527466668073),(266,4612122917624860950560),(267,8458666062854410707669097753575468),(268,122113314206249756794478624),(272,1002816060207582233216747094020),(273,15436529718),(274,63473212974266446591045718230008610878),(276,990910679572783257),(277,8486461622547485261848),(279,139103523578070),(280,623989789994527079329942306869),(281,16979533911),(282,5192910944804581875748044406980753),(283,8032705751221024315005588545470493),(286,124830113842983000930181145),(288,103916265185332),(289,103366442385460),(290,14227923028),(291,101166076821556),(292,103365100077108),(293,126454038667288),(295,140204376522854),(296,1012719580079057849254460727304),(298,421967749321867146498696024031951474458663),(299,26297272838396777641328665),(300,563016477566214180),(301,1139537160098857056),(303,136353871282296),(304,9372081013107238641757),(305,38387896242242555669504032),(306,436895895045480453),(308,103915527053364),(309,139100905914420),(310,136901614051380),(311,12819292332),(312,1153060607928680605),(313,5030572426814613989120105539313717),(314,1153060607593136285),(315,1396149423549374502),(316,1540282755445891091),(318,126941712344346214680379418),(319,1139528367697231896),(320,76472675441738631404036244),(321,1884281),(322,17114325164),(325,122113314206249756458745885),(331,1531277205459083332),(333,114859316620756203868667949),(335,1139534415078301844),(340,56497869158019043824793587025449263124),(341,139100905775156),(342,15089733919008555704326),(343,7969952807728494542864),(344,1441220607818833937),(352,1148554809278374045),(353,26296350433634148407255060),(357,9445881505701805949078),(358,69820152100728444130148407),(363,32039855016569794759639046),(364,14648255077280829849604),(365,423386195876323335),(367,314470017652382996545465950230),(368,1139537163924217958),(370,16643981366),(374,38388007003774538119364661),(376,11843381705806361255968),(377,628950013665189359588127465525),(378,1261054628464893969),(381,14228070484),(382,12618036870511105556559),(383,3800421137435417001991),(385,1071983718934298758),(386,8117526762517664342163),(387,16711975012),(388,37782141979262195624779796),(389,16643981415),(390,16644882552),(391,1531274456545263625),(393,15053020595190753755202),(394,999920074092650643),(396,15385147562959034818613),(397,232759023736076107084845989908),(401,1117010369560313872),(402,9445746397715736666272),(406,76170222797034076120719410),(407,38388006895682650913603616),(411,1117010369560412188),(412,115465402853049207104331808),(414,115465033918169381509677135),(415,1139547059529613432),(417,26296424243129542303227924),(418,128452427041132916653998094),(421,1153061706366836926),(424,28412966809682178847457288),(428,12987016787981905879119),(431,76775202269732942950096981),(432,123314603042287727034376258),(435,16644243480),(437,508960090515554321),(444,1035945576267456614),(445,51177306242105847302383458256748224518),(446,262473513798528459466831339524),(449,15385615950514420883509),(451,11437553349376742924335),(454,1823994134176776196),(455,29319919505397767626555414),(456,1121520016569172125),(460,1013427027301343385),(462,1032507282617142331669230313525),(467,51177306242105847302383458256748167174),(469,2064508),(475,1139529467276009619),(478,1013428677709635731),(479,139096342003799),(481,17114792056),(483,47152793000966896681934901),(490,38388006895683748747452445),(496,9150598491986426708088),(497,9445872500154771898528),(499,8080633274370245238932),(500,1139547610023633084),(503,9445746394416463192209),(505,64382863906313925882445969),(507,1153060608197370013),(510,8449171802239359688757),(517,311992929976338370547801489474),(518,77380587534781988810170528),(520,9445746396066469290144),(521,1153060607929000124),(524,4686035998007800291353),(525,1031427681042202664),(527,170158797820741757707687475583432677031944),(528,47834460495901),(533,123314344747334449559617602),(539,16913473660),(543,136351723798648),(550,29319845686869884097708052),(551,4685720721840937345044),(552,1787965337627672585),(561,562982392705581078),(563,139653278580857),(566,15436906617),(569,139646433435689),(572,7969822188495894118536),(574,136354944974902),(576,138554371571884),(577,131407076245678),(579,1540287703248683030),(583,13429734148748914294828),(584,14647106643980540108804),(588,4686036011202611175479),(593,17046683751),(597,9445881510652964102334),(600,113945944534679554886189109),(607,8449599696438547423365),(620,2089081),(626,14362288214),(628,7969822186296535294004),(633,113945944534679554886131765),(634,702645112270397461),(636,15385039467769401614361),(638,8301994186211859808392),(639,15033376864),(640,1139527816062410804),(641,10201538584),(643,9408960997608910422173),(647,15237402456538739040278),(649,16644030584),(650,1787965337157812228),(651,4612100396326377136148),(652,12214804534),(653,3514711),(654,4686036006804967055413),(655,15385147558008749203476),(656,563003285439946777),(657,436896997912608790),(658,3547445),(662,1867897),(663,563000536660877332),(667,4612122919274396745760),(668,3547417),(669,3186971),(675,119687567288493311217205314),(676,1441220604396478512),(677,3252519),(679,126458065199188),(680,14942340130748496445506),(682,1783483730447679532),(683,9445746396616225054880),(684,3800421121490753363990),(686,8302034736750716412046),(690,8449599696438547390597),(691,16912449657),(698,927853683961716870),(700,3547447),(702,16913375373),(703,1139529467276009524),(706,15503179888),(707,1153060607592996916),(708,3547457),(709,1711437685778513980),(711,314474553079768619041270759444),(712,16711139441),(713,14610298737421724516418),(714,38388007003774538119307317),(718,1387177408398270484),(722,9408839379524223475862),(724,4686035974915774218262),(726,1711437685778645084),(728,1396185707164639270),(734,959370085729984564),(736,4685743240939995267094),(740,1144053407936053374),(741,544988887534764064),(742,1117012568181407864),(745,4686035996358532849689),(746,123709890871453),(747,4686036005152478371862),(748,963886880704634934),(756,3481969),(761,1031425480274780212),(765,2576128491667288936085707345477676),(769,66524480405536),(770,1720444882952609847),(778,15384967400829514850324),(782,1153060607123234868),(784,1031424930250530868),(794,1031440875249762356),(795,139103590260788),(796,8322211925),(802,1396163717401862163),(803,16711860310),(804,1396149973036507155),(805,14362280022),(806,14094708658021262041135),(807,126458199416918),(816,12987079838376621940768),(818,28317776298909169624835092882556359134184931999748),(823,1711437685778513973),(825,14020966716625668907040),(830,67707446749699107198189704),(863,10330424401798990340103),(865,1116972980930379896),(900,1441205211233648665),(901,14093884496543492988990),(908,1540287703718486098),(913,3383639),(914,3383607),(916,3416445),(917,4612194978516762591264),(919,508940844431228945),(926,3383679),(934,3121473),(940,3416405),(943,3514721),(944,3579091732649252093984),(945,1445708813008764960),(961,4685936918815998140457),(965,3416373),(973,3514709),(983,4686022485557973057568),(984,9445881507353825247385),(990,3121463),(991,1396185707164614694),(995,3449175),(1003,1441221703438303264),(1005,1396149973036736550),(1007,1855545175393943584),(1012,2287666510258040471572),(1014,1585329197751697433),(1018,1711436586065731629),(1021,1531279404817883218),(1022,3121493),(1027,563012082002665504),(1032,29319845686869884097691656),(1034,1531332180906229780),(1037,193520556802065),(1041,1531332181376016466),(1042,15089819494550180372486),(1043,2287612455515962130452),(1045,1261037034869563397),(1050,10330415389651463372805),(1054,14093884498192760496183),(1058,38388006841633956014825492),(1061,9445746394416664543327),(1062,14020088513050473963580),(1064,1035945576267300947),(1065,117655261208647),(1068,508939744919584785),(1069,66524614623264),(1070,122408425186410819356295234),(1071,119688342092277903713206338),(1075,16710942774),(1077,1720444885033402462),(1084,9150566960191495512184),(1091,972878684850626695),(1095,572025880273862718),(1096,2039934),(1098,1121515611743748120),(1099,544969643463712790),(1106,455608181404255965173260918805),(1108,67),(1112,1153061708313141438),(1113,16711024694),(1115,1139547610023633044),(1124,93095258063140765775077426),(1128,1441185969645789209),(1134,1441221703773904944),(1135,118761551700173),(1136,11437553330685045284889),(1137,138554371571901),(1139,15680241429891399680048),(1152,9150292209824074612856),(1160,15385147558008279416877),(1165,123314344747336099095494722),(1170,16711139430),(1171,262470492037476332790507159556),(1173,13503521126143398363185),(1178,136904633532470),(1183,103367843486942513972305945),(1185,65289853400915678338400403),(1186,855785096552431769),(1189,1585329197751713884),(1190,15089828501747556081668),(1196,208915598770235),(1197,32039855025580842439712786),(1198,119688268305299409180672066),(1199,1819512527802261548),(1205,435612606965043339685143058709363996901382),(1207,1540278906819895303),(1217,15089819494548301324294),(1220,8302007711856162185364),(1222,9150287705672744869909),(1225,1116976830361927800),(1226,9150598490336890331256),(1229,16711139440),(1241,71946493676245762537683182017566621702),(1245,76171071383307859187179668),(1246,2535563671855448907461402672087084),(1250,16644866168),(1253,1884201),(1254,2039849),(1262,16643981353),(1263,1139547610023633080),(1266,16711352344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2637238,get4 s2637238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2637238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x71c38a85d308f9 0x50c32181950dba 0x7fa0e3c70d009e 0x196c318823507de) (w 0x1741dc88590dd6 0x71c1c080b70a42 0x139c28584dd0782 0x65436e87150526)) (q (w 0x176386804f0c86 0xf425e847506f5 0xd5c1a283a5073e 0x65436e86c105ee) (w 0x1ca43e387f5109a 0x21ac30b86190c36 0x1742508407041a 0x1b04027829309ba))) (q (q (w 0x1c5438686430e0e 0x1c3201ec1950dba 0x7cc2c5404f809e 0x65436e87150526) (w 0x13c01e870d0286 0x125c198403d8c86 0xab418d404f80ea 0x17616d85230626)) (q (w 0xc4c22882ad083d 0x58410a83ff0a8e 0x93c01e407585f2 0x1bc318403d8616) (w 0x1be3868211043a 0xab402b81531069 0xf4c189805d129a 0x1004197826305b6)))) (q (q (q (w 0x15e149816109ba 0x1ca4053829b0249 0x15c41a181fd0f16 0x238415e85c10bae) (w 0x1374149822701da 0x162c0ea84ea824b 0x78c0bc415389ba 0x20430a84f9047e)) (q (w 0x5e6149878b0e52 0xb5c0f287fd052d 0x5743b1811c838f 0x12c18a800e83ab) (w 0x24c33e83470692 0x1a403580fd027a 0x11d40b4807d02da 0x75432d83f501a6))) (q (q (w 0xdac37e80e30c62 0xf422e8365020e 0xcfc38a82bd0802 0x1c340ca86dd0e26) (w 0x138c493404b883a 0x1ebc178835d0172 0xa4408e81d5089e 0x3bc15e840102ba)) (q (w 0x262035c10701e2 0x41c2ce823901e2 0xf5430f801f0a4a 0xaf40258293107a) (w 0x100401e8101044e 0xb940ca86dd0e2a 0x12e0638064803f 0x62a032c3f502d1))))) (q (q (q (q (w 0x13240a1407d833a 0x7e1e1801e8127 0x31e443804b023d 0xa4c16a874d01f5) (w 0x237c4ca837481f7 0x41e1f584350aae 0x18c41e380911095 0x2ac062815b026a)) (q (w 0x1c1c20881070e26 0xaf432d816f0e1a 0xf400f86eb0762 0x314179850a818b) (w 0x1c1c36080890d9e 0x65436e870d0202 0x1c5415e801f007a 0x2e407d40898d5a))) (q (q (w 0x87415a87e9100e 0x18c4199834b02b6 0x26542e683c10e26 0xc9421787b1020e) (w 0x89c38386c10822 0x105c0b782910e1a 0x1b7421086cf0762 0xf400f86eb032a)) (q (w 0x39c0a4807c818b 0x54415a82850fb6 0x160c158863100f2 0x16742b1878b0e4a) (w 0x1ab408c80a30096 0x5bc20b85050e26 0x1bac1d885651326 0xe4a03ec03d003e)))) (q (q (q (w 0x1bac1d8807d0222 0x264a073c03d003e 0x147a083c119035e 0x201c2c180fb0172) (w 0x18c40ad821d0562 0x24025810700d2 0x39c1e083e10666 0xa4438687070d82)) (q (w 0x108436783b102de 0x1414389803d0dba 0x1ab40ca865b018a 0x2e600f86eb0112) (w 0x1f44c989430389 0x1bac1d8816f0aca 0x264a03ec03d003e 0x12c083811b00ce))) (q (q (w 0x2e403e83e10012 0x1b3c1d880c5138a 0x196c0b7870d0842 0xf40ca86dd0d5a) (w 0x26044801f0dd6 0x104421a855710f1 0x7144c984fc8097 0x142c11783b7097e)) (q (w 0xec40ba81950096 0x1bac004839907da 0x2712025c03d003e 0x105c18a81c5020e) (w 0x1bac1f683b102ea 0x12c01e80d3003e 0x12440c2404b8012 0xaec15b89bd0aaa)))))) (q (q (q (q (q (w 0x152203ec63906ee 0xba403e87db0356 0x1c8c3cd85830712 0x1e2c0ec81490e4a) (w 0x14bc10785630ad6 0x28c08681150b3a 0xe9a03ec63906ee 0x1c8c3c5864512de)) (q (w 0x15242c085830e4a 0x120a044c293044e 0xad4458834b0992 0x764095806f0112) (w 0xddc165820f025e 0x1c5420b8431062a 0x1c1c3608101037a 0x1ab40ca86dd0c72))) (q (q (w 0x240ba804b0d9e 0x10e401e801f0dd6 0x25bc056896a8173 0x1e2c28d85810476) (w 0x94c2b885770e4a 0x18e41498377044e 0x4fc19481fa818b 0x52c06282b50696)) (q (w 0x1f405c80e31326 0x7140ba84310872 0x6f438a8417062a 0x7c37586c10202) (w 0x1ab40ca86dd0e0e 0xf4004804b0d9e 0x18440f2407d938a 0x31407884911366)))) (q (q (q (w 0x2e631c8293044e 0x1bc1c681d901a1 0x157417f81d701c6 0xd3c37e814f02a2) (w 0xad445884ab095a 0xccc05680bd0172 0x17541f2851708d2 0x1c34113807d0782)) (q (w 0x105c1bb800902ea 0xf408081bd0e2a 0x1c1c00f86eb0d82 0x65436e86390526) (w 0x1f602586cf0d5a 0x18c42c1821d0a91 0x4542ce81ef0f16 0x10a401e80a31202))) (q (q (w 0x15d2068c01f0dd6 0x1404380730006 0x8c414281d70056 0x4ac037808903b2) (w 0x169406881f1025e 0x5d438680c501c6 0xc542148377067e 0x1c5420b807d084e)) (q (w 0x1b0401e8101037a 0x18e4383801f0dd6 0x1b3c35681950dba 0x13a001c0090096) (w 0x15ac2e6879b102a 0x167400281a9010a 0x33c480810d026e 0xddc01e81750146))))) (q (q (q (q (w 0x105c0ca86dd0c72 0x208a037c01f0dd6 0xdf401989bd0332 0x540a5807103b2) (w 0x214043800f03ae 0xad421c82930666 0x1200ac2b70576 0x6ea002c073009e)) (q (w 0x76401a85550382 0xac00381450d86 0x542e6800505c6 0xddc2d281a902a2) (w 0xaec20b8315038a 0xad403781f1056e 0x1c5421484390006 0x1c1c3608101037a))) (q (q (w 0x1ab436786dd0c72 0x1f4213803d02ea 0xcfc004801f0dd6 0xb62002c1950096) (w 0xf244ae87230816 0x1674297856307ae 0x3e42d740078c72 0x89c17f84870382)) (q (w 0x61200ac63906ee 0x167400385630e46 0x110a003c63906ee 0x14015c9930296) (w 0xc15a806f03e2 0x10a419f81750872 0x6f438a807d084e 0x7c37586c10202)))) (q (q (q (w 0x1ab40ca86dd0e0e 0xf4004804b0d9e 0x1524245895e8007 0x5941a0821d0966) (w 0x256c2a08037073e 0x3bc248838d05ae 0x160c1c482e9000e 0xf2439185e90f36)) (q (w 0x158c2b4856b0f16 0x24042ce852f006a 0x4c4113801f0146 0x6f431c829306ee) (w 0x65436e803d0202 0x462002c6c10e0e 0xd4c00281f10056 0x1c3418a842d038a))) (q (q (w 0x105c19f800902ea 0xf408081bd0e2a 0x1c1c00f86eb0d82 0x1b3c4e280030dba) (w 0x1635681950096 0x93a003c1270231 0xad400380e3002a 0x28c05680bd0172)) (q (w 0xf042ea85170666 0x271421c8003000a 0xa4c0de8715082e 0x1b0402586cf0c72) (w 0x1ab408086dd0e0e 0x240ba81950e1a 0xe01e801f0dd6 0x5bc4c48083013d))))))) (q (q (q (q (q (q (w 0x1b3c002c3b1020a 0xf400f86eb0006 0x2ec4228512800f 0x1c31c829306ee) (w 0x722004c1950dba 0x163c37940158292 0x5cc12e826f002a 0x41408b88a51202)) (q (w 0x65436e86390526 0x3dc00f86eb02ea 0x11200ac003007a 0x30c00a81c50226) (w 0x5d4001810501ee 0x1c5401e801f0dd6 0x1c004865b099a 0xe4ee870d0006))) (q (q (w 0x1562003c15b0155 0x1ac459400981da 0x75449a40158e06 0xc261845d06ca) (w 0x540ca864b0802 0x65432588a90006 0xc261802900da 0x243554015836a)) (q (w 0xc26080148013 0x7e0168002802b 0x1a406d83b3018d 0x130c0ca864e8057) (w 0xb0c353402d8006 0xc261802d08ba 0xce0ab80af0522 0xcc37d80090db5)))) (q (q (q (w 0x2600184c3032a 0x22019c4c70005 0x277a004c003098e 0x130c31f802501b6) (w 0x2441ba403588ba 0xf8c21a855711be 0xfac4ef88b7021e 0x18fc01283b5006f)) (q (w 0xc28481950986 0xc21b803508be 0x1c3804035832a 0x5bc01584c10c5a) (w 0x18fc35384210d92 0x272c22e84c30dee 0x5400184c3006a 0xae0ca80090c96))) (q (q (w 0xaa01ac9cd0005 0xdc366402b8066 0xed421b86390a12 0x1c15740338006) (w 0x36a003c7031336 0x89c19680071396 0x139c00183b50986 0x192c01586410066)) (q (w 0x22cc00a81950012 0x1e00f80030056 0x73413c882b0719 0x17142c485390e46) (w 0x100416d84230b9e 0x1c02004c36502c2 0x1ae400480158982 0x11e200fc4c30dee))))) (q (q (q (q (w 0x36c1d983b7038a 0x1bfc00f863f0456 0x117409884c30dca 0x9d407e818a803f) (w 0x191c00f80068057 0x30a00fc1950006 0x7a019c16701e6 0x1174012401f88ea)) (q (w 0x191c31c86d10986 0x7e00f81950006 0x130c37d80bf1335 0x65432386e91166) (w 0xca012c003003e 0x2254114403381b6 0x1b341fa80250c82 0x18e4003801f0e1e))) (q (q (w 0x7e0ca80030c8e 0x96209813b0819 0xdd4220805f0055 0x155c21a83f70722) (w 0x9c409d813909e2 0x14241f8802507d2 0x22dc06583af076e 0xae263818c804b)) (q (w 0x10dc01289df0202 0xde0018007003e 0x130c20e824504b5 0xdc00f8437000e) (w 0x65400186470c72 0x94069802a806f 0x9621b89df116e 0x117c1da850901b9)))) (q (q (q (w 0xdc01286cd04fe 0x7c20e843704b6 0x130c0ca86470c72 0xab200fc0070006) (w 0xa4c16182190076 0xae26686a6804b 0x1cac2a88313004a 0x130c35c86f70e02)) (q (w 0x58400f82930006 0xb420083ff07f6 0xac380402588ba 0x1bdc02e800901da) (w 0xb400184c30d72 0x58401285370e56 0x6cc22e801f0526 0x10aa004c0030986))) (q (q (w 0x9c291838f055a 0x9611380ed0412 0x145403a81930aa9 0x69c23180b3014e) (w 0x89c07682c3004e 0x1aaa013c1610526 0x1c44013802b899a 0x214c0b0821500ae)) (q (w 0x130c37d8703003e 0x1af40ca86db0006 0x9c012802a804f 0x58410a80570e22) (w 0x1c0c35e801f10a6 0x1b6c00184c30df6 0x2600486e9032a 0x18fc11583b30065)))))) (q (q (q (q (q (w 0xc22e81310986 0x9601a80070012 0x34c1c088950065 0x9400180070c82) (w 0xc26189cb0012 0x147416086e08013 0xc26181950db2 0x9600f80070012)) (q (w 0x101c47087bd02a5 0x141c38085d3080a 0x107409884c30dee 0xfb422e88a90526) (w 0x240128381075e 0x9600f8003000e 0xc012845d10cd 0x94105824a804b))) (q (q (w 0x2400380030986 0x10140af8124804b 0x9e07685d30b52 0x4c401382c10e21) (w 0x22cc10586410e06 0x2401281950db6 0x272c00f8003000e 0x71a004c0030986)) (q (w 0x252c1ac81c107f6 0x2b42d785c712de 0x24d4149852f0706 0x1b2442884690dde) (w 0xc26186f702ee 0x22a400f800909ce 0x11740ca864b036a 0x16c1ae8310804b)))) (q (q (q (w 0x206c1fd854705ae 0x16bc2e3871905fa 0x429483770b1a 0xc6448882168003) (w 0x20940e085df0002 0xa4c1bb822705fe 0xac05e80ad0a42 0x214c01887110a5e)) (q (w 0x1c0c35e84c30df6 0x65436d86cd012a 0x7c27386e90006 0x601a80250012) (w 0x96004807b0005 0x131c05b83090d4d 0xc012845d0986 0x1a9a013c02d003e))) (q (q (w 0x1bdc45481bd01ee 0x36c06180150c7e 0x130c31f83b502ea 0xb4013802508ba) (w 0xd400180070002 0xb5c22883108003 0xcf406480eb0b26 0x185c17a8201090e)) (q (w 0x5e4298858d0b5e 0xddc38186bd10a6 0x145c1e483d709ba 0x1bec14986db016e) (w 0x65400486cd0986 0x11940008003003e 0xc00084c30df6 0x1e00180011336))))) (q (q (q (q (w 0x1c0c35e81bd1165 0x2436680071336 0xc00081950db6 0xb4415e819e8003) (w 0x426b86010b12 0x1f5c32682548007 0x162415e85b101ae 0x17dc39e86010af2)) (q (w 0x67c0b0800109ae 0x584001828f0512 0x140c00084ff0002 0x7d400084610002) (w 0x11dc00040038002 0x423b8002800f 0x2623880008007 0xe00084d90005))) (q (q (w 0x194200ac2e10dfd 0x200fc65d0026 0x133c37d40198032 0x110c29640258012) (w 0x8fc2428183004f 0x17e430085250102 0xefc387829309ae 0x7c4013402b8002)) (q (w 0x1c3c12c818302d6 0x6432c83ed077e 0x28c36686bd0e06 0x1b6c00081230056) (w 0xe0018009004a 0xc35584d10df5 0xe00084610012 0xe00185030001)))) (q (q (q (w 0x1aba00cc451046d 0x76c46e40238046 0x9542d84025851e 0x13643884027857a) (w 0xb626c86d28057 0x1652018c3cf0cdd 0x1b6a019c0011152 0x11c437d8035899e)) (q (w 0x51c4a240378002 0x12c435082b5020a 0x1b6400188a909e6 0xf628c80008077) (w 0x134401e80330acd 0xce01b80010026 0x161201ec4d10079 0xeaa004c0330012))) (q (q (w 0xaf426b81210962 0x40c26c86d31152 0xdc00081230012 0x6d400283788013) (w 0x401b839b0012 0x2423640058006 0x19cc33240338002 0x195c1e084e102b6)) (q (w 0x25c1de8393073a 0x46413981c50c5a 0x28c177816f01ea 0x4a42ce88c9003a) (w 0x14353822704b2 0x16242bc85250e52 0x10e426b86010bf2 0x22a426a82930066)))))))) (q (q (q (q (q (q (q (w 0xde41d880150dee 0x6d41cd80010012 0x2002c003006e 0x26411d4009829a) (w 0x5600181010472 0x7c31480d300c9 0x133c36f80030002 0x7dc0fc82d302c6)) (q (w 0x35c00a8289004e 0x47401287bf007e 0x16242bc85250e7a 0x135c44b86010bee) (w 0x89c1c08449000a 0x2401e82bd0002 0x422488a905da 0xb3401e8009057a))) (q (q (w 0x11240028009057a 0xd7a001c03d0002 0x9841bb83830ff6 0x136420e84990da6) (w 0x135c2fc8759049a 0x1b82004c4e70002 0x135c26c80090076 0x40018449000a)) (q (w 0x139411980008013 0x79c00080090756 0xff423340098002 0x136436985c90756) (w 0xc434f40158002 0x242fc872909a2 0x135c22480050006 0x1400180150002)))) (q (q (q (w 0x134401140038892 0x79c00080090006 0x600082830002 0xe1eb83c90449) (w 0x161f383f30021 0x91a000c0070001 0x406c819102fa 0x1a004c477000f)) (q (w 0x131426786fd08ca 0x11dc0e840098012 0x400483ab0026 0x23c0ae87608023) (w 0x117430e86fd0cb6 0x1c34286821b06ca 0x100427b841d000e 0x13a431640158002))) (q (q (w 0xaf43c186fb06d6 0x88a00ec0010802 0xecc136801d098e 0x1c06c80150986) (w 0x11d400340158002 0x192c00a88910e1a 0x5414f81b4802b 0x24008800101b2)) (q (w 0x42bf40098756 0x159c00984e48023 0x560ca801383ce 0x1ab4386823d0fbd) (w 0x58418586fd09a2 0x17c024401d8802 0xc1410380050502 0x5c41f582ab0022))))) (q (q (q (q (w 0x64412440058002 0x70c18140118002 0x4f407e819b093a 0x44143826b05be) (w 0x644002865b00ee 0x63c26886ad035a 0x4600081710c6e 0x1dc36180790119)) (q (w 0x28c06f80cd104e 0x18dc0d681910022 0xaf4397863102e2 0x438684d10d5a) (w 0x3406f80048023 0xaf439786310022 0x1ab40c7863701da 0x1bac386830d09a2))) (q (q (w 0x1b740048643003a 0x40098713002a 0x4c4ee80130a26 0xfa2008c437000b) (w 0x445b89df0482 0x1400489e48027 0xd442e280188013 0x1aac49f80ed0e46)) (q (w 0x22a422e82f90e06 0x662008159014a 0x171429c80170081 0x3b41b284230b9e) (w 0x56400c86a70df6 0x131c0db84010052 0x24261817f0a02 0x1400980150c8e)))) (q (q (q (w 0x144e680010022 0x2426084a28013 0x140048925000a 0x1e0038366800b) (w 0x1e003847713b9 0x139c22182030889 0x260008191000a 0x1c22008c0cd048d)) (q (w 0x5840ef870b0136 0x18042c488a9057a 0x17dc39e85f90e52 0x1438184dd09ae) (w 0x11c401580070dd2 0x560e1800e8027 0x5200bc1e70db5 0x15f424085bd03d6))) (q (q (w 0x6b4004818f0656 0x4cc31781710886 0x14e4076819109ce 0x400284d70c02) (w 0x4e0098007002e 0x139c22180091375 0x406f8191000a 0x4e2388012802b)) (q (w 0x1b740c380178e1a 0x24c00b40198026 0x6400284190e2a 0x5e00986eb000e) (w 0xc32008c0010021 0x1274473401d8026 0x114c29a8369043a 0x17c02381090c62)))))) (q (q (q (q (q (w 0x2840a0818b009a 0xcac24085bd03d6 0x110c004818f090a 0x64400284e7003a) (w 0x1c3400c800701da 0x52004c0010026 0x240aa800d07da 0x5c00380130202)) (q (w 0x1a004c477000f 0x1464003c00913ba 0x7240f480428013 0x40b9812d0302) (w 0x44070800f0027 0x40c8812d0836 0x1b0a004c00908ee 0x106c00880e10026))) (q (q (w 0x1c3568191025a 0x1bf423280010012 0x2400386ad09a2 0x110c17588e2800f) (w 0x6440bf8243088a 0x4003800509ce 0x144e68006800b 0x1e0f085ac800b)) (q (w 0x2600780670371 0x46000817d06cd 0x72409c826b0485 0x9aa009c00100c2) (w 0x19c06a81c9027a 0x72c009800f0012 0x440c883ab0002 0x139c0f640098002)))) (q (q (q (w 0x440048001000a 0x277423b800986ce 0xce449540118012 0x6fc13d81d30346) (w 0x35c3eb82d10426 0x4e2f28161057a 0xbea00ac0010b0d 0x127c10f4017800a)) (q (w 0x1584128817b00a6 0x217448d854b0a2a 0x74c13b833910be 0xf340e7827b0c0a) (w 0x6600081dd079e 0x2d41b08561043d 0x100c154808b1306 0x3a400c85cb084a))) (q (q (w 0x192400d838703ba 0x1f5c330803905a2 0x16240b082bd01ae 0x1d6430085390af2) (w 0x1d7c2fb873d0bf2 0x13640cf84d70bfe 0x86c0094019802e 0x88423981610fae)) (q (w 0x1d7c00c86bf00aa 0x16242bc85390e7a 0x135c30085f70bfe 0x14640b084d9002e) (w 0x1c34009c0111152 0xf3c00a8712802f 0x107427b850d0782 0x1b7412f80050d9e))))) (q (q (q (q (w 0x5600286cf0c72 0x1b3c1b2830f1021 0x171c3ac800502c2 0x28c12440198fda) (w 0x5c15580150032 0x4c0c887130022 0x162414540158002 0x14407285cf071a)) (q (w 0x994408844d0fda 0x5432d898d07a2 0x4408088a902c2 0x1ab438380050d9e) (w 0x5600b801306ca 0x2a400a8475002d 0x1b3c38386ad002e 0x4600280110026))) (q (q (w 0x42a009c0050d99 0x5fc31a40158182 0x400880050322 0x4600884c31396) (w 0xaaa00bc0010491 0x413440198002 0x7600085f28037 0x18d200fc0010c41)) (q (w 0x410240238002 0x9e000817e804b 0x5f2014c0010321 0x400540318002) (w 0xce000812c8017 0x106a01bc0010395 0x407f40398002 0xf600081ec8077)))) (q (q (q (w 0x1c32000c001032d 0xfe22484c50506 0x10601480050045 0x1194021c6410062) (w 0x4c0918034808b 0x11437d84c30e1a 0x14018803c8027 0x11ec00180068063)) (q (w 0x17dc44787290e7a 0x1417d84d70bf2 0xe15e80111152 0x123c04e853b0bb5) (w 0x196c00681b0800f 0x94c003827c801b 0x17ec116828d12b2 0x181c2bc806303be))) (q (q (w 0x16bc3e381a50b02 0x121c12b850f0b6a 0x3b426e82bd05f2 0x174c20280b106ee) (w 0x140178016800f 0xe6c001870f0032 0xe1c02c40038052 0x234442d810b052a)) (q (w 0xc32c84f502ae 0x14e42c481011152 0x135c30085790c92 0x130c38680050d9a) (w 0xaf4009803f0df6 0x1bec261870d08ee 0x13043864003807e 0xe001802b0e22))))))) (q (q (q (q (w 0x1bec3818439000d 0x18e4091870d0986 0x1c344cd80050d9a 0x1b3400186db0246) (w 0x1aac45480050026 0xa003c4710007 0x440da401388ea 0x5e01380408023)) (q (w 0x133c26281430005 0xc8c1b785d48033 0x5ac1fc8433085e 0x342e9850b0e5e) (w 0x4041dc84f7057a 0x1b3c19f83ab01da 0x1400480070dba 0x2600c80110006))) (q (q (w 0xa400480270045 0x260018475000a 0x1b72006c02d0d9d 0x1e004800704be) (w 0x3400380210061 0x1202008c009000a 0xbc222832b0002 0xa405883370886)) (q (w 0x44321839b0042 0x14004800d0246 0x11740014001800e 0xc2c88000800f) (w 0x1a9a000c0130012 0x176435684c3000e 0x600080050032 0xdc007400389a6)))) (q (q (q (w 0x40198029003e 0x84429c8014800f 0xa426b86030c02 0xec0518039050e) (w 0x10c000800b0066 0x24263870c8013 0x142a740098002 0x2e004800109a2)) (q (w 0x1344002845b06f1 0x2600180010012 0x5cc0d081e90311 0xa400f800700c2) (w 0x2400080390066 0x9416481a0800f 0x1fc19b801d0036 0xe4019803b000a))) (q (q (w 0xc36e80010016 0x10fc00480070c86 0xe00b80010012 0x400184d11395) (w 0x44e2852d0003 0x600083068007 0x423484570df5 0x30986)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h44 h52 h58 h59 h64 h79 h100 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2637238 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1144 21),Z2388,Z3864⟩,⟨Z336,(R u85 Z1481 85),(R u101 (R u85 Z2736 85) 101),Z4023⟩,⟨Z565,(R Z1812 u100 100),Z3247,Z4153⟩,⟨(R u85 (R u65 Z868 65) 85),Z2117,Z3614,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u65 Z62 65),Z1214,(R (R Z2458 u44 44) u64 64),Z3896⟩,⟨(R (R Z455 u89 89) u105 105),Z1532,Z2814,Z4055⟩,⟨Z618,(R u37 Z1913 37),Z3333,Z618⟩,⟨Z944,(R (R Z2193 u44 44) u59 59),Z3707,Z944⟩⟩,⟨⟨(R u1 Z104 1),Z1326,Z2586,(R Z3936 u120 120)⟩,⟨Z481,Z1566,(R u123 (R u121 Z3026 121) 123),Z4097⟩,⟨Z720,(R u37 Z1972 37),Z3471,Z720⟩,⟨(R Z1010 u28 28),Z2329,Z3752,(R Z1010 u28 28)⟩⟩,⟨⟨Z175,Z1423,(R u52 (R u36 Z2655 36) 52),Z3982⟩,⟨Z505,(R u101 (R u65 Z1698 65) 101),(R u57 Z3112 57),Z4132⟩,⟨(R u32 Z796 32),Z2025,Z3550,(R u32 Z796 32)⟩,⟨(R u21 Z1081 21),Z2356,Z3820,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1159 85),(R Z2404 u15 15),Z3874⟩,⟨Z370,(R u32 Z1501 32),Z2767,Z4027⟩,⟨(R (R Z590 u28 28) u44 44),(R u36 Z1822 36),Z3302,Z4157⟩,⟨Z906,(R (R Z2141 u44 44) u58 58),Z3619,Z906⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1242 57),Z2478,Z3908⟩,⟨Z463,Z1544,Z2829,Z4059⟩,⟨(R u79 Z647 79),(R u101 Z1935 101),Z3352,(R u79 Z647 79)⟩,⟨Z959,Z2253,Z3713,Z959⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1339 u89 89) u122 122),Z2594,Z3944⟩,⟨Z491,(R u79 Z1596 79),(R u123 (R u121 Z3036 121) 123),Z4117⟩,⟨(R u79 Z771 79),(R u101 Z1986 101),Z3500,(R u79 Z771 79)⟩,⟨(R Z1039 u116 116),Z2335,Z3760,(R Z1039 u116 116)⟩⟩,⟨⟨Z184,Z1434,(R u52 (R u36 Z2659 36) 52),Z3998⟩,⟨Z520,(R u36 Z1727 36),(R (R Z3179 u58 58) u64 64),(R Z4137 u120 120)⟩,⟨(R u79 Z805 79),(R u36 Z2030 36),Z3568,(R u79 Z805 79)⟩,⟨(R u85 Z1104 85),Z2366,Z3829,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,(R u79 Z2415 79),Z3879⟩,⟨Z403,(R u32 Z1512 32),Z2777,Z4041⟩,⟨Z605,(R (R u36 Z1840 36) u44 44),Z3318,(R Z4164 u120 120)⟩,⟨Z924,(R (R Z2164 u105 105) u122 122),Z3663,Z924⟩⟩,⟨⟨(R u65 Z71 65),Z1288,Z2485,Z3915⟩,⟨Z472,(R Z1548 u96 96),Z2863,Z4082⟩,⟨Z671,Z1957,Z3433,Z671⟩,⟨Z970,Z2262,Z3719,Z970⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1363 u28 28) u59 59),(R Z2620 u59 59),Z3951⟩,⟨Z497,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u123 (R u121 Z3040 121) 123),Z4122⟩,⟨(R u79 Z775 79),Z2009,Z3517,(R u79 Z775 79)⟩,⟨(R u85 Z1060 85),Z2342,Z3769,(R u85 Z1060 85)⟩⟩,⟨⟨Z290,(R Z1441 u96 96),(R u52 (R u36 Z2664 36) 52),Z4004⟩,⟨Z532,(R Z1760 u100 100),(R (R Z3205 u122 122) u125 125),(R Z4144 u120 120)⟩,⟨(R u79 Z812 79),Z2052,Z3574,(R u79 Z812 79)⟩,⟨(R u85 Z1111 85),Z2371,Z3840,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1197 32),(R u79 Z2424 79),Z3883⟩,⟨(R u1 Z408 1),(R u32 Z1516 32),(R Z2802 u120 120),Z4047⟩,⟨Z613,(R u37 Z1906 37),Z3325,Z613⟩,⟨Z929,(R Z2169 u122 122),Z3670,Z929⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1310 u28 28) u58 58),Z2541,Z3929⟩,⟨Z476,(R u32 Z1557 32),(R u57 Z2925 57),Z4089⟩,⟨Z702,(R u37 Z1961 37),Z3439,Z702⟩,⟨Z985,(R Z2273 u100 100),Z3737,Z985⟩⟩,⟨⟨(R u36 Z159 36),(R Z1367 u59 59),(R u52 Z2651 52),(R Z3957 u120 120)⟩,⟨Z501,(R u37 (R u1 Z1672 1) 37),(R u123 Z3088 123),Z4126⟩,⟨Z790,Z2019,Z3524,Z790⟩,⟨Z1076,Z2348,Z3789,Z1076⟩⟩,⟨⟨(R u79 Z331 79),(R u21 Z1452 21),(R u37 (R u21 Z2710 21) 37),Z4011⟩,⟨(R u79 Z545 79),(R u36 Z1773 36),(R (R Z3232 u59 59) u64 64),Z4149⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z2070 57),Z3579,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1130 21),Z2382,Z3859,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),Z2390,Z3866⟩,⟨(R u79 Z343 79),(R u85 Z1487 85),(R u101 (R u85 Z2742 85) 101),Z4024⟩,⟨Z576,(R Z1813 u100 100),(R Z3261 u125 125),(R Z4154 u120 120)⟩,⟨Z883,Z2135,Z3615,Z883⟩⟩,⟨⟨(R u65 Z63 65),Z1220,(R (R Z2460 u44 44) u64 64),Z3899⟩,⟨Z459,Z1533,Z2815,Z4056⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 Z1932 101),Z3337,(R (R Z639 u5 5) u15 15)⟩,⟨Z945,(R (R Z2194 u44 44) u59 59),Z3708,Z945⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1336 u89 89) u122 122),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3937⟩,⟨Z486,Z1571,(R u123 (R u121 Z3027 121) 123),Z4098⟩,⟨Z721,(R u37 Z1974 37),Z3488,Z721⟩,⟨Z1036,Z2330,Z3756,Z1036⟩⟩,⟨⟨Z178,Z1424,(R u52 Z2656 52),Z3986⟩,⟨Z512,Z1712,(R u57 Z3117 57),Z4133⟩,⟨(R u32 Z797 32),Z2026,Z3563,(R u32 Z797 32)⟩,⟨(R u21 Z1083 21),Z2358,Z3823,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1167 85),(R Z2406 u15 15),Z3875⟩,⟨Z372,(R u32 Z1503 32),Z2768,(R Z4030 u120 120)⟩,⟨(R (R Z591 u28 28) u44 44),(R u52 (R u36 Z1824 36) 52),(R (R Z3312 u96 96) u120 120),Z4158⟩,⟨Z921,(R (R Z2143 u44 44) u58 58),Z3620,Z921⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1245 57),Z2482,Z3910⟩,⟨Z465,Z1545,Z2849,(R Z4061 u120 120)⟩,⟨(R u79 Z648 79),(R u101 Z1937 101),Z3412,(R u79 Z648 79)⟩,⟨Z967,Z2255,Z3715,Z967⟩⟩,⟨⟨Z139,(R Z1340 u122 122),(R u52 Z2600 52),Z3945⟩,⟨Z492,(R u79 Z1599 79),(R u123 (R u121 Z3037 121) 123),Z4119⟩,⟨(R u79 Z772 79),(R u101 Z1987 101),Z3501,(R u79 Z772 79)⟩,⟨(R Z1041 u116 116),Z2339,Z3762,(R Z1041 u116 116)⟩⟩,⟨⟨Z284,Z1435,(R u52 (R u36 Z2661 36) 52),Z4000⟩,⟨Z521,Z1755,(R (R Z3180 u58 58) u64 64),Z4138⟩,⟨(R u79 Z807 79),Z2031,Z3569,(R u79 Z807 79)⟩,⟨(R u85 Z1106 85),Z2367,Z3830,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1187 32),Z2416,Z3880⟩,⟨Z404,(R u32 Z1513 32),Z2796,Z4042⟩,⟨Z606,(R u37 (R Z1888 u5 5) 37),Z3319,Z4165⟩,⟨Z925,(R (R Z2166 u105 105) u122 122),Z3665,Z925⟩⟩,⟨⟨Z87,Z1293,Z2486,Z3918⟩,⟨Z473,(R Z1550 u96 96),(R Z2883 u64 64),Z4084⟩,⟨Z677,Z1958,Z3434,Z677⟩,⟨Z971,Z2265,Z3722,Z971⟩⟩,⟨⟨Z152,(R (R Z1364 u28 28) u59 59),(R (R Z2643 u113 113) u116 116),Z3952⟩,⟨Z498,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u123 (R u121 Z3041 121) 123),Z4123⟩,⟨(R u79 Z776 79),Z2011,Z3519,(R u79 Z776 79)⟩,⟨(R u85 Z1061 85),Z2343,Z3773,(R u85 Z1061 85)⟩⟩,⟨⟨Z291,(R Z1442 u96 96),(R u52 Z2665 52),Z4008⟩,⟨(R u79 Z539 79),(R Z1761 u100 100),(R (R Z3207 u122 122) u125 125),Z4145⟩,⟨Z814,(R (R Z2058 u100 100) u120 120),Z3575,Z814⟩,⟨(R u85 Z1112 85),Z2373,Z3841,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1200 32),Z2429,Z3884⟩,⟨(R u1 Z411 1),Z1518,(R Z2803 u120 120),Z4049⟩,⟨Z614,(R u37 Z1907 37),Z3327,Z614⟩,⟨Z932,Z2170,Z3680,Z932⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1311 u28 28) u58 58),Z2548,Z3930⟩,⟨Z478,(R u32 Z1558 32),(R u57 Z2926 57),Z4090⟩,⟨Z709,(R u37 Z1969 37),Z3441,Z709⟩,⟨Z988,(R u37 Z2278 37),Z3739,Z988⟩⟩,⟨⟨Z162,(R u123 Z1385 123),(R u52 Z2652 52),Z3958⟩,⟨Z502,(R u37 (R u1 Z1677 1) 37),(R (R Z3104 u116 116) u122 122),(R Z4129 u120 120)⟩,⟨(R u32 Z791 32),Z2020,Z3525,(R u32 Z791 32)⟩,⟨(R u21 Z1077 21),Z2349,Z3810,(R u21 Z1077 21)⟩⟩,⟨⟨Z333,(R u21 Z1456 21),(R u37 (R u21 Z2716 21) 37),Z4012⟩,⟨Z546,(R u36 Z1774 36),(R (R Z3233 u59 59) u64 64),(R Z4150 u120 120)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2074 57),Z3591,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1131 21),Z2383,Z3860,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1157 85),Z2394,Z3868⟩,⟨(R u79 Z344 79),(R (R Z1496 u89 89) u125 125),Z2753,Z4025⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1814 u100 100),Z3293,(R Z4155 u120 120)⟩,⟨Z901,(R (R Z2138 u44 44) u58 58),Z3616,Z901⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1232 u96 96) u120 120),(R (R Z2461 u44 44) u64 64),Z3905⟩,⟨Z460,Z1536,Z2823,Z4057⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 Z1933 101),Z3339,(R (R Z640 u5 5) u15 15)⟩,⟨Z954,(R (R Z2195 u44 44) u59 59),Z3710,Z954⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1337 u89 89) u122 122),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3942⟩,⟨Z488,(R u79 Z1591 79),(R u123 (R u121 Z3028 121) 123),Z4115⟩,⟨Z723,Z1983,Z3491,Z723⟩,⟨(R Z1037 u116 116),Z2332,Z3758,(R Z1037 u116 116)⟩⟩,⟨⟨Z179,Z1428,(R u52 (R u36 Z2657 36) 52),Z3992⟩,⟨Z515,(R u36 Z1723 36),(R u57 Z3118 57),Z4134⟩,⟨(R Z799 u15 15),(R u36 Z2028 36),Z3564,(R Z799 u15 15)⟩,⟨(R u21 Z1085 21),Z2359,Z3824,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1169 85),Z2411,Z3876⟩,⟨Z400,(R u32 Z1504 32),Z2773,Z4031⟩,⟨Z595,(R u52 (R u36 Z1828 36) 52),(R (R Z3315 u96 96) u120 120),(R Z4162 u120 120)⟩,⟨Z922,Z2154,Z3653,Z922⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1248 57),Z2483,Z3911⟩,⟨Z469,Z1546,Z2852,Z4062⟩,⟨(R u79 Z656 79),(R u101 Z1938 101),Z3415,(R u79 Z656 79)⟩,⟨Z968,Z2256,Z3716,Z968⟩⟩,⟨⟨Z141,Z1341,(R u52 Z2601 52),Z3948⟩,⟨Z495,(R u32 Z1609 32),(R u123 (R u121 Z3038 121) 123),(R Z4120 u120 120)⟩,⟨(R u79 Z773 79),(R u101 Z1988 101),Z3505,(R u79 Z773 79)⟩,⟨(R u21 Z1044 21),Z2340,Z3763,(R u21 Z1044 21)⟩⟩,⟨⟨Z287,Z1436,(R u52 Z2662 52),Z4002⟩,⟨Z522,Z1757,(R (R Z3181 u58 58) u64 64),Z4140⟩,⟨(R u79 Z808 79),Z2035,Z3570,(R u79 Z808 79)⟩,⟨(R u85 Z1107 85),Z2368,Z3833,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1191 32),(R u79 Z2417 79),Z3881⟩,⟨Z405,(R u32 Z1514 32),Z2797,Z4043⟩,⟨Z607,(R u101 Z1895 101),Z3321,Z4166⟩,⟨Z926,(R (R Z2167 u105 105) u122 122),Z3666,Z926⟩⟩,⟨⟨Z88,Z1294,Z2487,Z3921⟩,⟨Z474,Z1553,(R u57 Z2923 57),Z4086⟩,⟨Z684,(R u37 Z1959 37),Z3436,Z684⟩,⟨Z972,Z2268,Z3724,Z972⟩⟩,⟨⟨Z155,(R (R Z1365 u28 28) u59 59),(R u52 Z2649 52),Z3953⟩,⟨Z499,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3052,Z4124⟩,⟨Z777,(R u36 Z2016 36),Z3521,Z777⟩,⟨(R u85 Z1065 85),Z2345,Z3774,(R u85 Z1065 85)⟩⟩,⟨⟨Z293,(R Z1443 u96 96),(R u52 (R u36 Z2666 36) 52),(R Z4009 u120 120)⟩,⟨(R u79 Z543 79),Z1765,(R (R Z3209 u122 122) u125 125),Z4147⟩,⟨Z816,(R (R Z2060 u100 100) u120 120),Z3577,Z816⟩,⟨Z1128,Z2374,Z3854,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1202 32),Z2435,Z3885⟩,⟨(R u1 Z417 1),Z1519,Z2806,Z4052⟩,⟨Z616,(R u37 Z1910 37),Z3328,Z616⟩,⟨Z936,Z2188,Z3684,Z936⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1312 u28 28) u58 58),Z2560,Z3932⟩,⟨Z479,(R u32 Z1560 32),(R u57 Z2928 57),(R Z4095 u120 120)⟩,⟨Z718,(R u37 Z1970 37),Z3443,Z718⟩,⟨Z989,Z2299,Z3742,Z989⟩⟩,⟨⟨Z172,(R Z1388 u89 89),(R u52 (R u36 Z2653 36) 52),Z3959⟩,⟨Z503,(R u37 (R u1 Z1678 1) 37),(R u57 Z3106 57),Z4130⟩,⟨(R u32 Z793 32),(R u36 Z2022 36),Z3545,(R u32 Z793 32)⟩,⟨(R u21 Z1078 21),Z2351,Z3813,(R u21 Z1078 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1470,(R u37 (R u21 Z2719 21) 37),Z4017⟩,⟨(R u79 Z550 79),Z1782,(R (R Z3234 u59 59) u64 64),Z4151⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2076 57),Z3593,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1133 21),Z2385,Z3861,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 Z1158 85),Z2399,Z3873⟩,⟨(R u79 Z346 79),Z1500,Z2764,Z4026⟩,⟨(R (R Z589 u28 28) u44 44),(R u52 (R u36 Z1821 36) 52),Z3296,Z4156⟩,⟨Z903,(R (R Z2140 u44 44) u58 58),Z3618,Z903⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1239 57),Z2473,Z3907⟩,⟨Z462,Z1543,Z2824,Z4058⟩,⟨(R u79 Z645 79),(R u101 Z1934 101),Z3341,(R u79 Z645 79)⟩,⟨Z956,(R Z2218 u105 105),Z3712,Z956⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1338 u89 89) u122 122),(R (R Z2593 u116 116) u122 122),Z3943⟩,⟨Z489,(R u79 Z1595 79),(R u123 (R u121 Z3029 121) 123),Z4116⟩,⟨(R u79 Z761 79),(R u101 Z1985 101),Z3495,(R u79 Z761 79)⟩,⟨(R Z1038 u116 116),Z2333,Z3759,(R Z1038 u116 116)⟩⟩,⟨⟨Z181,Z1430,(R u52 Z2658 52),Z3996⟩,⟨Z516,(R u36 Z1726 36),Z3158,Z4135⟩,⟨(R u79 Z804 79),(R u36 Z2029 36),Z3566,(R u79 Z804 79)⟩,⟨(R u85 Z1103 85),Z2362,Z3825,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1171 85),(R u79 Z2412 79),Z3878⟩,⟨Z401,(R u32 Z1511 32),Z2776,Z4039⟩,⟨Z603,(R u52 (R u36 Z1834 36) 52),Z3317,(R Z4163 u120 120)⟩,⟨Z923,Z2158,Z3661,Z923⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1251 57),Z2484,(R Z3914 u120 120)⟩,⟨Z471,(R Z1547 u96 96),(R Z2855 u120 120),Z4063⟩,⟨(R Z669 u69 69),(R u101 Z1941 101),Z3432,(R Z669 u69 69)⟩,⟨Z969,Z2261,Z3718,Z969⟩⟩,⟨⟨Z149,Z1353,Z2613,Z3950⟩,⟨Z496,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u123 (R u121 Z3039 121) 123),Z4121⟩,⟨(R u79 Z774 79),(R u101 Z2000 101),Z3512,(R u79 Z774 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2341,Z3764,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z288,Z1440,(R u52 (R u36 Z2663 36) 52),Z4003⟩,⟨Z528,Z1758,(R (R Z3184 u58 58) u64 64),Z4141⟩,⟨(R u79 Z810 79),Z2046,Z3572,(R u79 Z810 79)⟩,⟨(R u85 Z1110 85),Z2370,Z3835,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1193 32),(R u79 Z2418 79),Z3882⟩,⟨Z406,(R u32 Z1515 32),Z2798,(R Z4046 u120 120)⟩,⟨Z612,(R u101 (R Z1904 u69 69) 101),Z3322,Z4167⟩,⟨Z927,(R (R Z2168 u105 105) u122 122),Z3668,Z927⟩⟩,⟨⟨(R u1 Z90 1),Z1305,Z2511,Z3927⟩,⟨Z475,(R u32 Z1554 32),(R u57 Z2924 57),Z4088⟩,⟨Z698,(R u37 Z1960 37),Z3437,Z698⟩,⟨Z979,(R Z2270 u100 100),Z3735,Z979⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1366 u28 28) u59 59),(R u52 (R u36 Z2650 36) 52),Z3954⟩,⟨Z500,(R u37 (R u1 Z1666 1) 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4125⟩,⟨(R u32 Z789 32),(R u36 Z2017 36),Z3522,(R u32 Z789 32)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2346,Z3780,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1449 21),(R u52 (R u36 Z2667 36) 52),(R Z4010 u120 120)⟩,⟨(R u79 Z544 79),(R u36 Z1770 36),Z3211,Z4148⟩,⟨Z818,(R u57 Z2067 57),Z3578,Z818⟩,⟨Z1129,Z2375,Z3858,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1205,(R (R Z2456 u44 44) u64 64),Z3886⟩,⟨(R u65 Z434 65),Z1525,Z2811,Z4054⟩,⟨Z617,(R u37 Z1911 37),Z3331,Z617⟩,⟨Z941,(R (R Z2191 u44 44) u59 59),Z3689,Z941⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1314 u28 28) u58 58),(R Z2566 u58 58),Z3933⟩,⟨Z480,(R u32 Z1562 32),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4096 u120 120)⟩,⟨Z719,(R u37 Z1971 37),Z3447,Z719⟩,⟨Z990,(R (R Z2325 u105 105) u125 125),Z3746,Z990⟩⟩,⟨⟨Z173,Z1422,(R u52 Z2654 52),Z3960⟩,⟨Z504,(R u101 (R u65 Z1692 65) 101),(R u57 Z3111 57),Z4131⟩,⟨(R u32 Z794 32),(R u36 Z2024 36),Z3546,(R u32 Z794 32)⟩,⟨(R u21 Z1080 21),Z2353,Z3817,(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1475 85),(R u37 (R u21 Z2720 21) 37),Z4021⟩,⟨(R u79 Z555 79),Z1785,(R (R Z3236 u59 59) u64 64),Z4152⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2080 57),Z3602,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1142 21),Z2387,Z3863,(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
