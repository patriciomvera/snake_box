import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10603487262) (lf 155655) (lf 155655)) (lf 1384489) (lf 15906480269) (lf 64329148555315)) (node (node (lf 114910844559501) (lf 16643981379) (lf 114910844559501) (lf 114910844559501)) (lf 132503030800529) (lf 7852433491) (lf 3277077)) (node (lf 118209782145159) (lf 33539064422427) (lf 120410617757850) (lf 3342667)) (node (lf 846764701413228684) (lf 127008023060679) (lf 108807456308923179341512744) (lf 3277173))) (node (node (node (lf 11208302727) (lf 12482723875) (lf 11208302727) (lf 11208302727)) (lf 58827831877675) (lf 62127843434573) (lf 66528306159669)) (node (node (lf 10403094675) (lf 14630559834) (lf 10403094675) (lf 10403094675)) (lf 92487031319405306755432466) (lf 12617996333166656897046) (lf 3260709)) (node (lf 7969714099905612644488) (lf 4094124085) (lf 6376054815) (lf 3178841)) (node (lf 2214846489) (lf 7047159881) (lf 59930564976683) (lf 3539327))) (node (node (node (lf 352267) (lf 16241279011) (lf 352267) (lf 352267)) (lf 7315234859) (lf 132505178546321) (lf 1693419988130267224)) (node (node (lf 117110136316053) (lf 133056611369066) (lf 117110136316053) (lf 117110136316053)) (lf 958517) (lf 66526426882073) (lf 3309875)) (node (lf 50031738707987) (lf 1499295) (lf 128658297348258) (lf 3539297)) (node (lf 88521290514576) (lf 50033081278475) (lf 62129722712109) (lf 133050571571216))) (node (node (node (lf 112711552966797) (lf 113262180548666) (lf 112711552966797) (lf 112711552966797)) (lf 401447) (lf 118211795902611) (lf 3162371)) (node (lf 84022336846697872777953286) (lf 100617260679318) (lf 1117012018962530456) (lf 3473729)) (node (lf 120409073868947) (lf 1745097) (lf 128108608643271) (lf 3457387)) (node (lf 1482921) (lf 1053955576194228362) (lf 62129722499121) (lf 133051108442136)))) (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (lf 7046832169) (lf 5436465227) (lf 1666395641519685682)) (node (node (lf 936845489248239752) (lf 126457662455886) (lf 936845489248239752) (lf 936845489248239752)) (lf 131953274978448) (lf 7852499029) (lf 3244315)) (node (lf 7896026202252887867526) (lf 1414163272303001626) (lf 6241869853) (lf 3490127)) (node (lf 2214846491) (lf 118211393151111) (lf 132506789404873) (lf 3375481))) (node (node (node (lf 13356032135) (lf 13825761358) (lf 13356032135) (lf 13356032135)) (lf 58827831861259) (lf 5436465169) (lf 136905641320661)) (node (node (lf 12013723795) (lf 133055537627226) (lf 12013723795) (lf 12013723795)) (lf 133603213615283) (lf 119311441748119) (lf 3211559)) (node (lf 972865490711117960) (lf 4094009373) (lf 6241787937) (lf 3490139)) (node (lf 2214830105) (lf 13490512009) (lf 1630361895557480490) (lf 9663963152))) (node (node (node (lf 10403029131) (lf 102266795671606) (lf 10403029131) (lf 10403029131)) (lf 7315365933) (lf 50033618231379) (lf 16712106200)) (node (node (lf 17044108140563) (lf 136355683172466) (lf 17044108140563) (lf 17044108140563)) (lf 16443154611) (lf 5973286937) (lf 3211577)) (node (lf 87421711769747) (lf 4094042145) (lf 860261) (lf 3359079)) (node (lf 417827) (lf 120410416455883) (lf 132507057873101) (lf 10200834072))) (node (node (node (lf 253969) (lf 126456320278586) (lf 253969) (lf 253969)) (lf 401453) (lf 133605361377491) (lf 3260675)) (node (lf 118207768879251) (lf 991287) (lf 51133398278219) (lf 3178821)) (node (lf 8043618172539944263818) (lf 47834058006599) (lf 127558852821190) (lf 3342701)) (node (lf 3691323431) (lf 5436448843) (lf 1657386792527724592) (lf 10940022812)))) (node (node (node (node (lf 89070240874630) (lf 10604027934) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 114363102478534) (lf 133605898215603)) (node (node (lf 1204243) (lf 136353267253326) (lf 1204243) (lf 1204243)) (lf 63225878454323) (lf 16443449557) (lf 3408159)) (node (lf 5972893719) (lf 12685107371) (lf 778331) (lf 3342673)) (node (lf 10805829787) (lf 1035941177416278150) (lf 136905372803273) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 14631067738) (lf 92919001325703) (lf 92919001325703)) (lf 129204227498123) (lf 7583965201) (lf 16712114389)) (node (node (lf 14161436819) (lf 16107044965) (lf 14161436819) (lf 14161436819)) (lf 8929043885775664726162) (lf 118761685926038) (lf 3309867)) (node (lf 50029859676187) (lf 103916399599773) (lf 1585318752055590944) (lf 3277149)) (node (lf 2214797329) (lf 15638143177) (lf 129758144512202) (lf 9664225296))) (node (node (node (lf 13624369291) (lf 119858981978166) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 63228026216531) (lf 16443613373)) (node (lf 47832447000599) (lf 1098981675319574676) (lf 119311441764505) (lf 3473723)) (node (lf 120407060603027) (lf 614467) (lf 57731273482311) (lf 3539303)) (node (lf 1466531) (lf 120410282221707) (lf 16175177933) (lf 10201096216))) (node (node (node (lf 5301854219) (lf 136351925076026) (lf 5301854219) (lf 5301854219)) (lf 925745) (lf 1089990970954121427) (lf 3449251)) (node (lf 100615582834823) (lf 991285) (lf 12765570287955625001034) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 47834057990151) (lf 127008761233574) (lf 3457393)) (node (lf 6912532487) (lf 7315529805) (lf 132506789224625) (lf 117658213859356)))) (node (node (node (node (lf 581639) (lf 133051511095326) (lf 581639) (lf 581639)) (lf 1044931881915957384) (lf 13960339654) (lf 1099011914909499570)) (node (node (lf 5570224147) (lf 128657222615126) (lf 5570224147) (lf 5570224147)) (lf 63225610002451) (lf 1761367) (lf 3522847)) (node (lf 119307280507029) (lf 12550824107) (lf 6376087639) (lf 3408215)) (node (lf 1318945) (lf 5973286983) (lf 1080992019110232232) (lf 3408255))) (node (node (node (lf 900812294115631238) (lf 15704342563) (lf 900812294115631238) (lf 900812294115631238)) (lf 1053936882281627786) (lf 132505178595529) (lf 2039929)) (node (node (lf 117108257235091) (lf 131956831289446) (lf 117108257235091) (lf 117108257235091)) (lf 4094074931) (lf 5973401685) (lf 3506479)) (node (lf 50029859659795) (lf 12684992669) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 88521357631633) (lf 1663051) (lf 1062978719843958954) (lf 9664503824))) (node (node (node (lf 112709673787531) (lf 131953610063926) (lf 112709673787531) (lf 112709673787531)) (lf 15906349229) (lf 102158438002440724053245970) (lf 1933500)) (node (lf 30238650327047) (lf 3691307031) (lf 136903762026649) (lf 3309885)) (node (lf 102815008776339) (lf 696393) (lf 1612345848116297798) (lf 3342697)) (node (lf 1384611) (lf 129206509461643) (lf 1080994218401956012) (lf 10201374744))) (node (node (node (lf 647175) (lf 15435874371) (lf 647175) (lf 647175)) (lf 3288670225) (lf 1089990970954113170) (lf 3383707)) (node (lf 118209782145171) (lf 11511308763640348606488) (lf 120410684874907) (lf 3342663)) (node (lf 103914386186381) (lf 98531217785703672605851654) (lf 62129454243881) (lf 3391859)) (node (lf 127004935774343) (lf 15906480331) (lf 132506722107568) (lf 128653330300956))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10940039198) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 335911) (lf 1062963875027697804) (lf 63228563054643)) (node (node (lf 114910844690577) (lf 117661569302606) (lf 114910844690577) (lf 114910844690577)) (lf 97318323159184) (lf 6241853525) (lf 3162391)) (node (lf 6715326495144419672198) (lf 32439015923739) (lf 120410617757850) (lf 3359055)) (node (lf 846763051944411276) (lf 118210990497927) (lf 108807751456828358694338600) (lf 3309941))) (node (node (node (lf 13355786375) (lf 12483584058) (lf 13355786375) (lf 13355786375)) (lf 3959775243) (lf 5436465225) (lf 13724904574675183108148)) (node (node (lf 12013707411) (lf 126458467762266) (lf 12013707411) (lf 12013707411)) (lf 100617462112403) (lf 12617996333166656798742) (lf 3309861)) (node (lf 972865490711134356) (lf 4094124077) (lf 6375989279) (lf 3211609)) (node (lf 2214846481) (lf 14027399367) (lf 1630362445917470794) (lf 83572547584016))) (node (node (node (lf 614411) (lf 16241680498) (lf 614411) (lf 614411)) (lf 4094042157) (lf 1080978823360118984) (lf 136905641238745)) (node (node (lf 954862087250813074) (lf 136355146301546) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852236853) (lf 8120901717) (lf 3326259)) (node (lf 50031738707979) (lf 12483739806) (lf 133056343859362) (lf 3162467)) (node (lf 1335331) (lf 58829979607051) (lf 13429720636300764741676) (lf 136349106503696))) (node (node (node (lf 918828891648401546) (lf 117660227125306) (lf 918828891648401546) (lf 918828891648401546)) (lf 352295) (lf 133605361361107) (lf 3187075)) (node (lf 84023517546404981246148614) (lf 450613) (lf 1117012018962432152) (lf 3506497)) (node (lf 120409073868939) (lf 1745101) (lf 128108608643239) (lf 3178861)) (node (lf 1482925) (lf 1053962173263995018) (lf 62129454063665) (lf 136349643374616)))) (node (node (node (node (lf 1204363) (lf 113260301500446) (lf 1204363) (lf 1204363)) (lf 860201) (lf 5436465223) (lf 1666395090623021106)) (node (node (lf 936845490254913676) (lf 128656685744206) (lf 936845490254913676) (lf 936845490254913676)) (lf 1466419) (lf 14564368595) (lf 3490077)) (node (lf 7896026205551489900678) (lf 1414163272302936090) (lf 6241820701) (lf 3178833)) (node (lf 2214846487) (lf 127007486173319) (lf 132506789404841) (lf 3424633))) (node (node (node (lf 891803995751907463) (lf 14362001443) (lf 891803995751907463) (lf 891803995751907463)) (lf 90068884532266470469812234) (lf 7583965261) (lf 136905641320629)) (node (node (lf 14161207443) (lf 136354072559706) (lf 14161207443) (lf 14161207443)) (lf 133602945163411) (lf 119311441649815) (lf 3309863)) (node (lf 1269787) (lf 11658617006051033448476) (lf 5973352481) (lf 3178845)) (node (lf 2214830097) (lf 14564335817) (lf 130307900334283) (lf 10939924496))) (node (node (node (lf 11476770955) (lf 12214362166) (lf 11476770955) (lf 11476770955)) (lf 11879686315) (lf 63227757764691) (lf 136905574121688)) (node (lf 17044108140551) (lf 12685058197) (lf 8120901657) (lf 3309881)) (node (lf 87421711769739) (lf 401441) (lf 893029) (lf 3408231)) (node (lf 811043) (lf 129206509478091) (lf 15906726093) (lf 10939990040))) (node (node (node (lf 5301854225) (lf 128655343566906) (lf 5301854225) (lf 5301854225)) (lf 401449) (lf 120410953375891) (lf 3293443)) (node (lf 87421443301511) (lf 8120623145) (lf 51133398278171) (lf 3195205)) (node (lf 8043618171440365453450) (lf 56630151028807) (lf 127558852821158) (lf 3285391)) (node (lf 6912548903) (lf 6241755211) (lf 1657386792259289136) (lf 100066027552796)))) (node (node (node (node (lf 1105927) (lf 126454441230366) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 114363102478534) (lf 134156727894226)) (node (node (lf 5570207763) (lf 119861129461846) (lf 5570207763) (lf 5570207763)) (lf 63225475784723) (lf 14564368533) (lf 3440927)) (node (lf 5972893717) (lf 12685107355) (lf 778327) (lf 3162451)) (node (lf 10805829783) (lf 1035945575462789254) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 1335397) (lf 110511187370119) (lf 110511187370119)) (lf 129205167022219) (lf 101553901283135817486237712) (lf 16712114357)) (node (node (lf 7748434236364146507923) (lf 16241279077) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8929061900174174208146) (lf 118761685827734) (lf 3359023)) (node (lf 32437539397651) (lf 12685107373) (lf 1585318751787155488) (lf 3342685)) (node (lf 270361) (lf 14564270217) (lf 129758144512170) (lf 113259361976336))) (node (node (node (lf 13624500363) (lf 12214640694) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 50033618214931) (lf 1999084)) (node (lf 30238650327059) (lf 1499191) (lf 136903762043081) (lf 3506491)) (node (lf 102814874558603) (lf 680003) (lf 57731273482279) (lf 3178857)) (node (lf 1859747) (lf 129206375243915) (lf 16175177901) (lf 113259898847256))) (node (node (node (lf 647179) (lf 13825065027) (lf 647179) (lf 647179)) (lf 7583703057) (lf 981902380739747986) (lf 3482023)) (node (lf 118207768879239) (lf 335897) (lf 12765570287955625000986) (lf 3162439)) (node (lf 85837127663781805736280076) (lf 56630151012359) (lf 1908841) (lf 3482023)) (node (lf 88859811120682653817520134) (lf 5436448781) (lf 132506990739664) (lf 119857237147676)))) (node (node (node (node (lf 4764917767) (lf 136350046027806) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 13893189830) (lf 133605831098546)) (node (node (lf 3422773267) (lf 131955757547606) (lf 3422773267) (lf 3422773267)) (lf 63225878437907) (lf 48934106587159) (lf 3178789)) (node (lf 119307817394327) (lf 12550824091) (lf 6376087631) (lf 3424599)) (node (lf 2214846493) (lf 7047028807) (lf 1117020816129196200) (lf 3441023))) (node (node (node (lf 900812294652502150) (lf 15704809578) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 114912858284177) (lf 66528306077785)) (node (node (lf 99516339626131) (lf 133056342933606) (lf 99516339626131) (lf 99516339626131)) (lf 7852171315) (lf 5973401673) (lf 3522863)) (node (lf 32437673615371) (lf 851282596235411612) (lf 106994141352965631956762658) (lf 3473761)) (node (lf 88521357598865) (lf 50033081294923) (lf 129207784521898) (lf 126453501706256))) (node (node (node (lf 95118293049483) (lf 133053121708086) (lf 95118293049483) (lf 95118293049483)) (lf 15906218125) (lf 102158438020455122562727954) (lf 16376496316)) (node (lf 47830836371463) (lf 1396146124410372118) (lf 136903761928345) (lf 3350935)) (node (lf 120407194820755) (lf 696397) (lf 1612345848116297766) (lf 3359083)) (node (lf 1417379) (lf 129207314768011) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 647199) (lf 15704342595) (lf 647199) (lf 647199)) (lf 7583703081) (lf 1744981) (lf 3162383)) (node (lf 100615985488007) (lf 1531963) (lf 14698561738) (lf 3162443)) (node (lf 6936696433977169445004) (lf 118211393167559) (lf 66527500755017) (lf 3424627)) (node (lf 127005875298439) (lf 13758980237) (lf 1085497268139327664) (lf 131951865233436))))) (node (node (node (node (node (lf 1138823) (lf 100066161770526) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 1695823) (lf 1666395641519816786)) (node (node (lf 792721505079361672) (lf 119860592590926) (lf 792721505079361672) (lf 792721505079361672)) (lf 131953275011240) (lf 7852466261) (lf 3211543)) (node (lf 7895918115861830975622) (lf 11584825526706189451290) (lf 6241869909) (lf 3408207)) (node (lf 846764701413179532) (lf 127007083520135) (lf 108807751488355205353373736) (lf 3342709))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (lf 7181131819) (lf 62127843434569) (lf 13724918087123332661300)) (node (node (lf 14161191059) (lf 128657491050586) (lf 14161191059) (lf 14161191059)) (lf 133602945179827) (lf 12617996332616565440534) (lf 3326245)) (node (lf 972861642219094152) (lf 4094124061) (lf 6241853521) (lf 3359067)) (node (lf 270367) (lf 14564270279) (lf 1630362445917470762) (lf 85771570872336))) (node (node (node (lf 2885902347) (lf 16643981347) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 1080978823225868432) (lf 136905574121688)) (node (node (lf 954862087519248530) (lf 133057014022256) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685058227) (lf 5973385241) (lf 3424567)) (node (lf 85231410240267290920763402) (lf 499761) (lf 133056612294818) (lf 3309923)) (node (lf 319523) (lf 99739700883462732043010058) (lf 13429734148748914294828) (lf 85772107743256))) (node (node (node (lf 918828892453707914) (lf 119859250413626) (lf 918828892453707914) (lf 918828892453707914)) (lf 166029477363750) (lf 120410819158163) (lf 3195139)) (node (lf 87421443301523) (lf 450601) (lf 1117012018828214424) (lf 3522881)) (node (lf 6862900449933387776138) (lf 14228750536) (lf 128108608413863) (lf 3244397)) (node (lf 98967590600866) (lf 1053962173398212746) (lf 1657386792527921232) (lf 86871887822876)))) (node (node (node (node (lf 1335435) (lf 117658348077086) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 12322848423588720623686) (lf 134706483716307)) (node (node (lf 936845490254913672) (lf 131955220676686) (lf 936845490254913672) (lf 936845490254913672)) (lf 32439284441139) (lf 16443416787) (lf 3522845)) (node (lf 7896026205551422750854) (lf 1414162721943142426) (lf 6241755165) (lf 3211601)) (node (lf 2080595991) (lf 127008023044231) (lf 136904835915977) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 14362632278) (lf 84122371432583) (lf 84122371432583)) (lf 102815948431499) (lf 7583965257) (lf 16443662549)) (node (node (lf 12013756563) (lf 15435874405) (lf 12013756563) (lf 12013756563)) (lf 133603213598867) (lf 118211661586583) (lf 3326247)) (node (lf 17044376608787) (lf 103916399665309) (lf 1585318752055656528) (lf 3195229)) (node (lf 2214830097) (lf 15638077641) (lf 130307900137643) (lf 100065222246416))) (node (node (node (lf 13624254603) (lf 113261912113206) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 63228026200147) (lf 16712007896)) (node (lf 30238650343447) (lf 16443220149) (lf 103972048106303450790821912) (lf 3359035)) (node (lf 120407194837147) (lf 175925887369248) (lf 958565) (lf 3424615)) (node (lf 1368227) (lf 113813212455051) (lf 15906726061) (lf 100065759117336))) (node (node (node (lf 647185) (lf 131953878499386) (lf 647185) (lf 647185)) (lf 7583703081) (lf 133605092909203) (lf 3326211)) (node (lf 100615985504407) (lf 8120623129) (lf 51133398212635) (lf 3227973)) (node (lf 8043618172539877081226) (lf 56630687899719) (lf 1044962122311188646) (lf 3375473)) (node (lf 3691307015) (lf 7315497035) (lf 132507057856721) (lf 102265050841116)))) (node (node (node (node (lf 188423) (lf 128653464518686) (lf 188423) (lf 188423)) (lf 15637815465) (lf 114363102478534) (lf 134156727894194)) (node (node (lf 1812127763) (lf 14362124374) (lf 1812127763) (lf 1812127763)) (lf 32439284424723) (lf 16443416725) (lf 3473695)) (node (lf 88520954929301) (lf 103916399648923) (lf 778319) (lf 3277139)) (node (lf 10671579287) (lf 1646665) (lf 132506789159081) (lf 3359103))) (node (node (node (lf 92919001391241) (lf 15435874339) (lf 92919001391241) (lf 92919001391241)) (lf 837764100167843978) (lf 132505178595533) (lf 16443416757)) (node (node (lf 10182981059645284720658) (lf 16643981413) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1482805) (lf 118211594469526) (lf 3440943)) (node (lf 50031738724379) (lf 12685107357) (lf 1859683) (lf 3318163)) (node (lf 270353) (lf 15638012041) (lf 1062978719843958954) (lf 117657408552976))) (node (node (node (lf 909820593553113227) (lf 126456051843126) (lf 909820593553113227) (lf 909820593553113227)) (lf 11879686285) (lf 63227757748243) (lf 16376496316)) (node (lf 47830836371475) (lf 3691405351) (lf 119311441666201) (lf 3522875)) (node (lf 120407060603019) (lf 811075) (lf 57731273252903) (lf 3211625)) (node (lf 368681) (lf 129207314800843) (lf 132507057627309) (lf 117657945423896))) (node (node (node (lf 253959) (lf 14362001475) (lf 253959) (lf 253959)) (lf 3288702993) (lf 1089988771796639890) (lf 3514795)) (node (lf 118209782161559) (lf 991273) (lf 12765570287955624935450) (lf 3211591)) (node (lf 86322065875085) (lf 56630687883271) (lf 66528037642343) (lf 3506545)) (node (lf 100616656707719) (lf 7315628109) (lf 132506990739632) (lf 10469810204)))) (node (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 3959791659) (lf 1712209) (lf 2007157)) (node (node (lf 5570256915) (lf 133055269191766) (lf 5570256915) (lf 5570256915)) (lf 92484965266054652776169490) (lf 47834326425623) (lf 3195173)) (node (lf 119307280490633) (lf 846779546229620890) (lf 6376087583) (lf 3473751)) (node (lf 2214846493) (lf 5973352521) (lf 1117024664621220008) (lf 3473791))) (node (node (node (lf 1138699) (lf 16107044899) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 132505178595473) (lf 8121131113)) (node (node (lf 99516339658901) (lf 136354877866086) (lf 99516339658901) (lf 99516339658901)) (lf 499765) (lf 8120901719) (lf 3162419)) (node (lf 50029859659787) (lf 1532087) (lf 106994141370980030466244642) (lf 3490145)) (node (lf 88521223381137) (lf 58829174317131) (lf 1941613) (lf 128652524994576))) (node (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 3288686631) (lf 120410953392339) (lf 16376496316)) (node (lf 47832447049751) (lf 12282388631) (lf 1117012018962530504) (lf 3375425)) (node (lf 102815008776331) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3391851)) (node (lf 1482915) (lf 1053962173398221003) (lf 62129722695761) (lf 128653061865496))) (node (node (node (lf 9961593097067841011718) (lf 16107044931) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 7583703057) (lf 5973385299) (lf 3211535)) (node (lf 118208171532423) (lf 33539064487979) (lf 14698561690) (lf 3244363)) (node (lf 720662262378037388) (lf 127007486189767) (lf 66528037642313) (lf 3539315)) (node (lf 819747502366670982) (lf 15906513101) (lf 1990771) (lf 133051376877596))))) (node (node (node (node (node (lf 1204359) (lf 102265185058846) (lf 1204359) (lf 1204359)) (lf 401449) (lf 44535523139655) (lf 1666395641519816754)) (node (node (lf 936836693155217544) (lf 13825253454) (lf 936836693155217544) (lf 936836693155217544)) (lf 131953275011216) (lf 5973385237) (lf 3277079)) (node (lf 7896026205551489900690) (lf 1414163272303001642) (lf 6241869901) (lf 3457359)) (node (lf 1302559) (lf 127008023109831) (lf 136905372803303) (lf 3252619))) (node (node (node (lf 13355901063) (lf 13825064995) (lf 13355901063) (lf 13355901063)) (lf 7181000715) (lf 7583965263) (lf 16712114419)) (node (node (lf 10403111059) (lf 131956025983066) (lf 10403111059) (lf 10403111059)) (lf 102816485367955) (lf 119311441748167) (lf 3162407)) (node (lf 972865490711134344) (lf 4094074909) (lf 6241853473) (lf 3391835)) (node (lf 2214830105) (lf 15638012103) (lf 1630362445917274154) (lf 86871082516496))) (node (node (node (lf 5033385995) (lf 16644333688) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 1728595) (lf 16712106216)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 12148170901) (lf 8120901705) (lf 3522871)) (node (lf 85232590831888008332066826) (lf 499745) (lf 827491) (lf 3342691)) (node (lf 352291) (lf 99740291179273090748661770) (lf 16175177963) (lf 86871619387416))) (node (node (node (lf 2080514059) (lf 12483076154) (lf 2080514059) (lf 2080514059)) (lf 1450033) (lf 133604958691475) (lf 3227907)) (node (lf 100615582834835) (lf 450585) (lf 1794139) (lf 3547567)) (node (lf 8043618172539944263826) (lf 1630279) (lf 127008828350631) (lf 3309933)) (node (lf 1368103) (lf 1679437) (lf 1657386792527921200) (lf 10469269532)))) (node (node (node (node (lf 1335443) (lf 119857371365406) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 114912858300615) (lf 134706483585203)) (node (node (lf 7674638256168252833928) (lf 133054732320846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225610018867) (lf 14295916693) (lf 3359007)) (node (lf 1253401) (lf 12685107379) (lf 12839352759550854397980) (lf 3244369)) (node (lf 10551960966121102983190) (lf 963883583378350214) (lf 136904835915945) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 14630469667) (lf 92918464454791) (lf 92918464454791)) (lf 129205167038635) (lf 5436416017) (lf 16443662517)) (node (node (lf 14161240211) (lf 15704342629) (lf 14161240211) (lf 14161240211)) (lf 6863008549520194945170) (lf 118761685926086) (lf 3162411)) (node (lf 32437673631771) (lf 12685107381) (lf 1585318752055656480) (lf 3244381)) (node (lf 270365) (lf 14027399305) (lf 129207851638955) (lf 102264245534736))) (node (node (node (lf 11476885643) (lf 117659958689846) (lf 11476885643) (lf 11476885643)) (lf 11611234445) (lf 63227623530515) (lf 136905574121688)) (node (lf 47830836387863) (lf 16443154581) (lf 136903762043093) (lf 3391803)) (node (lf 102814874558611) (lf 581699) (lf 1892455) (lf 3457383)) (node (lf 1400995) (lf 129207314784459) (lf 130307900154029) (lf 102264782405656))) (node (node (node (lf 253963) (lf 133053390143546) (lf 253963) (lf 253963)) (lf 401425) (lf 133605361344659) (lf 3350935)) (node (lf 118208171548823) (lf 434201) (lf 50033349713947) (lf 3293509)) (node (lf 1286173) (lf 56630687948871) (lf 127558852591782) (lf 3408241)) (node (lf 6912663591) (lf 6241787981) (lf 132507057660081) (lf 113260167282716)))) (node (node (node (node (lf 319495) (lf 131951999451166) (lf 319495) (lf 319495)) (lf 15637749897) (lf 13960339658) (lf 134156727763122)) (node (node (lf 3422740499) (lf 126458199326806) (lf 3422740499) (lf 3422740499)) (lf 63225878470707) (lf 1098997070630109332) (lf 3490079)) (node (lf 84122774184073) (lf 103916399583387) (lf 778271) (lf 3359063)) (node (lf 87971601793174) (lf 5436416071) (lf 136904835670185) (lf 3383707))) (node (node (node (lf 110511187435657) (lf 15436374118) (lf 110511187435657) (lf 110511187435657)) (lf 1053944578930204834) (lf 114912858316945) (lf 1117027414004367540)) (node (node (lf 86321931657363) (lf 128658296356966) (lf 86321931657363) (lf 86321931657363)) (lf 434227) (lf 1777753) (lf 3457327)) (node (lf 32437673615379) (lf 12685058205) (lf 63229100089443) (lf 3375457)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 129758144315562) (lf 119856431841296))) (node (node (node (lf 86321394720907) (lf 128655075131446) (lf 86321394720907) (lf 86321394720907)) (lf 15906250925) (lf 63228026183699) (lf 1999036)) (node (lf 47832446984211) (lf 3691405335) (lf 136903762043033) (lf 3277117)) (node (lf 120409073885339) (lf 630857) (lf 56631493189671) (lf 3309929)) (node (lf 10773348927599370633250) (lf 120410416439435) (lf 15906480301) (lf 119856968712216))) (node (node (node (lf 5301854215) (lf 14630469699) (lf 5301854215) (lf 5301854215)) (lf 7583703085) (lf 1089990970819895442) (lf 3547567)) (node (lf 118208171532435) (lf 991257) (lf 12765570287405265141786) (lf 3293511)) (node (lf 103914386186389) (lf 98530627489893313900199942) (lf 62129454243913) (lf 3359091)) (node (lf 127005875314855) (lf 14027432139) (lf 132506990543024) (lf 126454307012636)))) (node (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (lf 7181017131) (lf 5436465229) (lf 66528306159701)) (node (node (lf 5570453523) (lf 136353804124246) (lf 5570453523) (lf 5570453523)) (lf 92487031301390908245950482) (lf 12617996333166656897094) (lf 3227941)) (node (lf 720660063086346376) (lf 1548349) (lf 6376054863) (lf 3490135)) (node (lf 2214846489) (lf 7047094345) (lf 1925227) (lf 3506559))) (node (node (node (lf 221195) (lf 16107462768) (lf 221195) (lf 221195)) (lf 4094009387) (lf 132505178579089) (lf 8121032793)) (node (node (lf 117108525703317) (lf 131957099724906) (lf 117108525703317) (lf 117108525703317)) (lf 434197) (lf 5973401625) (lf 3277107)) (node (lf 50031738740763) (lf 1532063) (lf 133606435250403) (lf 3514795)) (node (lf 88521290514584) (lf 58829979639883) (lf 62129722712141) (lf 131951059927056))) (node (node (node (lf 112710479126669) (lf 12482797626) (lf 112710479126669) (lf 112710479126669)) (lf 401451) (lf 133605092925651) (lf 3129438)) (node (lf 47832446984199) (lf 12282290327) (lf 977398781112287384) (lf 3408193)) (node (lf 120407194820747) (lf 1679561) (lf 1612345298024710182) (lf 3441003)) (node (lf 1417385) (lf 981897982156300426) (lf 62129722695729) (lf 131951596797976))) (node (node (node (lf 1187857) (lf 16241279043) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 6241820755) (lf 3293455)) (node (lf 118209782210711) (lf 33539064487963) (lf 14698496154) (lf 3293515)) (node (lf 846764701413228692) (lf 113812943986823) (lf 66528037642281) (lf 3178869)) (node (lf 1035920284480454790) (lf 14027432077) (lf 64329148555347) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x170a465c469095d 0x145420648cd8a96 0x1562468c427119f 0x156a469c34f06aa) (w 0xd9246ac1c50396 0x107420b48d78756 0x106c1d1841691b3 0x237603487ba91b7)) (q (w 0x1a3a46fc7970e91 0x1e3435a468f8f2e 0x132c3ed48e18e9a 0x23963cb86dc91c7) (w 0x239e46384cb0fbd 0x694474c13f031d 0x22ac40d88710a22 0x23b621b841691d7))) (q (q (w 0x22f2372c6770dc9 0x1e343c548e391c6 0x23c629f856891df 0x1aca479c4d506c9) (w 0x1e3439c46b38f2e 0x145c29947398f16 0x15d4320478b834a 0x23de347873691eb)) (q (w 0x19e633c87950cbd 0x1cdc47cc7970f29 0x23f629988fb8cbe 0x1eea366c7970d99) (w 0x1e9a47fc8b90862 0x1a8a480c8170862 0x240e0eb86ef0e6a 0x19cc3a7490586ba)))) (q (q (q (w 0x1e22483c55f0e9f 0x23e647a865f11f2 0x106a484c3d509f5 0x8442ce490b895a) (w 0x243e1fb88d6921b 0xfdc20c49118832 0x24563cb876c9227 0x245e21b843b06c9)) (q (w 0x1a6248cc3cd06c9 0x86c2d9491b8cee 0x247e3c38764923b 0x24860eb85c30d3e) (w 0xd742e1891f0dd9 0x247e0f782648b87 0x1fea491c41d0831 0x197a492c8a70a12))) (q (q (w 0x19dc3d049278f3e 0x1fea34cc6990cbe 0xd9c20c4929864a 0x24b648b84109257) (w 0x224a497c0f30965 0x106a498c5110a26 0xf5c20d49119222 0x144428b880e9267)) (q (w 0x21c425e88fc926b 0x18fc2f5493790c6 0x1cdc3b685331273 0x74415680109277) (w 0x224c1c388a2927b 0x1af63c786bc927f 0x25060eb829f0d36 0x250e1d183ab0965))))) (q (q (q (q (w 0xd923a4c9150e91 0x24561d18391086a 0x17ca4a2c6cd0db9 0x122c48749478b8e) (w 0x252e26b864c9293 0x16c24a6c6270c2d 0x20b4008494f8b8e 0x254e39f873c92a3)) (q (w 0x1dcc38349558dc6 0x1c2639f87088e0f 0x203a338c6710d89 0x1e5c39246c58a32) (w 0x1b4a4abc7370e4b 0x1e4c36749598cea 0x1ca24adc6910d9f 0x20c4008495992b2))) (q (q (w 0x208e41180109063 0x1a824aec1490296 0x2d40eb86810ed6 0x1a061c38410816b) (w 0x13fa3cdc79b0cbd 0x1344479495f8792 0x25564aa834c91e7 0x59a35bc6730d6d)) (q (w 0x220a0b3c1690016 0x20320b4c80b0a42 0x5a60b485230a3e 0x1a4c291c78d0e35) (w 0x1c5a38dc4a30d27 0x207c00847178f2e 0x1aee33b86ba903f 0x213c4b0c2e9113d)))) (q (q (q (w 0x213c25e885c92c7 0x259e38b873692cb 0x192233ac6750d2d 0x1e4434e469789ae) (w 0x792364c1d70d92 0x1ba41ae482d905a 0x75c33786a492d3 0xd7415f89028cdf)) (q (w 0x240e31386488d4b 0x12c24b5c51310c5 0x17442f9496d88d6 0x25c6313861492df) (w 0x1c0a4b9c53f0b65 0x1c9a381c7370f2e 0x25de38c89758f26 0x10624bcc3870831))) (q (q (w 0x189c322497b86f6 0x226c2c3889692fb 0x26062e885f692ff 0x224a362c6c51019) (w 0x1b1636285210a3a 0x228a4c1c3d709f5 0x23943ca498588a2 0x1fda3cac65f069a)) (q (w 0x21ba472c869064a 0xbe24c3c7fd064a 0x42364c8b50d92 0x145c40648299052) (w 0x14dc40a49898a26 0x145c4c6c8191317 0x264616380c4931f 0x17e24c9c5171005)))))) (q (q (q (q (q (w 0xce40c14995922a 0x134423084b0932f 0x7fe0e681fe9333 0x266e10682110bf1) (w 0x17dc2fa83ad0b35 0x1e7e39f879e933b 0x267e1d583b10bf1 0x106c1d583f70889)) (q (w 0x19cc3b844458832 0x1442db85449343 0x93412c85b69347 0x1d6e3cb875a934b) (w 0x1dea4d3c38b0831 0x1e5c3bb477b8f1a 0x10623cbc6dd0eef 0xe2401549a98712))) (q (q (w 0x26b63c786609357 0x26be0eb80030d36 0x1de24d8c21f044e 0xba446147798f26) (w 0x198c33080029367 0x198e1d183928cc3 0x105a4dac0270831 0xd32331c41b0cc6)) (q (w 0xba43f149b7928a 0x251418549b985ce 0x26ee1128870928b 0x21324dec515111d) (w 0x145444849bf8a2a 0x144428a88849383 0x271621c83649387 0x1f5233bc6770da9)))) (q (q (q (w 0x7bc2af46d585ce 0x150e0e98542938f 0x16ea4e4c3d90835 0x106a4e5c04f00a2) (w 0x144c44149cd87aa 0x145449883d5139f 0x274e2e385b293a3 0x1b824eac61d0c0d)) (q (w 0x145c40546738ce6 0x24d41ea89d78a2a 0x276e30e865293b3 0x195a339c6730ee1) (w 0x277e30e89dd863e 0x1f1a4f0c5c70ca5 0x145c40249e38a2e 0x279e14b860a93cb))) (q (q (w 0x273a4f4c63b0c09 0x264c00849cf8a2a 0x27ae24886369327 0x27b630285bd13b5) (w 0x20524f7c16109f9 0x1dcc3b049f18a2e 0x194a4f9c6d10ec3 0xc224fac659059a)) (q (w 0x8942d349f7852e 0x169c4f9830a93f3 0x27f62de865293f7 0x16923aec7930eb9) (w 0x11d24f9c30b13e6 0x10e420c49ff891a 0x280e2f785d89403 0x1962502c5370b51))))) (q (q (q (q (w 0x282618f8a078b7a 0xc1a505c1bb0f69 0x16242f94a0d8cee 0x28462de85a2941f) (w 0x17e2509c51110c9 0x14444514a1584ce 0x286628888a4942f 0x1c4a50dc2e91381)) (q (w 0x1e3c37d47138f1e 0x28761ea85028df7 0x1efa50fc6310cad 0x1062510c27104de) (w 0xdec2594a2386fa 0x1d363c6874c944b 0x1e3613288e10ab9 0x1042470c3870835))) (q (q (w 0x25242594a2786f6 0x17dc10a859a9293 0x12441b2459b8be6 0x28ae1c484b49453) (w 0xa1a516c3a506c9 0x168a143c28903be 0x14420b428993da 0x28c62b9864c945f)) (q (w 0x1d262f587490ab9 0x140a519c2150c99 0x1d842d34a3587b6 0x28e61d28418946f) (w 0x1ba23e5c7cb0021 0x1ba61ae8003135a 0x26b61468295135d 0x191a0ecc1d90021)))) (q (q (q (w 0x99c2fd4a3b8ae6 0x28f618f86588bf7 0x13ea51fc4910ca5 0xe941c74a418916) (w 0x29164aa852e9487 0x106a523c4310a65 0x1cfc3ba4a4980a2 0x292e23484b08eeb)) (q (w 0x24ba526c3cf09fd 0x118c27e492f91e6 0x29461ea8410949f 0x294e25a83a50961) (w 0x14ba52ac0690f59 0x63a52bc18f11ee 0x150a52cc521019e 0x1e4c3484a5b8ace))) (q (q (w 0x297647d852e8f27 0x13c452fc9750f31 0xf043744a618cbe 0xe8c2b74a638776) (w 0x14fc3094a65875a 0x256e4ad830a94cf 0x13f427d805107c1 0xb24307863694d3)) (q (w 0x16a4181860a94d7 0x12b4255849694db 0x15cc30e86408957 0x8c1d4803a94df) (w 0x29ce2c385f894e3 0x1ba2393c7930e4d 0x197a3c9c4530892 0x1dce3b9879d8f3a))))))) (q (q (q (q (q (q (w 0x29d61df813109e9 0x63a53bc8f70a65 0x12fc38d4a79825e 0xf7a38dca59019e) (w 0x12d253dc36508ba 0xee420b4a7d870e 0x13cc4ab852e94ff 0x19b436d87009503)) (q (w 0x16c2541c003078e 0x2a1e1e58a858b96 0x179239ec7750e79 0x10323bac577085a) (w 0x63a381c5330e06 0x109c2f24a7794ee 0x7dc2c5856a9513 0x2a3621185329517))) (q (q (w 0x1c7a547c20d03fd 0x128c3cfc65f0f3e 0x2a4e34c88e89523 0xd723ccc7990cbd) (w 0xb7425846f18de2 0x2a5e34c818e952b 0x1c7a54cc5ed0c89 0x374548471f8e7e)) (q (w 0x2a6e119893c9523 0xc3454ec6770f41 0x1b9c3634a9f8cbe 0x12bc01384b08d8f) (w 0x2a8e36382da9543 0x2a965508391095d 0x1dc2553c4270bd1 0x3740c747718ee6)))) (q (q (q (w 0x2aa63cf849e8ee7 0x1932555c5750ab1 0x7dc2b54aad8b1e 0xa9430a4aaf8b1e) (w 0x1bb41ae4ab18c56 0x15ac014838e8ddb 0xe2c2b84ab38ad2 0x15a44868570956b)) (q (w 0x2ade2c38644921b 0x194a55cc3d9082d 0xf2c20b4abb8c4e 0x2afe09f830c957b) (w 0x1052560c2110b31 0x4fc27a441586ce 0x12d407a84e49587 0x1bbc1ae4ac5895e))) (q (q (w 0x2b1e12385c28ddf 0x105a39cc7390c81 0x1612564c3cb086a 0x8162ac855f040a) (w 0x1ca2565c4d90c91 0x2a7432f47298e7e 0x2b362b98558953b 0x125a567c0630305)) (q (w 0x2a741844497817e 0x16c402983de953b 0x297c2794ad18b66 0xdbc4684a5f8cbe) (w 0x2b561c384ae95a7 0x264256bc5870be5 0x74c2a049918146 0xace0e882b28a83))))) (q (q (q (q (w 0x15120fec1cd03f9 0x744158454583a6 0x8d60e782348563 0x8e211bc1cf046d) (w 0x7441574239839e 0x16062a48580855f 0xf1a311c54d0c45 0xd441e243c786a2)) (q (w 0x8ae0e3822a878b 0x16122c1c5490b05 0x153431245858a92 0xa860e482a08c4b) (w 0xa7214fc1c9053d 0x152c2e2429d8392 0x116e1a9845a8b8b 0x7ca22cc35308b1))) (q (q (w 0xd3c1bc41f3838a 0xdde1a7837686f3 0x14e229dc1cb0a75 0x72c29e45398396) (w 0x266607489988a7b 0x23a2030c061132d 0x7244a048e98a3a 0x1b2642286c89283)) (q (w 0x268a4cbc3511505 0x71c4d849a383a6 0x298e1a88a629363 0x1c6a381c5150e05) (w 0xd4c3c9471b8a2e 0x29de28b8a768f27 0xa540c5111501 0x19b4001466b8cd6)))) (q (q (q (w 0x199633280028cdb 0xa333c6670005 0x1a6c0eb40038cd2 0x1a6e34e81d68cd3) (w 0x75a34ec69f03ad 0x1a8c0eb469f8d42 0xd76375835c83af 0x1a2a32fc7a10cbd)) (q (w 0x1b9c346468b8e7e 0x1a863c787428d1b 0x19ea351c78f0de5 0x1e3c341467b8f1e) (w 0x1a9e3c786a68d07 0x1cb2357c78f0d5d 0x1e4433246e78f22 0x1a6e3c8869a8ccb))) (q (q (w 0x199a1aec79106b9 0x1e1c34e46678f0e 0x1bae3c386ec8d3b 0x1a7a001c76b0005) (w 0x1cd433f469f8ed6 0x1bb639a86f68cff 0x19aa379c7350dfd 0x1cd4377466b8e6a)) (q (w 0x1ab636d86ac8ddf 0x19b2361c6db0d85 0x734008466d8db6 0x7760ee8010839b) (w 0x420e9c1d30021 0x73c00841c38386 0x7460e88010839f 0x420edc1db0021)))))) (q (q (q (q (q (w 0x20cc00846db904a 0x1bfe40180108def 0x42396c8370021 0x20fc00847359086) (w 0x1d0e3f480108e7f 0x423b5c8470021 0x1eac00847879076 0x2600481e48023)) (q (w 0x792006c00d03c9 0xd5429d400f801e 0x14e61aa853883cb 0x79229dc3550a79) (w 0x151c29c41e58a8e 0x14ee2a3853a8a73 0x280a29ec48d14d5 0x14843b9478f87fa))) (q (q (w 0x1e4602789a28ee7 0x2a4238dc1a10e35 0x25ac49b47a18a42 0x1fa60fd82ae8f57) (w 0x742401c02103fd 0x1852412c00d0012 0x166a419c4730162 0x129c20c48378ba2)) (q (w 0x20fe33586c09077 0xc22421c3d109fd 0x105a423c325025e 0x4c43b949378792) (w 0x1854246861a9347 0x29ae2b084189407 0x2a0e32b82590bb1 0x1ba2548c0d50cd9)))) (q (q (q (w 0x11ca56cc37106d2 0x111c30b4adb8156 0x2b7e17a894095bb 0x19642c582530505) (w 0xa0e2e885f30bee 0x298a570c38d0969 0x123432b4ae388ae 0x2b9e18f879495cb)) (q (w 0x1282574c3350cad 0x18743024aeb81a2 0x2bbe2e38ad095db 0x2bc634d87550b01) (w 0x2bce33686f906f1 0x18c4541ca830ca5 0x2bde318865295eb 0x196257cc4470961))) (q (q (w 0xb3431b4afb859a 0x60405080c295fb 0x2bf432c4aff830a 0x10742f94afd8ca6) (w 0x168c12085c49603 0x2c160d78a449607 0x1602530c3bf14c1 0x3bc2584b078416)) (q (w 0x18b422f84969613 0x2c2e3378768892f 0x11da586ca3f15f9 0x2c3e25984af0156) (w 0x16242b44b118702 0x2c4258ac3811627 0xd8457e4b1186c2 0x2c661c08568962f))))) (q (q (q (q (w 0x12ca58dc0f50965 0xe8c2f94b1d8702 0xeb42fa4b1f874e 0x3bc2594b218bee) (w 0x2c9607781969647 0x188a593c53f0b61 0x117c30946238582 0x2cae0fb856e9653)) (q (w 0x1902594c62d1651 0x18bc30a46238c46 0x29a2597c2a5165b 0x1032598c5c70ba2) (w 0x19b2599c3ef07d6 0x2cd62068043002a 0x116a59bc2f503ad 0x2ce624f84a30132))) (q (q (w 0x13fa59dc3f907c1 0x2c1c3204b3d87b6 0x2cfe16b829c960f 0x1cbe375872f0a1d) (w 0x2d062e483cf0b61 0x21a5a1c3fb010d 0x4045704b45837a 0x17ac1fa8ac695c3)) (q (w 0x168a563c5750bca 0x1d625a3c3f507d6 0x93411a4b498cde 0x2d3601a82189697) (w 0x2d3e2b883a70ad5 0x8e25a8c3130cb1 0xc945824b5380a6 0x2d561c684b2960b)))) (q (q (q (w 0x251a5abcb1f095d 0x2d5c5acc3ab0762 0xaa430a4b578b8e 0x2dc0594b5b8c5e) (w 0x13fc057847496bb 0xf7c005847296bf 0x2d8e1b7849e96c3 0x18225b2c0c715f1)) (q (w 0x174457e4b67888e 0x2bc1f084fe96d3 0x2dae53484750016 0x2d525b6c61d0c8d) (w 0x3f42594b6f81fa 0x23ee47d853096e3 0x7f25b9c29b0c11 0x17443294b758052))) (q (q (w 0x111c1dc828896ef 0x15a2144c4fd09fe 0x19225bac56b16ea 0x10fc2f94b79896e) (w 0x3542524b7b8b92 0x17242d84b7d88aa 0x2e062c8836496ff 0x2e0e26984cf06c9)) (q (w 0x2c625c2c58d0ad1 0x4045aa4b198b1a 0x15a41d28ab2970f 0x136c26c83649713) (w 0x2e360678a769717 0x19325c7c5870c99 0x4bc1854b918b22 0x2d7e5af84fa9727)))))))) (q (q (q (q (q (q (q (w 0x26962e689a50cb1 0x13f25cac5cb06c9 0x18cc3234b9782a2 0x2a161e78a849733) (w 0x17345cdc3330cb1 0x18cc1978656973b 0x29342e58b50973f 0x1e6c3bd8604949b)) (q (w 0x2e8e19c86589743 0x164c3264ba58b9a 0x2ea601a8126974f 0x2b8a2dcc3b90b71) (w 0x11445b14ae3889a 0x19223cfc79f16c7 0x11bc30d4bab8c56 0x2ebe12c8656975b))) (q (q (w 0x13ea5d8c5bd0ca9 0x11a45c18bb387f2 0x1740424bb59576 0xd942e88aba976f) (w 0x20cc3094bb988c6 0x10561dc84149067 0x105a5ddc3871221 0xe1c2b44bbd87aa)) (q (w 0x2f062458908977f 0x24425e1c3b90821 0xf245af4bc5894e 0x2f261e58364978f) (w 0x265c37c835706f1 0x6c02380950cda 0x128424f84f109e6 0x2f3612882349797)))) (q (q (q (w 0x106a5e7c6310c91 0x1bec1e34bd18772 0xaec3124bd392d2 0x24225eac6050c16) (w 0x12fc5754bd7891a 0x2bd657a836495d7 0x15625e3c363178d 0x2bdc1b24bd99256)) (q (w 0x9c011812495ef 0x6c1bc4bdb8726 0x2f2a5eec4a1093e 0xdec5874bcb88a2) (w 0x28fc26e4bdf86c2 0x2dfa5f0c5c716b2 0x2e40594b7f8796 0x2f8e20784fa8173))) (q (q (w 0x19ba5f2c35d0de9 0x25025f3c27704f6 0x2b427e4be9856e 0x11b407c84b097d7) (w 0x2fbe314861297db 0x23b25f8c43706c9 0xfe42f948ed8796 0x2fce21a85870d02)) (q (w 0x10425fac3f9082d 0x2fe621a8bf78796 0x289a4e2c4351389 0x28fc1b24a278872) (w 0x13725acc5c716b2 0x25ea5fdc35f06c6 0x10f420c4bfd8872 0x186418a84fc97ff))))) (q (q (q (q (w 0x186631684630cae 0x1cdc38b87251795 0x1afc14e4bcb8a5e 0x3006145860a8d7f) (w 0x14ca601c6ef0f05 0xe2c20d4c058e7a 0x302623284fc980f 0x2e5a55ac1fb1569)) (q (w 0xe2c2b74c0b88de 0x122c23b4c0d83f6 0x30461c389c8981f 0xe1c25980ab15a9) (w 0x3056106856e9827 0x305e246849115a9 0x306605780a714f9 0x243260dc3d90469))) (q (q (w 0x14ca60ec5690762 0xd8c5b447398e72 0x2e161be8b8496d3 0x2f5260fc3250615) (w 0xff41b24c219806 0x30962c786469847 0x10622ecc3630bb1 0x1cf42f54c2786fe)) (q (w 0x30a622884a08e7b 0x65a591c8f31645 0x114424f4c2b8292 0xa7436186f0985b) (w 0x1af4150429d8576 0x1b0e31986488d7b 0x194a617c4910c8d 0x19dc1854c318c86)))) (q (q (q (w 0x174461885f29867 0x30d61fd80629863 0x243261bc13509e5 0x2ac0e64c398a7e) (w 0xe242594c3b804a 0x19a4357822a987b 0x142419a87ea987f 0xafc04980b49883)) (q (w 0x81c1228113090e 0xd340b9817109e6 0x1cdc372868d0e4a 0x1a92049c3250e82) (w 0x81c12283f3090e 0x207a05ac17302e2 0xbdc42e41138292 0x132c07787cc82e3))) (q (q (w 0x16ea0b9c85d12ca 0x10dc1f142458a7e 0x13e420d42bf8836 0x24421f9ca2b0712) (w 0x1a3625984878916 0x44a352ca2b0712 0x1ec42641138296 0x244621e84168e4b)) (q (w 0x19b2621c09b1281 0x19a2622c1370276 0x19aa623c26904d6 0x2c12624c139027a) (w 0x10fc4c04b058a12 0x9a413581d69303 0x3c006881e9897 0x313e17a866e989b)))))) (q (q (q (q (q (w 0x2a02628c3ab0831 0x246264c538a12 0x12442458612989b 0x11ca62bc53f18ab) (w 0xff42db4c598916 0x31762b085f298b7 0x265a62fc9670f15 0x17f452d4c618086)) (q (w 0x13fc05784fa94b7 0x319619b865698c7 0xf8a56dc48b15b5 0x25dc24f4c6787ee) (w 0xfe41ef497789ee 0xd842714c698b66 0x300c31144e189c2 0x300e0a7817e89c7))) (q (q (w 0x21c045821314e1 0x2ee05d8c0294e3 0x300e0c080a10309 0x31ae12982570cb1) (w 0x2eb2636c3b106c9 0x1852637c81f127a 0x2132638c2a90c56 0x94c2fb4c7380da)) (q (w 0x31de1be836498eb 0x278a63cc41713ad 0x2e0c479881b05da 0x24d44eb89890792) (w 0x276c3024c7b8a2e 0x1f9263fc77d18fb 0xc7c18541ad835a 0x31fe63f86590cee)))) (q (q (q (w 0x13ea5f1cbe30969 0x320e1b28c8188ba 0x2792642c989126a 0x29c63d89930202) (w 0xf5c20784af09fa 0x11744eb8be3190a 0x10ec49a898906ca 0x264a5f1c9d7086e)) (q (w 0x2f8c63c4c85814e 0x321e1c4841298f3 0x1d7c32b877b15d9 0x8944f985a5063e) (w 0x58c20188070b7a 0x29c23afc4470256 0x166c12c8065037e 0x12c45c184910cae))) (q (q (w 0xe1c23580a702a2 0x10641bd83651332 0x2f8c4d489930792 0x24d463c83d71312) (w 0x264c23584fd13ae 0x31e41eb8be31352 0x19649a898913ae 0x2f8e4eb8be30831)) (q (w 0x262407c81011325 0x275c1bd8be29913 0x1de41444be39312 0x32244f24c8b8eba) (w 0x262425784b518f6 0x32364eb893507ae 0x1d2c3ae82250b51 0x2ca44c785750ab2))))) (q (q (q (q (w 0x26244f8854f0a82 0x1d2c1c388128e97 0x12c440384cf1036 0xe244c980a713de) (w 0x117427e8c8d06ce 0xee44c48be306ca 0x31e41eb83c913b2 0x19440b89d7126a)) (q (w 0x2f8e30e864a80cb 0x264c1b283fd1571 0x16c44c4838906f6 0x150c20d89d913ae) (w 0x2424235846908ba 0x24d44eb898913b2 0x323e20d89d698f3 0x31fa648c69d0df9))) (q (q (w 0x4ac223875f07fa 0x58c40382250092 0x263c40c89f109fe 0x264c2a78c7908d2) (w 0xdec1b2846b0712 0x262422e89d7191e 0xc7c1a6475f926a 0x9cc2f485bd0cb2)) (q (w 0x280440b4c7f8862 0x322c36f876f18fe 0xdec49789e30362 0xf5c27c83651326) (w 0x20644c7875f0792 0x2624235846908ba 0x24d403287a713ae 0x1962a78c7913e2)))) (q (q (q (w 0x31ec1c48c850961 0x260c27d84fd191a 0x1b7e49a89d71312 0x1f942de832513e5) (w 0x201c0a88a3f044a 0xcf44c9898f0962 0x27941c48b291912 0x1b7c0958c8d06ca)) (q (w 0x13ec27e83c907ae 0x24d44eb898917fa 0x153c63c854113e2 0x1d2c40346df80ca) (w 0x2bd41b281611036 0xd9c1c4837b1326 0x13f41dc83c9191a 0x275c4c4898309f6))) (q (q (w 0x1942a78c79126a 0x3072032c6df102e 0x15145c18365162a 0x204c1c389d90792) (w 0x117423489d700ca 0x204a36fc9351312 0x1d2e4eb806511c2 0x1d7e2578c3b0965)) (q (w 0x278c64482ed13c9 0x2e0c4798a7d1036 0x15142b8875f0dbe 0x26240328813070e) (w 0x24d41eb83c913b2 0x11a464646df93ae 0x204c1c389350dbe 0x1d2c4c489d700ca))))))) (q (q (q (q (q (q (w 0xd32032c5171312 0x2a40e846df928a 0x1dbe16482ae8e97 0x106249ac61b0c26) (w 0xe424a2c41b18ce 0x262625a84b1074a 0x11a430d498f88d6 0x184c164861a9327)) (q (w 0x8fc4d749d788d2 0x275c157861a93b3 0x3dc41849e388d2 0x8440fe49e581fa) (w 0x29f24f8c5690ae2 0xb9c3eb468d8d1a 0x10641fb8b2313e7 0x319e1a088510836))) (q (q (w 0x31e648a8bf50b35 0x31ee26b82e91155 0x31fe1a0885113e6 0x314642c14b032d) (w 0x123405282cf1062 0x1f5c0778b090246 0xd0442882e70c92 0x24c463f8c670712)) (q (w 0xba445580651386 0x31fe032834110a2 0x992644c1b30fad 0x2dc0914c8b844a) (w 0x28ac24584b2991b 0x144463f4c8f8712 0x16ec5e685b098ff 0x324e1d8856e979b)))) (q (q (q (w 0x32563ea80f70f95 0x48264bc3870ae1 0x11740624c998752 0x1dac26b8b090246) (w 0x77417382e90f96 0x8c0934c9b903e 0x1f4c4e084d70966 0xfcc4df82e705d2)) (q (w 0x5341a085151936 0x19463f819702be 0x10d42cc864687e7 0x31449b81e1059e) (w 0x49c08f84d91716 0x27061c5802306fe 0x192424a82cf0189 0x106c1fb8b8b0246))) (q (q (w 0x258c36a89c10832 0x57c4a889cf029a 0x144c4278c7f032e 0xfce1f980650682) (w 0x19407585130da9 0xf5c0af84fe9383 0x3ec4e0884e9937 0x1944e78c9b12a2)) (q (w 0x3ee1f9851318fe 0x326c4e0c2e7103d 0x3fc28980ef192a 0xb6a64dc0fd1936) (w 0xb9c3e94c9d8ce2 0x26fc0778515193f 0x3ec07f8c7f1936 0xd9207dc3f300ca))))) (q (q (q (q (w 0x1b5442743f38702 0xd040cb80f701ca 0x31fc03280fb02b6 0xe1c4f840fb8a26) (w 0x326e1ea85ba98ff 0x26ba650c4470c15 0x1822651c1f103d6 0x6440324ca5852e)) (q (w 0x64c0324ca781f6 0xf5c27f4ca981f6 0x11ac35287cb1957 0x2c8a656c7d709fa) (w 0x13fc1e4836506f6 0x19a2657c4fd08ba 0x2f941bb46af8d5e 0xf5c40f4be5869e))) (q (q (w 0x13f435284ff08d6 0x144442881930682 0x194653834101f6 0x32ce3bc86089963) (w 0x1eda65ac6bb04c9 0x14443eb4cb78a22 0x32bc1738cac9973 0x28c43a44cad89ce)) (q (w 0xba41b38c7b1156 0x32dc2888c670862 0x32b41738cb90376 0x32c407d81ef04e2) (w 0x1d260328ca71952 0xd9439681cd169d 0xf541e483d70a8a 0x13fc234845d08d6)))) (q (q (q (w 0x3ec0c986a509fa 0x319e3a48065194e 0x29f263dc51110a1 0x238420c8ca91292) (w 0x1d246338a17070e 0x1a361c3868c8e93 0x229a4a4c48b1789 0xb9c65c4bc58a22)) (q (w 0x2f141b28c7909ae 0x31ec34686a50e92 0x252452984b50682 0x133c4dc4c6780ca) (w 0xd0463d8c6709a2 0x6ec65c4c6780ca 0xd3413782e7196e 0x31e603280fb0332))) (q (q (w 0x191417485111155 0x1b7446f855d0ae6 0x7bc24689dd18f2 0x99c2b9878c98f3) (w 0x28642fb85f3044a 0x245420b83cb07f2 0xd9c1bd8c7906ca 0x7bc63384b10966)) (q (w 0x1a94509868d142e 0x1941a08c7b067e 0x26ba3a4c749178a 0x1d223c6c3550a8e) (w 0x1d2603280fb0326 0x2524509ca2506c9 0x32a44af84fd08ba 0x12ca3a4cca70e92)))))) (q (q (q (q (q (w 0x327a50bc3b1074e 0x286613787b30376 0xb9c32484d70fa5 0x1ddc304861d1436) (w 0x1f4c0db87ee8eef 0x1b741a682e7064a 0x218414b8a190eee 0x26fc19f81990a2a)) (q (w 0x11a44de84470682 0x19407d819109fa 0x25ea3a4c7491386 0x1de430547779286) (w 0x26fe4cf8364937b 0x17a24e1c14d09fd 0x286e2de8a19883a 0x2896002800b0211))) (q (q (w 0x105a5e2c33f00c9 0x22644e885b71436 0x2684185821b044a 0xd3436e86e10d9a) (w 0x4ac0a687f1064a 0x25ac49889cf0332 0x3ec2898271178a 0x13fa633c74900ca)) (q (w 0x27463a4893113a2 0xc943f881b70da9 0x1e3263cc341109e 0xfc04d828d0b82) (w 0x169c2d4801703d2 0x1d6c132830b060e 0xd3436e86b30d9a 0xee41a0884f18f2)))) (q (q (q (w 0x20ac498819909fe 0x319c4e88899044a 0x144c1388bc512d6 0x2f163a4806501f6) (w 0x226a633ca070b4d 0x31e65e287490a26 0x99c4b0897f0be9 0x169c1a685370b7a)) (q (w 0x1b343b086dd0b52 0xa5c0cc83070da2 0x174c0528ace98f7 0x195c27e865913fe) (w 0xc7c19287f10372 0x2b3a63dc89d18f6 0x123431785d30186 0x195c27e86591816))) (q (q (w 0xc943f881b70372 0x282c36a4acf863e 0x3ec0cc834d04de 0x1d240328341109e) (w 0x282e1bf8a008dab 0x293c237836512a2 0x16a414585350c36 0x1b74366875b060e)) (q (w 0x22641128c7b0daa 0xee41e483d713a2 0x25ac1a0884f09fe 0x31e44e78191067e) (w 0x3ec3a48931178a 0x89463d8acf00ca 0xee41e483d71132 0x2f1442784ff13a2))))) (q (q (q (q (w 0x25ac1a089cf18f2 0x19407d8191067e 0xd92032c7491262 0x144c03240fb949e) (w 0x1b562c3856a80cb 0x22923a4cacd0c89 0xe9c1c9475b8a6e 0x25ae1d283929263)) (q (w 0x191a4e7c5910be5 0x2746313864918da 0x2742527c5cb0ca5 0x2746527864918aa) (w 0xfe42dd4acf8c4e 0x1ec3d34bc58b66 0x1a43d94c6d80da 0x31ee6368c799016))) (q (q (w 0x1fba653c0dd0941 0x32a6430880b025e 0x192a656c2710bcd 0x197a657c3ab075a) (w 0x2439a4a0d941a 0x244114cb1801a 0x1bfa65bc00f001a 0x32e60078009001a)) (q (w 0x15c265dcb4f071d 0x14fc2b54cbd8a7e 0x2ebe5d78652997f 0x17342d94cc18a7a) (w 0x10a4218888c9987 0x22ac26587d6998b 0x332628487ec998f 0x1032665c5c70be9)))) (q (q (q (w 0x11b44c44ccd877e 0x33462308364999f 0x1eb2669c06d0f59 0x189c32a4cd598e6) (w 0x33661b7884c99af 0x1e4a66dc53710a9 0x2b021e0c3c10776 0x2b0632386490762)) (q (w 0x81266ec3390ca9 0x109c2984cdf86de 0x338e2ba85e699c3 0xa0465c4ce584e2) (w 0xdc0904ce784fe 0xadc04b8b3e99d3 0x174c1068cb8967f 0x2712675c5f30bf2))) (q (q (w 0x2bec4f04c17982e 0x161c2fa4afb8b8e 0x31d62e98c7499db 0x33be220843918f5) (w 0x305c40684bd0e71 0x194c40d899d0c3a 0x19421a841d15ee 0x297260bc5f50ae6)) (q (w 0x142409a85310126 0x6ac60b8c7a8127 0x1f9412981df0f4e 0x174c67786590672) (w 0x204440080928357 0x1440b24093835e 0x26640b2c4fb09fa 0x12f4265880d0f8e))))))))) (q (q (q (q (q (q (q (q (w 0x206c2fa85730e72 0x2bdc329848d0c3a 0xd940d78093101e 0x1f940d5843f00ca) (w 0xccc19c8253100e 0x174c20e8cef0cb2 0x18cc19786548127 0x1ce63bd860a8357)) (q (w 0x17445c582e70f8d 0x2c042994c17900a 0x2c0603286e312a6 0x2c041a682670be9) (w 0xc7c19a87e5035e 0xcf425b8c170cb2 0x32e42c9864d0b26 0x171c32a4b01973e))) (q (q (w 0x2e9c3618cb8982f 0xbcc1b6890499df 0x1d3c2d285590442 0x1e7452e83ef0eba) (w 0x1f940d388fd0f32 0x195c62a8337131a 0xd9440687c708f6 0x16f42e88b831716)) (q (w 0x204440488010ca6 0x19415a8573096e 0x278440a85410b22 0x32e42c388130c86) (w 0x33bc58088070b26 0x1e643ae85a499e3 0x204c032898d044a 0x17cc675856b0b7a)))) (q (q (q (w 0x205432386270a8a 0x14ca675c807128e 0xc7c03281b512aa 0x1e9c20e84b70cb2) (w 0x33ac1338ce70bde 0xd9431886468bdf 0xeac2f785f50ba2 0x33c46778b0119d6)) (q (w 0xd922f7ccf11732 0x55c27e49558882 0x2c3c00383909603 0x8942d24ceb88ee) (w 0x33c60da87a699df 0xec61d883a511e1 0x2aa2679c70711a1 0x172c5934cf580ca))) (q (q (w 0xc7c0c14cf78796 0x1b3c09a83070fca 0x12c4038799153e 0x16ec10d8a9b009e) (w 0x203c36286ff07b2 0xa2c231848f08ce 0x2dd2362c53f1406 0x184a54dc1df0b3a)) (q (w 0xd943628cf98c5a 0xe1c1c5837d19ee 0x14c11a46c58a7e 0x33ee126865899ef) (w 0x33e267ec5ad19ee 0x33fe1b28cf988c6 0x11ca18cc31919f9 0x1bfa67ec38f000e))))) (q (q (q (q (w 0x33f2680c38d08da 0x1bfa681c365079e 0xd7c1c28ad108de 0x186c5018d011a06) (w 0x14fc2d680530632 0xf6c37f43198d8a 0x31b25b0cb6108de 0x1bfa636c04d0112)) (q (w 0x83463683df17d6 0x186c16485cd1972 0xea45a78b610c26 0xd841d18381070a) (w 0x2f142d986c51016 0x33fc5b0c53f0632 0x2fae29f8319178a 0xf7c0028b29071d))) (q (q (w 0x2f145b0836517d6 0xc66362853f0632 0x2c9c5ca853f1651 0xaa411a4b618632) (w 0x109421084e28553 0x1c5c4d087890bca 0x1f1c260849f0e3a 0x184c223848f024a)) (q (w 0x315c2e3862d102e 0x8c0138b9508f6 0x2034559838f0ae6 0x2024407851b16c2) (w 0xd9c29f85fd1022 0x16f440d86c51016 0x2e52210c319164e 0x14fc18c8b2719f2)))) (q (q (q (w 0x99c04444218842 0x1e72260c26518f6 0x12c26087178d6e 0xe8c18c85bb0436) (w 0xe0436281690752 0x14fc2108b4f03ce 0x186c05685008097 0xbb43e3416988de)) (q (w 0x294260c12505db 0x2f34156861b1876 0x18bc65c81f7100a 0x14fc2dd8b2704a2) (w 0x12c37f81691066 0xe041c283a9169e 0xc642108361074a 0x2b3a025c53f1036))) (q (q (w 0x12e02581698a7e 0x32e218cc58d0c99 0x1411889f1165e 0x23c429f85710422) (w 0x31c411a42318096 0x18bc1548614870b 0x15c410882511972 0x8c402588f10a7e)) (q (w 0x108619e82348553 0x2014362c2e91035 0x78c1c284210e3b 0x1bfa1c2c53f0462) (w 0xaac4f844218fd2 0x10862b88421000e 0x17aa049c0930bed 0x994359876d0862)))))) (q (q (q (q (q (w 0xed404487a704e6 0x24c40b859d075a 0x8bc21086150c4e 0xe1465c824b049e) (w 0x15cc10d82310552 0x14fc2b8821103ce 0x1302049c04b11e2 0x20142b889f1004a)) (q (w 0x18bc30a82a5058e 0x167460e8cb9076a 0x5a42e385cd1036 0x12c47885710422) (w 0x12e29f80930b66 0x206a049c05102d9 0x241c3ce42318c9a 0xeb42ce42738a6e))) (q (q (w 0x12f425f87e28553 0x108626587d4870b 0xb2430780b10565 0x1fa6223861a8983) (w 0x10861c28421113d 0x241e25783a71549 0x1dba5b0c0f51019 0x12c430980a905ba)) (q (w 0x1dbe5018c5508be 0x236a5cac04b1031 0x201a5f5c35f07c6 0x33c2636c33d0682) (w 0x172c32c4cf1834a 0x2164213884c99f3 0x316e1fb8c5a99ff 0x3406378806f0cd9)))) (q (q (q (w 0x28a2681c63506c9 0xeac32c865707fa 0x394075881e9453 0x1e3e12b878e9a0b) (w 0x30d256dc4a915b5 0x3b46824c35809a 0x341e31686529a0b 0x2ea561c51d1585)) (q (w 0x3c41240bb865a 0x342621c89ce904b 0x30a2653c521194d 0x146c53a4c298a32) (w 0x125e268849694eb 0x2c425b1c51b16c5 0x14845be4d0b89a6 0x2df61d58a388a43))) (q (q (w 0x1e3228bc517124d 0xd445e9478d8396 0x1e7e28d879e97a7 0x328a4bbc51912ed) (w 0x14445e54ca3838a 0x41c003810a9797 0x42e2898aea820f 0x2f7a289c5191859)) (q (w 0x145467044d389a6 0x2bae2888b048a33 0x1e52530c51b14c1 0x9244824b05864a) (w 0x338629b855a985b 0x1572686c3d509fd 0xe442594d0f86de 0xd9c1dc89769a23))))) (q (q (q (q (w 0x2d3c2ce4977882e 0x17fc2ac4d138ad6 0x345e42180fa9a2b 0x16c268cc05d0115) (w 0x160a67bc5b319ee 0xdb43c94b499692 0x347616686469a37 0x1daa68fc33b0cad)) (q (w 0x3486004800d001e 0x198a65dccbb0ae1 0x16a2691c00507b2 0x12342584d25877e) (w 0x34a61da803a9a4f 0x18125b0cb610f8d 0x174c32c4d2b88a2 0x3400781d29a5b))) (q (q (w 0x3c0e64d2f8012 0x1b5e34f86d69a63 0x2a82699c4690c25 0x32c3364d3588d2) (w 0x34de0ab84fe8197 0x195a5f3cbe70de1 0x176431b4d398a7a 0x15ba2ecc6570cb2)) (q (w 0xeac3264d3b871a 0xee42814d3d875a 0x350622384fc9a7f 0x20526a1c36f1015) (w 0x3252025c8190096 0x1f2a6a2c49901fa 0x351e004800d001e 0x3c00680090f0d)))) (q (q (q (w 0x3c00481ce9a93 0x3400488289a97 0x7bc4264d4d801e 0x4bc3f94d4f9112) (w 0x354e2c38b749aa3 0x27ea6aac6270c8d 0x14dc45149fb844a 0x356621f83649aaf)) (q (w 0x1f526a8c13f1aa1 0x215a6adc0dd019a 0x12c26aec849044a 0x1240314d5f818e) (w 0x1f92031c18502fe 0x1fb26b0c135027e 0x33c4314d638262 0x213a6b2c7cf100e))) (q (q (w 0x356e6ad87cd019e 0x3400780090e59 0x32c60078cb09acf 0x35a63d78069100d) (w 0x169a6b5c0691029 0x1ef26b6c5bd0772 0x35be1128d6b9ad6 0x197a6b8c069101d)) (q (w 0x7bc45e4cb5996a 0x35c43db4d7390ba 0x35d603488189ae3 0x13f26bbc43d0bf1) (w 0xeac4654d7988d2 0x1044ec48cb8746 0x23342f349d984ca 0x330e1178cc29af7))))))) (q (q (q (q (q (q (w 0xb6a6bec2710699 0x360604a8d7f852a 0x153410182c103ad 0x3a407981ce8583) (w 0x32962288ca49b07 0xa125bcc61d16f1 0x361604580870426 0x361e12d82570115)) (q (w 0x20326c4c06515cd 0x36363da8d8b80d2 0x8aa6c7c41d1779 0x24ac2ae4d918082) (w 0x36466c882649b27 0x7ca546c4c71519 0x23326cac265002e 0xc846274d978482))) (q (q (w 0x313e138834d0646 0xd926ccc14f12a1 0x1a9c6ca4d9b969e 0x122447a4d9d8cd2) (w 0x130c3538a5d1b2a 0x197c37886690d76 0xd341128c4f0646 0x16a26cfc2f505e2)) (q (w 0x29444414da194fe 0x36526d1c41d084e 0x1bbc35687671b2e 0x15f426183f50de2) (w 0x17a429985310afe 0x1b8c4d089530bd6 0x16ac20b46ad8dc2 0x369623789ee9b2f)))) (q (q (q (w 0x170a6d0c2251b41 0x1d842d245c387ea 0x36a61ea8c629b4f 0x2dd26d5ca0b06c9) (w 0xf5c61d4dad841a 0x36c621e8bbc9b5f 0x19826d9c3d7082d 0x161c3234db58276)) (q (w 0x30ce619865e9b6f 0x17246dcc3cb0b6d 0x186c50184729b77 0x19421088fc9b7b) (w 0x3706032865e9b7f 0x19826e1c34d0dca 0xce44164dc581b2 0x162c6654dc7866e))) (q (q (w 0xed41d785f89b93 0x37362158be69b97 0x30da6e7c3251b85 0x12043124dd18a12) (w 0x375603287989ba7 0x195a6ebc3090d9e 0x2d9a164c2c50592 0x189c32b4b678c3a)) (q (w 0x376e28488fa9bb3 0x19826eec07b1105 0xe6c2c24ddf8446 0x2a722c2c55b0abe) (w 0x197c36382951b02 0x378618c83649b03 0x19826f1c18d05b5 0x4dc6da4de580de))))) (q (q (q (q (w 0x37126f3c6691b6b 0x7a44d64dc581a6 0x37a610e822303da 0xa2c506c2251419) (w 0x37ae56789711132 0x191c2b9855b0a6a 0x1e6c3a681ef0c4e 0x543354ded909e)) (q (w 0xb6c111821d03ae 0x37b444e8297060e 0x1b3c36382e505c6 0x21d43cc865f1b02) (w 0x7bc032882b112a 0x36064318963109e 0x226a6f6c1a51019 0x16f4133827119da))) (q (q (w 0x226411285a504ca 0x1aec6f585350a7e 0x37ae3cc865f0eba 0x225a6f7c5d106c9) (w 0x172c4b94deb9bd6 0x283410d8b8b1132 0xb5418389030faa 0x213c3cc86cf05ce)) (q (w 0x218c03288971bd6 0x37c631889c49bd7 0x374e3038dd30c15 0x19bc35087850a72) (w 0xb941718df38cd2 0x37de183821d1beb 0x28343cc86cf0ef2 0x22546f5889d052e)))) (q (q (q (w 0x19442788631056 0x36066c089630c72 0x37ae304861d0cad 0x88c00a866b0132) (w 0xb941a281d704ca 0x376444e829705b6 0x197c3bc86bb0d8e 0x225443a81ef0f32)) (q (w 0xc8c18f80651056 0x322c6fa4df98642 0x322e14b8323068a 0x37aa6fdc04718cd) (w 0x2a7c6fd866b013a 0x1e146e98539044a 0x75c334866f0d42 0x1aec64581ed03d2))) (q (q (w 0x1e6432f875d0ef2 0x37e46ec889d052e 0x194415889510ea 0x18e41908323063e) (w 0x213c4318d8112c6 0x14e431086069917 0x2bd2310c74503ae 0x19aa6c0c36106c6)) (q (w 0x9926f5c07500de 0x2c41574df9843a 0x37f631686569bf7 0x17a42f3839f0b05) (w 0x17da6ffc2430492 0x18b46cd4e018b8e 0x37ac0eb4d9b8a7e 0x381603687b49c07)))))) (q (q (q (q (q (w 0x274c32a853513a9 0x86c11288990b8e 0x27563678779061a 0x13fa703c3411019) (w 0x2f34704c5bb009e 0x1c8c2664e0b87aa 0x95c2db472386ba 0x17545c04e0d8496)) (q (w 0x25522eac5f70bf2 0x17562ea8955887e 0x20b2707c225060d 0x1ed4708c28104fe) (w 0x26c5f44e1380da 0x381a5f4c30b060e 0xbdc3ea4e15834a 0x14dc3054e17913e))) (q (q (w 0x386e18f865c9c33 0xaac4cf8bb908e5 0x1854481861318aa 0x39c4a84e1d8c4e) (w 0x387e17a892092a3 0xc8c1908ce30856 0x19e43ca876d1276 0x20b41298d2c9c43)) (q (w 0x225471088969c47 0xdc0924e219056 0x389e6c486589c4b 0x362a714c2670b8e) (w 0x38ae3da8d8b8682 0x9346964e2d84fe 0x38c629f8b2e9c5f 0x38aa719c441141d)))) (q (q (q (w 0x388e7118c8b0502 0x1ed4715c43d1bb9 0xd044068d8904de 0x2bec7118e010cb2) (w 0x218a711cc8b0b8e 0x167c44f80651c42 0x3886711889b04e2 0x220c4b98c1b164d)) (q (w 0x1ab42f384270b7a 0x1b7437086b31342 0x322c169889510ea 0x366a356c54f0b3e) (w 0xc7c32c86570b96 0x15ac2b986ad069a 0x14fc138882d03ee 0x25ca356cc8b1c62))) (q (q (w 0x227c35685cd19f6 0x11fc29746ad9136 0x14e430f84c31742 0x10ac21687470de2) (w 0x1b7439b893b189e 0x153c356889d0cf2 0x388c44d82711c42 0x20ac44a88750b3e)) (q (w 0x1ab644f806510c6 0xd410c85ed0119 0x362c3da8281037a 0x1fc418f81e70cb2) (w 0x894582879504ca 0x322c431865f0d76 0x9a41a28be88bdb 0x225441682010bda))))) (q (q (q (q (w 0x19dc1128c8b05a6 0x17b62fe88630cbe 0x77c2e98e2d1339 0x2cbc2f646b39916) (w 0x2c2c2e245ed9916 0xc8c19082f51617 0xdac3754be98f2a 0x1d942ac888308f6)) (q (w 0x15cc21e843f06ca 0x17dc59087b50b8a 0x99c13782690bea 0x16a42de83ed17d2) (w 0x17b444e853719de 0x21d42ed8e170d66 0x89444f882b112a 0x1d343cc875d112e))) (q (q (w 0xdae43180650f36 0x24ec215842d1b3d 0xdac44d82710bdb 0x150433c86dd0f12) (w 0xb4c415889510ea 0x218c44f80651916 0xfb42e2436b9132 0x2fa667785a90d67)) (q (w 0xbd46ce4c1b8eba 0x1aec627c3230642 0x20ac44a865f0f2a 0x227c0328c8b05a6) (w 0x33ee2a78863044a 0xc1c18581331281 0x1b443b08be88267 0x14d43f887690266)))) (q (q (q (w 0xad459783370cde 0x322c169882b112a 0x4ce2fe8863044a 0x29941c7802f0431) (w 0x7dc2fc8d770ade 0x11042fc402f8b16 0x4cc32b44418b12 0x322c017882d0c5e)) (q (w 0x18b41b241338bb6 0xc7c32c86570ba2 0x10fc68383648da3 0x1b4409985d30bee) (w 0x4bc70341338882 0x1b4664588630fe2 0x6f45f4c0bd02fd 0x20b409586d11b8e))) (q (q (w 0x894645802f0616 0x18d41684d8b90c6 0x17c4ea83650516 0x2f40bf81850256) (w 0xc2a168c1bd10c6 0x218c18f8dc70da2 0x1740de81808c6b 0xc2c6c5812b0da2)) (q (w 0x18da368c863044a 0x17466e8185092a 0x6f4168882d0ba6 0x18d436883250fe2) (w 0x1e6470b86771516 0x4cc44e85450cbe 0x9ac13487b50882 0x322c67d826704de)))))))) (q (q (q (q (q (q (q (w 0x218c44c822500ca 0x1e242f6413386d6 0x226c13886790dba 0x227c35688990266) (w 0x218c415889510ea 0x4ce0328c8b05a6 0x8d2168c5c71575 0x1e54029831f1a5a)) (q (w 0xb442a189d30b62 0x2f3c1b242d18b8e 0x1ed421f8b5906d7 0x99c1378e011642) (w 0x2c2a168c5c705a2 0x16a413283ed03d6 0x1e743ae86b719de 0x376444e85370f32))) (q (q (w 0x1e5418f83230642 0x8942ed882b112a 0x387464545ed90c6 0xfb43b485c48c6b) (w 0xa4467785a90cde 0x14dc3cc8a0d0eba 0x20ac44a8635113a 0x99c43182250bb6)) (q (w 0x18d62f6826904d6 0x227429b8c1b0f31 0xc843378dd90ed2 0x9ac1348635063e) (w 0x22642a082250bda 0x20ac44a889705a2 0x220a168c5db10c6 0x194c31889c51c26)))) (q (q (q (w 0x2e642e389471996 0x20b22f6c2d10b0e 0x33b43da85d3005e 0x2e643ca826704de) (w 0x3372017cc8b0b0e 0x2b5c58f8ab31be2 0x2abc2b4882d0ba6 0xc943f88dd90a8a)) (q (w 0x2e642f6802f063e 0x19443182d10b0e 0x9c46c4402f9916 0x4cc017889b05a3) (w 0xe946d188928bdb 0x1bc426f8a5d0a0a 0x19bc31884b71716 0x15e421586470c9a))) (q (q (w 0x179c3ba85e90ae6 0x1db467b85bd0b96 0xc846ec85430cf2 0x225443a87950646) (w 0x225c03288631056 0x1ab62e686588c6b 0xbc44d82710c6a 0x137c1d2856e8c6b)) (q (w 0x20b43188b8b03ee 0x1b465cc86470c9a 0x16343daca1f06c9 0x322c32c85cb0da2) (w 0x4cc2f686350d5a 0x18d61388ae68bdb 0x1ab614d87851ba5 0x80c0218ca30cde))))) (q (q (q (q (w 0x1de435b85a904ca 0x14dc3cc879d0eba 0x20ac44a8875113a 0xc8c1908dd9044a) (w 0x9c431c88970f2a 0x1e52368c8991136 0x18cc32b49d584e2 0x1514557882d15cf)) (q (w 0x226c31a86d11bb2 0x218c0328c8b005e 0x79c5a787b49837 0x19642eb871704ca) (w 0x1b4460d8dd90a8a 0x17b444c82250c6a 0x4cc017889b04e2 0x1932017c06510c6))) (q (q (w 0x16a2099c58d09b6 0x17b629b87990eba 0xbe6458e15005d 0x18d633787590b09) (w 0x2eb2368cdeb1895 0xd1467147178556 0x2eb61df89f88f6b 0x2bd260dca7f0b4d)) (q (w 0xba43f54cfb970a 0xa8641f82a09b17 0x35da41fc3670add 0x19ac6254d9b8b16) (w 0xd3c1a984a49b3f 0x72404d82a09b47 0x1b5e36b832a8543 0x222a2e7c5cf0b6d)))) (q (q (q (w 0xdbc4e34dc780f6 0x385617186689c0f 0xd9470bc5970c99 0x9641298cec9c3b) (w 0x388e03487be9c43 0x33143d984270f7d 0x295e0988a56998b 0x223a716c0751891)) (q (w 0x1ec4484e3580f6 0x38e603487c29c6f 0x10f42c982810bf1 0x1f4c03d87c69c77) (w 0x1c9639288049c7b 0x1f3271fc07b1119 0x1f4a0b8c9b902e2 0x1ec40c4e4180f6))) (q (q (w 0x346a54e43911e 0x391603487c09a97 0x20ca723c0dd14a9 0x172c6dc48338c4e) (w 0x1ca424d84f29b73 0x392e5e485b09c93 0x265a3b8c7710bd5 0x1d46804e4d87d6)) (q (w 0x13d422b847d07d2 0x29744ba839d09e6 0x4c4284879911f6 0x9fc14088249a03) (w 0x3946194866e9c9f 0x29744938e49152d 0x295e2848a569c93 0x2a5c38f84eb0941)))))) (q (q (q (q (q (w 0x9ca729c92714ba 0x241272ac1ef06de 0x395e25d84b90a1a 0x39663e182e90f59) (w 0x205a72dc34d04de 0x16b459d4e5d80f6 0x9c455345ad80a6 0x397e372834c9677)) (q (w 0x398637f807b1051 0x1bc2731c6610ec5 0x1982732c50d0a16 0x102427a84f1013a) (w 0x3922733c07900e6 0x61c63d4e69827e 0x218403d88069cd7 0x39be03487ae9cdb))) (q (q (w 0x30ca738c07b10c1 0x15243204e7384be 0xc8c0eb4e758a9a 0xc2a73bc2f105ea) (w 0x1b8c369834d04be 0x39e617488048da7 0x214273dc52509e5 0x1ba273ec89301ba)) (q (w 0x9fc68c4e7f8272 0x3a0602f80869a33 0xde2741cb8b086e 0xfa427a4e858732) (w 0x1e6447d89751d0f 0x54c6cc4e898a0e 0x3a2e02e81809b33 0x2122746c43d1a31)))) (q (q (q (w 0xdc0434e8f827e 0x3a4e02f817c9d23 0x24a74ac3391d15 0x5f274bc4031806) (w 0x2f408f4e99817e 0x2f419b817e9d37 0x5540a888289d3b 0x3a8628389049d3f)) (q (w 0x367a751c9bb1185 0x367e13888b110fa 0x38a752c58b0bf1 0x2f409146858d0a) (w 0x3aa615b86c89d4f 0x2a5a6cdc2811b35 0x1d46f58c4901aa 0xa042ca8d769d57))) (q (q (w 0x311c35381f29d5b 0x3abe15a8c4a8d4f 0x602758c057010d 0xa5c54e4e979d2e) (w 0x1f4332867c9d67 0x199c34481449d6b 0x6bc0da87a4828b 0x3ae607386fe9d6f)) (q (w 0x3aee2a081fb03a5 0x2b8e27a8ae309e5 0x1572687c1ef1a1d 0xcb44164ebd84c2) (w 0x362e6c587fe9d7f 0x3b0642682e91121 0x3b0e62682e91a41 0x3b1619c8337196d))))) (q (q (q (q (w 0x1364763c0bf0245 0x24007873e9d93 0x11443054ecb801a 0x6bc5824ecd852e) (w 0x20bc43b8904960b 0x14143784ecf9142 0x200e10788029da3 0x19aa769c2570109)) (q (w 0x1e4a76ac1410286 0x392a76bc41f0846 0x3872725c3650b96 0x111c2804e1d979e) (w 0x3b6622586e88a03 0x6343368e890de1 0x3b6e03780750316 0x346e2508d1b0945))) (q (q (w 0x1bc476ec57b0c45 0x3aac33685050f06 0x346c0c580d514ba 0x1e2425e807500de) (w 0x346e3cd85230cf2 0x297429681891d0d 0x1cdc4ba8d1b0a0e 0x346e25e86790f32)) (q (w 0x29d255fc225157d 0xf0c27b4a758a12 0x92c6a54e87827a 0x29d43f64eab842a) (w 0x6743f64a7590d6 0x3b860f78ce09dbf 0x3b8e4458b63116d 0x203a772c07b1025)))) (q (q (q (w 0x1e92773c88500f6 0x22323d2c19d0346 0x20946de4e5d9cba 0x21b411288be9dd3) (w 0x1e940d687a69dd7 0x1e9629b8cee835b 0x1f1a711ce23102d 0x394a776c1a50366)) (q (w 0x3ba2729c4bf019e 0x20c2774c00f1a5e 0x3bbe007800d0012 0x3bc603d8ca9152d) (w 0x23f2779c36f1171 0x132c4384ef5884e 0x9141288b269def 0x3bde77b87ce9df3))) (q (q (w 0x1f1a77dc07b1109 0x1e8a0d8c1a30362 0x6c60d887a70342 0x25c23d3c3d51799) (w 0x1ec4444efd904a 0x31542cb84de9dff 0x138a2cbcd551206 0x171c67b4f018912)) (q (w 0x3c1620e89a69e07 0x3b9e73688e91dcd 0x12ca783c43d12f1 0x4fc3d74f09983a) (w 0x3c2e0c780690f6e 0x74a786c36309c9 0x3c22787c0f90202 0x36bc3404f09870e))))))) (q (q (q (q (q (q (w 0x24341548ad51622 0x344c1c38bbf183a 0x3c461c384b29b5f 0x1ffa119c2330b75) (w 0x2e4e4388ea31726 0x34c600680091a61 0x184a58bcb170b35 0x3c4e313890315b6)) (q (w 0x12c425a83a509c9 0x2b063138ac089cb 0x18da664ccc910c9 0x3c02693c9eb1a4e) (w 0x23e43c4842b085a 0x15d433c88fd14ba 0x3c5621387d29e03 0x1dc278bc02903fd))) (q (q (w 0x283445b47718aea 0x37ac3604f1990d2 0x328c65a4f1b853e 0x29e447487f29e3b) (w 0xa2629b82889e3f 0x3c860fb82150ad5 0x492791c1cf0b75 0x12fc44d4f25891e)) (q (w 0x12fc4314f278fbe 0x1443314f298f9e 0x3cb60af8d789e57 0x3512694c2171a51) (w 0x7141604d4581de 0x3b1619a8ec48583 0x3742666c51b1999 0x14747434dd18a22)))) (q (q (q (w 0x145628a8a8c8a3b 0x170a546c5491691 0x7246f445c38a96 0x2c2e2a58b0a9693) (w 0x26b26f4c1d51bfd 0x144452b49ad8392 0x147e28f8e5494af 0x138a6ffc51b1ccd)) (q (w 0x144468044e39cea 0x175613f85d48a23 0x2b8a52bc19d14ad 0x674288451b8a36) (w 0x21fc28988748a23 0x9446a54ae3869e 0x314e09a8c529a03 0x340a72ac48d0ca5))) (q (q (w 0x1e92733c65716d2 0x92c11c47a58b7a 0x3a1e09a87f88497 0x204a2a8c5510c81) (w 0x180c2d44d439a86 0x29e60678a789e5f 0x228a6d1cda310e9 0x218a798c7f7026a)) (q (w 0xc35f4863897a 0xe66e580388d7f 0x21c43ff8a791035 0xdda53cc89f0fc6) (w 0x15dc4824dcb8df2 0x154c65a49058af2 0x3cd677288889e67 0x325c78482111b5d))))) (q (q (q (q (w 0x11a427d4daf977e 0x2be625b8af89e13 0x2504354800103e5 0x204a000c1c90d36) (w 0x3cde40b881b11f2 0x338a79cc225153d 0x12f46904f3b9762 0x12f444d4f3d905a)) (q (w 0x1a6453c4f3f918e 0x29e643188708d33 0x291a7a0c5091155 0x124427241a38346) (w 0x2fb415580f90c2e 0x3e44b64f4388da 0x3d1e10781fe9e8b 0x1f3a7a4c27104c9))) (q (q (w 0xd047764f4b8366 0x14e02984169e9b 0x6947a7c341102d 0x3d4251802e9ea3) (w 0xd044094f53818e 0x9c429581a50ee2 0x10b403a8e7e9eab 0x23f454b861f0a0e)) (q (w 0x1f643f088f914ba 0x39fe3eb87d10f92 0x22ea7abcbb119c9 0x204c3fb88a30a22) (w 0x3d6641a8879115a 0x3d6e1bd895f06c9 0x3d5a7aec42d1db5 0x19e447c876d0c3a)))) (q (q (q (w 0x3d44a84f57863e 0x3ae60768eb892a3 0x3c027afc3d71c7d 0x3d8617b87d90fa2) (w 0xbdc2fe8e7f0f8d 0x2a4c4514e7f9ec2 0x1f1a7b0c8691026 0x132c77b8cc71526)) (q (w 0x390273fcf611cfe 0x39fc17b87c71956 0x31c01e833d0682 0x39fe7ab89d49c83) (w 0x39fa7abc4bd1ec2 0x3bd44444f63897a 0x3d5c27f83d71ec6 0x3b407a802f097a))) (q (q (w 0x3b619e80c71c82 0x19b4720c42d1da1 0x132c06485330a5e 0x3d5e74a8d849da3) (w 0x39ea7b1c1bd00ae 0x249c223893b0e52 0x1f1c258813f0cf2 0x132c77b8421198e)) (q (w 0x39ee1388e7f096e 0x39ee73d82f70fb5 0x30b2602cc050bd5 0x235417a82f10a96) (w 0x1d34672842b11a6 0x1e6c4ea876d1276 0x131c2ba82710cf2 0x3d8a469ce7f0986)))))) (q (q (q (q (q (w 0x1a447e87bb083a 0x10747b188fe985b 0x2bac61687f69cff 0x1ca43694c2d84e2) (w 0x149473f84f311ca 0x19e449d4e7f90d2 0x111c73f8f6384e2 0x12dc25e802f0962)) (q (w 0x204c451813f185a 0xd0473d88d310d2 0x3bfa076c33d01da 0x234c40984ff07ae) (w 0xd92076c34101da 0x30b621d84371d32 0x204a73dc0571eae 0x39ec40584270ee2))) (q (q (w 0xd047768cf10fca 0x66413881af034a 0x390429940ed81da 0x1a1c07184bd1cd2) (w 0x1bc768866d0006 0x19e4744873700ea 0x25b2720c13f1526 0x6f408f496d81ea)) (q (w 0x39044094e7f816e 0x21e441a82d30682 0x228c0488869115a 0x3b4647289d49c83) (w 0x5fc17b81bd0fb5 0x23f418f88e511fe 0x23fe27e80a513aa 0x12f4471896d005d)))) (q (q (q (w 0x1cb472088ff096e 0x238e076833d11a6 0x3a47fc3410dfd 0xd474a817f066e) (w 0x39c73f896d816e 0x3bb467887e51c83 0x6940cc88ff0682 0x3b607688e3035e)) (q (w 0x12dc25e84b1005d 0x3614129865a91c7 0x338c20e85bd0116 0x196e33c876d0ee2) (w 0x141421686ef166d 0x23f474483230642 0x22227abc9d514ba 0x3d8c20e8427145e))) (q (q (w 0x3d5a7b1c0ed11a6 0x21a44568879106a 0x5447684f5791a6 0x2bc4718f571146) (w 0x4ac469872d014e 0x234e7b1833d01da 0x204c79b861d0cb5 0x664138834119e2)) (q (w 0x3b402488d3034a 0x2f4a32dc8d31eaa 0x120627a84f30902 0x1bfc3f28151101d) (w 0x30cc11182250902 0x109c215842d0e52 0x1dc449383470a52 0x204c40388111e6e))))) (q (q (q (q (w 0x4ac7aa865b0682 0x234c0d281af04e2 0xba076c33d01da 0x367c78e44818942) (w 0xc2c15c80970646 0x20f445f8eeb157e 0x197c33b88b110fa 0x39ea32dc86d027e)) (q (w 0x239c49288d3837a 0x2ae420e878b11f6 0x223403a87bf0cb6 0x229c03d8a9300d2) (w 0x19e439b803d10da 0xc947398b049b3f 0x3d7c27f4e738ff6 0xcf41a088171b3e))) (q (q (w 0x238a6cfc0ed1172 0x150c3c5836508be 0x23b42dd841d0876 0x1efc32d8ab91a46) (w 0x1a40638075111a 0xd0440b8a9700f6 0x144095803d114e 0x22e433c8737009e)) (q (w 0x39ec0aa8e729cf7 0x3b46cf812b10da 0xe5c68a4d9f867a 0x15ec47e86410c46) (w 0x14142238edb11c6 0x167c4cb8ac309ee 0x37ac744865b0f06 0x4fc063807500de)))) (q (q (q (w 0xd0440b807b1526 0x22c443e883d114e 0x19e43c4809110da 0x1e6c3a689270e52) (w 0x22fc77585ec8cb7 0x1ec1b3888d14a2 0x11bc01788c5093e 0x13f41dc844708d6)) (q (w 0x1c7c47e841d09fe 0x11ac4714997924e 0x12f44738f3f12a2 0x196c1a08817132e) (w 0x524492465b8e7e 0x127c07148e782b6 0x188c2ac82f70bfe 0xd642bd83970c82))) (q (q (w 0x1e0c38586870866 0x1bc6f586610006 0x2a5c034807b00ea 0x1d341f788e7102e) (w 0x23f452e87890e3e 0x20f433c89270f36 0x238c095809110fa 0x1cfc32d80a7015e)) (q (w 0x22e419e82d31b3e 0x38e0768f5101da 0x1f1c77b88e9198d 0x2d82076c0c701ea) (w 0x185a32dc0c7152e 0x6f40bd48e788be 0x6bc0d287e4932f 0x34560d2880a96c3)))))))))) (q (q (q (q (q (w 0x23fa6cfc1a51025 0x69437f48ff834a 0x39ee5b0814f1ce7 0x3a42768c0970cc1) (w 0x15dc7504f37837a 0x17ac47d84830af2 0x1db439b8431148e 0x328c4ec4ea18cf2)) (q (w 0x234c3f180c905e6 0x23ac03d80751122 0x22d444088451036 0xc8c01e88c704e2) (w 0x1f0c1a088710642 0x220442288ab1d42 0x1aec4938675116a 0x275419083230cbe))) (q (q (w 0x9c44388b050ffe 0x155c65a4ea1918e 0x230c75188d10b52 0xee41eb83db1122) (w 0x1c243ae8ea109fe 0x231c13889270f32 0x155e071833d117a 0x9942bc89bb1af5)) (q (w 0x37ac651876703ae 0x206c09f8e8900de 0x22d444088450682 0x1aec33c876d0122) (w 0x275419083230cbe 0x17b26bdc27110e2 0x22441ea88c31d46 0x11ac464889f15a6)))) (q (q (q (w 0x318c27e8c0b0772 0x1c243ff8d7b1156 0x21c41388927160a 0x231c19e85570ed6) (w 0x2f9a2abc0e3117a 0x2a74216847d056e 0x376c6e88a5d1d12 0xc942848b05026a)) (q (w 0x24125f3c9270e52 0xd342f583230642 0x1cec37289059342 0x19ba6bdc5330e82) (w 0x241434a4ea18646 0x13ca347c68f0dba 0x249c3948a5d15f2 0x2be654b80c7120b))) (q (q (w 0x3d4621684bb11f9 0x36c06a85050dd1 0x52c40d88eb1cd2 0x22ac5f38e890ffe) (w 0x4ac45a8881108a 0x3d444938675007a 0x9ec7544f5590e2 0x2c1454e8ea984ee)) (q (w 0x206c3ff8a59064a 0x19d47aa815f02aa 0x21c4095889f124e 0x241407f881a9eab) (w 0xb4c7aa88ab15f2 0x231c2ab812b067a 0x25c6514f5781c6 0x2afc65a83230642))))) (q (q (q (q (w 0x2204751827113aa 0x197c33b8a93116a 0x150c2dd88c310e2 0x13c028803d117a) (w 0x52c40d88c7067a 0x22ac7ab85090ffe 0x2fc27afc0e30aae 0x1f0c4488a2f11b6)) (q (w 0x206c028806900f6 0x2ca428487ff0296 0x22ac7ab8f5f0a82 0x231c2ab833d1eaa) (w 0x357a5f8c2d301c6 0x35ec22f88eb096e 0x172c20e83650d1e 0x21142db8a2f11b6))) (q (q (w 0x13c02888b51102 0x206c1388e3710e2 0x1ffc0a58f5f17e2 0x3d5c28285090a0e) (w 0xcf47aa88bd1156 0xb4c07188c70aae 0x2e4c13889b68d1f 0x231c43887ff064a)) (q (w 0x275446349b79036 0x1a3c0aa87ff064a 0x155c071833d10e2 0x2e4e724889e8d1f) (w 0x11445f8c321053d 0x10427b8c33153e 0x1bc4360866d0086 0x2e4c06d85050dde)))) (q (w 0x1ffc0a4881b11d6 0x3a247a886750e52 0x211444f892717ce 0x24409588b51102) (w 0x6afc8ab10e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(23,14362820694),(28,8892123369431062618246),(37,1040418382992457758),(41,114363102224523),(48,923333041904107668),(49,61662153550824910076674192),(50,95),(73,8043694749126906568850),(90,25942769225122153660684405521167819130019365756954),(92,64383048328715367900954771),(93,842272646859301011),(101,1012654900665982928595003260938),(113,74962256289190918019293278),(118,389324238247520598628920266922513473470488),(125,1094495119666118810),(131,963870386419859607),(133,1540278906819895321),(137,6715331001493094449206),(153,136904701452441),(162,1338782645162543749576811622776838),(178,8080619762471717273746),(179,981886983952629915),(180,136905507037415),(184,16644489368),(185,9150404803113427607606),(209,12987016786332369543185),(213,136905036882101),(214,86871888756769),(216,86871620321313),(225,80273610948643),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(242,194621209362531),(249,10847144912192706764806),(254,100066833784966),(255,126455112851590),(258,7302553858654636807934968194465862),(277,10994736881380184383498),(280,1044953871409938462),(281,1058470170803527819),(282,102266125508746),(283,128655344107691),(284,128654404575370),(290,1094503917571096746),(293,128654740119690),(313,4243233078744483151910),(321,1085494517749620880),(323,16107577488),(324,111838994743435552883564647),(334,19441987887311658655405553198144315410),(335,11289920813158069854226),(336,282270278373146871828672757766),(340,1117024664621293736),(343,837769598330101906),(344,1089971177462849682),(345,1089973376486105234),(351,70730204169238078947467402),(352,222109200908327),(356,1482931),(360,12684501024),(374,711652312128872478),(396,136904701575369),(430,14499591248083033849922),(437,136903694844104),(443,12027664488512367419398),(444,12027736546106405347334),(450,136349643120727),(472,1094503917571219657),(480,2028466291749516073564784185065478),(482,12175256455500821782538),(483,12175328513094859710474),(505,1040449725651321031),(522,114363101438023),(528,136353804386393),(544,1085494517279621265),(546,1080983221473689744),(556,12470512451469814947858),(557,12470512453668838203410),(576,103371053621235555769139222),(579,119311173279942),(587,1094492921246490777),(597,9002979499001490104468),(608,134704335896755),(617,9187568539678377894089),(624,136354006220952),(625,7626485626920758319577906935300162),(626,9150553451042148909206),(640,120410080493651),(648,34760307072599182939512861),(649,12618090910408166268998),(650,1585333594590093344),(651,3506207),(652,1585329197416046624),(653,57491443542417847953778846112267059206),(654,12765628834200420605963),(655,4243233078744013463607),(656,12618090908207934595091),(657,3449175),(668,194620672491619),(669,194621209395299),(670,136355885244595),(672,15705358563),(673,16242229475),(674,16242262243),(680,113643491678315168402178119),(683,614090803521052011410039226400),(704,13282160193960348811304),(705,13282196222757367775272),(706,891425031574052344718489354278),(715,9187573047675984355480),(717,9150670557827942711496),(726,130305953980587),(732,1062978719843696715),(737,32947139713123221101887532),(738,1639371844329504812),(743,1058458625931321514),(746,1121528812594897041),(748,74962330121231250302075052),(758,4243233078744483184682),(759,1121528809910419486),(765,1085497268139327537),(780,1094498968963555515),(784,549957784193497929607120731413282958934050),(785,113652751966364216383438932),(786,1675405039931916340),(794,487304290122605574901487157182466651111458),(813,453133812519664054371885465624),(815,3539038),(816,14351864145614343323654),(817,1035945575932575878),(818,14499438098204019736582),(819,14647012050793696149510),(820,14315123789751604543522),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,3449143),(825,3023169),(826,3514655),(827,3547451),(828,3383390),(829,3186959),(831,3318031),(832,1040449725382910154),(833,3186967),(834,118477903405421912725274630),(837,3514653),(838,127008023109782),(839,614090803521052003163702018080),(841,2810143),(843,136905573982361),(844,5030567476263308893749236793589792),(845,14499591230488700059682),(846,14647165183078376472610),(847,14794739135668052885538),(848,3187043),(849,3187015),(850,118211392749703),(851,2069053383902744706177133699153926),(854,1010270902122921203043815292947),(855,11031603344631304355874),(857,1639371844329496620),(859,3481903),(861,3547439),(862,14352080331592878678034),(863,1338782651207984607975840436797446),(865,16711876789),(866,136350045495326),(867,3547447),(868,74957828277907669257617432),(870,3383611),(871,3416379),(872,30225580694797579968569362),(873,1927573629823090714),(874,1121528813870399654),(875,247606446115881701997610811420),(877,80273610948675),(879,2213875027614258954266),(882,3547457),(883,3219805),(884,2028448957264014187361744988487686),(885,14647165200672710262850),(886,3318087),(887,14942313105852063088706),(888,15052993570294320398402),(889,3318091),(891,80273610948709),(893,3187019),(895,711649014735487006),(897,3246987288378746650656),(899,3481935),(900,3514703),(905,3187027),(907,1094498968963309715),(909,391851652568793113),(910,136351656951838),(911,3514711),(913,2434136767347830231678982132613144),(914,113261912768566),(915,2842911),(916,3514715),(918,1035908187906162790),(919,247616118703174372530829410332),(922,1089951383434608754),(924,1896078671618916402),(926,1589832797848731696),(927,1080944184179867760),(929,702641815480746012),(932,108208048433055081740124230),(933,98416425255046),(934,3449191),(935,3481959),(941,8634058074443668545626),(942,3416427),(943,972895730300936330),(944,3481963),(949,1116972981198831736),(951,1094498968695120058),(952,4464621029226762076208),(953,10551929453568162258970),(954,1657386792527913033),(955,118211393167510),(956,3416435),(957,3449203),(963,1053922586415644778),(965,193519952723999),(966,29922832695026112912244742),(967,130307833077937),(968,1090000867430719627),(969,2028466291749516060052333485178886),(970,51681073430560),(971,3039553),(972,3407966),(973,3440734),(974,3473502),(975,4243215057748501389391),(976,396364600662482975),(978,13356510125706502266939),(979,8670987648569691291786),(981,9150548933140145455136),(986,13577348635934797389885),(997,684627416971264024),(1012,133605830836307),(1025,15436406921),(1039,819735405792378934),(1041,837749804301860922),(1042,98968060395688),(1044,927821796849270862),(1046,963869287847886934),(1048,981864992377716826),(1049,9187573047676253159636),(1051,9150670554527931408584),(1053,977399330801057999),(1055,127558852329543),(1057,120410281820299),(1059,1414162721943052317),(1073,963872582959571002),(1125,1094495120404390089),(1126,1639370194860736556),(1127,1504246261309063238),(1128,1504264403250921542),(1129,72543186836074080398090379),(1130,196819561537571),(1131,119311240405196),(1132,13893189713),(1133,13893189833),(1134,126453501706271),(1135,3383655),(1136,127008023109834),(1137,945858186396508249),(1138,1035930179346415677),(1139,1099011914171326642),(1140,10551947470165694996502),(1141,86447346669393529881427990),(1142,129206509478033),(1143,3449209),(1144,1094503917638443206),(1145,119311441690777),(1146,13872496542763753201752),(1147,2892063),(1148,4464634545523806421080),(1149,51683221176352),(1150,51682952740896),(1151,824239005419749409),(1152,1080950781651853342),(1153,16712098008),(1154,64985297250897379620814874),(1155,8597218685024632193230),(1156,129207314825423),(1157,968389932254576791),(1158,9150666051479267770566),(1159,119311240405195),(1160,132505044336785),(1161,113813212455110),(1162,8892366588004559020166),(1163,116562259992721),(1164,954876934080757899),(1165,3547423),(1166,129758144512043),(1167,1360143716006101034),(1168,269902968788123804504984715298),(1169,13893156945),(1170,1080983767806247005),(1171,3506270),(1172,1080949679992578107),(1173,13960339527),(1174,954876934013632657),(1175,968386083359498375),(1176,1049465171377447046),(1177,120410416398475),(1178,8966135548799832473746),(1179,120410483581133),(1180,13577348635933522133040),(1181,124523824041331083014701088),(1182,1094477525801844870),(1183,8043712770668483002454),(1184,282280554095039643588122443794),(1185,118211527385238),(1186,1053962173465280650),(1187,132506923630800),(1188,119311441748175),(1189,136904768675993),(1190,136905506832562),(1191,132506923581642),(1192,6752197464743073595478),(1193,3514721),(1194,132505379938449),(1195,2892123),(1196,2842939),(1197,1292566082363932698),(1198,6862904954082770862138),(1199,120410416455834),(1200,136353803845687),(1201,136353804632150),(1202,1117010367546597430),(1203,2892119),(1204,14315123807345938333762),(1205,1035947225669755014),(1206,48362825755862776908226697),(1207,132506722107597),(1208,136905506963634),(1209,1094504467595583658),(1210,3416411),(1211,515045625596097268704669745178),(1212,127008023118031),(1213,118211460325577),(1214,136905507012824),(1215,9187528005075795230806),(1216,132504909906065),(1217,120410617798795),(1218,8486484121853924925523),(1219,1089973374874959933),(1220,8486470663288824971398),(1221,8633787858466026315806),(1222,8929278060856559296542),(1223,69521315270132641979064454),(1224,116560246309013),(1225,1094498968963571890),(1226,72846340956976084891861126),(1227,56825306493165181198278796),(1228,118211795427475),(1229,132505111175335),(1230,9150670557827942449320),(1231,132505715417264),(1232,3481969),(1233,86441553801710807428620317),(1234,15772237997),(1235,127007553347719),(1236,118211460325511),(1237,7933032288087505436807),(1238,2028404386284037923462673126735878),(1239,2028404384168011861222355525255174),(1240,264949393987766173110248816646),(1241,136355146186807),(1242,114363102060679),(1243,614090803668639476999097614368),(1244,16644243511),(1245,1116994970223206443),(1246,1878064273109434418),(1247,1085486821436653744),(1248,819735405792378905),(1249,120410080534685),(1250,132505379938511),(1251,1612345298024710199),(1252,129206509420683),(1253,129207784136843),(1254,129207314800838),(1255,1121528814205796553),(1256,1121530463943221474),(1257,132506923581610),(1258,62128715694112),(1259,1094498968963571893),(1260,411077715929231053555777610326019267510278),(1261,1933429),(1262,1998909),(1263,958525),(1264,16376537323),(1265,73450582456316567458594962),(1266,8043748777478558138458),(1267,13651108582383788974135),(1268,111830102944390724457275474),(1269,1117027414004408500),(1270,1666395091361349714),(1271,120410617634963),(1272,1040455772025569414),(1273,119856968712247),(1274,1933493),(1275,11585073225236054728730),(1276,1630362445917274171),(1277,3984978645767349035034),(1278,1998957),(1279,1103514963975757970),(1280,132505044328646),(1281,133605831123122),(1282,13355960682153647882282),(1283,1540205),(1284,892989),(1285,132505044328583),(1286,481936841202163762),(1287,1085497268072218825),(1288,1630433364417462346),(1289,7969961830324536705174),(1290,132506722107441),(1291,128107534688406),(1292,1657439569421631536),(1293,1657454969026912304),(1294,1058466323049865370),(1295,16711852220),(1296,16107307057),(1297,127007553347785),(1298,963870386017198219),(1299,1085485721589465289),(1300,14564335804),(1301,968389382498336903),(1302,119311240364231),(1303,114363102093451),(1304,16711876713),(1305,136903694622889),(1306,1058466323049431179),(1307,1914089222441615402),(1308,119310971953353),(1309,16712106089),(1310,1933373),(1311,15839469781),(1312,120411087610058),(1313,977398780709625990),(1314,3468402265405652336672),(1315,12987016786332369551377),(1316,113812742299787),(1317,1094495120471548054),(1318,129207314784443),(1319,16376488141),(1320,1058466322915647686),(1321,118211594494102),(1322,100065222246431),(1323,409875946682949654),(1324,10551929440923711389721),(1325,124807925784691),(1326,51683221241888),(1327,423388948615282714),(1328,481935743771099215),(1329,2028466290842674116885172300431366),(1330,127007620407462),(1331,1099011915513651410),(1332,1053962723422486732),(1333,1049465722005749967),(1334,7505387856700126030729720984199195),(1335,1693488165703065688),(1336,7674741838960152158348),(1337,1121528813870252208),(1338,856725236208822013031818412063),(1339,3246987262537337356310),(1340,1117010367815032890),(1341,64987548258139110620332170),(1342,1040449725517127830),(1343,13960339531),(1344,3394610785512663023642),(1345,134156526633164),(1346,129207784661197),(1347,129207784562893),(1348,1657386792527921231),(1349,1085494518957400233),(1350,297137347494716228791800496162),(1351,126455716831366),(1352,1012661248707141040212998701062),(1353,3468397745861227175958),(1354,972895731106373811),(1355,423355959239458838),(1356,9187577559523492823249),(1357,74962256293718161576345773),(1358,423371354281492506),(1359,423370803921633306),(1360,118761685926023),(1361,1950088878576943126),(1362,8486475169637500305608),(1363,1657386792527716400),(1364,423386749323591750),(1365,13208413754460270772294),(1366,136904701575337),(1367,1121523315976364201),(1368,1121529913046130869),(1369,8560329705974331457736),(1370,1040455772629557383),(1371,1121530463808970968),(1372,129206576603275),(1373,16712098028),(1374,129206576603341),(1375,11585037213481465954335),(1376,1121529913986039975),(1377,12765561280205473407007),(1378,74961333870937287085834423),(1379,500915750973232424705161973518060919259202),(1380,132506923425997),(1381,136905573965977),(1382,1612416766616289350),(1383,136905507037410),(1384,8707921672962785788108),(1385,12322934004626561294410),(1386,1040450275608510671),(1387,1121528814205984976),(1388,16617114724944771795730637837180223498),(1389,119861331779735),(1390,134156727500883),(1391,299615947582513081169580752914),(1392,1040449725516931207),(1393,12618662935181008764995),(1394,14295916732),(1395,16711647413),(1396,16376094877),(1397,409875948562153501),(1398,1666466560019808338),(1399,8892389113699881304268),(1400,2271889873848535090615370251567138),(1401,2068998919981883390543564107759622),(1402,1121528264315732168),(1403,136905037021384),(1404,64983231206553371181047834),(1405,16175161525),(1406,136355684122836),(1407,64080005226082965445083276),(1408,120410617634973),(1409,901329760518984575619112189995),(1410,51681006321693),(1411,931039717331005828323848421448),(1412,972895731106177177),(1413,33853944681719847509622818),(1414,136355684122841),(1415,8929206035155875692742),(1416,8929264583050610270409),(1417,1085494518957547718),(1418,1085494518957662409),(1419,9150675064176751984848),(1420,1121523315976626377),(1421,972895730301067417),(1422,1040450275608436886),(1423,132506990485703),(1424,132506990485680),(1425,968386083359547545),(1426,968361891486449817),(1427,1094504467595583690),(1428,133605831139541),(1429,1044962120432017577),(1430,133605830860978),(1431,133605830877365),(1432,1085497817022742734),(1433,12322848430735546228806),(1434,67963555842068352477073370509482319890),(1435,14905514202091300945954),(1436,6937420966373282454330931436748870),(1437,202317723697231),(1438,129207314366603),(1439,168229171781655),(1440,1085496717980950733),(1441,7674768884197953249416),(1442,7674552683927042097288),(1443,1630361895557636173),(1444,30225580726326077035995175),(1445,103916332474506),(1446,8560081976655523029137),(1447,127008761258150),(1448,15839223963),(1449,128656484958379),(1450,1040450275608019079),(1451,1085496717242679497),(1452,132506923507916),(1453,133605830910133),(1454,63475173277808086433841299),(1455,1089991520709935306),(1456,10604478497),(1457,103367400792108542938767439),(1458,118761684885527),(1459,1666466566462398514),(1460,136355684163789),(1461,73148646149317541506957516),(1462,16712007797),(1463,1040450275608092807),(1464,972895730300870791),(1465,13651113095329265180691),(1466,1044962122311057576),(1467,16376537293),(1468,16711065689),(1469,1085496718383489169),(1470,14564319433),(1471,1085496717980852429),(1472,1121528814004502732),(1473,136903762043084),(1474,1121523315976560841),(1475,1040450275608289415),(1476,8560329705974532849870),(1477,136903761952921),(1478,26599578125296231761788953),(1479,136905372786904),(1480,136905372664009),(1481,5030567456313671398602503425875994),(1482,1058472916629209118),(1483,120410617389203),(1484,16712007861),(1485,15839223981),(1486,15772115117),(1487,16711639221),(1488,522480785271013458),(1489,15839109277),(1490,15772000413),(1491,136905372663977),(1492,7969754636150751019153),(1493,136905506881717),(1494,13355929156955451023419),(1495,1999021),(1496,16376103021),(1497,130306826453197),(1498,1121529912576647383),(1499,6494033124652764766344),(1500,9187573055922657452232),(1501,1040450825364340943),(1502,129207314809039),(1503,1044962122311327951),(1504,1058466323519676623),(1505,114363102445643),(1506,129207784546474),(1507,1089991520709894349),(1508,1058462474557808840),(1509,156547503123609431374476603121202731696160),(1510,1058470170803519626),(1511,16711876821),(1512,13893156939),(1513,262473514573395310948597170186),(1514,112443752355270242096283730),(1515,1103511116020621519),(1516,13208805619304965660770),(1517,69521204585161304847884436),(1518,6937391252185562137352696987500616),(1519,8929206035155875651785),(1520,1117025214511390934),(1521,136904768684149),(1522,247614002861602096447494873094),(1523,2292159901633610199596233245589533),(1524,6936791011218813042841),(1525,1053962173465305226),(1526,1094493471136735379),(1527,1121529913046376658),(1528,92487031332919954129707026),(1529,9187564043225576104141),(1530,130306088231117),(1531,1058460275534569670),(1532,1085496716705767622),(1533,136354006221005),(1534,132505581248713),(1535,132505044304017),(1536,1666430276136091730),(1537,846764701413171340),(1538,34155991750267354625736736),(1539,127007486197895),(1540,120410818691219),(1541,133605360902291),(1542,1044962121035997319),(1543,1089990971155439762),(1544,1058472920455176331),(1545,1040450275608486035),(1546,1044962120431968425),(1547,134156593750204),(1548,1040449725315375251),(1549,13356379571894910541866),(1550,9150666051479267909830),(1551,1414162721406165018),(1552,61479228978961233119319965065135325250),(1553,130306356682952),(1554,136905574113449),(1555,114363102470279),(1556,12618090910408166268950),(1557,720663362091008147),(1558,517521504236119265368842838156),(1559,136904768692437),(1560,1121528812930728141),(1561,423371354281426970),(1562,111611974123661),(1563,104575551798932480008347677),(1564,74962367014719950362837190),(1565,116009685147786),(1566,972895730904776839),(1567,2150183023526277184971203076702218),(1568,6973711533054328791094),(1569,282280554095039643588122443803),(1570,123615100291544634567647238),(1571,1747451634491203618),(1572,122407096840658888262115334),(1573,1819509228529131554),(1574,819754099772031030),(1575,50180811265012609464716475012393287714),(1576,119310904795334),(1577,3357703783266283421725),(1578,133605831155925),(1579,1094503917571219669),(1580,981904030141407378),(1581,129206643695786),(1582,8892393620048891740359),(1583,188572150399007),(1584,32039412254177977467813894),(1585,14698496147),(1586,16376045725),(1587,1630406426382385194),(1588,71032730812578762820239498),(1589,1450157),(1590,12281397278),(1591,601707171482019217629267410998),(1592,1121529913046163637),(1593,113261911916561),(1594,132505111339181),(1595,1040448076048335047),(1596,113260302041166),(1597,13825720464),(1598,1666461612217483346),(1599,8523413693780991590534),(1600,120410953392330),(1601,986406529585987784),(1602,720663362091008139),(1603,968388282987135111),(1604,119856968712225),(1605,117660227911766),(1606,7969714102104837243027),(1607,968391031765778567),(1608,12212194965348715659298),(1609,1040450824424702118),(1610,48060409819999336426815512),(1611,1040455773166624934),(1612,65289410746611903719719060),(1613,1058470171944542378),(1614,1896045683048497174),(1615,113259898847287),(1616,1666447868322136114),(1617,255045873673483131460744527882),(1618,111829918476942290041921591),(1619,12617969311018801094687),(1620,7600896314770914394139),(1621,120410416038027),(1622,202317723697256),(1623,136905573933257),(1624,1089970077414260850),(1625,1878064824006098994),(1626,51680268075046),(1627,837768498281513018),(1628,810742502202261534),(1629,8523413693231168536710),(1630,1094503917571063974),(1631,1094503917638443174),(1632,136353603281069),(1633,129207784399021),(1634,131955220938833),(1635,1117012564556595289),(1636,981886983817895994),(1637,132506923630768),(1638,12322906976431257542726),(1639,73450730012249808406995078),(1640,968389932053233811),(1641,100065222451254),(1642,113261912653878),(1643,136905507045564),(1644,7600878270131204579382),(1645,8486321992267675230262),(1646,134156257697949),(1647,59822521210098784730603259450071048264),(1648,13208386729564038815782),(1649,13577348635934797389872),(1650,1657391190910009447),(1651,8892141388778314014750),(1652,65289410570967669760229521),(1653,4908912642396202648349303235002568),(1654,1121528814205984944),(1655,1630362445917470779),(1656,10604380193),(1657,1914091969341636678),(1658,48384350765126),(1659,1062978719843827884),(1660,15772262588),(1661,75264487762135368276238540),(1662,65894353330339971014918343),(1663,1080977172481056822),(1664,130304208887976),(1665,134703866249397),(1666,716156463526002742),(1667,16309387477),(1668,1121528814205788361),(1669,9187568546825404866761),(1670,129207314800794),(1671,13208337187767973437495),(1672,69521204589668203077222534),(1673,9150666051479267508390),(1674,113260301500449),(1675,1094495119397306507),(1676,8892267487368991449233),(1677,20106885885987543574774875388645752863),(1678,136904768463029),(1679,1098980575740788892),(1680,1116991675178483832),(1681,1058472370632253579),(1682,13355924648408021327914),(1683,9150688575523980214422),(1684,128103306305670),(1685,13651113095330339184727),(1686,16174776493),(1687,124806650757288),(1688,98967590600871),(1689,1099011914909573335),(1690,1094495120471548039),(1691,120410080764061),(1692,136353603354803),(1693,1044962121572728967),(1694,16711819465),(1695,120410617364555),(1696,14698102867),(1697,8486430102296889712670),(1698,968361341193633816),(1699,810742502202212376),(1700,1053941280395296874),(1701,98967590625448),(1702,927840490828922958),(1703,1035941176207327271),(1704,981870484633411611),(1705,9187564043226314096808),(1706,16712098024),(1707,8486484121854260568154),(1708,1085484072456224913),(1709,963870386016215063),(1710,1053944579600334891),(1711,337596333789352310440575264820316082716704),(1712,711654509138894875),(1713,6862891406993494630427),(1714,7896044219949998620695),(1715,1035926881885814886),(1716,102265185763386),(1717,128653464830058),(1718,1630433370859986986),(1719,1053929183887450155),(1720,119857371807834),(1721,1117019163639873575),(1722,133051511095313),(1723,1085495067438088337),(1724,133605361377434),(1726,175929444237344),(1727,11437247068317056942099),(1728,136905305702613),(1729,968367938397724810),(1730,8855373998671816433804),(1731,1067467472507240593),(1732,12683968544),(1733,136351656935452),(1734,117658348552278),(1735,129207314800721),(1736,91284894117785883143143462),(1737,13208805619304965660710),(1738,91284746525816695933976616),(1739,1067482319538487503),(1740,7896048723000072126550),(1741,1085494517682217105),(1742,50180425894264476946820392258879422498),(1743,126454441230369),(1744,13356379571894843359291),(1745,1540348726613663766),(1746,133605361148051),(1747,1914089222441812010),(1748,129207314800787),(1749,1085484072322039943),(1750,8560329705972183736487),(1751,74962330121229603585056975),(1752,1085496717511090321),(1753,120410483581067),(1754,117570471193471488694116358),(1755,136905574195431),(1756,129206509478058),(1757,1085496716705767594),(1758,8966135553199758000274),(1759,1117010365533257760),(1760,432),(1761,4026925088),(1762,117570471175457090184601610),(1763,128656685744159),(1764,1085496718316142761),(1765,15052930516600733884422),(1766,2292159898610926742703633380810786),(1767,32438814507037),(1768,1558295504352665629),(1769,112443752355270242096021554),(1770,416),(1771,32989308665882),(1772,16712097980),(1773,423388398120861725),(1774,117661569302559),(1775,117570471193476436697694214),(1776,1121523315305513164),(1777,11437229051169768464411),(1778,14351864145615215804422),(1779,16616688732437931716369072554770653190),(1780,111234457600773039487164461),(1781,1823994135250722834),(1782,117658348077089),(1783,132507057684680),(1784,1121531013564604623),(1785,503637843795665278203456558679590902759458),(1786,61479228978963046655695382347459690530),(1787,4126065276321770656246495541122595498989338658),(1788,1360119526280503334),(1789,950361788171845811),(1790,16309199036),(1791,963221926042033300959302008866),(1792,132506923434160),(1793,247607957051759260403119677458),(1794,117657408553039),(1795,13208332681419566997559),(1796,1058470171944501387),(1797,1058470171944542394),(1798,129206173704365),(1799,1414189110893436978),(1800,8892294512816187121750),(1801,8892294512816186638415),(1802,14315123791400871985186),(1803,136903694819497),(1804,13651108587333000773682),(1805,16376496189),(1806,136903694844073),(1807,299614436646806670544692674594),(1808,1121528813870096557),(1809,131951999713392),(1810,7969898747490334834833),(1811,15838085152),(1812,132506923180064),(1813,8892294528756957757471),(1814,14942272563556993196059),(1815,16174653611),(1816,1094503917570941109),(1817,1085497268072161425),(1818,133054732320799),(1819,136353267253279),(1820,136349106503711),(1821,1121528812259319953),(1822,113260302106648),(1823,131955220676639),(1824,55314259912622685960691857),(1825,133054732681330),(1826,133050571571231),(1827,819734302857355287),(1829,1058470171474780360),(1830,262471398731836522570574807046),(1831,1085466478256726161),(1832,123616354679158742280585245),(1833,3468397761254389964825),(1834,15839437011),(1835,16617236431784211581225751566692401181),(1836,136351656837136),(1837,11807033199946923212832),(1838,131955221053552),(1839,238048294338592),(1840,927828394455941254),(1841,13466420430076284846086),(1842,15052993575241854238749),(1843,9150675064174335721653),(1844,28413151371728746969301023),(1845,13825605663),(1846,113262181204026),(1847,102264245534751),(1848,113262180384799),(1849,711649014735487009),(1850,206716307021912),(1851,14905514202091905048610),(1852,100066162319390),(1853,6899793937529910116385),(1854,8043744286519219970071),(1855,5792966772361025167496),(1856,7674768860558251925640),(1857,616559731427506179310556946568),(1858,12027736552154121953286),(1859,8633778846318163615771),(1860,423388397919535130),(1861,6936754982421794078865),(1862,8892262983769364078737),(1863,6863008500583537827867),(1864,7674750846159474008204),(1865,7563885732483294199953),(1866,779210707002671249),(1867,39216647955993635042601702099306913932),(1868,7859033637662647066764),(1869,6678442016945168629896),(1870,815239504021635225),(1871,8080601732130087682126),(1872,123616354679162591376637986),(1873,1117021362931564587),(1874,1085494517749383337),(1875,7969808679346547925142),(1876,74957828543621147253940248),(1877,128105185681579),(1878,1085481323140030609),(1879,1819553761971281954),(1880,7674566196924947456136),(1881,4243174508307478405146),(1882,193138594659056679163395129350),(1883,10470162465),(1884,6752197464743073595422),(1885,8634098644228005576842),(1886,1612345848116068401),(1887,64684505060910222651138134),(1888,136353267761230),(1889,1116992775227015336),(1890,103915124400186),(1891,7969952794534623781014),(1892,9187437903399454187670),(1893,1080962878159519856),(1894,111829881506892948957519927),(1895,539769061058762446553242501160),(1896,117570471157442691138142214),(1897,8744535901644524716168),(1898,122407096840672632358789126),(1899,2028466291749516082574179912728582),(1900,156546505898354161178027518096747805097990),(1901,16617256719144668917096959422794752018),(1902,931043344108455660063375917129),(1903,837755296490463263),(1904,13208386729564038815799),(1905,6937163509908092047330395982331991),(1906,126454441230415),(1907,708167596529302829294913052694),(1908,8966099522201434030248),(1909,1080992565912535083),(1910,10604445729),(1911,981883686357368922),(1912,510087517066062494028345368598),(1913,8855473044873370263623),(1914,508958440845598752),(1915,1116994972370542650),(1916,1094503917571096749),(1917,119860592590879),(1918,9187573047673702678696),(1919,126457662455839),(1920,2454453846526764071804398448689184),(1921,1085496717980680364),(1922,127007485648977),(1923,1085494518219399313),(1924,133605361377482),(1925,708167595791243879977809338390),(1926,1117012018358452376),(1927,1022435325195247754),(1928,1040450275608486038),(1929,1121529913046417559),(1930,927825093705998360),(1931,126457193234599),(1932,70730646787455325206708274),(1933,282270278225572919239466278930),(1934,17115838919443833611031624328637726730),(1935,708167594684214036332414230550),(1936,1040455771018895529),(1937,8670987639219748421766),(1938,7969952822571901829256),(1939,1080981568514555993),(1940,963872585039945786),(1941,8486466158036507517062),(1942,1094495120403980427),(1943,109412029908191688335450154),(1944,8486484144393913065499),(1945,3874280180672759201834),(1946,126457662914662),(1947,7674750844510206566540),(1948,481936841134981146),(1949,111230178262397112317435952),(1950,9150548929847785488473),(1951,1117024663345430617),(1952,1117012562409136157),(1953,9150679553479170785427),(1954,986407080079843475),(1955,126455045496966),(1956,166033839439910),(1957,102264782405665),(1958,12282167329),(1959,131953677172766),(1961,846807208674009653027745235014),(1964,8929260079447090102374),(1965,8080642294766793973914),(1966,153824247104983330154694460911908798259218),(1968,569518311391344343986097881110)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f454985051eb9 0x22d4440884515f2 0xd0440d80910256 0x29c05784b1096e) (w 0x22ac16988c71abe 0x38c347876b10e2 0x3aa257cc557067a 0x1a645828a9d021e)) (q (w 0x1a6643887ff064a 0x1a644db89091311 0xcf457c815b02a2 0x1a3c3b580a7015e) (w 0x4ac07188c705a6 0xd0440d45578aae 0x38e0718557034a 0x11dc1b0848b1a21))) (q (q (w 0x7240e5860a8aaf 0xdb4378866d0d1f 0x30a428980db01aa 0x16f42d3469988a2) (w 0x2a762288e18936f 0x202a57ccd1b1031 0x3cd434ccb630d32 0x344628983670832)) (q (w 0x344445d884115f1 0x1414283841d0682 0x297447e8ae31cea 0x1c7c01e802f097a) (w 0x1e6c3bd88ef124e 0x4fc3e34af9867a 0x3d417b865b0f9e 0x11da688c49901fe)))) (q (q (q (w 0x33bc25885bd1caa 0x1f1c403898d11e6 0x15626afc00b102a 0x111c1b38ba10c7a) (w 0x14dc47984b10966 0x1e6c3a6886b0f9e 0x38f429b8da09af7 0x105c1c84da18fba)) (q (w 0x11dc27b83610772 0x23cc25884b3088e 0x357c6bd813f1b42 0x34445b4834105ee) (w 0x1d7449387290016 0x38c47e841d0f32 0x31c07f8f609abf 0xc7c57284769af7))) (q (q (w 0x4fc479830b0962 0xbdc40987db15cb 0x8946bd8b690682 0x35ee0058869116e) (w 0x89440c8ae50fc1 0x23045b4834105ee 0x35ec6888d5f10de 0x197c33b800b01c6)) (q (w 0x3fe07f80ec95cb 0x1d343ca863f1d79 0x12dc25983670f36 0x204c14d8eda8c7f) (w 0x22b443488bb1ec2 0x18fc78c883510f2 0x12341a08657063e 0x131c07f88e308ee))))) (q (q (q (q (w 0x2be457284cb0986 0xcf400589270cea 0x2b965d28f028c7f 0x2b947ac4af98ffa) (w 0xd0455c8af90d32 0x141c20e8ae31cea 0x23bc3bd85050a12 0x1e6c52e88fd0e3e)) (q (w 0x12f42a1803d124e 0x155c4c44ae5805e 0x107455c8d110aaf 0x278257cc00b11fa) (w 0x3fc4718477091a 0x249c33a8af90996 0x18fc572800b01c6 0x1f1a31fc0e3067a))) (q (q (w 0xbdc3e74ae585ee 0x31c07a8ae51526 0x72454f882095cb 0x643c94af9838e) (w 0x12841cb84eb15f2 0x2052688c02f0946 0x357e41c887b1a36 0x19843bf8edd12d1)) (q (w 0x208463680db01aa 0x319a3bfce7510be 0x283454f831f09da 0x1dfc6af8c67844a) (w 0x23bc73a87990eba 0x297428385050f36 0x204a6afc341097a 0x357c43488b7157e)))) (q (q (q (w 0x34441a08dbd0516 0x297447e8e750a0e 0x12f438f88ef0cee 0xbc493879b0cbe) (w 0x15042fe803d0016 0x319e1458c669af7 0x39b26d0c83706c9 0x35aa70ccda10eee)) (q (w 0x3414082e118ce 0x17cc2fc85d3151e 0x38645978da1142e 0x297447e8ae5083a) (w 0x1e643ae854101c6 0x395648a8e189c93 0x202c754c7771b41 0x2414530841d027e))) (q (q (w 0xa04006490591f6 0x2c7c2fc8c790ba6 0x24546d08a170eee 0x1c244828525199a) (w 0x12dc2598367124e 0x368402b8f36920b 0x1fe43ee8d6b122a 0x39546e88b2f120a)) (q (w 0x3fc47184b3088e 0x1dbc72484b70996 0x249c33a87290682 0xcf431f8d7b0a82) (w 0x29bc4a34c7981c6 0x23f4477841d13c2 0x24540294a6f8f36 0x2c7c1c883d90b6e)))))) (q (q (q (q (q (w 0x3fc47184b308be 0x12dc25e84cb005e 0x171c4938a6f0cea 0xcf431f8c7901c6) (w 0x2e841cb829c8c7f 0x1c7c22885130c16 0xa763cd877b124e 0x1f3c07c89991c31)) (q (w 0x107414e82f7005e 0x14bc29985050a0e 0x219c33c873705a6 0x21ac29b809110be) (w 0x3954259429d90d2 0x29e477b80ed1332 0xd0414e84b70996 0x19d4071882310de))) (q (q (w 0x147440540ed924e 0x11445b18ee30d32 0x2b8c3318f351c86 0x2a3c170429d805e) (w 0x11846d08a170bf2 0x105c2ab89890162 0x2da41f1829d15ca 0x1414283841d0682)) (q (w 0x38c29785331cea 0x1c7c33c87890e6e 0x1e6c3bd89270e52 0x194a14ec33d0c7e) (w 0x12343c387350f4a 0x1d745b4836508c2 0x29409246998f32 0x2f7c1d484771c7a)))) (q (q (q (w 0x33423d2c4b306c2 0x1e9434c872d16d2 0xbc07f88e30682 0xa7425b84bd0996) (w 0x38c493867501da 0x1dfa076c33d0c7e 0xbc63684a10a3a 0xaac30d844708da)) (q (w 0x1504434882310d6 0x319c6de429d8bfa 0x209c68d46998f0e 0x2c1c1a7836f1016) (w 0xd9c1ae84190eaa 0x187424f8395069e 0x280c30a84471b42 0xd0434c82ab0c36))) (q (q (w 0x150407185db005e 0x39d43cc875d0bfa 0x141c14e8533083a 0x1ca439b852f0a0a) (w 0x19e43c489270e3e 0xa7619e863f01da 0x1ddc529846d1cc1 0xd043b78ae51b42)) (q (w 0x38c299841d053a 0x1cdc07685410c7e 0x3aa214ec33d0cf2 0x2fb43b78e61138a) (w 0x132c1a0802f01fe 0x19d414e84b7097a 0x150431f80e3124e 0x274a076c0ed067a))))) (q (q (q (q (w 0x1a66781829d9c5e 0x38c076833d0a86 0x1e9625e8a6e8eff 0x2b8e0e981cf13a5) (w 0xcf407187a5005d 0x10d42cd47a581da 0x262447984d50b92 0x11b45f680f91e86)) (q (w 0x3b43bf8ae30f4a 0x3682076c63f01c6 0x198a31fc363086a 0xdbc442477f8772) (w 0x15cc49885590822 0xee42de88a30be6 0x89429b85ed0b4a 0x22943a6875d083a))) (q (q (w 0x29bc3cd879911fa 0x12f445488651146 0xcf407680e3005e 0x23f420e8b168f4b) (w 0x1d7411285a50b7a 0x1a6445285370f32 0x228c071854310ca 0x10141e24ae59152)) (q (w 0x3fc4b485570df6 0x2b9426584c3098e 0x249c33a8831007a 0x1d742d485a507da) (w 0x229411285370f32 0x228445188a90d32 0x2194071854310ee 0x27d4693865295cb)))) (q (q (q (w 0x16942de8ae501f2 0x1a6445282250a6e 0x228c07187990eba 0x1e94454854310ca) (w 0x3cca3d2c33d01da 0x16f43208cef068a 0xc7c32b86590c3a 0x1d7433c8789097a)) (q (w 0x310a572c2250f32 0xc2c17882f504d2 0x8945728795141a 0x197c33b8a6f114a) (w 0x12f42fe88651142 0x2c5e45182d3005e 0x368440787771df5 0xbdc3eb80f50682))) (q (q (w 0x107453785411652 0xdec77d4bdf91fa 0x24541a08da1101e 0x3fc47184b308be) (w 0x19d45ef84b70996 0x2f7e0718b17124e 0x3b619e80ed0f4a 0x310e4e9824d1e05)) (q (w 0x1f6c3f082890fb9 0x31c07a848098cf 0x7fe4cd81fe8903 0x2c463cc2c90565) (w 0x319c24081ff05c2 0x107427e844705ee 0x249c38f80ed11fa 0x1e643ae879b0ef6))))))) (q (q (q (q (q (q (w 0xcf407185430d32 0x4941678d268903 0x99c1a6831f0cae 0x285c25989950752) (w 0x2da4633836501ea 0x132c01784fd08ba 0x1d7424084b7097a 0x1e6c3cc86dd0ef6)) (q (w 0x150c07186990cf2 0x1062240c0ed067a 0xea40924995938a 0x165450a4c67874a) (w 0x174c18f800d0f2a 0xb8429e86530cae 0x12840638d1703fe 0x11a4493871f005e))) (q (q (w 0x2cbc27e8447067a 0x74417045958a82 0x10740638595039a 0x1c7c47e84a114de) (w 0x11a40178927097a 0xcf427e844708de 0x3b607180ed0902 0xba240c9c50821)) (q (w 0x12f426588e301fe 0x29be0ff82e08b2b 0x2b4668c8fd083a 0x2b45374d17814e) (w 0x8945728c3294df 0x2b963c388230e5a 0xcec3778eaf0f29 0xd3c1cb85d3063e)))) (q (q (q (w 0x11ec24f86530cae 0x13ec5af844713fe 0xbc572805102aa 0x249c38f812b15f2) (w 0x39d452e88fd07de 0x38c07686790f12 0x29ba57cc33d0f4a 0x345c57c4a6f814e)) (q (w 0xe4a57cc0e301da 0x196c1704c6798ce 0xd040e881cd05ee 0x345e24c812b145e) (w 0xb8268dc2f70cb5 0x99c3ca831f1a72 0x1e5650b81ff0bf2 0xd9424c812b1a36))) (q (q (w 0xd0468b8a6908ba 0x23f420e8a6f16d2 0x38c3d28af901da 0x24543ca836494df) (w 0x12c4259845d16d2 0x132c01783410cb6 0x4ac53784b7097a 0x1e9419e80e301da)) (q (w 0x38c2a1833d0d32 0x21a479c88b68cb7 0xf41458d111abe 0x15042fe8ae51b7a) (w 0x23f4291812b1d12 0x23bc73a8b1714ba 0x1e5601784bd0f36 0x1e9605680af0c35))))) (q (q (q (q (w 0x3b407185410f2a 0x5b23cac33d0cb6 0x2f7c59483411c92 0x1e5432d80ed067a) (w 0x2d146b54a6f8a82 0x36844828e3d0752 0x2cbc48a8a2f1caa 0xd040b3816d0092)) (q (w 0x3fc223845f0966 0x38c32f891b0b2a 0x2f7c3ca854101da 0x132c25b833d0cb6) (w 0x196c07687a514de 0x330468f40ff8a82 0x128406382e10a7a 0x1440aa84fb088e))) (q (q (w 0x148c20e81ff15ca 0x12f4095879b11fa 0xcf40178541165e 0x38c076865b01fe) (w 0x74402884fa83ff 0x1e940ff84691326 0x3b432d854101fe 0x7fe2e385b681ff)) (q (w 0x3b45718051009e 0x38a07fc0ff01c6 0x29c19e88e319a2 0x3b407f80ad015e) (w 0x6d40d987a281db 0x21c1d4839281ff 0x202a265c43d0832 0x203c40988190f3e)))) (q (q (q (w 0x15c265853d834a 0xd040cc8cf116c2 0xbc25e80ed01c6 0x132e07688ff067a) (w 0x10641c983a51931 0x2dc25e853d087a 0x33c45b08ded01ce 0x38c26583411dda)) (q (w 0x166a265c0ed0332 0xefc4058777087a 0x33bc11285bd0b52 0x203c4c68815100e) (w 0x1a640d287990eba 0x367c26580f5067a 0x38c1a08eed19e2 0x39ea265c54301da))) (q (q (w 0x202a29ecb6102a6 0xd9c1b781a517fe 0x3bb43cd85231ea6 0x3c722cac4bd19e2) (w 0x5041a483230642 0x8941458a9f141a 0x203c2a088151b7a 0x18bc56e465b9012)) (q (w 0xdbc673849f054a 0x348c5d4880b133a 0x201c32d85c717c2 0x12f42ca8e75034a) (w 0x3bb46788199005e 0x1e6c29186790f12 0x2ae2152c03d1b3e 0x10f47544595887a)))))) (q (q (q (q (q (w 0x103430e85508cb7 0x16f429385290ca6 0xefc5d68a610b52 0x196c4c4880b088e) (w 0x19e43c48815044a 0x1e7438387990eba 0x285c4a3440d901e 0x250c6ac45519b42)) (q (w 0x201c24b840d0aa2 0x39cc15280f5034a 0x2d846788eed01c6 0x154607683411b3e) (w 0xc1dc814309ed 0x202c343843d0822 0x203c400880701c2 0xd9c1ba836f034a))) (q (q (w 0x12f424f84a1069e 0x2cc223846d005e 0x24415580e7016e 0x1e6429189750aa2) (w 0x367c087833d0f36 0xd047768cf116c2 0x132c07680e305a6 0x125c0ff840c8aa3)) (q (w 0xa9407a81a5100e 0x38c7398093009e 0x367c5b08cf11dda 0x47a049c0ed0a7a) (w 0x29c05082e11e8e 0xd047768093015a 0x3b40cc84cb0aa2 0x2860d787428127)))) (q (q (q (w 0x202c21e83d70821 0x20520ffc36706de 0x1d7440c86990512 0x6943cd87990ef6) (w 0x367c0718543067a 0xa2607680930682 0x12f40d281ff1551 0x13f42238469005e)) (q (w 0x2d720ffcd9f19e2 0x39cc23782ab01ce 0x38c144833d03fe 0x24c1a08b611dda) (w 0x54473941ff81da 0xd045b081ff02aa 0xd92049c0ed0126 0x115476c40ed8916))) (q (q (w 0x3a8c1dc8a0483ff 0x1a6421e84171186 0x1a403d87c31122 0x38c3cc875d067a) (w 0x150c45e83411036 0x36ca144c0931192 0xa2c3f442a5887a 0x230c1dc8abf09ee)) (q (w 0x10f42ca84170a82 0x1a403d87c31122 0x19dc19e8871027e 0x38c493865f0e52) (w 0x22ac14483411036 0x38da144c0930ed6 0xd0440d82891956 0xf8a144c0930ed6))))) (q (q (q (q (w 0x2fac21e84170c7e 0x1f0c4488699081b 0x38c19e806900f6 0xa2400583411036) (w 0x17b2265c0930a86 0x22f44618ea30efe 0x11ac27e45519192 0x2c3d385510b2b)) (q (w 0x206c19e8e370a86 0x132c04982890682 0x10f42338da08997 0x3b6c3e180b3072a) (w 0x1f8c3ff8069016e 0x394c2848505018e 0x211444f8b931526 0x2440d288b51102))) (q (q (w 0x36822a8c8ab027e 0x2cc5298493138a 0x154423680f917da 0xcf443882ab01c6) (w 0xd0440d82890996 0xd0440d8e370126 0xf5471b45518126 0x11bc30d85030a82)) (q (w 0x206c26582ab0aa2 0xa2614480930682 0x2302265cbaf1a3d 0x383411a4551844a) (w 0x28aa32dc5f70b6e 0x197e0038c8f08ee 0x184664b861105c1 0x186a3a1c62d11cd)))) (q (q (q (w 0x13ea3bbc2ab08da 0x56c604479587a2 0xd8c1fc8b5e8f33 0x1fa607c898e8f47) (w 0x304c3af81d3192d 0x1e5453448e3870e 0x239e60885448f2b 0x7f247fc0c714f9)) (q (w 0x15bc1db899b0042 0xcfc64549058b12 0x105c00283e2931b 0x7340ec8d12931f) (w 0x29860af8b3c940b 0x2e22537c38916e1 0x57439f4aa98b0e 0xf8c20d415982b2))) (q (q (w 0x2b761d184ae82bb 0x1fb2572c0a50185 0x1f720d3c7cf034e 0x6d43d94af9844a) (w 0x2cf60da87bc962f 0x203a5a2c0971281 0x69440a4b71834a 0x2f7e0cd87f29727)) (q (w 0x29725f5c1b30fb9 0x6d472c4a5d80ca 0x30463158ab69813 0x304e140827f1ddd) (w 0x65a64cc0651e71 0x19447d4cc1836e 0x3346174885091f7 0x34464428427114d)))))))) (q (q (q (q (q (q (q (w 0x19e268bc383125d 0x3344455467980ca 0x346e0d787f299a3 0x347e05b80e90241) (w 0x34e64058427102d 0x29c26acc2f10cd1 0x3bc0b84d5f80ae 0x37b61a585ea9af7)) (q (w 0x1eb2706c6731959 0x32da70cc7bb03de 0x2122717c27f0502 0x69438e4e3d85d2) (w 0x392603d8ec09c87 0x21c264fcc9f1099 0x7bc42c4e5585d2 0x38f44384e619172))) (q (q (w 0x39ee17488c69c7b 0x2012754c1a51035 0x19452f4eaf834a 0x3af62e3865894bf) (w 0x3bf276cc5931aa9 0x164c2f94edb9a5e 0x63e032818e9dbb 0x14ca24fc065093d)) (q (w 0x194297453380ca 0x13d603284f48a5f 0x13c2279c06509e5 0x19429844f180ca) (w 0x14b6032852c8a63 0x1292251c0650945 0x19425044a580ca 0x13de03284f68943)))) (q (q (q (w 0x291249dc0651275 0x1945234a4580ca 0x1e6e032879a948f 0x1e72493c065124d) (w 0x19459a479d80ca 0x2a7e0328a9e966b 0x2a5a59cc0651671 0x1945994a9780ca)) (q (w 0x2f760328bdc9667 0x30da47ec06511f9 0x1941394c3780ca 0x2e860328ba084e7) (w 0x283247cc06511f1 0x1946ed4a0d80ca 0x17b603285ec9bb7 0x39a265ac0651969))) (q (q (w 0x1947444e6980ca 0x30ce0328c329d13 0x394a582c0651609 0x1944ea4e5380ca) (w 0x3ace0328eb293ab 0x3c7a771c0651e01 0x1947854eef80ca 0x3bc60328ef09dfb)) (q (w 0x30126d1c0651b45 0x1940494c0580ca 0x38e03280e28127 0x1dc277ac0651de9) (w 0x194549477180ca 0x68e03281a29527 0xa225f3c06517cd 0x2a64329406580ca))))) (q (q (q (q (w 0x2a6638f84a28513 0x358a349c6930949 0x5f26b1c18f11d2 0x2d9427b4f0180ae) (w 0x131426486f096cb 0x3c6619e886e9e17 0x6fa78ec34110b5 0x216a0dfc08900ba)) (q (w 0xf5c39a4f1f867a 0x17a2799c417134e 0x1cdc3b6853107ea 0x40461e4f358856) (w 0xb8419e84c0987b 0x141c29844c18c92 0x285c2cc4f37883e 0x3d0e064866c9e73))) (q (q (w 0x3d1e002800b0209 0xd9408d84010309 0x274374411b89be 0x80c1324f5188fe) (w 0x3c661918f189ea7 0x32c27aac46b14f9 0x6fc0464f578ba6 0x7dc2c58b4c837f)) (q (w 0x2ade3188ab6969b 0x3d6656b825714e5 0x23327aec27f1961 0x82c5464f5f844a) (w 0x3d867a98d9c951b 0x193426082111e71 0x1ff2108c4d70962 0x20640cc81af1856)))) (q (q (q (w 0x19e439b4f63834a 0x21a7b3c52d1ecb 0x2fc0ba8f6992aa 0x286c32c4f6b823e) (w 0x47c0ba8177010e 0x231413886790eda 0x52c39a802d1ed6 0x6d43e08f63032e)) (q (w 0x6cc3f081af0ffa 0x286e0cc81a51032 0x2324326811902f9 0x109c2f5857305d2) (w 0x19e43b688d3111e 0x6d43e080570332 0x39407587350296 0x69440c81b30fc2))) (q (q (w 0x231413881af0ffa 0x3d8e1ed89c291a7 0x3da608b80bf1ed1 0x5f27b5c2e91191) (w 0x15c0a588d31ed2 0x286c07280eb0e6a 0x1ff43e0834110b6 0x6bc0da88190fc2)) (q (w 0x234e0cc81a50366 0x61250dc4bd1ecd 0x47404340818102 0x52c0be411d830a) (w 0x136c0614f6780ae 0x3c727b4c2cf0c6e 0x3c7626b87e105ce 0x124432b88d31b11)))))) (q (q (q (q (q (w 0xe7c3114d8984e2 0xbc433787850de2 0x1e241f7826904d6 0x19e447e8a5d1b86) (w 0x210443f88b311a6 0x195c18f847b096e 0x9742d34f6d8922 0x127c59c855d09d2)) (q (w 0x1c4c3778397073e 0xbbc45d8c471896 0x10741f7826714e6 0x370c3a787610e3e) (w 0x1e7449388fd14ba 0x136444e87e10366 0xc7c7b688c91706 0x230432986570b7a))) (q (q (w 0x22cc6c488c513c2 0xd8c25b884110fe 0x116a12ec49108f6 0x116e25184a50972) (w 0x163c5c28c2f06c9 0x362612e8364985f 0x196418f88d313a9 0xeac1d284129edb)) (q (w 0x172c7b644139b12 0x10d45ac4d898826 0x23127b6c5c715ae 0x2d7a6c4cf6d1b12) (w 0x3db65e084fb1292 0x29461d583a514a1 0x4d4297895709e9 0xcdc43787fd0a12)))) (q (q (q (w 0x16ac6178cb1173e 0x124451f86570b9a 0x104c1dc8b7d06ca 0x3db2209c8d3096e) (w 0xf2c6c4495787aa 0x104e4ab88a90826 0x1c6638c897509e1 0x255e7898bb51205)) (q (w 0x144a52fc45114bd 0x10744674c2f8e3e 0x3c4e22884f69b13 0x230a7b6c5ef1035) (w 0x1c9c27b4f6f8a6e 0x398e73185c48e4f 0x1527b8c29710d9 0x383c743405380a6))) (q (q (w 0x263c4b54e87914a 0x398a4c7c4191706 0xc2a731c2290442 0x146a7b9c2490482) (w 0xa5c16d4f7580ee 0x3de61a088589eef 0x19127bdc33f005d 0x33ac2384f7d920e)) (q (w 0x33ae09887fe88e3 0x2e8a7bfc5871565 0x10542d14ba38ba6 0x37543a6875d0ab2) (w 0x25c465885370f36 0x34bc4128d491ace 0x15cc2de85d30b8e 0x2f6220ac64d0b26))))) (q (q (q (q (w 0x14dc2b9879b0e9a 0x34bc41289711962 0x352c6b389d30f0e 0x34bc007800d0012) (w 0x19625ecc64d0b26 0x105620a8bd918ea 0x10525ecc45109e5 0x114425244158d86)) (q (w 0x3e063cc83649a97 0x219220acb8f0829 0xa226b1ceef1ac6 0x2b42144c4151be2) (w 0x32d2568c5b107ee 0xfb4585826b03d6 0x1d741128cef0b52 0x1dec30382911baa))) (q (q (w 0x14dc41388610f36 0xa74445833d111e 0x353411d88890bb6 0x150c30e8ba70d86) (w 0xa245c786490c4e 0x353c518855a9ddf 0x2e3c3cd874d1112 0x223c29b82891dde)) (q (w 0x2e3c14488891206 0x3e0c4f0888a9f07 0x2c5c6e14f858512 0x3b74665895504ce) (w 0xc7c1268d4d0b26 0x3e1431986310cb2 0x3e0c44585c713a6 0x240c2a14b178512)))) (q (q (q (w 0x63a58bcb8f162e 0x3e0e0cd806f1b8a 0x2ace55983a30ad1 0x15627c2c9a10f39) (w 0x268449c4f8786da 0x1c7c25249398f3a 0x32ce6598dd49f13 0x3e2e0e381cb0b51)) (q (w 0x36327c6c43d0bed 0xcfc4064f8f867e 0x1e727c8c1a5005e 0x3c408f4a37946e) (w 0x31c54b4f938062 0x4ac7bd880d1f22 0x3e5e7bd8d8c9f2b 0x3e5c04383ab1845))) (q (q (w 0x49c05f81750cb2 0x36640188f95023e 0x20b2018c02f0626 0xeae05e81751da6) (w 0x95c2eb88d7011d 0x23e05e8175105a 0x47c08d84db12c5 0x258a047c491011e)) (q (w 0x23c32b411b9716 0xc41898d99005a 0xeac094408f805e 0x36640168031011e) (w 0x2d440174031805e 0xb9433440318062 0xcc475f408f9b8a 0xeae05b817c8627))))))) (q (q (q (q (q (q (w 0x1ec4b18e831105 0x235e4068035037a 0x235c6ccc64d12c5 0x15cc6cc48d7842a) (w 0x1cec4d082710bd6 0x17c08d841d0f16 0x6f446b808d010a 0x23208dc80d006a)) (q (w 0x46c44d8e111c56 0x203401a81e1037a 0xd40de81288237 0x377246bc11b096e) (w 0x235c05f880d122e 0xd9401383b69b33 0x15c02f812703b2 0x36640468087042a))) (q (q (w 0x12dc46b80bf016e 0x3dec01a81bd0236 0x46c1898e8a8237 0x235e0de80311916) (w 0xc4c46b8be91059 0x6f40188c8b0236 0x7840f182848063 0xc4e3b0879c8237)) (q (w 0x2a5c1948327011d 0x2e2c481408f93aa 0x1fc4098808e864f 0x225417387d50062) (w 0x213c7c888751056 0x20340378d8d11af 0x123c5ed4be9931a 0x2e2c46d891709f6)))) (q (q (q (w 0x23b41ea8bbd139a 0x23c09689b09b33 0x22546cc8899196a 0x153c7c888751056) (w 0x7bc17387d504e2 0x1fc44b182e505c6 0x213c17387d50062 0x220c03a806f1b1a)) (q (w 0x224c4c6880d00f6 0xf2463b403197d2 0x23e48b84170832 0x20323f8c62d1505) (w 0x1922415c98d11ae 0x18c457a88d79782 0x23c4b0836306c2 0x1bc441882b1126))) (q (q (w 0x225c2ed884f00f6 0x36344c6880d0062 0x3e3c6454031931a 0x224e21d8a229057) (w 0x2bc24b0c4270a65 0xb542c2498d8412 0x2bc638489269447 0x7846e48e111b19)) (q (w 0x15125f4c0311136 0xcbc32c4b9d973a 0x15142e38b9d105a 0x322c2a1833f17d2) (w 0x2e76018889b0a8a 0x1954416863312c5 0x2fa6018889b0b8e 0x2fa263bcebd0a89))))) (q (q (q (q (w 0x2fa6645882d065e 0x258a6c6c41d11f9 0xc444d8955179e 0x10747c888fd096e) (w 0x20aa6ccc8831c0a 0xc444d8d99087a 0x8bc10a8be89057 0x322c4e98e01128e)) (q (w 0x20ac5ce80311136 0x227c5cf8e12845f 0x258a5cec89b05d2 0x17e42b98ee112fe) (w 0x226c4278c8b173a 0x2264415889d0062 0x220c117879d0e9e 0x10545c587d4845f))) (q (q (w 0x1744174889f05ce 0x226c2f9822f109e 0x258a20ac82b0062 0xc444d84150b0e) (w 0x22663a6879a9107 0x8bc3ce874f1b25 0x213c0f784150ae6 0x8be4158883112e)) (q (w 0x258a20ac3bf146d 0x8bc018889b1db2 0x174c66b89629057 0x8bc018889b0666) (w 0xc6c27e40319916 0x2d4c27f460f8c1e 0x189c4b1484f863a 0x20b2117c657045e)))) (q (q (q (w 0xc4645832f1056 0xefc27b4031845e 0x11f402186e8845f 0x3a2461b8ac30132) (w 0x2a5c49380150e52 0x23ec52e839d025e 0x5411089ae88fb 0x1b3c54b830b0082)) (q (w 0x12ec37846e99baa 0x2a64493482b8972 0x3562441c36f105b 0x9e61a6827504f2) (w 0x3b2a44fc793093d 0x1c624b1c32f0666 0x16a238cc51308a2 0x39f440743138626))) (q (q (w 0xa124bfc5130946 0x21b24d7c1db03b2 0x216a51bc8a7027e 0x2a8c6e04a999ed6) (w 0x77c2e9899c9547 0x2d4e14b8a9e933b 0x21ea5cecb59162d 0x2fa61a883550b46)) (q (w 0x2d96474813f16c9 0x22c69481bb0685 0x32d261bcd770112 0x216c0f78c3704ce) (w 0x2d9612e8b64986f 0x37546e089751236 0xd9461b83411032 0xa941e6804d1152)))))) (q (q (q (q (q (w 0xe2420b83b911a6 0xe1c45d886f06f6 0xc8c3c64c378832 0x7c40f5806f057a) (w 0x15cc133855d1b86 0x169c2de85f30bee 0x1e6c3a682250626 0x22a45b283649917)) (q (w 0x322c46087a716fe 0x37044ba875d1236 0x234c1a088191baa 0xdec1b384170772) (w 0xe1c45d886f0a86 0x10641c487350122 0x32c45cc88c88f4f 0x17e4140827f05d2))) (q (q (w 0x1e6c3a6855d0ae6 0xd9c3d3885b03de 0x1e9e20c83871176 0x1e9c55c8551186d) (w 0x287c464455190de 0xfe43da83650f4f 0x268418f86590b7a 0x23143dac79d13aa)) (q (w 0x234c20b837b0aa2 0x154620c83871176 0xdec20b88d30f69 0x2d9620c83871176) (w 0xe9432680e31531 0x234c3da83a7184e 0x22ec2ed8419082e 0xd04174885a8f6b)))) (q (q (q (w 0x2b5c5c28dee9533 0x30de20989c50a8a 0x161c2a28f1d1711 0x2a64464825d186e) (w 0x30dc6c68946986f 0x2a6446488d30b0e 0xcfc34c4c37896e 0x99c61889be9917)) (q (w 0x89447e8cb5083a 0x22ec0f78c8b1182 0x12dc12e8c370a86 0x21bc1a0885b11a6) (w 0x97654c88c9067e 0x1e44d683451419 0x32d4134826b00e6 0x22cc43f88c1044a))) (q (q (w 0x22ec34c81ef10de 0xd0442d833f0a86 0x2a64464825d162e 0x2a64464825d171e) (w 0x19ce3398b3a84bb 0x9c42de8f850bd1 0x160a4dfc25d118a 0x1bbc2e1875703aa)) (q (w 0x14641fa83a10906 0x254c2f485eb0a66 0x35f437086e31342 0x109c4df8659063e) (w 0x9c454c88b310fe 0x167c469825d118a 0x9342d941d58a9e 0x287c6f046e18cb2))))) (q (q (q (q (w 0x275418f8cf9137f 0x23240ea888f0826 0x234c12e88c51532 0x32c412d865883ab) (w 0x6dc2c7812b0302 0x2b9c3f0856b061a 0x19dc17381e705aa 0x370465a87fd063e)) (q (w 0x23041128dcf13aa 0xd0442d81d50a8a 0x23141388a991192 0xcfc43788d304ba) (w 0x23041128cb483ab 0x385c658425b90de 0x1f843198b8b06ca 0x195c67c8a1f174a))) (q (q (w 0x275418f898705ce 0x96c4698a991192 0x216c0ea88bb03de 0x97446282710682) (w 0x10743da41d5867e 0x23c5eb88c084bb 0x195c7b087c1044a 0xc7c191832100d2)) (q (w 0xb4c6e08dc30d76 0x234c42088b30686 0x153c43781d51032 0x19642de8aa68827) (w 0x19e46e1876d063e 0x17a23dac8d3111e 0xc7c32c85bd04ba 0x104c33c8dc30eda)))) (q (q (q (w 0x2d9212ec7b511a6 0x19642de85e9083a 0x19e46e1876d063e 0x380a209c7b511a6) (w 0x3542de85e70416 0xc8c190889d0cb2 0x370c209876d063e 0x9744548a930cf2)) (q (w 0x234c42088b310fe 0x9c443781d51032 0x3541908f1a84bb 0x8945498c33153e) (w 0x15842cd4413827e 0x251c58f8b9d0d32 0x104c46085c711da 0x21fc2a88419113a))) (q (q (w 0xb4c21e84051082 0x21bc12e88c50686 0x104e46981d51032 0xa0413f89f51961) (w 0xee42d385bd1f1a 0x8946ea875d082e 0x104c4548db11182 0x974462886f087a)) (q (w 0xc24190866884bb 0x3852209c18d1b8a 0x26b42098a971b6a 0x35d2209cdc10cee) (w 0x97612e87c103aa 0xb9403880770825 0x19e436e834d0646 0x206412e8e348aa3))))))))) (q (q (q (q (q (q (q (q (w 0x2f5c4f0425d83aa 0xf5470447b5938a 0x261e1fb8b428f83 0x206254cc0cd1525) (w 0x19cc6be41d583aa 0x206601981248ce7 0x17aa553c1bd19d1 0xd7c68b4b4384e2)) (q (w 0x2546078895096cb 0x5ea61bc2671b91 0x20c0404c8b829e 0x18c4516864c8103) (w 0x350425040838c8e 0x20aa516c79b0a46 0xdbc6a54cb18cda 0x224127823899d3))) (q (q (w 0x93e0d98f148473 0x223268bc48d08ed 0x345c3244d4184e2 0x54c7804d4b981e) (w 0x35660cc8b6119e2 0x35d60cc808519e1 0x2a32473c8e7192d 0xd8c0ae4d93873e)) (q (w 0x18ae3158db69b33 0x137a6d8c23b196d 0x36dc5c78491133e 0x37860028f2a9bbb) (w 0x5f2489c9130835 0x244c1b24def8256 0x381678b84189c07 0x12d2704c447093d)))) (q (q (q (w 0x38461c3846d01f2 0x14ba709c9170831 0x12f42994e15897a 0x38ae22e84fc9c2f) (w 0x1a92704c36f1c11 0x2e0c1444e7d8202 0x18b423186169d07 0x3ae60788eb89d17)) (q (w 0x1fa275fc6270c25 0xa045a647e9800e 0x3b4e2498f68969b 0x1e5276cc1b91ecd) (w 0x61c77347959306 0x26362a4898c9dcf 0x1962729c1a11ca5 0xd4c7a84f158ba2))) (q (q (w 0x25fe24c897e9e2f 0x29f20ffc35303fd 0x71c73146118c22 0x3c6e1208f5e9cc7) (w 0x24a5f3c1af17cd 0x3d410840938c72 0x3c761b384a48423 0x34ba795c58f0a81)) (q (w 0x26327a8c333065e 0x3d4432b498d84d2 0x3d9e505881e9ebf 0x30727b4c5490ab5) (w 0x26a27b5cb6f071a 0x2eec3af4f7b922e 0x31fc64b8387000a 0x236c61184169777))))) (q (q (q (q (w 0x13dc095818091b7 0xf761fb83dc9847 0x2b442fb8eab0be5 0x612568cbc50b92) (w 0x59e0b681670092 0x3aae3e782f710e1 0x202c442813f10c1 0x8be09f822e9f1f)) (q (w 0x3e5623682ad0c35 0x3e5e16d82b70541 0x376455d82591049 0x6045b04f9992e2) (w 0x39ec42c4f9b8332 0x11f6284847c9f3b 0x206a577cad115dd 0x231a176c80505da))) (q (q (w 0x96455d4f9f9dea 0x3a473f4fa19bb2 0x3e964798d1e9f47 0x3192059c0e90165) (w 0x59c0bf4fa78c5e 0x3ea61b7849e82cf 0x3eae5ee86a30ea5 0x16ee2d88d010b75)) (q (w 0x1c62680c34119e1 0x105c20c83b906ce 0x3eb621084a08e33 0x204a779cef31119) (w 0x16da7d7c85501ba 0x3443ed4b4b9696 0x3ec67d484a110aa 0x21b27d9c4d70961)))) (q (q (q (w 0x172476e4fb5884e 0x29c0e9861a8b93 0xf6c25884fd0e96 0x3b7678484691542) (w 0x3ede01681bb0241 0x3ee605780ad1299 0x18bc16480ed0c2d 0x34bc501836481db)) (q (w 0x3eba076c0ed104a 0x128424f8ca719b2 0x370a66cc49f1a86 0xbdc40d4fbb9442) (w 0xe7405a4fbd8f8e 0x3efe78a8364816b 0x12dc25e8d35005d 0x322e05b8c8a9f83))) (q (q (w 0x11b470885410c35 0x15942604fc38556 0x130607a84b30962 0x215a2b2c95913ed) (w 0x35843f649599366 0x35466a888650262 0x1fba507c5d3141d 0x8946194d61864a)) (q (w 0x27dc4ef8ca49f8b 0x21424efc7790d9e 0x66c3fd4ca59d1e 0x9c42f4419b902e) (w 0x95404382869d1f 0x3e7e7cf889084ab 0x3f1e09a83251865 0x333a7e4c1b50f85)))))) (q (q (q (q (q (w 0x37e43344ccf800e 0x37e617182e5188e 0x156a6bfc0d71afd 0x1b827e5c20b0406) (w 0x18a446b46e18b9a 0x134425848d7938a 0x1d7c5a74fcd88be 0x1d7e29f83810762)) (q (w 0x266c697862f0cad 0x162458a8a0f0ade 0x28a478a83650702 0x283e5a08ad09337) (w 0x1f12568c2d51969 0x14dc43447c5835e 0x336c42b4f1590d6 0x3f3e25e88fc99b7))) (q (q (w 0x2d627e8c225123d 0x29441b24fd396d2 0x8346a94a519782 0x28425e0c6d519da) (w 0x2d246194fd58772 0x6bc5224b499bae 0x315c1d883649faf 0x3f6607581968763)) (q (w 0x15c06182cb0301 0x4fc27b40c38016 0x17aa7edc4510597 0x32441e24f859f0a) (w 0x32462a583ed0492 0x2a4654b806f1521 0x8e27eec48b0241 0x34ac44a42398496)))) (q (q (q (w 0x15342a388a11166 0x225625e849e8497 0x225e44b8e171179 0x3aa413887711b3d) (w 0x3f7e0d288169a57 0xff45fa4d2b9a56 0xacc19386270ca6 0x2f325fac0070592)) (q (w 0x2fd41704fe18796 0xd925fac0f1067a 0x49469e8649092a 0x3c470289131716) (w 0x8401481f503f6 0x33c636402197ea 0x107420c83670946 0xbc3e78f2911fa))) (q (q (w 0xcf4493871f0042 0x1f1c54886f0824b 0x3cd43ec87c90fa2 0x12e425d8f27097e) (w 0x31e41704a918cf2 0x107420c8dd90052 0x20aa5fac00711fa 0x1f243e887c7188a)) (q (w 0x12fc5488f350fb2 0x2fd2548c6791e4e 0x2a4447e841d136a 0xbc009831f068a) (w 0x2a461a08021067a 0x9a41778de714b1 0x22c441e881704d6 0x27546e187df10fa))))) (q (q (q (q (w 0x4c09283411522 0x249c33a8021005e 0x161c6064125867a 0x15cc7828c0494b3) (w 0x185a548c271181a 0x244c1b284630c52 0x30342c6838b05ba 0x205c5c687de85bb)) (q (w 0x13f40958a91171b 0x192425b84d91dda 0x10741b284630c52 0x1a344d38913005e) (w 0xe2c60683410b1a 0xb7616e8a59067a 0xe2c16e89cd0a89 0x184432f42dd956a))) (q (q (w 0x2ad40fd80051e1e 0x3c9c51b8b8c8c23 0x3e12548c02f102e 0x3bb45488b8d84e2) (w 0x30342b9841d0042 0xb74308833d0682 0x36aa16ec9a714b2 0x164c0044611926e)) (q (w 0x122c0b28647066e 0x287c144863118ea 0xd04308833d000e 0xd8c5ce898e8b27) (w 0x10141448b7d09be 0x39f416e80210b26 0x101425b8eee85bb 0x10740108f4d11fa)))) (q (q (q (w 0x39f409242dd85ba 0x847a6412585ba 0x261c6434021824a 0xb41c4892f122e) (w 0x4960788c8f0332 0x21c48b80bf0101 0x2065db805d04a6 0x2fc16ec37f09b9)) (q (w 0x7d47c98ba90056 0x2d8474d80810012 0x340401681250682 0x20607880210332) (w 0xeda092c48f1fb9 0x3012019c37f0066 0x40451543b784e2 0x2060408f4c8b27))) (q (q (w 0x28bc1e6805900a5 0x9c449c88fc80a7 0xed410b859c80b3 0x34c469786d4876b) (w 0x18466d6856a8b3b 0x325c63f80250d49 0x24de56e8aa4925f 0x380a52cc1b91909)) (q (w 0x37443fc4a91870e 0x2b5422f8a90954b 0x72c692883895bb 0x1cf42984bb7838e) (w 0x2fd61778de68e7b 0x30163ce87611835 0x1f8419e82e710b5 0x306e179866e8fc3))))))) (q (q (q (q (q (q (w 0x3e3212ec7e104b9 0x34b23f0ce3b1eae 0x108c47e4c798666 0x38ec7ae87e0990f) (w 0x141421186f08fc3 0x3cdc7858a5d11fa 0x370a647c92712a6 0xac2680c2691e32)) (q (w 0x2dc05e884f067a 0x55c0c0817f00ba 0x213e0ab8d0d037a 0x19a47c1812d0cc1) (w 0x1643d34dab85ca 0x3c7a3d3c41d122e 0x213c3fe83291b56 0xc7c493867504ba))) (q (q (w 0x1d403789d5057a 0x234c43f807b111e 0x1e9a6d5c8b31082 0x1e9e46989d5063e) (w 0x36d454b8ed11931 0x230412d82030cd2 0x21bc19187a7177a 0x1bc4ea82bd1b56)) (q (w 0x21fc03d888f00ea 0x22cc42088d304e2 0x80c16c8b448f4f 0x22cc460825b157e) (w 0x96e469886f1526 0x25a4466842d1d1d 0x2646f586610ece 0xee456184f70a0a)))) (q (q (q (w 0x4fc12d859f082e 0x1ca443783231526 0x1b3c3ce89a1124e 0xaf433c8f351baa) (w 0x223c03a806f13aa 0x234c138887f00f6 0x36423b3c8b31082 0x36ae35881d70406)) (q (w 0x36b654b809909ed 0xee46d58c490cd6 0x249c394859f082e 0x38a6d5c79d0d6e) (w 0x227432f868d0422 0x31c06980d510b6 0x9744698139152e 0x168427a4de79152))) (q (q (w 0x142409882650bce 0x75c19582030416 0x249c3948dab1182 0xaf43ce86b71342) (w 0x223c03a806f13aa 0x234c138887f00f6 0xbec36c88b31082 0x2dc4d741318ece)) (q (w 0x4a404680330407 0xd9452e8037096e 0x17c02b847b0a0a 0x10b42b98d850de2) (w 0x1ff474785e7037a 0x21fc11d83290492 0x27542ed825d1166 0x19e479a879d1342))))) (q (q (q (q (w 0x22a409888d304e2 0x37ac03a806f0cda 0x1ec44787a71bce 0xce420887f0bb6) (w 0x23f423d83a112d1 0xcc20e89171f0a 0x223c3d38de70cc2 0x3cd403d806f00ea)) (q (w 0x21042ed82710cf2 0xce46988b310fe 0x249c39481391b59 0x125432488c88263) (w 0xd9444e8bdb097a 0x3ccc39a8a0b1352 0x4c445482a50792 0x105c1dc84190122))) (q (q (w 0x97401988c5087a 0x2302195c4b711a6 0x213c5de886f13f2 0x141c1fa87fd1152) (w 0x22cc43f89691cca 0xc7c3ce876104ba 0x23222d0c8d31b86 0x168426386d98512)) (q (w 0x120c19586610cda 0x254c29888fd096e 0x10f420b83b9124e 0x1d40378033118a) (w 0x168642088d310fe 0xe24174809310b5 0x43c44e84cd070e 0x385436c425d84ba)))) (q (q (q (w 0x1494219835b04ba 0x231446984b7073a 0x976202892712a6 0x34045cf8afb04b5) (w 0x216c31188c90fc2 0xcc46287a11672 0x1b3c3cd88ef0e3e 0x249c6e182bd1baa)) (q (w 0x9242d3425b91a6 0x15641318ca30a76 0x22741c388bb0aba 0x10cc1ac839f04b6) (w 0x1c5412e852f07de 0x1d143c1870b0e42 0x1fc6f586610006 0x1e6c3a6892712a6))) (q (q (w 0xee4202879d0ec2 0x10f420c8367082e 0x370c15e8033118a 0x234c43f807500de) (w 0x96e2d088b31082 0x26a444e80d50945 0xcac45482a50e6a 0x234c12d80910262)) (q (w 0x105c1dc89270e3e 0x231421e841906ce 0x26dc460425b8066 0x1d8470085f704be) (w 0x99c20b83b90f3a 0x96c01988c5087a 0xce0ea8e451c6a 0x19620eac3f11241)))))) (q (q (q (q (q (w 0x13a4467425b8b5a 0xcae0d78dda84bb 0x30521adcf431e15 0xd7c41b439d842a) (w 0x13fc1dc8a6c899b 0x168609584fd088e 0x1bac149844f0c15 0x2c2c3b187650cc2)) (q (w 0x91c10485df0b8a 0x32d41cd80430032 0x1de43ce874f19c2 0x14dc18983ed1baa) (w 0xa4e2de859a8413 0x3332227c5b10fb9 0x1e0c5ea45ad95e2 0xc7c1a28f3a8b8b))) (q (q (w 0x1b662468a828bbf 0x233a385ccbd0065 0xf0625d852b0782 0x1c241b78883094a) (w 0x2d0a390c9270e3e 0x1f8c2c387df049e 0x93e2b7857305d2 0x1c843b687358fb6)) (q (w 0x126c27947678cf2 0x14a427a47a78a4e 0xd2465a47e1919e 0x1e453143499866) (w 0x12ec25c852709e2 0x141428389688ffb 0x129404a87a6906f 0x21061b78fa90ffa)))) (q (q (q (w 0x210424d80790e41 0x1c86493871f0e52 0x25a212ec25d0a59 0x108c20f85291bfe) (w 0x249c394895304ba 0x249c384836f0892 0x11263ec87d10f92 0x14a449a851b0065)) (q (w 0x157c12e85350846 0x4ac25a81ef06ce 0xd0419f81970f9a 0x1f643e4800701fa) (w 0x198228dc4470332 0x1cc16d8df9013e 0x3d2c3e680c703de 0x1f2419f83411312))) (q (q (w 0x101422387d90fa2 0x370436386bb0a9e 0x11243ea851b1dda 0x249c4a987290e12) (w 0x1e4776879d0e9e 0x24dc6af8d44813f 0x1c843ea84b1095e 0x1f242a7809f096e)) (q (w 0x3fc77687c50fb2 0x27e20284470332 0x2a7c0f483231359 0x15410d83491866) (w 0x233c1dc84ef00f2 0x112601e89270e12 0x112228dc0c31db1 0x1f441b38a71083a))))) (q (q (q (q (w 0x1f3419f8f4b0fb2 0x3bb40a581990682 0x11263e280ff00ae 0x52c76c84930185) (w 0x111c22484af0187 0x3bb40cc80ff0f8a 0x124e61587ca8893 0x11246a284b5071a)) (q (w 0x111c0cc8eed0f8a 0x2962224c09f0fb6 0x3b5c12e4721944a 0x1f2403c80730782) (w 0x1c2433c87370fb2 0x377c65a43c1924e 0x93c0f3834b1bf2 0x3d2c1e0836706e2))) (q (q (w 0x1f643e887c9067e 0x27c3ed8453080a 0x19e43b68dc10d76 0x3bb422487d50f9a) (w 0x13c4203852c813f 0x6c1b48661106e 0x1ca43fe84a1093e 0x249c03987370e3e)) (q (w 0x3764019424f8cf2 0x93c64a819686d3 0x1f443e487cb0122 0xf0677681990fb2) (w 0x9c01287670fa9 0x4c0cb80c71a8a 0x1f343ec87c90782 0x3bb40cc84050682)))) (q (q (q (w 0x112602b81808783 0x1f7a1e0c1990782 0x19642de85c71676 0x1ca427b83bf0fba) (w 0x4ac33c89270eda 0xa5c65943c18782 0x2aec32980330c3a 0x1db459d85bd02e2)) (q (w 0x123449b452d8cf2 0x17d41b2858b0922 0x1d9e59085f70ca6 0x16f42e38bad0fb9) (w 0x1f7c14089810ece 0x1d8420287cd0a5a 0xce419b8d470f3a 0xa540a08dd68a5b))) (q (q (w 0x1f2429687d5049e 0xd043e687d90fa2 0x3d2c1e0831f1dda 0x1f141a0809f067e) (w 0x29c204fc0ff1dda 0x93e21b891300be 0xd9c1c389c70fb5 0x12bc0618d448783)) (q (w 0x1dbc29a83c1096a 0xcfc1a087cd08be 0x245c4bd83648a5b 0x15c6a284928ecf) (w 0x124e20c89a914e2 0x1f6c2a18537089d 0xcc1c383c1081e 0x247c48e87dc8783)))))))) (q (q (q (q (q (q (q (w 0x113e5df87db1fa2 0x150c1ec8d450d19 0xf0420d844f0a8a 0x3e1474785730b7a) (w 0x107421e87df04e2 0x1f343b3852d0926 0x19e43b68dc10d76 0x93c1a0879d0e9e)) (q (w 0x105c21e87f08783 0x224c29f836507c6 0x3d241118eb4889f 0xdd420c843d0fbe) (w 0x7bc6bf855f06ce 0x3b34019844f0fb6 0x139c3e887c90a6a 0x370436386bb0fa6))) (q (q (w 0x1e6c3bd879d0e9e 0x124e5678032889f 0x14a429587e30e32 0x16f47478ce3083a) (w 0x3f4410d87dd0b66 0x1f340f782711e92 0x8d44e983e28a53 0x139c21e8e8d082e)) (q (w 0x14ac251452d849e 0x16f40cb8e8f018e 0x1f2c02e8cf70292 0x269c1b38a7107c6) (w 0x3bb41278419082e 0x16c457c47198332 0x15a40f3840f1e92 0x3a3c2b985bd0ad6)))) (q (q (q (w 0x1f6c38c841d1f0a 0x14b43ef82710a52 0xf043ea8721089e 0x69419f8f4b049e) (w 0x370435d87cd036a 0x249c38f86790eda 0x1f141a0809f0fa6 0x139c0cc80ff1dda)) (q (w 0x13f436c808e813f 0x176c1388fd10fb6 0x1f2a1e0cd0d0fba 0x10644da83a71f02) (w 0xf043ef843d0be6 0x1aec3b085a70b7a 0x8941dc8dc10f3a 0x1f7427f824f1e96))) (q (q (w 0x5346868197067e 0x1f34390809f0fae 0x3fc77687c50682 0xdbc39a424f8332) (w 0x111c61d84a506ce 0x1c7c27e80c70fa6 0x53433c89270eda 0x65c77683410f9a)) (q (w 0x1f5c0cc8eed029a 0xd043ea8721013e 0x93c07f8eed0f8a 0xf066a28196849f) (w 0x93c1e08e2b0a35 0x1f1404f87d7029a 0x93e0cc80ff1dda 0x21621e0c9930065))))) (q (q (q (q (w 0xca068c7df01a2 0x1144278440f8c36 0x146e4d68306889f 0xca294c77b1be5) (w 0x2e0c70e452d929a 0x1c6666780328c37 0x21b4494819b1b85 0x3d64608859c8337)) (q (w 0x1cd61da81288e43 0x1db42be84251bd9 0x6d400844258cf2 0x1f1602d81808edf) (w 0x2d4c14b82631545 0x1f564b980328f93 0xaca234c4690065 0x18bc01942b38bfa))) (q (q (w 0x185630a80328c5f 0xca309c6130065 0x14fc01946178c2e 0x18de2fe86368a7f) (w 0x15123ecc93d0065 0x183401945458bfa 0xac62fe82b08c1b 0xca23bc5fd08ed)) (q (w 0x18b401946278c4e 0x117e22f80328c5b 0xca231c4630065 0x17f423a446788ce) (w 0x11e62fe847888eb 0xca237c46f0065 0x18a4019446d88da 0xab615680328c53)))) (q (q (q (w 0x1e42155c2ab0065 0x17f44ff47918bfa 0x150e2fe85428fe3 0xca3fec5fd13d5) (w 0x17f457e48419576 0x216e2fe8b0e909f 0xca437cb290065 0x125c019487f91e2)) (q (w 0x223e5018032892f 0xca44ecd070065 0x17f458848a9964e 0x22ee2fe8b6a9167) (w 0x2d7a460cbb50065 0x2ee401948c58bfa 0x234e5f680329193 0x342a478cbab0065))) (q (q (w 0x17f4586491d8bfa 0x24f62fe8b68926f 0xca4a6cc390065 0x17f4269497398aa) (w 0x25ee62b803289a7 0xca30cc6190065 0x278c01949939816 0x26de4eb8032935f)) (q (w 0xca4e8c9d10065 0x3ec01949d798e2 0x278e637803281f7 0xca4b8c9710065) (w 0x34cc01949eb9a6a 0x27fe66b803293f3 0x1762501cb2d0065 0x355401945d98bfa)))))) (q (q (q (q (q (w 0x24d649a8032944b 0xca465c8cb0065 0x2d6c0194a6d9af2 0x240e481803294e3) (w 0xca55dce310065 0x2ac40194acf965e 0x2bc66de80329563 0xca0b4c1690065)) (q (w 0x36940194245848a 0x2bf677c803295f3 0x349a586c5fd1b5d 0x299c0194b0f8bfa) (w 0x2c462fe8e6694cf 0xca2cbc5970065 0x3cb40194ac19582 0x1dde3bb8032964f))) (q (q (w 0xca38bc7170065 0x17f43d147438e86 0x197e2fe865e8f47 0xca2abc5fd0aad) (w 0x3c2401947a58f4a 0x2cb62fe8ed29653 0x11c2597cee90065 0x20cc01944718bfa)) (q (w 0x2ce675f80329067 0xca4bec97d0065 0xc9c019495792ae 0x2d0e65f8032864f) (w 0x31da307c60f0065 0x17f45e34b5b8bfa 0x18ae315803296bf 0x303a5b4c5fd1a95)))) (q (q (q (w 0x3a2c0194b6b8bfa 0x239e2fe88e69757 0xca5d6c5fd1a2d 0x2fbc0194bb59c22) (w 0x2f1e7d080329773 0xca5eacfb90065 0x3b740194bdb9db6 0x2fbe7d3803297db)) (q (w 0xca605cf990065 0x235c0194c0f9f82 0x30467e1803291af 0xca60acf950065) (w 0x266c01940ed81da 0x30e66fe80329337 0xca3afc75f0065 0x17f412543b18762))) (q (q (w 0x2b7656e80328497 0xca525ca4b0065 0x17f47e94c559f9a 0xce39080328bfb) (w 0x75c2c18241123d 0xfd41d086ef0eae 0x268435b8e8f0bd6 0x9c445a8881108a)) (q (w 0xc1411e834c8483 0xb8c16b86690646 0xc1633b86e505ca 0x38922c1c92910d9) (w 0x13044a5472189b6 0x24a610884d70983 0x340a62bc5371a49 0x31be32c86570ba2))))) (q (q (q (q (w 0x31c63ce85371b4d 0x169263bc8891116 0x1e743b084151aae 0x32f625e88aa992b) (w 0x18ae31585411561 0x32fe435827310d1 0x204c40a898b19dd 0x383c1618cb2999f)) (q (w 0x335e6e086770522 0x5b6601816d0301 0x3382601cdd10ffd 0x364c2f34d018aea) (w 0x3b844244d038bd2 0x3732683c86b10d2 0x175c66e4d0b885a 0x27e0d9809e9a2f))) (q (q (w 0x374a693ccc914b9 0x109c3814d338f02 0x351e17388589a6b 0xa5c64c4d4b8fbe) (w 0x67419f88049aab 0x104477a884c9aaf 0xfe45d98859094e 0x12dc32c85d107fa)) (q (w 0x275442c4d5f9706 0x21626bcc31f0ba2 0x27546e1841d0bf6 0x35e4329864311fa) (w 0x2e0c25b8d5f063e 0x357e2848a5c8bf7 0x6a425b85fb10a2 0x6a63f584d70f9a)))) (q (q (q (w 0x107477a89791099 0x23cc17b87cc9af3 0x23f46bc8859127a 0x355c0d4885d096e) (w 0x23cc0b84d578fd6 0x1db430e85de9b27 0x216433c88f913aa 0x21540d78d93127a)) (q (w 0x12dc0d4885d1aae 0x24f442c41a98fd6 0xc946abc9d50bbf 0x9a45854da59092) (w 0x2c141798c7105de 0x176c2e88bc110aa 0x215c1f38849103a 0x35740d78da50a8a))) (q (q (w 0x257c4b0884c9b4f 0x1b8c428812b12a6 0x9c46be8aeb0dbe 0x135c3e68da710b2) (w 0xc9425b81af1b4a 0x6a46ae88490fd6 0x254c09a86d29b4b 0xf3c42c896110a2)) (q (w 0x16dc62d8947109a 0xcec12686431b72 0x12dc4fa86590ca6 0xc940d78d570b96) (w 0x6a46d288490fd6 0x6a45c18d928353 0xcee1af8f0c8353 0x22ea520ca411189))))))) (q (q (w 0x127a6abca690916 0x399432083970bfe 0x8f42fc866f0ae6 0xd342d385a304ce) (w 0x195c27d831f0772 0x1e2420e84910916 0x1d84493871f0cf2 0x12dc17882f50f3a)) (q (w 0x8f451c8364847b 0x215c6e086e51aae 0x2fec49b8be10b7a 0x212c40e885310ba) (w 0x142442881a90062 0x12dc299841d0fd6 0x47b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(16,136903090692231),(23,14362820694),(24,14362787926),(25,75264524642104469267742834),(28,8892123369431062618246),(37,1040418382992457758),(41,936862535705043083),(44,66528037437472),(48,923333041904107668),(49,61662153550824910076674192),(50,1117019163707261062),(64,113811735502881),(65,136904768585927),(71,1040451924674601105),(73,126456119214201),(79,10201292833),(80,702641815480746017),(89,64987511238522682488291475),(90,3166841946426044148030950735705782375495737370),(92,64383048328715367900954771),(93,842272646859301011),(97,65590129388355882400751755),(101,1012654900665982928595003260938),(104,8855256894083166822423),(113,1117024664419754118),(118,8006805772276635861106),(125,986400482003206258),(127,10201727009),(131,963870386419859607),(133,1540278906819895321),(137,6715331001493094449206),(141,16107610289),(142,537328848129171434000406945932),(146,7859263322892843270280),(152,409868250168680467),(153,136904701452441),(162,1338782645162543749576811622776838),(172,8855279415932480438384),(174,8634058125027982229642),(178,8080619762471717273746),(179,539798683504857145659517730962),(180,136904970133618),(182,539798683504857145659517665418),(184,16644489368),(185,9150404803113427607606),(199,1288047087694594070),(205,8855274911783164182576),(209,1585329197147217937),(211,837755302798901281),(212,8006855301975858110518),(213,136905036882101),(214,86871888756769),(216,86871620321313),(223,62870636653084270002315400),(225,80273610948643),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,269902968788146322503121567778),(235,14905419600110310195234),(236,92918531571846),(237,95117554827398),(238,99515601338502),(242,194621209362531),(249,10847144912192706764806),(254,100066833784966),(255,2332724718724998253256490438705158),(257,72542080031429107800686726),(258,7302553858654636807934968194465862),(260,19109863487005265641663498873737625634),(264,9187559539076192723097),(277,10994736881380184383498),(279,104576031409769848825667615),(280,1044953871409938462),(281,1058470170803527819),(282,102266125508746),(283,128655344107691),(284,8634013069236539310216),(286,58491062448870693898617503305066528800),(288,578521232267633675277685002300273474306088),(290,1058472919582457970),(293,1666451723256750181),(295,10200817688),(298,8855374001421468041352),(301,113263322300587),(302,871610736320549318882520326214),(313,517972787932479526),(316,960738189015586722443776229393),(321,1085494517749620880),(323,16107577488),(324,136905372664015),(329,9150670554527931367533),(334,132506923581613),(335,11289920813158069854226),(336,282270278373146871828672757766),(338,1085487920612253835),(340,1117024664621293736),(341,100617327632498),(342,102816350888050),(343,837769598330101906),(344,819754100241612915),(345,837768498751094899),(351,70730204169238078947467402),(352,222109200908327),(356,1482931),(357,12765556771658043711519),(360,12684501024),(366,74961407666921881160179847),(374,1116992773750456350),(386,8783244030076981202545581972733975),(393,58830449360938),(396,136904701575369),(403,136902889119858),(405,6107562013),(413,136354006147224),(420,265735470309449754),(429,16617155269953007911884985071055224838),(430,14499591248083033849922),(436,16711647346),(437,136903694844104),(443,12027664488512367419398),(444,12027736546106405347334),(450,136349643120727),(462,127006882013353),(469,5903665253401217884300),(472,1058472920589369458),(474,136355549880457),(475,508963938403745824),(480,1017933926738837618),(482,12175256455500821782538),(483,12175328513094859710474),(494,1053962173599563979),(505,1040449725651321031),(518,614091105900292572028767182986),(519,124258908258418),(521,136123914096138964260731154650880609959942),(522,486447589735653418),(528,136353804386393),(530,544997682620997665),(544,1085494517279621265),(546,1080983221473689744),(548,6936696433977169420427),(551,12765664863547799822410),(556,12470512451469814947858),(557,846853145309220564801958363154),(559,118211795902578),(561,120410819158130),(563,117112149532786),(564,120410953375858),(566,118211661160562),(567,120410684416114),(568,569518312498392242719450267763),(570,963886882650996851),(571,981901281160478835),(572,981902380672106611),(574,247615513354708236595070492701),(576,1085484072322023622),(579,119311173279942),(585,136904970092658),(587,968391028410359922),(591,1540279456911474758),(592,1540279456911474710),(593,1540279456911376406),(594,1540278906820018198),(597,9002979499001490104468),(608,9187518998982964994201),(613,134152902312092),(614,1117025214175772877),(617,9187460451637516640371),(624,136354006220952),(625,7626485626920758319577906935300162),(626,9150553451042148909206),(632,1558296054712647754),(633,1558296054712647706),(634,1558296054712582170),(635,1558295504352788506),(640,120410080493651),(648,34760307072599182939512861),(649,12618090910408166268998),(650,1585333594590093344),(651,3506207),(652,1585329197416046624),(653,427411269541433626037819477481425268195334),(654,12765628834200420605963),(655,4243233078744013463607),(656,12618090908207934595091),(657,3449175),(660,573055446647536724749984978595671617896482),(662,136903291977842),(663,193520221224992),(664,193520221159456),(665,193519952724000),(668,194620672491619),(669,194621209395299),(670,842260002139848737),(671,129208120270962),(672,15705358563),(673,15436898419),(674,15705333875),(680,2028436574840827119644608366379039),(683,569518312461471699435135221875),(690,12802558334100885135386),(704,13282160193960348811304),(705,1080966175620202557),(706,891425031574052344718489354278),(713,968389382498607239),(714,120410952908947),(715,9187496479882229252210),(717,9150670557827942711496),(718,9187564043223227007144),(720,916185044938048404438043287579),(726,481935193277063238),(732,1062978719843696715),(733,1058470170803470504),(737,32947139713123221101887532),(738,122115158912187275493933138),(740,9187564045424129581225),(743,1058458625931321514),(746,1121528812594897041),(748,74962256307208068395270259),(751,9150508398546825117750),(758,517972787932512298),(759,1121528809910419486),(765,75263712922314279762706464),(766,1117025214511390835),(774,134705409843314),(775,1103502317779837042),(776,1044962122311057585),(777,134155586912370),(778,134155586650226),(779,134154512908402),(780,1017933926604693618),(781,136903627735209),(784,549957784193497929607120731413282958934050),(785,113652751966364216383438932),(786,1675405039931916340),(787,16712114290),(788,136905641074802),(789,9187564044872695849074),(790,16443416690),(791,16443154546),(794,487304290122605574901487157182466651111458),(795,1117027411990839411),(799,9150670554527864299720),(813,72846488553444473883279498),(815,8043748803866770071667),(816,14351864145614343323654),(817,1035945575932575878),(818,14499438098204019736582),(819,14647012050793696149510),(820,14315123789751604543522),(821,14942159955973048975366),(822,15089733908562725388294),(823,15089887040847405711394),(824,3449143),(825,508966136822857760),(826,3514655),(827,3547451),(828,413),(829,3186959),(831,3318031),(832,1040449725382910154),(833,3186967),(834,118477903405421912725274630),(837,3514653),(838,127008023109782),(839,203417369329699),(841,1292580927314640918),(843,136905573982361),(844,132506923581626),(845,14499591230488700059682),(846,14647165183078376472610),(847,14794739135668052885538),(848,3187043),(849,3187015),(850,118211392749703),(851,2069053383902744706177133699153926),(854,1010270902122921203043815292947),(855,11031603344631304355874),(857,1639371844329496620),(859,3481903),(861,3547439),(862,14352080331592878678034),(863,1338782651207984607975840436797446),(865,16711876789),(866,136350045495326),(867,3547447),(868,74957828277907669257617432),(870,3383611),(871,3416379),(872,30225580694797579968569362),(873,1927573629823090714),(874,1121528813870399654),(875,247606446115881701997610811420),(876,1080992567725285580),(877,80273610948675),(879,2213875027614258954266),(880,15772434605),(882,3547457),(883,3219805),(884,1193225992035504769351963476334033625973735442),(885,14647165200672710262850),(886,3318087),(887,14942313105852063088706),(888,15052993570294320398402),(889,3318091),(891,80273610948709),(893,3187019),(895,711649014735487006),(897,3246987288378746650656),(899,3481935),(900,3514703),(901,1058472919313989746),(905,3187027),(907,1017933924591100018),(908,8486470661086043594866),(909,391851652568793113),(910,136351656951838),(911,3514711),(912,9187383856355165241489),(913,2434136767347830231678982132613144),(914,113261912768566),(915,1292583126337929242),(916,3514715),(918,1035908187906162790),(919,247616118703174372530829410332),(922,74962256302719860588355732),(924,1896078671618916402),(926,4169432585602509176864),(927,1080944184179867760),(929,118211795632242),(932,108208048433055081740124230),(933,98416425255046),(934,3449191),(935,3481959),(941,8634058074443668545626),(942,3416427),(943,8671010164368401842290),(944,3481963),(947,968390482010407057),(949,1116972981198831736),(951,657604719695413281),(952,544997684231667760),(953,10551929453568162258970),(954,1657386792527913033),(955,1017931725567844466),(956,3416435),(957,3449203),(959,1035945575932018763),(963,1053922586415644778),(965,193519952723999),(966,29922832695026112912244742),(967,130307833077937),(968,1062974317032202355),(969,2028466291749516060052333485178886),(970,128657559011467),(971,3039553),(972,120410818732179),(973,420),(974,424),(975,4243215057748501389391),(976,396364600662482975),(977,1067473522573025395),(978,124255217016946),(979,104575441104955036557066263),(981,9150548933140145455136),(986,1085496717511106767),(992,1058470171944542347),(994,6936754982421794078859),(996,517946396431826966),(997,684627416971264024),(1002,1062978720179241074),(1004,842271545871089778),(1008,856755455849084218238610710554),(1012,8486488680436113793171),(1016,1103499570611110003),(1022,1117027412326383731),(1025,15436406921),(1036,7969898747490334834823),(1039,819735405792378934),(1041,837749804301860922),(1042,98968060395688),(1044,927821796849270862),(1045,15052993573043837698114),(1046,48384350666774),(1048,981864992377716826),(1049,9187496482084272898162),(1051,14315123812294747291714),(1053,977399330801057999),(1055,127558852329543),(1056,16712040562),(1057,120410281820299),(1059,1414162721943052317),(1063,136355281272947),(1069,8043753311868605218931),(1073,963872582959571002),(1079,124259244089458),(1087,1058473471284658290),(1089,463919145969901590),(1095,124259109585010),(1097,127007486189713),(1098,1540297598853333062),(1099,106394622747093496196890656),(1100,359),(1102,15839436914),(1103,465522895143708307142464802077541291606022),(1108,1062978720179503218),(1113,8523377665534265466995),(1117,70730241085246973819846771),(1120,1121516718302879858),(1122,986405980367044723),(1124,9187564036628237844594),(1125,986406529921523826),(1126,1639370194860736556),(1127,1504246261309063238),(1128,1504264403250921542),(1129,972895729294139506),(1130,196819561537571),(1131,75264524660120517112094834),(1132,13893189713),(1133,130306356666570),(1134,126453501706271),(1135,3383655),(1136,127008023109834),(1137,8523368657784717525126),(1138,1035930179346415677),(1139,8523364149784292188275),(1140,10551947470165694996502),(1141,86447346669393529881427990),(1142,129206509478033),(1143,3449209),(1144,136903694655602),(1145,119311441690777),(1146,13872496542763753201752),(1147,2892063),(1148,544999334170386520),(1149,6174670880),(1150,5906235424),(1151,1040449725517127703),(1152,1080950781651853342),(1153,16711876722),(1154,72846304000435343800713398),(1155,8597218685024632193230),(1156,129207314825423),(1157,968389932254576791),(1158,9150666051479267770566),(1159,119311240405195),(1160,132505044336785),(1161,13893214406),(1162,8892366588004559020166),(1163,116562259992721),(1164,954876934080757899),(1165,3547423),(1166,9187519000082476769395),(1167,1360143716006101034),(1168,269902968788123804504984715298),(1169,13893156945),(1170,1080983767806247005),(1171,428),(1172,1121528263040491673),(1173,13960339527),(1174,954876934013632657),(1175,1040455773166624950),(1176,1049465171377447046),(1177,120410416398475),(1178,8338874179505261527154),(1179,136355281313907),(1180,544997683292143664),(1181,15200662114419358433312),(1182,136355616759923),(1183,8043712770668483002454),(1184,282280554095039643588122443794),(1185,118211527385238),(1186,1053962173465280650),(1187,132506923630800),(1188,119311441748175),(1189,136904768675993),(1190,74962256311735308865028210),(1191,132506923581642),(1192,824242854582894678),(1193,3514721),(1194,132505379938449),(1195,1121520566458835058),(1196,136355146809450),(1197,1292566082363932698),(1198,6862904954082770862138),(1199,120410416455834),(1200,1585329197147611168),(1201,1080967826968477808),(1202,1117010367546597430),(1203,2892119),(1204,14315123807345938333762),(1205,1035947225669755014),(1206,48362825755862776908226697),(1207,132506722107597),(1208,136904365719666),(1209,124259378307186),(1210,3416411),(1211,515045625596097268704669745178),(1212,127008023118031),(1213,1058472920589443186),(1214,136904768684146),(1215,846816880043695580120248672326),(1216,132504909906065),(1217,120410617798795),(1218,8486484121853924925523),(1219,923349534779777160),(1220,8486470663288824971398),(1221,8633787858466026315806),(1222,33853797224871843798065186),(1223,616564870211051010642616639692),(1224,116560246309013),(1225,120407060537458),(1226,132505379922118),(1227,56825306493165181198278796),(1228,118211795427475),(1229,72846304004942792456896626),(1230,1117025214175510701),(1231,132505715417264),(1232,3481969),(1233,86441553801710807428620317),(1234,15772237997),(1235,127007553347719),(1236,118211460325511),(1237,7933032288087505436807),(1238,2028404386284037923462673126735878),(1239,68312389450507019835555954),(1240,264949393987766173110248816646),(1241,136355146186807),(1242,114363102060679),(1243,1017933926738862194),(1244,16644243511),(1245,1116994970223206443),(1246,1878064273109434418),(1247,1121523315305447612),(1248,819735405792378905),(1249,120410080534685),(1250,132505379938511),(1251,1612345298024710199),(1252,129206509420683),(1253,129207784136843),(1254,129207314800838),(1255,1121528814205796553),(1256,1121530463406276722),(1257,132506923581610),(1258,7583793184),(1259,1121520564580032626),(1260,411077715929231053555777610326019267510278),(1261,1933429),(1262,1998909),(1263,126034759855837443466387482),(1264,16376537323),(1265,559615093345517799776568885302),(1266,8043748777478558138458),(1267,13651108582383788974135),(1268,111830102944390724457275474),(1269,986407080079450226),(1270,1666395091361349714),(1271,120410617634963),(1272,1040455772025569414),(1273,119856968712247),(1274,1933493),(1275,11585073225236054728730),(1276,1099002568590942322),(1277,3984978645767349035034),(1278,1998957),(1279,136905036890226),(1280,132505044328646),(1281,124256962101362),(1282,74962256293718157952106630),(1283,1540205),(1284,892989),(1285,132505044328583),(1286,58827899101234),(1287,8892389113699075989684),(1288,1630433364417462346),(1289,7969961830324536705174),(1290,132506722107441),(1291,128107534688406),(1292,1657439569421631536),(1293,66526628208720),(1294,1058466323049865370),(1295,16711852220),(1296,16107307057),(1297,7302553858654636807933865796984872),(1298,16712007794),(1299,1085485721589465289),(1300,14564335804),(1301,968389382498336903),(1302,986372986695770134),(1303,114363102093451),(1304,16711876713),(1305,136903694622889),(1306,1058466323049431179),(1307,8855419042361449373723),(1308,119310971953353),(1309,16712106089),(1310,1933373),(1311,15839469781),(1312,986407629768704115),(1313,977398780709625990),(1314,414379548256632864),(1315,1585329197147226129),(1316,113812742299787),(1317,986407080079573106),(1318,129207314784443),(1319,16376488141),(1320,1058466323519627468),(1321,118211594494102),(1322,100065222246431),(1323,409875946682949654),(1324,716158662482206859),(1325,124807925784691),(1326,6174736416),(1327,517964540790104090),(1328,129207314407563),(1329,2028466290842674116885172300431366),(1330,127007620407462),(1331,1099007517198532722),(1332,1053962723422486732),(1333,1049465722005749967),(1334,120410952908914),(1335,972895730904850567),(1336,124257364779122),(1337,1121528813870252208),(1338,856725236208822013031818412063),(1339,3246987262537337356310),(1340,1117010367815032890),(1341,64987548258139110620332170),(1342,1040449725517127830),(1343,13960339531),(1344,3394610785512663023642),(1345,134156526633164),(1346,129207784661197),(1347,129207784562893),(1348,1657386792527921231),(1349,1085494518957400233),(1350,36271648864101102147436578),(1351,126455716831366),(1352,1040449725651345608),(1353,409860003831472150),(1354,972895731106373811),(1355,17594266632214),(1356,3357573164031870754841),(1357,74962256293718161576345773),(1358,111829881547431942942285874),(1359,32438948806682),(1360,118761685926023),(1361,30239925518358),(1362,104580717175511741775888443),(1363,65289410557456870878118033),(1364,75264524642109967430238414),(1365,13208413754460270772294),(1366,136904701575337),(1367,1121523315976364201),(1368,1121520564311597170),(1369,8560329705974331482318),(1370,1040455772629557383),(1371,1121528813870317781),(1372,129206576603275),(1373,1058472918307479666),(1374,129206576603341),(1375,11585037213481465954335),(1376,1121528264046993522),(1377,12765561280205473407007),(1378,74961333870937287085834423),(1379,500915750973232424705161973518060919259202),(1380,132506923425997),(1381,136905573965977),(1382,1612416766616289350),(1383,124257096343666),(1384,30239992709162),(1385,12322934004626561294410),(1386,1040450275608510671),(1387,1121528814205984976),(1388,16617114724944771795730637837180223498),(1389,119861331779735),(1390,8523368657784718033010),(1391,299615947582513081169580752914),(1392,1040449725516931207),(1393,1085496712611577990),(1394,954879131560116373),(1395,16711647413),(1396,16376094877),(1397,409875948562153501),(1398,1666466560019808338),(1399,8892389113699881304244),(1400,8338910223695174844530),(1401,2068998919981883390543564107759622),(1402,1121528264315732168),(1403,136905037021384),(1404,120409073803378),(1405,16175161525),(1406,1058472919582482546),(1407,64080005226082965445083276),(1408,120410617634973),(1409,901329760518984575619112189995),(1410,3959816221),(1411,931039717331005828323848421448),(1412,972895731106177177),(1413,33853944681719847509622818),(1414,74962256293718162583183475),(1415,9150688560678224183411),(1416,9150670538033914617971),(1417,1085494518957547718),(1418,1085494518957662409),(1419,136905372663886),(1420,1121523315976626377),(1421,972895730301067417),(1422,1040450275608436886),(1423,132506990485703),(1424,132506990485680),(1425,968386083359547545),(1426,968361891486449817),(1427,986406526565572722),(1428,120410953302130),(1429,1044962120432017577),(1430,9039881987747738697843),(1431,8043744285425212391538),(1432,1085497817022742734),(1433,1504253408134668358),(1434,8296332496021207130562548075782162),(1435,14905514202091300945954),(1436,136904365981810),(1437,202317723697231),(1438,128652524994593),(1439,168229171781655),(1440,1085496717980950733),(1441,1058473471284396146),(1442,282280554095039643588122443799),(1443,1630361895557636173),(1444,30225580730831875955023898),(1445,8707921659766699933834),(1446,8892371075658583056529),(1447,127008761258150),(1448,15839223963),(1449,517946396431958042),(1450,1040450275608019079),(1451,1085496717242679497),(1452,132506923507916),(1453,132506386399347),(1454,63475173277808086433841299),(1455,986405980031524979),(1456,10604478497),(1457,103367400792108542938767439),(1458,118210990121095),(1459,1666466566462398514),(1460,1121516168143847539),(1461,981904029939548275),(1462,16712007797),(1463,1040450275608092807),(1464,119857371365409),(1465,13651113095329265180691),(1466,1044962122311057576),(1467,16376537293),(1468,16711065689),(1469,1085496718383489169),(1470,14564319433),(1471,1085496717980852429),(1472,1121528814004502732),(1473,136903762043084),(1474,1121523315976560841),(1475,1040450275608289415),(1476,8560329705974532849870),(1477,136903761952921),(1478,7584153680),(1479,136905372786904),(1480,136905372664009),(1481,128653464518689),(1482,1058472916629209118),(1483,120410617389203),(1484,16712007861),(1485,15839223981),(1486,1121528814138654798),(1487,16711639221),(1488,63779392733266),(1489,16174653597),(1490,15772000413),(1491,136905372663977),(1492,7969754636150751019153),(1493,120410818887794),(1494,1103501769634365555),(1495,1999021),(1496,16376103021),(1497,130306826453197),(1498,8523364149785433104498),(1499,1630431714076123171),(1500,1121520566325100658),(1501,8523413693781327339702),(1502,129207314809039),(1503,1044962122311327951),(1504,9187564045975429071030),(1505,114363102445643),(1506,129207784546474),(1507,16711524466),(1508,1058462474557808840),(1509,156547503123609431374476603121202731696160),(1510,1058470170803519626),(1511,16711876821),(1512,13893156939),(1513,262473514573395310948597170186),(1514,136899600736370),(1515,1103511116020621519),(1516,12765664863547799822362),(1517,1121495274805854322),(1518,846849518089030855946956030024),(1519,981870486713802783),(1521,136904768684149),(1522,247614002861602096447494873094),(1523,34155844162791870029905949),(1524,199027308986435),(1525,128653061865505),(1526,1058466323452584050),(1527,12147990642),(1528,92487031332919954129707026),(1529,9187564043225576104141),(1530,16616688732435513717128867459444711430),(1531,1058460275534569670),(1532,1085496716705767622),(1533,136354006221005),(1534,132505581248713),(1535,132505044304017),(1536,1666430276136091730),(1537,104581233684353502224728123),(1538,936862529195171882),(1539,127007486197895),(1540,136351656837153),(1541,1121520564110164082),(1542,1044962121035997319),(1543,8080511648040630501465),(1544,8634044614227690414194),(1545,8892312527214696603738),(1546,1017931725836279922),(1547,134156593750204),(1548,1040449725315375251),(1549,15089887040847405662233),(1550,9150666051479267909830),(1551,1414162721406165018),(1552,61479228978961233119319965065135325250),(1553,856711332602670283501880361034),(1554,136905574113449),(1555,114363102470279),(1556,12618090910408166268950),(1557,720663362091008147),(1558,517521504236119265368842838156),(1559,15827824379233628250182),(1560,1121528812930728141),(1561,32989308600346),(1562,111611974123661),(1563,1085496718316085297),(1564,14295728242),(1565,116009685147786),(1566,972895730905047175),(1567,2150183023526277184971203076702218),(1568,6973711533054328791094),(1569,1085496717980704954),(1570,123615100291544634567647238),(1571,1747451634491203618),(1572,122407096840658888262115334),(1573,1819509228529131554),(1574,819754099772031030),(1575,50180811265012609464716475012393287714),(1576,119310904795334),(1577,3357703783266283421725),(1578,968391028141899890),(1579,109412029908202684592807978),(1580,981904030141407378),(1581,129206643695786),(1582,8892393620048891740359),(1583,188572150399007),(1584,32039412254177977467813894),(1585,14698496147),(1586,16376045725),(1587,69521130730605173787492486),(1588,71032730812578762820239498),(1589,1450157),(1590,12281397278),(1591,132504574460085),(1592,517973337956999210),(1593,113261911916561),(1594,132505111339181),(1595,70730646877534465519370282),(1596,16174768301),(1597,13825720464),(1598,1666461612217483346),(1599,8523413693780991590534),(1600,120410953392330),(1601,986406529585987784),(1602,720663362091008139),(1603,48383813820448),(1604,119856968712225),(1605,56826413324833400894414988),(1606,7969714102104837243027),(1607,123314123359377918959812633),(1608,2211005499581924213504224828604426),(1609,1040450824424702118),(1610,69521277926230652866912298),(1611,1040455773166624934),(1612,58827831918618),(1613,1058470171944542378),(1614,1896045683048497174),(1615,113261912719438),(1616,1666447868322136114),(1617,255045873673483131460744527882),(1618,8043618185727237677083),(1619,12617969311018801094687),(1620,7600896314770914394139),(1621,120410416038027),(1622,202317723697256),(1623,136905573933257),(1624,2028461339989100619057313886584838),(1625,63779392602162),(1626,3221569574),(1627,837768498281513018),(1628,810742502202261534),(1629,8523413693231168536710),(1630,1117012560395837527),(1631,70730646787462470421659686),(1632,716158662750707862),(1633,129207784399021),(1634,131955220938833),(1635,1117012564556595289),(1636,981886983817895994),(1637,132506923630768),(1638,12322906976431257542726),(1639,896339319089276680710371368990),(1640,136354073067610),(1641,100065222451254),(1642,113261912653878),(1643,517972786523103285),(1644,846820507706706249576388157522),(1645,8634112154473641828406),(1646,134156257697949),(1647,59822521210098784730603259450071048264),(1648,13208386729564038815782),(1649,13577348635934797389872),(1650,1657391190910009447),(1651,8892141388778314014750),(1652,103367400792108542871592982),(1653,9150287688078612226075),(1654,1121528814205984944),(1655,1630362445917470779),(1656,10604380193),(1657,1914091969341636678),(1658,48384350765126),(1659,1062978719843827884),(1660,15772262588),(1661,75264487762135368276238540),(1662,65894353330339971014918343),(1663,1080977172481056822),(1664,108203325485551235583762470),(1665,7464223873909382567507512227364898),(1666,716156463526002742),(1667,886435798775119776134854410298),(1668,1121528814205788361),(1669,279804675123404140096965189666),(1670,129207314800794),(1671,13208337187767973437495),(1672,1080983771161509969),(1673,9150666051479267508390),(1674,113260301500449),(1675,134154177323165),(1676,8892267487368991449233),(1677,119857237147681),(1678,136904768463029),(1679,65289927079803932852248712),(1680,1116991675178483832),(1681,1058472370632253579),(1682,13355924648408021327914),(1683,8043618171435868438560),(1684,128103306305670),(1685,9150666050924947570721),(1686,16174776493),(1687,124806650757288),(1688,98967590600871),(1689,120906233092572646318964786),(1690,4169360520861243195424),(1691,120410080764061),(1692,1080977170870444062),(1693,1044962121572728967),(1694,16711819465),(1695,120410617364555),(1696,131955220398129),(1697,8486430102296889712670),(1698,968361341193633816),(1699,131953610063897),(1700,1053941280395296874),(1701,131953610391664),(1702,927840490828922958),(1703,1035941176207327271),(1704,8043618172539943247899),(1705,9187564043226314096808),(1706,517972784979566618),(1707,70730241098758872213586035),(1708,842260001670127649),(1709,963870386016215063),(1710,1053944579600334891),(1711,50033684906013),(1712,927827290380279867),(1713,86446239720617418101612566),(1714,7896044219949998620695),(1715,1035926881885814886),(1716,102265185763386),(1717,128653464830058),(1718,1630433370859986986),(1719,1053929183887450155),(1720,119857371807834),(1721,1117019163639873575),(1722,792720405232156705),(1723,1085495067438088337),(1724,571993284627773771293653385248),(1725,1117010917302984855),(1726,175929444237344),(1727,11437373171306787553299),(1728,136905305702613),(1729,968367938397724810),(1730,8855373998671816433804),(1731,1067467472507240593),(1732,1504317179809054790),(1733,136351656935452),(1734,14026473504),(1735,129207314800721),(1736,91284894117785883143143462),(1737,1117012019029573814),(1738,91284746525816695933976616),(1739,1067482319538487503),(1740,8634058128326718439562),(1741,1085494517682217105),(1742,50180425894264476946820392258879422498),(1743,126454441230369),(1744,9150670554528199868616),(1745,188030850195478),(1748,129207314800787),(1752,837768498012176429),(1753,120410483581067),(1754,117570471193471488694116358),(1755,136905574195431),(1756,129206509478058),(1757,1085496716705767594),(1759,1117010365533257760),(1760,432),(1761,4026925088),(1762,117570471175457090184601610),(1763,128656685744159),(1764,1085496718316142761),(1765,15052930516600733884422),(1767,32438814507037),(1768,1558295504352665629),(1769,112443752355270242096021554),(1770,416),(1771,32989308665882),(1774,9187564043225508741272),(1776,1035945575932190859),(1777,11437229051169768464411),(1778,14351864145615215804422),(1780,111234457600773039487164461),(1781,1823994135250722834),(1783,720662261975318555),(1784,1121531013564604623),(1785,503637843795665278203456558679590902759458),(1786,61479228978963046655695382347459690530),(1787,4126065276321770656246495541122595498989338658),(1788,117276946786431952537042978),(1789,950361788171845811),(1795,13208332681419566997559),(1796,12618523262569463603279),(1797,1058470171944542394),(1798,176479200444520),(1799,1414189110893436978),(1801,116562125701265),(1802,1585333595462623264),(1803,1585333595127021600),(1804,1035927979517337616),(1805,16376496189),(1807,299614436646806670544692674594),(1808,1121528813870096557),(1809,131951999713392),(1811,15838085152),(1812,132506923180064),(1813,120410953392282),(1814,14942272563556993196059),(1815,8892168412026620747834),(1817,1085497268072161425),(1819,136353267253279),(1820,136349106503711),(1821,1121528812259319953),(1822,136351925583930),(1823,131955220676639),(1824,55314259912622685960691857),(1825,136351656951841),(1827,819734302857355287),(1828,136353267761183),(1829,1058470171474780360),(1830,262471398731836522570574807046),(1831,1085466478256726161),(1832,123616354679158742280585245),(1833,50033617788953),(1834,136351924568119),(1835,16617236431784211581225751566692401181),(1836,136351656837136),(1837,11807033199946923212832),(1838,131955221053552),(1839,238048294338592),(1840,1080990366620844071),(1841,2271899778879121177442568313651206),(1842,15052993575241854238749),(1844,3394610784961363705887),(1845,13825605663),(1846,113262181204026),(1847,102264245534751),(1848,113262180384799),(1849,711649014735487009),(1850,206716307021912),(1851,14905514202091905048610),(1852,100066162319390),(1853,136355548889143),(1854,118211393020039),(1855,5792966772361025167496),(1856,7674768860558251925640),(1857,1121528812796502220),(1858,12027736552154121953286),(1859,6369256037377223101650926905475099),(1860,50032946708506),(1863,202317723697232),(1864,7674750846159474008204),(1865,7563885732483294199953),(1866,779210707002671249),(1867,39216647955993635042601702099306913932),(1868,7859033637662647066764),(1869,6678442016945168629896),(1870,815239504021635225),(1871,8080601732130087682126),(1872,123616354679162591376637986),(1873,1117021362931564587),(1874,1085494517749383337),(1875,7969808679346547925142),(1876,136350046027809),(1877,136351925338170),(1878,1085481323140030609),(1879,100066161770529),(1880,7674566196924947456136),(1881,517946946456313882),(1883,10470162465),(1884,824242854582894622),(1885,8634098644228005576842),(1886,16175161532),(1888,136353267761230),(1889,1116992775227015336),(1890,103915124400186),(1891,7969952794534623781014),(1892,9187437903399454187670),(1893,1080962878159519856),(1894,111829881506892948957519927),(1895,539769061058762446553242501160),(1898,122407096840672632358789126),(1900,716158662347989131),(1903,837755296490463263),(1904,13208386729564038815799),(1905,299615948062349129858532524064),(1906,126454441230415),(1907,86446239810705903323439126),(1909,1080992565912535083),(1910,10604445729),(1912,62266542610603327629811734),(1913,8855473096552094556231),(1914,62128313196576),(1915,1116994972370542650),(1917,119860592590879),(1918,86446239720610821031845910),(1919,126457662455839),(1920,5903665253400882323595),(1921,1085496717980680364),(1923,1085494518219399313),(1927,1022435325195247754),(1928,1040450275608486038),(1929,12765664862997775466522),(1930,8634112156672665083962),(1931,2028471242300489109506482273075206),(1933,1639370192847331371),(1934,1540340479806816278),(1936,1040455771018895529),(1937,8670987639219748421766),(1938,7969952822571901829256),(1941,1121524965713928361),(1943,109412029908191688335450154),(1944,8486484144393913065499),(1946,1855545174051389472),(1947,1585317101915709472),(1948,8855486620552029077654),(1950,9150548929847785488473),(1951,1117024663345430617),(1952,1117012562409136157),(1954,986407080079843475),(1955,963857191877664907),(1956,166033839439910),(1957,102264782405665),(1959,131953677172766),(1960,124807254859944),(1961,166029477363753),(1962,8523382168583599734931),(1964,1121528813870252205),(1965,8080642294766793973914),(1967,134155653832872),(1968,6125540270295956658547411164413986),(1969,1058466319626903691),(1970,353),(1971,72845418489151513989038134),(1972,1612345298226266150),(1973,74962256293718162582790279),(1974,1085462078800461854),(1975,9150638968851158327395),(1976,8855274888140710928435),(1977,1414190210337841178),(1978,57491443542417847953778846112267100186),(1979,11437499272096353927190),(1980,131952066560054),(1981,968390482009923719),(1982,75264635318065312367788238),(1983,75264524642109967228846280),(1984,986400482003247251),(1986,62129386946608),(1987,13208337187768711700553),(1988,1932092074401251350),(1989,199018785882147),(1990,1085497266461343889),(1991,8043708259925788049435),(1992,14362001441),(1993,6752269527285920596103),(1995,51509897194785923004818461721001803782),(1997,846763601700159521),(1998,136355549462640),(1999,9150666037728257966112),(2001,7932807100959110078600),(2002,64987289796530653948436616),(2004,12618036865563303231567),(2005,893896075285153764909821575240),(2006,103372308125965243355119638),(2007,8486322015906839584791),(2008,846820506821127387566534443087),(2009,1121514518809354390),(2010,1080966170586767418),(2011,65287861012938631364616327),(2013,131951059501088),(2014,136350046289950),(2015,132505379864764),(2018,58827899101210),(2019,50031738830877),(2020,136349106503713),(2021,196819494387753),(2023,66526292607008),(2024,11142315362309506523184),(2026,1630433370859987042),(2027,414379548256632861),(2028,720663361889706119),(2029,104576326557677776622018591),(2031,131951999451169),(2032,8670987641972487307402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e144e78cdb1421 0x2d7c46283650772 0x336a2fcc54510ae 0xee42d182671bba) (w 0xc7c27d85bd069a 0x17e450f848b147e 0x19e43ce86dd0ec2 0x2d7c5288b8b10ae)) (q (w 0x336c66f45f98352 0x1e8c3a68ad710aa 0xc44298d570f36 0x213431c88590352) (w 0x28466188b588bff 0x108c37787570bfd 0x212c42985f9109a 0x8f4508850b0a1a))) (q (q (w 0x12dc299841d10b2 0x8f63f5850910a2 0x168c2de85e11c4d 0x2e144628cdb0772) (w 0x2d7c2ed8af506c2 0x1e743b0854510ae 0x19bc1948dc28a1b 0x217417a82f11a16)) (q (w 0x39945af8a510a1a 0x8f44b0842d109a 0x212c40e88530a66 0x214428581a9096e) (w 0x23120d4c7eb0a12 0x6a211ec363079e 0x6a63f581af1eca 0x12dc3f581af14b9)))) (q (q (q (w 0x1c40ff41a98352 0x1436291879a8a17 0x2e0c0b845e19852 0x5fc1fd80a508ea) (w 0x122c0d481570302 0xc46ad8a2c814b 0x5c41fd8b828bf3 0x2941968ae502fa)) (q (w 0x55c69b8b010916 0x55c25b85f90352 0xcd40c040a58352 0x55c47984ff07f6) (w 0x47a2fcc0a50352 0x11d426e80b70766 0x28b40638b010916 0xc40d48157096e))) (q (q (w 0x17fe2fc80a50767 0x13fc23a83fb0755 0x17fc5c584d909fa 0x6a40ab80a50bf2) (w 0x17e60218f12814b 0xe5c41b8661027a 0x35406d88fd14ba 0x17fe49387290bc2)) (q (w 0x249c38f897f034a 0x212c40e88530062 0x28464288805096e 0x68c3d6805f0239) (w 0x1074620893d10b2 0x254c0d288fd14ba 0x284447984d7124e 0x214440281a9096e))))) (q (q (q (q (w 0x17c5cf8afe8347 0x2b9619a83630676 0x1392596cb2d18c9 0x5fc0958a97018e) (w 0xcd405d8b6b165a 0x1f340d080a509c2 0x1ff40d48ae506ca 0x6a419a86570922)) (q (w 0x6845728b828343 0x1f3472980310352 0x2bfa0d0c0a510a2 0x133c32c8b9f0802) (w 0x18a200c3351706 0x195c3fe82cf03c6 0xcd40d084010676 0x1f3472980310352))) (q (q (w 0x2940d180a510a2 0x2c340174063900a 0x11fc5d08bdd0a6a 0x1a6c33786f50de2) (w 0x2154426834d0646 0x216447c89610bc6 0x2124425881d10a6 0x1c7c33c87370dba)) (q (w 0x12dc52e83ef124e 0x18f417a82f1073e 0x3a841a640a590ba 0x6862168d0b0de2) (w 0x4fc30085a110a1 0x8841918c33060e 0x1a3426688f28347 0x21344bf80c7005e)))) (q (q (q (w 0x108c1cb84e71526 0x19bc39886f10a1e 0x278442b81a30d3e 0x187430f81a110b2) (w 0x19040b882f105ea 0x5bc425881d10a6 0x1b7442e88490352 0x1dec493871f0f12)) (q (w 0x1d846e086770f36 0x29741f7841d0f3a 0x19e439b84b70f16 0x336a0d1c805034a) (w 0x11fc2a78ba1128e 0x19bc3aa86f1160e 0x212c40e88530d36 0x176c33c8789096e))) (q (q (w 0xc8c50a834c8803 0xbc417a80a50802 0x68c2b9839f0c7a 0x1e2c52e841d07de) (w 0x19e436e8737034a 0x212440284b710ba 0x17dc42c406380c6 0x12dc47e841d1dea)) (q (w 0x2fb45ac84428347 0x232c23483f714d2 0x6cc3e644019652 0x21c02b8d0489cb) (w 0x20fc25145a1832e 0x249c441871f10aa 0x834326803112ca 0x31c0778119042a)))))) (q (q (q (q (q (w 0x255474a8197050a 0x46605f8917109a 0x5dc6828a29024d 0x47a08cc1190296) (w 0x46476c820d9a0a 0x28a47db4119810a 0x65c089817502f2 0x46608c80571a0a)) (q (w 0x168402b81750419 0x313208cc119010e 0xd40898e951d3a 0x3abc0bac119005a) (w 0x6bc3f541798332 0x1eb20bcc4e502f2 0x2a5a0bcc179036a 0x94c4ce420d8256))) (q (q (w 0x3adc18f8e5a850b 0xb4c63a89551746 0x1b942e9889d0cb2 0x181a272cbc71b82) (w 0x21ac78a8ce105aa 0x1e6c3bd874d10d2 0x182409585008b43 0xfdc2d082971d66)) (q (w 0x1e6c3bd861d18ea 0x274c2c88af70ae6 0xc7c710824d0a86 0x139463c85d30cb2) (w 0x196412985f5175e 0xa1469645018ba6 0xba475142858a02 0x168633b83070b23)))) (q (q (q (w 0xccc18f8dc1052e 0x38f427285011a5a 0x1404696833305a6 0x34b419983428bc7) (w 0x48c6df460185a6 0x180427e8191032a 0x12542fe8c75083a 0x2c8449e8365091a)) (q (w 0x94c2f185d313c2 0x64627285011a5a 0x6547598fb7034d 0x3e0427e81d30256) (w 0x12bc0c88eb716c2 0x27841b28495091a 0x16cc2fe83db0ac2 0x2c842fa85e30b6e))) (q (q (w 0xce4129824d050a 0x24f4696831f0666 0x6462e984e50a02 0xba40d3c1af0ffd) (w 0x1fb2142cd2d0672 0x28347434495835e 0x150c14b8eb31886 0x370433b8495178e)) (q (w 0xce4710831f0322 0x174c32c82850666 0x13960ef8d52850b 0x22f2280cb1f1625) (w 0x349a2f1c8711fa2 0x22aa2fac87110c6 0x288c6e945fd9806 0x1a7c33787810eb2))))) (q (q (q (q (w 0x2084300c2e305ca 0x1d3411d85db10ce 0x18d2398c79b0ef6 0x3da231ac1ef04d6) (w 0x181c0e4860105aa 0x1cc419986550c3a 0x1d342e9823b0bb6 0x3c52199c79b0ef6)) (q (w 0x18e42e983331736 0x38f2199c543053a 0x21a2398c5d31736 0xb4c39883331736) (w 0xc9475943338ba6 0x1d6679887f70e63 0x22844e9875b0c01 0xba409a81c70436))) (q (q (w 0x176c19289f7060e 0x19dc14b85430476 0x1e6c3bd874d1b82 0x6445d183330eb2) (w 0x180429b87f88eb7 0x34b412689d305d2 0x1d643ad87e70fea 0xccc3cd874d0ef6)) (q (w 0x2e8c11d85db0a86 0x99c67643338322 0x181a3accdc31b16 0x1dec29a875b93b6) (w 0x274c2c847e78f36 0x388412683070fce 0xbec14b8d2d063e 0x370433b83330ba6)))) (q (q (q (w 0x13947108b5a849b 0x2e6c1268e3c89cb 0x174c169833309ca 0xba47a08758849b) (w 0xa140c882d311f6 0x26742fb841d1746 0x6461268bc70ba6 0x174c0c882530cb1)) (q (w 0x204a0c8c5d3147a 0x9360f381ef169e 0x5e2142c3a51925 0x6cc12743338682) (w 0x16460f682da89cb 0x29b23acce0d1af9 0x2223d2c9af0f4a 0x183c4fc40899c9e))) (q (q (w 0x2162307c7a50782 0x1c0c20e84270b36 0x15041e785ab1706 0xd9c1c1838d109a) (w 0x11a40bc84b51456 0x12dc59483b90c1e 0x2a5c402470393d6 0x1c0c063817901fa)) (q (w 0x1c0e23484fd0256 0x15842f98d3510b1 0x2ecc1e4884d0722 0x12dc248890f06ca) (w 0x292c30b8367074a 0x207c05380ad096a 0x13f41dc80510e06 0x183c23481791652))))))) (q (q (q (q (q (q (w 0x22742808364874b 0x124629f8b410b8e 0x3632280c5c71081 0x1cba307c4b702f2) (w 0x21547d88b630896 0x1514554884b10a6 0x109c211885916b2 0x6a40b784b7080a)) (q (w 0x2e0c0188b8b07de 0x161c2a286108e07 0x1f9e3078b5914e6 0x144a3fac54519f5) (w 0x294442887fd9256 0x183c3f387f5107f 0x1c0c4268b830062 0x297447e879b0a46))) (q (q (w 0x20fa3f3c179096e 0x21345c180310c1e 0x23f43cd85230e06 0x1fd60bc84b714ba) (w 0x2e8241fc4e7131d 0x1712431c44b0912 0x218c39786ef08a2 0x214c21687f519b6)) (q (w 0xfbc0d4816f1096 0x12dc0bc88fd14ba 0xc431c879b0ef6 0x3e1a2e2c7e71706) (w 0x218c39787f5873e 0x2d6441f889d99b6 0x1f9c42a85c510b2 0x2e0c0188703109a)))) (q (q (q (w 0x6a40b7884b10a6 0x23f452e83ef0c1e 0x1d3429184b702f2 0x227442a45c58f36) (w 0x6a40b7884b10a6 0x5e447e8a5d07de 0x1c0e3cd874d096e 0xc43f3c45117b9)) (q (w 0x20fe2a7884d12f2 0x21343f38a910061 0x22761b1835f0a9e 0x21642e88ad71279) (w 0x20dc351889d084e 0x1e6c291884b10a6 0x12dc52e88fd083a 0x30c449e489d82f2))) (q (q (w 0x216447e841d1197 0x243e25b81791dea 0x11ec1b28b151aad 0x10142a2890f0e5e) (w 0x5bc428884b10a6 0x216452e83ef0352 0x12dc0bc88fd1dea 0x11fc7d58b06935f)) (q (w 0x1a8c41f49db8912 0xc44ed872f12d2 0x23bc29183ef12f2 0x29743cd88fd0c1e) (w 0x212c429854f096e 0x21340d4816f02f2 0x1902307c85d0bb6 0x1cbc1d98489014a))))) (q (q (q (q (w 0x5bc425885310a2 0x10b41f7879b11de 0x10c43d684e1037a 0x217452e81a911fa) (w 0x29625b817910b2 0x20dc1d9c6a30fcd 0x212c4298031014a 0x10b43cd852314ba)) (q (w 0x216425b817911fa 0x12dc47e85c51af2 0x29642c81790a9e 0x366c62683371621) (w 0xe542178ba30f5a 0x23f42e280a50c1e 0x6a40bc84b7109a 0x12dc64389ae814b))) (q (q (w 0x139c5ac80a502f2 0xa6c0a0830c8c1f 0x1a0c0eb80e10442 0xe5c42b88370dde) (w 0x17842898b590036 0x23cc0d0803110b2 0x5c417b82f505e2 0x23f4425881d10a6)) (q (w 0x1e6c29185070a0a 0x19e436e8dd50d9e 0xcfc424818710ba 0x5e425b8a5d0b8a) (w 0x17fc4bf41a190a2 0x20fc6c98030907f 0x171429181a1100a 0x214c25b88510f36)))) (q (q (q (w 0x6860bc884b103a 0x18a41fc5c51b25 0x294438148ef8b8a 0x10a442680a5814a) (w 0x138447781bd0f5a 0x139c0d4883f0062 0x12dc0bc88fd0342 0x101405244298b8a)) (q (w 0x13f2052c1a109ce 0x216430788551c12 0xc4052884d1dea 0x148c0bc84b711e6) (w 0x10a40d4814d0f36 0x2962e281710342 0x92410582bd0dad 0x109c59d8d7d076e))) (q (q (w 0x1cec4d087410dca 0xcfc50841a192c2 0x6a419a86590f46 0xb0c3124429814a) (w 0xa6c0a086091bae 0xb0c6f280e08587 0x1bbc4b487830d06 0x144c282801b072e)) (q (w 0x23f452e85e108a2 0x6e3cd877b0a46 0x21445af890f1099 0x43c21488490036) (w 0xc45fd84df0c72 0x212c40e8853096e 0xf9c1b1835f02f2 0x2eec426401b814a)))))) (q (q (q (q (q (w 0x2941b18cdb135e 0x14d4542853509ce 0x1cbc244847f0c0a 0xf9c0b7884b10a6) (w 0x6c27380a50352 0x1dec0bc84b714ba 0x232c42c42c38f36 0x23f420e82c3085a)) (q (w 0xb0e0528179096e 0x6a40de817500c5 0x177a031c0a50676 0x23f403187ad0862) (w 0x5d60528179096e 0x14143bd84e91841 0x29743cd8313085e 0x212c4298cdb11fa))) (q (q (w 0x31ca19dc85702f2 0x15146ae833b1776 0x10742e488588677 0x1b8c4a98533148e) (w 0x313418f826f069a 0x172c5d289f50cb2 0xf9c1b1833b02f2 0xa040d1433b8c72)) (q (w 0x174432c8337189a 0x5e421388591746 0x31320d1c0a50352 0x174432c8e3b066e) (w 0x336c18944299746 0xf2c42b8d5d113a 0x31c2217c0a50772 0x16f42e588571aba)))) (q (q (q (w 0x10bc340840310aa 0x21342148859085a 0x1eb402f841d0346 0x21440ba84b70676) (w 0x2940d4801b0586 0x5d60bc84b711fa 0x5e440e88530341 0x13a42d141a385f6)) (q (w 0x29746ea875d1742 0x18740bc85fb10a2 0x1a0466d88570b7a 0x216457481a3109a) (w 0x5bc1af83631f7e 0xff41fc801b096e 0x5d419a86590b96 0x1eb200dc0a50352))) (q (q (w 0x6c47e843100c6 0x5d419a8fbf10b2 0xd7c0d48179096e 0x1e6a00dc0a506c6) (w 0x30426e40638ef6 0x37ca052c11f024e 0x259c29940c18646 0x5d60168126823f)) (q (w 0x21642c185651ba1 0x37520d1c86d0ff6 0x102c47e41a992ea 0xcee7c489268587) (w 0xfe67bf8aa91721 0x32d2205c271123d 0x40432f442983ce 0x10c413e85e8885f))))) (q (q (q (q (w 0x12f428684a08913 0x1596406881b09c3 0x3164239848d0c92 0x17160558447018e) (w 0x2ac08280211f79 0x106c2918f1c8b93 0x31c2e283d70f36 0x172475c880d088e)) (q (w 0x3d43248fbc8b8b 0x17262e284a9091a 0x12065fe89190901 0x206a2efc90301c5) (w 0x25e41d6897d00b2 0x11dc70989010bbe 0x3bb41e683d706ca 0x1724240881701ea))) (q (q (w 0x2ac2548c3d0dfe 0x12b420d85c5095a 0x4fc39345c58b8a 0x1edc3d78efd0b93) (w 0x441eb833d0bbf 0x17ee22380690772 0x18264738a6515b9 0x30f420d8cf10bf5)) (q (w 0x31c05585c50952 0x17262e488e88bf7 0xb7c5b4860900c9 0x2ac20c891708be) (w 0xf5c2fd84a9187a 0x384a307c41b00a2 0x208c2e4883108ba 0x183c3e5819f067a)))) (q (q (q (w 0x3d420d83b90bf6 0x111c06384a9187a 0x3eb20cfc5c50156 0xcf4017879b0a46) (w 0x111c06381050042 0x192a082c19f0156 0x10ec79e848d0b32 0x10642508917087a)) (q (w 0x1e6c03485230022 0x7740ed81d9088e 0x4140788951090e 0x67c2e280ab018e) (w 0xd8c385815c820b 0xd920aec47308f2 0x244c2a28a6508c6 0x5742b889cd136a))) (q (q (w 0x2ac082857103a6 0x5f2082cc3b033e 0x66467880571492 0x1440be415d96c2) (w 0x123c0ae443b809a 0x307a0aec93308e6 0x229443287f3044a 0x1a44367897509ee)) (q (w 0x177a2cccd631aa2 0x166421d81bd00d2 0x111c06383b907b2 0x123c2e28f4702ba) (w 0x67c082833d08e6 0x414499841b0156 0x5760de8f00820b 0x111c19d833d005d)))))))) (q (q (q (q (q (q (q (w 0x4142568367018e 0x1eec77087bc820b 0x1fc4324419f8f5a 0x244c0838b8b0b33) (w 0x414055810d004e 0x244c0838b8b1206 0x414055810d004e 0x138471c881a820f)) (q (w 0x4140188447018e 0x1b6448b4107820e 0x244c4e68107087a 0x2ac0868027136a) (w 0x240c2b24107820a 0x317c25044e1818e 0x22d465845c5897a 0x141c09e8139108a))) (q (q (w 0x368c27884f7097a 0x249c38f87290942 0xee42708013018e 0x43401880270836) (w 0x11e44818447020a 0x4f6055810718b2 0x240c09e85c51155 0x26d420e84e1018e)) (q (w 0xc40838c5908f2 0x111c08280ab021a 0x117c2568e12820f 0x1a4008410d820e) (w 0x3cc20d83d90dfe 0x43408384ad0156 0x35a45498d70827b 0x220d8c2ed0362)))) (q (q (q (w 0x29c414382191986 0x1952176c4930362 0x16ac14382191ea2 0x25f417681b10c1a) (w 0x9400f810d018e 0xd941d689c50836 0x26a422f84ad1226 0x2ac082813d0206)) (q (w 0x179200fc1070952 0x16f42ba876d1246 0x1cfc2d9876b0cf2 0x359c0e989e1179e) (w 0x7640ed81dd11c6 0x2ac5d680f31b06 0x12a4256801f10b6 0x2f3c0b8410d820e))) (q (q (w 0x7c42d8105021a 0x7e08384a9095a 0x7a086c72909ed 0x273408384ad1392) (w 0x41a00fc107095a 0x2f8c3e1413d9216 0x14dc68085731742 0x1d3403487bd033e)) (q (w 0x237452a81ef0f36 0x325c25484471c46 0x151409e83d71876 0x41c2348105003e) (w 0x41c22e84ad132a 0x41c22e84ad1c26 0x2e8430e8a82833f 0x1bfc409898b1416))))) (q (q (q (q (w 0xd9461d8c97033e 0x151409e83c907ae 0x2ac223846908ba 0x251209ec01f020e) (w 0x25c438e419f895a 0x7bc16d41b18a82 0x1b1c06381b10516 0x7c40288131b82)) (q (w 0x192c40d41b1820a 0x7bc7708d010ae6 0x2ac40b81b1175a 0x1e6c3a688150952) (w 0x4f408288051026 0x168a0d8c01f020e 0x2f446ea875d13fa 0x86640a8bad1316))) (q (q (w 0x12044e289a90dfd 0x204c0d8821908be 0x7c08384ad0156 0x299454841b1827a) (w 0x86625684191876 0x20dc15b83030d79 0x13dc27882db0136 0x370418987290d8e)) (q (w 0xeb45df8535124e 0x2a440f383b9072a 0x2044223860911c2 0x86422f880f1012) (w 0x201409e80c708be 0x106400f8815020a 0x41c0d884ad0952 0x325c0128c7e8433)))) (q (q (q (w 0x4140d882190a8a 0x2d820d8c01f020e 0x358a10cc1990876 0x106a143cefd02ba) (w 0x1f2466442ed8876 0xbb46a88bdf09e6 0x2924143819902f2 0x40c49386750e52)) (q (w 0x6c422380c7000a 0x12b442d848f0156 0x414083813d0952 0x1e6c14b8738850f) (w 0x1e1c39688230a6e 0x12b46cc885a85db 0x7c181c1070952 0xc0a143c13d050e))) (q (q (w 0x396a181c01f027a 0x106458b831f087a 0x19e436e8a830cae 0xa1c1818d59080a) (w 0x216c5d68363091e 0x12b425481050156 0xa1e00f8107027a 0x1d43d88e191f2d)) (q (w 0xbec01e8a5500d2 0x13419a81828607 0x2a5c363830311c2 0x54c0ae81531b82) (w 0x40c08381b1018e 0xa1c0558105000a 0x2a5c36383028307 0xebc09443039b82)))))) (q (q (q (q (q (w 0xc0c0e0841915ba 0x12a406381831c26 0x12b4143845f0362 0x4140028103020e) (w 0xaa42b741838156 0xc0c20c88f103fa 0x140628e1303c2 0x3eea154c45f0902)) (q (w 0x30d420d4303863e 0x1204181818100b6 0x3ac202dc15308be 0x45c154805b122e) (w 0x12a40638183022a 0xa1c22f81b1095a 0x4140028103020e 0x19d477e405b8156))) (q (q (w 0x106422f8917124e 0x6c409e80c700b6 0x16e08384ad050e 0xa1c22f891719e1) (w 0xd9202dc05b020e 0x24b41e6804d1d22 0x12b402d8418809b 0x245c026405b820e)) (q (w 0x4f400f819e809b 0xbb200fc10700b6 0xd0400f405b93e2 0x128420e811e8207) (w 0xc40848421136a 0x40c0558447018e 0x2ac4e08d44820b 0x41e00f80fd0206)))) (q (q (q (w 0x5c40558b6912ad 0x5c208ac1030a82 0x15143068add195e 0x40c08a897918fe) (w 0xf6400f84a901fa 0x240a083c10707ae 0x9c08284870b32 0x40c08380ab0212)) (q (w 0xd8c1e48472820b 0x4262fe8870820f 0x76c0ec81dd165d 0x2ac1ea83d908f2) (w 0x7c08280ef01d6 0x128425e8108822b 0x1924493871f0e52 0x123419f81930876))) (q (q (w 0x2b6c23983e3091e 0x40c0188447018e 0x7c08280ef020e 0x1852083c1150156) (w 0x74c40f833f00b6 0x16c3f8862680b7 0x28b419d8f3d06ce 0x76c0ec874b03ba)) (q (w 0x45408383d709f2 0x41407780eb0062 0x7c0558447018e 0x65427f405b8206) (w 0x31c19d4105803e 0x12b40188367088e 0x16c20d8103020f 0x1e6c14b8c9c80b7))))) (q (q (q (q (w 0x7bc063833f1046 0x2ac081805b02f2 0x245c3b74109803e 0x74c3a5805b111e) (w 0x1062084c1090156 0x41e0848103020e 0x27c4084c3670675 0x41c3968c7f0062)) (q (w 0x74c0818447018e 0x1c7c08541078156 0x3ac018824f124e 0x7c223810701fa) (w 0x41e081805b02f2 0x2a0a085c4e500b5 0xf6421d8eb7087a 0x123408481990836))) (q (q (w 0x31c2398363091e 0xc408380ab088e 0x16c00f810b01de 0xf5c082405b8206) (w 0x4260848418820b 0x3bc018810500b6 0x111c06381070216 0x12bc00fc103003e)) (q (w 0x4165bf8a0e80b7 0x368a083c4a712d5 0xc4a085c87501ba 0x4561aa8351044a) (w 0x7c788411f90be 0xcfc404413d95aa 0x21cc08f807b0307 0x10f403487b08327)))) (q (q (q (w 0x4f20cac8090be6 0x161c0ca419f9706 0x37543ae8be90b7a 0x22020c9c59f0326) (w 0xcfc0c9819585d2 0xe1c48988f28327 0x64c08f41b1827a 0xd4c1aa89e68327)) (q (w 0xaa603d8872850f 0xb2e1a983510595 0xcea031c063050d 0xd4c1a7828781ba) (w 0x4f45fc8b5885db 0x21ec1768875070e 0x2ef2176c2a90326 0xbb40c143038f6a))) (q (q (w 0x14fc0c88cf68307 0x171c0c9887b0306 0x24da0c1c19310f6 0x4f42e38b5917e6) (w 0x60e03181828327 0x20240c1833f10bd 0x18c42f418385da 0xbb644c855e80c7)) (q (w 0xd3c1aa83ad83de 0x60c1d68878875f 0x271a0c1c355069e 0x1f421d6c355069e) (w 0x21e409e84d705ce 0x1d34439810b075a 0x20243cd807b0a46 0x30fa0cac195067e))))))) (q (q (q (q (q (q (w 0x7e438543cd847e 0xebe1d788788877 0xd441a78cf30f39 0x11e60c1887d06a3) (w 0x382a031c19500c5 0x5a443c44818a7e 0x18c3cd874d075a 0xeb60ca811f10f6)) (q (w 0x121e1a9834f1129 0x12a629f8f6b18fd 0xeba256c4691211 0x220424388750952) (w 0x18c286887b075a 0x6540c182d3023e 0x2e0a0c1c47910e6 0xeb609e83871226))) (q (q (w 0x14fc09e89731775 0x143443d810b075e 0x60c404811f00c6 0xb4c0ca847910e6) (w 0x42e0d482ca80c7 0x217a0c1c35110e5 0x18c4258115067a 0xd3c67a411590f6)) (q (w 0xcf4425419586a6 0xda444041a980c6 0x27543a7831f1556 0x6941aa834f0f3a) (w 0x18c42583411012 0x47c240887a8597 0xb2c43c81a90306 0xb2e2318bb88307)))) (q (q (q (w 0x260a0c1c18310f9 0x1ec404434f88d2 0xd3e593834f10e6 0x23cc44082f70fa1) (w 0x2ca45f683cf1706 0xfec04487b086a3 0x26dc035802307ee 0x12d443983e10782)) (q (w 0x2b8408085930a82 0x20241a780631096 0xd442348b290306 0x2ecc1fb8c5c80d7) (w 0x1c5c3f483e1096a 0x1ac36d8c1101f2 0x18c4258b2906a2 0xd041a784690306))) (q (q (w 0x212a035c0631096 0x652044c0630682 0x1ae0358875097a 0x21ec43988d71779) (w 0x224404811f00f6 0x18c425833d0306 0x2e0a035c06b1102 0x406313890316ee)) (q (w 0x212c1a0810b1011 0x6a442f810b80c6 0x3752035c06b10ee 0x1ac1a98355137a) (w 0x273452d82e0823f 0xa2c031884b00d6 0x1ae0858877023e 0x31c081820d1439))))) (q (q (q (q (w 0x22440481a500d6 0x42c43b80631096 0x217c08588771c16 0x6a404488090552) (w 0x119c5dc4063822a 0x2262538cfc80d7 0x32a081c37d1791 0x1782065c0630192)) (q (w 0x17da085ccb316f2 0x2d9453d411592aa 0x3b946a7411f9542 0x6565c1864c8307) (w 0x2e20d4c86f06c9 0x10f44d440b988c2 0xaa64ad818e841b 0xaa21a7cf170941))) (q (q (w 0x3cac51242a9827e 0x25cc41943518b2e 0xe1c3d0803086a7 0x3e47aa435586ce) (w 0x9c41358b0a81f3 0xec458e43af848e 0x190c4e843fb86ca 0x19641888c4288c3)) (q (w 0x2f14230894d0b8e 0xe343af83b110fe 0x118629f800516aa 0x33dc1af829d1535) (w 0x21040e78c150eee 0x2f142e588a907a6 0x118429f886f07f6 0x1b746be8f9c87f7)))) (q (q (q (w 0x109c3b844678cf2 0x11e6138885d10aa 0x109c28c84830481 0x11e417482e51f3e) (w 0x249c4a9879d057a 0x1982120cec108ce 0x11e6031807900e6 0x1a32120c2411f39)) (q (w 0x12a60188487818e 0x323a270c1b91855 0x63a279c0631836 0x2bca2cbc0631c5a) (w 0x12ec01f81390032 0x11442f08a970676 0x28ec544459980c6 0xd922e2c5bd0ca2))) (q (q (w 0x3f3c44845c987ce 0x1c46e288368bbf 0x18c47e8a5d0846 0x20dc1cc85ac8be7) (w 0x2bba2fbc0630a4a 0x18c56c45fb95f6 0x182648b8ab88bfb 0x1c2a307c33f1cb9)) (q (w 0x962308025071a 0x3072230c33f102d 0x58c39f4625870e 0x97c619464b82c2) (w 0x160c436819b0ca3 0x5440ad81610256 0x1c6448485408337 0x2bc05680a70782)))))) (q (q (q (q (q (w 0x226c06e8a96814f 0x1a060cd84fc8cbf 0x694230469188de 0x1b5e02f89968d7b) (w 0x169a161c2c31059 0x13fc30e83b91762 0x1d8434084471966 0x3bac506879d063e)) (q (w 0x21b414b819b117e 0x388a36ccda90d22 0x37408446db867e 0x245c19f8817088e) (w 0x2164235889b08ca 0x32d2084c6db067a 0xb82368c0630da2 0xd0440b86d103ce))) (q (q (w 0x2ac458883d0122 0x22fc66b8eeb0162 0x1a44084886d088e 0x2c436c88588163) (w 0x1a040cd8d0d0212 0x38fa084c60f0163 0x22fa340c8170162 0x11941b246918a6e)) (q (w 0x65a11ec4fd047a 0x395c29846d98332 0x3314582827511fa 0x18c3df88b1107a) (w 0x65c0db81bb0ff6 0x3eca13ac2e305ca 0x3e7413a889b08d6 0x1cdc05882d30db2)))) (q (q (q (w 0x394084886d0cf2 0x1a047bc819b0d02 0x4261a086808163 0x3eea058c0b11a96) (w 0x6ec0cb419b835e 0x1fec2c1819b04eb 0x394660833f01ca 0x12c426b8f9c8337)) (q (w 0x66c1a080af1136 0x11440d1468181ca 0x229c17488c717aa 0x1c0ac812b0162) (w 0x66c34088590292 0xd046a341598682 0x1f7a0acc1590fbe 0xbbc279419b85ce))) (q (q (w 0xefc5818d248347 0x30cc12f8dc289e7 0x205c0d2833d10da 0x2ed471f468182b2) (w 0x289236dc159102e 0xb8456089710ac6 0x1c0e07382ab0dc7 0x137626e8a291471)) (q (w 0x137409181bd1c45 0x38c36d807b111a 0x39c0ac88171872 0x1a0418f8007016e) (w 0xcf42c144dd8e06 0x231a26ec68109ba 0x2ac371458385ee 0x13743ef85830a5a))))) (q (q (q (q (w 0x69432f40ab8556 0x56440b80ab10b2 0x1c4033843289bb 0x1bac6e2870f0b07) (w 0x197e0318505106e 0x12c2340c0ab1f39 0xb9c3ef84d701d2 0x216426e846d0d02)) (q (w 0x11b405940ab8156 0x11b603189b08167 0xa26ec0630ccd 0x18c335400380c6) (w 0x19ae031866c8ccf 0x1cba336c063158d 0x18c377468180c6 0x1b8e03189688db7))) (q (q (w 0xd72375c0630de1 0x18c330435d80c6 0x199603186648cc3 0x3122377c0631669) (w 0x18c5e546f180c6 0x1c2e0318c448e07 0x328a271c06309c5 0x18c4ec470f80c6)) (q (w 0x1c9e0318dea8e33 0x26b2397c0631b89 0x18c6da473980c6 0x170e03185c28e97) (w 0x14423afc0631cc9 0x18c150451180c6 0x1dde0318ed48543 0x3b8a0a2c0630289)))) (q (q (q (w 0x18c5f347a180c6 0x1f460318e628f63 0x104a374c0630dd1 0x18c2a8441380c6) (w 0x1c8e03187228aa3 0x11f23f4c0631055 0x18c685447d80c6 0x2d603180b48fe7)) (q (w 0x2fd2404c0631691 0x18c35f482b80c6 0x82603182088d7f 0x20da28dc0630a35) (w 0x18c1ad483780c6 0x18e03185fe86b7 0x20cc29a82690c69 0xb8c3ef84d709b2))) (q (q (w 0xcf445c885905ce 0x1cdc46f86470b1e 0x24943248fd70a5e 0xc7c19a89630ff6) (w 0x189c31c883d1162 0x397226cc4e706d2 0xb9c3ef80f31456 0x11a419e8859030e)) (q (w 0xf5c307446188c2 0x1184325873f0a06 0x3e72058c0b108d2 0x3e72230c33d1206) (w 0x118425b84d9067a 0x2c635e80b1114e 0x2d82230c1871aa1 0x67423e44d9830e))))))))) (q (q (q (q (q (q (q (q (w 0x47e002811e833b 0x326223ec1871de1 0x245c51745038536 0x17fe40b80690f7e) (w 0xc7c12489ff0d91 0x12f415e81110416 0x127c7c285e913aa 0xd9c20e8a21094a)) (q (w 0x106c20b88db011e 0xbc22382d307ae 0x1e6c29186790eda 0x118c0aa8b610bfe) (w 0x3784234833d0682 0x271420b411188d2 0x44623183d70222 0x17fe00a80d50cd5))) (q (q (w 0x44665581111305 0x183e0af89d5102d 0x183c03489d50f7d 0xf5c00286628c1f) (w 0x196418f860e8c6b 0x28bc46d89c5122e 0xf5c27d845d16c2 0x183e65581550682)) (q (w 0x704052838511f9 0x1e3c1528b610072 0xb842b38e0b1506 0x132c0f082c50d86) (w 0xd0400286530cae 0x29040178b5f02aa 0x106c462848d06c2 0x183c27d801f1bc2)))) (q (q (q (w 0x32ac1eb8111067a 0xe66558a2f083a 0x29606e86930ee5 0x1f0469185431651) (w 0x32044e2411187ae 0xf5c00284170cc6 0x15043d28de08383 0xe465581630222)) (q (w 0x1c042df83c4854b 0x21243358cef0626 0x336c42b88591aba 0x1d7406e80d5103a) (w 0x282418543859baa 0x215c6ae884919de 0x370433b812b19b6 0x32ac0b18dd50eba))) (q (q (w 0x9ca2b3c1110072 0x7bc33585771b96 0x21b443488211a0e 0x1cc43fc460f9aaa) (w 0x159c069860f10d6 0x2a5c3a68015070a 0x139c20282a50f36 0x7040aa812b007a)) (q (w 0xe465581630222 0xdd400a845a870b 0xc433487390e26 0xa54121871f04da) (w 0x249c65a87a50572 0x7bc6aa8a9f1f8a 0x204c4038817044a 0x20144088801102a))))) (q (q (q (q (w 0xb6a121c54109ce 0x7bc307826d8532 0x1f24434886b00ea 0x1e6c3a68dc10d8e) (w 0xa9431a84990316 0x704121838502f2 0xe401e84050222 0x32ac0af81630256)) (q (w 0x4ac3e48ede8223 0x5e406e815502c6 0xf5c08888e10062 0x1e520e0c0391956) (w 0x5540d6808f08c6 0x13c1eb824502be 0x13ea0d6c1111956 0x1dec3e085351942))) (q (q (w 0x355414b879b102a 0x6b40e088070487 0x57c0b1812b02f2 0x6b601c8cab07ae) (w 0xe4402812b0485 0x58c0af880707ae 0x236c32c41c19956 0x326418f828b1756)) (q (w 0x201c0e0804b1f8a 0x4440af81630256 0x2a5a0e0c3d71956 0xc4095808f1c8e) (w 0x32ac1eb811111c2 0x90e0e081ad0072 0xf5c121846309f5 0x21244ee8c328487)))) (q (q (q (w 0x111c3f880a51aba 0xd9c095800b09f6 0xc40e081ad0836 0xe41eb811111c2) (w 0x90e65581630486 0x4ac05284471211 0x7040d6841b06ce 0x90c01c88e10062)) (q (w 0x2960888cab07ae 0x2947e7864510b9 0x158446d8a5117ae 0x90c3e085b718b6) (w 0x105c018841d035a 0x13c08888e10836 0xe61eb80391956 0x74c01c8da91e45))) (q (q (w 0x1b8a052cc630072 0x226467041118cc2 0xe5c1f78f16835b 0x1db42a985e68383) (w 0xc22121c679196a 0x2a5a152c307008a 0xba1c2cdd705ae 0x1c342c143d78d1a)) (q (w 0x141c41b835d0cc2 0x14fc49a445b8a0a 0x159e07284e08aa7 0x16ea2c1c1a5100d) (w 0xd1c183460f9a5e 0x18d614b8dc10cee 0x297a104c20918e1 0x62461486458a4e)))))) (q (q (q (q (q (w 0x13bc19d41898316 0x191e7b888588317 0x24ec25b85730461 0x8c633c8ef51f0a) (w 0x258415e83a11519 0x192e36e8737069a 0x10c22684c70221 0x3744297853107d2)) (q (w 0x142439489531586 0x14c619b8c6e87d3 0x99c1388a731119 0x1af61408ea48d27) (w 0x17ac2f482490c95 0x1b2606486668bd3 0x197e54b865f1ee9 0xe64380c661106d))) (q (q (w 0x4e427688cf0032 0x1994342470d80e2 0x17cc26186e28d0b 0x197a389c0710e5e) (w 0x1ca420f8423084e 0x2fc1b2465f924e 0x1e3e2a686688e63 0x30cc10e82230e71)) (q (w 0xc266e086770612 0x1bd239cc72703ad 0x49423b47958cca 0x12cc5b584b48f83) (w 0x135c1748fc88f93 0x8c3e087f19542 0xd040bc80070f92 0x3f40cb8eb7029a)))) (q (q (q (w 0x3a6c15747c18332 0x1fc63f881789067 0x8c3f88089024d 0x2265b28c550332) (w 0x30223f8c2e902f1 0x1f0404484b309ae 0x65c1a08eb7029a 0x5d40cc80fd0d4a)) (q (w 0x22f2044c19901fa 0x22d418447c185d2 0x20fe174834705ca 0x212425c1791c7a) (w 0x212a42fc08d07fe 0xd0404484d70026 0x3f40cb812b067e 0x3bb4044c4e50332))) (q (q (w 0x3cc0ba8cf09097 0x5d604481991096 0x2d84678802d1d01 0x5d4044819911e6) (w 0x194a425c0891dda 0x3bb40ba88f307fa 0x1902439c0891096 0x15b42b986790f12)) (q (w 0x135c75484b703f2 0x18340448eed02ea 0x23e46cf838d096a 0xb3431b83390012) (w 0x3cc5b088730c3a 0x3f7c26b8ea9096e 0x3bb40ba84d112aa 0x15b6044884b19e2))))) (q (q (q (q (w 0x23cc2b683fd0cb1 0x22477681751096 0x2d842358b968113 0x15b60aa84fe82eb) (w 0x2d8404481751ce6 0xa5c1268aa28c6f 0x31c07a817900f6 0x23cc1b28037024e)) (q (w 0x29b405f8d150a8a 0xe40aa83db07a2 0x6640ba8e730432 0x33c45b08eed0112) (w 0x16520bac6370b06 0x2c94272424d82b6 0x2822cac1750332 0x9342ca815f029a))) (q (q (w 0x362a050c08902ea 0xd0458484d7035e 0x2840b580af09ca 0x13940778199032e) (w 0x5ae1a38eb282bf 0x245c20b41758256 0x16562e88d84849b 0xdc1b284031b0e)) (q (w 0x22bc3d84637810e 0x3f140e48eeb0ff2 0x196418f8dd71866 0x25541b283fd0b6e) (w 0x5d462a86371286 0x5e424a80a11a36 0x124028812b0682 0x3adc0af8197009e)))) (q (q (q (w 0x1260cc84e501de 0x27920afc4b70279 0x3b1a0bac0ef013e 0x18de0ba819909a2) (w 0x18dc3d8c09f1911 0x1ec231bc0490142 0x28431b8a5901de 0x23b43c346378092)) (q (w 0x7bc1a48767044a 0x1384396812b12ba 0x66452c868d032e 0xd261a081790112) (w 0x5d448b80530ecd 0xea0bac0a10692 0xee043808b0426 0xea109c0ef09c9))) (q (q (w 0x17c1af80890332 0x5241d5403b8092 0x3acc5ed8ec28293 0x5f40c2812b063e) (w 0x208c1a081790332 0x16f420a43498112 0xf943c38403044a 0x73c4118829178a)) (q (w 0x6640a4883103a6 0x29640ba80a10112 0x18dc109803b00be 0x5247a5403b8092) (w 0x19620bac1991046 0x7641a4819702ee 0x2240cc81dd03b6 0x5243d8417794b2))))))) (q (q (q (q (q (q (w 0x17c01d83fd02ee 0x12405082130332 0x5de52983648077 0xd9447983a9024d) (w 0x1384418809f1646 0x296405080890332 0xec02486370426 0x3214615876e8077)) (q (w 0x3fc07780890332 0x11da01dc0490076 0x1261b183ff0756 0x2eb41b189e10885) (w 0x2bc4b6409f88ee 0x27c1fd41d99a3e 0xce419b800c813f 0x1c144ba8c2303b7))) (q (q (w 0x27c5c98ccd077e 0x2ea40ec8e7300ae 0x10740cc8447094e 0x2845b88cf116c2) (w 0x2241c883671a2a 0xec77680f50746 0x2dc420e85ac813f 0xec1b38d150142)) (q (w 0x2e4c49b83fa83b3 0x23cc26b83fd03b2 0x3bb407a809f0962 0xe8c04483910076) (w 0x1240578476813f 0x76626b89028093 0x27e04f803b0685 0x3bb426b808901c5)))) (q (q (q (w 0x194c306890c8427 0x12417481790426 0x13545b08199096a 0x33c44aa84d71d52) (w 0x3bb447983fd09a2 0x12407a87f08093 0x135c754809f0142 0x12ba024c03b1dda)) (q (w 0x37bc0b5421388be 0xd2605f82130332 0x3bb458d89031c85 0x27c01d804910b6) (w 0x39cc02b83490142 0x160c6788b610112 0x27c0248b1b02f2 0x12ca1a4c03b1dda))) (q (q (w 0x27c024834901d2 0x1c72024c03b1dda 0x2245e781a501c6 0x10f448b88f3027a) (w 0xec7768cf1086e 0x24c1a140498092 0xec754803b0112 0xd2633786ea813f)) (q (w 0x252a1afc117010d 0xe4626b8b69120e 0x26644c48aa708e1 0x2241c880e9016e) (w 0x3bb426b8cf116c2 0xd940578e928723 0x3a405b89990962 0x2eb41b387488747))))) (q (q (q (q (w 0x59a1d4c4b10966 0x1d341d4811703b6 0x2e4c01a85370f36 0xe8c7398ab91d62) (w 0x2d84044839109a6 0x3bb426b8d9f19e2 0xec024809f0332 0x3bb426b89030142)) (q (w 0x2a9a04fc09f0076 0x9642ca439189aa 0x1ca43f043a98332 0x100c1dc89270e12) (w 0x12d468a83670752 0x4ac0578c1916e2 0xd9402f817d030a 0xec05081990722))) (q (q (w 0x27c4cc80e90092 0x2d8401d8cf1016e 0x15cc5c643918076 0x45c25843a98c9a) (w 0xeae05f84771d62 0x3d42588ec708ed 0xe445b080a10332 0xc7c75940f58076)) (q (w 0xeac0be81670256 0x160c02480a10332 0x2241c88e7300ae 0x5e401d8cf116c2) (w 0x12ac10940f581ea 0x100c2de89fa8757 0xb3409183ab06ca 0x94c5c9800d077e)))) (q (q (q (w 0x22c1228035006e 0x4ac027831f010e 0x6640be821902ce 0x2845b885830092) (w 0x15c04f813d1a2a 0x2d8404483911ce6 0x13e07a803b19e2 0x15c024819906bd)) (q (w 0x33c404483911ce6 0x27e01d8b61009e 0x66404f8ba903b5 0x33c404483911ce6) (w 0x3a5a04fc03b16c2 0xdc006836504ae 0x27c043808b006a 0x15c02780bd017e))) (q (q (w 0x6645b08cf11ce6 0x12401d80a10112 0x66408e404f8722 0x15c0248cf116c2) (w 0x2d8404483911ce6 0x13e01d804f19e2 0x13c043803503b5 0x2d846788e7300ae)) (q (w 0xec04481990722 0xee01d8eed0092 0xec0cc81530891 0x53c05b80b28093) (w 0xec0448e730fb2 0x122027cb611dda 0x13c5b08cf1066a 0xcb40bd40498076)))))) (q (q (q (q (q (w 0x30b41ee404f817a 0xd9204fc035010e 0xac418e40a186f6 0x8b407ac33d0167) (w 0xcc46458e7302a6 0x2240cc81e300ba 0x33c45b08eed0076 0x13c07a405d8092)) (q (w 0x12419a81990076 0x3bb45b081530016 0xc447cd40498076 0x2d8401d81530092) (w 0x3c01a8fa28093 0x124739814f009e 0x3bb401d80890332 0x12602e8cf116c2))) (q (q (w 0xd9400782a70171 0x3a405b8aa7006a 0x39cc4798fa5029e 0x174024805700be) (w 0x6647768b6119e2 0xec19f803b0112 0x1261738d448077 0x135c4b88b690961)) (q (w 0xba4173876b0f96 0x7440e9881f029a 0x207c0dc8049032e 0x15cc5bd40498682) (w 0x14d42db855b07be 0x64478185c7046a 0x3bd43ef404f83de 0x19344a584b70fa6)))) (q (q (q (w 0x85442f405d8076 0x17479c82170c36 0x3efa044c03b0482 0xc243e48743063e) (w 0x14c42a38367055e 0x15cc50b855b0aba 0x2e63cd874d03de 0xd1408085e30a75)) (q (w 0x37e418487c90d42 0x157446a854706ce 0xba40f7854f0ab6 0x1d346e086bb05ca) (w 0x252c3ee40e98f36 0xc241a28fd112b2 0x13c05c80e90a92 0x153c09580130112))) (q (q (w 0x370435d82e505ce 0xd04352879b0e9a 0x3f40cb814d067e 0x47a027c0490372) (w 0x26043e685b716b2 0x357413381a30b8e 0x370c42c821b043a 0x214c40e89d51866)) (q (w 0x462044c03b109a 0xc8c0d187cd005a 0x213440e88530112 0xd0401d804f10a2) (w 0x53409586a5067e 0x1240dc80fd032e 0xc7c1b48ec0809f 0x22044c3bf1f8a))))) (q (q (q (q (w 0x107445f8d190d7a 0x222c47e8ef517de 0xd0401d84f70112 0x12dc49387290256) (w 0x6e40cb86a516de 0x3f41c684b5088e 0x344418f899a8113 0x22445288fd1f8a)) (q (w 0x12dc3e484b508be 0x1a9401d8b6f071a 0x3f40cb814d0256 0x28247e240898372) (w 0x22dc11284150173 0x53404488891146 0x1a940dc81970256 0x171c12040e981fa))) (q (q (w 0xc2418f865906d2 0x2fbc5d280090402 0x2f3207ac0130076 0x2d4c2a1821b18d2) (w 0xfea07ac8ad01ea 0x3a407a838d0f92 0x4ac0a6804f0682 0x3f435281b9032e)) (q (w 0xfea074c33f0092 0x21545b780890036 0x3f4027834101d2 0x172c420404f8092) (w 0x249c1df810c8113 0x12d4012844710d6 0x219407e838d0f92 0x25544cf8da0804b)))) (q (q (q (w 0x2fbc4368e2f0202 0x12d425b848b0342 0x20840b7803b0966 0x240c12040e990ce) (w 0xd9402f8087087e 0x6e401d84a708be 0x8c1a080fd0d4a 0x14d417640f58706)) (q (w 0x3a41b380f5126a 0x2184012886903de 0x65c095814d0d4a 0xd0442481b901fa) (w 0x2f344c383de81d3 0x150c1b38023197e 0x21a40f780e90f92 0x13c4248861004a))) (q (q (w 0x1a940cb812b029a 0xd040dc804901fa 0xb140bd4025867e 0x9407b84e08093) (w 0x13e0dc80c2804b 0x1932061cd290c99 0x30c04280870be2 0x29641a08d7a81d3)) (q (w 0x3bc02740f5804a 0x3a407a404f94b2 0x3bc02b80050372 0x3a6012804f14b2) (w 0xec0c0831f08cd 0xd040dc814b00ae 0x21451981da81eb 0x3a40c080f50186)))))))) (q (q (q (q (q (w 0x52c02b80ef009e 0x6e4012800514b2 0x20940568060804b 0x13e0e880a30546) (w 0x18665a803f0e1d 0x99c1388d77117d 0x12cc4a484b4810b 0x66409284728147)) (q (w 0x14b44d940c38076 0x3a65c9834110ae 0x3a207ac38b057d 0x30c1a0833f1066) (w 0x1fe40cc8fd9029a 0x3ac59e802d035e 0x269a061cbeb1726 0x30a074c00501ea))) (q (q (w 0x215c7ec812b02d6 0x2fac19f886b0682 0xc1a061cb930332 0x19a46fc821d05aa) (w 0xb94171834708f2 0x1b3c0a080f58d76 0x3d207bcdc11baa 0x222c6e08dd50d9e)) (q (w 0xd0442b833f10d6 0x3f641c88af1726 0x3f46bf83471011 0x222c6e086c701ee) (w 0xd0442b88af1072 0x3e445c9833f10d6 0x21a07bc8a50076 0x57405f8117122e)))) (q (q (q (w 0x52c02b8a5901ee 0x2e4c0cc80c30f0e 0x2fac59e81af0ff2 0x12f469e88c281ef) (w 0x45c2508365010e 0x13fc0ae844707a2 0x3a6452c80c709fa 0x249c38f814b00ae)) (q (w 0x1fe4061878701ee 0x3e445f58b3d035e 0x159c01d8b930332 0x2fac59e81af0ff2) (w 0x3cc51540c39726 0x2a4c79b871281e7 0x2a5a07bc6790e6e 0x1c24283870d0e26))) (q (q (w 0x109c49384c711f6 0x22bc41c888b1dea 0x28b207ec8bf0186 0x8742e1410d8256) (w 0x1b6c3ab8580822f 0x47609c8a968233 0x47e00b801904e5 0xc4a091c3570789)) (q (w 0x3d4a022c045008e 0x14d45664047840e 0x54e1918f608297 0x17ea0aec3230699) (w 0x2634320416b8a7e 0x145c0318c2e82f7 0x5f6114866080c7 0x6401f83ef069d))))) (q (q (q (q (w 0x2a5c52e871f072e 0x228447e8927105a 0x7020c0c5e1105e 0x297447e8887104e) (w 0x2a5c01f80190586 0x20b4493871f0942 0x1f9c35188368033 0x23f438f8513072e)) (q (w 0x203a0d0c92714ba 0x2034409880b0f3e 0x646a1882c8347 0x76e28e86608383) (w 0x2ccc211850b1f51 0x23f406d85230e0e 0x220c3cd879d14ba 0x114443241e386de))) (q (q (w 0x31847894207852e 0x85649387291d12 0x1cfa10bc0dd1eed 0x17fc3f441098212) (w 0x8660d085991d12 0x249c10c87290a39 0x228c7d785988453 0x22e2116c813106a)) (q (w 0xb02122c8891dea 0x4fc11442578db6 0x228c4c288b710d2 0x76a151c813106a) (w 0x39a441b80d501b6 0x206c461884508a2 0x12f453c8cbd11d6 0x18a0edc02f0976)))) (q (q (q (w 0x229a153c8a51072 0x3402157c83d00c6 0x1b6c15788f90582 0xa9c29b88630fea) (w 0x23f41f7879b0e9a 0x68445142b194ba 0xb0621688fc857f 0x862161c48514c5)) (q (w 0x249c3948ca50bf2 0x11446ea87790d1e 0xb3406e8598859b 0x37543bc824b0d1e) (w 0x1e82166c03108a2 0x1e8442e42ed897a 0x305a184c85510a6 0x972196c62f066e))) (q (q (w 0x22f42138fa906de 0x97644888ab118e 0x2562198c9a30ffd 0x5445ae434f8626) (w 0xd5e23782ab01ce 0x1d1a1afc0891715 0x22d21c1c53b0cd6 0x102427a438d9cea)) (w 0x30dc690439191f6 0xc7c19b8339069a 0x3ab9d7a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1805962143481282566),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(12,7600454922966447415318),(13,119309226369078),(15,14161666199),(16,136903090692231),(18,118208171581585),(23,14362820694),(24,14362787926),(25,75264524642104469267742834),(28,14698537099),(29,1761313),(34,58830448975883),(35,20267221033),(36,54710497992602620552970380),(37,1040418382992457758),(38,64080706283422559432220811),(39,61964200569817425712857222),(41,936862535705043083),(44,66528037437472),(45,972895730905170071),(46,9187559540175704539160),(48,255045873156956282998569000978),(49,284756435538831614969550995487),(50,1117019163707261062),(53,1121520566324584562),(64,113811735502881),(65,136904768585927),(66,8634121175418805239857),(68,136904969920626),(71,1040451924674601105),(73,126456119214201),(79,38884340944657124315997140106874069132),(80,968390482010407111),(81,118211393142934),(82,1058466322848497798),(83,8486488680432690946162),(85,1080944732324888602),(88,1080982120619196528),(89,465521978768795551508016021619),(90,386577386038335467288713005502982875488282),(92,59930564845594),(93,842272646859301011),(96,4125801216374089959042716460785138797541392418),(97,15704342561),(101,15089589791725851959306),(104,8855256894083166822423),(113,1117024664419754118),(116,8634116677870652891271),(118,8006805772276635861106),(121,968389382498361479),(122,8783060814951904854053788800262162),(123,20106601902536183836185964700751888415),(124,8523382168583600005267),(125,986400482003206258),(126,594281948618033539961770663967),(127,10201727009),(128,136905372655730),(129,8671010162719537586375),(130,1085496717980836020),(131,1035947225468428422),(132,8855423544313554976880),(133,75259875432023019672190998),(134,986336702744453142),(136,247613398103517339262421909510),(137,6715331001493094449206),(138,1085497266796888209),(139,32947139713123221101830187),(140,277330306866276262777314672680),(141,16107610289),(142,409845160357314579),(143,63229100089351),(145,12175256455500754657290),(146,7859263322892843270280),(152,409868250168680467),(153,136904701452441),(158,127008090284239),(162,143611321533501596293037899782),(164,5903674262249740066956),(165,1612416774937829446),(169,50180425894266592825286160888082284578),(172,131952066846832),(174,1441184319573172256),(175,127008023109721),(178,8080619762471717273746),(179,539798683504857145659517730962),(180,136904970133618),(181,8892389116448660373618),(182,539798683504857145659517665418),(184,16644489368),(185,9150404803113427607606),(186,460561755208399362740095238177),(187,968390482211733654),(188,12214255649),(189,62476170260689030679289810233936191522),(190,117571983826490480880926726),(192,65890700316498841330507798),(193,8486430115495794229287),(196,12618090910408098717727),(197,3357699275819103510550),(199,1288047087694594070),(200,16174653495),(201,8892389116448459055219),(202,136904768676044),(205,131951596798007),(206,3689758674745876013085),(207,1121523315238363340),(208,284757040333796326963105349664),(209,569518312424578215683681878046),(211,136349911810081),(212,1017931726977564786),(213,136905036882101),(214,517972787999858726),(216,127008023109785),(223,62870636653084270002315400),(224,69520835398016671355764758),(225,80273610948643),(230,91819019944070),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,269902968788146322503121567778),(235,14905419600110310195234),(236,136903627317362),(237,3858418243584369850074069435291900915433021472),(238,99515601338502),(241,2332732150294427396269865938714655),(242,194621209362531),(249,10847144912192706764806),(254,100066833784966),(255,2332724718724998253256490438705158),(257,72542080031429107800686726),(258,7302553858654636807934968194465862),(259,65893319875754501448589363),(260,284758551601791832739608313890),(262,1085485721588998279),(264,9187559539076192723097),(265,972895731307823218),(266,19109802600157536914418208596308410374),(267,93695994163116321102151711),(268,156546838469044242619863246397053558013962),(276,1282438506718238404850092983708352096428613658),(277,10994736881380184383498),(278,4665494005708967104870681561120800),(279,104576031409769848825667615),(280,47756739199269914879983646),(281,1058470170803527819),(282,102266125508746),(283,128655344107691),(284,8634013069236539310216),(286,71032472540144030553628787),(288,9150666050928169631776),(289,4169450606049607680042),(290,8855473096551423475744),(293,1666451723256750181),(294,116562125734033),(295,10200817688),(298,8855374001421468041352),(299,35364769950886800243654695),(301,113263322300587),(302,479174403896440060133177216280121915932759),(310,11437499269896189689875),(313,517972787932479526),(314,716157013416132753),(316,960738189015586722443776229393),(321,1085494517749620880),(322,127008157278374),(323,391858252256043039),(324,136905372664015),(329,9150670554527931367533),(334,132506923581613),(335,11289920813158069854226),(336,34456525915544701768908806),(337,318542515164903073180556016228830370447392),(338,1414163272303001611),(339,4746623623872147779076075104239647),(340,27505276271257128777539606),(341,100617327632498),(342,102816350888050),(343,4868318081494279162548643126575135),(344,2676407964343030116844429865338118794683613215),(345,837768498751094899),(351,4665493985457393523427696423059488),(352,62128313147424),(353,19441987904646748472609581715368853510),(356,1482931),(357,1121520566727778418),(358,36225803781362843976263949142540419103),(360,12684501024),(366,74961407666921881160179847),(374,36574212409954727765925920),(385,132506923524303),(386,8783244030076981202545581972733975),(388,614087779435304772843621236768),(393,58830449360938),(396,136904701575369),(403,136902889119858),(405,6107562013),(406,1085496714960543858),(408,5801383212056397883288890477117471),(409,10670751777),(413,47834259308566),(420,247613398103517349159771635746),(423,9150639002934877700138),(424,9187532508679248216178),(425,9187496482084474241138),(426,69823103931107737904537631),(427,8080498149338524049522),(429,2028461336663004930983957629059078),(430,1769969634775760968),(431,1121525514395394162),(436,16711647346),(437,136903694844104),(443,12027664488512367419398),(444,12027736546106405347334),(449,34458297014635613919461382),(450,2213875031461878554650),(454,206724829847640),(456,12765561280205808730138),(462,127006882013353),(465,534855084113506856820693688465),(466,986406528108871734),(468,136903694098512),(469,792356587435848599388837314592),(470,136904701567183),(471,490934144315301922),(472,1058472920589369458),(473,7890704121567751854611087714009160),(474,136355549880457),(475,508963938403745824),(480,1017933926738837618),(482,12175256455500821782538),(483,12175328513094859710474),(486,2150183024433192946639856491315210),(491,1040445325859536982),(500,4783674560860089303767178743128946792175124486),(505,1040449725651321031),(508,9187564043226314358990),(509,1058472920454709362),(512,986406529921564786),(517,1360149216785522730),(518,614091105900292572028767182986),(519,124258908258418),(521,16616546745664767841152858179516841990),(528,136353804386393),(530,544997682620997665),(532,11207573546),(535,8043748803868984664179),(541,8671010155020405497970),(544,1085494517279621265),(546,1080983221473689744),(551,12765664863547799822410),(556,12470512451469814947858),(557,18611220412233540745869475321911328774),(559,118211795902578),(560,981886983817388059),(561,120410819158130),(563,1117024661197520928),(564,120410953375858),(566,32342455257716895141478406),(567,120410684416114),(570,963886882650996851),(571,981901281160478835),(572,213860313481234),(574,7600896313663080882198),(576,8671010166567828144242),(579,127008023109655),(580,202317723697169),(584,1085496718316494962),(585,136904970092658),(586,102265050841121),(587,968391028410359922),(591,1540279456911474758),(592,1540279456911474710),(593,1540279456911376406),(594,1540278906820018198),(596,1040445325590577175),(598,1058466323385409650),(608,9187518998982964994201),(613,134152902312092),(614,1117025214175772877),(617,9187460451637516640371),(620,10469253151),(622,1787947744971800582),(625,930967483754975380807849967688),(632,1558296054712647754),(633,901329760518984575620118863948),(634,1558296054712582170),(635,1558295504352788506),(640,136905372819570),(641,517972784979329043),(646,343),(648,4243201546945994940445),(649,12618090910408166268998),(650,1585333594590093344),(652,1585329197416046624),(653,52174227224088951577941800193437548550),(655,4243233078744013463607),(656,12618090908207934595091),(657,3449175),(660,573055446647536724749984978595671617896482),(662,136903291977842),(663,193520221224992),(664,132504574402717),(665,193519952724000),(668,194620672491619),(669,194621209395299),(670,842260002139848737),(671,129208120270962),(672,15705358563),(673,15436898419),(674,15705333875),(680,247611886318976968973818789919),(681,71032915243979706371031154),(683,569518312461471699435135221875),(690,9150548917747116654614),(691,716158662683549841),(694,120410080518283),(705,102265185058849),(706,891425031574052344718489354278),(712,1396146124410241031),(713,968389382498607239),(715,122414291183437625738649622),(716,2332729671694228797331117286088726),(717,9150670557827942711496),(718,9187564043223227007144),(720,1072131036055869354087543136306),(726,481935193277063238),(732,1062978719843696715),(733,1058470170803470504),(737,4021867640762111950892),(738,13577925164862257635407),(740,14228717645),(743,1058458625931321514),(746,1121528812594897041),(748,74962256307208068395270259),(751,9150512849917301080096),(752,517963990832963606),(753,747790745615525802462866235440),(756,560846487607681651635434110030870636412960),(758,517972787932512298),(759,1121528809910419486),(761,2028466292051599846406918072688663),(762,74961444560395731504414752),(763,117269752556261899925921871),(765,1085496717980942542),(766,2028456387322359838346022978994186),(768,503677388429974213412066381604505008832546),(772,1058462474557333643),(774,134705409843314),(775,1058456975187476648),(776,1044962122311057585),(777,134155586912370),(778,134155586650226),(779,134154512908402),(780,1017933926604693618),(784,549957784193497929607120731413282958934050),(785,113652751966364216383438932),(786,74962256293718162717466831),(787,16712114290),(788,136905641074802),(789,9187564044872695849074),(790,16443416690),(791,16443154546),(794,517946396431958049),(799,9150670554527864299720),(802,4243161013453393764378),(803,8855274924974552252467),(805,68457675951881792599749365216173113376),(808,32989308657690),(813,72846488553444473883279498),(815,19109680905698101652654307808546906138),(816,1751918947952836614),(817,1035945575932575878),(818,1769933346462318598),(819,1823976541990764550),(820,14315123789751604543522),(821,1841990940500246534),(822,61146942257474661218891842470466420808),(823,15089887040847405711394),(824,3449143),(825,508966136822857760),(826,3514655),(827,3547451),(828,413),(829,3186959),(831,3318031),(832,30226576990133590396829724),(833,3186967),(834,212942008510136900825406062598),(837,3514653),(838,127008023109782),(839,203417369329699),(840,8855491060922825105507),(841,9187518994584313643057),(843,136905573982361),(844,132506923581626),(845,14499591230488700059682),(846,14647165183078376472610),(847,14794739135668052885538),(848,3187043),(850,118211392749703),(851,2069053383902744706177133699153926),(854,1010270902122921203043815292947),(855,11031603344631304355874),(857,1639371844329496620),(859,3481903),(861,3547439),(862,1085494517749325969),(863,143617366974359995321851920390),(865,16711876789),(866,136350045495326),(867,3547447),(868,122404993754203550075928582),(870,3383611),(871,3416379),(872,30225064140921472513466386),(873,1927573629823090714),(874,1121528813870399654),(875,61964384938171274156474513),(876,87421510402081),(877,1824012830304206920),(879,2213875027614258954266),(880,15772434605),(881,1747451636638908488),(882,3547457),(883,3219805),(884,145657469609199642671983077534381105168402),(885,1837523629186318408),(886,3318087),(887,1012735900393213761052850970642),(888,14942272545964605792262),(889,3318091),(891,80273610948709),(893,3187019),(895,711649014735487006),(896,247616118740013794389351546886),(897,19109802627393729415829663466943430688),(899,3481935),(900,3514703),(901,15089702383366206349318),(902,55497297295264956514134079960275738651),(903,31133529438102815655477258),(907,1017933924591100018),(908,50180385232885341968700090921890496518),(909,391851652568793113),(910,136351656951838),(911,3514711),(912,9187383856355165241489),(913,297135835857889432578000748568),(914,113261912768566),(915,222653386579986),(916,3514715),(918,1035908187906162790),(919,14351814606019314769930),(920,918844285683703957),(922,74962256302719860588355732),(924,30225064149929771279835154),(926,4169432585602509176864),(927,1080944184179867760),(929,118211795632242),(933,14351832620417824284678),(934,3449191),(935,3481959),(940,508966138500579360),(941,1666461612217483314),(942,3416427),(943,1837523629790265373),(944,3481963),(947,968390482010407057),(949,1116972981198831736),(952,544997684231667760),(953,10551929453568162258970),(954,1657386792527913033),(955,14942272559708702466054),(956,3416435),(957,3449203),(959,1035945575932018763),(963,1053922586415644778),(965,193519952723999),(966,29922832695026112912244742),(967,14315200350945269841954),(968,1062974317032202355),(969,2028466291749516060052333485178886),(970,1472695771055865862),(971,3039553),(972,120410818732179),(973,420),(974,424),(976,36574212409954727765934112),(977,1067473522573025395),(978,8338914727845095194738),(979,104575441104955036557066263),(981,9150548933140145455136),(986,1085496717511106767),(992,136354877718583),(994,6936754982421794078859),(1000,277331515976455218006417620998),(1002,1062978720179241074),(1004,842271545871089778),(1012,1837523629521952844),(1017,34155844131274918505881634),(1018,13208332681419567013961),(1022,103370832354893808502767703),(1025,15436406921),(1036,7969898747490334834823),(1039,819735405792378934),(1041,837749804301860922),(1042,98968060395688),(1044,927821796849270862),(1045,2028387050589462625693412484128774),(1046,48384350666774),(1048,981864992377716826),(1051,1747451637243011144),(1053,977399330801057999),(1055,9149850803176737030150),(1056,16712040562),(1057,120410281820299),(1059,1414162721943052317),(1063,136355281272947),(1069,8043753311868605218931),(1073,517967839459205205),(1079,124259244089458),(1089,463919145969901590),(1095,124259109585010),(1097,127007486189713),(1099,106394622747093496196890656),(1100,359),(1103,465522895143708307142464802077541291606022),(1108,1062978720179503218),(1113,8523377665534265466995),(1117,70730241085246973819846771),(1120,1121516718302879858),(1122,986405980367044723),(1124,9187564036628237844594),(1126,1639370194860736556),(1127,1504246261309063238),(1128,1504264403250921542),(1129,972895729294139506),(1130,196819561537571),(1132,13893189713),(1133,130306356666570),(1136,127008023109834),(1138,1035930179346415677),(1140,10551947470165694996502),(1141,86447346669393529881427990),(1142,129206509478033),(1145,119311441690777),(1146,13872496542763753201752),(1147,2892063),(1149,6174670880),(1150,5906235424),(1151,1040449725517127703),(1152,1080950781651853342),(1153,16711876722),(1154,72846304000435343800713398),(1155,8597218685024632193230),(1160,132505044336785),(1161,13893214406),(1162,8892366588004559020166),(1163,116562259992721),(1165,3547423),(1166,9187519000082476769395),(1167,1360143716006101034),(1168,269902968788123804504984715298),(1171,428),(1172,1121528263040491673),(1173,13960339527),(1175,1040455773166624950),(1176,1049465171377447046),(1180,544997683292143664),(1181,15200662114419358433312),(1182,136355616759923),(1183,8043712770668483002454),(1184,282280554095039643588122443794),(1187,132506923630800),(1189,136904768675993),(1191,132506923581642),(1192,824242854582894678),(1193,3514721),(1194,132505379938449),(1196,136355146809450),(1198,6862904954082770862138),(1199,120410416455834),(1200,1585329197147611168),(1202,1117010367546597430),(1205,1035947225669755014),(1206,48362825755862776908226697),(1207,132506722107597),(1208,136904365719666),(1209,124259378307186),(1210,3416411),(1211,515045625596097268704669745178),(1212,127008023118031),(1213,1058472920589443186),(1215,846816880043695580120248672326),(1216,132504909906065),(1220,8486470663288824971398),(1221,8633787858466026315806),(1222,33853797224871843798065186),(1223,616564870211051010642616639692),(1224,116560246309013),(1225,120407060537458),(1226,132505379922118),(1230,1117025214175510701),(1232,3481969),(1234,15772237997),(1235,127007553347719),(1237,7933032288087505436807),(1241,136355146186807),(1244,16644243511),(1245,1116994970223206443),(1247,1121523315305447612),(1249,120410080534685),(1250,132505379938511),(1251,1612345298024710199),(1253,129207784136843),(1254,129207314800838),(1255,1121528814205796553),(1257,132506923581610),(1258,7583793184),(1259,1121520564580032626),(1262,1998909),(1263,126034759855837443466387482),(1264,16376537323),(1265,559615093345517799776568885302),(1268,111830102944390724457275474),(1270,1666395091361349714),(1271,120410617634963),(1272,1040455772025569414),(1273,119856968712247),(1274,1933493),(1279,136905036890226),(1280,132505044328646),(1281,124256962101362),(1282,74962256293718157952106630),(1283,1540205),(1285,132505044328583),(1286,58827899101234),(1289,7969961830324536705174),(1291,128107534688406),(1292,1657439569421631536),(1293,66526628208720),(1295,16711852220),(1298,16712007794),(1299,1085485721589465289),(1300,14564335804),(1302,986372986695770134),(1303,114363102093451),(1304,16711876713),(1306,1058466323049431179),(1307,8855419042361449373723),(1309,16712106089),(1310,1933373),(1311,15839469781),(1313,977398780709625990),(1314,414379548256632864),(1318,129207314784443),(1319,16376488141),(1320,1058466323519627468),(1321,118211594494102),(1322,100065222246431),(1323,409875946682949654),(1326,6174736416),(1327,517964540790104090),(1328,129207314407563),(1329,2028466290842674116885172300431366),(1331,1099007517198532722),(1332,1053962723422486732),(1333,1049465722005749967),(1334,120410952908914),(1335,972895730904850567),(1336,124257364779122),(1338,856725236208822013031818412063),(1339,3246987262537337356310),(1340,1117010367815032890),(1342,1040449725517127830),(1343,13960339531),(1344,3394610785512663023642),(1345,134156526633164),(1346,129207784661197),(1347,129207784562893),(1348,1657386792527921231),(1349,1085494518957400233),(1351,126455716831366),(1352,1040449725651345608),(1353,409860003831472150),(1354,972895731106373811),(1355,17594266632214),(1356,3357573164031870754841),(1358,111829881547431942942285874),(1359,32438948806682),(1362,104580717175511741775888443),(1365,13208413754460270772294),(1366,136904701575337),(1367,1121523315976364201),(1368,1121520564311597170),(1369,8560329705974331482318),(1370,1040455772629557383),(1371,1121528813870317781),(1372,129206576603275),(1373,1058472918307479666),(1374,129206576603341),(1375,11585037213481465954335),(1378,74961333870937287085834423),(1380,132506923425997),(1381,136905573965977),(1383,124257096343666),(1384,30239992709162),(1385,12322934004626561294410),(1387,1121528814205984976),(1391,299615947582513081169580752914),(1392,1040449725516931207),(1393,1085496712611577990),(1395,16711647413),(1397,409875948562153501),(1398,1666466560019808338),(1400,8338910223695174844530),(1402,1121528264315732168),(1403,136905037021384),(1404,120409073803378),(1405,16175161525),(1406,1058472919582482546),(1408,120410617634973),(1410,3959816221),(1411,931039717331005828323848421448),(1413,33853944681719847509622818),(1414,74962256293718162583183475),(1415,9150688560678224183411),(1418,1085494518957662409),(1419,136905372663886),(1420,1121523315976626377),(1428,120410953302130),(1429,1044962120432017577),(1431,8043744285425212391538),(1432,1085497817022742734),(1435,14905514202091300945954),(1436,136904365981810),(1437,202317723697231),(1439,168229171781655),(1440,1085496717980950733),(1441,1058473471284396146),(1442,282280554095039643588122443799),(1443,1630361895557636173),(1445,8707921659766699933834),(1446,8892371075658583056529),(1447,127008761258150),(1448,15839223963),(1449,517946396431958042),(1451,1085496717242679497),(1452,132506923507916),(1453,132506386399347),(1455,986405980031524979),(1456,10604478497),(1458,118210990121095),(1459,1666466566462398514),(1461,981904029939548275),(1462,16712007797),(1463,1040450275608092807),(1464,119857371365409),(1465,13651113095329265180691),(1466,1044962122311057576),(1467,16376537293),(1469,1085496718383489169),(1470,14564319433),(1472,1121528814004502732),(1473,136903762043084),(1474,1121523315976560841),(1475,1040450275608289415),(1476,8560329705974532849870),(1477,136903761952921),(1479,136905372786904),(1481,128653464518689),(1482,1058472916629209118),(1484,16712007861),(1486,1121528814138654798),(1487,16711639221),(1488,63779392733266),(1489,16174653597),(1490,15772000413),(1491,136905372663977),(1492,7969754636150751019153),(1493,120410818887794),(1494,1103501769634365555),(1496,16376103021),(1497,130306826453197),(1499,1630431714076123171),(1501,8523413693781327339702),(1502,129207314809039),(1504,9187564045975429071030),(1505,114363102445643),(1507,16711524466),(1510,1058470170803519626),(1511,16711876821),(1513,262473514573395310948597170186),(1516,12765664863547799822362),(1517,1121495274805854322),(1521,136904768684149),(1522,247614002861602096447494873094),(1527,12147990642),(1528,92487031332919954129707026),(1531,1058460275534569670),(1533,136354006221005),(1535,132505044304017),(1536,1666430276136091730),(1538,936862529195171882),(1539,127007486197895),(1541,1121520564110164082),(1542,1044962121035997319),(1543,8080511648040630501465),(1545,8892312527214696603738),(1547,134156593750204),(1554,136905574113449),(1555,114363102470279),(1556,12618090910408166268950),(1560,1121528812930728141),(1564,14295728242),(1566,972895730905047175),(1568,6973711533054328791094),(1569,1085496717980704954),(1571,1747451634491203618),(1573,1819509228529131554),(1574,819754099772031030),(1575,50180811265012609464716475012393287714),(1576,119310904795334),(1577,3357703783266283421725),(1578,968391028141899890),(1579,109412029908202684592807978),(1580,981904030141407378),(1581,129206643695786),(1584,32039412254177977467813894),(1585,14698496147),(1586,16376045725),(1587,69521130730605173787492486),(1589,1450157),(1590,12281397278),(1592,517973337956999210),(1595,70730646877534465519370282),(1596,16174768301),(1597,13825720464),(1598,1666461612217483346),(1601,986406529585987784),(1606,7969714102104837243027),(1608,2211005499581924213504224828604426),(1610,69521277926230652866912298),(1611,1040455773166624934),(1612,58827831918618),(1613,1058470171944542378),(1615,113261912719438),(1618,8043618185727237677083),(1619,12617969311018801094687),(1620,7600896314770914394139),(1622,202317723697256),(1625,63779392602162),(1626,3221569574),(1627,837768498281513018),(1628,810742502202261534),(1629,8523413693231168536710),(1630,1117012560395837527),(1631,70730646787462470421659686),(1634,131955220938833),(1635,1117012564556595289),(1636,981886983817895994),(1637,132506923630768),(1639,896339319089276680710371368990),(1640,136354073067610),(1641,100065222451254),(1642,113261912653878),(1643,517972786523103285),(1644,846820507706706249576388157522),(1645,8634112154473641828406),(1646,134156257697949),(1649,13577348635934797389872),(1650,1657391190910009447),(1651,8892141388778314014750),(1652,103367400792108542871592982),(1653,9150287688078612226075),(1655,1630362445917470779),(1656,10604380193),(1659,1062978719843827884),(1660,15772262588),(1663,1080977172481056822),(1664,108203325485551235583762470),(1665,7464223873909382567507512227364898),(1667,886435798775119776134854410298),(1668,1121528814205788361),(1670,129207314800794),(1671,13208337187767973437495),(1672,1080983771161509969),(1673,9150666051479267508390),(1674,113260301500449),(1675,134154177323165),(1677,119857237147681),(1678,136904768463029),(1679,65289927079803932852248712),(1680,1116991675178483832),(1681,1058472370632253579),(1682,13355924648408021327914),(1683,8043618171435868438560),(1684,128103306305670),(1685,9150666050924947570721),(1686,16174776493),(1687,124806650757288),(1688,98967590600871),(1689,120906233092572646318964786),(1691,120410080764061),(1692,1080977170870444062),(1693,1044962121572728967),(1694,16711819465),(1695,120410617364555),(1696,131955220398129),(1700,1053941280395296874),(1702,927840490828922958),(1703,1035941176207327271),(1705,9187564043226314096808),(1706,517972784979566618),(1710,1053944579600334891),(1711,50033684906013),(1712,927827290380279867),(1713,86446239720617418101612566),(1714,7896044219949998620695),(1715,1035926881885814886),(1717,128653464830058),(1718,1630433370859986986),(1719,1053929183887450155),(1721,1117019163639873575),(1722,792720405232156705),(1723,1085495067438088337),(1726,175929444237344),(1727,11437373171306787553299),(1728,136905305702613),(1730,8855373998671816433804),(1732,1504317179809054790),(1733,136351656935452),(1734,14026473504),(1735,129207314800721),(1736,91284894117785883143143462),(1738,91284746525816695933976616),(1739,1067482319538487503),(1741,1085494517682217105),(1742,50180425894264476946820392258879422498),(1743,126454441230369),(1744,9150670554528199868616),(1748,129207314800787),(1752,837768498012176429),(1753,120410483581067),(1755,136905574195431),(1756,129206509478058),(1757,1085496716705767594),(1760,432),(1761,4026925088),(1763,128656685744159),(1764,1085496718316142761),(1767,32438814507037),(1769,112443752355270242096021554),(1770,416),(1771,32989308665882),(1774,9187564043225508741272),(1777,11437229051169768464411),(1780,111234457600773039487164461),(1784,1121531013564604623),(1785,503637843795665278203456558679590902759458),(1786,61479228978963046655695382347459690530),(1787,4126065276321770656246495541122595498989338658),(1788,117276946786431952537042978),(1789,950361788171845811),(1795,13208332681419566997559),(1797,1058470171944542394),(1799,1414189110893436978),(1802,1585333595462623264),(1803,1585333595127021600),(1805,16376496189),(1807,299614436646806670544692674594),(1808,1121528813870096557),(1812,132506923180064),(1813,120410953392282),(1815,8892168412026620747834),(1817,1085497268072161425),(1819,136353267253279),(1821,1121528812259319953),(1822,136351925583930),(1823,131955220676639),(1824,55314259912622685960691857),(1825,136351656951841),(1828,136353267761183),(1829,1058470171474780360),(1830,262471398731836522570574807046),(1832,123616354679158742280585245),(1833,50033617788953),(1834,136351924568119),(1836,136351656837136),(1837,11807033199946923212832),(1838,131955221053552),(1839,238048294338592),(1840,1080990366620844071),(1844,3394610784961363705887),(1845,13825605663),(1846,113262181204026),(1847,102264245534751),(1848,113262180384799),(1849,711649014735487009),(1851,14905514202091905048610),(1852,100066162319390),(1853,136355548889143),(1854,118211393020039),(1855,5792966772361025167496),(1857,1121528812796502220),(1858,12027736552154121953286),(1860,50032946708506),(1863,202317723697232),(1866,779210707002671249),(1869,6678442016945168629896),(1870,815239504021635225),(1871,8080601732130087682126),(1872,123616354679162591376637986),(1873,1117021362931564587),(1874,1085494517749383337),(1875,7969808679346547925142),(1876,136350046027809),(1877,136351925338170),(1878,1085481323140030609),(1881,517946946456313882),(1885,8634098644228005576842),(1886,16175161532),(1888,136353267761230),(1889,1116992775227015336),(1890,103915124400186),(1892,9187437903399454187670),(1893,1080962878159519856),(1894,111829881506892948957519927),(1895,539769061058762446553242501160),(1904,13208386729564038815799),(1907,86446239810705903323439126),(1909,1080992565912535083),(1910,10604445729),(1913,8855473096552094556231),(1914,62128313196576),(1915,1116994972370542650),(1917,119860592590879),(1919,126457662455839),(1923,1085494518219399313),(1927,1022435325195247754),(1929,12765664862997775466522),(1930,8634112156672665083962),(1933,1639370192847331371),(1936,1040455771018895529),(1938,7969952822571901829256),(1943,109412029908191688335450154),(1946,1855545174051389472),(1947,1585317101915709472),(1951,1117024663345430617),(1954,986407080079843475),(1956,166033839439910),(1957,102264782405665),(1959,131953677172766),(1964,1121528813870252205),(1965,8080642294766793973914),(1967,134155653832872),(1968,6125540270295956658547411164413986),(1969,1058466319626903691),(1971,72845418489151513989038134),(1974,1085462078800461854),(1975,9150638968851158327395),(1977,1414190210337841178),(1980,131952066560054),(1981,968390482009923719),(1982,75264635318065312367788238),(1984,986400482003247251),(1986,62129386946608),(1989,199018785882147),(1990,1085497266461343889),(1991,8043708259925788049435),(1992,14362001441),(1993,6752269527285920596103),(1998,136355549462640),(1999,9150666037728257966112),(2004,12618036865563303231567),(2007,8486322015906839584791),(2010,1080966170586767418),(2014,136350046289950),(2015,132505379864764),(2018,58827899101210),(2019,50031738830877),(2020,136349106503713),(2021,196819494387753),(2023,66526292607008),(2024,11142315362309506523184),(2026,1630433370859987042),(2027,414379548256632861),(2028,720663361889706119),(2029,104576326557677776622018591),(2031,131951999451169),(2032,8670987641972487307402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf465d189f51a5d 0x230c2f9872f0bed 0xf7603888b510ba 0x1d8c2a384f3115d) (w 0xff626186ea87cb 0xefc1ffc1310cc1 0x1c442988570dc6 0x3dc39783e48807)) (q (w 0xf7428285150806 0x2edc4a98f370722 0x249c03b8a9700e2 0x3741fd802e81ef) (w 0x2c3c4f04391818e 0x144401787ef0a62 0x1bc41388870432 0x31ec7198a97018e))) (q (q (w 0x171c2a781871f1e 0x1ebc6cd8ec487cb 0x14443f680691d7a 0x3932204c8671042) (w 0x297c06a8f130d1e 0x1d4346802f08a2 0x1ca43bc80c700de 0x4fc4938dd51526)) (q (w 0xf942cf8409082b 0x1c9c59b43e580f6 0x3f1414d82910646 0x222c6e08677157e) (w 0x209c4308f8f1122 0x102603d8187110e 0x10fe0178a7900c5 0x208403487af1e0e)))) (q (q (q (w 0x110e1f2840910ce 0x92c228868f0431 0x31c037868d005e 0x153c6ea8a930ef2) (w 0x102403d8443027e 0x36344bc43e587ca 0x1b4a204c13d096e 0x57c017444392a6)) (q (w 0x1126174884c82bf 0x1df2238c4871525 0x372430282671cbe 0x121e1e8861d063e) (w 0x9e2253c9770831 0x9e633086671cee 0x12ae22f8a950e85 0x31c30689dd0551))) (q (q (w 0xd92154c4b3095e 0xaa41c0856112de 0xd9413f89808553 0x2b3c5458b151a9a) (w 0x9fe25589550552 0x142436989530a5d 0x3e3c43087ef1ac2 0x110a154c07b030e)) (q (w 0x10745148533063e 0xe0435e8d4c8703 0x3e3c1548ba317de 0x1a43d9827f030e) (w 0x21840b5888b044a 0x9fc25b807b07ca 0x218403487b3044a 0x1ec1f2816b1116))))) (q (q (q (q (w 0xa7c39386c084ff 0x3f1406a82b9053f 0x9fc0178a931932 0x3e3c430882705a6) (w 0xf940b5888b030e 0x9fe03d8ec100f6 0x32da154c58b1655 0x23fa1c0cba317de)) (q (w 0x1fb45408a57088e 0xaa41c084611992 0xd0c09e84b7070e 0x110e13f83e5030e) (w 0x1ebc6cd83810be9 0x9fc1f2844300d2 0x3b412c8a3e8703 0x25e421a89c51452))) (q (q (w 0x4f41c38b7d0552 0x96629f869881db 0xae419182f50f19 0x89464c8fc50626) (w 0xee428487f90ffe 0x1bc03a80d5082e 0xbc09f8a931cd2 0x9fc1c080ed04b2)) (q (w 0x35bc36f42a987ca 0x99c1b28c39063e 0x2cbc6cd8ea50506 0xdf415485311746) (w 0xe04076813f0832 0xf9413f8259030e 0xc7c7e28d6a8507 0x10f44e2862d0cae)))) (q (q (q (w 0x61c1c0813f0506 0x9fe1f2827f04b2 0xa0e15c8097053d 0xa7e64c8fc51526) (w 0x9fc154c1870685 0x1a478387b684ff 0xe0653589468573 0xc7c3a0826f1cbd)) (q (w 0x10f475e8e170f6e 0xe064558381083a 0x211c28743e58d32 0xb84354828b0dce) (w 0xbd436881e703e6 0x10d611282d305e2 0x10641b3849f0896 0xfbc06380d501b6))) (q (q (w 0x76c52e8fcf0302 0x1edc38f8729087a 0x1a4493891b0cee 0xbc1f288a51b82) (w 0x20bc2a781870572 0x221445588651142 0x10d215cc07b04fe 0x31c06a80db08fe)) (q (w 0x10641b384a3093e 0x32f452e8fcf07de 0x19dc3db871f087a 0x22946e08069124e) (w 0xae40768259005e 0x2194450882f0a9e 0x1ec13f88851156 0x9fe3938c4a81db)))))) (q (q (q (q (q (w 0x3452076c0ed0551 0xf4434c42b9830e 0x69407643d18b8e 0xf96213805881db) (w 0x2184438844390da 0x8941e38130895f 0x3d8434286fb078f 0xc8c35d82190cd2)) (q (w 0x1d417b82f105ea 0x2a4c6e08e8900de 0x209c448827113aa 0x153c03d888d110e) (w 0x229a268c13f05a6 0x134444288ab07ca 0x19a21f2c0ed095e 0x10413d84d18e5e))) (q (q (w 0x154454983230642 0x231c14b8dd7153e 0x4fc45a884510ba 0x11dc247816689ab) (w 0x6f425888b30746 0xe8e0768f9c82cf 0x152431d8b7314c5 0x234434785c31512)) (q (w 0x12c41b384470b5a 0x31c01782770966 0x1c243b6877900ee 0x12dc26384c31272) (w 0x375454988fb1f9e 0x109c77a89270cf2 0x3b0407684d50746 0x59a23bc3e51c7a)))) (q (q (q (w 0x11dc6684167863e 0x10c449d43e587ca 0x6c4755427d84fa 0x10142a78599005e) (w 0xba218c18d1042 0x31c037868d0432 0x153c2188a9708ef 0x10c64108867080a)) (q (w 0x135625b813d14f1 0x10c61f2843110c9 0x10142a784771525 0x22d44228477827e) (w 0x20f4458847689c3 0x8940e48f6089cb 0xbc4191824b1932 0x35f43468271082a))) (q (q (w 0x1b9435d8779018e 0x153c6e08dd51526 0x105609f82d3080a 0x12dc25e813d005d) (w 0x138420a84e48a17 0x105621883e501da 0x2294081c47b0205 0x89420c84171d9e)) (q (w 0x3d8479a841d085a 0xc84138805905ea 0x1b9435d8d7d0646 0xf942a78dc10cf2) (w 0x2284417843105a6 0x105407688a71156 0xb342388e3c882b 0x10541f284050a9e))))) (q (q (q (q (w 0xb360d2841519a2 0x17aa1f2c0ed1c7d 0x1b6a20ac4270c96 0x1c9a218c1d70a0a) (w 0x75c6ce86f3078e 0x1bc17882f50646 0x3a2435d89d504e2 0x209c4308f8f1b82)) (q (w 0x61c71b807b110e 0xf1e77d82d30a9e 0x211442e839107b9 0x100c11780fc87bb) (w 0xfec2588bb7088e 0xf7428a8fcf005e 0x3a2428c84b70906 0x1dc09f84271dea))) (q (q (w 0x19e439b8a93018e 0x37543ae89270e52 0xb341f283c71c7a 0xf941e38ec101da) (w 0x1de1f283c719a2 0xc2a07ec6250279 0x35f436e86cd1d46 0x31c79287de845f)) (q (w 0x29dc38d8a67076a 0xd9c4bd862d1686 0x236c0fb802f1e7e 0x183c20e88e10836) (w 0xf6455c8afd1152 0x14fc55d8ab50e7e 0xa7c45f40ab8156 0x21b441e8a370156)))) (q (q (q (w 0x2f4c1ff40ab85a6 0x10ac2168505106e 0x16452e807500de 0x219c410887109aa) (w 0x3c6a14fc59f080a 0x3d843308e890ec6 0x9c445a88451a06 0x1aec4ea8323057a)) (q (w 0xf1e33c876d1b82 0x25043c981c70619 0x1074216838d094e 0x19dc7448e17097a) (w 0x19e43c487371b82 0x3541e382f507bb 0x1bc06383fb005e 0x2a4c15e832300ea))) (q (q (w 0x153c14f813f13aa 0x8fc2d2429f85a6 0x1a8433785dd03ca 0x1b8c37584e31afa) (w 0x141437287890eba 0xbc417a842b085a 0x29746e086791baa 0x21c426a886b11fa)) (q (w 0xf1e2a788671042 0x11c19183210001 0x35f455f8271196a 0x1b9435d86771d46) (w 0x153c45a88c31b82 0x3541ee400185a6 0x31c346802f07bb 0x2a4c17882f50646))))))) (q (q (q (q (q (q (w 0x44ea807500de 0x2ac14f83c7027e 0x1dc16982cd01da 0x326441c87388003) (w 0x152c2f340ab9282 0x40c767429f8a92 0x10ac2168419082e 0xbc417a8323083a)) (q (w 0x229c45589d500b2 0xf1e1128f608207 0x35f4191832104e2 0xf966e086e50d76) (w 0x153c08183fb914a 0x2284417807705a6 0x3b400088a710ca 0xe8a081ce3d0003))) (q (q (w 0xe4454943a38002 0xb34081800110ba 0x2a4c19183dc8723 0xbd44ea807500de) (w 0x3f401782e905e2 0x40c09f83a30722 0x1dc16680ed0a7e 0x31c06e83d681db)) (q (w 0x5c207ec85d1526 0x3a8437442cd8362 0x141421680d50dd6 0x39a47e78a931d12) (w 0xbd4429881d10ae 0xe4609f82e905e2 0xe8c07e82cd005e 0x40c076800100ee)))) (q (q (q (w 0x60d2800119a2 0x2d0c5a787310e69 0x1f5203bc3b10a7e 0x3d24698821b0b9a) (w 0x3b655d81e703ee 0x13f46e1812b0ca1 0x278432c848d063e 0x24f42e38e3306ca)) (q (w 0x3f60008e6b1ce2 0x1db420a4103895e 0x26430f8b7283ef 0x1d2c33086eb152e) (w 0xc8c3bc86690cde 0x10ac216807500de 0x27546ea82f105ea 0x209c44882cd80b2))) (q (q (w 0xe8e03d888d110e 0x7da07ec10301fa 0x2081c6dd02ba 0x3b403b415d8922) (w 0x1aec54287d3037a 0x370c6e082f71ac2 0x224429f8059198a 0x2184000888d04e2)) (q (w 0x112407e807b02ba 0x196a03bc07b1122 0xe41ea85c70f6a 0x3f60958d0c81db) (w 0x5761ea8c070149 0x3d2203bc00100ee 0x69403b41f783ce 0x496016812480ef))))) (q (q (q (q (w 0x2184436842711f5 0xf7670a887087af 0x1e34330878f1741 0x7341358269007a) (w 0xb846e1868f03f6 0x1dec06380d501b6 0x11f415a82c9063e 0xbc26586570f36)) (q (w 0x422e8465091a 0x2c541b2403d888e 0x24f4534803d1176 0xf603b85450002) (w 0x34c4004845d1975 0x22ea1ffc53106ca 0x29a41ff8361162a 0x2a2c2a2893d1746))) (q (q (w 0x403b803d0a8a 0xc94117403d9c92 0x2182117c871025e 0xb3444643618886) (w 0xb3603d8887104e 0xf41b0ce3706c2 0x15242a58a88807b 0xf60d2803c87ff)) (q (w 0x13f42d3812b0171 0xd9463184650772 0x1f0c21e841906fa 0x21c45af8ea300d2) (w 0x2ad43b580f91186 0x37543ae80390a8a 0xc1a05cc0770002 0xb9420983230442)))) (q (q (q (w 0x85c3b9813b002e 0x19c433b892f005e 0x1e6c6e082970cea 0x230c05c885d124e) (w 0x151445a884510e2 0xca439c40b980ee 0x1aac0f943299b86 0x370c03a87270e32)) (q (w 0xbc413fc27f03e7 0xb4c35d854f05ea 0xe7c08c44038122 0x208a08cc64105ea) (w 0xe443388210806 0x110e2a28ab51b82 0xe464b80f90399 0x24413f40f9956a))) (q (q (w 0x1aec2a788390f0e 0x151455a82d31b82 0x3e2a0e6c2f105ea 0x112c27d84350772) (w 0x127c06380db088e 0x10641b38521105a 0xe4273854f039a 0x249c38f8dc10cee)) (q (w 0x1b420e6cdd50eba 0xbd417881f30d4e 0xfbc0e6427f844a 0x3f3c70a838d083a) (w 0x19e43c48737097a 0x3e401780b90886 0x403b8545007a 0x4f4174801a839b)))))) (q (q (q (q (q (w 0x14c41ca8b06886b 0x1fac761861d0eaa 0xc9469686570d36 0xe342ed831f0646) (w 0x110e17882f5103a 0x370c1dc83af0b4d 0x366c40f844318c6 0x357403487ad134e)) (q (w 0xfbc01c854f05e2 0x19e43c487371c2a 0x215c40e8fcf083a 0x10d401784bd05d2) (w 0x37543ae81cd1c7a 0xf403b80010172 0x21c475181528173 0x73615e88b5108a))) (q (q (w 0xca4047847b0d01 0x208c79a842d0122 0x208473787ab07ba 0x1cdc01784e710ce) (w 0x73417a82bd0cf2 0x1aec169827113aa 0x2ad4084854f1b82 0xf458680010072)) (q (w 0xf7603b85450172 0x1a041b3844b093d 0x1074216838d0832 0x3f3c70a84bd1e6a) (w 0x1c7c33c87890e6e 0xf741928435924e 0x42413889d5039a 0x139c2a782d3156a)))) (q (q (q (w 0x1aec01780010072 0xf405c8b0d1b82 0x12920e6c0770a8a 0x1be422384bb06f2) (w 0x4ac38584fd145a 0x37410b8773002e 0x1c7c33a884510ba 0xf763cd8671124e)) (q (w 0x11ec3f98b050869 0x12f41c684e7011e 0x1eb47e786790f12 0x207442c827d05e2) (w 0x38f41ee867905d2 0x2e4586802f039a 0x1dc2a280010a9e 0xf60d2803d080a))) (q (q (w 0x4ac1dc8f2f1931 0x111c11284fd09f6 0x2e618f8fc4811f 0x11a407c8f0f14f9) (w 0xdf450040f98072 0x1f0c1dc8910839b 0x14d475180690626 0x1daa1eec0771186)) (q (w 0x112601c8717156a 0x10740788421076d 0x15cc1c589a70056 0x3aec60683b5181a) (w 0x8bc3ff89930ed6 0x3e422483dd118e 0xf40008e370072 0x8be03b81871d52))))) (q (q (q (q (w 0xe1609783250709 0xf7654b812b14d9 0x3f12117c22f0551 0x222c65484219ac2) (w 0x112603b818700f6 0x3a7c536444b9ce2 0x11a4570844b00f6 0x1eca225c03d0002)) (q (w 0x3534034841d0d7a 0x2fbc5d1807b0bbe 0x39c4225802f0892 0x313c4ea4449807a) (w 0x223435d822504e2 0x370444388271116 0xb4c03b854f00f6 0x6942248e71045e))) (q (q (w 0x260409580fa8893 0x1124154444b8882 0x11c629a86148893 0xe420189a71045) (w 0x10746e0882110ce 0x100e07c802f1f9e 0x7cc17085630109 0x24438b82ab01ce)) (q (w 0x1a43de89a70f0e 0xe42a788390fba 0x2166e086bb05a6 0x3262086c10d152d) (w 0x21413f81c9031a 0x153c17b82f505e2 0x3546e086bb05a6 0x10741c6810d01b6)))) (q (q (q (w 0x12f433c8fcf0f12 0x3e401780770806 0xf411784490002 0xbd417881f2810b) (w 0x1aec45f883904e2 0x3d2441e40f99b82 0xd5c73941f3838a 0x2147768b610102)) (q (w 0x112401c803d030e 0x18bc76140018002 0xf632c86570ba6 0x2412000c0010551) (w 0x3efa042c37d0872 0x8be18f86570c5a 0xf7213fc4bd0219 0xe1c23484b5018e))) (q (q (w 0x219453a886086af 0x100e55288a487bb 0x100c210c07b0841 0x31c23084b1088e) (w 0x1ca41ee86751ac6 0xfa43fc4403924e 0x108445288c31072 0x1dec017824b01aa)) (q (w 0x358c00a84610f36 0x249c39483dd0cea 0x20e40ce87f887d3 0x12dc1c68421114a) (w 0x11841ee83e90806 0x249c39486790f12 0x4c330876287bb 0x1c404984f30262)))))))) (q (q (q (q (q (q (q (w 0x212478a8f37077e 0x2084430887110d6 0xfa633c873710ca 0x2be03280af0aad) (w 0x2eb463282b305c1 0x12c405780070052 0x2bc4c440298966 0x16f464a8c76815f)) (q (w 0x2dac52982250b36 0x23f420e80af000e 0x3b9c0638029096e 0x17ec49386751b8e) (w 0x23a465e40298a86 0x249c33a81870382 0xe5c3478700815f 0x1c7c289845100de))) (q (q (w 0x29743cd877b124e 0x78c44241c191fa 0x76c0e0882f1146 0x249c3948675030e) (w 0x36c3cd877b0496 0x401780af01aa 0xa400085430bf6 0x329407b40298002)) (q (w 0xfa40148851109a 0x3754394875d07ba 0x42a185fb124e 0x150c34c40298bb6) (w 0x108207bc001015f 0x78e0c3888b1952 0x89429b89ed18e1 0x1dec03d888b1112)))) (q (q (q (w 0x39c453484470f36 0x4014893d01ee 0xf761698e488053 0x332427a40298052) (w 0x1eba1f4c86508c2 0x24c0028069081a 0x166a201ce3d10e2 0x10f450584171faa)) (q (w 0x21c404980690f5e 0x289c641440d90d6 0x1d742068e3c8843 0xa40008f151baa) (w 0x4c43e8440d81ee 0x2a4c00a83130b46 0xe8424c87228873 0x11ec2ac81db06b6))) (q (q (w 0x10744e2836711fa 0xee41e184170836 0x1ca43a6875d0872 0x375474480150cea) (w 0x2a4c49385370f36 0x22ac45e88c3027e 0x40c388b5108a 0x3f3c017435b8bb6)) (q (w 0x105c20d841d0712 0x14505863f07c6 0x41ad83a18126 0xf8e20680f70052) (w 0x23f42ac84e913d1 0x106c20e836711f6 0x1d7421c83b9082e 0x3754744874d0ef6))))) (q (q (q (q (w 0x329442b8cdb0f36 0xd6c1f1885510a2 0x3dc01485db0002 0xa5c55f43e3881a) (w 0xd6a21ccdc10cee 0xf8c07b802905d2 0x3a8c189435b881a 0x4ac27f43e39186)) (q (w 0xd9c09182048893 0x137420d87530dfa 0x36c06a80430cc2 0x10840178449152e) (w 0x139c20285db0772 0x1e6c3a68845116a 0x22f4461853707c6 0x3522091c93d0002))) (q (q (w 0x14c40de80bf1f26 0x127c3ee844702ca 0xd9c25e82f70ba6 0x10646d0802f0b36) (w 0x1ef421e820d1416 0x215c049800700d2 0x596493871f030e 0x38ac4e28f5b0831)) (q (w 0x39f404942058256 0xbdc14d868487c7 0x194c4fa8b0e88fb 0xf8c66d85a30b7a) (w 0x8161028a97018e 0x127c1ac85ed06f1 0x1be4223850f0442 0x1c2c27e872b0cd2)))) (q (q (q (w 0x139c095812f0e96 0x19a40be85a68443 0x88437483231616 0xbc417a80db01aa) (w 0x38541f7838d021a 0x8140178fcf097a 0x1cdc20285db1f16 0x249c38f86790f12)) (q (w 0x23647e7417d82ca 0x5f41dc8421005e 0x37543ae82e9127a 0x10341ad81230002) (w 0x170a014c02901ee 0x109c2828939048e 0xf5c4b08a890a2a 0x1cdc436887110c2))) (q (q (w 0x10fa07bc6790eda 0x38f2091c82110ce 0x15d407b812307c6 0x21c4436886910ca) (w 0x3de2cf80290002 0x9020bec0290745 0x35410a420585a6 0x91e73e80e28443)) (q (w 0x34c02086610609 0xbc123885d16a6 0x23ac09f80150442 0x61c45a88451156) (w 0x101449386751b82 0x3f6c5828680848f 0x187c1dc88d50fe6 0x105c216857505e2)))))) (q (q (q (q (q (w 0xfbc15782bf11ea 0x3f3c25e8e15083a 0x24c217802f0496 0x1ca433c87890e6e) (w 0x1e6c3bd874d124e 0xc8c70f42af880a 0x3a242338ce50642 0x20744288ca510b2)) (q (w 0x19e43b6885510a6 0x91c15782e90002 0xfac63042478002 0x5452f8fdb01aa) (w 0xa4123817c855f 0x1baa07bc0f70b3e 0x382c71b417d8a0e 0x131c33642478a86))) (q (q (w 0xf5c77a876d0986 0x218421388670cf2 0x3dc123859f10da 0xafe00088690052) (w 0x19e43b68d8f0bc9 0xafc1ea85b10b7a 0x150c43688690aea 0x401480f7048e)) (q (w 0x1454261866c857f 0xffc2138ef50a32 0x3dc1668246860b 0x91e00082bf0052) (w 0x3dc12385431c15 0xa41b040f78002 0x48e0918864848f 0x22ac45385c10561)))) (q (q (q (w 0x14dc09181c119de 0x76c0c082a701aa 0x10bc017824b0546 0x1ca433a80e30026) (w 0x1d743cd877b124e 0xa407b81871baa 0x48e12384050002 0x22ac461843910b9)) (q (w 0x1bc1c8847c83b7 0x2144549811f157e 0x19dc42b8855103a 0x38f40ed8f9d1b82) (w 0xa400080f70246 0x48c71e81db05d2 0x3244189412381ee 0xbc417a806f04c6))) (q (q (w 0x3c546728d0113aa 0x21c4435886d10d2 0x1d3433c876d1042 0x32420edc0010f36) (w 0x169403783211f96 0x3a8c29b89d50626 0x211445e88c3118e 0x2c2a151c79b0e9a)) (q (w 0x4ac66b8f7305ea 0xfb427d84ff088e 0x14dc18985a50772 0x20f445c88bf1dd6) (w 0x37543ae8dc10cee 0x22b441a83c6854f 0xa6c54f42b1916e 0x1da43a586611e36))))) (q (q (q (q (w 0x23542a5866f0cd2 0x1bc158857519ca 0xc841918f3505ea 0xa8c15389d504e2) (w 0xb4c071801303b6 0x1e6c3a686790eda 0x37543ae8dc10d76 0x76e20284e70002)) (q (w 0x111c27d83c91505 0xa5c303860b0c3a 0x22f4461885d0a6e 0x2152151c79b0ef6) (w 0x2d1c5f242a785d2 0x3f3c47d847b098e 0x101420e891711fa 0x2aac1b3801d0832))) (q (q (w 0x214c3d68cdb1a02 0x9f46ea875d10ae 0x1e6c3a682a70cf2 0xa8c7ce82e90002) (w 0x3dc12381db1c7a 0x7609180010052 0xc4a014c70f0da1 0x374c17e85a50d66)) (q (w 0xc8c33787690f0a 0x3de3cd877b0642 0xc4c00a80430ccd 0xa6c17f82fd152e) (w 0x19bc0eb87851ba6 0x1e6c3bd83210646 0x17ac12481d48247 0xbc417a834519c6)))) (q (q (q (w 0xa4437441d58aea 0x76e54b8dd7012e 0x3af47c683df1695 0x1ebc71782479302) (w 0x2124049800500d2 0xa8e2e382e9065a 0x3dec411896d1a3d 0x218424b81bd0c12)) (q (w 0x12dc53c8ef70f5e 0x28dc3d0827d060a 0x219c230812b0546 0x1db439b886910e2) (w 0x39c2151c59f0cf2 0x146215fc0010806 0x24a166c4270e1a 0x218471e82ff987a))) (q (q (w 0x1e8425b8a79059a 0x208443382bf146e 0x1cdc432886910e2 0xa8c49387090cf2) (w 0x91a151c001003a 0x1403487b71826 0xba41968ca50126 0x22aa123c4610b8e)) (q (w 0x91c03d8f8f0742 0x22ac1748ca5030e 0x2d942e44247827e 0xbc4a886e318aa) (w 0x12f426184c7198e 0x1d2c12388a70f42 0x20bc04980050026 0x228c1748ca51142))))))) (q (q (q (q (q (q (w 0x4151813f1156 0x24ac4304247803a 0x111c017807b093e 0x23f420e84fd14da) (w 0x249c38f8093181e 0x4438801d1c7a 0x25547568da08547 0x1a403d87c31122)) (q (w 0xafe5f78ba31a42 0x9c4190832300c1 0xf5445a8ea313aa 0xee409b8ad31122) (w 0xafc46389270e12 0x13f45368463005e 0x4ac45e84490ffe 0xba41d2412f825e))) (q (q (w 0x12f40c68a2c857f 0xa8c0978a6d005e 0x400e82470256 0x19643068c42825f) (w 0x20da123c5c713c2 0x116424d86230af6 0x198423f87150f02 0x4c427a84f70006)) (q (w 0x1ebc21e84170772 0x61c0348e6d00de 0x19e43c4882110ce 0x2a5c49380150e52) (w 0x12dc17f42cd90d2 0x21a44338e710f42 0x21c443282cd10da 0xc16176802e85ff)))) (q (q (q (w 0x21b4434886705fe 0x38f44388865059a 0xb36000812f003a 0x19457189c5145d) (w 0x2d644698c3d0956 0xdec6d040659592 0x21bc17fc9c5132a 0x196032832d8a82)) (q (w 0x2fc7c9435b9c6e 0x6f41c983651a42 0x1ffc1ca8bef1746 0x1064734819d106e) (w 0x1f8c330843d099a 0x35403788910f86 0x1ec0348015019e 0x22d41ad802f152e))) (q (q (w 0x11120cec8ab108a 0x30f422f83891ef6 0x67471b80e30b26 0x1c6429d8fca86b7) (w 0xc8419187450e1e 0x9c44ea806f0e4e 0x1d3442288b50b3e 0xd866e086bb0f36)) (q (w 0x2bc44dd828b153d 0x1c1b085411186 0x2a5c06a8015117a 0x231c1ad80e3005e) (w 0xbfc71b419d833a 0x1f8c1c287ff092e 0x37401788ab1532 0xbfe0ce885d152e))))) (q (q (q (q (w 0x1c413d82770825 0xb5c54f42778aa2 0xdec1b28db90436 0x102a13dc0c70146) (w 0x9dc448827b1d46 0xbc24b82ff118e 0x37406c87ff0fc6 0x2a5c1c28a990d76)) (q (w 0x22ac0ce885d1b82 0x445a8845117a 0x676166812f003a 0x2b145a580051229) (w 0x18b42cd836507ee 0x91c4f0865916ae 0x25c01440058b8e 0x326403783210646))) (q (q (w 0x221c41382251f8a 0x2a5c03d88891116 0x385c3fa845a848f 0x221444388271cd2) (w 0x1d3406d80d51112 0x1e6c54b807b0e6e 0x1429a802f0cf2 0x162ed82470bf6)) (q (w 0x385c505841d0b35 0xe9c2cd42778126 0xe842e3827684f7 0x19401786790e6e) (w 0x400e82a9000a 0x1960338278800b 0x19e2e3827b128d 0x2224443882703a9)))) (q (q (q (w 0x61c72e807b1afa 0x9de33c876d0dba 0x1400082470b3e 0x91e09782cd033a) (w 0xa2c2d58e1b1bad 0x111c31686170c26 0xd9c1bf849f06ca 0x107455e84170832)) (q (w 0xf8c01784bd1c2e 0x249c38f86790e6e 0x1e8445f42798126 0xa2c1c68c9901f2) (w 0xbc57880d5097a 0x1c13c854107c6 0x1e2454b82d30126 0x67400282470cf2))) (q (q (w 0x4bc000801d059a 0x9e617a8b4481f3 0x9ee190832315bd 0xac4055854b19c9) (w 0x9c4190832305ea 0x31543b340ab93aa 0x1eec06688ed0fb6 0x6a216bc0c710aa)) (q (w 0xb5c5558535150e 0xd9c1bd8f9d04fa 0x1e6c3a686790146 0x2a7a0d4ca97018e) (w 0x214c190832304f2 0x6a417484671aba 0xb340ce8005003a 0x407c8a97048e)))))) (q (q (q (q (q (w 0xc2442c41a9825e 0x6a40178773097a 0xb340ce8005003a 0x3e44938675025e) (w 0x309c6d040058002 0x1c5c30988230c5a 0x3b420b854109f2 0x39b43d78039087a)) (q (w 0x208a07cc18700d2 0xe423480a70b26 0x3e44368e71060a 0x219c43888690546) (w 0x3e600e80050002 0x6762e38b570b35 0x294c2008b310b35 0xd6428741a988d2))) (q (q (w 0xbd42198c4b0652 0x3f3c70a83ef05e2 0x1c9c33587110e66 0x1bc0d4802f01aa) (w 0x221c4138069002a 0x1ec39b80c71122 0x176c2738679152e 0x164c0e883c08353)) (q (w 0x91e38b803908d2 0x32647e286c117e1 0x211446182798e4e 0x326413d8fc48547) (w 0x24c6078165071a 0x35415186790f12 0x1504123802f152e 0x5960d482d301da)))) (q (q (q (w 0x6a62cf82771c6d 0x2ecc1458a3d1bad 0x6a42a083e10782 0x29b423484fb00a2) (w 0x164c0e9824684ef 0x29c27d805104ee 0x2b4a028c46914da 0x19ac7cf87e9077a)) (q (w 0x224446188c700e2 0x29e45a8845117a 0x9141c687a11cb9 0x38c33c8789181e) (w 0x5438481a9014e 0x14401780d5124e 0x29e54b818702ca 0x225c79f84bd06c1))) (q (q (w 0x13ec1b38447093e 0xf545de89cd083a 0x249c38f86790e6e 0xb4c15141a9805e) (w 0x20f413c88be848f 0x29c0d482470156 0x54028802f01aa 0x370454b876d0d76)) (q (w 0x3e416981650cf2 0x14097801d0002 0x5dc1e7854080a3 0x125c23487a51652) (w 0x3343ff802f0fc6 0x31c42e838501ba 0x145423f8110814f 0x61c7608cd900e2))))) (q (q (q (q (w 0x3ab401e40ab9c2a 0x215c374831f045e 0xbc417a80ab177a 0x3f3c70a841d07de) (w 0x207403287ad12ca 0xbc3b980d510a6 0x5438f8737057e 0x38f405389270cea)) (q (w 0x4bc54b86790dba 0x400e800500a2 0x214c176885880cb 0xafc01787731f5e) (w 0x61c71e80a700ca 0x249c33a801d000a 0x4bc0008051152e 0x166c78e168003))) (q (q (w 0x760518c550141 0x63a028c8f31425 0x3f43b940658892 0x28e35088368143) (w 0x111c01784bd1f51 0x22aa053c4fd14da 0x2055c8bd19d2 0x4947394001834a)) (q (w 0x39cc0a88e40819b 0x2d8477681990102 0x3af207cc03919e2 0x38a466540fd863e) (w 0x4092c5870223 0x194c3188954825f 0x16720a8c5c7128e 0x161c7ac86bd1732)))) (q (q (q (w 0x2acc2678ab682cb 0x5962c3816512aa 0x409785451cd6 0x5de2c38a24825f) (w 0x5da019cba70065 0x197a0d4c001025e 0x28dc446883d1162 0x59c3e9422f9a22)) (q (w 0x2a6475980c70fde 0x21847c78a93070a 0x34440c3822f084e 0x353463581be82cf) (w 0x163c20e8187084e 0x39ac0d48e3f0002 0x1b0c2608b871a52 0x6a4735816719fe))) (q (q (w 0x14940d041678002 0x34447388e6900f6 0x1e6c3bd824b0a9e 0x6a40b381bf805e) (w 0x345c6328d4c82cf 0x1a4c5c18aeb0fde 0x1074688807b10c2 0x432184b70b1e)) (q (w 0x3442117c1670352 0x36c06a824b0382 0xbc3cd81810ef6 0x6a40b384b7045e) (w 0x10c20b3c0010c9a 0x60636f8a45043a 0x1bac22685051501 0xbbc0c083230cde))))))))) (q (q (q (q (q (q (q (q (w 0x209c7c787d305e6 0x10b4138888710c2 0x38fc0c384270856 0x135c0d484b71a22) (w 0x6a40df800102ce 0x1cf4337817c82cf 0x132426282f305de 0x35341db82710476)) (q (w 0x221c44688270fa6 0x1b0c556807b110a 0x3c6a0beca310982 0x1f4c0658f610ed2) (w 0x39b403d806f104e 0x3a3c2a482bd0492 0x38fc13883b71afa 0x26847738b8307ce))) (q (q (w 0x1cec37286bb1236 0x12dc0c3878b0e82 0xb4c2a7817d09ae 0x3e3c11482148197) (w 0x126c03d868f110a 0x1dec125818711fa 0x3b9c06a80db0f36 0x32c01789270cea)) (q (w 0x6a40b382a90a9e 0x3ed443040cb8002 0xc7c51d875881b7 0x189c42083690b7a) (w 0x2f6a0bece3f02cf 0x32c0be4181866e 0x76a065c0010352 0x1d343ae8fcb01ee)))) (q (q (q (w 0x222c3cd8dd50a6e 0x18e44448887104e 0x4fc03d81a98002 0x150c2ed85fb1ce2) (w 0x27842a08352837f 0x6fc31381011206 0x40677d80010196 0x6fe09d81370e1d)) (q (w 0x32417983230e71 0x24a43e98d7d05de 0x209c33c8a930dba 0x39c403d8887111a) (w 0x4c403886608383 0x23ec1df85f706e6 0x36c43588fd0b5a 0x219c410886910c2))) (q (q (w 0x4040e0800080e3 0x19ac3f485128263 0x5406a82af0bfa 0x2a4c74485050086) (w 0x39c409f8e691fb6 0x249c394871f0b3e 0x11443cd877b0d1e 0x9141b685128383)) (q (w 0x35433586eb0fd2 0x3a242828043002a 0x4fc7348fdb1526 0x92c34781c100e2) (w 0x1e6c38f87290ef6 0x4c40178451124e 0x1c677d81010196 0x32e0448b831205))))) (q (q (q (q (w 0x2098c3531205 0xaa4038810102fa 0x4061e78b8280e3 0x26920bec1fb1a75) (w 0x190c52741c187b6 0x70469741db9706 0x2e1c7a286c303a6 0x35320e0c58f03b6)) (q (w 0x7040ed86e10d86 0x20c59541c18b1e 0x26943c88d4d0b96 0x76e5cc83db09fe) (w 0x4067a2810118c5 0xf6c0ed8aaf0b75 0x5f45cc81011052 0x175c6a641018382))) (q (q (w 0x2bd41688ae70cb2 0x2c642a28aaf111a 0x3532080c1010a8a 0x22ec5d285ab155e) (w 0x196446286330f46 0xc7c6b08a1f0cae 0x40433c86dd1afa 0x4097807b111a)) (q (w 0x210a080ce7100e2 0x15cc3ac412f82aa 0x353418f85bd1732 0x30945e383691082) (w 0x1ec0bb888d0c4e 0x2bb2080c0010202 0x222c5bb8537011e 0x218458b86991706)))) (q (q (q (w 0x1e6c3bd88890a86 0x5560008dd50eba 0x12dc0d4818d0031 0x150c0008b170d32) (w 0x55401785db10c2 0x1b2454b401980e2 0xc84191882b03ae 0x1f4c03a806f05e6)) (q (w 0x221c000821113aa 0x644468861104e 0x32cc14d878c82ab 0x32b40ff85790c0a) (w 0x195c2de861d0eea 0xc7c19083230cb2 0x275403a806f1e6a 0x22340aa802f04e2))) (q (q (w 0x1e6c3b6877b0032 0x221c43088270cf2 0x66080807b1112 0x11a431388c11ef9) (w 0x136c1a841558002 0x2ce45d188c917b6 0x2c5c2a081e31562 0x55400088610a02)) (q (w 0x40403d80710032 0x40618f836880e3 0x1c444681670001 0x59200cc01900f6) (w 0x1c62c381510a8a 0x336c1b78a310ab1 0x1e6c3a688550036 0x59600c82a882ab)))))) (q (q (q (q (q (w 0x19e43b685e91b85 0xb9c2b9805c82fb 0x7140e588350ab6 0xfca0d4c79b0e9a) (w 0x70625884b308ba 0x10620edc1f91a61 0x1920f1c3551b1a 0x133c548406591ee)) (q (w 0x18a456541f9827a 0xf5403280048453 0x1965fd83b0800b 0x32ca0fcc4d303f1) (w 0x72c1c1422f8c3a 0x91626382c08397 0x32647e28283152d 0x34c3ca8376848f))) (q (q (w 0x11b206cc0dd01b2 0xb6c03a8299051e 0xa8213bc79b0ce2 0xdd42364279856e) (w 0x15e414c828f0412 0x341c16d8cbf04f7 0x21a4410886703de 0x1d34338886b1092)) (q (w 0x9e416d42838f36 0x9e601f81ef00ea 0xdec479805b00a1 0x2a1c437805186ca) (w 0x1b1c13c818e80b7 0x199433e418f9236 0x25400a828f80fa 0x38540af42a1807e)))) (q (q (q (w 0x57e493895314ba 0x32cc2d3861d1761 0x37543ae84eb09da 0x335c277830c8547) (w 0xaa66e086770522 0x75c38787770a05 0x16a42e083c30552 0x20744298cdb18e2)) (q (w 0x7c40f58dd50eba 0x107401942a990aa 0x297447d84b712ca 0xc4c1dc84fa8067) (w 0x8943d284690a6a 0xafe25b8a6e855f 0xb064b88dfb1671 0x182c2238d3f0625))) (q (q (w 0x271a166c79b0ef6 0x16f42dc42d19de6 0x19e033841885af 0x3e42177c1d31409) (w 0x8c49842ff8076 0x11440854023811a 0x14d4766853e8217 0x12fc09e8030860b)) (q (w 0x4362430d896e 0x1f42de84888653 0x10410d867b0b66 0x247c16d8df9002a) (w 0xa5c202827103de 0x1b1c35d86790eda 0x22d446388bd1b82 0x41748871108a))))) (q (q (q (q (w 0x35c37743538a86 0x97405583bb0fd2 0xdbc1dc89c31156 0x81417f81a715a6) (w 0x249c39b87090e3e 0x231c45e8679084e 0xba442288b51122 0x150c34c832906a6)) (q (w 0x3c6c244807c8157 0xb6c33d8765002a 0xbf41118df90d3a 0x3cd435d86c70646) (w 0x32d417282e30eda 0xb4c33c8dc108ce 0x2114202800104e2 0x20fa111c8c7116a))) (q (q (w 0x1dac0098fd90256 0x6cc691824f0ace 0x66401d8fc9034e 0x39541748d730446) (w 0x381a111c32905a6 0x1b1c3a68d7f0396 0x1e40398dc10f36 0x22f46b9820505fe)) (q (w 0x88c17488711122 0x2ae055859f05a6 0x1d342ad85730221 0xba445e8d730f36) (w 0x2ac34c853505a6 0x72e44c8e068223 0x2242102c43d00cd 0x22f47e482050396)))) (q (q (q (w 0x14d408882ff05d2 0x3d2055c0ab0d32 0x2f3c02840f59afe 0x2d9c48341119706) (w 0x32e20e5c64d0c92 0x240a111cea71752 0x1d438c425d86be 0x71c06f871886a7)) (q (w 0x7bc48f82db1afe 0xd0a1acc2fd06ab 0x2e0c1b5435b85a6 0xf321b0c4d306bf) (w 0x2084434891f0082 0xd5441a8df286db 0xaf41b682970646 0x1aec13889d505ca))) (q (q (w 0x1e6c3bd8dc10d8e 0x4c0a1866086ab 0x1cfc6bf8df913be 0x5644368e61114e) (w 0x348c1258355107a 0x382c54383610062 0x18e42cf82d30a86 0x370436386bb1baa)) (q (w 0x50e055879b0ef6 0xd9c20d85ab0ca5 0x14d40b388b9138e 0xd6c0a186270926) (w 0x50e055879b0e9a 0xdb62a685470c0d 0x23343b281a90d39 0x179c2a5824907e2))))))) (q (q (q (q (q (q (w 0x1db402e85731f0a 0x17615e82710cf2 0x15244568d0f110d 0xb9402e803106aa) (w 0x18e416982e713aa 0x72a02ec79b0e9a 0x37c33041a989ae 0x6a40188d7f0397)) (q (w 0x37e403982e70fbe 0x3984446864705b6 0x17441e88b110da 0x370436386bb05a6) (w 0x22e202ec79b0ef6 0xc40b381a985a2 0x17424985350196 0x1d342cf82d30286))) (q (q (w 0x4a202ec0ab0f36 0x20c20c41438406 0x3a3c2f3841d0ae6 0x247c10d85b30b7a) (w 0x37ca101ca8704e2 0x20d414b8307043a 0xb94171820310d2 0x19e43b6859f068e)) (q (w 0x92c6e086770d76 0x17401d879b0ef6 0x2ac31c85431c16 0xb6c15089de8407) (w 0x191c4538187036a 0x3f7c41e886d1cc2 0xb4c2a18e0b0406 0xbfc6e086c71baa)))) (q (q (q (w 0x93a101c40500ba 0x80c04481b3064e 0x2b4a101c05d0156 0xa864308b3b05ae) (w 0xdb416d81cb0cd1 0xa8414b8d7f043a 0x71c10d82e505c6 0x150c0f7891f0082)) (q (w 0xd1c6fb41cb84e2 0x21a441a88ad052e 0x2ac31c859f0396 0x3d444641cb85fe) (w 0x20f4458886d1cc2 0x19e43b682d30396 0x370433b86c70d76 0x1e6c3bd89270e12))) (q (q (w 0x3d6101805d05fe 0x61c6bf81b5051d 0x218441383750082 0x381c4e3891f1a2a) (w 0x370436386bb03de 0x72e17f879b0e9a 0x2cec150c5bd1081 0x1db413881cb1112)) (q (w 0x2ac24985350cf2 0x3d424985350352 0x1d3402e82ff0406 0x198202ec0ab0f36) (w 0x7bc6bf82db002a 0x71c10e8df30cd2 0xb9417182a5060e 0xa5c1b682ff068e))))) (q (q (q (q (w 0x32cc2b98be281eb 0x12c41b384470aba 0x1b1c16d80c70966 0x6a63cd874d1b82) (w 0x6a2052c3d50149 0x72e01881a989ae 0x4ac13a420383de 0xb4606386d884eb)) (q (w 0xb5e2028a871739 0xd621b9cac91739 0x370c48f82bd05ca 0xd666e086c70d76) (w 0x19321b9c40506e5 0xdd65c582291702 0x2bdc1dc8d89139d 0xde65a085c7129e))) (q (q (w 0x172057c0af00b9 0x17605780ab0a02 0x3432055c3790bf5 0xcdc65c40af82b6) (w 0xb8c1918528866f 0x231c4ea879b05ca 0x167c1748845116a 0x395414b805d0a9e)) (q (w 0x199c22a860a86f3 0xb6c35081ed0a72 0x87416881d70cd2 0x375c18382a50256) (w 0xb8c36386770ef6 0x37043cd834705ca 0x21c442288b5052e 0x1b141bc82ff05d2)))) (q (q (q (w 0x17403b854f0b3e 0xb8c1348df285a3 0xeac3ff8b0505ca 0x19e436e854f0b3e) (w 0xa5c3cd877b06da 0x17472a82e9108a 0x37c2c8437985a2 0x69c175862086f7)) (q (w 0x199c344814702de 0x71c10e837b09ba 0xc7c6eb8307054a 0x181c22a861d182e) (w 0x1dec1b6860b060a 0x37043cd86c70cee 0xa5c17f854f0b3e 0xde471e86990a6a))) (q (q (w 0xb4c02e807705a2 0x128c1b389f0828f 0x340a0b7c0c701d6 0x1db479a83231242) (w 0x22d4422867908ce 0xb9417188c704e2 0x153c2cf82e910e2 0x1740a3853f0d32)) (q (w 0x83c5ba42d185a6 0x83e29f83b51686 0x154c1778f6308e5 0x4a407280eb017e) (w 0x69c0d9824f024e 0x1dc5ca806505d2 0x83c168803b0332 0x1740a3853f0d32)))))) (q (q (q (q (q (w 0x158442d406585a6 0x135c34b894b0c62 0x2fe5c586c280ef 0x2e0c075c31906d5) (w 0x3aa0a3c05d00ca 0x29845a540eb9716 0x6ce2e583cf0cb2 0x32b476580bf0335)) (q (w 0x1db41698b750ae6 0x2e24556419b8cf2 0x16f40cd420f8b1e 0x2dd42c68af70dc2) (w 0x1941698e0b041e 0x17144fa419b80ba 0xb9c32b87d30fbe 0x1b0c52886790eda))) (q (q (w 0x66c6978633017e 0x1941ad81b3028e 0xb9c07587ce841f 0x181a127c05d00ca) (w 0x93c168c29716da 0x1942c7879b0ef6 0x16345b642eb80ba 0x173414b8af70c0e)) (q (w 0xbac3bd820f049e 0x51c0cd85350f36 0x19402e835b0366 0x66e2e5835e828f) (w 0x24740cd86e119ed 0x2fc068810a8337 0x15cc6568ecb114e 0x19e43b682d316ea)))) (q (q (q (w 0x163c041856881a3 0x34414b824e841f 0x33dc2e5820f0b7a 0xb4c018805d00ca) (w 0x19402e819b0dc2 0x22cc1af40d1828e 0x1dc3e7419b9706 0x1de032805d05ce)) (q (w 0x172c03b82970eb5 0x1943cd877b0336 0x27ca03bc53500ba 0xbac1828d2f017e) (w 0x1dc0188535049e 0xb4c0a380d100ba 0x66e032879b0ef6 0x21942288b6d1741))) (q (q (w 0x27d4697858f05a2 0x1e6c3bd819b0b96 0x17403b80310a6a 0xb4c0a380d100ca) (w 0xc144178df48337 0x83e2a7859f052e 0xb8c33787e90341 0x9c417283e7082a)) (q (w 0x20844368865049e 0x1db43bd824b041e 0x1742a786790f36 0xb4c01880650c72) (w 0x34403b819b0476 0x1740328125028e 0x12541828d1a80ef 0x3192092c2ff00ba))))) (q (q (q (q (w 0x81c5d0419b8c66 0x81e3cd877b0c0e 0x309469785cd19b9 0x4940cd82070c3a) (w 0x14d43cd877b028e 0xbfc02e806501a2 0x6cc10340d180ee 0x37c41fc853501d6)) (q (w 0x194c67880ff0c3a 0x161c2e3894702a2 0x1dc01d82ff01a2 0x5f203bc05d00ca) (w 0x21b443080db04e2 0xb8c06040d19042 0x2e3a060c9d505ca 0x3f841b240db9716))) (q (q (w 0x192035c00b00d6 0x17603b805d02d2 0x3702032c6911171 0x1de14b805d0b42) (w 0x11b434f82991a65 0x3d2411f811f01ff 0x15d42bc8d7d05c6 0x341c435886d03de)) (q (w 0x208443388691e2a 0x1aec33c86dd05a6 0x1e6c3bd874d1b82 0xd54101412580ba) (w 0xb4c45f88b70fba 0x4943bd829706da 0x230c31c805d0f36 0x51e02e82e905ce)))) (q (q (q (w 0xa5c50683451fa1 0x9c45038d0282a3 0xc8c0a888b9054e 0x28340f9831f0642) (w 0x49414b8147044a 0x1aec33c876d05a6 0xaec5d041259b82 0x3d2424e846d0c16)) (q (w 0x271c2bc80df01ae 0x21ac436828303de 0x219c4348f151a0e 0x1d346e086bb05a6) (w 0x51e02e879b0ef6 0x19dc36382e901e9 0x51c3cd877b1b82 0x18d207ac12505fe))) (q (q (w 0x51c07a819b844a 0x2bd207ac12505fe 0x71c0f9412596be 0x2ab46d8866e828f) (w 0x68425b87e90d86 0x2eec0188b5f10ca 0x20842a780d1080a 0x3ac1f3836310ce)) (q (w 0xb9c17187cf1c7a 0x151416982e505d2 0x2bd2068c05d01ea 0x1fa40b741b392be) (w 0x3b0464b81970062 0x10540f381b71e6a 0x3d240b8866f1b16 0x153c13882e505d2)))))))) (q (q (q (w 0x249c38f86790eda 0xc946e086bb028e 0xb4c23383230642 0x35540958e7b044a) (w 0xdb42a282d312b2 0x5be3cd877b052e 0xa5c1b680c1117d 0x1aec0a3879b0ef6)) (q (w 0x8bc32a40c19b82 0xfc2de8661013a 0x3d243348d0303da 0x19e43b6827105ca) (w 0x51c3cd877b06da 0x35541128dc10d76 0x28341918321063e 0x1f14006403f852e))) (q (q (w 0x1f7c39f81b71d3a 0x12dc18689a7155a 0xa8c47d8a5d083a 0x15145c281b3114e) (w 0x13f2006c1590256 0x113a0f9ca1f08ea 0x7cc45383bf0546 0x1b43df80250062)) (q (w 0x1fec0ac800d111a 0x4ac18f8325007e 0x3041128d55141a 0x153c169816f0c72) (w 0x3d414b89270e52 0x36068835b00ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644522015),(1,1805962143481282566),(2,581898014790249660051473293334),(4,98967590600839),(6,1080966172868272160),(7,98967590600851),(8,657604719695413264),(12,927843790100889631),(13,119309226369078),(14,7933032308978427805810),(15,14161666199),(16,136903090692231),(17,576949579437758370963938082961),(18,118208171581585),(20,2089335792901638287360090546782218),(23,14362820694),(24,14362787926),(25,596756922297662218694423920672),(28,14698537099),(29,1761313),(30,9150670531436442091634),(34,58830448975883),(35,20267221033),(36,54710497992602620552970380),(37,1040418382992457758),(38,64080706283422559432220811),(39,61964200569817425712857222),(40,968390482010407065),(41,936862535705043083),(44,66528037437472),(45,8670987646370667765874),(46,15772106807),(48,255045873156956282998569000978),(49,284756435538831614969550995487),(50,8855491124144945102947),(51,9150670557278186897615),(53,616565172294882412767007105138),(56,9187564043224971616371),(59,9150422793316574126135),(64,113811735502881),(65,136904768585927),(66,8892371093803075444918),(68,136904969920626),(71,13356429060913209434171),(73,126456119214201),(79,38884340944657124315997140106874069132),(80,708172734943746073946409402399),(81,1598832849539784776),(82,129207314800774),(83,846817182422706425268989124687),(85,827019210767294147997815398470),(87,1058466322848145555),(88,1080982120619196528),(89,465521978768795551508016021619),(90,386577386038335467288713005502982875488282),(92,103911029956634),(93,842272646859301011),(95,136902889349273),(97,15704342561),(101,136904970002546),(102,35394975372388326405099088443415281697),(108,193140409412957761349448032266),(109,1121528813870219417),(113,1117024664419754118),(116,8634116677870652891271),(117,136904701477017),(118,1085496717511090362),(121,968389382498361479),(122,1080990366889304119),(123,492748808054210104164257477494990757494818),(124,986402130129829921),(125,986400482003206258),(126,16175161405),(127,33798563564536711057407633580128467764726517219334),(128,16711041085),(129,8356649896469834601653363630424096),(130,1085496717980836020),(131,1035947225468428422),(132,8855423544313554976880),(133,9186996512698122256406),(134,8080070268882895757334),(136,1121514518608445593),(137,6715331001493094449206),(138,1085497266796888209),(139,32947139713123221101830187),(140,62476170260689030679343862227705405516),(141,16107610289),(142,409845160357314579),(143,63229100089351),(145,163354645944955315847611964280853858877471),(146,616566683747358887126347874419),(151,120410281844875),(152,1121520566660677746),(153,136904701452441),(158,127008090284239),(161,4868313148474243369226288166404230),(162,143611321533501596293037899782),(163,20268843043),(164,5903674262249740066956),(165,1612416774937829446),(168,11142351393308501565495),(169,50180425894266592825286160888082284578),(170,616564870210888824972817063990),(174,129208120205519),(175,8523328109439380848672),(178,113262180171807),(179,136896848994336),(180,136904970133618),(181,8892389116448660373618),(182,539798683504857145659517665418),(184,16644489368),(185,9150404803113427607606),(186,460561755208399362740095238177),(187,136905372786802),(188,12214255649),(189,62476170260689030679289810233936191522),(190,297139765346391501690844233760),(192,9187329823606205292658),(193,8486430115495794229287),(196,12618090910408098717727),(197,3357699275819103510550),(199,1072090532207288853195393327126),(200,16174653495),(201,8892389116448459055219),(202,136904768676044),(205,517972784979566625),(206,74962293205222907535048912),(207,1121523315238363340),(208,284757040333796326963105349664),(209,569518312424578215683681878046),(211,136349911810081),(212,616559124972145320358714949670),(213,136905036882101),(214,517972787999858726),(216,127008023109785),(217,75264487762128769931346074),(223,255045873415228714428810911771),(224,8523382169133892862102),(225,80273610948643),(229,5050770647729221629297492291371046),(230,132506654990537),(231,94018043199622),(232,98416089710726),(233,124804368777350),(234,911160443089524823708710445090),(235,14905419600110310195234),(236,136903627317362),(237,1040430481513177223),(238,99515601338502),(241,69823103854494864977952799),(242,194621209362531),(249,75263712908788635595325555),(251,166037463900202),(252,9187519000082476818547),(254,100066833784966),(255,2332724718724998253256490438705158),(258,9150670557278186889361),(260,284758551601791832739608313890),(262,1085485721588998279),(264,9187559539076192723097),(265,972895731307823218),(266,19109802600157536914418208596308410374),(267,93695994163116321102151711),(268,156546838469044242619863246397053558013962),(272,156547502900490542402913964823707813863430),(273,4381426374125137645248894987280414),(276,136903493099634),(277,10994736881380184383498),(278,4665494005708967104870681561120800),(280,47756739199269914879983646),(281,1058470170803527819),(282,102266125508746),(283,128655344107691),(284,8634013069236539310216),(286,71032472540144030553628787),(288,9150666050928169631776),(289,4169450606049607680042),(290,66528037380128),(291,282282669899700407778874220570),(293,1666451723256750181),(294,116562125734033),(298,8855374001421468041352),(299,35364769950886800243654695),(300,1085496718316224626),(301,113263322300587),(302,136904969494642),(310,11437499269896189689875),(313,517972787932479526),(314,716156463458951195),(315,2332742053813523996023376488685590),(316,767557282543085305570141626390),(317,1282446674325913446501296919814730836045250594),(318,1855549574513688593),(319,8080218887670598983702),(322,127008157278374),(323,391858252256043039),(324,136905372664015),(327,23575307996200166655868934),(329,9150670554527931367533),(334,132506923581613),(335,202317723639856),(336,16711041133),(338,1414163272303001611),(340,318542514434560526362806688835797975908391),(341,100617327632498),(342,102816350888050),(343,66196621561622236322684987),(344,6125867125758188055375005291511852),(345,837768498751094899),(348,113254932422687),(351,968387730009546841),(352,9187496464489939107954),(353,19441987904646748472609581715368853510),(356,1482931),(357,1121520566727778418),(358,66194370739048437453832234),(363,1121528814138835151),(366,74961407666921881160179847),(374,36574212409954727765925920),(383,704545),(385,132506923524303),(388,614087779435304772843621236768),(393,58830449360938),(403,136902889119858),(404,136351925387319),(405,6107562013),(406,74962293200719307907653746),(408,5801383212056397883288890477117471),(409,10670751777),(411,6973643971367699456030),(413,47834259308566),(420,247613398103517349159771635746),(423,9150639002934877700138),(424,9187532508679248216178),(425,50180385232885341968700090921890603026),(427,69823546725036846611693599),(428,31133529595737050024640544),(430,1769969634775760968),(432,9187460451637516664947),(436,16711647346),(437,136903694844104),(438,203417369485362),(441,136905372819663),(442,1121528812057862258),(443,12027664488512367419398),(445,1396163716932059143),(448,41210956511948514418605372182075465760),(462,127006882013353),(466,986406528108871734),(468,136903694098512),(469,792356587435848599388837314592),(470,136904701567183),(471,490934144315301922),(473,7890704121567751854611087714009160),(475,508963938403745824),(480,1017933926738837618),(482,12175256455500821782538),(488,1085496715296178333),(494,136353266720799),(497,1035946125688234105),(498,279806791407756816896328220704),(500,104580127014836858540998687),(508,9187564043226314358990),(509,38884340721807665523239063332728356896),(510,15053088154683460649032),(516,127008023109664),(519,124258908258418),(530,544997682620997665),(532,11207573546),(536,2028471244718340748745637368234018),(538,41210266627736598249541255520867057692),(541,8671010155020405497970),(544,1085494517279621265),(545,511825890805472156874676873483406568546358),(549,72846304013928546737995803),(563,1117024661197520928),(564,120410953375858),(566,32342455257716895141478406),(567,120410684416114),(568,134152364900451),(570,963886882650996851),(571,38385657297625856647109243543734190111),(572,213860313481234),(576,8671010166567828144242),(579,2732169358238705933425692238418129832624406560),(585,136904970092658),(586,102265050841121),(591,1540279456911474758),(592,1540279456911474710),(593,1540279456911376406),(594,1540278906820018198),(596,1040445325590577175),(598,1058466323385409650),(616,2028377149487147582856308617043978),(620,10469253151),(622,1787947744971800582),(632,1558296054712647754),(634,1558296054712582170),(640,136905372819570),(645,1040445325859299417),(646,343),(649,12618090910408166268998),(650,1585333594590093344),(653,52174227224088951577941800193437548550),(655,4243233078744013463607),(656,12618090908207934595091),(657,3449175),(662,136903291977842),(663,193520221224992),(664,132504574402717),(668,194620672491619),(670,842260002139848737),(671,129208120270962),(672,15705358563),(673,15436898419),(674,15705333875),(690,9150548917747116654614),(694,120410080518283),(705,102265185058849),(706,891425031574052344718489354278),(715,122414291183437625738649622),(716,2332729671694228797331117286088726),(717,9150670557827942711496),(718,9187564043223227007144),(733,1058470170803470504),(743,1058458625931321514),(746,1121528812594897041),(748,74962256307208068395270259),(752,517963990832963606),(753,747790745615525802462866235440),(758,517972787932512298),(759,1121528809910419486),(768,503677388429974213412066381604505008832546),(772,1058462474557333643),(776,1044962122311057585),(778,134155586650226),(780,1017933926604693618),(787,16712114290),(789,9187564044872695849074),(790,16443416690),(802,4243161013453393764378),(816,1751918947952836614),(817,1035945575932575878),(818,1769933346462318598),(819,1823976541990764550),(820,14315123789751604543522),(823,15089887040847405711394),(824,3449143),(825,508966136822857760),(826,3514655),(827,3547451),(828,413),(829,3186959),(831,3318031),(833,3186967),(837,3514653),(838,127008023109782),(839,203417369329699),(843,136905573982361),(844,132506923581626),(850,118211392749703),(854,1010270902122921203043815292947),(855,11031603344631304355874),(859,3481903),(861,3547439),(862,1085494517749325969),(863,143617366974359995321851920390),(866,136350045495326),(867,3547447),(871,3416379),(874,1121528813870399654),(875,61964384938171274156474513),(877,1824012830304206920),(880,15772434605),(881,1747451636638908488),(882,3547457),(885,1837523629186318408),(886,3318087),(888,14942272545964605792262),(891,80273610948709),(895,711649014735487006),(897,19109802627393729415829663466943430688),(899,3481935),(900,3514703),(903,31133529438102815655477258),(907,1017933924591100018),(908,50180385232885341968700090921890496518),(910,136351656951838),(911,3514711),(912,9187383856355165241489),(914,113261912768566),(915,222653386579986),(916,3514715),(918,1035908187906162790),(929,118211795632242),(934,3449191),(935,3481959),(942,3416427),(943,1837523629790265373),(944,3481963),(952,544997684231667760),(953,10551929453568162258970),(955,14942272559708702466054),(956,3416435),(957,3449203),(959,1035945575932018763),(963,1053922586415644778),(966,29922832695026112912244742),(971,3039553),(972,120410818732179),(973,420),(974,424),(976,36574212409954727765934112),(979,104575441104955036557066263),(992,136354877718583),(1004,842271545871089778),(1022,103370832354893808502767703),(1025,15436406921),(1036,7969898747490334834823),(1039,819735405792378934),(1041,837749804301860922),(1042,98968060395688),(1048,981864992377716826),(1051,1747451637243011144),(1053,977399330801057999),(1056,16712040562),(1063,136355281272947),(1073,517967839459205205),(1079,124259244089458),(1089,463919145969901590),(1095,124259109585010),(1097,127007486189713),(1103,465522895143708307142464802077541291606022),(1117,70730241085246973819846771),(1124,9187564036628237844594),(1126,1639370194860736556),(1127,1504246261309063238),(1132,13893189713),(1138,1035930179346415677),(1142,129206509478033),(1145,119311441690777),(1149,6174670880),(1150,5906235424),(1152,1080950781651853342),(1153,16711876722),(1161,13893214406),(1163,116562259992721),(1165,3547423),(1167,1360143716006101034),(1171,428),(1173,13960339527),(1182,136355616759923),(1183,8043712770668483002454),(1187,132506923630800),(1189,136904768675993),(1193,3514721),(1194,132505379938449),(1196,136355146809450),(1198,6862904954082770862138),(1199,120410416455834),(1202,1117010367546597430),(1205,1035947225669755014),(1206,48362825755862776908226697),(1208,136904365719666),(1209,124259378307186),(1210,3416411),(1212,127008023118031),(1215,846816880043695580120248672326),(1216,132504909906065),(1221,8633787858466026315806),(1222,33853797224871843798065186),(1223,616564870211051010642616639692),(1224,116560246309013),(1226,132505379922118),(1230,1117025214175510701),(1232,3481969),(1235,127007553347719),(1237,7933032288087505436807),(1241,136355146186807),(1244,16644243511),(1247,1121523315305447612),(1249,120410080534685),(1250,132505379938511),(1251,1612345298024710199),(1253,129207784136843),(1257,132506923581610),(1258,7583793184),(1259,1121520564580032626),(1264,16376537323),(1265,559615093345517799776568885302),(1271,120410617634963),(1272,1040455772025569414),(1279,136905036890226),(1281,124256962101362),(1283,1540205),(1285,132505044328583),(1286,58827899101234),(1291,128107534688406),(1292,1657439569421631536),(1293,66526628208720),(1295,16711852220),(1298,16712007794),(1300,14564335804),(1303,114363102093451),(1306,1058466323049431179),(1307,8855419042361449373723),(1311,15839469781),(1313,977398780709625990),(1318,129207314784443),(1320,1058466323519627468),(1322,100065222246431),(1326,6174736416),(1328,129207314407563),(1334,120410952908914),(1336,124257364779122),(1343,13960339531),(1345,134156526633164),(1347,129207784562893),(1351,126455716831366),(1355,17594266632214),(1358,111829881547431942942285874),(1359,32438948806682),(1365,13208413754460270772294),(1366,136904701575337),(1367,1121523315976364201),(1368,1121520564311597170),(1369,8560329705974331482318),(1372,129206576603275),(1384,30239992709162),(1385,12322934004626561294410),(1387,1121528814205984976),(1395,16711647413),(1400,8338910223695174844530),(1403,136905037021384),(1404,120409073803378),(1405,16175161525),(1408,120410617634973),(1410,3959816221),(1413,33853944681719847509622818),(1414,74962256293718162583183475),(1418,1085494518957662409),(1419,136905372663886),(1436,136904365981810),(1437,202317723697231),(1439,168229171781655),(1446,8892371075658583056529),(1447,127008761258150),(1448,15839223963),(1453,132506386399347),(1455,986405980031524979),(1456,10604478497),(1463,1040450275608092807),(1464,119857371365409),(1466,1044962122311057576),(1469,1085496718383489169),(1473,136903762043084),(1474,1121523315976560841),(1476,8560329705974532849870),(1477,136903761952921),(1479,136905372786904),(1481,128653464518689),(1482,1058472916629209118),(1484,16712007861),(1486,1121528814138654798),(1487,16711639221),(1489,16174653597),(1490,15772000413),(1491,136905372663977),(1492,7969754636150751019153),(1493,120410818887794),(1504,9187564045975429071030),(1505,114363102445643),(1507,16711524466),(1510,1058470170803519626),(1516,12765664863547799822362),(1527,12147990642),(1531,1058460275534569670),(1535,132505044304017),(1536,1666430276136091730),(1538,936862529195171882),(1541,1121520564110164082),(1554,136905574113449),(1556,12618090910408166268950),(1560,1121528812930728141),(1564,14295728242),(1568,6973711533054328791094),(1571,1747451634491203618),(1573,1819509228529131554),(1574,819754099772031030),(1576,119310904795334),(1577,3357703783266283421725),(1578,968391028141899890),(1579,109412029908202684592807978),(1580,981904030141407378),(1581,129206643695786),(1585,14698496147),(1587,69521130730605173787492486),(1589,1450157),(1590,12281397278),(1592,517973337956999210),(1596,16174768301),(1597,13825720464),(1598,1666461612217483346),(1606,7969714102104837243027),(1608,2211005499581924213504224828604426),(1611,1040455773166624934),(1612,58827831918618),(1613,1058470171944542378),(1615,113261912719438),(1619,12617969311018801094687),(1622,202317723697256),(1625,63779392602162),(1626,3221569574),(1627,837768498281513018),(1628,810742502202261534),(1629,8523413693231168536710),(1630,1117012560395837527),(1639,896339319089276680710371368990),(1641,100065222451254),(1642,113261912653878),(1645,8634112154473641828406),(1650,1657391190910009447),(1651,8892141388778314014750),(1652,103367400792108542871592982),(1653,9150287688078612226075),(1655,1630362445917470779),(1656,10604380193),(1660,15772262588),(1663,1080977172481056822),(1664,108203325485551235583762470),(1665,7464223873909382567507512227364898),(1668,1121528814205788361),(1670,129207314800794),(1673,9150666051479267508390),(1674,113260301500449),(1675,134154177323165),(1678,136904768463029),(1680,1116991675178483832),(1681,1058472370632253579),(1682,13355924648408021327914),(1683,8043618171435868438560),(1685,9150666050924947570721),(1686,16174776493),(1687,124806650757288),(1688,98967590600871),(1691,120410080764061),(1692,1080977170870444062),(1694,16711819465),(1696,131955220398129),(1700,1053941280395296874),(1703,1035941176207327271),(1705,9187564043226314096808),(1706,517972784979566618),(1710,1053944579600334891),(1711,50033684906013),(1714,7896044219949998620695),(1715,1035926881885814886),(1718,1630433370859986986),(1721,1117019163639873575),(1722,792720405232156705),(1723,1085495067438088337),(1726,175929444237344),(1727,11437373171306787553299),(1728,136905305702613),(1730,8855373998671816433804),(1733,136351656935452),(1736,91284894117785883143143462),(1738,91284746525816695933976616),(1739,1067482319538487503),(1741,1085494517682217105),(1742,50180425894264476946820392258879422498),(1743,126454441230369),(1744,9150670554528199868616),(1748,129207314800787),(1753,120410483581067),(1755,136905574195431),(1756,129206509478058),(1757,1085496716705767594),(1760,432),(1761,4026925088),(1767,32438814507037),(1769,112443752355270242096021554),(1770,416),(1774,9187564043225508741272),(1777,11437229051169768464411),(1780,111234457600773039487164461),(1784,1121531013564604623),(1785,503637843795665278203456558679590902759458),(1788,117276946786431952537042978),(1797,1058470171944542394),(1799,1414189110893436978),(1802,1585333595462623264),(1808,1121528813870096557),(1817,1085497268072161425),(1819,136353267253279),(1821,1121528812259319953),(1825,136351656951841),(1828,136353267761183),(1829,1058470171474780360),(1832,123616354679158742280585245),(1833,50033617788953),(1834,136351924568119),(1836,136351656837136),(1837,11807033199946923212832),(1838,131955221053552),(1840,1080990366620844071),(1849,711649014735487009),(1852,100066162319390),(1853,136355548889143),(1855,5792966772361025167496),(1857,1121528812796502220),(1858,12027736552154121953286),(1863,202317723697232),(1866,779210707002671249),(1869,6678442016945168629896),(1870,815239504021635225),(1873,1117021362931564587),(1878,1085481323140030609),(1886,16175161532),(1888,136353267761230),(1890,103915124400186),(1892,9187437903399454187670),(1893,1080962878159519856),(1904,13208386729564038815799),(1909,1080992565912535083),(1910,10604445729),(1919,126457662455839),(1929,12765664862997775466522),(1930,8634112156672665083962),(1933,1639370192847331371),(1936,1040455771018895529),(1946,1855545174051389472),(1956,166033839439910),(1957,102264782405665),(1959,131953677172766),(1964,1121528813870252205),(1967,134155653832872),(1971,72845418489151513989038134),(1974,1085462078800461854),(1975,9150638968851158327395),(1980,131952066560054),(1984,986400482003247251),(1986,62129386946608),(1990,1085497266461343889),(1998,136355549462640),(2004,12618036865563303231567),(2014,136350046289950),(2015,132505379864764),(2018,58827899101210),(2019,50031738830877),(2020,136349106503713),(2021,196819494387753),(2023,66526292607008),(2027,414379548256632861),(2028,720663361889706119),(2029,104576326557677776622018591),(2031,131951999451169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fc24780b708e9 0x13f404f403f89fa 0x32dc11b847500aa 0x3a7474a814902ea) (w 0x125401d836300be 0x6642c18f4b1fb2 0x3a41df886080ab 0x25740a688651e26)) (q (w 0x32da04fc86b0256 0x2fc5c58aad1d2a 0x1ebc72a809f00aa 0x160c7a58495036a) (w 0xbfc0cc89270e52 0x15600680f500ba 0x15402e819b0185 0xb14573400d801a))) (q (q (w 0xb4c02ac9710582 0xa84339409f801a 0x59c72a40bf8202 0x3952060c86d001a) (w 0x34602e8541013e 0x189c6128ec506d1 0x3424a80d11caa 0x9c42f140c18182)) (q (w 0x370435d82e91366 0x3242068ce7b00ba 0x32641a780450eee 0x1d1c0f682d503ca) (w 0x40c7a48d0303ae 0x3a8c17183230cde 0x27544ac82e5116a 0x1aec0a3827105d2)))) (q (q (q (w 0xb4c33c8dc10eda 0x153c060800d00ba 0x1161698f9d01a2 0x270c03e8d251155) (w 0x7942d483b90086 0x19bc33487470cf6 0x211445a83210646 0x3d416a8e0e81eb)) (q (w 0x3d240da81e903da 0x89436282e9034e 0x375435d86770eba 0x153c00080c11b82) (w 0x114061800d01a2 0x1161698f9d00ba 0xc7c6e182e3075d 0x16a42de83ed13fe))) (q (q (w 0x59c45f8eeb19de 0x375435d875d028e 0x14d400680c11b82 0x34602e8045013e) (w 0x40e40b80bf1015 0x72414683af15a1 0xfb44ff831f1c1e 0x19dc3ae8cef0b7a)) (q (w 0x8946e08dd50626 0x27c29a80d10186 0x304006805d008a 0x10f40118418801b) (w 0xc8428d40239aee 0x11e40398079188e 0xc40118d7f1122 0x211445a80250372))))) (q (q (q (q (w 0x9a413382d31ae6 0x11613787c304d6 0xabc23c80231d81 0x37e445581bb052a) (w 0xc947e389b9141a 0x5443e180450ffe 0x35cc45e826704de 0x21c419482d30bc6)) (q (w 0x3a8c42288c3116a 0x370433b86c70d76 0x8e006805d05d2 0x1b40b881b11d81) (w 0x22aa04fc0250f86 0x6dc01f81d70eee 0xc41bd89b905ca 0xc8c190812b013e))) (q (q (w 0x1dc14b8d55063e 0x22d4438832905a6 0x370436388451186 0x27e011805d05d2) (w 0x3efc0f382850109 0xc7c1a28c39196a 0x2fbc6908d9b1cb6 0x11e2042c6790dba)) (q (w 0x370c5068c47052a 0x5c07a40c185c6 0x1b40608345196a 0x27c17280851122) (w 0xca4000819105a6 0x211446188b510e2 0xba46ea875d1d46 0x8c2a7800d00ba)))) (q (q (q (w 0x3f1422588aa80db 0x3f1c13380771cb6 0x1b43ff8b05064a 0x3a8c33c86dd0046) (w 0xb4c17488711186 0x11c2011c00d00ba 0x16f45068cef0516 0x1b632b8653063e)) (q (w 0x1b1c35d80450bc5 0x21c40068dc10cee 0x3482022c05d1d46 0x2166cd807797de) (w 0x26041b2862d00d9 0xa0403b409f8882 0x69c022819b013e 0x1d7417488711f92))) (q (q (w 0x17401180c31baa 0x8e194800d0322 0x11610f8269123d 0x342ed8f150c01) (w 0x1d3443388210c72 0x1aec022879b0ef6 0x21ac43480231b82 0x150402a807780ba)) (q (w 0x306011805d05a6 0x2ab40758b831bb9 0x2f046a986110ba2 0x151451240d18b0e) (w 0x30407ac58701a2 0x8c006805d05a6 0x85c0e587dc8183 0x1aec16981ef02a2)))))) (q (q (q (q (q (w 0x52614b8dc10d8e 0x7b441a878d01ed 0x4dc09d8de30646 0x52445b8c99141a) (w 0x1d746e086c70c72 0x1dec14b836d1baa 0xd14152413b8f36 0x37c6bf83590cc2)) (q (w 0x1f746fc81a90062 0x7bc0a882db1072 0x19dc36386bb05a6 0x1dec14b836d1b82) (w 0x228a0a4c2e70f36 0x1ddc07780e503e6 0x32d40db8017032e 0xc8c1a288e503ae))) (q (q (w 0x3264506812b063e 0x22dc41a87db044a 0xb9409d85ef0292 0xa5c1b682e305ce) (w 0x1dec0c885db00ba 0x8c00680c10f36 0x174169854100aa 0x17416980f50046)) (q (w 0x342060c023001a 0x8c02e82d30a8a 0x11430040e5801a 0x30c0cd807681eb) (w 0x150402a80c100ba 0x176011805d05a6 0x1742c38a2501ca 0x24a006c00d0046)))) (q (q (q (w 0x1db40ea40238102 0x1de33c846700bb 0x215202ec67900b9 0x30642e807780ee) (w 0x2074429817910b2 0x2752072c59f001a 0x2004408881300ba 0xd0400088171036)) (q (w 0x74a02ec0e50b3e 0x2be7058039015e 0x409dc0231035 0xd04072805d0293) (w 0x17b4184405d81ca 0x1bac03e84c30086 0x16fc33f824504fa 0x1db4656866f03ae))) (q (q (w 0x7c40f583210646 0x9c465a86790aea 0x217442a885708ce 0x214c0bc88591aba) (w 0x10140068849103a 0xb72072c05d0002 0x1bac015812708f6 0xb407889ab037a)) (q (w 0x16fc0718901048a 0x32b43f2866f03ce 0x3ef417a8cb50eda 0x1dc46e783210646) (w 0x275411286790aea 0x204440a881304e2 0x205c40d88071002 0xd04072805d0002))))) (q (q (q (q (w 0xd0409d402b81ca 0xae00080e50056 0x3f3c02ec41d00cd 0x201440d83e3005e) (w 0x19e000802b001a 0x105c1dc82930b4d 0xbc7e7841d01c7 0x37543ae83e31416)) (q (w 0x201440d802b0126 0x19c40a8225001a 0x5c2033c001100e 0x340898197036e) (w 0xcac05a852e81cb 0xc945828509026a 0x2d649389530d16 0x3940b9805d11f9))) (q (q (w 0x212401580b50fd6 0x2bc4288853103a 0x1f3202ec00d00ce 0xbdc7e28e5b04ea) (w 0x212407287eb064a 0x19e436e800d10ba 0x128c0778030815f 0x106417b83670f9a)) (q (w 0x21740b988fd083a 0x2bc06389270e3e 0x34033805d10ae 0x81407e8e5a80bb) (w 0xc2057c6790dba 0x21747e788fd057e 0x357442b80e3083a 0x1743ae8a0b015e)))) (q (q (q (w 0x19c015800d1baa 0x5e2015c0670682 0xd04006802b0292 0xae006802b02f2) (w 0x32b47c283f11e35 0x1da429c86070c7a 0x367433782fd0e8e 0xbd43b686bb0ef6)) (q (w 0x37043cd83210646 0x17613889d50cf2 0x2782033c1931729 0x314c32c87e5090e) (w 0x3b429a838108a2 0x19c01786990b8e 0x2e5402e88170a16 0x153c40088110b3e))) (q (q (w 0xac40d8807001a 0xc840a940678002 0x9c46e089d50d76 0x20042a78817015f) (w 0x38e40a82251022 0x203c1b3808f093d 0x153c20281a10832 0x1d74493871f1022)) (q (w 0x370a072c8151baa 0x19041cf898d02a6 0x394036861d05e2 0x89440888010a9e) (w 0x1aec33c87890bb6 0x10746ea875d1b82 0x25e4017881511fa 0x19c07188fd083a))))))) (q (q (q (q (q (q (w 0xac285800d100e 0x1b8a033c0011036 0xfd42be880f0766 0x286c7c280a508f6) (w 0x101420e89171d1e 0x249c38f82711022 0x203a071c6790eda 0x2ae437f8da90ffa)) (q (w 0x204678850b01c6 0x2e5417f881b0a9e 0x19c493871f0056 0x206000800d100a) (w 0x2d34071c3d116c1 0x344028eed19e2 0x20440b802b00ce 0x10747c240818002))) (q (q (w 0x3c8401a8573011a 0xd72072cd130ad6 0x11ec33e8f850afa 0x105c126807d083a) (w 0x33bc1dc804307da 0x1fc07285350626 0x206c2028eed19e2 0x37543ae81991022)) (q (w 0x3d2400b81e704e2 0x370435d8225102e 0x20440a88070056 0x4006880500ce) (w 0x27c5f78ce6802f 0xbfc07c880f0ffa 0x37543ae89270e3e 0x33c421e8b61102a)))) (q (q (q (w 0x201c40d802b0a16 0x3440280670102 0x212200bc0170002 0x34429881d00ba) (w 0xbd41f784308087 0x1640af821d0642 0x214405789d5048a 0x167c2a780430902)) (q (w 0x34429881d1092 0xac006885910ba 0x1761a080168087 0x1e5c72d40438086) (w 0x18746cd831f0c0a 0x27841e88ebd0a6a 0x114428487eb0d32 0xbc18188510e06))) (q (q (w 0x153c202801b027a 0xac285881d0b3e 0xac12c800d10ba 0x213a021c05d0086) (w 0x207c3cc8c631ada 0x6844d388510072 0x23f4017875d083a 0x101400d813d1baa)) (q (w 0x142c00b88530a9e 0x19e006885d0056 0x207c237815b09f9 0x187408c407d8072) (w 0x1f4428850500da 0x1d7420e83ef134e 0x19e46ea88fd0f12 0x21242a780af02be))))) (q (q (q (q (w 0x142c00b8853103a 0xac033800d10ba 0x10c0068d5d10ae 0x5e200bc0170682) (w 0x5e006801700ba 0x3232015c00d0665 0xfa40de8b8b01ce 0x208c72983b90f9e)) (q (w 0xd84691802f0cc6 0x1a44ba87af11da 0x8440388651baa 0x150c70580170686) (w 0x15e44668cac8087 0x1bc33086690ec6 0x3cd4190832300ea 0x20c413889d50122))) (q (q (w 0x1db47ed88a3114e 0x370435d81470cf2 0xc8c180806080bb 0x275478980910642) (w 0x204c40786ff04e2 0xee4125805d102e 0x37545e689750ef2 0x2a1c1b0802f1a46)) (q (w 0x167c00b83430042 0x10e02185431c16 0x4c202ec167002d 0x29406588411b2e) (w 0x240c25b88fd083a 0x5c1a180430042 0x19e05281f88087 0x166403a818d0441)))) (q (q (q (w 0x1014410880710ca 0x1f1c7ed87d680fb 0x16dc07582f30772 0xbf42de8db91be6) (w 0x51c0578d030436 0x1de43b686bb0496 0x3704190832312ea 0x27541388dd50cf2)) (q (w 0x153c2cf8639001a 0x84033802f014a 0x229a03fc0170686 0x22c440b808188ee) (w 0xbc03e807f107a 0xd0c01080a500ce 0x10c2a7859f002e 0x67c0e88af080cf))) (q (q (w 0x1ac2dd83cb07b2 0x12045578b851562 0x8402180670a7e 0xd92021c0170686) (w 0xdc633891717ee 0x39c73f80b71d92 0x6640108d231ce6 0x3bb46788b610076)) (q (w 0x14c5d2823480cf 0x5c0758db9086e 0x19c6788b611dda 0x10e02180170686) (w 0x1c9c35f87831ba5 0xaf4035c07500de 0x2446ea89d50ef2 0x344108f151046)))))) (q (q (q (q (q (w 0x8408480430c72 0x1f601c8343002e 0xf241b283a70105 0x1fe48b824d0832) (w 0x1ee411280910051 0xac403f87bd0022 0xc8c034806f028e 0x37044ea86bb0642)) (q (w 0x840848271001a 0x10c6c083430072 0x333a008c07d002e 0x1d7418f8807140e) (w 0x10c6ea89d50022 0xd0c00b80210212 0x25c30540118072 0xaf4035811d08ae))) (q (q (w 0x21946ea89d50ef2 0x208443688071e2a 0x10c00b8639001a 0x8541cb83768053) (w 0xc042ae8f85114a 0x75c65a8579044a 0x1bd43cd874d0e1e 0x1bc03a87270cca)) (q (w 0x1f633c876d053e 0x32401782110fb9 0x4dc64c8a9701aa 0xac203fc0170536) (w 0x275415e832300fa 0x1aec202800d04e2 0x48c185407d9b82 0x22fc0328a37008e)))) (q (q (q (w 0x1fc03e88b11dd6 0x370436786bb028e 0xd0c00b86391baa 0x11e00880290086) (w 0xf0c33786ad0e1d 0xaf419181eb0ef2 0x370c65a8dd50626 0x203c40a8271044a)) (q (w 0x204440b88131316 0x18e401480471002 0x460088043002e 0x32d41908323037d) (w 0x9c44ea8225048e 0x208c39681c30dee 0xe438b81090f0e 0x150400b8021001a))) (q (q (w 0x5c0b3886c8053 0x3bac51b8a9e808f 0x15044b8828b02ce 0xd0c00b8029008e) (w 0x205a014c0110086 0x5c008802902ce 0x8640c685988023 0xeb4017812510ca)) (q (w 0x153c202886700de 0x2e146e086bb028e 0x492014c0170a8a 0x5c2a28b85075a) (w 0xa7c23b83fa80fb 0x1db42a7800d04e2 0x22c4040407f8cf2 0x51c014807d00fe))))) (q (q (q (q (w 0x422014cdc10d76 0x22fc1238a370072 0x51c014804700ba 0x840068dc10d76) (w 0xd0c0218011002e 0x11e62c89028053 0x1f6155846f0a59 0x1f40e981d10c29)) (q (w 0x1f631380210072 0x204440b83e51029 0x153c01488071002 0x46021800d0022) (w 0x846cf877f0bd9 0x2e4c11283430076 0x4400b80430b06 0x4fc05c816c8053))) (q (q (w 0x10dc02f8b7100a6 0xa45c280eb024a 0x136401d8199002e 0x2e4c2c18cf11dda) (w 0x1fe00880430a8a 0xec2a0807d0261 0x309468b818080fb 0x2063138369064e)) (q (w 0x3bb403f807d80fa 0x4426c8043002e 0x1ff45b8407f8686 0x3e14092841d0a56) (w 0xa45c2856b0ae6 0x249c65a871f03ce 0xbfc01d80170a8a 0x89440b82710022)))) (q (q (q (w 0x1fc4038043102a 0xd0c7768b6100fa 0x460218011002e 0xa600b854305ae) (w 0x2e2c0178d650219 0x10e25b8c311706 0x174465b86330cb9 0x349c4c78ba31d8a)) (q (w 0x10743d78e3b0086 0x12dc01488fd00d2 0x10e00b80110512 0xbc3ee80cf0219) (w 0x10746188b831716 0x1f6a03ec4b711fa 0x4341dc80cf0bda 0x2e0c5c5802f082e))) (q (q (w 0x12dc47e841d1862 0x89400b80110512 0x44144802900fa 0x263a021c043002e) (w 0x12dc47e841d1862 0x1f600b80110512 0x1972021c0430052 0x174c7ac8e211be2)) (q (w 0x151436a8aaf1a62 0x1fe2c38b9906e6 0x5c00880430686 0x5c1b980108087) (w 0x25cc08389948107 0xa2404185411672 0x4400b83430042 0x440bb80430107)))))))) (q (q (q (q (q (q (q (w 0x20a021c043002e 0x11ac5af40298052 0xe437f84fb15ee 0xee403e8d090042) (w 0x262c63883130b7a 0x204c00b80110686 0x201c0148815044a 0x5da014c0830086)) (q (w 0xd0c00b802900fe 0x29fc2f640298022 0x17540078e728087 0xdd4114862b00a6) (w 0x19c5c982250086 0x10f477680211b3e 0x612007ccf11c76 0x1674167805f1a3a))) (q (q (w 0x161c7ac8db701b6 0x160c21e8e3b001e 0xd0c7768b6119e2 0xa40cc80170022) (w 0x346368848801f 0x182008c00f030e 0xee478983010282 0xd840178d23179a)) (q (w 0x2a1c39483210646 0x214413889271b86 0x34429885910aa 0x150c7058011002e) (w 0x2142010c00f0682 0x1fac15483b91386 0x9c46e78cb50626 0x216466d8d5d10ae)))) (q (q (q (w 0x3a014c00f001a 0x4401080290682 0x3402e8f788023 0x26fa008c011001e) (w 0x275410d831f1b72 0x5c2a7801b015e 0x2164429881d1092 0x4400b8169001a)) (q (w 0x2ba010c00f0682 0x207442988591aba 0x442a7800d1092 0x4600783410042) (w 0x1502010c373002d 0x6c31380551b6e 0x3400b8405162e 0x3c1a080110042))) (q (q (w 0x3e006800f0666 0x3c00681651009 0x109c13882308023 0x6400bc8171016) (w 0x62010c011001e 0xea2008c011001e 0x33fc02c885d0036 0x660068859001e)) (q (w 0x9c402c884502f9 0xd0400c4029884e 0x16442e40198042 0xd04007800d19fe) (w 0x2fc42640438042 0x10c00c800f001a 0x347bc80210682 0x3c63d40198042))))) (q (q (q (q (w 0x3c0068cd48043 0x34e469540438682 0x156000800f0032 0x14d465a8863022d) (w 0xd9c2b7856903ce 0x1cc03c81ff093e 0x2cec7c283f50ae6 0x286c3b6871f04e2)) (q (w 0x2e5433c8927084a 0x204440088070b3e 0x12f40078d391016 0x367202ec01905fe) (w 0x3e142e0857f05e2 0x1adc1388b3b044a 0x1745c9879d1342 0x6440d800d1a72))) (q (q (w 0x202c4088801100e 0x1542a7800f0002 0x3400c81790682 0x5e40008f4e80ab) (w 0x15602a800d0032 0x1764018a8f1ae9 0xcec5b884471469 0x249c38f836f19d2)) (q (w 0xb1c024406185fe 0x18406382e10566 0x34540cc89cb00ba 0x5e46cf8b61001e) (w 0x1267398543001a 0x17b45b883b90ad9 0x1245c9822518ae 0x3c68a8e7300ae)))) (q (q (q (w 0x1e743b0858316c2 0x31ac6ba40499b3e 0xb8402f81f51a62 0x3a6c09382b31716) (w 0x66402480f1005a 0x640bc8eed16c2 0xb82024c055001a 0x200c01a8365009e)) (q (w 0x2dc7648e7f0e42 0x124003800b01ce 0x5e47768b610332 0x2e02a800d0032) (w 0x2e4c2da85bd1675 0x157c10d82250a6a 0x34541b785831e92 0x103a024c2ff001e))) (q (q (w 0x12dc223864d0296 0xb8406388830676 0x13e3ce874f06de 0x283202ec25d1dd9) (w 0xa2c02e8b930202 0xee402481e7009e 0x1c1c3a7800b15a6 0x367c3ce89a10d6e)) (q (w 0x5e417f8d150b06 0x3c02a800d0032 0x12667880188017 0x32ec17085351801) (w 0x316c2e78d84809f 0x13c0f38f490436 0xf4c0978b7108a2 0xec0cc8ec906ca)))))) (q (q (q (q (q (w 0x1e6c3bd879d0d6e 0x5e4099800f05fe 0x1547ef800b001a 0x645b080571dda) (w 0x109c7c2405d8092 0xb7c2b782710ae6 0xe3c68a8e7300ba 0x2c00681790266)) (q (w 0x3bb402480551fbe 0x17600c803b001e 0x2b4228823d16e1 0xec00782e1009e) (w 0x340bc80e705fe 0x94c67c404f9dda 0x86c62d8d850116 0x17c02781e71e92))) (q (q (w 0x1740738ec906ca 0x1e7435b8b610332 0x5e4099879b0ef6 0x1547ef800b001a) (w 0x13e00c8eed0092 0xb41708e9b0565 0x66400381fb01e2 0x15c202ec00d02f2)) (q (w 0x2e4c2a2822503ee 0x4cc02e838f009e 0x2c01d879d0d6e 0x3c2c18b610092) (w 0x15400c8eed1fbe 0x2c7768b610102 0x12400c80551fbe 0x452005c0190056)))) (q (q (q (w 0x32e42de8ba9147e 0x150c34c899d199e 0x3c474d8ce7100e 0x344028093005a) (w 0x206c0058dd50eba 0x315401740198002 0x2c20e89551f9e 0x3a6c6738019011a)) (q (w 0x2c049802d01e2 0x3400088051036 0xdc5c481288033 0x14c405e8589162a) (w 0x3af469685451972 0x344028b4d001e 0xcda015c0010016 0x645a6802b0672))) (q (q (w 0x2c0068001100a 0x370c15a81528057 0x1adc04f826719ce 0x346ea879d0eba) (w 0x153c40888010016 0xac403804b044a 0x47de80010032 0x640de8fbc8033)) (q (w 0xff200cc0210002 0x1d7c47d8a5d083e 0xbd4134866f0a2a 0x249c6e1895305e2) (w 0xc9440888011036 0x3c000880b100e 0x6600080190fca 0xa010c66f0ebd))))) (q (q (q (q (w 0x264070868700e6 0x249c441871f1f52 0x12f400982ff001a 0x34402881b0126) (w 0xbfc007880b1002 0x43c00088130032 0x32ea001c0191dda 0x2e4c2a282250852)) (q (w 0x174071803b001e 0x2d345b088070696 0x34000880519e2 0x26c333402b8016) (w 0x3f1403980790d56 0xd1c17a8d95141a 0xac02582250696 0x2004403881b001a))) (q (q (w 0x202c6e086bb0a9e 0xc00c800f0002 0x2c2a000c0191dda 0x3dc1de8a0d056e) (w 0x333c1128fcb0b52 0x1a6411d88151316 0x18e400585db0bde 0x202c4088801100e)) (q (w 0x1d3c6ea875d1026 0x42a1800f0f3a 0x2f1c2f740038022 0x4400180010016) (w 0x2c0388c7a8007 0x5dc0008003001e 0xe000800b0006 0x3c001807b0571)))) (q (q (q (w 0x2d845d185ee8023 0xc008800b0033 0xbc41d740018002 0x270c3f58b050007) (w 0x315c1f683b910a2 0x215c6ae8cef0b52 0x1e743b0869919b6 0x2074426885510ba)) (q (w 0x150c005800d1092 0x460008341001e 0xd344b2829102f5 0x187418f8b6f0c0e) (w 0x2984329865903a6 0x171c29a8e331f02 0x442a785db0d32 0x1dec3c4801b0002))) (q (q (w 0x254c28a893d0f36 0x213433c86dd124e 0x2174424881d001e 0x702015c00b001a) (w 0x1b6c625404981de 0x22ec221847b069a 0x10741f782f10d7a 0xbc4b28fcf1c2a)) (q (w 0x24f43c480110a9e 0x1b7449389530a2a 0x214c007884d0cf2 0x3442e8849103a) (w 0x5c2015c02b0016 0x6c49e802b0092 0x44000800b001a 0x402180010682))))))) (q (q (q (q (q (q (w 0x3c4c04a80e08023 0xdc420382f70d06 0x385428985e1106e 0x214c01789651f9e) (w 0x145449387290e3e 0x3c42686790e6e 0x334a015c00d10ba 0x1fac0158043804a)) (q (w 0x214c4268851016a 0x3c0068849103a 0xd040088001030e 0x400683330002) (w 0x2134021802e8023 0x552015c00d001e 0x2c015836f0156 0x1c1c42a85430002))) (q (q (w 0x3c42680110f3a 0x2c0088b8f001a 0x41a0800d0036 0x215c04786048057) (w 0x192430e869919b6 0x150c00580b510a2 0x1d8400d8853103a 0x1fac3cd877b0f3a)) (q (w 0x5e400888490056 0xae0008341001a 0x2c006801b171d 0xac00880010682) (w 0x53428680a68023 0x4006800f109a 0x114c23c402b8022 0xdbc70a849f106e)))) (q (q (q (w 0x334c012802f12ca 0x249c39b871f0a2a 0x214c40e88510cf2 0x3442e800f109a) (w 0x3442e80010056 0x9a417880208057 0x108c5828a5d04d6 0xe944b288fd0043)) (q (w 0x3c4268853103a 0x212401587eb10ba 0x2142021c011001a 0x214c40e8849016a) (w 0x1fac0218049801a 0x3442a800d0056 0x1af2015c0010682 0x31347e78cd3083a))) (q (q (w 0x21340058bef1746 0xe94017885d001e 0x10e015800d0022 0x10c3f580211f9d) (w 0x441d2802f12ca 0x2134429881d1092 0x86006885d001e 0x145401980a303c9)) (q (w 0xefc4a980250626 0x215c6ae892719a6 0xac2a7801102d6 0x3c42688530016) (w 0x84428800110ba 0x8402487eb001a 0xccc0008341001a 0x1404007c001001a))))) (q (q (q (q (w 0x1b2005c00b0022 0x215c3ce87610c4e 0x2124008800f0016 0x11c59c400b801a) (w 0x41a0800a801b 0x2005c2fb0003 0x1f64000400f865e 0x860b180008023)) (q (w 0x2012c1610001 0xc54000402b82ae 0x10e0a78000805f 0x2024c31d0001) (w 0x2c115404b866a 0x15619e8000809f 0x202ec33f0001 0xc3c00040618636))) (q (q (w 0x1b6188800080cf 0x2038c2ad0001 0x29340004073862e 0x1fe5cf800080fb) (w 0x2040cb510001 0x310400040838c32 0x23e4f780008117 0x2049c0bb0001)) (q (w 0x278c000409593ae 0x28e0058b3e813f 0x2052c1ab0001 0x2c6c840a79602) (w 0x2b653880008157 0x512057caf90001 0x14f400040b58016 0x2ee11980008173)))) (q (q (q (w 0x205ecf5f0001 0x34dc00040c998f2 0x2c6058800081c3 0x9e2000c0b30001) (w 0x2c0c740b38016 0x2e005806a81c7 0x1ae025825b01c1 0x25c04c8cdb0c15)) (q (w 0xbc1b4409781a6 0x3967b788bc805f 0x1fac42889651abd 0x18e25e806281cf) (w 0x2a5a017c02f12e1 0x8439640ed802a 0x11441434021804a 0xc44bf8cbd12ca))) (q (q (w 0x1da077c9270e3e 0x51c14f8d7305d2 0x19e43b682711e92 0x86c03bc79d0d6e) (w 0x367a078cf9d0b3e 0x1adc10d8271123e 0x3e7407881790f3a 0x196412885d881e3)) (q (w 0x60a078c0f100da 0x3de1388f49123e 0x3e7207cc11d0f19 0x4062cf807780ee) (w 0x9c415e826306a5 0x2441008f9d06da 0x4370828b104a 0x71c233831f0092)))))) (q (q (q (q (q (w 0x1c743bc86b70202 0x3c42a18dd50f3a 0x75c1058cac8203 0x176432c823b0b7a) (w 0x1d403780910cce 0xc7c15e829f0002 0x1db42338271028e 0x3e743ce86b70cf2)) (q (w 0x390c07881010e3a 0x444116803081e3 0x3dc3ed8a871a1a 0x4061388543123e) (w 0x42600080910e31 0x404086c21b04c6 0xc7c07882e705ca 0x1d403d89d5057a))) (q (q (w 0xa7c3ce86b7028e 0x40633c876d04e2 0x90c2aa85210015 0x9c433c876d195a) (w 0x43e3ce86b71e92 0x75c38780d50b2d 0x1adc7a4810f0492 0x1bc4ea82bd0f3a)) (q (w 0x19e43b68271053e 0x31340188201021a 0x3434370836110a2 0x40442a884d150e) (w 0x18e42a1807b00ea 0x249c38f867501e2 0x1adc0a38dd50ef2 0x275415e831f0f3a)))) (q (q (q (w 0x19e43b68271053e 0x8fc35780aa8203 0x7bc48f82e50157 0x167c0808813100a) (w 0xaf43ce86b7028e 0x1db4138829f13aa 0x170407c41018cf2 0x187465688a30c0e)) (q (w 0x44434b857312be 0x1d44ea82bd1296 0x3e633c876d00de 0x6cc48b80370471) (w 0xc41168d810072 0x1eec16c82d501f2 0x3d2407b88b70fb6 0x1a403d821b123e))) (q (q (w 0xb9c138879d0d6e 0x7bc6f4403785ca 0x199c38c875703ae 0xb9401b80010122) (w 0x37543bc80f10c72 0x4044ea82bd063e 0x1adc0a3806f00ea 0x1db4138829f0f3a)) (q (w 0x26c16640378cf2 0x454b88510436 0x2c0488097023a 0x18e401b8cdb10ae) (w 0x51c6ea877901e2 0xaf418f879d0d6e 0x422005c10113aa 0x247c172821b023e))))) (q (q (q (q (w 0x204c402881503de 0xaf414f81010016 0x27541388147063e 0x19e43ce876d0d6e) (w 0xde3708cb88017 0xb8c62587191b85 0x80406e8597023a 0x229c1b08ecb0062)) (q (w 0x1d45438d0d0dc2 0x1e7433a86b71cba 0x20f40788543124e 0x398442c88171162) (w 0x1d3c07a40f78016 0x37543ce87790d6e 0x22e407b8065117e 0x2c41e88b110b2))) (q (q (w 0xbfa005c0f10c72 0x2dc4493871f0312 0xec5b0804b007e 0x39fa078c1991dda) (w 0x12400080350152 0x3c47a4821b006e 0x1e7435b8fdf0a86 0x2d840258eed19e2)) (q (w 0xde0bc8d9f03de 0x9cc0d6827b1539 0x114434780370186 0xfc0f7824b16e2) (w 0x2d847768d9f0096 0x5e417f803b0332 0x2c6ea87791fbe 0x3bb4025803e8017)))) (q (q (q (w 0xde01d819916c2 0x274c2e3806d0cb1 0x35ca054c00b0a86 0x106c41340c385d2) (w 0xd9c2a483b90412 0x14dc13981ad0626 0x1802078c07b1366 0xba411f88b501ca)) (q (w 0x3c40e3825f1b86 0x1dec3ce874f0bb6 0x30c3e080e58f36 0xc7c0018dc28187) (w 0xc4c2de83ed0cb2 0x2ffc426400398e2 0x98c2af836700f6 0x215c03487ad0006))) (q (q (w 0x207442a8cdb10ba 0xe3ce874f0186 0x2a600580a90e3a 0x4142f7807b1739) (w 0x38ec44540c3853a 0x1ea2078c7bd1a92 0x8242de88271f1a 0x3b841398c710a92)) (q (w 0x1ec034826701e2 0x180207ac1ef123e 0x14dc77080450a92 0x71c03d806901e2) (w 0x1adc31c85db01ea 0x1e6c3bd879d0e9e 0x1eec71d8efe81e3 0x6440788d6700d2))))))))) (q (q (q (q (q (q (q (w 0x6c03d8b1681e3 0x6447b640f181e2 0x18e406180f1100a 0x2a600585430152) (w 0x30e2ad820b0b09 0x65401840f583de 0x1d3c2ae833b0ae6 0xd9c07740f78f3a)) (q (w 0xae421e8d0d0832 0x3be01d8cf100f6 0xd9c6788bff0571 0x1d5c07a860301ee) (w 0x18e4082807b0e4e 0xb6c0e4829901de 0x1e743cd874f0ce2 0x5e406e85db03de))) (q (q (w 0x2c2a180a905fe 0x30a077c0a91b3e 0x176c4d9853705d2 0x1064004896a8187) (w 0x10f471d8191162e 0x1d5c67882b90186 0x72414c807b0e4e 0x37401d81ef05b6)) (q (w 0x1e743a782ff02f2 0x3bc6cf879b0ce2 0x2e9a004c0a90016 0x1c740828eed1716) (w 0x30e2a1829d1972 0xd9c20c843d19e1 0x205428f82731016 0x2440981ef0186)))) (q (q (q (w 0x2c05482ff02f2 0x167c12f80768013 0x86c16480488017 0x24007800b196a) (w 0x22d438c400b83de 0x2c3e04077828e 0x3d22005c00900fe 0x9c44ea82e50156)) (q (w 0x193c2b985e68153 0x217405286330b7a 0x296429881d03aa 0x6c42c827113aa) (w 0x242cf800b10aa 0x362005c6790eda 0x9cc11380ab8736 0x101414f82771dc2))) (q (q (w 0xb944ac8f49068a 0x119c1208f9d028e 0x19e43b6800f15ce 0x7bc3ce874f0d6e) (w 0xc7c57388bc8187 0x30c45c89d505d2 0xb6c04c860a8187 0x3d2408f846d0532)) (q (w 0x262c0f78ee10af2 0x20444098817102a 0x1d3c35b82b50186 0x1e6c3bd86710f3a) (w 0x10745e183128133 0x2aac3b8826306ce 0x30e3ce874f1a02 0x1c940618ae710b9))))) (q (q (q (q (w 0x215c4ea8271063e 0x26442a885919b6 0x32d2005c0090016 0x34c136409983de) (w 0x2c57d800881df 0x2403f87c081eb 0x1fc072871c81ef 0x2c00480f703de)) (q (w 0x98c13940f781ea 0x10641dc83670b52 0x1c9452a843d082e 0x201442a879d0ec2) (w 0x3d407b885719b6 0x2b9c721400b8016 0x26004800b001e 0x274c2e380730cb1))) (q (q (w 0xb6438c400b8a86 0x9c4007c2e505c6 0x20d445688b91afa 0x326c35281ce80e7) (w 0x272c5438361004a 0xb9403b40258a86 0x119c17182e904e2 0x1cc0f780251f3a)) (q (w 0x1adc33c86dd01da 0xc406980c70f3a 0x4ac0058a9701ba 0x8fc02740778012) (w 0x1c9c3588f491afa 0x1dc6a78e5d104e 0x1b7435b80d300de 0x2c33c879d152e)))) (q (q (q (w 0x167c004812b00f6 0x1de1748f6c809f 0xb8c0548817053a 0x20042cf879d0d6e) (w 0x13c40981ef1022 0x1b2c17c404f8a86 0xc406a80cf0cce 0x217462680250402)) (q (w 0x275415e81d5014a 0x31c370806f04e2 0x2a5c076884d0eda 0x4ac2a1807b0cf2) (w 0x2014429881d0b3e 0x2c42c88550036 0x362005c04f0012 0x9677082730aee))) (q (q (w 0x1944e380ab0ab5 0x7bc3ce874f107a 0x142402187f6809f 0xee449f872d09ea) (w 0x105c20c8a2f0042 0x1eec039843d041a 0x9ca010c12b1112 0x1fc07840658412)) (q (w 0x92039c1ef01ca 0xb8c054402583de 0x51c01288af014b 0x840f78073009e) (w 0x3b4018809700de 0x1dcc54b806900f6 0x1aec33c86dd0256 0x249c3948dc11236)))))) (q (q (q (q (q (w 0x863cd877b0e9a 0x47c174820b01fd 0x1e6c3a68ee10ef6 0x7bc1718065043e) (w 0x200440888151316 0x2c00480211026 0xaf40618dd28043 0x1dec4ea82710146)) (q (w 0xa2400140258f36 0x6c66d802510b2 0x1ec426885710aa 0x25c39387830d82) (w 0x4ac3cd877b152e 0x201440e800b0012 0x3c4ea40038042 0x1a34443888d1a82))) (q (q (w 0x1dcc06380d30062 0x246c03d8075152e 0x2e6e086bb028e 0xb94138829f0e31) (w 0x1aec33c876d13aa 0xeb4586400f9b82 0xb6c15b800e8043 0x51c363807501de)) (q (w 0x62a012cdc10d76 0xfb420d83c506ce 0x1d7418985a50772 0x2864602404f9baa) (w 0x1e32032c6790eda 0x137437e804f05c6 0x63403d807500de 0x95a027c1e904c6)))) (q (q (q (w 0x128465984850732 0x13c04d809d0a42 0xa7c03285c10b7e 0x1db4012826104c6) (w 0x51c493871f0cf2 0x960c68dc10d76 0x2e140928599114d 0x8401880251f3a)) (q (w 0x51c03d85450a9e 0x2c0c68dc10d76 0x37a40eb40258006 0x1ac3f740658eae) (w 0x24409688850002 0x2b9c03287270b2e 0x275417282e3063e 0x221c4468ec105d2))) (q (q (w 0x246c33c876d00f6 0x4ac6e086bb028e 0x1bc40324001831a 0x49417188a500d7) (w 0xba44ea82e5170a 0x9445f88af12b2 0x51c00580010042 0x1d42a280030a9e)) (q (w 0x370435d86790eda 0x11b462582648003 0xb8c17482e5116a 0x10f41248c04804b) (w 0x370c01887c3009e 0x9841318c9705d2 0x1d4393802503ce 0x3446e086bb00d2))))) (q (q (q (q (w 0xfc45540258a8a 0x396402581bd192e 0x362c0f382e91372 0x9409c812d01de) (w 0x370436380690256 0x12a2012c54501a2 0x370448d8a970ee6 0x7240e28de2807f)) (q (w 0x3704363803f004a 0x40688e4912b2 0x42a000c5450006 0x34438e402585aa) (w 0xfe00085450006 0x3a027c001002e 0x129400a82d901ae 0x3ac228891306ce))) (q (q (w 0x4943e382e3101e 0x203438e82e7170a 0xfc40b804f0042 0x440089270e3e) (w 0x207a000c5450006 0x127c6d98447011e 0x10644b2836712fe 0x1514068843d134e)) (q (w 0x249c38f880514aa 0xc392813d0062 0x1d7a007c0010036 0x10b403184351ca2) (w 0x217417a80591c2a 0xaf41388853103a 0x175c32c401593aa 0x2b9c3188c4d06ca)))) (q (q (q (w 0x545c28aad0c92 0x3c42c89d5063e 0x4f401886790e6e 0x400d88050e4a) (w 0x1da000c0030a8a 0x5e00b800f8322 0x2a440682d90049 0x1c7417186bb075a)) (q (w 0x5c0ae880f1b82 0x2004408800f102e 0x3e00180010b3e 0x1b462d40179c92) (w 0x18c45ad8d3d06ca 0x5c0688ad70ca6 0x8600180010b8e 0x165c075807d1109))) (q (q (w 0xb9c17180650fa6 0x1db448d818d05ca 0x19e46e0800b13aa 0x209c44386390a9e) (w 0x8400b8e5d00f6 0x5e00780030002 0x11542908e85194d 0xa7c03286ed0e4e)) (q (w 0x1c7c35d876d028e 0x370433c82e505c6 0x1d413889d5124e 0x10142a785988043) (w 0x84453883d01ba 0xeb4018837302ba 0xc000854f0c72 0x9600b8405001e))))))) (q (q (q (q (q (q (w 0x5c00181b11371 0xba4010403f804a 0x3c001854f1f3a 0xc40128017080a) (w 0xeac6754021807e 0x2a5c37282e91156 0x37401083031b82 0x5c012803f0062)) (q (w 0x3e0018001001e 0x224c1b540178e4a 0x6c00b8a5511da 0xc000800f100a) (w 0x1c0c04586588043 0x96018881d12ca 0x5649389530029 0x5442c85c70049))) (q (q (w 0x4f4018815d10a2 0x20140108017080a 0x42cf800f0036 0x36a000c0030a9e) (w 0x154000400396f6 0x152c65688b08003 0xf6405d400f8a92 0xdc0158b60802b)) (q (w 0xc2a240178002 0x332001c58707f2 0xd940538465003e 0x2d8467880390332) (w 0x154004401b9dda 0x960158d0c8043 0x10c2a285af0091 0x269c2088e7313e2)))) (q (q (q (w 0x287c145804d122e 0x33c40cc804b0216 0xcec1b38eed16c2 0xde00082ff08a2) (w 0x1674029809303b9 0x269c71d8f5901b6 0x694000403f887a 0x9541ce8d2e8087)) (q (w 0xb0a024c08d0c22 0x127c46783950532 0xd9c1c786050c16 0x7f45ba856f0a6a) (w 0x249c38f870908a2 0x50a026c79b0ef6 0x36140468a4300ae 0x13e01d81990092))) (q (q (w 0xec559853518f9 0x1dec021880f08a2 0x14e00082ff0f36 0x7840ef8035009d) (w 0x2044400803b009a 0x203c7768b6119e2 0x2cec2de807900a6 0x3e142b986790eda)) (q (w 0x34e400b827105fe 0x440b81791016 0x9c11140358086 0x95402f80491716) (w 0xb404680870236 0x33c40cc8053006a 0x2cec2de8eed16c2 0x3e142b986790eda))))) (q (q (q (q (w 0x9c469c8001002e 0x9e021880b102e 0x286c06b8479106d 0x9c40d8565084a) (w 0x5e400b880f08a2 0x200400082ff0076 0x34e440588171022 0x68a00bc0550086)) (q (w 0x4ac015880f0c8a 0x6a013c2ff0076 0x941e48545170a 0x6e0008b6101c2) (w 0x25b436b8b8b0241 0x269c05c86ff016e 0x31c50f89170c12 0x33c40cc804b006e))) (q (q (w 0x203c0008eed16c2 0x13c2012c0430036 0x149c3d380b50786 0x12944bf80d701be) (w 0x205407489f106ce 0x20040bc80250a8a 0x1ca438f81af19e2 0x6c4078451124e)) (q (w 0x15400082ff0086 0x154021871c8037 0x8200bc0170036 0x400dcb61004e) (w 0x30a2010c0170086 0x2f64147852701ae 0x2e4020880f0026 0x2404c812b0056)))) (q (q (q (w 0x6d45b0880102f2 0x249c394871f04e2 0x204c00082ff102e 0x842028043002e) (w 0x15473c400980aa 0xe01d80031036 0x3bb4001803f0e39 0x6640048cf116c2)) (q (w 0xe02a80430002 0x4e00080430036 0x400480430031 0x206c011871c8013) (w 0x400180130012 0xa476040018086 0x2001c2410a9e 0x39245ca400180ba))) (q (q (w 0x38c6e040098002 0x5e03d8c9e8027 0xd4400cc0bd1815 0xb9c402401b8c4e) (w 0x17402a80170f8e 0x5c400080ca802f 0x41c628402180aa 0x11c245800709be)) (q (w 0x28a46cb40078002 0x1c296806713fe 0x124c481808914a2 0x8400b800102d2) (w 0x2d3c0ed89f0800f 0x223c3708e4b06fa 0x402a853f1406 0x20941c5843a8043)))))) (q (q (q (q (q (w 0x2b400a86e10022 0x56000853f0042 0x1e02a800702e1 0x3a0c4ff806d1b75) (w 0x285a010c0010b8e 0x166c4a3819d003e 0x19c3a140238b8e 0x8c4e28ebd004b)) (q (w 0x8600a80010042 0x2c2011c409002d 0x1540b8800102ce 0x27140128a28804f) (w 0x4f41c384190002 0xa2441d8b38804b 0xcb4000886f138a 0x401380230a82))) (q (q (w 0x6a00bc007002e 0x1c00b800100fe 0x2eaa003c05502e2 0x41b280fb00c2) (w 0x1744040895e802f 0x3bb40034017802e 0x38c444400780ba 0x6e0008dc100f6)) (q (w 0x4a011c0051ae5 0x40b440138002 0x9c00a8008804f 0x972013c0550013) (w 0x1c72014c0070002 0x12b2015c0291c92 0x1adc052402d8002 0x22d442288c70d2a)))) (q (q (q (w 0x3742cf80050142 0xb401880dd0046 0x15d446c83b6800b 0x21744b2885910aa) (w 0xf54016871d000a 0x1601480270056 0x15400283030055 0x8e0598772800b)) (q (w 0x3c0a386db00c9 0x3cd435b84bb0972 0x78c17282e30eda 0x9c44ea86790f3a) (w 0x19d401140278a9e 0x435a86b90ce2 0x84c028402381ba 0x157c476836711e6))) (q (q (w 0x38c03487510f86 0x400388bd1ae6 0xf7402d853505d2 0x244a015c001000e) (w 0x1ad43a6855f06ce 0xba445e8d73123e 0x7429a8db90436 0xac063800300b6)) (q (w 0x2401480070002 0x8c052401d84e2 0x22d445e88451ae6 0x167c00e803105d2) (w 0x30200ec0290012 0x167c00e881d10a6 0xa438e80290012 0x2602a80291f3a))))) (q (q (q (q (w 0x762e380011081 0x56000801502d5 0x1c92011c01d1c6d 0x1f0a011c02305d2) (w 0x1962015c069040a 0xb62e387eb0096 0xb428480fd1fad 0x74010896510a2)) (q (w 0x9bc7c687ac8043 0xac174802104ce 0x1400a85c70046 0x7438e8009003a) (w 0x1c740d280550012 0x62002c0550052 0x403f8627184a 0x240c26d88c88013))) (q (q (w 0x5600080071672 0x6606e8a6d0061 0x4313895f1505 0x401780190036) (w 0x150400a80090a82 0x206200cc0050012 0x7c04f801b89b6 0x264442680390366)) (q (w 0x25c459c802f017e 0x142a082cb000e 0xda200ec8590002 0x400e80218096) (w 0x640048541002a 0x7640064015800a 0x1c000897100e2 0x540048541001b)))) (q (q (q (w 0x40b34009800a 0x40bb8009102e 0x31400d81b2802b 0xbc038801f0dfe) (w 0x2ce401c8d810042 0x1c081800d12e2 0x40028541012a 0x340c885ee801b)) (q (w 0x260048805002a 0x405883570005 0x3e740138ec08007 0xc406e827f00f6) (w 0x1ac00540038006 0xb9445582e300ea 0x3c233854f05d2 0x1adc0a386790eda))) (q (q (w 0x240018f9d0f3a 0x269c057881e8007 0x1c9401c8059083a 0x2164004885d0002) (w 0x6c4003400b8006 0x1bc495889e801b 0x25943cd852300ea 0x10b4215800d0062)) (w 0x214402c841d19fe 0x214c42e88590016 0xe0048003103a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,115),(1,8855477586960668950559),(2,1925278),(3,152),(4,136901412765728),(7,24698028133),(8,98415552807026),(9,463901000336662550),(11,132505849684168),(16,16711393394),(18,132506655056079),(24,14362787926),(25,596756922297662218694423920672),(28,14698537099),(30,9150670531436442091634),(34,1360145918250639405),(37,1548445),(40,968390482010407065),(42,183),(46,159),(65,124259512524914),(66,5030634338627653627928227592732786),(69,851280391373021238),(87,14698045554),(88,131955824672880),(100,1974445),(113,130870426294833414276374550),(115,74961444560393532481126432),(121,968389382498361479),(163,20268843043),(200,16174653495),(230,132506654990537),(290,66528037380128),(319,8080218887670598983702),(374,36574212409954727765925920),(388,614087779435304772843621236768),(406,74962293200719307907653746),(408,5801383212056397883288890477117471),(420,247613398103517349159771635746),(466,986406528108871734),(480,1017933926738837618),(494,136353266720799),(564,120410953375858),(616,2028377149487147582856308617043978),(672,15705358563),(826,3514655),(828,413),(859,3481903),(862,1085494517749325969),(910,136351656951838),(914,113261912768566),(974,424),(976,36574212409954727765934112),(992,136354877718583),(1079,124259244089458),(1171,428),(1196,136355146809450),(1202,1117010367546597430),(1456,10604478497),(1527,12147990642),(1564,14295728242),(1574,819754099772031030),(1650,1657391190910009447),(1744,9150670554528199868616),(1760,432),(1828,136353267761183),(1836,136351656837136),(1878,1085481323140030609),(1888,136353267761230),(1971,72845418489151513989038134),(2023,66526292607008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2568061 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x1ec76081cd002d 0x3922005c0030012 0xc012800d8012 0x22ac0428330802b) (w 0x249c33a82e91cb2 0x392403481910002 0x2400580150062 0x9439240158006)) (q (w 0x396435e803c802f 0x3f3c034808b083a 0x214400b80310066 0x400a885d0016) (w 0x42001c0030012 0xf04006803901e6 0x1504003800108d2 0x22f2005c0050006))) (q (q (w 0xc406e827f0026 0x2e00480030016 0x3d9c6d0400d8e4a 0x107442c80af0106) (w 0x3401c8fcf0f42 0xe9442a803112ca 0x4005885310ba 0x2400180050a82)) (q (w 0x4c02284d08017 0xb9445e82e300de 0x2564007814705d2 0x1db400083dd065a) (w 0x363ce86b70cf2 0xc406e80e30f81 0x140008dc1001a 0xd22006c0090006)))) (q (q (q (w 0xc2467284c30b82 0xf9c17a82f1048a 0x1c9419680510162 0x1504003800110de) (w 0x217442b8853103a 0x1e33c876d10aa 0x30e46d08ead1899 0x216420e80c917de)) (q (w 0xbb47e787250096 0x1eb4003803101ce 0x214c42e885500d2 0xc0028001001a) (w 0x2438e800b0012 0x160d2800380aa 0xc000802116c1 0x4002871c8003))) (w 0x5d00aa 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h23 h28 h32 h48 h55 h59 h61 h62 h95 h96 h97 h110 h112 h114 h126
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3961,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R u98 Z1950 98),Z2921⟩,⟨⟨Z395,Z4099,Z395,Z395⟩,Z1227,(R u34 Z2125 34),Z3417⟩,⟨Z558,Z1455,(R (R Z2327 u110 110) u125 125),Z3670⟩,⟨(R Z721 u110 110),Z1780,Z2670,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3985,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,Z2014,Z2969⟩,⟨⟨(R u65 Z437 65),Z4125,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1260,(R Z2193 u59 59),Z3493⟩,⟨Z613,(R u32 Z1501 32),(R u63 Z2401 63),Z3725⟩,⟨(R u48 Z784 48),(R u34 Z1813 34),Z2710,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4011,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u18 Z1083 18),Z2056,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z501,Z4159,Z501,Z501⟩,(R u28 (R u18 Z1303 18) 28),Z2233,Z3560⟩,⟨Z637,(R u127 (R u95 Z1598 95) 127),(R (R Z2537 u97 97) u114 114),Z3764⟩,⟨(R (R Z827 u96 96) u112 112),Z1867,Z2757,Z3915⟩⟩,⟨⟨⟨Z293,Z4053,Z293,Z293⟩,(R u23 (R u7 Z1135 7) 23),Z2094,Z3317⟩,⟨Z533,(R (R Z1391 u92 92) u123 123),(R Z2272 u112 112),Z3617⟩,⟨Z663,(R u98 Z1736 98),Z2623,Z3806⟩,⟨(R u82 Z907 82),(R Z1901 u97 97),Z2875,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z983 18),(R u7 Z1962 7),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z402 u71 71),Z4108,(R Z402 u71 71),(R Z402 u71 71)⟩,(R (R Z1233 u87 87) u96 96),(R u34 Z2134 34),Z3445⟩,⟨Z562,(R (R Z1470 u31 31) u61 61),(R u48 Z2333 48),Z3686⟩,⟨(R u7 Z726 7),Z1790,Z2679,Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3994,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1043,(R u48 Z2020 48),Z2994⟩,⟨⟨(R u65 Z446 65),Z4130,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1268,Z2200,Z3500⟩,⟨(R Z617 u92 92),(R u32 Z1514 32),(R u48 Z2450 48),Z3739⟩,⟨(R u48 Z790 48),(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3898⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4034,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1094 18),Z2065,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z513,Z4165,Z513,Z513⟩,(R u82 Z1323 82),(R u48 Z2241 48),Z3582⟩,⟨Z645,(R u32 Z1620 32),(R u34 (R u18 Z2557 18) 34),Z3784⟩,⟨(R u18 (R u1 Z838 1) 18),Z1880,Z2782,Z3920⟩⟩,⟨⟨⟨(R u23 (R u7 Z308 7) 23),Z4059,(R u23 (R u7 Z308 7) 23),(R u23 (R u7 Z308 7) 23)⟩,(R u32 (R u23 Z1184 23) 32),Z2102,Z3323⟩,⟨Z542,(R u32 (R u28 Z1401 28) 32),Z2281,Z3632⟩,⟨Z668,Z1751,(R (R Z2641 u119 119) u123 123),Z3817⟩,⟨(R u23 Z922 23),(R u34 Z1906 34),(R (R Z2883 u55 55) u64 64),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3973,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),Z2958⟩,⟨⟨Z406,Z4112,Z406,Z406⟩,Z1242,(R u98 Z2157 98),Z3462⟩,⟨(R u28 Z575 28),(R u95 Z1475 95),(R u63 (R u48 Z2385 48) 63),Z3696⟩,⟨(R u95 Z753 95),(R Z1795 u97 97),Z2690,Z3868⟩⟩,⟨⟨⟨Z175,Z3998,Z175,Z175⟩,Z1059,(R u48 Z2031 48),(R u126 Z3003 126)⟩,⟨⟨(R u65 Z452 65),Z4145,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1285,(R (R Z2219 u111 111) u123 123),Z3524⟩,⟨Z622,Z1534,(R (R u48 Z2459 48) u64 64),Z3746⟩,⟨(R u48 Z795 48),(R u98 Z1839 98),(R (R Z2747 u119 119) u125 125),Z3904⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4040,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),Z2076,(R u126 Z3221 126)⟩,⟨Z522,(R Z1337 u92 92),Z2253,Z3594⟩,⟨Z651,(R u34 (R u1 Z1666 1) 34),Z2597,Z3792⟩,⟨(R u82 (R u65 Z864 65) 82),Z1887,(R u126 Z2793 126),Z3926⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4063,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u32 (R u23 Z1191 23) 32),(R Z2111 u97 97),Z3333⟩,⟨Z546,(R u32 (R u28 Z1407 28) 32),(R Z2297 u61 61),Z3641⟩,⟨Z694,Z1764,(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨(R u23 Z936 23),(R u34 Z1917 34),Z2904,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3978,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1021 u92 92),(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z2963 u125 125)⟩,⟨⟨(R u1 Z421 1),Z4119,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1251,Z2170,Z3467⟩,⟨Z595,(R u95 Z1484 95),(R u63 Z2394 63),Z3718⟩,⟨Z777,(R u34 Z1801 34),(R Z2696 u114 114),Z3882⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4007,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1072 u87 87),Z2043,Z3071⟩,⟨⟨Z489,Z4154,Z489,Z489⟩,(R u18 Z1293 18),(R u48 Z2224 48),Z3542⟩,⟨Z631,(R u126 Z1546 126),Z2511,Z3760⟩,⟨Z805,Z1852,(R Z2751 u125 125),Z3910⟩⟩,⟨⟨⟨Z277,Z4046,Z277,Z277⟩,(R u82 Z1120 82),Z2088,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨Z529,(R u28 Z1349 28),Z2265,Z3603⟩,⟨Z656,(R u34 Z1720 34),(R (R Z2615 u55 55) u59 59),Z3800⟩,⟨(R u82 Z901 82),Z1894,(R Z2802 u114 114),Z3932⟩⟩,⟨⟨⟨(R u23 (R u7 Z319 7) 23),Z4091,(R u23 (R u7 Z319 7) 23),(R u23 (R u7 Z319 7) 23)⟩,(R u32 Z1199 32),(R Z2116 u97 97),Z3341⟩,⟨Z554,(R u28 Z1418 28),Z2320,Z3651⟩,⟨Z705,Z1769,Z2654,Z3835⟩,⟨Z953,(R u98 Z1937 98),(R (R Z2910 u119 119) u128 128),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3962,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u28 (R u18 Z972 18) 28),(R Z1955 u110 110),Z2932⟩,⟨⟨Z399,Z4103,Z399,Z399⟩,(R (R Z1229 u87 87) u96 96),(R u34 Z2128 34),Z3422⟩,⟨Z559,Z1464,(R (R Z2328 u111 111) u125 125),Z3680⟩,⟨(R Z722 u110 110),Z1781,Z2671,Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3986,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z1037 23),(R u48 Z2016 48),(R Z2990 u62 62)⟩,⟨⟨(R u65 Z440 65),Z4127,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1264,(R Z2195 u59 59),Z3495⟩,⟨(R Z614 u92 92),(R u32 Z1502 32),(R u63 Z2402 63),Z3726⟩,⟨(R u48 Z786 48),(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4012,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u18 Z1087 18),(R Z2058 u112 112),Z3111⟩,⟨⟨(R Z509 u66 66),Z4160,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1306 18),(R u48 Z2235 48),Z3561⟩,⟨Z638,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2538 u97 97) u114 114),Z3765⟩,⟨Z830,Z1872,(R Z2778 u62 62),Z3916⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4054,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u23 (R u7 Z1141 7) 23),Z2096,Z3318⟩,⟨Z536,(R u32 (R u28 Z1395 28) 32),(R Z2274 u112 112),Z3618⟩,⟨Z664,(R u98 Z1739 98),Z2624,Z3810⟩,⟨(R u82 Z910 82),(R Z1903 u97 97),Z2878,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3969,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u28 (R u18 Z985 18) 28),(R u7 Z1965 7),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z403 u71 71),Z4109,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1235,(R u98 Z2145 98),Z3456⟩,⟨Z563,(R (R Z1471 u31 31) u61 61),(R u48 Z2342 48),Z3689⟩,⟨(R u7 Z729 7),Z1791,Z2680,Z3860⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3995,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1048,(R u48 Z2025 48),Z2995⟩,⟨⟨(R u65 Z447 65),Z4131,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1277,Z2205,Z3505⟩,⟨Z618,(R Z1525 u62 62),(R u48 Z2453 48),Z3742⟩,⟨(R u32 Z791 32),(R u98 Z1836 98),Z2732,Z3899⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4036,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1103 82),Z2067,(R (R Z3121 u92 92) u123 123)⟩,⟨Z517,(R u82 Z1331 82),(R u48 Z2242 48),Z3586⟩,⟨Z646,(R u32 (R u28 Z1623 28) 32),(R u34 (R u18 Z2560 18) 34),Z3786⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,(R u126 Z2787 126),Z3921⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4060,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u32 (R u23 Z1187 23) 32),Z2103,Z3325⟩,⟨Z543,(R u28 Z1403 28),Z2283,Z3633⟩,⟨Z669,Z1752,(R (R Z2642 u119 119) u123 123),Z3823⟩,⟨(R u23 Z924 23),(R u34 Z1910 34),(R (R Z2884 u55 55) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨Z88,Z3975,Z88,Z88⟩,(R u82 Z1008 82),(R (R Z2006 u71 71) u111 111),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z415 1),Z4114,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1245,(R u98 Z2158 98),Z3463⟩,⟨(R u28 Z581 28),(R u95 Z1476 95),(R u63 (R u48 Z2388 48) 63),Z3697⟩,⟨(R u95 Z756 95),(R Z1796 u97 97),Z2691,Z3875⟩⟩,⟨⟨⟨Z176,Z4003,Z176,Z176⟩,Z1069,Z2034,(R u126 Z3004 126)⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,Z1286,(R (R Z2221 u111 111) u123 123),Z3536⟩,⟨Z624,(R u126 Z1535 126),(R (R u48 Z2460 48) u64 64),Z3749⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1840 98),(R (R Z2748 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4042,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),Z2077,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z524,Z1341,Z2257,Z3595⟩,⟨Z652,(R u34 (R u1 Z1668 1) 34),Z2598,Z3793⟩,⟨(R u82 (R u65 Z866 65) 82),Z1888,(R u126 Z2794 126),Z3928⟩⟩,⟨⟨⟨(R u23 (R u7 Z316 7) 23),Z4079,(R u23 (R u7 Z316 7) 23),(R u23 (R u7 Z316 7) 23)⟩,(R u23 Z1192 23),(R Z2112 u97 97),Z3335⟩,⟨Z547,(R u32 (R u28 Z1411 28) 32),(R Z2299 u61 61),Z3642⟩,⟨Z695,Z1765,Z2647,Z3830⟩,⟨Z941,(R u34 Z1918 34),(R (R Z2906 u119 119) u128 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3979,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4120,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1254,Z2174,Z3488⟩,⟨Z598,(R u95 Z1485 95),(R u63 Z2396 63),Z3719⟩,⟨(R u32 Z780 32),(R u34 Z1802 34),(R Z2697 u114 114),Z3883⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4008,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,Z2044,Z3085⟩,⟨⟨Z491,Z4155,Z491,Z491⟩,(R u18 Z1297 18),(R u48 Z2228 48),Z3543⟩,⟨Z632,(R Z1547 u96 96),Z2512,Z3761⟩,⟨Z808,Z1854,(R (R Z2752 u119 119) u125 125),Z3912⟩⟩,⟨⟨⟨Z281,Z4047,Z281,Z281⟩,(R u82 Z1121 82),Z2089,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨Z530,(R (R Z1367 u31 31) u59 59),Z2269,Z3613⟩,⟨Z657,(R u34 Z1723 34),(R (R Z2616 u55 55) u59 59),Z3801⟩,⟨(R u82 Z902 82),Z1898,Z2859,Z3934⟩⟩,⟨⟨⟨(R u23 (R u7 Z320 7) 23),Z4093,(R u23 (R u7 Z320 7) 23),(R u23 (R u7 Z320 7) 23)⟩,(R u32 Z1200 32),Z2117,Z3382⟩,⟨Z555,Z1447,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3661⟩,⟨Z718,Z1777,Z2655,Z3837⟩,⟨Z963,(R u98 Z1938 98),(R Z2911 u128 128),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3964,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),Z1958,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z400 u71 71),Z4104,(R Z400 u71 71),(R Z400 u71 71)⟩,(R (R Z1230 u87 87) u96 96),(R u34 Z2131 34),Z3424⟩,⟨Z560,(R Z1468 u31 31),(R u48 Z2330 48),Z3682⟩,⟨(R Z723 u110 110),Z1782,Z2673,Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u23 Z1038 23),Z2017,(R Z2991 u62 62)⟩,⟨⟨(R u65 Z441 65),Z4128,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1265,(R Z2196 u59 59),Z3496⟩,⟨(R Z615 u92 92),(R u32 Z1503 32),(R u48 Z2446 48),Z3733⟩,⟨(R u48 (R u32 Z787 32) 48),(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4013,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),(R Z2063 u112 112),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4162,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1319 82),(R u48 Z2236 48),Z3575⟩,⟨Z639,(R u32 (R u28 Z1617 28) 32),(R (R Z2539 u97 97) u114 114),Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),Z1874,(R Z2779 u62 62),Z3918⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4055,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2097,Z3319⟩,⟨Z539,(R u32 (R u28 Z1399 28) 32),(R Z2275 u112 112),Z3619⟩,⟨Z665,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2630,Z3813⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1904 u97 97),(R (R Z2880 u55 55) u64 64),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3970,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),(R Z1979 u55 55),Z2946⟩,⟨⟨(R Z404 u71 71),Z4110,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1236,(R u98 Z2151 98),Z3458⟩,⟨Z564,(R (R Z1473 u31 31) u61 61),(R u48 Z2344 48),Z3690⟩,⟨(R u7 Z735 7),Z1792,Z2681,Z3861⟩⟩,⟨⟨⟨Z172,Z3996,Z172,Z172⟩,Z1057,(R u48 Z2028 48),(R u126 Z2997 126)⟩,⟨⟨(R u65 Z449 65),Z4141,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1280,Z2211,Z3506⟩,⟨Z619,Z1532,(R (R u48 Z2456 48) u64 64),Z3743⟩,⟨(R u48 Z792 48),(R u98 Z1837 98),Z2736,Z3901⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4038,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),Z2070,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z518,(R u82 Z1332 82),Z2247,Z3589⟩,⟨Z648,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨(R u82 (R u65 Z859 65) 82),Z1882,(R u126 Z2788 126),Z3923⟩⟩,⟨⟨⟨(R u23 (R u7 Z310 7) 23),Z4061,(R u23 (R u7 Z310 7) 23),(R u23 (R u7 Z310 7) 23)⟩,(R u23 Z1189 23),Z2106,Z3327⟩,⟨Z544,(R u28 Z1404 28),Z2285,Z3635⟩,⟨Z670,Z1754,(R Z2644 u123 123),Z3826⟩,⟨(R u23 Z934 23),(R u34 Z1911 34),Z2897,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3976,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1009 82),(R (R Z2007 u71 71) u119 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4116,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1247,(R u98 Z2163 98),Z3464⟩,⟨Z592,Z1479,(R u63 (R u48 Z2390 48) 63),Z3703⟩,⟨(R u95 Z762 95),Z1799,Z2692,Z3880⟩⟩,⟨⟨⟨Z184,Z4005,Z184,Z184⟩,(R Z1070 u87 87),Z2040,(R u126 Z3010 126)⟩,⟨⟨(R Z483 u2 2),Z4149,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1288,(R (R Z2222 u111 111) u123 123),Z3539⟩,⟨Z628,(R u126 Z1536 126),Z2488,Z3756⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1841 98),(R Z2749 u119 119),Z3907⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4044,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1114 82),Z2080,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z525,(R u28 Z1343 28),Z2258,Z3596⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),Z2604,Z3794⟩,⟨(R u18 Z890 18),Z1892,Z2795,Z3929⟩⟩,⟨⟨⟨(R u23 (R u7 Z317 7) 23),Z4081,(R u23 (R u7 Z317 7) 23),(R u23 (R u7 Z317 7) 23)⟩,(R u32 Z1196 32),(R Z2114 u97 97),Z3337⟩,⟨Z548,(R u32 (R u28 Z1412 28) 32),(R Z2300 u61 61),Z3644⟩,⟨Z702,Z1766,Z2652,Z3831⟩,⟨Z951,(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u23 Z1025 23),Z2011,Z2965⟩,⟨⟨(R u1 Z424 1),Z4121,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1256,Z2185,Z3489⟩,⟨Z606,(R Z1498 u125 125),(R u63 Z2398 63),Z3721⟩,⟨(R u48 Z781 48),(R u34 Z1810 34),(R Z2699 u114 114),Z3884⟩⟩,⟨⟨⟨Z194,Z4009,Z194,Z194⟩,(R u18 Z1077 18),Z2047,(R u28 Z3086 28)⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,(R u28 (R u18 Z1299 18) 28),(R u48 Z2229 48),Z3553⟩,⟨Z633,(R u127 (R u95 Z1592 95) 127),Z2513,Z3762⟩,⟨Z814,Z1855,Z2753,Z3913⟩⟩,⟨⟨⟨Z287,Z4048,Z287,Z287⟩,(R u23 Z1130 23),Z2091,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨Z531,(R u95 Z1379 95),(R Z2270 u112 112),Z3614⟩,⟨Z658,(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3803⟩,⟨(R u82 Z903 82),(R Z1899 u97 97),Z2871,Z3935⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4095,(R u7 Z322 7),(R u7 Z322 7)⟩,(R u32 Z1202 32),(R u34 Z2119 34),Z3384⟩,⟨Z556,Z1452,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3665⟩,⟨(R Z719 u110 110),Z1778,Z2664,Z3841⟩,⟨(R Z964 u87 87),(R u98 Z1943 98),Z2912,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3965,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 (R u18 Z981 18) 28),Z1959,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z401 u71 71),Z4106,(R Z401 u71 71),(R Z401 u71 71)⟩,(R (R Z1232 u87 87) u96 96),(R u34 Z2132 34),Z3427⟩,⟨Z561,(R (R Z1469 u31 31) u61 61),(R u48 Z2331 48),Z3684⟩,⟨Z724,Z1789,Z2678,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3993,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u23 Z1039 23),(R u48 Z2019 48),(R u126 Z2992 126)⟩,⟨⟨(R u65 Z443 65),Z4129,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1267,Z2198,Z3498⟩,⟨(R Z616 u92 92),(R u32 Z1512 32),(R u48 Z2448 48),Z3735⟩,⟨(R u32 Z789 32),(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3897⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4014,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),Z2064,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,(R u82 Z1322 82),(R u48 Z2240 48),Z3579⟩,⟨Z640,(R u32 (R u28 Z1618 28) 32),(R u34 (R u18 Z2551 18) 34),Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),Z1875,(R u126 Z2781 126),Z3919⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4057,(R u7 Z302 7),(R u7 Z302 7)⟩,Z1182,Z2100,Z3321⟩,⟨Z541,(R u32 (R u28 Z1400 28) 32),Z2276,Z3620⟩,⟨Z667,Z1746,Z2636,Z3816⟩,⟨Z917,Z1905,(R (R Z2881 u55 55) u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),Z1985,Z2948⟩,⟨⟨Z405,Z4111,Z405,Z405⟩,Z1239,(R u98 Z2152 98),Z3460⟩,⟨Z565,(R u95 Z1474 95),(R Z2354 u62 62),Z3691⟩,⟨(R Z747 u31 31),(R Z1794 u97 97),Z2682,Z3866⟩⟩,⟨⟨⟨Z173,Z3997,Z173,Z173⟩,Z1058,(R u48 Z2029 48),(R u126 Z2998 126)⟩,⟨⟨(R u65 Z450 65),Z4143,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1282,(R (R Z2217 u111 111) u123 123),Z3517⟩,⟨Z621,(R u126 Z1533 126),(R (R u48 Z2458 48) u64 64),Z3745⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1838 98),Z2745,Z3902⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4039,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1108 82),Z2074,(R (R Z3123 u92 92) u128 128)⟩,⟨Z519,(R u82 Z1334 82),Z2252,Z3591⟩,⟨Z650,(R u34 (R u1 Z1663 1) 34),Z2594,Z3789⟩,⟨(R u82 (R u65 Z862 65) 82),Z1886,Z2789,Z3924⟩⟩,⟨⟨⟨(R u23 (R u7 Z314 7) 23),Z4062,(R u23 (R u7 Z314 7) 23),(R u23 (R u7 Z314 7) 23)⟩,(R u32 (R u23 Z1190 23) 32),Z2109,Z3328⟩,⟨Z545,(R u32 (R u28 Z1406 28) 32),Z2294,Z3639⟩,⟨Z671,Z1763,(R (R Z2645 u119 119) u123 123),Z3827⟩,⟨(R u23 Z935 23),(R u34 Z1916 34),Z2901,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3977,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u82 Z1012 82),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4118,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1248,(R Z2166 u110 110),Z3465⟩,⟨Z593,Z1481,(R u63 (R u48 Z2392 48) 63),Z3716⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z1800 34),Z2693,Z3881⟩⟩,⟨⟨⟨Z185,Z4006,Z185,Z185⟩,(R Z1071 u87 87),Z2041,(R Z3015 u114 114)⟩,⟨⟨Z486,Z4153,Z486,Z486⟩,(R u28 (R u18 Z1290 18) 28),Z2223,Z3540⟩,⟨Z630,(R u126 Z1545 126),Z2499,Z3758⟩,⟨Z804,Z1850,(R (R Z2750 u119 119) u125 125),Z3908⟩⟩,⟨⟨⟨Z275,Z4045,Z275,Z275⟩,(R u82 Z1115 82),Z2083,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨Z528,(R u28 Z1344 28),Z2259,Z3602⟩,⟨Z654,(R u34 Z1719 34),Z2610,Z3799⟩,⟨(R u18 (R Z900 u2 2) 18),Z1893,(R u126 Z2799 126),Z3930⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4083,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u32 Z1197 32),(R Z2115 u97 97),Z3339⟩,⟨Z551,(R u32 (R u28 Z1413 28) 32),(R Z2302 u61 61),Z3649⟩,⟨Z703,Z1768,Z2653,Z3833⟩,⟨Z952,(R u98 Z1932 98),(R (R Z2909 u119 119) u128 128),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3984,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u23 Z1027 23),(R u48 Z2013 48),Z2968⟩,⟨⟨(R u1 Z426 1),Z4122,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1259,(R Z2191 u59 59),Z3491⟩,⟨(R Z612 u92 92),Z1500,(R u63 Z2399 63),Z3722⟩,⟨(R u32 Z783 32),(R u34 Z1811 34),Z2700,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4010,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u18 Z1081 18),Z2053,(R u28 Z3091 28)⟩,⟨⟨Z498,Z4158,Z498,Z498⟩,(R u28 (R u18 Z1302 18) 28),(R u48 Z2230 48),Z3559⟩,⟨Z634,(R u127 (R u95 Z1595 95) 127),Z2525,Z3763⟩,⟨(R (R Z826 u96 96) u112 112),Z1866,Z2756,Z3914⟩⟩,⟨⟨⟨Z288,Z4051,Z288,Z288⟩,(R u23 (R u7 Z1132 7) 23),Z2093,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z532,(R u95 Z1384 95),(R Z2271 u112 112),Z3615⟩,⟨Z659,(R u98 Z1735 98),(R (R Z2620 u55 55) u59 59),Z3805⟩,⟨(R u82 Z906 82),(R Z1900 u97 97),Z2872,Z3936⟩⟩,⟨⟨⟨Z353,Z4097,Z353,Z353⟩,Z1224,(R u34 Z2122 34),Z3388⟩,⟨Z557,Z1453,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3668⟩,⟨(R Z720 u110 110),Z1779,Z2665,Z3842⟩,⟨(R Z966 u87 87),(R u98 Z1944 98),Z2920,Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
