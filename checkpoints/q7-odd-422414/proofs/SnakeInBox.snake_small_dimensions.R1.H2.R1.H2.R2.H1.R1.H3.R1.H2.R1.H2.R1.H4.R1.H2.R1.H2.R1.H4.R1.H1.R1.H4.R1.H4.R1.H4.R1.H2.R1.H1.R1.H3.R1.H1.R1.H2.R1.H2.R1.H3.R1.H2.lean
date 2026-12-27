import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119861129461846) (lf 155655) (lf 155655)) (lf 97318524510375) (lf 119311441748167) (lf 3244331)) (node (lf 17044108140563) (lf 11437260579666835947558) (lf 1135028616763703452) (lf 3375457)) (node (lf 121508719730837) (lf 95509714816837451367415836) (lf 129207851638955) (lf 12483428410)) (node (lf 127005875314855) (lf 129207314784459) (lf 16712114361) (lf 1687587))) (node (node (node (lf 1663117) (lf 15436914790) (lf 1663117) (lf 1663117)) (lf 401449) (lf 8120901717) (lf 3506487)) (node (lf 118209782210711) (lf 8120639543) (lf 106994141352965631956762658) (lf 3391851)) (node (lf 88521357615255) (lf 4228309039) (lf 1135037413527748780) (lf 100065759117336)) (node (lf 11879653513) (lf 113813011087502) (lf 139104664395965) (lf 15369355310))) (node (node (node (lf 25840603750407) (lf 136355683172466) (lf 25840603750407) (lf 25840603750407)) (lf 102816619602099) (lf 50033349713947) (lf 3522881)) (node (lf 7969822186296669536392) (lf 833265998702641304) (lf 57731273482279) (lf 3539315)) (node (lf 88521357631641) (lf 178127595274306) (lf 134156727894226) (lf 100066027552796)) (node (lf 12550774955) (lf 133605092925651) (lf 3482023) (lf 136351656640566))) (node (node (lf 792713258540826760) (lf 12416622771) (lf 8389369947) (lf 3162451)) (node (lf 120407194837147) (lf 103366643826858) (lf 8121032745) (lf 3441021)) (node (lf 1876141) (lf 117661570236615) (lf 136905641320661) (lf 102265185058846)) (node (lf 11879686315) (lf 14832804051) (lf 3359007) (lf 827459)))) (node (node (node (node (lf 1543626759) (lf 128657222615126) (lf 1543626759) (lf 1543626759)) (lf 96768768688294) (lf 118761685926086) (lf 3408175)) (node (lf 47832447000599) (lf 101717107957927) (lf 778327) (lf 3514795)) (node (lf 8117414157133615939724) (lf 139100906021037) (lf 1062978719843958954) (lf 14630912090)) (node (lf 126456052383911) (lf 14698537163) (lf 2072701) (lf 15435874339))) (node (node (node (lf 1400987) (lf 16242221170) (lf 1400987) (lf 1400987)) (lf 97318323159184) (lf 136903762043093) (lf 3391803)) (node (lf 117659959279767) (lf 8120639541) (lf 133056343867619) (lf 3178861)) (node (lf 87971601760398) (lf 4094107681) (lf 860209) (lf 117657945423896)) (node (lf 15637749897) (lf 1728595) (lf 2072825) (lf 136351119769646))) (node (node (lf 11745239183) (lf 102266796671155) (lf 12765570287405265141786) (lf 3227973)) (node (lf 17044376608787) (lf 33539064487963) (lf 1612345298024710182) (lf 3252619)) (node (lf 88521290514576) (lf 1745101) (lf 2007157) (lf 117658213859356)) (node (lf 129205167055019) (lf 133055269994707) (lf 3162383) (lf 117660227125306))) (node (node (lf 1812111379) (lf 12685090997) (lf 6241820701) (lf 3424599)) (node (lf 12550660251) (lf 102816283967642) (lf 136904835670185) (lf 3383707)) (node (lf 30239724216359) (lf 15638012103) (lf 9150688575524852891828) (lf 119857371365406)) (node (lf 15906250925) (lf 16443449557) (lf 3490079) (lf 16241279043)))) (node (node (node (node (lf 4764917767) (lf 14630559834) (lf 4764917767) (lf 4764917767)) (lf 96218677297294) (lf 118761685827734) (lf 3522863)) (node (lf 30238650327047) (lf 101167352135846) (lf 6376054815) (lf 3342691)) (node (lf 18144022454295) (lf 1135011022027194524) (lf 7315742765) (lf 15704653930)) (node (lf 3825606697) (lf 14832738507) (lf 1711436585663037532) (lf 16912449571))) (node (node (node (lf 10537279629) (lf 16913309820) (lf 10537279629) (lf 10537279629)) (lf 63225878454323) (lf 136903762043033) (lf 3277117)) (node (lf 84628054252200188107210760) (lf 94300641405253634983526424) (lf 860261) (lf 3375473)) (node (lf 2214846493) (lf 1441185969646010400) (lf 64329148424243) (lf 126454038577176)) (node (lf 58827831877675) (lf 63228026216531) (lf 3195139) (lf 13825916982))) (node (node (lf 113811198713999) (lf 3825639475) (lf 120960977617098) (lf 3211591)) (node (lf 32437673615379) (lf 11584834534455804051498) (lf 127558852821158) (lf 3449251)) (node (lf 417827) (lf 1630279) (lf 68727329415253) (lf 126454307012636)) (node (lf 1417261) (lf 6241820755) (lf 3326223) (lf 126456320278586))) (node (node (lf 3422773267) (lf 16443220149) (lf 121510733455517) (lf 3211609)) (node (lf 981886983952629915) (lf 4094124061) (lf 59930565173323) (lf 3506559)) (node (lf 56628540203047) (lf 15638012041) (lf 66528306077753) (lf 128653464518686)) (node (lf 26941189349415) (lf 9003002018649834406036) (lf 3227941) (lf 14631419994)))) (node (node (node (node (lf 109962438312073) (lf 133055537627226) (lf 109962438312073) (lf 109962438312073)) (lf 3288719401) (lf 66526426882133) (lf 3359031)) (node (lf 84023517546404981246148614) (lf 1515577) (lf 1585318752055656480) (lf 3539303)) (node (lf 86441664369572614550798358) (lf 516127) (lf 139104127639757) (lf 85772107743256)) (node (lf 12416524455) (lf 15906480269) (lf 16980549821) (lf 13825851438))) (node (node (node (lf 13758603405) (lf 138553901154406) (lf 13758603405) (lf 13758603405)) (lf 63225878437907) (lf 1117012018828214424) (lf 3408193)) (node (lf 101715094462601) (lf 136901614297257) (lf 1908965) (lf 3359091)) (node (lf 2214830105) (lf 581699) (lf 1666395090623021106) (lf 138548666662936)) (node (lf 10994736881380184383522) (lf 102157552558725185994768402) (lf 3293443) (lf 15369420854))) (node (node (lf 113811198828687) (lf 3825639445) (lf 990912328639266970) (lf 3195211)) (node (lf 10404368998033204142098) (lf 103916399648939) (lf 1908841) (lf 3219847)) (node (lf 1417385) (lf 118211393167559) (lf 112434528969722038816768052) (lf 138548935098396)) (node (lf 4094042157) (lf 5973385237) (lf 3277083) (lf 138550948364346))) (node (node (lf 117108525703317) (lf 31339772796967) (lf 139103053717661) (lf 3490139)) (node (lf 121508719730843) (lf 8389107765) (lf 1630362445917470794) (lf 10604380190)) (node (lf 88859811084653856798556166) (lf 181426532737090) (lf 1693419988130267192) (lf 11677319203)) (node (lf 11142112670088899674150) (lf 12617996333166656897094) (lf 3162407) (lf 15705161834))))) (node (node (node (node (node (lf 548883) (lf 14362124374) (lf 548883) (lf 548883)) (lf 97318524477583) (lf 119311441748119) (lf 3309867)) (node (lf 17044108140551) (lf 11437260579666835947542) (lf 1135028616763637916) (lf 3408225)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 129758144512202) (lf 1179715)) (node (lf 127005875364007) (lf 14698520779) (lf 16712016089) (lf 14362001443))) (node (node (node (lf 1269903) (lf 15704342629) (lf 1269903) (lf 1269903)) (lf 97318524526737) (lf 5973385241) (lf 3522871)) (node (lf 100066162573463) (lf 66524279136297) (lf 106994141370980030466244642) (lf 3441003)) (node (lf 720663361889681550) (lf 4228309023) (lf 893033) (lf 102264782405656)) (node (lf 15637815465) (lf 13893189774) (lf 1139544861982818492) (lf 126455514972206))) (node (node (node (lf 148436083138566) (lf 138554706460786) (lf 148436083138566) (lf 148436083138566)) (lf 133602945179827) (lf 12765570287955625001034) (lf 3547567)) (node (lf 7969822190145161576584) (lf 1116994424628740264) (lf 1612345848116297798) (lf 3277173)) (node (lf 88521357631633) (lf 1679561) (lf 134156727894194) (lf 102265050841116)) (node (lf 129205167038635) (lf 133605361361107) (lf 3514795) (lf 138550679928886))) (node (node (lf 792721505079378060) (lf 12685058227) (lf 6241869853) (lf 3342675)) (node (lf 12550643867) (lf 103366643826842) (lf 13282196222757368004648) (lf 3473789)) (node (lf 1876149) (lf 126457663258823) (lf 136905641320629) (lf 10603749406)) (node (lf 12684992683) (lf 16443416787) (lf 3408159) (lf 1876035)))) (node (node (node (node (lf 2617368583) (lf 133055269191766) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 972895731106496662) (lf 3440943)) (node (lf 30238650327059) (lf 101717107957911) (lf 778271) (lf 3539297)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 129207784521898) (lf 1179749)) (node (lf 1384489) (lf 15772278987) (lf 68727329366077) (lf 15704342563))) (node (node (node (lf 1663131) (lf 16643981413) (lf 1663131) (lf 1663131)) (lf 1466419) (lf 119311441764505) (lf 3473723)) (node (lf 48930482233367) (lf 3825541145) (lf 133056612303075) (lf 3244397)) (node (lf 87421510402190) (lf 4094042145) (lf 202317388120112) (lf 119856968712216)) (node (lf 1400875) (lf 50033618231379) (lf 2064632) (lf 138550143057966))) (node (node (lf 13892722831) (lf 133053122248883) (lf 121510733439179) (lf 3293509)) (node (lf 32437673631771) (lf 33539064422427) (lf 128108608643271) (lf 3375481)) (node (lf 88521156264080) (lf 1876173) (lf 68727597867123) (lf 119857237147676)) (node (lf 15772016811) (lf 133055538430163) (lf 3211535) (lf 119859250413626))) (node (node (lf 1812127763) (lf 12416622741) (lf 8389369885) (lf 3473751)) (node (lf 14698143899) (lf 1548349) (lf 1049465172316979368) (lf 3408255)) (node (lf 56628003282983) (lf 13490512009) (lf 9298262528114529304756) (lf 10604027934)) (node (lf 15906349229) (lf 16443482325) (lf 3522847) (lf 16643981379)))) (node (node (node (node (lf 4765048839) (lf 15369715802) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 118211594469526) (lf 3162419)) (node (lf 47830836371463) (lf 101167352135830) (lf 761945) (lf 3359079)) (node (lf 18144022454287) (lf 516155) (lf 68726792478765) (lf 16241524850)) (node (lf 3288670217) (lf 15906480331) (lf 1711436585663037500) (lf 100067235512366))) (node (node (node (lf 11611021453) (lf 128658296356966) (lf 11611021453) (lf 11611021453)) (lf 32439284424723) (lf 136903762026649) (lf 3309885)) (node (lf 84122774184073) (lf 101717107974297) (lf 893029) (lf 3441009)) (node (lf 2214846489) (lf 1441185969645944864) (lf 1666395641519816786) (lf 128653061865496)) (node (lf 58827831894059) (lf 50033618214931) (lf 3227907) (lf 117659958689846))) (node (node (lf 11745353871) (lf 4094074931) (lf 990912328639266970) (lf 3293511)) (node (lf 50029859659795) (lf 11584834534455804051482) (lf 1044962122311188646) (lf 3506553)) (node (lf 811043) (lf 56630687883271) (lf 68727329415221) (lf 128653330300956)) (node (lf 3288703019) (lf 7852433491) (lf 3211543) (lf 128655343566906))) (node (node (lf 5570256915) (lf 16443154581) (lf 139103053766861) (lf 3359067)) (node (lf 1286173) (lf 8389107771) (lf 59930565173291) (lf 3539327)) (node (lf 56628003266567) (lf 1044953874296258696) (lf 66528305946681) (lf 133051511095326)) (node (lf 26941189349391) (lf 1761367) (lf 3260709) (lf 1687653)))) (node (node (node (node (lf 1171597) (lf 136354072559706) (lf 1171597) (lf 1171597)) (lf 3288719401) (lf 8120901719) (lf 3408183)) (node (lf 100615985504407) (lf 3825655861) (lf 1859683) (lf 3309929)) (node (lf 86441664369572614550798350) (lf 4228341815) (lf 139104127639725) (lf 86871619387416)) (node (lf 11342766217) (lf 1062970472097464460) (lf 16980484317) (lf 117659421818926))) (node (node (node (lf 95118293082253) (lf 133056611369066) (lf 95118293082253) (lf 95118293082253)) (lf 92484965266054652776169490) (lf 1794139) (lf 3440961)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 1941733) (lf 3391859)) (node (lf 2214830105) (lf 614467) (lf 134706483716275) (lf 86871887822876)) (node (lf 102816082665643) (lf 102158438002440724053245970) (lf 3326211) (lf 126456051843126))) (node (node (lf 927837191354318991) (lf 7852204085) (lf 120410617757850) (lf 3244363)) (node (lf 10404369013426366930962) (lf 103916399648923) (lf 8121032807) (lf 3375485)) (node (lf 1482921) (lf 127007486189767) (lf 112434676543674628493180980) (lf 10603487262)) (node (lf 3288702989) (lf 7852499029) (lf 3326235) (lf 1687619))) (node (node (lf 116560313385109) (lf 31339772796951) (lf 139103053652125) (lf 3244381)) (node (lf 103914654638221) (lf 4094009373) (lf 1630362445917470762) (lf 1179683)) (node (lf 88859811120682653817520134) (lf 120410416455883) (lf 1693419988130136120) (lf 12214255651)) (node (lf 11142112670088899674126) (lf 12617996333166656897046) (lf 3211559) (lf 16242032754))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15369683030) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 96218744414351) (lf 119311441649815) (lf 3326251)) (node (lf 30238650343447) (lf 11437260579666835849238) (lf 1135028616360984732) (lf 3440993)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 129758144512170) (lf 1687696)) (node (lf 100067236446375) (lf 15772262603) (lf 16712016057) (lf 14630469667))) (node (node (node (lf 1400975) (lf 15705350250) (lf 1400975) (lf 1400975)) (lf 97318524493969) (lf 8120901657) (lf 3211577)) (node (lf 117658348617879) (lf 66524279136281) (lf 133606435250403) (lf 3457387)) (node (lf 87971601793174) (lf 4228243487) (lf 7315726385) (lf 10201096216)) (node (lf 12416524425) (lf 13893157006) (lf 778303) (lf 128654538260526))) (node (node (node (lf 148437156880390) (lf 138555109113976) (lf 148437156880390) (lf 148437156880390)) (lf 133603213615283) (lf 12765570287955625000986) (lf 3178821)) (node (lf 7969822190145161560200) (lf 1531963) (lf 1612345848116297766) (lf 3309941)) (node (lf 88521357598865) (lf 1745097) (lf 134156727763122) (lf 10469531676)) (node (lf 15772000427) (lf 133605361377491) (lf 3547567) (lf 12482797626))) (node (node (lf 792721505079378056) (lf 12148170901) (lf 68725718605853) (lf 3359063)) (node (lf 14698127515) (lf 103366643761306) (lf 136904835915945) (lf 3539325)) (node (lf 125356406571176) (lf 126458200129735) (lf 139104664576213) (lf 13825720350)) (node (lf 15906218155) (lf 14295916693) (lf 3440927) (lf 15435874371)))) (node (node (node (node (lf 4764852231) (lf 136353804124246) (lf 4764852231) (lf 4764852231)) (lf 96768768688270) (lf 118761685926038) (lf 3457327)) (node (lf 47830836371475) (lf 101717107859607) (lf 6376087639) (lf 3162467)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 1941613) (lf 1876112)) (node (lf 3288670247) (lf 15772377291) (lf 68727329235005) (lf 16241279011))) (node (node (node (lf 1663147) (lf 16644874360) (lf 1663147) (lf 1663147)) (lf 32439284441139) (lf 136903762043081) (lf 3506491)) (node (lf 48932092846103) (lf 8120639529) (lf 1876069) (lf 3342701)) (node (lf 1318945) (lf 3825606689) (lf 1990771) (lf 10201374744)) (node (lf 32438747504683) (lf 63227757764691) (lf 3162371) (lf 102266795671606))) (node (node (lf 96217938927759) (lf 133053390684339) (lf 121510733439131) (lf 3342661)) (node (lf 50029859676187) (lf 32439015923739) (lf 127008828350631) (lf 3408249)) (node (lf 319523) (lf 1876181) (lf 66528306159701) (lf 10469810204)) (node (lf 15772115115) (lf 1744981) (lf 3244303) (lf 12483076154))) (node (node (lf 3422740499) (lf 16443187381) (lf 12839492372788973043740) (lf 3490135)) (node (lf 120409073901723) (lf 4094124085) (lf 1117020815994978472) (lf 3441023)) (node (lf 56628540153895) (lf 15638143177) (lf 9298276040562678857908) (lf 15369224222)) (node (lf 15906218125) (lf 14832803989) (lf 3178789) (lf 16912449603)))) (node (node (node (node (lf 92919001391241) (lf 126458467762266) (lf 92919001391241) (lf 92919001391241)) (lf 3288719405) (lf 1777753) (lf 3277107)) (node (lf 47832447049751) (lf 101167352037526) (lf 761889) (lf 3424615)) (node (lf 52229017165851) (lf 516151) (lf 8389500973) (lf 16644178040)) (node (lf 7046897705) (lf 13758980237) (lf 1711436585662906428) (lf 102266258800686))) (node (node (node (lf 13758505101) (lf 133056342933606) (lf 13758505101) (lf 13758505101)) (lf 63225878470707) (lf 136903761928345) (lf 3350935)) (node (lf 119307280507029) (lf 136901614297269) (lf 958565) (lf 3457393)) (node (lf 2214846489) (lf 1441185969377509408) (lf 1666395641519816754) (lf 133051108442136)) (node (lf 10994520702001000833058) (lf 63227757748243) (lf 3260675) (lf 119858981978166))) (node (node (lf 13892837519) (lf 7852171315) (lf 120960977617050) (lf 3342663)) (node (lf 50031738740763) (lf 11584834534455803985946) (lf 127558852591782) (lf 3539321)) (node (lf 368681) (lf 1468220762288046086) (lf 68727597867093) (lf 133051376877596)) (node (lf 4094009387) (lf 6241853525) (lf 3424537) (lf 133053390143546))) (node (node (lf 1220629) (lf 9002857885867424759956) (lf 121510733389981) (lf 3391835)) (node (lf 85837127663781805736280084) (lf 68723570860085) (lf 59930564976683) (lf 10201727000)) (node (lf 56628540137479) (lf 1663051) (lf 66527500640313) (lf 136350046027806)) (node (lf 26941189316623) (lf 48934106587159) (lf 3309861) (lf 1876174)))) (node (node (node (node (lf 1269901) (lf 138553095848026) (lf 1269901) (lf 1269901)) (lf 401455) (lf 5973401625) (lf 3424567)) (node (lf 118208171548823) (lf 3825655849) (lf 63229100089443) (lf 3342697)) (node (lf 86441664369572614550765582) (lf 4228341807) (lf 1135037413930598572) (lf 10200834072)) (node (lf 15637749927) (lf 13893189830) (lf 16980484285) (lf 119858445107246))) (node (node (node (lf 112710479126669) (lf 136355146301546) (lf 112710479126669) (lf 112710479126669)) (lf 92487031301390908245950482) (lf 51133398278219) (lf 3473729)) (node (lf 7969714099905612644488) (lf 136901614280857) (lf 2007269) (lf 3424627)) (node (lf 270365) (lf 680003) (lf 134706483585203) (lf 10469269532)) (node (lf 11745468587) (lf 102158438020455122562727954) (lf 3350935) (lf 128655075131446))) (node (node (lf 6493974569610265067656) (lf 4094074901) (lf 1810525) (lf 3293515)) (node (lf 10671595675) (lf 102816351084699) (lf 7047274537) (lf 3391869)) (node (lf 1876137) (lf 127008023060679) (lf 112434676557187076642734132) (lf 95668115193886)) (node (lf 7315365933) (lf 7852433429) (lf 3375389) (lf 14362001475))) (node (node (lf 116560313417877) (lf 31339772698647) (lf 1135028616763703500) (lf 3293533)) (node (lf 121508719763613) (lf 8389107757) (lf 1630362445917274154) (lf 11678122030)) (node (lf 100617059377319) (lf 129206509478091) (lf 1693419987324829752) (lf 12482723875)) (node (lf 11142112670088899641358) (lf 12617996333166656798742) (lf 3309863) (lf 16644685944))))) (node (node (node (node (node (lf 1006706695) (lf 126458199326806) (lf 1006706695) (lf 1006706695)) (lf 792729753094504590) (lf 118211661586583) (lf 3359023)) (node (lf 47830836387863) (lf 11437260579116744491030) (lf 778331) (lf 3490145)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 129758144315562) (lf 14362476630)) (node (lf 126455515512999) (lf 129207314800843) (lf 1121530463204868280) (lf 1876003))) (node (node (node (lf 1663119) (lf 16241279077) (lf 1663119) (lf 1663119)) (lf 97318457409704) (lf 12691900403601495457816) (lf 3359035)) (node (lf 117659959230615) (lf 3825639449) (lf 128658297356515) (lf 3539307)) (node (lf 87971601793166) (lf 4094107697) (lf 892977) (lf 13825671192)) (node (lf 15637881001) (lf 113813011087502) (lf 25636356158) (lf 133052584837166))) (node (node (lf 10671497359) (lf 133603213631667) (lf 12765570287955624935450) (lf 3195205)) (node (lf 1269787) (lf 33539064487979) (lf 1612345848116068390) (lf 3342709)) (node (lf 88521223381137) (lf 1876169) (lf 133605831098546) (lf 13825703964)) (node (lf 12550791339) (lf 119861130461395) (lf 3383707) (lf 13825949754))) (node (node (lf 792721505079361672) (lf 16443154611) (lf 8389369941) (lf 3408215)) (node (lf 120409073885339) (lf 846779546229620890) (lf 128108608430249) (lf 3359103)) (node (lf 1368103) (lf 14564270279) (lf 139104664576181) (lf 117658348077086)) (node (lf 12685025453) (lf 14832836821) (lf 3473695) (lf 15704342595)))) (node (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 96768768655502) (lf 972895731106496662) (lf 3506479)) (node (lf 47832446984211) (lf 100617327796375) (lf 6376087583) (lf 3260771)) (node (lf 1302559) (lf 1135011022429913260) (lf 8389501035) (lf 15436218470)) (node (lf 3825541159) (lf 1053962173398221003) (lf 68726792364093) (lf 16643981347))) (node (node (node (lf 909820593553129612) (lf 16912449637) (lf 909820593553129612) (lf 909820593553129612)) (lf 63225610018867) (lf 119311441666201) (lf 3522875)) (node (lf 84628054252200188107210772) (lf 8120639513) (lf 827491) (lf 3285391)) (node (lf 2214846493) (lf 1441185969646010416) (lf 64329148555315) (lf 15369175064)) (node (lf 58827026571307) (lf 63228026200147) (lf 3187075) (lf 12214362166))) (node (node (lf 113810124972175) (lf 1482805) (lf 121510733373595) (lf 3162439)) (node (lf 50031738724379) (lf 94902964506261946789871642) (lf 127558852821190) (lf 3424633)) (node (lf 352291) (lf 125358554317000) (lf 66528306159669) (lf 15369207836)) (node (lf 1053944579064430763) (lf 5973385299) (lf 3293455) (lf 15369453626))) (node (node (lf 5570224147) (lf 12685058197) (lf 139103053766869) (lf 3539287)) (node (lf 14698373275) (lf 4094124077) (lf 1925227) (lf 3473791)) (node (lf 30239724199943) (lf 14564270217) (lf 2039929) (lf 126454441230366)) (node (lf 1433647) (lf 16443416725) (lf 3195173) (lf 14362984534)))) (node (node (node (node (lf 110511187435657) (lf 128657491050586) (lf 110511187435657) (lf 110511187435657)) (lf 3288719405) (lf 5973401685) (lf 3309875)) (node (lf 47832446984199) (lf 100617260679318) (lf 729121) (lf 3457383)) (node (lf 17044242358287) (lf 516143) (lf 13429788191944845590572) (lf 16912613500)) (node (lf 11879653543) (lf 15906611405) (lf 1711436585126035516) (lf 11677491246))) (node (node (node (lf 11611119757) (lf 136354877866086) (lf 11611119757) (lf 11611119757)) (lf 63225610002451) (lf 1117012018962530504) (lf 3375425)) (node (lf 101715631349911) (lf 101717107875993) (lf 1876195) (lf 3482023)) (node (lf 270367) (lf 1441184869865881632) (lf 1666395641519685682) (lf 136349643374616)) (node (lf 10994736874783114616866) (lf 63228026183699) (lf 3285391) (lf 12214640694))) (node (node (lf 13892968591) (lf 4094107701) (lf 120960977551514) (lf 3162443)) (node (lf 50031738707987) (lf 11584834533905444192282) (lf 127008761233574) (lf 3187075)) (node (lf 10773348927599370633250) (lf 1468229558381068294) (lf 68727597867061) (lf 136349911810076)) (node (lf 7315234859) (lf 7852466261) (lf 3522841) (lf 136351925076026))) (node (node (lf 99516339658901) (lf 1499191) (lf 139103053766813) (lf 3473755)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 58830516477995) (lf 10470162460)) (node (lf 88858040197222780681601030) (lf 181425458995266) (lf 1693419988130267224) (lf 138549069316126)) (node (lf 25841409253391) (lf 47834326425623) (lf 3326245) (lf 15436726374)))) (node (node (node (node (lf 1400973) (lf 15435874405) (lf 1400973) (lf 1400973)) (lf 401453) (lf 66526426882073) (lf 3473719)) (node (lf 118209782161559) (lf 3825655833) (lf 106993846205060452603936802) (lf 3359083)) (node (lf 86441664369572064459407374) (lf 4228341791) (lf 1067481769849749676) (lf 95667712540696)) (node (lf 12416589993) (lf 113813011087502) (lf 16980353213) (lf 11677769774))) (node (node (node (lf 1171471) (lf 138554169589866) (lf 1171471) (lf 1171471)) (lf 92487031319405306755432466) (lf 51133398278171) (lf 3506497)) (node (lf 7969822190145161576596) (lf 136901614182553) (lf 1892455) (lf 3506547)) (node (lf 270361) (lf 811075) (lf 133605898215603) (lf 95667980976156)) (node (lf 129204361732267) (lf 120410953392339) (lf 3449251) (lf 133053121708086))) (node (node (lf 720655664502898824) (lf 7852236853) (lf 6241869909) (lf 3342667)) (node (lf 102815008792731) (lf 846779546229620890) (lf 66527500754985) (lf 3416479)) (node (lf 1482925) (lf 127008023109831) (lf 139104933028083) (lf 100066161770526)) (node (lf 7315234829) (lf 14564368595) (lf 3490077) (lf 14630469699))) (node (node (lf 1237015) (lf 30239992635415) (lf 995415378645057692) (lf 3318163)) (node (lf 121506572181645) (lf 8389107741) (lf 1630361895557480490) (lf 12214992950)) (node (lf 127005338443943) (lf 13893214411) (lf 16712114409) (lf 548899)) (node (lf 11142112669538808283150) (lf 12617996332616565440534) (lf 3162411) (lf 16913121404))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x145a423c3c50811 0x87437e48498966 0xce419f84c29097 0x5340a984c4909b) (w 0x1a4e3748692909f 0x18dc2f0c6e90bc1 0x214e01283a290a3 0x109439848558a0e)) (q (w 0x18da42cc4db10af 0x35408c485b8dd2 0x121c09b885d8632 0x217e40d87750fae) (w 0x1902430c0510745 0x215c41b46418b8a 0xcd42e1863e90af 0x1b4436748638bd2))) (q (q (w 0x1aca433c63b10cb 0x133a359c6cf0da2 0x10bc1a74869894a 0x21b6374860690d7) (w 0x21be18b83150f25 0x1b3c438c6d10d09 0x21d626d857690e7 0x21de40a80d50fa1)) (q (w 0x169a43cc5e10d01 0x17a42e1887b8de2 0x169a43fc11d10fb 0x220e2e388818dce) (w 0x1ba436548858d96 0x222601f83a2910f 0x169c34086e90dcd 0x1a4e34986ca9117)))) (q (q (q (w 0x17d2313c6e90c4d 0x22360ab864b0cfe 0x22142bd488f8682 0x224e2e086969123) (w 0x221443a48958992 0x181e42d8606912f 0x1142443c8870c31 0xd441ce4899870e)) (q (w 0x227614c82929137 0x13b244fc35f0739 0xf1422848a1833a 0xe7401383a49147) (w 0xd3a453c35f114b 0xac09348a98736 0x171c18988809157 0x220601183a28b8f))) (q (q (w 0xe2c42a48ad88ae 0x22be1be83a290ab 0x1aaa2f5c5c50bd5 0x145e28b85f10d92) (w 0x7e2458c1c90421 0x91c17048b382e2 0x22de10e8334916b 0x179e30686b70bcd)) (q (w 0xe9245cc351074d 0x13c1d248bb86a2 0x22fe01f88ba917b 0xa5a460c07f0525) (w 0x1eb2461c4c902ce 0x2002462c313062a 0x46a463c4870912 0x69c14848c981aa))))) (q (q (q (q (w 0x1da2465c18109aa 0x7ea466c4870916 0x1d743b088cf8366 0xc5c189879491a3) (w 0x17b436b861291a7 0x4aa309c157047a 0xa8414048d58142 0x2366179832e91af)) (q (w 0x164a136c26d0ad9 0x14aa2abc55705ea 0x14aa46dc21b09c2 0x98412446b38d66) (w 0x237e313863691bb 0x1a0a470c18309a1 0xb8a341c6dd0dbe 0x27409448e38616))) (q (q (w 0x1e6c04e812491cb 0x2743d948e78eba 0x1fba474c1250136 0x494093809d00b2) (w 0x23b602c812691d7 0xcca477c0530f25 0x1a2434348f18626 0x1872479c63f0d0f)) (q (w 0x1b7c31c461d8b7e 0x12343b448f58dba 0x19ce374867291ef 0x170c31648f98d02) (w 0x23f636f862891f7 0x23ec33c48ff8bc6 0xd042de864c91f7 0x1bb42d349018bee)))) (q (q (q (w 0x11cc1bd84568ddb 0x21ae215886a9207 0x1832482c0550fe1 0x18f40fe89078b82) (w 0x1d9424887ee9213 0x186637486189217 0x243e142890d8c6e 0xa14488c5c30c41)) (q (w 0x1b4433449138bd2 0x199248bc5e5122b 0x246636586658dd2 0x1bba48dc61d0bc9) (w 0x169c306891d8d6e 0x184248fc1fd0c1b 0xa8440646118b8a 0x60c14b49218f66))) (q (q (w 0x2496239834e9247 0x249e3d9841b0f81 0x17a2494c6df0db9 0x15409345c38b86) (w 0x24ae02c820c8bd3 0x17cc11f85b70c29 0x24b640281648b6f 0x592497c6450681)) (q (w 0x16f42fb49319062 0x96444645bd82ae 0x15c10842598682 0xa2401182108bef) (w 0x22360dd82e505c2 0x1d7a499c38908ad 0x14c0934935862a 0x24e625e8542926f)))))) (q (q (q (q (q (w 0x101c1d3493b896e 0xa4170493d88b6 0x23cc199493f85c6 0x250e02987989283) (w 0x14c095494580aa 0x141a4a4c0e9128f 0x164095494b8392 0x145e28b8156929b)) (q (w 0x19d24a7c4a50a09 0x199e33389518dbe 0xe924a9c35f0749 0x40403e495586b2) (w 0x1e52080c26f07da 0x1d82137c75d063e 0x9be1378325063a 0x200247bc8f70ecd))) (q (q (w 0x23de47b8491091e 0x8424abc38908a1 0xd9401689598306 0x256e02b83a50746) (w 0x257641a83b11029 0x257e17982f10eb1 0x169c199885b0dcd 0x1d4242dc2ff0dcf)) (q (w 0x1f524b0c7d105e2 0x8424b1c75505e2 0xbfc3d54965838e 0xbfc41f49678e7e) (w 0xc5c3ae49698ea6 0x136c263496b8632 0xc64431811c92db 0x25be24e877090c7)))) (q (q (q (w 0x150203ec26500f9 0x8324b8c4b7097a 0x25d602b8973838e 0xc940fe85e70239) (w 0x1bc634486f08bcf 0x12aa4bbc5c10d69 0x1ea24bcc02b0a0e 0x15ea4bdc79b0836)) (q (w 0x1ba434f497d8a96 0x25fe1d4845a8d3f 0x17235ec6d10d79 0x1ae24c0c01f004a) (w 0x50409246b98dd2 0x57c16146e9813a 0x171436042c382b2 0x241624389048d83))) (q (q (w 0x260e3da81711029 0x6ac4c2c22b05c1 0x2626365857c930f 0x1b3c2ca85bf0dc1) (w 0x98413482e28b7f 0x1b3649486cc8d9f 0x16b2370c6370661 0x142f6898b8dae)) (q (w 0x263e0d7898d82ae 0x1f1c3b0804f0e01 0x264e2a587749323 0x7fa35dc6df0d75) (w 0x18dc19949958366 0x2666150883c932f 0xcca4c9c9930eed 0x124cdc1fb0c0e))))) (q (q (q (q (w 0xe8a2d6c5af0b5a 0x1b7c30445af8712 0x1cda4cec6290c13 0xb524cfc29f0542) (w 0x6cc3d449a191be 0x121c3f849a38fae 0x269e0b88284934b 0x18ba205c3510815)) (q (w 0x5c426445c58b8a 0x12a625b84a88c5f 0x142a4d4c5c10c3d 0x26b601489ab8056) (w 0x142a4d7c3870745 0x1fba4d8c025004e 0xa8419a49b38912 0x17062e0863c936b))) (q (q (w 0x8424dbc48b0ec9 0x170435a49b98356 0xfc0fd45c1866a 0x26ee245875e8d6b) (w 0x24924dec2350a71 0x26fe228892588de 0xa0a4e0c3590739 0x271619889c3921a)) (q (w 0x24924e3c48b0eb9 0x1adc35249c986b2 0x832315c62b0d4b 0x83235bc1e303ce) (w 0x26a434b49cb832e 0x273611a82d29353 0x13ea4e7c6df0d41 0x13fa315c2d50c56)))) (q (q (q (w 0x171416849d1893a 0x182630486a093a7 0x1ec2350c04f0295 0x121c40a49d580aa) (w 0x276615087fc93af 0x1914330c6d70cc1 0x195e36b865693b7 0x27761a083770c8a)) (q (w 0x116a4efc54b0ffd 0x143c2cb49e1870e 0x27961ac841093c7 0x1a524f3c3c508b5) (w 0x66414946958da2 0xf9c1a749e9830e 0x27b602c83a293d7 0x127431186c10a71))) (q (q (w 0xd9c20646c1850e 0x18ae2d2862a93df 0xe8a4f8c6190d61 0x15242bc49f38056) (w 0x27de0e5821093eb 0xa5a4fcc199030d 0x262c32249fb93d2 0x2632322c341000a)) (q (w 0x15b24c5c22d0466 0x49a4fec5a104e2 0x126c2a149ff808e 0x280e12382969403) (w 0x129a502c24705d1 0xd9c1b044a7896e 0x25064a08498940f 0x120624083490905))))))) (q (q (q (q (q (q (w 0x1502241c3c50819 0xf0c22a8a0987d6 0x28361c3839c9417 0xcd24f7c9ef0825) (w 0x55a507c283121a 0x77c44745b78b6e 0x165c15482ad07ba 0xcc407a80f70b2a)) (q (w 0x77e31b85dd0db6 0xf7608c88790931 0x177622d839108a9 0x12a243cc2470a8d) (w 0x1b7c2f14a11899a 0x28562a588909427 0x1baa445c88b0931 0x169c2218a1792a2))) (q (q (w 0x77a50cc48708c2 0x77e09782ff019a 0x286e22a802b08a1 0x15a250ec2ff0661) (w 0x14e229ec2670a7a 0x13e22b4c4ff059a 0xdac00c4a1f8a1e 0x284c33a4a21834a)) (q (w 0xecc1d586448ceb 0x99c13882e08757 0xc7c06581188767 0x288e1af84129427) (w 0x842512c461088d 0xac44049cb9396 0x111447c84989103 0x16ec31a865e91f3)))) (q (q (q (w 0x140a513c00506f2 0x28ae1be8a298a32 0x13c516c1450251 0x27ce4f98126945f) (w 0x1374518c2210a55 0x192c33f85f502ae 0xf5c12f82fd0682 0x1ac436d85910b2e)) (q (w 0x28d612385429467 0x271e4e3804f0b5d 0x13c0a180df024d 0x1bf44b588d312ce) (w 0x65419a83370f32 0x1ac431b82210a56 0x121c4e3879c866f 0x55c1eb8900938f))) (q (q (w 0x1de43cb83370932 0x1eac2c886810f3e 0x1e6437e89c70db6 0x55c2708a30866f) (w 0xd04325867f0bea 0xcdc2d487a90842 0x1ac43cf87790f2e 0x1bf44e386810932)) (q (w 0x38409343378f32 0xcdc17c85969203 0x19b219bc6db0f56 0xbac17249119222) (w 0x28c648d8282938f 0x19a633488710931 0x222a1d0c03f0741 0x37439f487188c6))))) (q (q (q (q (w 0xc40174a378eba 0x28ee0e68a049473 0x17a51ec4250931 0x65c0c34a3f8062) (w 0x169c378866c9483 0x21f442e46f187fa 0x290e37585a690fb 0x1cfa522c46b1115)) (q (w 0x118423187ab0616 0x2926230888a948f 0x1b7636e86df0dd5 0xd02375c5910b4e) (w 0x1b6c2c9464d8c9a 0x169c48e86969497 0xb9234bc4db0986 0x154095491d9102))) (q (q (w 0x293e47a8596949b 0x1e8a377c6ef0b4d 0x12c1d146978d2e 0x294e1b2839c94a3) (w 0x19b252ac12d0249 0xc8c378466d8d12 0x1b742cb46f1812a 0x171437946dd8b4e)) (q (w 0x1e6252bc5a705ae 0x190450e4a598716 0x4943ae4a5b8d16 0x188e321862294bb) (w 0x297e2d382830de6 0x1022530c13f1115 0x12c37e4a6386c6 0x1bf4027875c94cb)))) (q (q (q (w 0x1e6453283a294cf 0x46252cca5914d3 0x136c2614a6b812a 0x1a1448a83fa94db) (w 0x29be0c084d08d0b 0x90c2a14a7189ca 0x19241a04a738ac6 0x133c45084d68c93)) (q (w 0x18a436f8a429143 0xb8a36fc2d50c53 0x214c2854a7584e2 0x129453bc38b10a7) (w 0x29ee06a82d694f3 0x13aa529c37d14a5 0x3542234a7d833a 0x192e325834094ff))) (q (q (w 0x15b2540c38108a1 0x2a0e2a0854704ce 0x239a533c13714cd 0x4b409b813d146e) (w 0x276c1a048e787e6 0x19e6344867893b7 0xa0a51bc0ef08b5 0x225c3d14a85812a)) (q (w 0xfc603c83f0950f 0x140a52dca5b0931 0x2a2e2828a89805a 0x2a3604d80e90249) (w 0x21ba547c62905a5 0xe8a548c96b0142 0x285c2224a9394ce 0x12945444a178b4e)))))) (q (q (q (q (q (w 0x13642bb4a89929e 0x2a5e1af8408952b 0x15aa54cc29f0669 0x12f4136456b897a) (w 0x15b625e856c84db 0x13aa28fc4bb0a3d 0x12e427644eb8972 0x148625d852089db)) (q (w 0x233228ec4bb0a39 0x12f429e4905920a 0x27f61f589fc8a7b 0x156a0dbc14f036d) (w 0xcec1bc455b896a 0xdde19d837686f3 0x138a0dcc14f0371 0x12d42ae44e38962))) (q (q (w 0x156625a85588abb 0x8f211fc151047d 0x54411d423d82a2 0x5de0a681768477) (w 0xee21dec33d0779 0xcf41dd43b9867a 0x6d60a781b48777 0x5e20bdc14d02f5)) (q (w 0xce41ab4179829a 0xd5619c835486af 0x127a250c1530941 0x54c251449f82a6) (w 0x26ee4ea89ba8947 0x27da42ec48f10b9 0x121c51249f780a6 0x236618988d8944b)))) (q (q (q (w 0x29aa46bc31511ad 0x5443094a6b8646 0x289e19d8a268c27 0x263a137c26f11a1) (w 0x121c52448d1829e 0xeae19e83aa931f 0x77a47cc48711f1 0x16e400241df8632)) (q (w 0x16ee2dd80048b73 0x122d8c5b10009 0x16d400245b38b66 0x16d62f68156800b) (w 0x55a2f6c5ef02ad 0x17cc0ab45ef8be2 0x55e2fa81568be3 0x169a1a0c6470681))) (q (q (w 0x1b442ea45a78de6 0x177e34485de8bab 0x1a322ebc6430bad 0x1b5c32745f38dae) (w 0x172636b85c88beb 0x17fa2fcc6d70bf1 0x1b6432c45ff8dae 0x16c636c85b08c87)) (q (w 0xd022f6c6d90bd9 0x1b242d943418db2 0x17be36485ee8b67 0x1a3a323c6c90c91) (w 0x1abc00246498d5e 0x17c635785f0800b 0x194a2e7c67f0b9d 0x19fc32e464f8cfe))))) (q (q (q (q (w 0x196633f867c8ca7 0x192a2dcc67f0b71 0x18d42e8464b8cfe 0x176e31a85da8ba3) (w 0x16ea302c6350c09 0xcfc25045bb8c6a 0x127e19f849e8943 0x1282251c33f0945)) (q (w 0x12bc24f44a1895e 0x128e25784a2893f 0x14f2255c4b70955 0x12f44fe453d87c6) (w 0x19762488a6a8c6b 0x1bc233ec02912f1 0xbc4198467f8922 0x1a3644186368d13))) (q (q (w 0xa52347c5b90c2d 0xe0c22b46af82ce 0x1b461f08a088d93 0x1b5e2a183e30a8d) (w 0xb8a36cc0c7024d 0x2342dd46f181be 0x16f2379c11d0126 0xdd41d1497985fa)) (q (w 0x282602a895293fb 0xcca524c68d0669 0x9c449f4a4f949e 0x24760d5891c94d7) (w 0x219e19a88670af9 0x223a54dc3a90a89 0x8ac5004a9d8362 0x1e9428786dc9403)))) (q (q (q (w 0x2276115889c8dbb 0x115254fc52309f1 0xf6c4474aa18752 0x21ec2e181189547) (w 0x2a9e3208330954b 0x1652554c68d0661 0x7942904aab8a62 0x140c557c50b155b)) (q (w 0x2ace04483fa9563 0x15ea460c22b1181 0xac22a45bf8b7e 0x2ade1788aa8956b) (w 0x223a55cc0550b5d 0x19541ab4abb8a2a 0xe1c55846558b76 0x2afe1d4840c957b))) (q (q (w 0x2502560c7a102c9 0x276c1dd4ac3827a 0x276e04e840c8777 0x2b1623c847b069d) (w 0xfc2563c49b0a71 0xcc2564c5650782 0x143c2c84acb827e 0x239e473871e959b)) (q (w 0x239a567c3cb0811 0x27420848e7827e 0x2b4e252850295a3 0x2b562be825b0ab5) (w 0x2b5e2b283c10a81 0x104256acad50aed 0x159c2a14ad9813e 0x2b6e15681568acf)))))))) (q (q (q (q (q (q (q (w 0x39456ec38d08ad 0x2b8613d823a95bf 0x11b2571c02708ad 0x286a33dc6470cf6) (w 0xd442084ae5878a 0x1a762de869c95cf 0x1262574c35d0811 0x1262341c5950d06)) (q (w 0x279a479c33111e6 0x3bc56e4aeb81ca 0x1f603e80c095bb 0x2bb626b836909a1) (w 0x2b0a342c6850931 0x9c42b64ac385e2 0xb94131824a95df 0xa0a579c2e915e3))) (q (q (w 0x38c1724af58456 0x23c257cc1cd15ef 0x2bf61798afb8d1a 0x77a57fc5730b29) (w 0xd7456741df88ca 0x91c49f4b01868a 0x2c1603f8abe9607 0x1b1a583c2470521)) (q (w 0x11c41a74b098b7a 0xe5c5564b0b88ea 0x6da556c5030a16 0x14da300c5ef0c02) (w 0x6142684b0d8472 0xa54130824c961f 0x2341ff4b11852e 0x10a41a74b13876a)))) (q (q (q (w 0x10cc1a7442d885a 0xf242284b15886a 0x2c661798330962f 0x28a258dc2f311e1) (w 0x92c1704a298702 0x2c7e2938596963b 0x2c862da85ff0369 0x2c8e37686bd0a65)) (q (w 0x15aa592c3a913b5 0x540614b2784e2 0x2cae47d84449653 0x1142596c49b0a09) (w 0xb8a597c3970726 0x9142a24b31848e 0x39c0934b338ac6 0x4f409b873f0eba))) (q (q (w 0xf1c2a04b35825a 0xfe41ba889a966f 0x49a44dc3b11432 0x2c5a59cc04f0286) (w 0x2cee55e8aad0692 0x1fc08880c714b9 0x19b433c83fb088a 0x19b444d4a5d825a)) (q (w 0xd7c267489b90f6 0x21ec52e888a967b 0x2cfe1bd889e94bb 0xe9a52ec3b114b9) (w 0x195c1bc4b418096 0x10745594b43925e 0x143c54587a49567 0x263c4418a330a1a))))) (q (q (q (q (w 0x239c45387a30952 0x1e643bc87970f3e 0x239e3ce85a90f56 0x226c50c84171685) (w 0xec43cc87970f3e 0x226e2d487ab09de 0xbf41ba8a93066d 0x1b7428788831432)) (q (w 0x1eac3cc889b0f4a 0x49a44dc3b10b52 0x1cfc3ae8a9381ba 0x4b4533813d026e) (w 0x239c44d879a968b 0x2cea44dc7a70f3a 0xe1c53448e7870e 0x299c59a4a698f32))) (q (q (w 0xbcc17e8795066e 0x1e9436e850f1106 0x226c53487ab0f32 0x2c2c22b43378b52) (w 0xfe400883568dbb 0x229c3cc401187f6 0x12a453b87989137 0x12a453b4a699136)) (q (w 0x22b61c388ac966b 0x152c53389670d05 0x22b44928b0b0f56 0xe1c1ce83a306b6) (w 0x1e9c3d08a5d0f3a 0x25ec59a879b0f32 0xcdc3d4879914d2 0x29761c4889e92cf)))) (q (q (q (w 0x222a533c54b0b29 0x1262534c799168a 0x25ec534487390e6 0x2cd619b8799114e) (w 0xd04009865106a9 0x136c2a68b3b898a 0x1e5c3cf8697150e 0x2d1637686950f46)) (q (w 0x13ea5a3c3410ca1 0x55c288852b03a6 0x15f4262864b031e 0x2a1c26d854d0a9e) (w 0x12743bc87970f3e 0x1a5444186cb0d62 0x1e8c52189cf0dda 0x2d1e5a38354950f))) (q (q (w 0x1e7c34b84db1675 0x1bb434a87a30f2e 0x1a5e1f98b450842 0x127434b897b150d) (w 0x259c3d28b350f46 0xcde3d383370f52 0x16f223fc34508fd 0x131234bc21f0442)) (q (w 0x47226fc4df02da 0x9443094967812a 0x2cee02589fc966b 0x2d1629183510985) (w 0x15625a4c38b0745 0xe925a5c64b0d8a 0xe444f54b4d807e 0x1bf402585ae969f)))))) (q (q (q (q (q (w 0xd4453283a496a3 0xf5c5a54a6587f2 0x2d4e2cb859104be 0x15025aac04b1691) (w 0x1b6c5a94b578ac2 0x29643d2850f1106 0x14b43cb879f0f56 0x1ea42d48a69066e)) (q (w 0x15bc453897a96b3 0x220c5194b5b8f32 0x1eac52c87a50a1e 0x1e8c3bc87970f3e) (w 0x1de65ac8a6916b6 0x131c08e81750089 0x27c1a8875d0f26 0x103420489db00fe))) (q (q (w 0xea459d84428ebb 0x1bf432685d10eba 0x136c3cb879f092e 0x19e42e184210f46) (w 0x1c7c376869510f6 0x10542b7897b084a 0x2b922e8cb5b0f32 0x1d763d088471392)) (q (w 0x1de43ae85d10f39 0x10545ac856f12f6 0xcde19b879914d2 0x10da2e8c34314a5) (w 0xe9a21bc3430692 0x25442e475d9156 0x1e861ac88a48ef3 0xa4a4e4c2630491)))) (q (q (q (w 0xdd41d349db8136 0x8ee30a823a9467 0x22b230ac64b0d89 0x294e3cc833708ba) (w 0x11ac39f80e51265 0x11743d584610f3a 0x1ea252cc799066e 0x229c3cd4a698b52)) (q (w 0x2a1c5344ae58f32 0x29a45aa87a494d3 0x2b943cc8a590dfa 0x124c19b4a698f4e) (w 0xdb44504a6994d2 0x17d40084ae5899e 0x19b435f4b3b925e 0x21ec3368a648d7f))) (q (q (w 0x1e9c53483b10f32 0x19b459d4a658f3a 0x29a63cb879f10f6 0x299619b849314c9) (w 0xea44ab4a5394a6 0x1e64532833708ba 0x2cee0cb818492af 0x29a4267854d1529)) (q (w 0x1b2c33683f906a2 0x16a43d4888310f6 0x1e6c25f8a5912ae 0x1e9c52984ab1136) (w 0x255c2d4897a92af 0x1e924abca591136 0x16a43d488ad150e 0x299419b845d0f32))))) (q (q (q (q (w 0x124c3d3895714b2 0x14a419a48ad866e 0x220c43286370afa 0x2a7c56a49578dda) (w 0x192c2f986c50942 0x10f443289cf125e 0x1e9453486ed1486 0x226c3cd897b14f2)) (q (w 0x1e643cb879f097e 0x117c456852d0b12 0x16a43d483370f3a 0x221456a489b94b2) (w 0x1e5c3cf864b0d8a 0x117c456852d0b12 0x1e8c26d83370f3a 0x29642d487a91136))) (q (q (w 0x221612f85788f3f 0x2d4419b84930f3d 0xec41fd43378f32 0x226e4358ad08f3f) (w 0xffa456c3b107f1 0x211a529c4430cce 0x8ac1484a5986b2 0x29a604d812894cb)) (q (w 0x2a1e0b3849b0989 0x4a22dfc54b0b7d 0x33c2224a95809e 0x2b4620e879a953f) (w 0x2d462da85ff0371 0x1ed25acc45d1115 0x3ac3a088c510e2 0x592438c0dd01d2)))) (q (q (q (w 0x83435b8263032e 0x71c17282e90422 0x1ec25adc86f118a 0x21c422e84570712) (w 0x1ee45ad888a96bb 0x1eb25afcb5d10e2 0x222a5b0c2eb05ca 0x2d745af88ef062e)) (q (w 0x1f0c185874096bb 0x8325afc46108c6 0x84c10e879311de 0xc5c4778b5a96c7) (w 0x50c37f4b658f72 0x49c44584630e82 0x2d743da8b6513aa 0x24f4095487190e2))) (q (q (w 0x1ecc0758b5d8712 0x1ec424384890f6a 0x72c28349bb9376 0x21c64dd887096cb) (w 0x11125b3c1c705c9 0x22043d84b25964a 0x76c1ec825896d3 0x3d607b80f50322)) (q (w 0x2d8207bc0471525 0x2bea0edc3331636 0x11ac52d425985e2 0x296e15787c087b3) (w 0xba257dc09d0e41 0x109457d4b618392 0x142a57dc7c1124e 0x16a43e04b6b894a))))))) (q (q (q (q (q (q (w 0x2dbe053812a96db 0x76a5b8c1cd05d1 0x16a43e18b630d1a 0x26ec016887115f6) (w 0x4b409587b916b6 0xe8c4ea8b69024e 0x222a0edc7b113aa 0x15c1d14871884a)) (q (w 0x109415788f29377 0xc1c181816491e7 0x2bee06885ba93ab 0x2d6e15482f90661) (w 0xbe4198825b0b29 0x85410c85b496c7 0x2dd606985b896e7 0xcc2561c4631585))) (q (q (w 0x55a5bbc2ed054e 0x21825bcc2150432 0x98c1744b7b86fa 0x5925bfc2e516fb) (w 0xab42de4b818f72 0x2e1607382e49707 0x2e1e3c980510dfd 0x23e2101c2031675)) (q (w 0xf7c2a048f988c6 0xc2c17243e987d2 0x2e260e482e49677 0xf1a1f4c4a507d1) (w 0x62410843df87be 0x14b45084b8b9396 0x2e3e0bf84d0971b 0xfe25c8c0590749)))) (q (q (q (w 0x2b52333c4490cce 0xc6443d46158c2a 0x87426d886695ab 0x15f434984c690cf) (w 0x2aba349c2af09b6 0x150a557cad3094a 0x8225c9c2450ac6 0x123c08d4b9582fe)) (q (w 0xd6c1a74b97819a 0x2e6e0b382109733 0x1152528ca51136d 0xe245284b9d924a) (w 0x161a466c8cd136e 0x233437c49b78a92 0x196e2f7865a919b 0x23324d4c9a90991))) (q (q (w 0x268447848cd8916 0x2692528c2f11343 0x27125cfc8cd01d6 0xc424e2c5a5053e) (w 0x27125d0c1e704c6 0xb9417482eb0456 0x2e961c489ec9747 0x8445d3c28f05d1)) (q (w 0x2eae074812a9753 0xcd2507c29f141d 0x3a40934bad921e 0x15041338248975f) (w 0x3ac0954bb18a8e 0x2ed60148b8a9767 0xcc25dbc0290421 0x1694178829f121e))))) (q (q (q (q (w 0x2ee60758126921f 0x14c4d28bbb919a 0xd9c1b14bbd919a 0x151a5dfc413081a) (w 0x2f061e2854104ce 0x151a5e1c1d51319 0x2f161e28bc10492 0x283a5e3c1c715e5)) (q (w 0x1fc04e87270b4a 0x84410980290256 0x12243f788cd041e 0x8d40298bbd025a) (w 0x2f1a507c7fb119a 0x233450787c701da 0x842507c277134a 0x279c0138bc9805a))) (q (q (w 0x12243f789a5141e 0x1ff44ec897c941f 0x1d1a4bec7fd084a 0x1c140968143121e) (w 0x1fbc04e87270f8e 0x14c095807f0912 0x2ef45cf8a0f02ce 0x71c5d14a0f919a)) (q (w 0x1fc04e8727141e 0x23345cf80530256 0x2ef409684890fde 0x2ef602988d4941f) (w 0x233450787b1173e 0xa52507c4890fde 0x2e945074bcb8306 0xac0954ba5919a)))) (q (q (q (w 0x27b44668a0f00b2 0x2e2a5e6c8cd141e 0xe941d1835f005a 0x20045e680a1179f) (w 0x233450780590912 0x2eb2507c487174a 0x26a41434ba5853e 0x1543ae49a9893a)) (q (w 0x231c4d2835f119a 0x135c0ce81848ebb 0x241409444cf899e 0x1f2c487874a975b) (w 0x274074872b01ba 0x2414094812700fe 0x241409f872a920b 0x23340b88bad013a))) (q (q (w 0x275c507879d118e 0x2845d6475d8eba 0x1ed2482c8c7119a 0x1d7624389050eba) (w 0x1352482c49b09fd 0x11c382490f86da 0xd7c26b4bad919a 0x233402a8bac979b)) (q (w 0x2f4e1a884c897a3 0x1d765e88bbb0eb9 0x133a5ddc35d069d 0xea429c4bd186be) (w 0x664126829297ab 0x2f5e588818702b6 0x2f660b9816b1319 0x2f6e1ba850d0a0d)))))) (q (q (q (q (q (w 0x2d1a5eec5ff0b69 0x8745d24b478672 0x1426286850897bf 0x1ed249ec3891279) (w 0x220446a848716ba 0x1aec29b4b5d919a 0x2f8e440893c97c3 0x2f7a5f2c61103f1)) (q (w 0x1d7403f812d0b4a 0x1caa5aecb5d02e2 0x121c3ce4bdf890e 0x283c5f18bdf16ba) (w 0xa025aec8cd013a 0x2d740954bdf846a 0x20825aec881119a 0x2f8e25b84b9167a))) (q (q (w 0x2a625d1c12d1745 0x254c4eb4a99843a 0xe924ebcb5d0b5e 0x181c0fc44018802) (w 0x23345cf812a8c0f 0xd744234b5d93ae 0xfac2bd834f082a 0xa0c11585450a92)) (q (w 0x1fd42d287fd13b2 0x115405087b100fe 0x4844eb89a50bba 0x2e7e3ae88cd16ba) (w 0xfac2a288dd0b0d 0x211c265835d069e 0x188c4328b9f085a 0x129c27f86a70d46)))) (q (q (q (w 0x2843fa8bc50936 0xb141ba85dd08aa 0x1fe450787990366 0x1d74090845b071a) (w 0x275c4d288cd16ba 0x1a9428784fc973f 0x1ffc14f82830c3e 0x26942d2835d173a)) (q (w 0x1c9c3ae812100fe 0x283c3cc81b3013a 0x2843d887fb046a 0x10b420488cd16ba) (w 0x26a25f3c9d70fea 0xd445f387f702e2 0x1e642d2842d0812 0x8d403f87f5141e))) (q (q (w 0x2d7405087b10ff6 0x1ffa4d4c9d7119a 0x1fd44d28b9d12fa 0x25f41ae84ce92fb) (w 0x1b2c27f849d0fee 0xa0c30f86190d4a 0x12ac11a89a913b2 0x16940d98b9f0ff6)) (q (w 0x1ec403f8a0f0f32 0x177404e87270142 0x116c1c687f906ea 0x23345ae875d0242) (w 0x1f1a4bec9d7134a 0x116c016897d1746 0x1d74090807f134a 0x27439380a10f62))))) (q (q (q (q (w 0x25f64eb88cd16ba 0x1b062d281710d81 0x12ac36084cf0fed 0xb940e686c18ff2) (w 0x1e64115824b04c6 0x1d74090807f141e 0xea446680a10f62 0xf143fd8b5d080e)) (q (w 0x26a64eb89a512fa 0x4b42d286190dc1 0x592370c2eb0eba 0x139e492830509ce) (w 0x152c53386cd0af1 0x134c26c84e70ffe 0x2764370828502ce 0x1fd44d285a50ffa))) (q (q (w 0x2c9a269c45d05d6 0x269c3fb44e78b42 0x16944ec84d30dc2 0x161a269ca0f0f32) (w 0x56c13484eb89d6 0xd0c26984cf0622 0x3f4273859f090a 0xb40e084ab08ae)) (q (w 0x26a417482e3039a 0x1d74090807f141e 0x100c46680a10f62 0x1fec1df8b5d080e) (w 0x275c4d2897d078a 0x115c1c686c089a7 0x48403f8a0f0f32 0x8d420383a90eba)))) (q (q (q (w 0xf143fd84d30f8e 0x2843d889a512fa 0x4864eb88cd16ba 0x140c3fb849d0ff1) (w 0x126c3ff859b099e 0x1aec29b85390a96 0x1ff44ec82830c36 0xea403f8a0f0b4a)) (q (w 0x134c3e38235080e 0x2843d883c50ff6 0x48422588cd16ba 0x4864eb89a512fa) (w 0x16a43ff82f31389 0x8d4090875d025a 0xf143fd84d30f8e 0x1ec403f89a512fa))) (q (q (w 0x2d7404e87270142 0x115a090c9d7119a 0x7ac290444b955a 0x1b0620a8ae689a7) (w 0x1042366c54b0af1 0x2eb409046e186ba 0x10e621c840c8ebb 0x233409080550eb9)) (q (w 0x38423b84568243 0x25f60d5802e8ebb 0x28dc1e483e108ad 0x1ad24d3c389134b) (w 0x59c53246b58356 0x18442e281f905a2 0x27161f083c89353 0x23344d98ab9118d))))))))) (q (q (q (q (q (q (q (q (w 0xf0c5ce41218242 0xbd416848c7869e 0xd9217ac31b045a 0xd9c1b2431b86d2) (w 0x233624e881886cb 0x142a4d9c49d0a69 0xb924ebc5050726 0x134e4eb850509a6)) (q (w 0xbcc4e9c9d30b4d 0x6d42dc8602941f 0x29963e78164836b 0x832533c0ed05d1) (w 0x3a41724ae78046 0x2d7657382e4964f 0x1db40b28b9f8376 0x24d618c89349747))) (q (q (w 0x8241448ae705d1 0x25ac5d1816503c6 0xc4c3b082b70566 0xf2a5d1c76d126a) (w 0x1d82226c44d07c2 0x25ac49a8313111a 0x2eb63b68164911b 0x2e8c5d681e71119)) (q (w 0x223649a82b70566 0x9b62a186d704d9 0x15ea446c3191119 0x2bb41b0487390e6) (w 0x2f9e25284d69747 0xb825f4c4a509a1 0x6641044beb84d2 0xc2458e4bed833e)))) (q (q (q (w 0x2fbe28d8504963b 0x1adc1724bf1837e 0x251c44646b78376 0x118c22b879c97e7) (w 0x1543cc4bf588ba 0x4ac5f98317111a 0x23bc0934bf3911a 0x22345f9809b016e)) (q (w 0x2faa05bc315062e 0x2da405b48ef84c2 0x6641034b69862a 0x118c3ac4beb833e) (w 0xc4c3804bf388c2 0x83411180e917ef 0x2234029888d016e 0x2fee07488d297f3))) (q (q (w 0x2fe644680b717f2 0xc4c5fc80e914c9 0x2da415b82b3016e 0x2de05b8029111a) (w 0x1f5c11182b514c9 0x23e40a5842500c2 0x1d0c05b8723025a 0x31c05b84111442)) (q (w 0x8c094801d01ba 0x60c5df83a90332 0xc4c3e580a111a6 0x105447c488d81d6) (w 0xc4c3a187cb111a 0x3740638bbf0752 0x8c094812d01d6 0x220446981830142))))) (q (q (q (q (w 0x1d5c2128718911b 0x206c212872a91f3 0x223410888d29443 0x1f1a446c0230052) (w 0xc4c44688d500b2 0x118c3a1488d91a6 0x2da634884a094cb 0xb7a446c88d1189)) (q (w 0x2fac160826104d2 0x23160cc820e8583 0xb025f5c1c71119 0x2fac074805311aa) (w 0x2b02160c0b7111a 0x3a41744ac1862e 0x21bc446828917d7 0xc1c0a542898582))) (q (q (w 0x21bc05b82b91582 0x109452385be9583 0x1c7c3d5879d0f4e 0xbac05b82990f52) (w 0x2dc0a5830b062e 0x98450180471582 0x223416d812b024a 0xb0443780a1052e)) (q (w 0x52c07e8ae28b7f 0x4ac02381250b7e 0x2dc050829705b6 0x2de160886f111a) (w 0x2c9a2dfc0ed05c9 0x2de4468289016e 0xa2605080250255 0x3a4160886f016e)))) (q (q (q (w 0xf2c21c40b7911a 0x2072160c3430692 0x10e65f9874b08d6 0xb92446c9df0ff5) (w 0x277e0748127004a 0x1eea334c6690f3d 0x16943424ac1893a 0x2fce18282e095c7)) (q (w 0x1d025fcc01500c9 0xc540ed4bfd862a 0x2a6e2a48a9a97ff 0x1dc2600c19b00c9) (w 0x2ffc49a4c038a1e 0x71c024820c97ff 0xba40f38ae6980b 0x95c4474c0785c2))) (q (q (w 0x14ac2c981d90322 0x302e26d852a9813 0xc2c5c24c0d843a 0x9440368ae0970b) (w 0x48418a8a6095c3 0x30460738454981f 0x1da2567c363159d 0xd9c4344c1388c2)) (q (w 0x604124436d86da 0x305e27284d0982b 0x133a53cca790ec9 0xa7c5244c1983de) (w 0x22543774c1b827e 0xec45294895893a 0x106c20e873694a7 0x20342128728983b)))))) (q (q (q (q (q (w 0x10743994c1d983a 0x308620e8734983f 0xa42611c0250411 0x27c3b34c25849a) (w 0x2f3e02b8bce984f 0x1dca611cc23041d 0x1afc29c4a7994f2 0x83a35fc3b10f3e)) (q (w 0x23520cec1a3033a 0xc6c1d24c2981d2 0x25ce02989728637 0x10e2615c3150f65) (w 0x1be2616c45d08aa 0x1dc0624c2f826e 0x139e1f584e69863 0x29fa53ec4b914f9))) (q (q (w 0x12343cf4a7f891e 0x19f625b867c8f3f 0x2322564c42b1591 0x1244589448f891e) (w 0x2c4e1898b769193 0x2b524b3c49112cd 0x25c45414ad58916 0xeee19e83ba9507)) (q (w 0x2d0a5a5c4b51695 0xc4c5614b438676 0x6d60a781b49587 0x2aea54cc3151531) (w 0x12343334abb8966 0x266e18b899a8ccf 0x2e9257ec31315f9 0xc4c5074b77862a)))) (q (q (q (w 0x2e960a68bd8941f 0x1bca5ecc3151835 0xc5c43344918922 0xc7618e89a88de7) (w 0x2aca433c4791591 0xc7c24744898912 0x123e24688ac863f 0x2b0a456c32312cd)) (q (w 0x4fc4794967890e 0x26a62468a5291e7 0x11228fc1e50a3d 0x150a529c5b30b9a) (w 0x2182559c6d70ada 0x117422a4ac3870e 0x306e0ee888e9593 0x5da619c49d0989))) (q (q (w 0x12ec54541778026 0x30de01683a2986b 0x13b261cc02915cd 0x211261dc4d115da) (w 0x1b2261ec83909b6 0x12a2364c8c7124a 0x1441d248c78a7e 0x310604d8124987f)) (q (w 0x148234ec69d09c5 0x20f2621c50513ae 0x592622c83309b6 0x2e8c26b4c47905a) (w 0x202c2a5880e9747 0x2de05b82929893 0xa4a00cc3710031 0x309c38d4c4b813e))))) (q (q (q (q (w 0x9b6123826c984f 0x592626c3b10a65 0x9040b24c4f896e 0xf8e1f1856a98a3) (w 0x314e3aa84651031 0x18c262ac1d51641 0xac17246318be2 0x316626d857898af)) (q (w 0x150262dc1c916b9 0x39c22b4c5d878a 0x30141118bac98bf 0xa4c14a824102fa) (w 0x318e1c68a3698c3 0xba4172830718a1 0xc0c12082de98cb 0xc4c0e3876098cf))) (q (q (w 0x15c3b24c6992d6 0x88c37c4c6b841a 0x1d844778bad18d6 0x25ac6348bed0626) (w 0x82411286f898d7 0x1a5c3264c6d82fa 0x1d940dd85f698df 0x31c64b583130ec2)) (q (w 0x27aa2d2c5a51479 0x27ae206841306ce 0x1e7a51ec2eb05c1 0x9042b54c73883e) (w 0x318437c456b848e 0x38c6334c61851e 0x31c46308c0698cf 0x24d463583130ec2)))) (q (q (q (w 0xba4440876498c3 0x1d8449a876d18a2 0x24d2630cc610626 0x24d64b58c6118da) (w 0x1412630c9b11161 0xb920f4cc4303d2 0x68c61d49ab9356 0x31b62d4877698d7)) (q (w 0x24d2638c1830521 0xea4564493598d2 0x31a60128c369593 0xa4c14a818118a1) (w 0x111454d859498eb 0x21ec44186790db6 0x31de11a82829537 0x23be4778bed189d))) (q (q (w 0x28d263cc30505c5 0xb44f34a7594ea 0xdd44f64c7b8052 0x31fe397816498fb) (w 0x1ec2640c7f502c9 0xcda641c7f702e2 0x2143944c8591a6 0x6cc3de4c87812a)) (q (w 0x1fc2064c898f5a 0x48443887349917 0x2f7e1898bde90e3 0x323606780d50e75) (w 0x321c39080870f65 0x5c40428730990f 0x32464108164991f 0x169a649c37509f9))))))) (q (q (q (q (q (q (w 0x5c441b4be597ca 0x27ac22a4c958f82 0x1bba64bc3c50bba 0x2541424c998626) (w 0x32765e181f89937 0xba2547c313151d 0x3bc0e6850b118e 0x170460648c7946e)) (q (w 0x152450045c1843a 0x1a542bc88d7098a 0x159a500c8650c3a 0x70c5f74c9f848a) (w 0x9b42c08a3497df 0x16060d581f884db 0xcc2650c21d0665 0xa1a651c29f0266))) (q (q (w 0x6dc1684ca58466 0xe642904ca78626 0x63c12d81568733 0xf423e4ca9896a) (w 0x24d2655c1070206 0xc9449a4cad8632 0x17c0d08226995f 0x4cc3b741a180c6)) (q (w 0xa845244cb18e62 0xa7c4e18a989493 0x4b403187069387 0x32d609088829967) (w 0x143427885031011 0x2022278c3750936 0x126c0d584f70a16 0x174455e44f786ea)))) (q (q (q (w 0x235a2e8c8010fde 0x11c0944cb78c46 0x1640944cb98136 0x119c3254cbb8136) (w 0x32fe1578aca997b 0x25e2660c3871001 0x7a44b9497985f2 0x33162c485aa9987)) (q (w 0x1f240e481e916b9 0x331e2c482eb05e6 0x1ca43f78cbb0ecd 0x32fc490812d026e) (w 0x169c320832f0666 0xebc2514cbb901a 0x17cc323845f0886 0xe1c35486ab1002))) (q (q (w 0x7743f785031092 0x19e4295850d09e2 0x1f74377887b12ee 0x484404849b1006) (w 0x191e0268a9289e3 0x4f43b387070e92 0x14aa355c12d026e 0x32d431b4cbf9836)) (q (w 0x1d9c65c87069993 0x4b43948cb9826e 0xcbc1998921055e 0x1d22665c80d1992) (w 0xbac17f8ccd95f2 0x334617987c9199f 0xbcc17f8ccd0f91 0x202466582eb09e2))))) (q (q (q (q (w 0x32e2666c80d09b6 0x1acc2bc4cb9825a 0x169c3558aa68d67 0x239c4854cd38242) (w 0x108432648e791ee 0x21d42a6864c91ef 0x484376886511ee 0xaa434b86910946)) (q (w 0x1e0c40187dd19a6 0x333410e879b101a 0x23dc12f85bc99a7 0x1bb4432857d0af2) (w 0x1f7466983270242 0x203426d87831006 0x23de6668221043e 0x2d722e8c4610ba1))) (q (q (w 0x141462181e903d6 0x28d46244ccd8392 0xc5c3cd4cd38a92 0xc4c3e48ccd19ab) (w 0x14142ce8b2699af 0xc5c656879b0392 0x23dc18987c919ae 0x1d9a47bc49b1012)) (q (w 0x23a43b34cd793be 0x8ac16980c7022a 0x164c09685490a86 0x13f266cc2f31636) (w 0x6ac6494cdb8356 0x324e028820d0746 0x108443a83db1115 0xcd412b82ad197e)))) (q (q (q (w 0x200c3ee86ab1976 0x21942d386410f06 0x25dc40684db0dda 0x125c2be4cbb8dde) (w 0x2e9266fc33519bb 0x1f243b38a5701a2 0x2c1c394809b0456 0xabc15482950522)) (q (w 0x5c43d98cdf0532 0x32ec3cd81f902ce 0x1f7429584f30a22 0x136c24e880b1006) (w 0x1bbc4838977101a 0x1bb443285a70c82 0x1b1a279c8f70242 0x97c2ad8cdf8d2e))) (q (q (w 0xcc42be85790842 0x338e64987ee99c3 0x8743cd87070a4e 0x1bbc35284f30426) (w 0x335a279c12111ee 0xcd4175812d026e 0x166449f4cd7865e 0x248451a824719cb)) (q (w 0x236466b87c899cf 0x1d2406f89fe99d3 0x4dc09e876719d7 0xf1a676c331025a) (w 0x2aca677c2e301da 0x1b5c677859904e2 0x30ac51a824710f2 0x13cc18987c9195a)))))) (q (q (q (q (q (w 0x126c47b849d1016 0xfc455850a84e3 0x18440fc81fd0356 0x32e43d981710b4e) (w 0x4dc394879b0ece 0x2c6c096813f0d56 0x143454544f3901e 0x126c65cc52b11ef)) (q (w 0x33c609088830d62 0x31c3f78a251981 0x6ac27b850b09a6 0x1e6c40784c103f2) (w 0x126c13885a9199a 0x21ec308867919e2 0x13cc3e481210b4e 0x16a4664849b0242))) (q (q (w 0x2c7a279c80904e2 0x174427bc8830db6 0x1e6c6638121097e 0x16a440784f3043a) (w 0x13ce24d880904e2 0xbcc58d849513c5 0x24b22e8c6db0c6e 0x2c7e6498223044a)) (q (w 0x278c5a98329131d 0x2002660c50f08c2 0xfc1d18cc10712 0x2e4c58f879b03fa) (w 0x1fbc38385d10f92 0x1a94674852b0982 0x18dc35886db0c22 0x1f7444185a70dde)))) (q (q (q (w 0x4842b7849b1006 0x9c42d4880f0a1e 0x1306279849d1016 0xcc4233825b1695) (w 0x2c7e28789e30b26 0x2d2a660c4670c99 0x3304375888b07ae 0x1b6c58f82f90d2e)) (q (w 0x2c7e28788830c6e 0x33c612d8cdf0ab1 0x8743cd86ab163d 0x1f74279849d0982) (w 0x4842b787831006 0x130613885a9101e 0x33bc0be81e71259 0x9b42b0829112e6))) (q (q (w 0x2e4c51a824710f2 0x3334404849d1016 0xc5c65687c90f36 0x16a426083131856) (w 0x310a138c49b04e2 0x13ce0e884c18356 0x192a43cc8f70b25 0x2a2c28685930aaa)) (q (w 0x142a58fc6391252 0x6e40fc4cef871a 0x2acc0e683b299e7 0x23a267aca35048e) (w 0x6b406385bd053a 0x154c2978a0f151e 0x23dc2cb4cf785e6 0x96c67b855908ce))))) (q (q (q (q (w 0x15bc44186db10f2 0x202424d87831006 0x127c32486c30d22 0x1926179812104e2) (w 0xa84474c0dd11d1 0x1d9c3a48649101a 0x4dc09e87290f36 0x2c6c096813f0d56)) (q (w 0x310a324ccc919d2 0xb4412481ab02be 0x1f2267bc5430456 0x5a446b46498c92) (w 0x1d9c675870699f3 0x33ae0968137027a 0x33246758ccf0665 0x1e6a324c8090c92))) (q (q (w 0x329a667cccd043a 0x1aac19882510c52 0x87410f86970f36 0x18143c188030242) (w 0x1a443248cc905e6 0x308a314c271093e 0x33f64908cfb8306 0x126c3148ccf0f91)) (q (w 0x18a632488090b12 0x1d22324c52d1849 0x1742474c76711d2 0x33fe3148ccf996a) (w 0xcc412d86971981 0x1b6c35589e30b26 0x1e0c40187dd196a 0x340610e879b0a1e)))) (q (q (q (w 0xbcc664862919fe 0x34041994cff8f92 0x332467f8d0399d6 0x65434e4cff8c52) (w 0x1e0c4018ce90a56 0x338c3834d058a1e 0x3414109821d0f36 0x1ac428786ef0d4a)) (q (w 0x338e2b78cb50242 0x33ec470818318d5 0xbf467185aa98d7 0x9c46648cff05f2) (w 0x5ea314c6290b12 0x338e0fc81fb0016 0x9c4403849b18d5 0x332419a4cff8b52))) (q (q (w 0x16a467f89211993 0x3416314880f0d56 0x2da2683c00f02f1 0xbb40b3869717be) (w 0x18dc10983311846 0x1bb44418a490c3a 0x1aac67f87b31242 0x48413887831006)) (q (w 0x18a440785a9101a 0x23a43944b698f92 0x8742d48cca91d3 0x18a44078b690f36) (w 0x16f427084f09997 0x1a4466582ef05da 0x9c43c18803093e 0x8743e485a9101a)))))))) (q (q (q (q (q (q (q (w 0x18a44078b690f36 0xe8c010806089e3 0x68c0d487ef0e0e 0xfc0b384d11876) (w 0x169c30888cf03f2 0x1e6c10e84f10366 0x201c24d87c916d2 0x203c2d4812104e2)) (q (w 0x15342bb44f18c52 0x7e25b4ccbf0842 0x13642688167123a 0x202c2d3861116d2) (w 0xaa415682eb0fde 0x1b2c66b833319ce 0x1e6c65a86370d62 0x1e0c40187dd1a0a))) (q (q (w 0x48413888070936 0x13c467585a9101a 0x341a48ec629101e 0x16d446b82830bf2) (w 0x33842bc825f0a5e 0x14a4110821d043e 0x1e0c40185a70c46 0x1b2c3d98ceb0242)) (q (w 0x203465a863719da 0x9c44038c6b1242 0x13c438385a90936 0x203c48e821d0f36) (w 0x4fc47444f18c52 0x18a60968137027a 0x23a617782ed1705 0x247610e8333116e)))) (q (q (q (w 0x676268819d1875 0x2e0e26884d91971 0x33ca65cc1ab17c9 0xa4a279c1f909e6) (w 0x3a435b4cbf85b6 0x16141488c5100a6 0x29c43cd88e10306 0x20146158317195a)) (q (w 0x1f2413888070936 0x1e6a665c4f10626 0x126c615831718d6 0x332c2788271100e) (w 0x48466386e684e3 0x13c635585a9101e 0x1a7c02b89b909f5 0x136429586b11746))) (q (q (w 0x27724dcc8e10306 0x27764f1846108ce 0x18e434f8929143e 0x17461798b1b0ba2) (w 0xbe417e84dd1641 0x1a94199852b09f6 0x220c37786370d62 0x71c6034cc78a1e)) (q (w 0x201c2e88cc6980f 0x13c4404850f1372 0x16a4090880f0d56 0x9c43c188030fba) (w 0x114440044f183de 0x201c0908cba88a3 0x1f22278c4f118d6 0x203c0908ccd15fa))))) (q (q (q (q (w 0x17424dcc6ab0b52 0x203c13888030fba 0xa6c62a45d18b52 0x33a419984fb053a) (w 0x220c37786370d4a 0x143c13887831006 0x18e449489dc9977 0x174465d49dd8666)) (q (w 0x203c35589b91012 0x1ecc0f785a90242 0x1aac0908a488ba3 0x13c43d985d1101a) (w 0x174629a880a89e3 0x162c1488b070456 0x33a419981670532 0x241c35d863703f2))) (q (q (w 0x9c43778a431106 0x18a40908afd0f92 0x143428281ab04ee 0x108c44549b98f36) (w 0x189465e864b0562 0xbe417e85ed02ae 0x14ac6748333032a 0x1bbc44189770c6e)) (q (w 0x15bc3c188030fba 0x26e4158c6290242 0x2894400462584ee 0x134c1ba80c701ce) (w 0x55a4dcc5890a16 0x18e44948557163e 0x2c7e31e897711b6 0x1f2465dc02b09a5)))) (q (q (q (w 0x142c62181d1163e 0x2e0c0b381f90356 0x18f44bb8c0d100e 0x1e6c3c188030fba) (w 0x32ca58fc80d0b12 0x2e0c0b381fd007e 0x2e0e4068c0d100e 0x16242c98cd91891)) (q (w 0x312619782af0e52 0x141462181ed1705 0xc744bb81ab03d2 0x220c62486e50dc6) (w 0x21b440682770b12 0xa6419988f70c4e 0x276c473431d865e 0x202c29a88830456))) (q (q (w 0xc743e48cd319ea 0xcbc14c82af0e52 0x21b435c88f7163e 0x20342c4879b04e2) (w 0x15c42c9431d8c4a 0xcbc545850d0a56 0xc7431b86b10db6 0x13c46688625101a)) (q (w 0x31c59c87ee863b 0x33dc405823505a6 0x1d9c3a488790a92 0x4dc09e87c90e0e) (w 0x1b6c2e2833319d6 0x162444185a70c6e 0x310a312c1210f66 0x13440ac81670b02)))))) (q (q (q (q (q (w 0xc40814581961e 0x162c5c985d08d73 0x1364272852b125a 0x9e40e188070b02) (w 0x1aec27989b902e2 0x169c521861112a2 0x4843d9858904e2 0x20243e48cb50d62)) (q (w 0xa742da85ff0f36 0x200c65a863719d2 0xbf417c87b30f06 0x189417f874905e6) (w 0x202418e85ab1012 0x16aa18ec58909e2 0xc7428785890562 0xf5c44544f384ee))) (q (q (w 0x55c65e864b0dd6 0x340c14e829b05fa 0x1f2431b8ceb19d2 0x1f746678cb50242) (w 0x160628787831006 0xc7627987b3063a 0xd3a279c03f135d 0x29dc3f745d195da)) (q (w 0x17e467146259012 0xf6c43a46e38b6a 0x10842fc888b19c6 0x169c32685b50c22) (w 0xccc0d9891d05de 0x21e645b82ad0552 0xea421e837508a1 0x222c29984f908ba)))) (q (q (q (w 0x15c429186a50d76 0x2da43778a430aea 0x21e43e48ce71016 0x9c43c188030fba) (w 0xab415483330242 0x16a44068629116e 0x10f636586b10c6e 0x1146467803f1525)) (q (w 0x1d9c3a485a70c22 0x4b409b813d0f92 0x10f4150833519ae 0x20343128cb50c6e) (w 0xc7440785a90242 0xe8a18ec4f10f36 0x1c1c02889590a02 0xe940288706887b))) (q (q (w 0x1fbc561870689e3 0x10f43f745339002 0xccc175893e887b 0xd6c4ad4625848e) (w 0x2482278c7ef09e2 0x2d5438346258c4a 0xac2314c8090fde 0x16a4407850f0b02)) (q (w 0x1d9c22887488563 0x1aac09b813d0f36 0x13c43cd4451825a 0xcd4524892110f2) (w 0x1f242d3861108a2 0x18dc3c188030fba 0x13bc2538cb50d96 0x18a4158880d063a))))) (q (q (q (q (w 0x189466b44518242 0x18dc158845119d6 0x18a427784ab196a 0x118429942b1863a) (w 0x203c09082f309ee 0xac410e879b0b52 0x1443f7431d9012 0x1f240e4820d08a3)) (q (w 0x1e6c109831d09e3 0x20241588707043a 0x13de0268126863b 0x4b406381150ece) (w 0x29b40bb84c4822b 0xc742d5417789b6 0x1606026890a8a67 0x3c2da85f902f1))) (q (q (w 0x188c1988bdf05da 0x8d42d38a5f0c82 0x18a62948ce08c4b 0x169c376864110ca) (w 0x24843128589101a 0x12fc18e8c6b0f66 0x14cc090879b0d56 0xac410f821d0442)) (q (w 0x832299c8030f06 0x239e4d888798396 0x13140b38451041d 0x84c13886ef1126) (w 0x8743cd81210e0e 0xc7440684db0562 0x14ce2998451900e 0x200c312843d0f65)))) (q (q (q (w 0x1aac110821f0f06 0x12fc158821d0f36 0x84c67e84a51016 0x1144158821d0f36) (w 0x202418e81210a66 0x8743cd821309e2 0xc7640482b10e0e 0x2bb426b805106c1)) (q (w 0xbcc62a4361841e 0x1a9468084fb05f2 0x143c65a86ef0c6e 0x200c2d48121101e) (w 0x88410e82710f06 0x331421ec31d0562 0x17f4327835488a3 0x29b40bb84c50026))) (q (q (w 0x9c409086ef1126 0x201c26d82770442 0xac410e879b18d6 0x164a0bbc43d101a) (w 0x24a42cb85571546 0x13c6179850f1486 0x2a9a299c0510b01 0x13ec31586a7022a)) (q (w 0x13c4299820d0356 0x200c3ee850f05e6 0x87c10982710f06 0x1c1c10e879b0442) (w 0x5dc490880d0562 0x13ea08ac31d087a 0x235c67082c70a4a 0x1a9443286250662))))))) (q (q (q (q (q (q (w 0x1bb435586410c46 0x45409085a70dde 0x200c403836102ce 0x87c10982710f06) (w 0x1c1c10e879b0442 0x24843d9880d0562 0x45618e843d02ee 0x15e4176854d18dd)) (q (w 0x1904432833119c2 0x4842d386ed0d56 0x1f7408a84db08a2 0x8743cd87831006) (w 0x5dc490880d0562 0x149c27d4115887a 0x33b41758b5d0356 0x169c37786410d4a))) (q (q (w 0x5dc490831d04e2 0x1c1c08a87c9087a 0x8743cd81210426 0x200c31441158562) (w 0x14b421e880d0f06 0x1aac27781150956 0x1904158821d0f36 0x48437688650b4e)) (q (w 0x84c67e831d08a2 0x10f4158821d0f36 0xc742778115094e 0x5de35284fa822b) (w 0x231a158c0570419 0xe244dd431d871a 0x91c0748b6086c3 0x30ac65683130f92)))) (q (q (q (w 0x10f608a83170f36 0x30ac656818313ed 0x114608a83170f36 0x10f422884a91985) (w 0x32b418987c90392 0x10f608a83170f36 0x287c1ba89ed0fdd 0x9c44f186db0d3e)) (q (w 0x202418b879b195a 0x114608a8589087a 0x91c278c1c705d1 0x39c18b879b1856) (w 0xc4c3e484611002 0x14ce2358749022a 0x202c29c822b09e1 0x287c35185330d7a))) (q (q (w 0x304422b83a906ea 0x11ac400874901ce 0x9c4228845d08c2 0xc5c3cd83130f92) (w 0x162421e8809022a 0x1f240e38bea84e3 0xc5c3cd8cad0626 0x71c3cd443d822a)) (q (w 0x45418987c9062e 0x14ce029821088a3 0xc24593455782fa 0x10f4228855718a2) (w 0x30ac18b8cad0f36 0x45418987c9100a 0x1d2406f8b66887b 0xc4c3e48cad05fe))))) (q (q (q (q (w 0x203c13882eb022a 0x45608a8cd5087a 0x3262138c17f182d 0x2aa221ec50f02ee) (w 0x141a228c48b026e 0x31c4a6448b86fa 0x16060a088ea8aaf 0x26ba312cc7d1449)) (q (w 0x1b5c1e3462980b2 0x59c10345478a8e 0x1a8e04885ac8c57 0x1112105c1ab0415) (w 0x118c54f43bb8776 0x15761e9855c8d4f 0x2732355c5f90b69 0x18dc31386d78626))) (q (q (w 0x214e1c388528f67 0x16d4463c0d10b59 0x1a8e04586a291d7 0x6b40b781691315) (w 0xc4c0d989d291ef 0x247631b832e9217 0x157629a855d0a71 0x16f42f986c7093e)) (q (w 0x1042dc49218b6a 0x27360d681f89373 0x7640ee84e30a55 0x12942b285d089c7) (w 0x274e64387668ba3 0x109a4edc4a51745 0x13f2213c3410ce2 0xc4c0d9850f13ba)))) (q (q (q (w 0x87447886370d3e 0x6cc168467185e6 0x1a5c1188ca68d3f 0x127429c49dd8c0a) (w 0x2a7e15685169527 0x159a537c1a714dd 0x2a8e25285678486 0x156a2e8c5190ba1)) (q (w 0x2b0e2bc857d07ae 0x2c7e13182690521 0x2de25b4c21d15f9 0x5f46124b839372) (w 0x233c4ce82d497d7 0xa843a0499d8366 0x8fe347823e982f 0x1a3e42284611035))) (q (q (w 0xc42615c1c715ed 0x312617182e903c6 0x315600f802500c1 0xef406d85db0cc5) (w 0xcf41ff40db80e6 0x83c19b43bd8672 0x84c01f816703ea 0x544038823e8bb7)) (q (w 0x254518865c847f 0x18c631883008cc7 0x42a518c0571395 0x11842ca4c7d803e) (w 0x329e17f87468b2b 0x16d2060c0150181 0x11ac3ff4cb38536 0xf7606683dc9987)))))) (q (q (q (q (q (w 0x2dd2662c4e509a9 0xfac2b54cc78082 0x6ec111820c9997 0x267c52d87208377) (w 0x321c044871a94b7 0x263c3f84ccf87e6 0x334e18b871e99a3 0x3356112817d041d)) (q (w 0x122a66bc21d0dcd 0xfd4222448b8a32 0x5c448f43f58cf2 0xf3c0208644923f) (w 0x17ac2228b97076e 0x290c2d3888b12a2 0x123a5cbc0cd08c6 0xbec2de448f86a2))) (q (q (w 0x21ec1fa8aa499b3 0x118c1ee43f59116 0x19b421f83fa87bb 0x10fe43d888b154a) (w 0x1bfa670c9711051 0x141a671c7150542 0x11843844ce7871a 0x304c3bb4ce98e2e)) (q (w 0x33ae22e810a9827 0x25e2676c4690c99 0x3541fa4cf5855a 0x33de1158a8e87eb) (w 0x33f63f880cf0e8d 0xc7a612c1811849 0x2bf436f85c303e6 0x33fe06a82f310f6)))) (q (q (q (w 0x15de25a84b10aed 0x59c680c2990529 0xb52681c1fd066a 0x18fc31688f103e6) (w 0x1d7c1508aa891e3 0x124c2224aa98eea 0x200404a87b49a0b 0x342e06986449a13)) (q (w 0x14aa486c90d1935 0x117c3264d0d92ee 0x34462d487c29a1f 0x4dc18c890d0669) (w 0x1a3634688b6921b 0x17a01dc03b0211 0x17a689c0310096 0x2e5c4054d15802a))) (q (q (w 0x200c3c188010e92 0x314463c47838fba 0x68c033480182ca 0x345e012805e98f3) (w 0x1f0a68cc9791981 0x3543d64d1b931e 0xee186803a9a3b 0xe6a186c21300cd)) (q (w 0x66c14a4d1f8056 0x268e4d1883c9a43 0x262594c2b71651 0x90c62540998ba6) (w 0x87452442b38566 0x33fe18c8cfe8ba7 0x2fc05d836f1589 0xdbe68f81088177))))) (q (q (q (q (w 0x216a68fc235151d 0x4f437b485b827a 0x261e4c388d69a47 0x3496150841b0af9) (w 0x349e18383031759 0x3202694c50f0ff1 0x1d5a695c7470606 0x27643d84c17982e)) (q (w 0x2e041508c469a5b 0x2fe03c80be9703 0x14e2697c13d0e8d 0x962698c2350762) (w 0x1f7c4474d33827a 0x28fa69ac8110f0a 0x66c0c34d37802e 0x20fc23088169a73))) (q (q (w 0x348669080c29a77 0x30a69ec0d70b71 0x117422c4d3f8336 0x35061d583fa88b3) (w 0x59253dc1b314f5 0x5c46194d4383c2 0x1f4462c87d69a8b 0x1f5c0d9883c9a8f)) (q (w 0x352e09886f69a93 0x1dda6a6c1851875 0x312a6a7c7d9063e 0x1be203ec09f00fa) (w 0x4c45094d4b9a96 0x2bd604a8af49aa3 0x354e09b813f0e35 0x10fe20e8087087d)))) (q (q (q (w 0x355639384250ff9 0x1f5a6abc81302c9 0x1c340b24d59884a 0x2dac0f28ad28e1b) (w 0x1ce421288449ab7 0x35666ac87229abb 0x203a661ccc30e8d 0x12626afc739083a)) (q (w 0x34a43ff4d619aaa 0x1c9c09d87469ac7 0x1ffc69485968277 0x359e1ed86149acb) (w 0x115c22d853f1559 0x35a61c8802e955b 0x20726a7cd4f1039 0x23e26b5c7d901aa))) (q (q (w 0x114a6a8cd591aa2 0x6cc41f445381ca 0x29745804d6d8fb2 0xd7c5f18ae51142) (w 0x56c61248a1897e 0x2b960e6850a94bb 0x1d1a4c4c8831311 0x1d1a612c7f107ba)) (q (w 0x20526b7c7f108c6 0x26226b8c75107ba 0x29943e54d7389b6 0x225c3658d6694cb) (w 0x359e26d88831116 0x1e7a202c405140d 0x143c3754d758cda 0x6040d184d09aef)))))))))) (q (q (q (q (q (w 0x35ee3a781649af3 0x17a260fcc1f1011 0x10743e445e981ba 0x109437a4d7d8e46) (w 0x360606e81249aff 0x2d226c1c0550e09 0x11c5dc4d8580aa 0x22ae02388aa9b0f)) (q (w 0x4a209dc13b1115 0x626c4c0470142 0x7b41cc40198352 0x2de05080b683db) (w 0x333a1ccc14d1951 0xc4c1694ca984ee 0xb5618982d485a7 0xb3a16bc31305ad))) (q (q (w 0xc4c16842cf8626 0x233e18988ce85a3 0x3da353c4870d4d 0x90453a40f78286) (w 0x328e18a8ca294eb 0x1a724cec3131339 0x53c590469d8962 0x23de0a888f69643)) (q (w 0x198a2e8c4bd0ba1 0xc8448f46638646 0x174e19085d2923f 0x270a52bc31314ad) (w 0xc5452449c38642 0x5560aa84e29493 0xf72271c1511315 0xc4c36f43dd890e)))) (q (q (q (w 0x19a624386688dbf 0x23c212cc31304b1 0x24d455448f18626 0x2aa62468d409317) (w 0x2e5a30ac5770c29 0x12942a04487890e 0x326e1918c9a972f 0x22da63bc31318ed)) (q (w 0xc8c54248b7862e 0x1a7e189869e950b 0x1afa53dc31314f5 0xc5c2e0448d891a) (w 0x114618c84508b83 0xf621eec13107b9 0x4c424343d9827a 0x121e01389a48263))) (q (q (w 0x12320f2c1e502c9 0x33c3ac448d893a 0x333e6ba887a8d7f 0x310a1dec3bd0fb9) (w 0x11843344c4383d6 0x35d60c18c3a9a83 0x8ea3e4c41b0f91 0x15c5a4423b800a)) (q (w 0x203e20d880e9b17 0x4e2628013168d 0x30225f5c15b17d5 0x32c1694c099576) (w 0x2ba6574834e9b1b 0x5ea55fc415157d 0x17b430985fb0002 0x302c40d400182a2))))) (q (q (q (q (w 0x24d444b45fb902a 0x1dc26c7c7750ede 0x106c623426f84de 0x1f243eb4d91925a) (w 0x364e0be8c228f93 0x7e26cac3170df9 0x14c5d74d97843a 0x1c8a6cccd53025a)) (q (w 0x29d45594d9b827e 0x29d61238a3b094e 0x27a612389e91405 0x35ca6cec0471b05) (w 0x367e40a872b055e 0x4b404d80530251 0x1e2c3f38aba9b43 0x28b60268a2c9b47))) (q (q (w 0x1fc04f83fd0229 0x26c5168bf69b4b 0x369e07286dc97ef 0x1e726d4ca2d0e09) (w 0x31cc1fd80e91542 0x30a43cd8bab00fe 0x1e642d2804f08ba 0x1b2c36986650d0e)) (q (w 0x4fc1578d950afa 0x136c3d3896b19a6 0x2a322d2c3170f46 0x169437e896b028a) (w 0x251461445a5862e 0x25ac18b85a512f6 0x151c2d084568b4b 0xba4253802d146a)))) (q (q (w 0x3a42d0ca3b05c6 0x25ac2d28247016e 0xc2440045a58b56 0x118c33446d385ca) (w 0x3a40298ba88dfb 0x24d44b5c1c71292 0x2f222d2c5a50632 0x27b41a8869302ce)) (w 0x1c0402687c71722 0x24d418987d10e46 0x24d44698bf70632 0x349c5a50632)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(2,1805979736741134342),(8,103375185313605698009620562),(9,886396504000121950215061798983),(12,15637610633),(29,76472675437228434505547921),(62,534855084556336815274632355976),(76,118477903405421912725274630),(91,968374537145278527),(93,5132014197181727406853657904464020),(95,65289853400915678606860438),(96,65288783422201560281809041),(109,34457706651298201522634779),(122,3166841946426044110890936057734487742502641690),(123,10671595665),(128,14832607381),(138,1753174),(144,95),(152,2332724719933296820508474810294301),(157,62265435778903226459029566),(170,13578425000093626638381),(171,14905419600110310195234),(187,1914089222441812010),(188,10847144907794660253702),(189,10847144912192706764806),(206,9150625516330419536014),(208,6420241644757493858444),(218,19949416053143706691321862),(219,1342130966160048171),(220,1342130966965354539),(221,842269349196734606),(237,12215115830),(239,8356662278288005361756119012466717),(242,1067478468093370536),(244,1135036313881682090),(246,16913375373),(257,100067437764751),(261,792729752825872427),(285,163425616602537183590800834566),(286,11289920813158069854226),(287,34456821090472030252523526),(300,423370803787333661),(310,9298253512116429856951),(311,747786512751789650465547075598),(312,1121523315976298665),(324,968374536675516570),(344,113811266068650),(345,1094492919233421465),(352,74962330022141614280081558),(353,136351858475181),(359,11584825526706189451290),(360,1414163272303001642),(361,1414163272303001626),(362,1414163272302936090),(363,1414162721943142426),(378,11585118260682304167978),(390,720655664368648241),(397,1049465171377512590),(398,129208053096635),(399,10551947470165694996494),(411,95663820357678),(416,216060746432578),(426,179226167271430),(427,179227241013254),(432,14698537135),(434,126458401571015),(438,1094503917571219657),(439,71334740847996841953042572),(443,22146662475),(444,22146793547),(460,1819518574713471015),(464,113813011087375),(469,3689758690142327160838),(473,134702725243050),(476,12470404365078758055954),(477,57491423260008848801965768522487513106),(478,1540348726613663766),(492,4612109405175033561117),(494,3357703772269288071190),(495,119861331804371),(497,1135041812513841332),(500,1094503917571219669),(504,73752592536779443454320793),(506,232760536037201896823593369631),(512,977399330801049742),(514,119310837670039),(517,972895731106103367),(531,36271464338121268625162264),(534,1121521666105204940),(539,136354006221005),(540,138553096110173),(542,4612167957469895024682),(543,28413114460212455333421081),(549,9298217483321558515866),(550,133055739748507),(552,4026990623),(553,990912328639266973),(556,986403780672307293),(575,995415378108162204),(576,138553297944732),(577,1094495120471548054),(579,8929210537654111912079),(580,1540278906819895321),(581,1139539912234213546),(582,284758551601751309691830812694),(583,12618469225971206258775),(584,8296213655892576266989453028089870),(591,194620672491619),(592,194621209362531),(593,194621209395299),(595,15705358563),(596,16242229475),(597,16242262243),(608,1135036313881641003),(615,1040455772025569454),(617,9298217483319410770074),(623,13208413748962376736809),(625,247607957310063223078939590662),(627,134706416558269),(629,75264635318065311360942248),(630,136355079848104),(632,102816284008602),(633,129207314800655),(635,788217906391629969),(644,1058470170803388525),(651,307042076882518938999410982946),(654,138554371817644),(655,130307833036971),(656,138554371571884),(665,96218677297311),(670,136355885244595),(675,1094498968896454834),(683,932341340804661275),(684,13724918087124272185396),(685,13724936101522781667380),(686,921139219441970303187357696050),(691,1139544311555612853),(692,7505387856700126030729720984199195),(693,9298262511619103187123),(694,1135043461982617780),(699,206716307021912),(704,6457076584461093773398),(714,1711436585662898236),(720,626471110608410154864590864538),(722,74961887160654658978693183),(723,28991799358),(726,1751936541212688390),(727,14698537102),(728,1769950939722170374),(729,1787965338231652358),(730,14315123789751604543522),(731,2312442300355490579888528234397714),(732,1823994135250616326),(733,1842008533760098310),(734,15089887040847405711394),(735,986391685037899935),(736,4464598511226074816544),(737,3514655),(738,3547451),(739,27716730939),(740,3186959),(743,3318031),(744,76473598089726430331855014),(745,544987235649708064),(746,3449113),(747,3547417),(749,423372453121941519),(750,120410617782426),(751,3514653),(752,3383583),(755,232747236229651964539936358414),(756,113810192195741),(757,3547423),(758,14499591230488700059682),(759,14647165183078376472610),(760,14794739135668052885538),(761,3187043),(762,3187015),(763,113811198918822),(764,3186983),(765,111230326025554212321706032),(767,3186987),(768,262473513392659557448776220706),(770,3350827),(771,11843088944889862635558),(772,2973999),(774,20334755902),(776,3547439),(777,282280554095039643588122443794),(778,930968390707639553604299948098),(780,3383607),(782,3449143),(785,3547447),(786,104579721136929293720051738),(787,3383611),(788,1058466322848276639),(789,792729753094307879),(791,13208332681418425950255),(792,2515266397298923014271456770277404),(794,136355885326525),(800,3547457),(801,3219787),(802,3689727153396775010310),(803,788217906391654545),(804,6863017558368784269427),(805,222657816199234),(806,224307083640898),(807,3318087),(809,3318091),(810,3763455582896457400326),(811,3187019),(812,3318109),(813,12212194965348715659298),(814,10551929453568162258970),(816,3187027),(817,26296202859679909463449626),(818,3383639),(819,27506309415048039130251290),(820,34760011924706101771370518),(822,3514711),(824,37782879916585186134188064),(825,3383643),(826,2842911),(828,3514715),(829,37480390175752495332605980),(830,133056746512539),(831,396364600662482975),(833,37783211930971210739318816),(834,28413151358217949630693398),(835,3514721),(836,11806195462790361382941),(838,423372453591769120),(839,1135043460169924701),(841,74961887142606173796761663),(842,3449191),(843,1842027226665984034),(846,36271648864090106494255138),(847,11585037196439035723823),(848,7637677213477405655183),(849,14351864157160289329175),(850,3481963),(851,1558295504352665629),(853,10884029392041627942946),(855,101167351906343),(857,4464634542775094149168),(858,11142603614676092059695),(859,842269349196808334),(860,6936696433977169445009),(861,3416435),(862,3449203),(863,9297861642867312123931),(864,118207567044679),(868,9335147001365508194458),(870,13872514559911175979064),(871,102816753819802),(872,133605831188693),(873,76472970648196653897810074),(875,11585073225236054728730),(876,87971601694747),(878,8412701696994047139994),(879,423371354281426970),(880,1040450275608436886),(881,3367551376800435427685103380448792050972033058),(883,423372453860212768),(884,968361341596418201),(885,4612208495364099768382),(886,28186492990),(887,28454928446),(888,846779546229530781),(889,4464575984981600755744),(894,34759975017706602023329814),(902,98967590600848),(942,1139531115805270173),(956,86441553801713007995387935),(961,40213568967672789608975541782263889951),(975,12618090910408166268950),(976,14430101705),(985,11843327642267988451354),(996,1117010367815032890),(1024,76472970648196654032027802),(1031,1135024762164027481),(1059,1094495120471548102),(1060,1639378441399517228),(1061,11678122033),(1062,196819561537603),(1063,196819561537571),(1064,2629919),(1065,129207784661199),(1066,15839617231),(1067,1117019161626460249),(1068,1035911485299957849),(1069,563001634628960285),(1070,10551947470165694996502),(1071,86447346669393529881427990),(1072,113813010899089),(1073,28411823012470417455759374),(1074,3449209),(1075,9335146994218279608473),(1076,1094503917638443206),(1077,1026940026482163865),(1078,3383599),(1079,12215238719),(1080,73145620441881706022551584),(1081,36574286111356581564579872),(1082,1693419988130259032),(1083,8486484160886587252763),(1084,129204428857486),(1085,28723363902),(1086,28413114347620815381717014),(1087,3468267126628559273998),(1088,1695899),(1089,27716730942),(1090,13872496536163193389109),(1091,3088695),(1092,13893189647),(1093,423388948413792288),(1094,1135040160829743221),(1095,30226244840636278234218530),(1096,4464634535077439062072),(1097,3481959),(1098,34760565381074805980643366),(1099,4464634540025644253246),(1100,1058466873409683663),(1101,8412683683694915084441),(1102,100615380738099),(1103,127008023109834),(1104,9150675058678522634447),(1105,1094495670428688586),(1106,1695942),(1107,15503909071),(1108,71335036063469212674883724),(1109,111611168940177),(1110,10551929453568162258958),(1111,129206509478030),(1112,1058448728514674830),(1113,91277699689437103546294314),(1114,1094478076094898346),(1115,175925618925600),(1116,113813010628679),(1117,13892698183),(1118,113812742332561),(1119,13892116495),(1120,101167351095319),(1121,108205613165563492789141574),(1122,833262699832221838),(1123,117570471193471488694116358),(1124,12618090908207934595091),(1125,1040440377856114857),(1126,8929205975224974860378),(1127,11142315338119512449038),(1128,2170465435547780508135207559380998),(1129,12483674175),(1130,968374535870169230),(1131,1396182408629731366),(1132,1441220604195176496),(1133,1657391190573965353),(1134,102266998014131),(1135,2629947),(1136,1044962122311065775),(1137,1139513522008596634),(1138,968361891486441614),(1139,129207784308911),(1140,123617129618055172626784290),(1141,16616688732437931716369072554770653190),(1142,932341340871843994),(1143,8375664084311025746090),(1144,129357276573792385525563407),(1145,4464535454784380436505),(1146,3121473),(1147,247607957310063223079140941863),(1148,1116978479696125980),(1149,2842939),(1150,3416379),(1151,2580767),(1152,986376289995956366),(1153,1139531116141191322),(1154,1630427866859126826),(1155,3481903),(1156,11843088944889862602766),(1157,3948026603128125538351),(1158,3209985700644386029599),(1159,1040450824424702118),(1160,2810167),(1161,10588710352276196474902),(1162,3449175),(1163,2810143),(1164,3088727),(1165,2547999),(1166,1855517135364096048),(1167,3800452647788931833870),(1168,4125806661722910743014263376384913609589063714),(1169,1040432131183337622),(1170,1139536064883155144),(1171,1117010367546597430),(1172,3416445),(1173,932341891634380959),(1174,963869287847886934),(1175,213311967363138),(1176,1135006073687965820),(1177,120960977592474),(1178,10603716638),(1179,96218006151322),(1180,133606032556210),(1181,16309330098),(1182,8080642292014457741454),(1183,12617998514),(1184,28413151358204204259082272),(1185,113260369141806),(1186,10671480878),(1187,96217939001494),(1188,102816082550934),(1189,1062978718233223343),(1190,932341340804694166),(1191,1094504467595583658),(1192,3416411),(1193,127008023109774),(1194,118211393167502),(1195,4464535452585357148192),(1196,1040432130981970062),(1197,963884133134033071),(1198,8929260079443331440723),(1199,138548934582331),(1200,1035930179346415677),(1201,1089973374874959933),(1202,102816082608270),(1203,409875948562153501),(1204,1135035759427665981),(1205,102816619552927),(1206,1612355193964904486),(1207,8633787858466026315806),(1208,16309330130),(1209,102816149790879),(1210,113812004274351),(1211,3481969),(1212,15089999657227509891106),(1214,909811796654784555),(1215,120410080493651),(1216,792727553399988360),(1217,8486484158686758821927),(1218,103366643761203),(1219,93698687838145130294239270),(1220,4464580491881910616120),(1221,74960116142570261306408990),(1222,247607957051759260403119570950),(1223,562999987106463776),(1224,102264178425886),(1225,9298275992726473170974),(1226,91277847263391892178780174),(1227,1855517135364030496),(1228,1117021357562339383),(1229,2213825487468602064910),(1230,32340979549718945017839630),(1231,136349642858551),(1232,18740564079054366466899994),(1233,9150639005139001606187),(1234,8929210537655118815386),(1235,8929210537655454359706),(1236,34760011924705551143452694),(1237,1058470169864003754),(1238,15772434587),(1239,129207314800782),(1240,15772434575),(1241,13651113095330943262770),(1242,11806461176817576706080),(1243,1121523865061097589),(1244,122406174417886809864421391),(1245,13893189807),(1246,13651108582383788974135),(1247,9335079442422691348680),(1248,118211393175753),(1249,2029367053930090143766),(1250,133055739773139),(1251,102815746965565),(1252,103916332564659),(1253,96218677321870),(1254,91276187042908412123127846),(1255,3416427),(1256,13355960682153647882282),(1257,7896026205551489368087),(1258,1026924631440031901),(1259,129207784546474),(1260,136353266737207),(1261,8966176092743230144678),(1262,556754126814229462107722296951594960650274),(1263,103366643679391),(1264,1058466323049865370),(1265,1711436585058926652),(1266,972895730905194646),(1267,1094495120404332698),(1268,8966153550553756844182),(1269,8412710711340798935190),(1270,113813010899103),(1271,118211594494102),(1272,3023159),(1273,113810192195726),(1274,1693488158186733624),(1275,129204361674911),(1276,126456253759655),(1277,1035928531555958934),(1278,13892698187),(1279,87971601793169),(1280,1042418959786412277014991396902),(1281,1094477526070509718),(1282,1094477526070542490),(1283,119311374598343),(1284,127008023109791),(1285,1094498968963555482),(1286,129207314800838),(1287,563001634427650090),(1288,133056142303399),(1289,86441664356061815668711446),(1290,37783396492988639521259576),(1291,3468402267056396288026),(1292,562999986703908926),(1293,14765744338),(1294,11806479191216153165853),(1295,1630371791766306890),(1296,1117012564556595289),(1297,1040449725517127830),(1298,1558314196654440474),(1299,477422794469163014),(1300,1139539913509396685),(1301,1139539913509298381),(1302,788217356233130129),(1303,932332544308986001),(1304,113811198918825),(1305,113812742193227),(1306,1099011914909311159),(1307,120410617757883),(1308,7453250304037310570638),(1309,1094503914618151066),(1310,102816283967549),(1311,720662261774008456),(1312,126455716888743),(1313,27918057534),(1314,4612109405175033364509),(1315,6973711528656282279982),(1316,544987235649716256),(1317,1855551773738893372),(1318,113810125045910),(1319,37782916774042337578188832),(1320,18740527136023323940724762),(1321,2435177402005425610758),(1322,87421510402081),(1323,423370803921633306),(1324,8966104026902922125513),(1325,136351656902713),(1326,8929264565456276480169),(1327,3468267139824309649430),(1328,423388948413792281),(1329,8486475169637500305608),(1330,981886983817895994),(1331,986391134678106271),(1332,824246703410585742),(1333,134702725243058),(1334,1612355193965133894),(1335,1040455771153162409),(1336,1121523315976364201),(1337,1121529913046130869),(1338,76171477315283363783172250),(1339,15772434639),(1340,1058472916629209118),(1341,94904624852840169098043423),(1342,128108541313191),(1343,12765561280205473407007),(1344,1058466873409683661),(1345,9298276039463033012434),(1346,11437373169657520209951),(1347,1612413472376422503),(1348,133606502392039),(1349,15839617250),(1351,423371354281492506),(1352,118209178165311),(1353,13651108587333000773682),(1354,932333094467453073),(1355,1040450275608510671),(1356,1441182120482701337),(1357,4929066278123741773621262914387994),(1358,2170465440988463259283246245281826),(1359,2515318405289453939229558491676706),(1360,120960977158227),(1361,9335147005214604058805),(1362,3468267126628559306774),(1363,1950092727538876448),(1364,846781213374394259773753311238),(1365,114852565067372739238002739),(1366,76171292811807783361339546),(1367,9298253517067185127626),(1368,1135036313881903306),(1369,9298276039463032750258),(1370,120960977617099),(1371,3468267141473644052509),(1372,14698537119),(1373,37782953631503886464647202),(1374,9298217483321558556876),(1375,118207567044691),(1376,8486321992267675230262),(1377,931043344219167655751412285492),(1378,1139536064882999453),(1379,1666456664415027250),(1380,120406858768467),(1381,1441185969646010393),(1382,1711436585663029340),(1383,599232500292505206097327014088),(1384,963865983741968409),(1385,1094504467595583690),(1386,3506207),(1387,1139544311555875029),(1388,972895730301067417),(1389,122105972343534686665277474),(1390,129207382007995),(1391,129207382007965),(1392,1378133375638200343),(1393,27808540869951695685419030),(1394,129207784521915),(1395,96768768688283),(1396,69823878770938177635631308),(1397,1094495120404332701),(1398,127008761258150),(1399,1135043461982617789),(1400,8929066404873313271962),(1401,1089973926376063130),(1402,93698355346359405259448351),(1403,103366643761309),(1404,129205234262173),(1405,123615100291544634567647238),(1406,563001634427633696),(1407,114852565094394337404878905),(1408,8929264583050610270409),(1409,133603280773303),(1410,118761684885527),(1411,1094477526137757862),(1412,13761721467540317995042),(1413,1026942225773822109),(1414,13651113095329265180691),(1415,8560329705972183711912),(1416,1089973376687325334),(1417,1441184319908610073),(1418,1121521666105114777),(1419,8929215044004330766538),(1420,11806479191216354689056),(1421,1441220604195110944),(1422,76473487157030168680571050),(1423,103916131229862),(1424,30225285546890752019488808),(1425,4280162592940142247998),(1426,7018248577946078808968689353449498),(1427,103366643761311),(1428,65288746528717261354746001),(1429,11621872155385632800794),(1430,129758144053347),(1431,130306826453197),(1432,1094478076094898330),(1433,1121529911972421813),(1434,282280554205729115229634494482),(1435,9003105606939157643476),(1436,932332544577454225),(1437,1139513521471725722),(1438,1044962122311327951),(1439,1040451924875927757),(1440,113813011087505),(1441,58280827846731),(1442,1612398075321311330),(1443,450407247374770182),(1444,15772278926),(1445,4427745561524495204404),(1446,13893156879),(1447,1026942225639629000),(1448,262473513614047507931055063074),(1449,7707625170669437038700102800842818),(1450,15772278929),(1451,1121529913046376658),(1452,995347200601473056),(1453,11806479223652149010464),(1454,846779546095444138),(1455,6973711533054328791094),(1456,1058448728716075162),(1457,114859759342597480827494432),(1458,129758144315567),(1459,103366643802266),(1460,563001634427625504),(1461,1094503917571096746),(1462,139100435710006),(1463,7896026206101379940494),(1464,129205167079578),(1465,14315123789751940145186),(1466,122407096840658888262115334),(1467,2029358041783033077782),(1468,14905419600110645796898),(1469,1058459725644292241),(1470,851283146058317978),(1471,102816485294234),(1472,9150404814659709632569),(1473,2028404384168196360188290884845583),(1474,1139531114798727325),(1475,932345188020830254),(1476,1058449279075868826),(1477,1035927981598785678),(1478,124807925784691),(1479,1044962122311000233),(1480,113812742463647),(1481,1121529913046163637),(1482,1040428282691272873),(1483,1099011915513651410),(1484,8523422699330979070151),(1485,96218677100583),(1486,9335079442422691332250),(1487,846779546095444141),(1488,1135011021960126620),(1489,1040455773099507878),(1490,255045873673483133110347685906),(1491,6899906535768877908119),(1494,810742502202261534),(1495,102815075917966),(1496,1094498968359354550),(1497,120407194779790),(1498,1035927981598662798),(1499,96218408771726),(1500,120407261962382),(1501,8523422700980582056135),(1502,968374536943952026),(1503,1035946125889749142),(1504,1094498968963571893),(1505,2028404386888390116774549011972102),(1506,8966135553749580988598),(1507,1089973926376104090),(1509,1040432681274695830),(1510,1040455773166624934),(1511,118211393011887),(1512,8523413693780991590574),(1513,1612398074918617126),(1514,1666447868322136114),(1515,8929260061856581927062),(1516,51680737886233),(1517,129204025663563),(1518,11031603344631304355874),(1519,11437499272096421175334),(1520,1878064824006098994),(1521,125908511481958),(1522,3468267135425726201894),(1523,1094503917571063974),(1524,1094503917638443174),(1525,8929061902373466005673),(1526,101716571013289),(1527,1139539913509134509),(1528,1139539913509036205),(1529,1139513522210095274),(1530,7453268316782458159133),(1531,6863013050369700995135),(1532,6494015110253986848910),(1533,95668183195711),(1534,100066027626524),(1535,1491007),(1536,6494015114102747308174),(1537,1053929182612791326),(1538,102816149790865),(1539,102816284008621),(1540,4237642504136466469485093083316227653541101602),(1541,1657391190574424112),(1542,1657391190574424111),(1543,50583440908313),(1544,990912328639144093),(1545,1135026963468754974),(1546,8523233530552564129959),(1547,1116992773615460380),(1548,1040455772025569327),(1549,269901154809053541154582495266),(1550,136353804386393),(1551,1053959970750283865),(1552,1089954680358510679),(1553,11812593830),(1554,4422075372043825078301008645578774),(1555,6752219982737719935000),(1557,103366643802269),(1558,1135022565288525917),(1559,10604380193),(1560,65288783476248604570755208),(1561,13208386729564038815782),(1562,15772459234),(1563,13892935822),(1564,11812593819),(1565,1117019716348870822),(1566,1135043460975263849),(1567,113812742463633),(1568,824246703410593945),(1569,9298226495469085237418),(1570,1117021365884239977),(1571,1116991675178483832),(1572,9298001285247925452954),(1573,968375087236792473),(1574,13651113095330339184727),(1575,124806650757288),(1576,8412557571359201657000),(1577,8929206002164486258781),(1578,96768500048008),(1579,111613048217770),(1580,1693419988130259000),(1581,1058449279075877039),(1582,1099011914909573335),(1583,990912328102273181),(1584,1058470169796796582),(1585,129207314825403),(1586,68915671624569631903293594),(1587,842273747780321437),(1588,1695915),(1589,1117019716348993711),(1590,136899801874462),(1591,3689727153397983223842),(1592,1040432681274720431),(1594,69823878640316744065187990),(1595,11437499272096421175318),(1596,8596943934656338821256),(1597,133605361377451),(1598,8117414163180929892500),(1599,810742502202212376),(1600,113261778665640),(1601,1035941176207073319),(1602,102266259095598),(1603,963870386016215063),(1604,8633913996085943459883),(1605,118761685925911),(1606,711654509138894875),(1607,69518842685763405895426071),(1608,1035926881885814886),(1609,109415424419900207481585771),(1610,9150620988537844391975),(1611,8966144560948835467414),(1612,28454928443),(1613,11437373169657520111647),(1614,27586958531725566733702461551460960173513735553030),(1615,1139544311555645621),(1616,1441185969645936672),(1617,1441184869798633497),(1618,93694038682141518159069203),(1619,113260167667773),(1620,711652309847171095),(1621,5111707026057354508643886771110033),(1622,1294399),(1623,10603716655),(1624,1035914785915191329),(1625,117269494108169190139822114),(1626,3383358),(1627,1950125162796302374),(1628,6309209845661721550886),(1629,9298217483320484651178),(1630,1824026575273435202),(1631,6973711534159880741014),(1632,1837537374155546690),(1633,138552290803805),(1634,1121523314097201318),(1635,1002758937318736161087940681743),(1636,34088618950688),(1637,9298262516566905512115),(1638,1135036313881764015),(1639,34760085711682396609822742),(1640,8043708226385985650720),(1641,95667712679960),(1642,824254950418817166),(1643,423372453860204576),(1644,123616354679158742280585245),(1645,1630397080600928330),(1646,1693419987324567585),(1647,1679897640080646178),(1648,15369650290),(1649,136351656837177),(1650,139104664117426),(1651,129758144454826),(1652,138553096011869),(1653,6936682921528617173085),(1654,1837523629790216221),(1655,129207784661162),(1656,297140974715023048830978760738),(1657,6126025544605040431963892701560870),(1658,123617277286604795088936994),(1659,806196014372839450),(1660,11437526291494759424041),(1661,127005875372207),(1662,981897978933895195),(1663,37782400260703023943385119),(1664,100616455241785),(1665,6491118844266153455190125421264910),(1666,12765570287405734969370),(1667,10847144907794660253719),(1668,8043744286519219970071),(1669,247615514018822548445938802694),(1670,233653469511728),(1671,1837523629790421058),(1672,136901412487222),(1673,932333094333194376),(1674,6235720156976579199116),(1675,770203506942509192),(1676,37782621630642956943032354),(1677,76169041660440417046806560),(1678,6863008500583537827867),(1679,4243174508307478405146),(1680,65288783485260751829147798),(1681,10470162465),(1682,1693419987324821559),(1683,6973711525362110013470),(1684,128656685899885),(1685,7600909841513789587484),(1686,136353267761209),(1687,13825703969),(1688,111829881506892948957519927),(1689,423372453793103901),(1690,8043185786286806237224),(1691,7416311779893550653582),(1692,126455515504777),(1693,1135035763588415581),(1694,122407096840672632358789126),(1695,65288783422209257534333078),(1696,37783175023970065347510294),(1697,1026919682966642856),(1698,108203104088588605979025455),(1699,113648177664765879021682744),(1700,9150639005135377129515),(1701,86871888756769),(1702,9150625516330889363624),(1703,708177872841491411418101317646),(1704,5801383221124669970695344217120790),(1705,10604445729),(1706,136353267515481),(1707,981883686357368922),(1708,1116994972370542650),(1709,1094503917571096749),(1710,1135043455740772441),(1711,1135024764043100249),(1712,106394622638973019742765088),(1713,138554170261613),(1714,14020660531782042222652),(1715,20605488388509700368824287919824420896),(1716,8154384211972057055372),(1717,9298140900131283918875),(1718,9298212957725321977899),(1719,119860593131613),(1720,38219726830378050743959929007934529558),(1721,4464575988282283245624),(1722,9150625516330956480680),(1723,4612208494814343954494),(1724,1040455771018895529),(1725,810742502202245148),(1726,963872585039945786),(1727,83572548378713),(1728,87971601817750),(1729,10671489167),(1730,15772278943),(1731,120407261962385),(1732,968374535937319057),(1733,15772278959),(1734,11584825526706189361181),(1735,74961887030013434333429790),(1736,9150548929847785488473),(1737,100617126535337),(1739,1360121175480811558),(1740,102816082493473),(1741,102264782405665),(1742,1302671),(1743,569518310136799109389321175102),(1744,824254949747793953),(1745,70726772624424873245442088),(1746,103369909774515534557806662),(1747,1026941125121343645),(1748,927837741177315478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d41898bf71ab1 0x169446986930632 0x168612385a08b4b 0x342a349c04b1279) (w 0x21fc552854d0082 0x2d6408448d3912e 0x24f618581470062 0x2002060c2b70181)) (q (w 0x1bd2369c6d30382 0x200638786f3055e 0x1bf439389a70e55 0xabc38c87290e6a) (w 0xe243fb47298de6 0x1bf440a89a512f7 0x1ca441a88070ea2 0x28440080f70b42))) (q (q (w 0x11c40046fd80fe 0xcdc2d586fd0256 0x234c39a46fd8b4a 0x1cac392871d0e5a) (w 0x91c47187188e53 0x1a4c395872907ba 0x1bcc157871b0e4e 0x1d4675480780fe)) (q (w 0x2bc24c830b0062 0x1a4c2ea86871ae2 0x22dc3fb863b0c7e 0x201c398876f055e) (w 0x1d603f80a51002 0x1756606850d0b45 0x1ac42a4845d05d6 0x220c44b888b0dce)))) (q (q (q (w 0x32e41724807843a 0xa540b38cd705d6 0x874379829911a7 0x1cc4157868c91c7) (w 0xcdc37e807511c6 0x1caa03ac5ab0b4a 0xf7638d871907ba 0xabc3798d710edd)) (q (w 0x4c439a43dd87ba 0x1c9438d87190e56 0x20d237ec72d0e3a 0x1dbc3a888150262) (w 0x269e3c487e5103e 0x27a437e82af0de6 0x38c07783dd00fe 0x169403a833701d2))) (q (q (w 0x12745a384c280eb 0x21fc39986950082 0x1cd41858af90dda 0xf7638d872d0dfa) (w 0xb8c546c2eb19ad 0x109420d83dd048e 0x3074050807f0842 0x30746bf8d550d26)) (q (w 0x1784175899687bb 0xa408c86fd116a 0xf7406380e301de 0x87403f80a10e36) (w 0x52a1eecc1d084a 0x49402380251676 0x147c2d149978256 0xc2c57c83e105ca))))) (q (q (q (q (w 0xb0616086fd0796 0x147e1ac8903069d 0x265c16083bf1aaa 0x104420684250e5e) (w 0x1bf2160c415183a 0xb0407480e301de 0x27a420689fb0a7a 0x307442b885907ba)) (q (w 0x16ac03a8415084a 0x277a03ac5a5066e 0x4fc6a987190616 0x16ac03a812d027a) (w 0x4ac0a28d8280eb 0x1c22160c09b1882 0xf763898707199e 0x1dcc3b38ccf0ed1))) (q (q (w 0x941d18c248dfb 0x2a342d282e5005a 0xb0404f85a10dfa 0xcdc03f85ab00ea) (w 0x16941ee893d0b4a 0x1d404f85a100fe 0x2a3417242c18b56 0xcdc16089a5005a)) (q (w 0x1d404f85a10b4a 0x1abc5f242c18b56 0x234a1eec2e50356 0x238c41086d3056e) (w 0x1d41608337043a 0x1bf2160c5ab0b4a 0x4643b245a1954a 0xccc5a486370bc2)))) (q (q (q (w 0x22d42a382eb094e 0x1fc04f85a1048e 0x11742ea45a1843a 0x225c44586b10a92) (w 0x32fa2eac3371106 0x269c37985d50532 0x8c01485a113d2 0xcdc07480e301de)) (q (w 0x31c03a85ab0b4a 0x27c08a42c18582 0xf7414c868c8b43 0xcdc2d08a8d043a) (w 0xb0420d80750b4a 0x3484060814887bb 0x1e0c3b340c1856e 0x61c68085c08293))) (q (q (w 0xf942d180c10a1a 0xb6c1e5844d0a7a 0x269c0a489fb081a 0x38c07785a113d2) (w 0x106c1ee833701d2 0x16942d582c1082a 0xe8c3b240c180ea 0xc2c172802d004a)) (q (w 0x1d42d58c410e76 0x30409b813d025a 0x3a4071873a80eb 0x4f409b80750293) (w 0x181c19940758182 0x1cb43928d668183 0x335a0c3c6f3055e 0x3dc40382c192c2)))))) (q (q (q (q (q (w 0x16ac0508c1d1002 0xb6e03a85a5066e 0xabc29687290e35 0x20520c3c6f3030e) (w 0xf763e8876f10fa 0x3564510887d0e35 0x61e1ee8187084a 0x1bcc15786930e4d)) (q (w 0x1a4c6aa444d9002 0x1a4c3fb45a19afe 0x61c2d08801089a 0x16ac2c482db014a) (w 0x1fc03a85a5066e 0x106c40383dc85b7 0xea422e8684889b 0x201a2d0c45b08ae))) (q (q (w 0x16841c487f70836 0x27c08a841b089a 0x16ac03f82db0136 0xb6e03a85a5066e) (w 0x343a226cd9d0255 0x20424c85a18b76 0x201c19b45c1884a 0xea433c8d048bab)) (q (w 0x1c6c20680d510f6 0x10946ac8c1d1442 0x17022eac5d5082a 0x20c45b863f0d0e) (w 0x1cc43b78815055e 0x17543c487e5103e 0x20e19b8589030e 0xab415484b31835)))) (q (q (q (w 0x22dc606884d109e 0x335c31b86b10d2a 0x61e26d88830dda 0xea2e0c8070842) (w 0x68400b85d5958a 0x51c018860780be 0x208438786858096 0x259c3a887f70d1b)) (q (w 0x2672349c337043a 0x2584419867911e2 0x1c3c3468b55088a 0xea43fb87d10926) (w 0x105420d8115081a 0x1dbc40a80d50d26 0x87404185c10fa2 0xb6c2d2844d066e))) (q (q (w 0x2f5a041c5ab00ea 0x106c08a840d078a 0x113619b8807082a 0x117423b89611281) (w 0x1a364bd84568b83 0x1fda2e0c21d0b82 0x1a4e20883bf0a3e 0x105420d8115081a)) (q (w 0x20c22688210b82 0x169419b85ab05b6 0x12c303408380ea 0x27fc37a42db8062) (w 0xb6c3b2444d9882 0x354c617873b0eda 0x4f409b813f089a 0x20e2d58083025a))))) (q (q (q (q (w 0x10846b3854d112d 0x303442681870966 0x220c37686b10d2a 0x103408a418789b6) (w 0x168a16dc4150836 0x6840f38017158a 0x302c286806300be 0x22da226c8830d62)) (q (w 0xbb422f864b15b6 0x335c445863705de 0x1f943c488151106 0xcdc0c387d1103e) (w 0x1d42d585890b4a 0x170407282c08b83 0xcdc03a8083030e 0xb062d585890b4a))) (q (q (w 0x317416b8b2b1029 0x2f5c0d9822b0a7a 0x2d54253883313f6 0x124c20687f70752) (w 0x215c08a809f0e1e 0x1f4416084150836 0x31c19b8589030e 0x16ac2d280750106)) (q (w 0x37404d87188583 0x1d9445c8da48a7b 0x14f46a9887b0cda 0x113229ec0230056) (w 0x1dbc3b68d8f0a92 0x4a46a98c2f01e2 0x4b419b821d0a7a 0xb0409f8137027a)))) (q (q (q (w 0x742d585a500ea 0x1cea03ac0830046 0x14f403a812901ca 0x4dc09e812d0046) (w 0x20c1608497027e 0x2e443fb40758b4a 0xff43cf83511ace 0x1b2c3368577077a)) (q (w 0xfea041c88310f6 0x19b422e8d9f1542 0x162443d888b0106 0x1fc04d8c1d022a) (w 0x16ac029812b11aa 0x222a041c0750b4a 0x21fc37c42c19ade 0xa3c103803f0092))) (q (q (w 0x1a5c676420780fe 0x15dc3c087db0e8e 0x113644186cb1116 0x59c0be896d1921) (w 0x1fbc208829506a2 0xaa422684150836 0x25d410383310532 0x1bb410986370d2a)) (q (w 0xc240e386e71106 0xba4175830b060a 0x24ba103c1c705ca 0x222c022845f0b92) (w 0x25b46998750889b 0x84410681670426 0xe8c1d2802d06a2 0x1a541608a6500ae))))))) (q (q (q (q (q (q (w 0x302a160c88b0dda 0x1a5c2de86e703ba 0xab415483db0c9a 0x21344278d73112e) (w 0x1bb434a86b109b6 0x14f644186cb0aee 0xc7c226800907b9 0x1f943e8876f102a)) (q (w 0x1b2c44585770a7a 0xf7643d85c31106 0x1fc04f8d510e35 0x356442e8a20889b) (w 0x170603f809f0e36 0x97c303ccdf1585 0xa642bc8331066a 0x12bc58882950a5a))) (q (q (w 0x213c4b68a6d02ce 0x35468246af89b6 0x1abc3e8876f102a 0xb6c20883a906a2) (w 0x106c21281150b82 0x1b2c31b83dd082a 0x21ec33c85c31106 0x1a321eec6ed0d2a)) (q (w 0x1706445845d0a7a 0x1ccc39a849d0ad1 0xdd41c683a9078a 0x11dc552845708aa) (w 0x27c226871b1ab2 0x273c43d85c300fe 0x1aba226ca430d76 0x1624226841106a2)))) (q (q (q (w 0x1a5444186cb0c6e 0x45421284150dda 0x1a4c16d444d8836 0x11344108857013e) (w 0x170420a841b022a 0x81c0f7858907ba 0xb6e0e58cee840f 0x16942d58083040d)) (q (w 0x1a54357408380ea 0x220c37686370d96 0x215c0a2870e840f 0x4a42088351040e) (w 0x105420d81150142 0x3a406e80eb0582 0x14f444542c18046 0x1fc5528c2687bb))) (q (q (w 0x14f61d187ee889b 0x318450188cd102d 0x29b40b3849b1a0a 0x10441d4835112da) (w 0x1094226853d081a 0x1a541ee84150836 0x14f643d86ed0cf2 0x14f42e0c8810fed)) (q (w 0x8c01580c701de 0x10441a882068a7b 0x106c2128115089a 0x14f42e083dd082a) (w 0x16942d585890582 0x20e04180c700ea 0x199a103c3c10a89 0xb061d183751176))))) (q (q (q (q (w 0xf7609e81370e75 0xf7429ec30b1855 0xf72333cd991b42 0x99409689ff0d72) (w 0x1bf2346c24d04c6 0x1d92349c41b026e 0x11dc22a46af826e 0xfec34983a90d73)) (q (w 0x30bc346829300fe 0x1bce08a841b07ba 0x1fc1fd83d30c29 0x1bf6296841b09b6) (w 0x150459b83df017d 0xec1c48c80817f 0x2fc2b3847708ae 0x59c0be84c50936))) (q (q (w 0x162437986fd052a 0x24dc1ee8c2f1aa6 0x19b444186cb025a 0x1bb434a884d10f6) (w 0x15246b9829909b6 0xee08a841b112e 0xa6426386c11ae5 0x1a34588829302ce)) (q (w 0xf7e376869509b6 0x4dc3b685d51759 0x131c1a88411085e 0x30bc096816702fa) (w 0x15066a9809f07ba 0xa642b3c4971ae5 0xf7c1598541052a 0x1bb434a803b013e)))) (q (q (q (w 0x30bc6a9866709b6 0x1dba01dc12d126e 0x24dc01d82b3826e 0x1d42d285ab025a) (w 0x38c1ee403b8106 0x15066cc8da107bf 0x37409e813f0e31 0x1bf434945d59b42)) (q (w 0x220c365858900fe 0x1a54426887b0cda 0x106c44b84db0dda 0x2ec0864667822a) (w 0x9340b1826304ca 0xf746a9812d0526 0xa5454380be8177 0xa642a486670176))) (q (q (w 0x45420d8d73112e 0x136c1ee8d53025a 0x1d8205dc6ed0d2a 0x8ac09b8329151e) (w 0x159c6a982991896 0xf7407282b30176 0x31c00e85410baa 0x1d42d285ab0076)) (q (w 0x84c611403b8106 0x24046864480eb 0x2fe03685ac8177 0x25f2126c01700bd) (w 0x287c27d804b06ea 0xc4287849d0ffa 0x1d5c57c8715107a 0x335c42d89cf05d6)))))) (q (q (q (q (q (w 0x211453a88411486 0x98e10e8317106e 0x13ec2ae85111611 0x734420883d093a) (w 0x95c11582470356 0xbac45b82e305ca 0x335c31b89cf0d76 0x20ac3c788831486)) (q (w 0x1624369818b062e 0x1ea441b882d04c6 0x1ff45aa871484c7 0x1fac4228671107a) (w 0x2e9464e45419056 0x1a1439b80810556 0x217c18f80410ffa 0x20ac3f5878f0eea))) (q (q (w 0x1ea410e8317105a 0x206c3eb82ed05de 0x159c0a189fe8acf 0x184443d85c30e2a) (w 0x34cc3ab8cd70b4e 0x18dc45b821d0fae 0x159e3d483171106 0x11dc22b83890ff9)) (q (w 0xc5c69987570ace 0x15043eb87a9043a 0x98c3eb87a9106e 0x25ac3ba42638076) (w 0x216c42245678632 0x25d44e582130da6 0x159c38a87fd0092 0x98c0e3803b105a)))) (q (q (q (w 0x272c0dd8c468acf 0x319c0e387150092 0x71c01d85670eae 0x944637456784c6) (w 0xcc44458a8f079e 0x118c69980cf0d4e 0x19e4441863705e2 0x1c52067c31310f6)) (q (w 0x117c05d45a59672 0x1dd442f831f07ea 0x21ec2e1880d0b4a 0x206c06787570626) (w 0x1e3c3f5882b0fae 0xdd403784488177 0xc42e6802f0b66 0x295c0d58715008a))) (q (q (w 0x1fc00482930456 0x1dd442f80d5063e 0x7bc02b80bb11aa 0x21ec33c85c304c6) (w 0x20ac40d80cf0eae 0xcd414c878f0fd6 0x1f5c18988830c6e 0xec3fe803b0ace)) (q (w 0x17bc1278c468177 0x335410685cd037a 0x7bc415878f008a 0xc7c00487150092) (w 0x1c5407b877510be 0x2ec109821f0442 0x1e3c40d80cf0eae 0x170c131882b0fd6))))) (q (q (q (q (w 0x159c3eb831310f6 0xd8413140bb8076 0x99408540bb8176 0xec05d87fc84c7) (w 0x99617785bc8177 0x11122b3c4770ead 0x21ec33c888b157e 0x1ff22d2caa500fe)) (q (w 0x2ee01d80bb1102 0x1d5c38a80f70ee9 0xec05d813d026e 0x2ee1f7810a8077) (w 0x14e22d9c1411881 0x8322e6c15102a6 0x2a4a0f4c9b103d2 0x72c0f445d58762))) (q (q (w 0x17be01689a483d3 0x17bc17246678b7e 0x1a160e986128bdf 0x3622346c21315cd) (w 0x4fc37a46938286 0x1bce368847c8d83 0x16fa37ec1370ed9 0xb4a144c6670512)) (q (w 0x18fc3168331113a 0x18fe4af869e8c5b 0x2292103c565040d 0x1ec0854565880e) (w 0x1c1e07789a48217 0x1ca61a48393162d 0x115a2b2c5650811 0x24223b6c38301de)))) (q (q (q (w 0x14aa3c1c8b7043a 0x29bc52e47a9843a 0x1c1e1c487069003 0x164a403cca913a5) (w 0x368a406c1ab147a 0x12dc61a48218a1e 0x215e04e8a2c909b 0x211a42ccd0d0c79)) (q (w 0x71c5c5485b9776 0x22764d881269107 0x205a35fc6bf1039 0x25443ff844513c6) (w 0x262a45ac1211252 0x35422248cd8242 0x3542d248d38242 0x238e03686128b4b))) (q (q (w 0x1da2478c3131631 0x4dc3b84903826e 0x24f607b87049213 0x2a6a099c1330e31) (w 0x2506090831319ee 0x11f24b0c12115f9 0x36024b3c343068a 0x3dc09686c1013a)) (q (w 0x11444948afe92d7 0x25d60908a431116 0x4840b8860d03fd 0x12941cb86f28c1b) (w 0xbcc4a046f39512 0x25ee02381229283 0x25c4574497d813a 0x250606a894092e3)))))))) (q (q (q (q (q (q (q (w 0xa124cec8d30ec9 0x1d92151c2a302da 0x24f424049419282 0x1ffc3f8845d1282) (w 0x4ce09781329283 0x2ec236cc04d0db1 0x2ada4d2c40d0142 0x1ff43a38727055e)) (q (w 0x1c9a4d3c1210626 0x4f406749d394c2 0x1f6c3c087f10e8e 0x1d1a4f4c1210fe6) (w 0x274a510c7f10d4e 0x2b141ae889b1aaa 0x48423d845d0fea 0x226e4a089e90626))) (q (q (w 0x61c6b085811909 0x4843fe82c50626 0x4fc4be8726830f 0x31c0c3812d0e0a) (w 0x21ec4a88687088a 0x11741f987f71486 0x250409085890626 0x129c4d283a913d2)) (q (w 0x61e3f882c51136 0x1e043a386af019d 0x1fc409087f30fb6 0x129c5d84581830e) (w 0xea42068971013e 0x25443438d61133a 0xb141898a4310f6 0x11e423d845d0242)))) (q (q (q (w 0x16040c386af1282 0x244c08c41878fe2 0x166c54445818242 0x33f459289a69137) (w 0xabc22649138242 0x1dd4178898b0662 0x103403f887d0e76 0x254432084450752)) (q (w 0xc4c1f98a430b4e 0x244a226c121191a 0xc4c22e8a4312a2 0xd0c23f49138242) (w 0x244e48987f088ff 0x1174489844d0fe1 0xc4c2d2444d927a 0x11743f887650242))) (q (q (w 0x19e4510444d889a 0x1696090831310f6 0x1692489c13d0e95 0x226c23f8a630752) (w 0xcba0c3c941030e 0x25ac0c3447f843a 0x16a422686af089a 0x237461841879282)) (q (w 0x303c393444d8492 0x34bc44545a58f62 0xc4c22e889b8242 0x274a46ec187082a) (w 0x21aa49ec121082a 0xc4c22e893d0fea 0x250446e847b030e 0x11ee52d8334830f))))) (q (q (q (q (w 0x4cc38d81390e75 0x4e665387fe8267 0x328246ec1cd0a0d 0x250647a893d862e) (w 0x25c638781710dfd 0x1c024c5cd550b49 0xea4205499d81ee 0x269606f86e88817)) (q (w 0x13ea07cc0f909e1 0x269e3ff87f91a52 0x2bda4e9c17f1989 0x3dc35749e98382) (w 0x1b943208705127a 0x278a372c7991aca 0xbac37249419282 0x222c4d286ae8dcb))) (q (q (w 0x290c4948b530b4a 0x1ffc69487b1062a 0x117409087f30fb6 0x16ac3e3856f0a5a) (w 0x2c0a2d2c1870902 0x2c0a07cc24701f2 0x169407c845d0dca 0x3e60c384810f8e)) (q (w 0x298a01dc1210075 0x2d721f3c3e107ce 0x1206198821305d6 0x1f1a2d2c2a11401) (w 0xe5c46e8187830e 0x1bcc1f3847d0722 0xeea07cc96701f2 0x2a9421089510116)))) (q (q (q (w 0xeee090888b1486 0x174c04e8da90f31 0x4843fe898b1a5e 0x174e09085d28dcb) (w 0xeea372c45d0dc9 0x1ff43a38765019a 0x1b941ee87f30fe2 0x1ec4296845d07e6)) (q (w 0x120419a43bb97fe 0x1b9609b87748903 0x1ff2379c1370ebd 0x30ac19b88dd8ba6) (w 0x1ec409080f90616 0x1aba4c5c3bb030e 0x61c185812d13be 0x262e07c83bb1316))) (q (q (w 0xc2c4c58c2b10dd 0xeee0c380f90776 0xeea437c121142d 0x24fa1ddc0f90b52) (w 0x3e40c382470b3e 0xf9c56740f98776 0x22343fe418781f2 0xf9e09088728777)) (q (w 0x47208cc1210231 0x4841fc411d8242 0x1266090849887f3 0x47a08dc1210235) (w 0x484223411f8242 0x11160908444888f 0xff2221c1210885 0x4841ff43fd8242)))))) (q (q (q (q (q (w 0xfee09083fa87ff 0x21fa224c1210891 0x4842f3459f8242 0x218e09088628bcf) (w 0x2852439c1211115 0x484509487f8242 0x22360908a5e9117 0x169a448c1211121)) (q (w 0x48437645a78242 0x262e0908a428ddb 0x1bba43dc12110f5 0x48452b46ef8242) (w 0x284e0908aa49403 0x23ca2e3c1210b8d 0x48419b48f38242 0x460908010866f))) (q (q (w 0x2252507c121141d 0x48459148958242 0x285e0908a60942b 0x962510c12117b1) (w 0x48444b42598242 0x1bae09086ea912f 0x2a3a51ec1211909 0x4845244a438242)) (q (w 0x295e0908c989493 0x242a21ec1210879 0x4845b4490b8242 0x1b9e09086e694bb) (w 0xfd252fc12117c9 0x48448f43f58242 0xf6609083d8923f 0x1b7a2edc1210bb5)))) (q (q (q (w 0x4846b046df8242 0x298e0908d3294c3 0x10fa532c12119fd 0x48466b443f8242) (w 0x29d60908d1e94df 0x35ca543c1211acd 0x4846bb4a898242 0x26260908988951b)) (q (w 0x4ea522c1211489 0x4841de413b8242 0x1a0e0908682877b 0x255a041c1210105) (w 0x48443e49578242 0x33e09080ce90fb 0xcda090c67910f5 0x201c3af4a8f841a))) (q (q (w 0x83c19b4807990e 0x245e48b83fe9527 0x4124d5c1c91355 0x16a44214a9b8062) (w 0x2a960a189009543 0x24f41098cfb066d 0x99c1f14ab78666 0x99e2d48293081a)) (q (w 0x46a55fc45d13c5 0x63c0fc4acf8196 0x3c0c78bc295b7 0x46c0fe81fb00d6) (w 0x95c2f58611023a 0x2ba62d4884095cf 0x21224cbc0e9132d 0x1a72424c1b31636))))) (q (q (q (q (w 0x2b6c3714af7832a 0xcd4573833295b7 0x1a408c4ae78c82 0x340a034c081015e) (w 0x161a57ec6410c22 0x29f414a426784ce 0xaec208826706d2 0xbb419742678862)) (q (w 0x6b42dc81570536 0x7f40fd816902de 0xda618a86410c22 0x1c4a53ec38d0eb9) (w 0x4f43b9875501ee 0x170c43d4aff826e 0x2c5e0748b709613 0x262a591c02700bd))) (q (q (w 0x32d448e4b259252 0x13b2595c2eb123b 0xc5c5374b3782b6 0x2cee0d98a0094df) (w 0x10fa5a3c2ff1279 0x1a84092443f995e 0x3b422b46a18256 0x2da6230844296b3)) (q (w 0x59255fc2eb157d 0x2dc60e389cb0d6e 0x21ba5d4cba10419 0xec42244bab8762) (w 0x19d633a84489777 0xba5e1c1fd066d 0xe244408c6900ae 0x35433a831e9793)))) (q (q (q (w 0x2f6607486d28ceb 0x1f2a222c3b10889 0xb524d4c7d51352 0x1af437648ff91fe) (w 0x2fde1158a8497cb 0x2ffe09786a30231 0x1202607c2af0e4d 0x126c2684c1b8392)) (q (w 0x20344d34c2582ce 0x309e33683fe901b 0x262c4e789291019 0x262a406c7ff1a52) (w 0x30a61d88be197c2 0x30d60a7815309fd 0x1262553caa70b4d 0x9341a74c4b88c2))) (q (q (w 0x56c0af8226849b 0x318635286ee844f 0x292e2878cb51495 0x2e62633c145175d) (w 0xdee1d183a506f6 0x16da5ccc35b1419 0xa04142825300da 0x87c32086230662)) (q (w 0x31ce66485a70442 0xe922dbc2530b6d 0x2c942cb42038406 0x240d8898c990b) (w 0x170c509811b05aa 0xc4c4c588fd10f6 0x323620b864c990f 0x1c0ec825d1319))))))) (q (q (q (q (q (q (w 0xcd403480af0326 0x3212003c11d0162 0x152c375406985e6 0x2c61d583f8815f) (w 0x43c656812f0d11 0x1e00383308327 0x8a212ec19f1845 0x263661182110092)) (q (w 0x21ea642ccad1315 0x32861fc8c998cda 0x1f5a630cc6109fd 0xa646644ca78542) (w 0x2c5c0e68af09953 0x2c5e0d58a0e95e3 0x1f9a657c2351401 0x13e619d833f09f2))) (q (q (w 0x156265cc05112a5 0xbcc034859307b6 0x297a65fccb50db6 0x33163ea883b0366) (w 0x1a8c16982ed0b69 0x231c6594ccf822e 0x138c6678a13111a 0x142a659c5a70b8a)) (q (w 0xcc2667c38b0396 0x6340c88281058e 0xc4c042887c99af 0x33ae23b8c5e99bf) (w 0x72410681971161 0x1bc618586f099df 0x2a4a593c1cd164d 0x22b2549c213043a)))) (q (q (q (w 0x1b9a48bc095122e 0x84c5b38cf785d6 0x8c1478c23195a 0x308e0298049185e) (w 0x1fe43fb85d50fdd 0x165267fc7f10ff6 0xfea47ac33311ea 0x1bb448a88731592)) (q (w 0x20746af879e9593 0x26ce4d988169a03 0x2ee66580bb0ad5 0x1e943d1848d0f39) (w 0x2b42246c7a70f36 0x25923d1ccd3062e 0xff408a47a580aa 0x1bb448a83a506a2))) (q (q (w 0x2842468055062e 0x91c03f828f0f4a 0xc5c43d4cd38456 0x14dc24e895c9a07) (w 0x1af408a8c210a6a 0x14de60f83170dda 0x14dc2a4831b0b0d 0xa2c115841500aa)) (q (w 0x334c12380a10136 0x14dc568871e8a6f 0x1e9404d80a119a6 0xcc0a54537851e) (w 0x2e841724033806e 0x64093814b00c2 0x12e4632401981d2 0xcc00c81c101d2))))) (q (q (q (q (w 0x12e45ec81650382 0x49c29b84d114e2 0x26c147824100aa 0x6612384ab01d2) (w 0xce37686bd19fd 0xca01bc48d062e 0x12ac5d180370f46 0x6404d80a100fe)) (q (w 0x661158247051e 0xa3c00c81c70a65 0xce2888b208033 0x1e8c09f8a470cd1) (w 0x123638f879b066e 0x14ce59387a70f3a 0x2c9c17586c114dd 0x29bc09689fe8a6f))) (q (q (w 0xbac07485330a6e 0x91c00c89f7164e 0x26c050828f00fe 0x14ce1758a6e8033) (w 0x121c093812d0cce 0x3a405082470032 0x14dc10887988a6f 0x199c16c84870e0e)) (q (w 0x91c05080e90032 0x100c51b4019851e 0x141a201c0ef0bde 0x87447a4537870a) (w 0x32b43bb87690bdf 0x1ffc2f787f08ccf 0x32b403f8a128bdf 0x1ddc17f86668cd3)))) (q (q (q (w 0x31c07186690e76 0xb9400f80ba8ccf 0x15242f782eb0272 0x152400c8cad0cce) (w 0x332c12083e31436 0x2a6a05dc2470b52 0x4b41ee8c2f01c6 0x71c611821087c7)) (q (w 0x14cc1724667851e 0x32b453783368a67 0xb9417580190cce 0x15ac2c346698046) (w 0x2d61458079016a 0x1ec1f784290b0d 0xa2c12080b5014a 0x6a463c40b58032))) (q (q (w 0xf8c05a84b918ca 0x16c00d80230b52 0x19a41ee812d0cce 0x61c052405b8032) (w 0x13940d486dd018a 0x12e42c18c6509d2 0xda05ac2e50202 0x354a243c023090e)) (q (w 0x12a42698487013e 0x161c20a840509aa 0xf7402d84e7016a 0x8c1728669025a) (w 0x1fc123822b004e 0x16a400c828f0516 0x354c537405b8cce 0x4ea05ac2e505d6)))))) (q (q (q (q (q (w 0x2d407780e30872 0x105465685a9013e 0x3bc4d68036816b 0x1bf4537413b8952) (w 0xdc22a8a37169e 0x4ec17284d305d6 0x29421984350792 0x101426a84a9016a)) (q (w 0xcdc2d4807f082a 0xfbc1f140b5995a 0x16a4665856b0176 0x646568667066e) (w 0x6a40d1805c8177 0x30bc0718c650062 0x4ee25c812d07ba 0x4ec6568533066d))) (q (q (w 0xfbe00c805b0cce 0xfbc0638a130ec9 0x64656807f0276 0x2d42c3405b80b6) (w 0xa2c123822b00b6 0x2ec3338019051e 0x32b466887fe80b7 0x4b465583dc816b)) (q (w 0x10a403d8705016a 0x10542018037013e 0x12ac03f858709a2 0x4b402e8c2e806f) (w 0x68c62a870480bb 0xdc25c81650352 0xb740e081cd005a 0x199c05d805b05b2)))) (q (q (q (w 0x904123822b0b52 0xde00c828f0516 0x2c944f1405b98d2 0x2d61af811480f7) (w 0x10e205dc8810a65 0xcda09dc0ef01c6 0x6402d8cad0176 0xb9202dc667006e)) (q (w 0xc1c0d040bb98d2 0xdc025812d0cce 0x16c1ee8c2f0062 0xf7407180bb0032) (w 0x6601b801900b6 0x141201bc0ef1265 0x2c2418f405b8392 0x90623083f48177))) (q (q (w 0x592145caf70a55 0x30da16cc1990d9e 0x1e545fd82e500aa 0x1a8216ec7990626) (w 0x293218fc48d00fe 0x2a444cb43ef8136 0x1e9c1f7831f0807 0xc7e18987950616)) (q (w 0xc4c3ca84030e0d 0x2fec18f879d07de 0x151216ec79905ba 0x2fd457183a90b32) (w 0x1fc04d87a3005a 0x4f4502879b0256 0x91c378873f016e 0x251418987951662))))) (q (q (q (q (w 0xc4c3ca80e905ba 0xb765fd8934816f 0x1c1c3ce87a31a81 0x1eac18987950a5a) (w 0x4b4050879b00fe 0xc7e3c98055024e 0x1e9c201cc691409 0x1e4c1898795063e)) (q (w 0x2dc16e83ef149a 0xc5449a87930f32 0x76c49a40b7862e 0x22044a642dd862a) (w 0x71c5d387a4863f 0x2dc49a82dd01d2 0x1f546a087d887df 0x129c01d85470b52))) (q (q (w 0x8444ac87cb051e 0x35f44f6802d0712 0x362c36083ef022a 0xc4c03f80a10136) (w 0x2dc49a805905ba 0xfbe05b8935063e 0x26a2202cc6912b1 0x161c08a8c2d0766)) (q (w 0xec1898a730b52 0xd141a383c702ca 0x2e444ad835106ca 0x84418d8223051a) (w 0xdd401683891256 0x220420284a70746 0x1fc0508d8b01ee 0xfbc18f805919aa)))) (q (q (q (w 0xc6e16e80b7126a 0x1f1c05b89491269 0x1f1a18fc3130636 0x7bc4a2831312ca) (w 0x2e9c18d8935016e 0x1f1c18f80e9038e 0x24d405b82dd0636 0x43c65640b78626)) (q (w 0x364c0b240b7816e 0x234c298859485bb 0x284c4608a428637 0xd1e00c8294863f) (w 0x9b21b2c8810805 0x9b6123854319ca 0x5921d9c8930ddd 0x27e401d82b5180e))) (q (q (w 0xfbe0cc87f5048e 0x87414c8b2b1605 0xa341238923066e 0x2032146c3ef016e) (w 0x7ac559894f0936 0x57c58181c10b32 0x7ae2a48247016e 0x91c0f58a6b1901)) (q (w 0x18244d341eb8302 0x25021f7c0b71b2e 0x1fc43b28465025e 0xba4201c0ef01d2) (w 0xc143ff83ef0356 0xbac3fc8c811a56 0x1ffc201874687df 0x704184830705d2))))))))) (q (q (q (q (q (q (q (q (w 0x1fe458182eb07de 0x91c51a849b094a 0x60c19b818102ce 0x3bc2f743ef816e) (w 0xbac18382e91a5e 0x158c0b28b030382 0xfbc2a481eb0abe 0x2dc0c18181066e)) (q (w 0xcda0f5c2470fea 0x18dc49e83330d1a 0x1d9409781190bc2 0x31c07180e90e8e) (w 0x1fc12380b705d2 0x4b44c0870487df 0x290410e80c10807 0x6ac0e383371a72))) (q (q (w 0x59c05b82eb07de 0x7ac123828d0526 0x1fc20f5c247127e 0x29408c8c7b16ea) (w 0x1e043ed80b70eca 0x107c1fe428d80fe 0x17f414680a10fde 0x1784332817b06a2)) (q (w 0x266c00584bf1196 0x87406084a70c6e 0x100c19b826d127a 0x1c9c3fe825d039a) (w 0xadc0cf81a50572 0x6ac0f18c810316 0x24fc175826907de 0x7ac5018b0700fe)))) (q (q (q (w 0x3061238277016e 0x78c16c8c4f1271 0x9a40cc8247140a 0x3061b280c082f7) (w 0xa4c14b817b1661 0x57c58e417b848e 0x78e20d8874834b 0xa420f5c41b0931)) (q (w 0xefc5ce425d868e 0x12ec0f24269868a 0x9b619088b283cb 0x1ca2146c313159d) (w 0xc4c3444291872e 0xb6618b8d96856f 0x298a134c34d04d1 0xc4c43e43458626))) (q (q (w 0xc8e1918580868f 0x1a21b2c14f0c01 0xc5c3c140698626 0xfd618983f487df) (w 0x10fa144c0e90511 0x3a45b84403821e 0x107e0eb8848880b 0x4c2214c31717fd)) (q (w 0xc4c3164131864a 0x10d618c8ae6864b 0x33a21fc31715f9 0x15bc01d40cf827a) (w 0x1236190860c890f 0x101209ac1350805 0x15bc041440380a6 0x99e04f82668107))))) (q (q (q (q (w 0x17ba202c31912e9 0x18d42a244d3862e 0xc241828c4e89ab 0x13a607784f089cf) (w 0x254a278c2a10ebd 0x59c12e4533807e 0x15ae2908a8a8abf 0x160639580850f69)) (q (w 0x3c6078801d0219 0x43639182af0fad 0x160e5c781a31729 0x1d943f880d50f8d) (w 0x166623188f28b2b 0x8fa1b9c3731151 0x4241ee45ef84a2 0x13c43ba4601825a))) (q (q (w 0x183665387ac8c13 0x21ea316c0610e09 0x23c2332ca610d0e 0x19a640d86678542) (w 0x1f62344c4610ffd 0x1a364af874305fe 0x1fc2078c0f1020d 0xaac19a41078d12)) (q (w 0x192c32681570d2e 0x271422d4689884e 0x1a5426446a188ae 0xfc24646f18dda) (w 0x140c0f2850a8e3f 0x1ca61c48da683cb 0xb5c17982351085 0x314c421478385aa)))) (q (q (q (w 0x1eec04a876e8f27 0x1e661c68aea8f2b 0x1e6e3fb8c0b0ff9 0x24023cec1cb1319) (w 0x212c37347a38282 0xb440e983648f4b 0x88c1128bac8f57 0x192424cc05101b)) (q (w 0x4b440680150092 0x4cc181884890eb 0x21d2099c1331856 0x2182099c13302b6) (w 0x2232424c4fd06ea 0x349c615487580fe 0x1b5a099c13307ba 0x26d441e487d91f6))) (q (q (w 0x9ac05e48a98f7a 0x8c17240bd8186 0x22ce178874684d7 0x1b7a460c1b30ff1) (w 0x34743da48cb8366 0x23ce09b8a6491a7 0x3e2009c0130985 0x50c38a48f593ce)) (q (w 0x2dcc4e685b491f7 0x3292499c29b053a 0x63c2624935811e 0x10ac20644c5832a) (w 0x267c565442b8782 0x4f438c49398e6e 0x1f4c24e87d092bb 0x259656087bc92bf)))))) (q (q (q (q (q (w 0x9b24bac0591715 0x220452649818366 0x265e30181b8931b 0x1b7a4d3c4db1a89) (w 0xd3a47bca4311ee 0x2cea1b6c3e906da 0x11221f4c0c70456 0x26d61d889a981aa)) (q (w 0x8ac4e2cbe50a71 0x77432d8376939b 0xbfc3a8465b8966 0x161412e49f99072) (w 0x209c62688028b0b 0x200e25a84af1022 0x3322501c41b07f1 0x214442e4a479096))) (q (q (w 0xe2c5b2485191e2 0x220e02b888294c3 0xdfc01a8c69005d 0x2e7a01ac04b1102) (w 0xbac34683370426 0x298e19888b7066a 0x5244a4801905d1 0x1cfc12e89730402)) (q (w 0x32b418c8bfd0e86 0x1a20a4c313062e 0x1d1a100c9610a4e 0x1d1a18cc6f70096) (w 0x278a18cc3190746 0x1a436d8743138e 0x16a43ac850f196a 0x1d4c1d183890872)))) (q (q (q (w 0x2d544408c690096 0x5260a485a90dee 0x4b41ee88ab1a45 0x239602388e49157) (w 0x271e109821d151d 0x1bda0a4c1490e8d 0x84c19b8743180a 0x1d6419a88b711e2)) (q (w 0x29960a482990b52 0x1cfe39f82b50805 0x2892535c9e30ea5 0xc62547c74b0242) (w 0xfc4624a918056 0x46c10983371af6 0x17ac19a88b714c6 0x52414c85a90c82))) (q (q (w 0x1cec54886cf0b4e 0x13c37b48c58292 0xa0c3a04a638e8e 0x298c095807f0032) (w 0x1d2c0768c490456 0x18dc30c8673144a 0x52414c85a90eb2 0x2314532831906ea)) (q (w 0x1b3c0768a8e8033 0x16a43ac88c50032 0x6618c83750292 0xc5c656873f17f9) (w 0xc6239fc1490e9e 0x87466448c59156 0xc4435b8337144b 0x9c367802d05ca))))) (q (q (q (q (w 0x1cfc4628019018e 0x16a40a482990632 0xe2c21c8a6a8033 0x24a43a387590712) (w 0xc4c4558a650c72 0xc6400c868d0e86 0x2dfc20140198b52 0x315a0a4c1c701d2)) (q (w 0xe2e4a78b6b0b3a 0xcdc0b884870e81 0xd444b681670422 0x1d443778893074a) (w 0x1cea367c0190eae 0x2c403f8093149a 0x1cf43a6841b07fa 0x1d2c01580190eae))) (q (q (w 0xe941a886ed122a 0x1b3c1c488a70e92 0xc6405b802d004e 0x69c61d40198e8e) (w 0x6a4276431989a2 0x106c4c4437186e2 0xf542c846cf89b6 0x25e432685551122)) (q (w 0x32d436d8637065e 0xab42ba8c0887ab 0x2d41d245558552 0x15d66218504816b) (w 0x2ec462e863505c9 0x13522c8c3c508aa 0x3744bd44d59392 0x133c2038bb08c6b)))) (q (q (q (w 0x100c0e38b7c899f 0x31c52a440396ce 0xd7c1018bcc8e77 0x9244e482628407) (w 0x18d60a1863484c7 0x24da39ec1831745 0x1b1c65f473f81ba 0x283c34b852f0e93)) (q (w 0x1a9428782f509f6 0x292c2d385c514ae 0x1d223a5c31305e6 0xa0a3a4c3130d2e) (w 0x8b44788a430222 0x169c31186410536 0x31bc088c2f30626 0x283c2978b4a9157))) (q (q (w 0x295c35282f509f6 0x292c1ed85a70b8a 0x143c034831305e6 0x190446c829d153a) (w 0xbcc52583db0b4e 0xbd628780690626 0x22ac3ba892b0ff9 0x8743a583370356)) (q (w 0x1fac3c782f50426 0xbcc52583db1056 0x20f428780690626 0x1fc39d452f8fae) (w 0x23c41418a430eea 0x14bc14d822d0222 0xc4c2d386230c82 0x832088c7d705e6))))))) (q (q (q (q (q (q (w 0x8b63ba81ab009a 0x13dc189812d0dcd 0x31c38a822d0426 0x268c3ba87d70596) (w 0x53c0a984fa845b 0x1cee58988ea8a5f 0x32b4286812f149d 0x3a433e82ff0ee6)) (q (w 0x38c07787550f26 0x19f60e482e51086 0x1ba23a5c047175d 0x2dc51246e981c2) (w 0xabc09f87a70f27 0xe2467548ab8e6a 0xbf43aa87d51086 0x1a243fd82fb05de))) (q (q (w 0xa9c2118c210c6e 0x28945378873196a 0x2dc41387e90f1a 0x22ac39a813f0f4e) (w 0x117401b87fa918b 0x1f5452e8aa091d7 0x1cd409f87a711d6 0x22ae46288ab1082)) (q (w 0x2dc3d3829f1449 0xb62462c735027e 0xbbc0ea87d50abe 0x210432685bd0abf) (w 0xabc153845f120e 0x21cc37782990556 0x1fa43c68a2514de 0x4fc3d380b7104e)))) (q (q (q (w 0x157c34448eb9032 0xa6415389070c6e 0x289453786ef196a 0x2dc41387e90f1a) (w 0x2104211813f0f4e 0x1cd44758c21084a 0x108e46287bf1156 0x157e10c82ab1991)) (q (w 0x51c07380310211 0x17c07f80c49157 0x2c2c4398017082a 0x3fe0a388ab08ba) (w 0x16d421480c90b59 0x1f438340c9853a 0x11bc4398017082a 0xbfc421845d124a))) (q (q (w 0xa6417580ff0eaa 0x20a405b8423144a 0xdc3d38aff14de 0x1d5417d80c90f7e) (w 0x170c211882901fe 0x95c175829910f6 0x10401f8a2514de 0x2dc2d384350ff6)) (q (w 0x1e3457f821d0fd2 0x2cea01bc7a7104e 0x16d44638a13017e 0x26bc41d8cc5031e) (w 0x95c01b87d505de 0x10401f8a2514de 0x2dc2d384350ff6 0x1e3457f821d0fd2))))) (q (q (q (q (w 0x191201bc7a7104e 0x29fc224845f00de 0xd1c06a83a306ea 0xfc43d86790faa) (w 0x169c21a87fb0082 0x2bfc10e87e9016e 0x1f63d388270f1a 0x180c0ab818f19e5)) (q (w 0x284c0378448817f 0x2fc5ba85b90193 0x19e427783a306ea 0x2fe377890710f6) (w 0x202c4a982670075 0x284c045808d0f7e 0x108c57f80b701a6 0x13d422340ff9032))) (q (q (w 0x118c06681f90a56 0x55c180818f032a 0x21ec33c80bf1076 0x95c377890712ee) (w 0x10401f8a2514de 0x2dc2d384350ff6 0x1e3457f821d0fd2 0xb1431987a7104e)) (q (w 0xc40d0407d80fa 0x74417d8755028e 0x2bfc3d38a6f0846 0x1a241eb8acc817f) (w 0x23cc2308cf3191a 0x1f40c782ad1896 0x21ec34380bf02ae 0x262c49486ef120e)))) (q (q (q (w 0x29bc12b8cb50c6e 0x1042dd8819144a 0xdc07f89b90c06 0x169c21a803f0ff6) (w 0x2bfc10e87e9016e 0xde3c687a7104e 0x21ec33c80d30191 0xde01b871280fb)) (q (w 0x2fe01b80f70ee5 0x291455385df01e9 0x1e9a064c46b10f6 0x258a07fcaff14de) (w 0x108c0a280bf0e96 0x1c4c07f80370ee6 0x1e341938606806f 0xb2414140bf904e))) (q (q (w 0x169c31180851426 0x6860a0873e81ff 0x20a42014301806e 0x10a605b8a128847) (w 0x1dcc063807f15fe 0x301438944f581d2 0x108c01b4607806e 0xa3c14387be8847)) (q (w 0x59c03f80b70456 0x18cc67b82de8c67 0x1dcc2cf803f0422 0x188c30382130846) (w 0x71c03f80b70b4e 0xb7e57f84f5006e 0x1efa211c29f154d 0x2a9c10982a119f6)))))) (q (q (q (q (q (w 0xbcc01b80b712c2 0x9d227ac7d51086 0xa4a13ac077057a 0x98449142bd8576) (w 0x292c12d8aa684c3 0x1f52303c69712f2 0xdc05b8c1b11e2 0x2f2c243463395fe)) (q (w 0x20ec33e8ccc8c8b 0x209c3f48b530a1e 0x1b9c17586db006e 0x18dc4218b1b0faa) (w 0x124c57f80b7196a 0x19143df467d8ade 0xdc33e88411492 0x1f5416f8cc90532))) (q (q (w 0x32d431b88431636 0x20ea16fcaff016e 0xdd45c482e519b6 0x11742c78c5f01ce) (w 0xb7c4c788731032 0xbfc58d87550faa 0x32d431b80371086 0x1b9c17586ef0d4a)) (q (w 0xda16fcaff016e 0x2dc37382eb1856 0xab4447467d95fe 0x95c41387e90f1a) (w 0x2bfc05b8cc90dce 0x1d5423482fb15d2 0x21cc16f86e70cfa 0xb7a17dc0b715fe)))) (q (q (q (w 0xf441fd44698b52 0x27c1a3880b08da 0x1dcc2438bcb00fe 0x1cd40ab83010cb2) (w 0x292415782ad0f7e 0xbc417784691082 0x21cc17d87d512c6 0x245401b88270f1a)) (q (w 0xa6437382570dda 0x162457f80b71992 0x27c40542fb85be 0x2bfc05b88710836) (w 0xbec16f8ae90926 0x16a4243884085f7 0xa6401b82fb1796 0x2bfc05b82df1992))) (q (q (w 0x1efc5248ae885f7 0xb7e16f8aff05f6 0x84c01b8cfb090d 0x2fa17dc84105be) (w 0xcc429488850a52 0x2bfc17d87bf0542 0x32d431b86ed10ca 0x21042c482df016e)) (q (w 0x1fec61f8712817f 0x16a405f42fb806e 0xc060c18486817f 0xa6c3ea84f50e91) (w 0x60c3198ccd0f7e 0x131c27e88351076 0xdd40b38a110356 0x1441d1820f041a))))) (q (q (q (q (w 0xbec3fd871306a2 0x2fc42185270a52 0x209c3c682df0426 0x1bb434a8aff006e) (w 0x1bbc3528cb50c6e 0x79c4774037816e 0x2a9c164888c817f 0x1645d142df9426)) (q (w 0x11a644088ec85f7 0x82463880bf05c1 0x87446740bf8306 0x115c55f82e488db) (w 0x287c27d83750356 0x149452f44938a1e 0x13d637788931866 0xda27ec54b1495))) (q (q (w 0x117c497463397ce 0x354c07b895c8cb3 0x7c4168467d8d82 0x216a34bc23517be) (w 0x1c1e23a8471085a 0x28ca389c41d0de9 0x1af4490473586a2 0x1d2e07589368e7f)) (q (w 0xb9462381e70561 0x1d564408a3116fe 0x12438a47738ffa 0x21bc36d8aaa8f1b) (w 0x3123d3ccb51486 0x69e1b884ed034e 0x31c467d82431019 0x35417982d289db)))) (q (q (q (w 0x8d414d87aa8f7f 0x12451c47d58322 0xe2458584528fd3 0x1fee4a7803688a7) (w 0xda1e2c3c5006d 0x91401b42438486 0x158e2b18036848b 0xda2a1c543006d)) (q (w 0x129401b45458a8a 0x12ae29684aa894b 0xda29dc53b006d 0x14b4125453f8a7e) (w 0xf2e29683ca8497 0xda1e0c3c1006d 0x14b41e443c38786 0x91e12380368793))) (q (q (w 0xda2b0c561006d 0x14b4254480b93ce 0x203650580368953 0xda40cca83006d) (w 0x2b5c01b48279476 0x20d643480369053 0xda41dc867006d 0x2b4c01b46d18da2)) (q (w 0x210e2968b009083 0xda423c847006d 0x2f1401b486794b2 0x21c62968bd690d3) (w 0x2c42442cbc1006d 0x2abc01b488f8a5a 0x23165c980369157 0xda475c52d178d)))))))) (q (q (q (q (q (q (q (w 0x317401b48ef9566 0x1b26364803691e7 0xda4a7ca35006d 0x2ec401b495d9666) (w 0x25ee63d803692c7 0xda241c483006d 0x327c01b49c9992e 0x282e539803693cf)) (q (w 0xda508caa3006d 0x2dac01b45478a8e 0x17462e88036946b 0x228251ccd5b006d) (w 0x2e5c01b48a18a5a 0x291655680369477 0xda527c52d17d5 0x14b41484207840e))) (q (q (w 0xa2629682888523 0xda400c52d1001 0x228c01b40f981f2 0x295e58180369147) (w 0xda42dc85b006d 0x14b41dd45a58b4a 0x281650280368777 0xda133c52d04cd)) (q (w 0x14b45784a5997d2 0x306060803694c7 0xda532c52d19fd 0x14b4579417b82f6) (w 0x24ee49d803694d7 0xda0d2c52d0349 0x14b43504a7396ae 0x23d647a80368d43)))) (q (q (q (w 0xda3c1c52d0f05 0xe2c01b47998f32 0xdb61b680368717 0x200a26ac4d5006d) (w 0x133c01b452d8a5a 0x10ae2158036899f 0xda2c8c591006d 0x1c1c01b480393b6)) (q (w 0xde27680368e0f 0xcca276c84b1785 0x16d417782cf03a6 0x190414e829b04f6) (w 0x6cc16c42cf8b8a 0x100a4edc7cb102e 0x2ef447583c519c2 0xe2c0f44a7f81d2))) (q (q (w 0x33bc5c586b7189e 0x71c5bf88eb00a6 0xd2c101838e8717 0x5244b98b8b096e) (w 0xbc5de838b14fe 0x3a449b82e501f6 0x14c5d481c700a6 0x3a40e382e505d2)) (q (w 0x355c2cc8c7e81f7 0x272c201882d062a 0xc242d481db0032 0x29fc17580fb0a7a) (w 0x14c0e382e516fe 0x252404e80e9177a 0x894111816481f7 0x14c0e58b8a8293))))) (q (q (q (q (w 0xc2606e89468407 0x31f21c5c8570e09 0x12740bb438f8052 0x1fdc3fc81778dde) (w 0x2dc19b4599816e 0x1f4c44a87d092e7 0x1a7c12f8be094ff 0x2a0e2d385c50462)) (q (w 0x28f2547c4db1865 0x276e0b3818313b6 0x1f4c3e88d450f59 0x2a7622f8c6e9523) (w 0x2a72550c13f0cf9 0x3324553887305da 0x2a8e361855c953b 0x2cea555c2351119))) (q (q (w 0x76c3af4aad846a 0x1e7e64c879e955f 0x23404985a110e5 0x76c37945a18f3e) (w 0xc3e0f3830e8de7 0x1a559c22b0a89 0x296c58c400794b6 0xbcc5534abf8de6)) (q (w 0x2b063d686f30f86 0x1152565c3811145 0x12946664acf81ca 0x21cc2b98b5295a3) (w 0x15ce65a86db0dd6 0x15cc569c1951a31 0x1ac43738cc90a56 0x8b41684573996a)))) (q (q (q (w 0x2b5e09e8756845b 0x20da571c13d0e85 0x1d82573c7d71302 0xac2574cc9b17be) (w 0x341c1404aeb837a 0x2ec3af4af18506 0x243a579c7ad0f6a 0x14c43c436786ce)) (q (w 0x1d420c2c15b030a 0x87442c4879827a 0x296c1f34859927a 0x1054435842d0f82) (w 0x1ee447985490de6 0x115422e85dd094e 0x219c3d843e7878a 0x20342ee834f07ce))) (q (q (w 0xf9e3dc84a7078a 0xf1443480ef08a9 0x216c63183e6901b 0x21a41e285dd085a) (w 0x3bc43443e78f72 0xf9c4bd8590921f 0xf9e406890f0da2 0x16461e28ab51145)) (q (w 0x1a0c16985491565 0x1f0c37987ad05ee 0x27ac23a84730e82 0x76c3af811900fe) (w 0x17142f583c5018e 0x1bcc3dc84990d16 0xc4c2c8845d082a 0x2afc3e142f78f5a)))))) (q (q (q (q (q (w 0x1bcc445874108ee 0x10b44358aaf0626 0xbdc4e485dd00fe 0x17ac32083c50f5a) (w 0x1bcc3dc84990d16 0xbde2c8845d082a 0x21ac03f80070e41 0x113c1c889c9085a)) (q (w 0x19043d7877b0f6e 0x126434585d70bd6 0x117420a86f30f72 0x76c656875f0b22) (w 0x1e1e282f7146e 0x129c17bc88113c1 0x1c1f383c5152e 0xec400840078f62))) (q (q (w 0x6ac5cd828087cf 0x187436b8caf0652 0x8d44c588fd0dda 0x164607488ea889f) (w 0x1a9a2ebc2ef1241 0xec4244468390fa 0x67617d819c8d17 0x21ea17dc2a10661)) (q (w 0x16345f046a7984e 0x8d41d88a751756 0x203628781768b1b 0x297a43ec21d04d9) (w 0x3dc386488b82ce 0x27860eb81b8921f 0x2a9a54bc07f14a9 0x2c5c2824aaf816e)))) (q (q (q (w 0x2af43fa4ab38456 0x2af62d48830956b 0x2afe0b182491275 0x1bf43dc85b30e5d) (w 0x1d3c11a80c7027e 0xd1448588cb0dce 0x134257bc0b7066e 0x2dc25c84b71116)) (q (w 0x34f4409488b843a 0x5cc2d1847702ae 0xbb4177874f02d6 0xd1459d8a5f05d6) (w 0x6cc4458c911216 0x12f425b8a8b104a 0x1f8c3c384bb095a 0x87449d822b0f9e))) (q (q (w 0x58c0ae80b7066e 0x238401d488b82c2 0x2afc57ec4b70972 0x1922445c88b0b52) (w 0x20b418086cf0532 0x58c4708c910b52 0x12e40b0815d096e 0x255a55fc88b016e)) (q (w 0x13da57fc2a10836 0x1bf43a7870d01c2 0x58c0ae812d027a 0x31bc5244b0182c2) (w 0x255c557842105da 0x2dc3f18787095a 0x5740b18b81105a 0x1c32581c16104ee))))) (q (q (q (q (w 0x57437e8aa110ae 0x2c0a583c16102c6 0x16a457e4b038b52 0x20145838b030f72) (w 0x16a44164afd8f9e 0x1c32581c0b715fe 0x4f437e874f0c8e 0x2afc3dc8b03025a)) (q (w 0x2bf40b0816302ba 0x17541648baa8c8f 0x117423b8c911026 0x1af40b385a309a2) (w 0x1bb452f874f05d6 0x12f425b834515ee 0x57410e84bb0972 0xcdc0d9816102c6))) (q (q (w 0x16a401d44d1816e 0x12fc52f81710f72 0x2dc19b81b3043a 0x2afc5f187f4957f) (w 0x2a2c41284d1100a 0x1f3c25d84b70c8e 0x181c66044d19116 0x2dc3f18787095a)) (q (w 0x2ad441246478442 0x2c6c23088130c8e 0x1f3c1a584b70402 0x5840ae84d11262) (w 0x1b643d3434b82c6 0x1343d1881308c2 0x134449882f3016e 0x4fc39786fd025a)))) (q (q (q (w 0xd2c386813d0e9e 0x5743e785c70c6e 0x209236cc16302c2 0xcdc10e8af7109a) (w 0x24c417980b70db2 0x5840b1815d09a2 0x14c48046d98f9e 0xcdc1a5812d0dfa)) (q (w 0x1d3c49d822b1216 0x118423586371026 0xbcc05b807b196a 0x58c0ae84d11262) (w 0x14e36c87cf02c2 0x14c4128ab31275 0x24c425d84b70db2 0x5840b1815d09a2))) (q (q (w 0x26943a740538f9e 0x4fc09e86fd0e5e 0x6544bc434b80a6 0x33043738cc90a56) (w 0x1f8c3c384ad0c8e 0x143c05b8cb50d62 0xbf41eb868889a3 0x1ec546887316c6)) (q (w 0x1f8c3c384ad09a2 0x1b6c31b834b07e6 0x12dc02d8825196a 0x2af405b80530976) (w 0x2a4c52444d18ade 0x14404181890f72 0x12e43fa870d167a 0x574268882d016e))))))) (q (q (q (q (w 0xd2c25b816102c6 0x191e470808289a3 0x2cf441680831701 0x21cc20a87f50b0e) (w 0xa6425c84bd096e 0x5840b1815d144a 0x2dc26883370696 0x163c569852a8d13)) (q (w 0x8743f18787095a 0x1ac41a58a2514de 0x2dc2688337196a 0x168c41846d98d12) (w 0xbac344845d0db2 0xd2c268833714de 0xd2e05b84bb097a 0x29bc3dc8647066d))) (q (q (w 0x1d3c416813d15fe 0x168c175830b0b52 0x12ec25c84bd096e 0xd2c4968053016e) (w 0x13460ae816302c2 0x2a9c373825b18dd 0x2dc3f18787095a 0x5840ae893108ce)) (q (w 0x2c0422e84d102c6 0x12dc02d88251496 0x204c02980b70976 0x1174268893108c2) (w 0x16e0b1816102ba 0xcdc537890f0df9 0x11ac3a780b700b6 0x57422e84d11262)))) (w 0x2dc16302c2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(2,1805979736741134342),(3,986406528108871734),(8,12619041175976855396434),(9,108202698242202386500862036),(12,1277980),(25,269903271019497643369119965224),(26,13893214353),(27,571983915489844507729067917342),(29,16644882615),(41,1876154),(45,15368691772),(46,6493965560761608634401),(52,68726725247035),(58,11745411121),(61,563008783467921468),(62,3357640721874572009491),(65,126456119107616),(76,118477903405421912725274630),(87,4612231017211466842174),(88,846781213374394259776169328646),(90,127007485706326),(91,63),(93,3357586677029776121870),(94,7969808679346279465096),(95,69823841746828046554751146),(96,12550856818),(100,20771215838526501430868587001634070554),(103,3689758678595844456477),(109,34457706651298201522634779),(120,544759510679549847462653173908),(122,3166841946426044110890936057734487742502641690),(123,10671595665),(124,995415378846400626),(125,118210050777247),(127,153523003167104309697983012889),(128,14832607381),(131,138553096519773),(133,544757697290793402271590973580),(134,1116994972370288697),(136,9150639005135713271863),(138,1753174),(140,10551816850933027127318),(141,10551816850933027127310),(142,10551816850933027094542),(143,10551816850382935736334),(144,2842686),(152,284756435538732513787516280861),(153,6899870500373311791134),(154,409875398000893977),(156,138552290803773),(157,138551015727197),(164,1026919682966675601),(170,13578425000093626638381),(171,14905419600110310195234),(187,4243237584543737692202),(188,10847144907794660253702),(189,842273745968218226),(194,8670789469293285531807),(195,69521389070625237620080840),(201,1441184320109928477),(206,74961924229800237919944863),(208,96217939026073),(210,9334894774494520754291),(211,74961997971732838896312468),(218,19949416053143706691321862),(219,1342130966160048171),(220,1342130966965354539),(221,842269349196734606),(237,12215115830),(239,8356662278288005361756119012466717),(241,1693419988130259031),(242,1058470170803470504),(244,138554237534383),(245,1585333595462623264),(246,16913375373),(256,68725651234848),(257,1058472368484507807),(259,1139528917520367730),(261,792729752825872427),(275,12148154542),(278,52177229451551811489398441050619756571),(285,163425616602537183590800834566),(286,11289920813158069854226),(287,34456821090472030252523526),(288,37782289562225833249341471),(289,100617462112370),(290,102816485367922),(291,102816619585650),(293,100067639189619),(294,564564738509565222836507885708),(300,32438814507037),(302,1121499123901980838),(304,8523229028602338467990),(305,66497783087353573571510412),(306,123616354679162591376637986),(307,9187514494831434080371),(308,1139531116678127770),(309,103366643761295),(310,11142297321521979711530),(311,747786512751789650465547075598),(312,1121523315976298665),(314,75264635128894884081279129),(324,8080520683831348682867),(325,7464223872398003729398358012690466),(326,10551803340134145040398),(328,1067473522573025395),(337,93696215596104448922165270),(344,113811266068650),(345,126454441230369),(347,1441184320109936669),(350,1121496924475826326),(352,62567150450249943745183770),(353,136351858475181),(359,589433529093255469902198100119915325505559),(360,1414163272303001642),(361,1414163272303001626),(362,1414163272302936090),(363,1414162721943142426),(364,166029410254886),(365,129207784661167),(366,8412539555311223431340),(367,18740527172059267785285654),(378,20771621588241142702370563892550434850),(379,129207314825423),(381,11806461176817912307744),(384,100617059360889),(388,96217939026070),(390,720655664368648241),(391,1135011022429913265),(396,1117019716349010086),(397,63145347823026137274167280543772074015),(398,129208053096635),(399,455617245100933824002987909146),(401,16926990787607296603275286),(402,129361814882669232803545114),(416,216060746432578),(418,3959816221),(419,409860003831472150),(421,1876183),(426,179226167271430),(427,179227241013254),(432,14698537135),(434,32040223802814887383883816),(435,127008157278374),(436,71946493676244855658828510660783128590),(438,8671010171516301705330),(439,71334740847996841953042572),(440,16644907145),(441,39216931959250222242361188026669957256),(443,22146662475),(444,22146793547),(445,8523422703179605336206),(453,968387181327671449),(455,990895283591422100),(460,1819518574713471015),(464,113813011087375),(469,3689758690142327160838),(473,2940990),(476,12470404365078758055954),(477,1135043459364593779),(478,188030850195478),(480,118211795902578),(481,120410819158130),(482,120410953375858),(484,117661972979827),(485,119860996235379),(490,20771641873126626432625259737969393698),(492,562998336094142493),(494,10604478497),(495,102814941667361),(497,990894732963119137),(499,103375185372156891413282903),(500,806229552631603247),(503,252227420206399502),(504,73752592536779443454320793),(506,3394610784961363705887),(508,1540279456911474758),(509,1540279456911474710),(510,1540279456911376406),(511,1540278906820018198),(512,977399330801049742),(513,1026923531123024026),(514,4612231004563861405727),(517,972895727079022663),(527,901317066686981957298669576224),(529,279256165937053721),(531,36271464338121268625162264),(532,17594266632214),(533,968391028141899890),(534,1121521666105204940),(538,8782530966338077492384473463119886),(539,136354006221005),(540,138553096110173),(542,563008783870550058),(543,130872972157180921396854798),(545,1558296054712647754),(546,12765664863547799822362),(547,1558296054712582170),(548,1558295504352788506),(549,9298217483321558515866),(550,534846318737317434148089176200),(551,433321934859509808119773667354),(552,4026990623),(553,8412701701392563765405),(556,986403780672307293),(564,113811198836895),(566,1360145915297783822),(573,96723215973969593140379680),(575,1441185969646010415),(576,96720965439677298788204576),(577,986407080079573106),(579,15436537977),(580,1540278906819895321),(581,1139539912234213546),(582,463901001343385614),(583,12618469225971206258775),(584,8296213655892576266989453028089870),(585,940943845724080294949532033122),(588,193520221224992),(591,194620672491619),(592,194621209362531),(593,194621209395299),(594,129208120270962),(595,15705358563),(596,15436898419),(597,15705333875),(608,1135036313881641003),(610,1612345298024603689),(615,571996610391591634844800704626),(616,16980418780),(617,76170370343943074310643744),(618,74961555222847426533965938),(623,13208413748962376736809),(625,247607957310063223078939590662),(627,1139535512979595432),(628,120409074057391),(629,75264635318065311360942248),(630,11142617126024729903118),(632,819742001720664094),(633,129207314800655),(634,284759156212289098495287443494),(635,788217906391629969),(636,199027308986435),(638,4612231017211399487548),(644,1058470170803388525),(651,307042076882518938999410982946),(654,138554371817644),(655,626466576730762747728709083290),(656,138554371571884),(662,1666451723256750181),(663,199018853261347),(665,127008023109647),(667,129758144340138),(669,134705409581170),(670,139100771704989),(671,124808731189362),(672,9298275971831859372064),(673,134155586650226),(674,134154512908402),(675,1017933376915914866),(682,517290344743233387602987361946531306872866),(683,932341340804661275),(684,13724918087124272185396),(685,13724936101522781667380),(686,921139219441970303187357696050),(687,279249018171949081),(688,136905641074802),(689,136905640812658),(690,972895730905170071),(691,9335169515515353694236),(692,7505387856700126030729720984199195),(693,1135036313881903276),(694,1135043461982617780),(697,2535583483430102645377476526882848),(698,1135036313881780394),(699,206716307021912),(704,8043600154838469697559),(705,1040455770481967273),(706,1121524412870746278),(710,309519769796358257985093820442),(712,842273197621764211),(714,981897980947972123),(716,8634112167667781435434),(719,279240771163570190),(720,19109680905700217568036093578153558047),(722,127243907139973097386860582),(723,3539006),(726,1751936541212688390),(727,14698537102),(728,1769950939722170374),(729,824246153520562329),(730,14315123789751604543522),(731,2312442301262406305528384630046738),(732,1823994135250616326),(733,1842008533760098310),(734,15089887040847405711394),(735,986391685037899935),(736,15436308582),(737,3514655),(738,3547451),(739,3383355),(740,3186959),(742,203417369329699),(743,3318031),(744,76473598062703732787036274),(745,66524144853024),(746,111829881547431942942285874),(747,33798608172834084806772845579677294219875745857570),(749,34088149114895),(750,120410617782426),(751,3514653),(752,3383583),(755,14508844000472858901004302),(756,113810192195741),(757,3547423),(758,14499591230488700059682),(759,34456821090474779031592966),(760,14794739135668052885538),(761,3187043),(762,3187015),(763,113811198918822),(764,3186983),(765,111230326025554212321706032),(767,3186987),(768,8117414156033902870561),(770,3350827),(771,8295815045245809851219340507234336),(772,1116992773749678110),(774,1116994974383554617),(776,3547439),(777,282280554095039643588122443794),(778,930968390707639553604299948098),(780,3383607),(782,3449143),(785,3547447),(786,104579721136929293720051738),(787,3383611),(788,1058466322848276639),(789,792729753094307879),(790,927838289792172168),(791,13208332681418425950255),(792,2515266397298923014271456770277404),(793,1058472919313989746),(794,87421711728785),(799,94909974701381909530165295),(800,3547457),(801,3219787),(802,828762948495392889),(804,6863017558368784269427),(805,222657816199234),(806,224307083640898),(807,3318087),(809,3318091),(810,3763455582896457400326),(811,3187019),(812,1747451637243011138),(813,32946549336235423377457186),(814,10551929453568162258970),(816,3187027),(817,26296202859679909463449626),(818,9150512885652234158112),(819,11806479223651947700256),(820,792356586586802898517040226336),(822,3514711),(824,37782879916585186134188064),(825,3383643),(826,27506087995559712257204238),(828,3514715),(829,37480390175752495332605980),(830,10200817688),(831,396364600662482975),(833,284753715123569972545816076314),(834,2312442299146564760276648040136722),(835,3514721),(837,12618090910408098897945),(838,138550948626493),(839,1135043460169924701),(841,968374535870193809),(842,3449191),(843,6369444173129812637842476311650351),(846,36271648864090106494255138),(847,11585037196439035723823),(848,986405979695562867),(849,14351864157160289329175),(850,3481963),(851,391858252256100374),(853,10884029392041627942946),(855,13825720353),(857,4464634542775094149168),(858,11142603614676092059695),(859,842269349196808334),(860,1139531116342124698),(861,3416435),(862,3449203),(863,9298140883638609731611),(864,10201727009),(868,9335079442422019866738),(870,13872514559911175979064),(871,544992185599639608),(872,124259646742642),(873,9335079424828693086362),(875,11585073225236054728730),(878,8412701696994047139994),(879,32989308600346),(880,1040450275608436886),(881,3367551376800435427685103380448792050972033058),(882,136350046027809),(883,34088887386144),(884,986406526565720217),(885,563013732344234046),(886,3440702),(887,3473470),(888,463924642387050534),(889,12214255649),(894,15369224225),(899,616563963442912835274760495218),(905,83572548116567),(911,644071375254183978),(916,1026941125456887965),(922,113808983547975),(925,3568255355678995814374085643310471410817900550),(926,8523413693231168676015),(927,4694475664285441633123424192337446827991564322),(932,2535598340524258100388636762972194),(933,120408268603551),(938,9150517408498885935224),(942,1139531115805270173),(950,120960977576123),(953,1116995523670524024),(956,86441553801713007995387935),(961,94909974516707936260407322),(966,136351187067000),(969,3758481440),(970,8486322015906839584791),(972,1058466323385000050),(973,13577920657415480377392),(974,1058442131243597990),(975,4243161012903638188054),(976,14430101705),(978,783705504160907296),(980,202317388120111),(981,52174349017582079009859655311515041832),(985,11843327642267988451354),(991,11585118278274758623263),(996,1117010367815032890),(1002,52174531574135881641439197620817240110),(1012,7453272829182474403985),(1021,1062978720179241074),(1024,8523413677836462268531),(1025,8671010163818981802098),(1027,963870386419859479),(1029,986406529451376754),(1030,4612203991215320317994),(1031,1135024762164027481),(1036,9298276030116244635762),(1040,8633639236378512752680),(1043,1058448729051447410),(1044,1139534964968824946),(1050,1058473471284658290),(1053,9335020892325443477618),(1056,1062978720179503218),(1057,8523377665534265466995),(1059,986407080079966322),(1060,109415424415380112696762410),(1061,11678122033),(1063,196819561537571),(1064,37782289436121743336136726),(1065,129207784661199),(1066,15839617231),(1067,968370137823649937),(1068,486445938387574816),(1069,571997215002210520882378014834),(1070,10551947470165694996502),(1071,86447346669393529881427990),(1072,113813010899089),(1073,2066251526631850164238),(1074,3449209),(1075,8080646800015688802418),(1076,8338914727845095194738),(1077,1026940026482163865),(1078,3383599),(1079,414381199000584218),(1080,8486340044054076768371),(1081,50583440965664),(1082,680077632351952946),(1083,8486484160886587252763),(1084,126454307012641),(1085,3506238),(1086,1360143716006092842),(1087,4612231017210124419128),(1088,1695899),(1089,1035941726299537583),(1090,1017933926738862194),(1091,3088695),(1092,13893189647),(1094,279253966913945622),(1095,837770147146154099),(1096,544999332492329016),(1097,3481959),(1098,4243233078742872473638),(1099,544999333499174974),(1100,1058466873409683663),(1101,927827291320025150),(1102,1058470167984726170),(1103,127008023109834),(1104,9150625516333104226419),(1105,990912328974811250),(1106,1695942),(1107,15503909071),(1108,792356587177355422850800287776),(1109,9298217486069330952306),(1110,10551929453568162258958),(1111,129206509478030),(1112,1058448728514674830),(1113,113260167143483),(1114,8458388797232750554108603306311706),(1115,175925618925600),(1116,113813010628679),(1117,13892698183),(1118,113812742332561),(1119,13892116495),(1120,1053955566462165035),(1121,108205613165563492789141574),(1122,1121520564580032626),(1123,117570471193471488694116358),(1124,12618090908207934595091),(1125,481918149437284378),(1126,9150404802557564420126),(1127,11142315338119512449038),(1128,2170465435547780508135207559380998),(1129,8043618185727237677083),(1130,968374535870169230),(1131,1396182408629731366),(1132,1441220604195176496),(1133,1657391190573965353),(1134,1117005960976916512),(1135,2629947),(1136,1044962122311065775),(1137,282280554095039643588122443799),(1138,968361891486441617),(1139,129207784308911),(1140,123617129618055172626784290),(1141,842273197621723251),(1142,932341340871843994),(1143,9298276030114096889970),(1144,1441220604195176480),(1145,1099002568590942322),(1146,8154429267762761384050),(1147,247607957346974727824092749850),(1148,1116978479696125980),(1149,1116981228945514616),(1150,3416379),(1151,1292566082363932698),(1152,986376289995956366),(1153,119857371365409),(1154,1630427866859126826),(1155,3481903),(1156,128653464518689),(1157,481918149437308975),(1158,3209985700644386029599),(1159,810742502202269853),(1160,2810167),(1161,119857237147681),(1162,3449175),(1163,26297162157928485549760526),(1164,3088727),(1165,2547999),(1166,34088887451696),(1167,463901001410535438),(1168,4125806661722910743014263376384913609589063714),(1169,1040432131183337622),(1170,1139536064883155144),(1171,1117010367546597430),(1172,3416445),(1173,932341891634380959),(1174,963869287847886934),(1175,213311967363138),(1176,1135006073687965820),(1177,64473683330875471024555292341729280034),(1178,93694961032858202682998803),(1179,96218006151322),(1180,96723215838844012133318711),(1181,15369388146),(1182,175925887361056),(1183,12617998514),(1184,4612167954169078341664),(1185,113260369141806),(1186,10671480878),(1187,96217939001494),(1188,102816082550934),(1189,1062978718233223343),(1190,932341340804694166),(1191,1099002566443196530),(1192,3416411),(1193,127008023109774),(1194,118211393167502),(1195,544983937584660512),(1196,1040432130981970062),(1197,963884133134033071),(1198,1121511768487010418),(1199,8634112156672665083962),(1200,68723436552224),(1201,1017928976990388338),(1202,8634112154473641828406),(1203,138553297944777),(1204,1135035759427665981),(1205,118208171581473),(1206,1612355193964904486),(1207,8633787858466026315806),(1208,1035927979517403175),(1209,1425454),(1210,8486434619096563007647),(1211,3481969),(1212,15089999657227509891106),(1213,120410953048178),(1214,7932820615056996901009),(1215,120410080493651),(1216,91277847448039477437923375),(1217,8486484158686758821927),(1218,103366643761203),(1219,93698687838145130294239270),(1220,544992735422562360),(1221,3407934),(1222,13892837526),(1223,562999987106463776),(1224,102264178425886),(1225,9298275992726473170974),(1226,91277847263391892178780174),(1227,1819512527466627115),(1228,1117021357562339383),(1229,2213825487468602064910),(1230,102265252978746),(1231,136349642858551),(1232,18740564079054366466899994),(1233,9150639005139001606187),(1235,108203325485547936780050479),(1236,12765556771658043711519),(1237,1058470169864003759),(1238,15772434587),(1239,129207314800782),(1240,15772434575),(1241,916146359274931756155043266610),(1242,104576326557677776622018591),(1243,1121523865061097589),(1244,122406174417886809864421391),(1245,13893189807),(1246,13651108582383788974135),(1247,9335079442422691348680),(1248,118211393175753),(1249,2029367053930090143766),(1250,517967838720802866),(1251,93468018327601),(1252,8412701704137785655410),(1253,96218677321870),(1254,806207561795256382),(1255,3416427),(1256,13355960682153647882282),(1257,1121523314097250473),(1258,1026924631440031901),(1259,129207784546474),(1260,136353266737207),(1261,747786514412194790885234630746),(1262,556754126814229462107722296951594960650274),(1263,103366643679391),(1264,1342132619454136363),(1265,1711436585058926652),(1266,972895730905194646),(1267,1139534963089514610),(1268,103366643785885),(1269,8412710711340798935190),(1270,113813010899103),(1271,118211594494102),(1272,3023159),(1273,113810192195726),(1274,1693488158186733624),(1275,129204361674911),(1276,1135033560404377661),(1277,1035928531555958934),(1278,13892698187),(1279,87971601793169),(1280,32438948806682),(1281,1540297598853333062),(1282,842273747041992818),(1283,119311374598343),(1284,127008023109791),(1285,1121520564311597170),(1286,129207314800838),(1287,68723436568618),(1288,9335110974215340597362),(1289,279240771163602966),(1290,522480785270915134),(1291,50583440965657),(1292,562999986703908926),(1293,14765744338),(1294,11806479191216153165853),(1295,1630371791766306890),(1296,3691380761),(1297,1040449725517127830),(1298,34088618942496),(1299,477422794469163014),(1300,1139539913509396685),(1301,1139539913509298381),(1302,788217356233130129),(1303,932332544308986001),(1304,113811198918825),(1305,113812742193227),(1306,1058472919582457970),(1307,120410617757883),(1308,1058472919582482546),(1309,1099007517198532722),(1310,12483674158),(1311,720662261774008456),(1312,126455716888743),(1313,32989308665882),(1314,76170997591835662578040946),(1315,783705504160874528),(1316,66524144861216),(1317,563013732276879420),(1318,113810125045910),(1319,6863017558368448749683),(1320,18740527136023323940724762),(1321,2435177402005425610758),(1322,87421510402081),(1323,103366643867762),(1324,1058473471284396146),(1325,136351656902713),(1326,68723436544032),(1327,279249568330498086),(1328,129758144356527),(1329,8670811987840037240947),(1330,916146359718113035518802288690),(1331,986391134678106271),(1332,824246703410585742),(1333,842273197286178931),(1334,1612355193965133894),(1335,4026916896),(1336,1121523315976364201),(1337,1121520566325100658),(1338,517946946456313882),(1339,15772434639),(1340,1058472916629209118),(1341,94904624852840169098043423),(1342,1139539913039143069),(1343,579425458482892557694504747046),(1344,1058466873409683661),(1345,34760565286481620881547311),(1346,11437373169657520209951),(1347,2515318406800500533300446072651808),(1348,544992185666748472),(1349,15839617250),(1350,563013732277125182),(1351,13208413755560050876454),(1352,7261682063565781206096727329161263),(1353,91268995072049),(1354,932333094467453073),(1355,87421509443607),(1356,1441182120482701337),(1357,8117288054694580748433),(1358,2028466292051120262599944521924640),(1359,2515318405289453939229558491676706),(1360,1245217),(1361,990463861641951598581708652594),(1362,986375740105826446),(1363,34088887451680),(1364,846781213374394259773753311238),(1365,4243030392569445408790),(1366,4243233054552609906714),(1367,4026990624),(1368,1135036313881903306),(1371,11806956639297510801440),(1372,14698537119),(1373,37782953631503886464647202),(1376,9297996782740024262710),(1377,931043344219167655751412285492),(1378,1139536064882999453),(1379,1666456664415027250),(1380,66194370617440249982484502),(1381,8670960626972464095346),(1382,1711436585663029340),(1383,120960977617053),(1384,9298217486068189880434),(1386,3506207),(1387,136349911810081),(1388,972895730301067417),(1389,3367551376800435435113348226649338853659590690),(1390,129207382007995),(1391,129207382007965),(1392,1378133375638200343),(1393,102265050841121),(1394,129207784521915),(1395,6125901788082387373775800200724527),(1396,767579045237236939775961128998),(1397,113811266068653),(1398,127008761258150),(1399,1135043461982617789),(1400,6288274916705013683695291581448232),(1401,539798078894364325772527927310),(1402,93698355346359405259448351),(1404,129205234262173),(1405,123615100291544634567647238),(1407,544983387828838432),(1410,118761684885527),(1412,2351166),(1413,1026942225773822109),(1414,13651113095329265180691),(1415,8560329705972183711912),(1417,1441184319908610073),(1418,1121521666105114777),(1421,1441220604195110944),(1423,103916131229862),(1424,30225285546890752019488808),(1425,914318695018365064),(1428,65288746528717261354746001),(1429,103908010033200),(1430,129758144053347),(1431,130306826453197),(1434,282280554205729115229634494482),(1435,136355079848117),(1436,932332544577454225),(1437,481917599077490714),(1439,1040451924875927757),(1440,113813011087505),(1441,58280827846731),(1442,1612398075321311330),(1443,1441220603389673501),(1444,15772278926),(1446,13893156879),(1448,262473513614047507931055063074),(1449,7707625170669437038700102800842818),(1450,15772278929),(1452,990912328102273183),(1453,11806479223652149010464),(1454,846779546095444138),(1455,6973711533054328791094),(1456,1058448728716075162),(1457,114859759342597480827494432),(1459,103366643802266),(1460,1558314196654506058),(1462,139100435710006),(1463,7896026206101379940494),(1465,14315123789751940145186),(1466,122407096840658888262115334),(1467,2029358041783033077782),(1468,14905419600110645796898),(1469,1058459725644292241),(1471,102816485294234),(1473,2028404384168196360188290884845583),(1474,1139531114798727325),(1475,932345188020830254),(1476,1058449279075868826),(1477,1035927981598785678),(1478,124807925784691),(1482,1040428282691272873),(1484,1058472920723611849),(1486,9335079442422691332250),(1488,1135011021960126620),(1489,1040455773099507878),(1490,255045873673483133110347685906),(1491,6899906535768877908119),(1492,76169300311222052193534094),(1493,4243165518152533000218),(1494,810742502202261534),(1497,120407194779790),(1498,1035927981598662798),(1499,96218408771726),(1500,120407261962382),(1501,12765664862997775466522),(1502,968374536943952026),(1503,1035946125889749142),(1508,120410416210060),(1509,1040432681274695830),(1511,118211393011887),(1512,8523413693780991590574),(1513,1612398074918617126),(1514,1666447868322136114),(1517,129204025663563),(1518,11031603344631304355874),(1519,11437499272096421175334),(1520,522480784197009458),(1522,3039294),(1526,101716571013289),(1527,1139539913509134509),(1528,1139539913509036205),(1529,1139513522210095274),(1531,11437787517865735675935),(1532,6494015110253986848910),(1536,6494015114102747308174),(1537,1053929182612791326),(1538,102816149790865),(1541,1657391190574424112),(1542,1657391190574424111),(1543,113259899199545),(1544,990912328639144093),(1545,1135026963468754974),(1546,8523233530552564129959),(1547,1116992773615460380),(1548,1040455772025569327),(1549,96722736381154319212675104),(1550,136353804386393),(1554,127558851780647),(1556,4280162589091381624882),(1559,10604380193),(1560,65288783476248604570755208),(1562,199018785882147),(1563,13892935822),(1564,11812593819),(1565,1117019716348870822),(1566,1135043460975263849),(1568,824246703410593945),(1570,1117021365884239977),(1573,1585335794418778144),(1576,8412557571359201657000),(1579,111613048217770),(1580,1693419988130259000),(1581,1058449279075877039),(1584,481939041164967978),(1586,68915671624569631903293594),(1587,842260551761535118),(1588,1695915),(1589,1117019716348993711),(1590,136899801874462),(1591,3689727153397983223842),(1592,1040432681274720431),(1593,2312442301564637782956087240310816),(1594,69823878640316744065187990),(1595,11437499272096421175318),(1601,1035941176207073319),(1602,3408030),(1603,1193225992035504769351963476334033625973735442),(1604,8633913996085943459883),(1605,118761685925911),(1606,1837523629521952834),(1607,69518842685763405895426071),(1609,109415424419900207481585771),(1610,9150620988537844391975),(1613,11437373169657520111647),(1614,27586958531725566733702461551460960173513735553030),(1616,396364601467912254),(1617,1441184869798633497),(1620,101708986712096),(1622,1294399),(1623,517946396431958042),(1624,1035914785915191329),(1625,1115127104774112050517557689388554705292091398),(1626,3383358),(1627,1950125162796302374),(1628,1040449725315539089),(1629,9298217483320484651178),(1630,1824026575273435202),(1632,1837537374155546690),(1633,138552290803805),(1635,1002758937318736161087940681743),(1636,34088618950688),(1638,1135036313881764015),(1639,129207784562863),(1642,824254950418817166),(1643,6491138614733418638985928229855264),(1644,123616354679158742280585245),(1646,1693419987324567585),(1647,3357573164031870754841),(1649,136351656837177),(1651,129758144454826),(1652,138553096011869),(1654,1837523629790216221),(1655,1058448728514699406),(1656,297140974715023048830978760738),(1657,6126025544605040431963892701560870),(1658,123617277286604795088936994),(1660,11437526291494759424041),(1662,981897978933895195),(1664,6937208072123024176724667607474198),(1665,3506223),(1668,8043744286519219970071),(1672,136901412487222),(1673,932333094333194376),(1674,6235720156976579199116),(1675,770203506942509192),(1676,37782621630642956943032354),(1677,76169041660440417046806560),(1681,10470162465),(1682,1693419987324821559),(1686,136353267761209),(1688,111829881506892948957519927),(1690,8043185786286806237224),(1691,7416311779893550653582),(1692,126455515504777),(1693,1135035763588415581),(1694,122407096840672632358789126),(1695,65288783422209257534333078),(1697,1026919682966642856),(1698,108203104088588605979025455),(1699,113648177664765879021682744),(1700,9150639005135377129515),(1701,86871888756769),(1702,9150625516330889363624),(1703,708177872841491411418101317646),(1705,10604445729),(1706,136353267515481),(1708,1116994972370542650),(1710,1135043455740772441),(1711,1135024764043100249),(1713,138554170261613),(1714,14020660531782042222652),(1716,8154384211972057055372),(1717,9298140900131283918875),(1718,9298212957725321977899),(1722,9150625516330956480680),(1724,1040455771018895529),(1730,15772278943),(1731,120407261962385),(1733,15772278959),(1734,11584825526706189361181),(1736,9150548929847785488473),(1741,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c09689df0df9 0x2d6212dc05b05d6 0x2bd219bc5bf005a 0x15cc49d87b9064e) (w 0x2eb460883c9129e 0xbac2c7825b066e 0x1d3c2d3862300b6 0x24c4230846b1026)) (q (w 0x12f425b845d09a2 0x1f8c3c384ad069a 0xd2c4968053016e 0x14e0ae816302c2) (w 0x2d8c2c38c6f1951 0x1b6c20a8d91082e 0x12f465a88730c6e 0x1f8c3c384b9095a))) (q (q (w 0x5841a5892d016e 0x16e029815d02c6 0x5740b185a91b21 0x20c4439834b02c2) (w 0x14e02980b700b6 0x4f437e890f0e9d 0x5840b1815d00a6 0x16e0258c2e80a7)) (q (w 0x57605b8b4d0b3d 0x1a9a0b0c1471535 0xffc08a4163816e 0x4541d4816284b7) (w 0x2294203835100fe 0x1ddc6018572866f 0xd2e3b587630eb6 0x1dda1a6c80f1089)))) (q (q (q (w 0x9321e4cc13151a 0x12c5a0837f0042 0x1824512424d80a6 0xd44203825a88d7) (w 0x19b412dc3a900fe 0x12de02a89f2895b 0x1dc2b6844d0a89 0x42408183ed0166)) (q (w 0xe46b4810887db 0x15f42a5834c8073 0x14c1a7444d8af2 0x12e6029886a869f) (w 0x59225dc0531249 0x14c216416580a6 0x12f60298b0a885b 0x2b12268c0531629))) (q (q (w 0x14c4df456d80a6 0x168e0298b9c8ae7 0x31922dfc05318a1 0x14c364464780a6) (w 0x1b2602989ea8d13 0x272236cc05318e9 0x14c36e46fd80a6 0x1b4e02986d28dbb)) (q (w 0x216a28fc0530a3d 0x14c4ea470d80a6 0x1d3e0298d428e5f 0xdca16ec05305b9) (w 0x14c394437380a6 0xdee029837a8e53 0x100a1b6c05306d9 0x14c383440380a6))))) (q (q (q (q (w 0x114e02984528e0f 0x40a029c0530291 0x2fdc171414980ee 0x33c23c3c2eb0652) (w 0x1ec55386e707b6 0x2e6425e47a39496 0x1ee60998c2e8f4f 0x1faa3e7c27d1991)) (q (w 0x2541de47e38b52 0x6cc63043bd8fba 0xc4c19f833b147a 0x229c3ee47f58f8a) (w 0xcf419f89bc900b 0xcf419d89a8901f 0x209650c87de9027 0x20b619e833b16d1))) (q (q (w 0xf1440c86d11435 0x206620d8ca08da3 0x26bc3e287790fbd 0xce448b803f1162) (w 0x155c3b14831867a 0xcf419d88130892 0x213626c89f48aaf 0x18ba42dc1370ec5)) (q (w 0x235a435c33f0672 0x277c42d488b930a 0xa84096891d05d6 0x1fb42d487eb0ba6) (w 0xcec37786a5143e 0x2296190821d067e 0xb8c09b80e90ec5 0x174c35e85390456)))) (q (q (q (w 0xc8419e833f0dda 0x1fac1508b2b0fd6 0x1f92487c21d0642 0x1f6c1de886b114e) (w 0x1d8c37689150d2a 0x26ba492c7970642 0x1f7c3ed8a670d6a 0x8ac2d487ed105a)) (q (w 0x1af430886790a72 0xcfc37685a710f6 0x243c4928321067a 0x1e5c45287e7043a) (w 0x243e0ea8b508d6b 0x11fc13682eb130d 0x1a6432086110c46 0xcfc19c817114da))) (q (q (w 0x2496150821d0642 0x16d426c825f0d65 0x1f840b3816914b2 0x65c60046b38efe) (w 0x13643818a59161e 0x187c01f89770a56 0xc8413b888b03fa 0x143409684a5043a)) (q (w 0x1e5c49287e50ff6 0xa0446d85b68c3f 0x182c436861d0d62 0x14342ff86b30c3e) (w 0x6ac0ea87fb0372 0xc84001877f0fc2 0x1f94150821d058a 0xbac3cb87e7124a)))))) (q (q (q (q (q (w 0x1c940cc8d3e8007 0x10540558a59161e 0x15242bc857b09b2 0xa0403f822b0a86) (w 0x1e5c1908277050a 0x1874432812d094a 0x296426c8cdc8c3f 0x182c432861f02ce)) (q (w 0xa0c05587248d67 0x150c12d822b0186 0x15f42a484151476 0x219430e89150af2) (w 0x1c0a055c12d094a 0x30ec1b881a300ca 0x7ec0b3803f14b2 0xc8400186b303f2))) (q (q (w 0x1f9425282a1043a 0x1f9c3cb87eb124a 0xdc40554003825a 0x18cc52c831909b2) (w 0xcbc31d861f02ce 0xa8410e83210006 0x1fac49287e5094a 0x15bc2e987e70f2e)) (q (w 0x70c0b240038f2e 0x1394295850d0ff6 0x2ae25288c509b2 0x59c0ac84c114bd) (w 0x16a40558a59161e 0x32d435880030fd6 0x1e5c190821d04ee 0x21aa001c7e7094a)))) (q (q (q (w 0xc055c7e50766 0x1e5c19088a50d6a 0xcf419c88188007 0xcbe0d589d684b7) (w 0xc841d9cbe5101d 0x130600187c50f2e 0x187e19e83391405 0xc8443d46338fba)) (q (w 0x2f42359c66d0f2e 0x1fb2055c0ab094a 0x12942d48853104a 0x1bb434a886b0fca) (w 0x1e5c190833d0676 0x1fd43f384c10fb6 0x2ac3ee46b58006 0x1f9c35a87eb0c3e))) (q (q (w 0x9dc3fa84c10d66 0x1f6c00187970642 0x2ae1e282f68007 0x4863ef81211025) (w 0x220c05b87c50156 0x220a17bc00304ee 0x482190c00304ee 0x129c19087c510d2)) (q (w 0x48605b827705ee 0x6ac63082030fcd 0x4843b180591716 0xc13b833f0676) (w 0x1fc2ab4121816e 0xce443d86a70cf2 0x1f1217bc0b7067a 0x1f743ef82f71106))))) (q (q (q (q (w 0xbde00182770242 0xce44a6807f0d4d 0x4843ee80b7067a 0x4b415b43218006) (w 0x1fc264812904fa 0x169c35386950c82 0x3b43a287c50dda 0x16417b832101c2)) (q (w 0x1f9419e833f0672 0x4843ee80b70006 0x20c450f87e685ef 0xcec2d4885b0fda) (w 0x59c3b18003067e 0x1a9453684c90fd6 0x19bc33585eb1126 0x1f7417b8763077a))) (q (q (w 0x1f9419f83390242 0xbde2d48ccc8243 0x1f9c27c803318c1 0x1fac26e822f05ee) (w 0x1a9453684c30a72 0x1bb437786950d7a 0xcfc19d8339058a 0xc0f7833d0fc2)) (q (w 0xecc3e24033816e 0x2dc09084a90066 0xc4c1d940338fca 0xce01987da8243) (w 0x279c5f7858302c9 0xbde2528ad10392 0x1fac150813d0901 0x6ac5c287450b52)))) (q (q (q (w 0xc542d38c610c82 0xc86001833f0676 0x18cc01988a70fb5 0xc4c43d866d0fc6) (w 0xc863f383210f8a 0x1f7a1d9c31510f5 0x2d84063844901de 0x5921dec33d0676)) (q (w 0x1fb451881a517e6 0x1bbc0d586a5143e 0xcec1de87e718c2 0x19e418a8277067e) (w 0xcfc4e680030766 0x1f121dec315067a 0x4863ed83bd0242 0x4842528ccf0005))) (q (q (w 0x21d2019c7db0066 0x1f1416685570542 0x118c3ed87450a7a 0x112422185a90fd6) (w 0x287c3f683210fbe 0x1f9c63086ef0d4a 0xcec1d986790066 0xc54001833d067e)) (q (w 0x1d140d98a508007 0x3bc07283dd0f8a 0x1f9c18b80c701d6 0xcf419c8ca08067) (w 0xc06087ae8243 0x59451c87e6862b 0xa541c48a1f0302 0xaf415d87ed0486))))))) (q (q (q (q (q (q (w 0x10743f587250b52 0x245403f83f90c3e 0x1bbc37686a70d4a 0xcf419f833b0672) (w 0x1c92190c0030f5e 0x59c20e82950576 0x29b426483f90fd6 0x1a9c449891500fe)) (q (w 0xc843f286ef0dda 0xc543e283130fb6 0x1ebc19e833f0672 0x2ac190c7dd0006) (w 0x87401940ab8fb6 0x202c00e8bc90f2e 0xc843ed80ab0712 0x1f14189825a803b))) (q (q (w 0x12946354033862a 0x16a441687ec8157 0x1f14189898b12a2 0x96e00e87df062a) (w 0xc4e3b1885b0ce9 0x1f74019825b0fd5 0xfc02a83128067 0x1d1417883248627)) (q (w 0xc24063812d0cf2 0x2845de81290aae 0x743ef83150f8a 0xc3d780330fb6) (w 0x29b44a987e48643 0x1d8c40986771126 0xcfc19c80570642 0xc543e2801d0fbe)))) (q (q (q (w 0x96c3f580330fb6 0x96e18a87f48067 0x1f6c12d8b490fcd 0xcf419d83130066) (w 0xc543e2801d0fbe 0x50c381401d8fb6 0x1ebc05080dd024a 0x10741fc40338006)) (q (w 0x50443d87250cda 0xcf419c85e9016e 0x13da019c0330fba 0xcc3ed425b8286) (w 0x48605b81208067 0x7419e833f1389 0xaf4189c22b003b 0x10743f587250136))) (q (q (w 0x1ebc05b81210836 0x2dc18941218006 0xcfc19c86f08627 0x248c5128796862b) (w 0xa640b383150fca 0x2841898293052e 0x4f405b81210fba 0xc3d780330e8a)) (q (w 0x4861788d8c8067 0xb2414c825d0f89 0x1d8c09b86e71992 0x1a542648167003a) (w 0x1ebc0198cad0dda 0x1f9419c833f0006 0x7d410787968627 0x121c3f583130426))))) (q (q (q (q (w 0x1a5401f84c902ce 0xce4376859f1426 0x1d8c09b8cad067e 0x1f9400187af0066) (w 0x1a54461431380fe 0xc4c00e86ed0456 0x32b419f83390fca 0xc4e00187af0066)) (q (w 0xce43534315914e 0x1fc4028321867a 0xc4e1898033195a 0x1c9430f82bd0fd5) (w 0x74043866d0456 0xc543ee832110f6 0xcc65687630626 0xe3ed80030f5e))) (q (q (w 0x761ad837d069d 0x12940ad8243161d 0xcc60a81e48067 0x29da019c4a514b2) (w 0x121450d4087894a 0x130c205853883cb 0x1adc5bf8164857b 0xd3a0e4c1c919de)) (q (w 0xe1c40543139052 0x11f41f086c8862b 0xc9647f81188643 0x197414385ef1935) (w 0xce600185eb0c46 0x21ca19dc4e514b1 0xcfe389833d99d2 0x10841d9c00318dd)))) (q (q (q (w 0x19fc08a43bd85da 0x23ba1f0c35106be 0x21342a1440b894a 0xd3c1b686e0883b) (w 0x14641c288408893 0x130625288290892 0x13e61248b370065 0x13e4477815b1a99)) (q (w 0xd0c4eb83930396 0x12944b183c10892 0x11241e0840c89f3 0x2b9427c444986da) (w 0x13e622484a50726 0xcc6bc81a90c59 0x12944d888ef02ca 0xe3c34684d28067))) (q (q (w 0x152457782730c02 0x235401982430a86 0x7c47a8a3d09f2 0x7344208a771362) (w 0xa401681cb038a 0x129422489d70692 0x29c450581648067 0x66c31641a9894a)) (q (w 0x26c40b2833b032e 0x1a3442c4197894a 0x1364095826307ba 0x56c2b18b0f0a86) (w 0x28f428681a9032e 0x7344a988f50a06 0x7c1c281cb038a 0x11244eb89ad1362)))))) (q (q (q (q (q (w 0x25ec2608033094a 0x7e252844913ae 0x1a8a019cd2d1449 0x7d419c41978006) (w 0x167c2d38cc90082 0x4620d4c095062e 0x716001811d198e 0x1952131ca33088d)) (q (w 0x284c35380d3001a 0x9ce00183b10b3e 0xc5e11585490a85 0x72219dc0b71611) (w 0x22b432e803f018e 0xa0c48d8118870b 0xf3c221438f816e 0x112605b8a18879f))) (q (q (w 0x73451a84a51975 0x134e0f789fa8983 0xa1c1cc81750b71 0x2dc0018095150a) (w 0x26545c18a5e8733 0x2dc00186ef120e 0x140e05b898a89f3 0x32d2211c0b70845)) (q (w 0x13c0914519816e 0x2dc439404f828a 0x160e05b8baa8aaf 0x22422f7c3a9158d) (w 0x2dc0fe461f816e 0x7ee05b81fa83fb 0x7fa0fcc0b703f1 0x2dc19a41ff816e)))) (q (q (q (w 0xcce05b8332866b 0x47208cc0b70231 0x2dc08d411d816e 0x47e05b811e8237) (w 0xa12141c0b70505 0x2dc1984285816e 0xa0605b82808663 0x167a143c0b7050d)) (q (w 0xc468459f816e 0x77e00181de8c5b 0x21fa319c0b71439 0x2dc4c74655816e) (w 0x19d605b888c8cd7 0x1bb22d3c0b70b4d 0x2dc43d4677816e 0x1a8e05b86ee8cff))) (q (q (w 0x16e2002c0030009 0xc2dd45b98006 0x2dc00184908b77 0x19ee001867a8923) (w 0x24ba325c0030c95 0xc32646a78006 0xd0600183408c9b 0x16c22d6c0030b59)) (q (w 0xc5a945b18006 0x1ad60018aba8d67 0x2d8a364c00316e9 0x2dc5ad46e1816e) (w 0x1bbe0018afa8ddb 0x18520dac0030369 0xc5d246158006 0x1c0e05b88948de3))))) (q (q (q (q (w 0x285a389c0b71429 0x2dc44b4725816e 0x1d8e05b8cf28e8b 0x1baa3bfc0031979) (w 0xc64e46eb816e 0xc6604797816e 0x19c600186708f5f 0x26e2373c0b70dcd)) (q (w 0xc27147c58006 0x1f6e00188c689c7 0x33b23eec0b714bd 0x2dc1ec47df8006) (w 0x176e05b85da87b3 0x8fa098c0030261 0xc69e423f8006 0xc05b8a868fc3))) (q (q (w 0x1f9605b8a888fc7 0x2a32371c0b70dc5 0x2dc4c447e7816e 0x1fb605b89568fd7) (w 0x226a067c003019d 0x2dc23d47f5816e 0x120605b848088f7 0xa8a402c0b710dd)) (q (w 0xc21a42a3816e 0x203e05b8ada886b 0x3322409c0b7156d 0xc1b44819816e) (w 0x20960018c8686d3 0x32ca416c0b718e5 0x2ba418c0b70006 0xc21340af816e)))) (q (q (q (w 0x210605b8cd6884f 0x3232426c0b71495 0x2dc63048598006 0x21ae05b8c1a90b7) (w 0x902437c0b71591 0xc5294241816e 0xc7e05b831e90e7 0x199243ac0b717c1)) (q (w 0x2dc3d24665816e 0x3d600180f48f4b 0x2ea43dc0b71269 0x2dc45440bb816e) (w 0x222e05b893290ff 0x23da2afc0b70abd 0x2dc523488d8006 0xbd600182f49123))) (q (q (w 0x24e22aac0030aa9 0x2dc4e34895816e 0xc05b83d4912f 0x1cee001873a87ab) (w 0x32211dc0030475 0x2a4a064c003016e 0x2dc07f489b816e 0x1f605b807c81ff)) (q (w 0x13d2452c0b71341 0x2dc16744f5816e 0x181e05b8606859f 0x1962454c0031a31) (w 0x2dc16f46598006 0x13b605b84ec85bf 0x11fa27ec0b709f9 0x2dc235447f816e)))))))) (q (q (q (q (q (q (q (w 0x230e05b8afe88d7 0x1b3a17dc0b705f5 0x2dc40646cf816e 0xf2605b83c8901b) (w 0x2aaa463c0b715e5 0x2dc3cf48d1816e 0x113e05b844e8f3f 0x1ea1a5c0b70695)) (q (w 0x2dc0bb407b816e 0x236e05b899482ef 0x2a0a477c0b714fd 0x2dc48e48f7816e) (w 0x246e05b8af091ff 0x168600180b70b41 0x2b022c6c0b70b19 0x2dc54e491d816e))) (q (q (w 0x2dc3d140038006 0x1f3e05b87ce8f47 0xce2192c0b70649 0x2dc19e4339816e) (w 0xcfe05b833e867b 0xca492c0b71a35 0x2dc6144033816e 0x71605b81c4925b)) (q (w 0x100a05bc0b704e5 0x38c502427381d2 0x25cc109820e8807 0x220e4418972925f) (w 0x295a498c0e907bd 0x8e459d42898512 0x24d601185ae9267 0x1bdc380833b0519)))) (q (q (q (w 0x7ea146c3dd0df2 0x46c37bc3330596 0x169c2e186410c22 0x16c69b49399a06) (w 0xf743948c2f1aa6 0x7840e7493b825a 0xdac0178bc900c2 0x12c5aa8b410062)) (q (w 0x24e438040618712 0x212c4b980c10696 0x22ac52289fa839f 0x16bc01f8057039e) (w 0xcdc060847700c2 0xe2422b845b1276 0xa32030c3431572 0x16bc02580c1007e))) (q (q (w 0x1c42030cab900c2 0x212c4cd8d6d1282 0x115c22e803f0096 0x21541d189730712) (w 0xd3c4ad868d072e 0x30403086890e52 0x116c1e1893b1016 0x24d455c838908ae)) (q (w 0x4b409383dc80c3 0x12c02a8d4a839f 0x1a3453741cf839e 0x24d40e7805712e6) (w 0x270422941cf8b5e 0xcdc43841e18712 0xe24350806103c2 0x1a820f0c0e500c2))))) (q (q (q (q (w 0x73c07280610712 0x73c1b081e1113e 0xbac3d240e58712 0x12c012805b05ca) (w 0x3bc1c48ab90746 0x3961c489bb01ca 0x1a84134851f0739 0x220407280610712)) (q (w 0x1904671833080c3 0x199c41e40e58b4e 0x73e41f87bd0fa6 0x7862d7805500b5) (w 0x169c308897109d9 0x16bc025803f12e6 0xe2444f806106c2 0xcc630885a6851b))) (q (q (w 0xe741a889170dfd 0x7842d7804b007e 0xea41468061022a 0x12c37c838908b6) (w 0x18649a85af00aa 0x1a9a0f0c3c508a9 0x10d42d3428d8b5a 0x15ec29882828687)) (q (w 0x374346434b8542 0xd143ec436181d2 0x84c06e875901d2 0x74c59a44539872) (w 0xab42da445b8322 0x1bb4373881905fa 0x10a2276c5190c6e 0xcca298ca4304f6)))) (q (q (q (w 0x16b42da45af8f66 0x1ca625289628d13 0x1dda3d9c1370ec1 0x1344062484b826e) (w 0xca41684871857e 0x169c30e85c518ee 0xa1a455c2350cee 0x13d40bb491780fe)) (q (w 0xbfc06486e689eb 0x24d60b387028193 0xe3a49dc1cb19cd 0x2f2a152c2a5010a) (w 0x8d4152426184c2 0x1b5c46f82fa854b 0x1b9c2ef80f491bf 0x3d656a855708a2))) (q (q (w 0x2622efc0810b71 0x118405740998b62 0x253e1118c2e815f 0x16d24a8c079069d) (w 0x6b429a85ad096a 0x138a4abc14f046a 0x171416986df035a 0x16c4328495b8b4e)) (q (w 0x26161ae834e92f7 0x55a1c1c3830db9 0x12f456546dd8efe 0x8440cf874e930f) (w 0x184357419f841e 0x42403b830e8e9f 0x1b024c4c03102c2 0x1d3c374812d1b0e)))))) (q (q (q (q (q (w 0x2a844be8d228dd3 0x3ac3a7812d0dd2 0xc340fe46e98e9e 0x348a186c5a70c22) (w 0x1d3e0968aa111ca 0x1d3a472c9ef069d 0x444422474f92d6 0x29d419488d08223)) (q (w 0x25ae03c816091a3 0x25ca1e0c3c10811 0x125c3f2497d80a2 0x1b9409b84870c12) (w 0x25ca4c5c74f0566 0x16f432640498092 0xfc48f8972931f 0x19c02f821300a6))) (q (q (w 0x265601880770166 0x584187802300c5 0x1bca0b0c03101e2 0x2656096809f132a) (w 0x19c02f80231311 0x2654208405f8062 0x16c0118363020a 0x5c01884310566)) (q (w 0x354c1ee85a900be 0x1d3c096898b185e 0x8441138160820b 0x2b6420881890166) (w 0x2624440802906c6 0x5400b810500c6 0x354c21886e900be 0x30bc1ee80310b52)))) (q (q (q (w 0x17e3a7812d1316 0x541f580b909d5 0xd4689834f0642 0x1ba402f8967030e) (w 0x354c2188c2f07ba 0x262c2d4874f025a 0x17c45386ae80bf 0x9c51f405f8e9e)) (q (w 0x78440584bd002e 0xf746a9812d01ce 0x422059c05f185e 0x38c5aa803101f2) (w 0xc3205cc05f025a 0x25cc01f82b302e2 0x4b43f4802f146a 0x2c8c61783dd0062))) (q (q (w 0xc1c1818165002a 0x2cc6a9812d0172 0x1bcc0e68c2f0062 0x17c1ee80e3104e) (w 0xdcc1ae82b28173 0x68c25c834f123e 0x4b4033839b0426 0x1fa44b984030de6)) (q (w 0x541f18079007e 0x1804183830302ca 0x2cc017805b01f2 0x17c1ee803101c6) (w 0x2e428e8c2f1aa6 0x3e4300830b060e 0x38c059802f00b6 0xf7402f8c2f0062))))) (q (q (q (q (w 0x1dc1818102805f 0x9468a816480cf 0x30bc01880670382 0x17c6a983dd01c6) (w 0xd641a74025825a 0xe407c8079049a 0x59418381090206 0x9401780271a2a)) (q (w 0x2cc071803100ce 0xf746a9805f025a 0xc1c4f44025985e 0x17a017c3dd00be) (w 0x1434057403985ca 0x24241c185371206 0x10c425c86e509fa 0x354c0718025085e))) (q (q (w 0x17c185884b05d6 0x29ac012407787ba 0x9602f83dd01c6 0x594012809f1651) (w 0x4b46a98c2f005e 0x38c033803900ee 0x4b402f8d5307ba 0x19c0b280151a2e)) (q (w 0x354c02f812d01c6 0xc40178c2f07ba 0x492012c3dd185e 0x4b4550809d1262) (w 0xd0a012c05f004a 0x1004209402f843a 0xca414140398822 0x45443d8233111a)))) (q (q (q (w 0x17e2d38623004a 0x1c4409e80f70ea5 0x2c1440240779212 0x17d41ab40af8852) (w 0x31c43740b38d4e 0x3e631182828173 0xeca081c5290af1 0x21fc08181058a9e)) (q (w 0x9dc411878b0842 0x15bc28c86cb0c6e 0x42606984288207 0x496005800d0e05) (w 0x7e20b0c235050d 0x1b4a0c3c191031e 0xa64557418981de 0x70635b89728347))) (q (q (w 0x25ca0fcccef12e5 0xbbc407422793a6 0xc361c28972849b 0x25ca190c48112e5) (w 0xd2c1fd41c98392 0xd0e432861d122a 0x29ca17bc2f712e5 0x21ac4b9434b8786)) (q (w 0xd8e006887286bb 0x19b41f385f50cb1 0x1a9a1b9c67f0aae 0x19ac39c43838cc2) (w 0x5e42dc85fc870b 0x19e45138bba82f3 0xc9c3ea43e38cfe 0xfae4008d7487cf))))))) (q (q (q (q (q (q (w 0x1fb20b0c09502c1 0x16ea1fdc7750c12 0x2dc42c808d0126 0xf9c478440186e6) (w 0x23f428c863712c2 0x1de43ec442f8a06 0x10ba240c81d0f86 0x5340ff44bd94ba)) (q (w 0x173420044eb829e 0x14b41d885030d76 0x14a608a85030d76 0xcca29bc65d0f61) (w 0x67c5e545bb8426 0x17f620d87e28beb 0x1eec3db87e30f81 0x1ade17987a28cc3))) (q (q (w 0x212c60982f300f5 0x1ba660982008da7 0x26643de474f8eee 0x10a23a9c85b1032) (w 0x1adc3de47d5812a 0x1fa63db877b0f5a 0x246a400c1eb0ff9 0x8344b946ab8d56)) (q (w 0x209e1158280841b 0x232a435c21d03f9 0x15dc415488d85e6 0x60c13085f48aef) (w 0x46c03f803f04c3 0x17d633f85c30852 0x16b24b3c09f111d 0xbcc46f498980fa)))) (q (q (q (w 0x25400f81149317 0x1734513499580fe 0x4541d8808d1776 0x1aec01f804112a6) (w 0x32141a380bb0cf2 0x173606a810f0cfe 0x244177818d1061 0x2ec46f8a4917be)) (q (w 0x1ff43d88d2d068e 0x1fcc3c087c70b2a 0x266e2d38623021e 0x1ffa4d0c8a70229) (w 0x1f1c3fe87b10cce 0x26a629980ba934b 0xe724b3c9671aa9 0xfc05a439d891e))) (q (q (w 0x8f43e28616891f 0x190403a8334847b 0xfc46d40758306 0x135e26b83a502ce) (w 0x248a46dc2f3155d 0x3542fa492380fe 0x26e61bc807c9363 0x26432b89bb8366)) (q (w 0x184420085b5101e 0xabc15482ad05de 0x29bc1a385a70082 0x25cc10e802f0f26) (w 0x1fcc3c087fd1362 0x93232bc277097e 0x195c3f849b18552 0x65c2da46578f8e))))) (q (q (q (q (w 0xf2c1f280f0937b 0x15b43828147081a 0x1ffc20a807f1086 0x1c9c17588b3022a) (w 0x230c4c587ed071e 0x34b411a82a511be 0x35408787fd0f62 0x3c63f886570f8e)) (q (w 0x12fc2cf80b7091d 0x14413042a58efa 0x1fc08b802f12e6 0x1c043be87cd054a) (w 0x254c2008114854b 0xa9408d838f807e 0x1f3425f867f0b86 0x229c3e442a58efa))) (q (q (w 0x12ac28089588797 0xf9643083eb00a2 0xa9607882a50f95 0x1e3c25f838f0175) (w 0x544407438f9056 0xbbc2968b3b0366 0x254c10e85cd0552 0xfc4b988b7127a)) (q (w 0x17d432086110d76 0x43c2d38c850176 0x100606a8277097e 0x1fb4247c41b1341) (w 0x3c4200838e8adb 0xf3400e438f854a 0xe8c69a8817003b 0xab440781b3074a)))) (q (q (q (w 0xbc3c9821d007e 0xbbc17683e512e6 0x190430888130e12 0x9dc07884bf0b4e) (w 0x206c4088785054a 0x18343f642a5871e 0x229c294438f8fae 0xe3a1f2c0f1097e)) (q (w 0x230c4d044018796 0x3c41f2881b0f6a 0x2ca078c137054a 0x1e7c08f800d0832) (w 0xec42d385eb02c6 0xfc04a80b48167 0x25ca05ac0bb068e 0x26ec3e2411f84c2))) (q (q (w 0xbbc0ab86e30ca6 0x29bc10e82a9055a 0x169c4b986110f26 0x1f1c2ca80bb0bea) (w 0x43c3fe87f30f02 0xa963f88277097e 0xd1c004808b10e5 0xcc3e387810176)) (q (w 0xa963f882a50f62 0x117c32c8b431311 0x25cc01785570082 0x1f343be83cb0156) (w 0x1aa420f43e589de 0x1e3c145880f0b5a 0x1e4c12b821d1056 0x18443208a6f05de)))))) (q (q (q (q (q (w 0x106628c86b10b4e 0x184c1d5814f05ad 0x171420d85770582 0xb0628c86cb0b4e) (w 0x4540468419055a 0xfc020807f003e 0x2ec1a3825705de 0x2ac4b9879314de)) (q (w 0x9dc25f83e501aa 0x12840ea84fa87cb 0x204c2f985bd0a46 0x273c353864d0c2a) (w 0xab422f86410d96 0x1464642866b0552 0x1f4c3f685570b4e 0x1f343be87d70796))) (q (q (w 0xbb400043cb897e 0x8743ee818705de 0x268c40988b714f6 0x190430885c512e6) (w 0x20ac41e85a70bea 0x606a8277097e 0x4540c3c08d0581 0xab4177803f12a6)) (q (w 0x24e402083470552 0x25cc3c98a6f043a 0xf2c06a80010bea 0x9dc078810f07ca) (w 0x12cc2954001854a 0x7469a42c18962 0xbbc01f83a50746 0x87449c82a9055a)))) (q (q (q (w 0x2ac4b9879314de 0x90c638401d9036 0x1d4107829900a6 0x6cc407407580a2) (w 0x25cc3c9821d0797 0x1c2417782ed00ea 0x1904308881313b6 0x12fc00e88170b4e)) (q (w 0x1e14152827701e2 0x600087cb1022 0x7600084010549 0x43e08995068d) (w 0xa9203ac01d01e2 0xf9607884a5199e 0x107220cc9270fd9 0x17941158a5910ca))) (q (q (w 0xc8c3bc866302ce 0x3542528419132a 0xfc0c34323822a 0x24e4020834705de) (w 0xf944b98a6f043a 0xc8c15082a9055a 0x35403a88a7022a 0x415280f1003a)) (q (w 0x4542db8a84803b 0x1441ba895300fa 0x87c110870110c2 0x292455789730c46) (w 0x1eb430685d30b4e 0x3c43e6877d0fae 0x1f0203ac001054a 0x99441240b5816a))))) (q (q (q (q (w 0xd1c22f808d0c9a 0x1edc3bd87bd07ea 0x35415082a9055a 0x106404a834681e3) (w 0x2d44d4811501e2 0x1d400e8001054a 0x1d64618114803b 0x25cc6848cb90e11)) (q (w 0x1ed415085d305be 0x400e87cb1036 0x2c7c0a44001854a 0x14c0148031014a) (w 0x60c107895904c2 0x609b8000803b 0x29645768951034d 0x1fea052c36d094a))) (q (q (w 0xb640b281ab0a36 0x2d650881670302 0x21ca00ec0510039 0x29243e140f183de) (w 0x16e4301414992c2 0x1ffa0d3c1b7030f 0x11dc56f4261885e 0x106c4b3811484cb)) (q (w 0x57c3ce42a58ffa 0x1fb414c8649149e 0xa963fe8183054a 0x10a4037854d1619) (w 0x16f43ed85ad0c9a 0x10417786bb0b6a 0x29bc64282a9055a 0xc8e0878793005e)))) (q (q (q (w 0x189c09082650e8d 0xea45674121846a 0x246c30d86bb0a72 0x11dc2f985f9093e) (w 0x88417688b30b6a 0x18dc19a82fb043e 0x1ec469682350242 0x1ff41918973054a)) (q (w 0x13bc25f87f30f02 0x4862d587c70002 0x1aaa132c3eb12e5 0xf9617782ed0442) (w 0x1014154877f16f1 0xfd6179845112c2 0x29220cc0c71149 0x28a43938147016a))) (q (q (w 0x1ffc15788b30c22 0xfd440c86e70b4e 0x1e043f984a50e0a 0x2ac4b9821d0ffa) (w 0x29609087c70002 0x2943d8886900e9 0x409084a50ffa 0x206203ac00100c2)) (q (w 0xa8416f40a58532 0x1d609b80748157 0x1f1c3f987810645 0x12ac1f589730ffa) (w 0x8d41f2412180ea 0x1ec40198451066a 0x18dc3f987811a5a 0x12fc33b861d0a32))))))))) (q (q (q (q (q (q (q (q (w 0xf961f282fa8647 0x1abc09083230f8d 0xeb41fc4121821e 0x15dc1d2867b06a2) (w 0x1b2c34081eb0836 0xc8e33f866d0a32 0x48600080610241 0x32c17885310325)) (q (w 0x1ff20c9c5190c6e 0xfae00083ad80c2 0x12ec23783670e19 0xd9e1e28a1b08e6) (w 0x1154437853f1245 0x155c2fa845d018e 0x31ac1b381150836 0x26c43c943678306))) (q (q (w 0x18440d9821d14de 0x169c3f987810ff2 0x425f836712e6 0x4842d5827700ea) (w 0xd9e09b87c707d6 0x452055c0950155 0x10543f643f58dfa 0xa8416f807f0906)) (q (w 0x2ac3d843f9800e 0x43e383f9022a 0x1abc1b383eb0242 0x2e421440ab821e) (w 0x4860a682d88173 0x2aa05cc41b0171 0xa1a000c00100c2 0x1f6c5b940ab859a)))) (q (q (q (w 0xd9e08d86f709d6 0x1f0a1f5ca5d0ffd 0x1441bd43f989fa 0x446150811080a3) (w 0x25ca20ec99b0fe1 0x159c22b420b8416 0x25ca237c0c70196 0x108408244738c56)) (q (w 0x18341c78a491a8e 0x1b2c04181058f5a 0x1f343be87d70a32 0xec3e040838002) (w 0xb3c45b81b68977 0xbbc2dc85ad0c06 0x1f046578a750116 0x35405d80090076))) (q (q (w 0x20ac3c7881b10be 0x146431b85a7021e 0xde20dbc67f0b86 0x11403e85cb0c86) (w 0xbbc54f42cf90e6 0x29bc3c98c0d05da 0x2ec1a38009059e 0x1eec3db877b0f6a)) (q (w 0xde600085190d62 0x3543ed88110b69 0xfc0fa820a8a37 0x63428d811b195e) (w 0xbbc0b3814d001e 0x235c10982df05da 0x8d452482a105f6 0x6dc2438379001f))))) (q (q (q (q (w 0x19fc2e185190c6e 0x6de00086770c3a 0x59c2ed80a50529 0x1a5401c835112da) (w 0xd92052c03f0cee 0x6da105c21f0442 0x20e04184ef0b12 0xe1c23784f30235)) (q (w 0x1f5c33f85c30ffa 0x12a442987c6836f 0x1fb214ac0010106 0x34b452482fb077a) (w 0x136c42787f30f62 0x20c0db84870fee 0x19dc34a85c70c6e 0x12a44298001052a))) (q (q (w 0xea041c0010106 0xa5620e81b78002 0x1f343be81050fad 0x21ca082c5190d96) (w 0x2ec048808b155a 0x20f442f87c101aa 0x170c087878f1036 0x22fc53643798cfe)) (q (w 0x43c3dd8965118e 0x4141bc86770d2a 0x40418295036e 0x6dc0828379001e) (w 0x19fc2e185190c6e 0x404186770c3a 0x16b41d786a6801f 0x127415e429580fa)))) (q (q (q (w 0x45403f84150206 0xa8446182830fda 0x1fdc26d87b1046a 0x18740db87c70ffa) (w 0x20c33b86bd0d2a 0x1e241e540838002 0xf92081c833103e 0x8d452482a10ba6)) (q (w 0x18dc40f87890f76 0xde633b861d0a32 0x3e00780610105 0x26f2041c19716e5) (w 0x1e0c17682ef1082 0x121c0a487c305f6 0x35ac4178791068e 0x187428c8637103a))) (q (q (w 0xd1e2d385c50cee 0x19cc494831b0f7d 0xbcc31b86390c4e 0x10842aa85788637) (w 0x1d1435886cb0db6 0x1f4426d854b0a32 0x1f343be87d70fb2 0x1ffc03083468797)) (q (w 0x12ea1a3c3cb108a 0x121c1f2c82b097a 0x13bc00083cb068e 0x1dec2aa441d801e) (w 0x119c15087450f6e 0x2abc1bc86b10db6 0x152c1798519080a 0xf2c1a383e5083a)))))) (q (q (q (q (q (w 0xd1e277800f0002 0xf960d8851309f5 0x2112202c6f109f1 0x1054207441d890e) (w 0x1fb4226807f0752 0x8d415086750a72 0x29b41a8841d0f86 0x211441f849d187a)) (q (w 0x1a5428c86cb1072 0x1eba207c6770d7a 0x20f44f1841d8c0e 0x146436d882b0f1e) (w 0x152c2938592889b 0x25844788191089a 0x18dc36d840f05e6 0x3c00083cb0a32))) (q (q (w 0x242dc400f868e 0x8e416484290236 0x16f40ab86c70aba 0x19fc2e182ed05de) (w 0x145a1a3c6770d7a 0xab41938c0b03ba 0x7a44b941dd8552 0x1b4118882483d3)) (q (w 0xeca1e5c4291486 0x292417d8d4704be 0x108424387ad0c1a 0x1f5c3be87cd0fc6) (w 0x146436586370fa2 0x235a207c001001e 0x24428d816d82da 0xb7c0ec82ed0592)))) (q (q (q (w 0x1e1452482a105f6 0x187428c863701aa 0x121c469444d8cee 0x35440d8815089a) (w 0x1f1a226c001081e 0x1f2442382690a3e 0x1f5c3e687e3082a 0x3c00087d10fb2)) (q (w 0x1054433874684d3 0x1ae42d1845d0aae 0x1982237c3c503c2 0xaa41b389730c8a) (w 0x19ec1ed861f0532 0x1fc08b80950126 0x106c0f5857710de 0x32c21d846f022a))) (q (q (w 0x146436586810c6e 0x169c308867f0b86 0x11340638269075a 0xfb21b3c001001e) (w 0xec0a384d50042 0xf140f086fd1016 0x10541a68d5d0e2e 0x1d6441788390fc6)) (q (w 0x9a406583ad06ce 0x31c0078001089a 0x1fc04a83f48197 0xd364aa834e84d3) (w 0x2b0a1b3c5a50c75 0xd3a1edc5bd0d8e 0xe41ac83ed915e 0x1e3c07843f580fe))))) (q (q (q (q (w 0x25cc4d1887c81e3 0x20ec3fe83f501e2 0xfc3ab8737022a 0x184404a808b0122) (w 0x10a405d819319be 0x206c01d87c10b4e 0x3c0008837108a 0x1012078c40f0196)) (q (w 0x2cec17682ef00da 0x1fcc3c081b31196 0xfd621487f70ff2 0x1fdc3f9878103b9) (w 0x1ac431b893d116e 0xc040cf44058a32 0xa6418f444d8c8a 0x11341218296863f))) (q (q (w 0x1014121c9730602 0xfc214807f09de 0xa5e33f85c30236 0xfc14b83f50485) (w 0x10a42e1807f0236 0x3c400780010cfe 0x2062121c0cb081e 0x1e043f18aaf077a)) (q (w 0x90c3fb8d2d0fe6 0x103c078800f0002 0x424380f08487 0xc0615688e2852f) (w 0x1cc41dec42b0699 0x1fc3dd8085115e 0x126c515831287eb 0xd441ac83f514da)))) (q (q (q (w 0xfc33b86950072 0x1fc33f85c30236 0x51c1b743138852 0xbac1c983950722) (w 0xbec1d187510e62 0x1eec3878193010a 0x1121b7c5190c6e 0x1f8c21083410b96)) (q (w 0xd441b78a6d095e 0x7bc3d08039069e 0x2401f86770d2a 0xc04500404580fe) (w 0x1e4c3db82ed05de 0x25cc2e98a6f1912 0xc4c2538829008a 0x90c20780f1001e))) (q (q (w 0x19fc2e1811b0852 0x1160658001052e 0x45432e841b0cc1 0x32c078800f008a) (w 0x414b867f0b86 0x90e0d58896808b 0x19401e8017069d 0x1c5c215814700c6)) (q (w 0x84c08a87590e72 0x5242408193010a 0x170c03f82970f86 0x2ec33f8429007e) (w 0x3c0788045103a 0x15ca00bc40f0196 0xf1437e89ef0056 0x120c20a87e4808b))))))) (q (q (q (q (q (q (w 0x1eb43068095022a 0x3c00087d70fa2 0xe04253406580fe 0xf1443488a311ca) (w 0x45439b84771076 0x64c04a80850eae 0x17f205dc07f0f82 0x45432e87950f6e)) (q (w 0x43c03280bb008a 0x170c03f800f002e 0x40db84290cfe 0x261c25c40458196) (w 0x21a424189ef094e 0x1d6408a8739078a 0x1f0c0c98095010a 0x10a403f80450fb2))) (q (q (w 0x32c0078001036e 0x9441054017802e 0x18dc3df8b1b127a 0xc942f185e111fa) (w 0x354179885110ba 0x1f042988aae808b 0x2c6c036845a80cb 0x18dc3df82d511e2)) (q (w 0xbcc2f185e111fa 0xfc5a440bb81aa 0x11405d811b0197 0x20ac00784ef0ffa) (w 0x206c06a806504ee 0x11600b87d705e6 0x2aba05dcd8b12e5 0x424340f1863e)))) (q (q (q (w 0x2d5438041b7808a 0x55c0ba86c88417 0x1f2c17e8221105a 0xbec3e6877d0fa2) (w 0x234c52486670542 0xa5e28c86370dda 0x1c8c16ac42b07d9 0xe41ac87ad010a)) (q (w 0x1b404c430180fe 0x199c52182af0ef6 0x269418082f311e2 0x10a408d803f0012) (w 0x19fc31b85c3052e 0x41f981b70a32 0x11400780170b12 0x2a140ba823e8133))) (q (q (w 0x1eb4306865d1936 0xa5e00780010fa2 0x290c36f808d0d09 0xab446987b70852) (w 0xbcc0a488f10cce 0x187437681b7052e 0x19fc33b86370b86 0x11404c81150a32)) (q (w 0x11600b8589001e 0x84c4b98c930e01 0x16542878c0b181a 0x1f4c3e887d7021e) (w 0x1f1a04cc5190d62 0x10a408d807f014a 0x32142e189cf0132 0x43c3eb87d10cfe))))) (q (q (q (q (w 0x26602280170002 0x3c406a84871035 0x404c80a585e6 0x21243804099802e) (w 0x25cc10f82211642 0x16542878c0d1816 0x1bb43e686b1021e 0x52628c86370fae)) (q (w 0x24c2878c0d10e5 0x524214811b011a 0x1df43eb87d10fa6 0x170c28c86b1022a) (w 0x32144e780a50cfe 0x5c000810f0132 0x16dc1414099808a 0x5b42da40a58546))) (q (q (w 0x2940488197047e 0x105405740a581a6 0x2940a4c4610cd6 0x183437682fb05fa) (w 0x1f5c3e887cb0f5a 0x19dc30e87cd0efa 0x5c00085190c6e 0x19a2052c00f0132)) (q (w 0x21ca0b6c8d301aa 0x54403681b78012 0x10a4521811b1196 0x170c05282f302da) (w 0x146431b81cf0cfe 0x26402280170b12 0x1f5c3768296808b 0x197412087b4814b)))) (q (q (q (w 0x11408a80a502da 0x19dc31b85c30c3a 0x5c04c85190cfe 0x16b45bc84ec808b) (w 0x146431b86ed0f8a 0x29624383ac8133 0x5b625a84b30b25 0x29602280010149)) (q (w 0x21a425383150f8d 0x29400780450002 0xa8c2db4241818e 0x19d430e82fd00e2) (w 0x45404a8677155e 0x1f3400780170482 0x43e887d70efa 0x1c6052860d0f5a))) (q (q (w 0x11d43a142418852 0x12e41c083d91146 0x2142418723082a 0x21a4253824100fe) (w 0x11400b800f0002 0x906052860d0f5a 0x1c412087d50229 0x305a038c0a50f5a)) (q (w 0x21a40c984a70f32 0x1e1798aaf000e 0xfc3fe89af0221 0x170c2c487c1115a) (w 0x2abc00381150cfe 0x5c052807105e6 0x44600780450002 0x21bc08b84910f5d)))))) (q (q (q (q (q (w 0x199c3bd892703d6 0x1a0431b80c70222 0x1b6c0b6867f0b86 0xbcc00381150a32) (w 0x5c02280a500e2 0x1a12003c001001e 0x1b7c21482a900da 0x1c03285311486)) (q (w 0x2abc0c886db02da 0x1c417989610a32 0x1e0078017014a 0x46401f807f0779) (w 0x3e6b5810f1a9e 0xd3a00bc35905a9 0xe2022c4b913ca 0x2d546174017802e))) (q (q (w 0x111c5ed85968073 0x1a032c07b1212 0x13ac21a4007826e 0x16a400340718c22) (w 0xbcc18d8812814b 0x1fc43e387ff020e 0x90611083348223 0x1f1c3ff82350f7d)) (q (w 0x1ec43f885a70b8a 0x802088c0a50222 0xa5e3e387ff020e 0xa5a120c29d0481) (w 0x1ffa14bc0070b52 0xb560a482a38b52 0xeca180c9ad0895 0xa8a189c4670aa6)))) (q (q (q (w 0x146431b881305e6 0xa4a151c7c7000e 0x14e411582c90346 0x46c03f8bbf0752) (w 0x1af433f85c30b3e 0x34443941a38cee 0x2943ff82f301e2 0x1fe424e81a3024a)) (q (w 0x1fdc25481ef05b6 0x10a20d1c7810f8e 0xbbc39d81570bbe 0x1c9c02082ab05da) (w 0x99c017879314de 0xa5c00381a312e6 0x171c31b87810fe6 0x1ebc10041a38f8e))) (q (q (w 0x24c37785a90ffe 0x1f1c3f9859f0236 0xaae33f85c30f02 0x21cc3d7812513b9) (w 0x804078821f01a2 0x2943ff82f312c2 0x1e043f981ef0556 0x169c2e287c70fee)) (q (w 0xa8c0d18115000e 0xa8e2d483ea8347 0x1c3e381a312e6 0xaae2d487d88347) (w 0x1fe422e8adf1985 0x2943ff86b70402 0x68c3f987c70f02 0x68e00382970ade))))) (q (q (q (q (w 0xb264b082431019 0xb6e26184dd068d 0xc56411842f107d 0x20c218dca0f1071) (w 0xbc537804105de 0xc7e28c86370482 0x1e42192c1a30f61 0x53c0a9878b087a)) (q (w 0x119c14d83b282a7 0x1ffc100896111e2 0x18dc3f987c70f02 0x29605283250a32) (w 0x8044b082410839 0x1f1c3c087ff097a 0x146431b87b10fe6 0x63c0a68178864b))) (q (q (w 0x10c41c28580831f 0xefc4c24341882a 0xa1a1a3c40d0822 0x8d463b80d1031e) (w 0xdbe1f0815c831f 0x5721c2c0951341 0xe142cf415d86a2 0xdb621b836c870b)) (q (w 0x1f0a1c9c8cf00ed 0x25943de8c89087a 0x86c10b84e2872b 0x278c1d48458842f) (w 0xb3416583750a72 0x1eec4b2880d143e 0x1374344421b818e 0x14d415e806f04be)))) (q (q (q (w 0x1af434a82d30a72 0x1fc2d385c50cee 0xe641c183b885a7 0x26cc29c83e507a6) (w 0x1af430e8235093a 0x34428189cf0cee 0xe0e06a88110f0a 0xeb640a81491071)) (q (w 0xd0426f868f0aad 0x97c16985b5082a 0x75429a8197096a 0x29d411a8caf093a) (w 0x24433b86bd0d2a 0x69a0cbc429010a 0x32bc045814f03aa 0xa1a0d3c00914ea))) (q (q (w 0x85c13642d39906 0xb4c3fb87f3059a 0x167c01f8041135e 0x19dc30e80c704d2) (w 0x1c9a10bc5a70c22 0x117444c8a810972 0x120c1e284150aae 0x197403f8085022a)) (q (w 0x19fc2e182170852 0x85e16a87f0810b 0x1b4129823d0235 0x2cec46584290b86) (w 0x25ec1aa423d8cfe 0x94e04a80910116 0x10411b822f0c59 0x19dc30e859f050e)))))))) (q (q (q (q (q (q (q (w 0x8fe128823e85a7 0x8bc27a83530c59 0xa1c47784dd046e 0x1f443e681711522) (w 0x1a5430e87d30f5a 0x8fc14242518cee 0x1c045aa87c6847f 0x10411f828685ab)) (q (w 0x16e44cb423f82e2 0x45c246891f03a6 0x11208bc08b0122 0xd3c1ac84b90aca) (w 0xd065158829008b 0x188c08c823f0239 0x16c42e5411d8bd6 0xd6600483538086))) (q (q (w 0x7ac4d0406b80d6 0x1f621dcc67f0d0e 0x11221dec7cb0c4a 0xcdc4b143bf8762) (w 0x23b4014897487b3 0x23dc22082d68053 0x8c62d385c50462 0x55c37887e11265)) (q (w 0x5dc27f85110462 0x273c3bd87b712ca 0x1eec0b9816b0a06 0xb5e1c586648463) (w 0x1a821c5c9ad1139 0x4a1f0c0eb071a 0x1ff424e84db08be 0x1a543fb87f30fe2)))) (q (q (q (w 0x27b44b943ed8cee 0x101624f853887eb 0x103e39c868b1039 0x8d463b807f0579) (w 0x1a542d3862312de 0x150a15ec6770d7a 0x5f44b944358492 0x72e0e5897282fb)) (q (w 0x25ca0dfc1bf12e5 0x83c4b942098412 0x8461088972841f 0x25ca0e3c1c712e5) (w 0x1344b941838306 0x8161028972809b 0x25ca02bc05712e5 0x5fc4b9405980b2))) (q (q (w 0x896112897282ff 0x25ca111c22312e5 0x21844b941bd837a 0x10f64fb8972886f) (w 0x2c3a220c9cb12e5 0x252c4b9444783de 0x11665bd8972889b 0x25ca22dcbcf12e5)) (q (w 0x23ac4b9446f976a 0x11de0f78bd088eb 0x25ca241cb9512e5 0x2fb44b9448d96ba) (w 0x12ee45889728923 0x25ca261c94d12e5 0x23844b944d592b2 0x138e635897289bf))))) (q (q (q (q (w 0x25ca276c8e712e5 0x33544b944f3980a 0x6ee0dd897289f3 0x25ca137c1ef04dd) (w 0x251c4b94513926e 0x147e5b389728a37 0x2902291c94912e5 0x7bc69c453f83de)) (q (w 0x9c613889728a9b 0x25ca27bc4f712e5 0x2e244b945559356 0x159e61c89728acb) (w 0x25ca2b9cba912e5 0x24ac4b9459396c2 0x168e47689728b2b 0x25ca2d2cbf112e5))) (q (q (w 0x316c4b945b7999e 0x173642b89728b97 0x25ca274c4e912e5 0x28b44b942dd85ba) (w 0x4ce09989728bb7 0x1e922efc5f712e5 0x29844b945e383de 0x17d60f788908bcb)) (q (w 0x25ca0f7c1ef099d 0x1cf44b944cf92ea 0x9ce13989728bef 0x25ca158c2b112e5) (w 0x1dcc4b940bf817e 0x17f63c689728bf3 0x25ca303c75512e5 0xdc4b9453d8a7a)))) (q (q (q (w 0x6760ce8972806f 0x25ca0d0c1a112e5 0x14c4b9444f889e 0x184e575897280a7) (w 0x25ca101c20312e5 0x16444b940fb81f6 0xc2618489728b23 0x25ca30acbb712e5)) (q (w 0x96c4b9461b8f72 0x114e229897284b7 0x25ca0cfc19f12e5 0x253c4b946259276) (w 0x18a631489728c4f 0x25ca16bc2d712e5 0xa44b9446988d2 0xa9615289728053))) (q (q (w 0x25ca315c74b12e5 0x1444b943bd877a 0x7600e897280a3 0x226231dc0250229) (w 0x17be3d388530bde 0x190e24d8d310949 0xb42322c4530b45 0x97c0ab464992ae)) (q (w 0x15e417d864b043e 0x18ec21083350482 0x1b3c3f286370d96 0x1dac3ad87610b8e) (w 0x1dbc13b860909b6 0x214a19ac0070eea 0x16410745798952 0x84c46b816702e2)))))) (q (q (q (q (q (w 0x169c52483790c46 0x9dc082823504ee 0x1b3c3e84105866a 0xdd45dd85fa8caf) (w 0xcac282850b0a1a 0x31c65786d70356 0x19e42e2807f14aa 0x19fc2d386750d62)) (q (w 0x18ec15084a90b8e 0x18ec32b850b846a 0xcd42bc82a1020a 0x20640b3892e820b) (w 0x17ee2d3862317be 0x267c32cc1410bd1 0x10a331c0590bf6 0x222c00485c98b92))) (q (q (w 0x22dc0b8891f050e 0x18dc11a8663043a 0x169c31186110b8e 0x199432c8aa08ccb) (w 0x206c41b80cf0eae 0x4143eb878f1056 0x41619a80070af2 0x9dc01989430bf5)) (q (w 0x941f045798542 0x142c2bc43e18af2 0x41419a87c707c2 0x1c02082c1050ffa) (w 0x35642e983e18b9a 0x195c3f2863b022a 0x9dc30687d70fa2 0xcd413b82028a17)))) (q (q (q (w 0x87c17683da8af3 0x292455786cb0442 0x4210fc2a10a32 0x1b0c328855b07a6) (w 0xbb4008c5f10bda 0x11fc3c4822185de 0x12c420d86cf09c2 0xf6e6c2833487a7)) (q (w 0x23722adc2f10031 0xf4a2f6c57907b6 0x1fac30f866d0c6e 0xa842858d030a32) (w 0x18ec2c483350836 0x1ff408285790bda 0x84c2ca410587b6 0xbac37343358356))) (q (q (w 0x41608285aa87b7 0xdf4215c42b0089 0x15e6251862e8a17 0x31c166871f0245) (w 0x1fc04b821912b6 0x188c14288ff0502 0x236c3bb42198b4e 0x17b60b38210859b)) (q (w 0x18aa18bc3170501 0x16a4082462b825a 0x19960d3811a8caf 0x34c1d8836302c5) (w 0x25401f89af0f96 0x1df43b0865d115a 0x199e08a85a70bd6 0x3440a6800b10e5))))) (q (q (q (q (w 0x45432e88ad02c2 0x2242ed87228cd3 0x1c040b3828500fe 0x188c40c8213041e) (w 0x25c3cb420f8b4e 0x9b4143887b029e 0x243c13645db82e2 0x2482339c77d0fa2)) (q (w 0x8d417785db0f12 0x9043c982570ce6 0x146431b821d14de 0x1af42d386230c22) (w 0x12bc29a467b8cee 0x1b40c344af896a 0x240a781d50372 0x9b45ef8281050a))) (q (q (w 0x248225ac171123e 0xbbc5ef82ed02d2 0x12d43e88789046a 0x11fa342c21d08fe) (w 0x1c0225ac21d096a 0x19ca107c20f009a 0x87453782410536 0x146431b87cd0f26)) (q (w 0x16b2339c5a70c22 0x247c43d82870012 0x6b449085b502e2 0xa7414d82d1029e) (w 0x18ec10e86850652 0xeca345c235095e 0x11644be834d079a 0x114440c82f90e02)))) (q (q (q (w 0x1a3e3ec87cd0efa 0xfc4d782cf0f95 0x13bc13e81750b3e 0x26da167c7d10efa) (w 0xea4263887509b2 0x1fc208840d06a2 0x1a542d38623050e 0xf34213440d8cee)) (q (w 0x1f2c22c834d0cd6 0x167c01f89af0e02 0x10c4167840d04f6 0x1a3c14c829f0e46) (w 0x1d84052866707e6 0x195c3ec87cd0ade 0x1d0a167c7d1020a 0x146431b8633133a))) (q (q (w 0x9dc10182ce869b 0x16d43ed8664859f 0xb7c0ec82ed0122 0x169c2f584511032) (w 0x8d433b86bd095e 0x5d43ed842883b3 0xbbc20685b504fa 0x1ce433486e70862)) (q (w 0xa6414f829b07ce 0x1e4441c824103b2 0x1af4257842f0eee 0x18dc2f586230b8a) (w 0x13bc28c85a70cee 0xb3c11a8657020a 0x1b9c32c868c82eb 0x10bc1f3829f0e72))))))) (q (w 0x195c27780590bf6 0x12bc2d385c502ea 0xb3c11a86770d7a 0x19dc35e84af04c2) (w 0xb3c11a865709de 0x2eb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,30226503194136351066046496),(2,220454363217926),(3,16644522015),(7,3189349604241559530983359784188592205838155807),(8,3813596228445001228299690996801404757308932130),(9,108202698242202386500862036),(11,71032324934640404693893234),(12,1277980),(14,4685766519349013404740321694326830),(15,1058472920454709362),(18,1761313),(20,8486434619095556284462),(23,3689560502618242146318),(25,1117005969499742240),(26,13893214353),(27,571983915489767939386496106526),(28,129206509092897),(29,16644882615),(34,968390482010407065),(36,9731956782),(38,87420906364974),(39,7637668203529170501777),(40,8523382166934332252206),(41,98967925956654),(43,13892706350),(44,113810124955694),(45,113810057846817),(46,6493965560761608634401),(47,247605841542268906194375720979),(48,1794255),(50,63145347934453737979901992055276314650),(51,56523960509000859153277068),(52,68726725247035),(53,153138881817141263),(56,130869909538296972857040910),(58,1117021915707818015),(59,15704342561),(61,68726658138172),(62,409868250168680467),(65,247604632505777842019316785175),(66,39050737872663491188659257720313217055),(67,129208120107122),(76,20771641853303566356222539050877313030),(82,113262180171807),(85,93693927983656080322551830),(87,65289926773522866186215450),(88,846781213374394259776169328646),(89,2454456319082185917624026996621334),(90,747792256957470458108305096751),(91,284757040001736889547318616086),(92,8080218887670598983702),(93,15772278830),(94,7969808679346279465096),(95,69823841746828046554710062),(96,12550856818),(100,4612136397083970347034),(101,15772278799),(103,450409994475814941),(109,34457706651298201522634779),(114,1116992772810178592),(120,6751778579393078878234),(122,247615815364689620277586534426),(123,10671595665),(124,1950089428668399638),(125,118210050646062),(127,18438295717155610491609113),(128,14832607381),(129,411099983824577139094696388581190034382892),(130,1117021915640709175),(131,138553096519773),(132,409845160357314579),(133,544757697290793402271590973580),(134,1116994972370288697),(136,69823509791004757741273119),(138,1753174),(139,2150190451166623591223145204506647),(140,1288047087694594070),(141,1288047087694594062),(142,8782565639842110285384908540207126),(143,1040432129304018990),(144,166029410254883),(146,517972787932028935),(152,34760307072588737579048989),(153,6899793932026177134622),(154,409875398000893977),(156,138552290803773),(157,138551015727197),(164,7932662951678455308314),(169,138554169057315),(170,13578425000093626638381),(171,14905419600110310195234),(174,932284157676216342),(176,93695994163116321102151711),(177,47834259308566),(178,12081004712),(182,208915598712892),(186,71032878242366126708604960),(187,517973337956999210),(188,30829305680793253087166470),(189,842273745968218226),(190,100616656707630),(191,127004935774254),(193,127005875298350),(194,8670789469293285531807),(195,164379270201350),(196,1139531114798833832),(199,51509917566327511716527200114661572614),(201,265742616732360733),(203,23021081861861438621283703643549888959761766146074),(206,74961924229800237315907630),(207,833264898251276334),(208,87421711753262),(209,927843790100889631),(210,9334894774494520754291),(211,2332739565541955787718727924113423),(212,282276625233717865230715060255),(218,2140029502325308669958),(219,207184276100366351),(220,1342130966965354539),(221,842268247806033966),(222,11611234350),(223,129204227498030),(224,842268248410013742),(226,1002817873374779577945752330262),(227,12550758446),(228,1058448727105191982),(229,15771983918),(231,792357796619918102712984354848),(237,12215115830),(238,7464233779847474707332663710523426),(239,1020100375767578779509097488413),(240,990912328974418034),(241,1693419988130259031),(242,9298145418030335230108),(244,138554237534254),(245,1585333595462623264),(246,16913375373),(247,571996610391591634843256897583),(252,1058448728111824942),(253,1360113478899417102),(254,1360113478899384334),(255,1360112928808026126),(256,68725651234848),(257,1058472368484376622),(258,94019452526638),(259,1139528917520367730),(260,96768433111086),(261,129206509322298),(262,96768432914478),(263,460561752625485852166035193888),(264,93469629595694),(267,75263676019813975220019226),(268,217807135325152645299863293293399162347558),(269,34714790017238424358510784356969220106534003327003),(271,2515318406800537426772649834725408),(272,3813596228445001228299690996801409706117890082),(273,97318390079534),(274,97318121644078),(275,1121523314097201198),(278,52177229451551811489398441050619756571),(280,318542514434560524548827519485558183510055),(285,17531416866987304116436998),(286,2312459631818345799072432349503514),(287,51509897286393485911977136659542229007),(288,175925551767584),(289,9529860139),(290,102816485367922),(291,102816619585650),(293,100067639189619),(294,3367551376800415157656411500290138221190660130),(296,4746653355894327899014987094810646),(297,319785812395024407),(300,32438814507037),(301,716158662750642222),(302,1121499123901980838),(304,5111677286176934997564582982434848),(305,104579721240502737086144538),(306,74961924229784845293609006),(307,9187514494831434080371),(308,8080367521303252688919),(309,103366643761295),(310,11142297321521979711530),(311,747786512751717532398302511118),(312,1121523315976249390),(313,12550660142),(314,75264635128894884081279129),(320,1396146674501828646),(321,1396146674501828630),(322,1396146674501730326),(323,1396146124410372118),(324,986391685038006431),(325,7464223872398003729398358012690466),(326,450406144507265030),(328,1067473522573025395),(330,2332724719933924063843029503696902),(331,981897980946939935),(337,1121509560872722464),(338,5030619483347145372941467804614688),(341,136901680922682),(344,113811266027566),(345,126454441230369),(347,1441184320109936669),(350,318540188954993883128265057253411095240734),(352,24696889392),(353,136351858475181),(356,42921478800310551022362656),(358,9297870614330089930782),(360,1414163272303001642),(361,156547669236452464418905822690118446866454),(362,15772106810),(363,74961333843887644526100512),(364,166029410254886),(365,32702481944835907557267900779897069759251102302239),(366,824257699667869742),(378,2535598338408342583508072608956450),(379,1058472918575366190),(381,1441218405239021600),(384,1135036313882026186),(388,87421711728686),(390,708172733762614003680923615263),(391,1135011022429913265),(393,37783248919039348715167778),(394,623992506203507665308861448224),(395,93700089475438910080737318),(396,1117019716349010086),(397,9298194897142962077738),(398,129208053096635),(399,30225322453890247405338655),(400,11806758473766678151200),(401,41210266679732800277881856804195139612),(402,9298086856939648475168),(407,129207784546347),(408,303),(409,175925887369248),(410,932332537328812075),(411,14161666199),(412,71946777681972486200700469567958466566),(413,287),(414,1135026962529189920),(415,9298140881440928882720),(416,76473229078271665967931506),(417,127243907144467899847467030),(418,3959816221),(419,8523382169133892862102),(421,1121520566727778418),(422,6862904936484074618912),(423,14228750536),(425,153138881213095942),(426,179226167271430),(427,179227241013254),(428,153138881548664847),(430,11806974655894640771104),(432,138549136678973),(433,319780864592592911),(434,32040223802814887383883816),(435,97020761649607368019206182),(436,8782530964222715566986650928168974),(438,9150643533480527052914),(439,69823103431138356519755798),(440,16644907145),(441,34760380900121621943738400),(443,22146662475),(444,69519949787682791498407968),(445,1040451924674601102),(449,38884340751522155733314901302281756699),(450,8523328037415396040718),(453,129207784177823),(455,9150422830152092696608),(457,91282532722869768208785422),(458,5111746645578704141158315672911919),(460,51509958133631061579194132508990234642),(462,103370795438887662946811991),(464,113813011087375),(469,3689758690142327160838),(470,623991301078208245861194129434),(473,450406145715478562),(476,1040445321496985632),(477,1135043459364593779),(478,7018337710537372757145049637437466),(479,563013181447528522),(480,972895731307823218),(481,120410819158130),(482,120410953375858),(484,9298140884737584881694),(485,19109822904841900322993826641530314778),(487,12765561280206480253002),(489,3813863028596215555659879890853733951368265775),(490,309521583812335521930863247394),(492,8338860668706379456626),(493,12683968544),(494,10604478497),(495,102814941667361),(496,7932937708647240646702),(497,284758248927556504176090562566),(498,13356005718149585920045),(499,6368961373795883984928796530057262),(500,806229552631603247),(501,1135020359754833952),(502,614087780763884678417214054486),(503,252227420206399502),(504,73752592536779443454320793),(506,113813010767918),(508,76169041795563252294844470),(509,9150404802559443468318),(510,1540279456911376406),(511,1540278906820018198),(512,74961924144216452305993760),(513,842273747042017394),(514,111838699127129623132520498),(517,76171477279255116050219122),(518,5050854846392788943917650935169062),(519,846827157241300861127171432503),(524,5718760911266417819680),(526,309517352276787436503179739168),(527,901317066686981957298669576224),(529,32989040082969),(532,17594266632214),(533,7933032308978427805810),(534,136903762043084),(535,309519770349819125342000234528),(538,9003029023752843591794),(539,113813010653230),(540,138553096110173),(542,129203757637678),(543,130872972157180921396854798),(544,93469830922286),(545,1558296054712647754),(546,12765664863547799822362),(547,8560329705972183662639),(548,68725584314442),(549,9298217483321558515866),(550,1062978718233223214),(551,42921109613198906570842138),(553,1134994527674662958),(556,1058459725644046382),(557,118211393011758),(564,113810192195630),(565,9150404802556692004894),(566,1360145915297783822),(567,1035927980256378926),(569,792727002435403815),(570,842273196212117550),(571,8523413693780991590447),(573,11807033199947459985440),(575,175925887434799),(576,5801393134317497750423480742182943),(577,1040428282355720238),(579,15436537977),(580,1540278906819895321),(581,1139539912234213546),(582,846779546095403054),(583,127007485534297),(584,101716235460654),(585,940943845724080294949532033122),(588,193520221224992),(591,194620672491619),(592,194621209362531),(593,194621209395299),(594,129208120270962),(595,15705358563),(596,15436898419),(597,15705333875),(598,235859405758615),(599,203417369485362),(602,6491138687271034080913202864381999),(603,13892845727),(604,119311441690777),(605,1058448727910498350),(606,37783175091530654948974624),(608,1135036314217308274),(609,932332544376094766),(610,1612345298024603689),(615,8486434619096227373102),(616,136903761952921),(617,1035928531555762223),(618,1040432130646196270),(619,747785607533313106172325617711),(623,1044962122311065646),(625,1117019716348993582),(627,1139535512979595432),(628,120409074057262),(629,166029410197518),(630,129207784308782),(632,819742001720664094),(633,102816149545006),(634,4243233078741328805926),(635,720663361889640494),(636,824251650273296430),(638,563016481593188412),(641,416),(644,1058470170803388525),(645,71032324934667892685979762),(649,87971601793070),(651,307042076882518938999410982946),(652,413),(653,87421510402094),(654,138554371817644),(655,103366643630126),(656,138554371571884),(657,102815008735278),(660,65894352893430876057370655),(662,1666451723256750181),(663,199018853261347),(664,18136064266755552825303066),(665,127008023109647),(667,86445796980707317411733530),(669,134705409581170),(670,139100771557422),(671,126455716831279),(672,9298275971831859372064),(673,134155586650226),(674,134154512908402),(675,1017933376915914866),(678,126455045496879),(682,1058470169864003630),(683,6174736416),(684,13724918087124272185396),(685,10469482555),(686,921139219441970303187357696050),(687,25841274978329),(688,136905641074802),(689,136905640812658),(690,1058449279075696686),(691,11812429870),(692,7505387856700126030729720984199195),(693,1135036313881903276),(694,1040445321496690720),(697,76169300311219302474825774),(698,1135036313881780394),(699,206724829847640),(700,886472062269703258505560383535),(704,8043600154838469697559),(705,517964540790104090),(706,1121524412870746278),(710,37783175023969513712836634),(712,842273196547661870),(713,1058448728715903022),(714,932341891298746414),(716,8634112167667781435434),(719,17594266599438),(720,284756435538831614969550995487),(721,932333094467485742),(722,1139539913509019694),(723,432),(726,213857293451270),(727,34758831188952051725107226),(728,216056316706822),(729,824246153520562329),(730,14315123789751604543522),(731,129207784562734),(732,222653386473478),(733,175933739204640),(734,15089887040847405711394),(735,842273747646120104),(736,15436308582),(737,3514655),(738,3547451),(739,3383355),(740,213857024991238),(741,1058449279075876910),(742,968361341327908910),(743,3318031),(744,76473598062703732787036274),(745,66524144853024),(746,111829881547431942942285874),(747,33798608172834084806772845579677294219875745857570),(749,28319961776024174450385405958832147914071671693352),(750,120410617782426),(751,113810863341614),(752,3383583),(753,79168864116768),(754,129758144356398),(755,14508844000472858901004302),(756,113810192195741),(757,3547423),(758,93468018196519),(759,916146661986465927071563407410),(760,14794739135668052885538),(761,3187043),(762,79168595681312),(763,8523413693231168675886),(764,1116995523334570030),(765,42921109613199456930742304),(766,136349039394862),(767,3186987),(768,8117414156033902870561),(770,3350827),(771,9150517408498549981230),(772,1116992773749678110),(774,1116994974383554617),(776,3547439),(777,113811266052142),(778,91269868142638),(780,3383607),(781,842259994824155166),(782,3449143),(783,66528238829624),(785,3547447),(786,129758144454702),(787,797232252403957793),(788,1058466322848145454),(789,120407193927713),(790,264949393471234821048244518918),(791,13208332681418425950255),(792,2515266397298923014271456770277404),(794,87421711728785),(797,704545),(799,94909974701381909530165295),(800,3547457),(801,916146661986501892092209881143),(802,9298091346244081254446),(803,6899906535768945041562),(804,33800726736819472334964161045312848277314386149382),(805,27179909204),(806,27381235796),(807,3318087),(809,3318091),(810,563016481593032760),(811,1139539913777561655),(812,113810125070489),(813,32946549336235423377457186),(814,10551929453568162258970),(816,614087779435349809389650755616),(817,5030550136942472537839777482129440),(821,68725584363552),(822,3514711),(824,4612167958567057743904),(825,69520097294050047528656928),(826,30790016974870),(827,420),(828,3514715),(829,313090684633481316903113750258823603806240),(830,10200817688),(831,428),(833,284753715123569972545816076314),(834,276896103665739471973434923056339386964914304079814703),(835,3514721),(836,30225064149929771279728646),(837,2268332881595202464728532426447414582028789468351680602145),(838,138550948626493),(841,968374535870193809),(842,3449191),(843,6369444173129812637842476311650351),(846,36271648864090106494255138),(847,11585037196439035723823),(849,424),(850,3481963),(853,421967084667289578646179748031015021772834),(855,13825720353),(857,940872213216484013513196142681),(858,4612176956969749643298),(859,309521281802273096545469743136),(861,3416435),(862,3449203),(863,9298140883638609731611),(864,10201727009),(868,14942272545964605792262),(870,13872514559911175979064),(871,66527366406200),(872,9298276030116714438770),(873,76170370127765344327311390),(876,8523238036351483216022),(878,37782621630635259220787234),(879,32989308600346),(880,14020966716625668972576),(881,411078048925814595148352666896638757109794),(882,136350046027809),(883,4026925088),(884,76170370127775239931953182),(885,68727262249052),(888,31133529438104465258635282),(889,12214255649),(894,986406526230118514),(897,517972787932479526),(899,75264155662188648540119154),(905,63779392733266),(914,6174736409),(916,8671010161618616500338),(919,103916399558813),(922,113808983547975),(927,4694475664285441633123424192337446827991564322),(932,2535598340524258100388636762972194),(935,9298140884733759062046),(937,614088988361052308435596820512),(942,1139531115805270173),(945,747805852612901954708832616486),(950,120960977576123),(963,767579347320991775760293568543),(969,3758481440),(970,8486322015906839584791),(971,411077715827796721407849408258558233034758),(973,13577920657415480377392),(977,309521281802273096545536852000),(980,202317388120111),(981,52174349017582079009859655311515041832),(983,224308761493597),(985,102265185058849),(994,14942074387581001416719),(996,1117010367815032890),(999,247724370401951767),(1002,391843406298734618),(1006,26391433527334),(1007,224307083714589),(1008,14942272559708702466054),(1009,37481165033586331208056864),(1011,68727262240860),(1012,579412160151347907671460593696),(1013,66527433523256),(1014,66526359519264),(1018,113260167397464),(1024,12987624833854984609824),(1025,8671010163818981802098),(1026,50583642456090),(1027,963870386419859479),(1030,563013182521401386),(1031,411078048925822023393198867443441444667426),(1033,1441278886632980512),(1036,3758489632),(1040,8633639236378512752680),(1043,1396214294534086694),(1048,16616546745664767841152858179516882950),(1050,1058473471284658290),(1059,986407080079966322),(1061,138549069316129),(1062,68727262240828),(1065,129207784661199),(1066,15839617231),(1068,224307083681879),(1069,58830449360938),(1073,2066251526631850164238),(1076,8338914727845095194738),(1077,166029410222094),(1078,3383599),(1079,8080367507011749019670),(1080,75263159303789047847223432),(1081,207184275764797446),(1082,63779392602162),(1083,8486484160886587252763),(1084,126454307012641),(1085,11437373171306787553299),(1087,96723216208173269390852128),(1088,1695899),(1089,1035941726299537454),(1090,1017933926738862194),(1091,3088695),(1092,13893189647),(1093,7870322672225898957079418149060642),(1094,563008781253206042),(1095,837770147146154099),(1097,3481959),(1098,11807033183452638183479),(1099,11409670193),(1101,11141234737),(1103,127008023109834),(1104,9150625516333104226419),(1106,2213875027614258954266),(1107,15503909071),(1108,4612136429521509613602),(1109,4243016879570600337430),(1110,10551929453568162258958),(1111,129206509478030),(1113,113260167143483),(1114,8458388797232750554108603306311706),(1115,175925618925600),(1116,113813010628679),(1117,13892698183),(1118,113812742332561),(1120,1053955566462165035),(1121,66526292402208),(1122,1121520564580032626),(1124,12618090908207934595091),(1126,9150404802557564420126),(1127,11142315338119512449038),(1128,4243016879569996300310),(1130,968374535870169230),(1131,1396182408629731366),(1132,1441220604195176496),(1140,123617129618055172626784290),(1144,1441220604195176480),(1145,1099002568590942322),(1146,8154429267762761384050),(1148,1116978479696125980),(1149,1116981228945514616),(1151,4026990640),(1152,986376289995956366),(1153,119857371365409),(1154,1630427866859126826),(1155,3481903),(1156,128653464518689),(1157,481918149437308975),(1158,3209985700644386029599),(1160,2810167),(1161,119857237147681),(1162,3449175),(1163,1396198901304148006),(1164,3088727),(1166,1135009372893020214),(1167,463901001410535438),(1170,9297978718315480530976),(1171,1117010367546597430),(1172,3416445),(1174,522480784801194034),(1176,12550627361),(1178,752164366870962246),(1180,2176931999320511864846),(1182,175925887361056),(1183,12617998514),(1184,4612167954169078341664),(1185,113260369141806),(1186,10671480878),(1193,127008023109774),(1198,1121511768487010418),(1199,8634112156672665083962),(1200,68723436552224),(1202,8634112154473641828406),(1204,1135035759427665981),(1205,8117526745474831425681),(1207,8633787858466026315806),(1208,1035927979517403175),(1211,3481969),(1212,15089999657227509891106),(1214,113809185431598),(1215,120410080493651),(1216,91277847448039477437923375),(1217,8486484158686758821927),(1222,13892837526),(1223,3689727145700864884770),(1224,102264178425886),(1225,9298275992726473170974),(1228,1117021357562339383),(1231,136349642858551),(1235,108203325485547936780050479),(1238,15772434587),(1239,129207314800782),(1242,104576326557677776622018591),(1244,12175328520238732140563),(1246,247604632505755320172889235479),(1249,2029367053930090143766),(1255,3416427),(1256,13355960682153647882282),(1260,136353266737207),(1263,103366643679391),(1264,1342132619454136363),(1272,3023159),(1276,1135033560404377661),(1278,13892698187),(1279,87971601793169),(1280,32438948806682),(1282,842273747041992818),(1283,119311374598343),(1284,127008023109791),(1285,1121520564311597170),(1286,129207314800838),(1287,68723436568618),(1293,14765744338),(1295,1630371791766306890),(1296,3691380761),(1297,1040449725517127830),(1303,932332544308986001),(1305,113812742193227),(1307,120410617757883),(1313,32989308665882),(1316,66524144861216),(1318,113810125045910),(1322,87421510402081),(1324,1058473471284396146),(1325,136351656902713),(1326,68723436544032),(1329,8670811987840037240947),(1330,916146359718113035518802288690),(1331,986391134678106271),(1332,824246703410585742),(1333,842273197286178931),(1334,1612355193965133894),(1335,4026916896),(1338,517946946456313882),(1340,1058472916629209118),(1342,1139539913039143069),(1346,11437373169657520209951),(1349,15839617250),(1351,13208413755560050876454),(1352,7261682063565781206096727329161263),(1354,932333094467453073),(1355,87421509443607),(1356,1441182120482701337),(1360,1245217),(1361,990463861641951598581708652594),(1362,986375740105826446),(1364,846781213374394259773753311238),(1366,4243233054552609906714),(1367,4026990624),(1368,1135036313881903306),(1382,1711436585663029340),(1387,136349911810081),(1390,129207382007995),(1392,1378133375638200343),(1393,102265050841121),(1394,129207784521915),(1395,6125901788082387373775800200724527),(1396,767579045237236939775961128998),(1404,129205234262173),(1417,1441184319908610073),(1421,1441220604195110944),(1424,30225285546890752019488808),(1430,129758144053347),(1431,130306826453197),(1436,932332544577454225),(1437,481917599077490714),(1439,1040451924875927757),(1441,58280827846731),(1442,1612398075321311330),(1443,1441220603389673501),(1446,13893156879),(1450,15772278929),(1455,6973711533054328791094),(1462,139100435710006),(1463,7896026206101379940494),(1467,2029358041783033077782),(1471,102816485294234),(1474,1139531114798727325),(1475,932345188020830254),(1478,124807925784691),(1488,1135011021960126620),(1489,1040455773099507878),(1491,6899906535768877908119),(1497,120407194779790),(1500,120407261962382),(1501,12765664862997775466522),(1513,1612398074918617126),(1514,1666447868322136114),(1518,11031603344631304355874),(1519,11437499272096421175334),(1532,6494015110253986848910),(1537,1053929182612791326),(1541,1657391190574424112),(1542,1657391190574424111),(1543,113259899199545),(1545,1135026963468754974),(1547,1116992773615460380),(1548,1040455772025569327),(1550,136353804386393),(1554,127558851780647),(1559,10604380193),(1560,65288783476248604570755208),(1562,199018785882147),(1563,13892935822),(1565,1117019716348870822),(1566,1135043460975263849),(1568,824246703410593945),(1570,1117021365884239977),(1573,1585335794418778144),(1579,111613048217770),(1580,1693419988130259000),(1587,842260551761535118),(1588,1695915),(1590,136899801874462),(1595,11437499272096421175318),(1601,1035941176207073319),(1602,3408030),(1604,8633913996085943459883),(1605,118761685925911),(1607,69518842685763405895426071),(1610,9150620988537844391975),(1617,1441184869798633497),(1623,517946396431958042),(1624,1035914785915191329),(1627,1950125162796302374),(1633,138552290803805),(1644,123616354679158742280585245),(1647,3357573164031870754841),(1649,136351656837177),(1652,138553096011869),(1658,123617277286604795088936994),(1660,11437526291494759424041),(1662,981897978933895195),(1664,6937208072123024176724667607474198),(1665,3506223),(1672,136901412487222),(1681,10470162465),(1682,1693419987324821559),(1686,136353267761209),(1688,111829881506892948957519927),(1693,1135035763588415581),(1698,108203104088588605979025455),(1700,9150639005135377129515),(1703,708177872841491411418101317646),(1705,10604445729),(1708,1116994972370542650),(1711,1135024764043100249),(1713,138554170261613),(1714,14020660531782042222652),(1717,9298140900131283918875),(1718,9298212957725321977899),(1724,1040455771018895529),(1730,15772278943),(1741,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e446a780411061 0x297412082ef0eee 0x17ac28c8637127a 0x29743bb41d98b4e) (w 0x103216fc0a5059f 0x5c41e6c1150862 0xa6441c867b0e72 0x15bc3c98a5d1532)) (q (w 0x1af425785190c6e 0x19cc206c2350cee 0x195c08284ef02ea 0x10461ba850882eb) (w 0x283c22480690356 0xec42c680d51826 0x8d4425863b1206 0x1a422e8600884f))) (q (q (w 0x14142ba850d03da 0x283c53a81ab018e 0x1ecc11a884b05e6 0x1a60ba84a90cae) (w 0x2b8c38080dd04b5 0x113e063844e83db 0x114609680590b46 0x141613b820300d1)) (q (w 0x14260348d850f8d 0x184428c86370d15 0x1af42d385c50c46 0xed420245758cee) (w 0x16f42da85ad0d22 0xa6c0b8816f080b 0x2a5c33a8287053a 0x29d40a781ad018e)))) (q (q (q (w 0x12bc2ba82f3141e 0x1af40348509046a 0x14142d386770c46 0x15bc27781750c76) (w 0x69c2144069820a 0x10bc3bb8d4f1ad6 0x19dc2f586bd095e 0x16b20bac2350b4e)) (q (w 0x222c143887b012e 0x1ad41ba83ce834f 0x118437083a30d66 0x1c043e5897d0cd6) (w 0x1df4034856f00c2 0x1f6433f86790f9a 0x18dc12086db0cae 0xf3e3e381050a32))) (q (q (w 0x1ce2282cbd31419 0x337c08a807f002e 0x2074240803f0852 0x195c3bb8d4f1ad6) (w 0x169c2f5806904ee 0x142600684c6802f 0x21dc3a488730a4a 0x19dc34a859f0a62)) (q (w 0x1b6c179816d12c2 0x146431b88f10536 0x9e413d82330dd2 0x64414d87ab02a2) (w 0xbcc4b088f102da 0x15bc2778061002e 0x18dc1e780690cae 0x169c2e285190db6))))) (q (q (q (q (w 0x14243fb4531820a 0x1a543a488730a4a 0x1b6c0b689610cee 0x18dc478859f0536) (w 0x9e40a882f30a32 0xa6c3d5823304f6 0x25840c885a70b8a 0x1b6c0b6863711e2)) (q (w 0x1ffc3b282f30a32 0xa5c3b2415189de 0x15bc29881508323 0xf3c03481050cae) (w 0x297400b8296820b 0x41416a82cf010a 0x5e034865704ee 0x5a042c5270e91))) (q (q (w 0xe8200bc2770406 0x874317891f06a2 0x142c33b86951072 0xa1c251811500fe) (w 0x1ce416385f30bb6 0x29bc120888b0536 0x5c416c87931532 0x1e444178839043a)) (q (w 0x184428c863709de 0xfac52e85a70c46 0x195c27780170ce6 0x2ec357801780d2) (w 0x1412082c2770406 0x1920a8c8530936 0x247c0d583590156 0x304c3ad821d05b2)))) (q (q (q (w 0x18ec0b8887b026e 0x54442582f31206 0xacc3d981710d5e 0x146436d80170cae) (w 0x19e42d386230c22 0x41433b86950cfe 0x17cc006857880cb 0x247c0a7888b06a6)) (q (w 0x21ec10c832d04da 0x184431d812d02e2 0x19dc34a85a70c46 0x3614032400d821e) (w 0x320a8c7c70157 0xbcc0b687f709de 0x5443ff85190db6 0x195c08280650156))) (q (q (w 0x3e2006c01700d2 0x1ce4337829f0112 0x1afc3414017881e 0x5c32c868d0eb2) (w 0x1f6411a881d0762 0x1af42578260802f 0x1ce2032c2350cee 0x328a034c9611442)) (q (w 0x1ddc39c829f01fe 0x1762055c5190c6e 0x23c04b80d9000a 0xfea002c6751486) (w 0x18a406cc7750836 0x3e61c3889f022a 0x305a07fc41b06e5 0x198c2fd83e7068a)))))) (q (q (q (q (q (w 0x19dc2e286bd0a5a 0x16413b84ef0b4e 0x546461881a820b 0x3e408a810501b1) (w 0x9dc00680750802 0x1d9207cc00d114e 0x17ea082c00d00ea 0x1c1402685cd14b6)) (q (w 0x3e413b87c7020a 0x86607c8704820b 0x86402689d90bf5 0x3e413b87c701b2) (w 0x41408a800d00ea 0x6340a686aa81f3 0x20645ef82ef05da 0x12bc2d38623155e))) (q (q (w 0x41611a86770d7a 0x23c270817915d1 0x19d43f58623012e 0x5e620d82350b4e) (w 0x13c407c863b097e 0x1d6c3b082770eea 0x10f20c6c00d00ea 0x169c31188d702ce)) (q (w 0x113c27b4219846a 0x4b410c8715009a 0x3e607c818d03da 0xbbc1768cf90d11) (w 0x23fc3118097011e 0x8d42d386750c76 0x1d6c3b58793043a 0x9dc3ba84f10ec2)))) (q (q (q (w 0x8662e987d6831b 0x174c07c423381f2 0xa6c177873e84c3 0x29745378677053a) (w 0x9843c7882b0f26 0x3e400684bf09de 0x1f2a119c233046a 0x125403585ef0b06)) (q (w 0x75413f81fb0f8e 0x25c04786310f2e 0x1af41a1825f09c2 0x23fc30f87eb0c22) (w 0x195409e85a70cee 0x1f343e48ae3043a 0x3e400680750efa 0xa84119863b004a))) (q (q (w 0xcac0fb836880d7 0x29540638a43195e 0x23c5ef84af029a 0x19d431186bd00fe) (w 0x8d431d85a70cee 0x3e40c6806b04c3 0xa84119800d00ea 0x171434b88d880d7)) (q (w 0x9ee17986410c46 0x127c2dc83b50a71 0x16d414385f302de 0x31c0d68a9702ae) (w 0x171435e8a4305a2 0xca414e829b0c46 0x8d413085a70cee 0x1ac3eb878f1056))))) (q (q (q (q (w 0x13bc0c682330c76 0x3e40068075097e 0x25c0b7828680d7 0x6360d6840481f3) (w 0x169c130827b0eed 0xa144f8852a835b 0x59c109850d09b2 0x10f42768a8b106a)) (q (w 0x2743948a5b080e 0x129413b801f00fe 0x3403a806b14f2 0x146c0a280a68467) (w 0x6144d6838b0452 0x16940ce817f02ca 0x1d453c8233094a 0x6160358277001a))) (q (q (w 0x67625281ef003d 0x1fc1fe83511831 0x8a62e9818483df 0xa2a119c7930309) (w 0x1ac414bc2ef0a2e 0x20ac3c7851914de 0x8cc14e829b043a 0x12fc27782290fae)) (q (w 0x8a600681850b12 0x174c119c4a503d1 0xb56114800d00d6 0x8cc16a85410fad) (w 0x8a6006806b0452 0xc5a16ac2490815 0xc5e2d3861f0c46 0x1fac0b384d914b1)))) (q (q (q (w 0x111a195c4a5062e 0x12941b88a590336 0xb0c0cc81648337 0xa1205ec0c3017a) (w 0x2f403f81ef1222 0x7ba0ccc27702ce 0x13640618d251232 0x19f40cc8a590632)) (q (w 0x4b4252813f0836 0xa8413b819b0c76 0x306425686208333 0x2f403f82850e52) (w 0x66c114812d02ce 0x340358185094a 0x174421a40bd84ee 0x2f461d815b1516))) (q (q (w 0x9dc006806b094a 0x2f460e832a817b 0x8a4012836d0542 0xf1a0adc06b001a) (w 0x31403c872914fa 0x4fc33e80bd0532 0x29e41b6815b15ae 0x8a4012812d00ea)) (q (w 0x3403581850336 0xdb40cc407584ee 0x1d41198229004a 0xb5203cc00d00d6) (w 0x1d5c47f82991862 0x4fc09e82f30cfa 0x1e43eb8845043a 0x1d4119812d0336))))))) (q (q (q (q (q (q (w 0x34114802506da 0xe12035c06b04ee 0x3408880758a66 0x2f62d4806a80f3) (w 0xe0418040c58ad6 0x25fa062c0bd018a 0x8d46578539018e 0x1d82088c6770d7a)) (q (w 0x132c204415b814a 0xa642a483a90b0e 0x8d463b85350a72 0x1af42d386230936) (w 0x3143e381858cee 0x10b41a3807f114e 0x4420ccc00d00d6 0x44624d81ab0a02))) (q (q (w 0x2f43e386af05bd 0xa6c14e86488337 0x169c2e282610652 0xfac11a86770d7a) (w 0x8d407c8539076a 0x1894030819b0f8e 0x169c33b86230d7a 0x454062849b017a)) (q (w 0x2f429081990337 0x8a63d9815a8333 0x6641c0889f0335 0x4443e3419b801a) (w 0xe0406285070336 0x3ac0ad41118332 0x19dc35e8539046a 0x9459f83a908ae)))) (q (q (q (w 0x4441488b2f072e 0xe04062849b001a 0xefc3e540c58332 0x13bc0ba41118fb2) (w 0x14842f24175817a 0x7b43d94199817a 0x10b464581848337 0x8d424d85390752)) (q (w 0x20720c2c6770d7a 0x61408a83b1085e 0x34277849b0a72 0x19dc35e84af017a) (w 0x2f42b5806b046a 0x6160cc80c50f8e 0x240a130c1ed0451 0xa4631d84270c86))) (q (q (w 0x190c38480f71225 0xa4431d800d1516 0x31400686770d7a 0x61413080bd0a42) (w 0x5d438041858332 0x666062818508b2 0x6140cc837d07e9 0x1b0432c8d228333)) (q (w 0x61422c8199185e 0x13bc03287c68333 0x1af414842c3817a 0x2f400682918cee) (w 0x96c0638a4285ab 0x207448982f30e12 0x1c5c22984f685bf 0xcbc5074301825a))))) (q (q (q (q (w 0x1af416f86430602 0xb5411a863b0cee 0x6140cc82c304c2 0x61606280bd001a) (w 0x1f2c3b080790a51 0x76203cc00d097e 0x2f433b86bd095e 0x175a03cc079046a)) (q (w 0x1e4c53782410536 0x66611a84af0f22 0x1eca03ccd8500f1 0x76605e800d0522) (w 0xe9c03f835102c5 0x44406383750246 0x11841d889910b06 0x18ec09687d90f96))) (q (q (w 0x53c0c64111821e 0xca414d829d05a2 0x1af407c84af035a 0x169c33b86230b8a) (w 0x4440c6c2350c76 0x13bc03c81d9021e 0x1e605e800d097e 0x13bc3e38a5d0331)) (q (w 0x2f42b7800d097e 0x19dc35e85190c6e 0x1f1a0ccc06b00f2 0x6360ec810f031a) (w 0x13bc0c280790332 0x31405e800d097e 0x229c2948760818b 0x1f2c38082230b2a)))) (q (q (q (w 0x3140df800d097e 0x229c006418580c2 0x61403081748333 0x186448b84c282eb) (w 0x2c6c2d78637018e 0x844179821302ce 0x5d402c80170b2a 0x61411a8199022a)) (q (w 0x31405e81bf00c2 0x5d4030807882eb 0x2974277806482eb 0x2f40ba87c70ffe) (w 0xa6c14e836480cb 0x1dac1798a0f000a 0x13bc315884b0eb6 0x4dc09e843b0c76))) (q (q (w 0xb440a7840482eb 0xa6c14e80f9095e 0x188c2e286bd0652 0x5d42d38677035a) (w 0x8d431d84ef026e 0x74405e84bf0f8e 0x1840068065018a 0x189c4be820c82eb)) (q (w 0x66c22881bf185e 0x5d403c8065018a 0x110c321841080f3 0xbcc23083b10b2e) (w 0xb7c36d86790d7a 0x146433f86770602 0x98416a82350c76 0x31405e800d037e)))))) (q (q (q (q (q (w 0x63403c817500ca 0x2f400684bf09de 0x19603c817500ca 0xa2a03cc4a50b6d) (w 0xa7435884170d6a 0x146433582f905fa 0x1f2c10e8a6f0f26 0x15bc25f877d0fb2)) (q (w 0x2f6006806b0b52 0x1e4c12082ed052d 0x1e44417821d14de 0x297428c86b10c6e) (w 0x67408a80bd018b 0x12fc277806100f2 0x3403585a90ade 0x8ca05ec06504ee))) (q (q (w 0x194006806b0b52 0x5d406287c682eb 0x15bc25f84ef017a 0x2f6006806b0b52) (w 0xf1c0af83490ad5 0x31639485470492 0x57e25285a900c2 0x1aba0bac5a903d1)) (q (w 0x34032802502be 0x57e05e806b04ee 0x16a41c680eb0895 0x12940624185894a) (w 0x3140c2815e818b 0x1ac2d480bd004a 0x360328277001a 0x45420a84db0579)))) (q (q (q (w 0x1d8430480d907f6 0x9dc00387750ede 0x10dc3804065801a 0x1f64035ca1f06ea) (w 0x273c4af87d30b52 0x19205ec00d0a06 0x6c44e840c58b52 0xe8c418818f06ea)) (q (w 0x19740b0803f0016 0x188c2f58095115a 0x45428189cf0b4e 0x19dc35e8235095e) (w 0x154c1f286dc82bf 0x9dc19241858402 0x27f20c6c061018a 0x1920ccca1f12fa))) (q (q (w 0xe0c6b54065817a 0x340a98277032e 0x65e43b83ac817b 0x54c120815f017a) (w 0x3428c8637062a 0x1d3c0628065031a 0x6440c68065018a 0x5341cc4065831a)) (q (w 0x18ec2d3862302c2 0xcb400240bd846a 0x2f43ad82f305ea 0x273c2a583e50aa6) (w 0x12bc29a8d310a06 0x1af424e8539076a 0x2f631d82350cee 0x31637286090d9d))))) (q (q (q (q (w 0x2f442585a9000e 0xacc0cd83dd01e6 0x9dc032863b1212 0x2d140bb4065801a) (w 0x16426781ab074a 0x19dc34a82770f8e 0x1943e9895f0fa2 0x156c53a40bd801a)) (q (w 0x133a070c0c701c2 0x53613b8059186e 0x452070c0e108a9 0x3820afc2d71002) (w 0x19dc35e85390752 0xde441b40e1846a 0x38422e815e82ef 0x9dc3fc8177093a))) (q (q (w 0x2f40a685190d02 0x3862d4800d00ca 0xfb40c6c8c30ff9 0x1fe428c868102be) (w 0x340a680e10b52 0x6143ff40e180ca 0x140c4e7849d0a6a 0x19dc35e8235095e)) (q (w 0x1fdc28c86370482 0x384030831502a6 0x1920afc0bd001a 0x31c12d414d829a) (w 0x8046748a750872 0x53403287ff05e6 0x2f605e80e102be 0x49c063807f11a1)))) (q (q (q (w 0x250c070c12d0252 0x2f4096819b0052 0x29d2032c27700ca 0x146431b82fb045a) (w 0x8d400685a70b8a 0x17c411b8aa2817b 0x754092814d8c5a 0x24f414d886b05b2)) (q (w 0x1e4c0b884db09ba 0x1f444af8a910fa6 0x18dc13b877d0f9a 0x1a542d386110a32) (w 0x19400686770d7a 0x5c414c83cc82bf 0x20cc34287330cf6 0x12bc31185190c6e))) (q (q (w 0x1940af86bd046a 0x342d386110cee 0x174c54c883d0ade 0x3403285190c6e) (w 0x26041938bde830b 0x64611a890b02e2 0x6140c885a902ed 0x188c308827702be)) (q (w 0x57e2c480650b4e 0x18b429c82550e25 0x25c04782d907ee 0x9440b8862f09ba) (w 0x1f444af8a910fa6 0x169c30882770f9a 0x3433b86bd0d2a 0xa8425a417780ca)))))))) (q (q (q (q (q (q (q (w 0x146431b88330d16 0x169c2e286230c22 0x19400686770d7a 0x57c31d81770b12) (w 0x31c54b8794830b 0x6cc55681911156 0x57c31d8177030a 0x169c311861104ee)) (q (w 0xe7c3e3415f80ca 0x21ac1a88375007e 0x1f640b8862f143e 0x18443e8895f0fa6) (w 0x273c33b86950b4e 0x57c032800d0a06 0x9dc20681ce82ef 0x19400685190c6e))) (q (q (w 0xc6a0c2c17702be 0x64611a81b30322 0x9ec0b881a70c75 0x1e2c41f8833030a) (w 0x5dc11a84af0322 0x188c35e806502be 0x342d386770c22 0x1974005818e80cb)) (q (w 0x2e0b08095115a 0x83c08a88a10f8d 0x9dc000860d0ec2 0x57e032800d0956) (w 0x56e03288a702b5 0x1d5a0afc5a902bd 0x267c30482f10342 0xa8413b8001017a)))) (q (q (q (w 0x57c2d484bf020a 0x1d6c0bc40bd80ca 0x9dc00086e50c12 0x66c31d8065097e) (w 0x382082c5a9017a 0x66c08280e1928a 0x1843e540bd817a 0x56c08a8095016e)) (q (w 0x1d843be84bf0452 0x2943b240b780ca 0x283c4be8242820b 0x2c3bb86f912c2) (w 0x17ac08288a7022a 0x2f411a85a70c46 0x2e03280b7097e 0x31c07583bd0f8d))) (q (q (w 0x1c04391814509ee 0x19fc33c834d053e 0x3ae05e87d90016 0x84c0d589450419) (w 0x4163ff8961141e 0x283a0adc8a7046a 0x18400b89610486 0x8d4082823500b2)) (q (w 0x2f4032815b022a 0x16aa005c0eb0016 0x10ec3694017817a 0xbd41968a85000a) (w 0x188c31d884d0aa6 0x19dc35e84af0b4e 0x53c17983dd01e6 0x15bc11a884b141e))))) (q (q (q (q (w 0x2f40068077002e 0x7b2002c00b0336 0x16005800501c2 0x142d4800108d5) (w 0xc7a000c27700ca 0x1af411a84af02a6 0x405b82cf0cee 0x482000c00d000a)) (q (w 0x16a4306400b829e 0x5e28c8637116e 0x2de28782fd0515 0x174c14d80170fb2) (w 0x1f4c10e88b714de 0x19425f82770efa 0x1428c86b10c6e 0x87443f4017801a))) (q (q (w 0x38642c81ee817b 0x305c01f8141024d 0x87445b88cf08f6 0x169c30885190c6e) (w 0x31c13b8a6f05e2 0x18dc13b80bd155a 0x3400285a90a32 0x20fa075c0170002)) (q (w 0x1af411a84af097a 0x38408a41058cee 0x1ffc0a088a70246 0x194255827700d2) (w 0x18fc000867f0cda 0x16f455680c70b8a 0x12bc28c86370482 0xbbc17686770d7a)))) (q (q (q (w 0x233c01f800b1216 0x8d40d98a0f043a 0x184400b80eb020a 0x6002800d0b4e) (w 0x23c316835903f5 0xd0c270854f012e 0x18343e48d250af6 0x1b2c33b82770fae)) (q (w 0x1f342d386110a32 0x16a410e800d0fa6 0x18ec01287b3021e 0x169c308800b0002) (w 0x5a43444017800a 0xb6417682ef011e 0x1dc0d9890b1156 0x19dc35e84af0c22))) (q (q (w 0x169c311823501f2 0x5c032c63b001a 0x142d386110016 0x18408840178002) (w 0x5c00087b30f8e 0x2c0328000802f 0x5c00285a70c22 0x1f241f08d588003)) (q (w 0x16003838f0ec2 0x156200bc2770b52 0x22a43f3855707ae 0x1e8c17c89790d8e) (w 0x1f343be80050ade 0x1f6428c86370482 0x5c000800d0fa6 0x16a410c800584ee)))))) (q (q (q (q (q (w 0x1960458796802f 0xa6c17e86b10515 0x8743c98a6f0a32 0x1acc2ab40e18ba6) (w 0x146414e86db1152 0x143c2e9879314de 0x400b87d901d7 0x343e987cd0efa)) (q (w 0x309427d4005800a 0x18c40d7851105b2 0x1fc02740178b12 0x22f41a880dd07fa) (w 0x19fc33687c7092e 0x1ecc6cd8ae30e02 0x1c02002c0050c76 0x136c10f404f9672))) (q (q (w 0x1dd43ad876b01f3 0x87c41e41058ede 0x446411878b188a 0x16423783d90985) (w 0x48600684a704ee 0x1c3c38586fb01f1 0x23e43a687e281f3 0x3e42e680f70ea2)) (q (w 0x146431b82a1056e 0x41408a81210ffa 0x40028589000e 0x3940a2889481f3) (w 0x230c47d875705e2 0x146431b82770052 0x40028007020a 0x3e62c480f9031a)))) (q (q (q (w 0x174c088821d15cd 0x18442c480050002 0x3e607c800d0b4e 0x31631d80c50edd) (w 0x24042a481e310f1 0x19d411585470a86 0x1b2c25380010542 0x3431d80250a32)) (q (w 0x4b44a2812900fe 0x1ff413b8007018a 0x1c13b80c50052 0x187a014c0f9025a) (w 0x349420d82a107a6 0x1624000821d15ce 0x184428c86cb0c6e 0x18ec33f866d0b4e))) (q (q (w 0x3e403b80050052 0x123c3b24029801a 0xa400383fb0eea 0x10943f640f984ee) (w 0x640d080f70dea 0x146431b82a1056e 0x44607b8714820b 0xbc407285cd1129)) (q (w 0x18dc13b81110eae 0x5145dc41218a32 0x39444a8151009a 0x4443ab82f1019e) (w 0x20ac3c78121022a 0x9dc28c8637020a 0x196a067c0f9000a 0x128459d87530fc2))))) (q (q (q (q (w 0x55c348816f04f2 0xbbc2de82d90516 0x9044158d490536 0x174c3c98a6f017a) (w 0x1ac4308800b043a 0x33c28c85a70c6e 0x14000800d04ee 0xc5a067c029097e)) (q (w 0x6ac0b384fb0936 0x273c29288971136 0x88447f40e58a06 0x12fc2c4897d01ca) (w 0x187c270867f0cda 0x1dac692841b0eca 0x30bc37286090eb6 0x1464365863b04ee))) (q (q (w 0x98c3fa40e580ee 0x151c231841b099a 0x8ac00c8ad71226 0x59c5dc828701ba) (w 0x49c03f80c70c2a 0x1407289450252 0x9409680010052 0x19e42d386230c76)) (q (w 0x1c00680cf0cfe 0x15dc008861e81cb 0x19b428c86cb0836 0xb640b482a10cfe) (w 0xbb42d386110366 0x18dc150847f05de 0x12fc2c4800b0a32 0x1dc2d386110c76)))) (q (q (q (w 0xbbc2e485b48023 0x3e63c7882b05da 0x3e423f82790d3d 0xb64467816902de) (w 0x3940d98011043a 0x169c31b86110b8a 0xa400380050a32 0x3406780770002)) (q (w 0xa62d580118b52 0x11c421983c307e1 0x14602880cf8ac2 0x3c057803519d1) (w 0x21a42188d6b103a 0x129c000802904ee 0x43c05585a70bd6 0x3e0068011000a))) (q (q (w 0x3c08a80610901 0x442d385eb04ee 0x2082007c0110ffe 0x54c100874908ce) (w 0x1b6c179816d12c2 0x18dc478829d0536 0x400780af8a32 0x44014856f000a)) (q (w 0x9dc22d400f801a 0x3e60a2871681cb 0x2c4c24483d10765 0x1a439c8d5f0e4a) (w 0x1914072811501f2 0x19b428c8637000a 0x1ddc41787910cfe 0x1ffc008800f00d3))))))) (q (q (q (q (q (q (w 0x1400080af0022 0xa42b7800d0022 0x12040288716801f 0x2ac4538759022a) (w 0x9dc08780a50326 0x3c01480050002 0x1a400885a70bd6 0x3e00887ff0022)) (q (w 0x25842b781530109 0xbcc28c86db02da 0x440008aaf0536 0x3c1798029001a) (w 0x260441c400f800a 0x184410e8a5d107e 0x3c00880050b4e 0x1f841bb4051801a))) (q (q (w 0x9e42508a0109fe 0xb6432985f302de 0x20bc6b681570b6a 0xbb4177829d107e) (w 0x1e4c52e8611139e 0x169c281815314de 0x3400880050002 0x3e0078051097e)) (q (w 0x14642581a10eb1 0x1a6179849500f5 0x4fc09e867d00a2 0x33c1bd408580ee) (w 0x1fc06b805e814b 0x29440e863506a6 0x20e43ff803f105e 0xb641c9898102de)))) (q (q (q (w 0x212c10e87170eb2 0x184400580770366 0x4401480850b4e 0x4dc0068001000a) (w 0x3c09f867d027a 0x34002807700d2 0x297441f4001801e 0x361ad834e800b)) (q (w 0x3e0d7821504d9 0x461d1837510b5 0x802014c74f0ec1 0x1eb43e187b508c2) (w 0xec3af405f8002 0x76a034c0070002 0x1a401d80858002 0xdcc03087b4814b))) (q (q (w 0x22843db8115124e 0x405d84ab04ca 0xda055c0a5097e 0x1dd42b686f90532) (w 0x1c05280ab0ebe 0x2ae04280378002 0x2ac057cc6909a9 0xde052803700b2)) (q (w 0x13141e540ab8b52 0x17c48e82f30436 0x1dec3af80ab0f86 0x1b6c4b287bd0f6e) (w 0x43d687bb0b8e 0x273c33b86bd0d2a 0x1072067c0bb0a06 0x35e4b08201098a))))) (q (q (q (q (w 0x33e00081db019d 0x19fc33c85691775 0x140c4e786770d7a 0x257c03540e58762) (w 0x140c4e787d30fb2 0x20fc69d820080d7 0xb6a082c49d01f3 0x35ac5a680f106a2)) (q (w 0x169c2f5882f1a9e 0xb240a986770d2a 0x65c078c0f9020a 0x2ac035856f00c2) (w 0x15c01b80bb019e 0x1840788814820b 0x15bc1d18375136a 0x2ac035867f0cf2))) (q (q (w 0x45401b80bb019e 0xb32078c057020a 0x1dc43bb896f01ae 0x3c43b7875b0ed6) (w 0x2ec33b869500d6 0xcd436f40d78156 0xc24063868d0dce 0x3c602c80a111aa)) (q (w 0x1fc04d89611a01 0xb415884c30426 0x3c408a83a31102 0x16433f806b0cda) (w 0x35c03080bb0b52 0x17a035c0cf006e 0x15bc3f480ab135e 0x2ac3e1806b006e)))) (q (q (q (w 0x17e0008b870002 0x143c23086b30cd5 0x1f343e987d90f96 0xb72067c5190db6) (w 0x1f40db40d78c26 0x35ac40e8d4f0852 0x5b2078c5a70bd6 0x1b6c07886b705e6)) (q (w 0x140c4e78c350a32 0xdd401480cf01f2 0x15bc05d80610746 0x15c01b806b0b52) (w 0x158423e810a81e3 0x26c14785450296 0xc3c0298211066e 0xb4010837f0986))) (q (q (w 0xe8c440851301ae 0x18405d84a71416 0x3c402c805f0b52 0x26ba010c03700d6) (w 0xc4c426402d970e 0x1f0c17989610402 0x1dec01687bd0b52 0x14a43da402d8f6e)) (q (w 0x1eb43af88a7005a 0x8425f80370002 0xb402b80ae805b 0x2bc042802d8042) (w 0xb6010802d00b2 0x15bc05587e90f85 0xdc010802d00f2 0x15c01080af0002)))))) (q (q (q (q (q (w 0x4b423480688043 0xe24481402d8042 0x12741d1837501ca 0x18ec61782b312fa) (w 0x14e0968468806f 0x5943138c370419 0x25f427c80371416 0xb402984a7185e)) (q (w 0x1bcc0cd80bb00ee 0xf72016c0010042 0x940968c2f003a 0x168a00ec0010de6) (w 0x60c00e89450c2a 0x8409686f3005a 0x1ac40ee401d8002 0x8653787930a32))) (q (q (w 0x874605850d10a9 0x1ac400387750ede 0xb66c2801d0a32 0x55c46785cf0085) (w 0x5ac17682ef0c22 0x8743ee85a702e6 0x32243dd87bd14de 0x1eb43bd87b70de6)) (q (w 0xb400e80070002 0xfa4269402d8076 0x10e05088d5006f 0x11b201bc0370255) (w 0x1fc4c64053807e 0x15c420f87a880b3 0x1a44356849f0a6a 0x1af437185bd058e)))) (q (q (q (w 0xab431b86b10c22 0x169c33b82ed05de 0x87453787930a32 0x1dac2778a7900bf) (w 0x400e84bf0eb6 0x1c01687750ec2 0x1844176824c80d3 0x8742d38a6f0f26)) (q (w 0x1dac3ad84bf00d7 0x241203cc7710366 0xd7c44f84d706ea 0x1a403c40858366) (w 0x1d84000802d003a 0x1e601c8069800e 0x2ae61d8d7917f1 0x30bc055849b0021))) (q (q (w 0xfc0b3812d1aa6 0x169c30881b305b2 0x1d84016821d04de 0x1e43b885a70c22) (w 0x43af8069003a 0x28bc3804007800e 0x743c9810d0136 0x36140034011800e)) (q (w 0x40ed800680d3 0xd4402c83fc80f3 0x23a43264059822a 0x205c0018a6f08be) (w 0xe2d386110016 0x14c04280590749 0x18444e785770006 0x140c1dc866d0d96))))) (q (q (q (q (w 0x4433f85190b4e 0x1c03c8069003a 0xe016848f00c2 0x20ac3c78d4900d5) (w 0x7400080030fae 0xe034802d097e 0x348c550809b1529 0x4609685e9025a)) (q (w 0x1bca016c02314d1 0xc008c0010022 0x29746884003800e 0x437987ad0006) (w 0x16a40014007803a 0x170c0658d4e80b3 0x18400e867f14ba 0xe601c80590416))) (q (q (w 0x1f1411d86c50ab9 0x1b429c40698082 0x95c0348109076e 0x3214537802f0d76) (w 0x1d844af87930f96 0x15bc000877d0f9a 0x1a600e80390006 0x131c40b83e306a9)) (q (w 0x1f7426e81b30596 0x19dc34a86f102ae 0x1043e285b10ca2 0x1e628c86b10582) (w 0x20408a82670e65 0x34459d8429011a 0x20600e80030472 0x95c17780790205)))) (q (q (q (w 0x87453787931272 0x169c308801d0002 0x169c308800b0102 0x1a400e8039000e) (w 0x1544325406980c2 0x11840d786eb02ae 0x143c5378257098a 0x257c3c987cb101a)) (q (w 0x2c3e687d30fa2 0x1a4308869514ba 0x7401c85a70cee 0xa602c80610052) (w 0xc2b785a9019d 0x35ac11e800480d3 0x2c0348a5d00b2 0x42d3861100c2))) (q (q (w 0x1acc24c4079803a 0x1e2040c6810db6 0x31b2014c0290072 0x1d843b587710ce2) (w 0x7401c80030052 0x1e612b80b68053 0x204c10e87930556 0x18dc25f856f0fa6)) (q (w 0x184400585190d62 0x216001801d0b4e 0xb0403585a91ad9 0x74000821d14ba) (w 0xc28c86b1097e 0x169c308800b010a 0x1c01c8029003a 0xe9401a800c8053))))))))) (q (q (q (q (q (q (q (q (w 0x240c06a888c801b 0xe448487b3003a 0x18401480591096 0x1dc42d486d2806b) (w 0xe4014800300c2 0x13a014c0350ec2 0x1b9c02c868d01ba 0xd600e8029043a)) (q (w 0x1ed201ccd850051 0x1d0411883750eba 0x87412c87dd10b6 0x25941ca8c890f7a) (w 0x13e00e80290002 0x20746af81731551 0x19b452e82d900d6 0x14b433f85a70c22))) (q (q (w 0x45403f809b00c2 0x14c0d98043006e 0x184435e800b000a 0xa400085a70cee) (w 0xd401c804f003a 0x19c4688403580b2 0x43d687b70f7a 0xe01c8003003a)) (q (w 0xe401a806100d1 0x16cc6af833c806b 0x1841b080f70086 0xd40028a5d00aa) (w 0x74537868d0052 0xe01c800300b2 0xd8407b85b3067d 0x4540308a6f0d1a)))) (q (q (q (w 0xc014805512a6 0x440038059003a 0x68c3b240038052 0xc00087b0800b) (w 0x1c0018004800f 0x2840c1888e800b 0xa9401d40118076 0xea00ec0070006)) (q (w 0x7400184ab0bee 0x4600280070022 0x1340838aa51985 0x1f1c38287ff0402) (w 0x762d480050006 0x23043e340118022 0x22cc45240298006 0xc3e38cfd0052))) (q (q (w 0x1ac0d9805e806b 0x1f1c3fe87810fe6 0x29425f80030002 0xa8c3e340378022) (w 0xdc00880398006 0xfc10e843e8023 0x303c3fe40378142 0x47c44d809b1032)) (q (w 0x1c0028183128a 0x7600e8003014a 0xe600e80390149 0xd445984190df9) (w 0x1f1c01487050d26 0x28400f821d0006 0x44002801d000e 0xa403540058072))))) (q (q (q (q (w 0x1fcc3c087c70002 0xcc405a401f8006 0xfac00f80031006 0x12fc00180110f8e) (w 0x740028039000e 0x1e0168c40800b 0xe00186af0009 0x1e09680071541)) (q (w 0x1400180010de6 0x2001c2c50003 0xc7400040059106 0x760e380008023) (w 0x1bfc547897d0bd9 0xc8415087bb0f7a 0x224c28c86370c0e 0x7e00083dd0d46))) (q (q (w 0xf7400f8d2d0641 0x146431b801d170a 0x211200fc0010022 0x1b32014c837101a) (w 0x20f441f8c451332 0xb628c86cb0f7a 0x1fda00fc01f0b55 0x201ac7ff101a)) (q (w 0x20343bb403988ea 0x13612280008087 0x2027c3050001 0x70c00040538606) (w 0x1660e6800080ab 0x202fc0ef0001 0x3b4000406981ce 0x216074800080d7)))) (q (q (q (w 0x2050c0e30001 0xb8400040a581be 0x2be17280008157 0x205ac2e70001) (w 0xc2c00040b785c6 0x32e17480008177 0x2067c0030371 0xc1c00040d1848e)) (q (w 0x35e49f800081ab 0x206ecadd0001 0x113400040df95f2 0x3965af800081c7) (w 0x2073ca370001 0xc0da40e9918a 0x3be4ef800081db 0x2b82078c48d0001))) (q (q (w 0x12ec00040f98006 0x4160e080008207 0x2085cb850001 0x191c000410d8b7e) (w 0x44662b8000821f 0x1d8a08fc0031641 0x257400041218006 0x4a636c80008247)) (q (w 0x18c209ec4f30001 0xc06d413f8006 0x52e0dd800081b7 0x20a8c51f0001) (w 0x148c00041538eda 0x57e1ef800082b7 0x20b0c3210001 0x2814000416b95ca)))))) (q (q (q (q (q (w 0x5be2aa800082db 0x20b9c5650001 0x1cbc00041778b26 0x616633800082f3) (w 0x20c6c5cb0001 0xd74000418f83f2 0x64e53180008323 0x2060c0c10001)) (q (w 0x139c000419789d2 0x67612e80008337 0x20bdc17b0001 0x4ec00041a394d6) (w 0x6960d280008277 0x2099c1330001 0x9cc00041a784d6 0x6c62c28000835b))) (q (q (w 0x20d9c4930001 0x17e400040bf817e 0x6de5bf8000836b 0x20dcc6070001) (w 0xa2400041bb94ce 0x7064988000837f 0x27820e1c53d0001 0x3ec00041c78006)) (q (w 0x7362c8800081f7 0x20e7c7870001 0xbdc00041d98c36 0x7b6201800083c7) (w 0x20f7cba70001 0xc19c41c98392 0x6a600181a883f3 0x2100c30d0001)))) (q (q (q (w 0x19c000420b8982 0x60c4800080cf 0x45a0c4c003047d 0xc08e41178006) (w 0xe0018016823b 0x1b9a00bc44102c9 0x14e2106c1d303aa 0x22c036806f12ca)) (q (w 0x3b610680ec80db 0x4160db8105002d 0x16a43fc80ed0069 0x169c2f5811b0012) (w 0xe4063842900da 0x1843b286770d7a 0x6ca01ac011003e 0xacc4258069093a))) (q (q (w 0x16a401a807707ba 0x1a8c36d86a5003e 0x1ff200fc0110a32 0x1ec406c80950172) (w 0x34b462c4035822a 0x146436587f70ffa 0x129c47985a90a92 0x3642d4803481b3)) (q (w 0xd6030801f0022 0x21c206cc03f08e5 0x3f4423816506d6 0x794216834f01aa) (w 0x7842ee80a30202 0x17c1e280af0dfa 0x129c44286d10696 0xd400e801f0022))))) (q (q (q (q (w 0x2bc17582fa8147 0x146431b80ed836a 0x40632e876481fb 0x1ec42f580fd018e) (w 0xa1a07ec1150b4e 0x17ac04a88ad01b2 0xbac2dd40d98c46 0x1ddc3d187708367)) (q (w 0x1ef20dac75b0ed6 0x1dec3db87c30f46 0x8ac0d981b501b2 0x15bc05780cb05d6) (w 0x1f0c064874081b3 0x1a4080877b0f6e 0x18dc08a80d9018e 0x3f42d385eb0a32))) (q (q (w 0x7403080350146 0x19d201ac01f0022 0x32c04a822b0542 0xf7461780690266) (w 0x1bcc31d801d0dca 0x134406140a3806a 0x5422e80a902a6 0x3540b2807b057e)) (q (w 0x42c02880af05d6 0x354c61780f300d2 0x28c074801d07ba 0xd4096802500ee) (w 0x5600884a7003e 0x5f40ce401f8076 0x4f438240358572 0x184057805183ce)))) (q (q (q (w 0x7402f8035021a 0x5600a801f032e 0x7e3dd880d0f85 0x39403bc0cd01e9) (w 0x1dec3db87b50e82 0xbac05d82fb119a 0x28e0a885a70c82 0x2ec3ab846300ed)) (q (w 0x5443c7882b05d6 0x1de05187751036 0x1da051c1c307b9 0x1de2d580a3002a) (w 0x1d7a051c5271491 0x34b40c840a99492 0x30e00285a70c82 0x28c045852f10e5))) (q (q (w 0x1ec400486a30d4a 0x169c2f584290236 0x143fe87f90eca 0x1abc03b80c70186) (w 0x25437f4077800a 0x1dec43940a38b3e 0x197408d808d0126 0x169c2f581150232)) (q (w 0x24e2d48076811b 0x1edc3de850f0d65 0x3266b185988187 0x154408f84dd0025) (w 0x1274009c1d504be 0x358c3fc8d650dd6 0x12a40f487f30fee 0x1a8c44985190db6))))))) (q (q (q (q (q (q (w 0x3661f980cd88c2 0x22b4069836307fd 0x45429b83b1012a 0x1fc4064814f01b2) (w 0x1ec42f5866d0ffe 0x1d940f485a70cfe 0x1240e440d98952 0x1fc40a48705018e)) (q (w 0x5404980050ffe 0x45419d82008093 0x12600287b10092 0x312c2308d630d65) (w 0x15bc3f987f10ffe 0x12428c86db0d02 0x24c00280d90eca 0x762002c077002a))) (q (q (w 0x1c0a002c005026e 0x121c0dc404982ba 0x24e1a8893480ef 0x1de002801d00ed) (w 0x1ff206cc41b0b41 0x1de03b8005090e 0x6ac1d380930421 0x287c406897d06ea)) (q (w 0x205c40e849d0e12 0x25e43734093902a 0x131c32683b309ba 0x6742248167075e) (w 0xe9415a837506a2 0x25f40a581650746 0x34ec41f87110dc2 0xd43c588331046)))) (q (q (q (w 0x224c36d85a70c82 0x146435186a50126 0x39625481750b52 0xa4c0b3807f0091) (w 0x59408682b5033a 0x12601a897d0296 0x203403d80131599 0x146436d871708c2)) (q (w 0x4e24e86a31126 0x16a41f980490e16 0x7444080ca8093 0xd44be814b021a) (w 0xbac06380b481eb 0x8ac40280fd8356 0xec4230880d00f6 0x3d400987170baa))) (q (q (w 0x19dc35e80490a5a 0x16a435186a50126 0x4e07284a902ea 0x15441d9828b1031) (w 0x1ec56686e105fa 0x207c41c84610a1e 0x24c07280130f12 0x190435886db0d4a)) (q (w 0x15bc2d385190d46 0x4e25481750b52 0x25bc37c81990eed 0x39400986a50ede) (w 0x12a40ba85a90d46 0x4c07a8c2e8027 0x4e00a800500ee 0x8140b282b50339))))) (q (q (q (q (w 0x322024c035037a 0x1fc41f987ff019a 0x359407e84448127 0x299408380c90456) (w 0x1b6c33c86bd0fde 0x19fc33b80930fe2 0x4c00a85a90a32 0x30403b84a902ea)) (q (w 0x4e0e68005800a 0x3b200ac2eb02a1 0x21428c8637003a 0x49a03bc00503b6) (w 0x1dc09689450382 0x15ca03bc03b000a 0x29c0dd81410b52 0x3ec5d98127003a))) (q (q (w 0x1dc4a2806b02a2 0x6842b9406b800a 0x3ec00e8547128a 0x5440ad85a9014e) (w 0x129c07d80770026 0x214002806b0406 0x7bc0954013800a 0xa640ce8945003a)) (q (w 0x1403b8015155e 0x1c00280850026 0x1be2002c0050026 0x10c3b840138146) (w 0xbac05740158ede 0xfc4be80128087 0x1ae05487748027 0x1ef200fc01f0f79)))) (q (q (q (w 0x13f203bc7c107f2 0x18ec00a8029039e 0x24e0d580ae802b 0x108c39340a385d6) (w 0x2421440c98272 0x2633f85c30236 0x1bfa066c01d0195 0x33411585a7196e)) (q (w 0x41409e81670bfa 0x7405781e70412 0x177c112870481cb 0x3940b2848302fe) (w 0x1401c80cd009a 0x249c1b940cd803a 0x4543ea87b70f6a 0x39625588a1097e))) (q (q (w 0x1da43bb84650b05 0x3d6011801681db 0x7406681a5009e 0x177c5c683a681f7) (w 0x3ec0b781a70222 0x33207dc5ab003a 0x8c0c740fd80be 0x1aec5ea84128203)) (q (w 0x41e2148c8500fe 0x41c08a82010f61 0x2e3433f85c300d6 0x69c109822b0206) (w 0x31c0cd818d0156 0x3ec08089ad0936 0x1ae2d580cd003a 0x6940278013002d)))))) (q (q (q (q (q (w 0x4e25588a1022a 0x1dc00c87d501d9 0x228408a82eb0026 0x84c05440138956) (w 0x4c0dc80f101ca 0x7403580fd0142 0x4e00280cd018e 0x169c3208d2d02c1)) (q (w 0x332009c013003a 0x220406640178ace 0x4c0af80cc809f 0x1341ed80aa8027) (w 0x84c112822302ca 0x1c14009801d002e 0x4e066815f009e 0x9c071859d0b55))) (q (q (w 0x12ac08181cb015e 0x14009818309c6 0x60c25581030046 0x5e002801309c6) (w 0x5c068801d017d 0x4e002801309c6 0x4c2d480510621 0x160c0468768802f)) (q (w 0x17c45381150872 0x1400985a90142 0x1fc2027c039018e 0x45406387ff0292) (w 0x19fc2e187650cba 0x13c02f80c70f62 0x13e00985a90072 0xe6027815f0071)))) (q (q (q (w 0x281c21688f50735 0x1394248853b0b0e 0x5e428e8271044e 0x9c05785a901aa) (w 0x41406580570036 0x4c02b8017000a 0x7408280af03c6 0x220400dc039000a)) (q (w 0x13e1118704804f 0x3d4027801701e1 0x9c00e801b0142 0x5c00e81b6802f) (w 0x22d431c83328037 0x84c17584cd074e 0x159c06b813b0422 0x7402f802b0046))) (q (q (w 0x13407480050b52 0x6c09180c70752 0xe40f18013002e 0x14c13a401b800a) (w 0x158c00d83dd1aa6 0x4c01c8017009a 0x5cc0878ba0802f 0x6c426f401b82ee)) (q (w 0xd4104801b0956 0x67c024816d0b52 0x4c0c1819d056a 0x67c0118017000a) (w 0x60c009819d056a 0x160d68005002e 0x20e441f8c3d1a89 0x29bc00240138f86))))) (q (q (q (q (w 0x5e17580bb07ba 0x1eea00dc0330009 0xb0464a82a10042 0x87416c800b0f26) (w 0x1a8c48385190d62 0x5c12580b6803b 0x8e64182d8802f 0x1403086a3120e)) (q (w 0x197c4dc87c4804f 0x7ec4c185bd02ae 0xb6417e82f90582 0x29bc005801d043a) (w 0x1a8c48385190d62 0x44c059402b88d6 0x32544c1876f0f2a 0x87416c81fb04da))) (q (q (w 0x1bcc31d86a3120e 0x321435d80250a5a 0x62c013802b000a 0x14277805502ca) (w 0x174c00f40278356 0x4a014c02d0052 0x224c016801f002a 0xa433b861d0d46)) (q (w 0x5c0d58027000a 0x167c08b811a8027 0x140218a6e802b 0x13c425a40138026) (w 0x187409b876f0eea 0x1a8c33b8637120e 0x5e37980050a32 0x4dc3b789a70ee9)))) (q (q (q (w 0x1bcc3518893002e 0x482009c0050026 0x71a00bc1d517ba 0x4a013c1d717ba) (w 0x1b240ab40298b52 0x18421482fd102a 0x9b401187cf1072 0x18dc1208a6f0fba)) (q (w 0xbc02087930536 0x1464358821d0582 0xae35189070016 0xb653782eb0126) (w 0x11841ba82950885 0x18445787b51562 0xbc01f80410f62 0xb43bd87b70f86))) (q (q (w 0xb668186790952 0xd62da85ff019d 0x90416c82fd05f2 0x1d7c3bb817114de) (w 0xb43ad876b0ede 0x14643518637120e 0x1e441c402d89de 0x24c13640399066)) (q (w 0x1e4c00582eb0072 0x1464358821d14de 0x1ec2021c6a3120e 0x7dc381803f0e6a) (w 0x7c3de802f143e 0x1edc3dd87c312ca 0x32144e780430ef6 0xdd41d087648087)))))))) (q (q (q (q (q (w 0x287c1a881fd0093 0x5c44b78703043a 0x1d7c026c7710eee 0x273c48380430ede) (w 0x15bc0168c850d46 0x8bc14d8280805b 0x14014802c8087 0x12542cb40298026)) (q (w 0xb64194829d004e 0x1ddc0b884b50086 0x4dc3ad876b0ede 0x321449486f309de) (w 0x1a8c48385190c6e 0xb600286770c3a 0xb409b804d0edd 0x1a8c4e789070b52))) (q (q (w 0xa43798005190a 0x7c403840138026 0x20c142402983ee 0x52016ca490086) (w 0x241c33f85c309d6 0x1e0401640158d46 0x19dc30e8d2d0fe6 0x140f9801c805b)) (q (w 0x6da00ec58909de 0x743ee804d8356 0x13bc00a81710026 0x174c41b4015800a) (w 0x562d48005002a 0x540db81ab0055 0xb6200ac0050026 0x29bc45b829d002e)))) (q (q (q (w 0x1dbc0b88017843a 0x93c00a875b0ed6 0x241c28c86370026 0x5627780050d46) (w 0x1dec2c481dd16d9 0x1f4378401d8f6e 0xbf40d5837505b2 0x743e181b71562)) (q (w 0x1ec44d788af0f6a 0x29bc01788b7007e 0x1dec3db87bb0ebe 0x93c25484ef002a) (w 0x146435886370026 0x5600286a3120e 0xb4a00ec2530e05 0x12c40a784dd04a6))) (q (q (w 0x1c0c35188931a8a 0xb040ea803502e2 0x22dc005829d05b2 0x1ac431b821d14de) (w 0x5c435189070a32 0x20da01ac24f0057 0x22dc15080390b52 0xd43c4821d14de)) (q (w 0xd628c86b10c6e 0x8dc143806f0a71 0xb6448f81250c5a 0x5c46a284dd043a) (w 0x1dac3b7877112de 0x224c483824f006a 0x19dc35e861d0d46 0xd44519885a806b))))) (q (q (w 0x224c5478a6d03ee 0x1c0a027c03f0d46 0x287c01483751172 0x1f042d487c3003e) (w 0xbc01f87b1009e 0x1eec3af89650f7a 0x5401a877b0f6e 0x1435185a70d4a)) (q (w 0x5c43ee40158026 0x1a8c48381fa8053 0x1460c380ce806b 0x1ec2014c04d0051) (w 0x19a026c03f135e 0x4bc65880190062 0x54096876f0e1e 0x538026))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139102919254184),(1,33069842301540964269821796656253553014387660570652),(2,46),(3,12282224673),(4,17594266632199),(5,20267261987),(6,1040448076047851662),(7,11142315362309238022189),(8,15772467419),(9,8486322028005226135667),(10,8486322015910329475104),(11,53175245381570451223987359618831761440),(12,1277980),(13,136353267761184),(14,284758551601589152613897854999),(15,76170960747876111647948842),(16,307045703659991320074297557024),(17,11142869361696776249386),(18,1761313),(19,32947139744630824361066530),(20,6678414965654012952623),(21,34760417590926342902513695),(22,41210246496357492853045975372047581215),(23,3689560502618242146318),(25,1117005969499742240),(26,26391433527310),(27,130874152897481455849300000),(28,61149599552751706422385747701770092578),(29,16644882615),(33,1396179110094872614),(34,968390482010407065),(36,891799592671363087),(38,1058466321169563663),(39,512543750513423855085523689487),(40,3910907925651811090438),(41,8486322015910329475174),(44,1925291),(45,113810057846817),(46,6493965560761608634401),(48,1794255),(50,27586958524918756138235790225135642005888464773126),(52,14698127515),(54,916146359717950851494646571027),(56,130869909538296972857040910),(58,8523364149776842227743),(60,7464236255425358712152663261577250),(61,68726658138172),(64,1020100375730748351106740092960),(66,1302683),(67,129208120107122),(76,20771641853303566356222539050877313030),(80,1286299),(81,10335264811),(82,10671595675),(87,12617859226),(88,846781213374394259776169328646),(90,103366039781530),(92,8080218887670598983702),(93,16980091037),(94,96723216208173269390843936),(96,1499250),(97,7707895060336757338047296737845302),(98,9150620988540394414110),(100,9298086840444960301088),(103,163834346438699),(107,1540274),(108,299616249814134637253399674911),(109,4206263018957299744795),(110,15772385499),(111,15772123293),(112,37782916819074484688666656),(115,14698561738),(117,309519468155257707632565436448),(119,12617777311),(123,10671595665),(124,168229104672791),(127,36574249253901629412532256),(132,409845160357314579),(134,100617327837352),(138,1753174),(139,262474420197709230964178378775),(141,1288047087694594062),(142,1072090532207275337998464704534),(146,517972787932028935),(148,1040432681274671254),(152,34760307072588737579048989),(154,409875398000893977),(156,138552290803773),(159,307039355139001662269479469084),(164,7932662951678455308314),(166,2268186199260011093222982293004695722995455806136694095878),(170,13578425000093626638381),(171,14905419600110310195234),(175,10604470305),(177,47834259308566),(181,15772434634),(189,100615649935474),(194,87421443252366),(196,6287829258592844106737360927113231),(201,1058445978661765235),(206,136901547188390),(209,100066967896179),(212,34457595844717575797997599),(223,120409141207199),(224,1269793),(226,1002817873374779577945752330262),(227,163834548273195),(237,12215115830),(239,1020100375767578779509097488413),(240,990912328974418034),(245,1585333595462623264),(246,100616723734642),(252,8782565635006296249892509514383366),(253,1360113478899417102),(254,1360113478899384334),(255,1360112928808026126),(259,1139528917520367730),(261,138554237575282),(267,75263676019813975220019226),(288,175925551767584),(297,319785812395024407),(308,8080367521303252688919),(310,11142297321521979711530),(321,1396146674501828630),(322,1396146674501730326),(325,7464223872398003729398358012690466),(326,450406144507265030),(345,126454441230369),(352,24696889392),(364,166029410254886),(401,41210266679732800277881856804195139612),(416,76473229078271665967931506),(421,1121520566727778418),(425,153138881213095942),(427,179227241013254),(428,153138881548664847),(435,97020761649607368019206182),(439,69823103431138356519755798),(443,22146662475),(462,103370795438887662946811991),(469,3689758690142327160838),(477,1135043459364593779),(480,972895731307823218),(482,120410953375858),(484,9298140884737584881694),(490,309521583812335521930863247394),(493,12683968544),(494,10604478497),(503,252227420206399502),(532,17594266632214),(533,7933032308978427805810),(545,1558296054712647754),(548,68725584314442),(565,9150404802556692004894),(571,8523413693780991590447),(575,175925887434799),(581,1139539912234213546),(592,194621209362531),(594,129208120270962),(595,15705358563),(596,15436898419),(597,15705333875),(603,13892845727),(604,119311441690777),(610,1612345298024603689),(634,4243233078741328805926),(652,413),(671,126455716831279),(673,134155586650226),(678,126455045496879),(683,6174736416),(686,921139219441970303187357696050),(687,25841274978329),(704,8043600154838469697559),(719,17594266599438),(723,432),(736,15436308582),(737,3514655),(745,66524144853024),(750,120410617782426),(752,3383583),(753,79168864116768),(755,14508844000472858901004302),(757,3547423),(762,79168595681312),(770,3350827),(772,1116992773749678110),(776,3547439),(780,3383607),(782,3449143),(783,66528238829624),(785,3547447),(797,704545),(800,3547457),(805,27179909204),(806,27381235796),(807,3318087),(814,10551929453568162258970),(816,614087779435349809389650755616),(821,68725584363552),(822,3514711),(827,420),(828,3514715),(831,428),(835,3514721),(842,3449191),(846,36271648864090106494255138),(849,424),(850,3481963),(855,13825720353),(862,3449203),(868,14942272545964605792262),(882,136350046027809),(883,4026925088),(885,68727262249052),(888,31133529438104465258635282),(889,12214255649),(897,517972787932479526),(899,75264155662188648540119154),(969,3758481440),(971,411077715827796721407849408258558233034758),(973,13577920657415480377392),(977,309521281802273096545536852000),(980,202317388120111),(983,224308761493597),(994,14942074387581001416719),(1006,26391433527334),(1007,224307083714589),(1011,68727262240860),(1013,66527433523256),(1027,963870386419859479),(1031,411078048925822023393198867443441444667426),(1036,3758489632),(1043,1396214294534086694),(1061,138549069316129),(1068,224307083681879),(1073,2066251526631850164238),(1077,166029410222094),(1078,3383599),(1079,8080367507011749019670),(1082,63779392602162),(1088,1695899),(1091,3088695),(1092,13893189647),(1107,15503909071),(1108,4612136429521509613602),(1111,129206509478030),(1115,175925618925600),(1117,13892698183),(1124,12618090908207934595091),(1130,968374535870169230),(1145,1099002568590942322),(1155,3481903),(1156,128653464518689),(1158,3209985700644386029599),(1162,3449175),(1167,463901001410535438),(1170,9297978718315480530976),(1171,1117010367546597430),(1172,3416445),(1174,522480784801194034),(1182,175925887361056),(1184,4612167954169078341664),(1193,127008023109774),(1202,8634112154473641828406),(1204,1135035759427665981),(1205,8117526745474831425681),(1207,8633787858466026315806),(1208,1035927979517403175),(1211,3481969),(1212,15089999657227509891106),(1217,8486484158686758821927),(1223,3689727145700864884770),(1225,9298275992726473170974),(1238,15772434587),(1239,129207314800782),(1246,247604632505755320172889235479),(1249,2029367053930090143766),(1255,3416427),(1276,1135033560404377661),(1279,87971601793169),(1284,127008023109791),(1293,14765744338),(1295,1630371791766306890),(1296,3691380761),(1297,1040449725517127830),(1316,66524144861216),(1318,113810125045910),(1324,1058473471284396146),(1325,136351656902713),(1335,4026916896),(1340,1058472916629209118),(1360,1245217),(1430,129758144053347),(1436,932332544577454225),(1441,58280827846731),(1443,1441220603389673501),(1450,15772278929),(1463,7896026206101379940494),(1467,2029358041783033077782),(1489,1040455773099507878),(1537,1053929182612791326),(1542,1657391190574424111),(1545,1135026963468754974),(1548,1040455772025569327),(1559,10604380193),(1568,824246703410593945),(1588,1695915),(1601,1035941176207073319),(1602,3408030),(1607,69518842685763405895426071),(1610,9150620988537844391975),(1633,138552290803805),(1644,123616354679158742280585245),(1649,136351656837177),(1658,123617277286604795088936994),(1665,3506223),(1682,1693419987324821559),(1698,108203104088588605979025455),(1705,10604445729),(1713,138554170261613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4c00a80290de5 0x1410e8053000a 0x4c25489ac8027 0xa6c13e8796802b) (w 0x22dc49e821d0482 0x18dc3c4881f0053 0x2435189070a32 0x14e0638429000a)) (q (w 0x14c0b880430055 0x4c063842900da 0x5433b86bd0c3a 0x12448f402b800a) (w 0x1c0c1a8821d143e 0x1dc44b7877702e2 0x1a8c352802b0ede 0x72015c005002a))) (q (q (w 0x10c00b401d82e2 0x5c4005801d1046 0x18dc06384290b82 0x169c31186110a32) (w 0x6540a6401d800a 0x4940f98a491032 0x19dc34a8d450d7a 0x5c402184f5035e)) (q (w 0x184443585a70c46 0x25bc021c1710b4e 0x1dbc3ad876b0ee2 0x4c0158589003a) (w 0x157200ec015000a 0x29bc07c8257009e 0x1af428c8637116e 0x1ef43dd89650cee)))) (q (q (q (w 0x1f1436286170f62 0x19dc35e842900da 0x17ac00980c70236 0x1dec00a80050b4e) (w 0xae2c4801d0ebe 0x7dc26282570f2d 0x7c45b8a6f043a 0x169c30885190c6e)) (q (w 0x1dec4b286770d2a 0x1b401587bb0f6e 0x1d7c21480090236 0x19dc2f586bd003a) (w 0x4c00a80c70b4e 0x1fcc0144009800a 0x1974045811512a6 0x18dc020803f0852))) (q (q (w 0x184400585eb0a32 0x5540ab40158b4e 0xa6364801d8d36 0x1ff401681f51491) (w 0xb623b80048057 0x142d3861110d5 0x12413e88b68093 0x142cf85190c6e)) (q (w 0x13e2d4846a8093 0x143db877b005d 0x33643ef40538ebe 0xab40f580d90646) (w 0x1edc3bd85890f82 0x143c98a6f04ae 0x13e027800480ab 0x15e1c680590a0d))))) (q (q (q (q (w 0x13c0158049009d 0x2322015c5a9000a 0x7432787c506ae 0x1844358800b0582) (w 0x146414e829b0cda 0x1e4c537867f0b4e 0x2202fc041043a 0xae015804f00ea)) (q (w 0x19e08a80950b3d 0x17a035c04f0056 0x14035805f8ba6 0x4540278009097e) (w 0x13e3d8802b8056 0x152029c02b00a5 0x14c01f867f0d0e 0x16a402788a7022a))) (q (q (w 0xae004802b0ebe 0x9e40d58b2d0a69 0x14342c5803503fa 0x38410e879314de) (w 0x19dc35e85a70c22 0x1243ad8777009f 0x2401584bf000a 0x14e30180ce8093)) (q (w 0x7f40ff81d300a1 0x9e4039887480a3 0x162c0ab80170f8a 0x184428a829d0536) (w 0x3843c98a6f0c82 0x1fcc25f85a7002a 0x1ffc27780090f02 0x1d940158049000a)))) (q (q (q (w 0x1ffc6b180e08093 0xac00484bf0f02 0x382024c049000a 0x14202ac4bf1806) (w 0x126c1d4853904fe 0x2c08a802d1446 0x1fc04580950122 0x19dc2cf86110d7a)) (q (w 0x14627780050b4e 0x144255802d00cd 0x244a98048805b 0x17c0024051807e) (w 0xb425f8051022a 0x13a016c0090092 0x143ad84bf1112 0xb4004802b0eee))) (q (q (w 0x24b2027c049070e 0xbe42c5801704f2 0x1904070893d0f26 0x13c3b485a70c22) (w 0x12fc00288a70ece 0x1ddc3b5875b0092 0x13bc01680090056 0x243ad80548093)) (q (w 0xac01687770092 0x1263d8802d800a 0x1dec3af804d005d 0x110a026c0050f6e) (w 0x19ac1d884171686 0x1edc02687b508c2 0x229c08a867f0cf2 0xb43e180090092)))))) (q (q (q (q (q (w 0x7aa026c4ef0056 0x1ea403c84e11152 0x1a1c10e88b714de 0x1ac42d386410cfe) (w 0x12fc027c50f0a32 0x229c08a87b70ef6 0x1402687bd0f86 0xb400480490056)) (q (w 0x3742cd80568013 0xbac06f87468057 0x1e043f88a6f0262 0xae01580050fe6) (w 0x4e2016c0bb01bd 0x1453782eb01be 0x1fc2015c7650056 0x744000813f0262))) (q (q (w 0x1e043f9858902b2 0x60404f8ba28003 0x406b810d0252 0xaa414c82eb0e4e) (w 0x1e4c53782ad055e 0x16a401d84ab0ffa 0x601580050012 0x1e4c53786b100f1)) (q (w 0x8743fc80098a32 0x12fc024c7810ffe 0x15bc000802b000a 0x1f9c2a8864c809b) (w 0x1a5426288a912f2 0x19dc3c98a6f093a 0x1fcc3c087ff0ff2 0xac002804d0fee)))) (q (q (q (w 0xab4454404d8002 0x1fe43c98a6f0fce 0x1e043ff87fd0776 0xac002804d0fe6) (w 0x262000c7650002 0x12cc3d4402b8082 0x181442c404d8962 0x203c2c781c70aae)) (q (w 0x1e417e88090516 0x1e4c537821d04ae 0x1342d386110ade 0x14600285190d62) (w 0x2ba02ac881015d 0xb640d580190142 0xa64175819d02ce 0x143c98a6f168e))) (q (q (w 0x17e63480ae80af 0x29bc1758c6900a9 0x4dc000c001000a 0xd40d581a280ab) (w 0x19e15d819c806b 0x16aa035c6af0001 0x25aa016c3dd005a 0x16c00680a108f2)) (q (w 0x366a983dd185e 0x14fc02d803100b9 0xe72018c0670a9a 0x1ddc2248375092e) (w 0xec433f866d0b52 0x18ec02a80610ed2 0x1841e4405d8002 0x3401689930ee2))))) (q (q (q (q (w 0x154000806b00ba 0x40af8012801b 0xc46174013801a 0x4c01d8d5307ba) (w 0x4002800d00d6 0x5140238b6e8003 0x3243d8400d93fe 0x3dc2d48047030a)) (q (w 0x2352009c7050002 0x1ffa016c5a7006e 0x169c320861100ae 0x1c22009c5a90026) (w 0x30641a881630762 0x184006807f0956 0x282408a8a4d0326 0xc60008013000a))) (q (q (w 0xa7c39c8b470e31 0x25c43ee4037916e 0x7c01b8143043a 0x64c25b81ab013a) (w 0x400281a3149a 0xc400985a70c82 0x2d1c00c401f8b52 0x25a424e86ff0086)) (q (w 0x12dc053814113f2 0x342f18a4d0326 0x1844358800b009a 0x7c2d385190c82) (w 0x4c00080050b52 0x7e00080850062 0xa3c16c81ab0169 0xa640ce8a4d02ce)))) (q (q (q (w 0x14537879305d6 0x4c00085a70c22 0x4e0008085003e 0x49c01f821d0069) (w 0x7e0008005025a 0x404280070026 0x1401980078026 0x27452d87928027)) (q (w 0x1c0008005149a 0x338c40c40138026 0x4c0068031843a 0x2140038001000a) (w 0xbac0df40138002 0x4c000800514de 0x1fc407f87ee806b 0x13401d84bf0ffa))) (q (q (w 0x1401685190d62 0xd400980070002 0x29bc175805e800f 0x40428007000a) (w 0x1c042801e800f 0x310455040138002 0x40428013025a 0x4b425b4001800e)) (q (w 0x4e00080c0800f 0x1200fc11d0b4d 0x28843d8402d8f26 0xd6002821d0e4e) (w 0x1d7c01dc29f0f25 0xa7c01640438e36 0xd60098034808f 0x5aa02ac0010415))))))) (q (q (q (q (q (q (w 0x15e00084a5071a 0x21a02eca5b0059 0x30402e405f8002 0x19e6a985a90002) (w 0x169c358804d00e1 0x229c01a406b8a32 0x414f81a880db 0x18401a406f800a)) (q (w 0x1ccc28780e080e7 0x14037871d0e72 0x105c020828c80eb 0x1cac335859f0212) (w 0x1bc396871d0e72 0x4d43da406f800a 0x1453c806f0e42 0x1b40398807022a))) (q (q (w 0x1be00080c100ce 0x10c03a80510f85 0x1bc2d386110016 0x304002806d022a) (w 0x14625f80670002 0x1401d801f0e61 0x1bc43cb403b8002 0x184402082a705fa)) (q (w 0x157c3c98a6f0212 0x1ed43e185a70b3e 0x1dec3db87210f76 0xee002821d0076) (w 0x1e5a036c1170291 0x95c647808b053a 0x1c84056892480df 0x104026800b00de)))) (q (q (q (w 0x1ac2c086b10c22 0x14642d3879314de 0x87400080c10076 0x3040028043000a) (w 0x1cc02880670002 0x354c00080c100ba 0x150c2bf8a588077 0x270c5bb822b02ce)) (q (w 0x42528005043a 0x25e442c40438112 0x1e4c537866b053a 0x1cb438e87390e56) (w 0x16a400280610086 0x8740044043822a 0x11c38e87390e66 0x16a42b784bf0086))) (q (q (w 0xec0ed80051412 0x17400080350182 0x5a004c0010182 0x17d44b880438536) (w 0x13400580a51672 0x18dc3588611006e 0x76c27785190b4e 0x2400280010182)) (q (w 0x11e2d480350076 0x8742f180a30fb9 0xdc0528b3912e2 0x146431b80010182) (w 0x1401a803b0b52 0x1ebc06140098012 0x157c3d18979124a 0x1c843da87c30f7a))))) (q (q (q (q (w 0x1844026800b0012 0x14642d386b10db6 0x4002856f0182 0x17402385a900e6) (w 0xec00380010182 0x4743fb4009806a 0xd600280010b4e 0x7e000801f0009)) (q (w 0x241c01bc6370085 0x10e2d480548077 0x1864023c1890cb9 0x25400080050bc2) (w 0x4602b801080a3 0x1fdc01a8117042d 0x1d943d880050f02 0x15600e893c806b))) (q (q (w 0x1a8c3c981710075 0x7201dc76f0a32 0x105c026800b0c96 0xa7414d86b1120e) (w 0x29bc28c86a306de 0x15e04a84bf0f26 0x5c44c181c50039 0x134005801704fa)) (q (w 0x1ac4483829d0536 0x1e4c53785c30c6e 0x13bc68185190d46 0x1bfa00bc0050ade) (w 0x13bc01a801716aa 0x11a00bc0430022 0x182c307861d0b86 0xd604a8001000a)))) (q (q (q (w 0x1e2440a81c500a9 0x1ac414e829b103e 0x6a400f85c30c6e 0x404a8d030a32) (w 0xeac2244047800a 0x1ac20b80411686 0x1ed43e1821d0cd6 0x454023877b0f6e)) (q (w 0x15bc00884ef002e 0x5e00280430b52 0x1d6c3b5803b0ebd 0x13bc0028043002e) (w 0x5c02f801a802f 0x186464182848037 0x1ff415088b70c6e 0x12e41e080448077))) (q (q (w 0xfc26488af06a2 0x325408e85e70d32 0x40048005106e 0x22bc10380448087) (w 0xfc30c82830456 0xa8445b88630c6e 0xec1a0849b0086 0x4002821d0012)) (q (w 0x10e64183ee8077 0x75c02187c500a5 0x25dc00580230f36 0x22dc31b863d10da) (w 0x1410e87fd0542 0x1a5412984c88047 0x1e3c64a826d0c16 0x22240fd4043906e)))))) (q (q (q (q (q (w 0xa8445b863710da 0x122c1be81ab0086 0x8c1a0842b0936 0x401d807f0116) (w 0x6c00b84ef0012 0xda011c005043a 0x179c4868051006a 0x20ac41b878f192a)) (q (w 0x174c04a8005043a 0x6c2778023022a 0x1f02011c005002e 0x1dec3db87bb0042) (w 0x6c00284ef0046 0xd9a010c589002e 0x1dd445b817109b6 0x843af86090ede))) (q (q (w 0x1400d80170002 0x2114036801e8043 0x1441b878f1036 0x11a011c0050ba6) (w 0x1401181150ba6 0x29bc67a864c8047 0x1f0433584210f26 0x1dec3db87b50f86)) (q (w 0x8423580050046 0x13bc00280170036 0x4600080c10022 0x5e2be88870509) (w 0x7f200dc1370021 0x25c047861106a6 0x136c69280170daa 0x182410e841b02e2)))) (q (q (q (w 0x6c3ad8a790ede 0x400285a90dca 0x5e008863b0de6 0x1d94008805b135d) (w 0x9c2cb40218036 0x8e14e829b0652 0x8c142808f06b1 0x18ec10e82d9123e)) (q (w 0x1874483800502e2 0x321433b86a31252 0x1bcc27780211826 0x1d6c00880171096) (w 0x6c53c876f0ed6 0x1640f640178002 0x441ee80170002 0x438381e08023))) (q (q (w 0x25043ff401780d2 0x229c3fc81391986 0x4e200dc5a9000a 0x7e40fa86e700ae) (w 0x2542d3859f0082 0x15bc000801b022a 0x1b9a00dc5a9000a 0xd5c0fa864f003a)) (q (w 0x58c026800b03f2 0x36c35889070082 0x167c20b829d0536 0x10a428c86a30b4e) (w 0x15bc000886f0352 0x1a407984bf0876 0x40348269000a 0x5e00d8017022a))))) (q (q (q (q (w 0x286c07383910909 0x6e000834b078a 0x7c31b89f91279 0x6c08a80950a32) (w 0x5c2d48005094e 0x358c37587fe8037 0x17742a4845d008a 0x241e288f303c2)) (q (w 0x7600084a70696 0x1e24419804f1071 0x7408a801f103e 0x16a400d806904d2) (w 0x4400b8001000a 0x6e03087b0802f 0x229c0244017802e 0x7600284bf0ade))) (q (q (w 0x287a010c0570ffd 0x714250881706ee 0x25e40ab86910cbe 0x7d4373802105fa) (w 0x104026800b03f2 0x273c35889070b86 0x169c2cf829d0536 0x321428c86a31a06)) (q (w 0x7408a80950352 0x1425f856f0002 0x7600b80110b52 0xe40b88065003d) (w 0x241c020804d0016 0x1ac14e829b0d62 0x1e4c53785190d46 0x15bc2d48005043a)))) (q (q (q (w 0x20200ec011003a 0x1f0c230850f0a32 0x1edc2b780010b52 0x5c00e87bd0f6a) (w 0x3ac3bb40178022 0x143b5875b0b52 0x5c3b8875f0002 0x229c01940178022)) (q (w 0x15c019401d800a 0x7408a80950172 0xa400a401d800a 0x90440d829b0082) (w 0x12fc2e98793005e 0x1ac4026863714de 0x1a8c483800b0a32 0x5600b801d000a))) (q (q (w 0x22ec058401b8036 0xbc48a803f0082 0x229c08a89270cee 0x1edc00d87b50f62) (w 0x1400b80150ef6 0x1400b8032802b 0x3c4de401b80c2 0x90441b829b003e)) (q (w 0x13400585d30f26 0x14643588637017a 0x4400286a3120e 0x263a005c017002a) (w 0x198460684210a22 0x43c982ad0552 0x1ef43db877b0b12 0x146435887bb0f82)))))))) (q (q (q (q (w 0x54008800b000a 0xf4215400f802e 0x167c109807f00c6 0x34c0a3802b00e2) (w 0x77c02581490e82 0x1ec433586ff124e 0x1edc3e087c30f6a 0x14642d3800b0ef6)) (q (w 0x4002801b001e 0xb2005c0170012 0x4c00b800b0c12 0x1d92007c1370017) (w 0x2d2009c00f00c2 0x1ec1758329104e 0x1416c84950356 0x1a740b481c1002b))) (q (q (w 0x1ec3d4825f05fa 0x15bc25f8c030792 0x212c28c86b10eb6 0x241c33b861d1212) (w 0x304c00880050d46 0x2c37985a90026 0x57c00a4013801e 0x241c33b861d1212)) (q (w 0x5c4008800b0d46 0x212c00982b3000a 0x4e00586f30b52 0x11fc270825f0005) (w 0x1d6c1ee80f31212 0x18dc64289cf0ed6 0x187c35189070a32 0x1430487eb09b2)))) (q (q (q (w 0x1b94007841b0022 0x314005863b0026 0xe0058013001e 0x300c10e84e107a9) (w 0x106c3f5876b0eb6 0x1824001884b0c76 0x1400986e5001e 0x4060800b0022)) (q (w 0x29bc17f87168007 0x8741ed80ee8017 0x62007c003000a 0x3c0a281410016) (w 0xc2d48009000a 0x36042800c8017 0xc004814501dd 0x2c53782eb0062))) (q (w 0x940064005800a 0x1400380030e0a 0x2140bd40058006 0x400180050136) (w 0x12 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h48 h55 h56 h59 h61 h67 h69 h95 h96 h112 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u39 := (R u56 (R u48 (R u40 Z2019 40) 48) 56)
  have u38 := (R u56 (R u48 (R u40 Z2025 40) 48) 56)
  have u36 := (R u56 (R u48 (R u40 Z2028 40) 48) 56)
  have u8 := (R u56 (R u48 (R u40 Z2031 40) 48) 56)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4114,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1156,Z2198,Z3521⟩,⟨Z513,(R Z1363 u59 59),(R Z2378 u112 112),Z3758⟩,⟨Z716,Z1525,Z2745,(R Z3902 u8 8)⟩,⟨Z952,Z1886,(R u128 Z3110 128),(R Z3993 u39 39)⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4142,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u56 (R u32 Z1200 32) 56),(R u48 Z2235 48),Z3578⟩,⟨Z557,(R u32 Z1401 32),Z2512,Z3803⟩,⟨Z751,(R u63 Z1571 63),(R Z2805 u120 120),Z3923⟩,⟨(R u82 Z1008 82),(R (R Z2007 u104 104) u119 119),Z3222,Z4027⟩⟩,⟨⟨⟨Z317,Z4165,Z317,Z317⟩,Z1262,Z2294,Z3619⟩,⟨Z615,(R Z1441 u96 96),Z2598,Z3841⟩,⟨Z804,(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u38 38),(R (R Z2959 u123 123) u125 125),Z3944⟩,⟨(R u69 Z1057 69),Z2093,Z3335,Z4048⟩⟩,⟨⟨(R Z402 u104 104),(R u82 Z1316 82),(R u48 Z2332 48),Z3697⟩,⟨Z648,(R (R Z1495 u95 95) u125 125),(R u56 Z2665 56),Z3876⟩,⟨(R u82 Z912 82),(R (R Z1794 u67 67) u97 97),Z2994,Z3965⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3460,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4119,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3538⟩,⟨Z522,Z1369,(R u63 (R u48 Z2388 48) 63),Z3763⟩,⟨Z721,Z1535,(R Z2751 u125 125),(R Z3908 u8 8)⟩,⟨(R (R Z967 u67 67) u81 81),(R u69 Z1893 69),Z3177,Z4005⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4148,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R (R Z1234 u96 96) u120 120),Z2252,Z3591⟩,⟨(R (R Z564 u67 67) u73 73),(R u32 Z1407 32),(R (R Z2538 u81 81) u97 97),Z3810⟩,⟨(R (R Z775 u95 95) u111 111),(R u32 Z1618 32),(R u56 (R u40 Z2878 40) 56),Z3929⟩,⟨(R u82 Z1012 82),Z2064,(R u128 (R u127 Z3291 127) 128),Z4032⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1282 u73 73) u81 81),(R Z2302 u61 61),Z3635⟩,⟨Z619,Z1453,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1739 98),Z2965,Z3950⟩,⟨Z1064,(R (R Z2114 u73 73) u97 97),Z3382,Z4054⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1325 82),(R u48 Z2342 48),Z3719⟩,⟨(R u69 Z658 69),(R (R Z1499 u95 95) u125 125),Z2693,Z3881⟩,⟨Z922,(R u98 Z1828 98),Z3015,Z3971⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3465,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4125,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3543⟩,⟨Z529,(R (R Z1389 u95 95) u123 123),(R u63 Z2401 63),Z3774⟩,⟨Z725,(R Z1552 u96 96),(R u56 Z2757 56),(R Z3913 u8 8)⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),(R (R Z3198 u61 61) u64 64),Z4015⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4152,(R u69 Z275 69),(R u69 Z275 69)⟩,Z1242,Z2259,Z3602⟩,⟨Z590,Z1418,(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨(R u48 Z781 48),(R (R u32 Z1629 32) u64 64),Z2922,Z3934⟩,⟨Z1032,Z2076,Z3319,(R Z4038 u39 39)⟩⟩,⟨⟨Z336,(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3644⟩,⟨Z630,(R Z1469 u61 61),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,Z2971,Z3955⟩,⟨Z1076,(R u34 Z2122 34),Z3390,Z4059⟩⟩,⟨⟨(R u1 Z423 1),(R u82 Z1332 82),Z2362,Z3726⟩,⟨(R Z667 u73 73),(R u32 Z1503 32),Z2706,Z3885⟩,⟨Z935,(R u98 Z1841 98),Z3086,Z3976⟩,⟨Z1130,Z2166,Z3491,(R Z4104 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4130,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u32 Z1187 32),Z2226,Z3572⟩,⟨Z536,Z1394,(R (R u48 Z2458 48) u64 64),Z3792⟩,⟨Z747,(R u63 (R u32 Z1563 32) 63),Z2787,Z3918⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),(R u128 Z3216 128),(R Z4022 u39 39)⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4157,(R u69 Z282 69),(R u69 Z282 69)⟩,Z1254,(R Z2275 u112 112),Z3615⟩,⟨Z599,Z1429,(R u98 (R u82 Z2583 82) 98),Z3833⟩,⟨(R u32 Z789 32),(R u34 (R u1 Z1663 1) 34),(R (R Z2938 u59 59) u61 61),Z3939⟩,⟨(R Z1048 u5 5),Z2086,Z3325,Z4043⟩⟩,⟨⟨Z346,(R u18 Z1302 18),(R Z2327 u125 125),Z3663⟩,⟨(R Z640 u5 5),Z1478,Z2647,Z3868⟩,⟨(R u82 Z906 82),Z1777,Z2989,Z3960⟩,⟨(R u18 Z1087 18),(R u34 Z2132 34),Z3446,Z4064⟩⟩,⟨⟨Z498,Z1343,Z2374,Z3739⟩,⟨Z707,(R u32 Z1513 32),(R (R Z2721 u55 55) u61 61),(R Z3897 u8 8)⟩,⟨Z940,(R (R (R Z1875 u5 5) u38 38) u39 39),(R (R Z3093 u59 59) u64 64),Z3981⟩,⟨(R Z1151 u55 55),(R Z2191 u59 59),Z3498,(R Z4109 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4116,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1161,Z2200,Z3524⟩,⟨Z517,(R Z1364 u59 59),(R Z2379 u112 112),Z3759⟩,⟨Z718,Z1532,(R (R Z2747 u119 119) u125 125),(R Z3904 u8 8)⟩,⟨Z961,(R u69 Z1887 69),(R u128 Z3114 128),Z3995⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4143,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1211,(R u48 Z2236 48),Z3579⟩,⟨(R (R Z559 u67 67) u73 73),Z1403,Z2513,Z3805⟩,⟨(R Z772 u111 111),(R u63 Z1572 63),(R u56 (R u40 Z2871 40) 56),Z3924⟩,⟨(R u82 Z1009 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3228 u125 125),Z4028⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4166,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,Z1265,(R Z2297 u61 61),Z3620⟩,⟨Z616,(R Z1442 u96 96),(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨Z805,(R u98 Z1735 98),(R (R Z2960 u123 123) u125 125),Z3945⟩,⟨Z1058,Z2096,Z3337,Z4049⟩⟩,⟨⟨(R Z403 u104 104),(R u82 Z1319 82),(R u48 Z2333 48),Z3706⟩,⟨(R u69 Z652 69),(R (R Z1496 u95 95) u125 125),(R Z2671 u36 36),Z3877⟩,⟨(R u82 Z914 82),(R (R Z1795 u67 67) u97 97),Z2995,Z3967⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3462,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4121,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1178 u119 119),(R Z2218 u111 111),Z3539⟩,⟨Z524,Z1370,(R u63 (R u48 Z2392 48) 63),Z3764⟩,⟨Z722,Z1536,(R (R Z2752 u119 119) u125 125),(R Z3910 u8 8)⟩,⟨Z970,(R u69 Z1894 69),Z3195,Z4007⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4149,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1235,Z2253,Z3594⟩,⟨Z572,(R u32 Z1411 32),(R (R Z2539 u81 81) u97 97),Z3813⟩,⟨(R (R Z776 u95 95) u111 111),(R u32 Z1620 32),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3930⟩,⟨Z1023,Z2065,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),Z4033⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1285 u73 73) u81 81),Z2307,Z3639⟩,⟨Z621,Z1455,Z2623,Z3858⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1740 98),Z2966,Z3951⟩,⟨(R u69 Z1065 69),(R (R Z2115 u73 73) u97 97),Z3384,Z4055⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1328 82),(R u48 Z2345 48),Z3721⟩,⟨(R u69 Z659 69),Z1500,(R Z2696 u120 120),Z3882⟩,⟨Z924,(R u98 Z1829 98),Z3016,Z3973⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3467,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,(R (R Z2222 u111 111) u123 123),Z3553⟩,⟨Z530,(R (R Z1390 u95 95) u123 123),(R u48 (R u40 Z2446 40) 48),Z3784⟩,⟨Z726,(R u63 (R u32 Z1557 32) 63),Z2762,(R Z3915 u8 8)⟩,⟨(R u18 Z982 18),(R u98 Z1937 98),(R (R Z3199 u61 61) u64 64),Z4017⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4153,(R u69 Z276 69),(R u69 Z276 69)⟩,Z1247,Z2265,Z3603⟩,⟨Z593,Z1423,(R u34 (R u18 Z2560 18) 34),Z3828⟩,⟨(R u32 Z783 32),(R (R u32 Z1630 32) u64 64),(R (R Z2933 u59 59) u61 61),Z3935⟩,⟨Z1038,Z2077,Z3321,Z4039⟩⟩,⟨⟨(R u69 Z340 69),(R u18 Z1293 18),(R Z2324 u111 111),Z3649⟩,⟨Z631,(R Z1470 u61 61),(R Z2644 u123 123),Z3863⟩,⟨(R u18 (R u1 Z840 1) 18),Z1766,Z2972,Z3956⟩,⟨(R u18 Z1077 18),(R u34 Z2125 34),Z3424,Z4060⟩⟩,⟨⟨(R u1 Z424 1),(R u82 Z1334 82),Z2363,Z3733⟩,⟨Z671,(R u32 Z1504 32),Z2707,Z3886⟩,⟨Z936,(R Z1850 u104 104),Z3087,Z3978⟩,⟨Z1132,Z2170,Z3493,(R Z4106 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4131,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u56 Z1189 56),(R u48 Z2229 48),Z3574⟩,⟨Z544,(R u32 Z1395 32),Z2488,Z3799⟩,⟨Z748,(R u63 Z1566 63),Z2788,Z3919⟩,⟨(R u82 Z999 82),(R Z1955 u104 104),(R u128 Z3217 128),Z4023⟩⟩,⟨⟨⟨Z287,Z4159,Z287,Z287⟩,Z1256,Z2276,Z3616⟩,⟨Z612,Z1430,(R u98 (R u82 Z2586 82) 98),Z3835⟩,⟨(R u48 Z790 48),(R u34 (R u1 Z1666 1) 34),Z2947,Z3940⟩,⟨Z1051,Z2088,Z3327,Z4044⟩⟩,⟨⟨(R Z351 u67 67),(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3665⟩,⟨(R Z643 u5 5),Z1479,(R u56 Z2652 56),Z3873⟩,⟨(R u82 Z907 82),Z1778,Z2990,Z3961⟩,⟨(R u18 Z1088 18),(R u34 Z2134 34),Z3449,(R Z4079 u39 39)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1344,Z2375,Z3745⟩,⟨Z711,(R u32 Z1514 32),(R (R Z2722 u55 55) u61 61),(R Z3898 u8 8)⟩,⟨Z941,Z1880,(R (R Z3094 u59 59) u64 64),Z3983⟩,⟨(R Z1153 u55 55),(R Z2193 u59 59),Z3500,(R Z4111 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4117,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1167,Z2205,Z3525⟩,⟨Z518,(R Z1366 u59 59),(R Z2381 u112 112),Z3760⟩,⟨Z719,Z1533,(R (R Z2748 u119 119) u125 125),(R (R Z3906 u8 8) u39 39)⟩,⟨(R (R Z964 u67 67) u81 81),(R u69 Z1888 69),(R u128 Z3115 128),Z3997⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4144,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1214,(R u48 Z2242 48),Z3582⟩,⟨(R (R Z560 u67 67) u73 73),Z1404,Z2525,Z3806⟩,⟨(R (R Z773 u95 95) u111 111),(R u63 Z1573 63),(R u56 Z2872 56),Z3926⟩,⟨(R u82 Z1010 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u63 Z3246 63),Z4029⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4167,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,Z1268,(R Z2299 u61 61),Z3632⟩,⟨Z617,Z1447,(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨Z808,(R u98 Z1736 98),(R (R Z2961 u123 123) u125 125),Z3947⟩,⟨(R u69 Z1059 69),Z2102,Z3339,Z4051⟩⟩,⟨⟨(R Z404 u104 104),(R u82 Z1322 82),Z2339,Z3716⟩,⟨(R u69 Z653 69),(R (R Z1497 u95 95) u125 125),Z2682,Z3879⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z1796 u67 67) u97 97),Z2997,(R Z3969 u39 39)⟩,⟨(R u82 Z1109 82),(R u98 Z2152 98),Z3463,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3540⟩,⟨Z525,Z1375,(R u63 Z2394 63),Z3765⟩,⟨Z723,Z1546,Z2753,(R Z3911 u8 8)⟩,⟨(R u18 Z971 18),(R u69 Z1898 69),Z3196,Z4011⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4150,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1236,Z2257,Z3595⟩,⟨Z575,(R u32 Z1412 32),Z2541,Z3817⟩,⟨Z777,(R u32 Z1623 32),Z2912,Z3932⟩,⟨Z1025,Z2067,Z3317,Z4034⟩⟩,⟨⟨Z334,(R (R Z1286 u73 73) u81 81),Z2309,Z3641⟩,⟨Z622,Z1464,Z2636,Z3859⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1742 98),Z2968,Z3953⟩,⟨(R u69 Z1069 69),Z2117,Z3385,Z4057⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1329 82),(R Z2354 u38 38),Z3722⟩,⟨Z660,(R u32 Z1501 32),(R Z2699 u120 120),Z3883⟩,⟨Z926,(R u98 Z1839 98),Z3017,Z3974⟩,⟨(R u82 Z1121 82),(R u98 Z2161 98),Z3488,Z4101⟩⟩⟩,⟨⟨⟨⟨Z184,Z4127,Z184,Z184⟩,(R u32 Z1184 32),Z2223,Z3559⟩,⟨Z531,(R (R Z1392 u95 95) u123 123),(R u48 (R u40 Z2450 40) 48),Z3787⟩,⟨Z728,(R u63 (R u32 Z1560 32) 63),(R u56 Z2768 56),(R Z3916 u8 8)⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),(R (R Z3200 u61 61) u64 64),Z4018⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4155,(R u69 Z277 69),(R u69 Z277 69)⟩,Z1248,Z2269,Z3613⟩,⟨Z595,Z1424,(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨(R u48 Z784 48),(R (R u32 Z1631 32) u64 64),(R (R Z2934 u59 59) u61 61),Z3937⟩,⟨(R Z1044 u5 5),Z2080,Z3323,Z4040⟩⟩,⟨⟨(R u69 Z341 69),(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3651⟩,⟨Z634,(R Z1471 u61 61),(R (R Z2645 u119 119) u123 123),Z3864⟩,⟨(R u18 Z890 18),(R (R Z1768 u36 36) u39 39),Z2977,Z3958⟩,⟨(R u18 Z1081 18),(R u34 Z2128 34),Z3434,Z4062⟩⟩,⟨⟨Z459,Z1337,Z2364,Z3735⟩,⟨Z694,Z1507,Z2710,(R Z3895 u8 8)⟩,⟨Z937,Z1852,Z3091,Z3979⟩,⟨Z1135,Z2174,Z3495,(R Z4107 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4132,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u56 (R u32 Z1191 32) 56),(R u48 Z2230 48),Z3575⟩,⟨Z545,(R u32 Z1399 32),Z2499,Z3800⟩,⟨Z749,(R u63 Z1568 63),(R Z2801 u120 120),Z3920⟩,⟨(R u82 Z1000 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u128 Z3218 128),Z4024⟩⟩,⟨⟨⟨Z288,Z4160,Z288,Z288⟩,Z1259,Z2281,Z3617⟩,⟨Z613,Z1436,(R u98 (R u82 Z2587 82) 98),Z3837⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 (R u1 Z1668 1) 34),Z2948,Z3941⟩,⟨(R u69 Z1052 69),Z2089,Z3328,Z4045⟩⟩,⟨⟨Z400,(R u18 Z1305 18),Z2329,Z3668⟩,⟨(R u69 Z646 69),Z1490,(R u56 Z2654 56),Z3874⟩,⟨(R u82 Z909 82),Z1780,Z2991,Z3963⟩,⟨(R u18 Z1094 18),(R u34 Z2137 34),Z3451,Z4081⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1349,(R Z2376 u112 112),Z3747⟩,⟨Z713,(R u32 Z1515 32),(R (R Z2724 u55 55) u61 61),(R Z3900 u8 8)⟩,⟨Z948,Z1881,(R (R Z3096 u59 59) u64 64),Z3985⟩,⟨(R Z1154 u55 55),(R Z2195 u59 59),Z3505,(R Z4112 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4118,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1176 u95 95),Z2211,Z3536⟩,⟨Z519,(R Z1367 u59 59),(R u63 (R u48 Z2385 48) 63),Z3762⟩,⟨Z720,Z1534,(R (R Z2750 u119 119) u125 125),(R Z3907 u8 8)⟩,⟨(R (R Z966 u67 67) u81 81),Z1892,(R Z3121 u123 123),Z4002⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4147,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R (R Z1230 u96 96) u120 120),(R Z2247 u36 36),Z3589⟩,⟨(R (R Z562 u67 67) u73 73),(R u32 Z1406 32),(R (R Z2537 u81 81) u97 97),Z3809⟩,⟨(R (R Z774 u95 95) u111 111),(R u32 Z1617 32),(R u56 (R u40 Z2875 40) 56),(R Z3928 u39 39)⟩,⟨(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4031⟩⟩,⟨⟨(R u69 Z328 69),Z1274,(R Z2300 u61 61),Z3633⟩,⟨Z618,Z1452,(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨Z814,(R u98 Z1737 98),(R (R Z2964 u123 123) u125 125),(R Z3949 u39 39)⟩,⟨(R u69 Z1063 69),(R (R Z2112 u73 73) u97 97),Z3341,(R Z4053 u39 39)⟩⟩,⟨⟨(R Z405 u104 104),(R u82 Z1323 82),(R u48 Z2341 48),Z3718⟩,⟨Z654,(R Z1498 u125 125),Z2683,Z3880⟩,⟨Z917,(R u98 Z1827 98),Z2998,Z3970⟩,⟨(R u82 Z1113 82),(R u98 Z2154 98),Z3464,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4123,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1180 u95 95) u119 119),(R Z2220 u123 123),Z3542⟩,⟨Z528,Z1381,(R u63 Z2398 63),Z3771⟩,⟨Z724,(R Z1548 u96 96),(R u56 Z2755 56),(R Z3912 u8 8)⟩,⟨(R u18 Z972 18),(R Z1899 u97 97),Z3197,Z4013⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4151,(R u69 Z244 69),(R u69 Z244 69)⟩,Z1239,Z2258,Z3596⟩,⟨Z588,(R u32 Z1413 32),(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R u32 Z780 32),(R (R u32 Z1628 32) u64 64),Z2921,Z3933⟩,⟨Z1027,Z2070,Z3318,Z4036⟩⟩,⟨⟨Z335,Z1288,Z2311,Z3642⟩,⟨Z628,Z1468,(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2969,Z3954⟩,⟨(R Z1071 u81 81),(R u34 Z2119 34),Z3388,Z4058⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1331 82),Z2361,Z3724⟩,⟨(R u69 Z664 69),(R u32 Z1502 32),Z2700,Z3884⟩,⟨Z934,(R u98 Z1840 98),Z3071,Z3975⟩,⟨Z1129,(R u98 Z2163 98),Z3489,(R Z4103 u39 39)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4128,Z185,Z185⟩,(R u56 Z1186 56),(R u48 Z2224 48),Z3560⟩,⟨Z532,(R (R Z1393 u95 95) u123 123),(R u48 (R u40 Z2453 40) 48),Z3789⟩,⟨Z735,(R u63 (R u32 Z1562 32) 63),(R Z2778 u38 38),(R Z3917 u8 8)⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R (R Z3201 u61 61) u64 64),Z4020⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4156,(R u69 Z281 69),(R u69 Z281 69)⟩,Z1251,(R Z2270 u112 112),Z3614⟩,⟨Z597,Z1428,(R u98 (R u82 Z2577 82) 98),Z3830⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R u32 Z1632 32) u64 64),(R (R Z2935 u59 59) u61 61),Z3938⟩,⟨(R Z1046 u5 5),Z2083,Z3324,Z4042⟩⟩,⟨⟨(R u69 Z342 69),(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3661⟩,⟨Z637,(R Z1473 u61 61),(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1769 u36 36) u39 39),Z2978,Z3959⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3439,Z4063⟩⟩,⟨⟨Z497,Z1341,Z2365,Z3738⟩,⟨Z695,Z1510,Z2719,(R Z3896 u8 8)⟩,⟨Z938,(R (R (R Z1874 u5 5) u38 38) u39 39),(R (R Z3092 u59 59) u64 64),Z3980⟩,⟨Z1141,Z2185,Z3496,(R Z4108 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4141,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u56 (R u32 Z1197 32) 56),Z2233,Z3577⟩,⟨Z548,(R u32 Z1400 32),Z2511,Z3801⟩,⟨Z750,(R u63 Z1569 63),(R Z2802 u120 120),Z3922⟩,⟨(R u82 Z1007 82),(R (R Z2006 u104 104) u111 111),(R u128 Z3219 128),Z4026⟩⟩,⟨⟨⟨Z300,Z4161,Z300,Z300⟩,Z1260,Z2283,Z3618⟩,⟨Z614,Z1440,Z2594,Z3840⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 (R u1 Z1669 1) 34),Z2958,Z3943⟩,⟨Z1053,Z2091,Z3333,Z4047⟩⟩,⟨⟨(R Z401 u104 104),(R u18 Z1306 18),(R u48 Z2330 48),Z3670⟩,⟨Z647,(R Z1494 u95 95),Z2656,Z3875⟩,⟨(R u82 Z910 82),Z1789,Z2992,Z3964⟩,⟨(R u18 Z1095 18),(R u98 Z2145 98),Z3456,Z4083⟩⟩,⟨⟨Z512,Z1355,(R Z2377 u112 112),Z3756⟩,⟨Z715,(R u32 Z1516 32),(R (R Z2726 u55 55) u61 61),(R Z3901 u8 8)⟩,⟨Z950,(R u69 Z1882 69),(R u128 Z3108 128),Z3989⟩,⟨(R Z1155 u55 55),(R Z2196 u59 59),Z3517,(R Z4113 u39 39)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
