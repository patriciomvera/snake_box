import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16241279077) (lf 155655) (lf 155655)) (lf 63225610018867) (lf 119311441748119) (lf 3211569)) (node (lf 1237015) (lf 136901614297269) (lf 6510338139) (lf 3441003)) (node (lf 10671546511) (lf 98531217821732469624815622) (lf 58830516477995) (lf 86871887822876)) (node (lf 58827026571307) (lf 936862535504150670) (lf 1121530463204868280) (lf 16107618358))) (node (node (node (lf 1400975) (lf 2064624) (lf 1400975) (lf 1400975)) (lf 3825639475) (lf 53332287234073) (lf 3350935)) (node (lf 118209782210711) (lf 1414162721943142426) (lf 15101305049) (lf 3424633)) (node (lf 319523) (lf 14564270279) (lf 132507057627309) (lf 16912711708)) (node (lf 1053944579064430763) (lf 132505178595529) (lf 138555110064352) (lf 15435874371))) (node (node (lf 43433863536647) (lf 16443220149) (lf 12765570287405265141786) (lf 3293515)) (node (lf 50031738740763) (lf 103916399665309) (lf 1908965) (lf 100065222246416)) (node (lf 56628003282983) (lf 129207314784459) (lf 134706483716307) (lf 136350046027806)) (node (lf 1433647) (lf 102158438002440724053245970) (lf 3162383) (lf 16913121358))) (node (node (lf 10035389090457605750796) (lf 101167352135830) (lf 123709890977997) (lf 3490139)) (node (lf 10478164998020038606868) (lf 11953940565911115726914) (lf 127008761233574) (lf 10200834072)) (node (lf 1384489) (lf 15906480331) (lf 139104664576181) (lf 117659421818926)) (node (lf 3288719405) (lf 7852499029) (lf 3522847) (lf 136354072559706)))) (node (node (node (node (lf 2617368583) (lf 2064485) (lf 2617368583) (lf 2617368583)) (lf 63225610002451) (lf 118761685926038) (lf 3359031)) (node (lf 30238650343447) (lf 136901614280857) (lf 6376087639) (lf 3244397)) (node (lf 15100797085) (lf 127008023109831) (lf 130307900137643) (lf 102265050841116)) (node (lf 10994736874783114616866) (lf 1712209) (lf 16980484317) (lf 117660227125306))) (node (node (lf 1663147) (lf 3825639445) (lf 136903762043093) (lf 3506497)) (node (lf 117659959279767) (lf 103366643826858) (lf 1859683) (lf 3219847)) (node (lf 368681) (lf 15638077641) (lf 16175177937) (lf 102265185058846)) (node (lf 7315234859) (lf 132505178595473) (lf 3227907) (lf 16643981379))) (node (node (lf 11745239183) (lf 31339772796951) (lf 990912328639266970) (lf 3490127)) (node (lf 102815008792731) (lf 139100906021021) (lf 56631493189671) (lf 117657408552976)) (node (lf 56628003266567) (lf 14698537163) (lf 134156727894226) (lf 13825064995)) (node (lf 1360113478899417126) (lf 133605361361107) (lf 3375385) (lf 15369683030))) (node (node (lf 14027202705) (lf 3825655861) (lf 121510733455517) (lf 3440993)) (node (lf 12684861581) (lf 1876173) (lf 13282128667113555558440) (lf 113259898847256)) (node (lf 7046832169) (lf 14832738445) (lf 2039929) (lf 128654538260526)) (node (lf 3288670225) (lf 14295916693) (lf 3309861) (lf 126458870415456)))) (node (node (node (node (lf 9740205152083657170950) (lf 136354877866086) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 133602945179827) (lf 53332287348821) (lf 3506487)) (node (lf 30238650327059) (lf 1531963) (lf 6376054815) (lf 3391859)) (node (lf 10537345169) (lf 5436416071) (lf 129758144315562) (lf 123155772080156)) (node (lf 129204361732267) (lf 44535523123217) (lf 1139544861982818492) (lf 126456320278586))) (node (node (lf 1171471) (lf 7852171285) (lf 119311441666201) (lf 3195205)) (node (lf 10268893333) (lf 102816283967642) (lf 128658297356515) (lf 3408255)) (node (lf 1482921) (lf 50033081294923) (lf 132506789224625) (lf 119857371365406)) (node (lf 7315365933) (lf 63227757764691) (lf 3326211) (lf 123159127523406))) (node (node (lf 113811198713999) (lf 1396146674501828630) (lf 1810525) (lf 3342675)) (node (lf 12550660251) (lf 21475328048) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 100617059377319) (lf 1679437) (lf 2007157) (lf 15435874339)) (node (lf 97318524477583) (lf 133055538430163) (lf 3391773) (lf 16913186902))) (node (node (lf 3422740499) (lf 66524279136297) (lf 139103322218653) (lf 3309923)) (node (lf 8117414155484147122316) (lf 47834058006599) (lf 132506789404841) (lf 10201374744)) (node (lf 11342766217) (lf 44535523106831) (lf 1693419988130267224) (lf 102266795671606)) (node (lf 97318524493969) (lf 14832803989) (lf 3309863) (lf 136354475212896)))) (node (node (node (node (lf 1269901) (lf 136355146301546) (lf 1269901) (lf 1269901)) (lf 133053122248883) (lf 66526426882073) (lf 3473723)) (node (lf 47832447049751) (lf 32439015923739) (lf 12986944728738600517712) (lf 3277173)) (node (lf 123155906789528) (lf 7047094345) (lf 132507057873101) (lf 128653330300956)) (node (lf 12550791339) (lf 123709085573325) (lf 2072801) (lf 136351925076026))) (node (node (lf 43432789811215) (lf 16443154611) (lf 51133398212635) (lf 3342661)) (node (lf 50029859676187) (lf 4094124061) (lf 860261) (lf 3539327)) (node (lf 1876149) (lf 12175328519691929477186) (lf 1666395641519816786) (lf 126454441230366)) (node (lf 12685025453) (lf 50033618214931) (lf 3514795) (lf 128656685744206))) (node (node (lf 113811198828687) (lf 101717107957911) (lf 53332555767837) (lf 3539287)) (node (lf 981886983952629915) (lf 680003) (lf 127558852821190) (lf 136349106503696)) (node (lf 100067236446375) (lf 6241787981) (lf 13724918087123332661300) (lf 16643981347)) (node (lf 96768768688270) (lf 7852433491) (lf 3408159) (lf 126458467762266))) (node (node (lf 5570453523) (lf 3825541145) (lf 8265136760400524181660) (lf 3211625)) (node (lf 1288081172555055118) (lf 56630151012359) (lf 8855486620552901755048) (lf 16107372568)) (node (lf 15637881001) (lf 12322848423038629232654) (lf 16712114393) (lf 123157516910646)) (node (lf 1080961229026328720) (lf 103366625961301253300994070) (lf 3359023) (lf 15704342629))))) (node (node (node (node (node (lf 1161964990027153414) (lf 16242221170) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 63225878454323) (lf 119311441649815) (lf 3162419)) (node (lf 17044108140563) (lf 101717107875993) (lf 6510338135) (lf 3457387)) (node (lf 87421510402190) (lf 118211393167559) (lf 1630362445917470794) (lf 10469269532)) (node (lf 58827831877675) (lf 114363102478478) (lf 16980549869) (lf 136351656640566))) (node (node (node (lf 1663119) (lf 16913416306) (lf 1663119) (lf 1663119)) (lf 4094074931) (lf 66526963769369) (lf 3375425)) (node (lf 100066162573463) (lf 103916399583387) (lf 15101305041) (lf 3449251)) (node (lf 352291) (lf 15638012103) (lf 9298240007368016167116) (lf 10603487262)) (node (lf 3288703019) (lf 114912858284177) (lf 3162371) (lf 15704342595))) (node (node (lf 43433863667727) (lf 16443154581) (lf 121510733439179) (lf 3342667)) (node (lf 10404224882845128286226) (lf 139100906021045) (lf 1941733) (lf 102264245534736)) (node (lf 56628540153895) (lf 14698520779) (lf 134706483716275) (lf 16912728094)) (node (lf 26941189349415) (lf 102158438020455122562727954) (lf 3244303) (lf 119861129461846))) (node (node (lf 10035389090457605750792) (lf 101167352037526) (lf 139103322218715) (lf 3244381)) (node (lf 10478164998020038606860) (lf 1679561) (lf 1908841) (lf 100065759117336)) (node (lf 3288670247) (lf 14832771277) (lf 134706483601589) (lf 119858445107246)) (node (lf 3288719401) (lf 14564368595) (lf 3178789) (lf 16913219674)))) (node (node (node (node (lf 4764852231) (lf 2064613) (lf 4764852231) (lf 4764852231)) (lf 92487031301390908245950482) (lf 118761685827734) (lf 3408183)) (node (lf 47830836387863) (lf 136901614182553) (lf 6376087631) (lf 3342701)) (node (lf 10671562897) (lf 117661570236615) (lf 129758144512202) (lf 113260167282716)) (node (lf 10994736881380184383522) (lf 53331750412365) (lf 16980484285) (lf 119859250413626))) (node (node (lf 909820593553129612) (lf 7852204085) (lf 119311441764505) (lf 3522881)) (node (lf 1253401) (lf 103366643826842) (lf 63229100089443) (lf 3416479)) (node (lf 434217) (lf 15638143177) (lf 16175177905) (lf 10603749406)) (node (lf 4094042157) (lf 8855446076609772716176) (lf 3260675) (lf 2064451))) (node (node (lf 13892722831) (lf 31339772698647) (lf 120960977617050) (lf 3539279)) (node (lf 12550643867) (lf 1135011022027194524) (lf 1612345848116297798) (lf 119856431841296)) (node (lf 56628540137479) (lf 15772278987) (lf 134156727894194) (lf 14362001443)) (node (lf 1360113478899417102) (lf 133605361377491) (lf 3424537) (lf 16107880534))) (node (node (lf 7674638247921714299016) (lf 3825655849) (lf 139103053766861) (lf 3490145)) (node (lf 14832345229) (lf 1876181) (lf 13282196222757233557544) (lf 117657945423896)) (node (lf 7046897705) (lf 1695823) (lf 66528306077785) (lf 16107552814)) (node (lf 11215841098488869093392) (lf 14832836821) (lf 3326245) (lf 128657893703776)))) (node (node (node (node (lf 92919001391241) (lf 16913317990) (lf 92919001391241) (lf 92919001391241)) (lf 133603213615283) (lf 53332287348809) (lf 3522871)) (node (lf 47830836371475) (lf 33539064487979) (lf 6375989279) (lf 3424627)) (node (lf 15100780697) (lf 5973286983) (lf 129207784521898) (lf 10469810204)) (node (lf 12550774955) (lf 53331750412305) (lf 3129438) (lf 128655343566906))) (node (node (lf 17043571204103) (lf 12416622771) (lf 136903762043033) (lf 3227973)) (node (lf 7969822186296669536392) (lf 1548349) (lf 133056343867619) (lf 3441023)) (node (lf 1876137) (lf 58829174317131) (lf 16174948529) (lf 123155906297886)) (node (lf 11879686315) (lf 63228026200147) (lf 3350935) (lf 13825253454))) (node (node (lf 11745353871) (lf 1396146674501730326) (lf 53332555817045) (lf 3359063)) (node (lf 14698143899) (lf 21475295280) (lf 128108608643271) (lf 128652524994576)) (node (lf 127005338443943) (lf 5436448843) (lf 66528306159701) (lf 15704342563)) (node (lf 792729753094504590) (lf 133055538446547) (lf 3490077) (lf 123159932829786))) (node (node (lf 5570224147) (lf 66524279136281) (lf 139103053717661) (lf 3408231)) (node (lf 1302559) (lf 56630687899719) (lf 136904835915977) (lf 15369175064)) (node (lf 15637749927) (lf 12322848423588720623686) (lf 1693419988130267192) (lf 113261912113206)) (node (lf 132503030849705) (lf 1761367) (lf 3326247) (lf 16913268832)))) (node (node (node (node (lf 1400973) (lf 16913350762) (lf 1400973) (lf 1400973)) (lf 133053390684339) (lf 66526963769429) (lf 3506491)) (node (lf 100615985504407) (lf 1414163272303001642) (lf 1585320401457348696) (lf 3309941)) (node (lf 123155906789520) (lf 7047159881) (lf 132507057873069) (lf 16107405340)) (node (lf 129205167055019) (lf 132505178595533) (lf 2040049) (lf 16912957498))) (node (node (lf 43433863553039) (lf 12685090997) (lf 12765570287955625001034) (lf 3162439)) (node (lf 50031738724379) (lf 4094074909) (lf 893029) (lf 83572547584016)) (node (lf 125356406571176) (lf 120410416455883) (lf 1666395641519816754) (lf 128653464518686)) (node (lf 15906250925) (lf 63227757748243) (lf 3547567) (lf 16107814990))) (node (node (lf 1187857) (lf 101717107859607) (lf 53332555702301) (lf 3211609)) (node (lf 1286173) (lf 811075) (lf 127558852821158) (lf 16912613392)) (node (lf 126455515512999) (lf 5436448781) (lf 139104933028083) (lf 2064419)) (node (lf 96768768655502) (lf 6241853525) (lf 3440927) (lf 128657491050586))) (node (node (lf 10182981059645284720658) (lf 8120639529) (lf 9298167940976811344028) (lf 3342697)) (node (lf 1288081172555022350) (lf 56630687883271) (lf 9150634525732254580904) (lf 133051108442136)) (node (lf 15637749897) (lf 114912858300559) (lf 16712114361) (lf 12214640694)) (node (lf 1080961229026295952) (lf 12617996333166656897046) (lf 3457327) (lf 15705350250))))) (node (node (node (node (node (lf 2617319431) (lf 16643981413) (lf 2617319431) (lf 2617319431)) (lf 63225475784723) (lf 118211661586583) (lf 3277107)) (node (lf 30238247673875) (lf 136901614297257) (lf 6510338127) (lf 3539307)) (node (lf 10671595673) (lf 127007486189767) (lf 1630362445917470762) (lf 95667980976156)) (node (lf 58827831894059) (lf 114363102445710) (lf 16980549853) (lf 16912924726))) (node (node (node (lf 1400987) (lf 16913465464) (lf 1400987) (lf 1400987)) (lf 7852171315) (lf 103972048106303450790821912) (lf 3440961)) (node (lf 117658348617879) (lf 102816351084699) (lf 1843421) (lf 3539321)) (node (lf 417827) (lf 13490512009) (lf 8855504637150434525356) (lf 95668115193886)) (node (lf 4094009387) (lf 132506252353743) (lf 3187075) (lf 1966147))) (node (node (lf 9961593105863934074886) (lf 9002857885867424759956) (lf 121510733439131) (lf 3359055)) (node (lf 10404369013426366930962) (lf 103916399599773) (lf 2007269) (lf 9664225296)) (node (lf 30239724199943) (lf 15772262603) (lf 134706483585203) (lf 12214255651)) (node (lf 26941189349391) (lf 120410953392339) (lf 3490065) (lf 123159664394326))) (node (node (lf 9731956873) (lf 100617260679318) (lf 123709890977949) (lf 3318163)) (node (lf 12684861595) (lf 1745097) (lf 66527500755017) (lf 102264782405656)) (node (lf 3825541159) (lf 15906513101) (lf 9298262528114529304756) (lf 123156980039726)) (node (lf 3288719377) (lf 14832804051) (lf 3195173) (lf 15033213024)))) (node (node (node (node (lf 2617434119) (lf 16108011622) (lf 2617434119) (lf 2617434119)) (lf 92487031319405306755432466) (lf 118211594469526) (lf 3424567)) (node (lf 47830433718279) (lf 833265998702641304) (lf 6376087583) (lf 3285391)) (node (lf 15100797081) (lf 126457663258823) (lf 129758144512170) (lf 117658213859356)) (node (lf 102816082665643) (lf 44535523155985) (lf 16980353213) (lf 123157785346106))) (node (node (lf 10537279629) (lf 4094074901) (lf 123709622509769) (lf 3547567)) (node (lf 48932092846101) (lf 103366643761306) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 132507057660081) (lf 113260301500446)) (node (lf 3288702989) (lf 1728595) (lf 3285391) (lf 117661569302606))) (node (node (lf 96217938927759) (lf 30239992635415) (lf 120960977551514) (lf 3162451)) (node (lf 14698127515) (lf 175925887434800) (lf 1612345848116297766) (lf 123154966773776)) (node (lf 88859811084653856798556166) (lf 15772377291) (lf 134156727763122) (lf 14630469667)) (node (lf 1360113478899384334) (lf 119861130461395) (lf 3244315) (lf 133055269191766))) (node (node (lf 5570207763) (lf 3825655833) (lf 121510733389981) (lf 3514795)) (node (lf 14832607389) (lf 125358554317000) (lf 136905372803303) (lf 119856968712216)) (node (lf 11879653543) (lf 44535523139655) (lf 66528305946681) (lf 133052584837166)) (node (lf 97318524526737) (lf 16443449557) (lf 3162407) (lf 16107962464)))) (node (node (node (node (lf 109961364504713) (lf 16108044394) (lf 109961364504713) (lf 109961364504713)) (lf 133603213631667) (lf 66526963769431) (lf 3359035)) (node (lf 30238650327047) (lf 33539064487963) (lf 1843297) (lf 3506547)) (node (lf 15100780689) (lf 7047028807) (lf 1639370194458083372) (lf 15369207836)) (node (lf 129205167038635) (lf 53331750395921) (lf 2072825) (lf 16107651130))) (node (node (lf 43431850270727) (lf 12685058227) (lf 1794139) (lf 3260741)) (node (lf 1269787) (lf 4094124085) (lf 133056612303075) (lf 3473791)) (node (lf 1482925) (lf 58829979639883) (lf 1085497268139327664) (lf 10604027934)) (node (lf 12684992683) (lf 63227623530515) (lf 3449251) (lf 15369617486))) (node (node (lf 13892837519) (lf 1396146124410372118) (lf 53332555817037) (lf 3424599)) (node (lf 120409073901723) (lf 581699) (lf 128108608413863) (lf 16107307024)) (node (lf 127005875314855) (lf 6241755211) (lf 66528306159669) (lf 1966115)) (node (lf 96768768688294) (lf 5973385299) (lf 3522845) (lf 14630559834))) (node (node (lf 3422773267) (lf 3825639449) (lf 139103053652125) (lf 3424615)) (node (lf 17044242358287) (lf 56630687948871) (lf 136904835915945) (lf 126454038577176)) (node (lf 12416589993) (lf 12322848423588720623630) (lf 1693419988130136120) (lf 117659958689846)) (node (lf 132503030849681) (lf 48934106587207) (lf 3162411) (lf 15435874405)))) (node (node (node (node (lf 1663117) (lf 16242311282) (lf 1663117) (lf 1663117)) (lf 133053390700723) (lf 53332287332377) (lf 3522875)) (node (lf 118208171548823) (lf 1414163272303001626) (lf 1585320401457348688) (lf 3252619)) (node (lf 123155906756752) (lf 5973286921) (lf 139104127639757) (lf 133051376877596)) (node (lf 15772016811) (lf 114912858316945) (lf 2040033) (lf 14362001475))) (node (node (lf 25840603750407) (lf 16443187381) (lf 12765570287955625000986) (lf 3211591)) (node (lf 32437673615379) (lf 4094009373) (lf 958565) (lf 85771570872336)) (node (lf 1368103) (lf 129206509478091) (lf 1666395641519685682) (lf 16107421726)) (node (lf 15906349229) (lf 63228026183699) (lf 3383707) (lf 133054732320846))) (node (node (lf 44533509398543) (lf 100617327796375) (lf 12839352759550854397980) (lf 3359067)) (node (lf 51131384569883) (lf 630857) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 126456052383911) (lf 14027432139) (lf 136905641320629) (lf 100067235512366)) (node (lf 96218677297294) (lf 7852466261) (lf 3473695) (lf 16107913306))) (node (node (lf 116560313385109) (lf 8120639513) (lf 9298167940976811278492) (lf 3359083)) (node (lf 10551960965571011592206) (lf 98530627489893313900199942) (lf 9150666052578913616040) (lf 136349643374616)) (node (lf 8560118009301034123400) (lf 113813078204559) (lf 136905641238745) (lf 126456051843126)) (node (lf 1080961228892078224) (lf 12617996333166656798742) (lf 3506479) (lf 1966181))))) (node (node (node (node (node (lf 1543626759) (lf 16644874360) (lf 1543626759) (lf 1543626759)) (lf 63225878470707) (lf 118761685926086) (lf 3309875)) (node (lf 17044108140551) (lf 136901614297241) (lf 6510338079) (lf 3178861)) (node (lf 10671595665) (lf 127008023060679) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 10994520702001000833058) (lf 113813011087502) (lf 16980549821) (lf 113262180548666))) (node (node (lf 1663131) (lf 4094107701) (lf 123709622509781) (lf 3473729)) (node (lf 117659959230615) (lf 846779546229620890) (lf 1843409) (lf 3187075)) (node (lf 811043) (lf 14564335817) (lf 9298240007367613317292) (lf 100066161770526)) (node (lf 3020251149) (lf 123709085573265) (lf 3195139) (lf 16241279043))) (node (node (lf 10671497359) (lf 1499191) (lf 120960977617098) (lf 3457359)) (node (lf 10671595675) (lf 139100906021037) (lf 1892455) (lf 113259361976336)) (node (lf 56628540203047) (lf 129207314800843) (lf 133605898215603) (lf 12482723875)) (node (lf 26941189316623) (lf 133605092925651) (lf 3277077) (lf 14362124374))) (node (node (lf 14026940557) (lf 1515577) (lf 139103053766869) (lf 3375457)) (node (lf 14832345243) (lf 1745101) (lf 66527500754985) (lf 10201096216)) (node (lf 3825606697) (lf 15906611405) (lf 9298276040562678857908) (lf 126455514972206)) (node (lf 3288702993) (lf 16443416787) (lf 3260709) (lf 15369764960)))) (node (node (node (node (lf 4764917767) (lf 133056342933606) (lf 4764917767) (lf 4764917767)) (lf 102816619602099) (lf 1777753) (lf 3473719)) (node (lf 47832447000599) (lf 1116994424494424216) (lf 6376054863) (lf 3482023)) (node (lf 15100797073) (lf 126458200129735) (lf 1062978719843958954) (lf 119857237147676)) (node (lf 11745468587) (lf 53331750412361) (lf 139104664395965) (lf 12483076154))) (node (node (lf 13758734477) (lf 7852236853) (lf 136903762043081) (lf 3178821)) (node (lf 10330573028832560988180) (lf 846779546229620890) (lf 133606435250403) (lf 3383707)) (node (lf 1417385) (lf 1663051) (lf 16175145137) (lf 117658348077086)) (node (lf 7315267629) (lf 50033618231379) (lf 3293443) (lf 119860592590926))) (node (node (lf 113810124972175) (lf 1396146674501828646) (lf 120410617757850) (lf 3277139)) (node (lf 120409073885339) (lf 21475328056) (lf 1612345848116068390) (lf 9664503824)) (node (lf 88859811120682653817520134) (lf 1053962173398221003) (lf 133605831098546) (lf 15033172003)) (node (lf 1360112928808026126) (lf 133055269994707) (lf 3375389) (lf 136353804124246))) (node (node (lf 1812127763) (lf 8120639543) (lf 139103053766813) (lf 3539297)) (node (lf 121508719730837) (lf 1630279) (lf 132506789404873) (lf 123155503644696)) (node (lf 12416524455) (lf 44535523139599) (lf 66527500640313) (lf 16912859182)) (node (lf 132503030849709) (lf 16443482325) (lf 3211559) (lf 133055940280416)))) (node (node (node (node (lf 109962438312073) (lf 133056611369066) (lf 109962438312073) (lf 109962438312073)) (lf 102266796671155) (lf 53332287348761) (lf 3391803)) (node (lf 47830836371463) (lf 33539064422427) (lf 53332555800657) (lf 3539315)) (node (lf 15100747921) (lf 5973352521) (lf 139104396091627) (lf 126454307012636)) (node (lf 15772000427) (lf 53331750363153) (lf 2072817) (lf 133053390143546))) (node (node (lf 25840603766799) (lf 12148170901) (lf 51133398278171) (lf 3293509)) (node (lf 32437673631771) (lf 4094124077) (lf 827491) (lf 3506559)) (node (lf 1876141) (lf 12175328513094859710530) (lf 1990771) (lf 15369224222)) (node (lf 15906218155) (lf 63228026216531) (lf 3482023) (lf 126457662455886))) (node (node (lf 13892968591) (lf 101717107957927) (lf 53332555816989) (lf 3490135)) (node (lf 14698373275) (lf 614467) (lf 127008828350631) (lf 133050571571216)) (node (lf 127005875364007) (lf 7315497035) (lf 13724904574675183108148) (lf 16241279011)) (node (lf 792729753094504590) (lf 6241820755) (lf 3359007) (lf 15369715802))) (node (node (lf 5570256915) (lf 8120639541) (lf 9298167940976811344076) (lf 3457383)) (node (lf 1288081172555055126) (lf 47834057990151) (lf 128108608430249) (lf 128653061865496)) (node (lf 15637815465) (lf 12322848423588720590862) (lf 1693419987324829752) (lf 119858981978166)) (node (lf 1080961229026328744) (lf 12617996333166656897094) (lf 3309867) (lf 15436914790)))) (node (node (node (node (lf 1269903) (lf 16644964472) (lf 1269903) (lf 1269903)) (lf 1482805) (lf 66526963769417) (lf 3277117)) (node (lf 118209782161559) (lf 1414163272302936090) (lf 1585320401457315920) (lf 3375481)) (node (lf 123155772539024) (lf 14027399367) (lf 139104127639725) (lf 136349911810076)) (node (lf 15772115115) (lf 123709085573321) (lf 1974497) (lf 14630469699))) (node (node (lf 43432789794823) (lf 12685058197) (lf 12765570287955624935450) (lf 3342663)) (node (lf 50029859659795) (lf 11658617006051033448476) (lf 1876195) (lf 86871082516496)) (node (lf 30239724216359) (lf 13893214411) (lf 1666395090623021106) (lf 133051511095326)) (node (lf 8707709976289488486540) (lf 102157552558725185994768402) (lf 3293449) (lf 136353267253326))) (node (node (lf 44533509398541) (lf 101167352135846) (lf 123709890978005) (lf 3391835)) (node (lf 51131384569877) (lf 827477) (lf 127558852591782) (lf 86871619387416)) (node (lf 126456052433063) (lf 14832738507) (lf 139104664576213) (lf 113261375242286)) (node (lf 1450033) (lf 5973385237) (lf 3490079) (lf 133055537627226))) (node (node (lf 116560313417877) (lf 101717107974297) (lf 9298167940976408625308) (lf 3391851)) (node (lf 10671579287) (lf 98531217785703672605851654) (lf 1925227) (lf 16912678936)) (node (lf 1400875) (lf 114363102478534) (lf 16712016089) (lf 128655075131446)) (node (lf 1466419) (lf 12617996332616565440534) (lf 3522863) (lf 1966309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbb2413c3cb080d 0xc7c1c14829864e 0xbbc265482b870e 0x175e35785d6905b) (w 0x108c37a482f8c46 0x20c635786228deb 0x1be2419c82f05a1 0x20d640f87ed0846)) (q (w 0xe0a41bc0c101ed 0x16ec3154839873a 0x204437a87e88c57 0xb4c2dc86288deb) (w 0x2d4155483b8bbe 0x1a8635186a0907b 0x136241fc5730c4a 0x16643f64841895e))) (q (q (w 0x21162cb87ec9087 0x17e2218c43105d9 0x1a8c33448478d5e 0x212e243849e9093) (w 0x164a426c5d70ccd 0x177c2dc884f8d6e 0x164a429c0fb10a3 0x1a7c42ac5bd0d5a)) (q (w 0x2166357866690af 0x1ab242dc84d1095 0x1ab62c986670d5e 0x1abc30a485d893e) (w 0x18dc33285e890bf 0x218e1708861825a 0x19da432c8570ae9 0x21a626888678b6e)))) (q (q (q (w 0x3da435c16f04c1 0x20c42fc485b90b6 0x20c61a384468bf3 0x13f2436c26704c1) (w 0xf2c223486f82e6 0x21ce1ae882890e3 0xe8c1764875870a 0xcfc1764877873a)) (q (w 0xe1c415830e90f3 0x17862dd85e090f7 0x7722e2c66d0b89 0x854154487d8336) (w 0x1f7422b871a90ff 0x17ec34785dc9103 0x221615c871a9107 0x3e2443c5970f29))) (q (q (w 0x21d41c348898182 0x20340aa878090eb 0x223600f844c9117 0x223e24084870e61) (w 0x223c3e9848d0e65 0x22460c281ca911f 0x1f62449c7250e52 0x180a44ac7c30612)) (q (w 0x4b410585e30d4e 0x225e05081028c07 0x159a44cc26f049d 0xc9c205489b847a) (w 0xe6c176489d863e 0x144244fc31f061a 0x7bc28d81d90046 0x220c07c41918322))))) (q (q (q (q (w 0x20f6159883c9143 0x188a451c233042d 0x17ec0e648a590be 0x3ec2ee88a78b6e) (w 0x22ae0ab84da9153 0x3ea456c5970fe5 0x19aa457c2d1105e 0x22c6314866b8cda)) (q (w 0x1922459c68f0c8d 0x17f62fe86498cda 0x12722dac5b50c19 0x1224398460d909a) (w 0x1976357865c916b 0x16e430d48b78cce 0x22e635586168c37 0x186c33048bb8bb2))) (q (q (w 0x171c34685e68c37 0xdfa03dc07b025a 0x1acc2c945c78612 0x11ac19d844c8d67) (w 0x10c62158430917b 0x189a45fc5b70bf5 0x1543d84627914e 0xe661cc82ec914f)) (q (w 0x230639684910f59 0x2304249848f0e5d 0x1f9c24087d6891f 0x1fcc24087e29183) (w 0x231635786089187 0x232612988c78c46 0x94c465c5b90c21 0x1a8c32a48cd8bbe)))) (q (q (q (w 0xff4468c5db119f 0x194e357865291a7 0x95246ac5b50bb5 0x188a465c5df1196) (w 0x236616888d790aa 0x164c2fd868f0d69 0x17fa46dc1cd0bf7 0x55c13245ff8b76)) (q (w 0x237e23582ec91bb 0x1de43ba84150f05 0x238e329866691c3 0x177a472c49d07fa) (w 0x185414e45b98b72 0xb442efc6230b7a 0x1de413787f08c2b 0x23a602c81d891cf))) (q (q (w 0x179c10685ad0c09 0x181631782e08b5b 0x17aa475c80b0275 0x21822d9c12d0b66) (w 0x7722f5c2e10452 0xaa412b8861803e 0x1cca12bc18d055a 0x152a476c4910906)) (q (w 0x10141c348ef898a 0x9415448f1889e 0x1ab424e48f38556 0x23de01082b091eb) (w 0x40a47cc19b03a9 0x23f606888fb80a6 0x40a47fc19b0a21 0x12bc286490180b2)))))) (q (q (q (q (q (w 0x241631382d09207 0x199c322c6af0c89 0x2426355865e920f 0xe12485c8b30bb9) (w 0x3bc03f490d80ae 0xdfa077c23f07e2 0x1cba11fc3850046 0x12343e143f1916a)) (q (w 0x137a1f8c3f10922 0x55c0ee48b582ae 0xc3c488c029121f 0x244e02b83850706) (w 0x245640783b70fb1 0x3ea48bc2b90e41 0x121c397483b9076 0x1cea476c8ed0f8a))) (q (q (w 0x246e39f89198956 0x1fa48ec4ab0fd5 0x121c3f3491f846e 0x13142a449218e6e) (w 0x6640ec4923897e 0x14d2493c057124b 0x1ada494c39b0a42 0x6f428846b78cda)) (q (w 0xd94293492b836a 0xb9c1d5492d8986 0x1abc33e492f85ca 0x1abe0f282d28cfb) (w 0x1a5a349c6a30d25 0x3b416546978b76 0x1a44355860a9263 0x24d61c483849267)))) (q (q (q (w 0x24de119823b0555 0xb3a49cc623059d 0x122c3e945df8bbe 0x1a9c2d1493b8f62) (w 0x4b400185e3127b 0x15d24a0c181127f 0x1aac34849438846 0x25160c281ce8d23)) (q (w 0xb424a3c26f1031 0xa2fcc1cb0bf2 0x19ca2d1c5a50b46 0x16f449c45a59172) (w 0x19ce12985bd8c12 0x1bf249cc0ed08fd 0x1ef24a4c26d04de 0x1dca4a5c7ef090a))) (q (q (w 0x1efa4a6c779090a 0x1fca4a7c7f1090a 0x112a4a8c7c1090a 0x12143d7495381aa) (w 0x94a49dc93b0902 0xe841764955828e 0x256610382a092af 0x250a2ddc5bb0c39)) (q (w 0x51c268461d84e6 0x12ce25f84b29287 0x144a2dbc5b70c1d 0xe1a4adc025004e) (w 0x8c289495d868e 0x3b4155495f8042 0x258e13782d292c3 0x1cb24b2c5170a19))))) (q (q (q (q (w 0x1cca4b3c485090e 0x259e4b387b10926 0x7622efc2b90bbd 0x119c46f49698336) (w 0x9424b5c44711bf 0x25be167896d918e 0x762341c68f0d05 0x7624b8c1b50372)) (q (w 0x16dc33b497382da 0x13442d289588b6f 0x16962558147030a 0x19fa33bc2070539) (w 0x12ac283467f8d56 0x25d62dd829a92b3 0x25de3c384850f19 0x1f624bcc0d50561))) (q (q (w 0x1eda4bdc7e90902 0x253a4bec7e9090a 0x1a9c326497f84de 0x79436a464d8c5e) (w 0x11324c1c76b1303 0xc0c2054985894a 0x26261e5844e930f 0x56a33ac6a30ce9)) (q (w 0xc241c3486b90d6 0x263600f83829317 0xbb2230c46105d9 0x2274204898f87d6) (w 0x1641c1489d86c6 0x184c34b853e9323 0xdfa34bc2550956 0xc8420449938606)))) (q (q (q (w 0x265e1af844a932b 0xbb24ccc13503f9 0x9924cdc427085a 0xf94176499d83fe) (w 0x268622f8460933f 0x7e60fd812f03f1 0xe620fdc19d03b9 0x1641c34399873e)) (q (w 0x268e0b7815a873f 0x18ba4d2c86b04c9 0x18be1708003127a 0x99249ec4a90a95) (w 0x85415849a7842a 0x163c12082ca9353 0x12c625f84b09357 0x26b63dc84850fd5))) (q (q (w 0x1d7e3af84850ec9 0x11ee23d82e708f9 0x113223ec3cb0811 0x15224d7c46b0682) (w 0xae430a49b187de 0x26ce1a3837e8c2b 0xb4a4cac9950819 0x1b02463c251118e)) (q (w 0x4b23aec75d006e 0xda403545ad8b5a 0x7644c1436986c6 0x213424d49b583be) (w 0x265c22749b781ee 0x124404580f6932f 0x26ee10a854e9373 0x17624dec4d70965))))))) (q (q (q (q (q (q (w 0x1ab424d49bf8d56 0x10ec48486b08d5b 0xcc431749c18b26 0xca418f84de8663) (w 0x271625785489387 0x271e2258027088d 0x272612888d501f5 0x14fa4e5c0d50555)) (q (w 0x127a4e6c5070532 0x197a4e7c3fd11c6 0xebc317465f937e 0x2e421f43af8772) (w 0x90415443b9866a 0x2dc07b49bf8472 0x22c20b88d293a3 0xc2420649b99372))) (q (q (w 0x25ce4b981dc93a7 0x26324eac5990595 0x22dc24d498d804e 0x188432148b7887a) (w 0xcde00183370b62 0xe12321c51d0a15 0x8542a549d7809e 0x214642880f693b3)) (q (w 0x9424edc03910a5 0x212424d48d591aa 0x234c07b46558caa 0x26a2469c0991093) (w 0x13c426d49dd833e 0xe3c24f49df82aa 0x278e211849a93c3 0x21424f2c4510d59)))) (q (q (q (w 0x1adc32b49e78182 0x27a61fe86b78b26 0x1c12358c6b10b25 0x1c1622b876f0592) (w 0x182231cc63905c1 0x154081460990b2 0x1ad635a859290b3 0x19b432b468f8d1e)) (q (w 0x27a604c89e88caf 0x1ae24f5c10d014d 0x27b62c982a10b76 0x184a4f7c6ab0d61) (w 0x94435c86138c5a 0x184c12a49f18b26 0x27d6186840693e7 0x3da4fbc15b04bd))) (q (q (w 0x199434d49f98132 0x27ee17085570c6e 0x136a4fec17504c5 0x280627a89ff82aa) (w 0x280e2ae82110a95 0x1382319c63305c1 0x185a437c4d910de 0x27be14f861793de)) (q (w 0xe0a502c2410555 0xd2c2898a078042 0x282e06082a09413 0x13e2506c40f0d59) (w 0x30421f4a0f82e6 0x18de31b82e09423 0x15242a782390acd 0x285613e82ce9427))))) (q (q (q (q (w 0x1dba503ca070a21 0x127250bc76b0b2e 0xe4c01c8375120e 0x193632682e0920f) (w 0x113a330c66d0cc1 0x1a3c3234a1981ae 0x1a3e04c82508c8f 0x142a30bc6170539)) (q (w 0x28762868a1b8052 0x286a50fc45f1061 0x101a50dc903095e 0xe407c4a218612) (w 0x289617783769447 0x226a2b2c4c50ac9 0x13142b3489b898a 0x149626185248acf))) (q (q (w 0x13f227cc4c109f1 0x130c29344fd8982 0x148e26185228a4f 0x62227dc4c109f5) (w 0x12e427441898246 0x155e25e855689d3 0xce2180c2d50601 0x48c0c5433985ae)) (q (w 0x13ae25c84ea8317 0x8322acc4bd0ab1 0x494105420d824a 0x145625d85148417) (w 0xefa1e1c2d90785 0xb641e043bf85b2 0x61e09181868783 0x5320a7c121029d)))) (q (q (q (w 0xb5417f414d8242 0xbf616a82fc85ff 0x20da256c1270959 0x14c0fd4837891a) (w 0x289e243888883f7 0xcda301c1250c05 0x48c4a0433785ae 0x273e24189ce9283)) (q (w 0x26e216bc2d70661 0xb641d74331890e 0x239624188e4875f 0x22da42dc48710b5) (w 0x16bc00148b78902 0x16c62d880028b5f 0xa2d3c5a70005 0x16ac00145a98b52))) (q (q (w 0x16ae2f1812c8007 0x4b22f1c5e50259 0x17a409645e58bce 0x179e31882e0825b) (w 0x164a170c63505c1 0x1aac2e845938d72 0x172e35185ca8ba3 0x17522e9c66d0ba5)) (q (w 0x1a9c31d45d58c5a 0x170635385c08bd3 0x17d22f6c6a70bd9 0x1aa42d345f58d4e) (w 0x178e35485e28b4f 0x16a22f3c6a90bcd 0x1a7431945a98d3a 0xe34680028c5b)))))) (q (q (q (q (q (w 0xb822f2c68d0bc9 0x19942df42e18d1a 0x18c633286408b7f 0x18da2d7c6650b5d) (w 0x18842f946338cca 0x16c631085b08be7 0x12b625b82db0959 0x27e225ac4bf0969)) (q (w 0x12444f446218922 0x18de12c88a28c6b 0x270231dc2b9059d 0x139c4314641866a) (w 0x16bc303466589ca 0x1a3609e82628cdb 0x26c234ec3430899 0xf9c2a746a387ca))) (q (q (w 0x32415546a78a96 0xbdc178862e8d53 0x1ae646b82d28d57 0x1942323c64706e9) (w 0x9ec30149b18b62 0x24f60ff893c9373 0xb3a436c1ff10d9 0xacc46c48d791ae)) (q (w 0x27a60db85269383 0x20420549f98a26 0x28ae15988d69453 0xbdc16bc2f105ad) (w 0x19e633c84e8945b 0x18fc17f4a2f8bc6 0x2d42264a318b62 0x102251ac32f1467)))) (q (q (q (w 0x19341e04a37875a 0x193604e84088783 0x28e6239847505d9 0x101a345c5b30d15) (w 0xf442034a3b875a 0xc1c27784d8947b 0x102a520c4af147f 0x12bc5094a43813a)) (q (w 0x291e257850a948b 0x8ae2bb822b0aad 0x29262af83c70a91 0x102a115c22b0ae1) (w 0xc1c26f4a4b813e 0x293e2b0854a949b 0x1176316866308b9 0x14ec29c8079077d))) (q (q (w 0x14641a0850a8cc7 0xd34066844c94a3 0x29562d9867a94a7 0x126a52bc307080d) (w 0x262252cc2cf1162 0xd342264a5b819a 0x136a52fc0d714bb 0x159a530c4e10646)) (q (w 0x8d410c4a638482 0x299e1588a65855a 0x942306c60d01ed 0x20fc1674a6983fe) (w 0x29ae31182d2907f 0x67c536c0cb0559 0x29c617a83f694df 0x28f2539c3ad07ed))))) (q (q (q (q (w 0x14f253ac2e5060e 0x113253bc1ff075a 0x2044294a79865e 0x29f61e789c694f7) (w 0xbb253fc21504bd 0x27a2540c46d08d2 0x27a6285851306ce 0x86a541c15909b5)) (q (w 0x2a1613282630466 0x40c20580311449 0x21ce1f18872944b 0xeee1dd809307fd) (w 0xbb2543c5190a15 0x20a2217c42f0852 0x462414c3eb06c6 0xd043214119813e))) (q (q (w 0x16ac2fa81868c87 0x1acc34985388beb 0x159612085649513 0x1adc538c3b714e1) (w 0x2a361b182ec9517 0xaaa519c4511465 0x84c2a64a8f842a 0x3541564a918aba)) (q (w 0x2a5610a89f69527 0xbfa54bc30909b1 0x16c419b863f05ba 0x10ec21e800f00de) (w 0x180216ec3fb07ee 0xe1a0f5c1eb0bc6 0x8c1c243378096 0xc2431fc5c70c03)))) (q (q (q (w 0x2a6e540844c9533 0xfec1fb800f05fd 0xb761db82dc953b 0x1132543c33d150d) (w 0xd242e34a9f931a 0x2a8e17284789543 0x139e27381430999 0x263a552c09901f5)) (q (w 0x138c26f4aa786be 0x2aae1a583829553 0xdfa41cc33d1071 0xe6c4ab433d867a) (w 0x264e1d0899292af 0x255a556c099106d 0x2abe5108a99078e 0x267a558c235042d))) (q (q (w 0x197416e499f86be 0xb7624d86670ca6 0xf42559c415093d 0xcac4374ab587c6) (w 0x195c34a4ab789b2 0x2ae615c829e8d2b 0xbb255dc16d02b1 0x9dc2d94abd86ca)) (q (w 0x2b061db83fa957f 0xfda521c4311485 0x186c14f4ac3876e 0xf2c18184068c37) (w 0x215e42b8576958b 0x21ba563c0bb0879 0x4d42934ac9895e 0x1e02565c5830ace)))))))) (q (q (q (q (q (q (q (w 0x2b3e3c28acd8b2e 0x115c3c282c90e0d 0xd24478810295a3 0x144429581d891e3) (w 0x2b560cc82ac95a7 0xf7c114806d00f5 0x10f40b381ad015a 0xb3c16880e301c2)) (q (w 0x199c31585d50cba 0x17aa03dc2b90cde 0x59c0d6835b07be 0x1e02056c0e301c2) (w 0xae446c41ad8b3e 0x16542cc88e086b7 0x175613e878287bf 0x144a2f5c2b905a1))) (q (q (w 0x67c1584ad7895e 0x2b6e21186ac95b3 0x296256ec0570705 0x16aa52cc42304fa) (w 0x16ba56fc1e103c6 0x9d41674ae1817e 0x78c0964ae3856a 0x3542274ae583c2)) (q (w 0x2ba611a82b095cf 0x33c1564aeb855a 0x7460e88aba95db 0x152245bc457116d) (w 0xab255dc3ed07c6 0x14b40ec4aef8592 0x2aee2578aba95e3 0xe1a579c1ef03b1)))) (q (q (q (w 0xf8c1e64af580ae 0x25cc0ae81dc95ef 0x2bee03c860295f3 0x136a230c3eb08c1) (w 0x1641c24afd82a6 0x2c060b9815c95ff 0x27e652384af13f1 0x2c0e109855d0a95)) (q (w 0x3e2582c15303a9 0xbb2583c0b9091a 0x2c2e45e8b09860a 0x7c2268a810235) (w 0xc0c44789210096 0xdf6476896706fa 0x112a586c5970e79 0x4f40e64b0f91be))) (q (q (w 0x20a400f84489623 0x2c4e1a4837f070e 0x259c4768921080e 0xdf41c14b15911e) (w 0x2c462ff8b1086fb 0x1d0a58bc3651411 0xd8c4c64b19961a 0x16de2db84d09637)) (q (w 0x24841a4896b0fe5 0x259c58a8303111e 0x2c5658c848711da 0x1fb2446c88d070d) (w 0xf1417689670736 0x248444788ed162a 0x259c54f8b19090e 0xc0c4464a9f911e))))) (q (q (q (q (w 0x223c4768967153e 0xbb41d087ec911b 0x259c1a4888c8743 0xdf41bf488d911e) (w 0x2c54446844312ce 0xd8c1d0437d911e 0x23b458a83c5111a 0x259c1be8921111e)) (q (w 0x18521becb19090e 0x34c49d43a183be 0x9b44b7461586fa 0x223e11a82ca911b) (w 0x7fc44648ed8372 0x223615682b10566 0x24860ee825d0561 0xb4a463c26d118d))) (q (q (w 0xf9454648c99192 0xc7c4b3c44f089a 0x2a36299892e92df 0x153c2a48239042d) (w 0x2c560698102953f 0x102a58ec02503b9 0x1fb2439c38510e6 0x9b43394b1f915a)) (q (w 0xc8418646738572 0x153a590c40d0812 0x2c8e1e585490472 0x153a592c1a5127d) (w 0x2c8e1e58b23042e 0x1ba2593c19914cd 0x40c040809d118e 0x76c0ee81df004a)))) (q (q (q (w 0x120c24287ad06fa 0xdf41038053163e 0x3545934b299296 0x12141be8b290f0e) (w 0x2ca6123893b163e 0x2624011802903b9 0x12143d6893b1652 0x1c2a594cb1f0906)) (q (w 0x762339c1070ce6 0xa431182d303be 0x11bc129844d118a 0x2ca409e811f04da) (w 0x40c04e86e90102 0x120c3d6861500a6 0x24ec58f848506fa 0x1ba43c386730f82))) (q (q (w 0x20424187ad013a 0x2ca409e80530206 0x2c7c242837d0c2a 0x19cc0cc888c8ce7) (w 0x40c040809d0dd2 0x1eb41be861500a6 0x19ce58f8483090a 0x1854594c053112d)) (q (w 0x1eb41be8673129a 0x185658f8483090a 0x259a339c15704c5 0x101422747c98f92) (w 0xd241cf80590206 0xe7c4c8831f0f92 0x185458f84830692 0x1f261be80d306fa)))))) (q (q (q (q (q (w 0x185402c80270205 0x14a43ee4b2b86fa 0x2d40ff83a0965b 0x31c38780d10f16) (w 0x164081802503b2 0x12043e4837d0c2a 0x7bc3ee43a1963e 0x98408f827f0276)) (q (w 0x2be40ec80690742 0xc24063802512e6 0x40c595839f1322 0x1f5c24187c300b2) (w 0x185458f84810f92 0x153c3ef43a186fa 0x20446381ff040e 0x1e2c3bb809d0dda))) (q (q (w 0x10140ce84b10332 0x28457c8029073e 0xe841be861500b2 0x120c24087c90f86) (w 0x2322463c1df163e 0xa40ee813d04da 0x77c4638309073e 0x274376808100b2)) (q (w 0x1f0c1d080a10eee 0x2c7c24087c90906 0x952463c37d0c2a 0x81c2dbc4ab0b6e) (w 0x4c410b854f0fbe 0xc24202815d0962 0x1f6c1cf82ef112a 0x1e2c09e819d0052)))) (q (q (q (w 0x231c49381db03b2 0x2843bb808100b2 0x1f2424187c30742 0xdf430a8b1f0902) (w 0x13840b981588743 0xea4365461589b2 0x1b323e4c1e50fba 0x7943f688c78752)) (q (w 0x264625485069193 0x1382595c32b09bd 0x25bc1c14b2f8612 0xc1c176496f870e) (w 0x2cce18486149663 0x98259ac3ad0a7d 0x56c098816f0436 0x1f240e44b37950a))) (q (q (w 0xe843b18619117e 0x1f6c0c28ab90902 0xe842408763016a 0x1f2659685108c33) (w 0xe1c44a81470c32 0x9c01283f3131a 0x1e2c063870f0ec6 0x3441d080d30902)) (q (w 0x99c2ef489586fa 0x4f4132826303fe 0x2d44c687c90c32 0x31c3878027004a) (w 0x22543bb80d10f16 0x12041be80ff01a6 0x144230cc7ed0bbf 0x263401380250a52))))) (q (q (q (q (w 0x2cdc2d287788f93 0xdf407f80b50fde 0x16963c683a10eca 0x5060a48141127d) (w 0x12c42d28a491185 0x227c17787c90fd6 0x25ec30c898d070e 0x9c06885df1316)) (q (w 0x16961be80d31182 0x14f22efc3630755 0x17fc0e446198d22 0x1f26103824e8ecb) (w 0x12fc2608a970fed 0x262c43989d2912b 0x12043ee48738612 0xc2426f48c18fda))) (q (q (w 0x23042cb88c292f7 0xdf42d288f09183 0x12143f345a59182 0xc8c20548c18f6a) (w 0x42c37748c38656 0x24ec58a837c91e3 0x12143dd4b2d8b4a 0x103c18388269673)) (q (w 0x15441f7857505da 0x25fc12881ff0a9a 0x253404088c1129e 0x24ec4cb844b0142) (w 0xdf459680ff0b4a 0x15344518580929f 0x134c18382ed07de 0x1a844a7842f104e)))) (q (q (q (w 0x141c34286810c26 0x230459184a90962 0xcbc4cb844b0142 0xe843af81850522) (w 0x3fc227834d135a 0x169449d837d165a 0x1ba424286ee8d03 0x253e58789508d0b)) (q (w 0x2cb407f893b060e 0x2304217840706fa 0x51c2db4b3b8b4a 0x101c1778b3b12fa) (w 0x23041d0875f085e 0x25344a582070102 0x16941be8b2d0142 0x23044a7893a8b6f))) (q (q (w 0x2cee1838614929f 0x141c255897d129e 0x25fc128860f0d06 0x252c25a82070b6e) (w 0xe843af81850d02 0x265c050894d0102 0x113c1a689ad065e 0x24ec1be8b2d01fe)) (q (w 0x22344bb45b78b4a 0x24ec22780290b6e 0x2844a680ff0102 0xdf4596809d0d0a) (w 0x51c34b45b78b4a 0x1a0430a897c8d03 0x67c340c9ad096a 0x7fc10c8235055a))))))) (q (q (q (q (q (q (w 0x3fc04083a10ebe 0xeb41be80a1129a 0xf2c4a58b2d080a 0x8662d2893b0b6e) (w 0x4ea11ac2b30b79 0x254446f82c309ee 0x8d4129813d09ba 0x1376460893b12fe)) (q (w 0x25f227bc58f0ac9 0x25fc26e823512aa 0x160211ac3a10ebe 0xb2c098823b09f2) (w 0xb8c11a859b0c2a 0x3b427b858d08fe 0xa40c984b5089a 0x86415882ab033e))) (q (q (w 0x253407f80810742 0x1014200837d0142 0x16dc1e583c5165a 0x1a0210cc5a51276) (w 0xe843af844d069a 0x10141d680ff0102 0x252c10c8977040e 0x253449d85b70796)) (q (w 0x16941be8b2d0142 0x25f425589ac846b 0x25442c486150a16 0x182c348853f0952) (w 0x2041d0897f04a2 0x25dc1038405075a 0x25341e5894b0432 0x110c1be8b2d0142)))) (q (q (q (w 0x169449d85b7046a 0x8642ca89508433 0x2ce43f642198b4a 0xe860de8526846b) (w 0x102a221c59712a1 0x110c11a44dd860e 0x8661be821900aa 0x113211ac34912dd)) (q (w 0xdf650c83cf07ca 0x1fb21e7c3e5079d 0x110e10c87cb0906 0x1fca27bc1470fd1) (w 0x159622185970906 0x15942d2c5970fa1 0x2c3a10cc4430432 0x136a221c2ed0792))) (q (q (w 0x4f44ce456589da 0x14341b085128b6f 0xec02186be8b7b 0x1cb401b86c68d03) (w 0xbd41bb46818d02 0x1a5e2fd81ce8d0b 0x236a3afc04310a5 0x13dc3bc488d828e)) (q (w 0x1cb405b870a89ef 0x2dc38d48c18f0e 0x1c4246dc7950e7a 0x146c286493b816e) (w 0x14341d082ac9297 0xca42c043a18b7a 0x25d42c9494d864e 0x61c2d785f6929f))))) (q (q (q (q (w 0x254600f81d8830f 0xab24aac0d10559 0x167c39e497592a2 0x11141f283d092ef) (w 0x25f639b813a888b 0x226a4bfc1ef12a1 0xc2a44dc54b0d4e 0x12bc270499d94c2)) (q (w 0x2cb625784da935b 0x75259cc23b0551 0xf3259ec17502de 0x221c3cd4b3f87ca) (w 0x6344b882ac9683 0x2ce61198b389687 0x2d160ba816f03a5 0x1c825a3c3930f75))) (q (q (w 0x3443c64b4988ae 0x1c7c21186dc9697 0x1f8421186ec969b 0x2d4646184fa969f) (w 0x1c2245bc0bb116d 0xdd25a9c78d08ae 0xcd41b94b558c8a 0x2d5e068889686e7)) (q (w 0x40a5acc0f1023d 0x1f8a5adc0a10042 0x19944094b499692 0x2d7625c85550eb6) (w 0x1df232ac6551581 0x8c4c4477d8956 0x2d860cd851296bf 0x10225b1cb490fe5)))) (q (q (q (w 0x6e44a84b658146 0x425b3c2a90562 0x4b2002c31d000a 0x18c0d380050b7e) (w 0x840ed400580c2 0x460ba816f167a 0x191a030c2c915d9 0x1ab2031c48b066a)) (q (w 0x10fa0d3c4950432 0x33c225431d866a 0x191e0c285048b7f 0x2bb619583211081) (w 0x2c5a5b4c155042d 0x2dae1a58a47095e 0xa6c38082b301e1 0x1ac44f688b90176))) (q (q (w 0x67c012801b0e52 0xfc41a5851302fe 0x1a8c1e483e90e62 0xfc625786a703fe) (w 0x25f42788b6909b5 0x144c4fc81b7033e 0x2a0a5b6c4af148e 0xd2c5b64b6f89fa)) (q (w 0xfc42a485630abe 0xc145b582ed0d4e 0xfc625787370612 0xf325b5c17904c5) (w 0x160c5094b71869a 0xb941838b710a92 0x12bc014850d0e6e 0xc2c52487428b07)))))) (q (q (q (q (q (w 0xa42de858305da 0x160e1f884af0e6e 0x29242a4856316d9 0x12bc17386a7078e) (w 0x2dc644d826096db 0x4c427e8a830422 0x5545b584da96e7 0x159c4be854b042e)) (q (w 0x1474509840516e6 0xc2c5b682ed0a32 0xfc439b819d033e 0x160c2898a47036e) (w 0x145c39e4b6b895e 0x1a040ef806a96db 0x1cca5b9c1cf0392 0x17ec5b94b758b3e))) (q (q (w 0x257c0ce801b0e4a 0xc7c2c1851302fe 0xc1c1f8848f064a 0x12bc5b58a61027a) (w 0xfc61318216863f 0xc7c247c59b0e79 0x146427782ec863f 0x13f417189f889df)) (q (w 0x1a9c2ae856109de 0x18544be82110a96 0xa40ce8197148e 0x12bc27081730e6e) (w 0x143218fc31f1082 0x1d0c257831f16da 0x160e1a38382863f 0x1ad22fdc26d0d71)))) (q (q (q (w 0x13f2392c4ab10d2 0x106437747378652 0x105c3f84869882a 0x1baa434c8690dfa) (w 0x7624bec7c50846 0x13e619484f90a62 0x25f6434897d0f9d 0x27d25b5c3351035)) (q (w 0x7525b6c4070646 0x86c12f4b738042 0x2de604f872e96ef 0x1cfa5b9cb7303b5) (w 0x1a5429f4b7b863e 0x76234ac3b71582 0x2df64c680250a66 0x11825bfc0531249))) (q (q (w 0x1304507442d885a 0x283e2468a1088c3 0xee2508c4891581 0x124c51143b98916) (w 0x123624688889447 0xeea444c48b14e1 0x124455243bb8922 0x2a96243884e94e3)) (q (w 0x284a277c4c309dd 0xb641e04a139246 0x2a2e2458a8a8783 0x5020c3c123030d) (w 0x12e433241418242 0x2b062a98b5c8ccb 0x2b0a16ec48105b9 0x122c3204ac38912))))) (q (q (q (q (w 0x1ee05d807a8c83 0x112292c1b70a49 0x152a5aec5a90b86 0x112a2b3c6a70ace) (w 0xc2c4204b8188a2 0x2e1625584cc9707 0x2e1e3e083930db5 0x2e2635e83930e15)) (q (w 0x1f045c5c2f51025 0x2e3e186840a971b 0x21ea5c8c081139d 0x944a84b938052) (w 0x136c53084fc972b 0x110c46f869c972f 0x1a762a384b28887 0x149a5ccc2f3075d))) (q (q (w 0x4ea5cdc50d0b7a 0x26742704b9d900e 0x2e7e1a5887a933b 0x2e863e98a110f89) (w 0xcd428347ef8fde 0x2e9604f82609747 0x226a5bccb790dbd 0xedc29c4ba7842a)) (q (w 0x2ea625f813a8a73 0x17d25d5c20f0275 0x179430f45f5834a 0xfa41f382448c3f) (w 0x2eb601382ac848b 0x11325d7c3cb0a91 0x263415840cf819e 0x2ece1a68a189763)))) (q (q (q (w 0xa9a5dac1f503b1 0x263a5dbc2c1041e 0x263e204840d0642 0x243a5dcc4191421) (w 0x32c5db4bbb803e 0x2ef610782ca976f 0x6ee5cd81bb0a19 0x97a5dfc48f0e81)) (q (w 0xeb45c04bc182ae 0x8401483829703 0x2f1635b8a109787 0xc7e39f831f0e75) (w 0x2ea25e3c20704a1 0xaaa5e4cb39167a 0x28144ec4bcb8586 0x213c3248378940b))) (q (q (w 0x940148988979b 0xb3631382cc979f 0x4ea313c6f30275 0x2dc3874bd18ff6) (w 0x2f5607c848d17a7 0x2f5e3d883350fa5 0x1baa5e9c0c117a5 0x1dfa5ecc0990112)) (q (w 0x1b925edc771030a 0x2b6e10c878d15b6 0x2f7605d80c10e01 0x1dd25efc0b90e11) (w 0x1dd65ec86e30116 0x2f660e588830919 0xdd23f3c7e70275 0x2f622fec1cb0bfa))))))))) (q (q (q (q (q (q (q (q (w 0x1d942c94bd9806e 0x1e0c0a388108ecb 0x2f8e01b848c97c3 0x112a5ecc18517b1) (w 0x2f961e58997131e 0xcae191832b104d 0x209c269834916d9 0xcac1768aa70d46)) (q (w 0xf2c22589971312 0x2a9e0f282d08657 0x2db617a804306f1 0xac25f3c09904a5) (w 0x35c0cf85130d3a 0x154449e469d9432 0x19d42b98899099a 0x276249ec6a10b6a))) (q (q (w 0xb3a2bdcba70af6 0x14ac0dd4ba784da 0xa0405141bb8a1a 0x10c45442818512) (w 0x14ae02180fa8513 0x1fba18dc31b09d1 0xdc41d47ef8cae 0x9bc35c4be983ca)) (q (w 0x2fae10a854c8d73 0x10fa026c04d1769 0x6f44ba461b8c36 0x66c2868b9b0376) (w 0x2fbe1a6851297db 0x8542b3819f137d 0x107c4f04bf193b2 0x2fce0ab8b7293c3)))) (q (q (q (w 0x2d9a5fac00d0299 0x5dc5b94b678332 0x2fde4558157172e 0x2aaa5fcc0310709) (w 0x6740ec4bfb8096 0x2ffe22b88f497fb 0x1412600c0491249 0x15c0ec45058d06)) (q (w 0x1a72602c19d1807 0x16943e5469d869a 0x12c1a48382980f 0x302e24388d69813) (w 0x303628c83410a21 0x303e2a786a70799 0x74a608c3930d91 0x2542d14c13827a))) (q (q (w 0x75e0bf81d6982b 0x2b1a1e0c3c10879 0xf642ac4c1788ae 0x306610386168ab3) (w 0x177e41585df0705 0x1334268831509d5 0x307605e85a29837 0x24460a4c1f8b56)) (q (w 0x126620f8498982b 0x14fa4a7c185129d 0x14ea2acc53b0ab2 0x19c409684ad0aaa) (w 0x19c601e85ae895b 0x25ba610c7750e5d 0x308e289895f004a 0x10962f3865b0849))))) (q (q (q (q (w 0x27fa32dc4ab0a7d 0x84452749ff82f2 0x155a612c4af149f 0x155e2b9857707ba) (w 0x306a345c68b0a29 0x10c2464c1b8cf6 0x30a61378706984f 0x258a106c66d0419)) (q (w 0x664536466d83ca 0x16a42e680c492c7 0x30ae2d78ae4818b 0x71c616c1db142d) (w 0x30be0ef8031027a 0x83609280750419 0x1882618c1e905a5 0xafa46ac09911aa))) (q (q (w 0x15c4b942bf8c3e 0x30ce00d80f08c3f 0x16aa61ac037115d 0xfc0624c3784d2) (w 0x104c1c789ce818b 0x79461a42f185e2 0x30d601b86bc939f 0x2ace4128b871565)) (q (w 0x26da5a3cb470da9 0x39c15549b78172 0x1aba61dc0ed1873 0x1eba61ec8550c46) (w 0x17543714c3f8726 0x23c36f45d59292 0x252a620c3f30eea 0xb0c3f34c43832a)))) (q (q (q (w 0xf43174c45858e 0x2c1c1de83d506a6 0xc5c2f0843d087e 0x23d42c986ad1212) (w 0xef605c84570d62 0x1d4c1de47cd8f9a 0x205c38c87f90f46 0x1e8e22b89b68ea7)) (q (w 0x214432b843707f5 0x200a21bc84f0d5a 0xec2fc47f99246 0x9bc360481783ca) (w 0xb3c0f289b78db2 0x9bc46b4c4785a2 0x1c6c05c87dc9893 0x116c22c86389897))) (q (q (w 0x1c9c6248740989b 0x20458882629893 0x2c4601b88530b26 0x15c25bbc15516ed) (w 0x4b22b8c4bd0972 0x18cc13b827b056e 0xe5c35788d9189f 0x313455f82ce98a3)) (q (w 0x2154356838f0c46 0x99c1314abf90ba 0xa5c0e54c4d827a 0x73462682d2852f) (w 0x1f0c04c8776989b 0x24241a9843e98a7 0xd4e22a86b111ea 0x1d2c3e187cd0e19)))))) (q (q (q (q (q (w 0x2f2a386c79d0f8e 0x4ea3a5c13b1756 0xacc0df42398472 0x1f360f28bd88f87) (w 0x2f2e3fe87a51855 0x30ae13f82111749 0x19c4570809310a1 0x5bc26d4c55807a)) (q (w 0x16a42e680c298af 0x2044f840c380ee 0x316625484d08b9b 0x134224cc38f0931) (w 0x30a438f4c5b85ea 0x1dcc13787be9853 0x317e137882498bb 0x1452630c10b1305))) (q (q (w 0xe3c42e4c638d12 0x1e944314c658826 0x56a431c7550ffa 0xec4317415b82e2) (w 0xfdc199838f0292 0x2db434283bb0e4a 0x1ad445982f5082a 0x18e20a4c6b3119e)) (q (w 0xf407a85b106a6 0xfec5cc83fc8667 0x18e4272822a8763 0x31542d884530d36) (w 0xf41d880930d5a 0x233c42a869f082a 0x1154356422b8d66 0x282a115c4150456)))) (q (q (q (w 0x115c1dc43b1830a 0x1a6e0d9813a8d0b 0x2062505c1471709 0x2e5a5b6c799030a) (w 0x2e1c42e4b9982b2 0x1e540c2881498ab 0x1e6c246874298cf 0x5f609e817c98d3)) (q (w 0x31ae3e584370fb9 0x10de20b808b086d 0x1eea636c7ff0275 0xbd44064c6f8ebe) (w 0x1ba421187be98e3 0x1e5461387dc98e7 0x31de3eb813a98eb 0x291a63cc4230f31))) (q (q (w 0x1b0a63dcad7036e 0x108c4124c7d806e 0x31e43724c7f8dfe 0x32065c3849e98f3) (w 0x320e37f84170fa1 0x126a642cc7f1901 0x2e7a643c495106a 0x12bc5f84c8992be)) (q (w 0x3dc02188c097e3 0x31a43f14c8b81f6 0x1e6c06087e298d3 0x31e44e88b4c991b) (w 0x324655b840a991f 0xdc36580c10d85 0x1122649c0fb01ee 0x22546484c95819a))))) (q (q (q (q (w 0x61440d4c918612 0xd2c19b4c978f36 0x1cdc5508a74866f 0x225454b8ab710de) (w 0x324239bc4c70612 0x4c45bb486f898e 0x2a863af87c094eb 0x2d525bbc4c109b1)) (q (w 0x102a5aac6670726 0x67c2894c918612 0x326e18488749933 0x1e2a5a9cb530f15) (w 0x1d9264ec7090172 0x20dc38741418282 0xef43ee4c9f93a2 0x1d543fe881d0e36))) (q (q (w 0x5dc26d4ca18f4a 0x22840e54ca382aa 0x32961f480b29143 0x329e1a480550705) (w 0x32a637c84170f95 0x21ca655c0551555 0x2b6c3cc4cad80aa 0x34c4918be495b7)) (q (w 0x199c6424caf8796 0x1b6401d87be9963 0xcae260832a9967 0xdca620c2471881) (w 0x120460b43738916 0x32d624389d0982f 0x2812144c4930511 0x12144f04a05841e)))) (q (q (q (w 0x17d609185f493c3 0x1a2a248c49111a5 0x121c306468b8976 0x183624087a2890f) (w 0x1952249c4930ebd 0x122c5e646558902 0x120e2418ab28ebf 0xef2002c1230009)) (q (w 0x15c5be43bd8902 0x121624284988903 0x1a5218ec48b0639 0xe4c1ba44898912) (w 0x1266011837c8917 0xb543d38ac30f39 0x6de0db813a85ab 0x1c8234ac1ff054d))) (q (q (w 0x6f45cd479d8176 0x1e8e0a888f8837b 0x1e323d3c157172d 0x1be23c4c789082a) (w 0x2e3439248d38832 0x208c3e8881b1026 0x2ace02b8b9e91f3 0x1fcc5bec4150fa1)) (q (w 0x28a61778a289737 0x1cda5e6cb4d0e21 0x1cde54b8b2f02e6 0xbb214ec0b70539) (w 0x103c51b4a5794ae 0x98453b8b20946f 0x1a4434088530102 0x1a8c5094a778d62))))))) (q (q (q (q (q (q (w 0x53a65bc3cb138e 0x178c30185ef0002 0x12ec3234001824a 0x88c0b18001096e) (w 0xec414f81cf0356 0x19fc45f81851122 0x3042ec85dd1172 0x12ee0c289ec8003)) (q (w 0x1fb22eec8930e75 0x178e40f87cb082a 0x1f82301c7890f31 0x16dc268478988ae) (w 0x102c1d682ef0a7e 0x2ec18e45b78812 0x32e625585b69127 0x2d7a65dc15116e5))) (q (q (w 0x2d7e5e781d912a2 0x11325fec04917f9 0x32fe1a48cbd81a6 0x27742588a050acd) (w 0x21ac4d34cc1842a 0x2794226486b842a 0x33161f7854c9987 0x301a663c09f1971)) (q (w 0x20404f8cc987fa 0x33360668a9a9997 0x1682667c10b168d 0x163c2264cd1892a) (w 0x12c401489d9181e 0x163e4ee82ab0562 0x334e15682c70e95 0x4ec0a88b4514fd)))) (q (q (q (w 0xac416182c7003e 0x2d1610a819910fe 0x330a2c7c2150b1d 0xe8c1c04cc38052) (w 0x113c226840511be 0x40a66ac04b0692 0x3bc0594cd7808e 0xd2445e844d0862)) (q (w 0x334c0c9874a81df 0x1bb41de86fa8e97 0x1b8437386df0dba 0xef440746e78de2) (w 0x1fd439c87170fb2 0x47a1dec7510f42 0x40c023802115de 0xc0c45e82ec95df))) (q (q (w 0x1b245e286ca99a7 0x1a343b246c98dae 0xacc346c2ad02fe 0x1c343974bc591b2) (w 0x1ade35b8bb88e1b 0xdf40148a2b0559 0x163c40e86b70fba 0x256235bc27d0f96)) (q (w 0x214440e867f0872 0x5fc10a86b10d5a 0x29bc15682ab102a 0x1f74306871b0592) (w 0x8c406f82be9457 0x15d40578a150936 0x1a842e586230cce 0x20ec2ed85d703c2))))) (q (q (q (q (w 0x33543dd804301f6 0x1cf45f486d51456 0x285c04086b70142 0x20343fe87550522) (w 0x9f43ff874b02c2 0x114c272863881bf 0x1ab442b85b108aa 0x1f745158083010e)) (q (w 0x9f43fe87a50eaa 0xab41598c0a8107 0x2bbc39e80831986 0x20d437c827d01be) (w 0x20e4068cd1092a 0x31ac1be834918dd 0x26c2f1858f0e7a 0x285c24a8081013e))) (q (q (w 0x285c6308bc4810f 0x33443ff874b0506 0x1a34088898081bf 0x1d2c1418ca10592) (w 0x10c0a442318ffe 0xd341a488150f76 0x1e943aa87cb06fa 0x2afa0a4c81d0ffa)) (q (w 0x1eec021890503c2 0x184159871b01de 0x1e943aa8cc3055a 0x56c09e81610ffa) (w 0x2034435814904c6 0x1ffc3a58283142e 0xb24537881480c3 0xf14177891f0e4a)))) (q (q (q (w 0x103c204840b0166 0x4f40ad8061134a 0x1cf4118814904c6 0x21c435881d01be) (w 0x285c3a580830506 0x18640687ff19a2 0x183441a809f0bc5 0x1f74650886b0102)) (q (w 0x32c06b873d0e36 0x18450b849501a2 0x1ce44f387d880c3 0x44436840838f22) (w 0x10542048c06810f 0x260462840df881e 0x220422981070daa 0x1d5442e86ad06b2))) (q (q (w 0x215431187fd0f4a 0xd6c38d40ef8fba 0x125441a8c61020a 0x2041fd8c068293) (w 0x8c1d68103112e 0x3bc228844d0896 0x1e5450b81490d5a 0x5020a4c84f0cae)) (q (w 0x88c03882b71796 0x205463383b1053e 0x16ec3fe87a50eaa 0x5063ca80c10b26) (w 0x23d441a81111101 0x5045fd83891096 0x2f8c3dd803d0daa 0x1f7463a89e7144e)))))) (q (q (q (q (q (w 0x199c3ca8a17092a 0x56e42785b910aa 0x10c0e784c906f1 0x205463387bb0a0e) (w 0x8c6197834d0692 0xae41ad81c513dd 0x236c264c71b01f2 0x56c118844d08de)) (q (w 0x17fc33f81490e7a 0x164c35885b90c92 0x33443ca8a17109e 0x2b920a4c80d00c2) (w 0x38431982cf0452 0x106c20f82b906b6 0x31c077871b1102 0x188c3fe87a50eaa))) (q (q (w 0x1f741a988550b9e 0xf1c06f40ef816a 0xe8c259884b05da 0x2e7c41c85130712) (w 0x1eec36a814117f6 0x31d45f18081007a 0x3bc39e885101f2 0x1e543ff8a170fba)) (q (w 0x9400f8027016a 0x213c2dc88550cce 0x132439e40ef901a 0x16e407780d3019a) (w 0x2d43ca8a17109e 0x37a030c0610292 0x220460b86ad075a 0x42c37c40ef8e36)))) (q (q (q (w 0x27c64786de8283 0x20dc5a741498102 0x20404f86df18f2 0x1bec25589cc82b7) (w 0xd341d683cb0dee 0x2144226844b065e 0x52436f8c7908de 0x213c2dc8081013e)) (q (w 0x8c635886910cfe 0x2de21d1c19d17dd 0x2192264c08110a2 0x11bc22545cb84fa) (w 0xe2457f87ba8c1b 0xff442e82ef05ea 0x195c04087cb0bc6 0x14c4278103112e))) (q (q (w 0x1a36030880d092a 0x1ade24a85e30d59 0x2ffc2e7805f01c5 0x1b5415c885506b6) (w 0xae452c86f90216 0x1e5438d87dd1102 0x2d406880c701a6 0xc453d405f8d1a)) (q (w 0x99c0ef81d304c6 0xacc0a88c0b11b2 0x38e0cc82ad0e96 0x332c1f085cb0df1) (w 0x21741ac837108ba 0x195c3fe87a50d5a 0x215433389e1109e 0x108c11885e28b97))))) (q (q (q (q (w 0x11341a487bb0b96 0x20dc46d87dd08de 0x20407b89d101f6 0x213c2dc873d092a) (w 0x198407742318f2a 0x3be3ee8795109e 0x170c63283970089 0x24c2d885a90c72)) (q (w 0xadc33245a9800e 0x9f450a8ae310ae 0xb4a2e1c8550c46 0x1741cb88d9189e) (w 0x1b522e5c8550c46 0x170c37c85cb0222 0x1d54356885d08a6 0x132a346c7fd0f4a))) (q (q (w 0xad40c486650a02 0xbbc30b82a1056e 0x16c4205844100e2 0x18cc31c83ad0bee) (w 0x106c20f85e301be 0x3bc280c68d081e 0x3045138353000e 0x70424a87dd13ce)) (q (w 0x16e43fe87a50eaa 0x164c2dd884f0cc2 0x38c3ca86b30cea 0x1c42d140ef8ffe) (w 0x3e430b8605000e 0x236c15c8cb508b2 0x1ff43d287550e36 0x1e5442785b90e7a)))) (q (q (q (w 0x20e608886f88d1b 0x11741f0886504fa 0x2d1c4f0868d01b6 0xd6422683490f76) (w 0x1e94356885d08a2 0x10d442a86670ffa 0x12ac1d188148d1b 0x2f94259881d0b6e)) (q (w 0x3bc346840f0bc6 0x1a4433a80e30462 0x1ffc24a86b10d66 0x184668873d101a) (w 0x103c65c40ef80be 0x205434886750102 0x1ac435988510d5a 0x12cc40e86b70a26))) (q (q (w 0x32c06b8b451102 0x20343ff806119a2 0x9c05a805f0e7a 0x1402118c0ef004a) (w 0x19d40408a27000e 0xd4c2dc86610b76 0x213c2c986b310a2 0x1e943aa81c1092a)) (q (w 0x1f7406c87950ffa 0x24fa06cc0b50e7a 0x9dc13d80710346 0xd6c605861713de) (w 0x364066871b0572 0x21442dc80f9000e 0x1841188795109e 0x20343fe87a50eaa)))))))) (q (q (q (q (q (q (q (w 0x3bc05a805f0e7a 0x4b400385ae80bf 0x36611b80f080c3 0x19843568a370879) (w 0x17c40f40ef909e 0x8c62c78cc080bf 0x1406428808101dd 0x302c30b808110d9)) (q (w 0xbbc664458f90a2 0xea433383850ca6 0x26c4be811f0936 0x125402a81030102) (w 0x1eb40858c108d1b 0x23d4356841512fa 0x2d22346c4950d1a 0x1a3634686b78b2e))) (q (q (w 0x195424487050d29 0x1db43b487610956 0x2b0c37544898ece 0xe1413e82ef0df6) (w 0x18ac46783890d5e 0x164c359885d0d92 0x414040897d0912 0x15443d81030052)) (q (w 0x3202244c107092a 0x195642a86670b2e 0x122408180291241 0x8c4346805510f6) (w 0x25f4083865500be 0x125402f868d020a 0x245417a87bc8913 0x194c1fd83fd1422)))) (q (q (q (w 0x32140408667180e 0x257c64489650206 0x41c2598489033e 0x8c4346810512fa) (w 0x31da244c49500be 0x2dfc4b98bb703de 0x1d8a34ac19900a6 0x1b2c13e8695187a)) (q (w 0x41c08284890dda 0x1d0a244c05f0d1a 0x17c244868d8b2e 0xb941f18b8e8913) (w 0x21ac34acb2107a2 0x225c59480a100aa 0x1bae346805e8d93 0x2ef2244c4890d92))) (q (q (w 0x259415882ad1296 0x1c5407146c9833e 0x14fa382c4571692 0x16c438ac125024e) (w 0x25c04982f30c72 0xbce1db8a111586 0xbcc3b0c5971045 0x1a842b886930cae)) (q (w 0x126c22a84530d66 0x18ba3b3c84f0cd6 0x2b0c04b80930622 0x1d9c3a8880f1422) (w 0x1a842b8885d0cae 0x126c22a84530d66 0xb542d2884f0cd6 0x301a2d2c84f0cae))))) (q (q (q (q (w 0x38a2d2c5a5082a 0x38a3b3c8231006 0x17a3b4c8130fee 0x8c624482310b4a) (w 0x17c2d2c5970fc5 0x1f8a118c2310edb 0x25943f147ad81c6 0x331c38e47bd833e)) (q (w 0x103c21180b90dce 0x1a4c35b86ad0a02 0x1acc1de87530cea 0x1c621dec0f3142e) (w 0x1b7438b871d198e 0x140420784230172 0x19d434987050d5a 0xef425986c90d66))) (q (q (w 0x8c4244805f0d92 0x270415646b78966 0xcbc39285070386 0x19fc1c2838305de) (w 0x2c420e1c4ab0d62 0x1b260f28c3d04ce 0x2f0c36d804b0385 0x18b40c08c628dcf)) (q (w 0xcd44f085030a0e 0x165c3d586e70f82 0x19fc427866b0956 0x165c40d46e78d62) (w 0x1d4e2cb88128e0b 0x1b2438287610dce 0x15c422984550712 0x1acc35086ad10ba)))) (q (q (q (w 0x2f0c0e146e7942e 0xc463983a90387 0x27c42984930d76 0x19d425585b70102) (w 0x1b2420786b30d26 0x1c162cb84231036 0x1b5e36b81110df5 0x1b5c38280870de9)) (q (w 0x285c37384230d92 0x8c4244805f092a 0x1245da40878d6e 0xbbc3928bd08dcf) (w 0x7741c281ef027a 0x195402b89270c3e 0x21741c487670ed2 0x1bee0cc86e7176e))) (q (q (w 0x5443b0c1ef0275 0x1bcc01881dd03b2 0x1bce040809f10a6 0xc34493861f0ec1) (w 0x102c1e882e505d6 0x103c21186f30812 0x8c4244805f0df6 0x1adc0438199176e)) (q (w 0x1ac00986fe810f 0x21543118655142a 0x31fc009806a8cab 0x1b5c133856d14ee) (w 0x195421186c91816 0xd2c00e8a6f0566 0x252c09d85290a26 0x1adc5db850d0986)))))) (q (q (q (q (q (w 0x8c40dd81d9142e 0x12cc4af819f12ca 0x1224079805f010e 0x4c2cb8cc08027) (w 0x2ad4590401380be 0x1ebc24980810b6e 0x70a043c7d90fbe 0x217404383890096)) (q (w 0x17c3ed87050956 0x1acc34986750fbe 0x4c3ec86c90d96 0x17c3de84890462) (w 0x762043c0130966 0x1eb20ddc95f0376 0x122404387630fae 0x27c37640878026))) (q (q (w 0x38c605886b04fa 0x85466082ab0566 0x8c400987d7010e 0x6ac16740138912) (w 0x208c3d58ac105a6 0x215c432862308aa 0x1e6a043c8550d5a 0xbcc39640e38b2e)) (q (w 0x10e44f741c39112 0x191c283868b0362 0x204c13b827b0956 0x208c043881b0eb6) (w 0x1ac433f879b192e 0x20a043c6ad08aa 0x56a0d8c0810142 0x10e659b82318142)))) (q (q (q (w 0x1d5c17d8311075d 0x203c50883fd07f6 0x20459b42fb9422 0x11542b882fb075f) (w 0x1ab442e86570d42 0x301c20a884f0d66 0x2844f387428913 0x165c59b879b0102)) (q (w 0x1226009848900be 0x1c940e182ef1219 0x12322dbc73b0e7e 0x1e5c3ab86478b52) (w 0x213c32b85b905e6 0x115422986b30d26 0x2f0c0ee42f38d5a 0x16dc0e1813d00ae))) (q (q (w 0x195c0e082f30e7e 0x114c3598693109e 0x70e1c486ad08aa 0x1ce43a886470f21) (w 0xbec04088fb0386 0x114c22a82d50ae2 0x21742dc86570d42 0x70442786b30d5a)) (q (w 0x41437b41c3882a 0x70c60342d58e76 0x1cac2e186de8387 0x38a179c7290e46) (w 0x27c0d882f313ce 0x1ab422a84530102 0x1c7439287168363 0x86c11b80f10e32))))) (q (q (q (q (w 0xb4c159826704c2 0x7417781df11b2 0x4f41c1838503b2 0x1a5454280571786) (w 0x114422b83890362 0x70c59486ad10ba 0x19920d8c8550c46 0xe2410f88f508aa)) (q (w 0x7640c78bc30276 0x302c16981df0356 0x49c16d891b0ade 0x1acc33a84d1099e) (w 0x15c20d88550c46 0x87e13d8c308437 0xad42e085b3008a 0x1c3028639056e))) (q (q (w 0x30424683530b1e 0x1fd43c887390106 0xbac10d87510f42 0xbbc1b5813d02a2) (w 0x102c34a8a8507a2 0x106c20f815b0812 0x188c0d8840f0846 0x70442788550b72)) (q (w 0x17c00981c31652 0x2acc62a40458912 0x172a041cc07082a 0x1b6c634845308aa) (w 0x20243cd875b0f56 0x213c356885d0b72 0xe0c578850e82b7 0x6c60ce834b00ae)))) (q (q (q (w 0x1a5404f8c7f02b5 0x1b9c0418b290362 0x1224022819d12ca 0x116009805f0966) (w 0x48c09289ed0e8d 0x1d0c1158c688107 0x170c37f81050363 0x1e6c3ad87ab16c6)) (q (w 0x11542298415092a 0x15c42dc85370b2e 0x213c35686b30d42 0x1d4c50b8c07082a) (w 0x206c1d887428387 0x8ae071805e8437 0x4144d281ff0435 0x2d8c2e186ff013e))) (q (q (w 0x114c24a875b0f56 0x1ab4115859708aa 0x285c2c985bb00be 0x41410d42378026) (w 0x253c48b82db98fe 0xbcc16a871885e7 0x164c2dd80ef0182 0xb564278661182e)) (q (w 0x125416a82db16c5 0x38c2cb85930b76 0x37c4d283ad03fe 0x1140e184230462) (w 0x285c42785b900be 0x8dc3a942d58026 0x17c02281c305aa 0x1c419941c38026))))))) (q (q (q (q (q (q (w 0x86c3a18c6913ce 0x16e4404875b0f56 0x86e2c985bb109e 0x1d0c63485a913cd) (w 0x2d8c2e186ff020a 0x21742dc845308aa 0x1d6c3d5884f0d5a 0x125420a88131012)) (q (w 0xb5608886fe846f 0x114c22a8b630b86 0x1d6c3d586ad02b6 0x155a16dc4951026) (w 0x1a6433285b304f6 0xb8431c82b7056a 0x30435083530b1e 0x1d6c3d587430d66))) (q (q (w 0x106c20f88131012 0x8dc6038b2905b6 0x165c0e0853701c6 0x114009805f0386) (w 0x8de61387c08387 0x16e40ad874317f6 0xb6e42e8389109e 0x2d8c2e186ff020a)) (q (w 0x1254356845308aa 0x8da170c7ab0eb6 0x4142a387431412 0x227c60b8721134a) (w 0x37c20583ad078e 0x108c5cd8c7f0462 0x16e433082e1081e 0x1254409880b109e)))) (q (q (q (w 0x70c1158a1700be 0x17c2cb8013008a 0x2b7429685108027 0x8de0ce834b180a) (w 0x6ea170c1f31975 0x30ac63f41bb833a 0x315420a8c0705e7 0x2ea411b819d0dce)) (q (w 0xb840c885970376 0x17c02281c30026 0x1162cb805e8027 0x6460f9815103a9) (w 0x1b2a009c0130ed9 0xa41be41c38222 0xfec3e842fb9526 0x208c32d881a8667))) (q (q (w 0xa415881ff1026 0x1a4c225844d075a 0x4c35686b308a2 0x31fa244c0130d3a) (w 0x204c411881b198e 0x19d43498b7d099f 0x1a74244840f0d66 0x122602f85970026)) (q (w 0x213c32b83af0665 0x2a843a14333875a 0xccc44b8b370102 0x285c00980230692) (w 0x1144225844d0912 0x2972199c0130d5a 0x15ac41643af93ca 0x12ac04f8a890816))))) (q (q (q (q (w 0x204c411881b0dfe 0x19d4207844f075a 0x256440d450f8d66 0xcbc4098823192e) (w 0x108c358867f0a1e 0x113a287c415180e 0x4445c3452d869a 0x11fc4b788f50dfe)) (q (w 0x11344af84c308a2 0x294421184950a16 0x143c29683c5069a 0x12cc1998415180e) (w 0x17c0098489142e 0xb3c13d868a8667 0x140c2aa82930306 0xcbc544853f0a0e))) (q (q (w 0xd64225844d075a 0x188c349867f08a2 0x1ac4356885d0956 0x1e6c40d88550d66) (w 0xebc409875b1046 0x133a13dc0130912 0xe8c35986750d26 0x9ec2078415180e)) (q (w 0x165c00984b30666 0x2e2c603427b80be 0xfdc1a48b8c8667 0x301c20a884f0cae) (w 0x112c22683ad0796 0x284a1d1c01304f6 0x2840a484b108d2 0x301c1e584090a5a)))) (q (q (q (w 0x103c20a84230b72 0x9ec66086ad109e 0x165c1d184510026 0x255c1bf401380be) (w 0x1c3426484088293 0x1ab420784150846 0x3440658b49142e 0xef43f1427b816a)) (q (w 0x32c13d83d30dd6 0x9ee009805f01a2 0x108c06f8231180d 0x21c3f140df882a) (w 0x108c21c8c06810f 0x213c2dc8087082a 0x1baa043c27b142e 0x2d2424d866b154a))) (q (q (w 0x9ee00980d10196 0x2df4204809f18fd 0x1f8a13dc27b081e 0x32c3758b490a02) (w 0x2d413d83d301a2 0x21ec47c427b8026 0x7c0ee813d004e 0xe8e0098025010e)) (q (w 0x178407b815b0e61 0x28404f8c850cde 0xe8c24086950102 0x21c373827b016a) (w 0xe8e02f8013004a 0x8c404f85d71961 0x108c60384810d2a 0x9437383a3082a)))))) (q (q (q (q (q (w 0x9ec02f80870026 0x245c64b89ee810f 0xe244c6427b8f36 0x1b9c1d1c85d18aa) (w 0x94066827b142e 0x1b9c08d43af816a 0x2d413d83bd942e 0x34c0668025092a)) (q (w 0x4c02f808701ae 0x12cc4ad8012810f 0x30fc3654087810e 0x9c00f887a8873) (w 0x17c2cb80868913 0x26fc2cb8566810f 0x17c10a89d9004a 0x132625880870026))) (q (q (w 0x204c3d580c70361 0x12ec38c41b19692 0x165c0d844bb96a6 0x178405a80830a6e) (w 0x15c42d286ad0b26 0x105450b86b30d42 0x122462a44cf980e 0x133c2cb80250dce)) (q (w 0x4c02f8c07082a 0x56a267c4c9010e 0x114c06385c305aa 0x9ec3cd88130f56) (w 0x2d404183530d5a 0x7fc25d4083942e 0x2d405089a5018e 0x114041415b942e)))) (q (q (q (w 0x11600984c90eda 0x56c2cb821b0f35 0x178411880ef08ae 0x4c05a805f0b26) (w 0x285c3b68495099e 0x107c20d84230992 0xbcc4754045808a 0xb84373897f0746)) (q (w 0x165c2678013004a 0x11602f8087008a 0x111a041c415075d 0x165c04140ef88a2) (w 0x4c02284c9180e 0x165c65b408380be 0x12c4022805f0106 0x2ce454a4045810e))) (q (q (w 0x23cc49582cb0262 0x165c01380250196 0x17840d84083842a 0x1d6c40485930d5a) (w 0x9428885170eda 0x285c6038415004e 0x17c29b80130106 0x2d220adc087008a)) (q (w 0x1ab41d182db020e 0x8c42a389a48363 0x256c2c985e101be 0x1db411581b10846) (w 0x9c01285110a2e 0x17c0ad8083142e 0x20e0098087008a 0x9c00f802515a5))))) (q (q (q (q (w 0x17c009808301bf 0xccc5394083808a 0x233c22887c1088e 0x301c20a86b30d5a) (w 0x14a42c1415b973e 0x11fc17283eb13ea 0x14640ad83cb088e 0x9406685110a2e)) (q (w 0x4c24a8027003e 0x20c043804500be 0x1161d48bfa8027 0x11da041c4ab1745) (w 0xea41c240878d46 0x6c62cb882482b7 0x2a4a10dc01300be 0x3022115c2fb16b6))) (q (q (w 0xd1c4b742318752 0xb561a4898484f7 0xac216dc0d310b1 0x77c5b942f38332) (w 0xcce06b837c85f7 0xdf61a180d70899 0x23da1d1cb77156d 0xebe5ab821501a2)) (q (w 0xcca25dc9ff14e9 0x310461043338692 0x284c4cf89e88993 0x80444c44cf8d46) (w 0x145e2cf88208a1f 0x86610c85990432 0x1e0444c81471019 0x14b62cc88208a53)))) (q (q (q (w 0x1daa2abc0d314b9 0x2cc441345298a52 0x163e0cc8af88adf 0xd3a2d4c79d0fc5) (w 0x86462445b786be 0x1cb4320873a8b83 0x30421e45c38e62 0xe436d45cb8432)) (q (w 0x195610c849c8c8f 0x196e10c849d0fe5 0x11da280c0c10a01 0x127235bc2e305ca) (w 0x8641c9803b16aa 0x1b5e1d686408d93 0x41c3f98b870cb5 0x11ec228884f0cd6))) (q (q (w 0x1a5a32dc2190b3e 0x21a34bc219028e 0x21e50d84af06ce 0x2424634836f141d) (w 0x164c35888f50bc2 0x8643a187e30522 0x1f042cf87f308a2 0x248c52b465b8cb6)) (q (w 0x1bce19a88148dd7 0x159a2e1c5cb0b85 0x23d22e5c139097e 0x196c41046fb8432) (w 0x1c160d387ec8cb7 0x8643208ac70e31 0x10240508a9e8e1b 0x1ac4484870c8e2f)))))))))) (q (q (w 0x20464f470d8432 0xc741d6873b0812 0x1ac44848bdd0e1a 0x1c7610c884f0b72) (w 0x215239fc5990cb5 0x278c37b47538432 0x190433587eb1032 0x1ab237bc219109e)) (q (w 0x1d5e10c87d3169e 0x12fc09984c11505 0x1d8e2cb865a8983 0x1bda3b3cc730d59) (w 0x414228875708a2 0xdef 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,1805979736741134342),(2,3033037474736217297269997036726999103628779534),(8,12416573609),(9,9150620989087667724382),(34,132506923425937),(38,1085463728873529489),(47,9150666050926625431646),(48,2028404384168011861222355860865039),(49,481935193277063182),(61,7159938206510048107438206009753629),(65,109412029908202684592807978),(67,76171292811814381907845338),(86,25942769225122153660684405521167855167062856146970),(97,205517995937372218446829543430),(98,14955417426364607916704153666395979791),(103,990912328102273181),(108,66497856869826268782346380),(111,132506923163803),(113,16174759994),(119,120410617757789),(140,8265109719557682200727),(150,14905419600110310195234),(160,131952066830360),(164,8892357580805170086086),(166,10847144907794660253702),(167,10847144912192706764806),(173,1085481322938507406),(190,8560118009301033877543),(195,19949416053143706691321862),(196,1342130966160048171),(197,1342130966965354539),(200,1085468127255675049),(211,6510313560),(214,15100985398),(216,16644972664),(219,1067478468093370536),(221,138554237534383),(222,76171182140359338062487722),(225,981871040697942032),(232,100067437764751),(235,792729752825872427),(245,247603725700719154157431570448),(252,131953275027600),(253,129204361674911),(261,11289920813158069854226),(262,34456821090472030252523526),(268,95),(269,1117019163706794078),(271,175929980952593),(277,73148092607368896418406554),(280,132505849684113),(282,1026941125456511118),(283,132506923425967),(284,1103507265045233832),(287,13960339654),(290,7859263338288086687922),(299,6936818046562217615533),(317,8670996655768945770638),(320,1121498024188821655),(324,2914801762269296582678),(331,91276150149420264703877134),(334,11584825526706189361181),(351,247606446115881701997610811420),(358,2213861516815712436238),(362,123709756661914),(363,16617195862012337906097615151594356742),(365,120410416078998),(366,156547503123621811077211596800599509188642),(368,132503433502889),(376,436896997912944662),(377,102816284008602),(381,11745411121),(382,12027664488512367419398),(383,12027736546106405347334),(384,12027736550504451858438),(397,1621353597059670056),(398,12765628834750780792858),(399,1040418382992457758),(405,1094502817254269082),(408,3579060201952221806617),(409,1089991520709894331),(411,129206509420689),(412,1486246157188956235),(414,1058460275534569670),(425,436900847008981018),(429,51681006321693),(436,8154384215269987958920),(441,12322906976431257542726),(446,120960977576123),(460,1026944424327389391),(463,932356186829086879),(464,76171182131347188388020378),(465,9150666051479267909830),(471,1094492919501873311),(472,94904624852840169098043423),(476,104576031414278396255133725),(477,12618090908207934595091),(478,8892339543313627709486),(479,12470404365078758055954),(480,3858184104722370473047683692431122950143557650),(481,12470512453668838203410),(487,133055739773139),(495,1139528365683449910),(504,6863017556719449718934),(530,2434136767347830231678982132613144),(534,8412728729038447386839),(535,1121521666105204940),(536,1026940026482163865),(539,3579091738698243629081),(540,8043708236831950323793),(545,9335147001365508194458),(546,133055739748507),(558,247616118703174372530829410332),(560,1080992019110232231),(573,1135030266232520860),(574,1094495120471548054),(576,132505044115611),(577,106394770402106483938173015),(578,12987052816778924777545),(579,3579082725447916797974),(580,126458200187035),(581,100948885029553636389298190),(582,1288079525166702606),(583,16711401502),(584,3247018808627060531226),(585,43433863667734),(588,8929210537654111912079),(598,549957784193497929607120731413282958934050),(600,15705358563),(601,16242229475),(602,16242262243),(605,8929264587446643253417),(608,127008962429102),(612,7896026205551489114135),(615,5111781311830805532666432163913928),(622,1040450275608436886),(627,13208413748962376736809),(628,1621353597059530792),(629,1621361843598065704),(631,8892398125847945208020),(635,8486511180284925698087),(636,70428415436174596618125454),(637,1117020816129196200),(638,1117024664621220008),(640,64983341896025566408564767),(642,1914089222441812010),(647,11437526324480443850790),(650,200118431744044),(651,2064609),(657,1135039063399416012),(658,1080994218401956011),(659,1135039063399170220),(660,93700606493217123155779634),(661,10551960991960700018710),(662,1966305),(668,13651113095330339184727),(683,129207382007967),(684,112443752355270242096021554),(690,1121528813870399654),(691,9298276039463032750258),(695,601708682971479263127449272524),(696,206716307021912),(701,9298253512116429856951),(705,1058466322915647630),(711,1035930730847658126),(713,3539038),(721,1751936541212688390),(722,16175022170),(723,1769950939722170374),(724,1135026963334258715),(725,14315123789751604543522),(726,2312442300355490579888528234397714),(727,1823994135250616326),(728,1842008533760098310),(729,15089887040847405711394),(730,3449143),(731,1053963823470985419),(732,3514655),(733,3547451),(734,129207784546474),(735,990912328639144093),(736,1116992773749702686),(737,7018293144695921463829384858845243),(738,3514641),(739,1040449725382910154),(741,1135043461848539314),(742,680095224537997362),(744,3416349),(745,3514653),(746,136351656902713),(747,3383583),(750,747786512751789650465547075598),(751,72543814313632103021019278),(752,3547423),(753,1117024664017354841),(754,14794739135668052885538),(755,14499591248083033849922),(756,3187015),(757,175925820260381),(758,3186983),(761,3350823),(762,30225396254380090710122536),(764,270242369075757070),(765,51680737886233),(766,232756908816962640674497576974),(767,3547439),(768,114363102486726),(769,9150593984536695742522),(770,14315123807345938333762),(772,2892087),(774,1139531116342124698),(777,3547447),(778,1040455772025569454),(779,423371354281492506),(780,1878064824006098994),(781,232760536037143348928926007322),(782,13872496542762679066649),(783,113811198918825),(784,1288077325875011610),(787,810742502202212376),(789,3547457),(790,14647165200672710262850),(791,247613398103517356855681761286),(792,3318091),(793,14942313105852063088706),(794,396364600662482975),(795,102266997989527),(796,15052993570294320398402),(797,175925820325917),(799,1040449725382910150),(800,481935743771099215),(801,1139539913509396685),(802,3383631),(803,1134986276236419087),(804,3514703),(806,972895731106177177),(809,3383639),(810,193520556802128),(811,3514711),(813,1135028616763654203),(814,3383643),(815,2842911),(816,3514715),(817,916177787583101432530488442964),(818,2454431560583041301546289728946210),(821,3514721),(822,1441218404903411729),(824,122406174417886809864421391),(825,1040432681274695830),(826,3449191),(827,11585073225236054728730),(828,1765468785135386664),(830,3383659),(831,3416427),(832,927828394320977935),(833,3481963),(834,104576031436796394391986205),(837,4021732510230617849890),(838,16174530590),(839,11437373169657520209951),(840,3416435),(841,3449203),(842,8929260079450915717270),(843,463901001343385614),(845,1026919682966642856),(846,129208053096635),(848,3449209),(849,133605831188693),(851,133605831123122),(852,846779546229530781),(853,2028456387322359838346025126608914),(854,53332622934104),(855,175925618925585),(856,3407966),(857,3440734),(858,3473502),(859,1135030266232520905),(860,66526762164272),(868,3579082724901046837265),(875,950318351422021711),(883,132502896590993),(885,73450766910246507417059532),(889,1080992559536922699),(890,9150621011629736509529),(891,5030617005352000164279524992368719),(893,6510313552),(898,131956428472408),(902,70727916245988003101139003),(906,203417369329699),(907,73450582442805770187128991),(910,38884340976857467910551081506273091643),(914,4243233078744483151910),(923,74962330121229603585056975),(927,1013431426824650811),(933,9335079424828693086362),(937,413),(939,9150593986733437321306),(942,6715398548333900587023),(943,409871001766641678),(944,8892357563210970554536),(945,1085489020862578747),(946,423364756406353958),(947,74961001559265853150298190),(954,963870386016215063),(958,8486321992267675230262),(964,9150566911255912357917),(977,8670811988390934077609),(979,74962256293718160435437736),(993,8707655931444491026493),(996,11437499272096421175334),(998,3948013091778682150929),(1011,1008905284121591904),(1015,1062225701984066208323351543830),(1020,15369650290),(1035,355817359065563153),(1044,125359158403281),(1045,113813011112078),(1047,2629919),(1048,1058466873409683663),(1049,19260735536),(1050,1117024664016846937),(1051,1288079525166702614),(1052,131951932612632),(1053,3468240113826888073230),(1054,102816283074587),(1055,544999333566054456),(1056,1094503917638443206),(1057,16980508768),(1058,16980377696),(1059,3383599),(1060,28413003779752411055472662),(1062,2892063),(1063,3506270),(1064,51679127093270),(1065,51679127060494),(1066,3383390),(1067,544992735825428536),(1068,113810125045910),(1069,3579064711049407315990),(1070,53332622901328),(1071,3383611),(1072,96218677297307),(1073,72538648572195291275821096),(1074,544999332895195192),(1075,3481959),(1076,1117015863091470423),(1078,100615380738099),(1079,74962256293718162583183510),(1080,1094495670428688586),(1081,8523422700980246069390),(1082,8412692695292820635790),(1083,1026937277300465809),(1084,1026937277166215368),(1085,1035945575932575886),(1086,1058448728514674830),(1087,1094478076094898346),(1088,1080983767806124125),(1089,2482463),(1090,131951864815675),(1091,16980066362),(1093,1080956830509482038),(1094,3800452647788931833870),(1095,1135011021960085660),(1096,11142315338119512449038),(1097,104576031414278396255363101),(1098,125908511481958),(1099,968374535870169230),(1100,1396182408629731366),(1101,9298276039463032791218),(1102,8412710711340798976150),(1104,28411527860067136033734670),(1105,102266998014131),(1106,2629947),(1107,1008893737302753358),(1108,28411527860064937010446350),(1109,1044962122311065775),(1110,16175071328),(1111,3468258128225397555214),(1112,2892097),(1113,3481935),(1114,1044962120432017583),(1115,3579078226249758760989),(1116,3416379),(1117,2580767),(1118,1139531116141191322),(1119,3481903),(1120,7600896314770914394139),(1121,128107534688406),(1122,3383607),(1123,8892339564757392293904),(1124,8265082711149895884847),(1125,1292563332980850710),(1126,1292563883072208918),(1127,3449175),(1128,2810143),(1129,1080947481573531735),(1130,3209985700644520189978),(1131,6308724792),(1132,6308724784),(1133,1080966175754780699),(1134,1040432131183337622),(1135,1139536064883155144),(1136,9150593984536427307062),(1137,2892119),(1138,29319845722928921377816598),(1139,1117015865104793657),(1140,932341891634380959),(1141,138550546104488),(1142,1135011021960126620),(1143,133606032556210),(1144,1008893737436971032),(1145,12617998514),(1146,53332622934096),(1149,96217939001494),(1150,102816082550934),(1151,1062978718233223343),(1152,932341340804694166),(1153,1094504467595583658),(1155,29319919527915216276021265),(1156,3416411),(1157,2744607),(1159,1040432130981970062),(1160,1040443126635159694),(1161,7896143326083057901743),(1163,138548934582331),(1164,8633787858466026315806),(1166,8634085096041432768608),(1169,16309330130),(1170,102816149790862),(1171,113812004274351),(1172,8892375592454766067885),(1173,129206173802669),(1174,1135039063399211180),(1175,1080987070167130256),(1176,1135028614817284268),(1177,3039543),(1178,113812742193233),(1179,102816753819802),(1180,9298167940976408625341),(1181,8264843959344266731547),(1182,1042418959786412277014991396902),(1184,2170465435547780508135207559380998),(1185,13208332681418425950255),(1186,11142315338119445266446),(1187,1117021357562339383),(1188,136349642858551),(1189,1085496717980573866),(1190,1121530461661241528),(1191,3948026603128125538351),(1192,96768768688283),(1193,990912328639144095),(1194,103366643761311),(1195,1085492868750647503),(1197,15772434587),(1198,1058466322848465038),(1199,15772434575),(1200,995398333932740762),(1201,103366643802269),(1203,8412701700842472407194),(1204,1058448728581857422),(1205,9335079442422691348680),(1206,1445686270402904086),(1207,8412701699742960402574),(1208,103915594293390),(1209,96218677321870),(1210,846779546095444138),(1211,15100788766),(1212,986391134678106271),(1213,1044962121573064870),(1214,1117015867252736089),(1216,131951059410991),(1217,131953073455153),(1219,972895730905194646),(1220,1094495120404332698),(1221,1040449725315760270),(1222,13960339611),(1223,8412710711340798935190),(1224,1630427866859126826),(1225,1085485721589465289),(1226,118211594494102),(1227,120410617782426),(1228,1080963428250878096),(1229,1026944424662982860),(1230,1040455773099507878),(1232,1026944424931451080),(1233,126456253759655),(1234,1035928531555958934),(1235,1094477526070509718),(1236,1094477526070542490),(1237,1103503417425625244),(1238,1094503917571063974),(1239,1139539913039519898),(1240,1526756559844163590),(1241,1058466322915647686),(1242,1080957378722119729),(1243,1116992772810154000),(1244,2454453842596057850413397265711122),(1245,1094498968359362743),(1246,133056142303399),(1249,127007620407462),(1250,1099011915513651410),(1251,14765744338),(1252,28411823044005510452002830),(1253,986391685037965471),(1254,7505387856700126030729720984199195),(1255,3468258127675641741329),(1256,10551960980964509982742),(1257,1040449725517127830),(1258,1013413832088191132),(1259,936862535235395729),(1260,1099011914909311159),(1261,423381797762678801),(1262,1094503914618151066),(1263,1085494518957400233),(1264,1585333595798102089),(1267,423388396711567382),(1269,1013427576117649559),(1270,423370803921633306),(1271,423371354281426970),(1272,423369154989801494),(1273,1950088878576943126),(1274,8486475169637500305608),(1275,8486331036855090659496),(1276,76171292834334579537576138),(1277,289712427268365160154757873716),(1278,824256049930616982),(1279,1040455771153162409),(1280,1121523315976364201),(1281,1121529913046130869),(1282,8966135536155247419546),(1283,1062978718636040394),(1284,129207784571087),(1285,108203104088588605979025455),(1286,119303521943644),(1287,12765561280205473407007),(1288,12618090910408166268950),(1289,9298276039463033012434),(1290,175929981108249),(1291,1425454),(1292,120410617757883),(1293,133606502392039),(1294,15839617250),(1295,8670983144970466771151),(1296,1040450275608510671),(1297,1288072926217846801),(1298,6774859662702258768415708425093199),(1300,118761684787223),(1302,2028466291749552967052931537059858),(1303,259998239548003133278107533346),(1304,252563344724350999822212415494),(1305,120410079993883),(1306,120960976511003),(1308,1139536064882999453),(1309,118761685827667),(1310,8929206035155875692742),(1311,1085494518957662409),(1312,8966203116541158547657),(1313,8412683683694915084441),(1314,623996742166823858302160109778),(1315,1094504467595583690),(1316,1139544311555875029),(1317,972895730301067417),(1318,1044962121573015718),(1319,1139544311555612853),(1320,1085496717980950733),(1321,129207382007965),(1322,13318999609771288756258),(1324,4464548966684787441689),(1325,1094495120404332701),(1327,129207382007995),(1328,127008761258150),(1329,1135043461982617789),(1330,8929066404873313271962),(1331,1089973926376063130),(1332,1396214294534086678),(1333,27649310768),(1334,103366643761309),(1335,129205234262173),(1336,1288077325875011598),(1340,120960977158219),(1342,1089992070801309908),(1343,1094477526137757862),(1344,1026942225773822109),(1345,8560329705972183711912),(1346,1089973376687325334),(1347,1085496717980852429),(1348,522480785271013458),(1349,4243215057748501389391),(1350,1008923428546551952),(1351,1094478076094898330),(1352,1121529911972421813),(1353,986391685037899935),(1355,1044962122311327951),(1356,127008023118031),(1357,8412701696994047139994),(1358,6937391252185562137352696987500616),(1359,1094498968359354550),(1361,8265136760399987286172),(1362,28723388447),(1363,175925887361041),(1364,127006881923177),(1365,129206576603278),(1366,10551947485560669921311),(1367,73451135912689123112706255),(1368,103916332564659),(1369,1058472370632253615),(1370,133055538471123),(1372,1414162721406165018),(1373,1094503917571219669),(1374,1067478470241165512),(1377,12618090910408166268998),(1378,8966104026902922125513),(1379,104575551798932480008347677),(1380,614091710584585833374241325254),(1381,9150688574425945243852),(1382,16980033590),(1383,1490998),(1384,57128644878783260614418486),(1386,103366643802266),(1387,1094503917571096746),(1388,129205167079578),(1389,9150593969141251276858),(1391,14315123789751940145186),(1392,122407096840658888262115334),(1393,175925820301337),(1394,14905419600110645796898),(1395,986403780672577695),(1396,851283146058317978),(1397,102816485294234),(1398,1094503917571219657),(1401,1085463729074946190),(1402,113813011087535),(1403,119861331804371),(1404,1035927981598785678),(1405,282280555164959807612756787240),(1406,1044962122311000233),(1408,128108541165735),(1409,1121529913046163637),(1410,1040428282691272873),(1411,1288079523287638030),(1412,8523422699330979070151),(1413,626467483757186866425871523994),(1414,16979836958),(1415,9335079442422691332250),(1417,8412701705241055846598),(1418,120407194779790),(1419,1067482319471370445),(1420,1294366),(1421,121509928083611),(1422,96218408771726),(1423,1835104),(1425,8966135553749580988598),(1426,2028404386888390116774549011972102),(1427,1089973926376104090),(1428,968374536943952026),(1429,1040450824424702118),(1430,1094503917638443174),(1431,1040455773166624934),(1432,8523422700980582056135),(1433,8523413693780991590574),(1434,1666447868322136114),(1435,8929260061856581927062),(1436,102816753819818),(1437,8523413693780588937390),(1438,101716571013289),(1439,121510666354899),(1440,1523770),(1441,842269349196808334),(1442,9335147001363360571567),(1443,1080977169931051089),(1444,1135026963334570077),(1445,1008893738108059706),(1446,9150287705671201398812),(1447,9150566928848098377817),(1448,9150634525731381903510),(1449,8265123232005697019962),(1452,554663635456598577389639958668),(1454,193138595101796551330933891078),(1455,1094495120404119727),(1456,1058470170803527855),(1457,1135030266030686301),(1458,7969961829223346978968),(1459,102816284008621),(1460,8523233530552564129959),(1461,1135035755065368651),(1462,9150639005135377129515),(1463,614090803558139179633424580776),(1464,76171477315281164491440278),(1465,11812593830),(1466,132501755133982),(1469,1058472916629209118),(1471,102816149790879),(1472,120406858768467),(1473,73450914556265487358607560),(1474,13208386729564038815782),(1475,1135020365459497041),(1476,7600761199081552486428),(1479,8486475169637231820950),(1480,5571353607808490274886),(1481,1035945575932321934),(1482,11812593819),(1483,9150666051479267508390),(1484,74962256293718160368320680),(1485,1135030265761964121),(1486,1116991675178483832),(1487,1058472370632253582),(1488,846818694760842776950768074774),(1489,13355924648408021327914),(1490,968375087236792473),(1491,175925887426585),(1492,124806650757288),(1493,8412557571359201657000),(1494,111613048217770),(1495,1099011914909573335),(1496,936862534497353898),(1497,129207314825403),(1501,1040432130981970075),(1503,10604183582),(1504,1040432681274720431),(1505,13960339627),(1507,11437499272096421175318),(1508,8375664084311025746090),(1510,9150593952648576835612),(1511,133605361377451),(1513,981870484633411611),(1514,86446239585475346231975950),(1515,8265123242997524987979),(1516,32342123247851515010080785),(1517,8633913996085943459883),(1518,711654509138894875),(1519,6862891406993494630427),(1520,9150620988537844391975),(1522,8966144560948835467414),(1523,11437373169657520111647),(1525,1099011913835569335),(1526,9298240006267967332527),(1528,76171477315286115515064503),(1529,127005875372207),(1530,10847144907794660253719),(1531,9150666051479267631279),(1532,114363102445583),(1533,129206576603281),(1534,129204428857489),(1536,102816149790865),(1537,113811266068650),(1539,1753174),(1541,53330340937759),(1542,1085496717511073962),(1543,1094498968896454834),(1545,792729753094307879),(1546,14351864157160289329175),(1548,4243174508307478405146),(1549,123323642009937538569273382),(1550,117570471193471488694116358),(1551,16616688732437931716369072554770653190),(1553,8670996659618042208458),(1554,9335147005214604058805),(1556,1116992773615460380),(1557,1094492919233421465),(1558,96768164479022),(1559,3288653839),(1561,8117414163180929892500),(1562,5756032695184325312527),(1563,117269494108169190139822114),(1564,995398884292706461),(1565,121508585685149),(1566,51680804986897),(1569,1085496717980688557),(1570,9335061411529963667552),(1571,11807033199946923212847),(1573,1080983767805583387),(1574,96725208226832052948164622),(1577,8043744286519219970071),(1579,1044962122311082153),(1580,1612413468081176614),(1581,13208332681419566997542),(1582,1117005969499996217),(1583,138555108565047),(1587,1080992565912002603),(1588,10552672637127211859982),(1590,131953476337832),(1592,1080990360245231687),(1593,9150512885652569923662),(1595,981883686357368922),(1596,9150422813660022513722),(1597,1094503917571096749),(1598,6862837345655286128655),(1599,1135043455740551257),(1601,1135024764042879065),(1602,871585959134056320822714048606),(1603,106394622792095407274704988),(1605,5801279234161443803742943219802134),(1606,1135026965347295259),(1608,1040450275608486038),(1609,708167595791243879978815971350),(1610,990912328639266973),(1612,129207784521915),(1613,69823878775441777262977166),(1614,8043618171433854951451),(1615,86446239585475346231975958),(1617,1040455771018895529),(1618,65289853522526062416937096),(1619,120410483581087),(1620,1080981568514433113),(1621,129206576603295),(1622,8523422700980246143126),(1623,1094495120403980438),(1625,9150512881256066572303),(1626,10551974491763392094230),(1629,100617126535337),(1630,120960977551519),(1631,120960977592479),(1632,76171477315283363783172250),(1634,1094496219781808306),(1638,1026941125121343645),(1639,8855364984325265956945),(1641,626466576730762747728709083290),(1643,87421510402193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x321c3f588930e21 0x1ac442789090cd6 0xeb438647698432 0x1f743dd87690c9a) (w 0x1c363b1873f08a2 0x28e41838a430ecd 0x11d422887b10f6a 0x190440a47678432)) (q (w 0x1bac1d684510ed3 0x1d9e3b3847508e6 0x28e41838a430ead 0x1cfc22887670fae) (w 0x196c38684750ec6 0x1dae0828c868ecf 0x1ec4427866b0432 0x1cfc37b821908a2))) (q (q (w 0x1c5c1d6870d0ec6 0x1bde14887670962 0x1d8c3ee871d0f75 0x1cca386c6f708a2) (w 0x1c5e3f58bd7141e 0x23d45a783930385 0x70e10c84510d5a 0x1bac04f84b1153d)) (q (w 0x321c2e183ad0812 0x213c484866b0e2e 0x114410c82910d62 0x1cfc32d847308ea) (w 0x1f743b1870d0dee 0x7d40ed44738ec6 0x86446680f68b87 0x1b413789b88dd7)))) (q (q (q (w 0x38456382cf0452 0x1744484862b0346 0x164c30b89ef11b2 0x1c4405d82b90d62) (w 0x114439f87e50fe2 0x2112036c2190a6e 0x1b6036865b08e2 0x12bc1b38a4908f1)) (q (w 0x1cfc3e940e19436 0x165c38d406d80da 0xeb43588909158e 0x8a610c845113ea) (w 0x1f7237bc2e31545 0x38437b82290b2e 0x1b424a865b08e6 0x19ac2cb876a8453))) (q (q (w 0x1b410c8451109e 0x1402239c65b0452 0x14062cb873d0432 0x1eba386c2770b55) (w 0x196c22885010386 0x1654036822908e6 0x12bc59d406d8cb6 0x248c36b87fa8387)) (q (w 0x114438242298f6a 0x12843b18473881e 0x864506406d80da 0x14062ea82d28943) (w 0x236232dc2190935 0x86446b46d78432 0x11ee252847a8e0b 0x1c5e36881470d81))))) (q (q (q (q (w 0x2b6a38ec0530055 0x1c762cd871d0332 0x1b0c3c683350d91 0x1cfe3c38793142e) (w 0x252401085cd0205 0xab41558acf03fe 0x1c7439f83af0b36 0x166c3ab45cd8432)) (q (w 0x114408281070b9a 0x39c07685b700da 0x3ae23d859f01d6 0x69a2dbc3e51989) (w 0x124a2e6c7b118e6 0x1b6c08886ff0112 0x1e144b1876f0d92 0x1d0c3f98a8f066a))) (q (q (w 0x1f043f1879b1036 0x3b4073859f01d6 0x39e23d806d08a2 0x10ec18e80350185) (w 0x199c322865d06ea 0x86419a8393093a 0x30e10c8906806b 0x1cac39180350d7d)) (q (w 0x9454740358e76 0x3b44b140eb90fe 0x39c25285a0893b 0x1b424e87948c8b) (w 0x1b5224ec47b01ce 0x211c0e586c98076 0x41c4c082d30c46 0x1604133828b16ca)))) (q (q (q (w 0x2a445d488f30a86 0x29b40c9817f142e 0x101c26987bb01d6 0x39c23d849d0f2a) (w 0x20522a1c64500da 0x126c333867d1746 0x32c156817f0fda 0x19f610c840f0952)) (q (w 0x1bce10c86f306f1 0x1674228867d0f75 0x11ec32287950a86 0x30e22a1c06d01ce) (w 0x11ec3ca85430a8e 0x11ec076806d01ce 0x724133817c8a87 0x19bc31585ff05a6))) (q (q (w 0x13d43f68b470caa 0x540bf81930276 0x41c15681f91302 0x5650b80c9020a) (w 0x2d942a28c570b01 0xa2401a417d89ea 0x10241b480811302 0x151409e816d02e2)) (q (w 0x5f4145858109b6 0x840c9813b09ea 0x114406582ab055a 0x1fb458182e901b6) (w 0x1e543dd8b03002a 0x285c17484510b3a 0x56076879501d6 0x1cf437c80890a55)))))) (q (q (q (q (q (w 0x11ca01ac2190f02 0x1a8c23b80150b3a 0x167435b849d0a86 0x39c23d806d0c8a) (w 0x191200ac0e70fba 0xeb43b4417d8b3a 0x15220fcc9f50393 0x12c40fc85790392)) (q (w 0x1adc32284510f76 0x1f74073801502fa 0x1b43cd401581ce 0x4e10c801281cf) (w 0x5f61f283eb13e9 0xb3c0ef82b312e9 0xd9c1af88fe8393 0x7e40be847683f3))) (q (q (w 0x5425286b7010e 0x70c267428981ce 0x26020e1c4af0982 0x94c44680891072) (w 0x1cf413781470086 0x1eec10c880d0f02 0x207c10c86b30b6a 0xda6137893c8517)) (q (w 0x70c50b81090515 0x11ec00a82890b3e 0x2fc40658cc08387 0x39c00a847b0386) (w 0x10f405a89608387 0x11444fa83ad0a8e 0xa2610c86b11212 0x138c29a81df0d71)))) (q (q (q (w 0xa2e10c826f10ae 0x1e1414586ad0fe1 0x8642288289081e 0xd8c1b3835f0a16) (w 0x39c23d817d08ee 0x540e180870d6e 0x11ea0e1c1c30b42 0x39c0e182151876)) (q (w 0x1e520e1c59d01cf 0x39e073806d0b36 0xa2640681470f01 0xd7c288819f01cd) (w 0x1adc0be847706ce 0x39e00a81c3010e 0xd9c1af819f0a21 0x1adc043817d08ee))) (q (q (w 0x1b43c58015094a 0x21e2cc801581ce 0x1b603688870029 0x1aca073c2290fad) (w 0x20453441c38432 0x164c4c7854f0c26 0x8642288641075a 0xa2e10c86b88453)) (q (w 0x106c48480910781 0x1ac44288353062e 0x2e410c88f50d5a 0x1ebc3df870b0e5a) (w 0x521afc7b10f66 0x333c47a43c18b2e 0xfae10c87b10b9a 0x69c643840f0c99))))) (q (q (q (q (w 0xeb442a87ed0cce 0x114440a82190c82 0x21c22883eb0fba 0xee438d43eb8782) (w 0x86435889090e7a 0xfac1af87dd102a 0x14dc22883f30782 0xd7e00a8acd010e)) (q (w 0x104038841b0c5d 0x226412984e50936 0x23141b4866b039a 0x188c3128629108e) (w 0x864137814705a6 0x542cc80e08773 0xaec20d886281c3 0x19a4167849b090a))) (q (q (w 0x2e3a1e0c2190c4a 0x16d412980810942 0xee40f181e10782 0x20343f6826f028e) (w 0x1ff43aa87a50e36 0x1eec1a88451103e 0xb4a1dcc7810dee 0x165c1dc41c98392)) (q (w 0x5f423c81f9142e 0x5407080870dee 0x28ea043c06d06be 0x1f7440a86410942) (w 0x1f74114881481c3 0x1eea0bec4b104de 0x28e418387ed01c2 0x286c238845101ce)))) (q (q (q (w 0x21c00a85970b12 0x1eec0be881e81c3 0x11d407080e70b2e 0x39e2288087002a) (w 0x39c3bb86410efd 0x12c42a483ad0f76 0x542c2859708a2 0x1b41648a6f01c2)) (q (w 0x542ca8015010e 0x8542c688f2810f 0x56043801500da 0x1b610c805f0fd9) (w 0x3ea043c21901ed 0x8641fb40e18432 0x3de10c849e81cf 0x3f207cc21901f1))) (q (q (w 0x86421f40fb8432 0x5f610c843c81fb 0xff20fcc2190875 0x8641ff42298432) (w 0xee610c83fa86bf 0xfe21e0c2190881 0x8641ba43eb8432 0xdde10c837686eb)) (q (w 0x22ba1bcc21906f1 0x86442943f78432 0xfee10c88a887f3 0x27221fec2191075) (w 0x8644e843ff8432 0x10f610c89f08877 0x164a21fc21910c9 0x86435844418432))))))) (q (q (q (q (q (q (w 0x11ce10c884e88e3 0x27b223ac2190d69 0x864428447b8432 0x126e10c8a24890b) (w 0x296203dc21900f5 0x86454e449d8432 0x128610c885c893f 0x2a22252c2190e49)) (q (w 0x8642fd44c18432 0x139610c85fc899f 0x185a2a1c21917a9 0x86430d45458432) (w 0x161610c894e8af3 0x22322c6c2190ec9 0x8641a945938432 0x173610c89ee86a7))) (q (q (w 0x276a2fdc219139d 0x8641ad45fd8432 0x10de10c843686b7 0x228230bc2191831) (w 0x864245461b8432 0x189610c8c9e8917 0x3212322c2191925 0x86442b464d8432)) (q (w 0x19f610c8c8a8cd3 0x17a356c2191879 0x864424405f8432 0x1ace10c89e68d63) (w 0x86a295c2190a55 0x198423942198432 0x1ad632b82288437 0x13263ba84c90e4d)))) (q (q (q (w 0xd7a2bcc0bb0af1 0x2c040ea46b791a2 0x21c41b8bde8d73 0x1c7601c80e08def) (w 0x171a392c03701c1 0x28a41bb472b8676 0x107421086388e7f 0xcd40c284e4883b)) (q (w 0x139645880f68843 0x2dc2f5882f01f1 0x1d8e02583848eaf 0x1d961c584550ca9) (w 0x18ba3b3c0b701f1 0x2c92317c3d700ee 0x72c037800d02ca 0x17fc07080f9039a))) (q (q (w 0x1aba0b2c2270bc2 0x594168422789ca 0x21a0b2c62b05a6 0x17fc62646af8b72) (w 0xbbc11447698c56 0x1db62f084408ed7 0x14c579476f81f6 0x1e5e0688ad88eeb)) (q (w 0x1b5a3cec13109f9 0x61423d47a183be 0x1ed615986d68f5b 0x1ef62ed85b517cd) (w 0x4ea3ebc6530451 0x1f660cc89731686 0xeaa3efc15709c1 0x23b40ec47f580d2))))) (q (q (q (q (w 0x1fee32b8ac28fef 0x1b62401c3b70781 0x2062405c6fd022e 0x197c1e0480f8956) (w 0x20b608b86d4904f 0x1b343f58bd90e65 0x68402b8b929073 0x21160108b929077)) (q (w 0x1e52423c10d0df1 0x81c3ca48498552 0x2f0c02b802a9097 0x29aa427c349131a) (w 0x3443a548518ea6 0x215601b80f890a7 0xa7a42bc03107f1 0x2d4242429f9176))) (q (q (w 0x219601b8a1690bb 0x1c42435c3890df5 0x1e2a444c78d0c76 0x70a312c6250dee) (w 0x66c0e446f78d26 0x106404583b8911b 0x224e32b84728117 0xd7a357c6af0c21)) (q (w 0x184c220489f9126 0x22a604c84849143 0x22be23985b901f1 0x186423848b18086) (w 0x22ee45984748c33 0x7da417c82f010d 0x11d20fbc131026a 0x115c37d48cd8d06)))) (q (q (q (w 0xe1419d8b0891a3 0x16b246bc8770706 0x5a451748d98446 0x23de139843e91eb) (w 0x1c120e8c1d10709 0xcd41e048f98566 0x1ddc3b9877f076e 0x1044209863891ff)) (q (w 0x241601888ae8823 0x241e05d82b90b99 0xbd435ac6b508e5 0x79c0f4870c921b) (w 0x181248ac2d1059e 0x13021cac395072e 0x1664036491b8956 0x247e41081570b2a))) (q (q (w 0x6e4636492184c6 0x248e11d81d5167a 0x24864908199123e 0x24840ee801f15a9) (w 0xbca48fc91f0332 0x6640e9492181a2 0x20439e83f90062 0x74e0ba891f04b6)) (q (w 0x74a49ec01f0561 0x31b448f82591242 0x74c0cc8b3883a7 0x63449182a883a7) (w 0x247c12d825903a6 0x74e12e8860831b 0x77448f825d1241 0xfda12cc19900a6)))))) (q (q (q (q (q (w 0xc40ef8ad50566 0x97c0ee81d503a6 0x6640c6891f0102 0x24f20c6c2590e7a) (w 0x63448f825d0332 0x2d441741d3924a 0x74c0ef82b105a2 0x1cf40cc80810566)) (q (w 0x9640c6891f04ba 0x247c12e81990552 0x2334283418d831a 0x8a4629873083a7) (w 0x9bc3cc42599586 0x1f74060879487ef 0x1e5c0cf8a648a0f 0x1e5e4f984408e63))) (q (q (w 0x1cf223dc20708f5 0x2c12417c5e101c2 0xc9c1d5486183e6 0x23361d683c08757) (w 0x123248fc2b50259 0xa4c16749218eda 0x248e0b18167049e 0x33a492c3471845)) (q (w 0x139450a40cf88de 0x7640b6887c89cb 0x194059487d8336 0x2ce16486a880cb) (w 0xde2354c19f12a9 0xdc1fd493d8086 0x253e1368252927f 0x9824aac32f1465)))) (q (q (q (w 0x29c24acc27f041e 0x7524b0c0990d6e 0x64610781910ec2 0x1aea48ec91d0fd1) (w 0x2e041dc4965882e 0x25fe0e188cf034e 0x1fb24c2c1990321 0x260c36b499f9952)) (q (w 0x1cf424987ba9373 0x14ac485893c937f 0x27061fc873c9217 0x285a4e4c9810dad) (w 0x2d1c3f649bf937e 0x274637d87ec939f 0x276e06b80cb16c5 0x166c4f1c5951041))) (q (q (w 0x262c1a584b493cb 0x121439949e7965e 0x27b60ef885093d3 0x1e6c39087670e85) (w 0x27c6043873c93df 0x27ce0b789370275 0x8a24fac1571339 0x6744874a0d811e)) (q (w 0x1640508ab3141f 0x9448784889437 0x2e54034898c944b 0x28a665d813a944f) (w 0xd761c3835d0709 0x39a230c4d508c1 0x165c3e044d5875a 0x4ec5b389a49457))))) (q (q (q (q (w 0x30ac5d2809f0506 0x172c55780130dfa 0x105441246fd842a 0x165c20786fd180e) (w 0x2e444d346fd8b36 0x1a9c17784d7180e 0xe244ab83871316 0x172c5e180210052)) (q (w 0x28be2cd8597042a 0x135c4d3808111c9 0xe1c3538c0705de 0x7c1c489571316) (w 0xac44c689db004e 0x165c10a85cb145e 0x166c10c86fd0b36 0x24ac1bd85348dfb))) (q (q (w 0x95c4b881ef0a36 0x26942588b510fce 0x2e9404f85670506 0x26a212bc2151856) (w 0x166c12b8489108a 0x95e37e86ef0b2e 0x285a1bdcbc31761 0x14cc36689270bf6)) (q (w 0x3ac159837b0752 0x854040809b0e66 0x34401b87328fcf 0x232415886cd059a) (w 0xdec0c982b30752 0x4ec133821501d6 0x256450b813d02aa 0x1f9c46e826504c2)))) (q (q (q (w 0x172c37e86ef04ae 0x95e2cd82150b2e 0x1fc413e88f901d5 0x2faa166c2570b36) (w 0x2abc4ab83ed07c6 0xfb610a85cb06f6 0xdec159838909c9 0x1396211821501d6)) (q (w 0x19bc50b862b154d 0x14cc07b86d9124e 0xdec15983890752 0x166c10a84e501d6) (w 0x166c2cb83ed12fa 0x95e16682570156 0x95c1f6c0131049 0x28ac2cd8597059a))) (q (q (w 0xb363dd82578b3e 0x29fc075826711f1 0x2324440865489cb 0x26d45ca83a7142e) (w 0x941c482d103be 0x14ce3338623003e 0xacc29985d713e1 0x34406580b501d6)) (q (w 0x20410a837b01ae 0x12c420289ba86f7 0x4ea299c38710f6 0x135c2a58a05098a) (w 0xa41c3853302aa 0x26a44ee81b50042 0x3ac10a84e506f6 0x27cc5d488ee86f7)))))))) (q (q (q (q (q (q (q (w 0x5bc10a89a9036a 0x161c2bd44e58476 0x268a299c2150a96 0x14cc26b8ba916ce) (w 0x1394013801f070e 0x994130816f0476 0xb3410a80eb06f6 0x1394547423b84ae)) (q (w 0x95e10a826104ca 0x196a151c2a312a1 0x105407b42cd882a 0xb941e28b0e86f7) (w 0x6de26181b689cb 0x1392261c18f0ee9 0x3cc33e44e585d6 0x161e25c88f48a67))) (q (q (w 0x8aa2e5c01f1449 0xb64317422b81a2 0x18be06887d885b3 0x4a12cc3f304b1) (w 0x35c24c40138ad2 0x15a6029862e8933 0xdc0f2883301f1 0x19f63108c068c5f)) (q (w 0x2ea237ec1110db5 0xbca161c2c70586 0x9bc39342f381ae 0x1f666178be68eeb) (w 0x1f9e4158abd0705 0x1d0a191c32308c1 0x79436644618c8e 0x20ce5c384a08c8f)))) (q (q (q (w 0x21161f98c8301ed 0x3e2472c26d0e09 0x1e120bec17d0cbe 0x1fcc41286ff0c3a) (w 0x197e16489628c3b 0x1cb43d780c10f0d 0x1ebe22b849c8e5b 0xa7e5e9829f0a85)) (q (w 0x150e2a18c9d01f1 0x1f8a477c16d13f9 0xe4c37d48f596d6 0x2696110820c9347) (w 0x1dc24d3c25504a6 0x9bc40f43f787ee 0xa2c40f49bb8f02 0x260430d49db8f02))) (q (q (w 0x5d453f461b8d02 0x1eea3d1c1510f46 0x27ce39e89f18086 0x1d8248bc9170f35) (w 0x15c0ee476183e6 0x2816025811a93fb 0xf3e22683cf089d 0x27f60ab819d13f9)) (q (w 0x6de28581b70a25 0x2f0a512c3491999 0x81c4114a2f874a 0x31c43dd42a18542) (w 0x28de1a68a5a9467 0x21c251cc03106f1 0x26421d4a3b869a 0x1b7c13e87408877))))) (q (q (q (q (w 0x2b618b80ac9487 0xc0c4ab86011325 0xf941cc863e94af 0x1c2252cc3091442) (w 0x2f4c3c580b917ba 0x296e15c870a8e13 0x173252ec1e506b5 0x26040b24a65830a)) (q (w 0x29a63aa87fd0f4a 0x1212535c9bb059d 0x2b432d4a6d8e12 0x199c16882cf0caa) (w 0x17642eb85d10c46 0x262400a45d18572 0x2e2422b843894e7 0x1b7221cc1a70942))) (q (q (w 0x10ac2044a7584fa 0x25241674a77878e 0x1df63be877e94f7 0x21623bfc4150941) (w 0x15fc1d14a89931a 0x2bb417643a389b2 0xdc0b244d99576 0xedc3f1457f83ca)) (q (w 0x200429c87c69523 0x14e625e84b70faa 0x1f1e36a80370e79 0x1fbe23984a10fdd) (w 0x1fb2400c98310a1 0x110254ac66b108a 0x77c3e14a9d8afe 0x303a3e1c2d3059e)))) (q (q (q (w 0xd2c5034aa1842a 0x163e02b858e940f 0x14d61b183670a69 0x2d22551c099113d) (w 0x2662553c451089a 0x2bac2b449998262 0x2dca557c19901a2 0x162c5d64ab38f42)) (q (w 0x285a2c5c90315ae 0x146c2884ab794ca 0x1c6c2cb8720957b 0x14be29784da957f) (w 0x5e626d8179172d 0xcb6196817b09f9 0x184c16987d914e1 0x14323ecc62b0bc2))) (q (q (w 0x66457441bd837a 0x742286cad50ad2 0xc2454b8b2f0a62 0xd761ae82ec83a3) (w 0x2b0625f80551935 0x36610b8ab101b1 0xd76184889506b9 0x303a44aca21078e)) (q (w 0x12bc4ad4ab18422 0x2b4e5718c1e958f 0x18e240ec5971039 0x69c2508453071e) (w 0x11cc3358765083a 0x78c13c8850883b 0x9f4211822695b3 0x121403983c095b7)))))) (q (q (q (q (q (w 0x2b762398661017e 0x208a1e1c9b10785 0x9cc129481d903a 0x26c620c8a0c9047) (w 0xe1a506c23311b9 0x19cc0094ae38052 0x2bb618c858695d3 0x144a577c1570025)) (q (w 0x10f21cfc39f137a 0xa562428705052a 0x2f045f982110ec1 0x26f64c088908a27) (w 0x18b410283b50a7d 0x1a2c34386890b46 0x2c0d781690a2a 0x2e140e7858d062a))) (q (q (w 0x11d443384410bfe 0x74c1ab84710d22 0xb9452b41af8956 0xdce45d8372840b) (w 0x15ba1dac59f0df1 0x5652c801508be 0x117e01c873f0e39 0x181228ac9ad1039)) (q (w 0x275a316c45308aa 0x1a1e43b82ed0606 0x1e02325c64b06ed 0x31f2344c6f9011e) (w 0x30d424283f9016e 0x23142e4473f87f2 0x22ee04483b48b93 0x1baa11cc4c50471)))) (q (q (q (w 0x118c22544c58172 0x29661d28382935b 0x20722a7c54f1039 0x152c40e45678ace) (w 0xc240138af48a97 0x1e415e85ac95e3 0xb441358269076e 0x233c311825506be)) (q (w 0x1bac2ed85d70b6a 0x4f417780990c42 0x1c7c0ee83870f06 0x9c2e587cf0fc2) (w 0x1d0406b80cb00ae 0x1d6440280d115e2 0x25440ef8291016a 0x12945b0881880f3))) (q (q (w 0x4f4177881d0966 0x163c0ee8af50476 0x20441b58057004e 0x6e4601407980f2) (w 0x187c57582ad173a 0x261440f407980f2 0x7520dcc157100e 0x9ae15682b30f42)) (q (w 0x1b5c38281e7186d 0x1d6440287a9182a 0x232c38e416182c2 0xac40ff87bf02c2) (w 0x15a43a082ad0566 0x4f43c1880715d6 0x5740b68c010db2 0x57603c826b1352))))) (q (q (q (q (w 0x18e40c80630fc1 0x201c3a581511565 0x2c9c41282ad0566 0x2d0c5ce415182ba) (w 0x5760cd8aeb10fa 0xab45ce80231255 0x5760ae819b15d6 0x5dc59681b9164d)) (q (w 0xac40ae8b0502a6 0x22ba0aec19b02a2 0x2d44824161816a 0x5760ae80d10e82) (w 0x5de1e580231431 0x16e42458a351445 0x11d423984511166 0x2c9a0dcc3930df6))) (q (q (w 0x1fc425a859f17ee 0x288c05a80310372 0x5740bb84730b72 0x1b6402987410f7e) (w 0x6640a841778092 0x16e451180b502ee 0x1b643df874108e6 0x12640bbc0530092)) (q (w 0x26412b87828373 0x6e40b085fd0102 0x12436c81770f9e 0x1efc02987410062) (w 0x5de08988ba82c3 0x190440883e11235 0x207425a83b30fbe 0x18140bb878304ae)))) (q (q (q (w 0x3c38f80b50b46 0xde45838a2305de 0x22cc2dc80810fe2 0x2b741c88393071a) (w 0x18c23a84730bfa 0xcd43ac88050f52 0x1d0401888190fc2 0x5840ae87bf00a6)) (q (w 0x18c02486d880c7 0x221436b404980ae 0x22c43e040638f2a 0x586516837482bb) (w 0x5de52285631389 0x6e61a48a811929 0x2072135c6c90f75 0xf2c40e438d9206))) (q (q (w 0x846108881c8723 0x2072109c2131039 0x158440e43b38aba 0x15262a4881c8797) (w 0x20722a6c54d1039 0x14dc25a44af895e 0x151e2a3881c896b 0xf422a0c5411039)) (q (w 0x156c40e43d18a6e 0x15762af881c8ab7 0x20721e3c3c71039 0x14dc1e943c98792) (w 0x87629b821c87a7 0x207210ac2151039 0x14dc259455f9312 0x1586509881c8967))))))) (q (q (q (q (q (q (w 0x20722b1c9dd1039 0x14dc51e4569948a 0x17f6524881c8b5b 0x2072364ca411039) (w 0x1a8c40e46eb9082 0x1a9e353881c8d47 0x29f23d4ca471039 0x2b2440e47cf8a6e)) (q (w 0x240e562881c9083 0x2072482cabb1039 0x14dc59b491b9646 0x262629b8a84930b) (w 0x2c9a4eec9f91039 0x14dc22249f98a6e 0x226e44d881c888b 0x2072509cb831039))) (q (q (w 0x110c40e4a2d975e 0x27664ec881c8887 0x207243fc87f1039 0x2a7c40e4a3594fe) (w 0x29065e7881c947b 0x207223ec47d1039 0x2f9440e432b8656 0x15ee2bd881c948b)) (q (w 0x2072501ca031039 0x293c40e4a47984a 0x293e607881c9493 0x207253ecad71039) (w 0x30ac40e4a7f96e2 0x2a7e63d881c950b 0x207239bc5370e6d 0x32bc40e49c5938a)))) (q (q (q (w 0x126629b84989567 0x207234ac5370d29 0x2d7c40e4abb968a 0x8ae29b822a958b) (w 0x207225dc5370975 0x14dc19943af875e 0x21c6438881c8667 0x2072075c0eb1039)) (q (w 0xda440e456f8ade 0x26a64d4881c86d3 0x2072564cb2d1039 0x14dc3984a8f951e) (w 0x8ee11d881c8e63 0x299a12bc2571039 0x14dc55a4a678a6e 0x279e29b89e6956b))) (q (q (w 0x20721e7c537079d 0x29cc40e4a3b9476 0xa8629b82a094e7 0x207251bca371039) (w 0x162c40e47a38f46 0x2ac6558881c8b17 0x207226cc4d91039 0x14dc29c4ac7958e)) (q (w 0x225644a881c8a73 0x207253bca771039 0x14dc3f74aa19542 0xe7e29b839e8fdf) (w 0x2072289c5131039 0x5440e45378b6e 0x5de0bb881c802b 0x1fc22dbc8850f29))))) (q (q (q (q (w 0x91409d47898f12 0x1fca122c3d105d6 0x1f0447a86db0916 0xe443fc850c85d7) (w 0xf460688b2913f2 0x2d0c5d4858b0375 0x27e4029887d15f2 0xd3a3fcc19915d6)) (q (w 0x12fc17481fd03a2 0x2abc5bf8af912e6 0x41c59487f907a2 0xab4074802b058a) (w 0x1fdc0cc805301a2 0x66415682b100a6 0x1ebc31340e981a2 0x14344038c4518ee))) (q (q (w 0x16544ea8abf12e6 0xacc074865f058e 0x6641568aeb07a2 0x23f404e80d100a6) (w 0x7c40f6813a81d3 0x14c0ce8af883db 0xb1e06388fa83e3 0x239a174c10d0769)) (q (w 0xa4474434f8b36 0x94a1e8c0591316 0x23ec04084bf9142 0x4f442881df172a) (w 0x189c4f68b728c4f 0x1ebe2ea88508c4f 0x1be23fccb290f01 0x27442887f904da)))) (q (q (q (w 0x81c3cb47f991f6 0x1e5e040809d0dca 0x201e0ef80e900c5 0xacc20782450811) (w 0x1b9c1a786d70872 0x2e540ef88070986 0xb1c17480d3004a 0x9b409e87970206)) (q (w 0x2bf426d8a9704ce 0x91c10e80530c4e 0x943fc421d81d2 0x4f45b981dd03be) (w 0x81c27688a104aa 0x17543728053043a 0x28404e808104da 0x30ca10ec62701d2))) (q (q (w 0x12ac2824245804a 0x10543f042e988ea 0x1ec32a434f8fa6 0x1fc438f8457116e) (w 0x1ee3cc88050eb2 0x136e3c984a50f21 0x3ea057c5c9015d 0xc449a40fb9196)) (q (w 0x1e345a981a689db 0x156634c85588a0b 0x28422e4c2070f59 0x168c31646279126) (w 0x25c25081a70622 0x153234cc6270126 0x175435646e583fe 0xd061a088708dcf)))))) (q (q (q (q (q (w 0x14023c8cbed1505 0x9bc167479792da 0x1dfc3c4871e8ff3 0x63c60147898df6) (w 0x201e4738888831f 0x22c240ec26f107d 0x2fd4127483f8172 0x2cc430a48a184a2)) (q (w 0xc861908b2a9197 0x127a372c5510dc9 0x3444fc4935876e 0x1e5445b871a92db) (w 0x275647180f6916f 0x1da24b2c9650d99 0x41c44049ed8102 0x2b5e1db8618955f))) (q (q (w 0x253e3c2894f0dfd 0x23aa2dfc4650b7d 0x165c09c81370266 0xe9439e41338ffe) (w 0x8ec19983d2826f 0x224c1dc413986d6 0x123c3978741082a 0xe9639983ad0102)) (q (w 0xd7c1778137047d 0xeb439781c3119e 0x47209bc3a50102 0xe9609b809f12ee) (w 0x10141d283a90ec5 0x52209bc73d026e 0x816099820510f2 0xe021d2c8770ec5)))) (q (q (q (w 0xe1a247c04b10ee 0x2041fc472f90ae 0xfe23b1c031026e 0x1d8c1c347ff806e) (w 0x209e06088268ec7 0x21e636586c30c8a 0x25040e2827505a5 0x2b740e9803d0c46)) (q (w 0x12ac1fc875315b2 0x1b2c43c86d30476 0x1aec36883490696 0xcbc1b586cf0d8a) (w 0x225235dc3ad0ffe 0x1ffe26389e71386 0x21e2449c1e5127d 0x4f412e88930562))) (q (q (w 0xd2401480270ffe 0xe1419783ad0d76 0x4dc200809f0ec6 0x209c41b46bb8102) (w 0xacc15386c3104f 0xe62449c6cb0dae 0x1144078811d07d2 0xeb41e081f90e12)) (q (w 0x2b4a10dc21b0266 0x38404382790066 0x110431585e105a6 0x1f54376878b056e) (w 0xa9c10d879f0e9a 0xe1400e86d70566 0x77c0ee825d1126 0xd24014802703b2))))) (q (q (q (q (w 0xcbc04f86bb142e 0x2041d681370ec6 0x6fa019c7630046 0x4ec291806911f2) (w 0x99c14082850b2a 0xea43ff806d0266 0x96c2008385074e 0xd2c19f80330096)) (q (w 0x1d8c0148763003a 0x24744f2805e837f 0x7fc0e186930a7e 0x10041d687ff04be) (w 0x209c3ca421b878e 0x86c12e82b10fba 0x21dc1d483ad0102 0xcbc09b8385074e))) (q (q (w 0xd24019804b037e 0x1d8c01380290696 0x2fe41fc40338266 0x1f4c413878c837f) (w 0x86c0898a6c8437 0x13e412d85810432 0x244c48781dd0c3e 0x4dc05283ad0102)) (q (w 0xf341f382e515ee 0xa419780330272 0x61455c421b8046 0xf043ed878b0e1e) (w 0x1c242ec88b91212 0x17ec43c425b8c4a 0x96c07881110566 0x74013821b142e)))) (q (q (q (w 0xeb4040832f0696 0xfa459f8137014a 0x86e0198139079a 0x96e50b876d0c89) (w 0x86c536811115ea 0xcc05280810272 0x4cc2474033826e 0xcc1a48762826f)) (q (w 0xbbc1d6889e8067 0x86e2028081180e 0x1f1c07040338066 0x97e50b873d0eda) (w 0xee213ccb9b1049 0xcc054428193aa 0xf1c10289c08153 0x2b2c2a542858062))) (q (q (w 0x10140408284854f 0xd2c1c342858152 0xa160548405050a 0x1cba247cc8d0909) (w 0x8fa27cc7430696 0x20427c8597125e 0x100420282850b5a 0x2a420283370152)) (q (w 0x1954417866e850b 0x7c22684510fda 0xe244ae8031068e 0xf141a381491366) (w 0x2a42028081050a 0x2bd412f42858266 0x10140408149026e 0xd2409980a9078a))))))))) (q (q (q (q (q (q (q (q (w 0xcde57181dc84bf 0xd1e3bb88270ee1 0x74402b8ae31805 0x2be20e8c4b51666) (w 0x57c02b84f995c6 0x2ccc0af41d183a2 0x9c0888a6d13f2 0x744497804b070e)) (q (w 0xcc04080a3047e 0x16b414284b51632 0x97c0548401080a 0x74602b833682bf) (w 0x16e432281110c49 0x28c0e88a1708e6 0x97c2028b190102 0x57e01980a902be))) (q (q (w 0x121405a802914cd 0x57c1fc8031070e 0x2a420280330102 0x1c5c4d3415f9632) (w 0x1d7401b803d0d8a 0x746148858f142e 0x4ec36d815310c9 0x3c416082c9058a)) (q (w 0x18fc4c587ff003a 0xfe4309803103a2 0x4cc0658441090a 0x2c6420080810222) (w 0xcc05180a9080a 0x184c0e8415382be 0x746220848507f2 0x54c08d81330749)))) (q (q (q (w 0x2a4202815f078e 0xb0615989b882a7 0xcc05180b102a5 0x54e16082ac8163) (w 0x2a641c0858f0052 0x151c15742c18196 0x7444c588cb0052 0xd8c23b82c90cbe)) (q (w 0x32c1e382050582 0xabe08888570266 0xd8c09b8a9903a1 0x2c41578479067e) (w 0xf1c58c825f0102 0x28c054840502be 0x2040df40b18066 0x191427c8a16837f))) (q (q (w 0x11cc1fc85b90062 0x251c14c81d283a3 0x165412a825307ee 0x1214220848f0c26) (w 0x4f41a38a970952 0xd743ff832f0652 0x131c1d6805715ea 0x4cc1e3887703a2)) (q (w 0x2c40df887704b6 0xa1412f84010102 0x10140af83c71632 0xce09980330152) (w 0x2a420284a7047d 0x10144f540338066 0x129c0198055070a 0x245c48989b88153))))) (q (q (q (q (w 0xf34087810905ca 0x16642cf8ca70272 0x2a601980a90142 0x2c601980a1180d) (w 0x76c0c781571075 0x2a625380a882bf 0x57e02c815f11d1 0x6fe09982350799)) (q (w 0xb9417387f51225 0x4e42e5815f037e 0x28405480591436 0x2a5431441d18066) (w 0x267c45b87dc846b 0x8d412dc2d11192 0x6d42c889170712 0xeb401581a10a4a))) (q (q (w 0x28409c8a170162 0x2a41f283e7073a 0xf240e880670136 0x4cc019810710ee) (w 0x7e442287d280cf 0x188c314865d0cd6 0xe2448b8b6304b6 0x1e34464835a846b)) (q (w 0x1ec3f0425f8152 0x8d42ca825f0efe 0xeb455f8067065e 0x4e41c48a170162) (w 0x26c05481070142 0x21dc1e481d10066 0x32fc1e940678266 0x21dc1f280a100ce)))) (q (q (q (w 0x1e32033c1330066 0x199c12d80f70572 0xfac32c86530c56 0x2774177859510d2) (w 0x2e7c1e98abf070e 0x204033827b0696 0x74450b80b1075a 0xe7405081390712)) (q (w 0xcc04d80a9020e 0x19e01980ff0266 0x24bc1e680d3037d 0xcc05080a900ce) (w 0xfaa033c03300aa 0x227a03dc0f711c6 0x2041c280ff85de 0x19c02a80b1075a))) (q (q (w 0x165464140678066 0x7461c480f712fa 0xfac11ac59b12f9 0x19ac0e8838505de) (w 0xeb431186290ca6 0xfa45ac425b80aa 0xe0c1e68b3f003a 0x97e02a8ca7131a)) (q (w 0xeb42cd88690771 0x97c0e886670ca6 0x79412d82d10566 0x259414041d180b6) (w 0x96e1d683890752 0x196c5b181070db5 0x21a41f586530cce 0xe1417785970b36)))))) (q (q (q (q (q (w 0xeb4040825b194e 0x19c058809b0152 0x280a12dc03300aa 0xd24258821907a6) (w 0x1ea12fc387116a 0x14c412f82ef046a 0x6fc17289130712 0x172c261815f0276)) (q (w 0x74450b8a1b05c2 0x26c05483ad0102 0x4e402a80670162 0x4cc12d80330142) (w 0x19e0548067115a 0x1ee03383f3014d 0xa4c2aa81e90be9 0x13043d78705087a))) (q (q (w 0x1f9448e86ad03a6 0x1de43f586ef04da 0x87430a40b18fe2 0x12d4366859b0162) (w 0x8141c283c70752 0x1014453834b0fda 0xdac3bc807b180e 0x2a401983ad0102)) (q (w 0x29a03dc32f00ce 0x3c45a640b180ce 0x19541598b4f08ae 0x188c33382cf01ee) (w 0xf14013801d0ea6 0xe244ab83e907ca 0x2c420286010266 0x1752058c07b0b36)))) (q (q (q (w 0x2c603380b10b36 0x94c2ea8595129d 0x16d43c082890102 0x2be450b41398386) (w 0xcc02a80670272 0xca43fa83d08273 0x19520afca971666 0x252422882530c12)) (q (w 0x1f44b8894d01e2 0x7f408f8acf051a 0x1541e889731332 0x14020dfc3c70712) (w 0x1d4c0b78623129a 0x6fc50b81591302 0x15041e388950d0e 0x1ffc09e815f096a))) (q (q (w 0x20409c84c71532 0x15420080670152 0x7401481330066 0x1ec1a58027067e) (w 0x7603380a70162 0x1b5c0fc80dd0781 0x1c4423981e50cc2 0x1e22033c7d30d9a)) (q (w 0x21ac5b184970b2a 0x195c17783b9047e 0x19e239889f00ce 0x285c11f8a8d11d1) (w 0xeb444f806705de 0x2a4040810b020a 0xa41e68c07065e 0xd24019801d013a))))) (q (q (q (q (w 0x86c0808386803b 0x21d200ec033003a 0xce09984030856 0x10c2033c13305d9) (w 0x4cc44e407b8266 0x2c609988de8153 0x266a06ec1330731 0x4cc43a41018266)) (q (w 0x56609985688273 0x10ba09dc1330275 0x4cc414415f8266 0x6fe0998a8082df) (w 0x2c4a0e8c1331081 0x4cc43941fd8266 0x87609989668437 0x25aa11ac13312dd))) (q (q (w 0x4cc585423f8266 0x97e099895684b7 0x110a140c1331755 0x4cc4c742858266) (w 0xb060998a44855f 0x2a6a176c1331959 0x4cc0a443298266 0xcfe099874a8293)) (q (w 0x15ba1a3c13319a5 0x4cc4d043818266 0xe7609988528733 0x21da1d2c1330d35) (w 0x4cc49243d18266 0xf9e0998a2887a7 0x1f9a0c8c1330321 0x4cc52b43e98266)))) (q (q (q (w 0x10060998a2487d7 0x235a201c1330ec1 0x4cc13d442f8266 0x10c609984d884f7) (w 0x52221c1330a19 0x4cc0bb40158266 0x11de0998aba82ef 0x6e223cc1330a25)) (q (w 0x4cc0f641b98266 0x4ce099842c83db 0xf0a216c08f1045 0x243444f83d500ee) (w 0xfe4242803f05ea 0x5860b0837680ef 0x32421bbc24b10a1 0x1eaa1e1ca21003a))) (q (q (w 0x57c1e143d58b2e 0x19c1f78a3a891f 0x12bc3648a51145a 0x2a40408486892f) (w 0xf561ea87a48153 0x2a2261c4af07a5 0x2aca054c4510712 0xae414e44d98142)) (q (w 0xf0c0b785c6853b 0xf0c55a89d289f3 0xf0c21381388a03 0x16640dd41398612) (w 0x562213c4af0c2a 0x147c2ce81d105ca 0x15242a782391296 0x14543758173095e))))))) (q (q (q (q (q (q (w 0x252c0e84239871a 0xf1c558813b0b3a 0x1bac0b984af05ca 0x74621382390a2a) (w 0x102c279825d054d 0x7441e6806709de 0xe342de84310472 0x109c3758515095e)) (q (w 0x13f417189dc83a3 0x280c52486a709de 0xa43d481b70422 0x1bac0b984af03a2) (w 0x5620b9c4270a2a 0xc1c1e685990b3a 0x5cc25785bd00ce 0x13f41a58a1283a3))) (q (q (w 0x167c11cc527025e 0x16f453e838d078e 0x167425781d105ca 0x9743c88a3c854f) (w 0x4bc2048b9709fa 0xe342cf85270472 0xb942de843114fa 0x167425781d10d4e)) (q (w 0x1ea20e8c599054e 0x277211cc1d10052 0x1664173825d8b3e 0xa9e0e882390a12) (w 0x12bc09882111505 0xe345b481b6871b 0xfc21c6c4af1592 0xc8c27e81790262)))) (q (q (q (w 0x2dba0bcc4af071a 0x5e42b38a7f0262 0xc2c20281bb033e 0x19c28c859d02b2) (w 0x14242cc8173095e 0x56615381d10472 0x14242cc82e304b9 0x19a0b9c1d10472)) (q (w 0x5cc0ac84af162e 0x21fa0acc2a70472 0x15542c340e581ca 0x1fca0b9c5770aea) (w 0xf140334179822e 0x2d0c575813a8377 0xaba0cdc19b10fa 0xb641dc41bb8376))) (q (q (w 0x9544d28be683a3 0xf542f086130c42 0x97627a8ac88473 0x27ea153c28b0f09) (w 0xb661ea845508a6 0xbbc1848635180d 0x78411185b28647 0x107421e870515b2)) (q (w 0xee61ea826d099e 0xf36033843109b9 0xfc60d384570fb9 0xf3428e83450f51) (w 0xe32213c4af0bfa 0x2e6226ec2170f3a 0x67426e85670262 0xf3417185bd06c2))))) (q (q (q (q (w 0x13762578a3d078e 0x10c41e683c70811 0xd8464c84dc879b 0xd861e684af0a32) (w 0x1ac26ec5070c35 0x4ec1c68ca302f6 0x285c257895f0ace 0x220c2a1417b96f6)) (q (w 0x9143dd8043039e 0x152c09e8a630486 0x5ec0988211172e 0x14641b0889716f6) (w 0x257c00d8a73142e 0x67c3d483651412 0x94014819d032e 0xf342de817f05ce))) (q (q (w 0x280c09d417b895e 0x2dea121c4af1402 0x5c4081806b09ba 0x256c09d825d02da) (w 0x1e2a0b6c4af12be 0x1c244f9829f02fa 0x3645bd8b63122e 0x5b41d9854b0206)) (q (w 0xd941218a3d075a 0x29cc2858a170a32 0x6740cb819f0436 0x256c4af801b068a) (w 0x12bc1e685bd02fe 0x2904213817b02b2 0x36625783cd0b7a 0x5b63a9862314d5)))) (q (q (q (w 0x1061ea80410b45 0x21220b8c3d51829 0x73c0bdc17f0526 0x1c41118adf0082) (w 0x94c127828b03fe 0x1e04144881f1376 0x16d43dd87fd0eaa 0xacc23a88bf0386)) (q (w 0xacc0bd404182da 0x1c2d1417b83fe 0x1c4406817b0d2e 0x2b7c14489bb04a6) (w 0x70c2da85290446 0x70414587fd02da 0xf543aa881f0f02 0x301c025821a82f7))) (q (q (w 0x1e041fc8a710102 0x16aa0bec4730b72 0x94c1278c150446 0x26040f1817d038e) (w 0x5b414585b503c2 0x1e043aa87fd0386 0xf540bd89bb103e 0x5f6040821a82db)) (q (w 0x2b642d94197980e 0x1d543fe83d5083a 0x1e5a121c7ed0df2 0x1e0434485951292) (w 0x17cc0a74245951e 0x1074267858d011a 0x2cc0ff82450c4e 0x1c6c21b873d0192)))))) (q (q (q (q (q (w 0xaf40d288210f2a 0x1ff409482b703c2 0xacc26386f90f96 0x942046c3d51952) (w 0x2a3c3c08689015e 0x10dc39e80c915ae 0x8b4117871b0f2a 0x9d415d82b50446)) (q (w 0x1254654808d0486 0x23615986f90f96 0x214401e81c70471 0x2be04c83f90882) (w 0x4a6111822f15ad 0x104c05f800b1461 0x189c1fc8485113e 0x27120d2c3d5076e))) (q (q (w 0xb4a0bbc1770796 0xcd41b9837900ba 0x110431584751166 0x49c62d875080bb) (w 0x105c07b41278242 0x8e613e8888845b 0x69c1c78c150c59 0x1aaa121c3d50942)) (q (w 0x1abc128424587aa 0x9d64618a4c84bb 0xeaa149c3d117f5 0xdfc203804b0202) (w 0x220432d4101870e 0x27cc12183f8853f 0x103c3fe87550e7a 0x69a1a2c36b0f02)))) (q (q (q (w 0x285c1a2840f155e 0x273c11343618fba 0x1be413683610daa 0x285c3c0840f0fda) (w 0xfc438d422786d6 0x1f741a28227020a 0x89e50b840f0fda 0xd161e184330e6d)) (q (w 0x29f425780270741 0x16dc3824361833e 0x16e40e2876686f3 0x1cf423980630b9a) (w 0xe362db871b0f2a 0x1843b343a1816a 0x16e410181a302ce 0x15142e6837900c6))) (q (q (w 0x1ff43aa8473090a 0x16dc38d87950e7a 0x9242a2406187aa 0x16dc3ca848506f2) (w 0x1ad41b884a080c7 0x1fb44cf865a8757 0x188c4468a168767 0x1821e5c7530082)) (q (w 0x204249406191b6 0x104e2558814879b 0x151220bc981099d 0x107605d863b10da) (w 0xa7e3f6899f053d 0x109e1ea8a9d142d 0x1e54283820704b9 0x1cf44f9876e886f))))) (q (q (q (q (w 0x196c11282d889bb 0xc4435086670aea 0x216c46a85db0bae 0x26ec04c86210922) (w 0x124640f87810ffa 0x196c112831905b1 0x1a8433385750aee 0x216c12e85db0bae)) (q (w 0xf544a04319810e 0xe1ea800289df 0x16c2279c3d50b5d 0xf5422e44f587aa) (w 0x13f61ea863288bb 0x18e2284c3d50c09 0xf542f3450b87aa 0x144e1ea85a28a1b))) (q (q (w 0x2b8228ac3d50b4d 0xf5416e451d87aa 0x61e1ea818685bb 0x19c228fc3d50cc9) (w 0xf5460e452387aa 0x8361ea820c8a4b 0x592062c3d50189 0xf54212416587aa)) (q (w 0x10461ea8410884b 0x2d721cac3d50729 0xf54056452787aa 0x14a61ea85d0815b) (w 0x15fa2a0c3d51539 0xf540d7454387aa 0x15261ea862c835f 0x1da2aac3d50d31)))) (q (q (q (w 0x344221407787aa 0x285c14484be87ab 0x6ac0f544438f02 0x1c745d388510446) (w 0x51c0a180e90e7a 0x1ff412982510886 0x16e43dd880d0eaa 0x184c3a9862308e6)) (q (w 0x9463c0826d0882 0x152c410855b0081 0x93c26881ff0952 0xbbc0748a170512) (w 0x204044840b0e7a 0x1e04406826d04a2 0x70c33a84410c26 0x39607289a884a3))) (q (q (w 0x121225fc0d70581 0xa342c044d18102 0xe0444783ef025e 0x207c221815f0b2a) (w 0xacc076826d093a 0x25e45498aeb0df2 0x265c3f680e9013a 0x114425f80810656)) (q (w 0x26a43c083910896 0x2b12146c0d71482 0x242c50b8aeb03da 0x1ec36a840705de) (w 0xa3439e80a30186 0xd2422889a90f76 0x265c0408a41065e 0x35c25f844f0896)))))))) (q (q (q (q (q (q (q (w 0x2b52061c3910fda 0x8c50b82f30fee 0xbbc3dd890b1482 0x4cc1cc84071206) (w 0x113c22589ad065e 0x21741c880c30b7e 0x5412841ed8102 0x265c37c81330692)) (q (w 0x34404e895315ce 0xe440f6873d0142 0xd200ac4bf0186 0x11cc20b85b9021e) (w 0x5ea01ac6f90f02 0x8ec2c78a1713c6 0x285a061c36b0786 0x41c32f81ed93e6))) (q (q (w 0x22044e788210de6 0x11cc32083730c92 0x1f7418680d9102a 0x1eec17787ed002a) (w 0x14b420583ad0186 0x220432042518812 0x285c159881512c6 0x10431587f90796)) (q (w 0x17c22087811376 0x278c3dd87dd103e 0x30c3f68251060e 0x14b42058409075a) (w 0x95c11340c3802a 0x1c6c41080cb0cbe 0x14b43f6801507e2 0x89e3dd80c3081e)))) (q (q (q (w 0x15c39e816d142d 0x86c4e983c71582 0x163c50b425190de 0x8ec128817b051b) (w 0x30c4f1822706d6 0xdac11d858e8187 0x153c1778c5882f7 0x95421981ff080e)) (q (w 0x26ec2da86750df2 0x110c14481c304da 0x204406817b142e 0x8ec3c080c3003a) (w 0x5b439e417b86d6 0x8ec0618433013a 0x89e0bd83c306d6 0x25ec47b857d103d))) (q (q (w 0x94c2a6813d0aa2 0x70c21e85b503fe 0x1be413683c3081e 0x740408a17044e) (w 0xdac11d87810186 0x15c019422782f6 0xf0c11380e90146 0x30c1b5823b02f6)) (q (w 0x10fc372843c8147 0x21c41e870482f7 0x11cc21e85b903fe 0x1e0406180811376) (w 0x89e4f180e90e7a 0xeb4112820d0781 0x5ee21e817b087e 0x89433d831b0ae5))))) (q (q (q (q (w 0x1d603a820d09ea 0x1d426e809d0069 0x56440a833502f6 0x207c3ee82910eaa) (w 0x1a842398661087a 0x4fc0a28443098e 0x540e185b504a6 0x30c04080a30f76)) (q (w 0x89c50b87811376 0x1be404e873c806b 0x1d63f683b90926 0x1f743aa87fd006a) (w 0x1e040618081002a 0x28c3dd8227142e 0x1d543fe8074806b 0x30c04080150fba))) (q (q (w 0x1eec1138a170f02 0x5601a859d0146 0x540c680a1137d 0x5606180810146) (w 0x3aa01ac19f0b15 0x3341e740758456 0x1f2c39e809300c2 0xc40258a688147)) (q (w 0xbbc57a8387142e 0x1cf41a480a30d6a 0x30e19987cb0882 0x4fe05a80cd0719) (w 0xeec4cf811100c1 0xe1c1c182ef074e 0x28c39286d50096 0x233c16d873d0186)))) (q (q (q (w 0x1f2c22085e10386 0x1212030c3490666 0x12c41581b911b6 0xd2439e87250daa) (w 0x20422085e10666 0x1fb2051c061003a 0x112437c84a3045a 0x329c069809b0712)) (q (w 0x199c030801d0146 0x1861a487cb0ea6 0x34c16d801d089d 0x4fc22740a38692) (w 0x28c1b5823b0692 0x172c1d08a168187 0xdac11d80a3019a 0x97c1c1413f8722))) (q (q (w 0xf241a4801f027e 0x209420a86cc827f 0x1b5c46781e501ce 0x245c50b8c070386) (w 0x166c18284010732 0x11341b5823b04b6 0xbbc11883ad0abe 0x15c22783c90292)) (q (w 0x1d9a0a2c349046a 0x1c0c2a0417b8eda 0x1502112c6bd0e26 0x89e361878f0e8e) (w 0x1c020bdc22502f6 0x5ec35f872914ba 0xa5c168417b942e 0x1b3400986d8844b)))))) (q (q (q (q (q (w 0x3e2115c1e50b36 0x16e431585ff044a 0x89c116c4730882 0xdac11d87430456) (w 0x5ec232846f142e 0x8d40188057028a 0x28c1b5823b0462 0x6820a2c349089a)) (q (w 0xac427806b0366 0xa4c09b802d064a 0xb61a4804b07a2 0x1cf20d0c3490469) (w 0x15c50b844114d2 0x8ec01681a10062 0x113c1e4814506d6 0x682016c0a30692))) (q (q (w 0xb6051802d140a 0x12c4c18c670bf1 0x281c11a8a170062 0x19c489891706ce) (w 0xb4142821d0802 0x5142af836b0476 0xd24226844f0792 0x12c02b817a805b)) (q (w 0xb423281a10062 0xdac11d8349089a 0xd24415402d8146 0x271a0a2c02d003e) (w 0x5ee016813f1636 0x12c45cf8119055d 0x7c0bd80670d46 0x3344e381450732)))) (q (q (q (w 0x466051802d027e 0x9448780c3142d 0xb409f801f0232 0x1cec31786d28187) (w 0x1eb43bf878c82f7 0x8c42cd882502f6 0xfbc2a681ff0186 0x301c1c4836300ce)) (q (w 0x243c4c58383142e 0xe6448b811914fa 0x4fc4e38145047e 0x2d401280cd003e) (w 0xdac11d80a3005a 0x14c41c1402d8692 0x55c02b88ab16e6 0xbbc26a81b88187))) (q (q (w 0x159452c8c0704f2 0xc44f384e114c2 0x16344488721027a 0x195c2ff81e506b6) (w 0xb40c284730882 0x206c1a480c3142e 0x1b6c3cd802d096a 0xf8c0fe40c38462)) (q (w 0x46618483c3040a 0xb408c83330185 0xfcc24483ce8187 0x177209fc02d0692) (w 0x51650b86bf03ca 0x51407080811309 0x11cc22085b90bfe 0xb4018805500ae))))) (q (q (q (q (w 0x1bba0a2c0c30462 0x10ac07b87f10472 0x1e320bdc40f02be 0x6ce39989e91276) (w 0x6ca077c0ef0df5 0x102404080ef0142 0x1104335862b02f6 0xf140dc83c508e6)) (q (w 0xe0c1c4825f0736 0x4fc603899314b2 0x3be0a283490186 0x23b409784fb1251) (w 0x6ec15682b1111e 0x8d400e81bf0042 0x28642cd844d1326 0x30c077833301ae))) (q (q (w 0x1d0a061c02d0692 0x245c50b86db0c5e 0xf3c05a80cd0b96 0x28c25981190666) (w 0xd2411880c307a6 0x1e845ca40c3805a 0x2d4061838c81df 0x245c0778a1701a6)) (q (w 0x1e543ab871a81df 0x15c50b89810e7a 0x30c018804b00aa 0xf3a077c0ef0342) (w 0x744c241198692 0xb41a4844f027f 0x5ee02b8234828b 0x6ce07780cd0692)))) (q (q (q (w 0x6e417183030201 0x3340a241018692 0x33408c802c8373 0xd1408e411981de) (w 0xf8c52980dd096a 0x171c080804b00aa 0x4644c583c309f2 0xd2407781b30372)) (q (w 0x54a06ec0c3005a 0x30c11a804b0042 0x12e06e80d70692 0x1ccc3a787e5084d) (w 0x12a061c05f0d9a 0xd2406e80d702f6 0x102c0af80c28097 0x118c49383eb026e))) (q (q (w 0x23bc033834709f2 0x22f4272844d003a 0xccc06b8a19067e 0x12c051802d0692) (w 0x113427c81448147 0x28c0168349079e 0xe1419384068187 0x37622280b10606)) (q (w 0x262c06e813f088d 0x28c025802d0692 0x182061c0c3003e 0x30c0258a170b2e) (w 0xd6c55f404b805a 0x12cc09e83d309b6 0x2e5448781dd03be 0x8d41778025019a))))))) (q (q (q (q (w 0x28c025805715ea 0x46a016c349005a 0x34c066838307a2 0x24ba025c34900ae) (w 0x12041c1804b144e 0xe0c253834900ae 0x1882025c34900ae 0x8d2030c0990d6e)) (q (w 0x12e1a480570096 0x2742051c8e101cd 0xf140a4837f0712 0xb541a4844d08a2) (w 0x11cc2dc89ee8187 0xd1c181840114ce 0x84018802d0186 0xd242af81a100aa))) (q (q (w 0x30e1a4844f078a 0xc406ec09907f1 0x23840d340ef8f02 0x524177859b12c2) (w 0xb540d0803101de 0x11441d680c3180e 0xd24227844d07ca 0x3743bc40ef805a)) (q (w 0xb540d0803101de 0x3be01680c3180e 0x1ccc0d38415177d 0xb540d0805501de) (w 0x113422880c3180e 0xdc07d40c38692 0x2a605486cd09ee 0x8c405486fb0e65)))) (q (q (q (w 0x85c0408135125a 0x14dc22882af03fe 0x21c41c88a1f08ce 0xfa41c48365159e) (w 0x14442c18b9f0966 0x285c016834907a6 0x7c01280b50096 0x2a606180d301ae)) (q (w 0x1b4c38b84a50da1 0x11cc2dc874310aa 0x97c48d83c5047e 0x20ac1c1887b05de) (w 0xb41a48231070e 0x34c06b801f016a 0x285c05484b10186 0x172436140ef8096))) (q (q (w 0x3e442a875d0da6 0x3ee50b84730b72 0x16e404c875d01f1 0x301c239873f0203) (w 0x2d401680fb1236 0x12c406180d7019a 0x4660258a170152 0x1c1c3b881df06b5)) (q (w 0xc3c192809900d6 0xf241e88137090a 0xd2448d8c07147a 0x6400f80cd016a) (w 0x35c05484b10232 0xcc02d0186 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,220454363217926),(2,3033037474736217297269997036726999103628779534),(8,12416573609),(9,126456119107681),(10,131955825270898),(12,1035948324710924319),(14,14161666199),(22,14698537143),(25,8006855315719552426126),(26,1139539913844678770),(32,9150666050928169631791),(34,132506923425937),(36,1116995523670302840),(37,14698537135),(38,1085463728873529489),(46,3948013102775342137361),(47,1117024664419754081),(48,3210102802481504575514),(49,8855274910676873895962),(50,65288783350142316842197135),(51,14228750536),(54,1117024664420090039),(58,986391685038006431),(59,282281462117727569246540783638),(60,9150517408498885935224),(61,119311441690777),(65,109412029908202684592807978),(67,157232243359766),(69,12618117929806504124441),(70,4868350297857690343914609190608943),(81,6937198170416098758192057817808950),(84,129208053096655),(86,386577386038335467288713041540026365878298),(87,34457595853725325345546271),(88,139103053766856),(89,1139513522008613021),(97,14698537114),(98,1825612476385536330874805383479311),(103,1139531115805499549),(108,1058472920454709362),(110,47832447049742),(111,132506923163803),(112,157232243326990),(113,16174759994),(114,842273747042017394),(115,1540279456911474758),(116,118210050777247),(117,103366643867762),(119,132506587979983),(123,193520556769360),(124,157232243359758),(125,579412160151568597247408201754),(126,1558296054712582170),(127,109407246106646),(128,1062207566251764245318999425047),(147,1612415116274950179),(148,517963990765641781),(150,14905419600110310195234),(153,1013431426891849943),(156,1040455223410811022),(157,12081004712),(160,131952066830360),(166,10847144907794660253702),(167,10847144912192706764806),(168,74961887160650264221007992),(172,1058472921126355058),(173,1085481322938507406),(174,1135020358949396506),(176,55497297290311987246705503494408912910),(178,130869909538296972991258638),(182,9150666038282174193695),(183,14832836817),(184,1751930493898842135),(185,62476170258210127769589112657001414690),(187,9150643533480057020530),(188,138548733943904),(190,1040449725315268631),(195,2140029502325308669958),(196,1342130966160048171),(197,1342130966965354539),(198,131953946189999),(199,113811266068653),(200,72844680538322124993282214),(203,1040445322906222615),(205,1058448728514576526),(210,2332729673507765141262236760924182),(211,6510313560),(214,15100985398),(215,19109863487005265641663488428377161762),(216,16644972664),(219,1058470170803470504),(222,9298240006267967348906),(223,121510733349021),(225,420),(228,1441254696841199672),(232,465522895184273126349768142905644115214342),(233,58830449360938),(235,792729752825872427),(245,247603725700719154157431570448),(246,1080977171944816655),(248,1058472368484507807),(251,131953543487662),(252,1558296054712647754),(253,129204361674911),(258,1085485721925050566),(261,11289920813158069854226),(262,4206118886174890352646),(264,100617462112370),(265,102816485367922),(266,102816619585650),(268,136354878382177),(269,1040449725315334286),(271,175929980952593),(274,96725207668329623993933838),(276,1540279456911376406),(278,265738769448296462),(283,132506923425967),(285,102816619053134),(287,1139531116342493384),(289,2028481148239097785172451578339351),(290,247614305093061503704348508178),(296,5030631862747944185731426236416114),(299,842273745968218226),(300,846816880043695580120248672326),(302,2066283061724846440470),(303,132505379938511),(309,1080977169930641423),(314,1040449724912812182),(316,1135043460573347929),(317,1058466322848104590),(320,842273747646120104),(325,8120623152),(326,1035941726299537454),(330,265743168031678486),(334,1414162721943052317),(335,106394327572168925619912856),(336,94909974516707936260407322),(337,851283145722814619),(339,138550679904304),(351,247606446115881701997610811420),(352,986406526230118514),(353,1139535512979595432),(355,96217939026070),(358,1585333595798208599),(363,16617195862012337906097615151594356742),(364,289712427268423716297037643828),(366,19109802627395240610011181250073182242),(368,132503433502889),(372,517973337956999210),(373,827020117203354897943815651342),(374,1040449725315408022),(376,436896997912944662),(377,120409074057391),(381,11745411121),(382,12027664488512367419398),(383,12027736546106405347334),(384,12027736550504451858438),(396,164715609117155299606559870837244756705302),(398,12765628834750780792858),(399,1040418382992457758),(400,127008157278374),(401,8523328116583991533599),(404,986399382491603098),(406,136355549880457),(408,3579060201952221806617),(411,932353986262253710),(412,1486246157188956235),(414,1058460275534569670),(415,1139513522344231066),(416,8670960626972464095346),(423,9150593986729276547159),(425,53332421484570),(429,3959816221),(430,69823399137573463825432678),(431,1540278906820018198),(432,9298240006268302876786),(436,127243907139973097386860582),(442,1504246261309063182),(443,30239791308823),(444,131953878859832),(445,1585333595798167632),(446,120960977576123),(448,69823546729544850863652978),(454,8855274911783163650074),(456,120410953375858),(458,14315123814493300858897),(460,123709890977992),(462,1139513522344231071),(463,581894387828566615445524963443),(465,1080990919330308294),(466,98967926169768),(469,3579064714900919205903),(471,968376736504078450),(472,94904624852840169098043423),(473,12987588814961758109788),(474,15100739608),(476,2028481148238765635688335702958102),(478,8892339543313627709486),(479,12470404365078758055954),(480,1558295504352788506),(481,127008090284239),(483,118211795902578),(484,120410819158130),(486,83018429882399),(487,986405979695562867),(489,129207784661199),(490,12550791327),(495,1139528365683449910),(499,824257699667894444),(500,1067469673812541582),(502,1135043460975747169),(507,1116994974383554617),(508,2080555022),(509,1771099121151404851214),(510,252227969492369422),(511,2066283061724846407694),(513,132503232192687),(520,15052993577442018517068),(521,1080992561147732067),(526,96720817753091287584038941),(528,264946674421302480245042307086),(530,297135835857889432578000748568),(534,11437526309087280939033),(535,8523382166934332252302),(536,1058472920589369458),(539,594277112176858269408718741526),(540,8043708243432174264408),(541,10551929455768729018397),(542,30790016974870),(543,66528238829624),(544,432),(545,8855473083362115518486),(558,30226576990133590396829724),(559,827030392408698227366784393233),(560,1134993977180282895),(568,416),(569,428),(570,424),(571,1139513522344288370),(572,8892371076209278574706),(573,517946396431958042),(574,986407080079573106),(576,132505044115611),(577,106394770402106483938173015),(578,2080587798),(579,3579082725447916797974),(581,12322861933837510909966),(582,1288079525166702606),(583,1121523315238363340),(584,41210936098281900725735429453853745178),(585,43433863667734),(587,8892389116448727556210),(588,986405978688839795),(589,827009236169709322316370542671),(590,544988887400284185),(591,846849518089030855946956030024),(592,6510280784),(594,517972787932479526),(598,549957784193497929607120731413282958934050),(599,129208120270962),(600,15705358563),(601,15436898419),(602,15705333875),(605,8523413677836462268531),(608,63779392733266),(609,1058472920723611762),(610,27505128679287941501263894),(612,963870386419859479),(615,3691380761),(616,10133692442),(620,986406528176349298),(627,13208413748962376736809),(628,1621353597059530792),(629,1621361843598065704),(630,113812741693455),(631,264949393471234821048244518918),(633,222653386473478),(634,224852409729030),(638,1824012830304206920),(640,8523377664983972364403),(642,8265123232005696979002),(643,1080983769818849307),(644,1747451636638908488),(645,1837523629186318408),(646,1769969634775760968),(647,11437526324480443850790),(649,213857293451270),(650,216056316706822),(651,2064609),(654,14942272545964605792262),(655,299613227610234533879222730786),(657,14942074387581001416719),(658,14351832620417824284678),(659,23575750736072334194630662),(660,710607809274381357424711016474),(661,1288072927291629590),(662,1966305),(663,1085494518957351078),(665,86445796998759650079006742),(666,1085495068377850032),(668,1666451723256750181),(672,450385803542257681),(673,15975330753636013957137),(674,32989308665882),(675,124808731189362),(676,14315123814493904920648),(678,134154512908402),(679,124258908258418),(682,2332724721747608004249687077175327),(683,129207382007967),(684,120906233092572646318964786),(686,139104664330354),(688,9298276030116244635762),(689,1058448729051447410),(696,206716307021912),(700,27808651491857247890653213),(701,9298176929482153582706),(706,481918149437308975),(707,31738066224962816346259490),(713,463901001410535438),(722,16175022170),(724,1135026963334258715),(725,14315123789751604543522),(729,15089887040847405711394),(730,3449143),(731,131953878859837),(732,3514655),(733,3547451),(736,1116992773749702686),(737,1085463728604979342),(738,3514641),(739,1040449725382910154),(740,4243233054552609906714),(745,3514653),(746,136351656902713),(747,3383583),(751,72543814313632103021019278),(752,3547423),(753,1117024664017354841),(754,14794739135668052885538),(756,3187015),(757,175925820260381),(758,3186983),(766,1139534964968824946),(767,3547439),(769,9150593984536695742522),(774,1139531116342124698),(777,3547447),(778,1040455772025569454),(779,517946946456313882),(780,63779392602162),(782,113648325319804157141647476),(784,1288077325875011610),(787,517963990832963606),(789,3547457),(792,3318091),(795,102266997989527),(797,175925820325917),(801,1139539913509396685),(803,1008885487811043375),(804,3514703),(805,1945599024791339022),(806,106394770402106484475428961),(809,3383639),(811,3514711),(813,193520556802136),(816,3514715),(817,916177787583101432530488442964),(820,66527433523256),(821,3514721),(822,1441218404903411729),(825,1040432681274695830),(826,3449191),(827,11585073225236054728730),(828,1765468785135386664),(830,1288147144863375386),(831,3416427),(832,927828394320977935),(833,3481963),(834,104576031436796394391986205),(836,1080963976328306711),(837,4021732510230617849890),(838,16174530590),(839,11437373169657520209951),(840,3416435),(841,3449203),(842,8486484176836486152307),(843,463901001343385614),(846,129208053096635),(848,3449209),(851,124259109585010),(852,129205234262175),(854,3758481425),(856,3247018808625449877526),(857,50031738740758),(858,48384350666774),(860,8597218666330316988586),(875,491568),(883,1116992773346942993),(889,100954161428869262558674958),(890,9150621011629736509529),(891,371),(893,6510313552),(894,138549002444816),(898,491576),(902,117270269065076169429549090),(906,203417369329699),(907,8486322008206566809616),(917,8523382168583667310797),(918,8043708259925788049435),(920,8670811987840037240947),(923,74962256293718162583183475),(937,413),(942,6715398548333900587023),(943,409871001766641678),(946,1585320401255915597),(947,1288061931101593614),(948,15975704609030874193934),(949,1540340479873966102),(950,287),(954,819742001720664094),(958,8634112154473641828406),(959,66526963753040),(976,1450044),(977,8670811988390866919538),(979,74962256293718160435437736),(980,1062978720179503218),(982,481917599077490714),(983,136351656902704),(986,1548336),(990,10588822942266880737311),(993,11806979151805337927736),(995,1080950781651574799),(996,11437499272096421175334),(998,3948013091778682150929),(999,990912328907784307),(1003,1860035030454681622),(1004,1950106471165779999),(1007,1040455772025577647),(1015,67707889642668919230169110),(1019,76169300311222052193534094),(1020,175929981108279),(1021,15827824379233628250182),(1024,131953073455160),(1025,12765664862997775466522),(1027,96723216163139477241561184),(1029,1117016410699268112),(1031,9150638968851158327395),(1035,355817359065563153),(1038,544999333566054455),(1045,113813011112078),(1046,131956496080912),(1048,1058466873409683663),(1049,1135020365459497048),(1050,1117024664016846937),(1051,1288079525166702614),(1052,4746638492149973699033488326787119),(1055,409870999954382877),(1057,16980508768),(1059,131956496130072),(1061,1080966172868272179),(1062,2892063),(1064,458800),(1066,1288055334031802385),(1068,113810125045910),(1069,3579064711049407315990),(1071,3383611),(1072,1085494515534741673),(1073,72538648572195291275821096),(1075,3481959),(1079,74962256293718162583183510),(1080,990912328974811250),(1085,1035945575932575886),(1087,846779546565165170),(1088,1080983767806124125),(1090,131951864815675),(1091,16980066362),(1093,1080956830509482038),(1096,11142315338119512449038),(1099,968374535870169230),(1100,1396182408629731366),(1101,9298276030114432434290),(1104,767611684168065468537604784168),(1105,102266998014131),(1106,2629947),(1108,47832447049754),(1109,1044962122311065775),(1110,16175071328),(1111,2080587790),(1112,43433863667738),(1113,3481935),(1116,3416379),(1117,1013393482733314071),(1119,3481903),(1120,7600896314770914394139),(1122,3383607),(1123,8892339564757392293904),(1124,8265082711149895884847),(1126,1558361475654434842),(1128,53332421509149),(1129,1080947481573531735),(1130,3209985700644520189978),(1132,2312442301262406305528384630046738),(1133,1080966175754780699),(1134,1040432131183337622),(1136,9150593984536427307062),(1138,4026982425),(1139,1117015865104793657),(1144,1008893737436971032),(1145,12617998514),(1146,1135035763588194379),(1148,1548344),(1149,96217939001494),(1150,102816082550934),(1151,7018293144695921571928420030791706),(1152,932341340804694166),(1154,1058472920589443186),(1155,50031738830877),(1156,3416411),(1158,463919145969901590),(1159,1040432130981970062),(1160,1040443126635159694),(1161,7896143326083057901743),(1162,117277610963816738579562513),(1163,138550948626493),(1164,8633787858466026315806),(1165,8338914727845095194738),(1166,8634112177563386011744),(1167,122105197404644304371384354),(1168,50031738740750),(1169,96725502816238651771805737),(1173,129206173802669),(1175,1080987070167130256),(1176,1135028614817284268),(1177,3039543),(1178,6937391256114866212516770131591240),(1179,102816753819802),(1180,9298167940976408625341),(1182,12322780866295170981919),(1185,13208332681418425950255),(1186,11142315338119445266446),(1188,136349642858551),(1189,1085496717980573866),(1192,96768768688283),(1194,120402764980251),(1196,842273747780182166),(1197,15772434587),(1199,15772434575),(1204,1058448728581857422),(1206,842273197621764211),(1209,96218677321870),(1210,846779546095444138),(1212,986391134678106271),(1214,1117015867252736089),(1215,8080367511959618904086),(1216,131951059410991),(1218,8486340044054076768371),(1219,972895730905194646),(1220,837770147146154099),(1221,1040449725315760270),(1222,13960339611),(1224,1630427866859126826),(1226,118211594494102),(1227,120410617782426),(1228,131953543487632),(1230,1040455773099507878),(1231,1080987070233772121),(1233,53332488609809),(1236,842273747041992818),(1237,1103503417425625244),(1239,1139539913039519898),(1240,12618117929805699014681),(1242,1080957378722119729),(1243,1116992772810154000),(1245,136355549462585),(1246,91282754466637057448337422),(1250,1099007517198532722),(1251,14765744338),(1252,131951059501103),(1253,986391685037965471),(1254,7505387856700126030729720984199195),(1255,1080987069696835665),(1257,1040449725517127830),(1259,936862535235395729),(1260,1099002566443196530),(1261,136355549462576),(1263,1085494518957400233),(1264,1585333595798102089),(1265,2040048),(1266,249),(1270,15975704552955713871886),(1271,10552672619533146750990),(1272,1080977163420950543),(1273,1080977170870165519),(1274,8523413693231168676015),(1275,8486331036855090659496),(1276,842273197621723251),(1278,1058472919918108847),(1279,1040455771153162409),(1283,129758144364751),(1284,129207784571087),(1285,108203104088588605979025455),(1286,8523229028602338467990),(1287,1058472918307430542),(1288,12618090910408166268950),(1290,175929981108249),(1291,1425454),(1292,120410617757883),(1293,8670902060383414247575),(1294,15839617250),(1295,8670983144970466771151),(1297,1288072926217846801),(1299,113811198795921),(1301,16174923854),(1303,132506252337323),(1305,1080990368231252039),(1306,842274297670320242),(1307,1058466323385000050),(1308,1504280895925338182),(1310,1017928976990388338),(1311,1085494518957662409),(1312,120410953048178),(1313,1116979579207491614),(1315,9335110974215340597362),(1317,972895730301067417),(1319,1017933376915914866),(1320,1085496717980950733),(1321,129207382007965),(1322,13318999609771288756258),(1325,927827290380279867),(1326,32438747373585),(1327,129207382007995),(1328,127008761258150),(1329,1135043461982617789),(1330,481918149437284378),(1331,842273197286178931),(1335,129205234262173),(1336,1288077325875011598),(1338,702645112874147868),(1339,968391028141899890),(1340,120960977158219),(1341,1441288230401441847),(1342,1058472919582457970),(1346,968374537346556018),(1347,1085496717980852429),(1348,114363102126230),(1349,4243215057748501389391),(1351,846779546565034098),(1352,1135026960583024723),(1353,986391685037899935),(1355,1044962122311327951),(1356,127008023118031),(1359,1058472919582482546),(1360,8338910223695779127410),(1361,391858252256043039),(1362,28723388447),(1363,9298068826046585380957),(1364,127006881923177),(1365,129206576603278),(1366,10551947485560669921311),(1368,8338910223695510675570),(1370,119861331779699),(1371,783685163061567514),(1372,1414162721406165018),(1374,1085496716369961130),(1375,1277980),(1377,12618090910408166268998),(1379,129208119681138),(1380,1058473471284396146),(1382,16980033590),(1383,1490998),(1384,57128644878783260614418486),(1386,103366643802266),(1388,3154452505),(1389,4464548958985185861649),(1390,50032745373715),(1391,14315123789751940145186),(1393,113812742430862),(1394,14905419600110645796898),(1396,6789226074074258546785),(1397,102816485294234),(1398,31738066265495212992593954),(1399,824254950284402785),(1405,282280555164959807612756787240),(1414,16979836958),(1418,120407194779790),(1420,1294366),(1422,96218408771726),(1423,1835104),(1431,1040455773166624934),(1433,8523413693780991590574),(1434,1666447868322136114),(1440,1523770),(1441,842269349196808334),(1444,1135026963334570077),(1445,1008893738108059706),(1447,9150566928848098377817),(1457,1135030266030686301),(1462,9150639005135377129515),(1465,11812593830),(1466,132501755133982),(1469,1058472916629209118),(1475,1135020365459497041),(1482,11812593819),(1485,1135030265761964121),(1488,846818694760842776950768074774),(1489,13355924648408021327914),(1492,124806650757288),(1497,129207314825403),(1501,1040432130981970075),(1504,1040432681274720431),(1505,13960339627),(1507,11437499272096421175318),(1508,8375664084311025746090),(1510,9150593952648576835612),(1515,8265123242997524987979),(1517,8633913996085943459883),(1520,9150620988537844391975),(1529,127005875372207),(1531,9150666051479267631279),(1534,129204428857489),(1539,1753174),(1541,53330340937759),(1542,1085496717511073962),(1545,792729753094307879),(1549,123323642009937538569273382),(1556,1116992773615460380),(1558,96768164479022),(1569,1085496717980688557),(1571,11807033199946923212847),(1573,1080983767805583387),(1582,1117005969499996217),(1583,138555108565047),(1587,1080992565912002603),(1588,10552672637127211859982),(1593,9150512885652569923662),(1596,9150422813660022513722),(1599,1135043455740551257),(1606,1135026965347295259),(1612,129207784521915),(1618,65289853522526062416937096),(1621,129206576603295),(1625,9150512881256066572303),(1626,10551974491763392094230),(1630,120960977551519),(1643,87421510402193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f6c3838ab90ee1 0x11042dd80cd016a 0x2a401680c301ae 0x1e5208cc04b142e) (w 0xae430b411b8b92 0x46408d87930e32 0x285c06680b50032 0x35c05480ef0096)) (q (w 0x34c077873d0186 0x8fc3a140198186 0x12a437b853f075a 0x1724103873b07a6) (w 0x20ac05a804b142e 0x7c1a4802d0e4e 0x30c06b80d30e52 0xc7c15c8a648153))) (q (q (w 0x285c38087290152 0x35c06680b50096 0x2a6061801901a6 0x10bc23981010909) (w 0x262c60380b50096 0x30c00f83490032 0x206a077c0a9005a 0x69c3c641018f5a)) (q (w 0x228c2c081010c06 0x5bc1f7854d03fe 0x271c26984510732 0x3bc1e4823f147a) (w 0x35c05a804b142e 0x262c1c183871056 0xd2453e802d003e 0x3be00c80c3004a)))) (q (q (q (w 0xe9c32b85950145 0xeb403080fb08e6 0x20ac05a804b047e 0x2a41c382ef0706) (w 0xd2400c898b180e 0x35c077802d003e 0x22a43c240a38186 0x301c05480b50146)) (q (w 0x7c1a480191316 0x1fca051c02d0186 0x20c450f8451090e 0x26403083ad047e) (w 0xe1c177882b016a 0x301c05483830712 0x9428883e91316 0x30c00f83490146))) (q (q (w 0x1d7445740618032 0xf7c25040a3874e 0x18405187790f0a 0x262c1c183890152) (w 0x30c05a801f0032 0x661a4802d0096 0xe3c11781ab0b0d 0x10fc3348c0b10a2)) (q (w 0x1f443ad802d8efe 0x112a025c78504de 0x6a40c340618722 0x28e19a8ba30a06) (w 0x2a60f2803b0395 0xf3412b80b51161 0x1102061c79b0476 0x30c50b40ef82ca))))) (q (q (q (q (w 0x99c47c80ea8187 0x99c38240fb8f36 0x30e14880c28203 0x12c447a88cd0a9d) (w 0x188c16881df12d2 0x17642eb87e31212 0x2d404382f3003e 0x2040cc82b31352)) (q (w 0x85413080eb1782 0x8ec14880fb0186 0x30e14880fa803f 0x166c4128aa70939) (w 0x1b6c083810f0fe6 0xa450b88171042 0x1bfc158817f0332 0x3ac04d82b301a2))) (q (q (w 0x1d0c11d80c304c2 0x170a00fc215003e 0x1afa028c15700a2 0x236c1c640c3822a) (w 0x21408286f881f7 0x16ac0b885130e7a 0x1ff43ca85b7056a 0x92424241198eaa)) (q (w 0x22421b411b8a8a 0x23540cb411d84da 0x141c3ca8207086e 0x4de5d481b6826b) (w 0x26c209fc1af05d1 0x1e020a2c6f91466 0xc5c21241499096 0x57e506867282a7)))) (q (q (q (w 0x59633b88a50ff1 0x19ac4f081710a91 0x2b20b7c75b1012 0x1bec60586d70ba6) (w 0x2e40bdcaa5034e 0xdd41aa86fa8173 0x61e23986490716 0x1f720d0cbf3142d)) (q (w 0x106c28441a98de6 0x7aa0d7c1710486 0x226415a82b702c6 0x285a0d9c7f90516) (w 0x8cc2a641b79162 0x145431e41b9847a 0x86c01983c28377 0x7f618380668067))) (q (q (w 0xd0210bc3430651 0x2ad4206421d837e 0x5d41d242278816 0x285a0bac1db03ba) (w 0x74203404d809a 0x1acc3b281ae803b 0x25fa0edc7530cce 0x2fc242422b816a)) (q (w 0x2400584a4817f 0x7be0f78a168013 0x273a118c0d7067d 0x2d0c50b4233820e) (w 0x8e61d583f8846b 0x176c18c86a10ae1 0x285a11ec8370182 0x66c50b41c98392)))))) (q (q (q (q (q (w 0x926426865a8337 0x96e55285550ff5 0xc44005835903a1 0x12141fc81a70cae) (w 0x1fbc3e984730d6a 0x2e313874d0faa 0x15220e8c13d04a5 0x2b0c18889350bd2)) (q (w 0x11cc0d384a10cae 0xa2627985f0850b 0x2f1c12a8271029a 0x5362208613040e) (w 0x13d2138c4bb0f4d 0xd4c2088093012e 0x542049c285034a 0x1b1a149c19901ae))) (q (q (w 0x2ab43cd42978a82 0x73a157c7e30f0a 0x23fa090c1230242 0x77c16841238c42) (w 0xb6e0ba867285ab 0xc62179c26f0529 0x2b3a182c09904de 0x105411c430d8132)) (q (w 0x204403b87be861f 0x1ef453840778eb2 0x7660ec8a16862f 0xb6a18cc5711009) (w 0x3f20afc15702be 0x18ea07ec6fb06de 0x245c38242db84fa 0x11e42cb82670637)))) (q (q (q (w 0x204018815e863f 0x11cc2dc848501f2 0xc9406080e2864b 0x81c0d943278b4a) (w 0x20940b787848367 0x16e407c848501fa 0x165c64687f308e6 0x3f619384711212)) (q (w 0x1d7a0b7c40f08bd 0x20740a74327801e 0x17bc2748553056a 0x145433d850b15be) (w 0x78c00684f50a26 0xce4007893c8653 0xa64256863109e6 0x18dc44d4299839e))) (q (q (w 0x298418584af01b2 0x12bc0ab84790fbe 0x285c0218c688657 0x165c23985b901fa) (w 0x3f62cf85a501e6 0x5f20fac1f517e5 0x231c1c1417d8062 0x200c38a832f0126)) (q (w 0x86c6038539076e 0x1a440408031006e 0x11c435989211212 0x285a199c0c1098e) (w 0x1cb419cc32502ba 0xc9219fc0fd01e6 0xccc3cd4341991a 0xcfc07e8341142e))))) (q (q (q (q (w 0x2482199c59f0b2e 0x5f63cd86b302fa 0x1f040be82af180d 0x165c19984730b72) (w 0xadc48f417d81fa 0x144c2798915043e 0x1ec12f833c855f 0x181a199c6ff0856)) (q (w 0x88c105c20b0a46 0x88c038820a867b 0x3f43e0420b8d66 0x2a7c09b40fd8b2e) (w 0xf0c257834b1562 0x12bc4ef8a870862 0x15c571890e8447 0x18ac17d82d2867f))) (q (q (w 0x232441c42fb82ae 0xf1c4e9808110b6 0x2a641c483a904be 0xf0c20780c101e6) (w 0xc2419f8a170b3e 0x38c0be80fd0446 0x143409586788683 0x114c22a839705b2)) (q (w 0x15d42bb865b06f6 0x202441282790fe6 0x1b6c33786a50b3e 0x14423c826705f6) (w 0x1232028cc07098e 0xcf453240018002 0x3043ad87ad15ba 0x1b6c1d48383065e)))) (q (q (q (w 0x91c00080310f9a 0x14450b881b098e 0x3f411180e30682 0x1fca028c17d0b2e) (w 0xf1c4e9808110b6 0x103c54c838904be 0x1e6c2cf80c10786 0x3f607e859702fa)) (q (w 0x9e43f983050f09 0x167c06088251012 0x38c0288c070b2e 0x2512028c17d01fa) (w 0x13841c2813d0062 0x4ae184833e81fb 0xc92028c0510b49 0x5f606081b70182))) (q (q (w 0x1eea0dbc08111b9 0xc9450b417d82fa 0x5f43ee425f9162 0x16aa16cc0510f2a) (w 0x107c12142fb82e2 0x26ec21b81db83b6 0x207c3c087550ffa 0xb643ca87bb00a2)) (q (w 0x1f7402887ed00a2 0x1443ca424380a2 0x5f6028817d05b3 0x59437c81131109) (w 0x1e540608781023a 0x207c028824302fa 0x47602887dd00a2 0xc410d8093180d))))))) (q (q (q (q (q (q (w 0xd2c4c5417d8102 0x24840be86b28487 0x1ff4060836b098e 0x301a0bec7ed0eaa) (w 0xc1620784150786 0xb6408e805102f9 0x5f402887dc82fb 0x3ec08a87c682fb)) (q (w 0x3cc4908325142e 0xb640be80fb8182 0x5f602887dd00a2 0x26ec09a80311241) (w 0x47402887810f2a 0x47602887dd02fa 0xc404c8139180d 0x1aca09ac9210d66))) (q (q (w 0x1fb412f878103b6 0x1ff43aa87950f76 0x144283881f0fba 0x5f641688ba8273) (w 0x248435987810072 0x141c3ee813904be 0x4e602887bb0f2a 0x2fda19ec15f142d)) (q (w 0x2040af4341895e 0x20465286f882bf 0x216c19889c5065a 0xbbc482855d1592) (w 0x5544ff8c070bc6 0xe244c5838707d2 0x257c54f87a9026e 0x12bc523834b1412)))) (q (q (q (w 0x57c35841378fda 0x301c2f182ef00ae 0x57e283812b067e 0x1eb4532820b0001) (w 0x4dc40a815f142e 0x1e543aa85071042 0x4740288247098e 0x3ec3ca40018272)) (q (w 0x1443ee80510002 0x8f404082508003 0x1fb440f83c3081e 0x178c24840fb8f02) (w 0x1fb44dd80fb180e 0x409c811d00a2 0x6b207dc2d90182 0x4e416c80fb026a))) (q (q (w 0x602887dd0002 0xe44d189550915 0x1e1c3c686c304be 0x262201cc4730c92) (w 0xc4507405182ae 0x3ee028808107f2 0x192405e83290531 0x17fc09083f908e6)) (q (w 0x22c40f081e30882 0x1b3c08ec9e1030e 0x79436686c70db2 0x3ec50b8681045a) (w 0x11c433386910072 0x10d426380f30ea6 0x47201cc00109fe 0x1d4c33387c11012))))) (q (q (q (q (w 0x11042ff862b044a 0x47602187c081f7 0x3ee08e80fb0fe5 0x7d450b85970672) (w 0x11c434880e30362 0x421a84c70072 0xa9c412403989fe 0x4de27985f6826b)) (q (w 0x19240b741398312 0x110423984a10bc2 0x12b449988a082bf 0x2540b7c4f30be2) (w 0x79c0f483ff0122 0x202436d820704de 0x62626387850eb6 0x20920f3c1bf14a5))) (q (q (w 0x38c2cb81350312 0x3cc23084ff0072 0x6262cb87c10b2e 0x20143ac85410db1) (w 0x11c434880fa83d3 0x1d2414b40fb9162 0x6240f480fb0f66 0x10d426380e30b2e)) (q (w 0x79a0c4c4ff0002 0x204603872104ea 0x2f1c347829d027a 0x188c462885f1132) (w 0x79e137820705a6 0x27840b9811118fd 0x1844462866b0d3e 0xad40f581630f92)))) (q (q (q (w 0x9bc02d84c7056e 0x2dc39088090eb6 0x58c0d1816e8223 0x22645e3829b001a) (w 0x1fe431188c510be 0x13fc26380bd0222 0x20243ad826f040e 0x22e409c82a08223)) (q (w 0x7ac0b187c90c16 0xadc15a8091012a 0x79c088816504ba 0x16c27f875b1012) (w 0x3ec3c2826f040e 0x165c41284ff086a 0x401c818901c6 0x1fcc2cb87c1098e))) (q (q (w 0x16e3ca80398b2e 0x236c088c46f14a5 0xe4000813981e6 0x446088888482df) (w 0x21c2eb862305a2 0x285c0ab89890102 0x402d816f1162 0x22c40d0416f8072)) (q (w 0x40b781df0272 0x4440b2416f8072 0x207c00087810272 0x1eec02d803902de) (w 0xe42d0405b8072 0x2d412f403980b6 0xb4292870c80b7 0x1a7c2ff83190242)))))) (q (q (q (q (q (w 0x110404b81e303c2 0x8e4458822d0ea6 0x285c088c4150086 0x2d0426381b10656) (w 0x42cb8497180e 0xc3c41241398072 0x125c6038139061a 0x4e601c80010b2e)) (q (w 0x301a0b7c5fd0701 0x190c218816f0222 0x285c00084af098e 0xe440f85a10682) (w 0x207a0b7c1391682 0x246c603830d061e 0x12bc000813902de 0x239c38240398072))) (q (q (w 0x1fb401c88ac8273 0x28ac3dd40398072 0xe600080190072 0x11320b7c4630f35) (w 0x16e3c3816f00b6 0x97a0b7c59f0071 0x11943dd8abf016e 0x945dd41898002)) (q (w 0x285c45887ba804b 0x62422680b5004a 0x401c816f00b6 0x16e0b78794804b) (w 0x96000834d0049 0x2afc20580b709a1 0xe642328133060e 0x5943c041338002)))) (q (q (q (w 0x294c55f8917016e 0x16c09985990002 0x940b7881f0072 0x36c10480c480b7) (w 0xc6c24283f9087a 0x1dc41fb80990b32 0x31621a87470f0e 0x36e3c0809905e5)) (q (w 0x207c02d8c07018a 0xe4000802502de 0x207c17981ac80b7 0x301c186859f0f2a) (w 0x16c01284af1236 0x400c80390002 0x2f401f814c804b 0x2c451f86028073))) (q (q (w 0x12d43c6879b034e 0x10c4f7405b88a2 0x77c5f98a170f82 0x3cc23986d70b72) (w 0x97a062c597122e 0x5ea099c0f311b6 0x1ec438588c114b6 0x3cc09987b30e92)) (q (w 0x31622880c50f2a 0xb34470843b0e3d 0x199c2dc8807034e 0x301c3a984730c46) (w 0x2dc33b87848267 0x110438285bb1852 0x28fc0a6c0b1122e 0x9425a805b0266))))) (q (q (q (q (w 0x16e062800108a2 0x1c7c38580390e0d 0x12141fc85330e2a 0x101c04083ad196a) (w 0x1a4c23985b90816 0xc1c0a640398386 0x201c32d840f0072 0x1d4c09986230cce)) (q (w 0x131c062805b0f2a 0x1fca01cc4510002 0x1d4c3338825059a 0x9425a8a3f180e) (w 0x316166881e80b7 0x11bc0df805b1041 0xe622880010072 0x16e1728a3f0f9d))) (q (q (w 0x112c099c4051311 0xc943ef8aef016a 0xa240a7414d896a 0x22440908163001a) (w 0x10c2498945017a 0x91c26380fb04be 0x3ee3e084410bfe 0x11241978a391221)) (q (w 0x2d417781330f62 0xc943ef8157029a 0x10d441280fb142e 0x401c84b50b2e) (w 0x4ce01284730c92 0x3ec50b830b0fbd 0x165c21a8133104a 0x401280e3096a)))) (q (q (q (w 0x9425a800100b6 0xe4c0af40398072 0x1d6c40481b280b7 0xb7c33140fb8f0a) (w 0xca432784bd096e 0x61c00680bd0006 0x124c4a288b10242 0x278402d80fb0086)) (q (w 0x16d43a986670c46 0x11042ff81c30d26 0x1e6c3f982a707e6 0x165c3e0881b104a) (w 0xe40008435098e 0xe4c07d4003804a 0x1d4c31181110efe 0x1e6c3f981c30b6a))) (q (q (w 0x301c2cb87c1104a 0xe26380390006 0x1ff440a83291289 0x8b40908187017a) (w 0x10c12f849313c2 0x199c22085ff098e 0x1e543f687bb0ea6 0x12d41388a17103e)) (q (w 0x2282006c003004a 0x16ac2f685251162 0xadc15a809502c6 0xa2c3fc82950f92) (w 0x1ff43c089bb0292 0x1d4c31187bb0eaa 0x207c3ca81c30b6a 0xe2638003001a)))))))) (q (q (q (q (q (q (q (w 0xc006c0190001 0xe60d8881e8007 0x2dc15c811b0c75 0xb0202dc7530c46) (w 0x6e4147809f019a 0x461c884790022 0x20420782490a55 0x11a423689950702)) (q (w 0xe444e38451037e 0xb0404f86dc817b 0x1c1405a80b704fa 0x42cb891704be) (w 0x3ee5a080390006 0x230452d8325156d 0x9407980fb0f72 0x31cc32d40259682))) (q (q (w 0x184333809f08a2 0x2f406687530582 0x40128011142e 0x1dfa008c8ad0006) (w 0x960fa8597170e 0x285c2cb81110f81 0x301c5a084c7004a 0x4645680390022)) (q (w 0x2c423383210701 0x961c889c708d6 0x112c4bf8547036d 0x69c1928451016a) (w 0x2fdc0128c07082a 0x1144294402582ae 0x1c6c46d89c70ece 0x3cc02187550ffa)))) (q (q (q (w 0x11bc4e340bd8f76 0xe4405e80fb8722 0x301c08887ba817b 0x131c0128a17017a) (w 0xe400185a10002 0x443f680111682 0x103c2c386688023 0x11f43e0875b13c2)) (q (w 0x6ac04082b50cd6 0xa9c14a8c0b154a 0x165c012cacf04de 0x12c3e040bd898e) (w 0x301c20a8011098e 0x2f42cb804b8072 0xe4001800101c6 0xb0460340bd8022))) (q (q (w 0x96012804a81c7 0x1e54025c0bd1159 0x2d407d8062817b 0x9bc14a80810582) (w 0x36c6034063959e 0xc00080bd00c6 0x18e02580110072 0x131c03180250f29)) (q (w 0x4401c80030002 0x602587ed0096 0x2001c22b0909 0x2bb43344001801a) (w 0xe20a8002801b 0x2b7a008c59f0001 0x3e411281210a4a 0x62cc8000804b))))) (q (q (q (q (w 0x11cc2dc811d01c1 0x4400088208097 0x115c15c85788003 0xc40eb8a168023) (w 0x30449083b108f6 0x18e22085bb040e 0x1e0205ecc13142d 0x462060c81f0026)) (q (w 0x1f2415b80950286 0x1e044dd87f9052a 0x1d4c311880d0026 0x207c00081c30b6a) (w 0x165c3f688870b2e 0x3ee19b8a1681b7 0x2b7a088c0db0f35 0x1494511411982e2))) (q (q (w 0x58c0a381eb0b56 0x226415a82b70296 0x20243ad82070ff2 0x209415388130f0a) (w 0x188c08883ed0f82 0x16d423985b90ea6 0x1fcc00080db0386 0x248c17d411181b6)) (q (w 0x1fe415082b5056e 0x1acc00982a70f0a 0x1f8c64688090eb6 0x70c2da87530c46) (w 0x1e6c1e984410b76 0x1fcc00084b3104a 0xefa088c11101b6 0xf642d980630ca2)))) (q (q (q (w 0xad415b813d0122 0x10f4347853f0a76 0x1fe43e484e703be 0x1e14153820704de) (w 0x184c33a86930026 0x110425581c30c56 0x2094404875b1036 0x36c088879b1026)) (q (w 0x18e06d87f30002 0x166403140db8b3e 0x141a031c0db1042 0x12c206dcc8d0b2e) (w 0x1842348561146e 0x4c3c241118722 0x301c13c897f0132 0x44605a84950222))) (q (q (w 0x1841d6808b180d 0x44c23286ff0896 0x165c39081110fe6 0xe42398657016e) (w 0x18c06d80b51682 0x183438d40618002 0x2ba44dd408b8722 0x99c13b8025142e)) (q (w 0xc4422e83e1087e 0x25c22583ad01ce 0x11441ac808101ea 0x1dfc166831912fe) (w 0x10d40458c07082a 0x1a7c3338623016e 0x11cc32b85b90ea6 0x2d0401c84410bfe)))))) (q (q (q (q (q (w 0x18403180db016a 0x18441080611086 0x20404c80e2804b 0x2ba4577817480c3) (w 0x2de2cc87b08117 0x2bbc045821104c9 0x285c2cc87ed0117 0xc4242808113e2)) (q (w 0x18c23985b901f2 0x36e01280390b2e 0x1ff43ee81db0f01 0x38e24287bb0eaa) (w 0x39e3c0817d0fd9 0x121423985b91446 0x18843c040b7816e 0x38c05b4111980e))) (q (q (w 0x2d0401c859701b6 0x410c40b7804a 0x149a06dc5971086 0x1e040b68091055e) (w 0x1c1b587550ffa 0x2dc5a080390b2e 0x3e43a98623090a 0x9406d84730b72)) (q (w 0x167c00987f2816f 0xe400080b71042 0xabc37e86fe81b7 0x16c04880890e42) (w 0x1c31180db0f0a 0x1f8c4908753090a 0xe405b88090eb6 0x8fa003cb41004a)))) (q (q (q (w 0xe441608995004e 0xc404581ec816f 0x3e4040881f1086 0x3cc2cb84730b72) (w 0x1fca06dc019090a 0x1f02045c08b0b3e 0x22c50b80430032 0x208407c8031104a)) (q (w 0x11cc24285b90102 0x1c012806301b6 0x165c05b81108117 0x16e40408063000e) (w 0x94045848508e6 0x12c410e807a816f 0xe4448d847d132a 0x2243908c070dfe))) (q (q (w 0x1e6c3c2805b0132 0x22c2428081016e 0x1c01280630002 0x1ec4c380668003) (w 0x962cd8000800f 0x9441085950001 0x16e0668216804b 0xc1c49e80b114f1)) (q (w 0xf140fe406385de 0x1282045c4090816 0x2c619183f909da 0x131c1e1842906b9) (w 0x4f45548668816f 0x22e03d808a819b 0x36e25c84b70999 0xbf2071c3d7034d))))) (q (q (q (q (w 0x26404a80910376 0x82410084ee81e7 0x16d41fc8255007a 0x88410641118386) (w 0x51c01e825504a6 0x1ec00e80068237 0x382003c0670606 0x178430980870236)) (q (w 0xcec1b18870803b 0xd341e740678e56 0x31e4282408781a6 0x103c1e186f481c3) (w 0x4ce63f88328237 0x285a08dc11b12f9 0x75450b4143833a 0x52e0f98a168293))) (q (q (w 0x285a0a6c1dd142d 0x55c50b415f8332 0x14e0298a1682af 0x285a02bc057142d) (w 0x244c50b405980b2 0x5960fd8a1682c7 0x26120b7c973142d 0x27e450b417b8382)) (q (w 0x6260e0861482fb 0x285a0ccc1c11665 0x254450b419d92ea 0x6ae5b98a168343) (w 0x285a0d8c901142d 0x243c50b41b38902 0x6e64558a16836f 0x285a0dfc1c113ed)))) (q (q (q (w 0x23ec50b41d59792 0x76e56a8a1683af 0x285a06fc0df142d 0xb8450b41dd846e) (w 0x7a65fe8a1683cf 0x285a0f5c8fd142d 0x2e5450b41ed8d72 0x7d63fb8a1683e7)) (q (w 0x7da0c6c18d142d 0x218450b41f78382 0x7f65138a1683f7 0x285a103c2a3142d) (w 0x2f0450b420b87ce 0x6460c88a16841b 0x285a108ca1b142d 0x100c50b421793fa))) (q (q (w 0x8863d18a16843b 0x285a112c1c11001 0xf5450b422b93ea 0x5460a88a16845b) (w 0x285a11bc39f142d 0x11dc50b40498092 0x1e603c8a168473 0x285a11ec479142d)) (q (w 0x63c50b423f95de 0x7c60f88a16831f 0x285a074c0e9142d 0xb1c50b424992da) (w 0x97658e8a1684a3 0x285a0e0c1c10885 0xa4c50b417582ea 0x1460288a1684bf))))))) (q (q (q (q (q (q (w 0x285a138c31f142d 0x4ac50b42759222 0x33617780cc8257 0x165c144c0010e79) (w 0xde2147c0010e86 0x1a149c225020e 0x12dc29d400794ee 0x9439e4295897a)) (q (w 0xa5e08586fe804b 0x42437f891711c9 0x10541424299821a 0x50c11b8164850b) (w 0x19ac3264027804e 0x26044ed42378c52 0xa861d489d6853b 0x1562151c4131019))) (q (q (w 0xabe27785e50412 0xb061ac83e10a3d 0x9440d5808103a1 0xa2c1bc861303be) (w 0x91c4dd881f0882 0x1cf414980010e7a 0x165400082471376 0x3344d841d19042)) (q (w 0x16412e81b0819b 0xb1e2cb81d08527 0x13aa16cc59f03a1 0xb1c3cd42df94aa) (w 0xb1c000874285c3 0x69a172c1d10b36 0x187433484a10582 0x245c15a810518fe)))) (q (q (q (w 0x209413787f9056e 0x91c3ad87f31026 0xb1c3a9869f0c46 0x7442cd82e505c2) (w 0xa6616382988583 0x742160c2d90581 0x3425041d18b36 0x245c15a810518fe)) (q (w 0x9bc3fc82a7056e 0x91c3ad87f3104a 0x1d4c31182c1098e 0xa64170828f058e) (w 0x334216400d851e 0x195c220861304e6 0x74400640cd88e6 0x1cca0e8c781001b))) (q (q (w 0x1b40e842738026 0xa9e0068ace8533 0x19ac14d80f70f19 0xb44311862910be) (w 0x83407881ff0566 0x2664497817500fa 0xe24034811f0bbe 0x6c5e181df12fa)) (q (w 0x30b4050809b02fe 0xcf40db825d04ea 0xa2402c82a702ae 0x200a034c5950532) (w 0x1a4c2398661139a 0xedc238867f0386 0x1a6034882080fb 0x2da078c18f0415))))) (q (q (q (q (w 0x1a205bc48f05c6 0x209207bc2890b3a 0xed42cc8abf05b6 0x1e5408484410c56) (w 0x167407b8069021a 0x4c153406980d2 0x45ba80010e82 0x166c03440f780d2)) (q (w 0x1f43f540f781ee 0x8643c6891d0fa6 0x1f6603887b065e 0x3dc10880270361) (w 0x6cc44b4027854e 0x9c2cf801900fa 0x3dc02c82a700d2 0x3c2013c0690b36))) (q (q (w 0x1a40f3813b03de 0x9440fe811e80fb 0x1640508897150a 0x167c00c807d1562) (w 0x3dc03481dd0962 0x85c013c2a7004e 0x14c40b140f1854e 0x6e45978a610356)) (q (w 0x55c03480f1096a 0x292078c2a7004e 0x15c03e833d04fe 0x1a4078812b047a) (w 0x188a02bc027054e 0xbbc4be82d30fae 0x28bc040809b03be 0x5341498c2d01f6)))) (q (q (q (w 0x4ac603805700b2 0x3c411e826702ae 0x166c1538069004e 0xd6c53a402780d2) (w 0x43c3ca8981044a 0x17c3f68109021a 0x207c144802703a2 0xc402789bc80af)) (q (w 0x290c35680c2809f 0x1afa02cc0010226 0xb4436f81e5022e 0x16438082b905b6) (w 0x188c3948741004e 0x1d0413980010ea6 0x166000800d0e4e 0x41c08286e70d81))) (q (q (w 0x2b432d4069801a 0x18ec22b80bb11a2 0x19ac2e982b906b6 0x1f63a9862308e6) (w 0xb6c623810b0dc5 0x1dc403487070572 0x1d4c311800d0f06 0x1c7a02cc059004e)) (q (w 0x864456406980fa 0x167c02c8057014b 0x204544405780ae 0x1b640f281ca80b3) (w 0xcbc4c840c396da 0x61418485c701fa 0x12841c48caa81e3 0x1fb41478057060a)))))) (q (q (q (q (q (w 0x28417640f7903e 0x127a07dc28f00ae 0xe5431185e90ca6 0x9f456d82d3072e) (w 0x41436d86ff03ca 0xedc2298b63020e 0x1d6c40487e305ba 0x13fc263802706d6)) (q (w 0x301c00c828f0b2e 0xa9c02b830501f6 0x3dc2cb87f301ee 0x3ee07b8597104a) (w 0x3ec02b84c30445 0x8a207bc0f7054e 0xe1460382ef00b2 0xe2440a804f01e2))) (q (q (w 0x128432b85ff0cfe 0x1e54239844108e2 0xc1414780f7004e 0x2043b5404f80ae) (w 0x15602a8a89070a 0x19fc1c480f1180e 0x1e6c25086570bfe 0x206c239844108e2)) (q (w 0x9c182804f0b2e 0xe4147805701ee 0x167c2968027963e 0x10644234027804e) (w 0x13e2ca80268073 0x2082013c59b004d 0x3d40d2404f809e 0x9c02740578126)))) (q (q (q (w 0x13e1ed845c804f 0x14602f80a100a1 0x9c25a822b00bd 0x207c11f816480b3) (w 0x940e8805100b2 0x28406981d680a3 0x2844c481570d2a 0x267c4864059804e)) (q (w 0x142049c0810136 0x192a028c7ed13c6 0x28540a040f18ed2 0x11c4c0876881ef) (w 0x1c6a07dc0a10062 0x34c06387dd00fa 0x1d5415380fb112e 0x110401287950ffa))) (q (q (w 0x285437c40c780a2 0x3f6083810b110a 0x1eec406809302f5 0x218a049c027180e) (w 0x784101845b08b2 0x16140b383b305e2 0xde408580810dae 0x41c08188850e36)) (q (w 0x319c05486d5008e 0x1eec04380d3102a 0x17fc3ca87530cce 0x31c0138c070882) (w 0x2722086c02500a2 0x1c6c0838105011a 0x24c08687dd00fa 0x1ff43ca87bb018e))))) (q (q (q (q (w 0x14401282a70eaa 0xcf2028c7ed004e 0x28402f808d80a6 0x273c31580fc8127) (w 0x24c603877f0882 0x1e043ca8027103e 0x24e4f18025001a 0x1082060c00d0181)) (q (w 0x41c4e7898104d6 0x319c19a80110e36 0x136406c87dd102a 0x1e5400687810142) (w 0x2202008c0270f76 0x11c083810301a6 0x9c3bf81a7139e 0x442f18c07103e))) (q (q (w 0x9402880930182 0x1dfc1198378818f 0x31c04d86f904fa 0x207c0608011180e) (w 0x94006878100a2 0x464f180270126 0x1fb2028c0d319ad 0x234c48640118022)) (q (w 0x4f44c480810136 0x28cc0438815094a 0xa240e88059180e 0x207c40680270f76) (w 0x301c01c8a8a8127 0x207c04987dd00b2 0x74414487bb101a 0x107201cc0270022)))) (q (q (q (w 0x24e36586bd0572 0xe6008859d0071 0x75a060c59d0021 0x9f437c80d30136) (w 0x1e0440f810906f2 0x16740128011001a 0x14c4da40c78022 0x1b5c0ef81e90286)) (q (w 0x442cc8109122e 0x15140c18afa81fb 0x2ec48382770782 0x20541688167066a) (w 0x1e543dd87dd103e 0x16dc38d83790ffa 0x1104315800d0212 0x9c07e84730cc2))) (q (q (w 0x4401c8025018e 0x43c01240398182 0x4242db40bb8022 0x2ee00880bb1392) (w 0xde2012c0250072 0x23404d86f904fa 0xa241538109103e 0x4606080250022)) (q (w 0x4400080bb0e79 0x462cd80018182 0x165c0004025851e 0xe410c87f28073) (w 0x19343f94039854e 0x12046c0270cce 0x2a40e684a104ee 0x7941c986ad043e))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c3c386c30076 0x188c23985c5004e 0x1622085ff0ea6 0x2ee3638a5d0e15) (w 0x3060138cb30185 0x92061c5970905 0x8aa063c15702ca 0xa9c06384b500b2)) (q (w 0x16601c8025004e 0x245c382827d052d 0x40128597020e 0x31e0008597104a) (w 0x128437d89e1009d 0x188c33381870bd6 0x1d4c01d81e50726 0x1de43b987830d82))) (q (q (w 0x9c00687710ef6 0x34c5c3849a801b 0x20cc05d8c07081e 0x9c04d81050906) (w 0x22cc3cd87530cce 0x34013813308ea 0x940008597086a 0x165c3f98059018e)) (q (w 0x42c070400d8002 0x1b84378807c809f 0x1f62118b4f179a 0x20243ad85a90159) (w 0xd6c31d81a70df6 0x165c55f8b49122e 0x1d4c2e786230002 0x940068107009e)))) (q (q (q (w 0x1d6403487e0815b 0x2b44564069900a 0x165c04640ad8002 0x2b40128001020a) (w 0x108c00240c78ea6 0xe4c07840058f32 0x24c177803b03ca 0x1f4603809b1496)) (q (w 0x103c3a98623082a 0x9c21c80050176 0x10e400280690077 0x1640128027018e) (w 0x22b405682a7001a 0x167c00040058002 0x232002c011000a 0x165c0838753020a))) (q (q (w 0x302006c0250002 0xee22085ff0076 0xe6000859f0071 0x20404d897d12fd) (w 0x199c241805101a6 0x301c0138b1f0ea6 0x4002859709b2 0x9c2013c025054e)) (q (w 0xa9c0008039000a 0x2ac409d4059801a 0x257c50e88970a36 0x42578ac713be) (w 0x1f2002c025000a 0x20940d3804f0216 0x2d8c00287f30076 0x401c8597001a))))) (q (q (q (q (w 0x1640138025054e 0x600880010b3e 0xa3400040058522 0x460c68000801b) (w 0x1a2a012c69d0001 0xaf40e983570576 0xa8c27382e90ff2 0x203440f871b102a)) (q (w 0x1d4c31187810eaa 0x33a013c47510ce 0x9401380010052 0x26ec0e4402782fe) (w 0x43a986230073 0x188c01380388077 0x9e2d080010ea6 0x201cc17d0001))) (q (q (w 0x83c000404f82be 0x1a6109800080b3 0x203ec1950001 0x35c000408d833e) (w 0x2b606a80008127 0x205dc0d10001 0x32c00040c1854a 0x3260648000818f)) (q (w 0x2065c2a90001 0xaac00040cf855a 0x34e164800081a3 0x62a06ac2b10001) (w 0x85400040d7800a 0x3c60c9800081c3 0x207ec2c50001 0x23cc0004109926e)))) (q (q (q (w 0x4ae2b18000821b 0x2099ca5f0001 0x2b44000414194de 0x57e50c8000829b) (w 0x2d2a0b1ca930001 0x6740004165800a 0x5d611a800082cf 0x20bdc2810001)) (q (w 0x2764000417d9766 0x61643f80008307 0x20c5ca350001 0x754000418d8af6) (w 0x64e00282be831f 0x20cac4990001 0xdf4000419d83b6 0x6ae0f58000833f))) (q (q (w 0x2075c0eb0001 0x326400041b38392 0x6e64d48000836f 0x20e4c39d0001) (w 0x1cc400041cb951e 0x74e354800083a3 0x20eac23b0001 0x81c00041d78586)) (q (w 0x6460c8800083b7 0x20eec2570001 0x2cc00041e794ce 0x7a662180008167) (w 0x20f5c9590001 0x88400041fd9396 0xd601a80008407 0x2103c22d0001)))))) (q (q (q (q (q (w 0xebc000420b9542 0x5460a88000841f 0x2108caeb0001 0x8e400040498092) (w 0x1e603c80008427 0x210ac9790001 0x3a4000407580ea 0x85e124800081d3)) (q (w 0x2072c0e50001 0x14057419b8336 0x87e1b08000815f 0x200fc01f0001) (w 0x140514015802a 0x88612f80008147 0x2362000c2310001 0x1400e4223800a))) (q (q (w 0x760b7813a800b 0x1c4039877d0a7d 0x5d400e40718122 0x278c013401d8422) (w 0x1fb40018076804f 0x10d43c0873d0132 0x9c00a8595180e 0xc405e40038032)) (q (w 0x9e013801480e7 0x1cf203bc2b30ff1 0x1cc12a40bd8c42 0x184c2f0809914e2) (w 0x5be15982d480e7 0x5bc39e80730f01 0x1ce06780d503fe 0x1cc05a80bd0f09)))) (q (q (q (w 0x17843a98623180e 0x13c00180270882 0x203c40840038022 0xacc3d081da804f) (w 0x79a039c0cb01aa 0x24e205ec04f0126 0x11341e485970a6a 0x7640f6802302be)) (q (w 0x1a410e81a102ce 0xc02780bd00e6 0x52411f87f280d3 0x166c2cb804f02a2) (w 0x5ec3da80d080e7 0x1cc0ef81ef0296 0x24c034800300e7 0x1a63fc87808007))) (q (q (w 0x1ddc383814d0171 0x1fe42e087450ef6 0x110431582b301a6 0x543ec8c068127) (w 0x110439e87811376 0x5433e40b98072 0x1eea05ec73d0f02 0x205440687dd0106)) (q (w 0x11d4341817f0286 0x1a52065c00d0006 0x48c2428c070102 0x11cc33084410bc2) (w 0x48c14587268247 0x207c049816703be 0x12cc4ad80cb016a 0x208400180b9001a))))) (q (q (q (q (w 0x11042f080bc8127 0x1fb405c80b50126 0x165c049c8210b2a 0x2f60ff80d08173) (w 0x18ac137804f0365 0x2e43c288250882 0x1e2049c0930b36 0x257c0cd40798026)) (q (w 0x168205cc4b312b6 0x6144ad81d701be 0x50c05c81b90406 0x13c03c40b98126) (w 0x1e4456801080f3 0x105412d40cb8126 0x1c7c063815081a3 0x2064041868502fe))) (q (q (w 0x1d0440887e10f7e 0x11d434184730cc2 0x2e404980030026 0xbe43af40138196) (w 0x1ec456e80a3007e 0x1f4c3f5891d17ae 0x1a0c00987330fd2 0xc05c80cb08ea)) (q (w 0x3ac1098a628007 0xc07081830d4e 0xe04980b90962 0xc009c59b0021) (w 0xfe10b80038126 0x6aa041c4150441 0x301c041897f0102 0x20e00180ad01d2)))) (q (q (q (w 0x20c09c82b30339 0xa041c003015a 0x304527409383e2 0x1dc0a840a38962) (w 0x1d4c311804f033a 0x51205ccacd00ef 0x105421c804d0216 0xc72026c4730cae)) (q (w 0x20643df871f08ae 0x324051804d0fc2 0x198456680b9016a 0xfc0748c0708e6) (w 0xc049800d0106 0x1b344d888f0807f 0xbd4239805d0cae 0x1fc43f587b111ce))) (q (q (w 0xfc3bc87e90fa6 0x20c00180e9180e 0x69a01fc093001a 0x2d8c085804d92fa) (w 0x1dc064848300bb 0x1d4c3338c07159e 0x3a40068083007e 0x3601f87f30006)) (q (w 0xc05680730021 0x25f4313403f801a 0x5940d880810136 0x75403c87d30f8a) (w 0x66a039c0e906d6 0x15ac260407780a6 0x219c1db8a8b0996 0x1fac23a820b0956))))))) (q (q (q (q (q (q (w 0x1fa417a87d30962 0x59403b40798f8a 0x8643f887b100f2 0xc074803f00e6) (w 0x16540fa400d801a 0x13c0538215020a 0x2b40ce80e9162a 0xfe001800d00a6)) (q (w 0x293c029810503e9 0x165405380e9009e 0x3401c819d0356 0xfc0f884b101d2) (w 0xe00180bb0006 0xe00180130019 0xe001859f0a5a 0xd3c47083b71545))) (q (q (w 0x11cc32b8c0704b2 0x4e00a8c06801b 0x7415980690091 0x1104315804f019e) (w 0x1f8c06887f2803b 0xfe13783168073 0x84409d80fd0779 0x167c02781fb019e)) (q (w 0xea00ec003003a 0x7cc00e403b809e 0xee2cb803a803b 0xec00e81df0269) (w 0x14ba008c011003b 0x6440f7820d031e 0x440ab804f0292 0x81c4f28003003a)))) (q (q (q (w 0x1cf40b680408007 0x93a008c5950006 0x208200ec20104d2 0xee2cb80118022) (w 0xa2c00e811904a5 0x1d6c404826f0093 0x51c0e185b5104a 0x1ecc3a48048809f)) (q (w 0x10c0e185b518ba 0xec02780028093 0x2262027c03b1026 0x70c15985b5017a) (w 0x1d043ba81470e0a 0x1e14001804f0e72 0xbec088404f8076 0x1294273813f0302))) (q (q (w 0x1d6c404881b0956 0x51c287847510ce 0x306a029c1c30b6a 0x1c404a816909ea) (w 0x70c34983f90b26 0x11d44338147099a 0x10c0ad87be80d3 0x1a436c82ef0062)) (q (w 0x1d6401385411286 0x11d44338053100a 0xe141d486da804f 0x60416f40538062) (w 0x1a62c9869702d2 0x46008859b009d 0x35a027c31501e5 0x12cc4ad4071826e))))) (q (q (q (q (w 0x16540b640738022 0x250c02784cc80ef 0x11d443387550546 0x166c013404f828e) (w 0x13c00180731026 0x2d445884851026 0x1d0c00180730022 0x20341d4898c804f)) (q (w 0x1292041c7b70da2 0x165c0274093827e 0x121442a88b10106 0xc22085e1016a) (w 0x21440b582ae809f 0x1a4c00481c50516 0x6040e186751416 0x184c0a3801d0126))) (q (q (w 0x3c27940098882 0x9bc44c82530412 0x240e68ae500d2 0x110430985ff003a) (w 0x70c33a8a0b062a 0x1cec48c8147094a 0x13c39c87230e6a 0x1cc0018011004e)) (q (w 0x2401d87848013 0x301c10d87ba8013 0xc424286210102 0x3e22085e10086) (w 0x312c0d281150fd9 0x1dc00140118fba 0x65a013c00313e2 0x11042f084850c42)))) (q (q (q (w 0x1240e3828a8077 0x94a024c0430f7e 0x165c013404f838e 0x1a60cc8002804f) (w 0x13cc00e87fd15c9 0x2540488613039a 0x11042ff812107f2 0x18c0d4401d8006)) (q (w 0x207a031c00305de 0x138c20784330cd2 0x1be403184df0816 0x7409e824b0f76) (w 0x22404084730c92 0x11042f080f9016a 0xfe404c8c0700d2 0x73200ec597096a))) (q (q (w 0x9c00e407386ee 0x2b342cb873d0012 0xd340468510803b 0x1f744d7808a804f) (w 0x39c0c389e1035e 0x2d43fe881f0df2 0x22c40908c0703ca 0x204044809900e6)) (q (w 0xfe43dd86670bfe 0x7400187530882 0x762cb8b0d0012 0x7203bc0dd180d) (w 0x16540018b0d0092 0xc2cb816c803b 0x762ca801d161a 0x1ebc041c613009d)))))) (q (q (q (q (q (w 0xa049c9490882 0x7456640a38926 0x1c205cc821003b 0x1c60e681cf0346) (w 0xeb40e7824d0a7d 0x30344cb84a902fe 0x1a4c22085ff14a2 0x22c37f40bd8386)) (q (w 0x2f60408003017a 0x1fe40c982010959 0x1f8c412883f0a3a 0x78c05e87c11012) (w 0x1cc09080b503c2 0x18ac2ff869301f2 0x70c04480950b72 0xc1fc84730882))) (q (q (w 0x166c03b84ff098e 0x1d0c05c801d0012 0x166c4f94073803a 0xc024800300e6) (w 0x1ce00e874300e6 0x5cc20d81710a11 0x5e440484c713c2 0x1bfc040808b06a2)) (q (w 0x6ec18040bd8112 0x23d449e83750622 0x78405e86da8183 0xc137828b0cda) (w 0x110431584730cd6 0x209406087530d3e 0x4845388649098e 0x24422085ff0006)))) (q (q (q (w 0x11cc2dc83f9012a 0x31e27781ce817b 0x29c4603859b0179 0x1243e084730b72) (w 0x7400480b90b36 0x1d0a024c0730006 0x1c2024c049003a 0x12a41d6853f049a)) (q (w 0x1d54603806913a6 0x2040488099012a 0x70c1fc85ff0d26 0x1c627f80030882) (w 0x1c425a806900ed 0x2dc019809280e3 0xc400480490006 0x301c00887c68067))) (q (q (w 0x3d43aa827b0066 0x131c001800f016a 0x124038803106d6 0xedc07f40118012) (w 0x3d400c87dd0312 0x12d4034800f180e 0x12400180710022 0x1c540dd400f8012)) (q (w 0xc4c1fa80bf05fe 0x1a4c005800d069e 0xf0a005cc070386 0x26460383090666) (w 0x12400783f90112 0xd7a006c009003a 0xcc1778c071522 0x2d407a805304f6))))) (q (q (q (q (w 0x3c239803b0cae 0xc4004801d0092 0x36001800d006e 0xc36d81170125) (w 0x1f8c13c8a108023 0x9e405887f28067 0x2a01dcc070132 0xf4603809906d6)) (q (w 0xfe401b80190022 0x74007859b098e 0x12d40cc8c070132 0xc0048049001a) (w 0x743c2801d0e86 0x4cc2c480268013 0x1c6c06981408017 0xc3dd87dd107e))) (q (q (w 0x3443ee400b8016 0x2082006c7ed103e 0x27b4249400b8016 0x4ea007c0430882) (w 0x354084815500fa 0x1cf2008c26104ca 0xe8c205400b8016 0x20432484b500c6)) (q (w 0x11cc45880b507f2 0x200ec7bb0006 0x1f7413382631116 0x1f2c2f180d1005a) (w 0x1ff412384c7003a 0x20440f87ed0eaa 0x165402f87bb07f2 0xc00489f30fda)))) (q (q (q (w 0x1cf429688210016 0x31a005c59b0003 0x78c56f85ed029e 0x106c071853c803b) (w 0x278425684fd0aa6 0x19ac3f98825030e 0x70c349829508e6 0x78c090801103fe)) (q (w 0x17fc04080b503c2 0x110424988b1001e 0x165c27f8043098e 0xc9c06040278006) (w 0xf602188f50fc6 0x31fc37f827d02e5 0x103c0324049904a 0x11440158267034e))) (q (q (w 0xd0c078807f0f86 0x1484017819f00b6 0x7ac045813b05ce 0x1b6c4f0803d0092) (w 0x165c26387f3104a 0x11cc335864913be 0x2043a9869f0c56 0x124c458806f016a)) (q (w 0x10c22085ff0242 0xc00781e503c2 0x9c25a8a3f07e6 0x25c13b801c8057) (w 0x206c3e88b9b005a 0x48440487f3104a 0xac02184410bfe 0x124c458806f001e)))))))) (q (q (q (q (q (q (w 0x131c0058247004e 0xc00480010b2e 0x165c3e080010b3e 0x167c052400f8002) (w 0x2c0008009003b 0xa406a400b801e 0x165c000400f889e 0x1f72000c00b0e86)) (q (w 0x2cd2005c7ed00ae 0x444e984a903fe 0x1d54006402790de 0x301c00c85390a5a) (w 0x20407c80b5004e 0x70c1fc85b90d26 0x400489e508e6 0x1f1c1d38aaa801b))) (q (q (w 0x1a4c29c87550016 0x90c60381c30032 0xdac001800d0062 0x1c12006c001098e) (w 0x147409682770252 0x1f740f081e3012e 0x14e4077881f0f96 0x16e41fc80f90032)) (q (w 0x1d540e1869308e6 0x166400540278006 0x14e43aa836b180e 0x9c00c81c30d26) (w 0x208426384b50e6e 0x2e4f28001001a 0x1fb2006c34b036d 0x2794005805f0a5a)))) (q (q (q (w 0x11436d400b8012 0x110400185430b2e 0xf0c20783190eb6 0x9e2cb87530d3e) (w 0xae412875b0071 0x9c60380190a72 0x167c2cb81c30d26 0x1bfc04f8500804f)) (q (w 0xf0c207866904fa 0x6454b84e3104a 0x9e01384b50b2e 0x1a4c29c802b0fa1) (w 0x9c00c859f0386 0x2c4f280090b2e 0x7400540018002 0x600489e50002))) (q (q (w 0x1cf2004c2190fe1 0x6000868d0002 0xb5c0b0835903f1 0x40a005c2f7048a) (w 0x760858047014e 0x225a013c2b31391 0xb6220802b81f6 0x5cc017c10b1069)) (q (w 0x2784428898103c2 0x131c3f689bb103e 0x19ac00080410f76 0x1d543a9869f08e6) (w 0x70201cc00313c6 0x27425a85d50332 0xc42c81d10102 0xe601c89e30002))))) (q (q (q (q (w 0xc01c801d0539 0x69a01cc9e30002 0x26ec4408225005e 0xe405680c90fda) (w 0xbe4f180010006 0x18ac15980f71391 0xc40f844100ea 0xe601789e30002)) (q (w 0xf0403783710015 0x2844561845306da 0x178c062877f076e 0x1984335802d0f96) (w 0x1f7423986490cae 0x1ff43aa87ed103e 0x400180390f76 0xa12005c02f13c6))) (q (q (w 0x1f743e5805f098e 0xac3fe87ed103e 0x2c1b580190882 0xbc4f180010006) (w 0x166c005c0010176 0x4341598a7a8057 0x2742ea843d03fe 0x8456781030102)) (q (w 0x1104315800103ce 0x74061402d8056 0x11cc335800b0002 0xbe0168c070056) (w 0x743d880a90d99 0xc0f3802f02fe 0xb422085ff0002 0xbe2cb800a803b)))) (q (q (q (w 0xd342ab892b1261 0x284008805900ea 0x2c0008597004a 0x960008087003a) (w 0x99c1418237059d 0xacc55e826302f6 0x2340e9802309ae 0x44113804712be)) (q (w 0x8642cb80a1112e 0x172008c0010b36 0x19ac2418039820e 0x165c0088c0708e6) (w 0x7400580010b36 0x4600588ad004a 0x12f41ee856d02a5 0x186438288330df6))) (q (q (w 0x47c1a880ab0fe6 0x114407681ff08fe 0x85415983ad078a 0x8403a844f197a) (w 0x28444b80510046 0x25fc603402387e6 0x26c4f2897d0fe6 0x8c0ca81030102)) (q (w 0x8e00e8001005e 0x11c239864905d5 0x165c00088970062 0x2c00e80110046) (w 0x2e8401c864c804b 0x4040809b12fa 0xe6239866b0cae 0x7343238483180d)))))) (q (q (q (q (w 0x1ec201ec99d027a 0x2610c800900f2 0x11cc33584b50079 0x2600484410bfe) (w 0x42c5b1804d0fe5 0x40c0188009020e 0xc012802b0072 0x4401185970002)) (q (w 0xca004c00b003a 0x6423986570056 0x204603802f0012 0x240008859005a) (w 0xe2402a87d08023 0x11cc32b8ba10942 0x26c2cb859b12fa 0x2c00080810142))) (q (q (w 0x216400880090032 0x405d80090002 0x1b6a004c5990003 0x2428b400b8d5a) (w 0x2601a80018002 0x3e404080b503b9 0x40ea80030a56 0x40ea80030086)) (q (w 0x1dca00ec76d0023 0x1eea011c6e904da 0x960008b7b0146 0x1102015c0010029) (w 0x252c09d402d800a 0x2340aa8241037a 0x60c0c6818b01d6 0xaa017c001095e)))) (q (q (q (w 0x8c05740318b2e 0x301c26480a30ee6 0x8e00180010062 0xce3c280890dfd) (w 0x8c3e080030926 0x4458640239632 0x1d0c01184730b72 0x8c23985b90022)) (q (w 0x42cf80148023 0xd6000821e8047 0x25fa01cc3b90fb9 0x1d543448039015a) (w 0x1e043f686f90ffa 0xac603897d0f76 0xe6008800313c6 0x21409280db0445))) (w 0x204c0a38253049e 0x133c56c88e503c2 0x184c000800304da 0xf60e186750882))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,115),(1,46),(2,130870426294833415283007510),(3,7933032308978427805810),(4,16980467943),(5,138548129234991),(6,15772434639),(7,120410617561242),(8,13825720472),(9,16107061334),(10,16107888754),(12,1794255),(14,1499167),(15,16912932978),(17,1843415),(18,8855495628300435570710),(19,131954080088111),(21,1966295),(22,4206321549807121063958),(23,138554237575351),(24,2072791),(25,1135007171856293911),(26,138554573152487),(28,1080987069697147032),(29,623996741724052451589970386975),(30,138553900589081),(31,4464503909244412878862),(37,1135020358949396502),(39,93693817303194937204064271),(48,8080367521303252688919),(51,8523382168583600185458),(54,1117024664420090039),(61,119311441690777),(65,130868286256344784326279183),(70,1925291),(86,14698143899),(87,4206249492763375951903),(89,139100167594141),(93,1302683),(96,30511656891718132245920024279956576148583178420230),(102,8522940745993075220505),(108,1058472920454709362),(112,12282388594),(114,100616723734642),(117,12617965682),(128,1515580),(134,1540274),(141,9150593980686123450457),(142,1135020358949396495),(144,166029410197518),(147,1612415116274950179),(149,129204898447474),(157,12081004712),(172,1058472921126355058),(174,1135020358949396506),(177,120409141100703),(187,9150643533480057020530),(190,15772377298),(193,134155586691186),(196,1040455772025569327),(197,101167352037490),(211,6510313560),(214,15100985398),(219,15772434634),(223,8486331036855090610223),(224,8855473083354196598806),(225,420),(228,139100503212191),(229,103366375194738),(234,12281856078),(238,100615649935474),(244,132506923581613),(251,131953543487535),(254,120409141166239),(258,1085485721925050566),(263,118209782210674),(266,120408470012063),(273,282280554353289553171869614098),(325,8120623152),(334,1117024661198209071),(335,106394327572168925619912856),(336,1085481322938622097),(358,1585333595798208599),(436,127243907139973097386860582),(456,120410953375858),(481,127008090284239),(484,120410819158130),(508,2080555022),(509,1771099121151404851214),(510,252227969492369422),(542,30790016974870),(543,66528238829624),(544,432),(570,424),(585,43433863667734),(599,129208120270962),(600,15705358563),(610,27505128679287941501263894),(655,299613227610234533879222730786),(679,124258908258418),(730,3449143),(746,136351656902713),(806,106394770402106484475428961),(820,66527433523256),(826,3449191),(832,927828394320977935),(836,1080963976328306711),(898,491576),(907,8486322008206566809616),(937,413),(959,66526963753040),(1020,175929981108279),(1029,1117016410699268112),(1064,458800),(1100,1396182408629731366),(1113,3481935),(1119,3481903),(1182,12322780866295170981919),(1214,1117015867252736089),(1237,1103503417425625244),(1243,1116992772810154000),(1245,136355549462585),(1265,2040048),(1266,249),(1283,129758144364751),(1312,120410953048178),(1380,1058473471284396146),(1383,1490998),(1420,1294366),(1444,1135026963334570077),(1520,9150620988537844391975),(1539,1753174),(1582,1117005969499996217),(1583,138555108565047),(1599,1135043455740551257),(1630,120960977551519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1bfa020c59b0071 0x29040b1403d807a 0x2d2463f81a68087 0x1d4c333864d020e) (w 0x1c1415980430fe6 0x1042ea80010b2e 0x204a021c0110072 0xf8411781270a3e)) (q (w 0xb340f087c106b2 0x1fcc3bf843f0cd2 0x199c412870510a2 0xc0e186750ea6) (w 0x10f404786fe808b 0x33437f404783fe 0x2b3c2cb8045104a 0x17540218c0712fa))) (q (q (w 0x167401cc0390082 0x10e34481c08083 0xc01c810f0539 0xe42cf80410022) (w 0x9e08780268073 0x7240aa81010315 0x5c03540418002 0xb8c1b1813103ee)) (q (w 0x12c4020847f0596 0x3b408f89ab0306 0xacc0078cbd0792 0x6d401480210036) (w 0x2b410a81fd0256 0xe407080110006 0x83c008400f8002 0xa7a00bc0010072)))) (q (q (q (w 0x2cc00b87530cce 0x401c80e10022 0x27942d0400f801e 0x165c00f400f801e) (w 0x401c800f002f 0x401381ca801f 0xe400880bb0006 0x167c0074011801e)) (q (w 0x2bc39e400f8022 0x17540018c070f02 0xdac0ea80310b2a 0x462cb8001001e) (w 0xc000826d015d 0x301c39e87810df2 0x3c1b581d50056 0xfe200dc59b0002))) (q (q (w 0xc22088510106 0x17540088785003f 0x3c1b581d50036 0x75400880330002) (w 0x1d0c000800f06d6 0x33440f40118022 0x301c26385990236 0x2b3c4f285970056)) (q (w 0x4007836b03aa 0x2a00dc5970df2 0xc184802b0542 0x1c14159810c8043) (w 0x6c0108c07008e 0xdac0ea8acf0baa 0x3c00889e50002 0x165c02180128023))))) (q (q (q (q (w 0x444f285d50006 0x4007836b03aa 0x1e14008803d0027 0x3c1b581d50026) (w 0x143db400f8002 0xc00084410926 0x40168002800b 0x41c8817c8023)) (q (w 0x6e2ca80348027 0x1e0404c80111019 0x1cf400d802b180e 0x8604c80248037) (w 0x964dd80af180d 0x439e80150f02 0x1b200ac01b0006 0x2600a85950012))) (q (q (w 0x4c409780e50595 0xa1c07581bf011a 0x4070800f0006 0x5400485a1005e) (w 0x2200ac5970013 0x24f43e0401b8b36 0x4f412a860f1166 0x4ec0ff84f11592)) (q (w 0x6dc0bb854f065e 0x2040c482ef080a 0x12bc0f4800301b2 0x26402540278002) (w 0x240018027180e 0x543c2801b002a 0x3600084af001a 0x226425c81250445)))) (q (q (q (w 0x204c013c14706d2 0x16d404881e103c6 0x70c002828b0e0a 0x4001882504de) (w 0x6c00680150f0a 0xe6c28c8a06800b 0x9bc00f8081000e 0x1e14000800f104a)) (q (w 0x1400d80150012 0x2640088812800b 0x340028c070f0a 0x5c00a8743002a) (w 0x1674002c0010012 0x262cc8004800f 0x167c00c80210f01 0x360028013180e))) (q (q (w 0xfc1fd81e51015 0x45c3408813028e 0xc00780ab0132 0x4c6038019035a) (w 0x1c0028009001a 0xfec1378be0801b 0x131435e401187fa 0x4e3658717136e)) (q (w 0x4c01b81e50021 0x4e01180048023 0x4200ac117001d 0x301c04c8113022e) (w 0x1c00780030026 0x14000800d02b2 0x1d0a003c005035a 0x1cf2003c0070012)))))) (q (q (q (q (w 0x14003859f003a 0xc0158024800b 0x1e3c089e50002 0x13c14540098b2e) (w 0x124c1fc87bf18ba 0x572006c1c30b6a 0x40068061016a 0x46004800313ca)) (q (w 0x441e1806700f5 0xa008c00f0002 0x301c04c8019001a 0x243c289e50022) (w 0x24445980c08023 0x11d445f8121012a 0x341f9811d0f82 0x4426389e50006))) (q (q (w 0x812002c0050012 0x141e183090856 0x32002c007001e 0x1460380990076) (w 0x1e1400489e50006 0x13c1fc40058012 0x40138002800f 0x1c04888130b6a)) (q (w 0xa2c3fc81e103c6 0x1d4c311882504de 0xc00481c30b6a 0x243c289e5000a) (w 0x1e00e80059632 0x1c00080170e79 0x167c14e4005800a 0x2600a8004800f)))) (q (q (w 0x24003859d0009 0x2c6400e80050006 0x14085800e800b 0x1e00189e3053a) (w 0xc0858c5f0015 0x165c2cd8acf001e 0x772001c005000e 0x14001809b0176)) (w 0xf0002 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h62 h69 h80 h95 h96 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4147,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1239,Z2200,Z3546⟩,⟨Z512,Z1424,(R u63 Z2385 63),Z3805⟩,⟨(R u80 Z755 80),Z1770,Z2719,Z3940⟩,⟨Z1027,(R Z2006 u111 111),(R Z3121 u123 123),(R Z4046 u56 56)⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z4164 u56 56) u62 62),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u18 Z1290 18),Z2241,Z3613⟩,⟨Z557,(R (R Z1473 u31 31) u61 61),(R u128 Z2473 128),Z3860⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2795,(R Z3960 u62 62)⟩,⟨(R Z1071 u81 81),Z2043,(R u128 (R Z3316 u96 96) 128),Z4091⟩⟩,⟨⟨Z319,(R u82 Z1332 82),(R Z2302 u61 61),Z3668⟩,⟨Z634,Z1532,(R u98 (R u82 Z2583 82) 98),Z3901⟩,⟨Z924,Z1886,Z2946,Z3979⟩,⟨Z1129,Z2088,Z3382,(R Z4113 u62 62)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z1390 u95 95) u123 123),Z2357,Z3739⟩,⟨(R Z694 u16 16),(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123),Z3920⟩,⟨Z970,(R u98 Z1937 98),Z2998,Z4023⟩,⟨(R u32 Z1184 32),(R u34 Z2134 34),Z3467,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4151 u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1251,(R (R Z2219 u111 111) u123 123),Z3572⟩,⟨Z518,Z1436,(R u63 Z2394 63),Z3813⟩,⟨(R u80 Z807 80),Z1789,Z2736,Z3945⟩,⟨(R Z1046 u5 5),Z2011,(R u128 Z3217 128),Z4054⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u18 Z1302 18),Z2252,Z3618⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1495 u95 95) u125 125),Z2488,Z3868⟩,⟨(R u18 Z890 18),(R u98 Z1837 98),(R u128 Z2899 128),Z3965⟩,⟨(R u18 Z1083 18),Z2047,Z3321,Z4099⟩⟩,⟨⟨(R u69 Z329 69),Z1344,(R Z2324 u111 111),Z3686⟩,⟨Z647,Z1536,Z2610,Z3907⟩,⟨Z936,(R u69 Z1893 69),(R (R Z2959 u123 123) u125 125),Z3993⟩,⟨(R (R Z1151 u31 31) u55 55),Z2096,Z3432,Z4117⟩⟩,⟨⟨(R u80 Z399 80),(R u32 Z1395 32),Z2362,Z3760⟩,⟨(R u80 Z711 80),(R u98 Z1740 98),(R Z2670 u56 56),Z3928⟩,⟨(R u18 Z983 18),(R u98 Z1949 98),Z3071,Z4029⟩,⟨(R u32 Z1199 32),(R u98 Z2152 98),Z3495,Z4135⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4156,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1265,Z2224,Z3578⟩,⟨Z524,Z1447,(R u63 Z2401 63),Z3835⟩,⟨(R u80 Z814 80),(R u34 Z1800 34),(R (R Z2750 u119 119) u125 125),Z3952⟩,⟨Z1053,Z2018,(R Z3228 u125 125),Z4059⟩⟩,⟨⟨Z300,(R u18 Z1308 18),Z2258,Z3633⟩,⟨(R u80 Z592 80),(R (R Z1499 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3882⟩,⟨(R u82 Z907 82),Z1854,Z2904,Z3971⟩,⟨(R u18 Z1094 18),Z2067,Z3327,Z4105⟩⟩,⟨⟨Z336,(R (R Z1364 u31 31) u59 59),Z2329,Z3706⟩,⟨(R u69 Z658 69),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨Z948,Z1905,Z2965,Z4005⟩,⟨Z1161,(R (R Z2115 u73 73) u97 97),Z3452,(R Z4123 u62 62)⟩⟩,⟨⟨(R u1 Z420 1),Z1403,Z2371,Z3773⟩,⟨Z722,Z1751,Z2680,Z3932⟩,⟨(R u82 Z999 82),Z1965,(R (R Z3092 u59 59) u64 64),Z4034⟩,⟨Z1214,(R u98 Z2161 98),Z3505,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4160,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R (R Z1285 u73 73) u81 81),Z2233,Z3594⟩,⟨Z531,Z1464,(R Z2456 u64 64),Z3847⟩,⟨(R (R u80 Z826 80) u96 96),(R u34 Z1811 34),Z2782,Z3956⟩,⟨(R u69 Z1063 69),Z2039,(R u128 (R u127 Z3293 127) 128),Z4063⟩⟩,⟨⟨Z309,(R u82 Z1323 82),Z2285,Z3641⟩,⟨Z622,(R u32 Z1503 32),(R u34 (R u18 Z2557 18) 34),Z3886⟩,⟨(R u82 Z914 82),(R Z1877 u5 5),(R (R Z2933 u59 59) u61 61),Z3975⟩,⟨(R u82 Z1113 82),Z2077,Z3337,Z4109⟩⟩,⟨⟨Z346,Z1370,Z2342,Z3724⟩,⟨(R Z667 u73 73),(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3916⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1916 34),(R Z2991 u62 62),Z4013⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3462,Z4127⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1411 32),Z2377,Z3794⟩,⟨(R (R Z748 u16 16) u31 31),Z1765,Z2696,(R Z3936 u56 56)⟩,⟨(R u82 Z1011 82),(R Z1984 u55 55),(R u128 Z3109 128),Z4041⟩,⟨(R Z1232 u96 96),Z2192,Z3536,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4148,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1242,Z2205,Z3553⟩,⟨Z513,Z1428,(R u63 Z2388 63),Z3806⟩,⟨(R (R Z776 u95 95) u111 111),Z1777,(R (R Z2721 u55 55) u61 61),Z3941⟩,⟨Z1032,(R (R Z2008 u111 111) u119 119),(R u128 Z3214 128),Z4048⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z4166 u62 62),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u18 Z1293 18),Z2242,Z3614⟩,⟨(R (R Z559 u67 67) u73 73),Z1481,(R u80 Z2476 80),Z3861⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2800,Z3961⟩,⟨(R u18 Z1077 18),Z2044,Z3317,Z4093⟩⟩,⟨⟨Z320,(R u82 Z1334 82),Z2307,Z3670⟩,⟨(R Z639 u5 5),Z1533,(R u98 (R u82 Z2586 82) 98),Z3902⟩,⟨Z926,(R u69 Z1887 69),Z2947,(R Z3980 u62 62)⟩,⟨Z1130,Z2089,Z3385,Z4114⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z1392 u95 95) u123 123),Z2358,Z3745⟩,⟨(R Z695 u16 16),(R u98 Z1735 98),Z2647,Z3923⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),Z3001,Z4024⟩,⟨(R u32 Z1187 32),(R u98 Z2145 98),Z3488,(R Z4132 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4152 u62 62),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1259,(R (R Z2221 u111 111) u123 123),Z3574⟩,⟨Z519,Z1440,(R u63 Z2396 63),Z3817⟩,⟨(R u80 Z808 80),(R (R Z1794 u67 67) u97 97),(R (R Z2747 u119 119) u125 125),Z3949⟩,⟨(R Z1048 u5 5),Z2013,(R u128 Z3218 128),Z4055⟩⟩,⟨⟨(R u69 Z244 69),(R u18 Z1303 18),Z2253,Z3619⟩,⟨Z565,(R (R Z1496 u95 95) u125 125),Z2499,Z3875⟩,⟨(R u18 Z891 18),(R u98 Z1839 98),(R u128 Z2900 128),Z3967⟩,⟨(R u18 Z1087 18),Z2063,Z3323,(R Z4101 u62 62)⟩⟩,⟨⟨(R u69 Z330 69),Z1349,(R (R Z2325 u111 111) u125 125),Z3688⟩,⟨(R u69 Z652 69),(R Z1552 u96 96),(R (R Z2615 u55 55) u59 59),Z3908⟩,⟨Z937,(R u69 Z1894 69),(R (R Z2960 u123 123) u125 125),Z3995⟩,⟨(R (R Z1153 u31 31) u55 55),Z2102,Z3434,(R Z4120 u56 56)⟩⟩,⟨⟨Z402,(R u32 Z1399 32),Z2363,Z3762⟩,⟨(R u80 Z712 80),(R u98 Z1742 98),(R Z2673 u56 56),Z3929⟩,⟨(R u18 Z985 18),Z1958,Z3085,(R Z4030 u56 56)⟩,⟨(R Z1205 u56 56),(R u98 Z2154 98),Z3496,Z4136⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4157 u62 62),Z184,Z184⟩,Z1268,Z2228,Z3579⟩,⟨Z525,Z1452,(R u63 Z2402 63),Z3837⟩,⟨(R u80 Z816 80),(R u34 Z1801 34),(R (R Z2752 u119 119) u125 125),Z3953⟩,⟨(R u69 Z1057 69),Z2020,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4060⟩⟩,⟨⟨Z305,(R u82 Z1316 82),Z2259,Z3635⟩,⟨Z615,Z1500,(R (R Z2538 u81 81) u97 97),Z3883⟩,⟨(R u82 Z909 82),Z1855,(R u128 Z2905 128),Z3972⟩,⟨(R u82 Z1103 82),Z2070,Z3328,Z4106⟩⟩,⟨⟨(R u69 Z340 69),(R (R Z1366 u31 31) u59 59),Z2330,Z3716⟩,⟨(R u69 Z659 69),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2623,Z3913⟩,⟨Z950,(R u34 Z1906 34),Z2968,Z4007⟩,⟨(R Z1176 u95 95),(R (R Z2116 u73 73) u97 97),Z3456,Z4124⟩⟩,⟨⟨(R u1 Z421 1),Z1404,Z2374,Z3786⟩,⟨Z724,Z1754,Z2681,Z3933⟩,⟨(R u82 Z1000 82),(R Z1979 u55 55),(R (R Z3093 u59 59) u64 64),Z4038⟩,⟨Z1215,Z2170,Z3506,(R Z4140 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z4161 u62 62),(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R (R Z1286 u73 73) u81 81),Z2235,Z3595⟩,⟨Z544,(R (R Z1469 u31 31) u61 61),(R (R Z2458 u16 16) u64 64),Z3848⟩,⟨(R (R u80 Z827 80) u96 96),(R u34 Z1813 34),Z2783,(R Z3957 u56 56)⟩,⟨Z1064,Z2040,(R u128 (R u127 Z3295 127) 128),(R Z4064 u62 62)⟩⟩,⟨⟨Z310,(R u82 Z1325 82),(R Z2297 u61 61),Z3642⟩,⟨Z628,(R u32 Z1512 32),(R u34 (R u18 Z2560 18) 34),Z3895⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1880,(R (R Z2934 u59 59) u61 61),Z3976⟩,⟨(R u82 Z1115 82),Z2080,Z3339,(R Z4110 u56 56)⟩⟩,⟨⟨Z353,Z1375,Z2344,Z3726⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),(R Z3917 u62 62)⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1918 34),Z2992,(R Z4015 u62 62)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3463,Z4128⟩⟩,⟨⟨(R Z483 u2 2),(R u32 Z1412 32),Z2378,Z3800⟩,⟨(R (R Z749 u16 16) u31 31),Z1766,Z2697,Z3937⟩,⟨(R u82 Z1012 82),Z1988,(R u128 Z3110 128),Z4042⟩,⟨(R Z1233 u96 96),(R Z2193 u59 59),Z3540,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4149,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1245,Z2211,Z3559⟩,⟨Z515,Z1429,(R u63 Z2390 63),Z3809⟩,⟨(R u80 Z804 80),Z1778,(R (R Z2722 u55 55) u61 61),Z3943⟩,⟨Z1038,(R (R Z2009 u111 111) u119 119),(R u128 Z3215 128),(R Z4049 u62 62)⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z4167 u62 62),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u18 Z1297 18),Z2247,Z3616⟩,⟨(R (R Z560 u67 67) u73 73),Z1490,(R u128 (R u80 Z2477 80) 128),Z3864⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z2802,Z3963⟩,⟨(R u18 Z1081 18),Z2045,Z3318,(R Z4095 u56 56)⟩⟩,⟨⟨(R Z323 u5 5),Z1337,Z2309,Z3680⟩,⟨(R Z643 u5 5),Z1534,(R u98 (R u82 Z2587 82) 98),Z3904⟩,⟨Z934,(R u69 Z1888 69),Z2948,Z3983⟩,⟨Z1132,Z2091,Z3397,Z4115⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z1393 u95 95) u123 123),Z2359,Z3756⟩,⟨(R u80 Z700 80),(R u98 Z1736 98),Z2655,Z3924⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),Z3016,Z4025⟩,⟨(R u32 Z1190 32),(R u98 Z2148 98),Z3489,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4154 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1260,(R (R Z2222 u111 111) u123 123),Z3575⟩,⟨Z521,(R Z1441 u96 96),(R u63 Z2398 63),Z3823⟩,⟨(R u80 Z810 80),(R (R Z1795 u67 67) u97 97),(R (R Z2748 u119 119) u125 125),Z3950⟩,⟨Z1051,Z2015,(R u128 Z3219 128),Z4056⟩⟩,⟨⟨(R u69 Z275 69),(R u18 Z1305 18),Z2254,Z3620⟩,⟨Z581,(R (R Z1497 u95 95) u125 125),Z2511,Z3880⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),Z2901,Z3969⟩,⟨(R u18 Z1088 18),Z2064,Z3324,Z4103⟩⟩,⟨⟨Z334,Z1355,(R (R Z2326 u111 111) u125 125),Z3697⟩,⟨(R u69 Z653 69),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3909⟩,⟨Z940,(R u69 Z1898 69),(R (R Z2961 u123 123) u125 125),Z3997⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2112 u73 73) u97 97),Z3445,Z4121⟩⟩,⟨⟨(R u1 Z415 1),(R u32 Z1400 32),Z2364,Z3763⟩,⟨(R u80 Z713 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2678,Z3930⟩,⟨(R u82 Z997 82),Z1959,Z3087,Z4031⟩,⟨Z1211,(R u98 Z2157 98),Z3498,(R Z4137 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4158 u56 56),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1274,Z2229,Z3589⟩,⟨Z529,Z1453,Z2435,Z3840⟩,⟨(R u80 Z818 80),(R u34 Z1802 34),(R (R Z2779 u56 56) u62 62),Z3954⟩,⟨Z1058,Z2026,(R u128 (R u127 Z3291 127) 128),(R Z4061 u56 56)⟩⟩,⟨⟨Z307,(R u82 Z1319 82),Z2276,Z3637⟩,⟨Z618,(R u32 Z1501 32),(R (R Z2539 u81 81) u97 97),Z3884⟩,⟨(R u82 Z910 82),Z1866,(R Z2908 u119 119),Z3973⟩,⟨(R u82 Z1107 82),Z2074,Z3333,Z4107⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z1367 u31 31) u59 59),Z2331,Z3719⟩,⟨Z660,(R u34 (R u1 Z1663 1) 34),Z2630,(R Z3914 u56 56)⟩,⟨Z952,(R u34 Z1910 34),Z2969,(R Z4009 u56 56)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),Z3458,Z4125⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1406 32),Z2375,Z3787⟩,⟨Z735,Z1763,Z2682,Z3934⟩,⟨(R u82 Z1007 82),(R Z1982 u55 55),(R (R Z3094 u59 59) u64 64),Z4039⟩,⟨Z1218,Z2172,Z3517,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4162 u56 56),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R (R Z1287 u73 73) u81 81),Z2236,Z3596⟩,⟨Z545,(R (R Z1470 u31 31) u61 61),(R (R Z2459 u16 16) u64 64),Z3854⟩,⟨(R (R u80 Z828 80) u96 96),(R u34 Z1814 34),Z2787,Z3958⟩,⟨(R u69 Z1065 69),Z2041,(R u128 (R u127 Z3296 127) 128),Z4081⟩⟩,⟨⟨Z317,(R u82 Z1329 82),(R Z2299 u61 61),Z3644⟩,⟨Z630,(R u32 Z1514 32),(R u34 (R u18 Z2561 18) 34),Z3896⟩,⟨Z917,Z1881,(R (R Z2935 u59 59) u61 61),(R Z3977 u56 56)⟩,⟨(R u82 Z1120 82),Z2083,Z3341,Z4111⟩⟩,⟨⟨Z363,Z1381,(R Z2354 u62 62),Z3733⟩,⟨Z681,(R u34 Z1719 34),(R Z2644 u123 123),Z3918⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1932 98),Z2995,Z4017⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3464,(R Z4129 u56 56)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u32 Z1413 32),Z2379,Z3801⟩,⟨(R Z750 u31 31),Z1768,Z2699,Z3938⟩,⟨Z1021,Z1997,Z3111,Z4044⟩,⟨(R Z1234 u96 96),(R Z2195 u59 59),Z3542,(R Z4145 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4150,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1248,(R (R Z2217 u111 111) u123 123),Z3560⟩,⟨Z517,Z1430,(R u63 Z2392 63),Z3810⟩,⟨(R u80 Z805 80),Z1780,(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨(R Z1044 u5 5),(R (R Z2010 u111 111) u119 119),(R u128 Z3216 128),Z4053⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u18 Z1299 18),Z2250,Z3617⟩,⟨(R (R Z562 u67 67) u73 73),(R Z1494 u95 95),(R u128 (R u80 Z2481 80) 128),Z3866⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),Z2805,Z3964⟩,⟨(R u18 Z1082 18),Z2046,Z3319,Z4097⟩⟩,⟨⟨(R u69 Z328 69),Z1341,(R (R Z2323 u111 111) u125 125),Z3684⟩,⟨(R u69 Z646 69),Z1535,Z2594,Z3906⟩,⟨Z935,Z1892,Z2958,Z3985⟩,⟨Z1135,Z2093,Z3417,Z4116⟩⟩,⟨⟨(R u80 Z394 80),Z1394,Z2361,Z3758⟩,⟨(R u80 Z701 80),(R u98 Z1739 98),Z2656,Z3926⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z3017,Z4028⟩,⟨(R u32 Z1196 32),(R u98 Z2151 98),Z3493,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4155,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1262,Z2223,Z3577⟩,⟨Z522,(R Z1446 u96 96),(R u63 Z2399 63),Z3830⟩,⟨(R u80 Z812 80),(R (R Z1796 u67 67) u97 97),(R Z2749 u119 119),Z3951⟩,⟨(R u69 Z1052 69),Z2016,Z3222,Z4057⟩⟩,⟨⟨(R u69 Z283 69),(R u18 Z1306 18),Z2257,Z3632⟩,⟨(R Z588 u16 16),(R Z1498 u125 125),Z2525,Z3881⟩,⟨(R u82 Z906 82),Z1852,(R u128 Z2903 128),Z3970⟩,⟨(R u18 Z1089 18),Z2065,Z3325,Z4104⟩⟩,⟨⟨Z335,(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3703⟩,⟨Z654,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3910⟩,⟨Z941,(R Z1899 u97 97),(R (R Z2964 u123 123) u125 125),Z3999⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2114 u73 73) u97 97),Z3451,Z4122⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1401 32),Z2365,Z3764⟩,⟨Z716,Z1746,Z2679,Z3931⟩,⟨(R u82 Z998 82),Z1962,Z3091,(R Z4033 u62 62)⟩,⟨Z1212,(R u98 Z2160 98),Z3500,Z4138⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4159,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1282 u73 73) u81 81),Z2230,Z3591⟩,⟨Z530,Z1455,Z2446,Z3841⟩,⟨(R u80 Z821 80),(R u34 Z1810 34),Z2781,Z3955⟩,⟨(R u69 Z1059 69),Z2029,(R u128 (R u127 Z3292 127) 128),Z4062⟩⟩,⟨⟨Z308,(R u82 Z1322 82),Z2283,Z3639⟩,⟨Z621,(R u32 Z1502 32),(R u34 (R u18 Z2551 18) 34),Z3885⟩,⟨(R u82 Z912 82),(R Z1875 u5 5),Z2912,Z3974⟩,⟨(R u82 Z1109 82),Z2076,Z3335,Z4108⟩⟩,⟨⟨(R u69 Z342 69),Z1369,Z2333,Z3722⟩,⟨(R u69 Z664 69),(R u34 (R u1 Z1666 1) 34),Z2636,Z3915⟩,⟨Z961,(R u34 Z1911 34),(R Z2990 u62 62),Z4011⟩,⟨(R Z1178 u119 119),(R u34 Z2122 34),Z3460,Z4126⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1407 32),Z2376,Z3789⟩,⟨(R (R Z747 u16 16) u31 31),Z1764,Z2683,Z3935⟩,⟨(R u82 Z1009 82),(R Z1983 u55 55),(R (R Z3096 u59 59) u64 64),Z4040⟩,⟨(R Z1230 u96 96),(R Z2191 u59 59),Z3524,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z4163 u56 56),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1288,Z2240,Z3602⟩,⟨Z548,(R (R Z1471 u31 31) u61 61),(R (R Z2460 u16 16) u64 64),Z3858⟩,⟨(R (R u80 Z829 80) u96 96),(R u98 Z1826 98),Z2788,Z3959⟩,⟨(R u69 Z1069 69),Z2042,(R u128 (R u127 Z3298 127) 128),Z4083⟩⟩,⟨⟨Z318,(R u82 Z1331 82),(R Z2300 u61 61),Z3651⟩,⟨Z631,(R Z1525 u62 62),(R u98 (R u82 Z2577 82) 98),Z3897⟩,⟨Z922,(R u69 Z1882 69),(R (R Z2938 u59 59) u61 61),Z3978⟩,⟨Z1126,Z2086,Z3357,Z4112⟩⟩,⟨⟨Z369,(R (R Z1389 u95 95) u123 123),Z2356,Z3735⟩,⟨Z690,(R u34 Z1726 34),(R (R Z2645 u119 119) u123 123),Z3919⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z1936 98),Z2997,Z4022⟩,⟨Z1182,(R u34 Z2132 34),Z3465,Z4130⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1423,Z2381,Z3803⟩,⟨(R u80 Z751 80),Z1769,Z2700,(R Z3939 u62 62)⟩,⟨Z1023,(R (R Z2005 u111 111) u119 119),(R u128 Z3114 128),Z4045⟩,⟨Z1235,(R Z2196 u59 59),Z3543,(R Z4146 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
