import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 90067113590792198824411146) (lf 5436465229) (lf 3227907)) (node (lf 360314360616329224) (lf 32439284424723) (lf 136354006204616) (lf 10939924496)) (node (lf 32437673631771) (lf 102816351084699) (lf 6980124710) (lf 12483584058)) (node (lf 270353) (lf 5973286983) (lf 132506722107568) (lf 138552290541646))) (node (node (lf 11208417415) (lf 4094009387) (lf 132505178546321) (lf 3195173)) (node (lf 14161207443) (lf 4094074931) (lf 120410617757850) (lf 95667712540696)) (node (lf 120407194837147) (lf 4094009373) (lf 59380809154602) (lf 16912449571)) (node (lf 10773348927599370633250) (lf 8560262142083443769480) (lf 16309313715) (lf 16913309820))) (node (node (lf 11476885643) (lf 26941189349415) (lf 1744981) (lf 3350935)) (node (lf 2080579607) (lf 31339772796967) (lf 121510733389981) (lf 100066027552796)) (node (lf 3394471143134332141580) (lf 4094042145) (lf 68726792478765) (lf 113261912113206)) (node (lf 3691372583) (lf 120410416439435) (lf 9298262528114529304756) (lf 3691372583))) (node (node (lf 13892722823) (lf 3288670225) (lf 5973368903) (lf 3342697)) (node (lf 100615985488007) (lf 11511025036863824265240) (lf 7718396003) (lf 102265185058846)) (node (lf 10805829783) (lf 1876173) (lf 1974385) (lf 16644522042)) (node (lf 12416524455) (lf 15906480331) (lf 68726792364093) (lf 12416524455)))) (node (node (node (lf 1204363) (lf 129204361732267) (lf 62127843434513) (lf 3350935)) (node (lf 14027071633) (lf 92484965266054652776169490) (lf 51133398278171) (lf 113259361976336)) (node (lf 50029859659795) (lf 846779546229620890) (lf 7584161865) (lf 14631067738)) (node (lf 88521223381137) (lf 7047159881) (lf 64329148555315) (lf 131956025983066))) (node (node (lf 92919001391241) (lf 7315267629) (lf 7718215763) (lf 3326245)) (node (lf 7748434236364146507923) (lf 7852204085) (lf 8389369947) (lf 113259898847256)) (node (lf 120407060603019) (lf 103916399665309) (lf 129207851638955) (lf 11677491246)) (node (lf 1417385) (lf 58829979623499) (lf 68727329415253) (lf 138554169589866))) (node (node (lf 9887797121271134789642) (lf 3154460710) (lf 7852466261) (lf 3293509)) (node (lf 3691175955) (lf 30790016974886) (lf 1135028616763703500) (lf 119857237147676)) (node (lf 121508719730829) (lf 4026925088) (lf 139104396091627) (lf 128655075131446)) (node (lf 96218610196615) (lf 1053955576194228362) (lf 1990839) (lf 96218610196615))) (node (node (lf 11745353867) (lf 97318524526737) (lf 5906251846) (lf 3342701)) (node (lf 48929945346057) (lf 136901614182553) (lf 1876069) (lf 10604027934)) (node (lf 2214846493) (lf 5302198343) (lf 62129454063665) (lf 1876035)) (node (lf 11879653513) (lf 15906611405) (lf 68726725247036) (lf 11879653513)))) (node (node (node (lf 1105927) (lf 129205167055019) (lf 5436416017) (lf 3326221)) (node (lf 3422740499) (lf 133603213615283) (lf 50583642456090) (lf 131951059927056)) (node (lf 50031738707987) (lf 4094124077) (lf 136905372803241) (lf 15704342563)) (node (lf 319523) (lf 15638012103) (lf 63779392733234) (lf 15704342629))) (node (node (lf 900812294115631238) (lf 15906218155) (lf 7718199315) (lf 3178801)) (node (lf 99516071190675) (lf 16443154611) (lf 6241820701) (lf 131951596797976)) (node (lf 102815008776331) (lf 139100906021021) (lf 129758144315562) (lf 15369355310)) (node (lf 1876141) (lf 58829979607051) (lf 139104933028083) (lf 16644980850))) (node (node (lf 112710479126669) (lf 1450033) (lf 14832804051) (lf 3162451)) (node (lf 3691175943) (lf 12416639155) (lf 6241853473) (lf 131951865233436)) (node (lf 8117414157133615939724) (lf 680003) (lf 139104127639725) (lf 138550679928886)) (node (lf 1384489) (lf 6241755211) (lf 16712114361) (lf 1384489))) (node (node (lf 13892837511) (lf 132503030849681) (lf 1777753) (lf 3309941)) (node (lf 7969714099905612644488) (lf 33539064422427) (lf 958565) (lf 133051511095326)) (node (lf 2214846481) (lf 5302181895) (lf 62129386946608) (lf 2031683)) (node (lf 1400875) (lf 44535523139655) (lf 139104127525053) (lf 1400875)))) (node (node (node (lf 1122439) (lf 8633859947400709554314) (lf 132505178595529) (lf 3244315)) (node (lf 12013707411) (lf 8929061901273753084066) (lf 120960977617098) (lf 85772107743256)) (node (lf 85232590957988797898440714) (lf 68723570860077) (lf 59930564976683) (lf 16241279011)) (node (lf 1368227) (lf 14027399305) (lf 16443662547) (lf 16241279077))) (node (node (lf 5033517067) (lf 15906349229) (lf 120410819158163) (lf 3309875)) (node (lf 954862087519248530) (lf 12685058197) (lf 105181121517887267174711324) (lf 86871887822876)) (node (lf 120409073868939) (lf 1135011022429913260) (lf 68727060930667) (lf 16644423726)) (node (lf 30239724216359) (lf 120410416455883) (lf 139104933028021) (lf 30239724216359))) (node (node (lf 11745239179) (lf 7583703087) (lf 16443482325) (lf 3162467)) (node (lf 87421443301511) (lf 3825655849) (lf 6174736416) (lf 10603487262)) (node (lf 17594266632214) (lf 1679561) (lf 9298240007368016167116) (lf 15369453626)) (node (lf 7046766631) (lf 5436448781) (lf 1121530463204868280) (lf 7046766631))) (node (node (lf 927828394321723526) (lf 1466419) (lf 5973385241) (lf 3219847)) (node (lf 7969822190145161560200) (lf 32989308600346) (lf 2007269) (lf 11678277678)) (node (lf 2214830097) (lf 113263121064070) (lf 132506990739664) (lf 128656685744206)) (node (lf 32438747488267) (lf 5302206534) (lf 139104060407996) (lf 32438747488267))))) (node (node (node (node (lf 1138823) (lf 90068884478223274941366282) (lf 5436465225) (lf 3260675)) (node (lf 9731940489) (lf 63225878470707) (lf 119311240331416) (lf 95667175669776)) (node (lf 50029859676187) (lf 103366643826858) (lf 6979895334) (lf 13825064995)) (node (lf 88521357631641) (lf 7047028807) (lf 1085497268139327664) (lf 14630559834))) (node (node (lf 9740205152083657170950) (lf 7315234859) (lf 941365585509941392) (lf 3227941)) (node (lf 12013756563) (lf 7852171315) (lf 1810525) (lf 100065759117336)) (node (lf 102814874558611) (lf 8389107757) (lf 58830449360938) (lf 16912769148)) (node (lf 1384611) (lf 1663051) (lf 133605898215603) (lf 131957099724906))) (node (node (lf 13624369291) (lf 26391433527334) (lf 5973385299) (lf 3178821)) (node (lf 3691192343) (lf 31339772796951) (lf 139103053766813) (lf 102265050841116)) (node (lf 3394471143134332092428) (lf 3825606689) (lf 110016382146554406048989228) (lf 119858981978166)) (node (lf 3154436103) (lf 129206509461643) (lf 9298276040562678857908) (lf 3154436103))) (node (node (lf 11745353873) (lf 7583703081) (lf 5973368855) (lf 3178861)) (node (lf 819738705199775878) (lf 101717107974297) (lf 106994141370980030466244642) (lf 10603749406)) (node (lf 87971601793174) (lf 1876181) (lf 62129722695761) (lf 138550948364346)) (node (lf 11342766217) (lf 13758980237) (lf 68727262249052) (lf 11342766217)))) (node (node (node (lf 1335435) (lf 102815948431499) (lf 7583965261) (lf 3227913)) (node (lf 7674638256168252833928) (lf 102816619602099) (lf 51133398212635) (lf 119856431841296)) (node (lf 32437673615371) (lf 102816283967642) (lf 7584161833) (lf 1876003)) (node (lf 88521290514576) (lf 5973286921) (lf 64329148424243) (lf 133055537627226))) (node (node (lf 110511187435657) (lf 7315365933) (lf 63228026200147) (lf 3162411)) (node (lf 46732801187861) (lf 7852236853) (lf 6241869853) (lf 119856968712216)) (node (lf 120409073885339) (lf 139100906021045) (lf 129758144512202) (lf 113261375242286)) (node (lf 1482921) (lf 58829979639883) (lf 68727329415221) (lf 133057014022256))) (node (node (lf 86321394720907) (lf 11879702699) (lf 5973385237) (lf 3342661)) (node (lf 30238650327047) (lf 30790016974870) (lf 995415378645057692) (lf 10469810204)) (node (lf 6936696433977169445004) (lf 3758489632) (lf 132507057873101) (lf 131953610063926)) (node (lf 100617059360903) (lf 1053962173263995018) (lf 16644980918) (lf 100617059360903))) (node (node (lf 13892837515) (lf 132503030849709) (lf 5906251798) (lf 3285391)) (node (lf 88520954912905) (lf 833265998702641304) (lf 827491) (lf 15369224222)) (node (lf 2214846489) (lf 5302198343) (lf 62129655578704) (lf 15704342595)) (node (lf 15637815465) (lf 15906480269) (lf 139104664527069) (lf 15637815465)))) (node (node (node (lf 2617319431) (lf 129204361715851) (lf 7583965201) (lf 3277077)) (node (lf 5570224147) (lf 102816619585683) (lf 50583642390554) (lf 133050571571216)) (node (lf 50031738707979) (lf 4094124061) (lf 132506789159081) (lf 15704809578)) (node (lf 352291) (lf 13490512009) (lf 63779392602162) (lf 15705350250))) (node (node (lf 1138699) (lf 12685025453) (lf 63228026183699) (lf 3211569)) (node (lf 99516339658901) (lf 12685090997) (lf 8389369933) (lf 133051108442136)) (node (lf 120407194820747) (lf 139100905971869) (lf 1062978719843958954) (lf 128654538260526)) (node (lf 1876149) (lf 99739700883462732043010058) (lf 139104664576213) (lf 138554706460786))) (node (node (lf 112711552966797) (lf 3288719405) (lf 16443416787) (lf 3244381)) (node (lf 84022336846697872777953286) (lf 828762948696850582) (lf 6241787937) (lf 133051376877596)) (node (lf 8117414155484147122316) (lf 811075) (lf 139104396091597) (lf 113262180548666)) (node (lf 3288670247) (lf 7315497035) (lf 16712016089) (lf 3288670247))) (node (node (lf 13892968583) (lf 132503030833297) (lf 729173) (lf 3342709)) (node (lf 7969822190145161576596) (lf 32439015923739) (lf 1876195) (lf 16644292638)) (node (lf 270367) (lf 5302181895) (lf 132507057856721) (lf 119860592590926)) (node (lf 32438747504683) (lf 43985767317574) (lf 139104597410012) (lf 32438747504683)))) (node (node (node (lf 1237127) (lf 8633913990596238000266) (lf 114912858284177) (lf 3277083)) (node (lf 14161191059) (lf 8929043885775664726162) (lf 120960977617050) (lf 86871619387416)) (node (lf 87421711769747) (lf 68723570860061) (lf 58830516477995) (lf 16241680498)) (node (lf 1400995) (lf 15638143177) (lf 16443662515) (lf 16242221170))) (node (node (lf 1269899) (lf 15906218125) (lf 133605361344659) (lf 3211577)) (node (lf 1237015) (lf 16443220149) (lf 139103053766869) (lf 10469269532)) (node (lf 1286173) (lf 1135011022027194524) (lf 62129722712141) (lf 138550143057966)) (node (lf 3154452519) (lf 129206509478091) (lf 139104664330421) (lf 3154452519))) (node (node (lf 13892722827) (lf 62125695688721) (lf 14832803989) (lf 3178857)) (node (lf 100615985504407) (lf 3825655833) (lf 6174670880) (lf 10940039198)) (node (lf 2147737626) (lf 1745097) (lf 8855504637150434525356) (lf 128655343566906)) (node (lf 3825606697) (lf 7315628109) (lf 2072701) (lf 3825606697))) (node (node (lf 927837190414745734) (lf 32439284441139) (lf 5973286937) (lf 83572547584016)) (node (lf 1269787) (lf 32438948806682) (lf 7047241799) (lf 12214255651)) (node (lf 270365) (lf 13423403142) (lf 132506990739632) (lf 131955220676686)) (node (lf 58827831894059) (lf 14027448523) (lf 1139544861982818492) (lf 58827831894059))))) (node (node (node (node (lf 1204359) (lf 90068884532266470469812234) (lf 7583965263) (lf 3293443)) (node (lf 10805715081) (lf 63225610002451) (lf 1794139) (lf 100065222246416)) (node (lf 50031738724379) (lf 103366643826842) (lf 6577242150) (lf 13825761358)) (node (lf 88521357631633) (lf 5973352521) (lf 1990771) (lf 15369715802))) (node (node (lf 84122371432583) (lf 4094042157) (lf 1728595) (lf 3260709)) (node (lf 14161240211) (lf 4094107701) (lf 6241869909) (lf 102264782405656)) (node (lf 120407060603027) (lf 8389107741) (lf 130307900334283) (lf 100067235512366)) (node (lf 1417379) (lf 50033081294923) (lf 1099011914909499570) (lf 133056611369066))) (node (node (lf 13624500363) (lf 3221610538) (lf 7852433491) (lf 3227973)) (node (lf 30238650327059) (lf 31339772698647) (lf 139103053717661) (lf 10469531676)) (node (lf 121508719763613) (lf 4026990640) (lf 110016824868412175078228012) (lf 12214640694)) (node (lf 3691307015) (lf 129207314768011) (lf 2040051) (lf 3691307015))) (node (node (lf 13892837521) (lf 7583703057) (lf 5973270551) (lf 3244397)) (node (lf 819742003734659206) (lf 101717107875993) (lf 128658163130530) (lf 113260301500446)) (node (lf 1318945) (lf 125358554317000) (lf 62129722695729) (lf 13825065027)) (node (lf 15637749927) (lf 14832771277) (lf 68727262249020) (lf 15637749927)))) (node (node (node (lf 1335443) (lf 129205167038635) (lf 5436448785) (lf 3178765)) (node (lf 1204243) (lf 100617462112403) (lf 50033349713947) (lf 15369109520)) (node (lf 50029859659787) (lf 1548349) (lf 13282160193960214593576) (lf 1335397)) (node (lf 88521156264080) (lf 14027399367) (lf 63228563054643) (lf 16644784218))) (node (node (lf 110512261177481) (lf 11879686315) (lf 7718264915) (lf 3244331)) (node (lf 10182981059645284720658) (lf 12416622771) (lf 68725718605853) (lf 10201374744)) (node (lf 102815008776339) (lf 103916399599773) (lf 129758144512170) (lf 119858445107246)) (node (lf 1876137) (lf 50033081278475) (lf 13724904574675183108148) (lf 16644964464))) (node (node (lf 112711552835723) (lf 11745452199) (lf 7852499029) (lf 3162443)) (node (lf 2080563207) (lf 30790016876566) (lf 1135028616360984732) (lf 15369207836)) (node (lf 8117288054694580748428) (lf 581699) (lf 132507057873069) (lf 133053121708086)) (node (lf 783718705347707014) (lf 1679437) (lf 16712114409) (lf 783718705347707014))) (node (node (lf 13892968587) (lf 97318524493969) (lf 5906153494) (lf 3178869)) (node (lf 119307280490633) (lf 1531963) (lf 860261) (lf 128653464518686)) (node (lf 2214846489) (lf 598087) (lf 62129655578672) (lf 16107044931)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 139104664527037) (lf 15637749897)))) (node (node (node (lf 2617434119) (lf 129205167022219) (lf 132505178595533) (lf 3162391)) (node (lf 5570256915) (lf 133603213631667) (lf 50033282596890) (lf 16644177936)) (node (lf 85231410240267290920763402) (lf 8389107771) (lf 1117020815994978472) (lf 16107044899)) (node (lf 417827) (lf 14564335817) (lf 63228495937586) (lf 16107044965))) (node (node (lf 2885902347) (lf 15906250925) (lf 102158438020455122562727954) (lf 3162419)) (node (lf 117108525703317) (lf 12416622741) (lf 6241755165) (lf 16644243480)) (node (lf 120409073901723) (lf 139100905906333) (lf 129207784521898) (lf 131953073193006)) (node (lf 1026919682631073954) (lf 99740291179273090748661770) (lf 139104664576181) (lf 16913465468))) (node (node (lf 918828891648401546) (lf 3288719401) (lf 14832836821) (lf 3342685)) (node (lf 87421443301523) (lf 1515577) (lf 5973352481) (lf 16644276252)) (node (lf 1302559) (lf 630851) (lf 139104396091565) (lf 119859250413626)) (node (lf 3825541159) (lf 6241787981) (lf 16712016057) (lf 3825541159))) (node (node (lf 13892968607) (lf 132503030800529) (lf 729161) (lf 3252619)) (node (lf 7969822186296669536392) (lf 32989308665898) (lf 1908965) (lf 138549069316126)) (node (lf 2214830105) (lf 581639) (lf 132507057856689) (lf 13825253454)) (node (lf 58827026571307) (lf 5369356362) (lf 139104597409980) (lf 58827026571307)))) (node (node (node (lf 1368199) (lf 1417261) (lf 132505178595473) (lf 3293467)) (node (lf 10403111059) (lf 1482805) (lf 120960977551514) (lf 10200834072)) (node (lf 87421711769739) (lf 4094074909) (lf 59380809351242) (lf 2031651)) (node (lf 1466531) (lf 14564270217) (lf 134706483585203) (lf 2031717))) (node (node (lf 1400971) (lf 8707709976289488486540) (lf 133055538430163) (lf 3277113)) (node (lf 17044108140551) (lf 9002857885867424759956) (lf 121510733455517) (lf 10940022812)) (node (lf 51129237069837) (lf 4094107697) (lf 62129722712109) (lf 102266795671606)) (node (lf 3691323431) (lf 129207314784459) (lf 9298276040563618513076) (lf 3691323431))) (node (node (lf 10671497351) (lf 3288702993) (lf 16443416725) (lf 3211625)) (node (lf 100615582834823) (lf 3825639449) (lf 5906235424) (lf 95668115193886)) (node (lf 2147737622) (lf 1876169) (lf 9298226494919463764140) (lf 131953878499386)) (node (lf 7046832169) (lf 14027432139) (lf 68727329366109) (lf 7046832169))) (node (node (lf 1187857) (lf 63225610018867) (lf 136903762026649) (lf 85771570872336)) (node (lf 17044376608787) (lf 103916399648939) (lf 6644359207) (lf 12215148598)) (node (lf 2214797329) (lf 1646665) (lf 1085497268139327664) (lf 133054732320846)) (node (lf 58827026554891) (lf 114363102478534) (lf 3162371) (lf 58827026554891))))) (node (node (node (node (lf 1335431) (lf 102816082665643) (lf 5436465169) (lf 3326211)) (node (lf 11879587985) (lf 63225878437907) (lf 51133398278219) (lf 102264245534736)) (node (lf 32437673615379) (lf 103366643761306) (lf 1908841) (lf 14630469667)) (node (lf 88521357598865) (lf 7047094345) (lf 64329148555347) (lf 128657491050586))) (node (node (lf 110511187370119) (lf 3288702989) (lf 6107603027) (lf 3309861)) (node (lf 14161436819) (lf 3825639445) (lf 6241869901) (lf 10201096216)) (node (lf 102814874558603) (lf 95509714816837451367415836) (lf 130307900137643) (lf 102266258800686)) (node (lf 1482915) (lf 58829174317131) (lf 2007157) (lf 16644915306))) (node (node (lf 9887797121270329483274) (lf 3221610534) (lf 6241853525) (lf 3260741)) (node (lf 2080563219) (lf 30239992635415) (lf 139103053652125) (lf 113260167282716)) (node (lf 121508719730837) (lf 4026990624) (lf 110016824881924623227781164) (lf 15369420854)) (node (lf 100617059377319) (lf 981897982156300426) (lf 2039991) (lf 100617059377319))) (node (node (lf 13892968593) (lf 91882494582086001678942224) (lf 5570617367) (lf 3309933)) (node (lf 1253401) (lf 136901614280857) (lf 133056209641634) (lf 119857371365406)) (node (lf 2214846493) (lf 1630279) (lf 62129722499121) (lf 14630469699)) (node (lf 12416589993) (lf 15906513101) (lf 68727262117948) (lf 12416589993)))) (node (node (node (lf 89070240874630) (lf 102816082649227) (lf 7583965257) (lf 3244301)) (node (lf 1812127763) (lf 102816485367955) (lf 50583642456138) (lf 128652524994576)) (node (lf 50031738740763) (lf 4094124085) (lf 136905372803273) (lf 1876131)) (node (lf 1335331) (lf 14564270279) (lf 63779392733266) (lf 138553095848026))) (node (node (lf 110512261243017) (lf 12684992683) (lf 6107586579) (lf 3309867)) (node (lf 86321931657363) (lf 12685058227) (lf 8389369941) (lf 128653061865496)) (node (lf 120407194820755) (lf 139100906021037) (lf 1062978719843958954) (lf 11677769774)) (node (lf 1482925) (lf 58829174300683) (lf 13724936101521842143284) (lf 138554572243056))) (node (node (lf 95118293082253) (lf 96768768688294) (lf 14564368595) (lf 3244363)) (node (lf 3691241495) (lf 30239925518358) (lf 6241853521) (lf 128653330300956)) (node (lf 8117414157133615939732) (lf 614467) (lf 139104127639757) (lf 16644489270)) (node (lf 819747502366670982) (lf 5436448843) (lf 16712114393) (lf 819747502366670982))) (node (node (lf 11745353863) (lf 132503030849705) (lf 5503500310) (lf 3277173)) (node (lf 6789122479188201341064) (lf 33539064487979) (lf 893029) (lf 131951999451166)) (node (lf 2214846481) (lf 647239) (lf 62129655382064) (lf 16241279043)) (node (lf 8560118009301034123400) (lf 1695823) (lf 139104664395965) (lf 8560118009301034123400)))) (node (node (node (lf 4764917767) (lf 6862972516324592599178) (lf 114912858316945) (lf 3162395)) (node (lf 10134659219) (lf 133603213598867) (lf 121510733373595) (lf 138548129792016)) (node (lf 85232590831888008332066826) (lf 68723570860085) (lf 1925227) (lf 16107462768)) (node (lf 811043) (lf 15638077641) (lf 16443662563) (lf 16108003440))) (node (node (lf 5033385995) (lf 12684992653) (lf 133605361361107) (lf 3277107)) (node (lf 117110136316053) (lf 16443187381) (lf 8389369885) (lf 138548666662936)) (node (lf 120409073868947) (lf 851282596235411612) (lf 1941613) (lf 133052584837166)) (node (lf 1368103) (lf 99740291233316286277107722) (lf 139104933028053) (lf 1368103))) (node (node (lf 10671497355) (lf 3288719377) (lf 16443449557) (lf 3318163)) (node (lf 100615582834835) (lf 3825655861) (lf 6174736464) (lf 138548935098396)) (node (lf 18144022454295) (lf 11953940565911115726914) (lf 132507057627309) (lf 12483076154)) (node (lf 2751782921) (lf 7315529805) (lf 136905641238745) (lf 2751782921))) (node (node (lf 783713206245867654) (lf 797232803100295312) (lf 729113) (lf 3187075)) (node (lf 7969822190145161576584) (lf 32989308665882) (lf 1941733) (lf 11677319203)) (node (lf 2214830097) (lf 113812943986823) (lf 132507057660081) (lf 15369617486)) (node (lf 58827831877675) (lf 5369356358) (lf 139104597278908) (lf 58827831877675)))) (node (node (node (lf 1630343) (lf 3288703019) (lf 132505178579089) (lf 3178789)) (node (lf 12013723795) (lf 3825639475) (lf 990912328639266970) (lf 10939990040)) (node (lf 102815008792731) (lf 8389107765) (lf 59380809351210) (lf 2031779)) (node (lf 1859747) (lf 15638012041) (lf 16309313747) (lf 2031845))) (node (node (lf 1663115) (lf 1433647) (lf 133055135768722) (lf 3277117)) (node (lf 30238650343447) (lf 1499191) (lf 139103053766861) (lf 95667980976156)) (node (lf 3394471143134332141588) (lf 4094107681) (lf 68726792478797) (lf 12214362166)) (node (lf 30239724199943) (lf 129207314800843) (lf 9150688575524852891828) (lf 30239724199943))) (node (node (lf 11745239175) (lf 7583703085) (lf 9003002018649834406036) (lf 3309929)) (node (lf 100615985488019) (lf 3825541145) (lf 1859683) (lf 100066161770526)) (node (lf 2080587798) (lf 1745101) (lf 9298240007367613317292) (lf 133053390143546)) (node (lf 7046897705) (lf 14832738507) (lf 68727329235005) (lf 7046897705))) (node (node (lf 360314360616329228) (lf 63225878454323) (lf 136903761928345) (lf 86871082516496)) (node (lf 17044376608779) (lf 103916399583387) (lf 6980124742) (lf 12482723875)) (node (lf 270361) (lf 5436416071) (lf 132506990543024) (lf 16644685902)) (node (lf 58827831861259) (lf 1712209) (lf 3187075) (lf 58827831861259))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a0a3dbc4ef0a89 0xfca3dcc26504b2 0xe541b247bb880a 0x5cc08781588f7b) (w 0x1efe3c686f30ec2 0x1f0637784130cfd 0x68432486570c4d 0x12623e2c3570f87)) (q (w 0x106c1b247c7877e 0x19d43324417882e 0x15161ab85450c8a 0xd2a3e4c1c10485) (w 0x12ac36847cb84b2 0xc4c36847cd8f12 0x1b7410886e08f9f 0x1f4e087815a8fa3))) (q (q (w 0x7ec12247d582e6 0x67414b800e8faf 0x18d633b86348fb3 0xd923edc3150689) (w 0xde61c68379082a 0x1f760b680bf02b9 0x1f7e11782310be9 0x15e23f0c315068d)) (q (w 0x152429547e38a92 0x1f9e19883048fcb 0x1c9437e8069001d 0x1c26384800e8fd3) (w 0x3a3f5c723001d 0x46c08e87018e02 0x12fc1dc849c8fdb 0xd94387800e8fdf)))) (q (q (q (w 0x13ac277851c8e1f 0x13dc27c85f28fe3 0x1fd637e800e8fe7 0x18823fbc4bf06c9) (w 0x1fe60d0863b0cf2 0x17d23fdc64306ad 0x6d23fec4f709f2 0x18a2391c7a10e46)) (q (w 0x1f0a304c1a10c12 0x58a153c357054e 0x1e86096862981aa 0x1bf639e86fd001e) (w 0x4d4098812d0e11 0x1ffe10885308f87 0x200618a83130dad 0x1d7a401c3250691))) (q (q (w 0x1cea402c6d30626 0xb82403c6bf064a 0x3a3fcc79d0ff2 0x1c1400746f98df2) (w 0x202627086ec8e0b 0xde42c0480b8de2 0x7360cc81cc86f3 0x15fc2bd83970a29)) (q (w 0xe541cd8580901b 0x8bc11c8530901f 0x204e0fd82f89023 0x15ea40ac2570695) (w 0x60c0b148178a6e 0x12841ef83c89033 0xa4c182481b8936 0x207e0f38276903b))))) (q (q (q (q (w 0x1d0a410c1810d15 0x60433f48238382 0x157627b855c904b 0x209e15682b30609) (w 0xc14185822f0431 0x20ae33b85fc9053 0x20b60d080010c3e 0x1a1a417c1f503fa)) (q (w 0x1d4c370883180ca 0x20d60fd82489067 0x241bc39d0061 0x13322fec5ff0bfa) (w 0xb6c35a45ff88a2 0x1d840fd87389073 0x20f609a849a9077 0x141241fc41906c9))) (q (q (w 0x13cc27348418382 0x10c29a4843833e 0xe5c21148458082 0x14d2423c57b0afe) (w 0x14b2424c03d007e 0x169c2f9484b8a92 0x213e18685f6909b 0x15242f948518b4e)) (q (w 0x21562e284e690a7 0x1fda273c5c909cd 0x215e24c87f78976 0x213242cc0a102c5) (w 0x126a426c58f0a6e 0xaec2f9485b826e 0xa0c17b485d8bf2 0x2186229843e90bf)))) (q (q (q (w 0x17e2431c4e10a45 0x4d418548658a6e 0x21a629b851c90cf 0x17e2435c2510b01) (w 0x19dc328486d88b2 0x21be28384fe8ca3 0x1932438c2570489 0xecc321864d8cee)) (q (w 0x1d437c487386ae 0xefc250487580e2 0xc2c0cd882890ef 0x1cd412b86909053) (w 0x21ee11f825910f3 0x17a243cc7b910f1 0x14e42b7487d8a72 0x220622a836490ff))) (q (q (w 0x15e42bf81eb0a29 0x220e426851c8a2b 0x190a34fc69f001d 0x190e1ab80011056) (w 0x20ae13d82811059 0x170e2f782bb0b85 0xc2a0d1c1a3001d 0xc342fc45ef852a)) (q (w 0x221e22b85f2910b 0xd92272c4f309c9 0x1372016c1ad005a 0xef424e48898826) (w 0xefc1fe488b897e 0x12841ef849a911b 0x22460608158911f 0x190a449c4a9091d)))))) (q (q (q (q (q (w 0x17ca44ac3a5075a 0x10c1e448978472 0xd1a021c49b0932 0x16742df4899864a) (w 0x4d4182489b8562 0x148c1798594913b 0x228620283f4913f 0x190a451c5390a39)) (q (w 0xc0a217c42f084e 0x562452c2b10576 0x153c29548a78202 0x15aa454c3bb0a9f) (w 0x1c9a455c509081e 0x10142b548ad860a 0x22c620184dc915f 0x1362459c4a309b1))) (q (q (w 0xcc435f48b5896e 0x12a4255873b116f 0x22ee05d80f29173 0xd5a45ec4a909b1) (w 0x171439c464b8c96 0x2306061846c917f 0x11b2461c16502c5 0x58c36e48c5819e)) (q (w 0x232618d85e8918f 0xff2465c17f09b1 0xc6c17b48cd803e 0x23461b783f8919f) (w 0x234e34180650db9 0x23561fe88cd06f5 0x11a246bc3150bd1 0x33c0ac48d986de)))) (q (q (q (w 0x1916322835691b7 0x235246ec17309b5 0x101426b48df8776 0x238e087849291c3) (w 0x1512324c64906ad 0x76428648e58452 0x234a0ecc4ff0a0a 0x1c9a469c1730302)) (q (w 0x239e0878103116e 0xb2a474c1390941 0x12ec2f948eb819e 0x14ac02283c691db) (w 0x12a426d48ef8a5a 0x23ce25184da91e3 0xfe247ac5070af5 0xdbc1f948f78746))) (q (q (w 0x23ee16d834a91f3 0x16fa272c19f09c9 0x13e42e045bf89f2 0xa6e0ce829a8b83) (w 0x86a10bc19b042d 0x66c10c421b8336 0x73e0cc81ce8433 0xa622dec4f90b79)) (q (w 0x13dc2ad4299833a 0x157e27b855e8ab7 0x21d22acc4f70ab1 0x67c42a487580d6) (w 0x139e0cf84e690ab 0x170a44dc4f91135 0x64c10145c388b2 0xede1a783b68407))))) (q (q (q (q (w 0xeca1dac34f0769 0x64c10243b3869e 0x1436276850c840b 0x16b22d7c4f10b5d) (w 0x65414445ad89e2 0x151e27785468513 0x10d22a1c4ef0a85 0x64c100443586a2)) (q (w 0x138e0cb84e28403 0x20ba3fcc71d0ff1 0xd3c44a482f8326 0x10be1a8842e912b) (w 0x2460c4771181 0x181c00046058c0a 0x180630080008c0f 0x682000c6030001))) (q (q (w 0x18840d046038c3e 0x188631181a08c3f 0x682311c6250341 0x191c1ab41a18c4e) (w 0x189633b865886af 0x185a30ac6770c29 0x19dc31546178cee 0x187e33c861e8c4f)) (q (w 0x1802305c6750c15 0x19d431046018cea 0x18ae33a86448c43 0x188a000c66b0001) (w 0x19ac1ab46238cd6 0x187632b861c86af 0x1922302c6570c09 0x190430846458cae)))) (q (q (q (w 0x181e32086068c23 0x3a0ccc199001d 0x67c00741a7834e 0x63e0c7800e833f) (w 0x3a0cdc19b001d 0x694007419d833a 0x1906386800e834b 0x3a323c6db001d)) (q (w 0x1c5c00746498e36 0x196635e800e8caf 0x3a335c71f001d 0x1a0400746758e26) (w 0x1e00381b4801f 0x6d2005c00b0369 0xd4c271400d801a 0x114c44d41b589d6))) (q (q (w 0x170e27c85c289c7 0x23e233bc17102b5 0x1c0ce46798756 0xc4c1a346818016) (w 0x1b6e1f4857e8d7b 0x38a386c2510691 0x10410c47138036 0x1c5e117833a8083)) (q (w 0x1c6e00480a51051 0x1b7238fc3b911a9 0xfc1e5489b82b6 0x157247ec3fd11f3) (w 0x23fe2bc8581046a 0x240639988a30e69 0x240e2fb82390ab5 0x181a482c11f0609))))))) (q (q (q (q (q (q (w 0x241e0ae80cd018e 0x862484c3230c11 0xec3ec490b807a 0x9441a5490d860e) (w 0x3400386f8921f 0x7dc3e249118016 0x245601c83b29227 0x11ac07d84250935)) (q (w 0x24661b983f6922f 0x17a448dc5370afd 0x201c48ec80304a2 0x23e647c88d4923f) (w 0x17da490c58b0bcd 0xc341a4492388a6 0x249e19885f6924b 0x14d4494c2310abd))) (q (q (w 0x30c235492b8a56 0x24be00e8198925b 0x163a498c30d068d 0x191432f49338b4e) (w 0x24de2a488ee926b 0x24e62a186450ccd 0x3d249dc3bf0939 0x2ec0b1493d8062)) (q (w 0x4cc09786f8927f 0x250e29c856a9283 0x16dc481c9030be5 0x251e07d849a928b) (w 0x25261d180fb0939 0x12624a5c5b70be5 0x11bc1f984250746 0x24ae1df892a929b)))) (q (q (q (w 0xd224a7c0fb11b5 0xaec2fc4951862a 0xaee15d85be92a7 0x17e24aac3ab091d) (w 0x14aa15dc5f30576 0x1cc4488495787be 0x25660bd84d89223 0x22e625188b90bf1)) (q (w 0x256e24783f109ad 0x10b446c495d88d2 0x2576216895c92bf 0x258626284c706c9) (w 0x12024b1c6090cd1 0x1154443496586be 0x1252240c481110f 0x10b42c7489f913e))) (q (q (w 0x179c115854292cf 0x40c0ad422b8bc6 0x61c35f86dd12d3 0x136c20386830312) (w 0x19942a1496b82ca 0x19960c188068a87 0xe361c8838d0af1 0xe5e2bf83970af5)) (q (w 0x201e2a485530085 0x25b61ea83d107e5 0x11a423680930869 0x25be1f083c8886b) (w 0xa224b8c1210935 0x28437c42c38586 0x58c01f805d12e7 0x12e24bac49b093a))))) (q (q (q (q (w 0xfda315c62b0ca6 0x25de202865386de 0xef429549798e6a 0xf6c472497b8a96) (w 0x1472472c56b0ae2 0x19824bec3db07a2 0x199c115497f8c12 0xf1424e422b8c8a)) (q (w 0x1a0a4c0c1390ccf 0x260e36e818100ba 0x2616185832f0431 0x16762fb859d0609) (w 0x15e24c3c12b0609 0xabc14d498987fe 0xc2c4c6c3071317 0xe541cd87e2931f))) (q (q (w 0x264609383068737 0x29421f4993842a 0x3342374995893a 0x26662e48724932f) (w 0x123c08480cd1129 0x1c6a4cdc49108de 0x267621f871b814e 0x12724cfc36f08d9)) (q (w 0x2405289a18792 0x2e24d1c043087e 0x25e07b80f9012e 0x19ca4d2c8850691) (w 0x22ec23749a78c12 0x244423e8587016e 0x14442f2836509fe 0x14dc2a6854b0a0e)))) (q (q (q (w 0x94416a857f0b02 0xc541b78349068e 0x194a05bc7390e62 0x2de05b88bb87fe) (w 0x11a435f842512e1 0x26a61b784d9096e 0x1b7405b86a108ee 0x26a426788d6816f)) (q (w 0x1b742bc85370ca6 0x22ec39c850f0e76 0x2de39b873b016e 0x126c0b1801b12e5) (w 0x2dc39381351302 0x12dc48e40b78dba 0x1a8433281830d7e 0x1cec36e89a908ee))) (q (q (w 0x60c25b86be8ccb 0x26a423b86a109b6 0x1cec36e866507fe 0x127205bc979016e) (w 0x1b744c1894111ee 0xe8c1fa466586de 0x1afc090849d1177 0x199405b491d82f6)) (q (w 0x25ce16a8346816f 0x2ec0b1805d1281 0x61c0ec858708de 0x191411586830cbe) (w 0x136c3508401080e 0x136423b847308ea 0x1ca4397856106de 0x136a115c5170dba)))))) (q (q (q (q (q (w 0x8ac39a8587880a 0x130425e83648457 0xfdc26a846c9303 0x1afc09081630176) (w 0x59436e836f02f6 0x1cec251822b1307 0xfa4494422b8e6e 0x2da494c52b0a6a)) (q (w 0x18b410140b78456 0x1c341cb422b8c42 0x16dc18683bd06ca 0x152442985f90a56) (w 0x1cb442189790e62 0x22dc10b462d8e72 0x14b41e2822f02f6 0x22de2a485f90a56))) (q (q (w 0x22dc39a84051239 0x1cb436e862d1086 0x1cd428787e28c5b 0x136a45bc3ff080a) (w 0x130c35f88b702f6 0x2dc31684a30fee 0x2de39687390e62 0x26a2316c5dd0a39)) (q (w 0x25d245bc72d099e 0x1cea48ec121030a 0x247448fc6bf123e 0xffc2038683116e) (w 0x163a45bc73b0e5a 0x127421283a30c5a 0x12dc35f81210936 0x101445b87348c5b)))) (q (q (q (w 0x1cb4270862d09b6 0x22de39d87330dba 0x7624bac4b709b5 0x191432f897986de) (w 0x100c394872f095e 0x1a824d4c401080a 0x15c37c80d508ee 0x247a4d5c1630036)) (q (w 0x26a426c89ab030a 0x101439a83ff0e76 0x1cda48fc4070d06 0x1cb433280b7116e) (w 0x22de2a985f28ccb 0x127421283a31105 0x171c39248838936 0x21442c849a98506))) (q (q (w 0x4d439389a905ee 0x1cdc270888301f6 0x199439687390e66 0x233a332c0b70dba) (w 0x48439386bf1352 0x136c48f80fb026a 0x13844c1873b0e72 0x214625187330dba)) (q (w 0x1764467c2d50695 0x16042f58251123f 0x11c439a850f0af2 0x136c26c83ff080a) (w 0x1afc0bd87390946 0x199442887f70986 0x1cb439b8731016e 0x19962a5852a816f))))) (q (q (q (q (w 0xd92428c50f06c9 0x236a4c1c47f08fa 0x11bc26a8425128e 0x1c9406788c5129a) (w 0x1cb439c836f0b8e 0xf943de4947816e 0x13540ae47bd88aa 0x1c94067836f08da)) (q (w 0x128c46e87390b8e 0x244205bc0b7128e 0x265424c48dd83ce 0x154440885f8928f) (w 0x2656092849a929b 0x17da2a7c3bd0a9d 0xa6a4d4c5b90656 0x26ae18183070146))) (q (q (w 0x141c287856b0e69 0x180c3138200935b 0xdbc49f846e8403 0x10b44b5849101f6) (w 0x12a44ae84770d42 0x24fe36e8737016e 0x12441b881091129 0x1cbc449893f1336)) (q (w 0x11cc23a842d0dee 0x2dc39d84a912ba 0xcd42fc43718e6e 0xfda4b5c551127f) (w 0x10b41b78469099e 0x1f8a4cdc737016e 0x101428187350a0e 0x22541fb801507fe)))) (q (q (q (w 0x11bc23a8473011e 0xdbc4ae8491091e 0x2dc37b872f085a 0x16e4488495d8e6e) (w 0xdc44cd895c935f 0x14ce1d1853286e3 0x24424aec42d12a9 0x181a4d8c333066a)) (q (w 0x1c9c44f81ff0866 0x129c25288b90c96 0x148c37b87290e5e 0x257244fc51d0a6e) (w 0xdc439987371336 0x25ac35f40b7816e 0x160a1b8c4a30956 0x26c435f458384e6))) (q (q (w 0x257625184ab0bee 0x25ae1f483e10931 0x15e24cdc3e506c9 0x153446e49b187ba) (w 0x17d246ec5790b02 0x171405b49b38aaa 0xd7c4a340b78e72 0x231a4dac92b1252)) (q (w 0x124405d815701f6 0x1caa0abc16508d6 0x11c426c80b711a6 0x21ce01c8872918f) (w 0x26de1fe838f11a9 0x13624dcc44f0f8d 0x226a0abc42d02ae 0xee44a349bb90ea)))))))) (q (q (q (q (q (q (q (w 0x3ec4a0889a937b 0xd9c23484250942 0x85a4dfc3fd119a 0x187c31949c18462) (w 0x15a41a5463384ce 0x16c37c49c389b6 0x19341da49c580c2 0xa8c2d743b58ff6)) (q (w 0x1f1a4e3c58f0b2a 0x24b24e4c45908a6 0x25141b2492d88ee 0x26f61af89bc928b) (w 0x252e3fb894b06c9 0xed24e1c2d51385 0x234c01b84db0816 0x234c26d49cb8922))) (q (q (w 0x1b724e6c0b70e56 0x118c250815d1282 0xefc4da4941884a 0x11cc4e5848e936b) (w 0x1cbc39a815708ea 0x10b405b872b0e52 0xb542d385d89397 0xde4128834b0bc6)) (q (w 0x23341ad850f0a6e 0x1cc446a852b07fa 0x123a4e7c0b70e56 0x21544e789d18746) (w 0x145c4e5842d0e62 0xcac48849cf8e76 0xf0c3ef85f5042e 0x14ac29685cd0a22)))) (q (q (q (w 0x234c4e785490fc6 0x215405b872b1396 0x27323efc5170e62 0x1f7e3ef891187fe) (w 0x17f41ba80d108dd 0xa141d483b10ff6 0x11d42398595091e 0x1f7c39984e102ae)) (q (w 0x1bdc394872f085a 0x17620abc5c70e4a 0x133419488dd0b82 0x29c18285f11256) (w 0x251c10b81370942 0xd6c1c8803d0df2 0x23541fe88cd06b2 0xefc29a852b0462))) (q (q (w 0x1f7e4c0849c8b83 0x170246ec18109b5 0x215405b872b1222 0x231c0ab872d0e62) (w 0x24cc2ec45c18e6e 0x23344df89c31282 0x271a495c0b70e56 0x13fc1ab84610cde)) (q (w 0x136c26c856308e6 0x234c49584fe8ac7 0x23541fe83670722 0x2472495c0b70e56) (w 0x1a0c35f86dd0986 0x158c0c0817b02e6 0x14dc29d894b06fa 0xee4480851d0e76))))) (q (q (q (q (w 0x1cc439a892b0746 0x2dc39587290e5e 0x158e39b873309c2 0x1afc2ec817b119d) (w 0x23fc26185eb04a2 0x143c1c6894706f2 0xff4466835906b6 0x16421bcc73111aa)) (q (w 0x684467c5ab04fa 0x110439d853f0c8a 0xd944a581bd06da 0x141c287850109fe) (w 0x148c29b82230af2 0xde41d183b90a3a 0x1ca439787310ac6 0x138405b872b0dee))) (q (q (w 0x170448887370e66 0x171c39281570e5a 0x12020abc737118e 0x26e21bcc5490736) (w 0x138c2fd448188aa 0x158e1dd866489c7 0x18222e0c35b0995 0x56a2fdc25f04c6)) (q (w 0x231e36e866581f6 0x1ce2488c0cf02b9 0x19c42d6415782ae 0xaac224891d8c8a) (w 0x12822f1c5e90bc6 0x15e2495c43b026e 0x105441f493387c2 0x106428788fe907f)))) (q (q (q (w 0xd6446f494186ca 0xe6c443836491bf 0xd644b249b98a92 0x24ce49988fe92cb) (w 0x55a4e1c2970615 0x9e42ca4157917e 0x239c08788ac9397 0x22ac43948ad81f6)) (q (w 0x1cbc27089010a3e 0x1cd429c80b70e52 0x210c4da48738e66 0x12bc05b872b10e6) (w 0x55c254872d0966 0x1372439c73b0e6e 0x153410b490187fe 0x4a4421852b0a6a))) (q (q (w 0x128c1df849d0256 0x12a439684b70d7e 0x26d605b872b02ae 0x126a4e6c4390935) (w 0x17742c784250cca 0xffc4df83a30a3a 0x1cb425184e109ba 0x2dc39581570952)) (q (w 0x21cc39d89b50e66 0x11940ae49bf8e6e 0x191432f84e103b2 0x26d439989bf08ea) (w 0x1ca439788730ac2 0x1cdc0ab84b3095e 0x7fc29148738e76 0x1ccc270862c936b)))))) (q (q (q (q (q (w 0x1afc090849d077e 0x12a439684a3096e 0x1b7405b872b02ae 0x18b639d873710e6) (w 0x2662439c43b1329 0x11ac43a86dd019e 0x1b7446d899890eb 0x109424d80fb0242)) (q (w 0x1cac316887310ea 0x1cb425b86bf016e 0x55c251873b0952 0xe8420d87b890eb) (w 0x9c29c89ad0ade 0x25041b2873506ee 0xee421b87330df2 0x127424d83bf0782))) (q (q (w 0x2dc395873b0e62 0x3ec090889a86ef 0x1ce423b86a106ee 0x21cc43a8471099e) (w 0x12dc39686bf0c5a 0x55c251873b0952 0x1c9414988ac86ef 0x56c3e987dd0e4e)) (q (w 0x2bc0c4814e8837 0x106c0ad86a111ce 0x85a20dc0650dba 0x22e4295852d0786) (w 0x13721e1c54906e2 0x231c20d462d881e 0x222434189c500ca 0x1cac42183c30e6a)))) (q (q (q (w 0x1afc1bb84a3016e 0x106e39681570956 0x1a0e1af85530575 0x192c44f83b10c0d) (w 0x165400b836d0122 0x1ccc270846b08d2 0x1bdc394872f0836 0x55c25284a706ee)) (q (w 0x106e3968737085a 0xdc61b889af12b9 0x3cc03880af0df1 0x1b7430381830066) (w 0x32406780bb01a2 0x171c27d872508de 0xba439a88e5138e 0x1bdc28b83710786))) (q (q (w 0x1afc2ed80b70e56 0x192c1bb842d0956 0x1ca439786450ce2 0xdc60ab84a7094a) (w 0xdc439984e1138d 0x191435086711086 0x133c39c847508ee 0x1294216841b08e2)) (q (w 0x1ca4397872d094e 0x1cdc1bb85db02ae 0x56c09786dc86e3 0x17da1e1c0fb1376) (w 0x29410b82ff10c2 0x253424e8535108a 0x1cac25187c7077e 0x210c1bb8371016e))))) (q (q (q (q (w 0xf0c441441b82ae 0x128c20d873309c2 0xddc1b880b70e56 0x55e45f81570e6e) (w 0x11aa1b8c35f0ab5 0x10b42344377885a 0x1cac46981568787 0x1f6418240b7816e)) (q (w 0x106e06f816282af 0xd641c7839b11f9 0x13ee05f82ca8737 0x15e235fc5730be5) (w 0x17ca37bc36507d2 0x175e2a985790bae 0x124237cc0a7087d 0x112c1534727820a))) (q (q (w 0x4fc0ed822707b2 0x46c3fa413f8282 0xa9e18983488283 0x5021ecc2110615) (w 0x8541854141823a 0x35423b86a28897 0x1cb611485e88e57 0x1cbe083810b0c0d)) (q (w 0xc7c1a382a90bcd 0x94c12a86028e63 0x42408686048e67 0xc3c16e83468e6b) (w 0x94c12a81a08e77 0x1f1e09a84a08f73 0x1f7618382af0615 0x1d1c006800b0fe9)))) (q (q (q (w 0x21d6095830690c3 0x1a8a430c00710c1 0xcc42fc489b82fe 0x22b61088306913f) (w 0x126245cc2af0bed 0x126a052c49d014a 0xf1a45fc455089e 0x231e29a852d07c2)) (q (w 0x4ac198859d0935 0x1d1c430459d8986 0x234e14b830490c3 0x23961988123029d) (w 0x17e2473c39111a9 0x73a4a6c233046a 0x28c18141e583ca 0x8cc2bf40a3860e))) (q (q (w 0x5e60bc86b892bb 0xff24cac7f70935 0xac414d49998832 0x26be310864e935b) (w 0x26ee04f801b0339 0x26fe0d4826b1019 0x6724e2c2af0675 0x11444cd49cf813e)) (q (w 0x17924cdc4a1093a 0x88441649d38a82 0x275e107898e93ab 0x5de18981770691) (w 0x270629a89c10a55 0x14d24ecc3670a09 0x6ec41649db877e 0xa0c16449dd8386))))))) (q (q (q (q (q (q (w 0x278612c88fa93bf 0x278e1a984eb1059 0x157a4f2c3a30a45 0x203c1b249e78472) (w 0x27ae12b895093d3 0x27b609084c30939 0x12724c2c9850609 0x27be474843f08a2)) (q (w 0x10fa4f8c1f10489 0x10dc4ca49f388a2 0x248c4ca443786ca 0xbd2491c35b0976) (w 0x147a13dc27b062e 0xf7c1e549f589c2 0x27e6270878693ef 0xdea1c8c39106f5))) (q (q (w 0x13842c849fb871e 0x27fe287857893fb 0x280629683e10a69 0x11aa501c40509b9) (w 0x4043684a05819e 0x14b2503c75d0dde 0x23443bd4a098a9a 0x14b44f383069417)) (q (w 0xc5417a49e79402 0x2c0038648941b 0x1c3804a0f8f36 0x18a2508c7590016) (w 0x6641274a13825e 0x66600580070336 0x24be127803b125d 0x284250ac42d0921)))) (q (q (q (w 0x4c41834a11801a 0x2866051892e942f 0xc1a0ccc00d0331 0x286e1038a199432) (w 0x1bac003800b0c8d 0x16fa50ec6eb001a 0x287e2fc85f508b2 0x15ec2c083e70ab9)) (q (w 0x288e05384a09443 0x93a512c2b30605 0x26aa0f0c1e703c2 0x21b42df4a27865e) (w 0x26fe2aa89be90db 0x154610485510a59 0x16f2512c2ad1449 0x104c3bd45bd90da))) (q (q (w 0x12ac36b486d880e 0x12ac36146d78952 0x28ae2a4857a9453 0x1bc0318069001d) (w 0x28be09a8306945b 0x1b5c36484b70f1d 0x4c401e83068daf 0x26ee4dd83049463)) (q (w 0x1d02519c5b10be9 0x28c44dd4a3586de 0xeb41d2842e9377 0x28c61f4855a885f) (w 0x14d251bc211118d 0x216440d4a398422 0x14e437648598012 0x17d451885f69477))))) (q (q (q (q (w 0x66a15bc2b71463 0x9ac50e4a3d80be 0x1fdc2654a3f84de 0x290622c896107ca) (w 0x8a104c2091411 0x108a009c38b0026 0x79c2bd402386be 0x16c03086468717)) (q (w 0x9cc13a8a1c9487 0x291e01580f0948b 0xb0a43ac33110e9 0x214a161c29f0122) (w 0x17e24a9c54912a6 0x17d2520c5f51482 0x272a524c5b90656 0x1bc440582bd085a))) (q (q (w 0x116c2c085c50baa 0x258437384850996 0x1bac2c0850f0fee 0x26a41f4832b0b72) (w 0x137215eca490a92 0x1a6c0bf845b88ee 0x15cc3de85d905ce 0x1362525c6eb07fe)) (q (w 0x293634d817f08ee 0x232c34d4a4f85ce 0x176423888cb9306 0x128c2dc86eb149e) (w 0x292c15e8575149f 0x16e44d48a4907d2 0x17ac0f385d8857b 0x292e28885790b02)))) (q (q (q (w 0x1ef42bc85531195 0x128c28886eb08e2 0x291446e867e9197 0xba45264a5187fe) (w 0x29442bd85eb0bb2 0x144425188cb1496 0xd9422e85f69197 0xcc401482e901f2)) (q (w 0x19fc35c869b0842 0x5940c0817b02fe 0x11840ec445d8dd6 0x1914337865f138e) (w 0xf44223847506ae 0x147422e84db09ba 0x15842ed86e90dc6 0x15ec1f3853707fe))) (q (q (w 0x1714378880b0b02 0xf9e2888a2b0dda 0x154c1b289d90741 0x1bac3f185791016) (w 0xdbc460869a88bb 0x227c372818b012e 0x16dc22e8577107e 0x7a436e85d90382)) (q (w 0xf9c5228a3f03ce 0x171446585110dd6 0xd1a1f3c5c70dbe 0x1a6c0bd845d85b6) (w 0xc3419889830d72 0x173c2f985f70aa6 0x1bac2e386df07ce 0x202c2c843e79196)))))) (q (q (q (q (q (w 0xaf41f38a1c8aef 0xf9e2bb86f0857b 0x28ac0228a3f042d 0xf9c2a4852d0a56) (w 0x171c42a86df0506 0x169c28881ab0dd6 0xaf437085b10de2 0xa0c06182ca87cf)) (q (w 0xb5417486f10d36 0x1b841f385d90b8a 0xaf428885c70dbe 0x15de2a98a4e87cf) (w 0x176415985f50bee 0x15242fa45b18b72 0x1ae421687268dbb 0x128c3fb89610dce))) (q (q (w 0x165244fc6f10dd6 0x154c1b2845f084a 0x17dc2f9880b0572 0x1bc4375889f10a6) (w 0x171436f86f10506 0x16e42d8850f0b8e 0xaf437083e7143a 0x15e22d8c5d307cf)) (q (w 0x15dc2fa489f8be2 0x1bac3de889f0b72 0x15dc4658a1c8aef 0x23ea2bbc5b107ce) (w 0x944522867f0302 0x1a6c2e385810dbe 0x1bac2f985531306 0x60426e489f8b9e)))) (q (q (q (w 0x291433f83ff08e2 0x5fc26e48cb913e 0x15ec2a989830d36 0xffc23886eb1196) (w 0x15dc2d883e7113e 0x227e2dc85f28b63 0x232e14182db0595 0x171436f86f10186)) (q (w 0x154c4c1869b0b8e 0xf9c2bb85b1113e 0xaf637582bd0dc2 0xd921f3c3ab0925) (w 0x4ac24d45778842 0x227e0fd851e8b63 0x23ea4ecc4a90dcd 0x13842824a3f82fe))) (q (q (w 0x292e23b86b4948b 0x1aa2526c3ab0f51 0x11dc3594a4f88ee 0x294e01e824e94a3) (w 0x288252ac5c70de5 0x9341854a578a22 0x5cc4124a598526 0x296e432856e904b)) (q (w 0x29763a584050e81 0xd9252fc0b301f1 0x5ec1a445bb8b76 0x3643fa4a618626) (w 0x13cc42a4a6381aa 0x139e27984e690ab 0x290a009c1d70025 0x36c53141d780ca))))) (q (q (q (q (w 0x23b62d988ec9487 0x1a02395c0df0e55 0x10644ff4681801a 0x26fe0d889be94c7) (w 0x278a1cdc3950735 0x13c448e49e3832e 0xed61a783b4923b 0x22d2491c3631245)) (q (w 0x4bc42c4a6582f6 0x295e0d48a5690b3 0x277238fc3590e3d 0x244eb49dd8322) (w 0x299e118855a93af 0xdbc534c40707ed 0x28463ac8a1094d7 0x1402536c4a30935))) (q (q (w 0x101c34b4a6f89c2 0x101c3634a718f02 0x8c410d4a738cfa 0x140a53ac24f14a6) (w 0x13dc2bd4a7786de 0x6ac0e64a7989ea 0x29ee08d841a839b 0x85a53ec0db02c5)) (q (w 0x85e296852b008a 0x29fe039806d0c8d 0x2a062968a010abd 0x1c005800d0cd5) (w 0xeac2914a838f3e 0x2a1e1088a18950b 0x16f62aa85bd1365 0x1c005800d033d)))) (q (q (q (w 0xa2c34049b389e6 0x18fe311863e9513 0x288e09b8a230609 0x2a2e07f80fd0c0d) (w 0x21f2546c12b0939 0xf144744a8f864a 0x11e02381429523 0x191a549c5fb0c95)) (q (w 0x6c3234a9580be 0xade0d782b6952f 0x28c450f83710b7d 0x2a0411a852c86e3) (w 0x2a661d184a08b7f 0x24ba54dc42514d9 0xdbc3724a9d826e 0x2a861df88d4953f))) (q (q (w 0xc12551c2830595 0xc345174aa58656 0x225c2fb4aa783e2 0x2aa610380a2912f) (w 0x2aae00680070335 0x3400580070e09 0x7043a04aad8eee 0x2ac608086c8955f)) (q (w 0x2ac249ac9350a19 0x7ec3a44ab1821e 0x12ac3844ab38e7a 0x43c35c4ab58cb2) (w 0x3043514ab7820a 0x2c0074ab9819e 0x283e0068a0e9577 0x1d3a55ec1c1048d))))))))) (q (q (q (q (q (q (q (q (w 0x10742c04abf8382 0x2b0e06782cc9583 0xd22562c16711b5 0x10742be4ac784b2) (w 0xb6c0b583468afb 0xa0614082ce82d7 0xbd417b80350405 0xfae1f5855e8407)) (q (w 0x13c40ea82a90341 0x52c02884c88abf 0x7043a444c9829e 0x2ab2564c2470fae) (w 0x1912565c2e705d2 0xc7c4844acd895e 0x2b3e10888749213 0x47c4ddc9bb02c5))) (q (q (w 0x286611c8a1895a3 0x192a569c1f10a41 0x14d256ac4b3095e 0x12cc5664ad7878a) (w 0x24ee095893a959b 0x151256cc11b0c51 0xefc052454587b6 0x2b761df88cc95b7)) (q (w 0x10ec2d285290941 0x2b7e08585fc8a53 0x147a2a1c6210a85 0x5cc1a346218a72) (w 0x205e283881695c3 0x2b8e2a583bd0a61 0x14662f485190925 0x17f2572c41311e1)))) (q (q (q (w 0xe642c04ae78196 0x104c2b74399873e 0x2bae05780e495d3 0x1fda576c40b1525) (w 0x740f24aef872e 0x1c9e255872683cb 0x1762578c4450b5d 0x136a579c2e90a22)) (q (w 0x9644a84af58956 0x2be6201850c95ef 0x140428283830a19 0x203c1f4836495f7) (w 0x41c56f480f8afe 0x2b9a57ec60315bf 0x7ec17a4ae7818a 0x2c062db883e95ff))) (q (q (w 0x2bc62c88af10b29 0x17da581c1f30485 0x15242bf4b058b66 0x203e22a880e960f) (w 0x2c2611682350a61 0x15fc2c0855710a1 0x15de20f857690a3 0x13842ca485190a2)) (q (w 0x294c10d824e9617 0x151a587c1c7161b 0xf4c2a3496392c6 0x57400a8ade9623) (w 0x2bea589c24902b6 0x2c5e3048b158cc2 0x1e3252fc2e314bd 0x288258cc7b50952))))) (q (q (q (q (w 0x83c4c84b1b840e 0x2c7601b83b49323 0x2c7e26d84070efd 0x1c5e18287170615) (w 0x46248dc91b0f59 0x17a208cc6010c32 0xb5c3dc864507ae 0x2184288874a9643)) (q (w 0x11cc206864a9647 0x9841a54b2588ea 0x18fc193426185b2 0x18fe25485e6864f) (w 0x2102593c3250d8d 0xb5c3014b2986de 0x2c7e58f86949657 0x2cb636a84b70f69))) (q (q (w 0xe7c0184b2f963e 0x1a242028690873f 0x11941fb486d90da 0x2cce26e815d1663) (w 0x2cd626d84130f59 0x160259bc4070ee5 0x2ce620e851104ea 0x46241cc8390e9d)) (q (w 0x30c34d4b3b8e0e 0x2c5554b3d9572 0x56423184909557 0x12242354b3f89b2) (w 0x190a244c4d902b2 0xdbc5224b418816 0x283a5a2c1c11687 0x12d43e24a0f8f36)))) (q (q (q (w 0x1a525a3c47508e6 0x2d2e1a48b4984ae 0x25be022852712dd 0x1a2a5a6c3c50a61) (w 0x108a5a7c6970952 0x276437a4b5187ca 0x1b4419287ae93b3 0x2d5620388f096a7)) (q (w 0x2d5e25a84b10c95 0xb825acc10f167d 0xbc4122463b8c76 0x183a5aec15b16b7) (w 0x33c3a1460b8c16 0x2c963048b248c1f 0x2cfc26d81091681 0x18b25a0c47308ea))) (q (q (w 0xf3c249462d88ea 0x2a925afc4a709b6 0x2b52544c00b1512 0x29e43cb4b619212) (w 0x1c0068aba96c7 0x2d9645e87509577 0x1f125b3c10f0e79 0x20ec3d34b69894e)) (q (w 0x2d760b98b5c9077 0x3ca58ec3cf1639 0xa7c3fc4b6b8166 0x56c1788b1296db) (w 0xc3c0b98b5d0e66 0x2d761c3891c9627 0x2b0613a85131581 0x200a5b7c40510fd)))))) (q (q (q (q (q (w 0x186408a4b7182f6 0x60433e41158c02 0x12ac50a461982f6 0x2dd636a87b116e7) (w 0x29da5bbc0d70c8d 0x10b44494a778382 0x2dee1b7850496f3 0x2df619683291439)) (q (w 0x28425bfc1810691 0x22c25c0c3350666 0x3432b48b188ea 0x1b1a5c1c00b000e) (w 0x10b42ca4b8582f6 0x1db43e24b878506 0x5325c4c7150f2a 0x181211bc339046e))) (q (q (w 0x127a19cc1110226 0x2e361d18b8b8946 0x127a5a0cb4109b1 0x10a4321449f884a) (w 0x4341d88494971f 0x2e4e1168aaa9723 0x7045374b9583d6 0x2e66080815a972f)) (q (w 0x2e6e3b081fb0f4d 0x5a60b481710cf9 0x2e763ae81fb0f45 0x2e7e3b187d30de9) (w 0x5a60b481790cfd 0x15ba0bcc4f7042d 0x5fc3584ba18a6e 0x5cc0bf869a9747)))) (q (q (q (w 0x11dc0608488974b 0x2c00387088913 0x1e5c5c1400b801a 0x2e3c2800a9707) (w 0x1b4255dc68d1575 0x1ed25d3c7af096e 0x1ada5d4cb1f0952 0x29ac34a4bab88ee)) (q (w 0x30448b8158975b 0x2ebe1df89c0922f 0x5b426c84a3122d 0x152410b491788ee) (w 0xc1449186f8842f 0x1be609584c30b62 0x1e3a491cba90f19 0x101c3494b9f973e))) (q (q (w 0x28a43aa4ba98efa 0x2ec608187549453 0x220a5d9c41310fd 0x40436986cf09c2) (w 0x66c29a4bb581f6 0xef44948946976f 0x2ba43d6492986be 0x12dc5394ae98d2a)) (q (w 0x2ee626c84dd14e2 0x106a5ddc4770d61 0x8ec1f54bbd825e 0xfae03a8a7e8477) (w 0x2cf22afc1910abd 0xcc45c04a7f857e 0xade15982b6967b 0x16f2406ca791019))))) (q (q (q (q (w 0x64c10045bd835e 0x29660968a588403 0x150a49cc4ef1271 0x13bc2a2454389de) (w 0x1d9e3b38b3a8a8b 0x258a59dc16f02b9 0x654415496389de 0x21460d888509057)) (q (w 0x203a37cc3310df1 0x9cc428480f94f2 0x24a64bd892890a3 0xfd25c0cbad0efd) (w 0xfc4f74bbf880e 0x8e1ad80229783 0x2f0e07080df0335 0x10fc228835f1341))) (q (q (w 0x67418549a19036 0x1a2c255867c978b 0x2f1e1188aaa8cfb 0x1b3a5e4c1b705a5) (w 0x245e04bcb820a 0x2f3606088a69783 0x73615781cd05a5 0x194a5e7c4250b61)) (q (w 0x8e45404bd18812 0x2f56149819c97a7 0x19221ccc3990061 0x2f343794bd7814a) (w 0x2f3635a87610daa 0xbda5ecc24b0a61 0x1341f64bdb8202 0x2f76255878c809b)))) (q (q (q (w 0x2ade55b8ab10dcd 0x1ed43d3853915d1 0x71c5294ae98f5a 0x2f860cd8a8097bf) (w 0xb4a5f1c2590485 0x296614980df14b2 0x1a925f2c1811459 0x61420d4be782fe)) (q (w 0x2fae0c387a097d3 0x3d25f6c11f14f9 0x2f3c2c740b18162 0x2fbe09487de979f) (w 0x2fc6183832f1511 0x2a265f8820b1511 0x66a5f8c33115a1 0x2fce18383050526))) (q (q (w 0x19625bbc0db16ed 0xd2232cc12d023e 0x22cc24e4bf590f6 0x2bc0c480ee97ef) (w 0x191c5bb816297f3 0x61c3584b778d3e 0x2b5e1098ad697f7 0xc2a5fec1890295)) (q (w 0x1ae25ffc2110526 0x1b92600c17b02e6 0x130c24d4c0382e6 0x2dde0bf8b76980b) (w 0x1a62603c33117e5 0x3ba604c17b02fe 0x191a41bc0f3106e 0x30040918c0b82e6))))))) (q (q (q (q (q (q (w 0xd241288a52981b 0x2dbc02d877e981f 0x1b544c98ae90f4e 0x1ed45638b71061a) (w 0x269a4c9c7ad04b2 0x138428f8af10a7a 0x7c410a87b10f4e 0xc1c1528279052a)) (q (w 0x2b1c18687cb060a 0x2a240e8879d0e3a 0x1ce43cf89930bb6 0xc345f942958f5a) (w 0x1eb439c8295158e 0x264e57b87b4852b 0x111c285850916d1 0x104c444857109b6))) (q (q (w 0x269e3e986f28a17 0x1a5402b878d0ec2 0x1dc438e878d0a16 0x2b1c18783110f3a) (w 0x1ce43d682590ec2 0x148c27e824295d3 0x1dfc3d3883b0f76 0x12741d183c1078a)) (q (w 0x298436a8ae90986 0x1d843d6873904b2 0x1d843d687391326 0x2fa44d344fd852a) (w 0x1dc438e850b0d2a 0x2b1c18783110f3a 0x9643b08a610daa 0x20ec431450b8e72)))) (q (q (q (w 0x22843bf83bf0f4e 0x29443983a30f62 0x1ed4285878d0986 0x9645308af70daa) (w 0x13f433587610e72 0x1a5214ac7ad052a 0xc341a4826500b2 0xa5410787ad060e)) (q (w 0x142e033869489fb 0x161c20987bb8efe 0x1eea4c9c4ab09b6 0x1ed42548ae50b0e) (w 0x1eb44c986d5180e 0xb4c0e3800c8f77 0x1ad43fc80d7053a 0xb5452c86f3122e))) (q (q (w 0xd241a3825f04c6 0x2fcc185830d040e 0x1e7c15f87bb0f1a 0x13f433582930f5a) (w 0xa7c54940d7852a 0x2d7c17b840f0886 0x2bd4393834709b2 0xc4c2558a61020a)) (q (w 0xf6c284862a89fb 0x1eee4a8856f0ae2 0x269a48bc4c30da9 0x1d843c6829500ea) (w 0x25dc3bf499381ae 0x264e3d689931527 0x142a574cb350a15 0xa7c2fd4b358826))))) (q (q (q (q (w 0x4045ab8ae105ee 0x142a5b4c31314c2 0x11d45b487bb04ca 0x2ba459a84dd08e6) (w 0x1dc438e80750de6 0x35c3b082950f3a 0x2a4c4c984850f5a 0x3345a040d78f5a)) (q (w 0x1e743b8871d02b2 0x1bcc36a878d0956 0x1eb409881270272 0xa5606b803301f6) (w 0x33406384a50c85 0x47437987bf16b2 0x1e3427e8b5f0daa 0x3ec3ce87710e3a))) (q (q (w 0x142e3b0862d0066 0x18b612f826316d9 0xc4c53082f715c2 0x4a437986d51122) (w 0x1d8407d850b0266 0xafc3d680d7052a 0x1e342558b3e852b 0x48c09b86f30daa)) (q (w 0x19ac285c0fb025a 0x269a3ddc0d7052a 0x1c7427e86d50236 0x1e343b0879d0ee2) (w 0x35c14a866b0f5a 0x39c31649938f76 0x2f345308ae105ee 0x1d8436a83130de6)))) (q (q (q (w 0x1eec4c9812f024a 0x1eb415f82950cd6 0x19aa06bc0d701f6 0x19aa14ac12d0262) (w 0x1a543798a7b00ae 0x5ec0c081730daa 0x29f206bc0d702ca 0xdbc3be462d8306)) (q (w 0x6540cb85948f77 0x73641381cc9327 0x2f124d3c42d1615 0x2f7a53dcbff0422) (w 0x8bc2de4ae984de 0x93a59ac2171096 0x85a59fc26f038e 0x27ba5a0c84b045e))) (q (q (w 0x28bc5f980450012 0x2db60ce898496d3 0x29e4577c5f115dd 0xac615888b896df) (w 0xe8245ccae91511 0xff2016c513005a 0xb545704513907e 0x2cde59b868a96e3)) (q (w 0x19ea5e2c3fb078d 0x15c5e6c18102fe 0x106c0b18b7701b6 0x196206dc16502aa) (w 0x30325bbc13102f6 0x2a125efcc01024e 0x5cc3754bff89c2 0x19ac0358b80981b)))))) (q (q (q (q (q (w 0x2f22608c66b00ae 0x7c41a3824905aa 0xa4c5f9830b061a 0x2cd441d4bc98012) (w 0x95c4f582450f6a 0x2dd2609c7610e72 0x1a540c286d5020a 0x210c5e487611826)) (q (w 0x106c3c680db01ae 0x172439c8c1101be 0xfdc1c0889496eb 0x13742528bbf1232) (w 0x2343ce871d09b6 0x18c3bf8695080e 0x1e346088b7500ea 0x15c34a4b7581b6))) (q (q (w 0x2da4186834904ae 0x1a525b4c7390cd6 0x210c5b480571826 0x19ac5ba80db01ae) (w 0x10c45c74b698b92 0x19ac0348b68971f 0x1ce406f8bc896d3 0x22c45ab84d89823)) (q (w 0x18243ce87711496 0x298439d825304aa 0x19436a86b50efe 0x304c34a8185030e) (w 0x35c4218c110ec2 0x2ef406d879d0e3a 0x172439c8b6916ea 0x2da616a893081b7)))) (q (q (q (w 0x1d43bf80631759 0x8843fc40db81b6 0x91406082a50376 0x20540ae8349048e) (w 0x1fea110c2bf04ae 0x257c45883a508e6 0x17f402d877f11a2 0x1c740ae80c7019a)) (q (w 0x1ec4019879d0ee2 0x5cc3c682210d2a 0x1ce406d866b0de6 0xf04468877e8443) (w 0x27be33589ef0746 0xaa413f84290b25 0x241c3fc83cf0c96 0x3044688b331162))) (q (q (w 0x5743ce87710e3a 0xd24599c1db04a6 0x16c3bf8b1315c2 0x27bc3b08c130d2a) (w 0x1dc438e80d7057e 0x36c37981730f3a 0x210c39c866b0066 0x8862e482210f62)) (q (w 0x1a540368b550efd 0x1e7c45c80590f6a 0x1d8245cc78d02e6 0x5cc3c688b90fa6) (w 0x88433580db0de6 0x241c33048b981ae 0x1c74458836f03b2 0x1e9c270879d0ee2))))) (q (q (q (q (w 0x2b5c036877f0f62 0x5cc2b088431172 0x19ac01980db0de6 0x7662e480d70442) (w 0x7640ae80bb1791 0x36c39c86f302e6 0x22c63ea87608443 0x36c379878d0442)) (q (w 0x914128857c9173 0xe8c29b83fd0722 0x20ec2708863113e 0x1d843d887390f4e) (w 0x210c0048baf083a 0xd240858b328723 0x1dfc589815b15c2 0x1d8460986950722))) (q (q (w 0x1c7406b82bf0442 0x1bcc0b9879d0ee2 0x210c39c81d901b6 0x8862e488b90f62) (w 0x18dc0008375132d 0x2e442ca82a30512 0x29ec3d384e10b1e 0x1dc438e82bf05da)) (q (w 0x36c37988b1085a 0x8840ec808d0012 0x36e2e4878d0f62 0x5e627981b102f1) (w 0x251a0ecc12f1399 0x15e2110c35f07c2 0x12721c8c4f509ee 0x1f122bec3c10076)))) (q (q (q (w 0x4d44dd47398a7a 0x22c60d28be08f8b 0x22c245cc0030795 0x4cc33348b1833e) (w 0x14a629489c28ccf 0x1d2a4cbc3911281 0x4c432b49bb951e 0x17144d549c3825a)) (q (w 0x13d417585d8939b 0xbae0d981ad09f2 0x3c407b82b50171 0x1e041f3878e856b) (w 0x29d42bf49ef8f52 0x1b944aa86ec94f7 0x6043444a8f8dce 0x2cce0c0868e9627))) (q (q (w 0x1bb25bac1730dcd 0x5fc3574bad82e6 0x2f8620384da9793 0x29c63c08a7107e9) (w 0x2872608c1c10491 0x16042bf85110a9a 0x2c241f286da9827 0x28ec37746db87be)) (q (w 0x1dcc20287889477 0x30562a483969613 0x1bba2e0c3590b81 0x1b2260bc6e5080a) (w 0x29d42bd4c1982f6 0x23840bd86d094eb 0x2e8a470c4d9170a 0x2c9c3c04ba3880a)))))))) (q (q (q (q (q (q (q (w 0x306e0e08684964f 0x24ba0abc99102ad 0x307609381230336 0x67a60fc7d91051) (w 0x66c1814c218246 0x26440ab87d90246 0x1aa40bf89e082af 0x30824f0c77b0e82)) (q (w 0x83c0cd4127824e 0x308e0e0874a9843 0x1bca612cc110e95 0x5cc36f4c2782e6) (w 0x152452085149853 0x14442bc4c2b8ffa 0x2ae453f86de985b 0x30be55e873c94ff))) (q (q (w 0xe82618c36f08dd 0x73a00cc01f0032 0x294c03c43a1803a 0x7941274c33839e) (w 0x30d6254878a83cb 0x11e623c847b0c95 0x102c26d83db0add 0x1362ab804c88f7)) (q (w 0x30de20084a709b5 0x54a61cc4a310f9 0xdc30341538136 0x30ee26d83f515aa) (w 0xd400a81d513a9 0x56c1238245011e 0x25724eac2a502ba 0x6140b1495d8aaa)))) (q (q (q (w 0x27541a44185823e 0x46c32449d58696 0x15c02e8c3d82c6 0xb5c1878344987f) (w 0x7cc0fc86050342 0x91c12281b9037e 0x310602b86488373 0x30fc3494c4380ba)) (q (w 0x1bc40bd86d30302 0x310261fc16502e6 0x1a4c61f80d501b2 0x5fc0c086f10d66) (w 0x3543244c3f82e6 0xff43be4c4181b2 0xe8c0f88530988b 0x112e098844a8a63))) (q (q (w 0x1440a680ed0115 0x311e0fd82fa81db 0x115c22a884f158d 0x904290484f987e) (w 0x11a421a8503090e 0x1944322837f070e 0xd1c16e87330f72 0x137426c834907aa)) (q (w 0x1ec423e86b302fe 0x17cc2fb8537061a 0x213c3d588530f4a 0x11c438c876f0f32) (w 0x10d622a84570882 0x13f222bc3dd1789 0xe3c44644fd82f6 0x96c122438f872a))))) (q (q (q (q (w 0x1cc036819c872b 0x4dc050881a833b 0x213e1868c388ca3 0x1536296854d13cd) (w 0x2236210841f1295 0x12525e2c3ff07e5 0xaf43794c39885a 0x312e27087a69893)) (q (w 0xb32626c26f016d 0x7040618c4f85b6 0xf1e1ef83c698a3 0x8b401e824b0431) (w 0xba41738aaa98a7 0x20fc46f836498ab 0x28944d548df94c6 0xe861d0824e944b))) (q (q (w 0x79e28881e70b01 0x16042a9850f11f1 0x14b247ccb070afe 0xa0c3ae4c5790aa) (w 0x14440f385d898b3 0x4940a9849a83cf 0x1e1c57f8bca82a7 0x27ec45c89b69797)) (q (w 0x198c2a348b991fa 0x1ad4061874e98b7 0x317e2aa89fe98bb 0x24fa630c50f0b01) (w 0x84575493f8aaa 0xa40f780f901ee 0x14442e3827505d2 0x3de35f85d88043)))) (q (q (q (w 0x17da13acac9185d 0x92c5a046bf8fee 0xf2c4258aab1492 0x17d401f83df12ba) (w 0x17342ba88d50be6 0x21541c8850f0a22 0x2e940ae43cb91f2 0x155415e8ac994fe)) (q (w 0x17642bc85c705ce 0x9da575c5b90796 0x6ac575807500ca 0xf2c2bc855511f2) (w 0x17b4051827495d7 0x207c13b85d90346 0x1ac0388065016e 0x11ba631c25100ea))) (q (q (w 0x218400580cf085a 0x26ac13a400b941e 0x79c13785ed016e 0x171412885c70016) (w 0xd9c47c8c530aaa 0x155415e855311fa 0x15546298aeb18c6 0x23e41e587e30af2)) (q (w 0x95c55e400b8b8e 0xf2e3fa8275801e 0x342888c630b01 0x19405b890b0796) (w 0xe4403a806b00e2 0x76247ec5490b8e 0x318a0ecc3650fee 0x16042ec88270436)))))) (q (q (q (q (q (w 0x69c09781d90a1e 0x2c38f85c70722 0x1c447e85b90a92 0x298c4a541d980d6) (w 0x184488868491fb 0x79405b834904ae 0x86c2ec8c010aea 0x1c4d482b30666)) (q (w 0xc3415e85490722 0x15542db81e70bee 0x69c21c845e8437 0x302c0ae42b98572) (w 0xae4430800d019e 0x16dc2fb81e70436 0x23541b287f70782 0x23f42aa82bd0b8e))) (q (q (w 0x17620f3c3910e3e 0x86e18685ed16e2 0x302c24d80fb02b1 0xae63fa843f019e) (w 0x29fc6178bb502b1 0x54c4d5818b012e 0x154412890b016e 0x3459c826f03d2)) (q (w 0x86c2fb85d10572 0x1c7c2e283910afa 0x155415e85c70a92 0x247a02ac58104a2) (w 0x15426185eb1802 0x2b2202ac58104a2 0x1542dc85d905ce 0x79c1ad850f0032)))) (q (q (q (w 0x23f42aa81d9057a 0xe442e3800b0e3e 0x661ff84da8017 0x156005841d104a) (w 0xd1a04bc4f91601 0xb54186841d104a 0x128c04b85f701ee 0x237202ac00b00aa)) (q (w 0x54e3f9868d0946 0x766288838b0bb1 0x25841ff861909b5 0xffc20e81530832) (w 0x7a62a48a4083cf 0x2f3210dc0970bed 0x1c41e5800d05d2 0xd1a15cc2d5068e))) (q (q (w 0xae21c5c2e9179a 0xacc18683ff02a6 0x17cc2aa821b01ee 0x79c20e85c7012e) (w 0x79e03a80b700d6 0xae616a830d0715 0x1c00781811029 0xacc2aa82b9001a)) (q (w 0x25c07b85f305aa 0x86c0358075016e 0xffc0a981e70946 0x1e0058055083a) (w 0x25e29583dd11dd 0x286a07bc1051025 0x8bc2fc415384d6 0x79e2aa884b0db6))))) (q (q (q (q (w 0x25ca10dc8070be5 0x1b1c5c285d90626 0x86c3fb84c30a1e 0x169c212842d0ee6) (w 0x1ddc14185910b2a 0xace00385c70e82 0x136416a84630595 0x1fdc2878b850bb2)) (q (w 0x1dcc37c821b0946 0x1ddc212858b085a 0x1c3be85c70e82 0x21ac1a5421b8b4e) (w 0x176426d82d507fe 0x128c3fb850f170a 0x1b9215cc0070eee 0x220c07d8135158a))) (q (q (w 0x1d0437c86c70572 0x1df415987530b8e 0x5d4354438b800e 0x176416a8acb068e) (w 0xcc455686c70a22 0x17dc4d4830d065e 0xcbc0ec8aac82eb 0x3ec1828aa50be2)) (q (w 0x1dcc0ba84a3142a 0x86c2ca82790716 0x1df415987530b4e 0x262426d4175800e) (w 0x10a0ecc4a30bd6 0x76440384991362 0x1be41c585cd170a 0x163c212842d0ee6)))) (q (q (q (w 0xacc3a9851702ea 0x620bac0070efa 0x76626189ff170a 0x17143be84e102e9) (w 0x130c15c4175800e 0x14ac0228853078e 0x5d43bc884b0a92 0x7641b2421b800e)) (q (w 0x1ddc25183df078e 0x944589834883b3 0x14446168a2b0aee 0x17e4186822f155a) (w 0x86c2dc85b703b2 0x1ddc425852b008a 0x1c0ba87790a92 0xdb427f400790aa))) (q (q (w 0x766132856e82eb 0x148a10dc42d0b25 0x210a159c193032e 0x10742bf42b98522) (w 0xf1e12b83488717 0x22a1e5c3a30925 0x5321efc051083e 0x14e42f2445f815e)) (q (w 0x8e411a8a868afb 0x8e607f8ae6846b 0x136a2c5c0a70535 0x16e451845d18826) (w 0x9945d945ed835e 0xcac45285f48db7 0x21ae108884a9027 0x220e2bd8a191441))))))) (q (q (q (q (q (q (w 0x24ea46ec2c115f5 0xeac29048fd9302 0xc140208302923f 0x220e58d88828083) (w 0x1d2421683ab0929 0xc0a49dc7430e82 0x149446a490d921a 0x215427984e50a2a)) (q (w 0x11cc23a864a8a4b 0x262627089e492e7 0x30c24d8c2650691 0x1d43a089e5885a) (w 0x61c53486849433 0x1d0423b86a306de 0x101c0b284dd00ea 0x1a1250dc0750e82))) (q (q (w 0x1d2a50dca1b00c6 0x101c26e4a319406 0x1d43a080630d0a 0x284c03787e894c7) (w 0x8fc0be87e98d46 0x298c23b87e8955b 0x8fc0318685155a 0x2dcc36047e99436)) (q (w 0x58a531c0fb0282 0x1bc5314a439486 0x1d0c50c80bb02c6 0x1d3a3f4ca1b0fd2) (w 0x1fa63f4874d0b8a 0x14123ffc5490ffd 0x1eb250cc1b50386 0x5bc1a44a1b8b8e)))) (q (q (q (w 0xade15b837094c7 0xdc63d484ad0d9d 0xf0c236860f0dcd 0x2b160b386d4955b) (w 0x1d343788c3f1221 0x1e24087875c9597 0x112c10a898c95d7 0x16762ce86f8931b)) (q (w 0x166418285c30935 0x29d22ccc5c50b36 0x20322e1c507036e 0xbea53ac1a90aaa) (w 0x26e40034b018506 0x237e2a588de9637 0x235c2f2844d0b59 0x7ec1214b71862a))) (q (q (w 0x1d325d9c75f0f4a 0x2bf40ad4bb595ce 0x32c16b82d90622 0x30b60ae834b0692) (w 0x20fc3fb89c910a5 0x1c6c40d4c2f8832 0x3d2629c009026e 0x6245234027804e)) (q (w 0x2c1c0f587e2948f 0x28404d80f483d7 0xbc4c182e9087e 0x1762017c35b06b2) (w 0x9bc3d54c6388e2 0x13ee16d84fa98cb 0x3bc079839d1101 0x3d404280f2873b))))) (q (q (q (q (w 0x115e01f8456810b 0x2412440c1230295 0x85450b49058662 0x107c1c588ee942f) (w 0x128220fc549160e 0x203a2ffc49d0bfe 0x9ac340480f8f7a 0xa2c59f824f18cf)) (q (w 0x1df44d3877898d3 0x2a6c2354c6b8ee6 0x83c6344c6d89b2 0x31be4fe878698d3) (w 0x27f43674c718f16 0x31ce1af894493fb 0x31c62c9842d18e1 0xd2263ac99f0ee5))) (q (q (w 0x2d4c1a44c7790f2 0x31ee4ec84da98f3 0x149263ec2110a59 0x14961ac8563082a) (w 0x66263fc5c701ad 0x12fc4de4b0f961e 0x320e17f8a9c9903 0x156c513c1af144d)) (q (w 0xcbc507455b94ce 0xd6c2db86be94cf 0x321628885808d7f 0x2f1a643c18702c5) (w 0x9645ce4bc789ee 0x261e19889869913 0x282232cc1310cb1 0x12fc341420d841a)))) (q (q (q (w 0x282608d8be88d07 0x88235fc3630d7d 0x24328422187d2 0x8d611a8c7c8ca3) (w 0x203a4e6c5c71399 0xe4428a480f94f2 0x14563fe8a408723 0x8aa2a7c54f1251)) (q (w 0x6b4017422b8326 0x15662ad8558805f 0xb2244c16d0911 0x624010402d86b6) (w 0x3b60c480ec8043 0x26322adc351171d 0xcf459047fd8012 0x263609c8bc09253))) (q (q (w 0x1532016c4210059 0x16642d2454d8422 0x206609088189483 0x1402590c0cf1861) (w 0xc644e94b8f89da 0x274e5588bb08633 0x11dc5d584a90d55 0x15e2558c4dd09b6)) (q (w 0x152c04b857f172a 0x8dc0a740979402 0x55e1988156846f 0x1e6002800900f1) (w 0x2f82500ca4d0f1d 0x5cc377417182e2 0x5940a88c00949b 0x2eae04b8936972b)))))) (q (q (q (q (q (w 0x2ec63bf8a030f59 0x2f0637782650cfd 0x200436183250ec5 0x2fa61378c669003) (w 0x14a609b82970a51 0x27ce24e89f30941 0x14d21dac3cf0769 0x2fba618c52b178e)) (q (w 0x5f426e4bef8782 0x319e1b7877a82fb 0x115622a87bd0ded 0x1bde26c8ba309ad) (w 0x32123dec4050eb9 0x281451a4ba384de 0x28162348a9f08d2 0x136426e840315a9))) (q (q (w 0x2b543968266946b 0x180a133c403080a 0x76c2f487310452 0x8aa2f4c349068e) (w 0xbdc17a8035043e 0x4fe1c2813e8457 0x182405682270285 0x2b61ab864b0c26)) (q (w 0x25841b285530bf1 0x9a41368a1c8287 0x10b40338a8e844f 0x1bc425184c30dce) (w 0x14057815711ca 0x1bca0abc331150e 0x11c44cf426985d2 0x9a45fc80f90176)))) (q (q (q (w 0x59460080af0052 0x16432380670dca 0x16fa07ccba500be 0x9c411383030572) (w 0xbb411f87d1150e 0x21fc269887c844f 0x2ec1658343067e 0x1b7c323802501de)) (q (w 0x9e4145828f055a 0x147a134c0b302ca 0x1bca136c6ed1016 0xc0c0f8826d0b8a) (w 0x1bd43778a3b04d2 0x2df44c882270dda 0x89e5d28c0101f2 0x9a6138805f1839))) (q (q (w 0x1441478a970739 0x52c1828827029e 0x594059822704d2 0x2df44c88ba50dd6) (w 0x2a520a5c0f91802 0x52c113ca1d1552 0x300407c8b7d1322 0x9a62f686f28297)) (q (w 0x28c54a426d96fa 0x9b4176823f0fa2 0x9b65be899104e2 0x392134ca8704d1) (w 0x291c52f805f02ae 0x1bac4b0880f0056 0x239454a41578166 0x2cc136826902ae))))) (q (q (q (q (w 0x26441138b7d1322 0x3e46008b7d0296 0xd2207cc165174a 0xc4c363414b9782) (w 0x89e12b817682af 0x2752134cb670e85 0x1db443d869102de 0x1eb2136c7150f2a)) (q (w 0x59c368428b958e 0x269c3d141678dde 0x9642b742b98f12 0xd5e0c0869485d3) (w 0x137453984ab166d 0x2c0c30145bf89b2 0x184e16b82d90e66 0xa02396c1f91821))) (q (q (w 0xf5c28e42818192 0x754280476d879e 0xd7c46f47d183be 0xd9441f8c609017) (w 0x237e1c48570901f 0x25a262c4c51609 0x5ec34c409792f6 0x2396270875a8d33)) (q (w 0x1f224c8c4e10e91 0xe3c1b24a3b83f6 0x1984286438f8902 0x2c1c0f582768903) (w 0x304428d8b2894bf 0x81254ac36f07f2 0x1f641ec4a978c5e 0x15244ab89369607)))) (q (q (q (w 0xd41b9864292af 0xdfc219842b150a 0x13841f383f90eda 0x10ae1d5867912aa) (w 0x100c1fb838109ad 0x10ce5d0852a8703 0x1bba0f6c1ed073d 0x5f21cfc69102de)) (q (w 0x43c24a417d880e 0x1f444174495885a 0x16442ca84f10862 0x7c428d830304f2) (w 0xc341a582a5048a 0x1bc228dc34f0692 0x1e6438c864393aa 0x146e0b4834f0a36))) (q (q (w 0x272a321c76f0c85 0x7c441783030862 0x2a1627088630fa2 0xd24186834b054a) (w 0x2c140ad86e2960b 0x146c3f882b30c86 0x3ec095813502d2 0xd4c54286428a37)) (q (w 0x7c4290852309de 0xd24152830d060e 0x209415980b70696 0x146c4f980710746) (w 0x172403980b70022 0x5a40ad867e8567 0x27cc07d812b026a 0x14dc47a85008a37)))))))))) (q (q (q (q (q (w 0xe8c431851d0482 0x95c34984e10a36 0x2dc159825110f6 0x2752159c5c900e6) (w 0x1bb40b7851b84ae 0x1dac3c887110d1e 0x1cc05b80710566 0x4ac0b486648567)) (q (w 0x1bba321c3bf13e6 0x200c37a8c2f0866 0x190c33f86b904ae 0x5a4421852b09ee) (w 0x27cc466812b07fe 0x1cc05b82b3077e 0x1403080710b92 0x9b613686ee82d3))) (q (q (w 0x13ac3c189670f31 0x146c37942b389e2 0x190e03888248867 0x1a3a3b5c073016d) (w 0x269c37647f1934e 0x1c437948f58dce 0x1dc434a871d0a36 0x5a42e486430566)) (q (w 0x5a603980b70b8e 0x5a2321c7f10d15 0x2b7c448416980c2 0x8f41f481508fe3) (w 0x27443b405380a6 0x159c46b409d8142 0x22b20a8c95109b6 0x14b211ec3d9138a)))) (q (q (q (w 0x8d454043e997a6 0x47408d866a846b 0x259e2e3866a9123 0x2dc20f6c1ed0bb1) (w 0x28342fd85890ce6 0x15f429c827b0a3e 0x2d742b649c5862a 0x147c50689c50b12)) (q (w 0xc542be844d04f6 0x9ee29c88d707aa 0xf5413d83871225 0x1f6c43f856d05b2) (w 0x235c18a857d089a 0x2d0c3d8427b8a72 0x1e9c12781b70b92 0x7c412880750efe))) (q (q (w 0x29a2489c83b0de6 0xb5c0d08605002e 0x1d3c3ce87710e3a 0xb2416781db011e) (w 0x1d43bf824f036e 0x1bca4e2c74f04a2 0x2a1641d869500c6 0x2a145bf89131389)) (q (w 0x20ec0ff81f10de6 0xbc417987a703ee 0x84411a49138ec2 0x271652884d8846b) (w 0x1922542c7a11885 0x21245d74b059426 0x284c0358648966f 0x2b745eb4b4380e2))))) (q (q (q (w 0x130c5464b5d877e 0xcbc2aa85f896cf 0x171c628874c96e3 0x2df63d886b30e6e) (w 0x137425284030c95 0x2dfe61b847909b2 0xb7e12a82df0695 0x1dbc38c825913a9)) (q (w 0x2e8661f87370f32 0x20c16a89311101 0x62405780f1010a 0x1f544b4875f0da6) (w 0x16c030864916fa 0x220661f815d0176 0x291c04189810299 0x3c60c480af01e2))) (q (q (w 0xc745f98bb50e65 0x1e643b78719061a 0x21dc41449698e6e 0xb5404280990136) (w 0x2e643af896915c2 0x1e2c07886d301fe 0x19245be879b1102 0x1dbc4ea805b00c2)) (w 0x2ec3cc87190e6e 0x30fc0ad80fb02ba 0x10b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1139547611097399374),(5,9335174030109896736975),(6,1026919682631073939),(7,657604719695413264),(9,1188999232510689289),(12,14026506272),(16,616566985314505793359047762065),(17,117112015798416),(19,65289410679054060817121415),(22,72845750544066088493457553),(23,9187568535829147361433),(32,8633923006042299809964),(33,8634067138824709456076),(35,44531004028663239178086170507574640650),(38,72845898136035275971076235),(41,507612242114560930430376452250),(42,9335174030109896728734),(60,113260302065808),(66,73147982012465697705050143),(75,72846451628441024945823924),(78,1058466322848080019),(81,103366643761299),(82,120960977551507),(86,613067066593211500511471382748047497704131291957579415570),(88,65288783476244755810246792),(91,1425454),(107,136355549470854),(109,1117012566637494406),(118,4462667441652123926058495919726737),(123,3948013092329243402269),(124,6899870500373311791134),(138,1338782645162543749576811622776838),(140,1825580289944514897476308764278790),(147,1022419930287661190),(159,1115162498626862554142646482961081441754259482),(160,6715331001493094449206),(161,76473450448206100000374941),(165,8855148803290573307934),(168,563012082002780192),(169,1085470876840091821),(171,927827290380279867),(179,1080950782457413665),(180,113812004331655),(181,32989040074777),(184,50582836731921),(186,6980124745),(187,32438814482449),(188,129207985717422),(190,48383813427217),(194,842260552030011537),(199,80273610948643),(204,8412526042313250930856),(205,94018043199622),(206,113811467395218),(207,124804368777350),(208,14905419600110310195234),(209,92918531571846),(210,95117554827398),(211,99515601338502),(218,194621209395299),(220,247607957310063221429873426450),(230,467997858884264306003884032134),(231,100066833784966),(235,113809252556830),(236,62129655382033),(240,101716571013289),(242,1049438780548047018),(243,9335137998015013953709),(244,76473450479740094089068732),(245,1139543212648169641),(246,75264635254997320633229446),(256,247605539200129040543652315146),(257,90068884541281916531621932),(258,10994736881380184383498),(260,1085496717980590253),(262,1085496717980688557),(267,76473450479738993033724076),(268,1053937981860438154),(269,63779392675890),(272,133056813555917),(275,32438747373585),(277,2150183024130998385228195511517224),(282,9298240006267967332527),(283,623988277582909994478114914452),(284,963137299869344482792659181591),(285,138554573168781),(286,76170997447705630625464474),(304,30239321489425),(307,4549765824629638857714698756716736927657951248),(308,8043618185727237677083),(310,1080950781652107311),(314,5387097863744825778223),(317,20771479611373917140677596261791432738),(320,32439284318227),(324,11289668611578937106450),(325,1117024653010133024),(330,1116995522596659334),(332,1089973376620331187),(333,1089971177462849682),(339,32438814507037),(344,139102986346675),(345,16242131045),(346,534854175943384603354314457224),(347,626472622208523650349258973356),(348,8855491117547875336242),(349,9335169527061367455956),(350,9335174030106943537182),(353,1378133375638200343),(367,25841274978329),(372,62129655382063),(373,1121522215793639576),(396,563013732276854829),(403,2515266397298923014271456770277404),(412,122407096840672632358789126),(427,16644177953),(440,9298212941231439978587),(443,63228026224662),(444,1139547061341741273),(448,6174662729),(453,1085497266461343889),(454,132506990485703),(455,8670996655769617293516),(456,1117025214578426056),(458,62125561430033),(459,132506990485680),(460,8892123369431062618246),(461,9335137988668561154249),(462,564567458592767445992035500180),(463,1080950781652107297),(464,819751900950118568),(473,12175256455500821782538),(474,262473514573408822846990909450),(475,12175328519691929477130),(481,63228026224710),(483,32988503212049),(485,111606604980250),(492,1058448728716075162),(495,72845344589573134576918664),(499,481935743771074586),(500,9298240006267967348906),(501,113811198722078),(523,1026937277300465809),(525,824246703410593939),(527,76473450479738995181224081),(533,284758551491075350497931575330),(535,247615513981987629636415406086),(537,614066015745069472360488501265),(538,9335142491718163513391),(539,76473524235186243397812378),(549,1058448728715944075),(554,8892375604000712237256),(555,14631444683),(557,5368971289),(558,32989040082969),(559,66496823744058005826723980),(572,15052993573043099418649),(573,62127574745120),(576,1837530227665338408),(580,6107160601),(586,517963989893210143),(591,990912328102002771),(610,1139544310683238557),(612,5111707026057354508643886771110033),(625,76473708738656327737770163),(626,1917155),(627,1859767),(637,30239925461017),(638,34155844162791870029905949),(645,1116995522328158240),(646,1621357445551554600),(649,8892357580805170086086),(650,1139540462124204220),(652,37782879880570133077647386),(653,30225580672271335360290833),(658,132506923425997),(660,9003105611887026856083),(664,129758143275051),(665,1062978719843696715),(673,277331515939561726010775109666),(674,307042076882487431396084695084),(675,13429788193594314162220),(678,76170997623352613364146330),(679,1090000317608321229),(680,1139539913509036205),(684,73148867591322213893497014),(685,284756435243629658348332335110),(686,1135037413930401964),(687,1819518574713471015),(689,1085496717980852429),(699,1085492868750647441),(702,563013732679901244),(705,8892393620597372199057),(707,62128581632032),(709,1089987120515678387),(716,1103515514066919578),(718,139102919286941),(726,1675403390463148084),(727,1675407238955171892),(728,990912328639144093),(733,9335156008563756302517),(734,9335169527061702738093),(735,8043708243432174190624),(736,121510666248348),(737,72846414545774203305271335),(744,62128581246993),(747,76473745654662473696542925),(753,2535583483430102762485912124850242),(756,117270416639048001633140768),(758,9335174029561348718773),(759,1094477526070542490),(765,15089945614031377539106),(766,14351864145614343323654),(767,9298145413631751454874),(768,14647012050793696149510),(769,14315123789751604543522),(770,14942159955973048975366),(771,15089733908562725388294),(772,15089887040847405711394),(773,2203913),(775,981884780364947479),(776,3350797),(777,960671695807917995167299452962),(778,3186967),(779,3186971),(780,10470162465),(782,3318043),(783,14499591230488700059682),(784,563012083009732650),(785,14794739135668052885538),(786,3187043),(787,3186987),(788,720663361889706131),(789,2515266406971510306941989988876316),(790,824246153520562329),(793,2271877479334687806636249575604240),(794,3186995),(797,14462504088657352523800),(799,68727262109756),(800,80273610948709),(801,8634058090387392053264),(802,14942313105852063088706),(803,711649014735487006),(804,1089951383434608754),(805,15052993570294320398402),(806,3187019),(808,8634062628076712550547),(809,655439),(811,1080944184179867760),(812,842260551895662620),(818,10402136095),(819,1058466873409265803),(821,136349240868998),(826,1053922586415644778),(827,2080587793),(828,58829979648079),(830,981870490338172944),(832,1026919683100868776),(833,9335169527061702992077),(844,85772107784216),(847,684627416971264024),(862,32439351377949),(863,1139547609620979900),(875,138553096110173),(877,68727060914193),(878,1139544862318485692),(891,1080947479627366479),(892,1139543761330069661),(894,450658537199416747288189943862),(896,837749804301860922),(898,927821796849270862),(900,981864992377716826),(902,11878760480),(903,7822338331537795268742),(905,100065759912082),(907,9298001285247925452954),(909,1053958323832209555),(911,120410483581133),(913,1135006073687965820),(915,50033282474013),(917,716155363745538102),(918,32439284391947),(919,123615100291544634567647238),(920,68725651185696),(921,14315123789751940145186),(922,122407096840658888262115334),(924,153825742750172195953045889649568328777762),(925,32439150051353),(947,539769060099315557196938428422),(949,13892640814),(950,58830449418317),(976,842261101920067731),(987,13429788191944845393964),(988,14905419600110645796898),(989,133054732320839),(990,1080966170586767418),(991,1117012566838853654),(992,1080950781651853342),(993,842260551895662682),(994,986391685037818015),(995,986403780672577695),(996,30239791374378),(997,62126165450784),(998,1080983767806247005),(999,1080949679992578107),(1000,6577135657),(1001,50031738748959),(1002,6107389983),(1003,58827831902255),(1004,1094477525801844870),(1005,68723436617776),(1006,102816485294234),(1007,8412701696994047139994),(1008,68723436617760),(1009,1139543212648366288),(1010,1139543212648317130),(1011,1139513522008596634),(1012,100067303481398),(1013,1134987379708313724),(1014,6862904954082770862138),(1015,1139531116141191322),(1016,963137300016918435932225609734),(1017,16980418780),(1018,819735405792378934),(1019,1139536064883155144),(1020,74955503988154381854113816),(1021,14315123807345938333762),(1022,73148682898672905106964619),(1023,9335137998013403193519),(1024,138550948626493),(1025,68722698223645),(1026,1089973374874959933),(1027,76473450488742895968469198),(1028,1053929181941620766),(1029,9187564045425471774925),(1030,1117025214578163880),(1031,75264524628591471295561904),(1032,129206173802669),(1033,1139540460647653546),(1034,30789479956497),(1035,132502963200105),(1036,986375740105891990),(1037,8634062630277010899082),(1038,846779546565034131),(1039,833263249520951440),(1040,119856431841313),(1041,981884780365078567),(1042,10604380193),(1043,102816753819802),(1044,8633918497494601515146),(1045,2028404386284037923462673126735878),(1046,2028404384168011861222355525255174),(1047,2170465435547780508135207559380998),(1048,932347388117860368),(1049,837712415536955408),(1050,58827831894054),(1051,455612715245090992391564951686),(1052,136351656902713),(1053,1117021362932006955),(1054,990912328639144095),(1055,1085492868750647503),(1056,53880767832111),(1057,1982691),(1058,129207784136843),(1059,8892393606303452627088),(1060,15772434571),(1061,1139543212648317098),(1062,9335043356444288893010),(1063,995399429887238251),(1064,1121528812594897041),(1065,1139544862318485724),(1066,2040035),(1067,9335079442422691348680),(1068,8634062628074900676755),(1069,990912328639144083),(1070,139104060407989),(1071,517946946456313882),(1072,819754099772031030),(1073,63229099851818),(1074,139102986403949),(1075,986391134678106271),(1076,130299309342794),(1077,9335137998015013806255),(1078,131955220938833),(1079,15637168198),(1080,3154460689),(1081,1094495670428213395),(1082,1139531114798727325),(1083,1058466323049865370),(1084,131953073455153),(1085,131951059410991),(1086,563012083009683516),(1087,563012083009585200),(1089,76171219020335034714685615),(1090,139104060407869),(1091,139104060383445),(1092,62128312811537),(1093,1139539913039519898),(1094,626472924403067048164169752721),(1095,120410617782426),(1096,1116980129299652742),(1097,68725584314442),(1098,2028466290842674116885172300431366),(1099,139104597278893),(1100,68723235094557),(1101,100065759117345),(1102,986391685037965471),(1103,486447590205251631),(1104,7583948874),(1105,563012083009732682),(1106,134702725243050),(1107,265729972281516054),(1108,1139539913509298381),(1109,7584186441),(1110,1058449279075868826),(1111,62129655578703),(1112,9298240006262598221958),(1113,14831779872),(1114,68725382578205),(1115,1139544862318362829),(1116,8634058130525808877772),(1117,13623754831),(1118,68725584363552),(1119,120411087610010),(1120,4698071065),(1121,87421510402081),(1122,48383209693215),(1123,8670987648019868237962),(1124,563009333223710749),(1125,517946396431818774),(1126,114363102478471),(1127,563013181917028405),(1128,647242),(1129,1094478076094660755),(1130,114363102478536),(1131,68726725247035),(1132,5906251855),(1133,30238717501466),(1134,108807456277373239918223400),(1135,508955691529609264),(1136,1080977170736316504),(1137,414381198463688735),(1138,1053944575104409658),(1139,1049453076279804103),(1140,986403780672577675),(1141,30790016974879),(1142,1139544312226996437),(1143,8707921672962785788108),(1144,68725584298016),(1145,14831714336),(1146,8634058098083973447710),(1147,13623746630),(1148,76473745654661373580927152),(1149,30239791251481),(1150,71032804604059206840443037),(1151,9298244509318241714380),(1152,14026473504),(1153,9335151511563212128460),(1154,1139513522008613021),(1155,15089733908563665084426),(1156,15089999657227509891106),(1157,128654538801323),(1158,1094478076094791814),(1159,11878727712),(1160,3691249695),(1161,9150639005130209607707),(1162,12175256455500821782571),(1163,1139547059999432732),(1164,5369356295),(1165,1117007068609249389),(1166,35365286459720864111280180),(1167,486447589735653418),(1168,4612203982967640916019),(1169,9298276025717794930720),(1170,12683968544),(1171,1139544860908806301),(1172,1393932703142758196232656484804509070822596642),(1173,1094495119531794579),(1174,5503377433),(1175,792729753094414482),(1176,12684034080),(1177,9298244509318241714379),(1178,277330306792417224490123542568),(1179,76473450479738995181469900),(1180,277331515939597768003812868140),(1181,70730204155713530599227418),(1182,4381495706021261461097490666356870),(1183,1139543211641249949),(1184,623997044324487280414646984908),(1185,563012083009781840),(1186,626472924366164552817562976456),(1187,1089992070801293514),(1188,120960976511003),(1189,76473745632148873740386504),(1190,139102986313901),(1191,85215842402335),(1192,68723436552224),(1193,1139543212648267957),(1194,481935743771099215),(1195,76473450479738995382894798),(1196,6174736413),(1197,3394610785512663408711),(1198,1139543210836074669),(1199,63228026224719),(1200,1139536064882999453),(1201,307042983687456028022492430370),(1202,16644776141),(1203,100615112966278),(1205,130306826453197),(1206,51132592922694),(1207,130305953980587),(1208,990912328638914717),(1209,1837523629521862722),(1210,68724845707293),(1211,925775),(1212,13282160191211301363784),(1213,1085496717980950733),(1214,58830449516621),(1215,13318999609771288756258),(1216,1026942225773822109),(1217,1121521666105114777),(1218,76473192009122789901680778),(1219,1139531114798792861),(1220,111608148615210),(1221,1089975025887764626),(1222,133055605334155),(1223,8929066404872709161106),(1224,1053942376081154102),(1225,7718191139),(1226,9335079442422691332250),(1227,623997044324487271618285527244),(1228,1085481323207401670),(1229,8412701700842472407194),(1230,8929278090550621724846),(1231,5906227222),(1232,73148646149313139567640714),(1233,73148646153823889913397452),(1234,1139540462861156384),(1235,63229099991090),(1236,1139547609687875765),(1237,8929070911221921120426),(1238,1103514961828012178),(1239,12212194965348715659298),(1240,62126433763345),(1241,124806650757288),(1242,481939041164943371),(1243,119310971953354),(1244,9335137998015148269772),(1245,72542264354729364227014685),(1246,1089992070801252557),(1247,1139547061341249709),(1248,8670987639222433071242),(1249,8855279415932480438384),(1250,1089954680358535200),(1251,13724936100422196297810),(1252,1103511116020621519),(1253,98414009008210),(1254,1121499673859096746),(1255,98416425255046),(1256,111606604980306),(1257,8043618171432042995739),(1258,30225580676782081947467807),(1259,8929066404873044705419),(1260,1135026963468754974),(1261,1058470171944542378),(1262,247607957051772773401360482314),(1263,517946396499173414),(1264,8855364996969582411823),(1265,29922832695026112912244742),(1266,63228026150934),(1267,76171182131347188388020378),(1268,8892357583554284716208),(1269,562982392168710161),(1270,1139531115805270173),(1271,76170960693846110863327258),(1272,11476009007),(1273,1089991519904153746),(1274,63229167231018),(1275,1053963823470960778),(1276,1053962167290454106),(1277,14564253830),(1278,8633778851817332293660),(1279,1121528814205796553),(1280,9298212975317508284491),(1281,62128313196576),(1282,927841589400371282),(1283,8855274911783164182555),(1284,824246153520504977),(1285,131955220676682),(1286,68723436568618),(1287,1089970077414260850),(1288,837768498281513018),(1289,986376289995923603),(1290,63228093358106),(1291,1058449279075737739),(1292,13060808272822697058311),(1293,16107626608),(1294,810742502202261534),(1295,9335169527061367193780),(1296,9298244509318241452204),(1297,986399381686542483),(1298,8929070911222122463402),(1299,9335142475223409205418),(1300,981886983817895994),(1301,1139543212648366256),(1302,96217938935824),(1303,986391685037899935),(1304,8855256858896579870752),(1305,1139547611231781052),(1306,123315045737118949758746656),(1307,71032730812578761746538634),(1308,1058470170803527855),(1309,481917599413043247),(1310,788223952833093770),(1311,3691380761),(1312,73450582456313818746601626),(1313,5903674260600472551478),(1314,63229099819046),(1315,65289410557456870878118033),(1316,1139547610761617589),(1317,16644243545),(1318,131951999451169),(1319,113259898937422),(1320,133051108442201),(1321,96768768655499),(1322,12282216478),(1323,9298280541963685331113),(1324,6899911046515867771027),(1325,9335043396576731594800),(1326,1080977172481056822),(1327,76473450479729096623751312),(1328,3959816221),(1329,32988570312721),(1330,8389328925),(1331,76473487166040116714340466),(1332,5302173713),(1333,647185),(1334,120410617364573),(1335,63229100097574),(1336,1135020365459718218),(1337,927827294809628700),(1338,1139547061341257901),(1339,57179906695215),(1340,16175112368),(1341,72846414644858892733243558),(1342,824246703410593945),(1343,100066162573335),(1344,9298240006267967209642),(1345,136351522848936),(1346,73146911889631994264559730),(1347,1058449279075877039),(1348,76472970648196653763477643),(1349,123615100178952994481725446),(1350,990912328102273181),(1351,70730204155700334916419614),(1352,1058466323049701515),(1353,16644685937),(1354,58829174136879),(1355,14905446625006609326090),(1356,120410617364555),(1357,120406858768467),(1358,8080516174183870578843),(1359,113260301443102),(1360,1058466322915647688),(1361,517946396499173398),(1362,1139513522210095258),(1363,986391133402144811),(1364,846779546028318867),(1365,1026919682631098536),(1366,8043600158138682769478),(1367,927841584031326247),(1368,1135026963065995296),(1369,8633913996085943459883),(1370,8043483057952845250653),(1371,981871590654828571),(1372,100065758928919),(1373,810742502202146832),(1374,3691380783),(1375,136351656042535),(1376,1085481323140030609),(1377,30790016876575),(1378,136349911097375),(1379,62126433886240),(1380,100066162573343),(1381,133053122068594),(1382,14942425704639981224002),(1383,9335110967618539217053),(1384,846779545021571229),(1385,94015492808778),(1386,15053106169082238533698),(1387,1058470171944280203),(1388,720663362091032723),(1389,1058466873409659027),(1390,1058466322915647623),(1391,117570471193471488694116358),(1392,4026990623),(1393,1085496717511073962),(1394,563012081935450129),(1395,117570471175457090184601610),(1396,1085468127255666827),(1397,8855419042361449373723),(1398,2292159898610926742703633380810786),(1399,76473450448211049077776560),(1400,13724936100422196035634),(1401,9187577559522083152025),(1402,50033148035101),(1403,563012079788089376),(1404,13282160193958939582504),(1405,1621357445081530406),(1406,16616688732437931716369072554770653190),(1407,481918149437308975),(1408,517946396431958042),(1409,73450914353572713774268550),(1410,599229173606422214048201359474),(1411,1139543212648169648),(1412,1080983771161509969),(1413,63229099917362),(1414,8633913992795529773222),(1415,579424854020289055635369484460),(1416,13429788193594314154028),(1417,113259361976353),(1418,1837530227195314214),(1419,277328795561211597126407340066),(1420,138555109883997),(1421,76473745654670720771915854),(1422,262473514573408822846990909467),(1423,1117005966949974048),(1424,45085278789663),(1425,75264229273503114548084790),(1426,2028461338175342891709000185036817),(1427,1135020366264647741),(1428,53881371811887),(1429,117269494108169190139822114),(1430,138555109376093),(1431,9298276019117369720864),(1432,48933636792343),(1433,128652524994593),(1434,626472622208528154501192302766),(1435,8670987648569691291822),(1436,1121528812259319953),(1437,2080555025),(1438,1139514620849135674),(1439,1085468127255675049),(1440,76473450479738993235148974),(1441,73148092692922444320809074),(1442,517972786321743919),(1443,2028471244113508813980457727442973),(1444,136349105922095),(1445,1116971876451999776),(1446,1062978719373934731),(1447,1135026962529230864),(1448,995410430440046736),(1449,1135039057962598461),(1450,562999986502238225),(1451,15052993575241854238749),(1452,414381197456834591),(1453,274752016084230171),(1454,599234011523580207628888916082),(1455,50032946708506),(1456,309515236398254127625273671714),(1457,15369371760),(1458,9297978718315480530976),(1459,1139531115805499549),(1460,12685090848),(1461,65288783476248604570755222),(1462,626468388938715869480406302854),(1463,9335137990317962666160),(1464,1139543211641364653),(1465,63228025741338),(1466,119857371365409),(1467,842260551895662625),(1468,68727195000906),(1469,6577315878),(1470,133052585148530),(1471,123314123359377918959812633),(1472,16644685968),(1473,1080962878159519856),(1474,113260167282721),(1475,517967839324758071),(1476,594245071879327059109264850984),(1477,986403780672307293),(1478,986403777450582091),(1479,6778798118),(1480,481935193410887691),(1481,1026919682966642856),(1482,8117414156033902870561),(1483,517972787999465519),(1484,32437740757021),(1485,1117021362930966571),(1486,8855491099955487432747),(1487,9298140900133566382112),(1488,1089966774986612767),(1489,1121528812326477993),(1490,10604445729),(1491,1135039057962598493),(1492,1089984369185931345),(1493,626470506330030860124707995828),(1494,128653464518689),(1495,71032730817082911062605962),(1496,1117024662808363040),(1497,73148646000643767215185958),(1499,8670987639219748421766),(1500,9298086840444423700512),(1501,131951596798041),(1502,986388934446801043),(1503,5302206481),(1504,1080950781651591198),(1505,824252750724522122),(1506,114904267309126),(1507,130304208887976),(1508,128653061865505),(1509,4746623636263637249966093648650267),(1510,10201727009),(1511,66499000594968339159081058),(1512,7583948817),(1514,842273747645841542),(1516,1062978718233141423),(1517,270248416590946333),(1518,136354072338461),(1519,842260002139848737),(1520,50582836740113),(1521,62125561430054),(1522,96217938935841),(1523,102264782405665),(1524,8892357563211104788655),(1525,842260551761551505),(1526,6899906530270782922905),(1527,8412701699742826209419),(1528,1139513520800653469),(1529,6936818045460759527558),(1530,1080943079433035808),(1531,986399379404029984),(1532,55616380669045303061651592),(1533,8855162322341497536536),(1534,56825306493165181198278796),(1535,517972787127246890),(1536,10604478497),(1537,113260301500449),(1538,1139531116342124698),(1539,76471457997153916479946886),(1540,10470228001),(1541,711649014735487009),(1542,15369224225),(1543,788221203583565856),(1544,3691372586),(1545,616566986015657720641381187614),(1546,1139543212648112304),(1547,1080977170870444062),(1548,119857237147681),(1549,819734300173066256),(1551,73450877460084016599351430),(1552,842269349062525062),(1553,1080963973643624487),(1554,1080963973643624490),(1555,16644292641),(1556,100066161770529),(1557,9335169526511544369340),(1558,247607957310063221429000994847),(1559,76473450479740094760231119),(1560,1058470170803470504),(1561,510086308804411275136021430406),(1562,1089990964980629597),(1563,50033081294880),(1564,63228026109978),(1565,170157800433204927761539201724387908796422),(1566,599211341913680401271933157490),(1567,16241279009),(1568,8928940288138948984946),(1570,8929160991461878939726),(1571,481917599077490714),(1572,1139543208419901470),(1573,136355146260579),(1574,132503030800430),(1575,30239120105494),(1577,8634062628076712738963),(1578,9187505471138766872729),(1579,136905037275306),(1580,8855274888140710928435),(1581,14315231909132372639788),(1582,136351656902679),(1583,9335174030109359808685),(1585,1121530463204606041),(1586,8929021365028077322352),(1587,131955220676679),(1588,596756014607177867081553330315),(1589,8929278093848820170802),(1590,986372986695319574),(1591,8634058074994229592114),(1592,8929278093842780676146),(1593,626472924366164552817563050184),(1594,981897974504947734),(1595,1080959577744703520),(1596,9298239962829606486048),(1597,9298140884735168348190),(1598,1062978719843836079),(1599,16107626630),(1600,1139543761330233549),(1601,8080525187430506422427),(1603,716157013416132753),(1604,8855491099951259574315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ecc3f7843513d1 0x1e6c25588b50f16 0x30fc23884d90e6e 0x2b8416a8bf881e3) (w 0x53c0a6830d0106 0x3c43698189015e 0x21423884d90946 0x192412880bb01f6)) (q (w 0x16c4ea815d02b6 0x1e643b7871900c2 0x1eac61f8b7d0e6e 0x260c3d840619742) (w 0x2754128879b01da 0x3ec3cc87190ede 0xffc5be873702b6 0x30fc26c84a309ba))) (q (q (w 0x3cc5b4814e8107 0x13c0168a0e810b 0xf7c0458365003e 0x7e0c4879b004a) (w 0xd94507855707d9 0x22c01f802b0052 0x2cc00f86490096 0x20c04280af016a)) (q (w 0x137426c83ff0946 0x2ec5d087ab0f36 0x1dbc4ea825102ba 0x56c07d87990e32) (w 0x2df40c48c3f0e6e 0x14c0a3804c804b 0xac0148365141e 0x12c045803d007e)))) (q (q (q (w 0x2cc2bb801f0c92 0x6243cd80af016a 0x1324220864a803f 0x1ecc18684011212) (w 0x25841a384db0702 0x21416a84a31302 0x11c400f8a4701e6 0x2df43cd8189004a)) (q (w 0x57405d8ba10f56 0x1dbc4ea825504a2 0x56c07d87990e32 0x30fc39b80610efa) (w 0x2ac18e8046803f 0x192c5ab87b90c1a 0x100454586050bfa 0xfe41fa837f002e))) (q (q (w 0x9607f808f04a6 0xc942f384490159 0x30544ce40298e62 0x100401487b30fee) (w 0x114426c84db0702 0xe8c24e84a10946 0x2e643c5875f004a 0x23c00f86d30206)) (q (w 0x56c128825501f6 0x1843be815d13aa 0x1e6c3cc876f0e32 0x2df461f80e70e6e) (w 0x7e5d087ab00fa 0x146a012c8bb0941 0x30fc3cc876f0e32 0x7e39b801f0d26))))) (q (q (q (q (w 0x2c1c52f82330bf1 0x25742de40298a92 0x30fc1a4402d94be 0x152447985f8808f) (w 0xba2025c3ff187e 0x1eac26d84a310ca 0xffc61f87370096 0xe240ef87388097)) (q (w 0x2eca026c57105d2 0xb640ea874d17da 0x7c37881830e6e 0x704170404f96fa) (w 0x188c176863d1766 0x39c3cc8719064e 0x13c152873716fa 0x2b443af404f8da6))) (q (q (w 0x1b4c0c1804f0622 0x12c40a84db0956 0x1cdc12b8047061a 0x7c3788b7d187e) (w 0x30f2025c7b307fe 0x61c02b804f9882 0x7c3788b7d00ba 0x14c57a86d280a7)) (q (w 0xffc61f804b0d26 0x17402b8b048097 0x7c3788b7d030e 0x284c21f802480c3) (w 0x1d7c0bb86d280fb 0x8c03e81350242 0x1bc45be8b430efa 0x1a4c12b83ff003e)))) (q (q (q (w 0x1cdc025878b00c2 0x11c553824480fb 0x1a4c12b82270ebe 0x1cdc025878b00c2) (w 0x1bc403e81830da6 0x2b42023cb7d003e 0xc943af86d30306 0x1bc45be830d062a)) (q (w 0xf1c349404b803e 0x30fc39b805300fb 0x20c4ba86d28107 0x21602383ff187e) (w 0x60c26d87c51869 0xc54192875f0da6 0xffc0238085061a 0x7c3788c3f16fa))) (q (q (w 0x30fc0258348808f 0x20e0258082810b 0x1cdc03ec06100f9 0xd1a055c04b187e) (w 0x12dc45a8975027e 0x2a143af8105015b 0x21412b8693030e 0x20c36980ab0f16)) (q (w 0x1e643b787190096 0x1bc45be8c3f0e6e 0x3dc3af404b803e 0x61c0298a850da6) (w 0x95c58386930f4a 0x7c3788b7d04a2 0x1e2c02587b3008e 0x1cdc61f8ac70f56)))))) (q (q (q (q (q (w 0xb2041cc3f0692 0xa43f187f70a1e 0x1cdc03e8082810b 0x194c3be407d987e) (w 0x1ec435f8947077e 0x2143d58413061a 0x1f43cd80470f66 0x128c03086930096)) (q (w 0x2143d5841309b6 0x12c3cd80470f66 0x20e0308693187e 0xc3402588650f65) (w 0x132042c4a300fa 0x11ec2e88889088e 0x13640a82570826 0x2ae0ef83891269))) (q (q (w 0x154c00586bf1345 0x128c23887b10bf2 0xc3402384db09ba 0x2054152804d0f56) (w 0x1a4c04187a500fa 0x1e6439b8c3f00c2 0x12c3d987190ede 0x1364f883068017)) (q (w 0x2d0c0c18805026a 0x1a4c12b800b1752 0x1bc45be873700c2 0x2e03e830d003e) (w 0x1cdc03e830d0099 0x233425583ca809b 0x4b408f86490da6 0x1bc402680fb0076)))) (q (q (q (w 0x2c3c58047003e 0x1343eb875e809b 0x2012026c7370f4a 0x2df40c38053150a) (w 0x7e03e801f0de2 0x1e2c3be8ba90cf1 0x132005c00b003e 0x1cdc00f869304ae)) (q (w 0xb2005c7a50016 0x1363f186dd0b9a 0x104c26d808505d1 0x1a4c005804d0f56) (w 0x1ecc03e830d003e 0x1cdc61f80470096 0x136c2518a5a8017 0xc3400fc2650826))) (q (q (w 0x18c3d58693187e 0x171c56540478016 0x13a023c0470f62 0x2c0c1806f00d2) (w 0x13603a800a8097 0x1df40be80630d25 0x31043598a51009a 0x1a4005404d8016)) (q (w 0x30fc0ae404d809a 0x13602686f10176 0xd22027c0bb02b9 0x10144ba40538bc2) (w 0x1f61958a6680c3 0x7a2041caef10a5 0x14542bf4085982a 0x121c1f940b5872e))))) (q (q (q (q (w 0x3de063815e81e3 0x280c0a3c4051661 0x7560bd8af4829b 0x2a113c04b14a1) (w 0x122c45042e180ce 0x1bc4170877d02b6 0x12ac36984dd044e 0x1bc2170cc3f09b6)) (q (w 0x137461f87d3044e 0x30fc26d84ab0da6 0x1d7c198801e844f 0x1b4c25487b3044e) (w 0x1a4c61f84db0956 0x1d4565401f85c2 0x1ec4113c5c70016 0x251c1ad8c7285c3))) (q (q (w 0xb843be88a10746 0x136c251879b0f62 0x7c3c58561187e 0xe06154834685c3) (w 0x2b542fd89090afa 0x1dbc26d84dd0712 0x1ecc43f894303ba 0x1e6461f87a505c2)) (q (w 0xc5c3af42e18e32 0xc341128a870342 0x1c640ee85650bca 0x15ba18bc00b0f32) (w 0x14e3d98c3f00a6 0xc5c2ef83811239 0xb8426e844700a6 0x136c3b78acd0966)))) (q (q (q (w 0x14e3d98799187e 0x210c1088a9d13cd 0xd1c14f82030ebe 0x2c28b8c3f047e) (w 0x15c42f082290bf6 0x2b5431780530ad6 0x1e643b78719159a 0x1e2c2b08c3f09b6)) (q (w 0x11d43d982e1003e 0x2d72029cc3f09ba 0x22842db877d082e 0x25cc28383d10bb2) (w 0x151434986090ad6 0x98c13282d505ae 0x1c641a4834704be 0x11c43cd87990ede))) (q (q (w 0x2b5c2ed85170946 0x2c2e3874d1086 0x136c22384750f62 0x14c0238c3f09ba) (w 0x158400f878b05c2 0x1ec43298006803f 0x1eac61f84dd08e2 0x12c565401f803e)) (q (w 0x13742e38a51008f 0x7c3d989750da6 0x283a00fc7b1187e 0x14dc2dc856f18ca) (w 0x1ecc2fc894d0bee 0x11d43a682d916c2 0x1e643b787190b8e 0xc3412884a30016))))))) (q (q (q (q (q (q (w 0x9443d883490696 0x30fc26e84db003e 0x1e944218234803f 0x1eac23d85e30a72) (w 0x1d7c00587990ede 0xe1461f87b312a2 0x1a4a029c01f099e 0x3cc4b98189081a)) (q (w 0x283c16c80b31212 0x27142e381530e9a 0x1dbc38c80531746 0xc341ff800b0f32) (w 0xc94369834b05aa 0x25443af804d0692 0x133c2388c3f0f66 0x1e92026c7b1003e))) (q (q (w 0xe8c456830715a6 0x128c2f08a8d0256 0x13445e84d90f16 0xc944a886d30ebe) (w 0xd24186800b0f66 0x19c349404d987e 0x14e20284130efa 0x26a45078ba30f56)) (q (w 0x2732079c3ff0016 0x26a407985f90462 0x1341a4830d0f62 0x7c61f84d90946) (w 0x12c61686f081e7 0x171c3a68a3f0d66 0x1d7c3cc876f0e32 0x30fc1a480f3100a)))) (q (q (q (w 0x171c3d8404b8f62 0x28fc02386b281e7 0x1c3d540478e9a 0x18244b984010816) (w 0x1ec402386d30642 0x1dbc38c874d05b2 0xd24152801f0f32 0x12c2388c3f0696)) (q (w 0x2a023c0f3009a 0xfc4622404b80a6 0x1361d183ff06ce 0x2b2c47c80631751) (w 0x6dc53d807d0d7e 0x7c4290804d0a06 0x154c3d283a106ca 0x2c1c2c0850f0a6e))) (q (q (w 0x2c3cd8ba30afe 0x9442e3801f07fe 0x12e02587aa809b 0x1eaa026c01f009a) (w 0x13428385690b02 0x94400f83ff0f62 0x89c3dd404d808e 0x894318826680a7)) (q (w 0x544f185fd0c0e 0x2340ad815d006e 0x18c14e86490de2 0x294c1fc8bc700be) (w 0x13fc0db81d3049e 0x2ea420380530a06 0x160428382270efa 0x1dbc38c8ba30afe))))) (q (q (q (q (w 0xffc61f823f0f32 0x1ecc0238251003e 0x12c3d8800b009a 0x214583400b803e) (w 0x7e2ba81e4802b 0x7c424e884f060d 0x14e4451851f0746 0x12e33889c6808f)) (q (w 0x13608e811b0335 0x134424789191129 0x14e23a84d508e6 0x1f625284a70ff5) (w 0x135a042c4d50ca5 0x286421740f181e2 0x1fec31283f90756 0x10b407884030802))) (q (q (w 0x2e92078c36f084e 0x1a82079cbcd00c6 0x1a9c34e80f301e2 0xbe2079c0850d5a) (w 0x7e408981b90682 0x234029846a82a7 0x58c05d805d0d3e 0x80e0b286ad0d3a)) (q (w 0xda42fe807d12b5 0x14c2358469002e 0x80c5d2405382a6 0x1a7a0a9cba500ae) (w 0x54c08e811b00ba 0x2f3434c80f3174a 0x14c088849081e7 0x54e2e2800a80a7)))) (q (q (q (w 0x2e9407980650d51 0x1945d240f3979a 0x90417a4203979a 0x1aa2113c28313be) (w 0x2ec354899f010a 0x4840b281630406 0x3cc3558699174a 0x80e43b807a81e7)) (q (w 0x8c635880c30e95 0x2a133c58d02a5 0x2b14285429f8b2e 0xb86091812d0de6) (w 0x19ac0b488db0e9d 0x1bca18bc0fb0076 0xe0603a836982ba 0x28a1e3c279059d))) (q (q (w 0x93c0b78251124a 0x1bcc03680730cd6 0xf2e033869500ea 0xc2c13c80cf059d) (w 0xb840db80750de6 0x1d3c03680730cd6 0xe021e5c3cb038e 0xcb43798ac5019e)) (q (w 0xa4c541874f00ea 0xb84051830b0fba 0x1cc0d242e18796 0xf2c3ee8a8300da) (w 0x2b1418b438185c2 0xf2c1198a830652 0xc0a18bc2e1125e 0xb841c08317033a)))))) (q (q (q (q (q (w 0x1a520cec2e107d6 0x16412882e194c6 0x1bcc183830d049e 0x974595431780d2) (w 0x1dc45738349068e 0x744019871d0f3a 0xc340b7815d02de 0x1d3c03486f3060e)) (q (w 0xc0e780590d2a 0x1e3218bc3170bde 0x93a1c0c7a70cf2 0x244437943cb84a2) (w 0xfae2f783df8e9e 0xfac0b7805f0d29 0xc5c3ec806f0de6 0x17c17043178616))) (q (q (w 0x72c1e5806f0de6 0x1418b830d1316 0x177421542e1860e 0x164438e879d0ee2) (w 0x13841d5851d04f2 0x17cc251842a8797 0x147429b83cb0f6a 0x1c743ce87710756)) (q (w 0x13842c885a70efe 0x9e40ce83170016 0xf2c40d878c8797 0xb8433580a70f4e) (w 0xe8c46842e1833a 0x1dfc1708a390797 0xb8618b8843033a 0x1e3442489a70f4d)))) (q (q (q (w 0xc5c00582791086 0x5ec60743eb85c2 0x21d454486d5038e 0x71e183830d0f3e) (w 0xfb643e8b8d1145 0x5c04981dd1059 0x2914537821d0692 0x664379816f02ba)) (q (w 0x2ba40348695036e 0x1eb402c8c6917d2 0x71c3da85ab07da 0x13842ca8591084a) (w 0xc341f58ad70f4e 0xcc3ee830713ae 0x1e743b8827905c2 0x210c005879f0e3a))) (q (q (w 0xce108830b062e 0xcc07d86770de5 0x1bc14a41998d2a 0x48c562815a838f) (w 0x3ec0cc805f0cd6 0xcc0e386f30076 0xd1c186881c8067 0x296406f82d51186)) (q (w 0x1a4037866b038e 0xffc204891a8333 0x1e9c3c68381123e 0x206c21d85ca85c3) (w 0x71c0f8824b05c2 0x19ac01980750efe 0x18c34a806900de 0x29c43341998332))))) (q (q (q (q (w 0x101c1c042e19036 0x71c0cc82e1062f 0x19ac01980750efe 0x18c34a806900de) (w 0xb54169874e8333 0x93461383471222 0x29c182830b061a 0x2409b881b0ca2)) (q (w 0x71e01981990de6 0xb8602f80590cd5 0x5be34a816f0de5 0x128c5df894902b5) (w 0x1a543bf86f302e2 0x6640e382e102de 0xcc18b877e82df 0x66461341c782de))) (q (q (w 0x255422184d8862f 0x4342fe807d0ff6 0x10041fc815b002e 0x1dc41c0815d0806) (w 0x664379871d0f3a 0x1e9c0b7878d0756 0xb84046877f0066 0xce18b81c70d2a)) (q (w 0xb4c17282e31555 0x3043a786b50526 0x1bcc05d879f019e 0x67412682070332) (w 0xcc03680730cd6 0xcc03386951676 0x1242019c1990de6 0x3ca0b7c2f71242)))) (q (q (q (w 0x60400741998186 0x71e1148542801f 0x8aa07bc10901ed 0xb860ed828305ae) (w 0x2a171c5c90015 0x16d400542918522 0xc5e2d2800a85cb 0x2a1c0c7d90015)) (q (w 0x167c00543eb8b46 0xfc62d0800a87db 0x2a14dc5850535 0x161421e44098b66) (w 0x105e2c2843e8817 0x172a213c43b0015 0x166c005442b8b0a 0xa662c28298885f))) (q (q (w 0x210a14bc2970015 0x161415d44358b0a 0x10ee476800a8577 0x251a21ec5851345) (w 0x24ac005443f8b0a 0x110e439800a8883 0x275a21bc4370015 0x234c00544698b0a)) (q (w 0x12462c285bc890f 0x287a253ca330015 0x16142a744c98b0a 0x142e2c2898c89af) (w 0x2cd228ac5850df1 0x161411045218b0a 0x153e2c286828443 0x26822abcc1f0015)))))))) (q (q (q (q (q (q (q (w 0x161451245658b0a 0x15d62c289aa8ad7 0x2a2bec5851359 0x2434005458d8b32) (w 0x16662c287fc8b2f 0xba2cdc5851379 0x16142ac402f8b0a 0x167e2c28c6a8ab3)) (q (w 0x263a2d0c5851901 0x290400545a38b0a 0x16ce2c28a268b4b 0x2a2dac58513e5) (w 0x131400545298a52 0xb62c2802c898b 0xaca2dec58518e1 0x2c0c00542b38b0a))) (q (q (w 0x162e2c2858a8017 0x1f2215bc585056d 0xe2432281a10446 0x1c74174857107b6) (w 0x88e12c879d0ee2 0x1b52174c7cf0eb9 0x12b41f3438997ba 0x28045df869687b7)) (q (w 0x146417c45858f02 0xc6e08284ad0636 0x17e42fb85530b75 0x29143ad44ad8366) (w 0x1bbc3e0856e8a33 0x2bfc15585928aa7 0x103c57645bb84fe 0x172651484d88b8b)))) (q (q (q (w 0x1d2a2e5ca030e81 0x29922e6c6b11196 0x148a2f7c6c108e2 0x264428e45fb83e2) (w 0x2644434460d8746 0x10fc1b283a313fe 0x18be3a4859b0e8e 0x221c42b85370c19)) (q (w 0x1d24317835b089e 0x18363a3859b071e 0x1d043a2899112f1 0x175e2eb89b88c5f) (w 0x100c322865f0c5d 0x1cfc3a2860d0e82 0x1d3c2eb84b1096a 0x11c426e83ff0e96))) (q (q (w 0x128c36084ab0e86 0x159c4d245d78e8e 0x26441d1851d0a6e 0x1d1c4a2835b087e) (w 0x1d3c3a4859b0ac2 0x280c3a0859b071e 0x11c43a384dd0bae 0x1b0425587430946)) (q (w 0x10fa2ebc6c102f6 0xef61af83bd097e 0x175c23889590d81 0x12fc2f78750897f) (w 0x5b455c8c6c897f 0x12fc09584710d46 0x105c1f1845e82db 0x11f444784c10fbe))))) (q (q (q (q (w 0x5b43a7898308fe 0x5b625f87470256 0x17f41f1c10d02b5 0x137426c837f00fa) (w 0x5cc1bb80c7019a 0x1cfc37d8745155a 0x105e3a186df08e2 0x117e3a184890d45)) (q (w 0x5b636f816d082d 0x50423ec0571485 0x6043428c2900ba 0x59444d817b0d82) (w 0x17be1868b4a8baf 0x1cf42eb87e10ea1 0x1c943f486de8c1b 0x18c648982f48c5f))) (q (q (w 0xa9c3b08a2f0865 0x1e7438e86d50d2a 0x8cc30c80b70ee2 0x944139826b1726) (w 0x130c0d881a9035e 0x6c43fb8555072e 0x17e41198a74872f 0xe5e0a98555072e)) (q (w 0x10ce26d83ff13fd 0x9441358abd016d 0x128c21987f68c7b 0x160a219c5550362) (w 0x186421944218842 0x6c43fb850f0842 0x1642219c4c30aaa 0x239453783470582)))) (q (q (q (w 0x3ec24f45838eb6 0x1926141885f0b26 0xf7432486190b05 0x169c49f895d10a2) (w 0x212c287894b0a0e 0x17e4186822f086a 0x16dc1cb8b710aaa 0x15ec21988970362)) (q (w 0x155421985f90466 0xa0c41d82f487bb 0x10d44df85210ec2 0xf74248832f061a) (w 0xcd42484397872e 0x6bc19784c887bb 0xd5c1398a748867 0x16de0bd86c28b07))) (q (q (w 0x1b14029808501e1 0x30640bd86bb0d96 0x2d0457f8bca80a7 0x54c21a828310be) (w 0x186403180b70b6e 0xcbc19a830d072e 0x21619a8c010b06 0x3c63d0805d0349)) (q (w 0x17e45c284a300a5 0x15c05b80f10b6e 0x3024600816500c6 0x21430c82730716) (w 0x1082029c555072e 0x258449f40f18a1e 0x3c62aa81b101e2 0xa0c2fa85a70435)))))) (q (q (q (q (q (w 0x155425381810d0e 0x20840b2882517e2 0xe5c029808501e2 0x317c4b040538b06) (w 0x23ca042c93f0362 0x24fc029808507fe 0x29da078c3dd010b 0x10843bf81a58a0e)) (q (w 0xc9a10dc2730716 0x95c13082d71476 0x86c5a58695102a 0x1e7438e87a70286) (w 0x6c42ed89bf016e 0x21409d8053043a 0xcd42aa80f1098a 0x15e428385008287))) (q (q (w 0x2afc5f0877f107e 0x2dc42584df0d2a 0x54139826b1726 0x6a40d782bf0286) (w 0x131404280530362 0xcd407885f90946 0x277c37040858aaa 0xe2426d40f19586)) (q (w 0x198446e8af08287 0xb6431186090cde 0xc3405a421b85ae 0x1bfc10d890f068e) (w 0x8742ed85610eae 0x2c5a139c0530aaa 0xe260e0833584aa 0xf760d482070741)))) (q (q (q (w 0x2dc0e08b8f0711 0x15841a5890f07ba 0x2e3a1c4c21d057e 0x9f41c4821b0582) (w 0x17d42d38591032a 0x176c2b08273065e 0x6560298555043a 0x79c49b83ef1635)) (q (w 0x18f405a41e78362 0x654472832f0aaa 0x6561cb843503ce 0x6542aa84330ec1) (w 0x212c4fc821a832b 0x4140c981f10f06 0xc4c35e885f05ea 0x14c10e85db0ac2))) (q (q (w 0xe5c0ca8283086a 0xb0627086ce84e7 0x12442d381e713f9 0x86a0f3c5550bea) (w 0x8bc1a3884b0582 0x1aec36581e7061a 0x10d40ca828304e6 0x14c10e85db0ac2)) (q (w 0x29d2029c397010a 0xe420cac05302a6 0x14c2e084a707ca 0xe5c2fa84590996) (w 0x15540ca82330bf2 0x1f4c36f4053810a 0x3ca042c73d0e86 0x6fc417419582fe))))) (q (q (q (q (w 0x9ce2f8885a83cf 0x1d1c5f780a50fe9 0x1c942eb8af68583 0x1304546873d0ea2) (w 0xb021c4c3b9097e 0x13041dc8415119a 0x2f3a160c4bf06b2 0x218c28e8ab30bba)) (q (w 0x136425189b70746 0x12fc23885d71322 0x1d1c160838f0e92 0x11c42eb874b1202) (w 0x11c42eb89008583 0x14740ff83b2872f 0x16c439e899113ea 0x121425f8365089e))) (q (q (w 0x1d1c1c787490a72 0x103c3fd864d0946 0x137426c83d5095e 0x1d141f784710bae) (w 0x245428e41ff8e7e 0x14e43a4899113ea 0x265c3fd874b0c9a 0x1cfc3a2835b06fa)) (q (w 0xf963a487410bb6 0xdd436f87f10ff5 0x264427f807506da 0x1c9439e88ff0a0e) (w 0x113c3a582c10b62 0xe3c1f2836503fe 0x1cfc37d87450e82 0xf542518397097e)))) (q (q (q (w 0x1d1c4c186a309ba 0x1d0c26c84af0bb6 0x7fe2eb8471117a 0x267c212897114fd) (w 0x22f43a181ff11b2 0x175c26c84a3097e 0x7fe3a3898308e2 0x23644af84290c55)) (q (w 0x11c4201873f0e8a 0xdb61ea84bf0276 0x1d0c24480650dbd 0x1d1c4c186a3071e) (w 0x13740ff836d0e82 0xdd62eb847109b2 0x163a1c7c4851171 0x12a1f2c429089a))) (q (q (w 0xf943158645085a 0x104c34283751322 0x4ec39f8745081e 0x137426c83d5097e) (w 0x12e0ff84710bae 0xf94315838702e9 0x1d2c4dc838f1322 0x1d441b687410096)) (q (w 0x1d1c39f874503fe 0xf541cb84bf0276 0x11c42eb84dd09b2 0x60c5f8404b8e9e) (w 0xcc42fc8221082e 0xd6424184bf098e 0x16ba0bac04b06be 0x4442c982f70556))))))) (q (q (q (q (q (q (w 0x1f4c0694111850e 0x1fec33886150222 0x129400b837f0c8a 0x13641bb842d0786) (w 0x2acc4c440d389ba 0x1d0c1de843f0e92 0x39c0ba873d01a6 0x1cfc3a284710906)) (q (w 0xf341af83590bae 0x12fc3a884c70e4a 0xe242e540d38096 0x22f43a185db0096) (w 0x39e23885d701a6 0x12c26f897b1321 0x11c406988bd0e86 0x25e4073874b0bae))) (q (q (w 0x1d042018acd0cbe 0x1d0c39280e70582 0x13643a284dd117a 0x1cfc06985d708e2) (w 0xd7c1ac848281a7 0x101c3a040e78096 0x105c26084dd0b36 0x11c407381890d0a)) (q (w 0x5b402584bf0bae 0x49409487f481cf 0x1a1413880ed00be 0x128c50184070e96) (w 0x175c26e83ff09b2 0x33439740ed88e2 0x1044236815b0c96 0x1d443428367095e)))) (q (q (q (w 0xee42d0806707fa 0x1bec3a280ed0e82 0x34c1e684bf0e7e 0x120c073873d0dbe) (w 0x1364025835f06b2 0x11c42eb84dd07fe 0x3b63e987428097 0x1cf436f85d70096)) (q (w 0x34c3f4804b81ce 0x39e0898b0081a7 0x1d02088c2af0531 0x224a089c5d71462) (w 0x4c423441298746 0x1d7439386d082db 0x28542ef859282eb 0x7fe141842d10be))) (q (q (w 0x43c0bc80750dd5 0x30c447783a30926 0xd840d684f30366 0x1d643f984a309ee) (w 0x1f5450e41798f0a 0x1d643c281ad00ea 0x6c40d983370986 0x1fcc27b84f90bea)) (q (w 0x18c5df868c8557 0x1ddc1d588e30dd6 0x1e140bc87930556 0xcdc26184a30eb2) (w 0x13e42fa81b10366 0x2d8a155c7f309ee 0x2dc3eb825104b2 0x130c0bc87930556))))) (q (q (q (q (w 0x6c40d98759066e 0x1fcc27b84f90bea 0xaae16a8c6282f3 0xc3427a834709b2) (w 0x1b340bd87f30946 0x13dc27c85f50662 0x6cc0d68a8302f2 0x12bc2e241798362)) (q (w 0x11c43cb84d909ba 0xb5c12885d914f2 0x13e41a3834905aa 0x1da438584f509d2) (w 0x6b40d981790e46 0xabe2e387470362 0x94426e82ab0695 0x13e42bc8a7907fe))) (q (q (w 0x27d2155c4f709ea 0x9643e442c18a72 0x1e4c63e80b7066f 0x7c415587970582) (w 0xc3418a87590aea 0x1c8c27b84f3055e 0x6b40d8817902a6 0x1e7c2e387470366)) (q (w 0x15c56c870e82f3 0x6043668abb00ba 0xd740d98c0d02f6 0xd8c1b081b1035a) (w 0xbaa0bcc17902ca 0x1e7c2e381790906 0x7620bcc36306ba 0x16c60541ad8826)))) (q (q (q (w 0x292c23541b1904a 0x6ce21280bb0b8e 0x2840d980dd12cd 0x6c600181b08367) (w 0x6cc0508a55009e 0x766212846e8367 0x6cc050801b01c9 0xaae5a784da8367)) (q (w 0x2840d980e112cd 0x1742070c1b300d6 0x1a143a186c10956 0x7ec60841b38e96) (w 0x158c0bc8096855f 0xbae0bc8364812f 0x321aec1790fed 0x5e44a0400d82f2))) (q (q (w 0xd8e0bc894a86c3 0x26021b2c1791289 0x5e44c1436782f2 0xdd60bc896086db) (w 0x1a021c3c1791335 0x5e421b438982f2 0xe5e0bc8994871f 0x2aaa1dec179107d)) (q (w 0x5e428943c382f2 0xf560bc888c879b 0x15da207c17918a9 0x5e40f4441782f2) (w 0x10860bc88fc83d3 0xe72214c1791725 0x5e4617439d82f2 0x10de0bc8b1a8867)))))) (q (q (q (q (q (w 0x203a226c179161d 0x5e422a444f82f2 0x11ae0bc8be888ab 0x2eaa241c1791015) (w 0x5e4041448982f2 0x560bc80148107 0x1220bcc0f91049 0x12603f815b027a)) (q (w 0x14f429d864b0c22 0x237c223856f09de 0x1fe44484db04b6 0x4f612d81fd0489) (w 0x3a4009860b0091 0x2040ae888909b6 0xd54123839503ea 0x4e09e825b00fe))) (q (q (w 0x11ba024c2c50695 0x4940a7407f819e 0xb844a8408186ce 0x2102074c3150fc2) (w 0x1d43948353069a 0x4f403f86e2827b 0xfe203fc351069a 0x1fc3b2834f069a)) (q (w 0x4f62e3877080ff 0x1cfa12dc4bb06c9 0x2f6a03fc07f027a 0x3ec43b413d8626) (w 0x38605d80e102b2 0xa6a162c4170afd 0x125c2fc42b18562 0x148c1d180a4869b)))) (q (q (q (w 0x9544b1434f89c2 0x1ea1a8c22904b2 0xd4e00480051412 0x644024874513a9) (w 0x12603f815d048e 0x10142c384470445 0xa943a782d91762 0x88e3bf828b0f96)) (q (w 0x1fc0ad803515cd 0x88e11187ac8517 0x254a1aac5c70e79 0x65c5bd436592ae) (w 0xd9424443678322 0x9be137858086cb 0x121c05184e10bf5 0x121e4368652872b))) (q (q (w 0x122605b88790489 0x1bba252c2e9068d 0x59c368875d1732 0x49409b812f094f) (w 0x12be0a987ac825f 0xbda028c05117f9 0x12ee3ae82e9140e 0x8dc26082d10739)) (q (w 0x244e780990312 0x4bc602828d000a 0x121c3bd4237814e 0x8de13c84bb046e) (w 0x2ef40c3886d0049 0x1dec053812f046e 0x21b4012877a846f 0xa3648886ee804b))))) (q (q (q (q (w 0x1b42012c12f0049 0x6260b28189114e 0x2043688167114d 0x2640c480ef0056) (w 0x1bbc0028009139e 0x18c015c6ef019e 0x1d2c3ae80a7004a 0x12bc14c82ad0222)) (q (w 0x4bc643802a804b 0xae0028009139e 0x60c43d81770da1 0x20dc0b289110dde) (w 0x9405b802b0d22 0x44414c81ab055a 0x273c04c82370e96 0x12bc3ae80050012))) (q (q (w 0xae5dd86f6804b 0x29c097849b0946 0x2bf2012c0250ef6 0xb3c0af87d1038a) (w 0xa6406788eb053a 0x1c543d685c70e96 0x7dc27082790f2a 0x12841d188630eba)) (q (w 0x20603f88770f46 0xb3c2af81c50c09 0x3be03f80cf11d6 0x2dc03a80810ddd) (w 0x21dc3d18863173a 0x29c25083a3095e 0x62a012c025025e 0x13ec358839d028a)))) (q (q (q (w 0x1d2c2ba81e100ce 0x2065c180750dde 0x9e404082fd0729 0x12841d1885b0132) (w 0xa4c43b87a3051e 0x273c09784af111e 0x29c01280050012 0x81c11983a08103)) (q (w 0xa4c04081a91552 0x8e43684081804a 0xe740a2815b02ba 0x5ac2f482d50d62) (w 0x1e5438a830d068e 0x79a088c07f0946 0x984122824705ae 0x194348887b102a))) (q (q (w 0x1fc3ca89110dde 0x5940b18a4c82bf 0x20405b815f02cf 0x273c04688770f46) (w 0xa4c3a580050012 0x20609780a7004a 0x58a0afc4350469 0xd1c37782db17f6)) (q (w 0x15d4186811118ee 0x57c3a584af025e 0xa3c42d8099095e 0x1ebc40d8293111e) (w 0x29c012808102ce 0x4bc0028009139e 0x58c0c3802a8223 0x7c41088489051a))))))))) (q (q (q (q (q (q (q (q (w 0x144e781670222 0xa4c3a5885b0946 0x24040881b0ef6 0x446012812f014e) (w 0x80c0b181871775 0x144e7828d11c2 0xa4c3a5885b0946 0x4bc05380091036)) (q (w 0x1eb20afc6d102f6 0x8442f8852d10aa 0x444602815f115a 0x24040881b10b6) (w 0x206012812f014e 0xf6405b85c71849 0x4bc040830b03e2 0x2914163846e8223))) (q (q (w 0x1bbc526891082bf 0x57c633807502cf 0xe8c25084250b2a 0x20a43a584e10a46) (w 0x2408887a31436 0x20418581f1095e 0x1463f4081825e 0x19c1cf815c8223)) (q (w 0x1bbc50d874b019e 0x9b405b415f80ea 0x57c63b416b82be 0x29c0b5889d061a) (w 0x1d2c032816682ef 0x230c0bb41899436 0x284097818902d6 0x5de21a8bae82d7)))) (q (q (q (w 0x4443a582831615 0x5ac3ae84250f46 0x57c0b58177095e 0x1eba0afc4af0012) (w 0x4bc0af8c05141a 0x1d2c1418aff05d2 0x12bc05b8b9d0222 0x4bc0af88770f46)) (q (w 0x5720b5c0750eba 0x5ac05d86ef02e6 0xb6c05f8aa282ef 0x5dc05480af0d62) (w 0x5ac377875d095e 0x129c097815f004a 0x4443a5402582d6 0x2043d64025804a))) (q (q (w 0x1d2a012c0250103 0x2eec0be40bf9436 0x1e8a088c6910d62 0x31fc3a5415f89c2) (w 0x59e002816702d7 0x60c3d784c3029d 0x12943f0830d015e 0x59c040875d068e)) (q (w 0x2d1c26d40af825e 0x21b4530825d09ba 0x1fc34887950e2a 0x58c0c181870da2) (w 0x230c05782d705b2 0x354040875d004a 0x140b5812f02ce 0x94c2018b88815f))))) (q (q (q (q (w 0x298422d84b1096a 0xd4c16f86d10056 0x1cec012877b016e 0x1d740b38bbd02ca) (w 0xae05786b10102 0xac031886d08b5 0x59c0128bbd02ca 0x1732012c0af0d62)) (q (w 0x1d7405780250462 0x2aa012c4af0102 0x267c16683a508e6 0x1e546118a0b14ee) (w 0xae03f874b0ef6 0x136c16b83211649 0x205463b826109b2 0x1a4405b87950e2a))) (q (q (w 0x60c36887cd00fe 0x94032862902ca 0x61c03d40af8e96 0x2bc0b18009000a) (w 0x1f3426d40af81aa 0x58c0b2818310da 0x94057807500c6 0x5d2057ca1b01aa)) (q (w 0x1e243d68153085a 0x46c01280051386 0x308c62740af815e 0x2da097c0c3057e) (w 0x1ac4097814f80ea 0x171c06d412f815e 0x2fe09780be82cf 0x2dc15f82310055)))) (q (q (q (w 0x943c480bf00c6 0x1dec0578111015e 0xae50d874b017e 0x240028123180d) (w 0x2fe46d874a815f 0x1802088c07f105d 0x1fc000412f80fe 0x5ae03f86048003)) (q (w 0x241a0bac07f0c0d 0x1fc322417780fe 0x62603f87fa82fb 0x17f20d4c07f0c95) (w 0x1fc2f141e780fe 0x8c603f891c8407 0x1cba11bc07f0e69 0x1fc4ee423980fe))) (q (q (w 0x9b603f893884c3 0x2b52146c07f1599 0x1fc573429380fe 0xab603f882a8533) (w 0x1512163c07f15bd 0x1fc49442d180fe 0x46603f811885d3 0x45219cc07f0671)) (q (w 0x1fc27e411580fe 0xe7e03f89d4872b 0x30ea1d2c07f08f1 0x1fc0dc445b80fe) (w 0x11e603f8c2c8373 0x4fa244c07f12e5 0x1fc51a413f80fe 0x129e03f851a894b)))))) (q (q (q (q (q (w 0x2dfa13dc07f04f5 0x1fc05544af80fe 0x2b603f80ac8157 0xb3203ec07f00f9) (w 0x1fe3a580b71846 0x2aa25dc13b13a5 0x2ddc5ef40ab89da 0x7600e8b0c897f)) (q (w 0x311a260c5510a99 0x2d6c1a44287850e 0x16d2263c15b098b 0xb8c1e080090076) (w 0x1d2c2e886848997 0x1ac00481b089d3 0xfb61f688488363 0x1d2c3a484130025))) (q (q (w 0x292c5fb40138d0a 0x27ec1c98153056a 0x132c00180e50362 0x114400485b500d6) (w 0x1274261835d0942 0x174433f40e58782 0x244400942b58dde 0x3941e682b50027)) (q (w 0x1b405b84c30316 0x132c0d8806b00b6 0x128424e84510946 0x24443a740e58782) (w 0xef438f83610317 0x11440d8805b0026 0xf0425080e5093a 0x4e03680b70996)))) (q (q (q (w 0xf3429b838d06f5 0x11d43e0840d0406 0x19fc37a84d909b6 0xc07280130dd2) (w 0x16d40d8806b00b6 0x127422884a30012 0x12841f683c10942 0x4e1e080090b6a)) (q (w 0x16e35c89750de9 0x2eda009c03b0025 0x4c0cf801315b6 0x5cc37a40e5814a) (w 0x80e1e884da8363 0x23521bdc9110de9 0x2e6436343939332 0xf0646887530dca))) (q (q (w 0xbda1e6c3af1369 0x86a1e8c2f5006a 0xd241a584e10622 0x1c543ca87a312a2) (w 0x11460f3860287db 0x132e56e83bf01c9 0x1d603180750d11 0x272a279c1730dc1)) (q (w 0x134450a44f5891a 0x13de239889489a3 0x257c07b83f908ea 0x2b41a440f786de) (w 0x84c5a640ad864a 0x13e662c874a8427 0x136c570813f0691 0x12b227dc10309b2))))) (q (q (q (q (w 0xfd2199c33306ea 0xd1a101c4010406 0x122c1fa42a18542 0x7cc0fc82ac86eb) (w 0x682156c2f705f2 0x60434b428d851a 0x122e400885e85f3 0x12b60cf819b118d)) (q (w 0x217a031c063016d 0xcfc55144fd956e 0x19c05b451390be 0x6a630481a880cf) (w 0x2da02cc059016d 0x1124118451b84e2 0x18fc0b787310806 0xc5425488f1117a))) (q (q (w 0x9641cf454596be 0x35402b86748a9b 0x46c33a455182c6 0x46e02e8551023a) (w 0x1b3a08ec3430371 0x2f24599817b0236 0xeda08dc165175a 0x1372097c12f0c9e)) (q (w 0xa4c244846d06fe 0x2c7444942938966 0xd401b852286ff 0x154614182ce876f) (w 0x21ba103c207016d 0x99c167455589be 0x1e32133c1c11652 0x257c3a1456386ee)))) (q (q (q (w 0xedc0ad45778e82 0x1b944af86e68af3 0x57454f846c8b07 0xdde1bb8c7488db) (w 0x2da061c5770186 0x2e440f345779746 0x56c01b88d08b37 0x25b420188d90ab6)) (q (w 0x267c26c84dd019a 0x28e405b455b86de 0xb8619e82e08b5f 0x1542173c2e716d5) (w 0x29ac3424551819e 0x1d4a2e2c9110b6f 0x1d022e5c75d12ee 0x1d1406786fb0ab6))) (q (q (w 0x9ac1ee45cd819e 0x5740a3877e84d7 0x3342cd41478f5a 0x10b45ac807d018e) (w 0x1efc37987a70e3a 0x1f623a87610f1a 0xae2063c5cd08d9 0x79c32d42b989f2)) (q (w 0xa0c1a082f487bb 0x17360b587b88b37 0x3a22e8c0cf13c9 0x64412445dd95ee) (w 0x236c49d45df8326 0x102620483bc8bc7 0x16a162c2710589 0xfdc3bf405b982e))))))) (q (q (q (q (q (q (w 0xda61b484dd08ca 0x11961248c89048d 0x217a2fdc3431585 0x1d3c3da85fd862a) (w 0x13b4277856c8c03 0x100425984da8adb 0x18161d284a48803 0xb7620082dd0c12)) (q (w 0xbac0418453072d 0x20e2a78015182a 0x1e02303c29902b9 0xd74265460b81d2) (w 0x152415d44cb8866 0x1b54141813c8577 0x22ba09ec7610e9e 0xbd2308c4ed09de))) (q (q (w 0xf5c118461583ee 0xc5426d88d70bce 0x8c418c860887af 0xc66065815c8463) (w 0x18ae0ac80fb18d9 0x18f60c88be30e29 0x57406580c502e9 0x177c16387328c8b)) (q (w 0x1dca324c15b098a 0x1f43e987070ab6 0x10d41b282b302aa 0x5541e0407d8ec2) (w 0x10d42a4852b0746 0x108c0928a3c8783 0xd6c2298391180a 0xf0426182bb10a6)))) (q (q (q (w 0x1524109884b0a9e 0x49603e84350a42 0x1d840ad81010da9 0x1e9c2dd87328427) (w 0xfe400b81e70f3a 0x41c263849d0746 0x5740ad80fb0216 0x21344fa41079326)) (q (w 0x41c3bc81fb09c2 0x1c32083c043084a 0xccc2fb844d061a 0x24fc21e835b08a6) (w 0x2da0fdc4c30086 0x84c26181fb020e 0x1f42a781250ec2 0x7ee5cc86c0820f))) (q (q (w 0x14dc4fa82f302b5 0x16542c785a70be6 0x7ec2618043084a 0x1d8408387491322) (w 0x1f603e854f024a 0x1e32083c2bf0279 0x16520fdc7610fa6 0x10e02184251896)) (q (w 0xa0c02184c3020d 0x4940fd854f0ec2 0x12543c6404380fa 0x10d43f283bf0746) (w 0x1b52021c0430ec2 0x217412884c3054e 0x2cfc4df8a83101a 0x14740f8883b0a6e))))) (q (q (q (q (w 0x127203ec7a70a46 0x56c07d8101122e 0xd1a083c3a30203 0x4f410d84c3110a) (w 0x1f40fb85370e9e 0x138408385230a3a 0x176c3ce871d0f4e 0x10c3b081fb0ac2)) (q (w 0x1f654987ac8087 0x1d8403e83bf0201 0x2ec2080c04303f6 0x1eb2083c043028e) (w 0x4963ce871d0a9a 0x51e06b8073016e 0x109424c83b91205 0x130c2c885950b4e))) (q (q (w 0x1d3c09e84e10506 0x41c0a387610f4e 0x10e0fd80430202 0x1ed43bf810f0a89) (w 0x40602187610f1a 0x41e16981b716f5 0x9e42c885ab0455 0x71c2f24107820e)) (q (w 0x2cfa09ec22b0b12 0x9fc5418a0d03e2 0x13c083813d053a 0x145c21a823f0412) (w 0x100438e879d0ac2 0x76c16a83150efe 0x164a027c9510fc2 0x16ac13f87311536)))) (q (q (q (w 0x94c07d82dd0ff2 0x76c02780b702b6 0x1ed43bf87e112a2 0x13e15f879d0e3a) (w 0x1cca083ca6b0d2d 0xb5c506815d0516 0x1f844a8828301d2 0x1e7438e87b50e9e)) (q (w 0x4040218761009e 0x43c0b7404f8a2e 0x4063da878d1632 0x235c03984a301c9) (w 0x2cdc1df852b0a6e 0x1d843da83150202 0x13e0278043086a 0x1d3c03e807301ad))) (q (q (w 0x1eb457b85dd016e 0x17743a140738f3a 0x1ed2072c7830f12 0x145c021876100e6) (w 0x94c2a3404f809e 0x56c16384c70cc6 0x40602187b480e7 0x4f60fb85410a3d)) (q (w 0x1fe430480c10525 0x1e742c885e704fe 0x572060c2bf0e3a 0x180c0ad82c7017a) (w 0x1e7406085ab0ff2 0xd1c15f81db0e3a 0x180a05ec951062a 0x180416b810b0c0e)))))) (q (q (q (q (q (w 0x76c09e80bd0e9e 0x1e9c2708951068e 0x40418a879d0e3a 0x10e021804f0ec2) (w 0xbbc28f8b110a45 0x1824334867315e2 0x147a027c30f0622 0x29ba05ec1f70452)) (q (w 0xd2c02781dd03a6 0x161a060c4e1068e 0x62a080c40506ea 0xe3a021c04305c6) (w 0x1f8a0a3c88b182a 0x2da0b7c3650aaa 0x17c05b418b858a 0xf3c01b812e80bf))) (q (q (w 0x4be066865307f2 0x71e27884ef0bc9 0x132c219838d0725 0x10a0e9c3bf0a92) (w 0x177c1cf404382e6 0x195410184b883ef 0x137426d8645088e 0x9a4085810f0e0e)) (q (w 0x98c1a541fb8976 0x1d742fe874a8413 0x1d8a109caeb0f5e 0x1d4a114c75511e2) (w 0xb64104422b8f7a 0x98e2e380428413 0x1d4c39e831901ed 0x3de3ab86ff0eaa)))) (q (q (q (w 0xc643f082d70c91 0x1e0c3a1878f01d2 0x145c1b280f70fa6 0x40446d428b886a) (w 0x1d543a9875d0e7a 0x1dcc0fd815a8527 0xa4c3e980e51612 0x54c28b82630516)) (q (w 0x43c2f140e58086 0x10c407741fb81ee 0xf3405e8c6f0b2a 0x1e1c23c828309c2) (w 0x1c1c3c187730e86 0x39413180f703f6 0x52072c04302a6 0x2d044258217045a))) (q (q (w 0x7ee244855a81ef 0x7ea10bc14d02b9 0x85c06682390f2a 0x85e101815d02b6) (w 0x8b62a483d5160d 0x138406080bd0435 0xa4e488873c8517 0xdbc52285c309fd)) (q (w 0x8b448887491322 0x31a138c5c504e2 0xaee0aa800708e2 0x80c44f80cd00e5) (w 0x3dc3a4899102ba 0xd9c1388911016e 0x15842ed82930576 0x10c0728263086a))))) (q (q (q (q (w 0x1e4407487a880e7 0x33411c815a81cb 0x31c200815d0912 0xd9c48887450ea2) (w 0x24443a0423982aa 0x98c03982930472 0x187c1d2863a80e7 0x9c614583ec8473)) (q (w 0x1094481896b0be5 0xa2e2c885950b4e 0x24443a086fb042d 0x85e03982630526) (w 0x65c38886210e41 0x130c60041978326 0x2acc310875084c7 0xa4e4c887490e96))) (q (q (w 0x165443e84251715 0x228c17982f10746 0xaee07d89910582 0x1d04101817703f5) (w 0x1d140858269166e 0x7ee0ad84350df6 0xd410f816b152d 0x3140658c11157a)) (q (w 0x56c01b88a0843f 0xb1607f815a84d3 0xbbe3aa89e50ea5 0x19fc3778ae50de9) (w 0x123417d42f18dce 0xa1a17dc27f0b76 0xbec0d082610672 0x27d4291853d0762)))) (q (q (q (w 0x6ec37d87451322 0x8ac11441bb8386 0x34406484f6850f 0xbbc20188bd1126) (w 0x264c3a982290ec6 0x1bc33542fb885a 0x4cc1e285b48667 0x305c63d41338012)) (q (w 0x1b944bb86ee86eb 0xcce0348332871b 0xdbc46089770d61 0xe9612882448727) (w 0x2c243d7831b0da1 0x1b5c26d85870456 0xc6e25b88c88457 0x148a1d8cc1709b9))) (q (q (w 0xee62ca84251532 0xf0649688d90d51 0x1b0c3a9840712e9 0x28521e7c7630d0e) (w 0x1bc45843f981f6 0x14ca211c0691426 0xe8c24f44338a6e 0x217c451859501f6)) (q (w 0x113637688090506 0x2da108c211016d 0x72405b41cb8396 0x1be03780b68393) (w 0x1da03dc23f00f5 0x93c05b4077847e 0x86611f8218849f 0x2da13bc23f04ed)))))))) (q (q (q (q (q (q (w 0x93405b420f841e 0x92e12580b6849b 0x2da23cc23f103d 0x8fc38d406980d2) (w 0x125611f89c0891b 0x2612234c469016d 0x78405b449f847e 0x12e651b80b683c3)) (q (w 0x2da25dca2d016d 0x2b3c05b401d803a 0x148655480b68997 0x2da299ca9d016d) (w 0x8fc59b454597b2 0x1b603680b68a8f 0x3da2a7c23f16d9 0x8fc0e640f7847e))) (q (q (w 0x155611f8828839b 0x2da2abc23f0aad 0x8fc48541e583ca 0x162661980b68ab7) (w 0x2da2c9c8ad016d 0x130405b43d987b2 0x10611f80408983 0x2da2ddc7e9016d)) (q (w 0x21ac05b45c398fa 0xe861d080b68b8b 0x2da2eec883016d 0x8fc62945e58ffe) (w 0x17f664180b68be7 0x2da07cc0f9016d 0x8fc014446b88d6 0xb611f802c8053)))) (q (q (q (w 0x2da005c00b016d 0x8f405b4235846a 0x7e00f80b6847b 0x2da019c033016d) (w 0x308405b419d833a 0x9ae13580b68c03 0x2da0b6c16d016d 0x2c3405b460797ca)) (q (w 0x5e60bc80b68c43 0x2da1a9c23f06a5 0x8fc03f426f84de 0x1d603a80b680ff) (w 0x2da0fdc23f03f5 0x108c05b423f8666 0x5943898162816f 0xce619c81a08667))) (q (q (w 0x10aa211c0430de5 0x1424168463b857e 0xd242b8856f0622 0x53c21142d185c2) (w 0x191612c8abc8a13 0x195a324c5090f5a 0x1a52325c02b00de 0x192403e464d80c6)) (q (w 0x186456c860680fb 0x5940bf80f300c6 0x62c53486948c93 0x214a327c36f0876) (w 0x5bc14f83ff11e6 0xdbc2a4864f06ca 0x108c324814f0efe 0x30aa0b7c07d0c76))))) (q (q (q (q (w 0x94420c8349061a 0x14042838a2b0fc6 0x193e594877e8c77 0x137c15f8abf0c76) (w 0x18ee03e816f01ee 0x18ec1ab80650c9d 0x1f40b780f709be 0x3440b5416f8846)) (q (w 0xab41798c1089bf 0xbce3f087b4855b 0x136412e84110519 0x8fa31dc95109ba) (w 0x128c58c8b2d0886 0x1e7428b80e907ae 0x8fe23984750f6a 0x1e7438e863b0c99))) (q (q (w 0xb6416b823f07af 0x1d84211864905e6 0xfda11fc16f0f6a 0x5c3bf850315f2) (w 0xf4404789e300ca 0x6d4141885f059e 0x189430f865d15f6 0xb6416b861304a6)) (q (w 0x1c741a389511696 0xab20dac3150f3a 0xd1416480d104aa 0xd0c55e42ad859a) (w 0x2afc0da82ad05e7 0x1e743da8315047e 0x5bc03e85610ec2 0x5be28b82bf0846)))) (q (q (q (w 0x2f020dac9110dc1 0x6d414188eb00ce 0x19c2a9423f8696 0xc4430486690f6e) (w 0x1bbc170847b0692 0x6d448886d90dd2 0x145c11f82d905ae 0x8fe0b781530bb6)) (q (w 0xe32156c2170dc1 0x5bc0a9823f042e 0x14dc2cd856e847f 0xe8c29a852b03e2) (w 0x19c3728c171142 0x13cc412843502e6 0x5bc0a9823f149a 0x1d21a2c14f047f))) (q (q (w 0xd2c5518265029a 0x58c02688c680eb 0x1c12026c1831032 0x13406a84bb17a2) (w 0xb841a4404d80de 0x1344bb877502ae 0x1d442a80690a2e 0xe4c354414d82a6)) (q (w 0x54c03a82db029a 0x5bc03485cb0c96 0x186203ac23f068a 0x181c015804d00c6) (w 0x6644658be6809b 0x1a41a2804d01e6 0x5bc11f815310aa 0x13ac2c8404d80ea)))))) (q (q (q (q (q (w 0x3440f3407589e2 0x184c3968281029b 0x13e44ef8157859e 0x1c543ca875d1846) (w 0x1340a982bf0c8a 0x704078404d82de 0x6660a9816e81e3 0x99411fc0630d0d)) (q (w 0x19143ae42e18696 0x2dc0c186c2868b 0x53c3a9828700c2 0x6d417082db0d4a) (w 0x2de02687630eba 0x1d4143c0e906f5 0x2dc141804d0a2e 0x1a5a1c6c14f05c3))) (q (q (w 0xd2c132839380c6 0x280c2c3844705a2 0x3a43d78781080a 0x13428b8075071a) (w 0x2de17080b70506 0x1bba168caf7173d 0xafc2a382d10426 0x84e1a28435009a)) (q (w 0x85c3778af70de9 0x2dc1a2804d0426 0xc540328bf48427 0xd1402686450f5e) (w 0xc6c254811685a3 0x185c2a1808f11ae 0x217c129825505ae 0x184c16784010e5a)))) (q (q (q (w 0x1dec18a89510fc2 0x19143d787151846 0x1d4109815505a2 0xafc05b83450506) (w 0x10ca05bc04d0a2e 0x283444988d703e2 0x10b40ff810f13b2 0x7fe14181b116ea)) (q (w 0x8ec46b84a31729 0x3ec29683e90a6e 0xc54506885f03e2 0x13427982830362) (w 0x8fa109c0b7086a 0x18c17c423b8302 0xb4606a8606847f 0xc5442f80fb02c6))) (q (q (w 0x5940bf80f3047e 0x58c1688bcc81e7 0x3cc11d417f80c6 0x3ce05b804d0426) (w 0x19143d7423f868a 0xb8605d88c285a3 0x3ec17081c1059d 0xa0c168831510be)) (q (w 0x2dc0798213047e 0x3a45cf404d809a 0x79a05bc28300ea 0xb3c14080d107a2) (w 0x1340cc40f38c26 0x84e29b8530809b 0x8fe1f788a9086d 0xb46449810d0769))))) (q (q (q (w 0xfbc4bd843706f5 0x8fc28b80b701d2 0xa0c03a804d086a 0x16a417442f982de) (w 0x31ec45e863f070a 0x185c14c811713b2 0xb3c301808f0276 0x217c27e83d10326)) (q (w 0x704129825505ae 0x25443f08315141a 0x1d417c8547173e 0x10d411f81b50506) (w 0xdfa174c16f009a 0xe142168a1508e6 0x1d5411484a9117a 0x1d5c3b1814f0a8e))) (q (q (w 0x10d411f83ef0a2e 0x8a6174816f009a 0x3440f381f901cd 0x277c16786130502) (w 0x1d4390878f0382 0x23c0a640e78506 0x64c1208603059e 0x95416b885f07a2)) (q (w 0x1f8418a8a0d04a6 0x151c073814d92a2 0x8a41418075029e 0x13421a823f05d2) (w 0x15fa0ccc19902de 0x152c20a83bb0a8a 0xba64e885348453 0xbe6033814f1049))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,1139547611097399374),(5,71031291678273249297186862),(6,98967590600851),(7,657604719695413281),(9,14698537099),(10,1139543212648005808),(12,14026506272),(14,8633913992795328143406),(15,8892398124745010528302),(16,616566985314505793359047762065),(17,117112015798416),(18,131956093378672),(19,65289410679054060817121415),(20,76473450479735695974989871),(21,131952066846832),(22,626472622171607629907098492975),(23,9187428918740993122419),(25,16644530222),(32,8633923006042299793455),(33,16644522015),(35,66195588399807584363438178),(36,819681523614875679),(37,977381185301667894),(38,131957167439927),(39,20605366689101527227497837320527478818),(40,61964384938171274156474513),(41,139104395567159),(42,9335174030109896728734),(44,9731924014),(45,76171182000705413717426206),(47,9731891246),(48,563012081130143773),(49,10671497262),(51,13892722734),(52,10671448110),(54,13892673582),(55,10671415342),(57,8892258487313541365791),(58,7718346802),(59,711647915223859247),(60,113260302065808),(61,927820697337643055),(62,136355549495351),(63,8855256872089175842838),(64,1080984319642722416),(65,626472622171607635956560248947),(66,8043618185734217187360),(75,1085496717980836020),(78,1058466322848080019),(81,103366643761299),(82,120960977551507),(85,4132543599405718667321),(86,4612136397083970347034),(87,1139513522344140947),(88,65288783476244755810246792),(90,1139543212715114672),(91,41875103893079897487887133967468838944),(94,481939040158228525),(95,8855256872087565099034),(96,2515303550915713772866478782300192),(97,8043708257723879194649),(99,62266395036628201723133983),(105,119309226369078),(107,136355549470854),(109,1117012566637494406),(112,71032472508609487110930463),(114,623992506203507665308861448224),(115,76170369974647355043405871),(116,309519770349819125342000234528),(118,8043600103708763095071),(119,289694593767671269925884936202),(120,6862900427386754883631),(121,2028389531003640303893366689808418),(123,9335137998015013797935),(124,6899793932026177134622),(128,508956790973792283),(131,138548129792079),(136,264949393471234821048244518918),(137,1080977172481114166),(138,143611321533501596293037899782),(140,222846737750257574251306500102),(141,15704342561),(142,247605841616091918983351246866),(146,1117024652137594911),(147,1022419930287661190),(148,111608819572818),(151,2150158271073016068086567589306386),(153,1058466319626756211),(158,563008783870550061),(159,136128234695661931065241579828655627149338),(160,6715331001493094449206),(161,1117012564824948768),(163,76473450479735144071774322),(165,8855148803290573307934),(166,309519770128273546673404633120),(167,13892837422),(168,563012082002780192),(169,2039922),(171,247605841616091920633491144738),(175,1080992561147805795),(179,119859049611398),(180,113812004331655),(181,1823976541990764550),(182,6899902026120057217070),(183,136355213951031),(184,50582836731921),(186,1841990940500246534),(187,1841990941439942666),(188,842259994824155166),(190,1824012830304206920),(191,720663361888829473),(194,842260552030011537),(196,1747451636638908488),(197,1085497266796634158),(199,80273610948643),(202,1245217),(203,138554169499683),(204,1058459724368240672),(205,94018043199622),(206,1117006519592108078),(207,124804368777350),(208,14905419600110310195234),(209,92918531571846),(210,128098406686767),(211,99515601338502),(212,247613398103517349159771635746),(214,7584186385),(216,138549069316129),(217,72543592777034791599390752),(218,837756396002271264),(220,30225322453890798033584146),(221,318534537707659419848771036717631068782631),(227,8389435452),(228,92919940833326),(229,100616522227758),(230,467997858884264295008499187759),(231,100066833784966),(233,1139543212648259791),(234,6107562013),(235,113809252556830),(236,14160543766),(240,101716235460654),(242,1049438780548005934),(243,1751918947952836614),(244,9335137998013873062076),(245,1139543212648169641),(246,75264635254997320633229446),(251,450386354170495007),(253,4766826825563124520434515155615775),(255,5111749120251037375838562650873889),(256,247605539200129040543652315146),(257,5302231072),(258,10994736881380184383498),(259,102815948431406),(260,62126098292768),(262,1085496717980688557),(263,102815813951534),(264,129205167022126),(265,129199931744299),(267,927843785537486879),(268,1053936882281431087),(269,2515303550915455509441148015181858),(271,262460819782238566385962934295),(272,130306826412147),(273,9150666037732418379808),(275,34758831188952601950822447),(276,1085496716705767470),(277,5111761497233135994677617039630368),(278,76473745654670720167706769),(280,4560672553226642307051826095192271785560440866),(282,9298240006267967332398),(283,14942272545964605792262),(284,67792656246367373371678969058812035106),(285,837756945758011425),(286,76170997447703980284264494),(287,9335174030111171952847),(293,11879669806),(294,11476983854),(295,96768433111086),(301,626472924366164547869290889416),(304,30225064163442769520640010),(305,1139532216457740321),(307,9186852390910829125654),(308,508950190749900811),(309,1085470326748717102),(310,33853944816845430664527916),(311,1085495067505139758),(312,326709954678281184629835832357489398267936),(313,76473302833720013427794067),(314,5387097863744825778223),(315,797231703320035375),(317,2535581007247792588184224021217314),(320,32439284318227),(323,5111558443933163601058192666509344),(324,11289668611578937106450),(325,626470204061646435667772457010),(326,309515236398254119927551426594),(328,102816485367922),(329,623994323982922532389678137391),(330,1116995522596659334),(331,102816350888050),(332,14351814606019314769930),(333,819754100241612915),(335,16443531378),(336,30789882765344),(339,32438814507037),(341,9298140877038586953744),(342,7600896314768162766880),(343,58827831959599),(344,9335043393282626437235),(345,14630674533),(346,8855148803292720791582),(347,626472622134709627167687671923),(348,72544183234991232115433584),(349,38884361175059946473260680725144191003),(350,9335174030106943537182),(352,563013182924087338),(353,1378133375638200343),(354,17594266656779),(355,14351832620417824284678),(360,170158797759879672709788103533946227384347),(366,2535548812342703943442091443748889),(367,25841274978329),(368,87421509443607),(369,1499250),(370,139104664068210),(371,75263602079690012673384598),(372,8670987621623938113618),(373,14228750536),(375,8043708259922902204438),(376,76171182054748608440565790),(377,31339772764193),(380,13891911713),(381,41875103942605961540012643362279972896),(395,1099002567986659442),(396,30238717501447),(397,68726724976669),(403,2515266397298923014271456770277404),(409,6715330999843625779233),(410,2271877493237445426181375760056354),(411,62126098341930),(412,2028466283285891480484579008274438),(422,9335115471219240435867),(423,8117553761572419887146),(424,37480722140563735369343010),(425,7600882804521855770671),(426,136901680382006),(427,16644177953),(430,139103053766856),(432,76171514199766512648708300),(433,9335174027361318961352),(434,9335137998015014060238),(435,647203),(436,1117005967889399840),(438,136903761952921),(440,9298212941231439978587),(442,76171182054774997659156510),(443,981897976182669334),(444,1139547061341741273),(448,842271545871089778),(451,986403230916870298),(452,98968060395688),(453,1085497266461343889),(455,9335038901779036323954),(456,1117025214578426056),(457,1134994525593649168),(458,4169414570652834480157),(459,1139531116342476954),(460,8892123369431062618246),(461,9335137988668561154249),(462,66800678634040638034854036),(463,3689565013364829323295),(464,819751900614557742),(466,11878653994),(472,8855364983771147534366),(473,12175256455500821782538),(475,58830448975883),(476,66194370739048437453832234),(478,132505379938511),(480,927825092028284983),(481,98967590625448),(483,98409981984790),(485,1663055),(486,481939041500487691),(487,76169927532035308603785248),(488,32989308665867),(490,76473745654671269923790993),(491,5030431284420285771721439235604512),(492,1058448728715903022),(493,4612167953620597448730),(494,1625818158386462726),(495,136351656951840),(497,50029926801419),(498,63228496027733),(499,481935743771074586),(501,124808731189362),(502,594281945260685560309046706208),(504,15235178610),(508,85219869425755),(512,68724778967072),(516,9335156015710917484658),(517,119860996235379),(519,1121498023584948377),(523,132505379938449),(525,824246703410593939),(527,76473450479738995181224081),(528,8670956116774760177821),(529,16644522142),(531,120410684416114),(532,98967926169768),(533,16644489331),(535,16443138162),(538,1859699),(539,9335174030111171772494),(541,1139540462795399282),(542,70730278001253119375802483),(543,990912328773484659),(544,986399381619105906),(549,1058448728715944075),(550,318540853650121417023528613295471018303518),(551,9187564032779678744752),(552,247603725516224686323537100806),(554,1085495068377948360),(555,14631444683),(557,20771215873193960908246899547573469190),(558,32989040082969),(559,981884784525885471),(562,1080992565912002598),(564,6899902023371278147630),(565,1085466478256726062),(566,927828390562758678),(572,833263249386504239),(573,62127574745120),(574,5903674260600472608822),(576,1837530227665338408),(577,1121528814138679501),(579,131955220938831),(580,224307083681868),(581,76169189527141825707958298),(582,1053958323831988271),(584,9335169526508390031475),(586,8670987639222432776239),(591,76473192009122788559372335),(594,15053106169081903046688),(595,3689560502618242146321),(598,8670951612621752713350),(599,15052993574142812094489),(604,71032730812578761746235438),(607,102814740168737),(608,8670987630975223283758),(610,265738769448304667),(611,265738769448304671),(612,9335169523759611019379),(613,9335110967618539069486),(616,517963990899630106),(619,1058470171944525939),(623,14942110416377483509770),(625,76473708738656327737770163),(626,1917155),(627,1859767),(628,8855256889683777863712),(633,102265185058849),(634,6604452346227344367643),(635,2028466292353831391403458768814086),(637,247615816508504847537469120541),(644,136353334902830),(645,120409073737843),(646,1621357445551554600),(649,4243016879569996300310),(650,1139531114798620787),(652,8633913959253377761318),(653,132503030603822),(656,846779545893888046),(658,132506923425997),(660,9003069574291767058546),(665,8080516174183534911534),(675,8670987648569691291695),(678,4169414546461900931103),(679,626468388938625793089275478063),(680,517946396431925279),(682,8633918497493259206703),(683,70729060223369592003510319),(684,72544293987523164351414387),(685,128654404575279),(686,1135037413930401964),(687,1819518574713471015),(689,1117012562073550870),(690,70730241049186286936604787),(693,6936818046562150465651),(694,7584129072),(698,6936818044912748806259),(699,1121528812326428718),(700,481939038346141707),(702,1103481976277581939),(705,8043708244529739661342),(706,9298212975323011743868),(707,62128581632032),(708,510086308804379744440132091950),(709,950359589014364275),(710,1103502317779632242),(713,1058449279075696686),(715,846779545692455026),(716,71031291804385585078034547),(718,139102919286941),(719,8634058124472252743730),(720,1139531116141191283),(721,6899902032168378056819),(722,68312389427989571186147442),(726,1675403390463148084),(727,1058470170803527726),(728,990912328639144093),(729,9334894774494520754291),(730,986399379404505203),(731,100065222451254),(733,100066228879406),(734,1053962167357694002),(735,8043708243432174190624),(736,121510666248348),(737,1062978719843835950),(738,9335137998015013806126),(740,8043618171435868438560),(741,131955221282874),(742,247603725700723652258024210438),(744,517963990228721695),(747,12214255649),(750,76171219020335034714685486),(751,385059),(753,579421832443605242667394654234),(754,9335137998013403193390),(756,117270416639048001633140768),(758,9335174029561348718773),(759,1116996621100769312),(761,8634062628076712517679),(765,247724920090664991),(766,8080525187430506258478),(767,9298145413631751454874),(768,842267148361449518),(769,14315123789751604543522),(770,123315045737114001754816537),(771,87420972679201),(772,15089887040847405711394),(773,41874860328361451500134634384653664288),(774,1135009372893020214),(775,981884780364947479),(776,7584129103),(777,960671695807917995167299452962),(778,481918149437308973),(780,10470162465),(782,3318043),(784,8633913992795328397358),(785,14794739135668052885538),(787,3186987),(788,720663361889706131),(789,986336699053498390),(790,824246153520562329),(791,100059182383134),(792,614088988508455115993230065691),(793,2271877479334687806636249575604240),(794,3186995),(798,131944549793827),(800,80273610948709),(801,8634058090387392053264),(802,7583752239),(803,711649014735487006),(804,10670686241),(808,8634062628076712550547),(809,655439),(811,1080944184179867760),(812,842260551895662620),(818,10402136095),(819,1058466873409265803),(821,136349240868998),(826,1053922586415644778),(828,58829979648079),(830,981870490338172944),(862,32439351377949),(875,138553096110173),(877,68727060914193),(878,1139544862318485692),(894,450658537199416747288189943862),(896,837749804301860922),(898,927821796849270862),(900,981864992377716826),(902,11878760480),(907,9298001285247925452954),(911,120410483581133),(917,716155363745538102),(920,68725651185696),(921,14315123789751940145186),(925,32439150051353),(947,539769060099315557196938428422),(949,13892640814),(950,58830449418317),(976,842261101920067731),(988,14905419600110645796898),(992,1080950781651853342),(993,842260551895662682),(995,986403780672577695),(996,30239791374378),(997,62126165450784),(998,1080983767806247005),(1000,6577135657),(1001,50031738748959),(1003,58827831902255),(1005,68723436617776),(1006,102816485294234),(1008,68723436617760),(1010,1139543212648317130),(1011,1139513522008596634),(1013,1134987379708313724),(1014,6862904954082770862138),(1015,1139531116141191322),(1018,819735405792378934),(1020,74955503988154381854113816),(1025,68722698223645),(1027,76473450488742895968469198),(1028,1053929181941620766),(1032,129206173802669),(1033,1139540460647653546),(1035,132502963200105),(1036,986375740105891990),(1037,8634062630277010899082),(1040,119856431841313),(1041,981884780365078567),(1042,10604380193),(1043,102816753819802),(1048,932347388117860368),(1049,837712415536955408),(1050,58827831894054),(1052,136351656902713),(1054,990912328639144095),(1056,53880767832111),(1058,129207784136843),(1059,8892393606303452627088),(1060,15772434571),(1061,1139543212648317098),(1065,1139544862318485724),(1066,2040035),(1068,8634062628074900676755),(1069,990912328639144083),(1071,517946946456313882),(1072,819754099772031030),(1073,63229099851818),(1075,986391134678106271),(1078,131955220938833),(1080,3154460689),(1082,1139531114798727325),(1083,1058466323049865370),(1085,131951059410991),(1093,1139539913039519898),(1095,120410617782426),(1096,1116980129299652742),(1097,68725584314442),(1100,68723235094557),(1102,986391685037965471),(1103,486447590205251631),(1104,7583948874),(1105,563012083009732682),(1106,134702725243050),(1109,7584186441),(1113,14831779872),(1114,68725382578205),(1115,1139544862318362829),(1118,68725584363552),(1119,120411087610010),(1120,4698071065),(1121,87421510402081),(1122,48383209693215),(1126,114363102478471),(1127,563013181917028405),(1128,647242),(1130,114363102478536),(1131,68726725247035),(1133,30238717501466),(1138,1053944575104409658),(1139,1049453076279804103),(1140,986403780672577675),(1141,30790016974879),(1144,68725584298016),(1146,8634058098083973447710),(1147,13623746630),(1149,30239791251481),(1154,1139513522008613021),(1156,15089999657227509891106),(1160,3691249695),(1164,5369356295),(1169,9298276025717794930720),(1170,12683968544),(1171,1139544860908806301),(1174,5503377433),(1176,12684034080),(1177,9298244509318241714379),(1181,70730204155713530599227418),(1182,4381495706021261461097490666356870),(1191,85215842402335),(1192,68723436552224),(1194,481935743771099215),(1199,63228026224719),(1202,16644776141),(1207,130305953980587),(1210,68724845707293),(1211,925775),(1213,1085496717980950733),(1214,58830449516621),(1215,13318999609771288756258),(1219,1139531114798792861),(1220,111608148615210),(1224,1053942376081154102),(1225,7718191139),(1235,63229099991090),(1236,1139547609687875765),(1239,12212194965348715659298),(1240,62126433763345),(1241,124806650757288),(1245,72542264354729364227014685),(1251,13724936100422196297810),(1252,1103511116020621519),(1254,1121499673859096746),(1255,98416425255046),(1260,1135026963468754974),(1261,1058470171944542378),(1263,517946396499173414),(1264,8855364996969582411823),(1266,63228026150934),(1269,562982392168710161),(1270,1139531115805270173),(1271,76170960693846110863327258),(1272,11476009007),(1274,63229167231018),(1275,1053963823470960778),(1279,1121528814205796553),(1281,62128313196576),(1282,927841589400371282),(1284,824246153520504977),(1286,68723436568618),(1288,837768498281513018),(1289,986376289995923603),(1290,63228093358106),(1291,1058449279075737739),(1293,16107626608),(1294,810742502202261534),(1296,9298244509318241452204),(1297,986399381686542483),(1303,986391685037899935),(1309,481917599413043247),(1311,3691380761),(1314,63229099819046),(1316,1139547610761617589),(1317,16644243545),(1318,131951999451169),(1319,113259898937422),(1322,12282216478),(1323,9298280541963685331113),(1326,1080977172481056822),(1328,3959816221),(1333,647185),(1334,120410617364573),(1335,63229100097574),(1336,1135020365459718218),(1337,927827294809628700),(1342,824246703410593945),(1343,100066162573335),(1344,9298240006267967209642),(1351,70730204155700334916419614),(1352,1058466323049701515),(1353,16644685937),(1354,58829174136879),(1360,1058466322915647688),(1361,517946396499173398),(1362,1139513522210095258),(1367,927841584031326247),(1368,1135026963065995296),(1369,8633913996085943459883),(1370,8043483057952845250653),(1374,3691380783),(1375,136351656042535),(1376,1085481323140030609),(1379,62126433886240),(1380,100066162573343),(1384,846779545021571229),(1388,720663362091032723),(1389,1058466873409659027),(1393,1085496717511073962),(1400,13724936100422196035634),(1401,9187577559522083152025),(1405,1621357445081530406),(1407,481918149437308975),(1417,113259361976353),(1418,1837530227195314214),(1419,277328795561211597126407340066),(1420,138555109883997),(1423,1117005966949974048),(1424,45085278789663),(1425,75264229273503114548084790),(1427,1135020366264647741),(1428,53881371811887),(1431,9298276019117369720864),(1436,1121528812259319953),(1438,1139514620849135674),(1442,517972786321743919),(1444,136349105922095),(1445,1116971876451999776),(1447,1135026962529230864),(1448,995410430440046736),(1449,1135039057962598461),(1450,562999986502238225),(1458,9297978718315480530976),(1459,1139531115805499549),(1463,9335137990317962666160),(1465,63228025741338),(1466,119857371365409),(1468,68727195000906),(1472,16644685968),(1475,517967839324758071),(1476,594245071879327059109264850984),(1483,517972787999465519),(1485,1117021362930966571),(1490,10604445729),(1491,1135039057962598493),(1494,128653464518689),(1500,9298086840444423700512),(1503,5302206481),(1505,824252750724522122),(1506,114904267309126),(1510,10201727009),(1512,7583948817),(1514,842273747645841542),(1525,842260551761551505),(1528,1139513520800653469),(1529,6936818045460759527558),(1530,1080943079433035808),(1535,517972787127246890),(1536,10604478497),(1537,113260301500449),(1538,1139531116342124698),(1540,10470228001),(1544,3691372586),(1545,616566986015657720641381187614),(1546,1139543212648112304),(1547,1080977170870444062),(1549,819734300173066256),(1553,1080963973643624487),(1555,16644292641),(1557,9335169526511544369340),(1563,50033081294880),(1564,63228026109978),(1572,1139543208419901470),(1573,136355146260579),(1574,132503030800430),(1579,136905037275306),(1581,14315231909132372639788),(1582,136351656902679),(1590,986372986695319574),(1596,9298239962829606486048),(1597,9298140884735168348190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d40ffc1ff09e5 0x1d8c5bc8754868b 0xfbc0c0883286f7 0xe36032882086ff) (w 0x2834449821311ad 0xe34254842d0506 0xd140aa837f01ce 0xbe421a823f0a8e)) (q (w 0x54c0b7804d0332 0x1cc370415582de 0xc342dc86dc80e7 0x305417a8c4d0852) (w 0x1524425836303e2 0x1d4143819992f6 0x1cc14184350a2e 0x84e026815502de))) (q (q (w 0xe8c46b84d307e5 0x7c429685350a6e 0x146c11681b1141a 0x2094601836f0506) (w 0x1340b7821309e6 0x1ca109c43502aa 0x84c1b28517016e 0x7fc0aa804d086a)) (q (w 0x554026821306ca 0x2f144ff40b7886a 0x15243f283630746 0x18c1e741ff92f6) (w 0x35438042139032 0x1a940ff821301b2 0x5543a9836f1182 0x5bc05b8069086a)))) (q (q (q (w 0x1d430541ff809a 0x29ac1c942138506 0x3a603a821301d2 0xa0c21a85170332) (w 0x554026816f03fe 0xbec3aa4199816e 0x6641b281ff8eae 0x84e0aa804d086a)) (q (w 0x277c18881bd0c11 0x12bc16d845d0e76 0x3a20dec28300ea 0x6641b282130506) (w 0x13421a81550a2e 0x54c05b8649016e 0x430d40b782de 0xf4406480d1022e))) (q (q (w 0x1f82074c2cb05ee 0x1b6437a81c102ae 0x1d402680f71222 0x10d40aa80730506) (w 0x1d4a039c0b7009a 0x23443c0415791a2 0xa0426f82ce8333 0x64c0fc82410f72)) (q (w 0x1f84506895105ae 0x55c14180750332 0x55409984950746 0x2dc026843501ee) (w 0x1d40a6407380e6 0x1cc0ff828301ce 0x13421a80f702aa 0x23dc24a4073816e))))) (q (q (q (q (w 0x13cc3a9813306de 0x704140414d886a 0x1d407886d9023a 0xfd455740f18506) (w 0xb8446b82cf09a6 0x217c29680fb0a6e 0x664506831503e2 0x3c409984950746)) (q (w 0x5cc15f814d0506 0x55405b843501ee 0x2852078c073009a 0xeb406880c9022a) (w 0x1d8c1bd82ef0952 0x45637f87530eaa 0xb5c0df83391045 0xb8455182cf05b2))) (q (q (w 0x64c0f9885f01f6 0xa0c0738a0d062a 0x3c41a282b3022a 0x1cc15f817b02e6) (w 0x55405b843501ee 0x2ca43a9404d809a 0x5bc026815280e7 0x1bc56c87ea809b)) (q (w 0x19aa05bc18300d2 0x1a403788910c52 0xd040dc40e78306 0x64446180fb05ee) (w 0x2ec06489df00ea 0x1f6a064c2830596 0x13ca078c315044e 0xd6c12d41158476)))) (q (q (q (w 0xa9c2b484fe823b 0x136c26c86b908c2 0x1bbc14584a30986 0x11320a6c8090b2a) (w 0x1bd418a81510946 0xa0c48886ef029a 0xa320a6c04d036a 0x244447a41559156)) (q (w 0x1340da8283029a 0x3bc0858512829b 0xa0c06785510322 0x9ec1a180e881df) (w 0x3bc37786d9062a 0x16445c3813d0b56 0x13842ca843100ea 0x98c145410b8506))) (q (q (w 0x2e1c5ba810b0362 0x300427082830276 0x1340a68bad022a 0x42c0a785ca8217) (w 0x55e141828a829b 0x5be3d189770ef1 0x2bc423182a91545 0x1db41c2817d0ce2)) (q (w 0x111425184db09b2 0x1d42ca859102ae 0x5bc27085db0506 0x42c0a6814f009a) (w 0x97c187845082af 0xd1c0c881c50126 0x1d44ef8aa30696 0x19d20ccc2090506)))))) (q (q (q (q (q (w 0x1a40c1806f15b2 0x6f41ca86af0d9e 0x1c443d187790f0e 0x19c20dcc28300ea) (w 0xb5c578847502fa 0x161c1e6897d0332 0x1644222859f1406 0xa0c03a84e10b2a)) (q (w 0x1c5413841998372 0x6e40cc828300ea 0x1342ed814f02ae 0x122a0abc14d0216) (w 0x161a0ccc0fb0242 0x13842ca842514da 0x16ac0aa41b98506 0x1e0409e853902a2))) (q (q (w 0x1d427085910372 0x3940cb82090506 0x12941c2891882ab 0x111404a8b8903ce) (w 0xb5c16c86030c12 0x16542c883cd10be 0xc543f080bd0802 0x1ebc1f6877b09c2)) (q (w 0x39403a81550e2a 0xa0c0858199029e 0x2560a6804d02ae 0x1ada05ec14f0215) (w 0x1e3c11581bd016e 0x2de02680e50f02 0x1b6c0a88063169d 0x3940858197016e)))) (q (q (q (w 0x1340ab8095017a 0x25415f82b9029a 0x21643034095809a 0x121a05ec165016f) (w 0x2f4141859f00c6 0x42c04a8115029e 0x18c442f4095809a 0x1a3a05ec283009a)) (q (w 0x1192085c77917a2 0x25604a804d0382 0x70451d833d13bd 0x3ca0a6c28315fe) (w 0x1ea407883150382 0xa0c03a814d0e22 0x3ce0c9863c81e3 0x16b204ac09502a5))) (q (q (w 0x192461341558892 0x1f604a807c82af 0x122423a84730461 0x6dc1288620812b) (w 0x230407386b4832f 0x108c0a7877f06de 0x12c425a80aa81cf 0x101c28184db09ba)) (q (w 0x18840318695036e 0x29841898251068e 0x39c3bf86d506de 0x14c2b0804d0ec2) (w 0x2ae211814f00fa 0x10c05586490de5 0xafc55f88348157 0x2ac073c7a70ec2))))) (q (q (q (q (w 0x20c403940ab809a 0x324039c8e50302 0x16e42fb40c9809a 0x128c2bb8a11167a) (w 0x11c426e84d907fe 0x1f4055805300aa 0x66415681528333 0x9f419341998156)) (q (w 0x73c16481d10373 0x894310801d036e 0xafc1a3834b04a2 0x1bfc02985db009a) (w 0x18a20dec07d0eae 0x1a403787010fda 0x6f40a941bf8306 0x6640df86a505b6))) (q (q (w 0x18aa0ccc13b0156 0x104425881890532 0x137426c82c50eda 0x19c23886870b92) (w 0x1bfc47282ad00aa 0x1f4026875b0eae 0x1b8405581990d86 0x7164bf850c837b)) (q (w 0x146453781d10706 0x188400e81b7039e 0xd2c190831d04a2 0x1bfc0298561068e) (w 0x1340a9875b0eae 0x7615f807d0156 0x18c1a4825d0d0d 0x6f400e821b0642)))) (q (q (q (w 0x1584026815311ca 0x1d5c37f80ab0bb6 0x760cc86c300fa 0xb2411282550371) (w 0x1f220ccc3470696 0xcd20dbc1f504a6 0xd1c1a58199063a 0x1f42b088e50436)) (q (w 0x7043ab86ff0bb6 0x54c026875b036e 0x312200ec01d0156 0x6e603e80531222) (w 0xd2a0dec6150435 0x14c02689df032e 0x29ac3bc419780fa 0x134031868f029e))) (q (q (w 0x138402781bc839f 0x6f616c828300ea 0x65c03e85db0ac2 0x291423382ce832f) (w 0x73c0cb81911326 0x54c00e82830372 0x7044ef41918156 0xf420cbc01d0322)) (q (w 0xa0455e81e7067a 0xb3c388861301a2 0xa0c03a81c1029a 0x64400e804d032e) (w 0x86a00ec0ab02a6 0x13cc47280c9036e 0x158437f8757022a 0x13408d85db00fa))))))) (q (q (q (q (q (q (w 0x3243244191803a 0x1f402988eb057a 0x644141801d0156 0xbd40c981bc8193) (w 0x64414180c9067e 0x46c2ed807d0ac2 0x2ac0a9801d009a 0xd6422a88b6803b)) (q (w 0x2f418a87b48157 0x2f600e80430ec2 0x14dc2f080190afd 0x295c1d081f113ea) (w 0x661a3834b04a2 0x18c0df814f079d 0x6d400c82db0d4a 0x7415f875b0ec6))) (q (q (w 0x32603e80bd009a 0xe820c8c7210379 0x283412881f114ae 0x3020c8c19112a2) (w 0xa0c03a87e10e42 0x32414180e50322 0x7403e8561057e 0xcd203ac0bd009a)) (q (w 0x2f61a3834b063e 0xb5c060c2d9162d 0x1d8c0e081b7017a 0x1bfc3ab875b11ca) (w 0x13400e807d0ac2 0x13400e807501e2 0x45403984f280eb 0x45a039c04d00ea)))) (q (q (q (w 0x291442f855f0c3a 0xdbc18a80ef01d2 0x300c2188367079a 0x19c09e85910b2a) (w 0x209427089a70276 0x46c32481b11802 0xa0c026801d00ea 0x46c039814d00e6)) (q (w 0x1d82039c04d00ea 0x108a03ac07302a6 0x326039807d82a6 0x1ed2072c07302a5) (w 0x12cc04a401d803a 0x188c33781550bce 0x18c1eb869504ba 0x1f8438e82d705b2))) (q (q (w 0x7418a81c712a2 0x1d402680730f4e 0x39c03981530192 0x1c7c1b0401d809a) (w 0x54c00e4075877a 0xabc0ab801d80e6 0x74026811b0ec2 0x1dac06b401d81ca)) (q (w 0x53c021801d0dbe 0x1d0c2548150809b 0x7439e874b0ea2 0x25600e85ba80e7) (w 0x14dc0d680670d09 0x3b43a583bf0a56 0x10d400e873d0dbe 0x171c04a85090b8e))))) (q (q (q (q (w 0xf940c440c98a12 0x13a406682c712fa 0xdf4033815d02b6 0x1cf42d0811d05d6) (w 0x743a487450df6 0x32400e89910a12 0x21600e86df010a 0x1d4403982bb02b5)) (q (w 0x1d243a586df010a 0x16ec064801d0e7a 0x171c2844073803a 0x14240a98073010b) (w 0x3261af811c80e7 0x1cc2eb85c70099 0x15cc2ec404d803a 0xd6c4e482d51542))) (q (q (w 0x14ac125844f0fc2 0x1f4c3a183bf13b6 0xfbc11484370ea2 0x1cf402686df0086) (w 0x54c00e80d3086a 0x16ec00e86df0086 0x9fc4d74073803a 0x148c17a853f0766)) (q (w 0xe82066c13d13ea 0x43c52b80cd03e2 0xc540ad81db04a2 0x15e43a8860d12a2) (w 0x1cf40698991000e 0x743a487450df6 0xfbc02181530086 0x743178073009a)))) (q (q (q (w 0x10c2e384228087 0x2142eb4043829e 0x1362021c01d0086 0x12ac08281d5027e) (w 0x1361898a610d7a 0x91412381f904c1 0x95c1878311011a 0x1ac3428b4b0fea)) (q (w 0x1d1439e842300ca 0x108c0388043003a 0x224402686d480e7 0x36c3ce871d0f1a) (w 0x1342738546809b 0x108c3b080730086 0x1945a487d680e7 0x21c434a40858f4e))) (q (q (w 0x1d82072cb9b019b 0x10c0398423010a 0x1b52039c42300e2 0x5ec1ab866b1412) (w 0x108c038806b010b 0x1ce00e80730bae 0x1cf2073c8910c59 0x96436f85d7098e)) (q (w 0x3a6021801d0e96 0x1cf402181fb02a5 0x3b6039801d0bae 0x1a144a882510715) (w 0x1c29b84a70ea2 0x1bec1f780d313ea 0x1cf40a985d70e8a 0x1d240218ab300e6)))))) (q (q (q (q (q (w 0x1b7c074801d01da 0x3a603985c7003a 0x3b6039801d06a9 0x12541d184c51871) (w 0x1d2c3a1825900d6 0x151c07480ed003a 0x1cc2e384350086 0xe8c4f6874281df)) (q (w 0x90c29186c10376 0x2acc3a48259054e 0x743a589910526 0x3bc2e3804301d2) (w 0x1cc0a9807301da 0x95c032868481db 0x54a077c75112a2 0x1cc1f7800701a6))) (q (q (w 0x7439e80ef003a 0x171c07680e90086 0x171c2eb404380e6 0x10c076c01d01d3) (w 0x85c36f404380e6 0x108c2e38043003a 0x743a7407380fa 0x3be021877e80fb)) (q (w 0x1cc03e806f01ad 0x1d44478874281e3 0x171c04a8072820b 0x11ec0d440f181e2) (w 0x11d415281df0622 0x1f2c563857108e6 0x1d2c52e82590226 0x7439e86fb0e8a)))) (q (q (q (w 0x1fe2087c04301e2 0xa943b084770622 0x2b1c501857103be 0x7407784050f96) (w 0x43c2e380f104b2 0x3c602e80d681df 0x43c2e380ef0f59 0x2562e3809481df)) (q (w 0x43e38489e50e09 0x2c4a089cc2701dd 0x3c40778043090e 0x3bc089801d0bae) (w 0x7407785d70b8e 0x1f8412982dc81df 0x100430240f192a2 0x108c07480728227))) (q (q (w 0x3a60318073803a 0x2e0208ac0431245 0x19aa074c0e90086 0x61c02e80571426) (w 0x1ed416f80f0822f 0x1e7438e877f0d6a 0x3dc08b811d8ec2 0x4f6021843501de)) (q (w 0xe8c53889eb0d29 0x2c7c09084a3093a 0x3dc09e8761165e 0x3a4021843501de) (w 0xd441a4412180e6 0x148c02783a7027b 0x13844fa82df0e76 0x1dfc35a87a71736))))) (q (q (q (q (w 0x176c3b0879d0e3a 0x45c02180ef0ac2 0x3940218117023a 0x45e03980e90242) (w 0x1f43b0805d0099 0x3bc07b8114809b 0x134072804d086a 0x13603980e9022e)) (q (w 0x654073805d06ad 0x7402685d700e6 0x29f401d808481cb 0x1cc30c8c0900ba) (w 0x13400e85d702ca 0x29ac33d403b81ca 0x2794355404d8d52 0x25403940858d52))) (q (q (w 0x60c23e40958076 0x1cc0a08a6b0d0a 0x39600e80430e82 0x13c29183d30279) (w 0x26443a48ab3113e 0x1cec078875101ee 0x10d407286a305be 0x1bec39e80ed0ac2)) (q (w 0x1d04077803b0e8a 0x13e04a801d0086 0x1d042db805d00e5 0x171c027801d0086) (w 0x11cc136404f8076 0x22d4200831b08ea 0x158428b80f70ea2 0x94c021874101de)))) (q (q (q (w 0x175c39e83130692 0x205c27f4073803a 0x26443a48ab30a3e 0x10d4077836f00e6) (w 0xc4c1a482510e82 0x742eb80430e7a 0x7404a804f0d82 0xb8c00ec03b0b8e)) (q (w 0x7600e815300fa 0x125c158403b85da 0x74108819c8087 0x1ce3d68a93009f) (w 0x11042d7876b033d 0x10d400e806d077e 0x1f600e83bf0b5e 0x10e00e80430b45))) (q (q (w 0x10c05180a704e5 0x1c342fe4043803a 0x10c181830b061a 0x8d429a88751802) (w 0x7410884350b86 0x1cc2e3807302a6 0xe8c43187a68087 0x138a039c01d1446)) (q (w 0x261c2618c0512de 0x74095833116ce 0x28e16087b4812b 0x39616089110ea1) (w 0x5644e382990cd9 0x127424c80fb084a 0x128c22385230746 0x280c2c3826909c2)))))))) (q (q (q (q (q (q (q (w 0xb043a887210f02 0x11a42c5881a81cf 0x3a600e87dd0616 0x3b63a489110dd9) (w 0x244427440ef9802 0x199424e84a300ce 0x3c660088630746 0x10fc03384a30569)) (q (w 0x3bc07888630746 0x167460080c903e2 0x3be00e842b0086 0x7404089890b69) (w 0x3de16086f481e3 0x7c409580f101ca 0x7c40724115803a 0x17a407e81e681cb))) (q (q (w 0x2d4c05683b70022 0x57c32b86d1174e 0x20438a87950f5e 0x7408a820f01ca) (w 0x39607b86ee8103 0x7c402180ed0102 0xb040d8408181de 0x3bc0408a4d0236)) (q (w 0x72040c1f10086 0xa4400e40ed851e 0x3de195801c81df 0x7207ec3290039) (w 0x84400e4115842a 0x4761c0801c822f 0x72090c1390039 0x4ac00e4137826e)))) (q (q (q (w 0x4d609a801c8257 0x72098c1310039 0x47c00e41398602 0x4b6096801c823f) (w 0x72091c1230039 0xc1c00e413d8606 0x506184801c827f 0x720a6c3050039)) (q (w 0xc2c00e41518662 0x55e01d820482ab 0x720bdc03b0511 0x83c00e4187840e) (w 0x65e14b801c8323 0x720d4c2fd0039 0xcbc00e41ad8416 0x6e6196801c836b))) (q (q (w 0x720ddc2ff0039 0x1f0c00e41bd8f42 0x71e01d86fc837f 0x720e7c8270039) (w 0x123400e41db914a 0x7ce4d4801c83bf 0x720fcc85b0039 0x11a400e41fb91d2)) (q (w 0x81624f801c83ff 0x72103ca2f0039 0xec16142098972 0x83e524801c8417) (w 0x72108c5b10039 0x2a4400e421390ea 0x80601d8200842b 0x7210bca230039))))) (q (q (q (q (w 0x2a9400e42258996 0x8a6290801c844f 0x1d9a115c5330039 0xec08c42318076) (w 0x8ee285801c8233 0x72121c5150039 0x73400e425b8a9e 0x9765f5801c839b)) (q (w 0x7212fcbf30039 0x196400e4263852a 0x49e093801c84d3 0x72136c7170039) (w 0x155400e427195a2 0x9ee2ab801c84e7 0x720c2c1850039 0x15d400e427f8ad6))) (q (q (w 0xa0e2c9801c8503 0x72143c44b0039 0x20f400e428987b2 0xa36260801c8517) (w 0x72147c6510039 0x108400e42919026 0x106020801c8527 0x7214ac58d0039)) (q (w 0x171400e42978b86 0xa962ee801c8533 0x72153c5e50039 0x17cc00e42a98b2e) (w 0xabe2cc801c855b 0x7215ac9cd0039 0x285c00e42b98ab2 0xafe3e3801c8577)))) (q (q (q (w 0x72161c5fd0039 0x241400e42c58b46 0x836106801c858f 0x7216ac89d0039) (w 0x16cc00e42df8b4a 0x3e607c801c85c3 0x72176c5290039 0x2c00e42ef924e)) (q (w 0x8d611a801c8017 0x7211ec23d0039 0x11c00e416982d2 0xbd63ee801c808f) (w 0x72019c0330039 0x2fc400e419d833a 0xbe6433801c85ef 0x7217dc4bf0039))) (q (q (w 0x9ac00e42fd8c02 0x5b60b6801c84d7 0x720bcc1790039 0x2d9c00e42ff97aa) (w 0x2be057801c8603 0x87a00ec7e70039 0xec0cc421f8076 0x204021816e8077)) (q (w 0x68416b834a82df 0x5f43a087030ace 0x11d4239858709b6 0x74421f80c70946) (w 0x14f41d1820f0786 0x148c29b84ef0a76 0x61c0f884e113ea 0x10ac02180c902de)))))) (q (q (q (q (q (w 0x6ec24e40c78102 0x148c29b83a30bf2 0x161c27089f50946 0x2040f880c70dca) (w 0x253c07840c782de 0x31c0f8874b0dde 0x4640ad40c782de 0x4ec09583b9050a)) (q (w 0x148c1d78319090a 0x5c416c86328193 0x2e9c63c88990e62 0x27d42a080c90da2) (w 0x1e543bd87af02be 0x394073874b0e2a 0x7c4021816f018e 0xc040d840818102))) (q (q (w 0x300443182c10746 0x7c40408a4d0236 0x26c434240818086 0x24440a540c78e96) (w 0xa041868067018e 0x3262d082b9041e 0x39646d89770e81 0x24404989910b29)) (q (w 0x3ec0724091818a 0x3004064809381d2 0x3a407d80bf0426 0x2fe1098c010192) (w 0xa04186805f0295 0x191c2c384a303e6 0x4dc05f86ef0dca 0x300406480e90242)))) (q (q (q (w 0x29fc0ae40bf8426 0x223c0f08145073a 0x27c04c83890422 0x55416281b90b16) (w 0x31609582f5027e 0x1d2436084b71375 0x2fc06289110ea2 0x316021842b0102)) (q (w 0x1bb436d80670cfd 0x2fc06286ef0dea 0x316021842b0102 0x1ea436780610ef1) (w 0x1ebc05686d080c3 0x16a064c7150f2a 0x3ec09580c90126 0x20405f80c501d2))) (q (q (w 0x11a02dc0430856 0x30040d8812b09c2 0x2fc02d8a4d0236 0x11e021842b0102) (w 0x11c02dc15307bd 0x1d4405686c08103 0x202049c6fb0e8a 0x11e0238153184e)) (q (w 0x1592040c16901ad 0x35c05fc0050322 0x39615b82d2818b 0x3740ac8a4b0761) (w 0x4e40dd80e50176 0x72c0c380c501f6 0x28c03040dd81ae 0x286c06e80c50256))))) (q (q (q (q (w 0x10c04082e303e2 0x21b41b44043808e 0x10c0ce80d700be 0x309c02385c7008e) (w 0x1dfa021c0470b8e 0x11e3a786f31642 0x20640d8061884a 0x109c0cd876b008d)) (q (w 0x10ac0c882df084a 0x201a051c11709ca 0xf0c62680b50bd6 0x17c59740b585ca) (w 0x11c2128317016a 0x66c3b5812b0376 0x10ac0c880a3026e 0x45c021826b09ca))) (q (q (w 0x7c403982fc808f 0x1ce08b80470352 0x4e405f40a38ed6 0x11c03980a3022e) (w 0x4743b5808080e7 0x644023813900e6 0x1c341614047822e 0x1ce09e8155061a)) (q (w 0xcec0a481450115 0x105c25e823c8103 0x7e412781e30102 0x1e4053846b001a) (w 0x1e614182c505ea 0x12840f283fb04dd 0x554053846b001a 0x9ac16280e905ea)))) (q (q (q (w 0xfc03081fa8103 0x93c0e481a300da 0x3bc0cb846b0712 0x9ac023842b00e6) (w 0x1e4005403f8086 0x89402c805f0512 0x1f460088250256 0x11e021826b022e)) (q (w 0x300c40d836f03b1 0x16407c80cf00ce 0x11c60088250256 0xa2201fc03f0bae) (w 0x1e02030c11700f2 0x29fc2364073820e 0x15f42ec847106da 0x944492827f027a))) (q (q (w 0x7c03081370456 0x2b8c62b80470532 0x2154135811700fa 0x7e01f804302a6) (w 0x15445f824b089d 0xfec1c340478fde 0xd7c2ae824b0afe 0x204023807506b6)) (q (w 0xfc0a9801f04d6 0x2b435c40478086 0x1b6437480618dea 0x12a03cc09311b6) (w 0x9ac15e805511b6 0x11c07d812b00f2 0x209401f804302a6 0xf8421e404780ce))))))) (q (q (q (q (q (q (w 0x14445b7857b014a 0x54c113800d189a 0x8841754055829a 0xa942c4850f0316) (w 0x10e402a800514ae 0x7fc2b2881b014e 0x1c3403cc26b02a6 0x1594053814d061a)) (q (w 0x10c0a981ff1036 0x1f600f8047007e 0x1b6437482bd00c1 0x1f407d812b02b6) (w 0x18601f804304d6 0x2094095851b00f1 0x7c02380611802 0xca00fc043007e))) (q (q (w 0x7e00f803f8b8e 0x54436a84ab09f5 0x10e38e879d061a 0x412023c6110ee9) (w 0x56c36f406194ba 0x1f6033882480f3 0x2063a18bff0e81 0x31a045c8450411)) (q (w 0x752049c15d019e 0x24c37386b90f82 0x4fc186815100ce 0x30e43074093822e) (w 0x30e437340a382b2 0xe8c04980fb0146 0x24e21a81170a6a 0x40c13c801d0d81)))) (q (q (q (w 0x24443a48743134e 0x19c0a540a382b6 0x23d413c814d061a 0x1ae2051c0930146) (w 0x128c25585a705de 0x20242168a150b1e 0x28c07d815b0dce 0x822049c1530126)) (q (w 0x2154045c08b03fe 0x13d429140a382a6 0x1de436384e1003a 0x1b1c0a8813f03e2) (w 0x1dcc4bb8788803b 0x4042e8874a814b 0x178c0528103003a 0x2960a980930146))) (q (q (w 0x305c37686790dcd 0x28c05280b58dca 0x29600f80330126 0x28c05a80fb0bc5) (w 0x7c05281530126 0x25d411840938066 0x1a2c04780cb0826 0xe4033815b02ba)) (q (w 0x1e3c27082c11146 0x8d43a187890f0e 0x18d40c44039886a 0x11cc151817b0752) (w 0x269c451858f08ea 0x1d244c8875116ca 0x10b448881090e96 0x8d401c82b302b6))))) (q (q (q (q (w 0x19c1784039886a 0x54c049801f0072 0x244403040398066 0x7c049803906ea) (w 0xe40b981788073 0x26cc22b81ea8073 0x212c2a482a70522 0x12a41744061822e)) (q (w 0x54c3a18751085a 0xba2049c11710aa 0x244437389d9085a 0x13c0a988550126) (w 0xe41358061022e 0x22a027c07d003e 0x13c02d8061886a 0x49c005405b803e))) (q (q (w 0x209402c820900be 0x13c030805b1802 0x2444025404f803e 0xfbc15e800702a6) (w 0x12e01c826b07be 0x288202cc5410401 0x1b9a02dc26b03ca 0x239c1fe405f9222)) (q (w 0x28842bf855d07c2 0xe8c5bc407d84d6 0xc3409181408117 0xd2412580ed0d72) (w 0x94446681a71006 0x15dc03e808b143a 0x244437a8c7b07fe 0xcc00f806d00be)))) (q (q (q (w 0xe4135804f0096 0xc8c484823880bf 0xffc03e82510692 0x23c420687d10e62) (w 0x1a1400c88bd0952 0x1d243a189910ea2 0x19c02f86fb0e8a 0x13c0258033003e)) (q (w 0x76c15a404b8072 0x12c0a9405f8bb2 0x12e03388250066 0x1222033c9110e85) (w 0x30dc502899302ee 0x10b40868103003a 0x178c07d82b300ce 0x760a9826b057a))) (q (q (w 0x1f4428e873100b1 0x641d583e30952 0x26443a087510102 0x19c48887450e92) (w 0x10b4547401982a6 0x54c00c86e713b2 0xe400f83df003a 0x231200cc04f0096)) (q (w 0x19e407c836f09aa 0x46c5ba88251806 0x13c02580190bae 0x6d41144019803e) (w 0xfc00c401d801a 0x1a4037800a8033 0x7e0a780188017 0xf9a01cc05d0b7d)))))) (q (q (q (q (q (w 0x35417e403f8956 0x13e0b2817e8097 0x9a40df83db0e09 0x166096813101f6) (w 0x19e3b98b730d8d 0x133454080230aed 0xe240b185f1028a 0xa3414b809f0936)) (q (w 0x135c16280630b16 0xa2414182f5086a 0x4d401981170016 0xd741a740238032) (w 0x74012802f0216 0x10e401980f700aa 0x29c16a813500c6 0xf242ff401d8032))) (q (q (w 0x11c407a803106b2 0x741368bb90356 0x24b40268819081e 0x29c04d80630b76) (w 0xbf440d828f084a 0x3a40b681f1030e 0x8c00c81350066 0x760198153003e)) (q (w 0x11bc636836f149d 0x64037801c803f 0x53c030800a803b 0x960f680f48017) (w 0xbe04d840b08a6 0x15c426d82650cf9 0x141c288802b10da 0xf0c05480eb03de)))) (q (q (q (w 0x103c0b18183044e 0x169c579886c8063 0x16f41e180558ca6 0xc413c80ed0b3e) (w 0x934125840f005e 0x18c019818705fa 0x1542de402f8032 0xb8413c83890b3e)) (q (w 0x11c4017815505ea 0x2c01981830b7e 0x18c0b1801d029e 0x11dc061402f8032) (w 0xbc031804c8063 0x6400e814f0062 0x2140258154805f 0x5b401780bb139e))) (q (q (w 0x6400e814f0062 0xf0c1cc80b0805f 0x12e17e824b081e 0x12c02d82511005) (w 0x21b4539826b0aee 0x1b5c23884db07fe 0x161402681831772 0xc4019816300c6)) (q (w 0x6400e814f0016 0xbf4162400b805e 0x2c05d808501aa 0x6400e814f0062) (w 0x212005c03302a6 0x1bc005402f8062 0x2ad450a400b8032 0x4c408f80fb037e))))) (q (q (q (q (w 0x2494140404b825a 0x19f43e681f304ca 0x13643684db0946 0x2c02ac06f0095) (w 0x1a2a005c019003a 0x54a00ec40700ba 0x2da005c0330016 0x59400c814f0046)) (q (w 0x15402740238016 0xcc005802302a6 0x2e01985c70032 0x89a00cc2f50019) (w 0x2043a4402381de 0x13e0f8813e8067 0x285461c83ab06e1 0x961b6802480ab))) (q (q (w 0x56a02dc2230015 0x2a030c15d043e 0x2b1c186804f066e 0x15b4079839e80c7) (w 0x1f22034c00b04b2 0xc3403486df009e 0x13e0058ac704b2 0x1d2c377871500c1)) (q (w 0x1a628b804f0016 0x244065831d0221 0xd2c03f834704aa 0x9240db821b0076) (w 0x308c034815f0f46 0x1c543ca86ef0e96 0xee00585db009e 0x18c37d87450a99)))) (q (q (q (w 0x18e12c8246809f 0x13e02786450dbd 0x1a613e82d70591 0x1bbc38a851700c1) (w 0x6dc06080bc80db 0x1a4036815f0f46 0x1e543a587af1846 0x2c01d804f0e2a)) (q (w 0x293432285d68077 0x107a01dc03b0016 0xd241288b4b0106 0x132418684350016) (w 0x2a027c03b0a92 0x13b4088406d8382 0x244065825514de 0x1a40ae8abd00c2))) (q (q (w 0x1b60368c110326 0x13c379874f0016 0x1241288c14809f 0x15241b282bd06c6) (w 0x2c11f820d012e 0xf4c0f38c5a80df 0x9244fa85230386 0x2bec1b983dc80fb)) (q (w 0x94c03e8241148a 0x12404783b704aa 0x1d24003815b02ba 0x1b437d80d31322) (w 0x3122024c5db0ac2 0x12436f806d80a6 0x10d4005804f00de 0x177c03040498076))))))))) (q (q (q (q (q (q (q (q (w 0x18628b800b009f 0xd40ab406f8de6 0x1bc3a740358492 0x7f40ba8b1480df) (w 0x304404880cb03ba 0x704280815d157a 0x1c7462587a700ff 0x1d3c379800b0ac2)) (q (w 0x31ea037c03b00de 0xe8c1fa86e513b6 0x7c4609853507fe 0x18455e8c1104a2) (w 0x1bc02484350016 0x138403f40618076 0x13e2b085df009e 0x7d40e2407f8016))) (q (q (w 0x20655e8c1103ba 0x2e5c4208383119e 0x1ba437686f51012 0x2c030807f0db2) (w 0x18601d80490ac2 0xfdc1b5801708b5 0x7dc128858107fe 0x1d140ae815b011e)) (q (w 0x1a1459c87410df6 0x8344308b23094e 0x1b7c3a286fb0ac2 0x164410582a080ff) (w 0x1d1410e82610b56 0x1bec0e180010c6e 0x295c128839e8003 0x2163a286fb10c2)))) (q (q (q (w 0xe0c0ee81750901 0x29145378247002e 0x22c00080848117 0x5740ad8091076e) (w 0x26443a886fb0ac2 0x1b7c3a8807f0e92 0x2c024806f00c2 0xb32000c03b086a)) (q (w 0x2c0e080cf05e6 0x82024c0010bae 0x20946008ba506da 0x83450e842b012e) (w 0x1a40404021886a 0x1bb45cb8a450706 0x1b6437481c10042 0x2c00085d70092))) (q (q (w 0xbd2000c03b0ac2 0x1914377402183e2 0x1b7c2a6874a8077 0xea024c6fb0e8a) (w 0xee00580491222 0x8600580210f91 0xbd4024c1f11821 0x7da030c00b0002)) (q (w 0x1be00586df0e8a 0x1fe227835b0525 0x25ec03f88d10e81 0x3fc01b87430d82) (w 0x2c0e18261046e 0xd43a286fb086a 0x145c0ae815b011e 0x1ccc12986270016))))) (q (q (q (q (w 0xa7403782510f72 0x1d1437d803b0002 0x1d3c00580610dbe 0x7c41d2403580c2) (w 0x18655e800a806f 0x202412a8253162d 0x18402786d90dd2 0xec2b08001053a)) (q (w 0xee00581c1006a 0x7f40fa809104c1 0xa74122824702ba 0x13e3a486df0e8a) (w 0x5ac13080170a09 0x5740ad8091076e 0x1d2402782530f72 0x1bec3a286df1322))) (q (q (w 0xa7400580350076 0x842eb40178002 0x17ea010c001002e 0x5c2eb800b0382) (w 0x1441b682e6806b 0x300407e80b30de6 0x19fc16680bb14fe 0xd40e082570686)) (q (w 0x175c0b280010016 0x253c000c021002e 0x1b9c4ec8492802f 0x3ec29a89db0746) (w 0x2c02484350002 0x7c41e585348043 0x8437284351822 0x11ba010c0170016)))) (q (q (q (w 0x8403c403584ce 0x52010c00101f6 0x212c0f881bb074a 0xd3200ac4350016) (w 0x212c2a487e50376 0x834624403b86ca 0x5c0e080630dde 0x5e01084350016)) (q (w 0x5c00086650dbd 0x91c12c8080802f 0x29145cb838300d2 0x1b6437486ed0382) (w 0x5c0058001129e 0x5e00080fb00f2 0x5a010c0950425 0x49400540498b8e))) (q (q (w 0x295400b404f8092 0x1532027c04f00a3 0x11e005804701e6 0x11e02380490f59) (w 0x2952030c0f70bd9 0x22a023c017008e 0x13841db807d0482 0xd1a034c5df011e)) (q (w 0x94c12a82dd1212 0xf2c3f2406f8226 0x20a03cc4350f6a 0x212c01d8365006e) (w 0x12402380790f02 0x1a201bc00b086a 0x1e743d3839f04a6 0x15842ef815b02ba)))))) (q (q (q (q (q (w 0x12402380370016 0x23c1b7812e806f 0x1732034c517090a 0x2c6406d87310022) (w 0x1e341f1879d0bb6 0x177c3ce839f00d2 0x5740ad808f01f6 0xd1a008c77f0016)) (q (w 0xc7c31c85910416 0x70c130816b0b56 0xe7c1db82530116 0x177c3ce87a71896) (w 0x440ae815b011e 0x5c0058049006e 0x4602880470ac2 0x4c01bc2ff04e5))) (q (q (w 0x22f43da40478016 0xe1416840518f1a 0x136c2168a1508e6 0x1a63c68b1900a2) (w 0x73446a8ac10019 0x1dc09b8217083a 0xefc07089db0336 0x21240b4820d0016)) (q (w 0x1b540818c38801b 0xe8c0cd80af0f1a 0x5a442487e51096 0xacc0344077886a) (w 0x145c00680770f6a 0x12421a804f07de 0x19aa006c0170022 0x11e0098047026e)))) (q (q (q (w 0x10c13c84910081 0x10e3d3878d134e 0x2c643c683f901b5 0x5a402381690086) (w 0x5c005804f001a 0x5c52a80490022 0x160a008c173001b 0x3ec09586e709a2)) (q (w 0x309c2e38000802f 0x440068c01002e 0x409181d6802f 0x5c0088c010b8e) (w 0x44379800d104a 0x360cd82c48003 0x460b1801b00f5 0x5e005805704b5))) (q (q (w 0xc002829b0409 0xc340f882808087 0xac12c8ac7048a 0x10c000800b002e) (w 0x17402540438016 0x10c024c135008f 0xc345fa40438002 0x2a027c29b029a)) (q (w 0x24002806980f6 0x32027c00b009e 0x4fa03bc00100ba 0x1f6186807993e2) (w 0xae0158259158e 0x400582af00ee 0x10e030804280ef 0x4021804900ed))))) (q (q (q (q (w 0x1264f882c48087 0x2c1578069000a 0x18402740778002 0x2c021887b00ee) (w 0x9140f8804c809f 0x21ec0278135023e 0x171c000800b0086 0xa6c0d782188087)) (q (w 0x32026c273058a 0x2c000802b00ae 0x1a2027c00100ba 0x9140f882c50012) (w 0x186005804f10f6 0x184002887b0091 0x2c9a027c00b009e 0x1b5c0648ac70b0e))) (q (q (w 0x13c07d8135023e 0x171c02180010016 0xabc0d6855a8087 0x4005800d058a) (w 0x1c4000800b0056 0x10e02180010057 0x2025c1350095 0x19140d9404f80ba)) (q (w 0x1f3450a878880c3 0x12c027806080d3 0x409a811f00d2 0x171c005804301f6) (w 0x13e0f882c48087 0x1a42024c2590091 0x12432b818100ae 0x1860b281630036)))) (q (q (q (w 0x59403081bd0329 0x18602180010016 0x1945e680d5001d 0x11c30c407780d6) (w 0x182023c135023e 0x10c00080470b8e 0x2412e807a8087 0xac021805a80c3)) (q (w 0x104c34a402b8002 0x98c0a1806900ba 0xac07d8135023e 0x35a015c0430002) (w 0x2fd2034c02b0086 0x1a402e887b00fa 0x50a034c0010016 0x4b4335805d10da))) (q (q (w 0x1a409a811f0262 0x19ac0b480430002 0xac0348131025a 0x2782015c0430002) (w 0x28415f83a31142 0x2c11d800d00c2 0x59402381630036 0x122034c0010056)) (q (w 0x1a42b18a4b01aa 0x58c05d80430016 0xac000804702ca 0x652021c0430f5a) (w 0x1a60b2804994fa 0x6c03480770085 0x594000804702c6 0x1142da402b8056))))))) (q (q (q (q (q (q (w 0x1a3a021c2c5001a 0x91412b8689168a 0x15c02780338066 0x2c021800d055e) (w 0x7ac21440438002 0x152442583d5041e 0xd43954045845a 0x7c6368461149e)) (q (w 0x25bc00c401f8176 0x17fc2c0857f0a22 0x1140c28089010e 0x2c1568855041a) (w 0x24005807b02c6 0xab442a84d7003e 0x4015804300c2 0x13dc24740198016))) (q (q (w 0x100c4af842d0952 0x1aa435586b701a2 0xbc558869d0d46 0x21541b2801f8062) (w 0x1a8c5a286ae805f 0x7a018c59f0062 0xbc0188279040a 0x23403080190566)) (q (w 0x400580430012 0xabc00640198056 0x1094145400d8002 0x10aa00fc4a30782) (w 0xe9442340198032 0x25ec0f8800b00ba 0xac2da852710aa 0x400c8005058a)))) (q (q (q (w 0x2abc5aa8c1a805f 0x17403982491046 0x2c42a802f06ca 0x1416281f10056) (w 0x13421580010032 0x6400280030016 0x9b404481ea8033 0x734117818d0786)) (q (w 0x37c1a9806105f2 0x19ac17f825f0836 0x1a22017c5c70016 0x2efc3bf403191a2) (w 0x1742da83a30062 0x171c099802f000a 0xbe00c802b0002 0xc601781670031))) (q (q (w 0x17449184e706c9 0x42e3802f0062 0x1592017c0190056 0x2c018c2ad0476) (w 0x269c3454035805e 0x171c2cf87a7080e 0x9cc13c859f0ca6 0x2c0b3800300ba)) (q (w 0x6401780350002 0x6ac0e7893c8033 0xcec1ac848312ca 0x5140c681d3099a) (w 0x10e404d81631022 0xefc56d821700ca 0x7a2017c877013a 0xb45a58419061a))))) (q (q (q (q (w 0x2c292843700ca 0x4015801907de 0xd64928078805b 0x10b41ff812911a9) (w 0x1a5c34582ab06b6 0xd41288257089e 0xb4005848300ca 0xac00c800d005e)) (q (w 0x19434a400d8002 0x2c006803504ae 0x403880190002 0x273c102400d8032) (w 0x64000806b0016 0x11fc003402d801a 0x90c1cb818d0856 0x632021c02b07de))) (q (q (w 0x115405582ef06da 0x1c2e985cf0736 0x86409f400787de 0x1c5a5830d0922) (w 0x58c12d81df0086 0x2c032802d00d6 0x3401580190002 0x15c4e78272800f)) (q (w 0x71a016c0010016 0x38c0b0806b04ea 0x2404f82728087 0x34016800b0086) (w 0x632004c0010032 0x116425e85d5004a 0xfec21580751266 0x26415f828b111e)))) (q (q (q (w 0x2c026827303be 0x1ac003800d0056 0x64004806502c6 0x95c32140078002) (w 0x2c139803504f2 0x340358065000e 0x132003c0010032 0x340038003000a)) (q (w 0xbc06d40078016 0x42e3806b0cd6 0x1ac01b40098056 0x1c000800b0012) (w 0x400c80710032 0xec1f38674800f 0x19040c780ad0fd6 0x9a4382819f156a))) (q (q (w 0x47c09880fb037e 0x1b22004c135025a 0x1c1c3c7800d815a 0xacc00a86d7142a) (w 0x4d408f80fb0056 0x1e3200ac001000e 0x10415884a3142a 0x14c02e8b4b061a)) (q (w 0xfc3a440199276 0x963a086c10e86 0xb5c3dc820302f9 0x17a016c3470692) (w 0xb4186827f034a 0x16fc238847508e6 0x64033836700ba 0xcc0f882b3004a)))))) (q (q (q (q (q (w 0x154006401980ba 0xd9c00c86d713de 0x2400a82b300ce 0x47c07d802b0016) (w 0x40038135025a 0x285400e80668013 0x133c01c400d89b6 0x342e380158286)) (q (w 0x47c07d80090096 0x260008007026a 0x1c02580710001 0x6f2003c0090002) (w 0x30442eb40098306 0x273c0aa81f11786 0x6c00584351092 0x4003816502c6))) (q (q (w 0x6654a8b12801b 0x43c0308b45149d 0x2ec2eb801900ae 0x1240b281630036) (w 0x3408d803106ee 0x400581630176 0x4023800702ca 0x24007400d800e)) (q (w 0x6c0328619179a 0x260b2806b02c6 0x47c30c805d05f5 0x1c006800f8012) (w 0x66c0aa40018002 0x19d402c87ea800f 0x54a006c12d0262 0x417140198002)))) (q (q (q (w 0x1a8c03787508037 0x1bc51f401d8e8a 0xae37486d90dea 0x1f2c015806d0ddd) (w 0x1a6c37286df05b6 0xb8c0058ba51592 0x1413d402b8002 0x2f3408f80570666)) (q (w 0x16000800b1812 0xb600c819500b5 0xa5460488b310a5 0x6452580010042) (w 0x860158135005a 0xb1c36e8c091261 0x41b283f1053e 0x7c26c402f8056))) (q (q (w 0xac00c8a4b032a 0x1d0400e834a803f 0x8400f85d70df6 0x7600580191072) (w 0x20e4017819500a1 0x7401680191496 0x6400f874e803b 0x9e462e82ca803f)) (q (w 0x14c1a3830d0082 0x7c3a780510016 0x20e4525801d000a 0x6c015802d0032) (w 0x6e488845e800b 0xb8c53f862b0de5 0x7600c8a4b0002 0x6400e801b0de5))))) (q (q (q (q (w 0x6e5d2800105c6 0x1ad434a825711f5 0x6400d800b00ca 0xb8c00c874f000a) (w 0x47c604401d8002 0x1400d801d0012 0xb8c00c83de800b 0x2afc03140098002)) (q (w 0x309a00dc0190016 0xb3a004c0090032 0x1c413d401d957e 0x60c13840138026) (w 0x2c09a8012803f 0x15c13d40138002 0x4c409a84ac8043 0xfac2f8852e8057))) (q (q (w 0x8541e28667022a 0xbda016c2870576 0x1eb2017c0050306 0x1200dc0190036) (w 0x474003401f803e 0x174000802b00ae 0x82003c00504ba 0x174000800b026a)) (q (w 0x1c1455a83e68057 0x3ec09881bf0cea 0x97402e802f002e 0x5e004802b000a) (w 0x1c00b800d0041 0x2402e80010016 0x9a003c00900ca 0x9dc23c81a301b2)))) (q (q (q (w 0x17d417680b90466 0x10ec0a38023071e 0x4d4445802d052a 0xbc00280010016) (w 0xe42006c5490012 0xa7c42985c116a2 0x15241bc800d06ca 0x240008153005e)) (q (w 0xd2419286d4801b 0xa1a00bc69504ae 0x60c008884907e2 0x340398017023e) (w 0x24002800102a6 0x1600580070036 0x2552006c0cd0015 0x16fc3c6801508c6))) (q (q (w 0x9408e801d0f4e 0x4f407d813104f2 0x340f88207027e 0xbc3bf8b4b061a) (w 0x2c00380090002 0x2cba002c019000a 0x145a5830d003e 0x1c004800b0032)) (q (w 0x214c2048028800b 0x30aa006c0010016 0x74c00685c10bde 0x54c01780070016) (w 0x2400d80050002 0x23344fb85f6801b 0x104154842f0006 0x50c02983ff0ab6)))))))) (q (q (w 0x2c00081530e9e 0x340098b4b061a 0x4005802f02a6 0x6c00280070012) (w 0x1b5419287b48007 0x54c5a5830d003e 0x24000800b0006 0xf1c0aa4003800e)) (q (w 0x58c00880bb007a 0x175c007811f0382 0x1c001861902ca 0x417180090016) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h43 h48 h51 h55 h59 h60 h61 h71 h95 h96 h97 h112 h123
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1044,(R u48 Z2013 48),Z3321⟩,⟨(R (R Z378 u7 7) u136 136),Z1247,(R (R Z2270 u107 107) u112 112),Z3899⟩,⟨Z621,Z1490,(R (R (R (R u51 Z2616 51) u55 55) u59 59) u179 179),Z3986⟩,⟨(R u48 (R u32 Z797 32) 48),(R u34 Z1801 34),(R (R Z2910 u119 119) u128 128),Z4113⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1081 18),Z2056,Z3489⟩,⟨(R u65 Z447 65),(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3922⟩,⟨Z648,(R u32 Z1514 32),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4015⟩,⟨(R u18 (R Z900 u2 2) 18),Z1850,(R u123 Z2953 123),Z4152⟩⟩,⟨⟨(R u65 Z237 65),Z1130,Z2117,Z3613⟩,⟨(R u43 Z519 43),Z1343,Z2364,Z3944⟩,⟨(R Z695 u142 142),(R u32 Z1620 32),Z2762,Z4038⟩,⟨(R u51 Z935 51),Z1893,Z3016,(R u51 Z935 51)⟩⟩,⟨⟨(R u71 Z333 71),(R u32 Z1199 32),(R u43 Z2172 43),Z3800⟩,⟨Z555,(R Z1418 u60 60),(R u51 Z2499 51),Z3965⟩,⟨(R u71 Z755 71),(R u98 Z1740 98),Z2859,(R Z4063 u60 60)⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z3197,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1053,Z2021,Z3328⟩,⟨(R u71 Z388 71),Z1256,Z2283,Z3906⟩,⟨Z631,(R Z1498 u125 125),(R u51 Z2653 51),Z3998⟩,⟨Z814,(R u34 Z1813 34),Z2921,Z4129⟩⟩,⟨⟨Z184,(R u18 Z1089 18),(R u43 Z2067 43),Z3496⟩,⟨Z455,(R u18 Z1303 18),(R u48 Z2332 48),Z3928⟩,⟨Z653,Z1532,Z2745,Z4020⟩,⟨(R u82 Z906 82),Z1860,Z2971,Z4161⟩⟩,⟨⟨(R Z272 u2 2),(R (R (R (R Z1155 u7 7) u31 31) u55 55) u151 151),(R u34 Z2131 34),Z3639⟩,⟨(R u43 Z528 43),(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2376 u112 112),Z3951⟩,⟨Z717,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2781,Z4045⟩,⟨Z949,(R Z1901 u97 97),(R u127 (R u123 Z3057 123) 127),Z949⟩⟩,⟨⟨(R u71 Z340 71),Z1211,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3817⟩,⟨Z574,Z1440,Z2541,Z3973⟩,⟨(R u48 Z781 48),(R u43 Z1751 43),Z2878,Z4088⟩,⟨(R u82 Z1008 82),(R u98 Z1948 98),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨Z88,Z1064,(R u48 Z2029 48),Z3380⟩,⟨(R u1 Z420 1),Z1268,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3914⟩,⟨Z637,(R u32 Z1502 32),Z2691,Z4007⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1828 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4143⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1109 82),(R u43 Z2080 43),Z3545⟩,⟨Z488,(R u82 Z1323 82),(R u48 Z2342 48),Z3936⟩,⟨Z658,Z1536,(R (R Z2750 u119 119) u125 125),Z4027⟩,⟨(R u82 Z912 82),Z1872,Z2992,(R Z4165 u60 60)⟩⟩,⟨⟨Z288,Z1182,(R u98 Z2148 98),Z3697⟩,⟨(R u43 Z532 43),(R u123 Z1371 123),(R u48 Z2448 48),Z3957⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),Z2788,Z4049⟩,⟨Z970,(R u34 Z1910 34),(R u123 Z3101 123),Z970⟩⟩,⟨⟨(R u71 Z344 71),Z1218,Z2223,Z3848⟩,⟨Z613,Z1455,(R u34 (R u18 Z2561 18) 34),Z3978⟩,⟨(R u48 Z786 48),(R u43 Z1764 43),(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4099 u60 60)⟩,⟨Z1023,Z1959,Z3223,Z1023⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1072,Z2043,Z3445⟩,⟨(R u65 Z440 65),Z1283,(R (R Z2323 u111 111) u125 125),Z3918⟩,⟨Z643,Z1509,Z2710,Z4011⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),(R u123 Z2941 123),Z4147⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1120 82),Z2097,Z3560⟩,⟨(R Z510 u66 66),(R u82 Z1331 82),Z2354,Z3940⟩,⟨Z664,(R Z1548 u96 96),Z2755,(R Z4032 u60 60)⟩,⟨Z922,Z1880,Z3004,Z922⟩⟩,⟨⟨(R u71 Z329 71),(R u32 Z1191 32),(R u98 Z2160 98),Z3765⟩,⟨Z543,(R u32 Z1399 32),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3961⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u98 Z1735 98),Z2800,Z4058⟩,⟨(R u18 Z974 18),(R u34 Z1918 34),(R Z3123 u128 128),(R u18 Z974 18)⟩⟩,⟨⟨(R u71 Z348 71),Z1235,(R u48 Z2236 48),Z3868⟩,⟨Z617,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u98 (R u82 Z2587 82) 98),Z3982⟩,⟨(R u48 Z792 48),(R (R Z1795 u97 97) u115 115),(R (R Z2906 u119 119) u128 128),Z4109⟩,⟨Z1037,(R (R (R (R Z1984 u7 7) u47 47) u55 55) u167 167),(R (R Z3227 u125 125) u128 128),Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1046,(R u48 Z2016 48),Z3323⟩,⟨(R u71 Z380 71),Z1248,(R (R Z2271 u107 107) u112 112),Z3900⟩,⟨Z622,(R (R Z1495 u95 95) u125 125),(R (R (R (R u51 Z2619 51) u55 55) u59 59) u179 179),Z3993⟩,⟨Z804,(R u34 Z1802 34),(R Z2911 u128 128),Z4125⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1083 18),(R Z2059 u112 112),Z3491⟩,⟨(R u65 Z449 65),(R u18 Z1297 18),Z2329,Z3923⟩,⟨Z650,(R u32 Z1515 32),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4016⟩,⟨(R u82 Z901 82),Z1852,Z2958,Z4158⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1151 u31 31) u55 55) u151 151),(R u34 Z2119 34),Z3632⟩,⟨(R u43 Z522 43),Z1344,Z2365,Z3945⟩,⟨(R Z697 u142 142),(R u32 Z1623 32),Z2776,Z4040⟩,⟨(R u51 Z936 51),Z1894,Z3017,(R u51 Z936 51)⟩⟩,⟨⟨(R u71 Z334 71),(R u32 Z1200 32),(R u43 Z2174 43),Z3810⟩,⟨(R Z562 u107 107),Z1423,Z2513,Z3967⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1742 98),Z2871,Z4064⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),(R (R (R Z3198 u61 61) u64 64) u190 190),(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1057,(R u48 Z2025 48),Z3353⟩,⟨Z405,Z1262,Z2285,Z3908⟩,⟨Z632,(R (R Z1499 u95 95) u125 125),(R u51 Z2654 51),Z4002⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1814 34),Z2922,Z4130⟩⟩,⟨⟨Z185,(R u18 Z1094 18),Z2070,Z3517⟩,⟨Z478,(R u18 Z1306 18),(R u48 Z2333 48),Z3930⟩,⟨Z654,Z1533,(R (R Z2747 u119 119) u125 125),Z4022⟩,⟨(R u82 Z907 82),Z1866,Z2972,Z4162⟩⟩,⟨⟨Z275,(R u71 Z1158 71),(R u34 Z2132 34),Z3641⟩,⟨Z529,(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2377 u112 112),Z3953⟩,⟨Z718,(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),Z2782,Z4046⟩,⟨Z960,(R Z1903 u97 97),(R u123 (R (R Z3068 u107 107) u115 115) 123),Z960⟩⟩,⟨⟨(R u71 Z341 71),Z1212,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3823⟩,⟨Z602,(R Z1441 u96 96),(R u34 (R u18 Z2551 18) 34),Z3974⟩,⟨(R u32 Z783 32),(R u51 Z1752 51),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4093⟩,⟨(R u82 Z1009 82),(R u98 Z1950 98),Z3220,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1065,(R u48 Z2031 48),Z3417⟩,⟨(R u1 Z421 1),Z1273,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3915⟩,⟨Z638,(R u32 Z1503 32),Z2692,Z4008⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1829 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4144⟩⟩,⟨⟨Z194,(R u82 Z1113 82),Z2083,Z3546⟩,⟨Z497,(R u82 Z1325 82),(R u48 Z2343 48),Z3937⟩,⟨Z659,Z1545,(R Z2751 u125 125),Z4029⟩,⟨(R u82 Z914 82),Z1874,Z2997,Z4166⟩⟩,⟨⟨Z293,(R u32 Z1184 32),(R u98 Z2151 98),Z3745⟩,⟨Z533,(R Z1388 u95 95),(R u48 Z2450 48),Z3958⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),Z2793,Z4053⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),(R u123 Z3105 123),(R u18 Z971 18)⟩⟩,⟨⟨(R u71 Z345 71),Z1224,(R u48 (R u43 Z2224 43) 48),Z3849⟩,⟨Z614,Z1464,(R u98 (R u82 Z2577 82) 98),(R Z3979 u60 60)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u51 Z1765 51),Z2897,Z4104⟩,⟨Z1025,(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R Z3224 u125 125) u128 128),Z1025⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1074,Z2044,Z3446⟩,⟨(R u65 Z441 65),Z1285,(R (R Z2325 u111 111) u125 125),Z3919⟩,⟨Z645,Z1510,Z2719,Z4012⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R u123 Z2942 123),Z4148⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u82 Z1121 82),Z2109,Z3582⟩,⟨Z512,(R u82 Z1332 82),Z2361,Z3941⟩,⟨Z671,(R Z1552 u96 96),Z2756,Z4033⟩,⟨(R u51 Z924 51),Z1881,Z3010,(R u51 Z924 51)⟩⟩,⟨⟨(R u71 Z330 71),Z1192,(R u98 Z2161 98),Z3793⟩,⟨Z544,(R u32 Z1400 32),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3962⟩,⟨(R (R (R (R Z748 u7 7) u31 31) u47 47) u143 143),(R u98 Z1736 98),Z2802,Z4060⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),Z3177,(R u18 Z981 18)⟩⟩,⟨⟨(R u71 Z349 71),Z1236,(R u48 Z2241 48),Z3895⟩,⟨Z618,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u51 Z2597 51),Z3983⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z1796 u97 97) u107 107) u115 115),(R (R Z2907 u119 119) u128 128),Z4110⟩,⟨Z1038,(R u71 Z1988 71),(R Z3228 u125 125),Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1048,(R u48 Z2019 48),Z3325⟩,⟨(R u71 Z384 71),Z1251,Z2276,Z3901⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),(R (R (R (R u51 Z2620 51) u55 55) u59 59) u179 179),Z3994⟩,⟨Z805,(R u34 Z1810 34),Z2912,Z4126⟩⟩,⟨⟨Z172,(R u18 Z1087 18),Z2064,Z3493⟩,⟨(R u65 Z450 65),(R u18 Z1299 18),(R u48 Z2330 48),Z3924⟩,⟨Z651,(R u32 Z1516 32),Z2732,Z4017⟩,⟨(R u82 Z902 82),Z1854,(R Z2963 u125 125),Z4159⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z1153 u7 7) u31 31) u55 55) u151 151),(R u34 Z2125 34),Z3635⟩,⟨Z524,Z1349,Z2374,Z3947⟩,⟨Z713,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2778,Z4042⟩,⟨(R u51 Z937 51),Z1898,(R u127 (R u123 Z3045 123) 127),(R u51 Z937 51)⟩⟩,⟨⟨(R u71 Z335 71),(R u32 Z1202 32),(R u43 Z2179 43),Z3813⟩,⟨(R Z564 u107 107),Z1428,(R (R Z2537 u97 97) u115 115),Z3969⟩,⟨Z777,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2872,Z4079⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1058,(R u48 Z2026 48),Z3372⟩,⟨Z406,Z1264,Z2294,Z3911⟩,⟨Z633,Z1500,(R Z2673 u60 60),Z4003⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1826 98),Z2932,(R Z4131 u60 60)⟩⟩,⟨⟨Z186,(R u82 Z1103 82),(R u43 Z2076 43),Z3521⟩,⟨(R Z483 u2 2),(R u82 Z1316 82),Z2339,Z3932⟩,⟨Z656,Z1534,(R (R Z2748 u119 119) u125 125),Z4024⟩,⟨(R u82 Z909 82),Z1867,(R Z2989 u60 60),(R Z4163 u60 60)⟩⟩,⟨⟨Z283,(R u71 Z1167 71),(R u34 Z2134 34),Z3661⟩,⟨(R u43 Z530 43),(R (R (R Z1366 u31 31) u59 59) u155 155),(R Z2381 u112 112),Z3954⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),Z2783,Z4047⟩,⟨(R Z966 u115 115),Z1905,(R u123 Z3099 123),(R Z966 u115 115)⟩⟩,⟨⟨(R u71 Z342 71),Z1214,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3842⟩,⟨Z606,Z1447,(R u34 (R u18 Z2557 18) 34),Z3976⟩,⟨(R u48 Z784 48),(R u51 (R u43 Z1754 43) 51),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4095⟩,⟨(R u82 Z1012 82),Z1955,Z3221,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1069,Z2040,Z3422⟩,⟨(R u1 Z424 1),Z1274,(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z3916 u60 60)⟩,⟨Z639,(R u32 Z1504 32),(R Z2697 u115 115),Z4009⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4145⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1115 82),Z2089,Z3553⟩,⟨Z498,(R u82 Z1328 82),(R u48 Z2344 48),(R Z3938 u60 60)⟩,⟨Z660,Z1546,(R (R Z2752 u119 119) u125 125),Z4030⟩,⟨(R u82 (R Z916 u66 66) 82),Z1875,Z2998,(R Z4167 u60 60)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1187 32),(R u98 Z2154 98),Z3749⟩,⟨Z539,Z1394,(R u48 Z2453 48),(R Z3959 u60 60)⟩,⟨Z724,(R u34 Z1715 34),Z2794,Z4055⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R u123 Z3106 123),(R u18 Z972 18)⟩⟩,⟨⟨(R u71 Z346 71),Z1227,(R u48 (R u43 Z2228 43) 48),Z3854⟩,⟨Z615,(R (R (R Z1469 u31 31) u61 61) u157 157),(R u98 (R u82 Z2583 82) 98),Z3980⟩,⟨(R u32 Z789 32),(R u51 (R u43 Z1766 43) 51),Z2898,Z4106⟩,⟨Z1027,(R (R (R (R Z1982 u7 7) u47 47) u55 55) u167 167),(R (R Z3225 u125 125) u128 128),Z1027⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1076,Z2047,Z3447⟩,⟨(R u65 Z443 65),Z1288,(R (R Z2326 u111 111) u125 125),Z3920⟩,⟨Z646,(R u32 Z1512 32),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4013 u60 60)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1840 98),Z2948,(R Z4149 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1126,(R (R Z2111 u97 97) u107 107),Z3585⟩,⟨Z517,Z1337,Z2362,Z3942⟩,⟨Z680,(R u32 Z1617 32),Z2757,Z4034⟩,⟨(R u51 Z926 51),Z1886,Z3013,(R u51 Z926 51)⟩⟩,⟨⟨(R u71 Z331 71),(R u32 Z1196 32),(R u98 Z2163 98),Z3794⟩,⟨Z546,(R u32 Z1406 32),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3963⟩,⟨(R (R (R (R Z749 u7 7) u31 31) u47 47) u143 143),(R u98 Z1737 98),Z2804,Z4061⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z3194,(R u18 Z983 18)⟩⟩,⟨⟨Z353,Z1239,Z2265,Z3896⟩,⟨Z619,Z1478,(R u51 Z2610 51),Z3984⟩,⟨(R u48 Z795 48),Z1799,(R Z2908 u119 119),Z4111⟩,⟨Z1039,(R (R Z2005 u111 111) u119 119),Z3317,Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1051,(R u48 Z2020 48),Z3327⟩,⟨(R u71 Z387 71),Z1254,Z2281,Z3902⟩,⟨Z630,(R (R Z1497 u95 95) u125 125),Z2647,Z3997⟩,⟨Z808,(R u34 Z1811 34),Z2920,Z4128⟩⟩,⟨⟨Z176,(R u18 Z1088 18),(R u43 Z2065 43),Z3495⟩,⟨(R u65 Z452 65),(R u18 Z1302 18),(R u48 Z2331 48),Z3926⟩,⟨Z652,Z1525,Z2736,Z4018⟩,⟨(R u82 Z903 82),Z1855,Z2965,(R Z4160 u60 60)⟩⟩,⟨⟨(R Z270 u2 2),(R (R (R (R Z1154 u7 7) u31 31) u55 55) u151 151),(R u34 Z2128 34),Z3637⟩,⟨(R u43 Z525 43),Z1355,Z2375,Z3949⟩,⟨Z716,(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2779,Z4043⟩,⟨Z948,(R Z1900 u97 97),(R u127 (R u123 Z3051 123) 127),Z948⟩⟩,⟨⟨(R u71 Z336 71),Z1205,(R u43 Z2185 43),Z3816⟩,⟨Z565,Z1436,(R (R Z2538 u97 97) u115 115),Z3971⟩,⟨(R u32 Z780 32),Z1746,Z2875,Z4083⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1063,(R u48 Z2028 48),Z3375⟩,⟨(R u1 Z417 1),Z1267,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3913⟩,⟨Z634,(R u32 Z1501 32),Z2690,Z4004⟩,⟨Z830,(R u98 Z1827 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4132⟩⟩,⟨⟨Z187,(R u82 Z1107 82),(R u43 Z2077 43),Z3524⟩,⟨Z486,(R u82 Z1319 82),(R u48 Z2341 48),Z3935⟩,⟨Z657,Z1535,(R Z2749 u119 119),Z4026⟩,⟨(R u82 Z910 82),Z1868,(R Z2991 u60 60),Z4164⟩⟩,⟨⟨Z287,(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3665⟩,⟨(R u43 Z531 43),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u48 Z2446 48),Z3956⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),Z2787,(R Z4048 u60 60)⟩,⟨(R Z967 u115 115),(R u34 Z1906 34),(R u123 Z3100 123),(R Z967 u115 115)⟩⟩,⟨⟨(R u71 Z343 71),Z1215,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3847⟩,⟨Z612,Z1452,(R u34 (R u18 Z2560 18) 34),Z3977⟩,⟨(R u32 Z785 32),(R u51 (R u43 Z1763 43) 51),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4097⟩,⟨Z1021,Z1958,Z3222,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1070,Z2041,Z3441⟩,⟨(R u65 Z434 65),Z1280,Z2311,Z3917⟩,⟨Z640,Z1507,Z2700,Z4010⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R u123 Z2940 123),Z4146⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1119 82),Z2096,Z3559⟩,⟨Z501,(R u82 Z1329 82),(R u48 Z2345 48),Z3939⟩,⟨Z663,(R Z1547 u96 96),Z2753,Z4031⟩,⟨Z917,Z1877,Z3003,Z917⟩⟩,⟨⟨(R u71 Z328 71),(R u32 Z1190 32),(R u98 Z2157 98),Z3756⟩,⟨Z541,(R u32 Z1395 32),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3960⟩,⟨Z725,(R u34 (R Z1729 u2 2) 34),Z2795,Z4057⟩,⟨(R u18 Z973 18),(R u34 Z1917 34),Z3111,(R u18 Z973 18)⟩⟩,⟨⟨(R u71 Z347 71),(R Z1229 u96 96),(R u48 (R u43 Z2230 43) 48),Z3866⟩,⟨Z616,(R (R (R Z1470 u31 31) u61 61) u157 157),(R u98 (R u82 Z2586 82) 98),Z3981⟩,⟨(R u32 Z791 32),Z1779,Z2901,Z4107⟩,⟨Z1032,(R (R (R (R Z1983 u7 7) u47 47) u55 55) u167 167),(R (R Z3226 u125 125) u128 128),Z1032⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u18 Z1077 18),Z2053,Z3488⟩,⟨(R u65 Z446 65),(R u18 Z1290 18),(R Z2327 u125 125),Z3921⟩,⟨Z647,(R u32 Z1513 32),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4014 u60 60)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),(R u123 Z2952 123),(R Z4150 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1129,(R (R Z2114 u97 97) u107 107),Z3602⟩,⟨Z518,Z1341,Z2363,Z3943⟩,⟨(R Z694 u142 142),(R u32 Z1618 32),Z2761,Z4036⟩,⟨Z934,Z1892,Z3015,Z934⟩⟩,⟨⟨(R u71 Z332 71),(R u32 Z1197 32),Z2166,Z3799⟩,⟨Z550,(R u32 Z1411 32),Z2488,Z3964⟩,⟨(R (R (R (R Z750 u7 7) u31 31) u47 47) u143 143),(R u98 Z1739 98),Z2805,Z4062⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z3196,(R u18 Z985 18)⟩⟩,⟨⟨(R (R Z377 u7 7) u136 136),Z1242,Z2269,Z3897⟩,⟨Z620,Z1481,(R (R (R (R u51 Z2615 51) u55 55) u59 59) u179 179),Z3985⟩,⟨(R u48 (R u32 Z796 32) 48),(R u34 Z1800 34),(R (R Z2909 u119 119) u128 128),(R Z4112 u60 60)⟩,⟨Z1043,Z2011,Z3318,Z1043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
