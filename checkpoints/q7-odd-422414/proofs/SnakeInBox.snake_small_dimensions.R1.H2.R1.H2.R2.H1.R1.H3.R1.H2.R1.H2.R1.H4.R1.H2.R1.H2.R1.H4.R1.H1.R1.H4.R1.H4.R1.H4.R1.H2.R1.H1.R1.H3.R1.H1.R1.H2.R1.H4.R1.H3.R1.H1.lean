import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2563694 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138550948364346) (lf 155659) (lf 155659)) (lf 3288719401) (lf 972895731106496662) (lf 3178785)) (node (lf 10182981059645284720658) (lf 33539064487963) (lf 139103053766869) (lf 3277139)) (node (lf 18144022454295) (lf 127007486189767) (lf 127558852821190) (lf 3219847)) (node (lf 12416524455) (lf 13893157006) (lf 1099011914909499570) (lf 133051376877596))) (node (node (node (lf 13490069641) (lf 126457662455886) (lf 13490069641) (lf 13490069641)) (lf 63225610018867) (lf 6510288921) (lf 3359023)) (node (lf 14429659287) (lf 4094124085) (lf 9298154428528259072156) (lf 3244381)) (node (lf 53328528793625) (lf 13490512009) (lf 59930565173291) (lf 85771570872336)) (node (lf 90068884478223274941366282) (lf 63228026216531) (lf 25233883240) (lf 16912449566))) (node (node (node (lf 17043571204107) (lf 128657491050586) (lf 17043571204107) (lf 17043571204107)) (lf 1482805) (lf 52232909905995) (lf 3391803)) (node (lf 50031738724379) (lf 139100906021037) (lf 6510288929) (lf 3424615)) (node (lf 352291) (lf 129207314784459) (lf 7315742797) (lf 138548129792016)) (node (lf 11879686315) (lf 6241820755) (lf 16980484285) (lf 11677491246))) (node (node (node (lf 2214731791) (lf 16913309820) (lf 2214731791) (lf 2214731791)) (lf 170427993702438) (lf 53332555817037) (lf 3227973)) (node (lf 85837127663781805736280076) (lf 11953940565911115726914) (lf 827491) (lf 3482023)) (node (lf 10846928735012546469922) (lf 15906611405) (lf 860209) (lf 133051108442136)) (node (lf 1360113478899417126) (lf 1761367) (lf 3449251) (lf 123157516910646)))) (node (node (node (node (lf 1237129) (lf 15033172035) (lf 1237129) (lf 1237129)) (lf 401453) (lf 118211594469526) (lf 3227941)) (node (lf 116560313417877) (lf 1414163272303001626) (lf 139103053766813) (lf 3424599)) (node (lf 52229017165847) (lf 15503794375) (lf 127008761233574) (lf 3441021)) (node (lf 15637815465) (lf 6510207049) (lf 7852679253) (lf 12214255646))) (node (node (node (lf 110511187435657) (lf 119861129461846) (lf 110511187435657) (lf 110511187435657)) (lf 63225610002451) (lf 123709622509769) (lf 3506479)) (node (lf 10330573015638421454868) (lf 68723570860085) (lf 6510338127) (lf 3318163)) (node (lf 2214830097) (lf 1663051) (lf 1630362445917274154) (lf 100065222246416)) (node (lf 129205167038635) (lf 102157552558725185994768402) (lf 2072701) (lf 548899))) (node (node (node (lf 25840603750411) (lf 15369764960) (lf 25840603750411) (lf 25840603750411)) (lf 12685058227) (lf 12765570287955624935450) (lf 3522875)) (node (lf 50029859659787) (lf 1135011022429913260) (lf 15101272225) (lf 3359083)) (node (lf 1417385) (lf 128657491853515) (lf 8389500973) (lf 95667712540696)) (node (lf 12685025453) (lf 7852499029) (lf 2072801) (lf 123156980039726))) (node (node (node (lf 720655664502898824) (lf 133056611369066) (lf 720655664502898824) (lf 720655664502898824)) (lf 101717107957927) (lf 68725718605853) (lf 3162439)) (node (lf 121506572230805) (lf 1745101) (lf 1876195) (lf 3424627)) (node (lf 11745435815) (lf 1695823) (lf 64329148424243) (lf 95667980976156)) (node (lf 97318524510375) (lf 52232775720983) (lf 3383707) (lf 128655075131446)))) (node (node (node (node (lf 1368207) (lf 15704342595) (lf 1368207) (lf 1368207)) (lf 97318524526737) (lf 53332287348809) (lf 3162407)) (node (lf 30238650343447) (lf 103916399648939) (lf 123709890863261) (lf 3342681)) (node (lf 10551960966121102950414) (lf 15503909063) (lf 7047274569) (lf 3359103)) (node (lf 1400875) (lf 794701) (lf 8389566517) (lf 14362001438))) (node (node (node (lf 2885902347) (lf 126458199326806) (lf 2885902347) (lf 2885902347)) (lf 92487031319405306755432466) (lf 123709622395033) (lf 3309875)) (node (lf 7969714099905612644488) (lf 8389107765) (lf 6376087583) (lf 3490145)) (node (lf 6509830161) (lf 58829979639883) (lf 129207851638955) (lf 117657408552976)) (node (lf 128655344107691) (lf 133605092925651) (lf 1711436585663037532) (lf 15033172003))) (node (node (node (lf 9961593097067841052682) (lf 138553498501216) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 12416622741) (lf 121510733373595) (lf 3408193)) (node (lf 85232590957988797898440714) (lf 21475328032) (lf 106993846205060452603936802) (lf 3539307)) (node (lf 1876141) (lf 6241755211) (lf 130307900154029) (lf 113259898847256)) (node (lf 15906349229) (lf 16443416787) (lf 3195139) (lf 128654538260526))) (node (node (lf 792721505079361672) (lf 101167352037526) (lf 68725718491165) (lf 3162443)) (node (lf 121506572181645) (lf 1630279) (lf 1892455) (lf 3252619)) (node (lf 15503532199) (lf 6375989319) (lf 1666395641519685682) (lf 113260167282716)) (node (lf 792729753094504590) (lf 47834326425623) (lf 3424537) (lf 117660227125306)))) (node (node (node (node (lf 1630375) (lf 119860592590926) (lf 1630375) (lf 1630375)) (lf 97318457376912) (lf 5973401625) (lf 3162411)) (node (lf 47830836371475) (lf 103366643826842) (lf 9298167940976811344076) (lf 3473755)) (node (lf 2214846493) (lf 729161) (lf 128108608430249) (lf 3473791)) (node (lf 32438747488267) (lf 1728595) (lf 134706483601589) (lf 1875998))) (node (node (node (lf 112710479126669) (lf 123159932829786) (lf 112710479126669) (lf 112710479126669)) (lf 133603213631667) (lf 52233044189267) (lf 3473719)) (node (lf 1269787) (lf 95509714816837451367415836) (lf 1843297) (lf 3309923)) (node (lf 123705863938193) (lf 99739700883462732043010058) (lf 1062978719843958954) (lf 15369109520)) (node (lf 3020251149) (lf 133055269994707) (lf 16980549869) (lf 16241279011))) (node (node (node (lf 113811198713999) (lf 15705350250) (lf 113811198713999) (lf 113811198713999)) (lf 16443154581) (lf 120960977551514) (lf 3522881)) (node (lf 14631256219) (lf 581699) (lf 128658297356515) (lf 3375473)) (node (lf 30239724216359) (lf 7315628109) (lf 1135037413527748780) (lf 10201374744)) (node (lf 26941189349415) (lf 14564368533) (lf 3293443) (lf 12214362166))) (node (node (lf 5570224147) (lf 101717040857256) (lf 123709890978005) (lf 3457359)) (node (lf 8117414157133615939732) (lf 56630687948871) (lf 1612345848116297766) (lf 3449251)) (node (lf 15503646887) (lf 13893189830) (lf 133605898215603) (lf 10469810204)) (node (lf 1450033) (lf 12617996332616565440534) (lf 3440927) (lf 15369453626))))) (node (node (node (node (node (lf 548875) (lf 13825065027) (lf 548875) (lf 548875)) (lf 3288719377) (lf 118761685926038) (lf 3244321)) (node (lf 99516339658901) (lf 33539064422427) (lf 121510733455517) (lf 3342675)) (node (lf 18144022454287) (lf 13893181639) (lf 127558852821158) (lf 3375485)) (node (lf 15637749927) (lf 113813011087502) (lf 133605831098546) (lf 138548935098396))) (node (node (node (lf 11342651529) (lf 128656685744206) (lf 11342651529) (lf 11342651529)) (lf 63225878454323) (lf 103971162662587912732344344) (lf 3408175)) (node (lf 118209782161559) (lf 4094124077) (lf 9298167940976408625308) (lf 3277149)) (node (lf 2214846481) (lf 15638143177) (lf 58830516477995) (lf 9663922192)) (node (lf 90068884532266470469812234) (lf 50033618214931) (lf 25233883224) (lf 11677319203))) (node (node (node (lf 25840603766799) (lf 133055537627226) (lf 25840603766799) (lf 25840603766799)) (lf 4094074931) (lf 50033349713947) (lf 3440955)) (node (lf 32437673615379) (lf 139100906021021) (lf 12986944728738600517664) (lf 3457383)) (node (lf 417827) (lf 129207314800843) (lf 7315742765) (lf 85772107743256)) (node (lf 12684992683) (lf 7852433491) (lf 16980353213) (lf 113261375242286))) (node (node (node (lf 3288473615) (lf 128658296356966) (lf 3288473615) (lf 3288473615)) (lf 170427993702422) (lf 68725987057755) (lf 3260741)) (node (lf 103914654638235) (lf 1679561) (lf 860261) (lf 3539313)) (node (lf 10847144907794660253730) (lf 14832738445) (lf 202317388120112) (lf 138548666662936)) (node (lf 1360113478899417102) (lf 52232775721043) (lf 3482023) (lf 12214640694)))) (node (node (node (node (lf 1368201) (lf 827459) (lf 1368201) (lf 1368201)) (lf 3288670225) (lf 1777753) (lf 3260709)) (node (lf 1237015) (lf 1414163272302936090) (lf 139103322218709) (lf 3490135)) (node (lf 17044242358287) (lf 127008023109831) (lf 1908841) (lf 3473789)) (node (lf 12416524425) (lf 647241) (lf 7852679221) (lf 12482723870))) (node (node (node (lf 1812062219) (lf 123159664394326) (lf 1812062219) (lf 1812062219)) (lf 63225878437907) (lf 123709622509721) (lf 3522863)) (node (lf 119307280490633) (lf 68723570860077) (lf 6510338079) (lf 3375457)) (node (lf 6509830173) (lf 50033081294923) (lf 1630361895557480490) (lf 102264245534736)) (node (lf 129205167055019) (lf 102158438002440724053245970) (lf 68727329366109) (lf 13825064995))) (node (node (node (lf 43432789794827) (lf 126458870415456) (lf 43432789794827) (lf 43432789794827)) (lf 12148170901) (lf 12765570287405265141786) (lf 3277117)) (node (lf 50031738740763) (lf 1135011022027194524) (lf 123709823844512) (lf 3391851)) (node (lf 1482921) (lf 128657491869899) (lf 110016824868412175078228012) (lf 100065759117336)) (node (lf 11879686285) (lf 6241820693) (lf 2064608) (lf 11677769774))) (node (node (node (lf 792713258540826760) (lf 138554169589866) (lf 792713258540826760) (lf 792713258540826760)) (lf 101167352135846) (lf 68725987057749) (lf 3211591)) (node (lf 103914386186381) (lf 1876173) (lf 1908965) (lf 3539315)) (node (lf 127005338443943) (lf 5302214727) (lf 63228563054643) (lf 100066027552796)) (node (lf 97318524510351) (lf 48934106488855) (lf 3211535) (lf 138550679928886)))) (node (node (node (node (lf 1630351) (lf 16241279043) (lf 1630351) (lf 1630351)) (lf 97318524493969) (lf 6510288983) (lf 3211559)) (node (lf 47830836387863) (lf 103916399583387) (lf 139103322218653) (lf 3359067)) (node (lf 10551960965571011592206) (lf 1646665) (lf 7047274537) (lf 3383707)) (node (lf 32438747504683) (lf 794697) (lf 112434676543674628493180980) (lf 14630469662))) (node (node (node (lf 5033385995) (lf 128657222615126) (lf 5033385995) (lf 5033385995)) (lf 102816619602099) (lf 1008925627905638600) (lf 3359031)) (node (lf 7969822186296669536392) (lf 4094009373) (lf 6376054863) (lf 3514795)) (node (lf 87046200935750735069642768) (lf 50033081278475) (lf 129758144512202) (lf 119856431841296)) (node (lf 1417261) (lf 133605361361107) (lf 1711436585663037500) (lf 1876003))) (node (node (node (lf 9961593105863934074890) (lf 15435874405) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 16443187381) (lf 120410684874907) (lf 3440961)) (node (lf 120409073885339) (lf 175925887369248) (lf 106994141352965631956762658) (lf 3178861)) (node (lf 1876149) (lf 7315497035) (lf 1135037413930598604) (lf 117657945423896)) (node (lf 15906218125) (lf 14295916693) (lf 3227907) (lf 133052584837166))) (node (node (lf 1812111379) (lf 100617260679318) (lf 105180088500219139439820828) (lf 3195211)) (node (lf 121508719730837) (lf 47834058006599) (lf 57731273252903) (lf 3375481)) (node (lf 12282355879) (lf 5302181903) (lf 1666395090623021106) (lf 117658213859356)) (node (lf 96768768688270) (lf 12617996333166656897094) (lf 3244315) (lf 119859250413626)))) (node (node (node (node (lf 891803995751956616) (lf 123159127523406) (lf 891803995751956616) (lf 891803995751956616)) (lf 97318323159184) (lf 6510288981) (lf 3244331)) (node (lf 47832446984211) (lf 103366643761306) (lf 8265136760400524181660) (lf 3490139)) (node (lf 53328528793629) (lf 860233) (lf 128108407095464) (lf 3506559)) (node (lf 58827831894059) (lf 50033618231379) (lf 1103514964915290292) (lf 15435874334))) (node (node (node (lf 112161729937549) (lf 14630559834) (lf 112161729937549) (lf 112161729937549)) (lf 102266796671155) (lf 52233044189259) (lf 3506487)) (node (lf 32437673631771) (lf 103916399665309) (lf 6510321753) (lf 3342691)) (node (lf 123705863905425) (lf 99740291179273090748661770) (lf 129207784521898) (lf 126453501706256)) (node (lf 7315234859) (lf 133055538430163) (lf 16980549853) (lf 16912449571))) (node (node (node (lf 13892968591) (lf 16241279077) (lf 13892968591) (lf 13892968591)) (lf 9002857885867424759956) (lf 120410617757850) (lf 3547567)) (node (lf 1286173) (lf 614467) (lf 133056343867619) (lf 3408241)) (node (lf 56628003282983) (lf 14832738507) (lf 893033) (lf 15369175064)) (node (lf 26941189349391) (lf 16443482325) (lf 3326211) (lf 113261912113206))) (node (node (lf 3422773267) (lf 101716906541208) (lf 123709890977997) (lf 3490127)) (node (lf 8117414157133615939724) (lf 12027664488512367419458) (lf 1612345848116068390) (lf 3473785)) (node (lf 1384489) (lf 113813011087502) (lf 134156727894226) (lf 15369207836)) (node (lf 3288719405) (lf 119311441748167) (lf 3473695) (lf 126456320278586))))) (node (node (node (node (node (lf 1161964990027153418) (lf 14362001475) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 401455) (lf 972895731106496662) (lf 3178789)) (node (lf 117108525703317) (lf 32439015923739) (lf 139103053766861) (lf 3359063)) (node (lf 52229017165851) (lf 127008023060679) (lf 1044962122311188646) (lf 3391869)) (node (lf 12416589993) (lf 6510207053) (lf 2007157) (lf 286750))) (node (node (node (lf 13490135177) (lf 133054732320846) (lf 13490135177) (lf 13490135177)) (lf 32439284424723) (lf 123709622509781) (lf 3440943)) (node (lf 14429905047) (lf 4094124061) (lf 6510338139) (lf 3293533)) (node (lf 6509830175) (lf 15638012041) (lf 1630362445917470794) (lf 9663963152)) (node (lf 102816082665643) (lf 63227757748243) (lf 25233784920) (lf 12214255651))) (node (node (node (lf 43432789811215) (lf 138553095848026) (lf 43432789811215) (lf 43432789811215)) (lf 7852236853) (lf 12765570287955625001034) (lf 3473723)) (node (lf 50029859659795) (lf 139100905971869) (lf 15101305049) (lf 3506535)) (node (lf 811043) (lf 119860593524939) (lf 68726792478797) (lf 10200793112)) (node (lf 11611234445) (lf 6241853525) (lf 1139544861982818492) (lf 117659421818926))) (node (node (node (lf 97316510998665) (lf 133056342933606) (lf 97316510998665) (lf 97316510998665)) (lf 170427993604118) (lf 68725718605909) (lf 3293509)) (node (lf 121506840682651) (lf 1745097) (lf 893029) (lf 3359091)) (node (lf 10847144912192706764834) (lf 15906480269) (lf 1990771) (lf 10469228572)) (node (lf 1360113478899384334) (lf 48934106587159) (lf 3514795) (lf 15369420854)))) (node (node (node (node (lf 1630345) (lf 1876035) (lf 1630345) (lf 1630345)) (lf 401449) (lf 53332287348821) (lf 3309861)) (node (lf 17044108140563) (lf 11584825526706189451290) (lf 123709890928797) (lf 3539287)) (node (lf 10551960966121102983190) (lf 14430101703) (lf 860263) (lf 3506557)) (node (lf 15637881001) (lf 794703) (lf 68727329415253) (lf 548894))) (node (node (node (lf 2885804043) (lf 14362124374) (lf 2885804043) (lf 2885804043)) (lf 92484965266054652776169490) (lf 119311441666201) (lf 3162419)) (node (lf 119309428007061) (lf 68723570860061) (lf 6376087639) (lf 3408225)) (node (lf 2214797329) (lf 58829174317131) (lf 130307900334283) (lf 9664225296)) (node (lf 102266259734699) (lf 102158438020455122562727954) (lf 68727329366077) (lf 14362001443))) (node (node (node (lf 43433863536651) (lf 128657893703776) (lf 43433863536651) (lf 43433863536651)) (lf 16443154611) (lf 121510733439179) (lf 3350935)) (node (lf 50031738707987) (lf 4094042145) (lf 1859683) (lf 3441003)) (node (lf 1876137) (lf 1679437) (lf 139104127639757) (lf 102264782405656)) (node (lf 15906250925) (lf 14564368595) (lf 3162371) (lf 15369355310))) (node (node (node (lf 792721505079378060) (lf 138554706460786) (lf 792721505079378060) (lf 792721505079378060)) (lf 101167352135830) (lf 68725987057741) (lf 3293511)) (node (lf 121506572230797) (lf 1876181) (lf 1941733) (lf 3277173)) (node (lf 12282306727) (lf 6375989323) (lf 1666395641519816786) (lf 102265050841116)) (node (lf 792729753094504590) (lf 52232641470535) (lf 3244303) (lf 12482797626)))) (node (node (node (node (lf 1368215) (lf 16912449603) (lf 1368215) (lf 1368215)) (lf 97318457409704) (lf 53332287348761) (lf 3309863)) (node (lf 47832447000599) (lf 102816351084699) (lf 139103053717661) (lf 3391835)) (node (lf 1318945) (lf 598087) (lf 860233) (lf 3408255)) (node (lf 58827026571307) (lf 794641) (lf 139104664576213) (lf 15033171998))) (node (node (node (lf 5033517067) (lf 133055269191766) (lf 5033517067) (lf 5033517067)) (lf 133602945179827) (lf 1008925627771322520) (lf 3408183)) (node (lf 7969822190145161576584) (lf 8389107757) (lf 6376054815) (lf 3539297)) (node (lf 88521223381137) (lf 58829174300683) (lf 129758144512170) (lf 123154966773776)) (node (lf 3288703019) (lf 133605361377491) (lf 1711436585662906428) (lf 15435874339))) (node (node (node (lf 11745239183) (lf 15436914790) (lf 11745239183) (lf 11745239183)) (lf 12685058197) (lf 120960977617098) (lf 3473729)) (node (lf 12483526811) (lf 21475229728) (lf 106994141370980030466244642) (lf 3244397)) (node (lf 125356406571176) (lf 761933) (lf 1135037413930598572) (lf 119856968712216)) (node (lf 8707709976289488486540) (lf 14832836821) (lf 3260675) (lf 138550143057966))) (node (node (lf 1812127763) (lf 101717107974297) (lf 105181121517887267174711324) (lf 3244363)) (node (lf 6936696433977169445004) (lf 56630151028807) (lf 56631493189671) (lf 3408249)) (node (lf 127005875364007) (lf 43435743043599) (lf 134706483716307) (lf 119857237147676)) (node (lf 96768768655502) (lf 12617996333166656897046) (lf 3375389) (lf 123157785346106)))) (node (node (node (node (lf 10268844169) (lf 13825253454) (lf 10268844169) (lf 10268844169)) (lf 1466419) (lf 5973385241) (lf 3309867)) (node (lf 47832447049751) (lf 102816283967642) (lf 9298167940976811344028) (lf 3539291)) (node (lf 18144022437905) (lf 14564270279) (lf 1925227) (lf 3539327)) (node (lf 58827831861259) (lf 63227757764691) (lf 1135041811574325428) (lf 15704342558))) (node (node (node (lf 112161730035853) (lf 15369715802) (lf 112161730035853) (lf 112161730035853)) (lf 133053122248883) (lf 51133398278219) (lf 3522871)) (node (lf 50029859676187) (lf 139100906021045) (lf 53332555800609) (lf 3359079)) (node (lf 123156108116120) (lf 120410416455883) (lf 1941613) (lf 128652524994576)) (node (lf 4094042157) (lf 1744981) (lf 16980549821) (lf 100067235512366))) (node (node (node (lf 113261375783055) (lf 16242221170) (lf 113261375783055) (lf 113261375783055)) (lf 1499191) (lf 1810525) (lf 3178821)) (node (lf 33537319477275) (lf 680003) (lf 133056612303075) (lf 3441009)) (node (lf 56628540153895) (lf 15906480331) (lf 7315726385) (lf 126454038577176)) (node (lf 26941189316623) (lf 14832803989) (lf 3350935) (lf 117659958689846))) (node (node (lf 5570256915) (lf 1531963) (lf 139103322218715) (lf 3244369)) (node (lf 8117414155484147122316) (lf 12027736546106405347394) (lf 1612345298024710182) (lf 3539321)) (node (lf 3288670247) (lf 113813011087502) (lf 134156727894194) (lf 126454307012636)) (node (lf 3288719405) (lf 118211661586583) (lf 3490079) (lf 128655343566906))))) (node (node (node (node (node (lf 1171593) (lf 14630469699) (lf 1171593) (lf 1171593)) (lf 3288719377) (lf 118761685827734) (lf 3195173)) (node (lf 116560313385109) (lf 1414163272303001642) (lf 121510733389981) (lf 3408215)) (node (lf 18144022421519) (lf 14430052551) (lf 127558852591782) (lf 3416479)) (node (lf 11879653513) (lf 647245) (lf 8389566579) (lf 11677319198))) (node (node (node (lf 92919001391241) (lf 138552290541646) (lf 92919001391241) (lf 92919001391241)) (lf 63225878470707) (lf 119311441764505) (lf 3457327)) (node (lf 48930482233367) (lf 8389107771) (lf 6510338135) (lf 3342685)) (node (lf 2214830105) (lf 1044953874296258696) (lf 1630362445917470762) (lf 95667175669776)) (node (lf 129204361732267) (lf 63228026183699) (lf 206715971502168) (lf 12482723875))) (node (node (node (lf 43433863553039) (lf 15033213024) (lf 43433863553039) (lf 43433863553039)) (lf 12416622771) (lf 12765570287955625000986) (lf 3506491)) (node (lf 32437673615371) (lf 139100905906333) (lf 15101304993) (lf 3539303)) (node (lf 10773348927599370633250) (lf 128656686547147) (lf 8389501005) (lf 10200834072)) (node (lf 15906218155) (lf 7852466261) (lf 3129438) (lf 119858445107246))) (node (node (node (lf 6493974569610265067656) (lf 138553901154406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1396146124410372118) (lf 68725718605901) (lf 3342661)) (node (lf 103914386186389) (lf 1876169) (lf 958565) (lf 3391859)) (node (lf 100617059377319) (lf 1062970472097464460) (lf 64329148555315) (lf 10469269532)) (node (lf 1360112928808026126) (lf 52232775721031) (lf 3547567) (lf 126456051843126)))) (node (node (node (node (lf 1237135) (lf 15435874371) (lf 1237135) (lf 1237135)) (lf 401425) (lf 5973401685) (lf 3326245)) (node (lf 30238247673875) (lf 1414162721943142426) (lf 139103322218701) (lf 3178841)) (node (lf 10551960966121102983182) (lf 15503843527) (lf 7047274537) (lf 3539325)) (node (lf 15637749897) (lf 647185) (lf 8389566549) (lf 13825064990))) (node (node (node (lf 5033287691) (lf 15369683030) (lf 5033287691) (lf 5033287691)) (lf 92487031301390908245950482) (lf 123709622493337) (lf 3277107)) (node (lf 6789122479188201341064) (lf 4094074909) (lf 6376087631) (lf 3440993)) (node (lf 6509830169) (lf 58829979623499) (lf 130307900137643) (lf 113259361976336)) (node (lf 128654538801323) (lf 120410953392339) (lf 68727329235005) (lf 14630469667))) (node (node (node (lf 43433863667727) (lf 133055940280416) (lf 43433863667727) (lf 43433863667727)) (lf 12685090997) (lf 121510733439131) (lf 3375425)) (node (lf 50031738707979) (lf 21475328048) (lf 63229100089443) (lf 3457387)) (node (lf 1482925) (lf 630859) (lf 139104127639725) (lf 10201096216)) (node (lf 12684992653) (lf 14832804051) (lf 3187075) (lf 126455514972206))) (node (node (lf 792721505079378056) (lf 828762948696850582) (lf 68725987057693) (lf 3342663)) (node (lf 121508719730843) (lf 125358554317000) (lf 2007269) (lf 3342709)) (node (lf 127005875314855) (lf 5302214671) (lf 1666395641519816754) (lf 10469531676)) (node (lf 96768768688294) (lf 52232641470487) (lf 3178773) (lf 113262180548666)))) (node (node (node (node (lf 1630359) (lf 117661569302606) (lf 1630359) (lf 1630359)) (lf 97318457409680) (lf 5973401673) (lf 3326247)) (node (lf 30238650327059) (lf 103366643826858) (lf 139103053652125) (lf 3440987)) (node (lf 18144022470681) (lf 5973286983) (lf 860201) (lf 3441023)) (node (lf 58827831877675) (lf 12396644405983100600336) (lf 139104664576181) (lf 827422))) (node (node (node (lf 95118293082253) (lf 138552827412566) (lf 95118293082253) (lf 95118293082253)) (lf 133603213615283) (lf 1794139) (lf 3424567)) (node (lf 7969822190145161560200) (lf 8389107741) (lf 6375989279) (lf 3162467)) (node (lf 123705863938201) (lf 58829979607051) (lf 129758144315562) (lf 9664503824)) (node (lf 4094009387) (lf 119861130461395) (lf 1711436585126035516) (lf 15704342563))) (node (node (node (lf 13892722831) (lf 15704342629) (lf 13892722831) (lf 13892722831)) (lf 16443220149) (lf 120960977617050) (lf 3506497)) (node (lf 14631010459) (lf 175925887369248) (lf 133606435250403) (lf 3285391)) (node (lf 1368103) (lf 893005) (lf 1067481769849749676) (lf 123155503644696)) (node (lf 1433647) (lf 16443449557) (lf 3285391) (lf 102266795671606))) (node (node (lf 3422740499) (lf 101717107875993) (lf 105181121531399715324264476) (lf 3342667)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 1612345848116297798) (lf 3424633)) (node (lf 15503581351) (lf 12322848423038629232654) (lf 134706483585203) (lf 123155772080156)) (node (lf 96218677297294) (lf 12617996333166656798742) (lf 3359007) (lf 12483076154)))) (node (node (node (node (lf 11342585993) (lf 15369617486) (lf 11342585993) (lf 11342585993)) (lf 32439284441139) (lf 6510288969) (lf 3326251)) (node (lf 12282175639) (lf 1548349) (lf 9298167940976811278492) (lf 3178845)) (node (lf 2214846489) (lf 15638012103) (lf 59930565173323) (lf 83572547584016)) (node (lf 90067113590792198824411146) (lf 63228026200147) (lf 206715971502168) (lf 16241279006))) (node (node (node (lf 1171471) (lf 126458467762266) (lf 1171471) (lf 1171471)) (lf 133053390684339) (lf 51133398278171) (lf 3359035)) (node (lf 50029725442067) (lf 103916399599773) (lf 6510321697) (lf 3408231)) (node (lf 319523) (lf 129206509478091) (lf 8389501035) (lf 133050571571216)) (node (lf 7315365933) (lf 5973385299) (lf 16980484317) (lf 102266258800686))) (node (node (node (lf 1187857) (lf 16912449637) (lf 1187857) (lf 1187857)) (lf 30239992635415) (lf 53332555817045) (lf 3195205)) (node (lf 85835946946058649289785356) (lf 811075) (lf 1876069) (lf 3457393)) (node (lf 56628540203047) (lf 13758980237) (lf 892977) (lf 128653061865496)) (node (lf 25841409253391) (lf 16443416725) (lf 3416479) (lf 119858981978166))) (node (node (lf 5570453523) (lf 33539064487979) (lf 123709890977949) (lf 3162451)) (node (lf 8117414157133615890572) (lf 118211393167559) (lf 127008828350631) (lf 3187075)) (node (lf 11879653543) (lf 13893189774) (lf 134156727763122) (lf 128653330300956)) (node (lf 3288719401) (lf 118761685926086) (lf 3522847) (lf 133053390143546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152a437c3b507fd 0x814393454b89ca 0xb7c27b4871841e 0x51427c487385b2) (w 0x2842034875827e 0xcfc17782ff10ef 0x21ee02181e290f3 0x193c43ec7130d79)) (q (w 0x220638985f690ff 0x1be431248838c9e 0x212a443c6c1110b 0x1c4c32748898a1a) (w 0x2236065810c9117 0x1962447c05906fd 0x179432b46598bce 0xa62448c5fd05aa))) (q (q (w 0x1be437b48938172 0x1b7244bc653112b 0xe0244cc6f70df2 0x2276203889b801e) (w 0x2286205889f861a 0x1fd2451c20f05a9 0x135c28048a58196 0x17242858889114f)) (q (w 0x22ae00784069153 0x78a456c3231139 0x16c02b87c910e2 0x14d40c88381007e) (w 0x1bcc2f486210b72 0x22842c288a90b4e 0x226c20448af8b92 0x22bc459c5751163)))) (q (q (q (w 0x22d60508408915f 0x21e445bc42d05dd 0x22d42ba8533067e 0x21e62ca85b909de) (w 0x1bcc45ac7130c41 0x14342cf81e31173 0x1f3a45dc75d0e92 0x1bdc0f185a70a1a)) (q (w 0x194c2f485e10c42 0x22ec09782d50c9e 0xfc02d805710e2 0x1aba2d3c5850702) (w 0x167a45dc6f70df2 0x32c3fd48bd8a1a 0x22842d348bf907e 0xbbc4568501115e))) (q (q (w 0xde42778595067e 0x16e429a819110f2 0x21e638d85c68b4f 0x22b62fe88a18bca) (w 0x1c442e348af8222 0x230e37988c18bd2 0x169a462c7130de5 0x1c4c35545a79166)) (q (w 0x231e38987109167 0x1bca464c5c70d56 0x22f427b88cb90fa 0x1c4c31f48cd8a1a) (w 0x1994354860c8c7f 0x168a467c2e1028e 0x178c36148d19186 0x169e18685a691a7))))) (q (q (q (q (w 0x142446ac0110701 0x1bca46cc30111af 0x230c45e48c7918e 0x237637985a091b7) (w 0x2372462c8c50c65 0x237e2e387110bd2 0x236441888e18a1a 0xcfc41482ef094a)) (q (w 0x161427785330686 0x169c2e4882b0b2a 0x14342d048e38b72 0x239e007838291cb) (w 0x2382474c34308a9 0x20c44748829094a 0x20ac47184d70aea 0x16ec2e485850b4e))) (q (q (w 0x238e17883788b4f 0x146a475c30b06f1 0xed422a48ed8306 0x23c618688b091df) (w 0xe0402b83950e79 0x23d638986d891e7 0x1724426830d11e5 0xdfa2d3c5a71066)) (q (w 0x218a47bc3790026 0x1bcc45e88f9861e 0x233447c48fb8b0a 0x19742e786b709aa) (w 0x16141c9839105c2 0x215c40887b70aca 0x1a141f9839b05e2 0x129c20988fb0bd2)))) (q (q (q (w 0xbc42d385c9109a 0x23ee18182ee91f3 0x23e442048fd867a 0x23dc2ca84ef11fa) (w 0x23ce2e4884d11e6 0xbbc47cc33f06fd 0x165427783030026 0x17fe2f385fe91fb)) (q (w 0xe0247fc1910a69 0x6ac0fb490180ae 0x782482c1731207 0x5cc138490782be) (w 0x11542ba85329213 0x15d62dd85b90686 0x1fd22dcc05b1209 0x2e406581910536))) (q (q (w 0x1f24091810f03c6 0xe0401f805b0f2a 0x1bcc2f485f70c42 0x20e425685a1041e) (w 0x17242c283951152 0x15d647e85750b7a 0x236a2fbc239052d 0x1cd439d84a70826)) (q (w 0x24042e485850aea 0x15d647985a711fa 0x14240c188d90a35 0x23f42ba84d70a02) (w 0xb522bac8f309de 0x1b842fd45a7840a 0xbc41c148a98c4e 0x23f6178838091e7)))))) (q (q (q (q (q (w 0x1e2a482c2f107e5 0x23f2485c7870356 0x32c087490d807e 0x24460c6826a921f) (w 0x1e4a489c16f0a0e 0x1e5248ac4a50956 0x245648a88390962 0x1cd248bc19b03c5)) (q (w 0x141a48cc1250246 0x1bfc316491b82ee 0x8be0a3822f0c0a 0x1672316c2a7059d) (w 0xaa42d9491d84a6 0x145c2b1491f8b22 0x22642b149218402 0x1434492c5a51247))) (q (q (w 0x22a408749278a7e 0x224e14f88929153 0x193c2fd82d1021e 0x188431385e90bc6) (w 0x1886123823a8bf7 0x1982494c63f0c9d 0xb84350892b8de2 0x5d4281492d88e6)) (q (w 0x24c61618298925f 0x2ba499c5e90e05 0x1acc358493584ee 0x19e232bc657126f) (w 0x1acc33d46798dc2 0x17862f086368cf7 0x24e638287070ca1 0x1a4a49dc4ad0f25)))) (q (q (q (w 0x1794323493d8e26 0x24fe38386408c8f 0x1c0a323c6470d35 0x1c5c2e34941927a) (w 0x123c24582ee9287 0x121419e8458891f 0x22de21388b6928b 0x251e25784b31051)) (q (w 0x7944a4c5e30c4d 0x12d441b494b8caa 0x12d440b494d8f42 0x12cc3c8494f8f1e) (w 0x253e4a78951896e 0x168a4a9c7130c65 0x254c3274955912e 0xa224acc26512af))) (q (q (w 0x1be4344495b843a 0x257e389868492bb 0x7924b0c5e10bf1 0x1b8438c49638c4a) (w 0x189e2e3862712cb 0x179c315496783ca 0x25a60ba82728c57 0x1f724b5c48505dd)) (q (w 0x1c124b6c7e10826 0x17942fe496f8e0e 0x17f644586848bcb 0x18ba4b8c5c90fd5) (w 0x175e30582310bae 0xb824b9c82f02a9 0x21840aa49758cba 0x51c2ee860e92ef))))) (q (q (q (q (w 0x12d425387948bbb 0x25e6277857c8c1f 0x6ac29b497b89d2 0x25fe26b853492fb) (w 0x1a1c4c0c7070d29 0x260e18583808d0f 0x22231bc8850c6d 0x3ce12a83dd01e6)) (q (w 0xf763c384b50f89 0x22163cc84b5105d 0x26163e184b70f0d 0x20a249dc93b0f21) (w 0x24ee49d84b50962 0x20fa4c3c17503ed 0xa943c149898742 0x222c388498b854e))) (q (q (w 0xadc445c5c705a6 0x1da415b87d4931b 0x264628684fa931f 0x1e424c9c8910221) (w 0x183e307882b0956 0x265642584ab0f35 0x1e7c4cbc4cf0f39 0x266e267884c9333)) (q (w 0x21224cec24b0111 0x3da4cfc7990956 0x13bc2bd49a1890e 0x1acc38d49a389d2) (w 0x26962f186de8e37 0x1b224d3c4130f89 0x26ae37989a98e26 0xb524d6c30f0701)))) (q (q (q (w 0x1be437449af8406 0x158c47a86c88dd3 0x26c64d585a091eb 0x193c4d9c7130dc9) (w 0x26de1868380936b 0xc344dcc05b0701 0x5240a782789377 0x26fe186801a937b)) (q (w 0x20fa4e0c93905a1 0x1c0a4e1c7df02be 0x18d24e2c5251352 0xa5a4e3c6e70e0e) (w 0x272e0c889c9843a 0xc9a499c9330dc9 0x1bcc2d249cd831a 0x274600b8380939f))) (q (q (w 0x274e123824f0531 0x16c44eac96f0de9 0x24a414449d78b42 0x18dc0f349d985a2) (w 0x277637f85cc93b7 0x277e0a380050c0a 0xa624f0c5890b45 0x1c1c37349e3853e)) (q (w 0x279e4d986f293cb 0x27a62b789c704c5 0x18d42d183e904c5 0x1b9c2f485df0de6) (w 0x23142d143e98dca 0x15c41f783e304c6 0x1c1c35f43e987d2 0x161c3d043ef8dce))))))) (q (q (q (q (q (q (w 0x173c2e680048bbf 0x17a436485268b9b 0x1b264b786da8b9f 0x15c2373c0190701) (w 0x23142d249eb8b0e 0x7040d848c584ca 0x1904383862293db 0x27c637381f693df)) (q (w 0x1922200c2f10801 0x57c27e45e78bce 0x136e27484da93e7 0xe0a4fac5e30c71) (w 0xd0c1bf49f78686 0xfa62c383e893f3 0x16924fdc3950e5d 0x178c32a49fd8a1a))) (q (q (w 0x12a4255878e8bc7 0x206c25b879493ff 0x24541a189ff93fe 0x280e0c881f69403) (w 0x7ca502c01903e9 0x178c36f4a078356 0x12ac3ab45e385aa 0x89c2b946df8e8a)) (q (w 0x25ae240896a9413 0x255c1314a0b88aa 0x12ac3c34a0d85a2 0x1b843674a0f8f92) (w 0x7ca370c6450d9f 0x7ca508c1c30392 0x27d43614a1382fe 0x2856113828893eb)))) (q (q (q (w 0x285e29486e10515 0x18d4365c7070d95 0xa2c37085269433 0x286e2f382868dc3) (w 0x197433fc6ff0cfd 0x287e17083a9143b 0xce432e86ff0ce1 0x161c413467185c2)) (q (w 0x288e1a1845a9443 0x16da512c50b0b49 0x21c42b14a278a7e 0x10a417f84069453) (w 0x28b61da845a9457 0x1162517c6f90d81 0x11ec1774a3188f6 0x28d623d84549467))) (q (q (w 0x28de00a80190811 0xdea51cc3d505dd 0x101a51dc0110032 0xc742014a3d8032) (w 0x29060a7821a947f 0x290e212842905dd 0x9ea522c30d0811 0x279c2b84a478292)) (q (w 0x15b2524c5870b46 0xbba372c5e90dca 0x11e45194a4b879e 0x293e20c85a2949b) (w 0x85e10c8149042d 0x86627d89f504c9 0x16da4fac5850b41 0x1b3c29449c5938a))))) (q (q (q (q (w 0x17a438185b694a3 0x144ee865c8bd3 0x8944ef49dd85c2 0x13342be4a53843e) (w 0x295e1c7873294ab 0x205a52cc23904e5 0x251e4a38819095a 0x1b6252dc2390539)) (q (w 0x12cc3e24a5d8c7e 0x12b43e34a5f8f86 0x13a426c4a618f8a 0x1f0c25487c889b3) (w 0x1274174849e8953 0x127e1da8402893b 0x298e242834108b1 0x15ea43bc8b710ed))) (q (q (w 0xecc22b8a6587b6 0x29a61a1837894cf 0x135c3e782f90f86 0x28fc2044a6b85e2) (w 0x175e2eb8146947f 0x29b622d835b08ad 0x29be25a80930219 0x2342538c2390b05)) (q (w 0x23242614a738b0e 0x29de4c0871494eb 0x118c53cc5c7088a 0xccc4ee4a7b894a) (w 0xd1c22a4a7d8656 0x2a0615b82d094ff 0x2a0e12685770b35 0x15ca4aac95505a1)))) (q (q (q (w 0x1a4a142c52b050a 0x167a2f4c4450bd2 0x14042bd850b0b0a 0x2a1629f85248d27) (w 0xe5c170892b0cf9 0xc641df84c11257 0xe8c1cd89dc950f 0x10c421782ee9513)) (q (w 0xcc405e84489517 0x2286450869a951b 0x1b2547c0bb0219 0x1022548c071000e) (w 0x118c2244a938616 0x284e50981f6952b 0xcec2ed864d0ced 0x104c2d24677800a))) (q (q (w 0x2a6620585a4952f 0x169254dc54d0a65 0x2a7628688c39186 0xdfa54fc3950e4d) (w 0x8342b14aa1867a 0x18340a3850f1547 0xad417086650d52 0x16c42db83c7048a)) (q (w 0x15f2287c6d90e06 0xac41684aa58472 0x2a8e28b8aa2954f 0x15fa554c38d0f91) (w 0x1efa555c585043a 0xa7c14d4aad8532 0xdf601f837c955f 0x1c6e2e3871b0d15)))))) (q (q (q (q (q (w 0x22b44464ab187ee 0x1ab635684c29567 0x29d255ac7150b8d 0xb0c3b44ab788de) (w 0x5b413b82709573 0x2af62318a749577 0x1c1638287070e29 0x2b062d88abf8b8e)) (q (w 0x16ca333c66705c1 0x642814ac38e06 0x146c563c501158b 0x16542ac8ac98292) (w 0x2b2e17484d70af6 0x1b0a566c4cd0a75 0x1b0e27b85c712ca 0x71c56649658a1a))) (q (q (w 0x2b363e68559119a 0x143427b88cb0b49 0x22cc31948cb8f9e 0x24409082630986) (w 0x22ce49c85b68c67 0x1f3a38cc7190b8d 0x17243ea496592ca 0x2b46359868a959f)) (q (w 0x16da558c09d1561 0x1da2569c5c70e0a 0x16545664ad588d2 0x1f0c17c82e90b0a) (w 0x15ec26688ca959b 0x1f3c3e182f9159a 0x1c4c37989f4959b 0x14ec26684f70d7a)))) (q (q (q (w 0x1f342ac850d038e 0x1f5256bc59505d2 0x132c22e848b0a1e 0xe3c1c387270276) (w 0x143427b86bd0e26 0x102c3e587a30f82 0xa3c2f3871c8d7b 0x1964540428f8b8e)) (q (w 0x2b6e1c687c295b3 0x1c7456ec65b0c79 0x25456fc5c704c6 0x29d4090878695c3) (w 0x1f24571c74908c6 0x2942018a43084e 0x100a572c2e90f9a 0x1e1a573c3ff002e))) (q (q (w 0x1d2457287bd0c66 0x290c3e48463084e 0x15fc10e82e90f9a 0x102c2528ae707ae) (w 0x1f345738a430f92 0xbe456b463385d2 0x4bc53a4ad78f86 0x2ba647b8ada95cb)) (q (w 0x18cc3e288f71599 0x18cc4d34acd8f8e 0x2b5e47b8ad695d7 0x106420b86bd0e91) (w 0x133447b87c305f2 0x1f1429e8ad70af6 0x2bac3e487cf0c66 0x2b5e09d84ca8c67))))) (q (q (q (q (w 0x18ce3e386331599 0x239e522830d11cd 0x1f22554caa90f85 0x1f542e48acd95d2) (w 0x1c142d946338c66 0x298447047058b8e 0x15ec2c283d715ce 0x18ce3e786330a5a)) (q (w 0x1ac4359870d0b6d 0x14f44c7812b0986 0x1f2425387d50ed2 0x1f2457387c5134e) (w 0x120c23c848107aa 0x1ac6319845508ba 0xf5c5738a5f11c1 0x14b41a1857b0b0a))) (q (q (w 0x18ce3e786330d62 0x1efa358c2950359 0x2b74133470d852e 0x1f34565863295d3) (w 0x2b2e20583fe8c67 0x1f34575c24d0b39 0xbe420187c495db 0x1b042d284f70816)) (q (w 0x22c38986f90de6 0x171c56f87110e2e 0x1e1a577c50d0f7a 0x1924578c2890196) (w 0xa9c2e3871d0cb6 0x133457782390f7e 0x1f3c10e8aed0af6 0x23dc3e184af0faa)))) (q (q (q (w 0x1f34177835d0a9a 0x161446f4aed8c66 0x541364aef8a1a 0x2bbc2bf4af384d6) (w 0x23dc3e184af15da 0x18cc17787cf06ba 0x11543e34aed8f9a 0xd841ae8aed15df)) (q (w 0x2bb63e6863305de 0x2bae2bd8aeb0b05 0x15345768af589ae 0x18ce3e6863305de) (w 0x1c3614f82a70e19 0x2e406e80f90ed1 0x232a06ec115053e 0xe0435c82f109aa))) (q (q (w 0x1c9c33280570d52 0xe4c1ca839105c2 0x1f0c3e587a30f82 0x14742b289a7071a) (w 0xd7417783b1077a 0x1f2456686330f9a 0x2bb604e810c9197 0x2bde09d838f0e4d)) (q (w 0x1d2257cc40b1185 0x28f41394afb8276 0x143c09c8ad495fb 0x273c2b1831910e2) (w 0x171c38887130db2 0x1f0c2578af90996 0x1f041da87c711ee 0x1f3c28687cb0f46)))))))) (q (q (q (q (q (q (q (w 0x1bfc32e4ad5869a 0x135457cc2e10d6e 0x22f427b838b0b1e 0x1c4c35986f30d8a) (w 0x14341f986850d16 0x2bdc3a4468585f2 0x102c20c868b8996 0x1f0c52f86850d8b)) (q (w 0x1f5456a87c511ee 0xd341ae854d06c2 0x15943e587a30f82 0x18cc1cc853d0a3a) (w 0x230a342c7cf1196 0x1da409b87490832 0x23dc1948a7908d2 0xec453087c50a1a))) (q (q (w 0x1f5426583990f9e 0xf3c2e483b30f8e 0x232c31982ef079a 0x273a56ac7cd0d0a) (w 0x17a257bc3f312be 0x263c29d84690652 0x1af409b84cd0ed2 0x2bdc20b84190e92)) (q (w 0x71c56a87c305f2 0x132c2e487d50ab2 0xec453087c50a1a 0xf341e783b30f8e) (w 0x232c34287cd05de 0x14f431983990f9e 0x1af628684f68d0b 0x9c2465c13b0e4d)))) (q (q (q (w 0x5c1394ad5830a 0x2c060b7850295ff 0x154429d86b108b1 0xecc177835d06c2) (w 0x198417046b189ae 0x146c18785008cc3 0x2c162858ac69607 0x5c4583c30f0a11)) (q (w 0x135c56d8b039606 0x1422584c7cd0d0a 0x2ad2476c50111da 0xa2c320c6410e0e) (w 0x10dc1db86329617 0x1f3426b88ed0622 0x17242ac4b0d8d0a 0x1f2458682e91592))) (q (q (w 0x1a143e684d71612 0x52c28d8ac49613 0x1ac42a6857d0b3a 0x2c243e383b305de) (w 0x135c31987cd11da 0xca447b46338d0a 0x1ac619f88e68d0b 0x2b6c562c33f11ed)) (q (w 0x2c3656282ee9613 0x1f1c51ac3411469 0x2c4626684f6961f 0xbba589c0cb0891) (w 0xb82358c7cd0d62 0x1ac456d46658cca 0x12c42e346b18f92 0x2c5446385a4962b))))) (q (q (q (q (w 0x2c56266857a918f 0x1f3c28688c70f0d 0x1ac4573840b161e 0x1b0a358c7cd05de) (w 0x12b458687c305f2 0x2bac26687cf0a1a 0x1ac43e287cd0b52 0x115423d8acc8d63)) (q (w 0xbbc35887c70682 0x49c16846b18f9a 0x2c242e487c88d87 0x1f3417786b10faa) (w 0x46e08d84c28d63 0x1efa463c1250f0d 0x2ae606580bd1572 0xeb450eca1d05c1))) (q (q (w 0x1a6e359869a959b 0x1ace14a828f0f7d 0x1f3a584c09d04c5 0x10945734b0f91b6) (w 0x12a62548a5f162f 0x1ef413183eb0b49 0x1efc1538af087d7 0x18f432483eb0472)) (q (w 0x1c74389865b0de6 0x259428685c70e22 0x1f141f5c21d0f9e 0x18f62bd84cd0afe) (w 0x17243e489a71539 0x18f63e7863d0faa 0x16c2324c3450a65 0x1974170854708ce)))) (q (q (q (w 0x1adc38986ff0e06 0x171c26a84170e22 0x1e8c3e083eb161e 0xfae28e85650f96) (w 0x196e2c288e10f9d 0x130c54a80dd0b69 0x118c35786970e12 0x18f632d863c81bb)) (q (w 0x2592320c6410511 0x19762bd865b899a 0x2b8a34bcb170d61 0x1f34573840b116e) (w 0x1a5c3e486b105d2 0x2b9c31e46978c7a 0x169444b82d091c3 0x17143a4829f025e))) (q (q (w 0x238420583d5116e 0x16542e487c90a1a 0x1f3431e86970faa 0x1f3c35882e90c66) (w 0x1f0c17c865c8c7b 0x19763e7847911d2 0x1f0c34bc34311ed 0x14441c28acc91c3)) (q (w 0xfdc1f984f700f2 0x1c5c37c86890d82 0x1f2c3e085c705f2 0x2384344c3bd0aca) (w 0x133432e87c9134e 0x1f1c3e786b10af6 0x132a360c7c50c7a 0x255238bc38f1196)))))) (q (q (q (q (q (w 0x45409c8419131e 0x1c5c26587270e92 0x1a2435848cb871e 0x1aca470c63d0f9e) (w 0x160c29a821d0322 0x1f244d388e1099a 0x23a405c87c31196 0x16142ca83db08ae)) (q (w 0x1f1c35886330d82 0x1f0a359c7c50c7a 0x23a426687c90d12 0xf5c1ea857b0cba) (w 0x1f3c3e286b30816 0x197631e87c70d62 0x1ac432e8b171551 0x1ace1a188e68d13))) (q (q (w 0x197431e87c70d12 0x19761ea8ae68c7b 0x129c47484790f91 0x2c5c253c7c514c2) (w 0x1acc3e346898952 0x129c34487c9094a 0x129e358863d0952 0x111a254c0b9088d)) (q (w 0x6b231ec5c714ee 0xd1422b82951592 0xba41ed88ed061e 0x6b2344c5830af6) (w 0x1a22358c2910386 0x172457546898f9a 0x135c29987cd0d12 0x1a2631984a712fe)))) (q (q (q (w 0x269c359c50b0b3d 0xa9c14646c1958e 0x1b0437b86f90c86 0x2e414a87bf15ce) (w 0x8742c2819114ce 0x16543ea83d70b06 0x1f2417483450af6 0x1bdc1878692851b)) (q (w 0x16144d380dd0df2 0xffa06ec4a50af6 0x1f1c06e86938616 0xf6c3ea828d0686) (w 0x25fc1eb859507be 0x135c29983290af6 0x1a243e484a70c66 0xbbc19f8ada81bb))) (q (q (w 0x1f3434487c901ba 0x18cc25384d70a66 0xa360ab84f881bb 0x28a2253c045021d) (w 0x1da42d580f90272 0x112c23480b907d6 0x1c1c36c8695088a 0x171c38887150e26)) (q (w 0x1ac42e287d50a1a 0x15e429a85330652 0x1f1c3e783990c66 0xf3c1e883d3077a) (w 0xfae06e87cd05de 0x1a263e782f912c9 0x45434ac70d05a1 0x193c47b84cb0a62))))) (q (q (q (q (w 0x1f0c2e387110e26 0xf3453087c50d12 0x13343e682ef079e 0xfac2be85c90faa) (w 0x3743e682ef07a2 0x166a1f5ca610f8a 0x13bc48e459b89de 0x1676277859c8d83)) (q (w 0x146a2abc4ed0aad 0x13b42ac451b89d6 0x154e27685528ab3 0x2a0a2aac4ed0aa9) (w 0x5040d046f789de 0x164e27385928343 0xce219dc2db0675 0x5040d1433985b6))) (q (q (w 0x8c60a182308347 0x582116c1430459 0xb741d64161827e 0xea616e83a8875b) (w 0x67a1d5c2dd0755 0x4fc0b2419f8282 0x58e09f816282cb 0xbea17ec2d905f9)) (q (w 0x51426942fb85b2 0x13460a284d089a7 0x223226ac14509a9 0x27c55d47078962) (w 0x1c462528a948e1b 0x2a1a117c143045d 0xb6c33b471385ba 0x1c5616d8a7c8cef)))) (q (q (q (w 0x2a22446c4a51579 0x176400248cb85ba 0x176e2ed80048bb3 0x122e8c5d10009) (w 0x175400245d38ba6 0x17563028146800b 0x51a302c607028d 0x182c0a346078c12)) (q (w 0x51e30681468c13 0xb82305c65f05c1 0x1c742e342e18cc6 0x17c637c85f08b8f) (w 0x19a2306c6ff0d6d 0x1bfc308465f8dfe 0x186637f86188c23 0x1742331c7010ce5))) (q (q (w 0x1c0430245d18e02 0x182e380860a8c0b 0x181a2e9c6f10ba5 0x1bc433046078de2) (w 0x1636b80048cc3 0xb82304c6d70c11 0x1aa433642e18dae 0x19b635486a48cd3)) (q (w 0x19922ecc6a90bb1 0x193430b46658d52 0x187e326861e8c2f 0x134a2edc64d0bb5) (w 0xb7c26844d385be 0x135616f84d489a3 0x1342269c4e109a5 0x138426a44d189c2))))))) (q (q (q (q (q (q (w 0x137627484dc89ab 0x2bb2326c3d10ded 0x12d45584673896a 0xec41d983ea8d4b) (w 0xfae3e680dd05de 0x1aa620b840f0cc9 0x21a35bc4b10f0d 0x1da409b80fd0496)) (q (w 0x1ac426584690172 0xd7c1ad84450896 0x15e429985350652 0x1ac635b82e90732) (w 0x111c3b480bf0e29 0x1f2c22e8491088a 0x16bc28740bf8f46 0x132c08a82d10b5a))) (q (q (w 0x16942d083c7017e 0x15f4266896505ea 0x1e8c3e087cb0d62 0x2304286834d0732) (w 0x171c32c8ab51302 0x1f3c35b8943112a 0xcfc4718964817f 0x2fc2be87c3099a)) (q (w 0x250c44a8a990d62 0x1f3c55a89810a1a 0x250c44a89f50d6e 0x1f3c2e487d50a1a) (w 0xfac06e86b70c66 0x42c1bb40bf8f8e 0x257433c844b07f2 0x2ad44a187191302)))) (q (q (q (w 0xd0432d85328d63 0x2c342998a6b14be 0x2fc1da83410f8a 0xba406e86330f9a) (w 0x2c0c1a240bf87d6 0x8ea1f5c2ef0766 0xc441db46d782f2 0xba41a088ed0de3)) (q (w 0x14cc06e87cd07d6 0x2fe05f863309ae 0x161428686b711bd 0x1f1c3e784d90af6) (w 0x2bec43843eb817e 0x26944e785630832 0x143438c88c10996 0x29842e487d50a7e))) (q (q (w 0xf3c1d883cd0f8a 0x2fc3e887cf07d6 0x237a1f5c7cd05de 0xf5c573850d07ba) (w 0xfac1d9857b0b0a 0x1f3c26c87cd05de 0xa9416843eb817e 0xa640e181ae8def)) (q (w 0x230432746f9853a 0x16d444984468dff 0x230455a87031302 0x1c7614185288e03) (w 0x1692318c5d90c61 0x8342ee86670632 0x16442c785630412 0x230446f86d90de6))))) (q (q (q (q (w 0x14343d187c10f96 0x17243ea853f0d6e 0x2fc3e887cf0f8e 0x51a470c3eb069a) (w 0x1aa410488e7841a 0x1b644e785910ac6 0x1f043e588c111be 0xcf447b491d8f46)) (q (w 0x273c52f891c939f 0x14fc1da850d0f8a 0x23842e487d515d6 0x1f341f582e9069a) (w 0x2fc3e887cf09b2 0x238656e826287d7 0x160a4fac3cf14c9 0x1e1a514c57d07a2))) (q (q (w 0xd241bc4a65821e 0x29f634987c294ef 0x1f4454286cf0e31 0xec453f87c69507) (w 0x297e3e18a5f095e 0x2a1e1d983b114c1 0x263c26683311389 0x11e424689f50f8e)) (q (w 0x2a263ea853f08ba 0x237a54aca830fa9 0x15ec56385850a16 0x1f1c1988a95099a) (w 0x17243e18a8914fe 0x1f441f587cd05de 0x13345414a99817e 0xbc435887869553)))) (q (q (q (w 0x1f141988aa911da 0xe641d983b10f8e 0x17243e187d50f9a 0x2a6405f87d107d6) (w 0x2b4a54cc7cd05de 0x11742468ab1931e 0x2642ed4abb8faa 0x1e1c564c111157b)) (q (w 0x247401f85150cce 0xca4197833706fe 0xef43d187c10f96 0x1f5429f88790bca) (w 0x17721dec1150b92 0x16cc28b891d856a 0x2a9c35d858511be 0x1f2c26684d30af6))) (q (q (w 0x1c0c32785650f46 0xef45774acd9182 0x4545668a950652 0x13c434987c50996) (w 0x1f443ea853f1576 0x232c1f943bd8b92 0xbc428a8035065e 0xde42d285270f8e)) (q (w 0x1bcc4ae86cf08aa 0x23044a187190652 0x1f142bd84cd152a 0xef4205842507ae) (w 0x14fc3d187cb1576 0xef63e885c90faa 0x1a5254ac32906fd 0x13342bc85270322)))))) (q (q (q (q (q (w 0x1b3c460864f0a7e 0x1a5608a87d10e32 0x2aee438898f05a5 0x1d2456dc13b026e) (w 0x23b417883f30832 0x257426581150d2a 0x1f1446089430c9e 0xe641e783b1079a)) (q (w 0xbbc1f58a99077a 0x2fc2e487d50f9a 0x1f0c5448a5e877b 0x109434946958fa2) (w 0xef4543869507ba 0xbbc1f580bf0b92 0xbcc4ee43bd8f9a 0x145c28a88ce8d27))) (q (q (w 0x297e2348a8c8d2b 0x2ac2543c3991629 0x2a262d4845d0922 0x1da44c7846915a5) (w 0x1bfc16a4a998b52 0x4e4571c8711563 0x132c08a8a9915db 0x1f441de853f1512)) (q (w 0x13345824a89817e 0x1b2636485b29533 0xca419888f70f85 0x23b41cc890495df) (w 0x2a14482c4cd15d6 0x21e43658ad115de 0x16a43e687c5156a 0xcc447587c295df)))) (q (q (q (w 0xfec4764af18652 0x1f3454184cd159a 0x47c3e8853f09e2 0x1d243c387d115e2) (w 0xba41f58aef0856 0x1f44544840b077a 0x225c2d24a89817e 0x176c3414acd85aa)) (q (w 0x2bc61cc857e95df 0x2952586c64f05a9 0x2a245674a55843a 0x1f4429f8ad29513) (w 0x2c562ad852495a7 0x149258cca810ed1 0x23b43e184cd06d6 0xe641f982f106f2))) (q (q (w 0x2c6e29f87cd08aa 0x2c6c19489051505 0x2ad436587c50f9a 0x1f443ea887915a2) (w 0x1d2408a8ada920b 0x241420584190996 0xfac3e288c10c9e 0x2a243e3847b05d2)) (q (w 0xfae05f85c9077a 0x1da415380d30f7d 0x1e1a482ca8105a2 0x2aa2482c905023e) (w 0xed422a8aeb0652 0x1f342e487d507d6 0x1f1c23d82e9017e 0x115a05fc3bd1512))))) (q (q (q (q (w 0xf2446743eb8732 0x1ade35b87c69513 0x261256dc3110811 0xf741da8455067a) (w 0xef405f86b708f6 0x21e42f2810c817f 0xe9e1d38714877b 0x1c2458dc8950b41)) (q (w 0x1f5422e898f0b6a 0x1f543e98587091a 0x2fc3e682ef0916 0xb4258ec7cf0a1a) (w 0x25042234b1f8cb2 0x2c8655f85b49283 0x161c22e8b23931e 0x12343ea80bf0fa6))) (q (q (w 0x122e3e682ef0916 0x1f1c53084af14f9 0xf3c1ea8b1d0916 0x122e3e682ef08f2) (w 0x17a629f83310bd1 0x16d2530c6ff05a1 0x250615680c11282 0x1c044f2821d0ae1)) (q (w 0x17f416a4701956a 0x1e1c20c809307ea 0x4e409b88710e92 0x14f429945fd822a) (w 0x2c7624584ca94fb 0x14ec592c1c70ab1 0x1c3a594c533164f 0x11a415b85b515b2)))) (q (q (q (w 0x1da256cc1150b0e 0x2c7408a8ad915da 0x2fc3e985c90faa 0xfd4049878695b3) (w 0x161c2d186f312be 0x1d2420585c90faa 0x10943e283a1085e 0x1f4c3e682ef15b2)) (q (w 0xbcc38a4ad9817e 0x15b454c859e95db 0x2cae1a184589533 0x133c45e89ab1509) (w 0x1bfc48249ab8b0e 0x2b8e08a8ae2965b 0x1a2a597c3af15cd 0x2c62345c457165a))) (q (q (w 0x193c34583990bfa 0x2b8a345c1151182 0x115c59687490276 0x2c6622988f695c7) (w 0x1c163e8853f0e09 0x263c58c84590686 0x1f0c57183990bfa 0x2cbc3e28b1d0d16)) (q (w 0xbbc2e487d50b0e 0x2fc3e9848b0f9a 0x2982345cad90f8e 0x2cb45674ae3854a) (w 0xf34217874908ae 0xbbc56c87c70d16 0xf72217c48b0f9a 0xf72245c6b7165e))))))))) (q (q (q (q (q (q (q (q (w 0xbbc217848b084a 0x11a44a0442f8f9a 0x15242a388ce8917 0x25061d087c48d17) (w 0x2b3e2ed866f05f9 0x100a56cc3431651 0x21c416a4b1d8732 0xa62594c139022a)) (q (w 0x2cbe05c8b2d843a 0x1022043c08701fd 0x225454c4b318026 0x2a6658789430dd2) (w 0x111250eca1d0755 0xcc453c4b338662 0x2cd60ab850294f3 0x2cde24a849705dd))) (q (q (w 0x25fa59cc3990889 0x25bc2d84b3b8322 0x2cfe29f85b0967b 0x15ba5a0c3bb07fd) (w 0x9d41364b43899a 0x231e4638a74968b 0x15ea5a3c4d70a65 0x101a5a4c5950762)) (q (w 0x165c2be4b4b8146 0xfdc03c83ac969b 0xd741a34b4f87e6 0x2d0e10e8b4296a3) (w 0x11d633086a108e9 0x2b6a5a9c35f00d1 0xd442924b55814a 0xed45734b5786b2)))) (q (q (q (w 0x2d6e18283fe96b3 0x1f3457a82e501b9 0x2cfe2c38b3e81bb 0x15622cdc24d0b35) (w 0x14ec31981c705c6 0x1422319c4d7168e 0x34c14c4b5d8612 0x95e12b859c96bf)) (q (w 0x1da43c3846f0235 0xd6c324411b81a6 0x101a5b0c4d7168e 0x92411e4b638622) (w 0xbba5b2c29d0536 0x8741314b67860e 0xba41dc8a3496d3 0x1da41568b2096d7))) (q (q (w 0x1f242c3845d08fe 0x1b144684b6d871a 0x1f141c687c916da 0x1b163ea87d30b0e) (w 0x2a645b6c40b0995 0x161c1c687c90bfa 0x1f543e287c70742 0x1f542c3848b0ed2)) (q (w 0x122e3e287c70742 0x15c422382810b69 0x2ad4374898112de 0xe84245845d1286) (w 0x161c3e286c50f8e 0x122e3df87d50fa6 0x1f043e583871259 0x10dc3e480bf0626))))) (q (q (q (q (w 0x1b16106862c8bfb 0xb3c54cc55d0b41 0x8243164b6f8b66 0x11c433385dd16e3) (w 0x163c34585b70bfa 0xa9c3628b6f0b22 0x2ad432c889512de 0x1f043e585c71286)) (q (w 0x1f2405f83130f46 0x1efc3ea848b071a 0x17f6153888a88e3 0x2ce25b9c39915d5) (w 0x18cc06e8b398652 0x6cc0be85dc81bb 0x14f42ac891f0ac6 0x135427d86bb0c92))) (q (q (w 0x1a2417c850d099a 0x1f2c28e80dd0f9e 0x1f143ea83690f46 0x2fc17185650f7e) (w 0x1f1c1c687c90916 0x26044a18a2f08e2 0x1c644d28ab512de 0x14fc38e844889f7)) (q (w 0x13ec3e88ad30662 0x11c43e387bf0faa 0x13ee55a86cb1302 0x135434483450c65) (w 0x15943e283690a3a 0x119433286b905c6 0x13ec23387c10f96 0xc4c23887c70faa)))) (q (q (q (w 0xe343e4848b017e 0x14a40cb81468e3b 0x1f44198853f123e 0x1efc3d186c50e3a) (w 0x25bc36585c70cb2 0x1f2c2328665156a 0x1f5427d84670f82 0x2fc18984710f8e)) (q (w 0x11c61c687c90916 0xfca245c4cd16e5 0x102c53944fb85f2 0x1da4438898c8e3b) (w 0x2dce08a81370276 0x132a5bac41914e5 0x2dd43a48b730e3a 0x2dce1c687c90f8a))) (q (q (w 0x117423f898f0b69 0x161c55a896f16e6 0xe343e487d50fa6 0x1c0422e871696e7) (w 0x1d245b987c70742 0x1f4c2c3871d16ea 0x1f143ea838d0f92 0x263c361470188e2)) (q (w 0x4a455d46c38ed2 0x2bea38bc7270ed2 0x134a38bc7170d86 0xcc42ea8a830c1a) (w 0x3742db87d1056a 0x16442c787cf0d16 0x1694468850d0a2e 0x1e8c3e087cb0816)))))) (q (q (q (q (q (w 0x26044a188950faa 0xc4c2b28ab512de 0x2aee1c687c9017e 0x1f3c4538aa90a01) (w 0x169422c850d0652 0xc741918749120a 0x241605f840b0862 0x19941678209028d)) (q (w 0x11942d785170b22 0x2aec2d288d108ce 0x132c20589050f8e 0x1f543d187c10f96) (w 0x250c44a85c70cb2 0xe343e480bf0626 0x241610682ce8b5f 0x16d42c8858f0d16))) (q (q (w 0x122c5424aa98b6e 0x2ad4365833114f2 0x2aee0d485588917 0xd14266853b0c92) (w 0x122c3e880dd0d12 0x2aa44c7847f0f8e 0x1f043e587cd08ba 0x1f143ea83690f46)) (q (w 0x25bc4c085c70cb2 0xb941718471156a 0x1f2438080bf0626 0x2ca438b4471871a) (w 0x1c0423885af0d13 0x171c32c838d0f92 0x18cc2268af488e3 0x2aec29945af8f9a)))) (q (q (q (w 0x10ac26546338a76 0x1c5e34484ca8e03 0x1f242e386590e3a 0x2aee3ea87d3071a) (w 0x2aec22e847f1645 0x1f4c2c3838d0f92 0x196438b4afb8faa 0xb941828b408e2f)) (q (w 0x2c8c26d86489647 0x263c29e8491085e 0x2cfc2da85b10fa2 0x117455a871d12de) (w 0x1f4c2c38afb1576 0x1f2423887d506d2 0x1bfc344471d871a 0x2fc21486898996))) (q (q (w 0xe343e484710e3a 0xbc4182865a9577 0x1f341da886f15d6 0x196e05f842905ca) (w 0x143a57dc307080d 0xe1c2d285a10b5a 0x2aa406e87cf0a1a 0x22544c0896f0fa2)) (q (w 0x2ad4460848b0cb2 0x1f2c3e685c71286 0x117418987a30f82 0x2fc32d87c705ca) (w 0x1f24238871d1576 0x116206ec7d5071a 0xd1c22c44718652 0x143e1dc8a7e8917))))) (q (q (q (q (w 0x1bba32dc23904d5 0x172406e471d8bba 0xbba06ec38d0f92 0x2c92241c4870906) (w 0x2aee299853b06c2 0x2c96303861b0341 0x9cc1388247047d 0x14ec2a881ac9653)) (q (w 0x2945b14b738a66 0x2dde1dc845496eb 0x2a6a5bcc2a705a1 0x184c0b14a9b8682) (w 0x2df611e829696f7 0x2dfe2ea8619033d 0x2e064a186e90ad9 0x29f25c1c0451325))) (q (q (w 0x6841454a7d8652 0x2e1e01380b4970b 0x2e2617282e9085d 0x13ea1d3c39f074d) (w 0xa5a27dc71b0742 0x43238dc2390352 0x2be42694b8b8122 0x2e3e11c8298971b)) (q (w 0x2e4626688d309ed 0x19a5c9caf909a9 0xedc2bd4b95806e 0x2e6611c8af2972f) (w 0x2e6e26a860d0ba9 0x238a5cec33f06f1 0xfcc2228b9f8652 0x2dda4afc95f127a)))) (q (q (q (w 0x2e8656c8abb05d2 0x2e8e47483cd16ed 0x19c25d2c30b0a01 0xf344744ba7806a) (w 0x299601f8a649753 0x6b25d5c33d16ed 0x15c1bf4bad838e 0x2ec61748baa975f)) (q (w 0x11625d0c3431741 0xbf41f94bb38906 0xb9417f8b40976b 0x2ea61ea8ba89683) (w 0x17125dbc30106f1 0x2c6422c4bb98c9a 0x235258cc34311d2 0x161c2da4bbb8616))) (q (q (w 0x2efe18588d6977b 0xbea45dc8bb0985 0x1f3a5e0c60b0cd6 0xb9424d4bc3953a) (w 0x82410685dc978b 0x144c0ae84f8978f 0x2f2604e81108a27 0xe024afc3a112bd)) (q (w 0x29643df4bcb8606 0x2f3e01f8380979b 0x2c0a5e8c35b1471 0x135c3e68b0385ca) (w 0x2f4c2ba8b9697a7 0x26b22bac51d09ae 0xe543938bd380ae 0x2f563e480dd0f86))))))) (q (q (q (q (q (q (w 0xe541c080570e4d 0x1f225ebc3f305e2 0x227c3e248c7918e 0x231c20580dd0f86) (w 0x231e3e488c70826 0x10ca5ecc3fb06f1 0x1c1a5edc2e305d2 0x5f45bd4bdd813a)) (q (w 0x292e1ad8a4a96f7 0x2ab2116c62f0459 0x2ab605c8ab90196 0x2e9a55ccbbb0a11) (w 0x2a0c36585270726 0x1f043e584cf156a 0x2e9e3e8853f01ba 0x250c4ae82fd07ed))) (q (q (w 0x14a4017810e9777 0x2eea5efc19d018e 0x199c4ba865f157a 0x11b423584bb0726) (w 0x2eee22e8b18957b 0x1f2446384630f8e 0x1f3a5f0c0dd0f86 0x2f8426e8ba7177e)) (q (w 0x11b423580dd0f86 0x1f4c3e488c708c6 0x46c1f54be18faa 0x197c17e87bf07e6) (w 0xe4c55e897517be 0x11743d187c10f96 0x118c3e3846d08d6 0x14fc06e87c9118e)))) (q (q (q (w 0x2b442f288c10d56 0x12ec55a86cb10f2 0x1f1458c87d1174e 0x117406e87c317c2) (w 0x118c3e3846d08d6 0x1f543e987c9118e 0x1f0c5dd88c68237 0x89c50643eb81ba)) (q (w 0x2af60ce852a941b 0x23c208dc11b0f0d 0x46c06e87c3076a 0x231c3ea84630f8e) (w 0x5e458348f18f92 0x23dc1948a82974f 0x3743e184f109a6 0x5e418785069507))) (q (q (w 0xe4c57c8a829777 0x15941f587c10f96 0x1f1c08d846b08da 0x231c3e487d508c6) (w 0x1ef40638bcc9507 0x443c3809d1592 0xe04333803f14ca 0xfcc04582f105ee)) (q (w 0x1e8c3e087cb07ea 0x874016828e9593 0xbbc3408a29000a 0xbc41818079169e) (w 0x1e1c1c0810d021e 0x2e40698a650f7e 0xcf4564839908ae 0x21e42f28ad111ee))))) (q (q (q (q (w 0x2a0c3e783eb09b2 0x11ac3d187c10f9a 0x23c43e2856508da 0x1da406e87c30236) (w 0x1f5423187c708de 0x12ec463845d0f92 0xeea08dc8c70f92 0x15c4db47bf879a)) (q (w 0x1f241ca872711e3 0x2a0e06e87c30f8a 0x23b2564c4bb0f91 0x2ed257cc5010646) (w 0x2f361c989750cbe 0x1f0c43c8ad117ad 0x2a0c1d087c901ba 0x2f32541c7c70fa6))) (q (q (w 0x1f043e5887915a2 0x12ec5414bcd81ba 0x2ae2541c8c70f92 0x2a0c18583eb09ba) (w 0x2a0a55cc0dd0f86 0x2e45324bd787d6 0x115c43c85e5135a 0x2a0c463845d0732)) (q (w 0x1aca532c0dd0f86 0xbc45e685010b12 0x1bcc56883f306aa 0x1f2453288c110f2) (w 0x2ae43e284f1118e 0x269c3e98bd709ba 0x2b245e187c91572 0x158416a46b3918e)))) (q (q (q (w 0x299644a864f0b4a 0x2ab2541c9431182 0x1ef41de8adf043a 0x1d2404580a30f0e) (w 0x2a0c2058421080e 0x1f2406e87c30616 0x1692556c11b0f8e 0x25d430684d3162a)) (q (w 0x10f444a86cb0726 0x1f445e68943156a 0x2ab43e289a70aea 0x1f0c3e087cb09e2) (w 0x1184359856501ba 0x1f2446387c708be 0x16822bacbc30236 0x12ec2ba49a7848a))) (q (q (w 0xbba25dc8c70f92 0x15c2bacaa11796 0x2f2a556c7cd0766 0x16541778ab980ae) (w 0x2ab422a857b067a 0x1f341f584d9153e 0x1acc463845d0f92 0x3743e184bb0236)) (q (w 0x1f2446384bf17aa 0xfae1d083f48237 0xca418589410895 0x1f1225dc37f0702) (w 0xbc4185843f07e6 0x1a6c56883810976 0x12fe1d083f28977 0xcfc3818b3f0fa1)))))) (q (q (q (q (q (w 0xc743e2842f12be 0x102c1c0837f0616 0x102c2c38b0f00ae 0x3743e181390996) (w 0xc7448046b38236 0x1f5435987d3017e 0x3743e181390996 0x21e2359c7c70236)) (q (w 0x1f4c2c38b0f0976 0x1f0c1c0831d017e 0x15c205811b01ba 0x132c3ea87c70d66) (w 0x46c06e87c30272 0x2a8418e842e8977 0x132c25d80570702 0x46c06e87c30272))) (q (q (w 0x23040fc8b0c8977 0x1f0c1c0832100de 0x1c0c55446b381ba 0x1f0c02b86b28f93) (w 0x1244217813901ba 0x2c3a359c11b0976 0x11142a385ad0e26 0x1c0c34d85631552)) (q (w 0x21e40fc864f0db2 0x1f3c037850d1182 0xdfc18083210652 0x1e8c3e087cb0702) (w 0xc4c02f80dd0f86 0x10bc3e386b300ae 0x12ec22e849108fe 0x3743e1811b0272)))) (q (q (q (w 0x48c16a43218faa 0x21c4460864f0f0e 0x2c82190c3210e4e 0x263c3b487c708d2) (w 0x12ee3ea85870642 0x2aec217830109b5 0x2c641a1847b06f2 0x263c2c384bb0e0a)) (q (w 0x3743e1811b0aca 0x259225dc3210faa 0x16bc56c84cd14d6 0x1d2437f86c28b5f) (w 0x1f4c05f83210862 0x1a22359c11b0976 0x2fc1718b890942 0xc8408d84bb0fa6))) (q (q (w 0xbfc43746898d66 0x2e242d78b188d87 0x1a2436187c505c6 0x1f4c08d80bf0d66) (w 0x37606e87c30976 0x2b4c2e3845d0e2d 0x263c3ea86b301ba 0x46c2e483210236)) (q (w 0x46e0c8852681bb 0xc8619181890a35 0x12ee2c8858f0d15 0x111a2d7c3910ccd) (w 0x135c47646898182 0x7d40bb84d88d67 0xc3420346ff8356 0x1c4e1c687da8e0b))))) (q (q (q (q (w 0x1fa238bc1250f11 0x1c9e29e853f0a6e 0x101a3d1c19103c5 0xe3c39447c38856) (w 0x1f82463c7db0f9b 0x6ac3f44901871a 0x257e0d5829c9283 0x14ea4b2c01503e9)) (q (w 0x2504393498f89ae 0x1a2a393c7bd0a7e 0x17624a0c5150a2e 0xbba535c0c50192) (w 0x51a54fc491091a 0xa72550c1fb03fe 0xa6a556c29b0492 0xca41be4ac981a6))) (q (q (w 0xf5c1e6857a86fb 0x2c3602a81f495a7 0x2b4a587c1ab0535 0xbc33b4b1589ae) (w 0x2e2600c81f69633 0x7da519c3d51465 0x140a4f6c1f513da 0x1a1c1f94bc382d6)) (q (w 0xd741a246878896 0x2f5629d8bcd8a6a 0x55243fc87f09f1 0x340344bd78fca) (w 0x2f8602c81f497bf 0x2b36102850d1599 0x2c9e5a384d7164d 0x2c54563832305dd)))) (q (q (q (w 0x2a1c5424be389ae 0x2f960b581ee950f 0x3dc07c81cf0075 0x2f9e15687648077) (w 0x2fa6186805706f5 0x115a5f5c96b08ad 0x183a5f6c2ef07aa 0x183a5f7c9ff11e2)) (q (w 0x183c18689ff1162 0x89c2b748b193fe 0x1c8c1ca879497e3 0xfbe1f7856c97e7) (w 0x8f25f7cbef17e5 0x181c33a4bf5849a 0x2fde00a84068ceb 0x279e45e89e70ad9))) (q (q (w 0x158c27c81d90a4d 0x2fe64d288d30d9e 0xde25fdc62b03c5 0xfec48a89ff08a6) (w 0x11625fec8b10c1e 0x2be2500c9151402 0x22c430783fb133e 0xfec4dc89fe97ff)) (q (w 0x2b32600c8b10c1e 0xcf445b86df023a 0x267c02b873506f2 0x283c1fd840b13fe) (w 0x13745ff89951802 0x22c41da8bef0956 0x2ff4500860f122a 0x183c1fd89ff0702)))))))) (q (q (q (q (q (q (q (w 0x227c4ff46df9162 0x2142307c6df0c1e 0x23dc4ff46df950a 0x2454458860f089a) (w 0x92612482ca8c1f 0x101a165c95905a9 0x5240d848b18f7e 0x15ec126823a8363)) (q (w 0xe3c39a49158b06 0x26561da858292b3 0xed42bd824d0b05 0x93411d8582849b) (w 0x29b45f6499f876a 0x28060ba827093ff 0xa7c15382990fe1 0x29141e68406941f))) (q (q (w 0x27bc1434bed861a 0x2eb429949ef83c6 0x2fbe2668bad8a76 0x14225fec3230a0d) (w 0xc141774bff8616 0x300e0ad89de9803 0x14da602c4cf0ad9 0x2f02603c3290a7a)) (q (w 0x27942b84bc185b2 0x302e31581e09813 0xe02606c22704c1 0x13844ef4c0f87f6) (w 0x7442ac49df85be 0x304e0088b289823 0x305600880130a11 0x142260bc5870b41)))) (q (q (q (w 0x89c1f44c19802e 0x27564ea85b29837 0x212a60ec3cf0771 0xaa41434c1f82be) (w 0xc045fe42a9843e 0x308e2e4860e9843 0x15ba612c5871089 0xd7429d4c27899e)) (q (w 0x13c391435d8a6a 0x10c3974047808e 0x372021c0470f1e 0x13c4574047930a) (w 0x307e60f87e09853 0x2741fa4c2b871a 0x1e3c1c68794985b 0x28c61a08a30985f))) (q (q (w 0x1f6a618c38d103d 0x2444c94c339202 0x30de1c6878e986b 0xa6a61cc38d102d) (w 0x30461ae85351822 0xa9c50dca1b0b8d 0x67c2ec861c9877 0x7cc00881ee833f)) (q (w 0x30fe1c687ee987b 0x1e640aa81a51879 0x310e3cc81549883 0x1c8a4eac9d50b41) (w 0x27c1394c45871e 0x28a43604c4782e6 0x22ec2d146c18afa 0x91c13482789177))))) (q (q (q (q (w 0xc3c00d42698302 0x312e26b85089893 0xa5a626c4d70a05 0x6040f74c4f849e) (w 0xbc42844c51830a 0x31561608b7c98a7 0x2c262bc3cf076d 0x69c4f64c59804a)) (q (w 0x153c29a4c5b83ee 0x694508829a98bb 0x313e1238c4e9423 0x1dc262fc3950e41) (w 0xe3440c4c61871a 0x3196210875498c7 0x134a633c24704e5 0x31ae2ee8c698d76))) (q (q (w 0x31b622d8a6d068d 0x2cc2637c17304e5 0x15c2458c0131162 0x288441245719366) (w 0x1d042c3873e98e3 0x31d617c87da98e7 0x232a63bc4cf0fcd 0x2f5263cc3330656)) (q (w 0x16145784bd58356 0x25664ac881a95e3 0x25641ca838d0e5d 0xb8c17284a092b3) (w 0x31f629f879c98f7 0x31fe60a817703e9 0x310c640c1691619 0x1540f94c83834a)))) (q (q (q (w 0x1540f64c839906 0x25920f6c21302d2 0x53c6204965801e 0x158a620c1cd0292) (w 0x321e1028c858a1a 0x1752564c2c31591 0x183c5724c898cbe 0x1b2c2934c8b8972)) (q (w 0xcc43c94c8d956a 0x32461988448991f 0x13da649c0d308ad 0xc8c28d43ef87de) (w 0x149a64bc18d192b 0xc744534c998336 0x55c1304c9b8646 0x327e0c68270993b))) (q (q (w 0x2e5c2cb823b0a36 0xd1417486f115d6 0x2b1c00b80190f32 0x135c18783090622) (w 0xa1c07e8be69943 0x2ad4147893f0172 0x327c62181c50386 0xf7c2ca823b0f42)) (q (w 0x27d41d9857b0b32 0x253c650834105de 0xc2400c8017158e 0x135c3cc878b0622) (w 0x3f610e8191061e 0x1e641a08a6705dd 0x17245f9459989ae 0x1bc45758be780d6)))))) (q (q (q (q (q (w 0x16641a282e906be 0x346218ac70312 0xa540d48309182a 0x135c3cc80fd046e) (w 0xd041db40fd861e 0x28a4188830905de 0x135c3cc80fd0b06 0x2b1c0a4851a81fb)) (q (w 0xecc2bd85950ab2 0xd7418482ef0a6a 0xd1426b879901fa 0xc3c26b80fd06ba) (w 0x166664f850281fb 0xbbc1db854d15d5 0xba4593454d89ae 0x1d1420c8af6993f))) (q (q (w 0x6341cc83d30166 0x327c2ca851b0af6 0x3400b854d162a 0xc443c88ac70a16) (w 0x135c3cc8793095e 0x2d1c187878f05e2 0x16542ac454d81fa 0x2bde17483b30af6)) (q (w 0x146c0c4806b1889 0x3457b82ef06ca 0x1e3c3cc8ac7182a 0x14ec5a381c7061e) (w 0xc242a684d701fa 0x8dc0bb81ac81fb 0x23c2eb43658afa 0x99413081fd0402)))) (q (q (q (w 0x1bf43158add03c2 0x1e1c0d6827d0b42 0x1e140bc81770f12 0x23e0c881570f2e) (w 0x2be404780b30e89 0x229c28585650016 0x5412c85850482 0x53c1b282530f32)) (q (w 0x23e26b80fd0a12 0xd962be8a290b39 0x310c2d481a90dae 0x135c2848183011e) (w 0x142229dc0fd114e 0x30545f3454d8dae 0x14ec3d0851b064a 0x23c62181c1038a))) (q (q (w 0x229c26b85090306 0x1bbc2c9408f81fa 0x7f42ee841d0a77 0x158c49085a50b42) (w 0x18e44a989a50de6 0x54059874504c2 0x14240ab87970f0a 0x5dc3c3441d8f12)) (q (w 0x8d4123824b083a 0x9042cb857d043a 0x146c57c8c43064a 0x15943cc85a90a9e) (w 0x229c28481830a16 0x23c29a853d01fa 0x310411d441d89ae 0x153236bc14f02ea))))) (q (q (q (q (w 0x9822a6c4d701fa 0x81c2b186e315ba 0x1e2460a806b0e46 0x1b5c3c3854d0472) (w 0xc942ce857d043a 0x55c285851b05ca 0x3f445385090306 0x74c0e6814f0a7a)) (q (w 0x14d420e835d0ab2 0x1d5a047c4d7011e 0x1d4a07ec4130832 0x3f607e882b0842) (w 0x205a20ec33110d5 0x16ca2a6c751082a 0x19d419d46d79266 0x24ce11f826a914f))) (q (q (w 0x7d257bc08f0f3d 0xdfa0c1c1890306 0x2e2a58ac2e30692 0x4c43ca4117822e) (w 0x2da48cc9190e46 0x13c3ed4b478106 0x28ce2148a329717 0x30b2589c4b11625)) (q (w 0x12b41f54be7896a 0x30b60528c6e87d7 0x129a546c4af1519 0x12bc52f44a7896e) (w 0x243e258890e94bf 0x21e25e4c4b51791 0x5144ef4c418956 0x2bae4d18aea93bf)))) (q (q (q (w 0x13ea50ec2dd1439 0x5040cf44fb895e 0x2cc60078b30833f 0x1a1a345c4e50d15) (w 0x138c4a04687895a 0x12ee27284ba9283 0x1ac2601c13f1805 0x12b425f46b1896e)) (q (w 0x12fe2578a78895b 0x14a0e3c1c70aad 0x2ca22f6c5d30bda 0xd0c4474a7982e6) (w 0x327e22e845698df 0x7d2650c4cf09f1 0x1352651c03f02ae 0x13b43244ca58d76))) (q (q (w 0x209c17c8866994f 0x32ae00782709953 0x32b62818b5d0a35 0xe02657c50d10cd) (w 0x6b429a4cb180b2 0x32d602d89d09967 0x32de29a835d0ab1 0x218a65cc50d10c9)) (q (w 0x161c41b4cbb8a1a 0xcc42954cbd906a 0x3306051826c997f 0x1362661c2390d81) (w 0x8e432d836502de 0x331e1d0856c998b 0x2182664c4911485 0x333642e8ccb8b0e))))))) (q (q (q (q (q (q (w 0x13a40aa4ccf82aa 0x334e119815499a3 0x192a66ac1b716fd 0x35c14d464b8c12) (w 0x33660f5837e99af 0x136a66dc1ab1879 0x16c4f84cdd82ee 0x337e1da857a93e3)) (q (w 0x334a670c0d308b1 0x338e14e829b057e 0x9c2672c05503ed 0x334c1364ce7802e) (w 0x199a674c01502da 0x16c0fb4ceb978e 0x33be129857c99db 0x100c204831d1471))) (q (q (w 0x33c606987649473 0xa5a679c3870ccd 0x446554cf5853e 0x33de181837a9957) (w 0x14d267cc9e50add 0x1c8a67dccb7039a 0xca422d4cfd840e 0x34060ba826a99ff)) (q (w 0x334a64fc399193d 0x340e136827102de 0x16d2682cabf1779 0x1c0c578c44715e2) (w 0x341e43c88c10d36 0x1e72684c2f90f1d 0x34363cf8d0b811e 0x1a2c4a084170b3d)))) (q (q (q (w 0x21f41b886bc9a1f 0x34462c385b30e06 0x231620c80951189 0x15ba689c22704c5) (w 0x314466846d78dae 0x89c36b4d15989e 0x5c68146d7854e 0x5bc2818509031a)) (q (w 0x346615e82989a2f 0x346e43c867b06ed 0x347629f82b70b6d 0x55268fc5c90ec5) (w 0x207c0aa4d2190b2 0x20840af87da9a47 0x221e44384f89a4b 0x285a693c0bb0ee9))) (q (q (w 0x133c41f4a178336 0x206c19888389a53 0x349e0658d269a57 0x1d4a696c19103dd) (w 0x862697c09d0122 0x32c3b2421982be 0x12c43c74d318182 0x24c3f84d33895e)) (q (w 0x1f7269ac74d0f16 0x34de697874b0126 0x2a3269cc6cb0a51 0x21240aa4d3b9302) (w 0x34fe42a81549a7b 0x171a6a0c3290a51 0x28e422b4d439816 0x27726a2c3b514da))))) (q (q (q (q (w 0xc8c4374d4786aa 0x2f445ac431f863e 0xed422b8a2d063e 0xbe402783769a93) (w 0x353604e82649a97 0x178e10285e3190d 0x295243fc87f059d 0x168413084f90b0a)) (q (w 0x295644a85e1145e 0x31726a7c2371699 0xd0c5d74c5d8352 0x354610282d2975f) (w 0x16ca6a9cce904e1 0x1aec2c285dd0a92 0x355626684d50afa 0xa1c14480310341))) (q (q (w 0x355e027881a8343 0x245c3f4815f10c5 0x18b44354d5983ca 0x22ce459862c9ab7) (w 0x32626aec1850429 0x61c10a4d5f8a7e 0x1e6a6b0c06d00d2 0x15fa6b1c75d023e)) (q (w 0x53c5234d658472 0x74c0e6806c948f 0x5240ab8cac83a7 0x359e0c881ad03c2) (w 0x23026b4c16903e9 0x1b045794d6b8c1e 0x147c299883295e7 0x147e19484cd0a7a)))) (q (q (q (w 0x2bca6b6cac515b1 0x16445cd4af38472 0x11ac3324b9b8b0e 0x2476158891c9adf) (w 0x163c18c85471725 0x26942d085630b0e 0xb3c3298655112a 0x24ec6b6894e9727)) (q (w 0x20b44028b929adb 0x169444b82ce9ae3 0x158c2a48b9a912f 0x195444a89a5117a) (w 0x225a6b9c50d0ca6 0x30f26b8c50d1ae2 0x1fc46bac1ab19f6 0x35c46bbc5a9054e))) (q (q (w 0xb3a6b8c833099a 0x172430785c70cb2 0x13526bccd71106e 0x198422f8445073e) (w 0x1b4c36a88290c1a 0x205c299854b0686 0xe3429e851f037e 0x1a6c2b183930722)) (q (w 0x201438c8879134a 0x183c41984cd105a 0x147e41b85c91056 0x35e22a5c1250f21) (w 0x1b4e2868d710a3e 0x7840ad8b931ae5 0x14f441b85350322 0x26943078c870b92)))))) (q (q (q (q (q (w 0x193c32a88b51182 0x13343d6882d100a 0x1b4c3e2850d1066 0x16b42d046d5859e) (w 0x250c44a89a5190e 0x16a46b6850d0e32 0x133436a851f1ae3 0x1b4c3e2850d1066)) (q (w 0x1b565c988968da7 0x230244bc9230b41 0x2e6c2d086f31ada 0x13343d6882d0b52) (w 0x152c58f49239066 0x1724307882b0b8e 0x253a491c923106e 0x16ba5c9c93b1742))) (q (q (w 0x248a6b6c41b083e 0x1b4c10682090a1a 0x35b412285dc9247 0x250c44a85a50b42) (w 0x20dc2e4860f1056 0x20b440289231aee 0x143441984cd0f5a 0x8143e2820d0412)) (q (w 0x2a9465e46d38da6 0x4243c849238b0a 0x1f7410e82631adb 0x1fc42c289230afa) (w 0x20dc31685a105aa 0x196456e88c1112a 0x1b8e37186d90dba 0x11745b64d738ac6)))) (q (q (q (w 0x16dc2d281151af3 0x19644b7889505a2 0x35ee2e38ab51286 0x253c02b8a050701) (w 0x19926bdcd7b140b 0x14a42d2834f0632 0x237c36788950b1e 0x281429f87191286)) (q (w 0xac461e81470322 0x1eb441688051af6 0x1e42502c53f0a1a 0xb441448105820a) (w 0x281441b4d7b854e 0x83c104820d0e62 0x14fc2868d7303f2 0x321a502c5cb106e))) (q (q (w 0x28143e282050dc6 0x14342678835099a 0x1b8e36988370a7e 0x7cc1bf81911a81) (w 0x152c16a4d4180b2 0x35fe2e386591afb 0x143416a84c10b49 0x22542e386591056)) (q (w 0x1b8c2e4860f1286 0x360e5e386ee9b03 0x168420d82450b26 0x205a6c2c2d10b4a) (w 0x1cc42af838d1a82 0x7e4102820f0f8a 0x1b4c38c86cf1b02 0x1b8c2e4882b0c1e))))) (q (q (q (w 0x1b8e2a582d08da7 0x16ca6c0c02d0345 0x11ac3334d878abe 0x26a46a04d8988da) (w 0x32da6c5c8170e06 0x68414381b30322 0x13342b28b929b1b 0x145c2d04d8f8b52)) (q (w 0xd942c282411aaa 0x23046c788350afa 0x25bc44a8d8d043a 0x193c32886530c7e) (w 0x1eb441681d70c5a 0x187c41985a9099a 0xa9c36984d10d76 0x359c29a4d558fe2))) (q (q (w 0x14541aa86649acf 0x16cc2db85630b1e 0x25bc4d28d670a7a 0x193c3288655116a) (w 0xa9c6aa87c50c5a 0x133441688050fe2 0x134435c88331062 0x142c2d04d558da6)) (w 0x6440f081570a06 0x1b4c41884cd0a6a 0x194c44a864f116a 0x1acf))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134346),(29,66498447071048940483936400),(33,113259361722383),(35,13825851438),(67,544757697290793403921059741836),(71,133606435250206),(95,1094498417932353582),(110,11677712430),(121,14832607381),(126,123159664853081),(130,963822552831238171),(139,86441664338046867269173273),(141,1630397080600928354),(163,14905419600110310195234),(176,1324087980348211239),(177,1324114368627277863),(178,1324114369164148775),(193,128104850071694),(207,19949416053143706691321866),(208,777516413555760094553181634604),(209,10994736881380184383498),(216,128655344099497),(227,130307833036971),(233,1067448230181216398),(246,96218677321873),(267,11879694480),(268,3837386676579804241942),(278,14757656497436332810258),(279,282280554095039643588122443794),(280,11289920815357093109778),(292,1135011021960085660),(294,1094498968963571893),(299,138554908508349),(308,12416606375),(322,7505387856700126030729720984199195),(326,1612380482799722594),(327,423370803921633306),(340,11585118260682304167978),(357,247724370334842902),(368,14794739153262386675778),(381,1468220762757857351),(382,1468229558850879559),(399,1094502817254269129),(400,15638143153),(412,12175256455500821782538),(413,12175328513094859710474),(430,129207784546474),(434,1135040711928217778),(446,113812741644303),(467,284756435538809092576119423010),(468,12470404365078758055954),(469,12470512451469814947858),(470,12470512453668838203410),(478,423355959239458838),(494,117659421892654),(500,4612203984617176752178),(501,12618090910408166268950),(503,35063091988392191936053318),(512,972895731106103367),(526,9298212923638247186507),(535,1013422079767593006),(568,120960977158219),(570,2515266406971510306941989988876316),(577,1026942225773822109),(581,8634067138824441004186),(583,1139536065151606984),(590,1135030266232520860),(591,1094495120471548054),(595,10551893412126692425745),(596,12765845008632473411666),(598,12618090910408166268998),(605,37783248892002355976142882),(607,481935743771099215),(616,194620672491619),(617,194621209362531),(618,194621209395299),(620,15705358563),(621,16242229475),(622,16242262243),(637,4243215057748501389391),(647,599233709292125307270466224332),(649,1612345298024587305),(653,15638003880),(655,529875817425728983580509970480),(669,15053101674829869383732),(677,117654254436385),(678,7896134288640320413774),(681,138554371817676),(682,138554371817644),(683,130307833036972),(684,138554371571884),(696,1860050425496617010),(698,1026941125792489614),(713,13724936101522781667380),(716,8523413676186255278230),(717,134706416484531),(718,138554908508340),(723,21475221536),(727,15052993577441682849858),(732,1058459724436398255),(739,3539038),(742,1751936541212688394),(743,1860046026913366058),(744,1769950939722170378),(745,1787965338231652362),(746,14315123789751604543522),(747,2312442300355490579888528234397714),(748,1823994135250616330),(749,1842008533760098314),(750,15089887040847405711394),(751,138546317778974),(752,3449143),(753,59380540497952),(754,3514655),(755,3547451),(756,309517352055422027111600873532),(758,193138595101796551330933891082),(760,3449113),(763,1094478076094898346),(765,91583030719784140222488590),(766,563001634427633696),(767,3547423),(770,14499591230488700059682),(771,14647165183078376472610),(772,14794739135668052885538),(773,14499591248083033849922),(774,3187043),(775,1835103),(776,3186983),(779,3350823),(780,3186987),(783,3350827),(784,102266998014131),(787,2482270),(789,3547439),(790,175930249535536),(792,1382641371768307722),(793,9298217483320551882939),(795,2548015),(798,423388948615282714),(799,3383611),(800,423371354281492506),(803,2842939),(804,8707921672962785788108),(805,11695686131284848214050),(806,16443400371),(811,2892097),(812,3547457),(813,1094477526137757862),(814,121510465020114),(815,3187015),(816,14647165200672710262850),(817,3219787),(818,14942313105852063088706),(819,15052993570294320398402),(820,3318087),(822,3318109),(824,2028463814962558657141726528421898),(825,10551929453568162258970),(826,12212194965348715659298),(827,32039412254177977467813898),(828,3481935),(829,3514703),(831,3187027),(834,1695819),(835,27506309415048039130251290),(836,104575551798932480008347677),(837,309517956149306867213540851746),(841,16617114724944771795730637837180223498),(842,259997634494815537700442308642),(843,15772377295),(845,3514715),(850,396364600662482975),(852,14942313108601580388418),(854,15348127970173423124512),(856,27506272499040244306853919),(857,8966176092744169619654),(859,119858445148206),(862,196819494387782),(864,1135040711928258738),(865,8966104026902922125513),(866,175930249535529),(868,1661896989761962044),(869,3416427),(871,3481963),(873,117654657196118),(874,309517050192938038122489806896),(875,37783212025555599678201911),(879,109417084843002236905455690),(880,32644945174212514352021530),(881,1441269535012995132),(882,1860050425496748114),(883,13892903054),(884,3449203),(888,1040451374918820039),(891,175925820129309),(892,1053945129088696474),(895,8375664079363223412878),(896,1013430876867133593),(898,118761685901462),(899,10551947470165694996502),(902,12282306713),(904,12765709902292852490266),(905,113261912268854),(906,247615514018881117783834509330),(907,100062068129825),(908,3473502),(909,8966176069101918019757),(910,13761721467540317995042),(915,61057653792546199668441134),(977,1360181098931675150),(991,133055538471123),(993,1013428126947156118),(996,8357145076112252484184859155595298),(998,100065222451254),(1079,1094495120471548102),(1080,11678122033),(1081,196819561537603),(1082,196819561537571),(1083,1026938926232289433),(1084,3506270),(1085,11142049619144025038865),(1086,3383655),(1087,3837386691973302583334),(1088,3383583),(1089,2629919),(1090,15369683039),(1091,1364647868610920486),(1092,126458870440032),(1093,51681073430560),(1094,563003285842886688),(1095,113813010899089),(1096,19260637216),(1097,102816283074587),(1098,3449209),(1099,63778923020336),(1100,3088753),(1101,13893157015),(1102,118761685901510),(1103,14497276111),(1104,2842718),(1105,21475098641),(1106,8264979067335235330075),(1107,17614299378252118969355661541422415882),(1108,11179150264627227738126),(1109,118761685827727),(1110,2351198),(1111,423355959239426062),(1112,1089990971020722319),(1113,4612172457768705810480),(1114,3383599),(1115,1026940026482163865),(1116,3088687),(1117,4280081525947692154912),(1118,206715971493976),(1119,8486484160886587252763),(1120,3383390),(1121,6980091992),(1122,468422193693638681),(1123,113261912653878),(1124,2891870),(1125,247615514129579597174357114890),(1126,522474188201197638),(1127,2028448957264014187371642338213922),(1128,7785398360),(1129,3481959),(1130,13893157031),(1131,127008761307334),(1132,127008761307337),(1133,63778587394136),(1134,27649802344),(1135,7785480286),(1136,238047958810646),(1137,13893189703),(1138,25233883239),(1139,14905419600110645772322),(1140,1058466873409683663),(1141,127008023109834),(1142,1040456873416392902),(1143,1094495670428688586),(1144,14430101649),(1145,113813010628679),(1146,199568609050672),(1147,1695946),(1148,129206509478030),(1149,1026937277166223559),(1150,13892698183),(1151,129758144512043),(1152,123157516771382),(1153,1058448728514674830),(1154,21475328041),(1155,11142297321521979711530),(1156,101167352111254),(1157,1058439924568932382),(1158,13892116495),(1159,10551947470165694996494),(1160,1049439330438029478),(1161,1040440377856114857),(1162,1094498968359354550),(1163,11142315338119512449038),(1164,15033565217),(1165,127558852591791),(1166,15089999657227509891106),(1167,1711436585125765173),(1168,202317387653161),(1169,76170665527916091600183382),(1170,59380607942704),(1171,563008784206331952),(1172,2629947),(1173,247617025176151133020431597584),(1174,2028478672963555933725056765018140),(1175,1044962122311065775),(1176,1139513522008596634),(1177,8929061902373466046630),(1178,55314591967526261657600136),(1179,3514721),(1180,3121473),(1181,14631485535),(1182,3383643),(1183,3416379),(1184,37782953726089375183700002),(1185,3440734),(1186,1139531116141191322),(1187,119861130412127),(1188,3481903),(1189,1445681871819423758),(1190,138552827412575),(1191,14362984543),(1192,14362075215),(1193,3383607),(1194,63777580482592),(1195,2629943),(1196,15034073232),(1197,1414228693312036890),(1198,3449175),(1199,1058448728716075162),(1200,2547999),(1201,1891538234929102862),(1202,11812593815),(1203,423364756406321166),(1204,1040432131183337622),(1205,1139536064883155144),(1206,1008923976489705526),(1207,3416445),(1208,123707272953910),(1209,963869287847886934),(1210,14315123807345938333762),(1211,1135006073687965820),(1212,133606032556210),(1213,16309330098),(1214,1062978718233223343),(1215,1094504467595583658),(1216,3416411),(1217,127008023109774),(1218,113261375381550),(1219,1040432130981970062),(1220,8486484121853924925523),(1221,138548934582331),(1222,563001633689305117),(1223,1094503917571096746),(1224,196819494158374),(1225,3468204076233776087054),(1226,1094498968963571890),(1227,1053905541636317214),(1228,1089999759597133854),(1229,8634085096041432768608),(1230,116560246309013),(1231,8966135553749580988598),(1232,66196252509633430609363084),(1233,16309330130),(1234,3481969),(1235,206715165843509),(1236,3383659),(1237,4612203991215320531018),(1238,15503843470),(1239,175925014822929),(1240,24361468008),(1241,3383667),(1242,3039553),(1243,14430101646),(1244,13893157039),(1245,14430101679),(1246,12416630957),(1247,7933032288087505485960),(1248,25568968736),(1249,8486484158686758821927),(1250,37782916841616125345742908),(1251,3039543),(1252,103366643761203),(1253,103366642786347),(1254,7969898772231695442056),(1255,14698537165),(1256,13892771982),(1257,102816753819802),(1258,563013732344332348),(1259,563013732344332380),(1260,270248416590954522),(1261,1400645325454360590),(1262,247613398103517356855681761290),(1263,3652689537967054798858),(1264,206715904262229),(1265,102816283836477),(1266,3416435),(1267,4280162595689189802066),(1268,4280162592937524740118),(1269,1666400589322010674),(1270,1053944579131490446),(1271,18136064235226508149735438),(1272,13892968618),(1273,13208332681418425950255),(1274,133605831188693),(1275,1058466322848465038),(1276,129207314800782),(1277,113259362132046),(1278,25233776728),(1279,8412701705241055789210),(1280,1040432681274695830),(1281,96218408665131),(1282,623995230382265435122945548374),(1283,1058448728581857422),(1284,13651108582383788974135),(1285,9335079442422691348680),(1286,4243021385370123370518),(1287,7896008188952144691261),(1288,842269349196808334),(1289,96218677321870),(1290,11585073225236054728730),(1291,32644945066126123295170586),(1292,2974007),(1293,423371354281492522),(1294,282280555275775397087943393298),(1295,2028463815567242959403672777801746),(1296,1135020363647705166),(1297,1058466323049865370),(1298,25234841688),(1299,1711436585058926652),(1300,133605831123122),(1301,1013428127551529110),(1302,1094495120404332698),(1303,3449191),(1304,1058469622188712090),(1305,8412728729038447386839),(1306,1058469622188753101),(1307,14430126247),(1308,8412710711340798935190),(1309,13893189799),(1310,118761685573782),(1311,118211594494102),(1312,99517681959056),(1313,1026944424662982860),(1314,118211594543254),(1315,12416557208),(1316,563013181246160946),(1317,1026942225236975816),(1318,1026944424931451080),(1319,206715971362841),(1320,1914089222441615402),(1321,2028404386284037923462673126932490),(1322,15533252941954410799142),(1323,119856431841359),(1324,1094477526070509718),(1325,1094477526070542490),(1326,3023163),(1327,104576695564619044209549341),(1328,6308724768),(1329,1139539913039519898),(1330,231474847219744),(1331,1094498968963555482),(1332,129207314800838),(1333,14942272563556993196059),(1334,120410617782426),(1335,10551929440923711389721),(1336,1094498968359362743),(1337,68727195025496),(1338,436900847076180000),(1339,1053962173465329862),(1340,1089973376687399062),(1341,563003285842837578),(1342,129207783759947),(1343,8634067138824709456076),(1344,175930249314333),(1345,6308954144),(1346,1630371791766306890),(1347,109416789780675346681192522),(1348,19441987909594579362542394847122489378),(1349,1026944424662892697),(1350,104576031414278396255133725),(1351,86441664356061815668711446),(1352,96767761850508),(1353,1040449725517127830),(1354,13892698187),(1355,206715166138455),(1356,206715971543089),(1357,1139539913509396685),(1358,6912983128),(1359,1026944424931295389),(1360,14905419600110645796898),(1361,24696946729),(1362,1099011914909311159),(1363,175930249486368),(1364,7708107968795399030618547114442786),(1365,133604756594739),(1366,102816485294234),(1367,102815746965565),(1368,6308626464),(1369,3468397745861227175958),(1370,3407966),(1371,4612122919274195189789),(1372,13893181585),(1373,1135036313882042570),(1374,13355924648406880313355),(1375,3121246),(1376,563013732344250460),(1377,1855551773738893372),(1378,15772278989),(1379,15571149026),(1380,1139531114798727325),(1381,118211594469465),(1382,56630754795552),(1383,252563344724350999822212415498),(1384,3514711),(1385,133605831155925),(1386,824256049930616982),(1387,1013430876934185105),(1388,9298217483321558556876),(1389,127008023134358),(1390,3547447),(1391,51680737902614),(1392,423386197420032025),(1393,51681006190621),(1394,436900847076179993),(1395,14497276114),(1396,1950088878576943126),(1397,1135040711928479954),(1398,2028466291749552967052931537059858),(1399,1526756559844163594),(1400,63145348115199028344674593087513133082),(1401,1135040711928275127),(1402,76171292811814382176207058),(1403,129208119345182),(1404,1040456873416532166),(1405,118761685852310),(1406,972895729294393494),(1407,109413689344166),(1408,1044962122311065769),(1409,1040456873416499407),(1410,15503999081),(1411,127008761307302),(1412,1396163716932059167),(1413,423371354281426970),(1414,96768768655505),(1415,1058449279075868826),(1416,1612413468148555846),(1417,12765561280205473407007),(1418,1053962173465305230),(1419,123709488275666),(1420,32039412254177977467813903),(1421,28253782120),(1422,118761685434451),(1423,29058629664),(1424,563013731404709948),(1425,8929264583050610270409),(1426,2150183021712667094620374800023562),(1427,9298253517067185127626),(1428,1089973376687325334),(1429,1058466873409659034),(1430,103366643630131),(1431,103366642786331),(1432,14430126223),(1433,104576031423286146071412815),(1434,127558852821031),(1435,1139536064882999453),(1436,12766097270135124099163),(1437,1094504467595583531),(1438,1878069771875745884),(1439,1711436585595920476),(1440,8929206035155875651785),(1441,1666456668710273139),(1442,824258249557745814),(1443,65288783476248604570755208),(1444,1139544311555875029),(1445,972895730301067417),(1446,1139544311555596466),(1447,6937420966373282454330931436748870),(1448,130307833053387),(1449,7564079388915934544008),(1450,127008023134391),(1451,1630361895557636173),(1452,133605361385687),(1453,1040450275608510665),(1454,127008761258150),(1455,986391685037965469),(1456,73450951463264434129682638),(1457,127008090284182),(1458,1089973926376063130),(1459,1026938926769209543),(1460,170436315242518),(1461,8929282601297611768013),(1462,123709823385689),(1463,14021219025409400537148),(1464,175930249535533),(1465,8670987640872774353070),(1466,127008090284215),(1467,8929215044004330766538),(1468,175930249535520),(1469,1765467132310962215),(1470,8929070911221921120426),(1471,2028384577127457100133599765872650),(1472,522480785271013458),(1473,28412671562697808095133713),(1474,6369414459848786694577464793055242),(1475,65288783422205408773849233),(1476,109413152407694),(1477,7600878243190485016591),(1478,282281160255261593010564563010),(1479,1094478076094898330),(1480,1914154643182379078),(1481,9298249013467222294623),(1482,53199119357155448965939336),(1483,9003105606939157643476),(1484,133603213639863),(1485,309520374812728954646081896482),(1486,129206509478086),(1487,13892149319),(1488,76171255918323485374070991),(1489,599234011523580212577161568458),(1490,1044962122311327951),(1491,127008761307319),(1492,1058466323519676623),(1493,73148129640483477639520461),(1494,1058470170803519662),(1495,129207314800785),(1496,8929215044004330725581),(1497,8412701696994047139994),(1498,6937391252185562137352696987500616),(1499,127007486197961),(1500,9335115471769533120691),(1501,127558852665527),(1502,1711436585595797564),(1503,127008761372879),(1504,30226318708691662164000839),(1505,1044962122311000233),(1506,8265136760399987286172),(1507,1842027226665984034),(1508,10551929453568162258958),(1509,13893181582),(1510,8670987648019868508330),(1511,13893156879),(1512,1026942225639629000),(1513,15503843473),(1514,8670987648019868377263),(1515,819754099772031030),(1516,977399330801049802),(1517,123159866687693),(1518,86441553801713007995387935),(1519,896304296508899468),(1520,932341891634348177),(1521,8966176092744169758924),(1522,1040428282691272873),(1523,12617969311018801094687),(1524,118211393175697),(1525,9335079442422691332250),(1526,118211795869846),(1527,1058456975590146147),(1528,13651113095330338922551),(1529,15033565214),(1530,134706416238771),(1531,118761685827751),(1532,128452353312716612721983535),(1533,1950085030084952078),(1534,1040450824424702118),(1535,1040455773166624934),(1536,8523422700980582056135),(1537,2089335797133173826439968242941962),(1538,13651113095330943262802),(1539,129204025663563),(1540,1878064824006098994),(1541,1950085030084952102),(1542,1396179110363324454),(1543,977399330801049742),(1544,9298217483319410770074),(1545,1089973376687194255),(1546,15503999119),(1547,206716575572072),(1548,127008760971415),(1549,4612203984617176784951),(1550,133055739773139),(1551,8486511180284925698087),(1552,1040450824827379878),(1553,2072671),(1554,1135026960717471834),(1555,13651113095330943262770),(1556,3468343696068628963350),(1557,8486511180283784847399),(1558,118209782366383),(1559,15034073118),(1560,15369617505),(1561,123159128227894),(1562,28411786118982270036680718),(1563,13825220638),(1564,117661569392726),(1565,563001634427650090),(1566,11812593834),(1567,113262180704314),(1568,28723388447),(1569,98967590600734),(1570,9664323614),(1571,100617260753049),(1572,8523328098446211137672),(1573,1094503917571063974),(1574,1094503917638443174),(1575,102816753819818),(1576,101716571013289),(1577,127008760971335),(1578,76473487157030168680571050),(1579,121510666354899),(1580,7969898751338826875028),(1581,837765749569536142),(1582,1139539913509134509),(1583,85771571437596),(1584,113260167438364),(1585,119860592648282),(1586,981868288160776281),(1587,833266548525547670),(1588,224308023312483),(1589,282281160255261575416230772770),(1590,1053962723422486682),(1591,1058466322848276625),(1592,1135040160829710414),(1593,1135040156668960784),(1594,7600878270131204579382),(1595,8486321992267675230262),(1596,247615514129579598823826194466),(1597,1135028616763613340),(1598,128651249950750),(1599,127008761053359),(1600,96768768680081),(1601,6899893028269067477022),(1602,202317388111920),(1603,202317388111919),(1604,12064621012759039246370),(1605,53332488683545),(1606,486447590205538346),(1607,981843547941068830),(1608,104576031423286146071388186),(1609,990912328639144093),(1610,15638143144),(1611,15638143161),(1612,13355929156955920621615),(1613,1094503917571219657),(1614,170435509936178),(1615,120406858768467),(1616,13208386729564038815782),(1617,96768767614991),(1618,224308023345251),(1619,8671001163217602461900),(1620,9298194954321929101383),(1621,12349530255),(1622,127008760987814),(1623,138553901154409),(1624,113812742463633),(1625,8707921672960638042284),(1626,13892968599),(1627,1135036313881641130),(1628,133056342933609),(1629,128658296356969),(1630,1135040161366581334),(1631,13355924648408021327914),(1632,968375087236792473),(1633,9298253512116429856951),(1634,623995230677291748065262600361),(1635,13651113095330339184727),(1636,8412728729038313152669),(1637,138553833988211),(1638,138554707320949),(1639,9298248983227028275317),(1640,124806650757288),(1641,8412557571359201657000),(1642,2028392006581302911773276692037642),(1643,981888085410529436),(1644,932356185419800747),(1645,129205167063215),(1646,133056142106791),(1647,1099011914909573335),(1648,990912328102273181),(1649,68915671624569631903293594),(1650,96218677297297),(1651,109413756493990),(1652,8412557571909225906343),(1653,247613398103517356856889974818),(1654,113811198918822),(1655,1094498966681591986),(1656,986391133133455388),(1657,15052993570294521724994),(1658,102816283967549),(1659,113813011112078),(1660,1878064824006230066),(1661,1135036313881682090),(1662,79168125919262),(1663,120410617364555),(1664,1040432681274720431),(1665,69823878640316744065187990),(1666,563013181648896060),(1667,601692660903777071975251804186),(1668,927798153926205470),(1669,133606165790750),(1670,127001244287006),(1671,62476251390326538038186455142729318434),(1672,309519770423619633878881919036),(1673,1396179110363324438),(1674,8375664084311025746090),(1675,69823878815958778800079017),(1676,1139513522210095258),(1677,423381800648753166),(1678,1711436585058926621),(1679,123705259687960),(1680,1053941280395296874),(1681,927840490828922958),(1682,8486430115490425069607),(1683,981870484633411611),(1684,8486484121854260568154),(1685,8265123242997524987979),(1686,96768768655403),(1687,963853886832238615),(1688,85768014356507),(1689,13825204315),(1690,963872585039691799),(1691,963870386016215063),(1692,1878060425422651434),(1693,126034464712438064106168349),(1694,1008905284121591904),(1695,1035926881885814886),(1696,109415424419900207481585771),(1697,423364756406353958),(1698,8966144560948835467414),(1699,247616118481759394950677676042),(1700,8966167083895043580058),(1701,826975079550868842794516340767),(1702,1396163716931960863),(1703,1139544311555645621),(1704,175925887361056),(1705,8412557571909225906326),(1706,64684394101186314982047792),(1707,8265069139324829949967),(1708,747786514375139103323181146126),(1709,11807051242930184871984),(1710,101716705263788),(1711,13356005718149585920047),(1712,6420241644757493858444),(1713,126454038577185),(1714,1099011913835569335),(1715,6511237861503016536871820123832367),(1716,96768768680078),(1717,3383520),(1718,963822552831238167),(1719,1002769214442806694868157005890),(1720,71032730794519827378053167),(1721,623995230382265398289104551984),(1722,1135036313881764015),(1723,71032730794547316645347389),(1724,123705796304985),(1725,792376533715252590059337506866),(1726,1441269535012995120),(1727,963823652880171056),(1728,10994736881380184383503),(1729,1679897640080646178),(1730,62480206480007802527021100683975999520),(1731,1711436585662644273),(1732,123315045737123898500644930),(1733,7728127950527293650832368373252174),(1734,52178243616612648739400517276586623022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563694,get4 s2563694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f4490891d0b65 0x1aec3d6882d1ace 0x35d43e286d309a2 0x133441985a91aaa) (w 0x19544d2865112de 0xad428586d49acf 0x5640ab8b9b0a06 0x15f43ee821d04c2)) (q (w 0x20142c28cbd1246 0x1b4c41887ad105a 0x16a46aa8d750f8a 0x359c36ac4cd1066) (w 0x7926b3c64f12a6 0x16826c0c1e11b02 0x189444a85e10daa 0x145c65681571b02))) (q (q (w 0xac415a85dd02f6 0x35d43e28d67059e 0x1eb44168d5504fa 0x20cc2d48831099a) (w 0x1b4c26886bb0c3e 0x11b62368d6e8dab 0x8ec0c8814f196d 0x35562be821d050e)) (q (w 0x8746b3c15904c1 0x247a6b7c57d0fba 0x8345e38b9b1532 0x1aec3d6882d0412) (w 0x25bc36a86d309a2 0x2a6632988950ca2 0x36066ba82050f89 0x13342d488330daa)))) (q (q (q (w 0x1f7254cca990fe2 0xaa4281821d1222 0x25cc2f3816b1b1a 0x16840c881a70dfa) (w 0x133429e855d0a6a 0x187c41985a91062 0x1f1436984d10d76 0x87c3ee416b8482)) (q (w 0x142c2f3892f1b1a 0x5ac48f89d50e1e 0x1b141048bc71736 0x20c426687ad105a) (w 0xa9c30f88330b52 0x134435d86d51532 0x1b5410287c50da6 0x5ac6c087f082d7))) (q (q (w 0x1b5441985a9099a 0x142400981f482d7 0x244635c84d28dab 0xd541e485871719) (w 0x289c2d985630636 0x1b4c41688050a7e 0x19544d2865112de 0x16446354a9982d6)) (q (w 0x8342d98b8d8b0e 0x2a645cdc53f0412 0x25bc36987ad105a 0x158a54cc16b0ca2) (w 0x133429f8c6b960a 0x2c1e0bb8b069b03 0xd441e285150ccd 0x161c29485a30b42))))) (q (q (q (q (w 0x30f42698191167e 0x8145e387c50d76 0xac429f8d8103f2 0x25bc44a89a51532) (w 0x194432986551352 0x1eb441688050c9e 0x2a660b586d31062 0x6c40f74d8d8c5a)) (q (w 0x2f1c35d41b1995a 0x303413084d3043e 0x6c40ab81750fba 0x1f145cd870f15ba) (w 0x20b46c681f9040a 0x1b4c41884cd0f5a 0x1fc4153816b0a3a 0x363e54c82ce9b1b))) (q (q (w 0x5d465681491a2d 0x55c6b682649a2f 0xb444ea850b0a06 0x2b744608d170fba) (w 0x1f145c6870f0e06 0x81410682091736 0x20bc416853f1b1e 0x1b4c41884cd0f5a)) (q (w 0x2e6e0b58a991b1a 0x35ca6b6c9651401 0x20b465e8b8d0a2e 0xad42d484cd0f5a) (w 0x5ac29f86d31736 0x99405384229b1f 0x17740ab87dd0d22 0x145428b8503125e)))) (q (q (q (w 0x168c2d083c50a16 0x20c426687ad105a 0x16c436e88950da6 0x172c25c853f1b02) (w 0x20c416a8d8f0b52 0x5ac5cd82b1056a 0x1a464a98a990da6 0x11fc1778301128d)) (q (w 0x1404265848d0922 0x158c2d1850b0816 0x1c2c38489a5112a 0x16a42e588c10d22) (w 0xb5408a8d8f0a7e 0x1dcc41784cd1062 0x1b4c0b58b9b056e 0x35e42d846919532))) (q (q (w 0x1a4437987030b46 0x172c6c782d5022a 0x5ac29f85a91532 0x248c6b78b8c8d23) (w 0x1eb44168585197a 0x251e2d486d3099a 0x172c08a8b6d0b45 0x251c2d8845d0b52)) (q (w 0x14fc34887c512a6 0xad46c086dd112a 0x20c40b58d8d1736 0x1a4654c82d50da6) (w 0x1c2c36ec9a518d5 0x1b4c41884cd0d22 0x3602348c16b0a7e 0x5ac41886910db2)))))) (q (q (q (q (q (w 0x5940f046918da6 0xca423f8ce08e17 0x26a446085291276 0x2a6622e84ca928f) (w 0x1c0c2d18d79167d 0x134c0c889470de6 0x2e3435d8c3d0272 0x8345e387c50e62)) (q (w 0x172c29f8205041e 0x1dcc2d487ad105a 0x363415882b5056e 0x1a440fc86d302d6) (w 0x6346b6416b9736 0x24bc0ba8cad0312 0x1b4c41884cd0d23 0x2db62e48d6a928f))) (q (q (w 0x31ae0b58b9b906e 0x20ac2a582d50c9e 0x35ae0b588370b92 0x254c6b6c16304c1) (w 0xa8410f82d10c9e 0x185c6b5820d178e 0x1eb441684d10d76 0x20ac2a581d70da6)) (q (w 0x20dc4a387dd0b92 0x3034634461782d6 0x6c41508157178e 0x178432781f905a2) (w 0x14744a188c11562 0x152c4a387dd0c2e 0x20c426687ad105a 0x1724415860f0da6)))) (q (q (q (w 0x6c63f8816b106e 0x31ac327854b05a5 0x1f1410285c91056 0x185e0b588370362) (w 0xa842ee85170a3d 0x134435d86170546 0x1fc436987ad105a 0x5ac0d887c5040a)) (q (w 0xe3418788168a3f 0x18ac0f081570a12 0x81428f819b0b8e 0x13343f881b10f8a) (w 0x20ac30786d31062 0x6c60b588370b92 0x98428fc61102c5 0x159c4a3c5d50c2f))) (q (q (w 0x8246c285a1048a 0x2b742b0820d040a 0x183c3d6882d0b8e 0x1b8c37987dd0a96) (w 0x20c468b8c6b0c9e 0x20ac41784cd0da6 0x8143e281b10b92 0x5ae0b588371ad6)) (q (w 0x6c628181831959 0x32b40c68ce70a11 0x280c29345678a06 0x1b8e01a8b7e8da7) (w 0x55c13586c11725 0x230414384f9043a 0x6440b5863f10fa 0x193c167482f8a6a))))) (q (q (q (q (w 0x20c4286882f1407 0x35d43f88d770d22 0x32f43644b938b52 0x2e4c29e8d730ac6) (w 0x1a44418850d1aee 0x115441446c98b52 0xe64220832908ba 0x25bc6028a85167e)) (q (w 0x1b6c46f89a91366 0x158c41a8cbd0db2 0x1b24419853f140a 0x20c4286816b0b52) (w 0x35fc41544418d22 0x20dc364c5c90c1e 0x32f2220c4410db7 0x2e4e3f885851aaa))) (q (q (w 0x1a2c29a81910551 0x145428b853d078a 0x16842d985b50b46 0x18fc4b788951726) (w 0xb3c32786510ca6 0x20146ba8d770fe2 0x18fe2d487dd0f5a 0x158c0cb858f0d29)) (q (w 0x149c5ab85b3123e 0x19544d4896f134a 0x18b4459864f0ca2 0x19c234ac53f054e) (w 0xd442c7836d0a2a 0x16cc2b180350876 0x26945428527144e 0x19544d488c112de)))) (q (q (q (w 0x14fc167864f0ca2 0xa6c069893a86db 0x26a446085270322 0x2a1437185268ce3) (w 0x5dc28146e38a7e 0x158c285850d1062 0xadc3b986710db2 0x1a543f8836d053e)) (q (w 0x201431f88330a7e 0x1b6c0b587ad105a 0xc5c25d44418882 0x1af40ad85a10b4a) (w 0x22542b388310a1a 0x1eb440282cf0ca6 0x6440f0815702d6 0x21f445a853d0a6a))) (q (q (w 0x1b6e0bc85668c7f 0x19544d28c871062 0x1f1431f82cf0f8a 0x35c4418463f9406) (w 0x110431f87c50db6 0x169418c84ba8c7f 0x20c4563850b0b42 0x6440f0815f02b2)) (q (w 0x1eb4402853d0a6a 0x194c44a87dd0f8a 0x158c58288308db7 0x269436d88b3990e) (w 0x2caa36dc7c50caa 0x24ec4a7847f01a6 0x1fc43b988c11657 0x1b6c167862d056e))))))) (q (q (q (q (q (q (w 0x16b42b146db916a 0x2b1c4184c6b8b42 0xb3c635850b0a1a 0x1b6c32786d90de6) (w 0x1104419863f0b96 0x19c43b9463f8b52 0x22ca36dc29f056e 0xadc3b986710db2)) (q (w 0x1a541b687f1053e 0x5ac3d6882d100a 0x18fc29f84410f8a 0x19c601f89f88c7f) (w 0x169a459c63f1735 0x1f14459864f0a96 0x20dc2e4882b0882 0x184438544418c7e))) (q (q (w 0x57c27c463f8baa 0x16c481470b8a1a 0x261c298837e9167 0x345e1ca873100b2) (w 0x16cc2d083c11281 0x25bc44a8bbd1aab 0x88c16786510ca6 0x20d465e856d0ade)) (q (w 0x5ac3d6880509ae 0x24ea6b5c837054e 0xbc41b8881714d2 0x35c64188d6f8d7a) (w 0x21f40b588c11ad6 0x22cc4a74d6b9366 0x22ca6b9c1751167 0x20c428684f902ae)))) (q (q (q (w 0x21f40b588c11ae6 0x20cc5b68d6b0fe2 0x32f45f848b38f8a 0x135c6b84d6b906a) (w 0x5ac4608d6b1ae3 0x1f744d9887d0882 0x35de06987729ae7 0x25bc44a8d550b69)) (q (w 0xa7c16786510ca6 0x15bc10e8221052e 0x201441a8cbd0ada 0x355641b816b0f5a) (w 0x2cae15b8b2b0ee5 0x5ac4608d711aa9 0x1fc40d589b310fa 0x2db43ee84411ae6))) (q (q (w 0x20cc22087c51166 0x205c1c582e09167 0x20a41d488e90d02 0x151c22e84390782) (w 0x19444b785b30b6a 0xb3c1cc882d100a 0x32f42b6856f00fe 0x23044d9816b106a)) (q (w 0x16d21d4c837054e 0x12ec5e0859f078a 0x321c2a3831506e2 0x19544b78895134a) (w 0x20b440286510ca6 0x56c167850d0f5a 0x20c428686bd09f2 0xa9c1d4837189ae))))) (q (q (q (q (w 0x230441b887d02d6 0x10e41e08a1e8753 0x14542ad85b106aa 0x194c4b788950b42) (w 0x183a21cc07f0ca2 0x10e416746519656 0x20d465e856d0ade 0x19440b5882d100a)) (q (w 0x19441b888370fe2 0x5ac46083a90fe2 0xdc641b89b310fa 0xea615b8d77141d) (w 0x22cc5b683710881 0x345c40b43719066 0x22c1394439871a 0xdb436d87f08d03))) (q (q (w 0x1eb441688050d2a 0x2e6c1b8853f02d6 0x5d402c89ec86e3 0x1b6e327862c8d2b) (w 0x20aa459c83706e2 0x11745604a0f9afa 0x4542ad840b0996 0xb542d085a30ca2)) (q (w 0x135c5078cbd059e 0xdc4379864f0882 0x20cc45987f1106e 0x31ac1b88a028ab7) (w 0xdc436c850d0de6 0x1b2441b855b1062 0x64449d8c8c8ab7 0x5ac11c85f70752)))) (q (q (q (w 0x194615387f1053e 0xe5c06983311051 0x2a140c8834f0536 0x22ce29f816b0a4e) (w 0x24ec0848b690751 0x1b443658add156a 0x1fc414f81231166 0x1e4415b8773054e)) (q (w 0x19f432887dd05aa 0x145415882b50c0e 0x12e42b1851706da 0x201441b85cb0a7e) (w 0x193c0b587ad105a 0x147426e83710db2 0xdb6364855b0882 0x7cc1b8c0591871))) (q (q (w 0x23721d4c7f10356 0x35ac36b89b30aba 0x20d441b816b0fba 0x20bc3794441997a) (w 0x20dc4ea85a10a7a 0x1a44418850d0ab7 0x8143e28cbd0882 0x194641b82a706da)) (q (w 0x179c44a8b930b41 0x185a364c5c71286 0x16442be85d5043a 0x22542f085a10b0a) (w 0xa2c29e8b3a8c2f 0xb445c981050b66 0x185c32986430e12 0xa9c3d6882d0d92)))))) (q (q (q (q (q (w 0x1f7427888370fe2 0x25bc5c985b28daf 0x20dc2e38ab50bce 0x8742f08260905f) (w 0x16145c9857d0c86 0x1f7441b87f1054e 0x1e4408482d08c87 0x1c3c32c8add04ca)) (q (w 0x55c41786430b66 0x1b5c285855d0a06 0x83410486910fba 0xa9c1b682050f8a) (w 0x4263f88651106e 0x234c0b0c16109f1 0x186c30881a10c8a 0x15f430385d5043a))) (q (q (w 0x68628685850b22 0x156a0b0c50d02c1 0x1eb4416825d0342 0x814106820902d6) (w 0x194441b82a706da 0x2c320d0c50d1066 0x190e321855b82ae 0x64416881050515)) (q (w 0x1bf429a86590bce 0x190c4ea85a10a7a 0x20c428681a10d92 0x1f140fc86510212) (w 0xdb41078731040a 0x20dc3f882a71066 0x6860ba8b0c8213 0x168430985910c09)))) (q (q (q (w 0x250c469889502c2 0x2e12321c50d0e32 0x35ec117807b0002 0x58436386590bce) (w 0x181c2ea861b0c22 0x8141068643054e 0x1eb40b5836d0412 0x34b41454001905a)) (q (w 0xb4427c810502ae 0x1bcc32c85e710fa 0x42c885a10dfa 0x5ac3d6882d0c86) (w 0x1f14106820903f2 0x1434153836d040a 0x68441884db0aca 0x8143e281f904ba))) (q (q (w 0x1fc41b6820f0e62 0x199a000c109106e 0xc5c5e38aa906aa 0x16842d285910b1e) (w 0x19644b788950d7a 0x171c55a894311a6 0x68628682a70e32 0x5ac327887d1add)) (q (w 0x55c5f088168c37 0x5ac35e84f905ea 0x157c1b646438a1a 0x190c4a882fa8c8b) (w 0x27f2328c16b0d7a 0x25bc37985b71af2 0x191432886bf10fa 0x19bc30d82d1022a))))) (q (q (q (q (w 0x1f140fc8591178e 0x172c1078731040a 0x135c41881a1054e 0x408488330882) (w 0x5ac1b688370fe2 0x186e402882d0f5a 0x194410f8bc70cdd 0x19642f3887d1af6)) (q (w 0x186c2d086fd0de6 0x135c418850d0342 0x42400087dd0882 0x1eb441688050fe2) (w 0x8143e281f902d6 0x20cc1b6820f0e62 0x1f140fc8cdb106e 0x6419836d040a))) (q (q (w 0xa84084c51f0ba9 0x196456e82d1181a 0x15846c241a18b8e 0x250c32c88950a3f) (w 0x1f740d085a90b8e 0x20ac2a584f10d22 0x42e4860f0f8a 0xdb41048205041a)) (q (w 0x7d230dc82d0f5a 0x234c27c815706e2 0x1cc40fc816b0e32 0x1724415860f041e) (w 0xdb410287c50002 0x156c27c43718a1a 0x7e40b5871911a6 0x8143e2820f0e62)))) (q (q (q (w 0x20c22adc50d06da 0x186e30d837186e2 0x20b40d084390fb9 0x152c10682090f5a) (w 0x13c41b682050f8a 0xbea21cc4d7106a 0x10e41b84645871a 0x1724307882b0c36)) (q (w 0x20ac1d488330002 0x1f140fc80010b92 0xdb41078731040a 0x34446c540019066) (w 0x20d465e88df0b66 0x16a429f82a7140a 0x8143e281f902d6 0x14341b6820f0e62))) (q (q (w 0x19a432243718002 0x1af432181610c2a 0x183c415871911a6 0x5ac1b888370b92) (w 0x83c398820d03f2 0x1f14348883104ba 0x27520b0c36d040a 0x26c437143a98a7e)) (q (w 0x16a449183a90562 0x8240b587ad105a 0xea63f8820d040a 0x20dc2e4860f0ab5) (w 0x20c428681610752 0xdb410287c50d22 0xd4454441618002 0x16dc48f85b30a2a)))))))) (q (q (q (q (q (q (q (w 0x1b3c4b78617150a 0x14fc38c8ab51286 0x1644a743a9854e 0x1b440828b1e8873) (w 0x7cc0c885270dc2 0xa9c22083a90872 0x20b440285a90a7e 0x8240fc816b0f5a)) (q (w 0x1cc410287c5041a 0x5843ee836d041e 0x157429341058002 0xb441308d8504fe) (w 0x2b7436788950342 0x1c644a1854b0cb2 0x1724307882b0b8e 0x1b540ab8105106e))) (q (q (w 0x5ac3d6882d1062 0x1f14106820903f2 0x5843ee836d040a 0x2f1c2d741058002) (w 0x1684150858902c3 0x225416886431b0a 0x250c2a5865911a6 0x183c41585c70e32)) (q (w 0x14341b888370b92 0x1eb44168805020a 0x1cc410287c503f2 0x16ca082c36d041e) (w 0x25bc37182b10b22 0x14fc38c8ab50d9e 0x1f140fc8c7e8343 0x149a1b8c36d040a)))) (q (q (q (w 0x1b3c61e81910abe 0x7e4000816b0e32 0xea641b85c90c1e 0x16840c885cf0de5) (w 0x281421c8cbd03e6 0x20b42d4853f0342 0x8240fc816b0f5a 0x1cc410287c5041a)) (q (w 0x414000836d041e 0xea41b888310a1a 0x4161b682050f8a 0x223c333838b102d) (w 0xca41a88bc70792 0x2a1448f85b70b66 0x1c6455a86cf12de 0x5ac3d6882d100a))) (q (q (w 0x83c39882050f8a 0xa9c000853f06da 0x13fc1c0894e86e3 0x7e41b8843903ea) (w 0x83c39882050f8a 0x147408284d906da 0x20b428f43718002 0x41426e85650f5a)) (q (w 0xdb4415854b0a3a 0x250c44a85c70cb2 0x20dc2e4860f0753 0x7ca1b8c00106e2) (w 0x20b40d084390dfe 0x8240fc816b0f5a 0x1cc410287c5041a 0x4082836d041e))))) (q (q (q (q (w 0x2082c3710fe2 0x20dc2e4860f0752 0x1b3c2934001820a 0x5ae02d89ec820b) (w 0x17320d0c17303e9 0x14fc646436d818e 0x12ac0928a6086e3 0x253c1a1893a8753)) (q (w 0x160c51483b68873 0x25bc4c08af08883 0x13fe01f81f48957 0x147e174847b1755) (w 0x111a0f8c19103e1 0xfc0f8454b943a 0x16be35d84d08ab7 0x129a040c3cb0101))) (q (q (w 0xd0c5d643cb915a 0x79c08582668b9f 0xdb6061836c8c2f 0x185c15581590baa) (w 0x18ac14782870552 0xaa62e385e715ba 0x294a155c0970b99 0x185e0c9819902b2)) (q (w 0x164a30dc19b1435 0x150c64c46438792 0x194602485d88c8b 0x14ea334cd370f21) (w 0x12aa29dc5dd078e 0x9b235fc4630196 0x256c35f46c18d82 0x73429b46bf8196)))) (q (q (q (w 0x133c2b941cd8382 0x1b560c68b008d93 0x135c36bc2351699 0x16941e385928dc3) (w 0x1b2c29546e38b42 0x17f23d6c4cf156a 0x13c48747c5840a 0x1e042c38782905f)) (q (w 0x18c63188230906b 0x3462e985f301a1 0xfe22e9c05b03e9 0x3722f9c2d905ba) (w 0xfc0ab81dd03ea 0x1ec31848ad83f2 0x2fec2e346318286 0x82e10582d49167))) (q (q (w 0x14da15cc64b0571 0xadc3b845518aa2 0x23761c688228c97 0x34248fc2f913e5) (w 0x6ac67249238096 0x256e0d4855092a3 0x7ca4d8c4631641 0x28160d289d58422)) (q (w 0x1e22507c38d104d 0x2543a24a1b9716 0x44250fc3e11a6e 0x2bc60498a89809e) (w 0x59e109816703e9 0x259a580c2051115 0x10fc1fa496782be 0x21e453a83bd15a2)))))) (q (q (q (q (q (w 0x2c864d1885c887f 0x1c42595c52f16a1 0x12fc408436f86de 0x982388c2dd100e) (w 0x190231bc1e70c6e 0x5bc4994b3b843a 0x17940ed890e9267 0xa9c43c85fd1616)) (q (w 0x138c2cf41db8196 0x2743ef4b5189ce 0x3144ee4b6d9052 0x2e2e0c88cf4970b) (w 0x2ad44c0834f0891 0xdc0344b9388c2 0x15c0bc8c489737 0x3ea5d5c01d013e))) (q (q (w 0x8146054be1806e 0x302e06587d697f7 0x2f8207bc03901ed 0x20c05742c7858e) (w 0x20c16280f897c3 0x30e6160871a858b 0x33025c3c277170d 0x3622624c275046a)) (q (w 0x8145584c7f8712 0x276e4ed8266991b 0x1902629c4cd18a5 0x22c56f4ce5844e) (w 0xe9c2234cf5843a 0x272c13043a78892 0x13f617c84fc9397 0x344615f82bb1885)))) (q (q (q (w 0x1dca68bc53f1045 0x4ac3b84d2d8826 0x1ebc40388ce9aab 0xfc03648cf9076) (w 0x35be06785d89ad7 0x35ba6b8c2790169 0x5c42844d6f819a 0x35de1ce89dc9ae7)) (q (w 0x35e606483370895 0x32826bdc1c102a9 0x23943fd4d7d82be 0x200448787a09aff) (w 0x1fbc027878a9b03 0x362604e8b689b0b 0x4be092812f0e89 0x105620a8093087d))) (q (q (w 0xe3421fc4210ea1 0x363641e81549b17 0x130a210c4210ec5 0x345c4134d8b9b16) (w 0x209c68b85b69b1f 0x364e1c688209b23 0x2baa6cac00f14b1 0x36044224d9795a6)) (q (w 0x200406588449b03 0x20040cd886a9b33 0x24ce0a589329b37 0x101a6cec4eb0a01) (w 0x13646614d9f8616 0x1c1c3ba471b8e36 0x14fc5604a8f951e 0x22a645481e29b43))))) (q (q (q (q (w 0x2cc20e9c1d30aa9 0x13ac6a44555876a 0x287e12e8a1e9a93 0x352a6bcc4b11af1) (w 0x5045bf4d4b8966 0x33560a08cd496ff 0x185a5c6c1451719 0x12cc57846178286)) (q (w 0x294e0a18a528967 0x3312578c4b71851 0x12bc68d4c298296 0xf2e25b83ca998b) (w 0x15ea35fc4a50d7d 0x12bc6484d1b89ae 0x2e362738b8c9923 0x2ada252c4a51361))) (q (q (w 0x12bc1d349b18256 0xf3c174848a874f 0x6ba245cc6d0772 0x34243cd44af8382) (w 0x34260608782956f 0x368e4618a73195d 0x1e4c399811d0ea9 0xfac17c883e823b)) (q (w 0x17cc4024da587ee 0x7460e88cb68be7 0x226664288991179 0x32b24f3c4cf13cd) (w 0x104c3fa4da782ea 0x141164da98fe2 0x230c6d18cb8845b 0x36ae2c387629b47)))) (q (q (q (w 0x20de4288413106d 0x143429f8587112d 0x1f543e787d30fa2 0x36be267886a9b5b) (w 0xed451a8a4315cd 0x36ce31589169b63 0x2c725adcb5b05dd 0x184c0b24b1d8816)) (q (w 0x34f26dac1430c0a 0x32426dbc9730826 0x5f466a4db98182 0x13e429380350486) (w 0x133c4d585b30ade 0x1f2c6d687d10a7e 0x26cc4d4887d0a1a 0x22f437a896f0de6))) (q (q (w 0x1f2e3e985870f9e 0x7823e7c1a502a9 0x251417747d1840a 0x360c3714cd585fe) (w 0xca447e86869b07 0x4943b2468786fe 0x4943c748fd8256 0x36ee24484569b5b)) (q (w 0x111a6dec1250f35 0x21e434d8a75163a 0x15ca58ec3bd0116 0x1b226dfc143028a) (w 0x13c48b46c98742 0x370e2678cbe9b83 0x1e626e2c9f50931 0xe946bb4dc7824a))))))) (q (q (q (q (q (q (w 0x24fc15386be874b 0x1e7425a88328d7f 0x357c29f88f49067 0x1e4c25b881891eb) (w 0x29741454d339a66 0x253429f82a7190a 0x66c30782050b92 0x2e4533857494bb)) (q (w 0x27e441984d914ba 0x253c3c588850f36 0x15d61ee8001096a 0x20cc2e488f51299) (w 0x141c04784cd0a16 0x15d40bc830f0a12 0xf744a7860f040a 0x15d600084b50f16))) (q (q (w 0x27dc5d6830f09b5 0x17243d04a5d8686 0x81428688f51aef 0x1e7c307879b099e) (w 0x13745d38833096a 0x12d43c5857514ba 0x15d61ee894f0002 0x35da47ac3cd0771)) (q (w 0x66c30789ef054e 0x12d43c58a691066 0x9cc10e8001040a 0xfc008800f0026) (w 0x15d64a783dd0aea 0x27dc10d801715a9 0x7d462d89ed18de 0x253c2ba817300b6)))) (q (q (q (w 0xf8c1f383ee8aeb 0x177c1f3c89907c7 0x1434579879f1332 0x12d43cd82050a7e) (w 0x13642e48001129a 0xf742ba88330c1e 0x14fc28683e687df 0x1e7c3cd84cf0bbe)) (q (w 0x7e44a68af3096a 0x5cc0fa85c90002 0x183c4d684d907de 0xf9e4a785751066) (w 0x266449385df07c5 0x12d43cd879f0a1a 0x183c2e48001129a 0x16c02b88711066))) (q (q (w 0x440078a59129e 0x137460a857507ce 0xf9c008800f14b2 0xf9e4a786970aea) (w 0x337c21285c90b39 0xf9c3078b59049a 0xcf4609837a849b 0x14fc5fc86fa87df)) (q (w 0x333428688bd099e 0x215442c885d10c2 0x102c3078a43085e 0x136412683ef085f) (w 0xc34203860f1456 0x5aa1f7c3e7014a 0xfbe1f7816b82e6 0x15d63cc84b7103d))))) (q (q (q (q (w 0x2b9c20383af16cd 0x20824f7c60f1486 0x22624fbc79b096e 0x1e8429f82050bbe) (w 0x1d4244cc79f0f3a 0x226425b8a5d823e 0x101c2058899959a 0x261459480190f86)) (q (w 0x29e44fb80a50c1e 0xf9c0528c2307de 0x249a1f7c4d9049a 0x1e743c387a119fa) (w 0x21b429085728f0f 0x1434493892503c6 0x1bcc4d986fd0c56 0x31cc613452193fa))) (q (q (w 0x26cc29082070e7e 0x21aa290c9fd0de6 0x26cc290886913d6 0x1f52290c9fd0de6) (w 0x292443347cb8f96 0x8743e5852110ca 0xdec51d803f04e6 0x934217833d17d2)) (q (w 0x308c1f7827d09b2 0x29141cc860f1456 0x29418684070816 0xf9c18689b907ce) (w 0x27dc44c898486f7 0x1e742ef8c26885f 0x31c461345218f3e 0x148425b8823104a)))) (q (q (q (w 0x8744fe86f31366 0x102c215842f185a 0x31c2217c9f70c1e 0x225429085a1096e) (w 0x169c32786531366 0x45426545218a1a 0x1f56307847b0f97 0x14864fb85211309)) (q (w 0x7d40fb81850f9d 0x8cc3ea85211133 0x4c1398271043a 0x27bc21784070032) (w 0xfbc611837b0aea 0x136412683e7014a 0xed426e8508849b 0x9340bc8b550622))) (q (q (w 0x268c4f7424d87ce 0xdee30783b5146a 0x15d40d683430a71 0x2dca0d6c15109da) (w 0x6b44f783ef8682 0x294126837b09b6 0x172456c41ad87ce 0x10be30789ef0aea)) (q (w 0x9b467482950aa1 0x32da290c2eb014a 0x14e64ad8273052a 0x6442d288b903c1) (w 0x5542038c4f0816 0x55c0b680190a42 0x14344ad82050a72 0x172447b89f7130a)))))) (q (q (q (q (q (w 0x10bc1758a310682 0xdec26d860f035a 0x6b61f380a5049a 0x10bc59481ab06b9) (w 0xdec26d81ad02e6 0x6b61f380a5049a 0x5241378d03047d 0x13ac28d8c970296)) (q (w 0x2dd418885070852 0x9341bd81ad02f2 0x6b630783e7014a 0xec45b3423f9276) (w 0x183c5218ae7080e 0x20fc258879a849b 0x211425887a086f7 0x12c408e8acc87cf))) (q (q (w 0x26fc02b8c230f0e 0x9c411a827b0316 0x102c3e181ad04e6 0x183c05f830d080e) (w 0x8fc052824d05c6 0x4740088c0e823b 0x101c52281ad06f6 0x47611f80a5061a)) (q (w 0x101c08e805b181d 0x8fc052830d148a 0x34cc5f68a450776 0x47611f80a5035a) (w 0x10be3cc84b11079 0x291208ec1ad023a 0x34ca290cbed0776 0x2940d6824d158a)))) (q (q (q (w 0x6b4217811d047e 0x4742908d32823b 0x47611f80a5035a 0x15e42838c9704dd) (w 0x5e40528d3317fe 0x2dd421283bb0622 0x4745aa81ad0c1e 0x12dc413411d847e)) (q (w 0x31ac16741ad8f42 0x21f432c86d90de6 0x26ac3cf423f8d8e 0x12d43cd424d8f36) (w 0x26cc602426f9062 0x22f446686f307da 0x1e7c4cc85df07c6 0xf8e41984b50a1a))) (q (q (w 0x167c17883991595 0x26cc44a86bd180a 0x133c381870910fa 0x12c442143ed8a1a) (w 0x9361bd89ab049a 0x14e642084b10f39 0x20922a8c3ed167d 0x12dc4114787896e)) (q (w 0x1e1c3cf47d58f3a 0x102c2c389e68f0f 0x15462c385509063 0x1e7a45cc3d30161) (w 0x2332492c8430962 0x133c4d588cd973e 0x26fe42e8859199a 0x252e2d382051295))))) (q (q (q (q (w 0x23b24f3cd9d15f1 0x1e2a4f7c3fb09ba 0x158a515c7ef096e 0x12d43c54a3b840a) (w 0x1b5449947f18fe2 0x1e2425b87da8dab 0xc4447644b7823a 0x183c2ba84291267)) (q (w 0x55c2824a49929e 0x20745e04ac58a16 0x26ac18a836b0782 0xd341f085511062) (w 0x21f435e85751486 0x183c20589fd0de6 0x1e1c3ea84cf129e 0x26ae4e085b29063))) (q (q (w 0x24ca4e0cae7129d 0x24ce2ba894f05c6 0xc14565cbf716b9 0xebc49982ef15b3) (w 0x253c2ba8a491382 0x30141cc89c09493 0x20c42d086f31366 0x137452489f70a1a)) (q (w 0x17240d685870faa 0x15c2418c60f0f0e 0x168c51a86f30732 0x15c6307840b1486) (w 0x100c4d9839913d5 0x2834168808b0c9e 0xa9c2b884cb022a 0x15c62c3860f044e)))) (q (q (q (w 0x1bcc26683990dc9 0x290c2d18933146a 0x15d44a7860f0816 0x169c4da856c8dcb) (w 0x240c2848985099a 0x2d8c1888015001e 0x132c08a89c10732 0x1b964a7860f0dca)) (q (w 0x6ac29e8c871309 0x24ce1a0835d0a66 0x30442d381ab008d 0x132c4e08453022a) (w 0x26944998a430c66 0x168437e86fb0cb2 0x1b944fb84db0a1a 0x161c41885711456))) (q (q (w 0x253c30785c9035a 0x15c625b87870aea 0x1e22319c33d1485 0x1b9608e84b51836) (w 0x18cc42a89bf10c1 0x13745df860f0816 0x1bec5ec84548df7 0x1bee30785c90ae2)) (q (w 0x1bec53483fb11d1 0x1bee2b8889f0ae2 0x4743c484b50fb9 0x20c625a879e8fbb) (w 0x1fc425a86e50f3d 0xc3c4f346e58002 0x425a83e30f36 0xf8e37d857109ba))))))))) (q (q (q (q (q (q (q (q (w 0x15c62b884391745 0x1bec2b885c907c5 0x33c414c43e38c1e 0x2c6a2b8c29f056e) (w 0xb4420786531282 0x8842b889ab12aa 0x1e7c2ef83e9043a 0x12d4372878d0f0a)) (q (w 0x17240008115129a 0x1bec3ee83e30996 0x161c41843e38c1e 0x1c8a1f4c94d197a) (w 0x1f7a2b8c731096a 0x47608e87890962 0x161c69988cd0499 0x936492837b099e))) (q (q (w 0x2d5c18b843b119d 0x26a427b8513150a 0xad42d086f310fa 0xfb41e285b30562) (w 0x1434267824d0aa2 0x24ec5df853f06f6 0x24942c3811d1a66 0x47626e83e30a72)) (q (w 0x227c126c33f1485 0x23da1f6c60f11d6 0x10bc49d860f049a 0x12c43c5443b9a66) (w 0x1adc1538cdb0fe6 0xb542d382d103f2 0x4542d086fd0cb2 0xdec286843b0996)))) (q (q (q (w 0x34cc49d860f07da 0x4744928587085e 0x183c2e483e307ce 0xf8e0458ada823b) (w 0x16142bf821d04c6 0x1b3456e88950b46 0x2a1425b840b0da2 0x4741da84550652)) (q (w 0x2bac26684d916b2 0x1f540d68a7f05d2 0x2d621f6c11d076a 0x268c30783ed0c66) (w 0xfb608e83b508aa 0x149221dc8f7129d 0x55c26682651432 0xc8c18e8c210a02))) (q (q (w 0x87447086d08963 0xf5c266857f0a4a 0x15c235bc3b315a6 0x9bc493820f00ae) (w 0xbbc18e84b10702 0xcf45458a1f0d6e 0x429f843b0652 0x22144a7811d0c1e)) (q (w 0xfb44a688330fba 0x4e43b244b18816 0x183c4518a810ae2 0x236417746b7822a) (w 0x253c5818885129e 0x35042b846d1910a 0x32141ee81f9041e 0x1334368826f0bc6))))) (q (q (q (q (w 0x19544d489a5150a 0xca419e86b70c9e 0x14fc265843b022a 0x425a894d129e) (w 0xfb441984b10c1e 0x19a21eec60f0b92 0x290c4e043ed943e 0xed44d188e9146a)) (q (w 0x12c61ee811d0c1e 0xf7425884390875 0x142c008850687bb 0xc2c36688950b4a) (w 0x279c19484cd150a 0x102c475830b1306 0x303c02d80be8873 0x13644938aeb040a))) (q (q (w 0x17241f3843906f6 0x34cc20584250852 0x24ec3078539023a 0x24ec699889f07ba) (w 0x172457543e787ba 0x1bcc43e86bd099a 0xdec17883fb13fa 0x109412688eb06f2)) (q (w 0x10bc1f3811d0816 0xf74307893b1a66 0xf74699893b113e 0x99456285a0823b) (w 0x1c3c3848add112a 0xc142038b3f0116 0x1f5425b811d08ba 0x27da126c1ad0b0e)))) (q (q (q (w 0x13743ea824d0aa2 0x11f40d6878708ba 0x11e423d82ef1486 0x9362ba860f023a) (w 0x1c0c51589e31779 0x27a44d9821d044e 0x22c55d84cd0ada 0x101c1cc844d089e)) (q (w 0x290c25b845d07fe 0x6b42c3847b0aea 0xc1c08e860f08fa 0x15d43c382ef049a) (w 0x183c08e847908f6 0x183c262889e835b 0x16820d6c11d035a 0x2b7437982631556))) (q (q (w 0x133427b86c710fa 0xc144fb8aeb0a1a 0x290c177886f05e2 0x22c23c847d096e) (w 0x474307847b1472 0x9360d683b51346 0x268c52186c305dd 0x11ec0d6824d076a)) (q (w 0x6b6307811d08f2 0x11fc3b984b50ec9 0x9360d6811d0c1e 0x20cc37a853f1679) (w 0x136c2868ba10b42 0x25344a7845d04de 0x474307847d07d2 0x142c4eb426f835a)))))) (q (q (q (q (q (w 0x137441985010a7e 0xfa4137830114d2 0x253c23e894d08ba 0x11e423d888505de) (w 0x9be0d6860f023a 0xdee30784c50239 0x2bac26682b71389 0xc041bc8329089a)) (q (w 0x2214177894f08ba 0x9bc126847908f6 0x11f40d6894d0a7e 0x253a126c11d0c1e) (w 0x11ec44282ef0606 0x6b4307811d08f2 0x1364575844d06f2 0x11f423c8833049a))) (q (q (w 0x9bc307894f023a 0x6b44a78697035a 0x34cc1bd889e823b 0x2aea08ec11d1276) (w 0x6b64fa8aeb1496 0x93617483b314fd 0x1a403781cb0079 0xdee600886e84df)) (q (w 0x2c405a82510111 0x209c648884487bb 0x342442243e790d6 0x10be513884087d3) (w 0x298221cc38f0e3d 0x4c455443b823a 0x48c08c8720889f 0x1f94048875a8963)))) (q (q (q (w 0x1e3c25f879c896b 0x32c22344b78f26 0x1143a04539823a 0x83c0488b828aa3) (w 0x4dc09c874d0e56 0x2c722b8c11d022a 0x36b440d45758196 0x183e092884c8bc7)) (q (w 0x1e72334c1250f25 0xe342f1460f8c1e 0x1b3650788508d6f 0x1b463c981190ee9) (w 0x289a372c11f0e85 0x1c0c2948c910506 0x21e446086cf0d36 0x1bd608e853f0e32))) (q (q (w 0x1fd237dc2a7085d 0x2cec6834709871a 0x27d4250470f823a 0x1e1e5b084d706c2) (w 0x4742e3865916f1 0x1f762748ca68fab 0x12fa2fec11d0bf9 0x189c0f347f18732)) (q (w 0x2872313c11d02be 0x20e22a2c3890a8a 0xd846e248318cd2 0x1c3a419cb6109ae) (w 0x15142db48858196 0x12944b780cd0b1e 0x159455a84b70e1e 0x151608e879d0f2e))))) (q (q (q (q (w 0x32c29c86470515 0x163c1c487148517 0x1c3c2528a7b019a 0x1e543cb87850f1e) (w 0xf9a145c2a70516 0xa9c6c846479142 0x22ae153870e9147 0x1cf237ac3310de9)) (q (w 0x1bd43ce48cd841e 0x117455a896f1146 0x268c5ad46f5823a 0x17a608e85e89147) (w 0x22aa467c3991145 0x117437a88d98196 0x2a7c1898aa88deb 0x1bd455f86fa91c3))) (q (q (w 0x20e237ac11d08ba 0x30438746fb98c6 0x14e425b42ad855a 0x249e1c68838924b) (w 0x19644b788e10ee1 0x11742e38ab5055a 0x207c3d58803103a 0x13da470c11d054e)) (q (w 0x15242c882f513be 0x2aa428680cf019a 0x1df438785b70b6a 0x1d9c3b782a70d8a) (w 0x1bd447087870ef2 0x171c32c845d055a 0x250c5178ab512de 0xc4c3454933823a)))) (q (q (q (w 0x215440787b5153e 0x1aec26a86bc9277 0x21cc55485dd05ea 0x1b1449d850d10ea) (w 0x2d842a484e508ba 0x16d429e85910b1e 0x14742b2845d0b6e 0x2ad44b785c70cb2)) (q (w 0x21ce08e8943145e 0x47457a8b39164d 0x238415388729277 0x1af2439c9330dea) (w 0x229a470c2f1099a 0xe2425d48a78f56 0x51a499c84b0f6a 0x24cc28688751ade))) (q (q (w 0xe6422282db114e 0x164427280cf15ce 0x1b1408e85470a92 0x196438785b70b6a) (w 0x2ad44b789810b8e 0xa9c08e8943145e 0x147422e88731066 0x13a41b240cf8dea)) (q (w 0x57413246f582a6 0x25bc1c58aa890e7 0x11742e38ab50cb2 0x20643d7883b100e) (w 0x33e067811d054e 0x191a453c8d90f1d 0x33c22e878707d2 0x24ec43543e9823a))))))) (q (q (q (q (q (q (w 0x218455a84bf1302 0x228c1cc8647823a 0x11741f4848d0922 0xfa60678845104e) (w 0x209c1f4838d10a1 0x228434443e9819e 0x2aec47083fe8f0f 0x2c4c1f383990652)) (q (w 0x28bc3d080cb0a72 0x117455a89431302 0xfa408e8867108a 0x46437240cf819e) (w 0x1b9626280ce87d3 0x32c3ca82a70a89 0x229c40c45459156 0x20e43348a74914f))) (q (q (w 0xf8445385451157 0x1ab22a2c11d0816 0x206c3c785e30d7e 0x1e52356c11d08ba) (w 0x287414546bf910a 0x334273858f0712 0x159435f870f094a 0x14dc0c883e1054e)) (q (w 0xd34205845d0d5a 0x1514455835b06c2 0xf5424c840b08ba 0x33608e86e5019e) (w 0x2a12067cb330f39 0x20bc3ca428b8662 0x1fc457543d59072 0x1b32252c86b09b2)))) (q (q (q (w 0x1dfa066c0cd0dca 0x260408e84bf0d12 0x2a3a2a2c11d156a 0xe643ce84030116) (w 0x260469885451922 0x47443c85e5156a 0x1e3c091872e8a8b 0x1ab618388768d13)) (q (w 0x2b1a35fc5c90199 0x1d42366c4e909d6 0x36e43bb46e595ca 0x1ddc54687948e1f) (w 0x2ad447e8981109a 0x2b8a2a2c11d0a8a 0x20be08e87710bc6 0x23f43bb81190f29))) (q (q (w 0x1bec2a2882e910b 0x1e522a2c6bf08ba 0x20be4268d2b1626 0xe6420180a31229) (w 0x28c26c8914914f 0x24941cc84031146 0x260449b882f1b16 0x47413e8ab510f2)) (q (w 0x47429c80ce9157 0x125c22e88aa819f 0x33a455c0cd092a 0x117445183991142) (w 0x33e08e8495092e 0x20bc49288a7025d 0x47413e8ab51302 0x22ac2f180cf09b2))))) (q (q (q (q (w 0x151435f80cd08ba 0x20ba067c6bf0df6 0x2d822a2c11d1142 0x2b8c3bb482f8b7e) (w 0x360a35fc11d0d7e 0xb4416a82a11112 0x1bcc3d888470b52 0x20bc2e388c10cb2)) (q (w 0x33424980cf0aca 0x126a35fc6bf023a 0x2d8426b83611692 0x229e2e488389143) (w 0x15d2455c2e31789 0x11746318c37023a 0x29457d45758d7e 0x4743c387768d7f))) (q (q (w 0x2b9c1cc85c90f0f 0x33246cc0cd08ba 0x2c4448a482f905e 0x100c1ff80a305e2) (w 0x14e408f83990eae 0x1a6c51788890f2a 0x20bc42588791286 0x9f422e88d90926)) (q (w 0x4742ba80cf019a 0xb3a067c0cd114e 0x12e435b4539840a 0x2b62067c575019e) (w 0x1af43cd457589ae 0x8ec3108b46905f 0x2366214848e8c43 0x2162470cc8b0ea1)))) (q (q (q (w 0x1fc640f89a30fe2 0x2604426870f1035 0x11743f88ab511b2 0x1c3e06680cf023a) (w 0x47453a838d1aa9 0x102c22e870f11b3 0x2aac320470f819e 0x304152839911b6)) (q (w 0x4743bb87871096 0x117438788a111b2 0x33c06684c50816 0x130c58f86b48183) (w 0x20e43ba812b054a 0x102c22e84c50182 0x1512060c11d019e 0x2a74425454588ba))) (q (q (w 0x212459b85451936 0x30424980cf0816 0x1b922a2c11d019a 0x1b9608e840b071a) (w 0x15143728c31116d 0x30424b80cf08ba 0x30424986fb019a 0x47455840c1819a)) (q (w 0x33e69d8ab4819b 0x26a457584cd0515 0x1b9608e8c8c8a8b 0xfa43a281270ec9) (w 0xfa63258826824f 0xadc43580cf0f41 0x34e455a464b823a 0x1e0c3bf83310a7e)))))) (q (q (q (q (q (w 0x30f40c883e90c96 0x33437281f901ba 0xfa608e845d0876 0x3642263c4c70939) (w 0x3472325c11d157e 0x4643d0879d157e 0x1614543470f823a 0x2ad46d084bf0d96)) (q (w 0x1e0c3b8877f0662 0x2bf2387c11d0e1e 0x1c3c1f447878146 0xf3c58b43e988ba) (w 0x1cac6b5810e8e1f 0x222c1e585ff03f2 0x1fbc3c580bd0b8e 0x236608e876d056e))) (q (q (w 0xd8c46c81190f15 0x3043b688010942 0x236624e870f098e 0x22ca492ca3d14b1) (w 0x113c6b08043040a 0xd8c29b895b0322 0x23644be84c7017e 0x1c3c250836106b6)) (q (w 0x4741f48c7b093a 0x1e0a1b1c49d098a 0x4643c943e98232 0x117455f842e898f) (w 0xd8c4228775056e 0x131c58048b3823a 0xd841ad897d017e 0xadc459870f0942)))) (q (q (q (w 0xd8c42287f30eea 0x47424e8c7b0182 0xd8e11b87ce817f 0x238224ec96516c5) (w 0xa62250c81b087e 0x2c321b1c29b06c6 0xe6420044c782ee 0x1c3e01b81ae8803)) (q (w 0x1dd60bc80a514b1 0xa2c2d88aa31719 0x24f44d286cf0e06 0x17a422282b50d32) (w 0x1f3e08e853f0662 0x12342488cc91145 0x1f3c1cc87091167 0x1fe43f787fd1002))) (q (q (w 0x12a246cc4f108ba 0xa7c55a82991302 0x2aa2254c11d0c96 0x25bc32784471126) (w 0x215c55a88c11302 0x191c25f88110f6e 0x15e454f83130952 0x1244246845d09d2)) (q (w 0x3272325c11d0732 0x250c10e8b5d0bc2 0x207c3ed84a9153e 0x2a7a470c11d08ba) (w 0x2162499c4c515b2 0x238432389330f9e 0x13a432588b28c8f 0x13c422e86468c97))))) (q (q (q (q (w 0x192c57583990922 0x23642e58775091a 0x1fba323c0c1017e 0xc4448d464b8e12) (w 0x208c68b85268f9f 0x5dc28448d9904e 0x2fdc28448e18622 0x13c61a493d8622)) (q (w 0x1f843ca8757040a 0x1e543ab811f023a 0x149c5c5842e929b 0x15e455a86cb12de) (w 0x14fc22e8933099a 0x20f445988451082 0x20643f98927023a 0x191e05f80c10c8e))) (q (q (w 0x11743f784bf0ff9 0x12a467a84069167 0x1f6c6648a9f060e 0x12a608e845d103e) (w 0x29ac15a82b111cd 0xc4c2238aa918d6 0x193c36c86f30a1a 0x218c54f898112de)) (q (w 0x129438887b710ae 0x12fc3f88ab51182 0x117457984a9096e 0x27d457583991166) (w 0x30405f864709b2 0x2472252c5cb023a 0x22c217866710e6 0x25bc2f0858f070e)))) (q (q (q (w 0x250c56087df080e 0x201c5798307156a 0x211429f87af1076 0x2a7c08e83131082) (w 0x20f426c845d1992 0x20643f98927107e 0x191c05f80c1094a 0x12960528924885f)) (q (w 0x16b46428bc719e5 0x35fc3fd82450b1e 0x1b64379893b1552 0x23044c0896f0c9e) (w 0x1fdc3d387f9156a 0x117408e88010fda 0x2a7c1898491091a 0x1fbc21780bf0ff2))) (q (q (w 0x3043f787090182 0x191e1e7865c8953 0x2f5232ec1f91879 0x6ac14b8ae70af2) (w 0xa742bc8ae68e23 0x290c38880ef1822 0x6ac05f84910fba 0xd6c4be40ef885e)) (q (w 0x191c24c471186c2 0x12a421780ef0e22 0x6b466485749167 0x31aa0d6c4d70d9a) (w 0x1ab46b148e78a1a 0xd1455d84cd0e16 0x250c517842f191a 0x239c554470b823a)))))))) (q (q (q (q (q (q (w 0x1f643d287e30fce 0x1174102870b0fd6 0x37454f83130922 0x1b643278ab512de) (w 0x22cc0d688c10de6 0x1f7408e80bf085e 0x6b605f8491085e 0x1afe66486bf153d)) (q (w 0x2fc0d682390dea 0x8742fd41ad8952 0x172a254c1e70c6e 0x133444341ad835a) (w 0xf3c1ed8d648bf7 0xf6e060864a879f 0x57c2868a551285 0x3bc2ba87c7107e))) (q (q (w 0x10bc05f8cc9153e 0x1f7c06087f3107a 0x12a2077c11d035a 0x57c3c98669009e) (w 0x1c4429b87c70322 0x191c24c836106b6 0x3bc4198839107e 0x3043f98819085e)) (q (w 0x30608e81ad0fbe 0x2fc37d883d0d7d 0x172405fc1ad0182 0x20f2077c3db0183) (w 0x22c5b441ad8fe2 0x171c51c858315ba 0x47422e84bf0732 0x114107899286c3)))) (q (q (q (w 0x25c2a543db823a 0x2e4c18c841b1302 0x47453a8ab5077a 0x20643b8878f017a) (w 0x1e52217c81b103a 0x4743bb884d019e 0x22142178927071a 0x3042b2845d07c2)) (q (w 0x2282067c0c11866 0x194a217c0bf0b92 0x1f6c69285a714aa 0x295224cc8210a1a) (w 0x4a439144a98a1a 0x57c52a41298eca 0x169c42588890ca6 0x12644808499071a))) (q (q (w 0x152e32e82d48933 0x1c4406e88850931 0x10bc06086470936 0x33e08e80ef019e) (w 0xd8641c83611099 0x362a217c6ad0941 0x136422e83611192 0x2532250c6ad023a)) (q (w 0x12fc1cc88a3085a 0x15d622e8839109a 0x4bc25b842d119d 0x178c22e8575024a) (w 0x18de38b87e08aeb 0x258a2bac57501b9 0x57c102804f0952 0x86a254c84b0f2a))))) (q (q (q (q (w 0x70407280ed00d2 0x113c24e836303ee 0x1f3c1918519064a 0x1b9406e432382ee) (w 0x11740d68b370646 0x2fc2df8b610586 0x146606780ef023a 0x6b459b84a1085d)) (q (w 0x2fc24b84930a32 0x1fa2250c45d019e 0x10bc25087df097e 0x6b42bd8b370732) (w 0x124c24b845d09b2 0x146405f85bb019e 0x25f424c80dc885f 0x125c28c842f068a))) (q (q (w 0x16fc067849301de 0x15d2217c11d017e 0x2d840d68b370646 0x16fc24a849708ba) (w 0x124c21780ef0586 0xc8e08e80bf019e 0xd841cc8125096d 0x117426c81ad0af6)) (q (w 0x1ab409741ad8bc6 0x2cdc4be80dd0952 0xc8c0d687dd068a 0x16ec21785e30c6e) (w 0x124c07784970b7e 0x33e08e80bf019e 0x125c2df834512f9 0xc8e08e863c835b)))) (q (q (q (w 0x13621b0cc8f0f39 0x3bc2dd8aa50eea 0x1292217c0cf017e 0x9dc0aa4435886a) (w 0xbac21a8c491982 0x8e406088ab0936 0x10bc05f8c39079e 0x2fca060c0cf01de)) (q (w 0x246402182051152 0x3574005801100ce 0x2e640c8804714b2 0x2e407280ed014a) (w 0xb0c0d68b8f0bee 0x3bc61c80c10926 0x47405f80cf085e 0x2fe2588128808f))) (q (q (w 0x30654f8cc91645 0x2762067c11d1175 0x3960ba8273043a 0x442077c11d0219) (w 0x4741f9410d823a 0x4a608e84c28223 0x44a087c11d021d 0x4742244113823a)) (q (w 0xf3e08e8446835b 0xfda1f9c11d0889 0x4741fc43f7823a 0xfd608e83f487f3) (w 0xdda217c11d0895 0x4744574377823a 0x111608e8992886b 0x29d2223c11d1319)))))) (q (q (q (q (w 0x4745394449823a 0x125e08e8ade8897 0x230224cc11d15c1 0x474468449b823a) (w 0x129608e88de8943 0x250a254c11d0b8d 0x47455a44b1823a 0x130e08e8878896f)) (q (w 0xa3a28cc11d0e31 0x4745a7428f823a 0xef608e83bc8aeb 0x2ed206ec11d01b9) (w 0x47461d45bf823a 0x18f608e8b808b8f 0x45a32ec11d11b5 0x4745604117823a))) (q (q (w 0x1bd608e8d048d7f 0x341a320c11d0c81 0x4741b8470b823a 0x186e08e861a86e3) (w 0x222a388c11d0f89 0x4742554717823a 0xaa608e82a88957 0x350a38cc11d0f59)) (q (w 0x4744b34775823a 0x1f1608e89b08f5b 0x2e4a3e3c11d1159 0x47458547dd823a) (w 0x76e08e81da8fe3 0x2c0220ac11d0829 0x4746724833823a 0x221e08e8a9c90f3)))) (q (q (q (w 0x3692445c11d1b45 0x47446148a1823a 0x17ce08e85f29147 0x2aca454c11d1505) (w 0x47454448ab823a 0x22b605c842e823b 0x372457c69b0985 0x2b441fb48b383e6)) (q (w 0x34dc1f687889177 0xe0400c8ce687db 0x7d406e48c19956 0x232619483f29187) (w 0x302458c00f1161 0x84426340c188fe 0x1c160528704919f 0x3fa468c45d144d))) (w 0x8db966e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(2,1805979736741134346),(29,66498447071048940483936400),(33,113259361722383),(35,1094496220117393614),(64,10183021592041931055122),(67,544757697290793403921059741836),(71,133606435250206),(95,10470162465),(96,73148535509391543813988509),(102,393248),(103,522470889263661088),(104,222849156487367541195838472202),(110,1425454),(114,571983612963129055019895357466),(119,1288047087694594070),(121,14832607381),(123,66498483964537087903039633),(126,123159664853081),(130,1914089222441812010),(132,252569993078376515249381892130),(134,1288047087694561294),(135,1288047087694594062),(136,1540279456911474758),(137,1288046537603203086),(139,10551785325185745502233),(141,1630397080600928354),(142,10551893420373096783894),(147,10470228001),(148,1585320401323098144),(151,10201341985),(163,14905419600110310195234),(176,247617327407579009581060595746),(177,1324114368627277863),(178,1324114369164148775),(179,824254950418817166),(181,1053956124741918895),(193,128104850071694),(207,19949416053143706691321866),(208,100617126535310),(209,10994736881380184383498),(214,1558296054712582170),(216,1040455770481934478),(227,130307833036971),(230,129206173704365),(232,9298226495469085237418),(233,9298226494914899878030),(237,4612095878432226017311),(246,96218677321873),(248,792729752825872427),(261,175924612169745),(267,11879694480),(268,3837386676579804241942),(278,163425616602537183590800834570),(279,282280554095039643588122443794),(280,11289920815357093109778),(287,197370726645808),(292,1135011021960085660),(294,8966171583096624423118),(299,138554908508349),(308,12416606375),(311,7526992243785515253896),(322,7505387856700126030729720984199195),(325,13356005718149586182223),(326,1612380482799722594),(327,32438948806682),(340,20771215838525594552040946039781605407),(341,117570471175457090184601610),(342,8965680620359905665053),(348,2515266397298923014271456770277404),(354,76472675473257231524511897),(355,76472675437228434505547921),(357,247724370334842902),(368,14794739153262386675778),(381,1468220762757857351),(382,1468229558850879559),(399,1094502817254269129),(400,15638143153),(401,50583642456090),(412,12175256455500821782538),(413,12175328513094859710474),(430,129207784546474),(432,1053962164874338334),(433,73450656103665879947215002),(434,1135040711928217778),(438,14351864159359312584731),(439,104576695519583047935803407),(440,68726658187306),(443,1504245711217672206),(445,601708682971479263127449272524),(446,113812741644303),(466,2332724718724998253256492586385418),(467,7017998479299053705295269300813850),(468,6510051359),(469,12470512451469814947858),(470,12470512453668838203410),(478,17594266632214),(485,355801964828901393),(487,1558296054712647706),(490,708169410360348741612343779360),(493,355801964828868625),(494,65289816399338940839149704),(497,127008023134231),(499,856730678146176996341057290266),(500,1134992876326101023),(501,12618090910408166268950),(502,117659959230487),(503,8670987648569557074094),(505,1558296054712647754),(506,1540279456911474710),(507,1540279456911376406),(508,1540278906820018198),(512,972895727079022663),(522,3579078225696647274521),(526,9298212923638247186507),(528,1134990677303369817),(535,1558295504352788506),(538,17594266599438),(540,83572548034584),(541,491552),(543,927825092632322126),(544,1094498968896454834),(546,216190376380383246),(547,68722698223645),(548,53332488683552),(549,8389550168),(551,14497276047),(566,122408351372412926619615298),(568,120960977158219),(570,2515266406971510306941989988876316),(577,1026942225773822109),(581,8929278094399113904282),(583,1139536065151606984),(587,3691397142),(588,47832447205401),(589,413),(590,1040450275608232111),(591,1094495120471548054),(592,950360),(594,950376),(595,10551893412126692425745),(596,432),(597,1032515441575152628765896966170),(598,12618090910408166268998),(599,128654740144299),(600,420),(601,86441406191725022686732313),(602,1031424380426772503),(603,416),(605,37783248892002355976142882),(607,481935743771099215),(609,428),(611,127005405601937),(616,194620672491619),(617,194621209362531),(618,194621209395299),(620,15705358563),(621,16242229475),(622,16242262243),(637,4243215057748501389391),(638,13208332681419566997542),(639,96768768655375),(647,599233709292125307270466224332),(649,1612345298024587305),(652,424),(653,15638003880),(655,8929237562002467578061),(656,1089990971021189270),(668,21475328047),(669,2515308503280075520234416035397666),(674,8377259161538005623649387558953039),(677,175933605888032),(678,7896134288640320413774),(680,9297807599670978142223),(681,138554371817676),(682,133605361377423),(683,130307833036972),(684,138554371571884),(685,792729752825061391),(691,127008761110694),(696,557129238669591904271804588063),(698,846853145309220565352855535686),(713,13724936101522781667380),(716,8523413676186255278230),(717,134706416484531),(718,138554908508340),(723,21475221536),(727,224307486441571),(732,1058459724436398255),(735,846849518089030855946956030024),(739,68723436568618),(742,1751936541212688394),(743,8670987648569691291822),(744,1769950939722170378),(745,113811266068646),(746,14315123789751604543522),(747,2312442300355490579888528234397714),(748,1823994135250616330),(749,1842008533760098314),(750,15089887040847405711394),(751,138546317778974),(752,3449143),(753,123159127375905),(754,3514655),(755,3547451),(756,37782879880570134554337340),(758,193138595101796551330933891082),(760,3449113),(761,188030850195478),(763,1094478076094898346),(765,1364715488643178534),(766,68723436552224),(767,3547423),(770,14499591230488700059682),(771,14647165183078376472610),(772,14794739135668052885538),(773,14499591248083033849922),(774,3187043),(775,128657893703713),(776,3186983),(779,247607957310063223079140941863),(780,3186987),(781,481918149437308975),(783,3350827),(784,534846318737317434148089176200),(787,463901001343385614),(789,3547439),(790,175930249535536),(792,34456821090472030252523530),(793,68917073739274662092333259),(795,123157516566561),(798,63779392733266),(799,411078048925814595148352666896638757109794),(800,32989308665882),(801,13724936101522781741108),(802,13355924648405873582125),(803,14832820437),(804,8707921672962785788108),(805,123159128260666),(806,16443400371),(808,122406174417886809864421391),(811,2892097),(812,3547457),(813,1094477526137757862),(814,7785472088),(815,3187015),(816,14647165200672710262850),(817,3219787),(818,14942313105852063088706),(819,15052993570294320398402),(820,119853277724705),(822,3318109),(824,129207314800655),(825,10551929453568162258970),(826,12212194965348715659298),(827,32039412254177977467813898),(828,3481935),(829,3514703),(831,3187027),(832,100617260679191),(834,1695819),(835,62567150450249943745183770),(836,113259361976353),(837,309517956149306867213540851746),(840,127008761110703),(841,16617114724944771795730637837180223498),(842,70730683775565250262589585),(843,15772377295),(845,3514715),(850,396364600662482975),(852,14942313108601580388418),(854,1026938926232314009),(856,27506272499040244306853919),(857,8966176092744169619654),(859,123159127531553),(862,196819494387782),(863,68727262249052),(864,9298253512116161364118),(865,8966104026902922125513),(866,175930249535529),(868,111829881547431942942285874),(869,3416427),(870,1892581),(871,3481963),(872,119857237147681),(873,109414243783225349371682914),(874,8929264587446643253417),(875,1139544311555612853),(877,226507784413232),(878,1914156850392956976),(879,109417084843002236905455690),(880,9335147005214604058805),(881,13873626950668336824372),(882,385056),(883,13892903054),(884,3449203),(888,1040451374918820039),(890,68727195009084),(891,175925820129309),(892,1053945129088696474),(893,123159933730906),(895,8375664079363223412878),(896,1013430876867133593),(898,118761685901495),(899,10551947470165694996502),(900,123157785206842),(901,73448811145479500027363354),(902,12282306713),(903,8633859946850014077069),(904,68723436544032),(905,113261912268854),(906,247615514018881117783834509330),(907,4026925088),(908,517972787932512298),(909,623995230529722300724615241901),(910,13761721467540317995042),(915,61057653792546199668441134),(954,26391433527334),(963,972895729294393497),(977,1360181098931675150),(982,463901001410535438),(991,133055538471123),(993,1013428126947156118),(994,68725987016733),(995,3288653839),(996,8357145076112252484184859155595298),(997,123709823844385),(998,100065222451254),(999,127558852731055),(1000,166029410254886),(1002,8389091360),(1006,53332421484570),(1016,32989308600346),(1047,1612415117013073950),(1048,123159932780577),(1049,4026916896),(1050,1135040157474267164),(1051,1135030265761988697),(1079,1094495120471548102),(1080,11678122033),(1081,1396172513025007638),(1082,196819561537571),(1083,1026938926232289433),(1084,517946946456313882),(1085,11142049619144025038865),(1086,3383655),(1087,3837386691973302583334),(1088,3383583),(1089,2629919),(1090,15033663521),(1091,843864),(1092,126458870440032),(1093,138554707329112),(1094,563003285842886688),(1095,113813010899089),(1096,19260637216),(1097,102816283074587),(1098,3449209),(1099,63778923020336),(1100,68915671633582329186009230),(1101,13893157015),(1102,118761685901510),(1103,14497276111),(1104,846820508149126327687409426454),(1105,852056),(1106,8264979067335235330075),(1107,139102851432538),(1108,720928),(1109,409860003831472150),(1110,1558330689328922698),(1111,347),(1112,133055538454671),(1113,96768432914478),(1114,3383599),(1115,1026940026482163865),(1116,65289853522512868277403784),(1117,1932092624492609558),(1118,206715971493976),(1119,8486484160886587252763),(1120,13893042359),(1121,96768164479022),(1122,468422193693638681),(1123,113261912653878),(1124,1558357077675171922),(1125,247615514129579597174357114890),(1126,128652524994609),(1127,127005338476689),(1128,1711489362825142332),(1129,3481959),(1130,13893157031),(1131,127008761307334),(1132,109417084888092659004588074),(1133,626466576029664847147148935308),(1134,128656685744225),(1136,127008761372847),(1137,13893189703),(1138,25233883239),(1139,13873608936818844606512),(1140,1058466873409683663),(1141,127008023109834),(1142,1040456873416392902),(1143,1094495670428688586),(1144,14430101649),(1145,113813010628679),(1146,133055471337683),(1147,1695946),(1148,129206509478030),(1149,1026937277166223559),(1150,10469777441),(1151,129758144512043),(1152,123157516771382),(1153,1058448728514674830),(1154,21475328041),(1155,11142297321521979711530),(1156,101167352111254),(1157,1058439924568932382),(1158,13892116495),(1159,10551947470165694996494),(1160,222109000056931),(1161,1040440377856114857),(1162,1094498968359354550),(1163,11142315338119512449038),(1164,15033565217),(1165,127558852591791),(1166,15089999657227509891106),(1167,108202661326189092844003375),(1168,202317387653161),(1169,14955417426364607916704153666395979791),(1172,2629947),(1173,247617025176151133020431597584),(1174,2028478672963555933725056765018140),(1175,1044962122311065775),(1176,1139513522008596634),(1178,55314591967526261657600136),(1179,3514721),(1180,3121473),(1182,127008761381079),(1183,3416379),(1184,37782953726089375183700002),(1186,1139531116141191322),(1187,51509653890049695051188111275354030114),(1188,3481903),(1189,25841073651726),(1192,1058448728514674833),(1193,3383607),(1195,2629943),(1196,15034073232),(1198,3449175),(1199,1058448728716075162),(1200,2547999),(1202,11812593815),(1204,1040432131183337622),(1205,1139536064883155144),(1206,1008923976489705526),(1207,3416445),(1208,123707272953910),(1209,963869287847886934),(1210,14315123807345938333762),(1211,1135006073687965820),(1212,133606032556210),(1213,16309330098),(1215,1094504467595583658),(1216,3416411),(1217,127008023109774),(1219,1040432130981970062),(1220,8486484121853924925523),(1221,138548934582331),(1223,1094503917571096746),(1224,196819494158374),(1226,1094498968963571890),(1227,1053905541636317214),(1228,1089999759597133854),(1229,8634085096041432768608),(1230,116560246309013),(1231,8966135553749580988598),(1232,66196252509633430609363084),(1234,3481969),(1235,206715165843509),(1238,15503843470),(1239,175925014822929),(1241,3383667),(1243,14430101646),(1244,13893157039),(1245,14430101679),(1246,12416630957),(1249,8486484158686758821927),(1251,3039543),(1252,103366643761203),(1253,11437828105237896192038),(1254,7969898772231695442056),(1255,14698537165),(1256,13892771982),(1257,102816753819802),(1258,788225053955334286),(1261,16624574905800796888285198),(1262,247613398103517356855681761290),(1263,3652689537967054798858),(1264,206715904262229),(1266,3416435),(1267,127008761389254),(1269,1666400589322010674),(1270,1053944579131490446),(1271,599233709697994210938191503560),(1272,13892968618),(1273,13208332681418425950255),(1274,133605831188693),(1276,129207314800782),(1277,113259362132046),(1279,8412701705241055789210),(1280,1040432681274695830),(1281,27649343536),(1282,842269349196734606),(1283,1058448728581857422),(1284,13651108582383788974135),(1285,9335079442422691348680),(1288,842269349196808334),(1289,96218677321870),(1290,11585073225236054728730),(1291,32644945066126123295170586),(1293,927841582420713487),(1294,282280555275775397087943393298),(1296,1135020363647705166),(1297,1058466323049865370),(1298,25234841688),(1299,1711436585058926652),(1300,133605831123122),(1302,1094495120404332698),(1303,3449191),(1304,1058469622188712090),(1305,8412728729038447386839),(1306,1058469622188753101),(1307,14430126247),(1308,8412710711340798935190),(1309,202317388120111),(1311,118211594494102),(1312,99517681959056),(1313,1026944424662982860),(1314,118211594543254),(1315,12416557208),(1318,1026944424931451080),(1319,206715971362841),(1320,1914089222441615402),(1321,247607957310063223078939590666),(1322,15533252941954410799142),(1323,119856431841359),(1324,1094477526070509718),(1325,1094477526070542490),(1326,927825091356794911),(1327,104576695564619044209549341),(1329,1139539913039519898),(1330,231474847219744),(1331,1094498968963555482),(1332,129207314800838),(1333,14942272563556993196059),(1334,120410617782426),(1335,10551929440923711389721),(1336,1094498968359362743),(1339,1053962173465329862),(1340,1089973376687399062),(1342,129207783759947),(1343,8634067138824709456076),(1344,175930249314333),(1346,1630371791766306890),(1349,1026944424662892697),(1352,96767761850508),(1353,1040449725517127830),(1354,13892698187),(1355,206715166138455),(1356,123709554950237),(1357,1139539913509396685),(1359,1026944424931295389),(1360,14905419600110645796898),(1361,24696946729),(1362,1099011914909311159),(1363,175930249486368),(1364,7708107968795399030618547114442786),(1366,102816485294234),(1367,102815746965565),(1371,1035941169831927838),(1372,13893181585),(1373,1135036313882042570),(1374,13355924648406880313355),(1377,1855551773738893372),(1380,1139531114798727325),(1381,8523413694331284431046),(1382,56630754795552),(1383,252563344724350999822212415498),(1384,3514711),(1385,133605831155925),(1386,824256049930616982),(1387,1013430876934185105),(1390,3547447),(1395,14497276114),(1396,1950088878576943126),(1397,1135040711928479954),(1398,2028466291749552967052931537059858),(1399,1526756559844163594),(1400,355810211233259542),(1401,1135040711928275127),(1402,76171292811814382176207058),(1403,129208119345182),(1407,109413689344166),(1410,15503999081),(1411,127008761307311),(1412,1396163716932059167),(1415,1058449279075868826),(1417,12765561280205473407007),(1418,1053962173465305230),(1420,32039412254177977467813903),(1424,15369650290),(1425,8929264583050610270409),(1426,2150183021712667094620374800023562),(1427,9298253517067185127626),(1428,1089973376687325334),(1429,130305953980587),(1430,103366643630131),(1431,103366642786331),(1432,14430126223),(1434,127558852821031),(1435,1139536064882999453),(1439,1711436585595920476),(1440,8929206035155875651785),(1441,1666456668710273139),(1442,824258249557745814),(1445,972895730301067417),(1446,1139544311555596466),(1448,25233760344),(1449,7564079388915934544008),(1450,127008023134391),(1451,1630361895557636173),(1452,133605361385687),(1454,127008761258150),(1455,986391685037965469),(1457,127008090284182),(1458,1089973926376063130),(1461,8929282601297611768013),(1462,8043744286519219970071),(1463,14021219025409400537148),(1464,175930249535533),(1465,8670987640872774353070),(1467,8929215044004330766538),(1468,175930249535520),(1469,1765467132310962215),(1470,8929070911221921120426),(1471,247605539200129040543652315146),(1474,16617195854582279560451134474103775242),(1475,65288746528717261354746001),(1476,109413152407694),(1478,4612212995665527406632),(1479,1094478076094898330),(1480,1914154643182379078),(1482,53199119357155448965939336),(1483,9003105606939157643476),(1484,133603213639863),(1485,6383294111765278867592),(1486,129206509478086),(1490,1044962122311327951),(1491,127008761307319),(1492,1058466323519676623),(1493,1040445325658235025),(1494,1058470170803519662),(1495,129207314800785),(1496,8929215044004330725581),(1497,8412701696994047139994),(1499,127007486197961),(1500,9335115471769533120691),(1501,127558852665527),(1502,1711436585595797564),(1503,127008761372879),(1504,30226318708691662164000839),(1505,1044962122311000233),(1507,1842027226665984034),(1508,10551929453568162258958),(1509,13893181582),(1510,8670987648019868508330),(1511,13893156879),(1512,1026942225639629000),(1513,15503843473),(1514,8670987648019868377263),(1515,819754099772031030),(1517,123159866687693),(1518,86441553801713007995387935),(1519,896304296508899468),(1520,55617266144289887205113992),(1521,8966176092744169758924),(1522,1040428282691272873),(1523,12617969311018801094687),(1524,118211393175697),(1525,9335079442422691332250),(1527,1058456975590146147),(1528,13651113095330338922551),(1530,134706416238771),(1531,118761685827751),(1533,238047421874214),(1534,1040450824424702118),(1537,2089335797133173826439968242941962),(1539,129204025663563),(1540,1878064824006098994),(1541,6863008500583537827867),(1542,1396179110363324454),(1543,977399330801049742),(1544,9298217483319410770074),(1546,15503999119),(1547,206716575572072),(1548,127008760971415),(1550,133055739773139),(1551,8486511180284925698087),(1552,1040450824827379878),(1554,1135026960717471834),(1556,76171292807286590339997865),(1557,8486511180283784847399),(1558,118209782366383),(1559,15034073118),(1561,123159128227894),(1563,13825220638),(1564,9335147005211651268781),(1566,11812593834),(1567,113262180704314),(1568,28723388447),(1569,98967590600734),(1570,9664323614),(1571,100617260753049),(1573,1094503917571063974),(1574,1094503917638443174),(1575,102816753819818),(1576,101716571013289),(1577,127004733890631),(1578,76473487157030168680571050),(1579,121510666354899),(1580,7969898751338826875028),(1581,837765749569536142),(1582,1139539913509134509),(1583,85771571437596),(1584,113260167438364),(1585,119860592648282),(1586,981868288160776281),(1587,833266548525547670),(1588,224308023312483),(1589,13873608936818911715376),(1590,1053962723422486682),(1591,1058466322848276625),(1593,1135040156668960784),(1594,7600878270131204579382),(1595,8486321992267675230262),(1596,247615514129579598823826194466),(1598,128651249950750),(1599,123315045737123898500702274),(1600,96768768680081),(1601,6899893028269067477022),(1602,202317388111920),(1603,202317388111919),(1604,12064621012759039246370),(1608,12765628834750780792858),(1609,990912328639144093),(1610,15638143144),(1612,13355929156955920621615),(1613,1094503917571219657),(1615,120406858768467),(1616,13208386729564038815782),(1617,96768767614991),(1618,224308023345251),(1620,9298194954321929101383),(1621,12349530255),(1622,127008760987814),(1623,138553901154409),(1624,113812742463633),(1625,8707921672960638042284),(1626,13892968599),(1627,1135036313881641130),(1628,133056342933609),(1629,128658296356969),(1631,13355924648408021327914),(1633,9298253512116429856951),(1634,409871001766641678),(1635,13651113095330339184727),(1636,8412728729038313152669),(1637,138553833988211),(1639,9298248983227028275317),(1640,124806650757288),(1641,8412557571359201657000),(1642,626466576730762747728709083290),(1643,981888085410529436),(1644,932356185419800747),(1645,129205167063215),(1646,133056142106791),(1647,1099011914909573335),(1648,990912328102273181),(1649,68915671624569631903293594),(1653,247613398103517356856889974818),(1654,113811198918822),(1655,1094498966681591986),(1657,15052993570294521724994),(1659,113813011112078),(1660,1878064824006230066),(1661,1135036313881682090),(1663,120410617364555),(1664,1040432681274720431),(1669,133606165790750),(1670,127001244287006),(1671,62476251390326538038186455142729318434),(1672,851283145185796126),(1673,1396179110363324438),(1674,8375664084311025746090),(1676,1139513522210095258),(1677,1099011915513651410),(1678,1711436585058926621),(1679,123705259687960),(1680,1053941280395296874),(1681,927840490828922958),(1682,8486430115490425069607),(1683,981870484633411611),(1684,8486484121854260568154),(1685,8265123242997524987979),(1686,963856088674541596),(1687,963853886832238615),(1688,85768014356507),(1690,963872585039691799),(1691,963870386016215063),(1694,1008905284121591904),(1695,1035926881885814886),(1696,109415424419900207481585771),(1698,8966144560948835467414),(1699,247616118481759394950677676042),(1700,1094502817254269082),(1701,100949106358957323512569887),(1702,1396163716931960863),(1703,1139544311555645621),(1704,175925887361056),(1705,8412557571909225906326),(1707,8265069139324829949967),(1708,747786514375139103323181146126),(1709,11807051242930184871984),(1711,13356005718149585920047),(1712,6420241644757493858444),(1713,126454038577185),(1715,1396146124410445865),(1716,96768768680078),(1718,93702598165046504173453352),(1720,534845109737661303627906728072),(1721,127008761233577),(1722,1135036313881764015),(1723,15100510238),(1724,12765628834200420605963),(1725,1026919682966642856),(1726,108203104088588605979025455),(1727,1693479916211699770),(1728,86447494243346117275418638),(1729,930968390449340098374653059106),(1730,927843781712404495),(1731,1711436585662644273),(1732,1396214296614461471),(1734,981883686357368922),(1735,1135035762783133774),(1737,126457662455905),(1738,1094477526070509711),(1739,1135040711928520914),(1740,9298140900131283918875),(1741,9298212957725321977899),(1743,1040450275608486038),(1747,1040455771018879144),(1748,1008923976758140986),(1749,1134990676833755160),(1751,9298212923639857995875),(1752,8966176091094701007063),(1753,15975362285431414972430),(1754,252569993152190516990543462439),(1755,8265105214309727010905),(1757,1139531116342124698),(1758,126450683093025),(1759,203417369329699),(1760,91277847339953085911261215),(1761,109412029908202684592807978),(1763,15368724513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x338a46fc0bb021d 0x1f44ee492581a6 0x196416a49278782 0x2a403980ee9267) (w 0xa841674073811a 0x64c0cc85d9028e 0x18ac0f281e302b2 0x4943cf408d8cb2)) (q (w 0x64e2f284c28153 0x1724427493b8226 0x19643e449438152 0x1f2615384a90936) (w 0x253639f81230f3d 0x142c65c8309064d 0x1c0c55482cd18d6 0x126c32c86d90de6))) (q (q (w 0x131418980290952 0x1e7c08c8781153e 0x1ee4409885b10ba 0x21b422e80a9109e) (w 0x193a4a1c94d1286 0x141c432494f8936 0x1a444380110026 0xadc3c080ff0156)) (q (w 0x21b44a782cf053e 0x132c190840b0b92 0x2a44278943022a 0x1e0408c879e8157) (w 0x2a2c05589558072 0x217408a89430996 0x2a2a055c0a9109e 0x2a4427885d12aa)))) (q (q (q (w 0x45426580ab1522 0x2ae054884f1286 0x353242ec96f096d 0x131c432495595ba) (w 0x454265840b110e 0x250c10280dd03f2 0x2a605580a9109e 0x2532055c49b1405)) (q (w 0x47c3cf40a98152 0x1712054c0a90ec2 0x66c147459b8b36 0x219618e8a688ec3) (w 0x10ba103c20710f5 0xa7c468487b9302 0x250e2c38a4e91a3 0x12b24a6c3a10645))) (q (q (w 0xe84217495b95a2 0x259e1ad834492c7 0x7041a48cd9035d 0x12ce08f84b28383) (w 0x46a4bec10b07f1 0x1eb43eb411b8d96 0xf3a4c2cd590ff6 0xe841fc43cf8742)) (q (w 0x264e37484b0931b 0xb2e048811f0595 0x14624d1c1ab0a95 0x24c1fa49a9934a) (w 0x11a415649ab8832 0x26c60d389d4855b 0x140a4dac11f14dd 0xfe24dfc157099a))))) (q (q (q (q (w 0xfc41bb49c195a2 0x12da1f8c67b0226 0x27561d089c59812 0x11942178d791709) (w 0x12fc179898108ce 0xbce19886b1096e 0x275e27384e10c79 0x27660a081450a55)) (q (w 0x1ac44eb82d905e5 0x12dc36589d90742 0x13c08942f38662 0x44c1ba83f88d63) (w 0x8dc66e4375885e 0x268c06e49d792a2 0x1ba4ecc9af1347 0x278e02a89dd803a))) (q (q (w 0x3da4f4ca510a31 0x27c49a40f78922 0x118c09440238046 0x2246448810e926b) (w 0x29924fbc18500e1 0x8522fcc5f91102 0x14624fec14b029e 0x126c5614a038d9e)) (q (w 0x8141654a0d8a7e 0x283e03b85d68597 0xb4413082650486 0x834104865915ba) (w 0x175a50cc0cd0952 0x5dc6764a1f8486 0x27a619889e89457 0x55251ec1af052d)))) (q (q (q (w 0x10ba524c2bf0576 0x29461d08a4b8662 0x29863ef87db0fd2 0x1e4c3ce8a510f3d) (w 0x2746894a518f1e 0x1a7634e8add14cb 0x199a539c85d0b6d 0x33ca206c40d0822)) (q (w 0xadc16b4a758716 0xbe445d84c285af 0xa403288da9177 0x236e1538a7280cb) (w 0x442539c5870d7d 0xc745e84a7b9196 0x115a541c37f0702 0x46437b4a8781aa))) (q (q (w 0x2a2656884c28def 0x280c2954a8d8222 0x2a7654584ca951f 0xd7c02b8bdf0701) (w 0x2a7c01e4aab9516 0xe0403483030396 0x132c1ad8057003a 0x12a21adc8f71556)) (q (w 0x6442e34aab95d2 0x2ace113828e9563 0x255e689895716f1 0x260a55ac2a1178d) (w 0xefc1d64abf80b2 0x51a560c3f707f2 0xa842ea4ac38542 0x125c08582ab0512)))))) (q (q (q (q (q (w 0x2b1625485e714a6 0x5f4130827f05a1 0x2b662448ce0958f 0x324c2cd83d10b89) (w 0x2b321e8c2c30912 0x5fc4814acd8832 0x229a0f9c1ab03e6 0x9d46c646698cd2)) (q (w 0x143410c48a784ee 0x2b6e02783768433 0x2b7e0fc82051185 0x2b8627784ed0b89) (w 0x205a571c331151d 0x209441188210d92 0x47c3ca4ae59032 0x212a097c12f0eae))) (q (q (w 0x327c1fa499b9336 0x2ba6258895d0892 0x2be63d08c7d0ac5 0xf24c6c2f91319) (w 0x13c3cd435f86be 0x2bf66e3884895f7 0x2580c85d144d 0x33e425b4b038616)) (q (w 0x2c2e3cf879b1332 0xee2586c1ab0a69 0x64c4874b1187a6 0x6044e98154921f) (w 0x2c6e04a83f6962f 0x44258ec01911a9 0x2cce1788b1f8732 0x2ce600c801714b1)))) (q (q (q (w 0x2c74139489b9136 0x365244dc2391136 0x226451e4b3b8022 0x330c2cb85bd148e) (w 0x228a2cbc2390afa 0x1364283850b0832 0x1d4440b881f0b2e 0x244c56688208b2f)) (q (w 0x2e3c4e981c31a46 0x22044da80b914b6 0x240c06e85a70c9e 0x205c3c7811f0b2e) (w 0x296404f80a50ea2 0x2cec5cc8b390472 0x2a942fd87d08b2f 0x17ee62782530322))) (q (q (w 0x330c14f84cd10fd 0x17ec6918c390e36 0x2e6410288210a1a 0x5cc06e816d02ae) (w 0x17ee44d859702f2 0x16840c88bfb0df9 0x16142de85f70a1a 0x17ec26c857d1986)) (q (w 0x5cc0bc80dd1042 0x2e6444d859702ae 0x29743c745978472 0x2c5c66889788b7b) (w 0x60411c8a5b0386 0x9b41398b8f049e 0x12145d841c38472 0xa4e1498c3c8bf7))))) (q (q (q (q (w 0x71c2ab814f18a9 0x1c6e44a8a968aaf 0x2faa43fc4130251 0x2c7a489c2e5075e) (w 0x17e4077497985f2 0x1ac00e813c8bf3 0x36ec442413d80da 0x29761618b5e948f)) (q (w 0x1ab207bc13901ed 0x4ec1ad46ad85c6 0x244e176891286b7 0x154a566c1411649) (w 0x48420a45538aae 0x105616e89268243 0x1ab21d2c2dd0749 0x48c1ed455785ce))) (q (q (w 0xc26184891a87b7 0x3342356c18d0a0d 0x26e215ec2c1057a 0x170c14c42c1861e) (w 0x246e2e487e08b87 0x2122493c4f305f9 0x172440d49b98b92 0xabc0158630962f)) (q (w 0xb445e486731612 0x2c7e32c85ff15ba 0x13fa592c7c71a99 0xfc4db44ff83f2) (w 0x2d1e01f8982967b 0x2d26217856b197d 0x26425a7c5850941 0x2d6e3c8879b156e)))) (q (q (q (w 0x1e825afc3a113d5 0x36641f345518aa2 0x1a410b43e78f42 0x2f0c0c48be496c3) (w 0x206406587ee96cf 0x32c5254b698f1e 0x2dd60d38c3c9497 0x2b525c0c38d16d1)) (q (w 0x10744224ad582fe 0x2e0e44485a0883b 0x16725c2c8e50f35 0x83c3914b8b87ae) (w 0x2e7e6ab87949727 0x1e3c3c98ae31a15 0x1db415b880095c7 0x36407c498b9316))) (q (q (w 0x2e8e17c81109743 0x116e22c8c1d08b5 0x136c2b9821d12d1 0x1e6a5d8c565099a) (w 0xfd25dac7e7013a 0xfc1bb4bc38732 0x27e64fc87ee978b 0x4445f38c751769)) (q (w 0x2f460888ab707ea 0x17da5eccc7f0251 0x2d6400041af835e 0x310a5f6c40b0826) (w 0x22125f9c2110426 0x2fcc6414bf98b92 0x9c02a806e97f7 0x141a5ffc11517e6))))))) (q (q (q (q (q (q (w 0x1614285857f1666 0x250c52788a30f3e 0x130c56887910832 0x24b2599c49b0de6) (w 0xaec5fd435986b2 0x52c5fd4c01824e 0x3016005806e97f7 0x1540fa8055022a)) (q (w 0x2384443879a9813 0x137424b83ed014e 0x87411982370f12 0x23866048bf30e8a) (w 0x1e6a609cc7d1aed 0x158c4cc850b0a06 0x146436589a50a4e 0x306e3ce84dd096e))) (q (q (w 0x2cce2208b3309b1 0x2ccc4f488f10f1d 0x34c3c985c90f42 0x7a46098c1b06c6) (w 0x4bc47082970322 0x1e643ce8c0903f2 0x23866008bfb0e8a 0x984599cadd0951)) (q (w 0x8cc4a8878902ae 0x336c5f98297043a 0x9f40eb88e11216 0x278c470c1271802) (w 0x52c5ff49e3822a 0x46c25b4bfb91c2 0x8dc2be8297099a 0x16cc2c285df0f3e)))) (q (q (q (w 0x1e7463e87a110ba 0x15ba08dc7a1056e 0x1e7c25b89e50bbe 0xa5c266821d046e) (w 0x75c08d890b196e 0x2fcc10885c904fa 0x1e7e0fc80aa8237 0x278c08d885d853e)) (q (w 0x33ea08dc765110a 0x336c5f9829713ae 0x275e13e81d71216 0x1784057808b04c5) (w 0x91c3c484b1003a 0x20c08a821d0466 0x2664583879a93c7 0x27a4365878f0a4e))) (q (q (w 0x2c1e3ce84dd096e 0x2ffe2948329111d 0x12dc4f486cb0f1e 0x275c3d08c7d0f3a) (w 0x1e4c08d8bfb1a22 0xa5c14c819101a6 0x46c5fd8d1113c6 0x1540e949e391c2)) (q (w 0x310c0d2803703aa 0x275c08a89e317e6 0x275e08d8bfb1a22 0x2dc2c2840b0941) (w 0x2664289425b84b6 0x32b42a1879b0572 0x1e5c3c284dd160e 0xb0457149e38f3a))))) (q (q (q (q (w 0x278c6a784cd09b2 0x126c469864f059e 0x96c13a87890a32 0x9f414b819103d2) (w 0x1e4c0fc82410b52 0x2bc045849683d3 0x8cc123825b8f12 0x36c06981e9043a)) (q (w 0x96a0f4cd110106 0x34644e9821d0466 0x25420f4c08303d2 0x242c62780af002a) (w 0x1940f4827d03ae 0x1960418d110f32 0x7a6286840b1145 0x131c4b2879b0162))) (q (q (w 0x1960328083003a 0x15412dc01d1729 0x275c0328bf31886 0x4544708bfb0236) (w 0x23864578c9080cb 0x242e17c84cf0d79 0x94605a82510161 0x275e05e8d310ed9)) (q (w 0x123e249877b091d 0x275e69389d70fe5 0x208a4f1c2a50ee1 0x17941f84ae38336) (w 0x2c1e0cd87f087e3 0x1ca25cac35507e5 0x48c3994bf38246 0x300660587de97f7)))) (q (q (q (w 0x205c40c89d51049 0x20a452787549813 0x5bc356865a949f 0x20be55b882e8d5b) (w 0x12dc26183f110f5 0x20fa43dc04f0662 0x20a642088291216 0xe844a68b2f1389)) (q (w 0x2d860e58b60965f 0x13da605c4190e89 0xd5c2924c139782 0x1664656434f869e) (w 0xec421384028b33 0xc1464d8aca884f 0x195c49a430589ae 0x1b6e24d86da8caf))) (q (q (w 0x2b2e3fe84cf0ff5 0xbba60dcc770fd1 0xdda432cba910ca 0x19e428c4ba98cf6) (w 0x148c517891e983b 0x30741bb86270962 0x2a245d1452385f2 0x309e0c9810e9847)) (q (w 0x35f2611c3991845 0x334c1394c318a1a 0x14b429881d4986b 0x3cc23f80f114ee) (w 0x1741bc84cb0a12 0x27c0bc80b10036 0x2fcc3c4405d937a 0x31ac285830881e7)))))) (q (q (q (q (q (w 0x1bcc3818aa9059a 0x1cdc24d864f0db2 0x48c3a087250e5a 0x2a7c249845d0626) (w 0x31aa184c1230e72 0x1bcc3818aa9059a 0x143424d864f0db2 0x29dc46a8c4a97e7)) (q (w 0x55c62648d58602 0x10c14581e50e7a 0x1aec26988d50d12 0x31ac2858517123a) (w 0x1bcc4a486cf059e 0x126c28c864f0db2 0x1cec18480dd10e2 0x1d0454f831317e6))) (q (q (w 0x1cdc39c872d0e4a 0x124c248845d0246 0x2fc48c847f17f6 0x10c426540438aca) (w 0x95612a80fa8613 0xe84218c0cb085d 0x21c64c985728927 0x33246ac8f307f1)) (q (w 0x274c479c0d3017e 0x29de0fa81f91132 0x354a5f9c53f10cd 0x5cc67681a5196a) (w 0x29de02d817314ee 0x1ce43cc81230199 0x16c0b981f503f2 0x19d419c473994ee)))) (q (q (q (w 0x6fe2728353037e 0x11fc22b8b110075 0x33408a8919017e 0x165c479845b067a) (w 0x1ce406e820506d2 0x80e10189328077 0x2a1219cc3cd0161 0x116c28c83290d9e)) (q (w 0x34c3ce89990f42 0xd4e47e81251b7a 0x19d6426899b0dbd 0x11fc26588f508ad) (w 0x146436786748dbf 0x34c22d83290dbe 0x4545d784dd174e 0x19d61b485970152))) (q (q (w 0x49c28f801d04dd 0x4541a98675110a 0x2ebc26e8ba700ae 0x9be01d83690b2e) (w 0x7e42d381a101b9 0x9bc25480cd0cb2 0x169c06e41a180ae 0x4f401e81c519da)) (q (w 0x15c44280cd03f2 0x12a432c81a10bf6 0xf4201ec3690b2e 0xf452e8ac9038e) (w 0x165c0d085fb175e 0x2c740d085c906d2 0x3b42cd403b8076 0xb9466b829b03aa))))) (q (q (q (q (w 0x634669851b057a 0x3c655853104e6 0x13ac0bc89ad11ee 0x165c5d384dd1776) (w 0x85c47b852d06d2 0x165c5d384dd0b72 0x31cc2d0403d86d2 0x26cc32c86f313b2)) (q (w 0xe84612413d8dd6 0x4f40d0c5730ade 0x26bc2098656827b 0x210c39f884f10da) (w 0x2fa09ec919027a 0x814066811500ba 0x9ec09e8a8b042e 0x634627821d19a6))) (q (q (w 0x3c655853104e6 0x26b447b8b9d000e 0x16e406e8001007a 0x142c27584cd09ba) (w 0x5e41878bbb174e 0xf601d83690b2e 0x20ec42d8cc71059 0x1d0202ec4e709c2)) (q (w 0x2bfa09ec73316be 0x5cc44c83810466 0x2fec3c941d580b6 0x9be2ef8b84842f) (w 0x48c39d88e70e81 0x246416785c904de 0x196436c86f30152 0x814254849b019a)))) (q (q (q (w 0x6940a6821a857b 0x5cc67681d503ea 0xaf406e41d580b6 0xda42cb88c103aa) (w 0x1b243ce403d807a 0x27420eac79b0f26 0x634669421b801e 0xaf6275827104e6)) (q (w 0x3f609780fd1151 0x24aa1a9c6590b4d 0x22f417b83570b12 0x24aa1e8c4ad190e) (w 0x105c2078c8706ae 0x221a28fc7530e9e 0x147c1e845b98832 0x358c2dc87550e9e))) (q (q (w 0x12e437280010152 0x1bcc4f2805d01fa 0x126c25b8ad10db2 0x37401e805f0986) (w 0x3f601d889b06d2 0xd6c5b0814d0429 0x23ea1e8c13b00de 0x2e1c00d8bdb07b2)) (q (w 0x8540a6817f0046 0xf4404f806f16c2 0xb521e8c057003a 0x12a432c83d983f2) (w 0xf41e881150a3f 0xd7c47b45b981fa 0x73c0e2829a86bf 0x35c2dc806b06be)))))))) (q (q (q (q (q (q (q (w 0x7401d83d1026a 0x26b407e803d00ae 0x30d2035c03d00ae 0x33b40e08cb505d6) (w 0x5cc0fa816712a2 0xf401d8057140a 0xcfc5d6403d80d6 0x3f610184a880d7)) (q (w 0x7065bc88830e0d 0x1d8c3d08d9914dd 0x21dc5a98be8838b 0x2bf400e8057061a) (w 0x9d45f041cf822a 0x21418184328407 0x5b40118b870036 0x2bf41018b9b02aa))) (q (q (w 0x15c00e81cf110a 0x5b604f81151232 0xc9a0e7c3d30671 0x2912012c303004a) (w 0x5b40974203814a 0x9d611c844082db 0xc0e3cc81190ef5 0x15c00e835b00dd)) (q (w 0x49c44281150673 0x311a1afc303017e 0xd7c3b843d1843a 0x257c1248b0e8867) (w 0x16e61c08c608493 0xe3462f88f10ee1 0x317c5e987708bf7 0x8144594657871a)))) (q (q (q (w 0x262c21d467583f2 0x1bae0a58a408dbf 0x2b9a383cae70001 0x234c28c47399b2e) (w 0x20b600a8c188ea7 0x5ec2d084bb0ac5 0x140c6568adf0a16 0x225460a876f0ece)) (q (w 0x5ee32a89a50ca6 0x55c0bc8d4d0ed5 0x1dcc20b876502f6 0x17243c1840b127a) (w 0x14020bdc64f12a6 0x140a32ac019144a 0x22540bd8655144a 0x1bc390417b8ca6))) (q (q (w 0x4540fc820f0cab 0x2c4a782d1059e 0x1543b448438022 0x2b7c10782050e42) (w 0x210e421894f059e 0x2e6459d86d71131 0x317a427c17315e6 0x7d40fb8d7b0426)) (q (w 0x317a43bc1730ef6 0x1ddc43b888380aa 0x213c4c585c90dae 0x1dda36bc8430ef6) (w 0x1c6c3b9484f9106 0x221416a85fb0ca6 0x12c238dc50d0eee 0x2b7c0ab887794aa))))) (q (q (q (q (w 0x213c3b5850d0e36 0x5dc0d8471b8dae 0x213c38d877d0363 0x6c660a81b08e37) (w 0x1dfc29f89a91909 0x1d92427cadf1206 0x113c10e87731612 0x1614205884f0afa)) (q (w 0x295447285a502ae 0x143425888950bc2 0x1e0c4c581b10efa 0x1b5c3b5871b0b92) (w 0x57c43b46d79086 0x210c4c58af30ed6 0x1c6e28686d701ba 0x221c2fdc5fb1a59))) (q (q (w 0x1c6e38d85c90eee 0x32b22ccc1790b31 0x9e2421c503031a 0x210c0b8826919de) (w 0x267412c857c84d3 0x23143a180b30112 0xb945b1850b0ee6 0x6447689e70a02)) (q (w 0x1dac3bd81570016 0x1df4416859904d2 0x45432a40898e36 0x1bf432c85a7071e) (w 0x2d408a85a68167 0x10643bb874302f6 0x2cc2d28a970816 0x142c0c487710ee6)))) (q (q (q (w 0x32b4006830f0622 0x9a404485090a06 0x1df460a882d0b32 0x22636b80dd0e36) (w 0x2ce192818f0a35 0x2b7416a8b251791 0x228a0bdc6590bfe 0x1dc20c7c50d0826)) (q (w 0xf142d8425980b2 0x2474333858f0942 0x126c381864f059e 0x126c36c85630a2a) (w 0x164418c8cea84d3 0x158425288a30b1e 0x1d9c3bc834f04d2 0x14fc28c86cf0ede))) (q (q (w 0x14fc24d86d91546 0x962192c089099a 0x2f1c3b4872114ea 0x158c643820f15be) (w 0x14343b787670ef2 0x1a2c2d6890484b3 0xf1c18b859104b2 0x1dbc3b3888711ca)) (q (w 0x126c37986d90c9e 0x28bc35e84f902ae 0x135c3be850d0962 0x22426683250efe) (w 0x317c02b877084b3 0x1e0c2e48777071a 0x195c3bb432584b2 0x142612c87830b92)))))) (q (q (q (q (q (w 0x16e22d6c5fb0eed 0x1bcc43e86bd05e2 0x133428685ad0b4a 0x1e0c2e487770112) (w 0x14243be832504b2 0x102c20987068113 0xc963468be684b3 0x64284cadf0199)) (q (w 0x14222d6c44f080e 0x16b622785ad002a 0x29d42d8cbc70199 0x2a9c3b787670ef2) (w 0x17243c1849b0c9e 0x19560bd876a8b73 0x195401e85b90ee1 0x1dcc20784a90eca))) (q (q (w 0x17ec3bb840b0b5a 0x17ec3bb85c90dbe 0x1df22dcc1270b5b 0x102c05088e516c6) (w 0x172424d86f3106a 0x16ca2dcc5b90112 0x29ca2fdc2cf0aba 0x1a2c333865586aa)) (q (w 0x145c2fd82b1123a 0x1dcc20b840f0b42 0x193c37987030b72 0x17243c188350936) (w 0x1e043b787670ef2 0x16b62d688850112 0x16e62e4844b0f05 0x16e42d688851151)))) (q (q (q (w 0x2262d680890f02 0xe022d6c09f14f1 0x74429a45b99606 0x241c328891083a3) (w 0x134a2fdc19b122e 0x51c30686510c4e 0x17ec0fe82010baa 0xd9a0fec19b1abe)) (q (w 0x134431e41d383a6 0x176438a86b90b1a 0x1eda100c3330662 0xd9e0a08145197e) (w 0x163642688e11035 0x17ee0a081450a4d 0x2092313c1971719 0x12946a0858f14ea))) (q (q (w 0x15845e387d30e7e 0x1ee40fc8205041e 0x33429f885b1026 0x2a455385190d9e) (w 0x195e43684a90cb2 0xe6e232839b097d 0x1f4a1e5c1230795 0x24408e468b8dca)) (q (w 0x1a2e054868a823b 0x10ba36bc0f1016d 0x1a6c06283bd00f2 0x1ee46c146fd8986) (w 0x1f54436470790b6 0x106458d471b8ffe 0xe8c04c83748833 0x1c86123896886eb))))) (q (q (q (q (w 0x22a239fc0a90199 0x158438347678826 0x2a41688561134e 0x126c32784b1112a) (w 0x141a383c5a90e7e 0x1cfa0bfc18902fe 0xadc21d473f83f2 0x324c51889ee8ed3)) (q (w 0x21a23b9c42901a6 0x1a2c66d87070cae 0x2a4383871b0e7e 0x195e0e48d148153) (w 0xef421d8281092d 0x1c1e3418ac08d17 0x7bc6808657052d 0x32c089465782ea))) (q (q (w 0x116419482848e37 0xa166dd84890732 0x64422c88d10535 0x14fc54285270652) (w 0x17246d5865c8e7f 0x2bac5c885188ef3 0x2a468f877d8b52 0xfec3ae850d0ef2)) (q (w 0xcfc5ce88eb05e2 0x10943ad8a430816 0x7a43ae433f8ea2 0x13345428d1e8ef3) (w 0x1d7c28c86cf13ce 0x1de447583290616 0x2a219fc33f0ea2 0x2bd23bfc40b0896)))) (q (q (q (w 0x16a43bf86b307f6 0x1de421284290eb6 0x2f145ef43fb9a3e 0xa2c26689e705e2) (w 0x146419886790d9e 0x2a23bfc7630072 0x29cc38183990a8a 0x11a415b8d1d0bd2)) (q (w 0x1dfc21c45458a7e 0x1d6c52185450e86 0x1d8c264833f084a 0xcfe1fd875f0b92) (w 0x10e664983b50ee5 0x285c264c9ed01b9 0x27fc05c8a370aaa 0x1d6c47783b50652))) (q (q (w 0x28322a2c74d0ebe 0x151405485e98b0e 0x10a421c874d054e 0x14fc262875b1486) (w 0xfec3af85c90ec6 0x1492214c33f0eaa 0xca457584cd1406 0x17a405488ef076a)) (q (w 0x1d542148089056e 0x13143b1853f067e 0xfec3af84250b92 0x874680433f8ef2) (w 0x11743e587d487f7 0x17243b182a70dea 0x10a63a6833f0152 0x127426a86bd0eb9))))))) (q (q (q (q (q (q (w 0x12ec5e383170d76 0x15742d085a50b22 0x15943ac874f0e8e 0x2a6446d443983f2) (w 0x18b410280dd0872 0x1bcc28c88d30852 0x12a432c86c50936 0x17243b181150e9a)) (q (w 0x2a645134429867e 0x45425b896f0852 0xcfc2e48763054e 0x1f543b144298e9a) (w 0x10a6214874d0b92 0x2b9a21cc33f16b1 0x10e43aa83230732 0x1bd221cc45d067e))) (q (q (w 0x2a43b1849d88ba 0x33da21cc4390977 0x130c227869b1192 0x11c17f83ff0732) (w 0x1d6c23f8a9f0eaa 0x1d521ffc45d067e 0x1d143a180bd16b2 0x10e425d83ff067e)) (q (w 0xadc1ff87428873 0x2b9a1ffc7630872 0x133c14544bb8776 0x51c53583a6898b) (w 0x81402781e502b6 0x13143af8d750e92 0x12dc34d862b0d96 0x136c3a884c30952)))) (q (q (q (w 0x2a40608b410eba 0x2a7c3aa831307fe 0xad4158874308fe 0x1d1c3b18439056e) (w 0xcfc3ad87590e9e 0x172422e84290e8a 0x4e43b48742874f 0x17243b184cb022a)) (q (w 0x33219fc33f074e 0x1c7c1d3c123041e 0x2a219fc745067e 0xb343ba43ff9896) (w 0x11844ba44298fe2 0x764143443988be 0xaa20ecc227181a 0x8940fe42a98336))) (q (q (w 0x18ac3678227043e 0x7f625485190552 0x1f6a154c9950151 0xcfa230c729008a) (w 0x15161f6833f8122 0x2a23a1c47d08ad 0x13342b585838b06 0xc7c52647498732)) (q (w 0x13c38d431f808e 0xcfe19f8d2e8e37 0x149425f85ab0c79 0x12fe19885190d9e) (w 0x3322d5c0b9184d 0x464044475d9726 0x146c0c680b68ee7 0x2adc54640b78166))))) (q (q (q (q (w 0x28d41a088f70732 0x2a2c2058773011e 0x221421580010606 0x2f1c167408f824e) (w 0x145445147798cce 0x164432787790eff 0x1e74506849b0b1e 0x102c545834d011e)) (q (w 0x1e343cb81270606 0x1dcc3d082b70f0a 0x23e04488850b92 0x4541898a4d0995) (w 0x1e0454c8aa88f03 0x45424d864f0e06 0xadc3c2878d0f2e 0x1dcc3d08303011e))) (q (q (w 0x23e04488850b92 0x46c3c0c53901b9 0xab424d878b0c9e 0x1e8415b808f0da2) (w 0x2fc04485c90ee6 0x13c613408f910a 0x20640ed87ee8237 0x1cea156c11b104e)) (q (w 0x18b43c546d18246 0x24c1ed47b98f42 0x72c0e480868f97 0x1c8c08f871e8397) (w 0x4b409187448e3f 0x36641e5412d8e3e 0x276a1e5c8270e82 0x1c7e0a08143027e)))) (q (q (q (w 0xe843e9c5870c79 0x32c15382888fff 0x119c2a386be9027 0x324199842e8d7f) (w 0xdd60628374904b 0x2aaa416c6bd0ff5 0x20d6559822703be 0x2a2427c97f0151)) (q (w 0x8d405443b5876a 0x8de11b80a8846b 0x2a22bec57d0151 0x15fc054457b8af6) (w 0x16062c080a88aff 0x137226bc4d70151 0x15e405444dd8aca 0x8f62b2823c8af3))) (q (q (w 0x2a21ddc5650775 0xec405445958b2a 0xece1d980a88763 0x2a21dcc5650771) (w 0x8e405445778aee 0x216e51680a88473 0x2a226dc56509b5 0x299c054486994e2)) (q (w 0x21de57580a890db 0x2a2441ca590151 0x27d4054489995ea 0x22ce51480a89137) (w 0x2a2460c5651645 0x1594287486f90de 0x23162b28b768a1f 0x2a2464cb970151)))))) (q (q (q (q (q (w 0x15945b548d19732 0x1ace35980a891c3 0x2a2473cad30151 0x267c05446c38d86) (w 0x23ce2b28b2891db 0x2a247acb270151 0xd9405448f797c6 0x23ee5ac80a886cb)) (q (w 0x333a47eccdf0151 0x2a9405449058aca 0x17de2fb80a89223 0x2a232dc65b0151) (w 0x2d34054493d9852 0x245648a80a8929f 0x2a2385c70b0151 0x3524054449f893e))) (q (q (w 0x25fe6a280a892a3 0x2a24cacd4f0151 0x110405446e18dc2 0x12ae25580a88883) (w 0x2a24c7c98f0151 0x159444546c18d82 0x266668d80a89117 0x22c24cecdb10151)) (q (w 0x159429048b18aca 0x267e57980a88a43 0x2a236ac5650da9 0x9340544047808e) (w 0x23be47780a8849b 0x2a21b1c3630151 0x2954054437b86f6 0x26a652d80a8934f)))) (q (q (q (w 0x2df2245c5650915 0x15942cd49ad8aca 0x26be2b28bf48b37 0x2a24d9cc4d0151) (w 0x159452849d1971e 0x154e2b2855293b3 0x2b922cbc5970151 0x70c05449db8aca)) (q (w 0x27be2b28b648387 0x2c2a3dfc5650f7d 0x2cec05449f58aca 0x25ee4bd80a893ff) (w 0x116a50bcb390151 0x1ab4054445b8aca 0x6be0d780a88d5b 0x2a2512c5651811))) (q (q (w 0xc140544a2997da 0x1762b2805c860b 0x16b2516c56514f1 0x109c05445ad8aca) (w 0x1ce639c80a8884f 0x2a2021c0430151 0x1554054427584ea 0x3062b280c08aab)) (q (w 0x12ea3bec77d0151 0xc7c05444bb8aca 0x23e04780a8863f 0x962054c1351341) (w 0xcc45a442598732 0x108621088508acb 0x4124d0c3b518d9 0x208c082c519099e))))) (q (q (q (q (w 0x34a42934a319042 0x290628c86cf13d2 0x29463f489e90fb5 0x58252ac50d1941) (w 0x89c24b41618726 0x296e113876094b3 0x1c4a533cb4f0afd 0xd642d9486590ca)) (q (w 0x112a1acc587177a 0xfaa537c9710816 0xf341dc4a719512 0x29de017896294e7) (w 0x10e42e680c9021e 0x29c404c8449062a 0x29e6261869b0bca 0x1e2254cc5c90c6d))) (q (q (w 0x132a551c76b0232 0xe431b8a8b0dae 0x4543f280690daf 0x3c0574aa59546) (w 0x2a92057caa5022a 0xedc3be4aa9801e 0x29b23beca990fd6 0xbe4286877d1846)) (q (w 0x2a2c19085070fce 0x102c3f2863714de 0x1b5c0384aab8002 0x1b5e55181150fca) (w 0x1f2432e83c91259 0xe2c21b80d30fae 0x1f9c17c850d0efa 0x1f8c0008aab0a0e)))) (q (q (q (w 0x2a643f587d90f4a 0x494205808501b6 0xd341908a6f0f12 0x1f9455186371516) (w 0x4c36b86370856 0x1f6c55480b50022 0x45455280af00ae 0x6141278bd6815f)) (q (w 0x12444de807101fe 0x2b431b8aa3022a 0x2a2c31b40ad815e 0x2b63f280ad01ff) (w 0x1f94056803901fd 0x3c426540ad9546 0x2f5c4e987d681ff 0x3c03781850f92))) (q (q (w 0x4543ec87a50fc6 0x11740768a990fd6 0xe417783130996 0x2a8c07f80b1006e) (w 0x132a076c1150fca 0x18dc076824f891a 0x2b40578aa3022a 0xb260e482c881db)) (q (w 0x3b408a800f00d1 0x2bc4fb82788923 0x454248825101da 0x2a72056c01d015a) (w 0x2be0148a9f0072 0x2c2056c0ad01e5 0x3b601c8a8b01fe 0x2b43a5811f0f11))))))))) (q (q (q (q (q (q (q (q (w 0x3ce10e857e815b 0x1faa07fc3990af5 0x12463eb80ad0faa 0x18de0458d9f07d9) (w 0x239236bc34111dd 0x126c379877d8b0e 0x17243f587e713ef 0x2a7659787d69533)) (q (w 0x1bd4000829f054e 0x1fac22e80c10b0e 0x1f9409c85c90996 0x231c3ef8a9914de) (w 0x132c09c87cc8183 0x30423f87db14de 0x1f7c14f8a9c8183 0x117423f86f50f92))) (q (q (w 0x10d431b81370612 0xc4c1808381007e 0x2b43ec87a50fc6 0x29bc44f80010f12) (w 0x17243f585871532 0x250c3a546378182 0x18dc54f84cb026e 0x17243f5849b0de6)) (q (w 0x1f94060889f0002 0x11fc23840c194de 0x25c42d484908c6f 0x1f361a08ce08e97) (w 0x1f6a4a1c4d71ae9 0x158a537c38f0582 0x1fa429f849b0db2 0xa346764a998fd6)))) (q (q (q (w 0x35d426684b1145e 0x3f454c87bd0356 0xa3610780ad0a1a 0x1f9c53780fd0f79) (w 0x2b41c787db051a 0x1b4a146c74b0b92 0x1540d88177099a 0x250c3f4853f0da7)) (q (w 0x1f9c14687290fd6 0x1d2c2e484b70d96 0xd4c3de4a6f8182 0x29be05684a914de) (w 0xd4e25480ad06a5 0x7cc14b823719a1 0x2a6414f81ab1aea 0x2b7a54cc0ad05a6))) (q (q (w 0x281454c81f9180a 0x193c1a987bd00aa 0x1724537850d0936 0x1ca409c80c10e96) (w 0x123c2e2428d851a 0x3534606878a86a7 0x46405e811a891f 0x1f7c4878788817b)) (q (w 0xc745fe47bd8fae 0x20d641a893a863b 0x291a0ecc2cd03b1 0x161447e42cd8e86) (w 0x1f9c35e88bd099a 0x1f94437837b05e2 0x1f94240848510ca 0x1abc44a86ab10fa))))) (q (q (q (q (w 0x1206056845d0252 0x102c52180cf0fc1 0x1f9447e8585015a 0x115c22e8a6d09b2) (w 0x21da067c8fb076a 0x1abe47383b50b92 0x22c3c480ad0bf1 0x115c05c886f0816)) (q (w 0x21da2fcc3b50812 0x3ba432c89b076a 0x1ad451c85ff0116 0x1f844328129090a) (w 0x1e2447d840b0d5e 0x11743f283b5015a 0x141424080ce8253 0x23ec51b80170816))) (q (q (w 0x1f843f2897f12a2 0xed444d887708fa 0x33c05c8128819f 0xc343578c32819f) (w 0x33e06785f911f6 0x1f6c26c899d1201 0x1f942048a450622 0x1e22067c0cf076a)) (q (w 0x33c04580ad077a 0x33e1da84570172 0x2402079c58501e5 0x1f6c3f280cf1466) (w 0x1f942aa8a828253 0x33e47d8129019e 0x4a61c6874b0fc1 0x12061ca8bd30e51)))) (q (q (q (w 0xe761ce83c90c79 0xc6e18d82f709ed 0x8f2242c3a10b7d 0x92e14c80f90496) (w 0x130a2a6c54d1035 0x12e44dc45f99382 0x12c444a88e48d5f 0x41629f81048d6b)) (q (w 0x18f43a5c5c91995 0x2182432c4cf0742 0xa7c15382a506a6 0xb9e27684ef05ce) (w 0x1ffa1a9cb0d01b9 0x172442c8977099e 0x5440a68153161a 0x13a4277891109da))) (q (q (w 0x13ec01e881e90c3 0x25cc27484ef1222 0x54c0a681511a7e 0x1243d185349137) (w 0x68a3d1c4ed09d2 0x13c1cb48e78376 0x1e8c473820703c6 0x199c330861f0cfa)) (q (w 0x137c42c8c8506ae 0x219413e84b9101a 0x81444d840f082e 0x26944a4886101ba) (w 0x13bc27489110a32 0x25cc69f8c43107a 0x81e0a6815302a2 0xca429b886510b1)))))) (q (q (q (q (q (w 0x1fc44c0819112c6 0xb9c69f84ed096e 0x5444b987f90196 0x16021abc14d02a6) (w 0x19041ab821d076e 0x81c3fc82e70196 0x20f417684ef09d2 0x54c0a681511886)) (q (w 0x190410e857c840f 0xd5e06584ef09d2 0x25dc1cbc5e910b1 0x1fc40c885c90a6a) (w 0x1fe417380cb06ae 0x310c41e84ed09d2 0xd5e0a9814d02a2 0x10ac00c827b04e1))) (q (q (w 0x5340a984030812 0x81c17683bb014a 0x13a427783571222 0x13c59a81e4840f) (w 0x258a1abc4eb09d2 0xd2442783a112fa 0x64401f837f0652 0x55c178877503ca)) (q (w 0x2e94281850112e6 0x26044a48357103e 0x12c425b851912ba 0x81c49780dd040a) (w 0x13ac17584e91886 0x5440a9814d09da 0xfac4644207907a 0x2746a6863b15a2)))) (q (q (q (w 0x54c205842b12e6 0x544277814d09d2 0x100a1a4c83d05da 0x8741a4857d0776) (w 0x994130808b096a 0x13bc27484a915ba 0xd2610387e505da 0x25cc1abc9550951)) (q (w 0x53410387e50692 0x16821a4c15102a6 0x141469f84f30e96 0x54c1d083f905e2) (w 0x13ac0a8814d09d2 0x23244ae889502ae 0x20f417684ef09d2 0x54c0a88973013a))) (q (q (w 0x81c3f284b1029a 0x1a3c21144b58692 0x21646bc82ab0632 0x8ec24b8b0d0122) (w 0x25ec590821d0732 0x239406e8ccb078e 0x140c69f888702be 0x53427481530b92)) (q (w 0x1ecc27684eb02a2 0xf840ab84b9101a 0x12dc4c084b1112a 0xd24103883d0fca) (w 0x10ea103c799096a 0xe5a11dc7f905ce 0x1c5c10280dd161a 0x8ec357897709da))))) (q (q (q (q (w 0x13a410384ef11fa 0xc660a8814d02a6 0xa641cc821d1389 0x1dec23f80d31926) (w 0x241418c829f056e 0x53411d86af12ee 0x13bc47e815102a6 0x125a18cc4e9040e)) (q (w 0x34c621809d165a 0x10ec14f82b70ef6 0x81c11d86af12ee 0x54c0a8831912e6) (w 0xbb41dc4349829a 0x108e23f8c92872f 0x207c287811b06a5 0x115c62180b9007a))) (q (q (w 0x54427682ed05d6 0x24441cb814d02a6 0x111a25ac4e909de 0x5343578977040a) (w 0x108c3bd815302a2 0x13a42778911072e 0x81c18c83490fca 0x2c345808858888f)) (q (w 0x12d422e844701ba 0xe5c211877b056e 0x13a448886af12ee 0xc6410384ed09de) (w 0x1f940a6815302a2 0xd1a11dc23b0692 0xbac22e845902d6 0xb9c46d86410172)))) (q (q (q (w 0x24444bd87f9043a 0x216429f84ef09d2 0x5440a686af12ee 0x14d215bc20702a6) (w 0xadc3fc821d1562 0x1ad4665891112f6 0x13bc27486af12ee 0x5340a9815109da)) (q (w 0x8745848798856f 0x1f9425885e112f6 0xb9c48286b485cf 0x5444b986af056e) (w 0x1e6215bc14d02a6 0x1f9428181571a9a 0x25cc15b8855125e 0x54c0a684eb09d2))) (q (q (w 0xade25885e102a2 0xc0c173c47f0995 0x112c205823b022a 0x25dc27484ef11fa) (w 0x5440a682070d5e 0x99215bc2b702a6 0x34fc0af87ad020e 0x12c42f08c430d9a)) (q (w 0x374102823b0fca 0x5440a9814d056e 0x874215878685d7 0x13a448889eb0772) (w 0xc661cc82ed09de 0xc641a3c62d0ff1 0x25dc11d811f0eb6 0xadc06e82050d5e))))))) (q (q (q (q (q (q (w 0x1ba41758153029a 0x115c24d864f0962 0xbae3cc8151040e 0x1abc4bb80d3068d) (w 0x8140a98151029a 0x37411d82070606 0xbac24d864f056e 0x8ee181823a856f)) (q (w 0x81c11d847f056d 0x28b211dcafd040f 0x58406642b7814a 0x22a421d841b0542) (w 0x212440687b309be 0xbae3fc823b040e 0x207a181c0a50a41 0x11241c6840b113e))) (q (q (w 0xc6611d82071092 0x2b841a3c29f0875 0x172c11d831908ba 0x4ac3b3423b840e) (w 0x13bc2e282c30ef6 0xbac103884909da 0x54c0a8823b12e6 0x36243f2412b829a)) (q (w 0x324c1dc891112f6 0x1dec2548add1886 0x25dc231846f107a 0x13bc274845d0256) (w 0xbac103884905da 0x54c0a8823b12e6 0x36dc224412b829a 0x54411d82071092)))) (q (q (q (w 0x2bf4095814d02a6 0x1f0c19f412b840e 0x5461fc8000829b 0x5420a9c44d18ad) (w 0xe6404582f107fa 0x11e1dd804682a3 0x16842d28587106d 0xba42438046840f)) (q (w 0xba41a088c48477 0xbb609582ee85d7 0x25aa177c12b116d 0x4ac52143198256) (w 0xe5e0958a8a8693 0x5521fec12b1131 0x4ac24141558256 0x113609586b2888f))) (q (q (w 0x282a231c12b166d 0x4ac5f5446f8256 0x12d609588f68907 0x338a26fc12b19a5) (w 0x4ac4bf44e98256 0x13b6095899c89d7 0x3352277c12b1765 0x4ac31944f38256)) (q (w 0xd8e09583628a03 0x29321bdc12b06f5 0x4ac66445038256 0x143e0958a9e8a0b) (w 0x292229bc12b1249 0x4ac1ad45818256 0x187e0958d7a86b7 0xc7a19cc12b0671))))) (q (q (q (q (w 0x4ac057431f8256 0x3b609580ec815f 0x992095c12b1465 0x16142bd4095812a) (w 0x1f457783ac8c67 0xbe445d85f9077e 0x1f621a83bd0056 0xeb614f8d890531)) (q (w 0x66c3f68aaf1aa1 0x43c05c852b0322 0x22d436585e50c9e 0xb7c16d86230c52) (w 0xa6c14f8832877f 0x18a62aa89828c47 0x245c3f685ab0c45 0xefe1df81e30322))) (q (q (w 0x16ae402809d0be5 0xb6c06e819b151d 0x188e3f685f385be 0x19f616e82df1411) (w 0x10c2347cc1d15b5 0x1a3a218c2dd05b6 0x200c347c2db05b2 0xb7416f87d28d5f)) (q (w 0x1b361da87388d67 0x20223a5c4131519 0x1e34092875b8b92 0xb7c16c89f28ef7) (w 0x1e664e482608f0f 0x1dee40a877b0dc9 0xb6c28c86cf150a 0x1acc3bd47a385be)))) (q (q (q (w 0xa7c4e5477b8f82 0x18ac56e8539120e 0x57c35e86c70cb2 0x1b1e10282df05b2) (w 0x17542858245112d 0x202c0ab81591366 0x1b7431c47a98f52 0x14f426b82050f32)) (q (w 0x1f04363880f109e 0x68c29e86190f52 0xc0c881b7109e 0x1b1c407820504fa) (w 0xe14f87c11022 0x15f42c28b050b41 0x225426b8261043a 0x13043ad46198bc2))) (q (q (w 0x142c63585a5102a 0x1b6430c81571366 0x130631288b5112a 0x2d413180a70e9d) (w 0x26642be8151043a 0x16842d285850816 0x135c44a85e112ba 0x1bc39640a7822a)) (q (w 0x32b4059818900c2 0x78c0ab803f1366 0x81400184c103c2 0x1f04363880f09ae) (w 0x29a001c1151022 0x26cc421850b0166 0x194c30c815707fe 0x135c1028003059e)))))) (q (q (q (q (q (w 0x20443e086c7101e 0x1e8c3bd87c10dca 0xe3440440038f82 0xb7416c874a80c3) (w 0x546347878c814f 0x62640787530f0d 0x19f20f0c1510f81 0xe343ad44c19326)) (q (w 0x62426b8bbe8c33 0x1dec54488110b56 0x784401878d0c46 0x10c2001c7c10006) (w 0x28bc35e4189915e 0x203c16f82d90962 0x188e2e4881483c3 0x265462e8b6702a9))) (q (q (w 0x189626b89430356 0x20241c68a2b1005 0x6ac51546398b92 0x2a3c0c88a2a8cfb) (w 0xb7c16d867d1022 0x1fb233ec00303c2 0x188a33ec67d0982 0x202416f8811150a)) (q (w 0x200c28c86cf071a 0xa5a311c2db0cfa 0x188c0d58a0710ba 0x1ba43f68573043a) (w 0xddc25884c1007e 0xb6c16c867d1006 0x19ec00182dd05be 0x10c43c644c18986)))) (q (q (q (w 0x23b42d5878c8863 0x1a6c5688431100e 0x18943f684d70986 0x97400181e10982) (w 0x2a1431c88148863 0x2a3c28c81910d9e 0xb6c0f084311022 0x2d52001c00305be)) (q (w 0xa9c3204431876a 0x2d741768595102a 0x1fb410e80b902f2 0x28d4434858308ae) (w 0xc3ec84d71332 0x285c1f782ec8983 0x135c0bc83ff16ba 0xecc2cac0030fb2))) (q (q (w 0x11e42ca44c18982 0x13c1df44c18982 0x1be4069878d011e 0x17cc3f685970472) (w 0x1f0400187d9040a 0x2a121dfc4c11022 0x1a4426b88111406 0xb6c1df85c9102a)) (q (w 0x78400187d905be 0xefc0538808877f 0xefc03040a7900a 0x184101880280c3) (w 0xc3ec80a7076a 0x260445681c280c3 0xb642fc84b70116 0xc3ec82dd05b6))))) (q (q (q (q (w 0x2042053c061100e 0x1af4542880f09ae 0x10bc34c88d30d9e 0xb640e186c10172) (w 0x8e416e82df05b6 0x201c40a80030fb2 0x29c40280a500c2 0x29e30c80030fb2)) (q (w 0x29c00185970fb1 0x70e26b8690814f 0x1fb40c4c1890f19 0x1860308807014e) (w 0x18416e82df10e1 0x29440240a7843a 0xb7616e82d90bf2 0xb7e04580030fb2))) (q (q (w 0x2e41dfcbb709dd 0x19c446f810f0ede 0x1e340928c410bca 0x201c1a181e11012) (w 0x1e3435787ed0312 0x1f64475803a8313 0x54440183430006 0x18201dc18903c2)) (q (w 0x13c66241518a42 0x201c3c682db05b2 0xf43ec42d98076 0xb6440181510006) (w 0xee16f81890076 0x7840018ba70fb1 0x1abc030803b09ba 0x13fc086403b8f1a)))) (q (q (q (w 0x43632c85ff05aa 0xec3e080a712d1 0xee00187d903c2 0x1f6401d808b05b9) (w 0x1acc40a40038006 0xe00180610b92 0x2fdc17283b707f9 0xffc26b89e7089a)) (q (w 0x64656403b8b92 0x18626b85590292 0x135c01d835d109e 0x1bc41fe40a78b92) (w 0x19220a8c5c90076 0x135c0a882e9061e 0xba447a403b8076 0x29c01d852f0b92))) (q (q (w 0x52c2ce403b82a2 0x12c064810e814f 0x2a440e4821482a3 0x1c3cf80708313) (w 0xa7c0c481491ac2 0x62609c803903ae 0x62404389fd1521 0xe417481d70272)) (q (w 0xf5c24a85c4810f 0x19c096843a8273 0x55413b81850316 0xaec15f89ff11a2) (w 0x17dc14f80e301d6 0x1d444da881680cf 0x13dc200857281c7 0xfc0fc889081d7)))))))) (q (q (q (q (q (q (q (w 0x5d40d5890303de 0xebc32384568313 0x7862e487f48317 0x55216ccafb1a49) (w 0x6ac0f98a11155a 0xb761a1885a85b7 0x58216fc37307ed 0xa8420d81618006)) (q (w 0xc2c352800085d3 0x47c3d0430b85e2 0xc44182844c861f 0x279c2bc8408860b) (w 0x25521d7cb630622 0x10d425480cd03ba 0x31456743d7813a 0xef42fc84110056))) (q (q (w 0xc1d08a71086a 0x13dc18b859e8803 0x16142be44118a22 0xac6a3444d843a) (w 0x1c5466283f3085e 0xc1d08417081e 0x13061a682ec892b 0x4fc0a284fd0f69)) (q (w 0x544155843889df 0x130c22485e50712 0xc34944fd8006 0x98c4b080ee89ff) (w 0xafc0d489ac8a23 0x3b605780ec8a43 0x1b2297c15f0129 0x2be1ad806f015e)))) (q (q (q (w 0x122acc0030d51 0xc2ec40058006 0x167600185da8b2b 0x198223ac00308e9) (w 0xc170459f8006 0x16ae001866485c3 0x199a2ecc00312e9 0xc30545db8006)) (q (w 0x173600185cc8be7 0x24b22e8c0030ba1 0xc4a045f78006 0x18660018a6a8c17) (w 0x300a0cfc003033d 0xc68746238006 0x11b6001846c8c4b 0xaaa31cc0030ca1))) (q (q (w 0xc52942ab8006 0xdb6001836c8c8f 0x34230bc0030c2d 0xc31840d18006) (w 0x194600189228c63 0x232330c0030f91 0xc562408d8006 0x199e001892a8ccb)) (q (w 0x29d2206c0030819 0xc2f646718006 0x19f60018b1e8bdb 0x9a2347c00317b1) (w 0xc10042698006 0x8b6001822c8403 0x10e20fec00303f9 0xc3bc44398006))))) (q (q (q (q (w 0xd6600183588d27 0x1f234cc00314f1 0x19c4d440038006 0x1f610e849680cf) (w 0x1aa622b812b11f5 0x125a357c9bb01b9 0x10ea079c4a101e6 0x11c62b46b39126)) (q (w 0x72e0a781ca808f 0x78a0a7c14f0a41 0xb4e16985218506 0x179432c862b021e) (w 0x17e2360c4c30952 0x2de43fe46c78732 0xed422b46dd90d6 0x1cb600e8b528de3))) (q (q (w 0xfa43a5c50f0995 0x45418787630856 0x21423a7c2e30f42 0x1d3e3d0874f024a) (w 0x1d4e042830705d9 0x1f0c3a9800d0161 0x4541f4812510a2 0xc3c3b182ef0f42)) (q (w 0x48c3a0430f8e9e 0x45412783e88e9f 0x1e82127c3970f42 0xfc4191474f8e9e) (w 0x46cc841d0986 0x25dc2748403039a 0x209c023896704f2 0xfc1ad81850c3e)))) (q (q (q (w 0x1174074806900e2 0x94405a80ed108a 0xfa417384cb0162 0x454176874f0052) (w 0x11e12783970f42 0x1e84023811f0ec5 0x14940dd819e808f 0x1052074c331197e)) (q (w 0x98a076c31506aa 0x31aa0ddc5a30ad2 0x126c05586d90de6 0xd6e1d3872a849f) (w 0xb446c0875d054e 0x130c2f2849b0c9e 0x1cac4098722882b 0x24fc52b838f0e82))) (q (q (w 0x64c25944e9896e 0x64e41387a10ec6 0x73428d82e30689 0x136c2838ad5057a) (w 0x2f540d589ff03de 0x16c007801302e6 0x10542748688857b 0xaf413985c9043a)) (q (w 0x154007803f02e6 0x34d41ed42bd80b6 0x1d8a171c7ef0e56 0x171c41387410f96) (w 0x9ec628819105c6 0x147c0f7427b8002 0x9ec3ae42e3834e 0x5cc17181550e1a)))))) (q (q (q (q (q (w 0xe5c265427b843a 0x7bc0e6834105c7 0x1c3423f8155034e 0x9ec08a812d017e) (w 0x32ac13985c9046a 0x15400781730aaa 0x5cc47982bd00b6 0x6243ae41a7801e)) (q (w 0x35d414d84db0172 0x14dc2e481c9017e 0x1bac4ff8c5102aa 0x6ac0f78055057a) (w 0x6266558173034e 0x7d4138818502a9 0x9c40b98c5b18ce 0x69e0b981891206))) (q (q (w 0x5cc0c4851f03e9 0x1d343168762839b 0x1ee424d864f023e 0x7e40e6849b0c9e) (w 0x240c0d3809f03ea 0x6262e481730312 0x20ca0d3c13b0671 0x7360c480dd011e)) (q (w 0x22f45d1858501fd 0x9ee19a8abc81ff 0xa1e14380310511 0x2452144c5cd0ba9) (w 0x4943c542bd89ae 0xf6e09287a0868b 0x253220ac21d0955 0x14fc4f444ab88ba)))) (q (q (q (w 0xbe45d484c28967 0x14de048851089d3 0x17b22d1c7211401 0x89c29b45c7805a) (w 0x285449482d08a6f 0x1c8e01785ec8e43 0x3343e386b3021d 0x8b2359c4c30bca)) (q (w 0x130c2f281511156 0x13f420d85d8845b 0x130c2f281510556 0x28400e825089fb) (w 0x1d4e04282ec8e9f 0x91e12982470afd 0x2002129c2c101b9 0x11a404442c18896))) (q (q (w 0x18e40a344698dea 0xf7445c84028eb7 0x10b40508c5887bb 0x1b5e22386d68edf) (w 0x21343fa8db30951 0x101c3df84088ef3 0x141c28588a28ef7 0x4b404384c88f0f)) (q (w 0x23ec215834909da 0x23c6498a370aaa 0x1cb417744ed876a 0x23bc276812f1232) (w 0x13b62aa88fb022a 0x1414223842d025d 0x10b604788fb09da 0x4bc4428557088d))))) (q (q (q (q (w 0xc1c05087c289db 0x13b423f8503024e 0x15404380dc89db 0xd2401c808780d2) (w 0x132c2158127025a 0x3da281c11509da 0xb0207bc03904aa 0x2447980ad1566)) (q (w 0x64407b80b901a6 0x72c10a815503ee 0x7c00580071522 0x49c09680390a06) (w 0x102c21584250692 0x10b408a85c90996 0x136c5b9400989da 0x23cc2838453130a))) (q (q (w 0x4c008803f1662 0x12a431580a101ba 0x7e402a80d3085a 0xbbc01c807100d2) (w 0x4bc00e8115110a 0x1c419080091232 0x45444282ef0072 0x2448c812f003a)) (q (w 0x183c2f4830e84ab 0x28444287cd0586 0x1de2187c29f025e 0xc3c1648a63071a) (w 0x95405480fb0106 0x15c0fc80dd0bc6 0x1a4038803f00aa 0x10b408a82ef0072)))) (q (q (q (w 0x246400e888509da 0x552054c009025e 0x1c407d81850392 0x55418389cc81f7) (w 0xde01c803705da 0xdc12ac44f00d1 0x1d3c05880b5010a 0x2464050801d0152)) (q (w 0x454004812f110a 0x45400e82548013 0x132c2ab850e8153 0x2a608a80a91232) (w 0x132c287802104a9 0x454054812f025a 0x227c25d831e8153 0x143c1838021064e))) (q (q (w 0x4bc09684cb091a 0x1dba010c009022a 0x3c6265850f01e2 0x2d40588085006d) (w 0x3c448c801d0e9e 0x45405480210142 0x28400e83dc8043 0x4540108127017e)) (q (w 0xde6de884a8043 0x3740fc803f0f5a 0x3ea042c91900aa 0x2b44ff827101b2) (w 0x2841908507010a 0x2445880130022 0x15c598823b13fa 0x74034805500e2))))))) (q (q (q (q (q (w 0x22141778039022a 0x15e010842b1232 0x21a034c3450fe9 0xd2409680390a0a) (w 0x49c08a812f0042 0xd2c0e9407180ae 0x55407b80d91206 0x1c54881cb042a)) (q (w 0x23c4038801f0016 0x10941a485050072 0x4bc093812d0b92 0x454004802100ae) (w 0x7dc0c2861e8013 0xf6c428400b83ea 0x8651f82ec803f 0x15e68681230e79))) (q (q (w 0x372038c20d0ba9 0x17742ed408580b2 0x20c15d80f4810f 0x28629e86488107) (w 0x1dd4169802b0c45 0x12a4315849b0c9e 0x101c60784088153 0x36601e816a8163)) (q (w 0x2408a81cf076d 0x3d625c860e81e3 0xbf207bc38509f9 0x2ba207dc5d90cbe) (w 0x15842d041858172 0x74e2c581608397 0x1edc20d82d50396 0x126c379864f10ae)))) (q (q (q (w 0xc40198a8e83eb 0x6960d280dc8063 0x37210aca1101b9 0x8743a441f383e6) (w 0x8ee0af891f04ce 0x1dda12ac1b101b9 0x152c06e42c98912 0x10d456882de85a7)) (q (w 0xb6c06e42df8986 0x1674652831a85b7 0x6ec1fa42fd98f2 0x6ee44a85e112ba) (w 0xc1e620869912b5 0x112440e87ab01d9 0xef421a802b05be 0xfdc2618ad107ea))) (q (q (w 0x130c45d8ad11036 0x121432f843881db 0x112456884ad062a 0x19fc2ec42df8986) (w 0xd5423583890aea 0xc3e258844912ba 0x20e218dc5950c29 0x2c64087431f914a)) (q (w 0x1a6c2f287dd12c6 0x1b546d343278986 0x103404c859c868b 0xb7e16f84010fba) (w 0x130c16f869b1af1 0x262443187fb0196 0xd263cd87b5107e 0x1e843ce83a1097d))))) (q (q (w 0xf6e3c889970f26 0x21143f58bdd1001 0x40425584ca880f 0x45425685f90816) (w 0x10261d084c315a2 0x300416f8a77121d 0x130c34d87e10fae 0xe8425b89e51b7e)) (w 0x19cc200831e85bf 0x1746df82df013a 0x130c25b85e513ca 0x16fc0010742))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1753174),(1,2312449737668424247267662166745110),(2,220454363217930),(4,1761313),(5,833264898855452814),(15,138553498501153),(16,968390482211733654),(17,824251651280019604),(18,1044953874698936473),(24,58830448975883),(27,126458870415393),(29,1058472921126355058),(30,117661637238967),(33,995374690136760351),(35,9298172435226025754657),(43,8634116637182481219617),(46,1666451723256750181),(48,76171071450885496050868338),(50,842269347316768798),(51,842273747042017394),(52,123157785034785),(53,8670987641972487307438),(56,14315123789751940120610),(57,86448526675461624815624211),(62,12012937238),(64,10183021592041931055122),(65,56523960509000859153277068),(66,113809185431598),(67,247613398103517349159771635746),(68,1277980),(70,8782530964222715566986650928168974),(71,10469916705),(74,1396163716931960857),(80,8670987648019868516461),(83,138554908508329),(84,140212951718164885283699897911573632737298),(85,491568),(86,12214255649),(87,68009715026031669142495374),(88,968387732626915470),(89,1908873),(91,8597155625830064529556),(94,409870999954382877),(95,10470162465),(96,1013409982253522998),(102,393248),(103,986406528108871734),(104,27202970916779489044348938),(108,1053959974441902255),(110,1425454),(113,86446092236734625036361754),(114,571983612963129055019895357466),(116,7342497225312352008643822783447050),(117,61484056442545548688442607980019204146),(118,554659401079986160339584802838),(119,1288047087694594070),(120,8043730759781446647841),(121,945818599816618006),(122,128649974784033),(123,16617317566371968714784173382246326295),(125,30831298127333040618799175),(126,3154378769),(127,931034281038624805823571484751),(130,563013182521401386),(132,252569993078376515249381892130),(134,15975668589028874379286),(135,1288047087694594062),(136,1540279456911474758),(137,1288046537603203086),(139,10551785325185745502233),(141,355810211233259546),(142,86441110935733452277014553),(144,436899197472727065),(147,10470228001),(148,102266795843638),(149,1013431426891849943),(150,10201727009),(151,15033630753),(156,9335115470120399896733),(158,916151799441246122774821748752),(163,14905419600110310195234),(166,68010010345069779467100183),(167,8670811987840976789619),(168,10551947481160811274251),(169,121510397894859),(170,12081004712),(176,3689785710088743690274),(177,1324114368627277863),(178,1324114369164148775),(179,824254950418817166),(181,1053956124741918895),(182,123159195344929),(189,1950106471098482719),(191,127006882013353),(193,128104850071694),(194,66192267688615845080293398),(196,129207717257391),(197,120410953392282),(199,6913007703),(201,9298086838244058259503),(207,2140029502325308669962),(208,111834936455214295537082418),(209,10994736881380184383498),(210,102815948431406),(211,123708950913169),(214,1558296054712582170),(215,70729097265501268822294642),(216,15503999151),(221,15532676472404940611606),(223,2211005499581924213504224828604426),(224,4612095878431219376150),(225,1058472918307430514),(226,708177872841491408119566884896),(227,130307833036971),(229,25233883185),(230,8670983125175431479356),(231,7859263322892843270280),(232,1135036313881780394),(233,35365323425278151245570082),(234,916146359718112981084990226462),(236,777520040665255825968759955489),(237,4612095878432226017311),(240,139100703948858),(244,1777767),(246,96218677321873),(248,792729752825872427),(249,1058448728111824942),(250,8633594198733844324384),(254,309517352276634317414853787679),(256,170160293181962034983775773326484263157778),(257,118211594543287),(259,13873086573695344730216),(261,175924612169745),(266,842268248410013742),(267,119856431841313),(268,463909248217505814),(269,1695895),(278,15121570896125348696441392511888572434),(279,282280554095039643588122443794),(280,11289920815357093109778),(282,100617462112370),(283,102816485367922),(284,102816619585650),(285,7261870192064704909931283600498710),(286,100067639189619),(287,197370726645808),(291,115461137539186),(292,76170997447705630625464474),(293,544750443698991235197847158899),(294,8634067138824910782578),(295,8389460016),(296,7969808679346279465096),(297,15503843374),(298,15503999022),(299,138554908508349),(300,6510288979),(301,53199119357155449502834830),(308,37782916810078830373175330),(311,1693492013792387102),(314,8338910223695779127410),(317,13355924648407215857675),(322,503678055741790088286143465109240276279323),(323,1414163272303001611),(324,30225064149929771279728650),(325,13356005718149586182223),(326,123707273224246),(327,32438948806682),(329,851283145722814619),(340,1017933926738837618),(341,14351814606019314769930),(342,623987673857896909578877263898),(347,968376186748395635),(348,2515266397298923014271456770277404),(350,8671010161618616500338),(352,1135009368396988474),(354,76472675473257231524511897),(355,76472675437228434505547921),(356,9335061429124296605724),(357,247723820579020825),(358,1139531116342100001),(361,175933269327904),(363,1441220603456782365),(364,69520835506110756309753871),(365,1058448727105191982),(366,8670956121173276180594),(367,304929226564942226107159912208006857883679),(368,1805998431794724936),(369,1013430876128936089),(371,1013430327178428573),(372,30226724559569934921113634),(373,8670960626972396986483),(374,14228750536),(375,119311441690777),(377,37783175096029308653264927),(381,1468220762757857351),(382,32702370422052108453716446717818917153159797424138),(385,981902930159788147),(386,129208120172658),(387,2332724721747608004249684594130975),(388,1013430875927609497),(389,8523328116583991533599),(391,20771499876451454433562322909824335904),(396,139103053766856),(397,162180246945802),(398,127008157278374),(399,8265123232001669980187),(400,15638143153),(401,50583642456090),(402,15938383244286520385567),(403,156547503022194906266844687028741944328210),(412,1013423726350508177),(413,12175328513094859710474),(415,1013393482733314071),(418,8523413677836462317683),(419,1548320),(420,318542515164903060184123831016801771831328),(423,199018786078797),(425,1062978719843835950),(427,47832447107103),(428,63140865385740396145041890028911296540),(429,102264245534751),(430,129207784546474),(431,13892812833),(432,1053962164874338334),(433,6936818041063652671602),(434,1135031362992357490),(435,1630431714076123171),(438,1751932692922097691),(439,104576695519583047935803407),(440,68726658187306),(442,856757880895007686586643243027),(443,1504245711217672206),(445,69823546729544850863652978),(446,113812741644303),(459,123709622419609),(461,4612167953621134778447),(462,517967839459205205),(466,284756435391235138336973930506),(467,253969),(468,6510051359),(469,12470512451469814947858),(470,93698650796019503876988959),(471,1040449723436286066),(472,118211795902578),(473,120410819158130),(474,120410953375858),(476,117661972979827),(477,119860996235379),(478,17594266632214),(479,8523382164185217736858),(485,76170370343981562855391263),(487,12765664863547799822362),(488,100617059246131),(490,708169410360348741612343779360),(491,391843407305375775),(492,21476286496),(493,623992510004023364042332168222),(494,65289927079803383096459400),(497,127008023134231),(499,856730678146176996345218302044),(500,1134992876326101023),(501,12618090910408166268950),(502,117659959230487),(503,8670987648569557074094),(504,1062178850905948235338357096462),(505,1558296054712647754),(506,1540279456911474710),(507,1540279456911376406),(508,1540278906820018198),(509,1040432681274695731),(510,9298217486069867888754),(511,1058472919313989746),(515,5801393134317497750423480742182943),(516,68006320514335243818508319),(520,13873563895874768879689),(522,1032479775902142136430881038362),(524,1540278906014588953),(526,9298212975317508284491),(528,1135030261601239129),(529,1013430326775996573),(531,968391028141899890),(532,2176927492972508094490),(535,1558295504352788506),(536,1040451924875731058),(537,85767141728284),(538,17594266599438),(541,491552),(543,927825092632322126),(544,1017933376915914866),(546,216190376380383246),(547,121510733349021),(548,53332488683552),(549,8389550168),(550,124252666609715),(557,986405979695562867),(560,7600878292668978028559),(561,139103053611165),(564,702630269064798268),(566,14942425704640249831496),(567,1139531116342493384),(568,120960977158219),(570,307039356319764441765379637276),(576,1040445325590667318),(577,1139531116342476954),(578,6937391256114866212516770131591240),(581,8634062632476034154611),(583,11437819058458370433062),(584,138550948839478),(585,104576326557677776622018591),(586,57491443542417545648572998807860822034),(587,3691397142),(588,47832447205401),(589,413),(590,121504424419388),(591,986407080079573106),(592,950360),(594,950376),(595,10551893412126692425745),(596,432),(599,128654740144299),(600,420),(601,563008783400951850),(602,1058472920589369458),(603,416),(608,14228717645),(609,428),(610,109412398879115155631464527),(611,127005405601937),(612,1053944578527313966),(616,194620672491619),(617,194621209362531),(618,194621209395299),(619,129208120270962),(620,15705358563),(621,15436898419),(622,15705333875),(623,842273747646120104),(628,463918595677175822),(629,986406526230118514),(631,1612415116274950179),(633,76472638732920062094139546),(637,4243215057748501389391),(639,2028456387322359838346022978994186),(640,8302021240799134081227),(644,11141234720),(647,123709890822301),(648,2029367045683685834774),(649,1612345298024587305),(652,424),(653,15638003880),(655,1450016),(656,91276150149420264703877134),(657,32342566095827116572925966),(663,11437445244293988343833),(667,34758794277436860271902745),(668,21475328047),(669,2515308503280075520234416035397666),(674,8301854571868054609943),(678,8265105228602035347534),(680,1134986279256711183),(681,8744810645413869043827),(682,120410952818802),(683,14430052505),(684,1824012830639841356),(685,792729752825061391),(690,7343088965789655503642497999257626),(691,127008761110694),(696,557129238669591904271804588063),(699,134704335839346),(700,124808731189362),(701,134155586912370),(702,134155586650226),(703,134154512908402),(704,103916399558813),(705,124258908258418),(710,70730425516595134570651674),(713,13724936101522781667380),(714,222653386473482),(715,102816619053134),(716,127008761110678),(717,76473265944736565080514675),(718,224852409729034),(719,1787984033285242952),(721,1040432131384664214),(723,21475221536),(725,1824012830304206920),(726,837770147750158451),(727,224307486441571),(728,1842027226665861152),(732,127007485706326),(734,113259898847265),(735,846849518089030855946956030024),(737,1139532214310420634),(739,23575750776613527068213263),(742,213857293451274),(743,8670987648569691291822),(744,216056316706826),(745,113811266068646),(746,14315123789751604543522),(747,2312442300355490579888528234397714),(748,1747451636638908488),(749,1837523629186318408),(750,15089887040847405711394),(751,138546317778974),(752,3449143),(753,123159127375905),(754,3514655),(755,3547451),(756,68727195131964),(758,23575750736072334194630666),(760,3449113),(761,1769969634775760968),(763,247617025508246573941046968348),(764,47834259308566),(765,199018853261347),(766,68723436552224),(767,3547423),(770,14499591230488700059682),(771,14647165183078376472610),(772,14794739135668052885538),(773,4612176968516769316898),(774,3187043),(775,128657893703713),(776,3186983),(779,30225322453892447301099559),(780,1824007879146070043),(781,481918149437308975),(784,534846318737317434148089176200),(786,7626495531045719975364556572917794),(787,309520374849631449993762398248),(788,1040451924875927666),(789,3547439),(790,175930249535536),(792,4206118886174890352650),(793,124258907758706),(795,1013430323218956363),(796,14942074387581001416719),(798,63779392733266),(799,411078048925814595148352666896638757109794),(800,32989308665882),(801,13724936101522781741108),(802,13355924648405873582125),(803,30225322453892447099748362),(805,123159128260666),(806,16443400371),(808,1825612476385536330874805383479311),(810,68727195140173),(811,69823841746828046554751146),(812,3547457),(813,842274297670320242),(814,7785472088),(816,4612136428972492152866),(817,3219787),(818,2028387053914156230609479691001866),(819,30226687643573136355033104),(820,139102851383329),(822,3318109),(824,224307083640911),(825,10551929453568162258970),(826,11409670193),(827,32039412254177977467813898),(828,3481935),(829,3514703),(830,1072090531616993042836687675421),(832,100617260679191),(834,1695819),(835,62567150450249943745183770),(836,113259361976353),(837,265742616732360726),(839,1010265462141132823407404638240),(840,127008761110703),(841,792311851387529059206137544738),(842,70730683775565250262589585),(843,15772377295),(845,3514715),(846,12802558348944292110367),(850,396364600662482975),(852,8302021239699286474866),(854,8523287577596651708530),(855,14430101550),(856,10551893420373029634070),(857,842270989470662687),(858,950375),(859,123159127531553),(862,196819494387782),(863,68727262109773),(864,2176931999320511864846),(865,8080646800015688802418),(866,175930249535529),(867,116004315774998),(868,111829881547431942942285874),(869,3416427),(870,1135031365609906290),(871,3481963),(872,1035907085977788447),(873,13356483137096637055083),(874,8523413677836462268531),(875,71032472544650382047158386),(877,8389091376),(878,11807051242935553966112),(879,138550948626464),(880,9335110974215340597362),(881,13873626950668336824372),(882,385056),(883,13892903054),(884,3449203),(885,12148154512),(888,990912328974418034),(890,68727195009084),(891,175925820121117),(892,1053945129088696474),(893,123159933730906),(894,409868250168680467),(895,8375664079363223412878),(896,1013430876867133593),(898,118761685901495),(899,1010262439420710375717817466898),(900,123157785206842),(901,53801811172330366824841242),(902,12282306713),(903,8633859946850014077069),(904,68723436544032),(905,113261912268854),(906,247615514018881117783834509330),(907,4026925088),(908,517972787932512298),(909,86441553765684210439544854),(910,13761721467540317995042),(911,247723820377620494),(912,4243021385370123370522),(913,23576820701280601104318479),(915,61057653792546199668441134),(924,1135031365341429874),(927,940943845724080294949532033122),(929,1139534415481421978),(933,1013428676837245085),(937,918844285683703957),(941,2028369720335754596056372753874959),(942,9663938590),(944,481917599077490714),(947,6510272544),(948,8388870173),(953,10469253151),(954,26391433527334),(956,70730425426523139070091278),(957,981902929555538035),(958,206716575572071),(959,720969),(960,21476261948),(963,127006881923160),(982,463901001410535438),(988,1441290431706300446),(990,8043618185727237685262),(991,119861331779699),(993,1013428126947156118),(994,68725987016733),(995,3288653839),(998,8670960626971792859293),(999,127558852731055),(1000,166029410254886),(1002,8389091360),(1006,53332421484570),(1016,32989308600346),(1023,563013181917323351),(1033,11585118278274758623263),(1042,12765556771658379026443),(1044,886435798775263908915116195919),(1046,13208904686951492796474),(1047,13208904697946609213470),(1048,123159932780577),(1049,4026916896),(1050,34758794277445106609111062),(1051,1135030265761988697),(1057,127008761127078),(1063,1062978720179241074),(1076,1017928977057505394),(1078,1017933926604423282),(1079,986407080079966322),(1081,1396172513025007638),(1082,196819561537571),(1083,1135031365140103282),(1084,517946946456313882),(1085,32342123373969347006685210),(1086,3383655),(1087,1585320401323089952),(1088,3383583),(1089,842273746773524594),(1090,15033663521),(1091,843864),(1092,126458870440032),(1093,138553901080664),(1094,563003285842886688),(1095,113813010899089),(1102,118761685901510),(1103,14497276111),(1104,846820508149126327687409426454),(1105,852056),(1107,8043613682685285965914),(1108,720928),(1109,409860003831472150),(1112,119861197004915),(1113,124259109585010),(1117,463919145969901590),(1118,206715971493976),(1119,8486484160886587252763),(1120,8523377665534265466995),(1121,96768164479022),(1122,8117553798412569755763),(1123,113261912653878),(1125,247615514129579597174357114890),(1126,128652524994609),(1127,127005338476689),(1129,3481959),(1130,103370795438902506085302294),(1131,127008761307334),(1132,109417084888092659004588074),(1134,128656685744225),(1136,8670983144970533838963),(1137,13893189703),(1138,25233883239),(1140,1058466873409683663),(1142,8338914727845095194738),(1143,990912328974811250),(1144,14430101649),(1145,837770147146154099),(1148,129206509478030),(1149,120411020517490),(1150,1099002568590942322),(1151,129758144512043),(1153,1058448728514674830),(1155,11142297321521979711530),(1156,101167352111254),(1157,13208386729563971575887),(1158,13892116495),(1159,409860003831472142),(1160,1099002566443196530),(1161,1139531116678127770),(1163,11142315338119512449038),(1164,15033565217),(1165,139100435513398),(1166,15089999657227509891106),(1167,108202661326189092844003375),(1168,202317387653161),(1171,12027750056905287458855),(1176,1139513522008596634),(1177,29058531360),(1178,12987070831177367224352),(1179,3514721),(1180,3121473),(1181,17044175241230),(1182,76170960554222431746990194),(1183,3416379),(1186,1139531116141191322),(1187,51509653890049695051188111275354030114),(1188,3481903),(1189,25841073651726),(1190,517964540790104090),(1191,1139534962686836850),(1193,3383607),(1194,1950106471098531871),(1195,4612203964823819780118),(1196,15034073232),(1198,3449175),(1199,1058448728716075162),(1201,12765664862997775466522),(1202,11812593815),(1204,1040432131183337622),(1206,1008923976489705526),(1207,3416445),(1208,123707272953910),(1211,1135006073687965820),(1212,12618523262569463603279),(1216,3416411),(1217,127008023109774),(1219,1040432130981970062),(1220,8486484121853924925523),(1221,138550948626493),(1222,103367400792108542871592982),(1223,1058472919582457970),(1224,196819494158374),(1227,1053905541636317214),(1229,8634112177563386011744),(1231,1135031363462160498),(1232,8634062633025789968498),(1233,1441281085924556832),(1235,15532671977602480005158),(1236,842273747041992818),(1237,1540278906819698713),(1238,6936818044912748806259),(1239,134702389682291),(1240,1058442131310518414),(1241,1058473471284396146),(1243,14430101646),(1246,12416630957),(1247,127558851780647),(1249,8486484158686758821927),(1250,63779392602162),(1251,3039543),(1255,14698537165),(1256,846779546565034098),(1257,102816753819802),(1258,522480784801194034),(1259,981886983817388059),(1260,856725237389638826925274415130),(1261,7505070978810781986970028349177906),(1262,792721505616273550),(1263,3652689537967054798858),(1264,206715904262229),(1265,927827290380279867),(1266,3416435),(1268,486447589735653418),(1269,1666400589322010674),(1270,1053944579131490446),(1271,842273197286178931),(1272,13892968618),(1274,8634112118189757710366),(1275,8389550183),(1276,8670956105225994879034),(1277,113259362132046),(1279,102816619290738),(1280,1040432681274695830),(1282,842269349196734606),(1286,68727262240828),(1287,2312442300355490579888528234397719),(1289,96218677321870),(1291,109413957820530),(1292,34458075469070690897117216),(1293,927841582420713487),(1294,282280555275775397087943393298),(1295,2312442301262406305528384630046738),(1296,1135020363647705166),(1297,1058466323049865370),(1298,65894353303266140340469810),(1299,1711436585058926652),(1300,120404174446681),(1303,3449191),(1304,70730646877534465519370282),(1307,14430126247),(1309,202317388120111),(1310,8633923006042299809964),(1311,118211594494102),(1312,69521277926230652866912298),(1317,104576031409769848825667615),(1319,13872933445806295253082),(1320,70729761325728686972256298),(1322,1612351895698726950),(1324,63225878470678),(1325,4243233054552609906714),(1326,1139531114798792861),(1327,104576695564619044209549341),(1328,7018293144695921571928420030791706),(1330,11437499287489785290783),(1331,115460667228248),(1332,129207314800838),(1334,120410617782426),(1336,517963990832963606),(1337,119311374639219),(1341,56826525286097205461726660409856114698),(1342,129207783759947),(1343,8634067138824709456076),(1344,175930249314333),(1346,1630371791766306890),(1347,990912328639135900),(1348,343),(1351,58830449360938),(1353,1040449725517127830),(1354,13892698187),(1355,206715166138455),(1357,1139539913509396685),(1360,14905419600110645796898),(1363,175930249486368),(1366,102816485294234),(1369,517946396431958042),(1370,15089887045796214743074),(1372,13893181585),(1373,1135036313882042570),(1375,1040449725315539089),(1377,122105197404644304371384354),(1379,792375319070627035314632597536),(1380,1139531114798727325),(1381,8634112156672665083962),(1382,262473513392659557448776220682),(1384,3514711),(1387,1013430876934185105),(1388,1139531115805499549),(1389,12322780866295170981919),(1390,3547447),(1391,11141234737),(1393,8634004010904221769771),(1396,66194370657973198062354454),(1398,2028466291749552967052931537059858),(1400,355810211233259542),(1403,129208119345182),(1404,13577938674006167519262),(1408,68726658138172),(1411,481918149437284378),(1412,1396163716932059167),(1415,1058449279075868826),(1417,12765561280205473407007),(1418,1053962173465305230),(1419,139102046126158),(1420,32039412254177977467813903),(1429,130305953980587),(1433,311),(1438,14430101519),(1439,1711436585595920476),(1441,1666456668710273139),(1442,824258249557745814),(1443,127008023109647),(1445,972895730301067417),(1448,25233760344),(1449,7564079388915934544008),(1451,1630361895557636173),(1453,13208904702351903080478),(1454,127008761258150),(1457,127008090284182),(1460,981897980947316763),(1462,8043744286519219970071),(1463,14021219025409400537148),(1464,175930249535533),(1466,129204428857517),(1468,175930249535520),(1469,1765467132310962215),(1471,247605539200129040543652315146),(1472,981897980947472411),(1473,1693479918761836640),(1474,206723622010910),(1476,109413152407694),(1477,138554908549300),(1478,4612212995665527406632),(1481,9664077854),(1482,1558295504352813130),(1487,1008919572671488015),(1488,66498963705999737239085204),(1489,12618036865563303231567),(1491,127008761307319),(1493,1040445325658235025),(1494,1058470170803519662),(1496,111834013960417611940257874),(1498,1035927976699158551),(1499,127007486197961),(1500,9335115471769533120691),(1503,127008761372879),(1504,30226318708691662164000839),(1505,1540347076943732758),(1507,1842027226665984034),(1508,10551929453568162258958),(1509,13893181582),(1510,8670987648019868508330),(1511,13893156879),(1512,103371644007166285533864018),(1513,15503843473),(1514,8670987648019868377263),(1517,123159866687693),(1522,1040428282691272873),(1523,12617969311018801094687),(1527,1058456975590146147),(1528,13651113095330338922551),(1529,1135033557250302054),(1531,118761685827751),(1532,16979820577),(1533,981863889644036127),(1535,109415424415380112696762410),(1536,8043618185727237677083),(1539,129204025663563),(1541,83568857112606),(1542,1396179110363324454),(1544,9298217483319410770074),(1545,59485062437019639940397353020015870024),(1547,206716575572072),(1549,8634112154473641828406),(1551,8486511180284925698087),(1552,1040450824827379878),(1557,8486511180283784847399),(1558,118209782366383),(1559,15034073118),(1560,13208386729563971313711),(1561,123159128227894),(1563,13825220638),(1566,11812593834),(1567,113262180704314),(1570,9664323614),(1571,100617260753049),(1577,127004733890631),(1585,119860592648282),(1586,981868288160776281),(1588,224308023312483),(1590,1053962723422486682),(1591,1058466322848276625),(1598,128651249950750),(1600,96768768680081),(1602,202317388111920),(1603,202317388111919),(1604,12064621012759039246370),(1608,12765628834750780792858),(1609,990912328639144093),(1610,15638143144),(1612,13355929156955920621615),(1617,96768767614991),(1620,9298194954321929101383),(1622,127008760987814),(1623,138553901154409),(1624,113812742463633),(1625,8707921672960638042284),(1629,128658296356969),(1631,13355924648408021327914),(1648,990912328102273181),(1654,113811198918822),(1661,1135036313881682090),(1663,120410617364555),(1672,851283145185796126),(1673,1396179110363324438),(1680,1053941280395296874),(1681,927840490828922958),(1682,8486430115490425069607),(1685,8265123242997524987979),(1691,963870386016215063),(1694,1008905284121591904),(1695,1035926881885814886),(1696,109415424419900207481585771),(1701,100949106358957323512569887),(1702,1396163716931960863),(1709,11807051242930184871984),(1713,126454038577185),(1715,1396146124410445865),(1716,96768768680078),(1718,93702598165046504173453352),(1720,534845109737661303627906728072),(1721,127008761233577),(1722,1135036313881764015),(1723,15100510238),(1724,12765628834200420605963),(1726,108203104088588605979025455),(1727,1693479916211699770),(1730,927843781712404495),(1731,1711436585662644273),(1732,1396214296614461471),(1734,981883686357368922),(1735,1135035762783133774),(1737,126457662455905),(1740,9298140900131283918875),(1741,9298212957725321977899),(1748,1008923976758140986),(1751,9298212923639857995875),(1754,252569993152190516990543462439),(1757,1139531116342124698),(1759,203417369329699),(1760,91277847339953085911261215),(1761,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2802200c67314c1 0x221c3f3440d8016 0x10b61088b74884b 0xef221cc2a50875) (w 0x4a43ed444f813a 0x167435d4129813a 0x792235c4d508a7 0x168c206448d840a)) (q (w 0x43c045803f02ea 0x103626185e5077a 0x992051c0a311e5 0x174415380ab16f6) (w 0x24ec025836f0f62 0x2b7406580ad013a 0x12dc4c083750952 0x42618ad10bca))) (q (q (w 0x874220436f8012 0x39604580e48957 0x702256c2a70e41 0x39606582a701ca) (w 0x70604e83050001 0x12ee0008da9060d 0x260c0008a9512c5 0x12dc4878981007e)) (q (w 0x67433244bf8196 0x2acc60682a302fa 0x1f6c4878721019a 0x1eac3f78b691046) (w 0x13b62548add103a 0x13f63f78b79104d 0x10fa281cb47121d 0xa8c56140a38146)))) (q (q (q (w 0x82e2ca82d10416 0x3960ed80e501b9 0x125c02082430c61 0x76e21d8435077a) (w 0x10fe3fa8da91269 0x1032282c08b12d1 0x46c06e454b8196 0x3722b0c0cb0a96)) (q (w 0x152e2a585758dca 0x168e08d840d01b9 0x187e325854b0df5 0x100c1dd83d31741) (w 0x230423189fb026a 0x4413840b0116 0x14443a8829f13c6 0x1c843b384ad1152))) (q (q (w 0xe343ed82270a6e 0xeee30f864b0196 0x12c201c20d0cc9 0xa8c48780cd0a23) (w 0x1f843d888470e42 0x192c06583bb1036 0xd121ddc6fb0c3e 0x8b406e856f099a)) (q (w 0x168c062825d15e2 0xd145a18968845b 0x8b404586e501ba 0x17244008587154e) (w 0x12a425b865913ca 0x8b61dd87a70fde 0x39429bc5c9104d 0xeec116856101cb))))) (q (q (q (q (w 0x20042c381ca845b 0x33424d86f30b92 0x217c20180cc8397 0xa8c15387eb0f76) (w 0x30423487ea8807 0x12c2e4840310f2 0x8b40e580cb121e 0x12b429b44038776)) (q (w 0x72c06584030fb6 0x21120e5c3bb045a 0xb44153822d8b92 0x12a432c87f30807) (w 0x12a432c840288d3 0xeec0e584688807 0x102c44f8da88397 0x12b629889868777))) (q (q (w 0x223c1a2805909ba 0xd6e0e5835b0aea 0x102c209889f0001 0xd6a311c8a90ac3) (w 0x164284454b8a96 0xe54399857502ea 0x19262a588390396 0xd6c324854b0805)) (q (w 0x227c20588a886b7 0xda427882df0807 0x22a216fc35b0396 0x188c41c43bb8776) (w 0x1a3216fc1cb05be 0xe8404e83f902f6 0xe044c182f10002 0x3741d3872b00b2)))) (q (q (q (w 0x72c1ad87d70dca 0x8b225fc1cb097e 0x1644c18b6d12ae 0x1b9406e83a70e66) (w 0xb7c25f87f30fbe 0x2820e5c1cb06b6 0x13340c885b306ba 0x126c3ff87f10e06)) (q (w 0x22c27f85f88143 0xd142668bb1073a 0x15ca116c0090002 0x78c13f859d0b5e) (w 0x3745cf82050a72 0x211c3d884f1045a 0x12a43158659024a 0xb7e04e8a58845b))) (q (q (w 0xcac116835b815a 0xdd42178a4b104a 0x17fc568869b13ca 0x12a426184b7129a) (w 0x1a4418831f0742 0x2409280010bc6 0x114c268422d8396 0xbcc3ff8375104a)) (q (w 0x20042ff8ad10d36 0x1fbc2e484a90986 0x11da1aec3a10f4e 0x1aec26887ff073a) (w 0x114e2e6859d0d3e 0x44c34f802f0b99 0x15cc04584770456 0x13345d887ff073a)))))) (q (q (q (q (q (w 0x36fc25485ff068a 0x130c34d842f06a2 0x12fe065894d0742 0x29c418b840f01f5) (w 0x12a42ff86b10bf2 0x130c34d842f06a2 0x114a07dc94d0742 0x2640f18917006a)) (q (w 0x37410280fb020e 0x1746df8351097e 0x18ac34d89e5085e 0x12a426184b7129a) (w 0x32c1d08119024a 0x24000822d06ba 0x15ba229c4f10396 0x233c26688a707f6))) (q (q (w 0xa9c2c38781068a 0x172432c89e5108a 0x85c3aa84a9096e 0x72c08f84530fe6) (w 0x29641ae43fb845a 0xd760048001013a 0x2741ae8a590fe5 0x13c411683fb015a)) (q (w 0x8b60e580090002 0x245c0f180350ced 0x81407d81070132 0x10bc25f835101ba) (w 0x2534315869b13ca 0x13c425484c3096e 0x41d08119024a 0x1ec403483690012)))) (q (q (q (w 0x235201ac125108e 0x3741948ad100b2 0x344c41a842f0c76 0xd4056809d0d3a) (w 0x20c448c831f0742 0x24092800100d2 0x1d3201ac22d0396 0x10221aec72b1756)) (q (w 0x10bc1fdc32911c6 0x41d084c30d36 0xd41ae80cb0012 0x72c091811f045a) (w 0x1cac19c874c88a7 0x344c4e3813c897f 0x89c00480010b92 0xc043a5454b815a))) (q (q (w 0x16434383810816 0x32c41a80dd0a96 0x2b404e8433097e 0x408a83a108a6) (w 0x2408f81190246 0xd411683690396 0x85c19c87548603 0x47c11680350602)) (q (w 0x16e201ac1cb022a 0x243c455803f013a 0x8b655a85da8397 0xaac15182a100e1) (w 0x211c3f0843b019a 0x22ac025838d0f62 0xc0630f8709121e 0x1a6c4118d790bd9))))) (q (q (q (q (w 0xe9c0e08097143a 0x243c45587dd0986 0x106c3f787ab103a 0x1b943b388a9083e) (w 0xc045b4881b0fb6 0xc0637d80350c3e 0x1aea219c2a70a6d 0x2a1455384d30b62)) (q (w 0x1ff419885c91002 0x168c1b380cb0fee 0xec254865909e2 0x114c07287ee88a7) (w 0xd418084b70d96 0x35b2072c30108d2 0x83437e8a1f0636 0xb4437283310412))) (q (q (w 0x1fdc3eb87fd019a 0x17fc0a88add0cb2 0x12dc36583670952 0x114e2e486dc8637) (w 0xeac145809d12e1 0x167435d868309a6 0x292c64886fd0782 0x32c45584530662)) (q (w 0x19640a883670636 0x130c34d84a90bfe 0xc0218dc4b70d96 0x172427e445388d2) (w 0x12a432c84530636 0x13c4180803b01ca 0x70c2ba40e5806a 0xc6e0b585748603)))) (q (q (q (w 0x114e27184e50ac5 0x39401a83010635 0x12fe4b688a888d3 0x1bf40008a1f1611) (w 0x223c02c83291306 0x2b74104820d0e56 0x33421d83a701ba 0x1e9c3eb86e50952)) (q (w 0x11a407280350fee 0x12fc04e88aa8a97 0x11a407285030002 0x10e43b545038a96) (w 0x152c28181cb051a 0x20e5c46901ca 0x2afc39944398ece 0x1a2c1d380dd16da))) (q (q (w 0x72c3f987df0dca 0x21ea072c0e508d2 0x1a4435c80dd0c32 0x1b2c29284cd09a6) (w 0x200425b83310a7e 0x1a401d85c90ffa 0x427887a70fde 0x72e07280350012)) (q (w 0x78c0c88bcd131d 0x81402784a90c56 0x135c0e185e301ba 0xfc4f644698076) (w 0x3741f881750a07 0x183c198887b1496 0x32c00480010bc6 0x204a1f8c4c30d36))))))) (q (q (q (q (q (q (w 0x47c3af886b07a2 0xf462e484a90bce 0x1b143f886271419 0x1a241e582a70516) (w 0x1b2c25486590196 0x5d44f6428b896e 0xa2c292c0550797 0xfc427885c907a2)) (q (w 0x39401a81cb08d2 0xf462e48d5a8517 0xf4443d8433160d 0xfc414580dd040a) (w 0x32c23484a90cb2 0xd400480010396 0x8146e041cb81ca 0x18ac36586d301ba))) (q (q (w 0x211425484b70a7e 0x85c01d85c91082 0x72c40c87f31062 0x125a0e5c0e5006a) (w 0xd426b828b8956 0x2400080ad013a 0x134c5ab43f181ca 0xf0435c86a708ee)) (q (w 0xdbc02585950b3a 0xdd438d893b1496 0xc7c3d8860f0b1a 0x23c06d85e300d2) (w 0x17fc00080ad013a 0x130c34d8ad10952 0xdbe00484b70d96 0x2a14219c4cd0881)))) (q (q (q (w 0x1724198821d1002 0x2743f787fd092e 0x12dc3658001015a 0x72c1f8836f0012) (w 0x13c401a80e5024a 0x55c56f8d5a88d3 0x240008d4d0b92 0x16741e086708957)) (q (w 0x217c1f3804b1496 0xf9e261869b104e 0x18b43f881f903e1 0x12a432c83e7054e) (w 0x209a1f3c03f0196 0x374102804f0db6 0x50c112815707ce 0x12ac2e484971a9a))) (q (q (w 0x11a4065893b007e 0x27401a84f106de 0x2b7432c8001015a 0x72c1f880090952) (w 0xdc21b7c0e5024a 0x8240f78b8d0322 0x1b1450680dd03f2 0x55c15381fd0c5a)) (q (w 0x20c42e48d4d108a 0x21043d7883b0fe6 0x12a432c8add06de 0x13c40e580ad07e2) (w 0x72e07280090002 0x26cc5ae8753016d 0x213a05bc4b509ae 0x1f440aa81910a9e))))) (q (q (q (q (w 0x7c370815702de 0x18ac035862d016e 0x37410284a90cb2 0x135c0e1812f00d2) (w 0xd404781150076 0x199a035c1cb01ca 0x15040b7c417081e 0x36d428b89211146)) (q (w 0x2c1c21482a30542 0x1a5406e819b0ec2 0x211c307849b0db2 0x13c40348919063e) (w 0x48c09280090002 0x72c12e836901ca 0x86c4b441fd80d6 0x2c1c32080dd043a))) (q (q (w 0x17240658741054e 0x2f4c09182170e7a 0x48c03581fd06ba 0x1ae0e580e5023e) (w 0x23e46a68157016d 0x24ec254803f15ba 0xec097831f013a 0x49401a808f022a)) (q (w 0x403580ad0396 0x191a0fec0e50012 0x14e402481590546 0x35340ab850301ba) (w 0x12a424b865915ba 0x1a418f88471276 0x4056809d024a 0x164057436f8012)))) (q (q (q (w 0x18b21f3c72b0e9a 0x35343a0893b0f8e 0x48c10b85c90196 0x196400080ad013a) (w 0x2f4c00484a915ba 0x48c047811507ce 0x1ac0fe836f023e 0xfc601a80e50396)) (q (w 0xad449d80c50bad 0x5641218801007e 0x353429c85c9015e 0x1e9c395874d092e) (w 0x196404e87f30fee 0x245a234c4a915ba 0x564151885f0eb6 0x356c0a18225043e))) (q (q (w 0x125c6a685390c5a 0x37410284690b92 0x19643158add07e2 0x48c04781150952) (w 0x4056809d023e 0x1ac0fe836f0012 0xd601a80e50396 0x1872035c17511e5)) (q (w 0x12b41a240e58b2a 0x50e01f804f01ba 0x20e5c5ad0ea1 0x5d445484130146) (w 0x344c0458b628147 0x9642b941fd92a6 0x13446b6863513ca 0xa842ea860d0c22)))))) (q (q (q (q (q (w 0xb541688209041a 0x420581fd0c9e 0x1f6c11387671152 0x1eac37280dd0146) (w 0x1474278838d103a 0xd1406e40a38c96 0x15cc26681fd8dca 0x21443bb8dbb0732)) (q (w 0xa9c15280b90502 0x126c32782d10b46 0xa84106894684b3 0xb44066836f8546) (w 0x1f841f8c2270dca 0x2b744f2825908d3 0x126c25484b70c9e 0x28c3d888471036))) (q (q (w 0x28e01a84f10c96 0x144212cc0b90b45 0x33421a84ab8412 0xc043f081c1095b) (w 0x1c241c687b1108e 0x28c18041c18146 0xc0447684388603 0x28c26b81c11036)) (q (w 0x1a5c01a40a3806a 0x2740dd40a38146 0x262c37a88008383 0xc0622e847f08fa) (w 0x1fbc180825908b1 0x22405d85a284b3 0xb4449c85b48a07 0x262c2818a21104e)))) (q (q (q (w 0xd422e847f08fa 0x144638885368a07 0x2e40c480dd0236 0x28c12c850308b2) (w 0x22c0354259806a 0x50c372843501ba 0x1b02035c2590fde 0x50c0c480dd040a)) (q (w 0x96603582590146 0x9640c4851101b9 0x132a035c0a300d6 0x10ec205898b0ae2) (w 0x1f5c18085c90582 0x1ac01a80a30fde 0x2ec390849084b3 0x1f0a180c0891316))) (q (q (w 0x2964045833f0622 0x172405183010182 0x96603580a304b2 0x36c114c2290ca1) (w 0x1b7c1de8435092e 0x1fbc3eb809d0b92 0x28a248c4370f4e 0xb7c06045038b92)) (q (w 0x424885030602 0x28c01a806b04b2 0x2aec0a983fc80d7 0x32ca0a9c4d708f2) (w 0xffc65680610292 0x135c5d6834102f2 0x28c2e480618386 0xaf20a4c06b006a))))) (q (q (q (q (w 0x102c19241c38766 0x262c2b884cb02f6 0x9663f787d70876 0x96436f868b0519) (w 0x17241fe839902a6 0x23b400081290386 0xd4035814909ae 0x1ae01a86970146)) (q (w 0x17e41fa840f09fd 0x31c06184570732 0x2b442f286b10172 0x198400f40a38986) (w 0x117422384890626 0xe1c0514129910a 0x145c1f288a28147 0x9fc26881650ae6))) (q (q (w 0x165416786b90c2a 0x7940cc80a30132 0x3745cf820503c6 0x1ba431581290b5a) (w 0x126c25884a90c9e 0xd428e84f104ba 0x24034812f0002 0x178c09288470f62)) (q (w 0x1a4000835b00d6 0x73a051c06b0012 0x52610d8129803a 0x2edc22388e9118a) (w 0x45401a80a30686 0x2464442812f0012 0x2a6c05b40a380d6 0x18626b806102f2)))) (q (q (q (w 0x540b8894f1ae1 0x2a6c25a80b70c42 0x742e5806109ae 0x22140978115006a) (w 0x186051806b1232 0xb8c3a640a38b92 0x18920a9c47f016f 0x161c2b7839d0446)) (q (w 0x12c4374849b0de6 0x64410281e282cb 0x14cc29a80dd0286 0x14f40b284cd068a) (w 0x1c0c31586c50b66 0x1bd424d84a90c9e 0x1d8c3a382a70b0e 0x1ac004811f0002))) (q (q (w 0x59623f82e28287 0x54c0b281430b79 0x22408f81150146 0x1ac00488e10232) (w 0x2da051c061006a 0x24470811f022a 0x464030808908fe 0x27452c806b006a)) (q (w 0x2400080a3015a 0x28e01a869700d6 0x132c25a81b107dd 0x184044847f022a) (w 0x135c01a806b0232 0x21fc3fa40618146 0x18426e81fc80d7 0xb54113836e8147)))))))) (q (q (q (q (q (q (q (w 0x1eac3ed86e50752 0x126c327838d103a 0x2de27884b10bc2 0x334113836f05a1) (w 0x1ec442384688287 0x193c2f0864b016e 0x13c4051849b0962 0x1a41ad8000816f)) (q (w 0x8143bc41538012 0xd1406e804f02e3 0x2dc2f1812502a6 0x1a3a05bc06109ba) (w 0xe141c485db0836 0x6c626e8ba68333 0x12fa0e1c061016e 0x70625884130382))) (q (q (w 0xeec0e08a650fc1 0x425885e10386 0x2dc03084dd177e 0x70e5e989188383) (w 0x1bda05bc1c1016e 0x14120e0c49b0c9e 0x2e422b8ae90af2 0x104c224840d08ba)) (q (w 0x15d434884310002 0x2a3a0fec0b7006a 0x1ddc141848908e2 0x193c05c80bb05a2) (w 0x1a44266849b081a 0x1b9406e85cb109a 0xd432581fd0447 0x2e7c0b8425980c2)))) (q (q (q (w 0x2464092852501ba 0x1a2a0b8c06104b2 0x13ac0004259813a 0x46c1eb808b0172) (w 0x9fe3f787d715e2 0x33c1da83e30d15 0x412c8c328507 0x2dc01a8c3f0506)) (q (w 0x133413d428382e2 0xa840a388ed0b2a 0x83404b80010d96 0x96425b843b0412) (w 0x206c3f080cd095a 0x21343fa87b1108e 0x2dc03080350506 0x145c371428382e2))) (q (q (w 0x12c2ce86470dde 0x1bcc15182811276 0x125c10f82250936 0x184429c8162857b) (w 0x2ac104820d0baa 0xaf216fc49b0c9e 0x87c6a682df054e 0x211c25884970bc2)) (q (w 0x494056809d0f62 0x2400080690bc6 0x2dc27881710506 0x6160c283bc82e3) (w 0x1fd2141c13f0fa1 0xd403081fd0446 0x3ca0fec17102da 0xed42058a930116))))) (q (q (q (q (w 0x2079c89f019e 0x1fd43f080f304b2 0x5c40fe848081e7 0x61620981848447) (w 0x411182bd813a 0xd405b81710c52 0x2dc0fe817101e6 0x2de0b881c3006a)) (q (w 0x4ac1bd40f38b92 0xb420b8c47908f6 0x193c23f81c39316 0x22c21a41fd8936) (w 0x27b42bc803f12d2 0x103434880b908ae 0x3cc0fe857502ea 0xd405180b700c2))) (q (q (w 0x7f66c2848c8147 0x40c0278ae30851 0x12a431581fd091a 0xe1c490826883fb) (w 0x55c36a8cac8447 0x13741a280dd03fa 0x51a16fc0a300c2 0x164423981970cda)) (q (w 0x2c041b88b570792 0x133415386c5141a 0x15c39587250e6e 0x10dc29286910e82) (w 0x126c327808f01b6 0x88a0cbc4b70d96 0x1ff4400853f040a 0x126c36c87f70fde)))) (q (q (q (w 0x193c48b83d085c7 0x814254862b0936 0x13c0ef88d88603 0xb8c25b86cb0602) (w 0x65c06e81fd027e 0xb7c2e481230972 0x18405180b7006a 0xb8c266856685c7)) (q (w 0x65c06e81fd02ae 0xb7c2e484b90246 0x18401a80b70146 0x6c603081b103fb) (w 0x1eec6cd85170c7d 0xa9c15082a31146 0x14e410284a90c56 0x374173840b16a2))) (q (q (w 0x126c0cb864f0de6 0x172412e84b909e2 0x48c08f835d022a 0x7f40d880a306be) (w 0x28e05b8061006a 0xef43d382290fdd 0x36c52c8497086a 0x6c62f487ea832f)) (q (w 0xcfc00081370e01 0x11fc0608197013a 0x126c32780f30386 0x28c05b8035086e) (w 0xad410681088183 0x3341688a19154e 0x1e9c3eb827f1002 0x30401a84f10fee)))))) (q (q (q (q (q (w 0x3cc051849b0c9e 0xcfc215849e8213 0x96434580010116 0x3cc08486df051a) (w 0x28c05b80350182 0x42628088ee8183 0x3cc05b828d0dbd 0x5ec25440f38146)) (q (w 0x13740608bbf0002 0x4220cbc06101e6 0x17b2084c89f02e2 0x76c24b802b00f6) (w 0x1e9c1eb8435077a 0x274345809d06d2 0x65c07981090002 0x30606080b7006a))) (q (q (w 0x1d34160840b15ad 0x22423f8a590e56 0x2740918119023e 0x28c05680090002) (w 0xd405b80c10b92 0x15fc053851a81e7 0x2f9c17883990a0e 0xb9c205831d0d4a)) (q (w 0x178410e8d4d02ae 0x130c258849715a2 0x11fc2e4809d049a 0x405680f3011e) (w 0x2dc06081150012 0x29e03080a3006a 0x45407982e7011d 0xd601a80c1016e)))) (q (q (q (w 0x146c2bf814b1715 0xc2c5f385070732 0x8746a681571842 0x12c424b8ad10bc2) (w 0xd4205809d0986 0x2b407985c9014e 0x28c06080090002 0x163441c4035816e)) (q (w 0x29e5208a308147 0x206205bc1f90e2d 0x7c406e40c189da 0x2ec142877681e7) (w 0x1fdc25d41098172 0x74a0a5c7f50f4e 0x22a40668d7f0836 0x192c478814a82e3))) (q (q (w 0x1fd43f983950e56 0xe343d583068297 0x402e841318c6 0x30ca0cbc4b10dd2) (w 0x1b9406e8197056e 0x43c2ad8ab28387 0x9840fc81571702 0x89c37280dd019a)) (q (w 0x178426185e50386 0xbe424a41c38962 0x74e04c83a11746 0x162c0da8ac71599) (w 0x1f845c18ab3019a 0x3740e98001056e 0x206c1ea88ab02a2 0xc7c3d888471096))))) (q (q (q (q (w 0x1bcc32781c31072 0x1a6c56885e50936 0xd425885e10986 0x70e04c8326836b) (w 0x10e20e9c9b70001 0x104460941db8606 0xa3c22f856b0ad2 0xbc0168b13085e)) (q (w 0x130c34d849b0de6 0xcea0f8c4b1145e 0x14c37e85eb0cc6 0x70c0f886e50bda) (w 0x243c45587dd072a 0x1e943ef8c010a1a 0x14e01a87e70fc6 0x32c1b6883b0ba9))) (q (q (w 0xfc0ee80f28387 0x5f40e1810f1566 0xa841518157027e 0x334168826103f2) (w 0x193c0ed8053044e 0x178426185e50936 0x332029c3690962 0x3ce17889910f8e)) (q (w 0xfc2588a2f0162 0x2641a88b1883b7 0x20eec94d0926 0x22ac04581dd03b6) (w 0xc7c3d8884b121e 0x6d41b480531072 0x147401a84c30d36 0x31bc39540538296)))) (q (q (q (w 0x136c61f85cf072a 0x72a0a5c03500a6 0x104c41080ed0126 0x3b615b8001071a) (w 0x214c3da81430fcd 0x12c42f0849b0c9e 0xb4417488a88287 0x21d41c6881d019a)) (q (w 0x37407681430a1a 0x28bc24d864f0dca 0x1a5c01a814b0962 0x42c27440ed80a6) (w 0x11641cc83290bf2 0x2ec3bb84891b76 0x19c20a5c2f90172 0x3342c58589178e))) (q (q (w 0x211c3d8881b1706 0xd4076849b0de6 0x15d2029c0530d2e 0x302076c197056e) (w 0x30602980ed071a 0x402e818f0691 0x14c25886e90606 0x3b60608369006a)) (q (w 0x1bcc3fb87a702e1 0x243435e41718936 0x28bc3f38c1b0f7a 0x14c06080ed0962) (w 0x6742f640ed806a 0x7d40e18ab3021e 0x22a4150813f012e 0x9841318209041a))))))) (q (q (q (q (q (q (w 0x89c06686e505a2 0xda40b8839501da 0x179424d864f0182 0x14c25885e10986) (w 0xe7c2ec40c1806a 0xbd45ab86fd0b9a 0x28c695827b1496 0x20e4261869b1036)) (q (w 0x2f3c42387b1109a 0x212c35e890f05e2 0x266c41c831f0fea 0x1b2c2588a2f0182) (w 0x28e01a8053096e 0x22f406d858908e9 0xd541c98d9316a2 0x122c43f841301aa))) (q (q (w 0x1b9406e82b70002 0x126c37986ab0b52 0x28c21b803500a6 0x7d426780ea8183) (w 0x22a4000808b0816 0x89c3b3826301ab 0x192c0a1850d0e26 0x28bc2f080c10dca)) (q (w 0xd402984b10dd2 0x91464482fa8183 0x1d9c6bf841f0412 0x20b428980cd05a2) (w 0x1fec56587d71152 0x1bcc32787f70f4e 0x3b62588a2f0936 0x43c339803f03a5)))) (q (q (q (w 0xfc43f341438172 0x126c32788530f6a 0x6fa0b8c4b10bc2 0x56c54782a10092) (w 0xbc4658857482b7 0xe543948c1b0d7a 0xd42588a2f02e2 0x1d9c06a868a832f)) (q (w 0x5c42868197044e 0x3041b4831b01da 0x14c25886e9145e 0xdcc40d40c1806a) (w 0x66c0ad883281ab 0x132424d86d9190e 0x55c01f80d506d2 0x42435e8a55021e))) (q (q (w 0x21343fa87b11096 0x28c21b80c11336 0x179451786e90d96 0x14c26184b1096e) (w 0x27dc3fd40a3806a 0x37206ac8010183 0x2d2c21040ed82d6 0x32bc2d2840b106e)) (q (w 0xe6420584048213 0x15cc45482070116 0x4243f58227092e 0x133c65786bd05e2) (w 0x126c379886710d6 0x42625886e9145e 0xa9c2fe85871b0d 0x35424d87030212))))) (q (q (q (q (w 0x14e02980a3006a 0xdb408740a38b92 0x6243f58c0d0f8e 0x169c10680dd0baa) (w 0x193c15082a3019a 0x178426185e50936 0x1eec42f88010962 0x4260c480dc81ab)) (q (w 0x193c02980d505a1 0x176a029c0a30936 0x23945e383c7062e 0x1bcc15080cd1116) (w 0x1eec42f88010936 0x219c43584cf0d7a 0xd3c21d84b1145e 0x219c029886b099e))) (q (q (w 0xd425b86cb0146 0xd43ea80c080a7 0x127422b405380a6 0x18f42b783990502) (w 0x2e425886e90b0e 0x1bd41e083588147 0x30606580bb0502 0xb446bf824502c1)) (q (w 0x1fdc443841b019a 0x1bcc32787fb0f4e 0x36640f080350936 0x70c0ae826081ab) (w 0xb440de82a10502 0x193c06587af019a 0x56e25885e10936 0x176421385570981)))) (q (q (q (w 0x107c6328001013e 0xdb444384130836 0x56c600883b0f5e 0xc7a0adc0cb107e) (w 0x366406a815b0b92 0x30fa06ac053006a 0x36a4437891309e6 0x200425c88870816)) (q (w 0xd440087fb03c2 0xa8c054415b80a6 0x36ec3bb40a98542 0x11f4164415d8e86) (w 0x62612c876a82e3 0x1dc20cbc2590fc1 0x11241c6840b0d86 0x1bc46dd848308ba))) (q (q (w 0xf24250419d876a 0xe64088831508ea 0x2d4422e835508ae 0x674000841310fe) (w 0x1bcc35580bb086e 0x56c2618ad10936 0x67602980d50172 0x20cc102819b0151)) (q (w 0xd0c42680d901ba 0x212c423814b1036 0x2ec0b884590186 0x401a85c90172) (w 0x2ec0ae8053076a 0x96414640a98172 0x40548189032e 0x2ec0ce815d076a)))))) (q (q (q (q (q (w 0x14c06a80b902b6 0x219c51488868153 0x13a4085800281b3 0xcf418482ec8217) (w 0x1d8c09b810b104e 0xecc19480011356 0x115c22c86f10732 0x1e0c06c885108fe)) (q (w 0x2b4405488670f76 0x10dc0ad80bb0986 0x2e4029803501aa 0x2ee05284ea8153) (w 0x83410482450a75 0x33421d88871afe 0x1fdc029849b0de6 0x35601a87fb0f4e))) (q (q (w 0x3662ee86ef0dc5 0x30b413882350015 0x3320adc0a502e6 0x23e4176415d8956) (w 0x6762e4884a8313 0x56a020c0410415 0x2a0dac0dd007e 0x9ca0dec90902e6)) (q (w 0x6f60b981bd046a 0xef404586e501ba 0x130c2f2810f007e 0x72e05480530387) (w 0x33420d841f0459 0x1eac44387dd0876 0xe344108819103a 0x21d4423815c83a7)))) (q (q (q (w 0x28bc0ce850d0b92 0x130c2f2810f0962 0x72c0e9891b162e 0x57605480d5006a) (w 0x130c2f28b3d021d 0x2a40ae843903a7 0x22c0ed884a83bb 0x8d45a241e18b92)) (q (w 0x26c40b3815483e3 0x10439a81f10aea 0x193c3d888470eae 0x22c2e4803f0936) (w 0x78400080990126 0xef426185e5021e 0x14c01a81dd0636 0x24e0ae80a901aa))) (q (q (w 0x97c2f6802d051d 0x264448d8097074e 0xda40eb80b105e2 0x143443a803f0116) (w 0xef426185e5021e 0x6742ba84b1145e 0x19cc4b8819682cf 0x17940ee81670002)) (q (w 0xd40ae80930986 0x1a0a049c0d50152 0x6d20aec3ab0b3a 0x76c422890f055a) (w 0xef40458845121e 0x14c05480d510ce 0x32420b3c093006a 0x135447282a10c86))))) (q (q (q (q (w 0x167435d86ef05a2 0x209c654804b0d7a 0x65e43388450f76 0x1c5c3f881910ce9) (w 0x4ec0cb80af1316 0x63c02088510e82 0x59c00081c50132 0xfc3dd885f00a6)) (q (w 0x193c06a8845121e 0x1a6c2f2849b0de6 0xef42588a2f0986 0x2a401a809310ce) (w 0xe401482ec815f 0x109c09a806d00de 0x1e0c02087630e82 0x25c04881f90002))) (q (q (w 0x1fac06684070382 0x193c2f2808b015e 0x126c26183bd007e 0x217c3dd8845121e) (w 0x35405480530126 0x1061da82028073 0xd0429681390041 0xc64237829f150e)) (q (w 0x127c51f82d109b2 0x246a010c3b511da 0x43398bb5031e 0x193c02980390042) (w 0x130c2f2808b0936 0x2a401a81cb077a 0x136436b82ee8043 0xed4476849f147e)))) (q (q (q (w 0x2443c180010ec6 0x20043f581c1013a 0x72c1de808b0042 0xe40548053006a) (w 0xe60ad80dc8043 0x422036c59d0331 0x24e18f806f8dca 0x32406286ab00da)) (q (w 0x1fdc3d387f30936 0x102c44640a98faa 0x2da43f980930e0a 0x6f2049c7d50152) (w 0x22c06e810f007e 0x130c1de811b0bca 0x15602a80dc8153 0x14c01080930151))) (q (q (w 0x24c0e987ee8153 0x24e01080a90faa 0xad41068619028d 0xb443fb87a70fe6) (w 0x193c55380cd16f2 0xad403840a98936 0x1f5c06682d10556 0x193c55387f70f4e)) (q (w 0x12c5bc80210936 0x43c1de849b0c9e 0x24c26185e50152 0x109c0c440718042) (w 0xbfc3eb80910e9a 0x13f45bc808b0162 0xef4087803f00e2 0x130c32785e50152))))))))) (q (q (q (q (q (q (q (q (w 0x842d480930936 0x46c084407180a6 0x1fcc037843e8127 0x1c43ea849b0d56) (w 0x324318406f8042 0x1fcc3eb86731612 0x1bc5bc80a980a6 0x193c2f285e1154e)) (q (w 0x424d84c30962 0x2dfa037c02100e2 0x32144f48209041a 0x1fec3fb86e50a7e) (w 0x193c55386d90ffa 0x1c63f980c90936 0x83c06e8d410e55 0x14fc6428c8703f2))) (q (q (w 0x1ff43fd807116d2 0x572038c49b0db2 0x324437e842f08ca 0x43c34d804b0662) (w 0x1fba057c4c30bca 0x43c04580af03b6 0x17943658071077a 0x1fcc3fe84c3096e)) (q (w 0x8401a87a70ff6 0x1f541f0805300de 0x167433840718042 0x1e9c3fb80af8736) (w 0x1caa058c0c50192 0x8341078b7f17fe 0x321c64280dd0412 0x3240588b690a7e)))) (q (q (q (w 0x2a9c3f987f70db2 0x2ba058c49b0c9e 0x2be3d387f702a2 0x1fbc29f8c8701d9) (w 0x2c41de8099015e 0x43fd87f30ffa 0x130c2f2849b0db2 0x1c425b86cb0faa)) (q (w 0x1be0378021006a 0x45bc8aa70151 0x193c2f285e100e2 0x1bc24d84c30962) (w 0x2a84499406f8042 0x29a4236816b01ba 0x2e8c17882f70fde 0x117422b83990222))) (q (q (w 0x1fdc3fa8da900d6 0x1aac25487fb0f4e 0x193c55384c315a2 0x1ae00080b90936) (w 0xcc03a8a8101a1 0x193c21b810b0006 0x262c0e640038936 0xce1a1845908fe)) (q (w 0x3f43a681a70e55 0x5ac1cc80dd1356 0xcc26c886d10ee 0x403580030fde) (w 0x842d480b90176 0x1fec3d3805300de 0xce01a84c315a2 0xfc0208d850071))))) (q (q (q (q (w 0x1fbc025806c8073 0x1063d387f70d2e 0x1043fa809313f1 0x26401f849b0d56) (w 0x179408780390002 0x332020c3bd0986 0x193c55386391542 0x35043f7406b8936)) (q (w 0x2f1c03186710e56 0x1294642858f03f2 0x1ac06e853f0a1a 0x404c80410ffa) (w 0xcc1de810f0072 0x1b642f286cb154e 0x126c26184b70c9e 0x1fdc03780530042))) (q (q (w 0xce01a87fb0f4e 0xca01cc90901b9 0x1942019c0210faa 0x36c24b843500f6) (w 0x1f5c3d385a90946 0x20b2020c7ef0116 0xb44178864f10fa 0x11fc095898b10de)) (q (w 0x136416e818b0082 0x13ac3788a6d099a 0x16a401a83b511da 0x14c03784370042) (w 0x287a020c0b90066 0x178415a807b10e6 0x274258843b092e 0x14c01080410002)))) (q (q (q (w 0xd43fd87a70fee 0xef4020c0330fae 0x23bc243876c80c7 0xbbc3fa83410f8a) (w 0x127c3a6840b0856 0x1364031808b0122 0x84029803511da 0x14e01987d700de)) (q (w 0x104029844f0001 0x843ea80330fae 0xbe41ba84948043 0x1a6c56885e509f6) (w 0x1645d640338986 0x1a7a020c91906fe 0xe7411584770b9a 0x266c3648d790ffe))) (q (q (w 0xcc2f18041109a 0x1ba44b1832906a2 0x130c258894d0d36 0xd401b84db0232) (w 0x49442387b10fea 0x8400480010742 0x840928831063e 0x1fcc15383588083)) (q (w 0x105c20788bf131a 0x2da445085c91b32 0x49408c80010202 0x130c568849b0e06) (w 0x2425886e900ba 0xa9c2c380a080a7 0x674525886710c6 0x43fd883f1312)))))) (q (q (q (q (q (w 0x24261869b024a 0xd4010804100a6 0x17243be884480a7 0x427780530066) (w 0x174517849b0de6 0x10400484b10dd2 0x1ad2029c0350042 0x14c41085c91442)) (q (w 0x1ffa029c0350082 0x366420481e509ea 0x1fcc06e85c9040a 0x24000811507ce) (w 0x275c081811f0246 0x19742a3816e80c7 0x1ae15385870b66 0x22fc03185c91b32))) (q (q (w 0x10409281230002 0x12a4315849b0e06 0xd425886e900ba 0x14c1b480210012) (w 0x1b6342896280c7 0x441f83fb12c5 0x1b4000406f8012 0x1b6261869b0012)) (q (w 0x1fcc2e4806b1089 0xda4031806f00da 0x1a6c374805d00a6 0x126c26184b10e06) (w 0x48c01a80090002 0x1060208021024a 0x14e0d68c070b6d 0x22ec031c4171195)))) (q (q (q (w 0x10bc27481070096 0x1c52035c0090002 0x1ac21e8ba3082e 0x2b441ba846708ca) (w 0x4261869b0bca 0x15642d2406d8012 0x126c37981ad0656 0x1be35c84c30d36)) (q (w 0x1ac2ac843d1745 0x2b4435c806f06aa 0x2400084c30d36 0xcc41aa806a80df) (w 0x1bc26a406b9922 0x143435e806f80d6 0x24000881b05f2 0x49442387b11062))) (q (q (w 0x12c451784c30d36 0x167c20b85a480e3 0xf041aa84770d42 0x143403ac42f035a) (w 0x1af402c8bee8123 0xca41bc837f05e2 0x46400480010122 0x1a6c24d86f3024a)) (q (w 0x1662588a2f0986 0x24623b82e10d45 0x1a6c24d86f300e9 0x18cc45e40758986) (w 0x211c3d8839900c6 0x105c207809080c7 0xf2417b80908127 0xc8c04988bd0222))))) (q (q (q (q (w 0x1d4197833700c6 0x402c84d9109a 0x49442389190232 0x130c568849b0de6) (w 0xd401b850d0012 0x105c33340598042 0x14c3074063910e 0x119403140539602)) (q (w 0x644029806388ce 0xda402c82a70fe2 0x130c381869b00e2 0x48c00480010936) (w 0xd401b88310082 0x49418f88470fea 0x16445b740538042 0x1a4c20b877e80b3))) (q (q (w 0x1c2c233846500b2 0x179c1538813043a 0x219c32786f30e06 0x67445f849b0952) (w 0x1fec42987b5107e 0x49401a80090002 0xfe2038c0210082 0x24e17c84e90886)) (q (w 0xf9c06e8205049d 0x14346cc809316d2 0x40408180cb0b92 0x47c0918001022a) (w 0x1c40298041011e 0x8400484c315a2 0x1ac19982fc8127 0x28bc261869b09de)))) (q (q (q (w 0x2400083a30962 0x130c34d806e80d7 0x217c2588a2f10ea 0x17244138ca90d7a) (w 0x28bc00480010a1a 0x1054409406f8962 0x1ac19140a1854e 0x1ae261869b035a)) (q (w 0x12dc03580a10fdd 0x24c03784a90bce 0x84020805300e2 0x16434940a1806a) (w 0x221c3f78417054e 0x284233846500da 0x1c0c379864f0002 0x14c049806f0936))) (q (q (w 0x1c428688750082 0x8400484b1145e 0x139c4724041806a 0x126c379804100df) (w 0xce43b1404180e2 0x48c08a85c90e82 0x1040108053023e 0x1a6c34281ac8143)) (q (w 0x48c00080630986 0x1bc1b48009024a 0x1c404980410142 0x106010849b0de6) (w 0x19842fb83c5110d 0x2062031c38b070e 0x172442280630672 0x1ebc41d82170eaa))))))) (q (q (q (q (q (q (w 0x46408a80410fe6 0x14c0108125023e 0x94176404180e2 0x102c05a81cf031a) (w 0xcf41fa80270436 0x11641cc8d3d0bc6 0xb3416282c70296 0x24000811502e2)) (q (w 0x221409784c315a2 0x9608080b91232 0x18f42b784110181 0x1bcc2c386971336) (w 0x1ba4517849b0e06 0x7c03185e30962 0xdc3d88847004a 0x9e08c8125086e))) (q (q (w 0x14e51184d90af5 0x24641d98ab905d9 0x16d42c2805280df 0x1174153849b0e06) (w 0x273c013806f08ae 0x7c03185e30172 0xdc3d88847004a 0x9608c8125086e)) (q (w 0xfe402583870749 0x179400480010226 0x9e1c584c315a2 0xca4462812908a9) (w 0x9c045810709d2 0x1ec448c812f022a 0x49408c8171108e 0x24000803705f2)))) (q (q (q (w 0x1ae428e84d480a7 0xe1c5a9855914fe 0xfc1cc8455003a 0x45408988bb07f2) (w 0x4bc2618ad10bca 0x12c451786bd1232 0x1be004800105f2 0x1ae42ce833509a9)) (q (w 0x3fc20785590ce2 0x41c04c84e9070e 0x1af4266805300de 0x1bcc000881b05f2) (w 0x28bc2618ad10936 0x1ec401b80090962 0xd43fa8025108e 0x84092811902e2))) (q (q (w 0xa8c38e40538082 0xb428687f10dc6 0x307c10f82250bda 0x21cc6a682630226) (w 0x5b40a987e1013a 0x400f805306d2 0x179424d86f30246 0x2425885e10986)) (q (w 0x9442387b1006e 0x8402081250fea 0x16743834053806a 0x44c1fc804b00fe) (w 0x18a037cad10bca 0x211c3d880370232 0x171c0894063824a 0x2746a682250c2e))))) (q (q (q (q (w 0x18c2f1816d0fc2 0x14c15386410fe2 0x1fd43d88847004a 0x10dc09281230002) (w 0x178426185e50082 0xd401080090962 0xfa431b84e8804b 0x40c2e48867104e)) (q (w 0x2400080350172 0x11a029c0410042 0x21ac01382eb0116 0xfa4654847f1216) (w 0x219c42f87bb104e 0x28bc02080010b92 0xd401080090962 0xb9a013c02500a6))) (q (q (w 0x133407f80538816 0x219c4138ca90d7a 0x454013808f0b92 0x126c37980410002) (w 0x12c451784c315a2 0x9401a80210012 0x28c2a489de804f 0x30c36280590b66)) (q (w 0x1043fd82a7018e 0x126c38186f30c9e 0x18e0138587006a 0x408a80531175) (w 0x103c1ac40718012 0x1fbc32e82a7082e 0x4040318071103a 0x1c0c21b81250002)))) (q (q (q (w 0x46404480090936 0x161c0208021004a 0x23fc4314063804e 0x16cc2f487f10a7a) (w 0x126c38187fb054e 0x9c2c3803509b6 0x1bcc2c388e500c6 0xfd2031c0270936)) (q (w 0x115c1cc807180a6 0x408a80b90202 0x1ba03fc47f0012 0x130c2f2811306e6) (w 0x8ba037c2a70c82 0x1bc04e809916e2 0x1b1402c807f0c82 0x214c3da8821054e))) (q (q (w 0x193c21b80010ff6 0x2b4424d87030de6 0x22401a80090986 0x18c01380210232) (w 0xfda031c0250082 0x102c4bc405380a6 0x13a419482e708aa 0x45417c8053020e)) (q (w 0x130c56880090002 0x15433a405388fe 0x1fc40c8862d040a 0x14c34487ef054e) (w 0x193c013806300fe 0x2242618ad10936 0x10401080250232 0x2b5c4e78396804f)))))) (q (q (q (q (q (w 0x22423f86d11ac6 0x7a417340538232 0x94044802700a6 0x8408c8035022a) (w 0x83416a40218082 0x9e0ab8786804b 0x1de2020cbdb0969 0x1482031c91701ea)) (q (w 0x2e241c1406f8206 0x2864b684248127 0x99a051c14508d5 0x12c42f084351946) (w 0x1442e885ea8153 0x1ae42698a8e80a3 0xc3c236836b05f2 0x24dc1c4841310fe))) (q (q (w 0x33fc54740af8986 0x12c437485730732 0x21e18b80868163 0x89c689808b01d5) (w 0x28bc2548add132e 0x2fc205dc4b10dd2 0x1e2c3cd89970bbe 0x30e0d580dc8183)) (q (w 0x372062c17301b9 0x5dc06e405b80b6 0x32e0b480dc818f 0x37206ac1ef01b9) (w 0x5d406e40eb83ee 0x3f60f580dc81eb 0x37207fc21301b9 0x223c06e410b8422)))) (q (q (q (w 0x46e50980dc8223 0x372094c6ff01b9 0x30f406e412b97ca 0x4e60f680dc826b) (w 0x3720a2cbd501b9 0x240c06e414b988e 0x56e61680dc82a7 0x3720aec96501b9)) (q (w 0x35a406e41678306 0x5ae34880dc82d3 0x3720b7cced01b9 0xd8c06e4171940a) (w 0x5d60eb86f882e7 0x1c3a0bbc4c701b9 0x1f3c06e418383ae 0x62e58780dc8313))) (q (q (w 0x28f20c6c95f01b9 0x75c257419783ae 0x69e14980dc8333 0x6ba032c06501b9) (w 0x320406e41ab83ae 0x6be6ba80dc835b 0x3720dac24901b9 0x195c06e41bd8ba6)) (q (w 0x7164f880dc8383 0x3720e5c6d301b9 0x2c06e410d821a 0x2a605480dc8017) (w 0x372049c09301b9 0xf2c06e41cd885a 0x73e004800081bb 0x51a013c2f1004d))))) (q (q (q (q (w 0xe442d58209048a 0xb5401285a105a2 0x1bcc0e7841b083e 0x126c0c788870c9e) (w 0x1e6c28687970f0a 0x3620e9c0210f2a 0x1bcc10682090542 0x36624d80cd0876)) (q (w 0x19ac2c983c30b7d 0x75e30486050dda 0x1e820edc2a30542 0x7862e481dd8faa) (w 0x7a6010878b03a6 0x198402c83550d25 0x105c4b7864f0de6 0x221c25b849b081e))) (q (q (w 0xa9c3cd87970f0a 0x73c2e487a103d7 0x843c581d303d2 0x7a6226826083a7) (w 0x7b627384e10add 0x6dc0d1807701c9 0x984132802d0282 0x57c3d68907181a)) (q (w 0x30ba072c2050a72 0x1d9c3ca41a38042 0x74c030800103df 0x18461741f58806) (w 0x1e2a0fac1f503a6 0x74c03081e183c2 0x4fc4a341f583ea 0x303415182a102fa)))) (q (q (q (w 0x12a456e843b019a 0x89c25886e903da 0x18141518286827f 0x123c0b186130ba2) (w 0x2b7404d85170b16 0x125c45184a1127e 0x58e11384b70952 0x13c43ca817d8826)) (q (w 0x1e143c581f5039e 0x7de0e980610f2e 0x27941f289eb1aed 0x73c25b849702c6) (w 0x1e2c11387970f0a 0x18427881f702c7 0x2aca0fac1f503a6 0x51c0ef85950056))) (q (q (w 0xa846068d67011a 0x2ac56e809b0546 0x89c2548497039e 0x1e143cb86e5040a) (w 0x74c03081f50f16 0x128456e81e8811b 0x6040aa41e98952 0x2d412889bd0303)) (q (w 0x1840468af683eb 0x843c5406183a6 0x7de1c6881c811b 0x4205850d0175) (w 0x1e6c3c581ef1152 0x1e5205dc0610042 0x73c01b8021031e 0x213205dc0bb03fb)))))))) (q (q (q (q (w 0x133c6c9420391ba 0x2ee2e480ba840f 0x5043d78dc30f55 0x1ba401080c08417) (w 0x2ee03080bb0962 0x30605d80350f15 0x2ec06084f1027d 0x1a62e48068827f)) (q (w 0xd43ca878502f9 0x7b40e780bb09e2 0x1ba409f8069044e 0xd40b1417d8962) (w 0x2ec278817d006b 0xd20b1c5cb027e 0x58c09f80bb09e2 0x2ee0a08282806b))) (q (q (w 0xee209fc6e50069 0x12246dd80f907a6 0x1a6034813e82c7 0xa8c04d81590511) (w 0xac52c87d10542 0x18c0cd8a5b0c36 0x1ba40f6862b0c1e 0x18425482270962)) (q (w 0x1a42e48205039e 0xd4254862b0176 0x193c6ad402b827e 0x30401580610936) (w 0x1b6c03787a080c7 0x4fc0318a5b0c36 0x89c254862b0056 0x3040ec80350182)))) (q (w 0x12a456e85e7027e 0x26fc293402b806a 0xae40ca85430fa2 0xe4413440358b52) (w 0x1e5c28680d880c7 0x16a4010879b0f0a 0x34c02b011a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1753174),(1,298108124922625970065864918171464591728667),(2,220454363217930),(4,1761313),(5,833264898251276334),(15,138553498501153),(16,1523743),(17,824251651280019604),(18,21475172384),(19,126999499169831),(21,12483190839),(24,58830448975883),(25,284757342565251230070105980959),(26,270908148134223579298380158208029327677314446739652636),(27,126458870415393),(28,101167351906350),(29,1058472921126355058),(30,117661637238967),(32,8671010169317278531698),(33,995374690136760351),(35,9298172435226025754657),(40,23575307996200166655909898),(41,69521536649076471536820255),(42,9731956782),(43,8634116637182481219617),(44,14021219025409400078389),(45,13892706350),(46,1666451723256750181),(48,15772106807),(49,37782916810090375245266978),(50,842252847998574622),(51,842273747042017394),(52,1139537162044629024),(53,38217617328557022269302265889866113050),(54,20771276769944605376220971471512789018),(56,846818997028947997464743002134),(57,86448526675461624815624211),(58,2515276312607666166769919591677978),(62,12012937238),(63,103371459598258596007370779),(64,10183021592041931055122),(65,56523960509000859153277068),(66,113809185431598),(67,2028461339082406276874237492133922),(68,1277980),(70,1523770),(71,10469916705),(72,307039356430458417006519058460),(73,932356184949768238),(74,1396163716931960857),(80,1035951073960312886),(81,513468638280433674),(83,579425459663894030720105799722),(84,53194765430097064021450774),(85,491568),(86,12214255649),(87,20771499893783521936185781961481338912),(88,66194370739048437453832234),(89,1908873),(91,11878760480),(93,20267261987),(94,409870999954382877),(95,10470162465),(97,129205167022126),(98,12282290222),(99,15503515694),(101,11342766126),(102,393248),(103,986406528108871734),(104,27202970916779489044348938),(106,96768433111086),(110,8634116660276856209454),(113,86446092236734625036361754),(114,792375328036014902455224950831),(116,7342497225312352008643822783447050),(117,93469629595694),(118,1053956124741918766),(119,1288047087694594070),(120,8043730759781446647841),(121,1612398074918076431),(122,127005875298350),(123,16617317566371968714784173382246326295),(125,2332729674414459505956166010355734),(126,97318255845422),(127,97318121644078),(130,563013182521401386),(132,129207717257262),(133,97318390079534),(134,15975627990661530378262),(135,1288047087694594062),(136,113813010653230),(137,1288046537603203086),(139,10551785325185745502233),(141,93469830922286),(142,86441110935733452277014553),(144,436899197472727065),(147,10470228001),(148,8375664079362954739758),(149,1040428282355720238),(150,10201727009),(151,15033630753),(154,11812552750),(156,93469830946862),(158,916151799441246122774821748752),(161,10552469940500571619359),(162,8670987648019868377134),(163,14905419600110310195234),(164,7859263348731836309649),(165,100617260572718),(166,68010010345069779467100183),(167,8670811987840976789619),(168,10551947481160811274251),(169,1058448727910498350),(170,12081004712),(173,118209782366254),(174,11812397102),(176,3689785710088743690274),(177,626463856463079548295373340787),(178,8302021233648617103513),(179,128104447197230),(180,96768365805614),(181,127008761110574),(182,123159195344929),(183,113810863341614),(184,842268247806033966),(185,6936818037214422122542),(186,1053945129088532527),(187,127005405356078),(189,1950106471098482719),(191,127006882013353),(192,101716906573991),(193,8633846428353745231919),(194,8080110801279542091798),(196,127558852730926),(197,1058449279075696686),(198,1058448728715903022),(199,6913007703),(201,9298086838244058259503),(203,8633923006042299793455),(204,128654740119599),(206,139103656788064),(207,2140029502325308669962),(208,111834936455214295537082418),(209,15034073274),(210,102815948431406),(211,851283145722650670),(213,70729097265501268687601711),(214,96768365830190),(215,1135036313881763886),(216,9297978731510895181878),(218,76170997447703980284264494),(221,15532676472404940611606),(222,113811265994798),(223,2211005499581924213504224828604426),(224,69823841746828046554710062),(225,824221406119321626),(226,13892927534),(227,130307833036971),(229,13356483120601479602222),(230,129204227285038),(231,704545),(232,1135036313881780394),(233,1884346),(234,916146359718112981084990226462),(235,255926110645628518909796914346370866223997352501641250),(237,255926110645628518909796914346370866224002301310599202),(238,138542424784926),(240,123707540635678),(244,1017876193854545958),(245,1035896639610904606),(247,123151141044254),(248,824258247879999602),(249,1058448728111824942),(250,65288709626221914680901768),(251,13825253473),(254,126458871103521),(256,170160293181962034983775773326484263157778),(257,128657894522986),(259,8486430078658732122209),(261,109415830383344830013825059),(266,842268248410013742),(268,463909248217505814),(269,1695895),(273,911161651830849962805396103202),(280,11289920815357093109778),(283,102816485367922),(284,102816619585650),(285,7261870192064704909931283600498710),(286,100067639189619),(287,197370726645808),(291,115461137539186),(293,544750443698991235197847158899),(296,7969808679346279465096),(297,15503843374),(298,15503999022),(299,138554908508349),(301,53199119357155449502834830),(308,37782916810078830373175330),(311,1693492013792387102),(314,8338910223695779127410),(325,8338910223690879131670),(326,123707273224246),(340,1017933926738837618),(341,14351814606019314769930),(348,2515266397298923014271456770277404),(350,8080110801281085603871),(357,247723820579020825),(361,175933269327904),(363,1441220603456782365),(364,69520835506110756309753871),(365,1058448727105191982),(371,1013430327178428573),(374,14228750536),(377,37783175096029308653264927),(386,129208120172658),(387,2332724721747608004249684594130975),(400,15638143153),(401,50583642456090),(412,1013423726350508177),(415,1013393482733314071),(419,1548320),(423,199018786078797),(425,1062978719843835950),(427,47832447107103),(432,1053962164874338334),(434,1135031362992357490),(435,1630431714076123171),(442,856757880895007686586643243027),(443,1504245711217672206),(446,113812741644303),(459,123709622419609),(461,4612167953621134778447),(467,253969),(470,93698650796019503876988959),(471,1040449723436286066),(472,118211795902578),(473,120410819158130),(474,120410953375858),(476,117661972979827),(478,17594266632214),(479,8523382164185217736858),(487,12765664863547799822362),(492,21476286496),(493,623992510004023364042332168222),(494,65289927079803383096459400),(501,12618090910408166268950),(502,117659959230487),(505,1558296054712647754),(506,1540279456911474710),(508,1540278906820018198),(512,470998320466051795553780915749505871372314),(524,1540278906014588953),(526,9298212975317508284491),(529,1013430326775996573),(530,126456051728438),(535,1558295504352788506),(537,981902378457251939),(541,491552),(544,1017933376915914866),(546,216190376380383246),(547,121510733349021),(548,53332488683552),(549,8389550168),(551,391843406298734618),(553,24696889392),(557,986405979695562867),(560,7600878292668978028559),(561,139103053611165),(578,6937391256114866212516770131591240),(581,8634062632476034154611),(587,3691397142),(588,47832447205401),(589,413),(592,950360),(594,950376),(595,10551893412126692425745),(596,432),(600,420),(601,563008783400951850),(602,1058472920589369458),(603,416),(609,428),(610,109412398879115155631464527),(617,194621209362531),(619,129208120270962),(620,15705358563),(621,15436898419),(622,15705333875),(623,842273747646120104),(628,463918595677175822),(633,76472638732920062094139546),(639,2028456387322359838346022978994186),(644,11141234720),(647,123709890822301),(652,424),(653,15638003880),(655,1450016),(657,32342566095827116572925966),(663,11437445244293988343833),(668,21475328047),(674,8301854571868054609943),(678,8265105228602035347534),(680,1134986279256711183),(681,8744810645413869043827),(682,120410952818802),(684,1824012830639841356),(688,13892329561),(690,7343088965789655503642497999257626),(699,134704335839346),(700,124808731189362),(701,134155586912370),(702,134155586650226),(703,134154512908402),(704,103916399558813),(705,124258908258418),(715,102816619053134),(716,127008761110678),(717,76473265944736565080514675),(723,21475221536),(734,113259898847265),(737,1139532214310420634),(742,213857293451274),(748,1747451636638908488),(749,1837523629186318408),(750,15089887040847405711394),(751,138546317778974),(752,3449143),(753,123159127375905),(754,3514655),(756,68727195131964),(758,23575750736072334194630666),(760,3449113),(761,1769969634775760968),(764,47834259308566),(765,199018853261347),(767,3547423),(771,14647165183078376472610),(773,4612176968516769316898),(774,3187043),(775,128657893703713),(780,1824007879146070043),(785,13892329504),(789,3547439),(802,13355924648405873582125),(803,30225322453892447099748362),(806,16443400371),(810,68727195140173),(812,3547457),(813,842274297670320242),(820,139102851383329),(825,10551929453568162258970),(826,11409670193),(828,3481935),(829,3514703),(830,1072090531616993042836687675421),(832,100617260679191),(843,15772377295),(845,3514715),(850,396364600662482975),(852,8302021239699286474866),(854,8523287577596651708530),(855,14430101550),(856,10551893420373029634070),(857,842270989470662687),(859,123159127531553),(862,196819494387782),(863,68727262109773),(866,175930249535529),(867,116004315774998),(869,3416427),(870,1135031365609906290),(871,3481963),(872,1035907085977788447),(881,13873626950668336824372),(882,385056),(883,13892903054),(884,3449203),(885,12148154512),(888,990912328974418034),(894,409868250168680467),(902,12282306713),(906,247615514018881117783834509330),(908,517972787932512298),(911,247723820377620494),(913,23576820701280601104318479),(915,61057653792546199668441134),(924,1135031365341429874),(927,940943845724080294949532033122),(942,9663938590),(948,8388870173),(953,10469253151),(954,26391433527334),(957,981902929555538035),(959,720969),(982,463901001410535438),(988,1441290431706300446),(991,119861331779699),(993,1013428126947156118),(994,68725987016733),(998,8670960626971792859293),(1000,166029410254886),(1023,563013181917323351),(1042,12765556771658379026443),(1044,886435798775263908915116195919),(1047,13208904697946609213470),(1048,123159932780577),(1057,127008761127078),(1076,1017928977057505394),(1078,1017933926604423282),(1083,1135031365140103282),(1085,32342123373969347006685210),(1087,1585320401323089952),(1088,3383583),(1089,842273746773524594),(1090,15033663521),(1091,843864),(1092,126458870440032),(1102,118761685901510),(1105,852056),(1108,720928),(1112,119861197004915),(1113,124259109585010),(1121,96768164479022),(1123,113261912653878),(1126,128652524994609),(1129,3481959),(1131,127008761307334),(1132,109417084888092659004588074),(1134,128656685744225),(1138,25233883239),(1149,120411020517490),(1150,1099002568590942322),(1155,11142297321521979711530),(1157,13208386729563971575887),(1158,13892116495),(1160,1099002566443196530),(1161,1139531116678127770),(1163,11142315338119512449038),(1164,15033565217),(1166,15089999657227509891106),(1167,108202661326189092844003375),(1168,202317387653161),(1171,12027750056905287458855),(1176,1139513522008596634),(1181,17044175241230),(1182,76170960554222431746990194),(1186,1139531116141191322),(1188,3481903),(1189,25841073651726),(1193,3383607),(1194,1950106471098531871),(1196,15034073232),(1198,3449175),(1201,12765664862997775466522),(1207,3416445),(1211,1135006073687965820),(1216,3416411),(1222,103367400792108542871592982),(1229,8634112177563386011744),(1231,1135031363462160498),(1232,8634062633025789968498),(1233,1441281085924556832),(1235,15532671977602480005158),(1236,842273747041992818),(1237,1540278906819698713),(1238,6936818044912748806259),(1239,134702389682291),(1249,8486484158686758821927),(1250,63779392602162),(1255,14698537165),(1256,846779546565034098),(1257,102816753819802),(1258,522480784801194034),(1260,856725237389638826925274415130),(1261,7505070978810781986970028349177906),(1262,792721505616273550),(1263,3652689537967054798858),(1264,206715904262229),(1266,3416435),(1268,486447589735653418),(1269,1666400589322010674),(1271,842273197286178931),(1274,8634112118189757710366),(1279,102816619290738),(1286,68727262240828),(1287,2312442300355490579888528234397719),(1291,109413957820530),(1292,34458075469070690897117216),(1293,927841582420713487),(1296,1135020363647705166),(1298,65894353303266140340469810),(1299,1711436585058926652),(1303,3449191),(1304,70730646877534465519370282),(1307,14430126247),(1309,202317388120111),(1319,13872933445806295253082),(1320,70729761325728686972256298),(1322,1612351895698726950),(1326,1139531114798792861),(1327,104576695564619044209549341),(1331,115460667228248),(1336,517963990832963606),(1337,119311374639219),(1341,56826525286097205461726660409856114698),(1342,129207783759947),(1344,175930249314333),(1348,343),(1351,58830449360938),(1355,206715166138455),(1366,102816485294234),(1372,13893181585),(1380,1139531114798727325),(1384,3514711),(1387,1013430876934185105),(1388,1139531115805499549),(1389,12322780866295170981919),(1390,3547447),(1391,11141234737),(1398,2028466291749552967052931537059858),(1403,129208119345182),(1404,13577938674006167519262),(1412,1396163716932059167),(1418,1053962173465305230),(1429,130305953980587),(1433,311),(1439,1711436585595920476),(1448,25233760344),(1451,1630361895557636173),(1453,13208904702351903080478),(1454,127008761258150),(1473,1693479918761836640),(1474,206723622010910),(1478,4612212995665527406632),(1481,9664077854),(1482,1558295504352813130),(1487,1008919572671488015),(1498,1035927976699158551),(1500,9335115471769533120691),(1504,30226318708691662164000839),(1505,1540347076943732758),(1507,1842027226665984034),(1508,10551929453568162258958),(1509,13893181582),(1512,103371644007166285533864018),(1513,15503843473),(1529,1135033557250302054),(1531,118761685827751),(1532,16979820577),(1533,981863889644036127),(1541,83568857112606),(1544,9298217483319410770074),(1547,206716575572072),(1549,8634112154473641828406),(1551,8486511180284925698087),(1557,8486511180283784847399),(1559,15034073118),(1560,13208386729563971313711),(1561,123159128227894),(1563,13825220638),(1570,9664323614),(1577,127004733890631),(1585,119860592648282),(1588,224308023312483),(1590,1053962723422486682),(1598,128651249950750),(1602,202317388111920),(1603,202317388111919),(1609,990912328639144093),(1610,15638143144),(1612,13355929156955920621615),(1623,138553901154409),(1629,128658296356969),(1631,13355924648408021327914),(1648,990912328102273181),(1661,1135036313881682090),(1672,851283145185796126),(1680,1053941280395296874),(1681,927840490828922958),(1682,8486430115490425069607),(1685,8265123242997524987979),(1691,963870386016215063),(1694,1008905284121591904),(1695,1035926881885814886),(1701,100949106358957323512569887),(1702,1396163716931960863),(1713,126454038577185),(1721,127008761233577),(1726,108203104088588605979025455),(1732,1396214296614461471),(1734,981883686357368922),(1735,1135035762783133774),(1737,126457662455905),(1751,9298212923639857995875),(1757,1139531116342124698),(1761,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563694 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c3ca818f0f35 0x1a60fe806880df 0x1e544548561186d 0x13340f440c18042) (w 0x2b7c0c881570a4e 0x12dc365855d0cea 0x3640ed80aa81b3 0x13c42d48369010a)) (q (w 0x145c28a84c315a2 0x2a5c2098c370942 0x24643ca87850f2e 0x183c24d86f3039e) (w 0x3040158069011a 0x191206cc02100c2 0x180c306860709a6 0x14540eb413f8c02))) (q (q (w 0x104c54b8b510942 0x130c568849b0de6 0x156453d81be82fb 0x14544938541005e) (w 0x134c3718c990a56 0x51c35d866f0dde 0x1bcc0be88470bba 0x12dc36584c315a2)) (q (w 0x1f440ac8205122e 0xa84254862b0336 0x126c32785390546 0x191c24c813282fb) (w 0x1341c68847027e 0xa84151817d071e 0x14e448b8159054a 0x16a405d82050fa2)))) (q (q (q (w 0x126c32781cf09e2 0x12dc36584a90c56 0x23406c860f0336 0x30401580690042) (w 0xae2e485cb00c2 0x772013c0270831 0x136046802b0042 0x2d5c2ac877f0bb5)) (q (w 0x2f1c0a383c9171a 0x289c2788209141a 0x1ee436282a700b2 0x1e143cb87a103d6) (w 0x1b2c04680210f3a 0x1bcc32784b712de 0x18402681cf0936 0x7fc507402b8056))) (q (q (w 0x33413082650562 0x2b7424d864f05a2 0x9c04a404d8952 0x130c56884a915ba) (w 0x843118794804f 0x1640b680ac80b3 0x843c440598056 0x1a608480618056)) (q (w 0x3b4030405980b2 0x172457c405980b2 0x162046c50d1726 0x17243dc40958dca) (w 0x84102816d0183 0x16404a849b0c9e 0xcbc294405980c2 0x25602c81a280c3))))) (q (q (q (q (w 0x14344858a210949 0x221a06cc51911a6 0x840f040ed9816 0x8140604133812a) (w 0x126c32780690183 0x372034c0950042 0x4cc01580ad00aa 0x1a424d864f0182)) (q (w 0x31140e98021012a 0x8601080590f1e 0x30c0e2402b84fa 0x22144d140598042) (w 0x126c32780c31592 0x24a034c5cb0042 0x84061834300b6 0x25602a89588127))) (q (q (w 0x251432685530b89 0xb0c52e84891b76 0x2272060c02101a6 0x166c22e84490816) (w 0x13cc21d829f0532 0x21fa06ec0211226 0x44d785c508ba 0x3741a380210532)) (q (w 0x126c35589450aa6 0x1c8c38c40dd8042 0x1f9c3f48099072a 0x19cc08783bd0f4a) (w 0x2e4357800103de 0x17fc0c8836901ba 0x2f0204cc0690952 0xd3c35e8589062e)))) (q (q (q (w 0x266c5c1888702f6 0x1e544258847109a 0x1bcc1b480990fc2 0x146436788d30936) (w 0x2ee204cc0690952 0x29742448dbb1656 0x8406982c315b2 0x8742e1845881bb)) (q (w 0x8454780b10652 0x1acc3c74133840e 0x234c52a838d0042 0x4cc14a8d930a32) (w 0x21a099c0210322 0x13dc2c585890566 0x941688887069e 0x1ec4444899b1706))) (q (q (w 0x224099884b108e 0x193c04c820301ba 0x1b3c469849b0de6 0x372043c0690a32) (w 0x1a404388850182 0x2b2444282d2810f 0x8424d864f010e 0x21ac65d8c16810f)) (q (w 0x172a04cc49b0de6 0x27bc0104087810e 0x4ce08287a08183 0x8209fc4cf10cd) (w 0x8dc01041478466 0x5f615d802082f7 0x820c7c1a90041 0x34c01040c38186)))))) (q (q (q (q (q (w 0x65614a802081a7 0x820cdc2970041 0xa6401041a38536 0x6fe16180208353) (w 0x8c20e9c29d0041 0x8e401041d78056 0x6960d2802083b3 0x820edc2910041)) (q (w 0x21a401041dd857e 0x7a6441802083c3 0x82094c1290041 0xac0cf41eb9822) (w 0x5160a28020833f 0x820a9c1530041 0x324c01041ed842a 0x7fe564802083fb))) (q (q (w 0x82106c9d30041 0x1c9c010421189be 0x85648880208427 0x8210bc65b0041) (w 0xac15c421f927a 0x34601580d0844b 0x820b8c1710041 0x267c01042279a22)) (q (w 0x5ce0b980208453 0x820bac1750041 0x26a4010422b99c2 0x8be4d68020845b) (w 0x820c5c18b0041 0x1604010418d831a 0x65e0cb80208463 0x82119c02b1431)))) (q (q (q (w 0x2744010423586a6 0x7ce0f98020846f 0x8211cc9a30041 0x297401042498b2e) (w 0x69e0d38020849b 0x82127c02b0cf9 0x285c010425993fe 0x196032802084bb)) (q (w 0x8212fc6ad0041 0x6bc01041ab8356 0x6d60da8020835f 0x82133c2750041) (w 0x1cfc010403d807a 0x7060e0802084e3 0x8213acaad0041 0x108c010424b8496))) (q (q (w 0x9f63e6802084f7 0x8213fc3ad0041 0xb6c010406780ce 0x53e0a780208503) (w 0x82074c02b01d1 0x20c01042839262 0x8635980208107 0xd2001c02b0005)) (q (w 0xac02640358056 0x13608d81548057 0x1dc03c8c1b0ae5 0x7b40264077812e) (w 0xb40cf404d84ea 0x71c2bb85c480f3 0x93424489451b76 0x2b7a08dc0d3037e))))) (q (q (q (q (w 0x1bc20e3c157010a 0x2820f6c8fd0b76 0x7b60f68001057a 0xaa400086730141) (w 0x13640f680b9032a 0x2050c4a90bfe 0x1ddc2c2824f11fa 0x2840f6c7e11706)) (q (w 0x1bcc254811b09b2 0xabc0b040a18936 0x10ec3b280cd0836 0x1e143cb87951152) (w 0x1a4043811b0142 0x6544d040a18b96 0x6140f641618552 0x30cc0f786f3013a))) (q (q (w 0x616000849b0952 0x6120d6c0ff0359 0x21c050816101ba 0x1e7206ec06909b2) (w 0x1e5c3c787a1015e 0x2be0c88437057a 0x206c42880030ce5 0x2bc3ca884b0f62)) (q (w 0x42548c330bfe 0x28406e84d902c2 0x714001c069010e 0x2be02d804c8143) (w 0x2e0a06ec8e51041 0x126c37980dd071a 0x61426c88fd0b0a 0x284043806909b2)))) (q (q (q (w 0x1b3206ec00303fe 0x374043806909b2 0x61614f82d081bb 0x7b624d864f0346) (w 0x7b405c8673185d 0x42548c330bfe 0xe00180a101ba 0x172c047811b03fd)) (q (w 0x2860348003010e 0x1b1a06ec0d30111 0x19417c8c6d013a 0x246401b85e301a6) (w 0x2b40e78087011e 0xe050800300d2 0x15ca043c6af0079 0x56c1cc821d040e))) (q (q (w 0x12c4374848b18da 0x22c1de8c368143 0x28405c819504e6 0x922050c0c50406) (w 0x2c2050c0a1071a 0x20ac0ad821d032a 0x212c0c8899b1216 0x46e28c88d3109a)) (q (w 0xe6441589ab0ead 0x7640f081610296 0x206c2618ad10236 0x136404380a10f2a) (w 0x1d72050c00300d2 0x17fc01f8055021e 0x254075411b8952 0xc05081c5018a))))))) (q (q (q (q (q (q (w 0x221412685ca812b 0x52e0c881c48143 0x133c48580b10bc6 0x183c050821d03b2) (w 0x1464469888501a6 0xc04a8037039e 0x273c176400380d2 0x2a2034c05b1796)) (q (w 0x36bc4334095813a 0x2dc0d340a18b0e 0x2de0cd81d3053e 0x8d20d3c0c501a9) (w 0x78626d818b0b82 0x6f602d86e70379 0x118c12541ff8a3e 0x7fc08a8885037e))) (q (q (w 0x7840de80fd162a 0x7ba07ec1c50006 0x2560008c33012a 0x645fb87bf146d) (w 0x25445888c303c3 0x3f41a381a9043a 0x12a432c83d90006 0xdc6e18830812b)) (q (w 0x64404a860f0bc6 0x3f40a285190d9e 0x10ea04ac00309b6 0x68c14f81bf110a) (w 0x1f9a04ac09501fb 0x172a103ca5504c2 0x4143f54095812a 0x1a9421242358fce)))) (q (q (q (w 0xbc418680010826 0x16c0d683810eba 0x5ca126c34702e6 0x221448c81bf035a) (w 0x3340e38734849f 0x211c3d883a70466 0x93c12687e10f2a 0x3dc08641c7812a)) (q (w 0x1ca439987370e5e 0x12a40d6875d0e4a 0xd1c0b983950196 0x71c04a80030726) (w 0x277a065c1c70d6e 0x54437e8025048a 0x12a42ff86590876 0x1bcc5c1824f004b))) (q (q (w 0x27a4547849b0a86 0x206c42688391a56 0x64406180cb0f2a 0x3f40e380950006) (w 0x27421240958b96 0xef435780010826 0x7bc35780008197 0x32e04a80b90196)) (q (w 0x274352890d0225 0x73c056806f0826 0x2e425485ff0196 0x157c06640cb812a) (w 0xfc0f080ea81ef 0x17fc200810f0002 0x3f6261869b0952 0x43625486590471))))) (q (q (q (q (w 0xaac2f6832d0bb1 0x14a4454802f0836 0x1b3c07b80970bf6 0xbe1ca83930a32) (w 0x25c017820900f1 0xef40878c33019a 0x30dc0fb84a90bfe 0x2e408680cb0406)) (q (w 0x20a440c402f812a 0x136c1d0814500f3 0x32c35b802e812f 0xfc0798380805f) (w 0x14642ff88d3021e 0x212c3ca80b90952 0x942065c02f012a 0xe0444380170816))) (q (q (w 0x5c400e81ad1a7a 0x4540978919010a 0x216017884b0196 0x2e0c104802501d1) (w 0x1bcc36782d502a2 0x146437e86590bfe 0x213469584a90936 0x54a012c81b1072)) (q (w 0x43c27c803f02ae 0x12a428c85ff11a6 0x2e40128145099a 0x34f2012c8891096) (w 0x7cc0cd84db02f6 0x32e0618145039a 0x32c4268d2b00e9 0x246408c81bf00aa)))) (q (q (q (w 0x1e5405c85a9110a 0x1d60e78839108e 0x2144036803300d5 0x206c01281cf00ea) (w 0x1ec44448839010a 0xbc3ca884b108e 0x9600180950172 0x512017cd8f1461)) (q (w 0x21c012406b89b6 0xc26d814500db 0x8b403380d680eb 0x9400180c300ea) (w 0x216052877a80eb 0xe3440b8413060d 0x82c35e82f1010a 0x146436788d3099e))) (q (q (w 0x23746318d9303ee 0x242c2f14085986e 0x2140e7860f006e 0x94001851911a6) (w 0x3a2042c06d00ea 0xcc0e786fd02a2 0x21344cd8d2b1036 0x212c42387b11072)) (q (w 0x17fc36780850f2a 0x1d403684a90a32 0x56c133406d8006 0x1d426c806d03b2) (w 0x4d2001c0250006 0x1c645f940258392 0x146436780990a52 0xdfc0c883290b92)))))) (q (q (q (q (q (w 0xc049805b0182 0x2c44f5813e80db 0xb4414f81a9043a 0x1ba424d864f0132) (w 0x31b41cc85c90962 0x1b406081910186 0x1724366406d8006 0x11e41d9845680eb)) (q (w 0x1a60018069010b 0x24e00183b50d51 0x6d40d7857904f5 0x172400880d50392) (w 0x30c140818d0316 0x95c2be40118006 0x136404281a9012b 0x1b400180110b92))) (q (q (w 0x55428f8168810b 0x1b40d2808502f6 0x2c65e488c6810b 0x15426185e50eba) (w 0x404280cb807e 0x21603680690126 0x404280cb0099 0x1b603680690126)) (q (w 0x21626d85c9035d 0x1e72065c5c90005 0x2102074c79b0266 0x3ce41f8845020a) (w 0x2640538dc317e5 0x1b3c0c8802f01e6 0x1e4a053c0850a32 0x1e6c3ce878f1b86)))) (q (q (q (w 0x32c0ff80a681ef 0x29e0f6800300da 0x2c2089c21314a1 0x2c600084c30bca) (w 0xa343b582d70fd5 0xfc0ab88c28267 0x1faa09fcbc912aa 0x252089c7df0226)) (q (w 0x4c0a6415183b6 0xc0ae81690152 0x5cc0d4821d0226 0x64439c83b102a2) (w 0x136406581ff0696 0x29e03680a70186 0x12a426185e5027d 0x64405381130002))) (q (q (w 0x1b40ff834b0196 0x31f44f440a78186 0x1e743d0878f0f26 0x2a428f80a68153) (w 0x64403680cb03fe 0x297c3ed406d8186 0xa343f4876b0fd6 0x1b40f640a78fbe)) (q (w 0x44e11a87e880db 0x44c26185e50285 0x32c07481910186 0x4fe061819100da) (w 0x154439e81050e75 0x7409d83dc820b 0x22c19f842b020a 0x179408783bd094e))))) (q (q (q (q (w 0x3a433980010986 0x17942e48113005e 0xc069801d8986 0x4fc03681910172) (w 0x8410341058186 0x3cc01780990aca 0x234c2548add0b92 0x3dc05c84c30d36)) (q (w 0x4fc08285190d9e 0xc0c880c3032a 0x32c67d402180da 0x712082c4db026a) (w 0x6c43f4413f8042 0x37c08b80808287 0x6dc0dc814301c2 0xb42e6819f0bde))) (q (q (w 0x8bc120801d0282 0x43c1de8077030a 0x17d432780b90006 0x1ba426185e50936) (w 0x84082813f0962 0x1b406980cb0112 0x126c37980cb04de 0x1de0428002803b)) (q (w 0x3f200cc01901d5 0x8403680b900d6 0x32c137801d027e 0x118200ec49b0de6) (w 0x8fa010c10f0ce6 0x1e6c41787a10a1a 0xfb409d89dc80d7 0x401080ef00aa)))) (q (q (q (w 0x1e8454087648043 0x840fc81328103 0x1724010c0810ce6 0x130c25485e50cb2) (w 0x2e400181610002 0x7fc08684d9003a 0x4ca040c06d01a6 0x12a41de8659013a)) (q (w 0x405c813503f2 0x136403a80810b92 0xc036801d021a 0x1e843b4876480eb) (w 0x1b406985c900ea 0x9441b240758006 0x1f0c09b800d0b92 0xef4045833f0856))) (q (q (w 0x1e4c1b0842e801b 0xe64146800d0f1e 0x130c34d858301ae 0x29a006c1950172) (w 0x1a6c2f286730b92 0x2a2040c0010986 0x3404081910b92 0x43403a801d09b2)) (q (w 0xc03680b903fe 0x21604a819a801b 0x29c19f80190f85 0x43c045803f0b92) (w 0x1a6c2f28003077a 0x3403680b90986 0x3608681ff00ea 0xe642bd85851709)))))))) (q (q (q (q (q (q (q (w 0x1e3c3c98361085e 0x1a6c26c801d001a 0x1d424d86f30986 0x7fc086806d0172) (w 0x2d6c0ab8508801b 0x1e3c1b084e9007e 0x3400080810f36 0x43403a851911a6)) (q (w 0xc03680b903fe 0x66069808e801b 0x4600680770022 0x7610e84970159) (w 0x2743c780651889 0x73c0c680af003a 0x76061800d015a 0xfc0a981571a99))) (q (q (w 0x2e4254893b15ba 0x1ac05681cf013a 0x17240a284cd039e 0x7402c813503f2) (w 0x3400180c30022 0x7610d80468023 0x73c074827f0bd1 0x2b7400e814b008f)) (q (w 0x2b44e780990952 0xbc402d8380803b 0x2741d08ad107f2 0x73c07480f30986) (w 0x7402cc191015a 0xc00680110b92 0x1ae58481d4803b 0x2b5a00ec01d0389)))) (q (q (q (w 0x2fc1cb811108a2 0xc4e780d3024e 0x1b402c81c480db 0x342e48011003a) (w 0xf7c43b401d8006 0x4b407880f90af6 0x61c07f80170a1e 0x6f40aa8381162a)) (q (w 0x11040bd81db00b6 0x2bc03481a5011e 0x4426c8009022a 0x74001800d0b92) (w 0x11040ca81c4802f 0x7400b808f01a6 0x4426c800d0012 0x34004848a802f))) (q (q (w 0x219a00ec011002e 0x3cc6e1805985e6 0x3dc2e48099005e 0x1b3c00681cf0006) (w 0x7400880170a32 0x74c10e806a80b7 0x73c00e805b0322 0x12a456e800d015a)) (q (w 0x7600884b10dd2 0x22405f811900c9 0xdcc410405b81a6 0x24ec2e4809901b2) (w 0x276404b809d0bf2 0x234c00e80b900b6 0xc26185190d36 0x3405681cf0012))))) (q (q (q (q (w 0x2f4200ec011002e 0xe64265840b1512 0x454001847f04f6 0x7400b808f039e) (w 0x1940464017801a 0x6b40aa40658f36 0x36242204069834a 0x126c56e86d900ca)) (q (w 0x2400180170952 0x136400680ad039e 0x1e3a006c01d0022 0x218a008c79b07b6) (w 0x3cc017898d00b2 0x348c2628976802f 0x766c68d3f1a42 0x16600681090005))) (q (q (w 0x2712035c0870019 0xe6410e85730142 0xc2e48c6d02b6 0x3404984b10dd2) (w 0x32c245822880db 0x1ac03684d9001a 0x2c01c406d80b2 0x22c40ad80a5028e)) (q (w 0xe6036800d018a 0x76411b88b302a1 0x16426c800d0072 0xcc10040398196) (w 0x404217838b083a 0x2b440e780170742 0x1b3c1b384c30d36 0x174079802f0a32)))) (q (q (q (w 0xd1c00bc4b10dd2 0x1d626c82670322 0x1d41ba81cf0875 0xbc07981a9053e) (w 0x130c34d8ad10bca 0x136400682670322 0x1de09e873080eb 0x3cc0e78375002d)) (q (w 0x1a6c56885e5005e 0x1d400840178986 0x32c01c84d904ce 0x164006806b00da) (w 0x8440d680768023 0x1ba41c78011043a 0xe4133802f0962 0x13640c881a50196))) (q (q (w 0x1b4006805900d6 0xbe00481ec8023 0xe607f810b0421 0x276c1c78077034e) (w 0x32c01781d3043a 0x4411684b10dd2 0x3402c806b00da 0x16c34083bc8023)) (q (w 0x440ca80b9018a 0x340c880cb01d2 0x56c006402f80b2 0x9ca036c011032a) (w 0x5c1de808b018a 0x3a4017806d00d6 0x440ca81910172 0x8a40658059001a)))))) (q (q (q (q (q (w 0x16426c800d0196 0x16c017c0b7002f 0x8c096406d8022 0x5f40ee801d0272) (w 0x45402c800d01ce 0x464044819b0022 0x1b4035802f00ca 0x1b6406580170006)) (q (w 0x16428c86cf0936 0x43c01f80ea8007 0x27d200ec4c30bca 0x31400e40238bbe) (w 0x8c00880170172 0x1640658003043a 0x27ac20e401d801a 0x1e44ed809712c6))) (q (q (w 0x7400481cf00b6 0x1ba4001821d00d6 0x1464258869b11a6 0x16400880b90986) (w 0x22cc04240038196 0x34065800303b2 0xe00b805909b2 0x954001400d84a6)) (q (w 0x5e0c6801189ba 0x233439784b30e65 0x7e40bb401d8e82 0xbe1a381a88047) (w 0x1d0439e82710039 0x644055820f00d2 0x1b3c24d8703053e 0xd94266818d0a32)))) (q (q (q (w 0x6a4047817d0506 0x74c0068017005e 0x460618010802f 0x57200ecb090fc1) (w 0xbe1d7831102fe 0x2c456e8b0908c1 0x25642e480a90952 0x27424b40598002)) (q (w 0x2b448c85c90152 0x31b4017800100b2 0x94c12a80690af2 0x76c008817b02e6) (w 0x87400181910186 0x166060802f802e 0x9601780250345 0x940aa851f0255))) (q (q (w 0xbc02c801702f6 0x4c0bf40258006 0x23c0ee81550256 0x5ec0d1804d004a) (w 0xc00b802f00b2 0x1d7401180cc802f 0x6240b38c948047 0x6a012c8fb0aaa)) (q (w 0x1794045810f007e 0x8c00dc4c3077a 0x31c0c483110166 0x8e00180170172) (w 0x4619844f03dd 0x5c05c85c90046 0x940014023801a 0x2cc00d80a8804b))))) (q (q (q (q (w 0x64406381890622 0x5c05c80250186 0x8c008800d0006 0x34c01085ca8037) (w 0x179405c80010046 0x6c25486590986 0x172a010c017001a 0x6c01080a90102)) (q (w 0x5c0c880b90046 0x32fa00dc00d0186 0x183c41885e30866 0x72a010c0090b92) (w 0x210442287330a7e 0xb3c15881d68047 0x14435862f04c6 0x8c1ba8367197e))) (q (q (w 0x7e446c804b008a 0x6442208129099a 0x2b442f280090006 0x2b7432c84c30d36) (w 0xfc28c86cf0952 0x6540e7809d1276 0x8405480b90186 0x64400685190d9e)) (q (w 0x5c00c80ad032a 0x1606180110036 0x2e4063811b01d5 0x360018005002e) (w 0x141c13c83210169 0x1c09686eb02fe 0x3ac02a800f0026 0x3408a8135018e)))) (q (q (q (w 0x2562002c0050006 0x70401c816f0212 0x3d426e80c301aa 0x1e001800502d6) (w 0x85c10682590015 0x64066400d81ea 0x91c28d82e5076e 0x2c56f825f0a0e)) (q (w 0x56c006825904ba 0x3d400381d9042e 0x7aa001c003000a 0x32bc6be400589b6) (w 0x1e3f5886710d6 0xa7c0df8bf90875 0x3637280028017 0x2e005823d0351))) (q (q (w 0x1f440f1890705b1 0x344a480ad040a 0x3e00186970a32 0x1e6c5da810301f5) (w 0x1f440f189071386 0x73c28c8949040a 0x2794004805d015a 0x1b94008c003096e)) (q (w 0x4e0c88003001e 0x2640898047000d 0x12c42f0851911a6 0x64400980030dca) (w 0x4e0f6800b8016 0xc09280e50339 0x3943cd4017815a 0x193c4a485e1002e))))))) (q (q (q (q (q (q (w 0xc24d85190962 0x17244444017815a 0xc092819d1afa 0x64618879a8033) (w 0x2b428c88d3002e 0x9a200bc0030026 0x2cfc490883f08ce 0x12dc4b78c8500a6)) (q (w 0x28ec444820508a6 0x126c36c80030a7e 0x88c4104019824a 0x1c29f801901b2) (w 0x114c13780050132 0x4c0e782050176 0x1b64379894911a6 0x2c00b849b0a32))) (q (q (w 0x6fc0b140058006 0x2e0c88274800f 0x78a009c15f0ee9 0x4a00bc5191292) (w 0x3c008400b8016 0x3400282750322 0x20c0c180c0801f 0x1b4408c8d630112)) (q (w 0x3408a800f0f36 0x2b2007c003000a 0xc002800d0016 0x160018205001e) (w 0x28ea005c23b07f1 0x1a007c4e309ca 0xe1c27f400781a6 0xdd42fc8825081e)))) (q (q (q (w 0x209c3dd83a114e2 0x1a6c56885e5108a 0x3ec40c40198986 0x172400388848037) (w 0x1e0068009022a 0x552010c27f0155 0x8f40e985311ae6 0x17e40a7817d05e2)) (q (w 0x11fc1cc822b0496 0x22406985cb04f6 0x2b404e8115000e 0x8e0068119039e) (w 0x56400b81b70449 0x353410285390442 0x16a42e48b9f003a 0x196408c8125015a))) (q (q (w 0x12a431580bb15ba 0x73c24d86d9001e 0x82017c5cb004b 0x2b740e78003040a) (w 0x179435880b90952 0x73c04e80030986 0x56430582688043 0x1afc2d0840f0442)) (q (w 0x288440c84971a9a 0x9400c8021040a 0x1bcc0dd80bb001e 0x12c43158add0db2) (w 0x27401184a90936 0xc00681cf015a 0x224069848a8047 0x3408c80230012))))) (q (q (q (q (w 0x363c35f8268804b 0x56401082051032 0x172400c85871a9a 0x2ec0078025005e) (w 0x126c3158add0db2 0x27400180230952 0x8600681cf015a 0x8e27f8aed1729)) (q (w 0x2b740278d251a99 0x2b404e84a91276 0x2e4001800d039e 0x1c2010c021000a) (w 0x2b4413d8399022a 0xbe0e780258986 0x2408a8a730995 0x172c044827b08fe))) (q (q (w 0xe600680070232 0x275419583c90121 0x2e410e842f0646 0x16a40df81a30336) (w 0x172c1d084c30d36 0x81400b81910716 0x22142f18831173e 0x73c25886e900ba)) (q (w 0x11608c81250012 0x1d7a023c7730019 0x73c0048a4f05e6 0x6440e8819a8097) (w 0x275400b84cd043a 0x161c10287ff0096 0x126c37981930eaa 0x2782025c11f039e)))) (q (q (q (w 0x4042178715081e 0x641d083750716 0x1a6c56885e5108a 0x2ec24d86f30986) (w 0x1ba402e84a90c56 0x6600481cf0962 0x9cc266821d0341 0x7940ab809f0b32)) (q (w 0x1ba4254862b040a 0xfca026c1cf0962 0xc5c0118201078a 0x130c34d8a710bf2) (w 0x13402540238742 0xc01c80450b92 0x9aa025c00d0042 0x55c10e84cd1086))) (q (q (w 0x7941d08a250ada 0x12c10288191442 0x1ba4254862b0012 0x1142e481cf0962) (w 0x3401080030072 0x41c081801a8043 0x1ba402e8021009e 0x2400180390962)) (q (w 0x6e278800d039e 0x13c274832908b5 0xdc44285e301a6 0xb9a010c1cf0012) (w 0x11c13d83b9079a 0x3400481150042 0x20c2010c0030036 0x17401b85e30066)))))) (q (q (q (q (q (w 0x240e784b10dd2 0x352c53e8c86806f 0x73c004883f1052 0x804217404589b6) (w 0xcc011838b0202 0xe841ba88250032 0x19ec2f285c9008a 0x1b64261869b15a2)) (q (w 0x1ba402e8a2f0936 0x2ec01b80090962 0x840e784a90c56 0x66001800d0036) (w 0x20842e48a2111c9 0x1bcc05d80370032 0x84254849b0c56 0x66001801b001a))) (q (q (w 0x7f200dc0d3077d 0x45422382ed0292 0x8609788851232 0x1a6c49d837d085d) (w 0x2f4c5fd40238986 0x74c29883788067 0x1ba42668573043a 0x2e446b84dd0962)) (q (w 0xe842fc82f10046 0x73c056809d0066 0x8e00680190072 0x8a019c0090079) (w 0x340048019007a 0x24ec0ef8d4c8047 0x14008809d0172 0x8c2548add015a)))) (q (q (q (w 0x3401c81cf0006 0x5e10280168023 0x3400c80330021 0x17ca00ccc2f0023) (w 0x19a4242866b0722 0x278428a87a1000e 0x2b443cb8a970896 0xda424d86f30986)) (q (w 0x1e5400681cf0826 0x1e27880190022 0x14425e809b07d5 0x34c0168793079e) (w 0x143d680130172 0x4c44428785015a 0x1a6c56882050f2a 0x340e780030986))) (q (q (w 0xda400880070f36 0x3400c816d0032 0x177432a85da800b 0x105c20785170c16) (w 0x112c2d082b1056a 0x17243d085df0a72 0x196400287970f0a 0x4424d86f30952)) (q (w 0x1600681cf0006 0x2a003cd2504c9 0x4bc006400b85f2 0x4e69282ca8023) (w 0x13c0034019823a 0x193c22289531436 0x42003c5a7040a 0x1f1406840238b92))))) (q (q (q (q (w 0x209c09080e300e6 0x17c43d587510a9a 0x1240278b9f1102 0x169c222864f0ca6) (w 0x4bc1f68001040a 0xc1457b80230006 0x12d42654001800a 0x454047847f04fa)) (q (w 0x400680050076 0x13c615894a8003 0x1d4400c87da8067 0x169c32788810066) (w 0x4bc0018001185e 0x1dac05e87de8033 0x151469b828d019e 0x1e0028003000e))) (q (q (w 0x1c3a880130fb5 0x1e00080190006 0x57c06681fb0055 0x1e5c3c4879b0f42) (w 0x8c00280070f0a 0x862003c0010006 0x16f41f68d6305f2 0x1c00481cf015a)) (q (w 0x8a2000c0030002 0x5a003c00509ae 0x6440018249009e 0x358c076800500ce) (w 0x1c00681cf011e 0x600280230002 0x1ae427f84d3069d 0x18640648377000f)))) (q (q (q (w 0x1fc3aa839b0662 0x19ec56886cb00f6 0x12dc291893b092e 0x1d643b1875f0986) (w 0x13c2e4871f023e 0x23c05685bd07da 0x140068009039e 0x4600880030002)) (q (w 0x8745688bc314cd 0xfb460584990986 0x1e240068009039e 0x4600280110e8a) (w 0x4e00180090dc9 0x140ec81750005 0x6600281c2802f 0x3743af887b0ea9))) (q (q (w 0x640e7811f0232 0x2e400282490006 0x5e0008011002e 0xfd4045817903d1) (w 0x15fc10a839909b2 0x1284261858515a2 0x4c00b87911816 0x14000801103b2)) (q (w 0x45e9812c8003 0x57c1ab4011801a 0xc0088d630027 0x92400680ad039e) (w 0x46002800106d2 0x9c6b18b330a5d 0x2b400887451816 0x924001800d039e))))))))) (q (q (q (q (q (q (w 0x6002800106d2 0x9f2005c00b0005 0x540fa4011890e 0x21b41768b5d0052) (w 0x45400080d30022 0x10426b8919011e 0x56002800d0012 0x1f400284d70881)) (q (w 0x73c04e8009002a 0xd5a00ac00d015a 0xc0928015183e 0x5600681cf015a) (w 0x2c48f809b0145 0x142005c0050006 0xb400582650136 0x73c10287d10f5a))) (q (q (w 0x28bc4a4800302be 0x12c428c85e112ba 0x2b448c805f0a3a 0x2bdc3cd8785001a) (w 0x2005c005002a 0x7c40c04015813e 0x63c00a81e904da 0x400281d900ce)) (q (w 0x4540088164802f 0x23c00080170016 0x9fa008c005001a 0x178449d80ab0172) (w 0x12c40278019840a 0xc0e7809d1042 0x2b400580110076 0x34002808f002e)))) (q (q (q (w 0x14344d384b08047 0xc011802782be 0x140478017015a 0xce439d4023801a) (w 0x48c002803b022a 0x4401180130002 0x2c0e780ad0006 0x14006808f002e)) (q (w 0x2bdc013879a8017 0x23c00b80ad0016 0x2e0028003001a 0x9a448e8c69069d) (w 0xc46298ada8023 0x1ac403d80d1066a 0x82009c5190cf2 0x178c00d833d1572))) (q (q (w 0x35340ab8c1f0026 0x10dc09287b1003a 0x23c06d89190c1e 0x12c42f0809d000a) (w 0x2c00184c30bca 0x4e00681cf015a 0x90c11281b3032d 0x126c32780030a72)) (q (w 0x56410e87b1108e 0x6fc092801d1a9a 0x1404780db0b52 0x2c00184b10bc2) (w 0x5e00681cf015a 0x2b6c0648619000d 0x34ac43d839b06ea 0x183c0e780050bc6))))) (q (q (q (q (w 0x257425b86cb1302 0x179428c86790962 0x20c400580030986 0x2f4c3d88847001a) (w 0x4946a6815f183e 0x17840098017003e 0x2b400189190962 0xd2003c00d039e)) (q (w 0x183c29c8517048a 0x1e14002808f01b6 0x193c25b86cb0f2e 0x128428c89490936) (w 0x2c00188a30a16 0x73c00387950826 0x34003806f001a 0x81428b80628027))) (q (q (w 0x228c3cb878518fa 0x7c0e787950826 0x2c00180070026 0x540f44007801a) (w 0x1400181e702ae 0x4e28c89490322 0x40028277043d 0x6ac0cc825a802b)) (q (w 0x1403380010006 0x1c3868000802f 0x13c11380168037 0x19c00d8013007e) (w 0x23c48c80070492 0x14001800d022a 0xbc04740078016 0x5e0038005001a)))) (q (q (q (w 0x73c04e80190961 0x66001800d015a 0x248413481df00c1 0x209c6c788231a9a) (w 0x640278819040a 0x12c42f084b70d96 0x3c28c89490176 0x27400b849b0db2)) (q (w 0x3405681cf0b92 0xce4001800b000e 0x1c000800d022a 0x132c1a68396802f) (w 0x353429f815904d2 0x10c10280570e82 0x2ec091800f002e 0x146436c85e11292))) (q (q (w 0x4542e4849b0962 0xc0038001000a 0x340e780ad0016 0x2b404e80248003) (w 0x73c0038005011e 0x426c828b001a 0x2b40e78009013a 0x60058005001a)) (q (w 0x143449080110155 0x126c36586d915f2 0x1e8463e8205096e 0x43c287970f3a) (w 0x2c00280030b92 0x8c411b4001800e 0x4c000400981a6 0x13c006808f00ce)))))) (q (w 0x1400082490006 0x64400480a88007 0x23c2e48067002a 0x141248369001a) (w 0xc00580070002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h40 h55 h56 h59 h60 h61 h67 h79 h95 h96 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563694 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4064,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u56 Z1189 56),(R Z2218 u111 111),Z3469⟩,⟨(R Z483 u2 2),Z1453,Z2361,Z3703⟩,⟨Z725,Z1778,(R (R Z2641 u119 119) u123 123),Z3868⟩,⟨(R u82 Z998 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z2963 u125 125),Z3958⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4108,(R u67 Z174 67),(R u67 Z174 67)⟩,Z1239,(R u60 Z2242 60),Z3536⟩,⟨(R u67 Z547 67),(R u32 Z1501 32),Z2380,Z3745⟩,⟨Z784,(R u98 Z1829 98),Z2707,Z3896⟩,⟨Z1046,Z2076,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z302,Z4128,Z302,Z302⟩,Z1288,Z2287,Z3591⟩,⟨Z628,Z1535,(R u40 Z2453 40),Z3787⟩,⟨(R u18 (R u1 Z836 1) 18),Z1886,(R u56 Z2756 56),Z3917⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),(R u128 Z3218 128),Z4020⟩⟩,⟨⟨⟨(R u40 Z362 40),Z4152,(R u40 Z362 40),(R u40 Z362 40)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2331,Z3635⟩,⟨Z695,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),Z3830⟩,⟨(R Z938 u3 3),(R u98 Z1948 98),(R u56 (R u40 Z2878 40) 56),Z3937⟩,⟨(R (R Z1151 u31 31) u55 55),Z2170,Z3333,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4085,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,(R u56 (R u32 Z1197 32) 56),(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1470 u31 31) u61 61),Z2365,Z3719⟩,⟨Z731,(R u67 Z1782 67),(R (R Z2646 u119 119) u123 123),Z3876⟩,⟨(R u82 Z1009 82),(R u40 Z2016 40),(R u60 Z2968 60),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z185,Z4114,Z185,Z185⟩,Z1251,Z2254,Z3542⟩,⟨(R Z588 u28 28),Z1507,(R u63 Z2390 63),Z3756⟩,⟨(R u32 Z791 32),Z1852,(R (R Z2724 u55 55) u61 61),Z3901⟩,⟨Z1058,Z2086,Z3177,Z3989⟩⟩,⟨⟨⟨Z314,Z4134,Z314,Z314⟩,(R u82 Z1319 82),(R Z2300 u61 61),Z3596⟩,⟨Z633,(R Z1548 u96 96),(R u128 Z2480 128),Z3801⟩,⟨(R u82 Z906 82),(R (R Z1903 u69 69) u97 97),(R u56 Z2768 56),Z3922⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),(R u128 (R u127 Z3293 127) 128),Z4025⟩⟩,⟨⟨⟨(R Z401 u104 104),Z4159,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1369,Z2339,Z3642⟩,⟨Z704,(R u98 Z1739 98),(R u98 (R u82 Z2577 82) 98),Z3837⟩,⟨(R u67 Z949 67),Z1958,Z2922,Z3943⟩,⟨Z1156,Z2177,Z3341,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4093,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,Z1211,Z2228,Z3498⟩,⟨Z518,Z1478,Z2370,Z3732⟩,⟨(R Z749 u31 31),(R u67 Z1792 67),(R u60 Z2655 60),Z3880⟩,⟨Z1023,(R u56 (R u40 Z2025 40) 56),(R u60 Z2978 60),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4118,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1260,Z2267,Z3560⟩,⟨Z613,(R u32 Z1513 32),(R u63 Z2398 63),Z3762⟩,⟨(R u32 Z797 32),Z1866,Z2745,Z3907⟩,⟨(R (R Z1074 u69 69) u81 81),Z2093,(R (R Z3198 u61 61) u64 64),Z3999⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4140,(R Z322 u3 3),(R Z322 u3 3)⟩,(R u82 Z1328 82),Z2311,Z3615⟩,⟨Z643,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2511,Z3809⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),Z2789,Z3928⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3319,Z4029⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z1392 u95 95) u123 123),Z2349,Z3661⟩,⟨Z715,Z1746,Z2594,Z3854⟩,⟨(R u67 Z953 67),(R u40 Z1963 40),(R (R Z2935 u59 59) u61 61),Z3949⟩,⟨(R Z1178 u119 119),Z2185,Z3434,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4104,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,(R (R Z1233 u96 96) u120 120),(R u60 Z2233 60),Z3517⟩,⟨Z525,(R (R Z1496 u95 95) u125 125),Z2376,Z3738⟩,⟨(R u32 Z780 32),(R u40 (R u34 Z1810 34) 40),Z2683,Z3884⟩,⟨Z1037,Z2064,Z3001,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z288,Z4124,Z288,Z288⟩,Z1274,Z2277,Z3577⟩,⟨Z618,Z1525,Z2435,Z3773⟩,⟨Z818,Z1874,(R Z2751 u125 125),Z3911⟩,⟨(R u18 Z1082 18),(R (R Z2114 u73 73) u97 97),(R u128 Z3214 128),Z4011⟩⟩,⟨⟨⟨Z336,Z4144,Z336,Z336⟩,(R u82 Z1334 82),(R (R Z2326 u111 111) u125 125),Z3619⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2537 u81 81) u97 97),Z3826⟩,⟨Z922,(R u34 Z1922 34),(R Z2805 u120 120),Z3932⟩,⟨Z1130,(R u98 Z2158 98),Z3325,Z4036⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1442 u96 96) u124 124),Z2356,Z3684⟩,⟨Z720,Z1763,(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨(R u67 Z963 67),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2958,Z3953⟩,⟨Z1182,(R Z2196 u59 59),Z3463,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4079,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u32 Z1190 32),(R (R Z2219 u111 111) u123 123),Z3471⟩,⟨Z497,Z1455,Z2362,Z3706⟩,⟨Z726,(R u67 Z1779 67),(R (R Z2642 u119 119) u123 123),Z3873⟩,⟨(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R (R Z2964 u123 123) u125 125),Z3960⟩⟩,⟨⟨⟨(R u67 Z175 67),Z4109,(R u67 Z175 67),(R u67 Z175 67)⟩,Z1242,Z2245,Z3538⟩,⟨Z548,(R u32 Z1502 32),Z2381,Z3746⟩,⟨(R u32 Z785 32),(R u98 Z1839 98),Z2719,(R Z3897 u79 79)⟩,⟨Z1048,Z2077,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z3981⟩⟩,⟨⟨⟨Z308,Z4130,Z308,Z308⟩,(R u18 Z1293 18),Z2294,Z3593⟩,⟨Z630,Z1536,(R Z2458 u64 64),Z3789⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,(R u56 Z2757 56),Z3918⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),(R u128 Z3219 128),Z4022⟩⟩,⟨⟨⟨(R u40 Z363 40),Z4153,(R u40 Z363 40),(R u40 Z363 40)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2332,Z3637⟩,⟨Z700,(R u98 Z1735 98),(R u34 (R u18 Z2557 18) 34),Z3832⟩,⟨(R Z940 u3 3),(R u98 Z1949 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3939⟩,⟨(R (R Z1153 u31 31) u55 55),Z2171,Z3335,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4087,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u32 Z1199 32),Z2223,Z3493⟩,⟨Z512,(R (R Z1471 u31 31) u61 61),Z2367,Z3722⟩,⟨Z735,Z1789,Z2647,Z3877⟩,⟨(R u82 Z1010 82),(R u56 (R u40 Z2017 40) 56),(R u60 Z2969 60),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4115,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1254,Z2256,Z3543⟩,⟨Z606,Z1509,(R u63 Z2392 63),Z3758⟩,⟨(R u32 Z793 32),Z1854,(R (R Z2726 u55 55) u61 61),Z3902⟩,⟨Z1064,Z2088,Z3194,Z3993⟩⟩,⟨⟨⟨Z315,Z4135,Z315,Z315⟩,(R u82 Z1322 82),(R Z2302 u61 61),Z3602⟩,⟨Z634,(R Z1552 u96 96),(R (R Z2483 u104 104) u111 111),Z3803⟩,⟨(R u82 Z907 82),(R (R Z1904 u69 69) u97 97),Z2778,Z3923⟩,⟨(R u82 Z1114 82),(R u34 Z2135 34),(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128),Z4026⟩⟩,⟨⟨⟨(R Z402 u104 104),Z4161,(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R Z1389 u95 95) u123 123),Z2341,Z3644⟩,⟨Z705,(R u98 Z1740 98),(R u98 (R u82 Z2583 82) 98),Z3841⟩,⟨Z950,(R u40 Z1959 40),Z2932,Z3944⟩,⟨Z1158,Z2179,Z3384,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4097,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,Z1214,(R u60 Z2229 60),Z3500⟩,⟨Z519,Z1481,Z2371,Z3733⟩,⟨(R Z750 u31 31),Z1799,(R u60 Z2656 60),Z3881⟩,⟨Z1025,(R u56 (R u40 Z2028 40) 56),Z2990,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4119,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1262,(R Z2270 u124 124),Z3572⟩,⟨Z615,(R u32 Z1514 32),(R u63 Z2399 63),Z3763⟩,⟨Z799,Z1867,(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨Z1076,Z2096,(R (R Z3199 u61 61) u64 64),Z4002⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4141,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u82 Z1329 82),Z2320,Z3616⟩,⟨Z654,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2512,Z3810⟩,⟨(R u82 Z914 82),(R u34 Z1911 34),(R Z2800 u120 120),Z3929⟩,⟨(R u82 Z1121 82),(R u98 Z2152 98),Z3321,Z4031⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1393 u95 95) u123 123),Z2351,Z3663⟩,⟨Z716,Z1751,Z2604,Z3858⟩,⟨(R u67 Z960 67),(R u40 Z1965 40),(R (R Z2938 u59 59) u61 61),Z3950⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2191 u59 59),Z3445,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z4105,(R u67 Z139 67),(R u67 Z139 67)⟩,(R (R Z1234 u96 96) u120 120),(R u60 Z2235 60),Z3521⟩,⟨Z528,(R (R Z1497 u95 95) u125 125),Z2377,Z3739⟩,⟨Z781,(R u40 (R u34 Z1811 34) 40),(R (R Z2699 u120 120) u124 124),Z3885⟩,⟨Z1038,Z2065,(R Z3015 u124 124),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4125,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1282 u73 73) u81 81),Z2278,Z3578⟩,⟨Z621,Z1532,(R u40 Z2446 40),Z3774⟩,⟨Z821,Z1875,(R (R Z2752 u119 119) u125 125),Z3912⟩,⟨(R u18 Z1083 18),(R (R Z2115 u73 73) u97 97),(R u128 Z3215 128),Z4015⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4147,(R u67 Z345 67),(R u67 Z345 67)⟩,Z1337,(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨Z671,(R u34 (R u1 Z1666 1) 34),(R (R Z2538 u81 81) u97 97),Z3827⟩,⟨Z924,(R u98 Z1936 98),(R u56 (R u40 Z2871 40) 56),Z3933⟩,⟨Z1132,(R u98 Z2160 98),Z3327,Z4038⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1446 u96 96) u124 124),Z2357,Z3686⟩,⟨Z721,(R Z1768 u3 3),(R (R Z2619 u55 55) u59 59),Z3862⟩,⟨Z970,(R (R Z2006 u104 104) u111 111),(R (R Z2959 u123 123) u125 125),Z3954⟩,⟨(R u32 Z1184 32),Z2198,Z3464,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4081,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2220 u123 123),Z3488⟩,⟨Z498,Z1464,Z2363,Z3716⟩,⟨Z728,Z1780,(R Z2644 u123 123),Z3874⟩,⟨(R u82 Z1007 82),(R u40 Z2013 40),Z2965,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u67 Z176 67),Z4111,(R u67 Z176 67),(R u67 Z176 67)⟩,Z1247,Z2250,Z3539⟩,⟨(R u67 Z558 67),(R u32 Z1503 32),(R u63 Z2385 63),Z3747⟩,⟨(R u32 Z787 32),(R u98 Z1841 98),(R (R Z2721 u55 55) u61 61),Z3898⟩,⟨Z1051,Z2080,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z3983⟩⟩,⟨⟨⟨Z309,Z4132,Z309,Z309⟩,(R u18 Z1306 18),(R Z2297 u61 61),Z3594⟩,⟨Z631,Z1545,(R u128 Z2473 128),Z3791⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1900 u69 69) u97 97),Z2761,(R Z3919 u79 79)⟩,⟨(R u82 Z1108 82),(R u34 Z2128 34),(R Z3228 u125 125),Z4023⟩⟩,⟨⟨⟨Z391,Z4155,Z391,Z391⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2335,Z3639⟩,⟨Z701,(R u98 Z1736 98),(R u34 (R u18 Z2560 18) 34),Z3833⟩,⟨(R Z941 u3 3),(R u98 Z1950 98),Z2912,(R Z3940 u79 79)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2174,Z3337,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4088,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R u56 (R u32 Z1200 32) 56),Z2224,Z3495⟩,⟨Z513,(R Z1472 u61 61),Z2368,Z3724⟩,⟨(R Z747 u31 31),(R u67 Z1790 67),(R u60 (R u56 Z2652 56) 60),Z3878⟩,⟨(R u82 Z1011 82),(R u56 (R u40 Z2019 40) 56),Z2971,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4116,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1256,Z2258,Z3553⟩,⟨Z607,Z1510,(R u63 Z2394 63),Z3759⟩,⟨(R u32 Z794 32),Z1855,Z2732,Z3904⟩,⟨(R (R Z1070 u69 69) u81 81),Z2089,Z3195,Z3995⟩⟩,⟨⟨⟨Z316,Z4136,Z316,Z316⟩,(R u82 Z1323 82),Z2307,Z3613⟩,⟨Z637,(R u32 Z1620 32),Z2488,Z3805⟩,⟨(R u82 Z909 82),Z1905,Z2787,Z3924⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3317,Z4027⟩⟩,⟨⟨⟨(R Z403 u104 104),Z4166,(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R Z1390 u95 95) u123 123),Z2343,Z3649⟩,⟨Z706,(R u98 Z1742 98),(R u98 (R u82 Z2586 82) 98),Z3847⟩,⟨(R u67 Z951 67),(R u40 Z1960 40),(R (R Z2933 u59 59) u61 61),Z3945⟩,⟨(R Z1176 u95 95),Z2181,Z3385,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4101,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R (R Z1230 u96 96) u120 120),Z2230,Z3505⟩,⟨Z522,Z1490,Z2374,Z3735⟩,⟨Z777,(R u40 (R u34 Z1800 34) 40),(R u60 (R u56 Z2664 56) 60),Z3882⟩,⟨Z1027,(R u56 (R u40 Z2031 40) 56),Z2997,(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4121,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1265,(R Z2275 u124 124),Z3574⟩,⟨Z616,(R u32 Z1515 32),(R u63 Z2401 63),Z3764⟩,⟨Z814,Z1868,(R (R Z2748 u119 119) u125 125),Z3909⟩,⟨(R u18 Z1077 18),Z2102,(R (R Z3200 u61 61) u64 64),Z4005⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4142,(R u67 Z332 67),(R u67 Z332 67)⟩,(R u82 Z1331 82),(R (R Z2323 u111 111) u125 125),Z3617⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2513,Z3813⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u40 (R u34 Z1916 34) 40),(R Z2801 u120 120),Z3930⟩,⟨Z1126,(R u98 Z2154 98),Z3323,Z4033⟩⟩,⟨⟨(R u1 Z417 1),Z1423,Z2354,Z3665⟩,⟨Z718,Z1752,Z2610,Z3859⟩,⟨Z961,Z1971,Z2946,Z3951⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2193 u59 59),Z3451,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z4106,(R u67 Z172 67),(R u67 Z172 67)⟩,Z1235,(R u60 Z2239 60),Z3524⟩,⟨Z531,(R (R Z1499 u95 95) u125 125),Z2378,Z3741⟩,⟨Z782,(R u98 Z1827 98),Z2700,Z3886⟩,⟨Z1043,Z2067,(R Z3017 u124 124),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4126,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R Z1285 u73 73) u81 81),Z2281,Z3579⟩,⟨Z622,Z1533,Z2448,Z3784⟩,⟨(R (R Z826 u79 79) u96 96),Z1880,Z2753,Z3913⟩,⟨(R u18 Z1087 18),Z2117,(R u128 Z3216 128),Z4017⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u79 79),Z4148,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1341,Z2329,Z3632⟩,⟨Z674,(R u34 (R u1 Z1668 1) 34),(R (R Z2539 u81 81) u97 97),Z3828⟩,⟨Z926,(R u98 Z1937 98),(R u56 Z2872 56),Z3934⟩,⟨Z1135,(R u98 Z2161 98),Z3328,Z4039⟩⟩,⟨⟨(R u1 Z424 1),Z1447,Z2358,Z3691⟩,⟨Z722,(R Z1769 u3 3),(R (R Z2620 u55 55) u59 59),Z3864⟩,⟨(R u18 Z971 18),(R (R Z2007 u104 104) u119 119),(R (R Z2960 u123 123) u125 125),Z3955⟩,⟨(R u56 Z1186 56),Z2211,Z3465,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4083,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,(R u56 Z1192 56),(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1469 u31 31) u61 61),Z2364,Z3718⟩,⟨Z729,(R u67 Z1781 67),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u82 Z1008 82),(R u56 (R u40 Z2014 40) 56),(R u60 Z2966 60),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z184,Z4113,Z184,Z184⟩,Z1248,Z2253,Z3540⟩,⟨Z572,(R u32 Z1504 32),(R u63 Z2388 63),Z3749⟩,⟨(R u32 Z789 32),(R Z1850 u104 104),(R (R Z2722 u55 55) u61 61),Z3900⟩,⟨Z1053,Z2083,(R (R u60 (R Z3097 u28 28) 60) u64 64),Z3985⟩⟩,⟨⟨⟨Z310,Z4133,Z310,Z310⟩,(R u82 Z1316 82),(R Z2299 u61 61),Z3595⟩,⟨Z632,Z1546,(R u128 Z2477 128),Z3792⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1901 u69 69) u97 97),(R u56 Z2767 56),Z3920⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4024⟩⟩,⟨⟨⟨Z400,Z4157,Z400,Z400⟩,(R (R Z1367 u31 31) u59 59),Z2337,Z3641⟩,⟨Z703,(R u98 Z1737 98),(R u34 (R u18 Z2561 18) 34),Z3835⟩,⟨Z948,(R Z1955 u104 104),Z2921,Z3941⟩,⟨(R (R Z1155 u31 31) u55 55),Z2175,Z3339,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4091,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R u56 (R u32 Z1202 32) 56),(R u60 Z2226 60),Z3496⟩,⟨Z515,(R (R Z1473 u31 31) u61 61),Z2369,Z3725⟩,⟨(R Z748 u31 31),(R u67 Z1791 67),(R u56 Z2654 56),Z3879⟩,⟨(R u82 Z1012 82),(R u56 (R u40 Z2021 40) 56),(R u60 Z2977 60),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4117,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1259,Z2262,Z3559⟩,⟨Z612,(R u32 Z1512 32),(R u63 Z2396 63),Z3760⟩,⟨(R u32 Z796 32),Z1860,Z2736,Z3906⟩,⟨(R (R Z1072 u69 69) u81 81),Z2091,Z3196,Z3997⟩⟩,⟨⟨⟨Z320,Z4138,Z320,Z320⟩,(R u82 Z1325 82),Z2309,Z3614⟩,⟨Z638,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2499,Z3806⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1906 34) 40),Z2788,Z3926⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),Z3318,Z4028⟩⟩,⟨⟨(R Z404 u104 104),(R Z1391 u123 123),Z2345,Z3651⟩,⟨Z707,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2587 82) 98),Z3849⟩,⟨Z952,(R u40 Z1962 40),(R (R Z2934 u59 59) u61 61),Z3947⟩,⟨(R (R Z1177 u95 95) u119 119),Z2183,Z3412,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4103,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R (R Z1232 u96 96) u120 120),(R u60 Z2231 60),Z3506⟩,⟨Z524,(R (R Z1495 u95 95) u125 125),Z2375,Z3737⟩,⟨Z778,(R u34 Z1801 34),(R u60 (R u56 Z2665 56) 60),Z3883⟩,⟨Z1032,(R u40 Z2033 40),Z2998,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z287,Z4123,Z287,Z287⟩,Z1268,Z2276,Z3575⟩,⟨Z617,(R u32 Z1516 32),(R u63 Z2402 63),Z3765⟩,⟨Z816,Z1872,(R (R Z2750 u119 119) u125 125),Z3910⟩,⟨(R u18 Z1081 18),(R (R Z2112 u73 73) u97 97),(R (R Z3201 u61 61) u64 64),Z4007⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4143,(R u67 Z333 67),(R u67 Z333 67)⟩,(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3618⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2525,Z3823⟩,⟨Z917,(R u40 (R u34 Z1917 34) 40),(R Z2802 u120 120),Z3931⟩,⟨Z1129,(R u98 Z2157 98),Z3324,Z4034⟩⟩,⟨⟨(R u1 Z420 1),Z1428,Z2355,Z3670⟩,⟨Z719,Z1754,(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨(R u67 Z962 67),(R Z1984 u55 55),Z2948,Z3952⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2195 u59 59),Z3460,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z4107,(R u67 Z173 67),(R u67 Z173 67)⟩,Z1236,(R u60 Z2240 60),Z3525⟩,⟨(R u67 Z546 67),Z1500,Z2379,Z3742⟩,⟨(R u32 Z783 32),(R u98 Z1828 98),Z2706,Z3895⟩,⟨Z1044,Z2070,(R (R u60 (R Z3092 u59 59) 60) u64 64),(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z300,Z4127,Z300,Z300⟩,(R (R Z1286 u73 73) u81 81),Z2283,Z3589⟩,⟨Z625,Z1534,(R u40 Z2450 40),Z3786⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,(R u56 Z2755 56),Z3915⟩,⟨(R u18 Z1094 18),(R u34 Z2119 34),(R u128 Z3217 128),Z4018⟩⟩,⟨⟨⟨Z353,Z4151,Z353,Z353⟩,Z1355,Z2330,Z3633⟩,⟨Z692,(R u34 (R u1 Z1669 1) 34),Z2541,Z3829⟩,⟨Z935,(R u98 Z1938 98),(R u56 (R u40 Z2875 40) 56),Z3935⟩,⟨Z1141,(R u98 Z2163 98),Z3331,Z4040⟩⟩,⟨⟨(R u1 Z426 1),Z1452,Z2359,Z3697⟩,⟨Z723,Z1777,Z2636,Z3866⟩,⟨(R u82 Z997 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z3956⟩,⟨(R u32 Z1187 32),(R (R Z2217 u111 111) u123 123),Z3467,Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
