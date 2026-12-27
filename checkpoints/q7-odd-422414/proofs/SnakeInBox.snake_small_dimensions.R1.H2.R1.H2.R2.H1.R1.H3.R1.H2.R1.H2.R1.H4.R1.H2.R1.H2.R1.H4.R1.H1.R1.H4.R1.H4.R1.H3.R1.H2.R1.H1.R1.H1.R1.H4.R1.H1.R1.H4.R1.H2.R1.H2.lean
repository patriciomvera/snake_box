import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s2565243 : Store4 := (node (node (node (node (node (lf 155655) (lf 90067113590792198824411146) (lf 132506252353741) (lf 1892567)) (node (lf 11745222791) (lf 797232803100295312) (lf 123709622509781) (lf 3162419)) (node (lf 3246879176145877778440) (lf 136901614182553) (lf 133056343859362) (lf 100066027552796)) (node (lf 88521357598865) (lf 5436416071) (lf 16175177901) (lf 136351656640566))) (node (node (lf 10134610055) (lf 7315234859) (lf 14430134419) (lf 136905641238713)) (node (lf 3422740499) (lf 6863008549520194945170) (lf 9150593986187843240136) (lf 3162467)) (node (lf 12550643851) (lf 1548349) (lf 15504007367) (lf 123155906297886)) (node (lf 1400995) (lf 1679563) (lf 4722875450107926216752) (lf 16241279043))) (node (node (lf 900812294115631238) (lf 4058562945784431853606) (lf 14564368533) (lf 1056891)) (node (lf 117108525703317) (lf 12416622741) (lf 15101304989) (lf 85771570872336)) (node (lf 12684861589) (lf 4228341815) (lf 136905372803273) (lf 15033172003)) (node (lf 88859811084653856798556166) (lf 14832738507) (lf 64329148424243) (lf 16107044965))) (node (node (lf 1171471) (lf 3288719401) (lf 14564384967) (lf 1056865)) (node (lf 118208171548823) (lf 12282388647) (lf 4722803383716721393744) (lf 10939990040)) (node (lf 2214846489) (lf 1679561) (lf 130307900137643) (lf 123156980039726)) (node (lf 3825606697) (lf 13960298638) (lf 13724918087123332661300) (lf 3825606697)))) (node (node (node (lf 1204359) (lf 129204361732267) (lf 123709085524113) (lf 2039929)) (node (lf 2951695233922430500872) (lf 32439284441139) (lf 136904298930391) (lf 3195205)) (node (lf 6789122479188201341064) (lf 33539064487979) (lf 958565) (lf 126454307012636)) (node (lf 123705863938201) (lf 14027399367) (lf 7584211051) (lf 12483076154))) (node (node (lf 13355901063) (lf 7315365933) (lf 6241820755) (lf 8255266875)) (node (lf 12013707411) (lf 1482805) (lf 14832787659) (lf 3244397)) (node (lf 1302675) (lf 4094074909) (lf 1044962122311188646) (lf 131951999451166)) (node (lf 1384611) (lf 1663115) (lf 132507057856689) (lf 126458199326806))) (node (node (lf 2885804043) (lf 97318524510375) (lf 9003002018649834406036) (lf 1007727)) (node (lf 1237015) (lf 16443154581) (lf 15101305045) (lf 100065222246416)) (node (lf 8117414157133615890572) (lf 4094107697) (lf 1117024664621465768) (lf 15704342563)) (node (lf 100616656707719) (lf 15906513101) (lf 549502383035138098) (lf 131956831289446))) (node (node (lf 9731956875) (lf 3288702993) (lf 14430036119) (lf 3293443)) (node (lf 118208171532435) (lf 3825655861) (lf 123709890961569) (lf 10201096216)) (node (lf 18143888220177) (lf 1630279) (lf 1062978719843958954) (lf 131953073193006)) (node (lf 12416524455) (lf 62128917192781) (lf 134706483601589) (lf 12416524455)))) (node (node (node (lf 1335443) (lf 129205167055019) (lf 1728595) (lf 576527280542384216)) (node (lf 114910844690577) (lf 63225610002451) (lf 136903762043033) (lf 3342661)) (node (lf 7969822190145161576584) (lf 549473243426676786) (lf 495453140528414790) (lf 136349911810076)) (node (lf 1008894837821505680) (lf 14564335817) (lf 7449960495) (lf 133053390143546))) (node (node (lf 9740205152083657170950) (lf 12685025453) (lf 5973385237) (lf 16443482301)) (node (lf 1466515) (lf 3825639445) (lf 14765670602) (lf 3309941)) (node (lf 1532051) (lf 12685107357) (lf 66527500754985) (lf 11678277678)) (node (lf 1482921) (lf 5436448843) (lf 132506990739632) (lf 136353804124246))) (node (node (lf 11476787339) (lf 792729753094504590) (lf 423386749323591750) (lf 909375)) (node (lf 47832446984211) (lf 30239992635415) (lf 15101304989) (lf 123154966773776)) (node (lf 88521357582479) (lf 576494841190809632) (lf 1925227) (lf 16241279011)) (node (lf 127005875298439) (lf 15906480269) (lf 134706483716307) (lf 133056611369066))) (node (node (lf 96217938927759) (lf 7583703057) (lf 53332287348809) (lf 3178789)) (node (lf 6715326495144419672198) (lf 66524279136281) (lf 123709823778976) (lf 126454038577176)) (node (lf 53328528777233) (lf 15503794375) (lf 59930564993069) (lf 12214362166)) (node (lf 15637815465) (lf 16174948557) (lf 1117027414004367540) (lf 15637815465)))) (node (node (node (lf 4765048839) (lf 8633859947400709554314) (lf 14430150867) (lf 16712114409)) (node (lf 7674638256168252850316) (lf 133603213615283) (lf 136904298930377) (lf 3342663)) (node (lf 12550660253) (lf 12685107379) (lf 128108608643271) (lf 100066161770526)) (node (lf 352291) (lf 14564270217) (lf 62129856913457) (lf 827459))) (node (node (lf 110511187370119) (lf 15906218125) (lf 16443416787) (lf 16376365244)) (node (lf 99516071190675) (lf 12685058227) (lf 1567303803253391388) (lf 3187075)) (node (lf 414364153214640148) (lf 516155) (lf 136905372803303) (lf 12483584058)) (node (lf 30239724216359) (lf 7315529805) (lf 1990771) (lf 131956428636256))) (node (node (lf 13624500363) (lf 96768768655502) (lf 423386199232135190) (lf 8658034785)) (node (lf 100615582834835) (lf 279253416822489110) (lf 6510338079) (lf 133050571571216)) (node (lf 18144022470681) (lf 614467) (lf 4501501009324950700074) (lf 100067235512366)) (node (lf 8486322021408760414342) (lf 14027382927) (lf 2007157) (lf 136355683172466))) (node (node (lf 10671480971) (lf 132503030849705) (lf 66526426882073) (lf 3309861)) (node (lf 7896026205551489900678) (lf 101717107974297) (lf 63229100089443) (lf 136349643374616)) (node (lf 6509830161) (lf 14430036103) (lf 132507057873069) (lf 126456051843126)) (node (lf 1400875) (lf 14027399313) (lf 2039991) (lf 1400875))))) (node (node (node (node (lf 548875) (lf 90068884532266470469812234) (lf 123709085556881) (lf 1892535)) (node (lf 11745353871) (lf 1080961229026328744) (lf 136903762043093) (lf 3277107)) (node (lf 101715631349897) (lf 1116994424628740264) (lf 133056612294818) (lf 102265050841116)) (node (lf 123705863954585) (lf 7047028807) (lf 132507057627309) (lf 12482797626))) (node (node (lf 11208351879) (lf 4094042157) (lf 16309182611) (lf 1121530463204868280)) (node (lf 5570453523) (lf 8929043885775664726162) (lf 9150593986187843240088) (lf 3178857)) (node (lf 1286283) (lf 4094124085) (lf 15504007335) (lf 10604027934)) (node (lf 1466531) (lf 15772262603) (lf 4722875450107926020144) (lf 16643981379))) (node (node (lf 900812294652502150) (lf 4058562945784431853582) (lf 16443482325) (lf 1056879)) (node (lf 810733705035423890) (lf 16443187381) (lf 1810645) (lf 86871082516496)) (node (lf 12684861581) (lf 4228309039) (lf 136905372803241) (lf 15033720928)) (node (lf 100617059377319) (lf 15906480331) (lf 549502933931933778) (lf 16241279077))) (node (node (lf 25840603766799) (lf 3288719377) (lf 14430134471) (lf 3162371)) (node (lf 100615582834823) (lf 12282290327) (lf 4722803383716721393696) (lf 95667712540696)) (node (lf 2214846481) (lf 1745097) (lf 129207851638955) (lf 11677769774)) (node (lf 7046832169) (lf 13960265870) (lf 16712114419) (lf 7046832169)))) (node (node (node (lf 1335431) (lf 129205167038635) (lf 132505178546321) (lf 66528306077785)) (node (lf 97317584773263) (lf 63225610018867) (lf 123709622509721) (lf 3227973)) (node (lf 7969714099905612644488) (lf 67624059232307) (lf 1892455) (lf 128653330300956)) (node (lf 123705863938193) (lf 14564270279) (lf 7584211047) (lf 126456320278586))) (node (node (lf 13356032135) (lf 11879686315) (lf 7852433491) (lf 1702428286762434618)) (node (lf 1237139) (lf 4094074931) (lf 1810643) (lf 3285391)) (node (lf 12550660235) (lf 4094009373) (lf 1908841) (lf 133051511095326)) (node (lf 1417379) (lf 15772246155) (lf 132507057660081) (lf 128657222615126))) (node (node (lf 9597722763) (lf 97318524510351) (lf 1761367) (lf 1007711)) (node (lf 30238650343447) (lf 9002857885867424759956) (lf 123709890928797) (lf 102264245534736)) (node (lf 1302559) (lf 279256166004293664) (lf 1080992019110232232) (lf 15704809578)) (node (lf 100617059360903) (lf 14027432077) (lf 16443662563) (lf 133056342933606))) (node (node (lf 87420906365063) (lf 7583703085) (lf 972895731106496662) (lf 3350935)) (node (lf 100615985488007) (lf 3825655849) (lf 123709622460577) (lf 117657945423896)) (node (lf 2214830105) (lf 12027664485213765386246) (lf 129758144315562) (lf 133052584837166)) (node (lf 15637749927) (lf 62128917192777) (lf 16712114389) (lf 15637749927)))) (node (node (node (lf 89070240874630) (lf 129204361715851) (lf 63227757764691) (lf 576527280542384184)) (node (lf 6493974569610265067656) (lf 92487031319405306755432466) (lf 136904298930389) (lf 3162439)) (node (lf 7969822190145161560200) (lf 549473243426676778) (lf 495453140528414758) (lf 10603487262)) (node (lf 1008894837687255184) (lf 15638077641) (lf 7449927727) (lf 136351925076026))) (node (node (lf 84122371432583) (lf 11879686285) (lf 7852499029) (lf 15906611389)) (node (lf 1728659) (lf 7852204085) (lf 1810525) (lf 3342709)) (node (lf 1532043) (lf 12685058205) (lf 66528037642281) (lf 12214255651)) (node (lf 1482925) (lf 6241755211) (lf 132506990543024) (lf 15033213024))) (node (node (lf 13624270987) (lf 96768768688294) (lf 3468384250458863616022) (lf 778303)) (node (lf 47832447049751) (lf 279253966913945638) (lf 14832803997) (lf 126453501706256)) (node (lf 10671546511) (lf 576494840922374176) (lf 67627280850987) (lf 16241680498)) (node (lf 6715398561535624495238) (lf 8707854109071898132620) (lf 16309313747) (lf 136355146301546))) (node (node (lf 10671497359) (lf 97318524526737) (lf 66526963769431) (lf 3195173)) (node (lf 7895918115861830975622) (lf 8120639541) (lf 123709555343520) (lf 128653061865496)) (node (lf 6509830173) (lf 13490512007) (lf 13429720636300764741676) (lf 117659958689846)) (node (lf 15637881001) (lf 14027432081) (lf 2040051) (lf 15637881001)))) (node (node (node (lf 9597689991) (lf 8633913990596238000266) (lf 16309199059) (lf 16712114393)) (node (lf 7674638256168252850312) (lf 102816619585683) (lf 123709622395033) (lf 3162451)) (node (lf 1302685) (lf 12685107371) (lf 128108608643239) (lf 102265185058846)) (node (lf 417827) (lf 15638012041) (lf 62129856716849) (lf 15435874371))) (node (node (lf 110512261111943) (lf 8707709976289488486540) (lf 14295916693) (lf 15839494332)) (node (lf 117108257235091) (lf 12148170901) (lf 15101305045) (lf 3219847)) (node (lf 414364153214640140) (lf 516151) (lf 132506789404873) (lf 1335363)) (node (lf 56628540153895) (lf 5436448781) (lf 67627817787491) (lf 133055940280416))) (node (node (lf 95118293082253) (lf 96218677297294) (lf 119311441748167) (lf 1056889)) (node (lf 118207768879251) (lf 101717107957927) (lf 6376054815) (lf 136349106503696)) (node (lf 2214846493) (lf 680003) (lf 4501501009324950503466) (lf 102266258800686)) (node (lf 1384489) (lf 13624729743) (lf 66528306159701) (lf 1384489))) (node (node (lf 11745222795) (lf 132503030849681) (lf 66526963769429) (lf 3326245)) (node (lf 7896026205551422750854) (lf 101717107875993) (lf 106993846205060452603936802) (lf 86871887822876)) (node (lf 88521357631641) (lf 15503777927) (lf 15906726093) (lf 128655075131446)) (node (lf 58827026571307) (lf 16175079633) (lf 1990887) (lf 58827026571307))))) (node (node (node (node (lf 9518817198302440800262) (lf 102816082665643) (lf 132505178579089) (lf 1761463)) (node (lf 6420178585566483398790) (lf 1080961228892078224) (lf 119311441764505) (lf 3350935)) (node (lf 119307817394313) (lf 1116994424494424216) (lf 827491) (lf 117658213859356)) (node (lf 123705863954577) (lf 5973352521) (lf 15906480301) (lf 117660227125306))) (node (node (lf 13355835527) (lf 3288702989) (lf 1089988771796639890) (lf 8255332459)) (node (lf 10134659219) (lf 8929061900174174208146) (lf 9150562459341049888920) (lf 3211625)) (node (lf 1532061) (lf 4094124077) (lf 127008828350631) (lf 126454441230366)) (node (lf 1859747) (lf 15772262603) (lf 4722875450107657584688) (lf 123159664394326))) (node (node (lf 1138699) (lf 4058562945784431820814) (lf 14832803989) (lf 1056863)) (node (lf 954862087250813074) (lf 12685058197) (lf 1810637) (lf 10939924496)) (node (lf 121506572181645) (lf 4228309023) (lf 132506789159081) (lf 1335397)) (node (lf 96218610196615) (lf 13758980237) (lf 549502933931933746) (lf 16643981413))) (node (node (lf 25840603750411) (lf 7583703087) (lf 118211661586583) (lf 3187075)) (node (lf 118207768879239) (lf 828762948696850582) (lf 4722803383716721328160) (lf 100065759117336)) (node (lf 53328528793617) (lf 1745101) (lf 129758144512202) (lf 126455514972206)) (node (lf 7046897705) (lf 13557612686) (lf 16443662549) (lf 7046897705)))) (node (node (node (lf 1204363) (lf 129204227498123) (lf 132506252353681) (lf 66528306077753)) (node (lf 114910844559501) (lf 32439284424723) (lf 136903762043081) (lf 3260741)) (node (lf 7969822190145161576596) (lf 67624059232299) (lf 61029942616135) (lf 131951865233436)) (node (lf 123705863905425) (lf 15638012103) (lf 7584210991) (lf 128655343566906))) (node (node (lf 7305658333200028598407) (lf 12684992683) (lf 6241853525) (lf 16443613405)) (node (lf 12013723795) (lf 7852171315) (lf 1810635) (lf 3178869)) (node (lf 1302667) (lf 12685107381) (lf 66528037642343) (lf 136350046027806)) (node (lf 1482915) (lf 15772246155) (lf 132506789224625) (lf 131955757547606))) (node (node (lf 13624254603) (lf 97318524477583) (lf 48934106587207) (lf 1007679)) (node (lf 47830836387863) (lf 1499191) (lf 15101305037) (lf 9664225296)) (node (lf 10805829783) (lf 576494841190875184) (lf 1117020816129196200) (lf 16107044899)) (node (lf 127005875364007) (lf 15906611405) (lf 16443662547) (lf 136354877866086))) (node (node (lf 96216999387271) (lf 3288670225) (lf 1777753) (lf 3293449)) (node (lf 118208171532423) (lf 3825655833) (lf 123709823844560) (lf 123155503644696)) (node (lf 53328528777241) (lf 12027736542807803314182) (lf 129207784521898) (lf 136351119769646)) (node (lf 12416589993) (lf 62128917192721) (lf 16712114357) (lf 12416589993)))) (node (node (node (lf 1105927) (lf 6862972516324592599178) (lf 12470386349580669698066) (lf 576527280542253112)) (node (lf 7674566190327676371080) (lf 102816619602099) (lf 123709622493337) (lf 3211591)) (node (lf 10671595667) (lf 549473243359494186) (lf 495452590436827174) (lf 10940039198)) (node (lf 1335331) (lf 14027399305) (lf 1974385) (lf 14362001475))) (node (node (lf 92918464454791) (lf 15906250925) (lf 14564368595) (lf 16376496348)) (node (lf 1220629) (lf 7852236853) (lf 53332555767837) (lf 3252619)) (node (lf 837756402579685514) (lf 12684992669) (lf 108807456308923179341512744) (lf 12215148598)) (node (lf 98967590600866) (lf 5167996941) (lf 132506722107568) (lf 126458870415456))) (node (node (lf 1400971) (lf 792729753094504590) (lf 423386749323591702) (lf 576527829895462974)) (node (lf 47832446984199) (lf 279253966913945622) (lf 14832738461) (lf 128652524994576)) (node (lf 87971601760398) (lf 576493741410746400) (lf 61030076801067) (lf 16643981347)) (node (lf 8486322024707362447522) (lf 14027415751) (lf 16309182643) (lf 133057014022256))) (node (node (lf 11745239183) (lf 132503030849709) (lf 53332287348761) (lf 3227941)) (node (lf 7896026205551489900690) (lf 8120639529) (lf 1013430876934635680) (lf 131951596797976)) (node (lf 2214797329) (lf 118210990497927) (lf 16175177963) (lf 123157516910646)) (node (lf 15637749897) (lf 15101206729) (lf 2040039) (lf 15637749897)))) (node (node (node (lf 11208302727) (lf 3288703019) (lf 14295916691) (lf 16712114361)) (node (lf 7674638256168252833928) (lf 133603213631667) (lf 136904298930329) (lf 3244381)) (node (lf 12550643859) (lf 12550824107) (lf 15638257831) (lf 10603749406)) (node (lf 811043) (lf 8560262142083443769480) (lf 62129454063665) (lf 15704342595))) (node (node (lf 92919001391241) (lf 1433647) (lf 14832836821) (lf 134156258083004)) (node (lf 117110136283283) (lf 16443154611) (lf 15101305037) (lf 3342715)) (node (lf 12684894365) (lf 516143) (lf 132506789404841) (lf 14362001443)) (node (lf 56628540203047) (lf 7315628109) (lf 67627817787475) (lf 136354475212896))) (node (node (lf 112710479126669) (lf 1450033) (lf 14564384979) (lf 8657969249)) (node (lf 87421443301511) (lf 12416639155) (lf 1843297) (lf 85772107743256)) (node (lf 53328528793629) (lf 811075) (lf 4501501008774590709802) (lf 11677491246)) (node (lf 3288670247) (lf 13960298694) (lf 66528306159669) (lf 3288670247))) (node (node (lf 96217938911367) (lf 132503030833297) (lf 66526963769417) (lf 3162407)) (node (lf 1253401) (lf 136901614297241) (lf 133606435250403) (lf 10940022812)) (node (lf 88521357631633) (lf 1035945575462789254) (lf 15906726061) (lf 131953610063926)) (node (lf 58827831894059) (lf 15101206673) (lf 1990871) (lf 58827831894059))))) (node (node (node (node (lf 1138823) (lf 96218878664843) (lf 132506252353737) (lf 1117025763931635894)) (node (lf 1771031555610981269512) (lf 1466419) (lf 123709622509769) (lf 3178821)) (node (lf 119309428072601) (lf 1531963) (lf 860261) (lf 123155772080156)) (node (lf 88521223381137) (lf 7047094345) (lf 1080994218401956012) (lf 123157785346106))) (node (node (lf 11208417415) (lf 7315267629) (lf 1744981) (lf 8255332411)) (node (lf 1220755) (lf 8929061901273685835922) (lf 9150593986187843141784) (lf 3309929)) (node (lf 12550660243) (lf 4094124061) (lf 15503777959) (lf 128653464518686)) (node (lf 10773348927599370633250) (lf 1925323) (lf 132507057856721) (lf 14362124374))) (node (node (lf 2885787659) (lf 4058562945234340462606) (lf 16443416725) (lf 1056831)) (node (lf 954862087519248530) (lf 16443220149) (lf 1810589) (lf 95667175669776)) (node (lf 121508719730837) (lf 4228243487) (lf 136904835670185) (lf 15436374118)) (node (lf 127005338443943) (lf 14832771277) (lf 549502933931802674) (lf 128658296356966))) (node (node (lf 25840603750407) (lf 62125695688721) (lf 14430134423) (lf 3285391)) (node (lf 100615985488019) (lf 1515577) (lf 4722803383716452892704) (lf 102264782405656)) (node (lf 6509830175) (lf 14228750536) (lf 129758144512170) (lf 128654538260526)) (node (lf 11879653543) (lf 1712209) (lf 16443662517) (lf 11879653543)))) (node (node (node (lf 1335435) (lf 102816082649227) (lf 8855446076609772716176) (lf 66527500640313)) (node (lf 97317584773257) (lf 63225878470707) (lf 119311441666201) (lf 3293509)) (node (lf 7969822186296669536392) (lf 4501284810151336230954) (lf 57731273252903) (lf 133051376877596)) (node (lf 725166411895472272) (lf 13490512009) (lf 7449960551) (lf 131953878499386))) (node (node (lf 1122313) (lf 15906218155) (lf 7852466261) (lf 16443613373)) (node (lf 14161207443) (lf 4094107701) (lf 1728715) (lf 3277173)) (node (lf 1532063) (lf 12685107373) (lf 62129454243881) (lf 11677319203)) (node (lf 1417385) (lf 1679437) (lf 132506990739664) (lf 133055269191766))) (node (node (lf 1171595) (lf 96218744414351) (lf 52232641470487) (lf 909407)) (node (lf 47832447000599) (lf 31339772796967) (lf 123709890863261) (lf 117657408552976)) (node (lf 10805829775) (lf 576494841190875168) (lf 1117024664621220008) (lf 16107462768)) (node (lf 127005338427527) (lf 14832738445) (lf 16443662515) (lf 131957099724906))) (node (node (lf 9731956871) (lf 7583703081) (lf 53332287348821) (lf 3326217)) (node (lf 118209782210711) (lf 8120639543) (lf 123709823844512) (lf 10201374744)) (node (lf 2214830097) (lf 14430052551) (lf 1941613) (lf 102266795671606)) (node (lf 11879653513) (lf 15101206733) (lf 16443416757) (lf 11879653513)))) (node (node (node (lf 4764803079) (lf 8633913991695816810658) (lf 12470512450370236071954) (lf 576527279736946744)) (node (lf 7674638247921714299016) (lf 102816485367955) (lf 136903762026649) (lf 3293511)) (node (lf 10671595659) (lf 103916399648939) (lf 15638257891) (lf 95668115193886)) (node (lf 319523) (lf 15638143177) (lf 62129856913489) (lf 15033172035))) (node (node (lf 92919001325703) (lf 15906349229) (lf 14832804051) (lf 16376496316)) (node (lf 86321931657363) (lf 12416622771) (lf 53332555702301) (lf 3162491)) (node (lf 51131384569877) (lf 851282596235411612) (lf 108807751488355205353373736) (lf 12482723875)) (node (lf 1368103) (lf 6241787981) (lf 1085497268139327664) (lf 128657893703776))) (node (node (lf 1663115) (lf 96768768688270) (lf 423386749323493398) (lf 8658034801)) (node (lf 87421443301523) (lf 279253966913847318) (lf 6510338135) (lf 131951059927056)) (node (lf 1318945) (lf 581699) (lf 4501501009324950700106) (lf 16644333688)) (node (lf 8486285992611741450374) (lf 14027415695) (lf 1099011914909499570) (lf 136355548954736))) (node (node (lf 96217938911371) (lf 97318524493969) (lf 66526426882121) (lf 3260709)) (node (lf 7896026202252887867526) (lf 8120639513) (lf 1859683) (lf 133051108442136)) (node (lf 6509830169) (lf 15503909063) (lf 132507057873101) (lf 12214640694)) (node (lf 8560118009301034123400) (lf 16174948553) (lf 2040023) (lf 8560118009301034123400)))) (node (node (node (lf 13355786375) (lf 4094009387) (lf 16309215443) (lf 16712016089)) (node (lf 1204243) (lf 133603213598867) (lf 136903761928345) (lf 3318163)) (node (lf 1286291) (lf 103366643826858) (lf 128108608413863) (lf 117658348077086)) (node (lf 1368227) (lf 1663051) (lf 4722875450107926216784) (lf 16107044931))) (node (node (lf 110512261243017) (lf 61026184060967) (lf 16443449557) (lf 134156258083004)) (node (lf 99516339658901) (lf 12685090997) (lf 1843421) (lf 83572547584016)) (node (lf 14832378013) (lf 516127) (lf 136904835915977) (lf 14362632278)) (node (lf 56628003266567) (lf 14027432139) (lf 67627817787443) (lf 15704342629))) (node (node (lf 918828892453707914) (lf 3288719405) (lf 119311441748119) (lf 1056881)) (node (lf 100615985504407) (lf 12416639143) (lf 53332555800657) (lf 86871619387416)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 130307900334283) (lf 117659421818926)) (node (lf 7046766631) (lf 114362766901390) (lf 13724904574675183108148) (lf 7046766631))) (node (node (lf 10671480967) (lf 132503030800529) (lf 66526963769369) (lf 3162411)) (node (lf 3246879176145877778452) (lf 136901614280857) (lf 128658297348258) (lf 95667980976156)) (node (lf 123705863954589) (lf 1646665) (lf 16175177933) (lf 133053121708086)) (node (lf 58827026554891) (lf 16174948497) (lf 1990839) (lf 58827026554891))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6e36882670ec1 0x1f7613882650d8d 0xf823efc39106cd 0xe241f047e187ce) (w 0x1f742d247e387ca 0x1f242c687648fcb 0x162c2c987688fcf 0x18c12147e78fce)) (q (w 0x1fae13183528fd3 0x1ef23f6c1bd0a29 0x1bc23f7c7b50a5a 0xfcc1f047f188fe) (w 0x1ed23fac0750fe7 0xd4a3f8c7cd0fe2 0x123c1b347f784e2 0xcf419d87588ff3))) (q (q (w 0x1ff617b83528ff7 0x59c3ffc4d909cd 0x200e2c586549003 0x201619d82ef05a5) (w 0x12c2403c1b70a25 0xefc3ef4809874e 0xd9a406c3e31017 0x1aa21f9c3f307f2)) (q (w 0x15cc33a86a98d6a 0x15cc354868a8ceb 0x84412d457386be 0x203e1f384e68d53) (w 0x204625885d10ac9 0xd4a14ec29d063d 0xc9c386481384ca 0x205e06e8154902b)))) (q (q (q (w 0x20662c4858f0f91 0x1f92406c80d07c9 0x7f412147e58a5a 0x59c0b186d09037) (w 0xcf419c875a903b 0x208630785a4903f 0x4a411c35309ce 0x552412c1a3053e)) (q (w 0x1ae43404827830a 0x20a613282408d03 0x18da415c52d0c2d 0x16ba416c22d045e) (w 0x15d42b2482f8aea 0x20ce19f83509063 0x13ca41ac49b09e5 0x1cfc009483787f6))) (q (q (w 0x20ee04187589073 0xd4241ec2fb0211 0x101c279483f8672 0x210e33087209083) (w 0x1392422c6610dd9 0xd0438d484789b2 0x47c09180129093 0x213633087869097)) (q (w 0x213e09287391095 0x4a428c7430025 0xfd41b348538e72 0x13cc42ac4cd0992) (w 0xddc1ee485789de 0x13341f784f090b3 0x215c24d849506ce 0x2176264836690b7))))) (q (q (q (q (w 0x12143fc485f899a 0x218603c88508ff3 0x1cfc431c0790025 0x1d82432c86109ae) (w 0x20c3af48678106 0xd9a433c86709ae 0x4b4009486987de 0x21b605580fa90d7)) (q (w 0x1ec2437c7350025 0xd9a438c77305de 0x11cc3c04873898a 0x1ef243ac7750ee6) (w 0x21e63ba887785de 0x4a43dc08304ad 0x199c341487d8256 0x6d2333c6770526))) (q (q (w 0xb8c12d46778e7e 0x69c335867a8d07 0xd7c15886910cd7 0x19ee19d87188563) (w 0x1c8243ec73f10f9 0x1e1243fc4db09ae 0x94a440c78709ae 0xcec41d48838422)) (q (w 0x19d40d34885867a 0x221e27e85668ceb 0x217a444c0830dc5 0x1cb2445c729080e) (w 0x1964396488d8cb6 0x196c3de488f8e42 0x51c06348918cc2 0x1d7a0a3c2c5088a)))) (q (q (q (w 0x212449c71709b6 0x22561f183dd00a6 0x13c41ee83c106cd 0x22661d484b0912f) (w 0x226e39485890e4d 0x1c2244ec1cd04b5 0x1e4244fc78b064e 0x1c5a450c70f064e)) (q (w 0x1ec2451c33f067a 0xd4a452c72d09b6 0x1cc400948a7867e 0x1e9426c871e9153) (w 0x1364392487f90fe 0x13e439348ab8f6a 0x13e43db48ad8e56 0x22b426c87bb115f))) (q (q (w 0x22ce15d80c69163 0x22d63a184d90e29 0x1ec45bc20f04ad 0x22ee1a382449173) (w 0x15320ebc19f03ad 0x22f62d985b10726 0x22fe2c7858b0f9d 0x23061c883970b69)) (q (w 0x230e3e785910ed1 0x230c2c685890ecd 0x15c2b585029187 0x1d7c239876c918b) (w 0x23262c887b6918f 0x14ec1ce48cb8ec2 0x8dc2b548cd87ee 0xd9420748cf845a)))))) (q (q (q (q (q (w 0x33c16b48d186c6 0x37406b886a91a7 0xdec1f148d582aa 0x23660fe831291af) (w 0x236e32986450fd5 0xa8a46ec4790c29 0xc0a46fc31f0162 0xd3a470c1af0366)) (q (w 0x7b414048e382e6 0x239e0f481d491cb 0x236a474c07f0025 0x236c36148eb82f2) (w 0x23b6040806f0e2e 0x1bc47681790d85 0x11fc30a48ed89b2 0x192c14785c491df))) (q (q (w 0x23ce1bc83e491e3 0x7cc1ce48f58026 0x3b4074801291ef 0x23ee1f383e291f3) (w 0x23f630085fd0f95 0x23f43d485fb0f5d 0x2ac076886a91fb 0x7f4123486b82aa)) (q (w 0x198a47fc6530c9e 0x69c00286710d72 0x16d20ffc1fb03fe 0x113c16a490187ae) (w 0x113e329864b0b8e 0x1ec22e3c441018d 0x1ea2481c7cd0c02 0x240e48185f50bee)))) (q (q (q (w 0x1fc03c81290025 0x241e3968757120b 0x1eba484c2ef0fa5 0x1ec2485c5f30bee) (w 0x243648587d90bfa 0x243e3b985ff0f5d 0x243c30285fd0efd 0x19943318004921f)) (q (w 0x19961c4837c8cc7 0x168a488c28705b1 0xbc4477491387da 0x245601483e291df) (w 0x19961f2866507c1 0x86a469c2ed11a5 0x96c12c89178456 0x246e12e83509233))) (q (q (w 0xd3a48ec28705a9 0x9741a9491f8642 0x67c0d0825a9243 0x1be248cc9191247) (w 0x1572492c2ed05de 0x67c0ea492789f2 0x24a6177875883ab 0x1852478c4f911e1)) (q (w 0x20410a492b85e2 0x24b602881251096 0xc52497c3f706cd 0x24c6329864b051e) (w 0x1baa499c1bd048d 0x1fc432493585da 0x24e60d28500926f 0x15b249dc07f02a9))))) (q (q (q (q (w 0x24fe02a893d80ae 0x184a4a0c3a707c9 0x15b24a1c7b90fde 0xd4a4a2c05100a6) (w 0xfb42cf494785de 0x23ae17788ea9293 0x17124a5c5750acd 0xac12c494d8bb2)) (q (w 0x2546193834e929f 0x95a4a9c6530c8a 0xa3c16949558422 0x1764190863892af) (w 0x14b41f685a492b3 0x25762ba863492b7 0x23d24a4c52d1291 0x103a47ac129029e))) (q (q (w 0x15941b983c90aea 0x24e41f283e112bf 0x25862f985f510a2 0xf941f0850112bd) (w 0x258426b873f1072 0xe9c0968129029e 0x1bb24afc5f30bea 0x1cb24b0c6df09b2)) (q (w 0x17dc43c84d905de 0x23d24b1c2cd10fe 0xde400948f5825a 0x241c1f2812d0252) (w 0x241e0a585f70eae 0x24d44afc18112bd 0xe9c26b890710e2 0x241e1778963059a)))) (q (q (q (w 0x1ef437685f712bd 0x258c17782ed120e 0x1dd42fc87bc920f 0x17e42fb877292bf) (w 0x1ec4302878092cb 0x25964af84d712ca 0x15d436789490f59 0x1bac2b281810ade)) (q (w 0x1ea439f82f70a02 0x193c32286030c0a 0x243c2dc8965074e 0x23d24a4c90709ae) (w 0x135c4a487730e6a 0x168247ac907074e 0x1b443dc87ef04e2 0x15940c0856f0aea))) (q (q (w 0x180c17b85010dda 0x23d43a187750bfe 0x18241d3864f0c8a 0x1c6247ac90712ca) (w 0x18144a4c77509b2 0x23d648388f510fe 0x241e26c89630e31 0x4a410a807d0025)) (q (w 0x21ac4b3c051025e 0x15b42b281a10afa 0x21ae2fe86011272 0x20e42be81270429) (w 0x1fc041856d0aca 0x17cc46a850100f2 0x1cfc43889350bea 0xe9c47a886b0ee6))))))) (q (q (q (q (q (q (w 0x25a614785c8926b 0x241a4b5c56f0b45 0x24da483c4d7126a 0xbdc37588d50252) (w 0x18144b2887f0e7e 0x23d426b8907059a 0x1bb44b388d4920f 0x1d0c4b282f711ab)) (q (w 0xbb446a493590fe 0x15b42b2857d126a 0x21fc3a188f5074e 0x17cc28048d5920e) (w 0x180c28048f58bea 0x23d443c89358bfe 0x2356483874311aa 0x235430285f710f1))) (q (q (w 0x1f6c12148d5920e 0x241e13382428fb7 0x4bc009894f0429 0x103c0488129025a) (w 0x6842be85750af6 0xf841c4856d0aca 0x130c439493787ca 0x174c4b2c4b110e7)) (q (w 0x23d449a85210c0e 0xf841c48937034a 0x118c4b245d387ca 0xf941f083890ba6) (w 0x1d822e9c3a7029e 0x1f6e329864f0fb6 0x15f445a892d0321 0x17f449c85650ada)))) (q (q (q (w 0x174c43f8601074e 0x8540988012926f 0x22d449b807500de 0x15b402885650afa) (w 0x21fc30085fd1272 0x24ca49bc3a70ba6 0xd9a4b3c6530c9e 0xdbc4b6c4b10986)) (q (w 0x15ec49b83e508c6 0x18042fe89390aca 0x174e1d385d310fe 0x118c1b7857b12d9) (w 0x17f449c83e50aca 0x24de1d3887f0c02 0xa441c84d710a1 0x4b409483e508d2))) (q (q (w 0x174c1d3893702aa 0x21ac094886488d3 0x11a42e983a700fe 0x23b43ed87b88ba7) (w 0x18446a806f0102 0x15d4234856d03f2 0x18042fe89390aca 0x1f6e1d385d310fe)) (q (w 0x11aa432c8b50025 0xd9c1b783dd0722 0x2ac25884c310d7 0x15ec3ed88650842) (w 0x24e42b6856500a2 0x174c43f86010bfa 0x20b2234c3a708d2 0x86c2e9c1b30be2))))) (q (q (q (q (w 0x1f6e25881310986 0x20b446ac43f0be1 0x2ac10d846b0366 0x10842fe85f70262) (w 0x13642ae8726926f 0x22ac458864f0c96 0x21fc2fe84690c02 0x25b42ae87b692db)) (q (w 0x22ac458864f0c96 0x21fc2fe84690c02 0x7e43ed839f12db 0x17f42fb88b508d2) (w 0xd523edc87f0842 0x21e4390870702b2 0x6f412241598c8a 0x25c6098886492df))) (q (q (w 0x25ce17880cb05a9 0x25d63fc80db08d5 0xbc44bbc28f05a9 0x194c322835292f3) (w 0x6dc129825d12f7 0x1bec0b8865305a6 0x181438c828f1096 0xbc42fe84d90e56)) (q (w 0x1c6439686c30e36 0x21fc2fb860509b2 0x25ca425c075116a 0x1c844b9c787051e) (w 0x25f63ba87bd0f76 0x17dc2fe89611096 0x212e329887f0c0a 0x1c5a47fc1bd11fd)))) (q (q (q (w 0x1c6438d88ff1096 0x25844be84d90e4e 0xe841ed897112ea 0x17dc30284690ca6) (w 0x18430088ab0bfa 0x219443f84210fb6 0x130c262886a8fb7 0x10843ed84b10156)) (q (w 0x1f7a3edc87f10ca 0xf743efc4c3098a 0xaf431c484b8962 0x23b2435c31f11be) (w 0x1c8438c872d05e2 0x1b44131815891bf 0xc8446f84d90ec2 0x8620acc08100de))) (q (q (w 0x21ae31d886b045e 0x22d4234812502b2 0x12b42fe85f70c0a 0x212c1d087f912c2) (w 0x11743ed808106f2 0x25cc3dd415990fe 0x194c26c87750f7a 0x1fe44b0815911be)) (q (w 0x181422e884b0742 0x21fc1bc85fd0bee 0x25a438d41598fb6 0x212e32587190e56) (w 0x1dd43dd89690f0d 0x22c4325884b09b2 0x237e32585c89097 0x76c196832f0369)))))) (q (q (q (q (q (w 0x259c0fc81ff063e 0x237c143828b0522 0x1edc3ba87bb0ec2 0x13643a087970f66) (w 0x212c00a88b1116a 0xde40ac846b0822 0x1843ed80810042 0x18142fe86011156)) (q (w 0x1c5a0acc46910fe 0x1c6439686c311d6 0x1bc04081590e42 0x21fc2fb86050fb6) (w 0x12bc1f24159809e 0xfdc2c341ff88c6 0xa462f883670c6a 0x11ac22480e50185))) (q (q (w 0x1cb447586c28fb7 0x57c46d484b89b2 0x57e42587210da2 0x212e3b084d90e2d) (w 0x21fc2fb896302bd 0xffc3ed87f912c2 0xe8414886350b0e 0x5641bc83e307ca)) (q (w 0x252423485f70bfa 0xb5a0afc87f0c0a 0x57c21f846b0192 0xe84256829112c6) (w 0x21941bc83e507c6 0xcc4196832f0262 0x6f42fe85f70ca6 0x22ac42586051292)))) (q (q (q (w 0x21fc0ac81ff0c02 0x176431c415f88d2 0x1f6e1bc897083ff 0x22ae0ac887f07c6) (w 0x56443f87db07c9 0x1f6c256886a8fb7 0x22d42fe860502be 0x57e099846910fe)) (q (w 0x118c1b788731131 0x21ca3edc3a907ca 0x21ae1f284b106de 0x22c63db84d90e4d) (w 0x1e1c46fc1fd1261 0x237c38d48eb8f76 0x17f447584d90e56 0x22c443f86051292))) (q (q (w 0x57e0af884b08d2 0x212e31d82c70c69 0xd9c1fb82910b0e 0x95c11a86348523) (w 0xa440d985d30be2 0x1064254829187c6 0xe842fe85f708c6 0xd9c1b782908ba7)) (q (w 0x95a148c5fd0bee 0x95a458c22f046a 0x18ec476c22d0462 0xc6c12d48ff9162) (w 0x2ac43280271232 0x18ec31a843f08d6 0x21fc0ac87db08d2 0x10fc235493182be))))) (q (q (q (q (w 0x219418d80270c72 0x95c12c89370436 0xf5449885870b56 0xa442e987db116a) (w 0x23fc234887f0742 0x95a148c15902be 0x86c0ec886583ce 0xf8c45583791232)) (q (w 0x181445a88ff0522 0x5640af87db0c02 0x762148c46910fe 0x95c12d81e7004e) (w 0x1f6c0fc896c8fb7 0xdbc1f1880b08d6 0x174c14884c306ce 0x22d4234839f0742))) (q (q (w 0x21fc0ac86010c0a 0x118c435415f82be 0x57c231c3e50523 0x96a0acc87f02b2) (w 0x174e48c815f80aa 0x18ec31a82c70be1 0x1cc427c87ec8fb7 0x1cd43a387531246)) (q (w 0x193c1bc80130e96 0x17f4300860508d2 0xa4402b812906d2 0x15bc2ab429182b2) (w 0x202c21f863510d7 0x192c076887f88d6 0x12bc1f181590c9e 0x22ae148839f095a)))) (q (q (q (w 0x22d600989231151 0x56402b81291156 0x1ce447c887e9157 0x193c32588ab11be) (w 0x12bc1f18159025e 0xa441cf8057095a 0x6f412b87669247 0x161c169821b0b56)) (q (w 0x18e431a82f1046e 0x1fe4405843f0de6 0x1e3447c828f08d6 0x248c3a587d31263) (w 0x4bc2fb84690ca6 0x12bc1f183a102b2 0x248e1488057095a 0x1f1c3c588df1155))) (q (q (w 0x4bc30084691246 0x7f42ad48ab82b2 0x18e4190831091bf 0xa3c235880b087e) (w 0x13e43a3878b11f2 0x4bc30086530c96 0x12b425783e302b2 0x22ae455829100ae)) (q (w 0x1d2c3e989310f8d 0x17dc23486531156 0xe840ac812f0c02 0x15c25684af07c6) (w 0x237c3b548ab8522 0x161c10d85ab04ae 0x18e431a856f046e 0x23e4235880b087e)))))))) (q (q (q (q (q (q (q (w 0x192c3e887530f22 0x4bc2fe84690c9e 0x12bc1f183a102b2 0xa441cf8057095a) (w 0x23e427c887e9247 0x22ac3bd87350ef2 0x12b425783e31246 0x11a4327864b00ae)) (q (w 0xa44300860502b2 0x15bc31a487f873e 0x248e20885c89157 0xa46148887f07c9) (w 0x21fe261841b0961 0xf2425885cd0c69 0x24c643f8367098a 0xc842e988d90ebd))) (q (q (w 0x20e444086390056 0x1094096812f0872 0x24c443984b10252 0x11a4329864b0f56) (w 0xf941f0838902b2 0x23643b049378522 0xac19085d311b3 0x10e400988810c72)) (q (w 0x4a4212812d025e 0x1edc49888730962 0xe2449b84d70e86 0x194c32583e507c2) (w 0x24c6148815908d2 0xe7c327864b124d 0x1d840fe87b51262 0x220423487b70ba6)))) (q (q (q (w 0x24de1488159025e 0x18e42eb82b90541 0x1eec2ff85e51293 0xd9c09784af126e) (w 0xac1bd837309fe 0x4a400983a108d2 0x24c41d4874302b2 0x25262ff8948926f)) (q (w 0x17941b383f71285 0x12bc43b89490bb2 0x56409483a10c8a 0x17fc3ba893707c6) (w 0x11a427f85f30f7a 0x135c2fd89310e86 0x1d8243bc159025e 0x250e12b88df91be))) (q (q (w 0x8dc10d85870b56 0x192c31c86350ade 0xea41d0839f0c9e 0x11a43db87431262) (w 0xa44440893707c6 0x258621c84249293 0x16042d5821b1285 0xe7c327864b0ade)) (q (w 0x1edc3a189310752 0x1d0e148888108d2 0x1dd443c828f089d 0x6bc11888bd0c06) (w 0x22043a1863b066e 0x17ac2f7811b0bb2 0x24dc1f1812f1292 0x21dc3dd81590522))))) (q (q (q (q (w 0x23fc46c474389ae 0x11a43db86530c96 0xa4444083370642 0x161c45888de91b3) (w 0x1d0c46c863b0ade 0xe7c327864b0bde 0x252408d88810f6e 0x135c23483a1025e)) (q (w 0x1d0e0ac82911262 0x1d8430488eb12bd 0x161c0d988b10be2 0x11a43db89310742) (w 0x257c47887b491b3 0xb1c2f886090bea 0xd9c1fb88d90c76 0x22044a485d90e86))) (q (q (w 0xf8c43b87bb025e 0x24c41d08159126e 0x11a426b87b70522 0x21de1fb83e28e87) (w 0x1d0e49884ad0e85 0x56246cc5ab0b0d 0x13e448648df825e 0x15bc31d48eb9206)) (q (w 0xc4c2ad88f18642 0x24de329864f0c96 0xf8c0da88d91095 0x23fc12b802b038a) (w 0x7e40fe875f0ba6 0x4c49b873f0f56 0x237c4408129095a 0xea43a187ab0e7e)))) (q (q (q (w 0xa44498839f0742 0x16ba148c15908d2 0x192c2ae47438a76 0x193c12148df8c9e) (w 0x24c613180610ca6 0x241249bc32106a1 0x1cfe14881590e7e 0x23a24a1c12902b1)) (q (w 0x56239ac73500f2 0x1ce2431c29110c6 0x218a39cc159025e 0x1ce4148815900fe) (w 0x241239cc1fd1286 0x56423487390e96 0x9742da47398522 0x2416221863a90c7))) (q (q (w 0x23a60ac88e90521 0x2526148807902b1 0x252447489670e8d 0x56439c89430e6a) (w 0x1804302829100c2 0x1ae434d47358e7e 0x4a445446878d0e 0x1a6e03c807f0106)) (q (w 0x1cd614881590e6a 0x237a39cc5d90c29 0x24c4368473f873e 0x4bc44081fd00e6) (w 0x219c23484d70f6e 0x56439a82910896 0xa461fd84ec82b3 0x185a234c07f102d)))))) (q (q (q (q (q (w 0x4a442947358a56 0x194c32287f6902f 0x1da413186d690cf 0x237e23c86169103) (w 0x23a611e82651101 0x20aa440c7dd1101 0x176430949318c8a 0x25263ee85a29287)) (q (w 0xd9a4afc37707c9 0x12f42584963897a 0x25c6296861292db 0xf824b9c43d06cd) (w 0xac1ef497d8106 0xdbc1ee497f8046 0x260e0d982849303 0x15324c2c85f09d9))) (q (q (w 0x261e2d785b303e2 0x2626240848706cd 0x16ca4c5c231066d 0x12641b3498d87f6) (w 0x26461c58366931f 0xcda4c9c98908d5 0x14ac0fb49958572 0x266629685a0932f)) (q (w 0x21a24cdc21304b5 0x20c1f2486987ea 0x1b863708012933b 0xd9a0d4c1a90025) (w 0xe44277499f880e 0x268e25f89a189e2 0x18d24d2c43f0c69 0xfb427349a78bc6)))) (q (q (q (w 0x26ae193883e9353 0x26b63268641069d 0x138a4d7c3a707b9 0x26c6325864108ea) (w 0x1b224d9c4bf0c71 0x199c0d349b580c6 0x26de15685bf0ccf 0x138a4dcc64b08a9)) (q (w 0xc6409a49bb8966 0x149449c49bd8162 0x17f430085008a4b 0x26fe32d834e8a03) (w 0x10a4e0c65f0ca9 0xd9a4e1c01f071e 0x16d24e2c49b092a 0x185c4e3c25d0a56))) (q (q (w 0x263a4e4c2f706a6 0x10044cf498f8926 0xd9c1e48568933f 0xc7a4e5c3911016) (w 0x185a4e6c2bd058e 0x115a4e7c52d08fe 0x10a4e8c0cd08ea 0x26604e80990036)) (q (w 0xf82432c86504b5 0x19524e9c057009e 0x15ec2b249d58fce 0xf8a4ecc3a313af) (w 0x6040aa49db80e6 0x277e069845693bb 0xd7a4f0c1e703ad 0x14b428846918d22))))) (q (q (q (q (w 0x1d943b487e713c7 0x5960b284e693cb 0x1da429689290c2d 0x27a60bb84e293cf) (w 0x27ae1f0802507b9 0x24aa4f6c3e709c1 0xfec4f5492b88f2 0x279e4f3876493df)) (q (w 0x1c5a43fc3a710fd 0xdf24f8c6c700e6 0x13b24f9c3dd13d6 0x33422b49f58912) (w 0x21fc2bd836693ef 0xf341e484ec90ff 0x1d6c097871693f3 0x27f623a89e893f7))) (q (q (w 0xd7a4ffc8c709c5 0x5dc273468b8d16 0xd041a289fa9403 0x1d8442f89a68683) (w 0xe8c4f949fb8cba 0x28161b388691407 0xd7a4b6c3a512d9 0x27b44f9468f8d1e)) (q (w 0x5ac1a749ed8746 0x1842504c2f7140f 0x15ca505c52d0cae 0x24a41a74227844e) (w 0x14540ef85368ae7 0x5e44f841df8a22 0x1ac009453782ce 0x45c47c8155022a)))) (q (q (q (w 0x5e438b86ff0d8e 0x1cc40ab816702e6 0x23e632c84e08e63 0x105c343c68706bd) (w 0x27c62618634882f 0x2836451812f103d 0x135c40484bb0ec1 0x132431a4a0f8ebe)) (q (w 0x1d84509c5e51423 0x12cc31a4a158cb2 0x284247cc8f9142f 0x10f42794a1990fe) (w 0x12ec4044a1b89e2 0x1db42ff89e6943b 0x17cc50c8761118e 0xf9c47c49e78bfa))) (q (q (w 0x1db450c8761118e 0x21fc2f989870bfa 0x217c31a48f993ce 0x28664cf898693cf) (w 0x27b250fc87f13cd 0x287c3b088c7142e 0x17f443f88f906ce 0x283c50248f98be6)) (q (w 0x24a430949ed82b2 0x1d943b4852d0bb2 0x23e42f9876d0bfe 0x261a507c5fd13da) (w 0x21fc2f98a0f07f6 0x285e4948614941f 0x17645078761118e 0x17cc3b685ff11f2))))))) (q (q (q (q (q (q (w 0x1d8247cc5fd13da 0x196450a87691432 0x17cc3b688f90cae 0x14e42d748f990fe) (w 0x23e62fd88f893db 0xd4a507c2f7137d 0x195c3b64a1585da 0x2a445949fb93f6)) (q (w 0x13fe0d284fe8153 0x74a152c1a30549 0x69428141d3833e 0xa8e0d182a28a07) (w 0x85a10ac1a10429 0x68410d42178342 0x8660d082188437 0xa9a0ecc19f03b1))) (q (q (w 0x68c15042a78346 0x22ce0cf88e68543 0x245a473c1a511e9 0x69449a48f58342) (w 0x14060d28500922f 0x14d21a0c3430681 0x14242ef45358a0e 0x200633088008bbf)) (q (w 0x1782101c1990405 0x66c14945e18a12 0x10561ad84148527 0x702100c1990401) (w 0xd5c1b641c1832e 0xdae1ab836a86db 0x23320cec19d09f5 0x196447744fb86e2)))) (q (q (q (w 0x23be03b899a919b 0x24b249ac65d1351 0x14244db492d8342 0x1f962c587e49337) (w 0xb52462c1a51189 0x135c22b49a9868a 0x286633084e2936f 0x167a4e8c4d913a1)) (q (w 0x19644e74a1f8cba 0x208e32d8822939f 0x69a002c6690009 0x19cc0d346698ce2) (w 0x69e33c81a68ce3 0xd7a339c68906bd 0x1af4315435f8d1a 0x18ae35b862a8cf3))) (q (q (w 0x1a4a344c6b90d41 0x1ae433e468d8d72 0x19fe35c867e8cfb 0x19c2315c6b90c55) (w 0x1aec33946718d76 0x1a2e35a868a8ce7 0x19b21afc6ab06bd 0x1a7c34b466d8d3e)) (q (w 0x1634f80048d27 0x19ba347c69f0d1d 0x67c009466f8d0a 0x6b60d68012833f) (w 0x4a0d2c1a50025 0x6840094195832a 0x68e0d180128343 0x4a0d5c1ab0025))))) (q (q (q (q (w 0x1d1400946858e76 0x1a7e38a80128d2f 0x4a350c7470025 0x1d3c00946ab8ea6) (w 0x1ade37e80128d6b 0x4a35cc7570025 0x1b1400946bb8e96 0x2e00581b48027)) (q (w 0x6d2007c00f0369 0xd740ce40118022 0xf2446c419d8a0a 0x14160cd899a836b) (w 0x231235ec6570fc9 0x136c4ef46c580aa 0x21fc2e689e68dfb 0x15bc4f3471591f2))) (q (q (w 0x1d9c2c7852d0b3e 0x68a39dc7690e2a 0x1cea3a2c00f0016 0x254a39dc3e70802) (w 0x163c32a474785ee 0x1d3e02a82188e97 0xf2420089fb0ed1 0x1d5e1d089f28ea7)) (q (w 0xfec1fe86bd0ed1 0x17cc3b6876507ce 0x175c067891c8fcb 0x24a424a843f0dc6) (w 0x1d7c27f87e509da 0x1c542f9876d0bfa 0xd9c25d841b0682 0x261a1a0c5ff0eb2)))) (q (q (q (w 0x195c3b484bb8afe 0xd042f9876d0ea6 0x12c42e6873a8e2b 0x12f42f9876d077e) (w 0x17f41a087150eae 0x34c4d443418eca 0x1cee46186548e2b 0x161a3a9c2f7069d)) (q (w 0x21fe31c87e5846e 0x62c27848c59422 0x86246cc4cf0806 0x24842d948f980a2) (w 0x254e48f863a923b 0x1c5a4cdc6290ca9 0x5844efc6ff0236 0x26e432a49fb82d6))) (q (q (w 0x17ec1a04a11819a 0x1c1be83e28683 0x15bc2cf4a2180a6 0x2896011819e9447) (w 0x289e1a789590c29 0x28a633886a50a69 0x155a515c06b02a9 0x189439d4a2d89f2)) (q (w 0x28c64048767145f 0x1952519c9371365 0x1f745194a358c4a 0x28ce3b483fd02ae) (w 0x28ca51bc3691281 0x13bc2768a310872 0xd043b5885d06ce 0x28ce17383529463)))))) (q (q (q (q (q (w 0x12bc4e989eb1151 0x28c65068a309473 0x28c6518885d0521 0x26cc19089fb069d) (w 0x125421f86e305ee 0x1db41b38a0d1462 0x25d407288a893f7 0x60c44989931463)) (q (w 0x28ee17b88669327 0x1da436389930dc6 0x15c14883fd07aa 0x13b427781570962) (w 0x1b1c51d87689327 0x60c0c282910dc6 0x55c4c984191126 0x5a43a3499389de))) (q (q (w 0x1db427883fd0d8e 0x5a40ab874682d3 0x46c3ad86ff0eda 0x125444986e3025e) (w 0xd9c4fd89930902 0x18d20b4c76d10ba 0x21fe2f5874790fe 0x8524c9c5eb0c69)) (q (w 0x15b449f89fb8636 0x18d411b8587074e 0x239c14885eb0c72 0xd9c0b4849310ba) (w 0x21762bc85b082d3 0x14d251dc2c70c75 0x13541b341e583ca 0x10f44d244d589a6)))) (q (q (q (w 0x22a24d2c7db0a6b 0xe242d74a3d822a 0xe4c2d84389871a 0xb240874a3f8b66) (w 0x290e12e883e9483 0x184430b82b30bbd 0x18440f286148567 0x1a9633986a503cb)) (q (w 0x12e6345869d0971 0x17142e180a30829 0x15dc1d28564882b 0x16941de82268d17) (w 0x27ea113c52d0b3e 0x15942b3822d075a 0x89c3b485750c76 0x1db43ae87630aa2))) (q (q (w 0x89e28589390966 0x10521dec167069d 0x8b410a44158d0e 0x1a7631d831b0d0f) (w 0x21cc1c48a3108d5 0x12a43ed469d8d3a 0xe941d6869d0832 0x180449c85650ace)) (q (w 0x11433143ad8aea 0x198e15e85f0808b 0xd3a34ec3190c71 0xe5c41749fb85ce) (w 0x2cc2124a318722 0x291e4cf84f0948b 0x292617b846d0c2d 0x292e523848109dd))))) (q (q (q (q (w 0x1f6a526ca311081 0xc844d94a4f8afe 0x44c05280c694a3 0x25641a740a58222) (w 0x294e440835292b3 0xd9a52ac57f0c69 0x120c1b34a578a82 0x125c1b34483891a)) (q (w 0x15dc2d7448d893e 0x291652284b0893f 0x233e2be88cf0c75 0x29662be832f0c75) (w 0x296e2f6832d0c71 0x297618f80b10545 0x806334867f0401 0x18ea52fc5f71489))) (q (q (w 0x1392530c57d066a 0xf40884a6382f2 0x299e115828094cb 0x29a61b1836502d1) (w 0x127a535c99f105d 0x5dc50c449f933e 0x29be11b863894db 0x29c61e683c30961)) (q (w 0x28021e3c3c706cd 0x16c0494a7388ea 0x29de2c0863694eb 0x21cc1b3857f134d) (w 0x10d45224a798836 0x14e43b24a7b9012 0x29f63b3858f1186 0x29fe1ee838b13e5)))) (q (q (q (w 0x2912540c4351011 0xe8c1b34a838742 0x2a1e1178214950b 0x2a2603780691151) (w 0x170c2e482ad0bc1 0x110c21c88088bc3 0x21fe43f83669517 0xd9a546c3651505)) (q (w 0x43a4c9c8731326 0x2a3e1be8029003e 0x298e1ff8a630d8d 0x14445481310429) (w 0x159411783e113d6 0xdf2548c3a70ada 0xfe41f2871708d2 0x1b8c3ee853702ce))) (q (q (w 0x1384272847502ae 0xf9c2fb875f0b46 0x15bc2fa87e70ed2 0x298c47383a70aca) (w 0x1d844738a9107ce 0x18943a587648fbb 0x17d43ee876b0ece 0xd9c2bd87da8fbb)) (q (w 0x2a4602883e094c7 0x15d451885350941 0x2a0621e8a809527 0x28e254ac37107b9) (w 0x2a5e4048a398166 0x2a6634a83e90ce5 0xdaa54dc6730d29 0x138a54cc4e51532))))))))) (q (q (q (q (q (q (q (q (w 0x2a7e3b08a9d8e62 0x2a86135826f0cd5 0x13941f4869106a6 0x1774397875d0ec6) (w 0x181439889290c26 0x1da4296847b08fa 0xeb2551c6010eca 0x2a8c23f86e308da)) (q (w 0x1dac3ee876d153e 0x1cc454c43ad8ec2 0x279429685130032 0x112c3ae87630ed2) (w 0x2a7423d847d09f2 0x279630087650b1e 0x14c629881bb0a25 0xb3e28982cf0c25))) (q (q (w 0x13941f389210b69 0xb3c295860f0e62 0x163c54e89e50b8a 0x18043b284f90c4a) (w 0x1b1a167c6050eb2 0xf941ff80610112 0xec41da821d07ba 0xc42ab8559073e)) (q (w 0x19cc338866f0ae2 0x641b586950d32 0x182c288851306d2 0x279429882cf0bba) (w 0x2a7423e847b08fe 0x1d9c312858f09f2 0x18043ac8765075a 0x1d743b1844b0c0a)))) (q (q (q (w 0x1f743b687610e5e 0x15c51e40898ed6 0x1bfc38b83e108d2 0x1b8c0b981670a6e) (w 0x13840ab817707ce 0x1f7404488c709c6 0xf044b940898ec2 0xb3e1c683dc843b)) (q (w 0x1fca1d6c3ab07c1 0xe8c1ee43b18746 0x11ee1f8892e876b 0x280a23ec3f71301) (w 0x14d41b3453186c2 0x15c62ba8a310a6f 0x17761b083650941 0xa82305c05707c9))) (q (q (w 0x17cc4ff460f8572 0xc642eb466f8bfa 0x19c62f2841b0c72 0x277a2b9c3210ae5) (w 0x19bc339c16702e6 0x23ea044c7610112 0xdec1f2466f86d2 0xf9c27387608d2b)) (q (w 0x1a6604484b3152e 0x139c30883870d49 0x1b1e2f988c68d4b 0x231a37fc365149d) (w 0x1d8434c872f8bea 0x15cc31c47318c02 0x16241db86a50bb2 0x1d743b1865509ce))))) (q (q (q (q (w 0x1d9c312850b0ec2 0x18043af84130e62 0x180c04484b30ed6 0x74a209c5f50eda) (w 0x1a8c0f241d383ce 0xdb431c868d0bb2 0x11442b980d50702 0x1cec2ca84e708aa)) (q (w 0x17d4301876d0eb2 0x142c04484b30ec2 0x1d9c31286010ebe 0x1cbc209876b0e62) (w 0x1d2a0f2c7610c02 0x2024209c7670c4a 0x7943b280890966 0xf9c51c468d8ed6))) (q (q (w 0x1a363b0868d09ce 0xd9c2fb837f044d 0xc6c31c8a8b12c2 0x2cc2ba82150fce) (w 0x233c2b68565127e 0x12cc40483a713b2 0x137c0f289390eca 0x224346842d0ec2)) (q (w 0x137e1e48366844f 0x7943b282270825 0xf243f241e58ed6 0x26e2113c6390c6a) (w 0x1ac4159441381a6 0xd942c342b38d1e 0xd3c15a86128d1b 0x1a962fe81e48d47)))) (q (q (q (w 0x1cbe1d08a390961 0x183a398c5fb03c9 0x28e42eb80b10632 0x1d8440786390bfe) (w 0x1a6427f80890966 0x285a044c73103ca 0x178c3b685d90bfe 0x1a9436381e50112)) (q (w 0x1d84339876103ca 0x79625e8a828113 0x298a307c4bd1489 0x29f432a467390be) (w 0x15fc2d78539140a 0x21a424c898f0912 0x1bfa34cc08914d2 0x28bc3b546a590be))) (q (q (w 0x21a425f8a970ece 0x1d92363c08914d2 0x19540f3858f0a52 0x23041f1808b0502) (w 0x5a42c083970716 0x1b1c34c872f0fb6 0x13b43b585030c4a 0x12fc54b876709e2)) (q (w 0x1a660448a6910d2 0x18542b985d91365 0x55c23685ff1252 0xd0424c876d09e2) (w 0x21a425f84ed0d32 0x188a044c08914d2 0x126442f45738bda 0x1da234cc4f309e2)))))) (q (q (q (q (q (w 0x196c3b646c78cbe 0x1cc62d386348e5f 0x1cee1b383cd0b5d 0x2a0a363c3fb0d8d) (w 0x122424984bf0682 0x19843b08499131e 0xd06044872f0112 0x1d84397c4bf09d9)) (q (w 0x19843b086c70cc2 0x1d8625f82908d8f 0x22604483410d8d 0xac21a0c4f70a25) (w 0x78411283bb0862 0x21ba09cc13b0272 0x7e4121413b822a 0x89617b878083c3))) (q (q (w 0x15b2158c0550341 0x45c09d43bb89fa 0x10c613883508277 0xd9a363c26506a1) (w 0x69a3b1c4cf0996 0x1fd23b2c25f04c2 0x3c43747678746 0x132431d47698022)) (q (w 0x140c12685288fbb 0x1d643bc85fb101a 0x1dec46085910b1e 0xe2c1cb8363105e) (w 0x9340e947e58722 0x14a43be85b50046 0x74e3bd85030b12 0x1df23f9c2f7114d)))) (q (q (q (w 0x26bc3bd85890fca 0x74a3f2c38b0722 0x1dec2c787790bf6 0x64408441d387c6) (w 0x2ac30b82e70feb 0x12842538441023e 0x20ec321846d0c02 0x14ac1ee805310de)) (q (w 0x14f402085390f02 0x1df42c7877903a6 0x20403a87e50b12 0x1dec2c8875907c6) (w 0x231e50d8896901f 0x1df43f286ff06cd 0x63a274c4e90b12 0x13a424a88fb823e))) (q (q (w 0x1d441d87e5118e 0x16443ac808110de 0x14e41f183dd00a6 0x1de42c4877d03a6) (w 0x17ec407877b0b1e 0x14e3bd858f0ef2 0x16ba0e9c00b0ed1 0x147412944e98c3e)) (q (w 0x203e54083668a73 0x14e3f28053076a 0x29121dac06d04b1 0x95a463c4b108ba) (w 0x16343ac492984f6 0xfc4437877d0102 0x20341b3804f0166 0x1f7c3f28a811012))))) (q (q (q (q (w 0x16b412c497380a6 0xb408281549303 0x4a443781cf01ba 0x4142fa84a6820b) (w 0x20ec4ce83a90c02 0x163c3bc85910eb2 0x14c2c4877d07f6 0x4164b9877b0fca)) (q (w 0x1b2408281650e31 0x1dd4236864f07fe 0x1df41f3864307f6 0x14c4b9877b0b12) (w 0x41628e898080a7 0x22620b2c07b07c9 0x1f941f88367086a 0x20ee03d83e10fbe))) (q (q (w 0x202421284fd1395 0x1dec1bb82131502 0x1df42c585890ef2 0x14c1f087df1076) (w 0x96a41dc07b001a 0x18e24b9c86503b2 0x149c12d49818572 0x1de402c80531397)) (q (w 0x20ec1d5877b0b1e 0x15dc407483b80f6 0x1dec1d587e50ad6 0x1d642c8858d0efa) (w 0x1dec1d58a911076 0x277e41d87590b22 0x1df44ef83f1101d 0x1d642c8858d0ef6)))) (q (q (q (w 0x261a41dc7e51076 0x1a2c1f8857711ce 0x277e3bc858b0efa 0xe8c2bd85210ac9) (w 0x203c02987e513be 0x27dc372480f8fca 0x11b44c489c50ee6 0x277e02983690c9e)) (q (w 0x29ea4f2c02b04b5 0x183c1b349ff874e 0x4a44ef87188c1f 0x163c3bc837b10de) (w 0x203c3bd883b00a6 0x183c21184b093bf 0x277c1b283a1097a 0xdec43783770fca))) (q (q (w 0x203c3bd858f0ef2 0x258a25ec83b00a6 0x16a412a460f887a 0xafc08449638a3e) (w 0x9ec3b481910082 0x86c4b185b504f2 0x1b9429a86390b02 0x47c436871913a2)) (q (w 0x16443ac83690252 0xddc3b985890efa 0x163c3bc837b10de 0x1dd441d880f0ef6) (w 0x14c1ea83db097a 0xe841b3843f0882 0xdec43781310fca 0x203c3bd858f0ef2))))))) (q (q (q (q (q (q (w 0x12c225ec83b00a6 0x21bc25e87698166 0x1dec2c7877906f6 0x21cc41d8053101e) (w 0xccc31c40538fca 0x1f9613d8258897b 0x181a407c08307c5 0x21ba41dc4ff0bae)) (q (w 0x129a4b1c12b024e 0x13c2251c4a306c6 0xf044c844a787fa 0x19521e0c3e107c6) (w 0x277e19f89918cc2 0x762501c07504b1 0x29c0a44a058a4e 0x7d41cd8098942f))) (q (q (w 0x8d431d4099813a 0x7ac0ec41f58462 0x1bc034886e945f 0x28f60e382529473) (w 0x16ca527c0b1063d 0x21ac4d24a638462 0x29a60fe855890d7 0x156253dc3f707b9)) (q (w 0x7ec3354a7d8ade 0x2a0e15e82a283f7 0x22f2548c1fd0ab9 0xb5254bc1af04ea) (w 0x2b40d14a9985da 0x2a7627c8514815b 0x96a54cc6531531 0x25ca54fc1a1033e)))) (q (q (q (w 0xf8c1f0837700b2 0x2a9603c860a9547 0x98c553c16f1355 0x15b454385649553) (w 0x1bac07486e0950f 0x2aae438835281d3 0x1452556c4c70e09 0xe9c2b64aaf86d2)) (q (w 0x2ace132883e9563 0xdaa55ac67f0cd1 0x144a1b5c3571536 0x97450a4a9b89f2) (w 0xc3e0fe830e956f 0x20e255cc2650485 0x1c1255dc0eb01ce 0x6f43da49ab9356))) (q (q (w 0x2afe17b86ea957b 0x21a243bc37310ed 0x2b0627784f30996 0xf02561c26306a1) (w 0x237a1e0c4f31436 0xe2c1be48df8c8a 0x194c32287fc958b 0x2b262a085ae958f)) (q (w 0x115255ecabd0ee9 0x15e42b34acb81a6 0x3c00586aa8af3 0x3c0058852959b) (w 0x37403e8154959f 0x2126424871895a3 0x2c0d0819f04a5 0x293c34f4ad3801e))))) (q (q (q (q (w 0x95c1298023009e 0x13c5124ad5840a 0x814512c25704a6 0x2b3a56bc205149e) (w 0x293c5124ad98022 0x2b4e0088ad295b7 0x1a7a33dc33f0cf5 0x2b76008800b001e)) (q (w 0x18ec31b84430be1 0x8c416e831e95bf 0x2b8656e871b0456 0x81457082df04a5) (w 0x228c19c871b15ba 0xcfc33d82fb05f2 0x81c03e81a095c3 0x81e13a825304b2))) (q (q (w 0x94a571c2bf063d 0x28aa572c1ed03d2 0xcbc52e4ae78302 0x241648285f095d3) (w 0x18d2575c0390215 0x82448c4a6f94de 0x160454b4aed84b6 0x8242be856695df)) (q (w 0xade15b8ae295e3 0xce4570812f0edd 0x72c12d4ae38676 0x49c4284af395c6) (w 0x2bde3c38af58256 0x1b2a57cc18302a9 0x1e4c3c7878b12b6 0x256e19c86510c8e)))) (q (q (q (w 0x73457c8af7063e 0x97413a827305b6 0x2bcc12b825b11da 0x2b8c06f82fd0672) (w 0x4a457042db95c2 0xb6c03e80770356 0x2b3a16dca0d15c2 0xb6c476c011025e)) (q (w 0x2b8c17d82f90672 0xce447642db95c2 0x17fc482882c91db 0xbec476822f045a) (w 0x2b8457182f905fa 0x267c2da42db85b6 0x28364e7878e91db 0x522567c5750b61))) (q (q (w 0x2b8626784f10796 0x1f403880770025 0x1dcc1a1875e95c7 0x2bde2f1863695e7) (w 0xc7a57dc3cd0b0d 0x7a412c4afd865a 0x2c06013815495ff 0x8442b64b038d52)) (q (w 0x2c1e2fd883a960b 0x175c10885fb09fd 0x18e2584c0b3149e 0x96257dc63715f6) (w 0x7141da4b0b839e 0x2c36097867a876b 0x9dc0e2806d04a1 0x2c3e24e84ee84a3)))))) (q (q (q (q (q (w 0x2c46201840906cd 0x2c4e010802704b1 0x2c5613c827515b9 0xf1a3eec7dd133d) (w 0x8d456a43c78886 0x8242bc4ad5846e 0x2c662c685a4962f 0x2c6e034806f0d3d)) (q (w 0x2c7612c80510435 0x7b40f481af15ca 0x164c1328998963f 0x9f413f8adc9643) (w 0x2c9633083529647 0x28ee2ba8a3b12b9 0xf1e31b83c70c75 0x2c9e0bc866109c9))) (q (q (w 0x2ca62f6832d0c6d 0x296c2da854110e5 0x1b7c3308a729657 0x1c842fb82ff0e3e) (w 0x1f7c445862302b2 0x29ce2ca83e70b4e 0xbfc36f866113f9 0x29b24fec4dd02b2)) (q (w 0x1b7c536c4dd02b2 0x188c2368b2d891a 0x17b42fb871f13fa 0x9ec10c49fd8966) (w 0x210415b818f00aa 0x1264268862305fe 0x16a44fe872110be 0xf342ba8a731656)))) (q (q (q (w 0x29ce2f68a5b1652 0x16d431681ed0c45 0x1264595c5430b5e 0x2cbe2ca885f1116) (w 0x1f7c2d7857f1659 0x1c84259854308da 0x2c9c3614b2d965e 0x29b2593c3e71646)) (q (w 0x188c18086df08ea 0x2cac59385b10c5a 0x1c842fb871f165a 0x150c2598b2f02b2) (w 0xd9c223863894db 0xcc401e83010226 0x1b0c37d86df0816 0x55c0bc817302ee))) (q (q (w 0x178422681de964f 0xd7c34786af0d4e 0x139c1d9842d08e2 0x19842ab8b2709ca) (w 0x18242ca87230e3a 0x16c41e4856f07ce 0x1cac31288ad0b6a 0x2b3c393858f0be6)) (q (w 0x135c2fa87250a86 0x63a0efc5f70e3e 0x188c31c83010662 0x267c20684ef0bd6) (w 0x150c2da81df0e42 0xd7e4cf84ec83bf 0x15fc1b38aaf0739 0x11ec41785af115a))))) (q (q (q (q (w 0x188c2c981bd0bd6 0x2c540f681ef0e2e 0x17cc536854303be 0x17d439285f90e32) (w 0xece330834e83bf 0x1b7c390817305da 0x12344c786fb0cf6 0x18e42bf83210662)) (q (w 0x1c640ef861b0c6a 0x17120efca6d0bf2 0x77c56e442d915a 0x10b439541df94e6) (w 0x16458a8214885b 0x15d42b38565159e 0x1c64392828f085a 0x6c42fc88e70bea))) (q (q (w 0x1cac31385d90a86 0x10b60ef871b0bc6 0x189c330874b0e4d 0x1c940f6872b159e) (w 0x10b42fa86230be6 0x150c2fc88490e36 0x10b626e815903be 0x10b43908b2f0521)) (q (w 0x1b7c0678976885b 0x1c64424871f0e56 0x17dc2f982e705fe 0x17b438d86230bf2) (w 0x135e4918448889b 0xd9a353c5750c6d 0x22b4162857f09ae 0x21cc4ae86390c6a)))) (q (q (q (w 0x1cac147872b0c4e 0x15042fc85f30e32 0x17b42fa8725089a 0x77c38d842d15ba) (w 0x16ba226c61f085b 0x263c39044d78c66 0x17b431b857f13fa 0x2b7226bc7df09ae)) (q (w 0x113421684d714da 0x5e43308a1489af 0x212412e8b230d86 0x1c842fc85b50e32) (w 0x15fc246898f0dbe 0x11ea357c61b0c6a 0x1c5e35785ab0a6a 0x56439086611401))) (q (q (w 0x15fc246898f0dbe 0xf9c23687170b62 0x113421681df0d5e 0x17b431a444d89ae) (w 0x1c94330874a8d5f 0x1c840ac83390bea 0x18a4357857f131e 0x11342f6895d0e4e)) (q (w 0x77c38d842d09ae 0x1bec0b9875283bf 0x18e419083330672 0x27a2216c6590e36) (w 0x12cc32c844d88f2 0x2822216c6df085a 0xccc19c86fb111a 0x1c8425f86390642)))))))) (q (q (q (q (q (q (q (w 0x1b7c396871b085a 0x5ac4e4442d8e3e 0x1c8444584d10df6 0x1c7c23c859513d2) (w 0x1cb444686390966 0x77c21686df065a 0x191c259844c89af 0x11344d98720889b)) (q (w 0x10b4196863909ae 0x1b7c0ef872d0e3e 0x9ec0c784f2885b 0x222c26484d111da) (w 0x15fc31c85951312 0x15d418f80550432 0x102c1b3444d8c6e 0x223c23f89e889af))) (q (q (w 0x1b7c0ef872d0e42 0x113419686390966 0xf82216c32d085a 0x1d41f0444d874e) (w 0x11e437346af87fa 0x181437547178f26 0x11e437248498dca 0xe4c2a7488b8f02)) (q (w 0x11cc23c86ec911b 0x1be423a87bc911f 0x11fc37549e9911e 0x4b40cf49fd8f4a) (w 0x27f43d84a018252 0x181441c4a0993d2 0x1edc23a86f294db 0x1bdc23a87ba94e7)))) (q (q (q (w 0x2c9e0288252955f 0x2a8a403c651100d 0x2c9c12c4aa380f6 0xd844e28840964f) (w 0x2cb62fd872a9657 0x2cbe0f881eb04b1 0x1dca45bc077116d 0x5e43904b318676)) (q (w 0x273240ec81d0d86 0x13402f4b338422 0x2cde32e8b18966b 0xb2a59cc98909e5) (w 0x17bc1b34b3b8bb2 0x206e2c8881a967b 0x2cfe193817306a1 0x15341cb839b0225))) (q (q (w 0x6d611a81b49683 0x2a22442c8850cf5 0x3bc55d4a8980ea 0x28160158a049577) (w 0x2c6a447c88f13f9 0x17944f849fd80e6 0x1d16008874493e3 0x2b2a58dc3f71591)) (q (w 0x3745734acb89b6 0x136626c89de95cf 0x2c824efc62914d1 0x1c5514a698cae) (w 0x2ae619e8ab89547 0x1d4a3abc3610ead 0x130c3384b218cb2 0x2d0e19d8a148ce3))))) (q (q (q (q (w 0x2a724fbc4db13ed 0x19642734a9d8b1e 0x2d1e19e8812968b 0x2472508c4db1421) (w 0x196c4e44b498cb6 0x3d400480f89393 0x3e614f8b0881eb 0x2c824efc59113bd)) (q (w 0x197c5a34b0982ee 0x2d1e11785869643 0x4d2331c5cf0cc5 0x19525a5c0070012) (w 0xe9c3574b4d867e 0x278e2c589e2969f 0x147e015851f145d 0x86a5a8c39f0aad))) (q (q (w 0x158402c8b53845e 0x94c5938b5296ab 0x2d4e2ba85b2964f 0x22f25abc08304b1) (w 0x19925acc1cd0386 0x72c5004b5b80b2 0x2d7e02a8a2496bb 0x8525b0c5ff0fa9)) (q (w 0x2d8e2b3856500b2 0x2a7a5b2c07f10ed 0x24625b3c0e701d6 0x1c44134b69874e) (w 0x20403d869e904f 0x2db6040891496d7 0x103c5b7c3a70fc5 0x1f2c29687d896e3)))) (q (q (q (w 0x2dd619b863896e7 0xb925bbc011153d 0x1ae25bcc1cb01d6 0x2dee005800f0022) (w 0x1c1d5c3ab0cc9 0x2dfe1b489b696fb 0x1a0e5b380590d05 0x17a230c46107b9)) (q (w 0x1d404b43d187a2 0x16cc1eb85649703 0x2ac0eb82e49707 0x160431d41d78012) (w 0x16044828a76970b 0x2e1e2678988920b 0x69254dc52d1535 0x2e26005800f0022))) (q (q (w 0xf925c5c2950e89 0x152a4a7c081129e 0x2e3631184ed0726 0xb3a445c88b0ee5) (w 0x29fa167c54b0726 0x20434a44eb89d6 0x1a561088ada8a97 0xb925c7c17309c9)) (q (w 0x9dc5c54b918392 0x72c03682e504b2 0x28242714b9381c6 0x2e5e3018938972b) (w 0x84456a89170acd 0x228a56ac3390e36 0x13c34f4b99962a 0x17c25cdc0210156)))))) (q (q (q (q (q (w 0xd941e686390bf2 0x17fc0d781b10b0e 0x1aa45278b6a973b 0x2e7419c871b0422) (w 0x228c13c867b0386 0x14b42168728973b 0x1c6c32986470c2e 0x1cb416d82e70672)) (q (w 0x180c39282dd0586 0x1b7c2fc872d08f2 0x1cd4302871f05b6 0x1cb423c82e70c8e) (w 0x1c7c16d86df0bf2 0x1c6c1028add0c0a 0xb7633d88a30672 0x14b43948a7d0b61))) (q (q (w 0x220c39388ad0c2e 0x191c0f981ed1146 0xce438d86510c9a 0x180c39282df05ce) (w 0x181438f84790bfe 0xb7439682db0dbe 0x2b9445142dd83f2 0x17e416e82b7060a)) (q (w 0xb6c19c871b0cf6 0xb7e1978adc85bb 0x2bec56f868d0be1 0x10b62fc867a860b) (w 0xb7e0e1832d05bd 0xb7452780ab05ca 0xce438d867b0536 0xb7c451468d9146)))) (q (q (q (w 0xb7e33d83390e36 0x1a344518b6b04b5 0x15bc2d042df85be 0xc1411a8ade94fb) (w 0x159c5ce8a24973f 0x1a3433d8ad51716 0x228c16f83390e36 0x2e76301867a95ab)) (q (w 0x24e456a8b9f1449 0x1a342ca88a3173a 0x10b414e831f052a 0xce438d867b05be) (w 0x2e6451288a2853b 0xc7c14a829d0e52 0xce438d868d05be 0x814182429d8cf6))) (q (q (w 0xa7419c871b0422 0x7da16fc67b0bf2 0xb7c5cc82590036 0xa6c5c582e10d3e) (w 0x81433d82dd052a 0xce438d829d041e 0x1a365cd82e4885b 0x2b745cc81c304b2)) (q (w 0xa74102867b05ba 0x1a3256ac3390e36 0xa7433d82dd049e 0x185405a8b3a8d1b) (w 0xbdc23c817501fe 0x38c13d86df0d86 0x72c17282590192 0x228c33d82dd0c8e))))) (q (q (q (q (w 0x2d4098869e816b 0x1a3414e820f15aa 0x2b5645183390e36 0x2e4c36f82f711b9) (w 0x96405582850d3e 0x2bec2ec880705ca 0x1ca416f852d0362 0x191c216868d15aa)) (q (w 0x1cb4107820505ba 0x22b4302871f0bf2 0x84433d86030e4a 0xa7419c871b1146) (w 0x2ac40382e485bf 0x152456e80b50d3e 0x19ec16e868d165e 0xa74451820f040a))) (q (q (w 0x1cb439283390e36 0x20459740b58a56 0x2d414d8b8b0d3e 0x1c9438f88ad05be) (w 0x19ec30185f90c0a 0x228c108820f040a 0x2d614e83390e36 0xd540b583310df5)) (q (w 0x97436f82f705bf 0x17e458980e30e5a 0xb7432381cb05ca 0xc5c19088a30cf6) (w 0xce438d829d016a 0x1c6c32382de86ab 0xbdc12e83210672 0x1b7c33d85f90e5a)))) (q (q (q (w 0x2d417180d904b2 0x228c10783550d3e 0x19ec14e83390e36 0x70c1968adc85bf) (w 0xa7419c871b040a 0xbc4cb442d8cf6 0x2b740b581010c2e 0x11e4198832d0df6)) (q (w 0xb7c36f824b05ee 0x10b417280c901b2 0xb7432385f90e5a 0x2d418b82050cf6) (w 0x228c10783550d3e 0x1c7c14e83390e36 0x19ec2ff867b0c0a 0x14402c83e0805f))) (q (q (w 0x1660988a2480a3 0x3a205ac4bf02b1 0x1b82074c44b01da 0x222214ec0e701d6) (w 0xce418a42dd8b1a 0x3c00586ba85bf 0x2c0d043178022 0xce418943558022)) (q (w 0x164c2c887c6885b 0x1a3640f80888a93 0x1eea403c3391035 0x564320862509c6) (w 0x265e24686229113 0x18a40fe85910ab5 0xd0c0de89568ab7 0x6dc0fc825295ab))))))) (q (q (q (q (q (q (w 0x189c312878c9677 0x34c06586ea9727 0x2e6e32c86549733 0x3c008800b10a1) (w 0x255e19c8956973b 0x1c011821b04ad 0x7a445981d9173f 0x1b94066877283d3)) (q (w 0x2c35048b39732 0x2b325ccc00f0022 0x18c1224acd8022 0x1e040de87cc9743) (w 0x2e960ac86549747 0xb5a5d3c3ff0b69 0xce41884ba981a6 0xbb40b0834e9757))) (q (q (w 0x36c07281a0975b 0x2ebe2f6889081b7 0x2ec63db85890f71 0xba5d9c263114d) (w 0xd1c0174bb5867e 0x2ee623d882e976f 0x1c145ddc4c70c71 0x1dec0de87c6977b)) (q (w 0x1f5a40dc2451036 0x1c925dfc65f0cb6 0x12925e0c6f102c2 0x1c44944bc3887e) (w 0x20d60c188349253 0x2f163d585890f59 0x9625e3ca610b02 0x18c38f4bc9838a)))) (q (q (q (w 0x2b4408b88389797 0x1260248202979b 0x2f3e13982770ced 0x12612080490489) (w 0x20e25e8c871069d 0x17143d74bd3823a 0x2f5e03a86ce97ab 0x235a5ecc0750899)) (q (w 0x19f40e04bdb80de 0x19f610488868383 0x2462443c3a70ed1 0x11ec4f54bdd8102) (w 0x2040e5825897bf 0x2f8e1d389ea97c3 0x1a45f2c3a907c1 0x2fa62f98bd097cf))) (q (q (w 0x2f425f5c3a713dd 0xce41a74bd18672 0x9e413a867697db 0x2fc619c865497df) (w 0x20e25f9c3390779 0xff42794bf58102 0x2e9619c8ba497ef 0x29fc40683a917e9)) (q (w 0x2fd63ab83670716 0x13bc265c4cb1621 0x2fe646c89c509e6 0x21c25fdc6cf0e0a) (w 0x132c3824bfd8be6 0x127427784f30d9e 0x1bac0ab816302b6 0x1e92265cbad069e))))) (q (q (q (q (w 0x59c0b1815b17f6 0x2fee0b086eb02ae 0x20e40b781150e09 0x1c403e80770d9e) (w 0x1bac5e6870497ff 0x554055817502de 0x1d5a5e6cbff02ae 0x2cec16b4c0187de)) (q (w 0xd940f243138626 0x2cee2fd87a883cb 0x2e560ac85f31729 0x2712601c33917d1) (w 0x162c47e4c0587de 0x16e413c8c078f5a 0xccc19a86769813 0x303629e8ace9817))) (q (q (w 0x6243d286611805 0x163c27d87a8981f 0x135408381030f56 0x18e431b82cb0aea) (w 0x6cc2f380bf050a 0x2bdc5554c11830e 0x30246088677046a 0x6243d2866104ba)) (q (w 0x2c9c27d81e89813 0x1fdc3d641e98aea 0xb9c083810303d2 0x18e431b82cb09aa) (w 0xce40d985e7017e 0x19840c386cf0f0a 0x1352081c1890f4a 0x1604083c63b147e)))) (q (q (q (w 0x1ea42be867c83d3 0x1eb42c4858b0f56 0x71c3d444fb83d2 0x15d43d58b270b1e) (w 0x301c083c1070cfb 0x302408184fb0cee 0x1e1419c8c0f0642 0x2ff41a941038b72)) (q (w 0x1e1419c825d09f7 0xc8460147f78cc2 0x30263308c078f0a 0x18ec2ba899b0f55) (w 0x198426387850672 0x5643d281031812 0x9c427d41038312 0x1b3c33081030f5a))) (q (q (w 0xce40c481870f4a 0x179423d41038f0a 0xe542da44fb8c6a 0x197c601499b8736) (w 0xc8460582790f5a 0x13443fb87a49813 0x19dc2f386390fef 0x2aaa607c27504f2)) (q (w 0x197c12e86390bc6 0x302460787ad0fee 0x16ca3fbc7850672 0x271427744fb89f6) (w 0x21c432d83bd0f4a 0x13ec2bf85f3121a 0x16e438f87850672 0x18cc51f44fb8642)))))) (q (q (q (q (q (w 0x1e1227dc4fb09aa 0x197c6034aab9806 0x40c3fb84fb0f5a 0x44c05b80fa89f7) (w 0x230401f8b9f0222 0xd9c33b8b27163e 0x17942f3857f0aea 0x131c0f486390c76)) (q (w 0x25c42dc88fc816f 0x1eb42ec85e30f62 0x18e42f188710c72 0x2dc26387ad0cbe) (w 0x2de08187f709f6 0xd42081ca0507c5 0x13ee19c87a50cc2 0x28ba3fbca3f10e5))) (q (q (w 0x196c4864c078046 0xc9c2dc87851806 0x2de3c280b70e0a 0x300e38283271805) (w 0xbb419c8b250f49 0xc841a54b2584ba 0x9743b982ed0672 0x1ec432d83529813)) (q (w 0x134460486390bc6 0x1dcc1768339164a 0xc9c1a54b2584ba 0xce412e8b250e0a) (w 0x247a592c77305da 0x1e9433087850672 0x1bac1768bec9813 0x23343d84c0f8ee6)))) (q (q (q (w 0x1bac3b985d90bc6 0x12cc5ca4c118f4a 0x19846048c110c72 0x1dcc37582ed0f4a) (w 0x196c2f987b0972b 0x30263c28321181e 0x23b433b81eb164d 0x134431d81e90aea)) (q (w 0x21a45fa84ec981f 0x18e42f285fb023e 0x2dc5ca84d11812 0x2eb43208312972b) (w 0x1c1419382ed0672 0x1bac4598b25172a 0x1c7c3b98785016e 0x2b3c2c787aa816f))) (q (q (w 0x7ac3d4858b0f5a 0xf244e24313838e 0x2c9632f8352959f 0x2cfa5cac86909d9) (w 0x15542e24bf58cc2 0x13ee12e84fa8aab 0x13d460585ab0fb9 0x1ec43d6849d04f2)) (q (w 0x62441f865b0cbe 0x2f1227dc25d09f6 0x240a3eec27514c2 0x19dc13c87ad0b16) (w 0xbbc31c85ed0fba 0x1dcc19c835310e2 0x1e94330832104ba 0x1ebc31387a509b2))))) (w 0x9b3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048975366),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(23,10603716638),(34,14352192925980401221638),(36,6044430440735662447284741625708582),(40,13960044683),(41,119309226336310),(44,102816149790890),(68,95663820357678),(76,70427603630808318149271692),(82,534854176828936409132123234440),(84,116560246309013),(86,98416425255046),(90,1810527),(91,4929155428245936084436877331578912),(109,968367938397724810),(116,7932816107608877383704),(122,963870386419859607),(124,9003105586046356021395),(129,936848789326848142),(130,8892380109248801398926),(131,40047334274197448444655112821236686934),(156,1115162498626862568999740453831568170053533725),(157,819742553893027894),(163,121508719665298),(172,1835103),(175,96218408665227),(178,111063963394187),(180,8301953677456122576942),(202,80273610948643),(206,194620672491619),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(218,130307833077937),(224,14352026281799475060742),(233,819754099772031030),(234,1035927981531660455),(235,69520023853916902682591379),(236,1035927981128999046),(239,1121528809910419486),(240,6309281903255759478798),(242,133056008208589),(244,1085470876101877917),(250,14765400237),(253,1012667294590698783961849856034),(255,14765490293),(256,2028384577127457100133599765872650),(257,10994736881380184383498),(259,8892118868581690892434),(266,837765199746654346),(267,1053944579064430763),(268,1053937981860438154),(269,1053944578930204810),(270,121510599155912),(274,1116992766971658265),(275,1099010266179010769),(296,788223404620783751),(328,132506252443864),(329,11289920815357093109778),(334,6752224486891466080280),(336,837769598330101906),(337,1089971177462849682),(338,1089973376486105234),(339,1089973376620322962),(344,11476811910),(345,21270102386402460536704071311141961794),(347,102816753819818),(359,1080992019110248616),(365,12416393279),(366,5866749241205663326232),(367,67074169126954),(386,74962330121231250302075052),(391,36876185380734129878220847),(393,64684025391519461339422806),(395,1053941280395296874),(416,1022377595532795942),(426,810742502403670154),(431,1085491220020134100),(437,30226318708690562383929350),(438,1468229558448218118),(452,132506990485703),(469,8671005660215059243142),(470,129206576070795),(472,129206374768782),(473,436883252742389792),(474,792729753027223687),(477,1094503917571096746),(478,4722803366122387603487),(480,1013431426153185422),(483,129756399468732),(488,1067447680156934282),(505,14228791441),(521,4538295406734017486879),(522,20273079979990426452629258706205868098),(523,282280555201983913344918634514),(534,67074236309546),(536,4722875423716425334801),(550,15772287118),(551,35063091947850996377903154),(560,119311441723594),(561,14430060686),(564,87971601784967),(573,16174973137),(574,132505581207753),(577,136903762043084),(582,136903761952921),(591,8892389116998885998797),(593,1117015867454570648),(595,123709823385745),(604,30226576963107594317611036),(605,9150670554527931408584),(606,134155184021661),(613,41376785440843353783466045517228072991),(618,14832697501),(619,1085484072456257681),(620,22107710247576185498772510977458463565595409645599),(623,130306356682952),(628,1121528814205870288),(629,8486515703133926670497),(637,36558110758024038166924913380981956640),(639,15705358563),(640,1859799),(641,16242262243),(642,37178785752499914044407826),(655,128106460790951),(658,133056142303399),(664,1058472370632261837),(666,15839469781),(667,129756936372424),(668,1049465718582927530),(676,128658296397871),(677,127007150432391),(682,36876517660846277668519979),(685,486447588594638895),(696,132506923507916),(697,1121523865061097653),(700,1085496717980573866),(739,977380085656101010),(745,1053944579131490446),(750,1117015867454570701),(751,1675403390463148084),(752,112434602770209682158682194),(773,13288718475),(775,123709890961608),(789,1751967882663510074),(817,136355885252787),(818,1035945575596540038),(819,2312442300355490579888528234397714),(820,14315123789751604543522),(821,15089887040847405711394),(822,3318025),(823,9530122311),(824,133605831123131),(825,9150675060877478756552),(826,269902968788123804504984715298),(827,963869287847886934),(828,1837536275583549498),(829,12215107647),(830,4888647562743068173329423571738710),(831,3186987),(832,3186995),(833,7490202348875825733774),(834,80273610948675),(835,851282595832750218),(836,3187043),(837,132506923581645),(838,102266259095598),(839,14942313105852063088706),(840,15052993570294320398402),(841,3318087),(842,1058449279075877039),(843,80273610948709),(844,136904298856608),(845,10671480878),(846,134155184070835),(847,711649014735487006),(848,1035908187906162790),(849,38690090808142421167611936),(850,9150675064176013582536),(851,134156593750204),(852,1058448728514674830),(853,1089951383434608754),(855,123708615549073),(858,1080944184179867760),(859,702641815480746012),(860,1116972981198831736),(861,1053922586415644778),(862,6420115522525302939728),(866,133056746512523),(867,4722875423716425457696),(880,684627416971264024),(894,396364600662482975),(895,1117025764669882573),(906,391843957598208031),(907,9150422813659485626426),(919,15101264080),(920,1099010815867715793),(922,1049409090042396728),(924,1103452285570842680),(925,8892375600151817486536),(927,914289554805743658),(929,1085497268072218825),(930,98968060395688),(931,1099010266179010764),(933,4722915980854969483326),(935,128654538801323),(937,4722911452513444298777),(939,126458200195277),(944,16175079640),(945,123709890822301),(946,14905419600110645796898),(947,129206375014545),(948,14765605011),(1005,1117025764334338260),(1007,14832836817),(1008,13557153873),(1009,13557637262),(1010,1085463728604979342),(1011,131956831797359),(1012,33247747651866065744683025),(1013,4722645736836022140945),(1014,4058747620858488348719),(1015,9150621011627119288416),(1016,9150621011629736509529),(1017,4722911444814983847961),(1018,4543715360910757142967413239840904),(1019,132506990649520),(1020,119311441690777),(1021,12215238719),(1022,4722911452512638992409),(1023,4722803380417380745247),(1024,53332220182559),(1025,4722915984153504366654),(1026,66524144877606),(1027,481917598943272974),(1028,15772385490),(1029,119311240405195),(1030,119311240315022),(1031,114362498277535),(1032,9039999100585275785418),(1033,4722875423716157022240),(1034,1080949679992578107),(1035,837756951127441466),(1036,131956831281259),(1037,4746653354682745509547569660157966),(1038,123155906691105),(1039,12483674175),(1040,316949224232560298457716695088),(1041,2454451369739769748374696164196384),(1042,1094477525801844870),(1043,1013406134097330321),(1044,4169459590705384341542),(1045,4722911480553876947000),(1046,16375980203),(1047,132506923630800),(1048,132506923581642),(1049,576493740873744415),(1050,1013424278857834649),(1051,132506252411040),(1052,963850593868234838),(1053,614092012594657280801826586802),(1054,55314591967526261657600136),(1055,576493741612072992),(1056,1085491219751575712),(1057,123155906568222),(1058,123155503915032),(1059,4722803382616404000799),(1060,83568655515672),(1061,15839494325),(1062,123157785616442),(1063,10537189434),(1064,1008886590141939808),(1065,837749804301860922),(1066,15101305041),(1067,15101264032),(1068,127008023118026),(1069,15100805273),(1070,1085496718383251629),(1071,15101305032),(1072,8264857497636577525856),(1073,132506722107441),(1074,96218677321870),(1075,508958988453543953),(1076,15101231313),(1077,5030636811183554904424198909476938),(1078,963870386419851398),(1079,819735405792378934),(1080,1117010367546572857),(1081,1810632),(1082,9150593984536427307062),(1083,132504641192071),(1084,1117015865104793657),(1085,96768768688287),(1086,7896048724098979774550),(1087,9187559541275551695048),(1088,131953073455153),(1089,1058448728581857446),(1090,12214984767),(1091,15772385427),(1092,73148276782031671162241056),(1093,9150548930945954291766),(1094,1117024664621293736),(1095,1008923974476701785),(1096,16644833409),(1097,963865988372881454),(1098,7674737343057508827270),(1099,8301989710652933456032),(1100,14765670539),(1101,1080992564033478686),(1102,1040432130981970062),(1103,1035930179346415677),(1104,1089973374874959933),(1105,11678236735),(1106,1117010365936238687),(1107,576491541850488863),(1108,783706608773414958),(1109,16376365165),(1110,8929278060856559296542),(1111,8634085096041432768608),(1112,130303873360014),(1113,963870386016215063),(1114,657603620183785518),(1115,842269899086880907),(1116,102816149790859),(1117,4058499894839288782862),(1118,9150670557827942449320),(1119,131957099716711),(1120,132505715417264),(1121,131957100232815),(1122,73753330487613782870368460),(1123,1089992070667075786),(1124,1053965465556877359),(1125,1053965469784858720),(1126,544999333096251417),(1127,129207381868717),(1128,1080987070167130256),(1129,391847256132993049),(1130,1117027414004408500),(1131,127007552815239),(1132,123708816728209),(1133,427872754080153617),(1134,4722911482202070384665),(1135,4464580492431599271961),(1136,136351858475181),(1137,4722803366122387603485),(1138,833263249520951440),(1139,2040035),(1140,131951059410991),(1141,65977879126102),(1142,1085495068646342832),(1143,1058442130840871051),(1144,14764843069),(1145,118211057139847),(1146,1053944579265749130),(1147,65289669010057027776749704),(1148,1053937981860438159),(1149,725166411626995856),(1150,7651246166),(1151,120958024523918),(1152,1085495067169652879),(1153,8053899350),(1154,9150675064173530349741),(1155,34156212967058508525740046),(1156,1117021357562339383),(1157,16711041110),(1158,8053997654),(1159,7651115062),(1160,806178421851078678),(1161,38689795687284131097870353),(1162,114359343890567),(1163,1859767),(1164,8633913992245169733770),(1165,797207506949996576),(1166,72846488431803294082859040),(1167,851250702478409760),(1168,797207506949963808),(1169,950326599302791218),(1170,136349642858551),(1171,36876480744837932821069866),(1172,1085463728873529489),(1173,4722911482202070376473),(1174,94569476890767),(1175,132505379938508),(1176,4464621029226829250616),(1177,33249260347934903093248014),(1178,4169401061505165950993),(1179,851250702478344224),(1180,16242229475),(1181,87971601760391),(1182,129207784259723),(1183,15772434571),(1184,15772205198),(1185,1103452285570973752),(1186,129207784038539),(1187,4722911452513108885536),(1188,52593586392052479543836752),(1189,132506923581610),(1190,1103448986633388082),(1191,111062486999175),(1192,4722645738485893562397),(1193,8707854065081835257888),(1194,1058448728581857422),(1195,517946396499173414),(1196,8117143917510097567776),(1197,614090803521065516708879917104),(1198,134156593750236),(1199,127008023068814),(1200,1103514963975757970),(1201,842273196547817526),(1202,14094516424),(1203,3800457151388492054542),(1204,4501523521823851372599),(1205,8744333213820420489264),(1206,129207717478605),(1207,33249260347934903160397838),(1208,4722911482203815600184),(1209,8486322025257252274310),(1210,7933045819780329840787),(1211,4243030392569445408790),(1212,36574249073735101912915990),(1213,52230560808992),(1214,114362766712991),(1215,114362766647431),(1216,134155184021683),(1217,1080963428250878096),(1218,123709555343560),(1219,9150670557827942711496),(1220,123709622509772),(1221,851282596235452572),(1222,132506990682288),(1223,136904298930380),(1224,549499634189058110),(1225,136905037021384),(1226,851282596168302748),(1227,9187577554573475643545),(1228,38690090848701209583083568),(1229,132504641470601),(1230,111063963394207),(1231,132506252378321),(1232,123709823721632),(1233,15101141152),(1234,1117025764334338265),(1235,136905507045596),(1236,252231819058208790),(1237,64683287310041693490118688),(1238,67623992098848),(1239,15772287174),(1240,4538335941879778246681),(1241,16376406204),(1242,6715263390866586460175),(1243,436897548205604886),(1244,553991138517336086),(1245,8154037394664548139040),(1246,851278746468188298),(1247,544969643799281696),(1248,549501284328915006),(1249,109412682498185),(1250,123709622419609),(1251,132505110650929),(1252,72845455022300008533983257),(1253,1040440927074992270),(1254,134702725243050),(1255,4464621029226963206169),(1256,436896997308620825),(1257,1704075),(1258,72544035462848368970809406),(1259,129207784546506),(1260,15772434637),(1261,114362498146449),(1262,716156463458951310),(1263,486447590205251631),(1264,1035925232752582790),(1265,544997684231815238),(1266,896312544523829383),(1267,134156258123976),(1268,1117015863091470423),(1269,13960298631),(1270,1121528814205984976),(1271,132506252296327),(1272,16309387477),(1273,1035945575999684808),(1274,1121520017039089872),(1275,396364600662286361),(1276,130307229155533),(1277,833236303968960544),(1278,80274080784414),(1279,1090000317205651670),(1280,11208482950),(1281,96768768655505),(1282,109413622153383),(1283,4722645739035649351705),(1284,1117015867252736089),(1285,544999334170386520),(1286,594267438372170602137740836889),(1287,544969643799085081),(1288,316945898764115567901080281113),(1289,133606502310101),(1290,4722645736286333435929),(1291,8117414157133615882380),(1292,436900847076180000),(1293,123709354016928),(1294,129207717503186),(1295,4169459615997977436240),(1296,8486466158589485056139),(1297,8744333213820420685904),(1298,96768768688274),(1299,66495642990271411838713888),(1300,2271889873848535090615370251567138),(1301,720663361621205127),(1302,36876480744838482845556810),(1303,1049465169229701254),(1304,132506923507913),(1305,833236303968862240),(1306,4722884457307113766974),(1307,15771746375),(1308,819735406262214710),(1309,132506923532469),(1310,1040428282691272873),(1311,132506990485680),(1312,74054676273597726984421512),(1313,797207506815770656),(1314,1089992070465749194),(1315,1085491220020101280),(1316,977351496004599833),(1317,1085491220020125856),(1318,1085496717913694368),(1319,103366643761299),(1320,16376406077),(1321,72541969292404120653070368),(1322,134156593627341),(1323,1121528814004502732),(1324,129207381745837),(1325,136903963140277),(1326,8929070911221921120426),(1327,1121529362887901386),(1328,129207381631133),(1329,1085497266528559277),(1330,65288783422205408773849233),(1331,797232803033186448),(1332,544997684567400495),(1333,1085496718383653076),(1334,824239005419749462),(1335,16376365229),(1336,15906521293),(1337,8634085116382599127127),(1338,53199119357155448965939336),(1339,134156593365165),(1340,1121529914052993224),(1341,132504708784326),(1342,8744333213820420685872),(1343,1035947225669828810),(1344,15772360917),(1345,1103514961828012178),(1346,129206845006024),(1347,8670987639222433071242),(1348,80274080784430),(1349,16443597013),(1350,133055672664269),(1351,569517707961641409315949715604),(1352,36876296263881447094837295),(1353,9150670557277784318166),(1354,127007553306825),(1355,9150670557827942441133),(1356,427872204525608982),(1357,36574249303446723945619494),(1358,517972787932479526),(1359,788210208669253766),(1360,15089945614031377539106),(1361,968388281309192331),(1362,13288857739),(1363,576493191117905937),(1364,576493191050797073),(1365,601703543487052717188471816224),(1366,121510396870684),(1367,8929233021562488823895),(1368,15772434602),(1369,4722875422616846721056),(1370,11031603344631304355874),(1371,6530723896934036406297),(1372,508967234186854414),(1373,824246153117778006),(1374,8486511180284925698087),(1375,963853891261874233),(1376,123709554950301),(1377,4722645739035045396497),(1378,1035947225669755014),(1379,544987784935637017),(1380,1121528814205796553),(1381,396364601467789343),(1382,1089970077414260850),(1383,1067476821309268121),(1384,788217906391621767),(1385,810744701695393960),(1386,4243215040154167599151),(1387,846779546095444141),(1388,837768498281513018),(1389,846779546095444138),(1390,810742502202261534),(1391,1117025764334076084),(1392,8301958174457740894356),(1393,788217355763310608),(1394,101716571013289),(1395,87421443252359),(1396,8929066404873380405418),(1397,65289410570967669760229511),(1398,6862977020473640075402),(1399,1117025214175502509),(1400,129207784300717),(1401,963870387493060671),(1402,1008909131539595360),(1403,136905507045564),(1404,1013397337601654926),(1405,1099010266178748588),(1406,102816485359786),(1407,833262699832221838),(1408,752189109372567687),(1409,71031291772860937777823879),(1410,1058470170803527855),(1411,614092012926716688527107997874),(1412,544988885387018265),(1413,1040428282691043463),(1414,12550848575),(1415,1121520017038639257),(1416,123709286916241),(1417,96768768532615),(1418,8892141388779454971934),(1419,1085496717980590253),(1420,4722875446807511826479),(1421,136905372827849),(1422,70729023428980979902275750),(1423,1053944579802652841),(1424,62126165450784),(1425,8892141388778314014750),(1426,508940846511816736),(1427,8744810635517526139046),(1428,136905036882101),(1429,1085491218744606873),(1430,127004197142558),(1431,128104850071694),(1432,117659958689855),(1433,1103511113872875695),(1434,918845935957803149),(1435,4169432588351288246319),(1436,1013428127618662560),(1437,133605024907350),(1438,134703866249397),(1439,4722803366122320429085),(1440,614088687900872197106937569428),(1441,576490992094674969),(1442,4464548966684519170080),(1443,1080994218401956011),(1444,72846488431799445792161824),(1445,102265185861767),(1446,576527829895462943),(1447,129207717191825),(1448,7489927593561005318242),(1449,132506923434160),(1450,130305752514731),(1451,96768768655519),(1452,74962293209700666021634215),(1453,8486466138244425801862),(1454,100617059360927),(1455,96768768491659),(1456,131953677189232),(1457,8707921672960638042284),(1458,132504641331335),(1459,6752296548333794738314),(1460,7490215859675177533578),(1461,788216806007496734),(1462,114360954577031),(1463,15772229774),(1464,72544220155513623159111822),(1465,9150675058121249792105),(1466,9003002002154945085596),(1467,54408119017795615619891334),(1468,6789226075725204021383),(1469,1116991675178483832),(1470,1058472370631721099),(1471,896269658066968598),(1472,7674638264414590042248),(1473,8892393622247847624847),(1474,132505916637357),(1475,1013431426757615773),(1476,124806650757288),(1477,842273747646120104),(1478,5050924178592472893719550153392296),(1479,4722803383716721328157),(1480,6789226075724801294471),(1481,128655343706227),(1482,123709823844564),(1483,16242204855),(1484,1035926881885814886),(1485,4501550550019692281918),(1486,1008905284121591904),(1487,70729023428980979902242951),(1488,33247747651866065476247569),(1489,9150620988537844391975),(1490,1008876693463351355),(1491,132506721845393),(1492,3210012722792375828511),(1493,67074236309554),(1494,4722645739035582259225),(1495,134705208270977),(1496,1080992568462663776),(1497,4722618710289448951825),(1498,1294399),(1499,10603716655),(1500,132506923630804),(1501,16376103069),(1502,1098995969439744028),(1503,16644964481),(1504,1035914785915191329),(1505,9150688561780017922200),(1507,71636972343424649354141782),(1508,792729753027199111),(1509,7895918079570966880271),(1510,7895994680899423969297),(1511,7896017208799139078230),(1512,614082943732089349876419616800),(1513,7896048722998931275862),(1514,73147907842651545548800050),(1515,963866537121988624),(1516,129206576341137),(1517,127007552839815),(1518,8633913992245169700999),(1519,132505379881095),(1520,100617126535303),(1521,15772287111),(1522,13959807115),(1523,13959831691),(1524,601703543339235547127562600480),(1525,132506923573383),(1526,576493741612138528),(1527,8892294512816187367510),(1528,576527829895462971),(1529,4722803365022808866847),(1530,436883252675215389),(1531,123709554950289),(1532,1013397887625928849),(1533,117653515804703),(1534,1094492369409720377),(1535,7895994680903249608737),(1536,126458938441933),(1537,601703543339361671008483762208),(1538,123709622460569),(1539,1049465169229701263),(1541,963874235381686358),(1542,1085496718316142761),(1543,328069590590126728122109534526756804075606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2565243,get4 s2565243 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2565243 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f763d7862717e1 0x13645e2c18910b5 0x2f140ac44d98e3e 0x136626c84fa9813) (w 0x1eb412c827117ad 0x18d4605867d0626 0x150c2d843138c72 0x19da27dcc0b0c5e)) (q (w 0x17b427d81e9020e 0x7a62fa87a8820f 0x163c3d44bd78b16 0x2f5c08387ac9823) (w 0xd3c41f88710626 0x41e32187850672 0x1ea429d83f70b69 0x1eac2f7858f06ce))) (q (q (w 0x19f42bf85750cee 0xd4c2cc86128627 0x17d432187b110e2 0xc4c3d6858b0f52) (w 0x17643c28339178e 0x41c19086390c76 0xc042a18622820f 0x1ec43d6849d0627)) (q (w 0x198432d865f0f4a 0x302c31c45998fba 0x13ec60745998b32 0x1ec43d685ed0bd6) (w 0x198432d865f0f4a 0x136460485990fba 0x136408384fb8f0a 0xc42083c0b70f0a)))) (q (q (q (w 0x189c5d544d98c4e 0x19f63d78599851e 0xc423eec3270ee6 0xce40838705064e) (w 0x2dc3d7828f0c4e 0xc42083c7850ee6 0xa1c3c283390c92 0x2aac27d4bc7820e)) (q (w 0x8dc4ca44fb978e 0x2f442f189a70c72 0x41c27d87050fba 0x190418844fb8f0a) (w 0xa1c3c2833909f6 0x2c415344fb820e 0xa9c2e78638854f 0x41e08384fb0642))) (q (q (w 0xa1c14780b70f5d 0xb5205bc7730f0a 0x1c7c45982ed0672 0x2dc08386eb0ee6) (w 0x15cc33b41078f0a 0x127413a82790a82 0x21c43d287ad10be 0xd2c330865f05ce)) (q (w 0xa9e19c825d107e 0x21c42f984d90f5d 0x23b226cc339069e 0x217c26484fb8a82) (w 0x197c3d287b10f5a 0xa9c26c86610cb6 0xa9c1938aac854f 0xc9c4d68310854f))))) (q (q (q (q (w 0x1bac17684c70e0a 0xce405b8107054e 0x1c7c5fd87730f0a 0x2572083c11b016f) (w 0x6dc4ab42a78bb2 0x23422081488623 0x110627784f11622 0x9740c08aa70d9d)) (q (w 0x2dc0c187a50cc2 0x136608387050f0a 0x9743c281071355 0x1e9458787b08ae7) (w 0x13642b986610cb6 0x13c424a8b1089b3 0x173e3d2857389de 0x55c5e681730d9e))) (q (q (w 0x41c38280b709b2 0xbb40b5834a89b3 0xce412e84d90dd6 0x41c38283270ee6) (w 0x41c60144d98f0a 0x6c40ec48ed8f0a 0x8dc5938b9f066e 0x1dcc476867c932b)) (q (w 0x1e140838705064e 0x23b630c85b08cfb 0x25744ca49ab8c5e 0x26562fa89ab0c6a) (w 0x18e42f5861b06bd 0x1e943d887ad132a 0x41c330865b0cbe 0x173c37544d989b2)))) (q (q (q (w 0x2f340b581730d9e 0x2dc26c867d02ae 0x12fc26cc1070e0a 0x5645c787a48b9f) (w 0x16cc51f83e710be 0x200a33ec7050966 0xce448589030c4e 0x2cfc3d249958c12)) (q (w 0x1e1408387050672 0x1e924d5c5cf04ba 0x1c14193833911c6 0x173c4388785020e) (w 0x15d43a587aa91c7 0x242c481867d0c4e 0x136419c89950f5a 0x238c30489ab0f0a))) (q (q (w 0x41e2e7810702b2 0x97437582ed0695 0x13ec41a8157064e 0x12644cf88410e0a) (w 0x1eb4268885f0992 0x196c32f87a50f62 0x1e1419c81070cc2 0x2de26c80b70ee6)) (q (w 0x1eba083c6270f5d 0x13ee31384d98be6 0x18243af85931205 0x23041e683668b9f) (w 0x2642db467d8b66 0x263c24e83cd079e 0x61420684f309e2 0x99413187ad0d9e)))))) (q (q (q (q (q (w 0xce4169409984ba 0x16de14788fc879f 0x263a471c23f12ad 0x133e27884f3099e) (w 0x2fc24cac66117e5 0x2aae2c989ab8cc2 0xd3c0b9811b0e09 0x21c44ca871f0cc2)) (q (w 0x2e924cac7a50672 0x2ab62c987a50cc2 0x1d7c3c2899509f6 0x26543c244fb816e) (w 0x2c3e19c834c932b 0x265259fc5eb08f5 0x2ee227dc4fb03d2 0x18ec26984d50a76))) (q (q (w 0x16443d687ab0aea 0x2aac3d486550b1a 0x56405b875f0672 0x1c1419087a50cc2) (w 0x26563c284fb064e 0x15d43d68a6911f9 0x1eac263863b0ade 0x1ec44ca86290c4e)) (q (w 0x1c1419080b70ebe 0x26563c284fb064e 0x1eba0f4caad03d1 0x7a43138bbd0bc6) (w 0x13ec1908327132a 0x7a605b875f0f0a 0x1603380650009 0x18e2032cbf10f09)))) (q (q (q (w 0x196c5f840678bca 0x2d4a4cac59309f7 0x98c3d686cf081a 0xd34555c25d04ca) (w 0x2ab632d83390f56 0x13c404d839910bd 0x1438f818509e6 0x259c39e879500c2)) (q (w 0x1d943d686cf081a 0xd3412e826504c6 0xa241468aad03fa 0x196c19c873d0f4e) (w 0x160de83cf132a 0x1eb4367818b148d 0x1794120826504c6 0xa3c18487af0c72))) (q (q (w 0xc840de85930672 0x14193870509a2 0x90620684f0800b 0x144024289830a) (w 0x21c42db8005837a 0x2dc3af81e90f62 0x2ab2146c7850ee6 0x21c419c828d061e)) (q (w 0x2dc3af81e90f62 0x17ec5ea43098f0a 0x6e43348689033a 0x1ea439e87a7100a) (w 0x134400286390bb2 0x676459871e800b 0xa3400281fd05bd 0xc9419383230e0a))))) (q (q (q (q (w 0x1e1443883090642 0x7a405b875f0ee6 0x6f459d40058f62 0xa3621e867c8373) (w 0x252c31b84f71299 0x7e40fe87ab0aea 0xc261908339062a 0x13c42778acf1349)) (q (w 0xfec2da430f897e 0xc9619c84ca862b 0xf3e19c8c090ca9 0x1bac4598a990ca9) (w 0xc941938705079e 0x1dcc147871f0672 0x1eb41848598864b 0x1dcc14783250cbe))) (q (q (w 0x6243ee87048613 0xc2417686eb10b6 0x1e142e785f30f5e 0x7a405b875f0ee6) (w 0x10343674309800a 0xd2c0ab81750d32 0x18fc2f680c4864b 0x2b841e583c9142e)) (q (w 0x13bc4c7849d0926 0x1c14268817f099e 0x13ba062c321064e 0x60c595834b90be) (w 0xc9437543cb893a 0x2c3c32f87ad0796 0x3143af80990672 0x3160c188568133)))) (q (q (q (w 0x26417686eb093a 0x2dc3b987850612 0x2c3a002c00503d2 0x18a43d58aab0c82) (w 0x1d7c0dc87728133 0x1431387af016e 0xc2c40241b98f0a 0x1ec443881b90132)) (q (w 0x7a43c280050ee6 0x189c48580b70ebe 0x241a002c785000a 0x19841de409980c6) (w 0x6e62a18676816f 0x16cc2da858314ad 0xc2620284d683d3 0x2acc3d641e983d2))) (q (q (w 0x15d41d38564864b 0x1ea42c787ab077b 0xf2e0028603122e 0xf3e16182bf0c6d) (w 0xf2c487862700c9 0x19840ac82cd0f0a 0x1963d680050f4a 0xf2e2d98a3f078d)) (q (w 0x1ea4313858b1355 0xb343c28603121e 0x19400287a502b2 0x185c21785de80cb) (w 0x102c2da44058c26 0x14b458c440b8a76 0x132e3d887a9085f 0x13b226bc3391005))))))) (q (q (q (q (q (q (w 0x1d2c3d44583938a 0x1c145e286ea8b6f 0x20fc1a9832705ee 0x26322e7c65b0672) (w 0x1ea42c587ad0aea 0x1eb451d8bee8cfb 0x13ec3d4858b0cfa 0x1ec43c28065097e)) (q (w 0x17fc3d786270c06 0x16da27dc785000a 0x189c27d87ab0c06 0x1e1419c85ff0f5e) (w 0x13ee3d8865b000a 0xd9a2dbcaab0b9d 0x258431a45cf8a8a 0xe7c2b787690962))) (q (q (w 0x1ea427c892713be 0x142ff87af0c06 0x1e140fe85910c52 0x1d7c25f85b70f56) (w 0x1943c287b109f6 0xa4227dc0050bf2 0xf5c47f45b7934a 0x10e4258813d066e)) (q (w 0x1f6c27684ef058e 0x12fc4d2863b0c6a 0x19f603280050bfe 0x12fc00285ff0b6d) (w 0x12fc31d8321064a 0x1943c2867d0ebe 0x29fa192c4fb0c8a 0xfec14885b796a2)))) (q (q (q (w 0x193c2ba87ab09f2 0x12fc192856f0c96 0x1ea42ff87af00ca 0x19f600284fb0c06) (w 0x2d3c36782711331 0x1da41eb84ec8d13 0x2044d9883911aa 0x6cc458823700f6)) (q (w 0x1ec40f286890b0e 0x19f43d684bf0ade 0x142ff86030f52 0x13ec327864500ca) (w 0x180c3d444fb864a 0x15bc3d8800514d2 0x1d7c33e87ad064a 0xc9600285f909f6))) (q (q (w 0x100c27dc98f09dd 0x13440ff440389e2 0x15ce0c6857283ff 0x125433ec1750dd5) (w 0xa242778a470d9e 0x1a265fd871f02ae 0x101c0b588350dd5 0x1c7c268885f0e0a)) (q (w 0xc940328bfb0d12 0x45c0b587048d13 0x5542b98abb0dd6 0x55c5e68bff0d9e) (w 0x1b3a34ccbfb0e3e 0x13bc201849d0cfa 0x180c265440382ae 0x55c27883e70cbe))))) (q (q (q (q (w 0x1eb400286990ebe 0x19419284030d12 0x1434c875f04ca 0x1a243d6832500ca) (w 0x1b3c20488348807 0x5ac0b7871f0dd6 0x134442f870502b6 0x19619280650806)) (q (w 0xc9640c88bf0f8d 0x1c02201c2ef069d 0x98c4a344cb85de 0x1a2617788a68cfb) (w 0x96234cc53d174d 0xd6c22c473d8102 0x98c419474b86ae 0x20660408b0a8fbb))) (q (q (w 0x1d9241ac07b10c9 0x20412d476585d2 0x150c13f85b49163 0x9cc12b48bf87fe) (w 0x1b92483c20504e7 0x1b7a112c925044a 0x253622588b3019e 0x9622bcc20b0af1)) (q (w 0xd524b3c2770386 0xc040874355801e 0x2a142b2498d807a 0x25be2c9896e932b) (w 0x69a4d5c2ef0e29 0xd4417a82f30656 0x1b524efc2651026 0x204a50bc6d70aea)))) (q (q (q (w 0x78418f481385de 0x295e3a7831e83c3 0x1b22542c32f1709 0x16d254cc6db05de) (w 0xcf44544aab8a8a 0x29c22380c69153 0x2ace22380a8955b 0x1a42567c329069d)) (q (w 0x1cb2570c4b7096a 0x1e92585c7190806 0xc844fd4b0f8cc2 0x2cee596872493f7) (w 0x18425a8c3351709 0x229a5c2c5090a0e 0xb5a5c7c1670cc2 0x4845e94ba5847e))) (q (q (w 0x8ee190823a9773 0x299205fc0bf0211 0x1d941a74a6585f6 0x2ef619386c08ecb) (w 0x1a62409c65b1025 0x15145d3469984fe 0x6f44024bc784fe 0x1caa5e6c725100b)) (q (w 0x5e43604bd18c4a 0x296c1514bd382e6 0xbbc239861697ab 0x132c3884bd78cc2) (w 0x74c1778b7a8997 0xcd41998ad897e7 0x2ffe19e8350866b 0x26561b3857b1329)))))) (q (q (q (q (q (w 0xd524f6c57f13d9 0x18a418b4c038456 0x18a43e84c0995b2 0x1eaa605cb930f22) (w 0x1e4a607c7af0c4a 0x304e3c5878f12e2 0x30563c986290fa5 0x305e39386290e35)) (q (w 0x30663b786290ef5 0x16ca60dc6270e55 0x5dc37a4c1d87e2 0x59c0bb86de983f) (w 0x2f465e887269843 0x308e373847f0f25 0x1f9a612c3a7150d 0x18a43c74c278c06))) (q (q (w 0x15d45b14c298f9e 0x25164a28b7c96c7 0x1f1a615c6030a91 0x1e2a616c78b0c52) (w 0x2032506c793141a 0xaec0874c2f86ee 0x30c608387848577 0x1eaa619c1a10ad9)) (q (w 0x11d43c24a7394e6 0x3ac5154c358dce 0x283650686e6986f 0x2ab211cc23907a1) (w 0x20c5b543d18592 0x3a607080e8955b 0x253214ec0df0539 0xcc419a494d859a)))) (q (q (q (w 0x2dae19d8bac866b 0x1faa4ccc6571331 0x132446247eb867a 0x24160d98904918b) (w 0x75a100c1990401 0x61c5fc41d78162 0x19f619e867c975b 0x1f724b7c34312dd)) (q (w 0x58c5d947dd82c6 0x204e1a188129767 0x206a5fcc6590c29 0xcec4a3481b8672) (w 0x249e2c789269873 0x277a585c02f1615 0x2e1415949df8cbe 0x2e161a28ba88567))) (q (q (w 0x26624bbc33912ed 0x179446249998b16 0x19f632d867c918b 0x206a5d4c33917e9) (w 0x196c61c481b8a92 0x2de19f80b697eb 0x249a0f4c27d03d1 0xcf44ef49278c4a)) (q (w 0x8be117835493bf 0x2cf261cc5f10c71 0x30ee43986390dfe 0x17c261ec56f1331) (w 0x1b2a61fc9b31516 0x1b9a620c6d90c4e 0x1b9a621c6f70c4e 0x1292622c6f30c52))))) (q (q (q (q (w 0x24ea623c4f31436 0x1c5c3c24c4981d6 0x13c44058a448e2f 0x13bc24a8a469017) (w 0x12fc4d284ee9897 0x313e3a58794989b 0x31463d584790de5 0xb92629c4bf09e1)) (q (w 0x24d43c34c5581c6 0x315e19c878f0d96 0x31663c284730f0d 0x1f5c26bc4d70f99) (w 0x200c3e64c5b8f26 0x1f442c787ca9007 0x304660887aa98bb 0x1aaa020c99b0081))) (q (q (w 0x1ec5be499b8ed2 0x1e342c7878a98bf 0x1c242c7870a98c3 0x144c00c836a98c7) (w 0x15ac12583e08033 0x107e20f84b086d7 0x144e3c7858b0f15 0x31963dc858b0f69)) (q (w 0x1c6a58ecb1d04a5 0x189c5664c1b9836 0x189c3dd4ad995b2 0x189c3c74c678f0e) (w 0x1ee2635c7d518d3 0x31b63eb87ad08e6 0x1f64637c6270f25 0x11cc0838c5898e3)))) (q (q (q (w 0x18ea083cc6718e2 0x12fc4044c3d987a 0x316662c879298e7 0x1c5c60a862918a1) (w 0x31d631487b68e2f 0x8141aa4c778f0e 0x1f5c2c587cc98f3 0x1436286861698f7)) (q (w 0x1b8263ec2f71641 0x24d40094c7f85ee 0x320e17b8bf89903 0x1b82571c17915c5) (w 0x30840958c8582ee 0x1b9a643cc21024e 0x162c3504c8982ee 0x4ac35a4c8b8d6a))) (q (q (w 0x323619f802f024e 0x55c06f8ae302a9 0x31b2648c127191f 0x1c44ee4c938c0a) (w 0x1b2c138895a93bb 0x323a4adc0df13ba 0x18140324c95822a 0x12cc50c4c9788e6)) (q (w 0x4ac4544a199012 0x1a82451c8a3024e 0x49c3708c7f139e 0x27746404c7f8256) (w 0x31fc06f81270256 0x21f263fc33f005e 0x32063028473024e 0x320463f8c91190d)))))))) (q (q (q (q (q (q (q (w 0x228e451833f005e 0xce437382f71419 0x37c4ee8c56941b 0xbc40f84dd141a) (w 0x308a506c8a3067e 0xcfc017833912b6 0x323c08a870292b7 0x256c5068c8902e6)) (q (w 0x228c40f833f005e 0x32343c7481f8672 0x18f240fc339103e 0x10cc34748a38ade) (w 0xfac50589df09c6 0x1a7c35b87ff07d2 0x1a8434b81950d0a 0x4cc098812f024a))) (q (q (w 0x29b20cac81f0112 0x65423981330262 0x4ac09086fa832b 0x49c08c86b68243) (w 0x1bec08e869e8d2f 0x5cc0b381210d2e 0x1ad20cac195023b 0x65434bc1330262)) (q (w 0x1a603483ac832b 0x6ac0d685ff15b1 0x309460543ad8352 0x27024adc5ff1272) (w 0x2c624efc81f0fce 0x15c132852d0fc2 0x1f8640f8089009e 0x1f843c5889f107d)))) (q (q (q (w 0x2240ca812304ca 0x256c4ef47e1903e 0x1b723f0c1950fc2 0x1bea4adc11701be) (w 0x256c0aa49df8246 0x1ada4adc9df009e 0x1bea4efc11b0252 0x256c4ef869f023e)) (q (w 0x55c0b9816702ee 0x2d823f0c7e112b7 0x207c4ea89df8c4e 0x6560ca87e10f1e) (w 0xc923f0c2f70fd5 0x84c49e43ab8756 0x275640f8654927b 0xeae02786050755))) (q (q (w 0x302a506c9390ad9 0x29f42b54a6d8bfe 0x14b4512825d14da 0x4cc02a8057001a) (w 0x27560ca83ab13aa 0x48c512889f1485 0x15409989d50f16 0xd4a4eac195001a)) (q (w 0x287a2cdc4e70b36 0x1d42b78c4107da 0x19241d386650aca 0x17fc3e54a1f9272) (w 0x1952521c78b0c4e 0x27540988a6d9916 0x28641924a7d903e 0x29b40598c971322))))) (q (q (q (q (w 0x264653e881f13aa 0x2ac22cdc59b0ca9 0x189435d8a198422 0xeb40d285ff0d56) (w 0x181450f8c0a875b 0x4c4521852d0bfe 0x6544ea8991075a 0x5cc0b386fa875b)) (q (w 0x27560b387249323 0x45c0b981770db9 0x195250fc00d191e 0x59c34f43ab8756) (w 0x4a46478c849487 0x47c5214a1f943e 0xeb450f89910246 0x14344e843ad832a))) (q (q (w 0x27464ef878e8a1b 0x20221d5c81f0755 0x324c32a83251376 0x13741d586b50166) (w 0x27421d5c3ad103e 0xeae1d683ab0d2e 0x59c3868c950e51 0xeb41d58c1f02e6)) (q (w 0x70c0084195832a 0x1cb419f88028757 0xeb60ca87d70256 0x1f5c1d684d70f25) (w 0x2d3439643ad832a 0x1f5c3e6858b024e 0x316c0ca83ad0d72 0x4cc35c43ad832a)))) (q (q (q (w 0x1a5e0ca813109af 0xeb434b85ff18e1 0x163c35d4195832a 0x12ec1b343ad8d42) (w 0x200e2c786f28d2f 0x2d8c4a5822d1209 0xd941f88696903f 0x143617b850c9377)) (q (w 0x70e13c81c304a5 0x27464a5822d16c5 0x2aaa3fbc6330fed 0x2aaa4efc36708f6) (w 0x287e1b3847b04f2 0x2602536c41908f5 0xe3c0874981857a 0x189437b438f8716))) (q (q (w 0x18943e34a7d8de6 0x1f7436c4aab8f96 0x6a46044b4d8e56 0x11ec1ee4b618356) (w 0xce440b8bb4983f 0x2de17380b6902f 0x315e4a5893f0341 0x1aec1d68bb51469)) (q (w 0x4c40998c570d56 0x28d60ca8939025e 0x315e392858f0e4d 0x316e09688170ca9) (w 0x302c62d8bb50ca9 0x27842da4c5b946a 0x2c40eb82e503d6 0x13c33241d78156)))))) (q (q (q (q (q (w 0xe3c1be49e180ae 0x6445a085b498ff 0x31fc1f18075049a 0x1bca5a0c2f905ca) (w 0x1bc2286c58f0a1a 0x13745a0850d1392 0x2ac058865100ca 0x70c08f8011014e)) (q (w 0x15243468aef0436 0x4a462b8195146a 0x143662d89e1075a 0x95c2f781b50c69) (w 0x4428683d708f6 0x70c27184b30ed2 0x2bbc4f083ad0436 0x65462d85490d1a))) (q (q (w 0xafc19b450d946a 0x325c302850c9683 0x47c19b450d946a 0x12b40d08a3b0c76) (w 0x207c49f8565152e 0x28d428685751296 0x214a286c1951272 0x143251ac6bb0c52)) (q (w 0x5dc35f450d8bfe 0xffc0344a9782f2 0x14364ad850c80d3 0x21a24adc3ff17cd) (w 0xfd42764be78836 0x2dd65378b7498b7 0x30de0ac8185186d 0x1eaa63fc85702b1)))) (q (q (q (w 0x263a640c72709b6 0x19145544c858742 0x1e4c56386e69553 0x1b6c5538710990f) (w 0x2aa436e4c8d8c8a 0x321c6468ac70d7e 0x1db456386e29553 0xb923b6c8811552)) (q (w 0x8dc19b82b9057e 0x129421f85351366 0x12b41f184ed0056 0x1db45b289ef07f6) (w 0x55c57c8c370bf2 0x1fc097893b02fe 0x30fa3b6c15901d6 0x27bc14281b1066e))) (q (q (w 0x9645768919074e 0x4bc2ff876d0396 0x30dc03f893b02fe 0x17e4003815901d6) (w 0x62456386de8edb 0x2aa626d815902ae 0x2504543837b1271 0x1b7a543c007074e)) (q (w 0x8dc61e4a499492 0x2d2c5548c4d0b0e 0x22943948265016a 0x2aa626d815903ca) (w 0x13e4554873f13dd 0x1c6c395872503fa 0x3094640806509b6 0x17e400381591126))))) (q (q (q (q (w 0x180c2ff89170eda 0x2aa609e89b28e7f 0x2d2c5408a8b10ae 0x20448c844d10d2) (w 0x1c0ac873f0396 0xf9c35e473f8eda 0x1b7c0c689c509da 0x30de0ac8157158e)) (q (w 0x2c8261ec32f1879 0x1af255fc9c5157e 0x30fe27683e707fa 0x161a61bc4db186d) (w 0x2d461b8c4d187a 0x1ca413288a502b2 0x136c39284db1126 0x30042ff873f0bf2))) (q (q (w 0x30f63b681590c06 0x2d45fd8abf187d 0x1c7c44981591802 0x1db445286030f52) (w 0x2afe61e87ad0bf2 0x193c05a886b0521 0x27bc1cf85f90c96 0x1c94456864b82b2)) (q (w 0x180c2ff8c8109b6 0x1ea427c864a90d7 0xb3455f886b121e 0x1db430185ff1902) (w 0x2d418d863a8c97 0x5643018c01168e 0x192c39f81cb1162 0x2c1968c3a8edb)))) (q (q (q (w 0x8143b6887704f2 0x72c04088b104b2 0x1cfc2fc85ff0c96 0x15b418d89b28c97) (w 0x2a2c48b876d874e 0x192c1d389eb10d2 0x2f72325c1590e7e 0x7b463c473f8396)) (q (w 0x192a435c25904b6 0x15ec4f3464b8c0a 0x20c54f48ad86c2 0x26164c28158957f) (w 0xd3c4338bbd0d95 0x20e426d869e977b 0x1ea426d87248d3f 0x1eb426d8728987b))) (q (q (w 0xc3c5248c7e987f 0x229429680b5186e 0x9940ac81e50c8a 0x292661f84db1126) (w 0x1a7c524813100c9 0x30f42ff85f90c96 0x237e17b88de9493 0x246447f85ef0755)) (q (w 0xf5c20e80bb0892 0x1b7c4e284ed10d2 0x14b40ac81e511be 0x1da461f85f9114a) (w 0x17fc61e84db016a 0x194325869f1492 0x2ee325869f0262 0x2ec1d380b50ed1))))))) (q (q (q (q (q (q (w 0x192c4f0864b0d3e 0x23544d940bb8c0a 0x12fc4d281b3046e 0xeac4ff85868757) (w 0x5640f284bf134a 0x20c0948a9e91bf 0x614325812d0d7a 0x13b41f380bb18fe)) (q (w 0x56425f85ff11be 0x292409686a09493 0x1ad405d81290c96 0x181432581290d72) (w 0x2ee2fc80bb025a 0xf0e1b283c31489 0x292632986451779 0xfec32589d30d3d))) (q (q (w 0x75a5dec0bb02b2 0x2e9c460854d03e6 0x75e1f188950116 0xf8c0eb807511f5) (w 0x13c44c789c5158a 0x1d5c32584bf0522 0x2ef405d815907f6 0x1204243869683af)) (q (w 0x75a0f9c3fb0912 0x53c1f141d78c0a 0x12fc14884f1158a 0x5640eb83fb0c96) (w 0x2ffa05dc6050176 0xf244d241d784c6 0x1c6a2a6c4891312 0x2ea325c78509b6)))) (q (q (q (w 0x117453840bb8c06 0x17dc0ac8989134a 0x1e161d0898888bb 0x1e14258845b07b9) (w 0x22560ac84ed02b2 0x2ec38c84db0ee5 0xccc1968b4a91f7 0x14ec29e800b1876)) (q (w 0x235c1bd80230a52 0xeac28180bb0c0e 0x7944c789ff11be 0x1b7a1d5c89502b2) (w 0x136c4a6872b12f2 0x1a7c09880050c96 0x23ec05d86530756 0x263c4e988a5138a))) (q (q (w 0x13b444a815903ca 0x2b1c37241e582b2 0x24944bd43ab8176 0x9c48c88810756) (w 0x56409a818901e2 0x3c605581570176 0x21bc4b982ef14a5 0x4940c780e501b6)) (q (w 0x2ec329864501e2 0x1804277815707fa 0xfd450e887f1132 0x2ac1eb83ef07f6) (w 0x153425883d508d6 0x5640f288690832 0x2e8c1338ba081b7 0x3c605d864f0ca6))))) (q (q (q (q (w 0x5a448c8125031d 0x1ae4072802701e2 0x36c3eb872d0db6 0xf5c1ea846b0156) (w 0x180444c84b110fe 0x13bc4348419143a 0xff41fd86450a9a 0x5640f283ef07ea)) (q (w 0x1b3c26d86c281b7 0x5a62fa893881e3 0x30fc47d82ef10cd 0x55c45283fd01e2) (w 0xfec06d88df10ae 0x1caa1d5c15903ca 0x1432584db0b32 0x1db226dc8fb0176))) (q (q (w 0x18e419084db11ce 0x21a41d5887f0bd6 0xfec1fa83ef01b6 0x262206dc15903ca) (w 0x15dc4c441e58746 0x121c0f28859130e 0x17f406d43ab8522 0x191617788fa89b7)) (q (w 0x274c3b489eb0d3d 0x6764a6819c8c97 0x224a327c7390e8d 0x3c6078815711b6) (w 0x2040c7811f0d3d 0x2304406808b01e2 0x13c432286970716 0x30044e289d3114a)))) (q (q (q (w 0x13b406d84db0bf6 0x4f44de40f182b2 0x106c2f286391076 0x191449846538bf6) (w 0x30f432980f1187e 0x13c423685fb13a6 0x56406d80bb09da 0x21a2078c4db114a)) (q (w 0xfec322c3ef118a 0x36c0ac80f10ca7 0x192a078c0db0be6 0x136c1d3880917ce) (w 0x2d406d815901e2 0x3c60b786be81b7 0x56226dc0ed1455 0x3844ee464b8e5e))) (q (q (w 0x5ac0ba86c081c3 0x3c607886dc8d3f 0x216636b81750de9 0xf7a0f2c1e508c1) (w 0x36c258845b029e 0x5643c2860f09e2 0xdec41d445b8c96 0xcdc1f182b9035a)) (q (w 0x18e42c0812f029e 0x10d421f81290e8e 0x12941b28a810a6a 0x13c4096817f0306) (w 0x36c05d8159097e 0x314a22dc98508b6 0x53c40644618306 0xd8c05a84ed0716)))))) (q (q (q (q (q (w 0x183e0ac80db08b6 0x562325c22506a5 0x116e307845b1346 0x116a307c2ed0fd5) (w 0x6bc502483b8be6 0x2912433c9190436 0x124c4fa883b190a 0x116c0ac80b509da)) (q (w 0x20ee24584ee88b7 0x116a440c18309dd 0x215a449c1590ca6 0x83c4b948959312) (w 0x11ac0a68894914b 0x106425883d508ba 0x36c05a85fd06ce 0x116c0ac83f507de))) (q (q (w 0xfec177877c88bb 0x225605d845b02b2 0x113c147812f0f1d 0x1d1c44a87d50bb2) (w 0x1eb43eb877d1126 0x2d422e80db0176 0x116c0ac83fb07de 0x4bc1128a48889f)) (q (w 0x13bc0ab817f0306 0x113c3a38869087e 0x2d41f783fb07fa 0x116c06d80bb02b2) (w 0x2ee1e489a6816b 0xfec227c3f510fd 0x12fc05a845b07de 0xdec4a040b582b2)))) (q (q (q (w 0x117608d80da87df 0x2a1a449c8f30341 0x6b4015828504b2 0x53c19b89410362) (w 0x2a2c20d84ef1366 0x4b409788691502 0x11743b484b1119e 0xfec1fe83a7097e)) (q (w 0x56406d845b016a 0x36e34f80f0816b 0x3c6373816b0e05 0x16ca0acc0b50ca9) (w 0x25bc3c5445b964e 0x56c360445d8ede 0xbb4453465582c6 0x22560b387b68d3f))) (q (q (w 0x1b52467c1610dd9 0x2d427248db82f2 0x237e44a872689cb 0x1bca47dc1610db9) (w 0x2d4271493182ee 0x1d8c0bf884089c7 0x236e46d87b6929b 0x2a5c37681750da1)) (q (w 0x25ee05a8bf092f3 0x13ca47dc15b11f5 0x1eda4c2c409031a 0x56c39049319262) (w 0x28fa4d1c9910e0e 0xc9c5f649a78aea 0x27d60d88336937b 0x1b824ffc2ef1691))))) (q (q (q (q (w 0x1ada370c16b0256 0x4860a586e10242 0x1b8636f816b0df5 0x3b40aa806b01b5) (w 0x1b82035c1270242 0xcf436340db91f6 0x1b4c0de86c88243 0x1b8613c8bc88d8f)) (q (w 0x68247dc3010225 0xc8456d4a1d841e 0x1df2515c34f04ba 0x13ca3e4c7c9037a) (w 0x229a524c409030a 0x14143094a5384e2 0x29c605a8b9a8a0b 0x2a5e37d816f0d85))) (q (q (w 0x1ee2515ca2b06a5 0x1ee2563c70d02e6 0x59c3964b279026 0x59c38c4b9b8f7a) (w 0x1b40164ba18eea 0x15d41e38986974f 0x195632a8a96977b 0x139a228c0b508a1)) (q (w 0x2d427044e7816a 0x115e05a845689c3 0x115222cc0b508b1 0x2d42294455816a) (w 0x208e05a882288a7 0x22249ac0b51269 0x2d45a24089816a 0x1a3605a868c952f)))) (q (q (q (w 0x27023a5c0b50e95 0x2d462749c1816a 0x143605a850c968b 0x166a0cac0b50329) (w 0x17d43e540b5816a 0x22cc0ce87188b37 0x22ce0678454833b 0x12241fd8c8514fd)) (q (w 0x2fb6208845097cf 0x11525f8c0cf08ad 0x6f44694c378822 0x30f6208845891a7) (w 0x30fe012801b0739 0x76612b802303b1 0x301e1298c0704ad 0x211a5e5cbcb0d9d))) (q (q (w 0x27740444c4d87ce 0x31e625984e4989f 0x27b263fc3210241 0x2c843b549ed8802) (w 0x32160ba87ea9903 0xd42643c3c90c75 0x180c3bf4c8d82ae 0x32461f384e4991f)) (q (w 0x1b62649cba90e1d 0x9c43ea4c9584e2 0x32661f384e6992f 0x298a64dc5811599) (w 0x12cc4784a638b02 0x327608a86aa91e3 0x138264fc11715ce 0x327c36c44e187ce))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc0b9870f02f2 0x327e0b3872b02ee 0x328606e80d70d55 0x13c2046c08d0291) (w 0x13442784149851a 0x5bc4c286d89947 0x134442f870f0936 0x2d7a652cc9f0f76)) (q (w 0x30142774b5f801a 0x329464f87bb09e2 0x4643c84c0582ae 0x2c4c3554ca58672) (w 0x327c3dd88270156 0x5d436c81610e56 0x329e12e8c050dee 0x1034144828d1299))) (q (q (w 0x329c3b582650faa 0x1eec0b0872b04ba 0x1c3c0ba86d9193e 0x253660286f702d6) (w 0xd342d183211145 0x197c2c687d905ee 0xf9c588843f131e 0xa2427884ef0faa)) (q (w 0x1cac652815709a2 0x327c3dd88d902c2 0x5ac38781750db2 0x1102451cc050dee) (w 0x9dc56684d10666 0x1aac0138b1315da 0x1c441381190156 0x55c4a688a30112)))) (q (q (q (w 0x1b640b5870f194a 0x1bdc0b0872b02ea 0x45c64f87bb180a 0x5840b5872b0e1e) (w 0x302a220cc050dee 0x2594451c125074e 0x2dca4a6c43506c6 0xfac1f482b317b6)) (q (w 0x24d427386d907ce 0x1aac3ec84410f42 0x329650886f6993f 0x1934320895911b9) (w 0x1904513495985ee 0x228c4634a278c9a 0xcf44e048a3929a 0x10e1cc8042918f))) (q (q (w 0x12c420c89d706cd 0x2ac355439990e6 0x302c0988c9e929b 0xd8c540889910fe) (w 0x165421a842706ca 0x231c236843d0cbe 0xbdc1a649c18b1a 0x18e43ec86f70642)) (q (w 0x27043dd8493092a 0x10f419e865f04ca 0x289c0ac434d887e 0x1bdc22082f70cb6) (w 0x11b424984950fb2 0x25743e88591067a 0x10f421f834d0faa 0xc8419e8b089383))))) (q (q (q (q (w 0x1eec21f843d0c72 0x38c5c849d79382 0xecc17382ef0efe 0x2b3444c83190d56) (w 0x10d4605832d0262 0x18d411b895d067a 0xd343ea86390642 0x30143dd843f087a)) (q (w 0x5644eb86f71382 0x25743e88591067a 0x10fc21e834d0faa 0xece4e087bb0cc2) (w 0x2b3409788bf1699 0x8dc4ae8c0b065a 0x1f5431c83210c6a 0x198421f843d069a))) (q (q (w 0x27043dd83b30fb2 0x27043dd866102b2 0x1f544ae87d10b22 0x10f421f833d069a) (w 0xd3662e8158846f 0x1f621d9c47f1219 0x275e23989c18bea 0x1eba584c6010f5e)) (q (w 0x2e462398b4d8c02 0x26ba463c58d118d 0x262602c3910716 0x2660a58bb70b1a) (w 0x2b3457ecb8b15f9 0x2d9c5ad825a976f 0x20c30182e301d6 0x327e0e586a885c7)))) (q (q (q (w 0x329e458807b0345 0x1a5a654c28f0e29 0xd94200849f0a7a 0x173c535440186c2) (w 0x32ae15f86388b9f 0x19da656c1df0e59 0x2dda657c06514b6 0x8e25bbc00f0016)) (q (w 0x1361f08097009a 0x2e72658c27b1701 0x197c3dc4cb38cc2 0x2b543ba4cb58cc2) (w 0x2b5633087b50f76 0x7cc3b04cb78112 0x18042fb8891177e 0x32ee32d87929973))) (q (q (w 0x32f64488761177d 0x86c003807b16b5 0x1c5ad4217842e 0x1ed247cc21911f2) (w 0xa144a74b5b8cc2 0x19843db4cbf8362 0x330e65487749983 0x2972662c6610f76)) (q (w 0x17cc56a884d056e 0x94a56ac2e70bf2 0x7b42da41d983b2 0xafc6594cc78a86) (w 0x19843dd4cc994c6 0x19042ac84f91997 0x33040fe8b5b0c86 0x9e40fec089109a)))))) (q (q (q (q (q (w 0x18bc52e84ed1966 0x17e42fa85ed0c5a 0x16042ba85a90c46 0x33362f986470ade) (w 0x18ec4258a631965 0x33464738566999f 0x68410a8cbf066d 0x1da42b6876d027a)) (q (w 0x25141d3857d0c72 0xd9c43f89930bd6 0x13b42778c0107ea 0x239c2fa8cb5097e) (w 0x7ea10accbd1972 0x142415686b30336 0x170c2f085c90ab2 0x22422a8aaf09f2))) (q (q (w 0xc6c0978059033a 0x2c3c32386430c82 0x213458f8cb68337 0x66a0cec2e70c8e) (w 0x11220cdc9650822 0x66c09884af0186 0x76c180819d024a 0x16ac31182bf1966)) (q (w 0x17cc2fc86090b4e 0x109c65c85f516b6 0x264c2b78a6f0c72 0x2574660836506c6) (w 0x8543b08cbd0bd6 0x150c66386228187 0x85c60381fc8337 0x32cc3118a5b0b52)))) (q (q (q (w 0x15bc061819b1992 0x264c31c8a6f12ba 0x191c1b183650bd6 0x32e42f985f50bf2) (w 0x30e10a8761197a 0x33120cec2ff0c45 0x23d44218ccd05ce 0x76e0988129109a)) (q (w 0x32ca0fdcc3f10ed 0x76c0fd81ad0352 0x2c6c2a085810b6a 0xe841d483a706ce) (w 0x17e40618a4508f6 0x1d845878cbd0be6 0x2132061ccb9042a 0x25f40988843198a))) (q (q (w 0xb9c2f98b0f0bf2 0xa044e981ad0c46 0x66c6598cb90b6a 0x7ec58d85810c5a) (w 0x21cc1fb8cbd0a82 0x12b410a87610186 0x126465a40c38186 0x53c0c741db977e)) (q (w 0xe2c1b1880d03fb 0x126c25f839109e2 0x196c3e942158186 0x201c0928cba855b) (w 0x18412e86470112 0x170e32d8b7a8a13 0x2042e1811f0359 0x854156850904f2))))) (q (q (q (q (w 0xd8c40688c10932 0x16041d4838b135e 0x76c1c883970b5e 0x28b45ad42158186) (w 0x190c3208ccb0bea 0x26bc660839f0ade 0x16bc10a88910716 0x30c1cb81db0722)) (q (w 0x85610a88910be6 0x14264488cc71991 0xe2c0ed8215183d 0x332a0edc0c306c6) (w 0x2d6c2ab84f90be6 0x190424985f51982 0x15bc1d3839f0c86 0x76c1d083670a6a))) (q (q (w 0x4f40fe42158186 0xfec27889c507c6 0x10fc31c82151122 0x30c1d0836710e6) (w 0xac48c41fd83b6 0xcdc2ad81ad0112 0x63c094812f1976 0xab427889c5027a)) (q (w 0x14d42b786471122 0x22210ac43f0c72 0x213410d855b04b6 0x17866608647025e) (w 0x178442189f71089 0x2c3c2fa8ac50056 0xf6c10a8493091a 0x16040fe836907aa)))) (q (q (q (w 0x21cc1b385350ade 0x76c061846d1972 0xe9c1d483a1073e 0x2efc4c78cb483fb) (w 0x7f606183a103fa 0x12fc24985f31489 0x30c65c8bbf196a 0x29e4212421583fa)) (q (w 0x21cc4b28769086a 0x7f40ed80c31972 0x6b42e140c3842a 0x1da40edc1ab0352) (w 0xfec25f89ef13a6 0x7f410a80c31122 0x7f632f87288187 0x1eb210ac65f0de9))) (q (q (w 0xe841ee43d58cbe 0x8541ea89f706d2 0x12244c789ed03fa 0x6340c284ed08da) (w 0x30ba0fec0c309e2 0x15fc2d984a50116 0x14da10ac36106ca 0x22c40643d58e86)) (q (w 0xd9c205838b07b7 0x156c65880888817 0x256c2588239073e 0xcb465d82398ade) (w 0x102c21f84350c72 0xab41ea85810b86 0x1a6402182150ae2 0x191c5ed81fd177e))))))) (q (q (q (q (q (q (w 0x13c40c6818b09da 0x6c402141fd8186 0x32ec19b8b4b0472 0x6340c581850c8e) (w 0xab429a85810186 0x15c4278843f0c72 0x2efc276843506ca 0xd413f804c8087)) (q (w 0xcb40ed85c300de 0x18e42c080430262 0xd8c21f85351442 0x7cc27580c30316) (w 0x7f427884ed177e 0xe2c1ed88c08087 0x2efc0f98043094a 0x30c278818d09da))) (q (q (w 0x30041b3404383fa 0x10c24484990926 0x16da021c4ed03fa 0x15bc32186410906) (w 0x17cc66584f90afe 0x17d45ad85751982 0x30c65a88bf199e 0xf8a0edc0431122)) (q (w 0x6b4037804d003e 0x27cc2248a21083a 0x15042d485f706ce 0xb142fa81db0c46) (w 0x2ebc31c85090666 0x333c2c0857f1966 0x10c4488cb5117e 0xff465a401f8186)))) (q (q (q (w 0x2b52021c0c307fe 0x9ec311808911f2 0x16d441786330c5a 0x150458d81e90bea) (w 0x30c32388730986 0x7c65a88910086 0x13644885f70086 0xd9c1c584ad183d)) (q (w 0x7c026843d0afe 0x1342748cb50086 0x12fc0218891196a 0x2c1a00fc043003e) (w 0x1662021c5d7122e 0x133437f404d864e 0x13440c584ee8187 0x614524834a83b7))) (q (q (w 0x17b415f89b283d3 0x13440bf84ee83e7 0x856310839c83fb 0x2b4a11cc4bf06bd) (w 0x32ac31142ad95fe 0x15d42d383170bda 0xf5639886228697 0x17b42768639057e)) (q (w 0x102e40d845c87b7 0x56222ec54902b1 0x2242a48a5d1816 0x301c22e868c8927) (w 0x133643986388933 0x233a275c01f114d 0x14260ab8c2110ae 0x6a43178a4f0815))))) (q (q (q (q (w 0x22447282810c46 0x20c03c807f00e6 0x102e12e8061110a 0x1aec43781bd1539) (w 0x66a29bc6ab0d42 0x21dc00583670bd6 0x22a429b80888ab7 0xea4094855b153e)) (q (w 0x17cc1f183e106d2 0x15d42fb87570bf2 0x4c131896e8a6f 0x16d22adc6a110de) (w 0x156c00885430816 0x1fc039808911f2 0x184442808300f2 0x17d42fb85f90a6e))) (q (q (w 0x4a40d6440b8aea 0x1e45f245378816 0xb1425784488ab7 0x27ac1b38873099a) (w 0x102c2f6853716ca 0x17d42ad85f70eae 0x14de58d89928817 0x302c31185a90931)) (q (w 0x2c52d82bf0436 0x18e433d8575003e 0x12662c085eb0336 0xb140d6841d0891) (w 0x10763128158858b 0x2b340088317075a 0x18e40cd8499058a 0xd9c43983a90bd6)))) (q (q (q (w 0x15d42f9801f13e6 0x14dc2c085f90cf6 0x2e72224c5f70eae 0x18bc0cd8623016e) (w 0x1aea05bc5810642 0x7c1d686ab083a 0x23e4249419b8cf6 0x2dc0cd801104f2)) (q (w 0x1d842f9801f13a6 0x17e433d85750bee 0x2de2da858103be 0xb9c17f850909d5) (w 0x97405b85ed0c46 0x11242a081fb0b6a 0x14dc2c0840b03be 0x2de2fa85f70eae))) (q (q (w 0x17cc2c7841d0d55 0x2c00780111732 0x264c2c086330696 0x2dc1f883f7003e) (w 0xf1a1a5cbb50bea 0x2e72205c3f70b02 0xf9c00f840b09ca 0xd2c1ff83fb103a)) (q (w 0xfdc266434b816e 0xd3a205c47b0bd6 0x7c0ac441d803e 0xb9c48f840a8893) (w 0x150c23d85eb0c46 0xfec40e801f0696 0xd2e5da80b707fe 0xafc31185a71325)))))) (q (q (q (q (q (w 0x13342f683f107ee 0x2dc1fb834b0bda 0xfec40e841c8697 0xb9c1908bb507fe) (w 0x12cc59f863907aa 0x13921a5c0b70696 0x124e1f3840b803e 0x1eda24cc3f710e5)) (q (w 0x15d41e345098b1e 0x169e59f86388a6f 0x1524224812f1815 0x17e411e85f30ff6) (w 0x170e3fd80888b6f 0x18d42c085ab0559 0x2cfc1ea82bf0c3a 0x2cfc4ae42ad8106))) (q (q (w 0x169c15685c30b6e 0x1172156c5f90932 0xab41a54499803e 0x2b5a05bc5f5016e) (w 0x5845a142ad84ea 0x16de1088a2a8b4f 0xd4a2e1c2ef1709 0x9c45fa45e19042)) (q (w 0x9ce10482728c43 0x16ca319cbb502b1 0x17fc5fe467b87fe 0x146c42e86768d33) (w 0x8445f78253147a 0x1cc65fd871e8a37 0x1db60938ae710f9 0x1bac032815b0e3e)))) (q (q (q (w 0x46439847fb82d6 0x1fec382873180ca 0x1cc40b787048ff7 0x312a398c7fb0d9e) (w 0x20f23fdcb2b0ec6 0x2662403c03701c6 0x494032481b84e2 0x20f625984e29043)) (q (w 0x16d2421ca330225 0x167427348458a7a 0xe722cec61706a6 0x7c271439d8052) (w 0x111622280c6909b 0x13923b2c7651065 0x154c04c485d87da 0x99c2c481590b46))) (q (q (w 0x99e2ec8bf88133 0x169a43ec94315f5 0x4bc00245a784ca 0x22464388b20910b) (w 0x99432e873106a5 0x259421d8a8e9153 0x250424687e307e6 0x22fe1d883a7089a)) (q (w 0x16e445f8c0f02b1 0x169c375850b0b1a 0x2bcc454887109b2 0x2f2c32e80610ee6) (w 0x13663af88850e3e 0x216a442cb430dd5 0x2f2c44288a98306 0x22fe132801f0e62))))) (q (q (q (q (w 0x1db6398876d1109 0x634279849d1121 0x1c7c2d386eb07fa 0x7c13288bf0eda) (w 0x1cc400284d90f4a 0x25ba26cc75f0ee6 0x13643af877304ca 0x169e3988b2089b3)) (q (w 0x1d7c39885f51121 0x261226cc4d90f52 0x15cc42f876d8936 0xb9c2d3875e910b) (w 0x2bcc0ac44d989b2 0x9bc13585048b4f 0x17cc3d8852d06a6 0x2863d787310142))) (q (q (w 0x1ea2135c52d10f9 0x56416982d70142 0x28618387a90b16 0x28ac486820504d5) (w 0x16dc1a783210b2a 0x17ec34c80a084d7 0x7c00287730f5e 0x12b465740a19662)) (q (w 0x15b4354825703ce 0x1416002821111ce 0x241c1aa81c70ead 0x2f3c03a825904ae) (w 0x12cc36783e714b6 0x1e94271893509ce 0x1cc4236849d091a 0x14121aac00509b2)))) (q (q (q (w 0x20e443f8a6f0102 0x29143b483630bd6 0x2a3409984d90b2a 0x176420a4505800a) (w 0x21fc3a388eb06fe 0x14141d387ab181e 0x16543ca87a7151a 0x12cc25a84b70b72)) (q (w 0x21c43b980a105de 0x240c1b48a9c882b 0x12de22683e30f56 0x12da282c58902b1) (w 0x21741f386cf00ea 0x1cc43d2841509ca 0x1dcc177801f09b2 0x56220ac7050142))) (q (q (w 0x17ac43444b78b16 0xc8425f84ed0c72 0x2214367827106a2 0xd545988731082a) (w 0x21c43b982ed0dd6 0x14121aac821003e 0x1cc42db87ab181e 0x2cc405085b906aa)) (q (w 0x28600284d9003e 0x11221aac1cf1161 0x9aa20ac5891662 0x303c2fd87a917fa) (w 0x136439884150c4a 0x1544598801f000a 0x1d1c1e4875684d7 0x24dc52e44158c6a)))))))) (q (q (q (q (q (q (q (w 0x7c3988a5b0be6 0x844129825d1662 0x1eac05081b7000a 0x15b2050c4d904d6) (w 0x2844738211095a 0x9ac3d5800509b2 0x28443885b68143 0x7c598826b0f56)) (q (w 0x286398800509b2 0x9642da83d90a51 0x2fbc29e81c704d7 0x273431b43d98cee) (w 0x1cc45fa44d9865a 0x1c16108894a8d33 0x2b7a34cc6990ee5 0x14ec18a47a5879e))) (q (q (w 0x4c441c47a790be 0x12b400288b90a96 0xf6419682c30c72 0x1405087ad11c2) (w 0x17bc05e82ca9043 0x16041ec832d052e 0x20e42da85b108f6 0x2f645c81cf0a3a)) (q (w 0x4242ec888f0c29 0x64443680a70596 0xcb45dc82970082 0x2041ec88390362) (w 0x96450182050106 0x21c441080bd04a6 0x2843d686091172 0xcb44d94041800a)))) (q (q (q (w 0xa441178367087e 0x16cc422853b0a72 0x30c1fd83150f4e 0x1405087ad0082) (w 0x7c34c825d0c12 0x29e0f18a288083 0x7e42ac856f0795 0x13e41a78a2b0642)) (q (w 0x21c402087a91822 0x7c34c825d1662 0x1eac3d787310c12 0x2843d68705181e) (w 0x6e42d84041800a 0x8142ac856f1652 0x265c37540bd83f2 0xbb42bf862f0373))) (q (q (w 0x301c5158ae50b62 0x1cc405e8adb03b2 0x7c59880050ee6 0x6e205ec0a10f5a) (w 0xb9c176857f0b52 0x2fbc1a985ed1652 0x304427c80bd04ba 0x1dcc39880050f52)) (q (w 0x1eb4598801f0f56 0x1043d885f50142 0x143d78705181e 0x1fea020c0a10f5a) (w 0x15d426c40bd8312 0x140c49c851b0422 0x2843d680050082 0x6e600f83508083))))) (q (q (q (q (w 0x2974606832104ba 0x1cc426c8ae90cee 0x1449c804115e6 0x2843d685030aea) (w 0xc2414089a683c7 0x17b4438891d078e 0x7c57987310cee 0x15d431b863b0886)) (q (w 0x2b7a14bc0a10f5a 0x24e40d885750bea 0x7c39889370a06 0xcb414b42cb84ba) (w 0x303214bc0050cee 0x10457982970596 0x82c49c80a10f5a 0x78e281800503c6))) (q (q (w 0x1b3a105c2ef137d 0x27ec1ea42cb8cfa 0x169a1eac5eb0c72 0xe9c3d543d98082) (w 0x1043af83d90b22 0xf642c887ab1062 0x1043af80a10f5a 0xef4607404183c6)) (q (w 0x78c05087ad0082 0x78e2c881588083 0xf3c15b85750e9d 0x10600f8040856f) (w 0xf3e14c84ab0085 0x20e41ecc0811791 0x19dc5f78adb041e 0x18dc07c8575079e)))) (q (q (q (w 0x15fc4ef40f98c72 0xf2c2f38bef0bca 0x3e42f3867717de 0x2843d680050082) (w 0x2fa207cc0410be6 0x2cc400f80410e62 0x247a07cc0f90642 0xc2416543cb8e62)) (q (w 0x16d2165c731123a 0xd4c367825d0612 0xd9c2a283cf8cfa 0x1ec443882cb0afe) (w 0x1dcc39885e30bca 0x7c02080a10f5a 0x146e07c875f1662 0xd9c2a28731079d))) (q (q (w 0x1d7c31b8639079a 0x243417786390986 0x7c59883cb0b72 0x1dcc05087ad0082) (w 0x10433b851b17fa 0xa5c52b43cb81f2 0xf2c0d88299065a 0x3e607c80050082)) (q (w 0x1d7c3d888710595 0x29dc1568af70bca 0x1dcc07c832f0b02 0x1402080a10f5a) (w 0x562002cb31003e 0xcbc56940418b26 0x1dba050c3c7065a 0x1a4207cc339161a)))))) (q (q (q (q (q (w 0x1de214bc46f08e2 0xf8a156c6571056 0x262414842cb8496 0x17ec2818528878f) (w 0x16b4597888c8797 0x25ea1e7c5f50a52 0x4bc5b4451b803e 0xa41f285598106)) (q (w 0x169e0038083004e 0x244364801f154d 0x1dbc08d844d0e02 0x55412c86a904ba) (w 0x25022d3c0830b4e 0x169e04185a70056 0x74c5cf81b51095 0x1c48c81c511fe))) (q (q (w 0xac1f2880f095a 0x169c04180071232 0x272c4b945a7825e 0x15443345e38106) (w 0x169c4b180830bc6 0x1a46094886e8cef 0x20c33b83e50752 0x178c4a046778b4e)) (q (w 0x178e33b85a70106 0x19dc2f182130d21 0x7c27345a78b4e 0x2ed40ad89508bc7) (w 0xc940ac46778296 0x1e4a34cc6030d23 0x6a414146cf85de 0x56c38842838356)))) (q (q (q (w 0x1dfc40987d88dd7 0x6bc2c088bc8ebf 0x1e9e13c8a3c8ee7 0x2da3d5c47917e1) (w 0x11cc27147fb8ae2 0x131c64987ba9043 0x21b617789c090cf 0x21b41a94871869e)) (q (w 0x21f6069845890db 0x11ec4398a8b12b9 0x1924121489187ee 0x22fe1a2802e917b) (w 0x26c04e804b00bd 0x1da40d4404b807a 0x11341d389d3004a 0x25ac2b24025935e))) (q (q (w 0x22f41868120919f 0xc3613286410672 0xd4245ec8a106a1 0x252c3ea48e58882) (w 0x1f2c49c8c5d0b16 0x5041608c3891d7 0xe42fb81110216 0xecc3ff48f581ca)) (q (w 0x26ba47cc4410c82 0x23d437b88f907ce 0x112c20c836706ea 0x228c27787bb0af6) (w 0x1ebc083841291f3 0x25843008a0c8827 0x302c26384b10ed2 0x180c209877e9207))))) (q (q (q (q (w 0x23e42b689390bea 0x240c31c813d09de 0x1cac4518c0b0ad6 0x10443b486ab0236) (w 0x104a47cc4c70962 0x180c09e877f09de 0x131c45185f50c72 0x41c4038ca48827)) (q (w 0x192432686410c0e 0xdc47d49038f5e 0x17e43bf8b6b0dee 0x4f411784ef1206) (w 0x18e431a83210666 0x10ec47c88a30c82 0x10444b08413084a 0x46c39586ab0962))) (q (q (w 0xf92209c4c70ed2 0xe408748a3925a 0xe641ba88a291f7 0x29843b486ab1272) (w 0x302c47c84c70826 0x302c1d384130c02 0x27642808a448733 0x24a209c365074a)) (q (w 0x1bc01a8a8704ee 0xcd44f584ef081e 0x18e4427813d0286 0xe9c5458a8112ba) (w 0x24e263841306ce 0x50e5a981f1105d 0x228e6218c231905 0x22447cc2650b45)))) (q (q (q (w 0x189c0498c0a9207 0x71412a40938732 0x1dbc5b58c4284ab 0x187430d85f90226) (w 0xec60d86350fb6 0x213c08d8141027a 0x131c04983630c82 0xe6431383350642)) (q (w 0x2dac2fc876e8077 0x5064518c708227 0xee263803b0c75 0x43a19ac6410ffd) (w 0x228e236810701ca 0x228c19a83e717c5 0x13740b3884f0072 0xcd608d8c1b1816))) (q (q (w 0x319a451c1891341 0x189c26388a3066a 0x17c416482c30732 0x502161c09306c6) (w 0xb0c2ec83990c4e 0x310413887fc8283 0x319c4d0818b02ae 0x31c41618c430282)) (q (w 0x131c049864d0c82 0x189c60585750f1e 0x297a01dc03b0732 0x24c01d8363074e) (w 0x2eec01dcc0b098e 0xd843fc88f48283 0xe9c52242c386c6 0x302c427813d0586))))))) (q (q (q (q (w 0x24c0a084c706c6 0x31c2049c3990c4e 0x193432085f70ea6 0x31c20a0cc4302c2) (w 0x50461889590226 0x131c320832102c2 0x24c62183990c4e 0xee01d84c70c72)) (q (w 0xee01d811b1835 0xbdc3bf85f90fb1 0x44e5b985a48127 0x5060d981b1176d) (w 0x2d4c161c9a70a6d 0xcd61aa86aa8593 0x31fc324864d03c1 0x19ca0f0c2650c82))) (q (q (w 0x24aa1ccc4950936 0x23224ac6410b7e 0x1f7c146408d8122 0x14de13a8744851b) (w 0x308437681610e41 0x1d4e45787b48ce7 0x13ea427c4750d7d 0x13ee3b188d90316)) (q (w 0x5621e2c3c51669 0x1ee2451c01f067a 0x8442b348af8b1a 0xe041c1859e91eb) (w 0x52c45f81588707 0x20c0558154917f 0xce4097875a920f 0xba3adc33d005e)))) (q (w 0x24763ad833b0b4e 0x2d9c62f82131139 0x26ca48fc08301de 0x2fac4b0828513ea) (w 0x2bb42ac84bf0962 0x72c30282591232 0x20c0aa817f0012 0x205e09788170bfe))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14362787926),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(12,18278994567687247880379334151190937671),(15,129),(18,129207381917865),(23,10603716638),(29,1089973374942265467),(32,576527829425438767),(33,74962403921718345767469234),(34,14352192925980401221638),(36,6044430440735662447284741625708582),(37,4219246330294658387534535309074577),(38,63225878470685),(40,13960044683),(41,119309226336310),(44,102816149790890),(50,14362820694),(51,133605428469948),(52,132506922918027),(53,64986662607233247536676897),(68,11677450286),(70,66498631664601462463430801),(73,1089933785812090905),(76,316946806159425017480409767953),(80,71334334997108673524129960),(82,534854176828936409132123234440),(83,2271889873848535090615370587144226),(84,116560246309013),(86,98416425255046),(90,316949526463956654768890773536),(91,16712081624),(93,1121529912643690701),(94,132506251927705),(95,55617266144289887205113992),(97,1117025764669923533),(98,123709554942105),(109,86871888822305),(112,968370137823649937),(116,968361341193633816),(120,837755302798901281),(122,963870386419859607),(124,12214329398),(129,936848789326848142),(130,8892380109248801398926),(131,74962330049162661013184601),(137,5030636814202585896988503995711536),(142,102813330579489),(144,576522878737309728),(156,1115162498626862568999740453831568170053533725),(157,819742553893027894),(160,8929066405423203303538),(161,132506923434153),(163,121508719665298),(164,8892344072755133939872),(172,70376932360254),(175,96218408665227),(178,111063963394187),(180,16712089827),(202,74962256289190918019350625),(205,599233709660893524767689228422),(206,9187577554574280925337),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(218,130307833077937),(220,34088887386144),(224,14352026281799475060742),(225,1085468127255675049),(233,819754099772031030),(234,1035927981531660455),(235,576493740806635537),(236,8486322025807343861928),(237,123709554925713),(239,1121528809910419486),(240,56523849661879034245808142),(241,576527829693874223),(242,1058469622054576336),(244,123709554942097),(249,136904298668213),(250,14765400237),(253,8892375597402769924231),(254,123709554942109),(255,123707675877493),(256,247605539200129040543652315146),(257,10994736881380184383498),(259,8892118868581690892434),(261,544969643799273504),(266,616568194240501072015941640328),(267,8634112172070593200299),(268,1053937981860438154),(269,1053944578930204810),(270,121510599155912),(274,136351656902713),(275,1099010266179010769),(279,130304208887976),(283,1089990421130395695),(284,132506252411092),(285,8707655931444491026493),(288,1085491220019675281),(296,788223404620783751),(298,6494042137350382928007),(307,1103448435669532728),(309,72846340961487379557114022),(313,1058442131310518414),(321,8855234388181939994758),(324,1085491220019667089),(326,132505983983792),(328,132506252443864),(329,11289920815357093109778),(331,123314123386405015691821122),(334,824246153117777944),(336,837769598330101906),(337,1089971177462849682),(338,1089973376486105234),(339,132506923532405),(342,69519949787681691047231542),(344,11476811910),(345,2596448045215144054438988616368194),(347,8892172918375295860908),(349,65288783476259049662759048),(353,1085496716839846064),(354,604181238061297189234534334598),(356,132506923270320),(357,936857586023915691),(359,1080992019110248616),(365,12416393279),(366,5866749241205663326232),(367,67074169126954),(369,963870937316581527),(386,74962330121231250302075052),(388,132505379938449),(390,4538407981329189961742),(391,1117025763595649177),(392,752164363649351735),(393,9187577559522083152025),(394,132506722246832),(395,1053941280395296874),(402,131957100691567),(410,73148535270670521959792754),(416,1022377595532795942),(421,136905372663966),(422,73148646198809852367487038),(426,127005338452103),(431,1085491220020134100),(437,8707921663066107158703),(438,1468229558448218118),(449,4722875450107925962823),(452,132506990485703),(455,7416487435122425118868),(460,9150675060877478797465),(462,70125667467947568205463687),(469,74962293205220159091564752),(470,8634112134683976319087),(472,129206374768782),(473,513463689807577113),(474,792729753027223687),(477,1094503917571096746),(478,16175161570),(480,1013431426153185422),(481,1090001416717254861),(482,111611974221965),(483,1085491220020125900),(485,1053969871657287846),(487,571996610170284746407102693518),(488,16442949781),(490,5050916744907091520481442268692512),(492,96768768680071),(493,9187564039927376838837),(503,129208119574663),(505,14228791441),(512,9150670557277851328681),(513,4722911452513444487200),(514,112434824135641616947281972),(517,53332488618016),(521,133056679346381),(522,9003092100539127398614),(523,282280555201983913344918634514),(526,34088887451680),(527,133605428486346),(534,67074236309546),(535,38690090848697359412887599),(536,4722875423716425334801),(544,16241279009),(546,995394484165582994),(548,8188182590),(550,15772287118),(551,75264487762132069338718412),(552,48384350765126),(553,396364601467912214),(554,48384350765078),(555,48384350666774),(556,47834259308566),(557,72846414644858892733243558),(558,8634112124787297337391),(560,123709018071193),(561,14430060686),(564,87971601784967),(573,16174973137),(574,132505581207753),(577,136903762043084),(582,136903761952921),(585,114905475416096),(586,37178933583177474428526617),(588,1053968764829679663),(591,8892389116998885998797),(593,1117015867454570648),(595,123709823385745),(603,576527830096863294),(604,30226576963107594317611036),(605,9150670554527931408584),(606,134155184021661),(613,1116992773615460380),(614,16376201404),(615,1121520016233332893),(618,14832697501),(619,1116995521724072056),(620,129754922918058),(621,968361891486376071),(623,130306356682952),(624,941322697374924888),(625,576514084792107040),(626,576514084792041504),(627,576514084523606048),(628,1121528814205870288),(629,30789547065375),(637,1121520015696437393),(639,15705358563),(640,1859799),(641,16242262243),(642,576527830096896062),(644,1053965465556934752),(646,74961887142613322904313953),(649,1080990366889271354),(653,8188182587),(655,128106460790951),(658,133056142303399),(664,1058472370632261837),(666,15839469781),(667,8892141389879100956840),(668,1049465718582927530),(676,128658296397871),(677,127007150432391),(678,8929237562552424784081),(682,36876517660846277668519979),(684,914326942765015178),(685,13959946379),(696,132506923507916),(697,123709823328401),(700,1085496717980688557),(705,1013430876397731993),(716,63225945612343),(717,136905438937190),(718,316949224232501751111597096992),(723,100067303481398),(731,71031291772843339081515040),(737,544983387358937119),(739,977380085656101010),(743,8892389113149722820777),(745,1053944579131490446),(750,1117015867454570701),(751,1675403390463148084),(752,2596448044913133964965615501705248),(753,53332220182560),(773,13288718475),(775,4722614206689821532177),(784,544997681010049041),(789,1751967882663510074),(793,86870009528430),(802,1094506666551681233),(805,74960116115567355374207008),(807,594281949134916184891351302200),(809,133606368092369),(810,86871888756769),(817,136355885252787),(818,1035945575596540038),(819,2312442300355490579888528234397714),(820,14315123789751604543522),(821,15089887040847405711394),(822,3318025),(823,9530122311),(824,133605831123131),(825,123155906756641),(826,269902968788123804504984715298),(827,576493191654793245),(828,1837536275583549498),(829,132506990280849),(830,544965794635972625),(831,3186987),(832,3186995),(833,7490202348875825733774),(834,80273610948675),(835,851282595832750218),(836,4722911448664348295199),(837,132506923581645),(838,12483674158),(839,14942313105852063088706),(840,8855491124145817600062),(841,3318087),(842,1058449279075877039),(843,9150670554528199868616),(844,8855491098307294347326),(845,10671480878),(846,134155184070835),(847,4722614207239577395225),(848,1035908187906162790),(849,38690090808142421167611936),(850,9150675064176013582536),(851,134156593750204),(852,1058448728514674830),(853,1089951383434608754),(855,123708615549073),(858,1080944184179867760),(859,702641815480746012),(860,1116972981198831736),(861,1053922586415644778),(862,6420115522525302939728),(866,133056746512523),(867,8486322008206566809616),(871,1116994966062047287),(880,1085463728806281351),(885,1116978477548183583),(894,396364600662482975),(895,1117025764669882573),(898,1085496717980688559),(906,391843957598208031),(907,74962034856206089942163545),(919,15101264080),(920,14362001441),(922,1049409090042396728),(924,1103452285570842680),(925,8892375600151817486536),(926,96768768655495),(927,8633913996643820191879),(929,1085497268072218825),(930,98968060395688),(931,1099010266179010764),(933,5839020054),(935,128654538801323),(937,8634112177563386011744),(939,126458200195277),(941,11677458462),(943,74962329859956496182665248),(944,16175079640),(945,123709890822301),(946,67128610183174267416593616189811589151),(947,129206375014545),(948,14765605011),(950,123708548259985),(953,1117025214175510701),(962,123709622509771),(978,1117025764334076089),(979,1085494515534741673),(981,544983388365709337),(996,8855473083357954695207),(1005,1117025764334338260),(1006,576493740806627345),(1007,14832836817),(1008,4722911444265227984913),(1009,13557637262),(1010,1085463728604979342),(1011,131956831797359),(1012,33247747651866065744683025),(1013,576491541783379985),(1014,4058747620858488348719),(1015,9150621011627119288416),(1016,9150621011629736509529),(1017,4722911444814983847961),(1018,4543715360910757142967413239840904),(1019,132505983754416),(1020,119311441690777),(1021,136905372819660),(1022,4722911452512638992409),(1023,4722803380417380745247),(1024,53332220182559),(1025,1053925883138334744),(1026,544992183452057647),(1027,6752269527285920596103),(1028,15772385490),(1029,73148314112429463764107424),(1030,119311240315022),(1031,114362498277535),(1032,9039999100585275785418),(1033,544997681010171936),(1034,1080949679992578107),(1035,557128332491745073601480572991),(1036,127005405601927),(1037,544997684567400465),(1038,123155906691105),(1039,74962330125735402235445422),(1040,4722911471757045719072),(1041,299615645720186729164356059168),(1042,1094477525801844870),(1043,1013406134097330321),(1044,4169459590705384341542),(1045,4722911480553876947000),(1046,16375980203),(1047,132506923630800),(1048,132506923581642),(1049,576493740873744415),(1050,96218677321867),(1051,132506252411040),(1052,963850593868234838),(1053,1013430876867133593),(1054,995365892903338016),(1055,576493741612072992),(1056,1085491219751575712),(1057,4381396661448205582325880185028640),(1058,1085494517749383337),(1059,4722803382616404000799),(1060,83568655515672),(1061,15839494325),(1062,53332488683552),(1063,5608458770086332391440),(1064,1008886590141939808),(1065,837749804301860922),(1066,15101305041),(1067,15101264032),(1068,1080947483117223969),(1069,15100805273),(1070,4722875442960026304529),(1071,15101305032),(1072,8264857497636577525856),(1073,132506722107441),(1074,96218677321870),(1075,8929233059495639736368),(1076,15101231313),(1077,6899915548466227757198),(1078,599232799203086725201732698144),(1079,819735405792378934),(1080,599232799203086725202068299808),(1081,1810632),(1082,9150593984536427307062),(1083,132504641192071),(1084,1117015865104793657),(1085,96768768688287),(1086,391858252256043039),(1087,9187559541275551695048),(1088,1013430876934234265),(1089,1058448728581857446),(1090,15100747921),(1091,15772385427),(1092,73148276782031671162241056),(1093,9150548930945954291766),(1094,1117024664621293736),(1095,1008923974476701785),(1096,16175161553),(1097,7933009772837879267466),(1098,1053965465220816927),(1099,8301989710652933456032),(1100,14765670539),(1101,1080992564033478686),(1102,1040432130981970062),(1103,1035930179346415677),(1104,1089973374874959933),(1105,8188182575),(1106,69520134529876093897367686),(1107,576491541850488863),(1108,15100797081),(1109,16376365165),(1110,134156191015117),(1111,1080987063321100335),(1112,96218677297287),(1113,396364601467789337),(1114,657603620183785518),(1115,842269899086880907),(1116,102816149790859),(1117,4058499894839288782862),(1118,599219199820696807733807415328),(1119,576527829895143455),(1120,132505715417264),(1121,131957100232815),(1122,8966198612391372693708),(1123,8188207151),(1124,1053965465556877359),(1125,1053965469784858720),(1126,544999333096251417),(1127,581900130225998084411711160368),(1128,1080987070167130256),(1129,3800421126440300699673),(1130,1117027414004408500),(1131,127007552815239),(1132,123708816728209),(1133,1053965467771551777),(1134,4722911482202070384665),(1135,1053965468711075873),(1136,136351858475181),(1137,34760712756848120325087279),(1138,8928800655104050430000),(1139,2040035),(1140,131951059410991),(1141,1089997565070295151),(1142,1121531013564825776),(1143,1058442130840871051),(1144,7315628093),(1145,118211057139847),(1146,1062978719843836079),(1147,65289669010057027776749704),(1148,4722875450107926020143),(1149,65289410679054060817121415),(1150,7651246166),(1151,120958024523918),(1152,1085495067169652879),(1153,52592996028686477025738814),(1154,1117025764669620397),(1155,96218006151315),(1156,1117021357562339383),(1157,16711041110),(1158,8053997654),(1159,7651115062),(1160,806178421851078678),(1161,38689795687284131097870353),(1162,114359343890567),(1163,1859767),(1164,8633913992245169733770),(1165,797207506949996576),(1166,12214329374),(1167,1058446529491361943),(1168,797207506949963808),(1169,950326599302791218),(1170,136349642858551),(1171,517972787932512298),(1172,1085463728873529489),(1175,132505379938508),(1176,1053965468308422689),(1177,33249260347934903093248014),(1178,508960090112655377),(1180,16242229475),(1181,87971601760391),(1182,129207784300683),(1183,15772434571),(1184,15772205198),(1185,1103452285570973752),(1186,1058472371437617291),(1187,4722911452513108885536),(1188,52593586392052479543836752),(1189,132506923581610),(1190,1089954132213678194),(1191,111062486999175),(1193,8707854065081835257888),(1194,1058448728581857422),(1195,517946396499173414),(1196,8117121401712661495833),(1197,16174424203),(1198,134156593750236),(1199,127008023068814),(1200,1103514963975757970),(1202,14094516424),(1203,824254950418817166),(1204,4501523521823851372599),(1206,129207717478605),(1207,463901001410535438),(1208,4722911482203815600184),(1209,8486322025257252274310),(1210,7933045819780329840787),(1211,517946396499173398),(1212,123155504037921),(1213,70376932360251),(1214,114362766712991),(1215,114362766647431),(1216,14765433011),(1217,1080963428250878096),(1219,9150670557827942711496),(1220,123709622509772),(1221,851282596235452572),(1222,75263602025642968384438417),(1223,136904298930380),(1224,86871888371745),(1225,136905037021384),(1226,129207784603848),(1228,544997684567400496),(1229,8929215034653381017714),(1230,111063963394207),(1231,132506252378321),(1232,123709823721632),(1233,123155906789409),(1234,1117025764334338265),(1235,132506923376816),(1236,252231819058208790),(1237,544983387359035423),(1238,67623992098848),(1239,15772287174),(1240,4538335941879778246681),(1241,16376406204),(1242,6715263390866586460175),(1243,436897548205604886),(1244,553991138517336086),(1245,1117025214175748296),(1246,576493191654801437),(1247,544969643799281696),(1249,109412682498185),(1250,123709622419609),(1251,132505110650929),(1252,72845455022300008533983257),(1254,134702725243050),(1255,4464621029226963206169),(1256,8892389113697934983342),(1257,1704075),(1258,1035914782559707169),(1259,8929264525868018638935),(1260,15772434637),(1261,114362498146449),(1262,788217356233130129),(1264,126458199629958),(1265,544997684231815238),(1266,896312544523829383),(1267,134156258123976),(1268,1117015863091470423),(1269,13960298631),(1272,16309387477),(1273,1035945575999684808),(1276,130307229155533),(1278,80274080784414),(1279,72846488431799445792153632),(1280,11208482950),(1281,96768768655505),(1282,109413622153383),(1283,4722645739035649351705),(1284,1117015867252736089),(1285,544999334170386520),(1287,544969643799085081),(1288,316945898764115567901080281113),(1289,133606502310101),(1290,4722645736286333435929),(1291,1067432284041068560),(1292,129207784399023),(1293,123709354016928),(1294,842269349062525062),(1295,1085484072120475817),(1297,8744333213820420685904),(1298,96768768688274),(1299,8117121401712728801312),(1303,1049465169229701254),(1304,132506923507913),(1306,8633913976300372017275),(1307,15771746375),(1308,819735406262214710),(1309,132506923532469),(1311,132506990485680),(1312,74054676273597726984421512),(1313,5829828728713110102049),(1314,1089992070465749194),(1315,1085491220020101280),(1317,1085491220020125856),(1318,1085496717913694368),(1319,103366643761299),(1320,16376406077),(1321,4722875420416011395089),(1322,134156593627341),(1323,8633923006042299809964),(1324,129207381745837),(1325,136903963140277),(1326,8929070911221921120426),(1329,132505111339181),(1330,65288746528717261354746001),(1331,797232803033186448),(1332,544997684567400495),(1333,1085496718383653076),(1334,132505581281489),(1335,16376365229),(1336,549505682375450686),(1337,8634085150470546735193),(1338,53199119357155448965939336),(1341,132504708784326),(1342,1089999762885664792),(1343,1035947225669828810),(1344,15772360917),(1345,1103514961828012178),(1346,132505916629165),(1348,80274080784430),(1349,16443597013),(1350,133055672664269),(1351,569517707961641409315949715604),(1352,36876296263881447094837295),(1353,9150670557277784318166),(1354,127007553306825),(1355,544988887132012576),(1356,1116992772810154000),(1357,36574249303446723945619494),(1358,517972787932479526),(1359,788210208669253766),(1360,15089945614031377539106),(1361,968388281309192331),(1362,13288857739),(1363,576493191117905937),(1364,134155519402141),(1365,1089999768120156262),(1366,96217066496030),(1367,8929233021562488823895),(1368,15772434602),(1369,134702188167317),(1370,11031603344631304355874),(1371,6530723896934036406297),(1372,508967234186854414),(1373,824246153117778006),(1374,8486511180284925698087),(1375,788217355763269766),(1376,123709554950301),(1377,4722645739035045396497),(1379,1080987066341130273),(1380,1121528814205796553),(1381,396364601467789343),(1382,1089970077414260850),(1383,4722645736836424794141),(1384,788217906391621767),(1385,810744701695393960),(1388,8929061900173704495227),(1389,846779546095444138),(1390,810742502202261534),(1391,1117025764334076084),(1392,123314123386407213708361757),(1393,6457076578413041164321),(1395,87421443252359),(1396,8929066404873380405418),(1397,65289410570967669760229511),(1398,6862977020473640075402),(1399,1117025214175502509),(1400,129207784300717),(1402,1008909131539595360),(1404,1013397337601654926),(1406,6899906541816527536296),(1408,752189109372567687),(1409,71031291772860937777823879),(1410,1058470170803527855),(1412,1089998111067873369),(1413,74960116142588953004081182),(1416,123709286916241),(1417,96768768532615),(1418,8892141388779454971934),(1419,1085496717980590253),(1420,4722875446807511826479),(1422,8633913992795529773222),(1424,62126165450784),(1425,8892141388778314014750),(1426,508940846511816736),(1427,72543813863211107522830368),(1428,136905036882101),(1429,1085491218744606873),(1430,127004197142558),(1431,128104850071694),(1433,1103511113872875695),(1435,4169432588351288246319),(1436,1013428127618662560),(1437,86869069840414),(1438,134703866249397),(1439,136905641304273),(1440,851282596570955932),(1441,576490992094674969),(1442,14361845782),(1443,1080994218401956011),(1444,72846488431799445792161824),(1445,102265185861767),(1446,133056410042454),(1447,129207717191825),(1448,132505916514461),(1449,132506923434160),(1450,130305752514731),(1451,96768768655519),(1452,74962293209700666021634215),(1454,100617059360927),(1455,11812593803),(1456,70729023446979433211150459),(1457,8892389113697733558444),(1458,132504641331335),(1459,6752296548333794738314),(1461,576493741343498265),(1462,114360954577031),(1463,15772229774),(1464,72544220155513623159111822),(1465,9150675058121249792105),(1466,1098999267841179804),(1467,810744151738220686),(1468,6789226075725204021383),(1469,1116991675178483832),(1470,1058472370631721099),(1471,896269658066968598),(1472,7674638264414590042248),(1473,8892393622247847624847),(1474,391843957598109727),(1475,1013431426757615773),(1476,124806650757288),(1477,842273747646120104),(1478,5050924178592472893719550153392296),(1479,53330072436767),(1480,8929264529717450252377),(1481,128655343706227),(1482,123709823844564),(1483,16242204855),(1485,1117015863494377505),(1488,1008906382692761633),(1489,9150620988537844391975),(1490,33549979142802918573727766),(1491,59848285179029953738506375),(1492,53330273763357),(1493,67074236309554),(1494,123705595469969),(1496,1080992568462663776),(1497,576491541783371793),(1498,1294399),(1499,73146911993221933660700786),(1502,9150670557278186832060),(1504,1035914785915191329),(1505,9150688561780017922200),(1506,15100780697),(1507,132504641413265),(1508,792729753027199111),(1510,69519064343934264601337886),(1512,1089999763288317982),(1513,85771571437601),(1514,75264561486037076122427538),(1515,544992736026746935),(1516,129206576341137),(1517,127007552839815),(1518,8633913992245169700999),(1519,132505379881095),(1520,100617126535303),(1521,15772287111),(1523,1121528813803282649),(1525,132506923573383),(1526,116004383023174),(1528,396364600662482969),(1529,9150404814659709632569),(1530,66524144861216),(1531,123709554950289),(1535,576493740873867296),(1536,126458938441933),(1537,98967926169768),(1538,15772360905),(1539,8597218666330316988586),(1540,8633913994994351669371),(1541,133056611958907),(1543,1089999767046414422),(1545,614090803521065507914061922360),(1546,1117021362931589240),(1547,1053944577990287390),(1548,1053944579600900150),(1549,1089973375009251358),(1550,132506990518448),(1551,132505379881158),(1552,86871619936289),(1553,9150422813660022513722),(1554,1058470169729679498),(1555,131953677680751),(1556,1080992565912625264),(1557,128655142281263),(1558,1053968769125146726),(1560,1089988770051088470),(1561,8670987639219748421766),(1562,7896044216647773003834),(1563,116004383023126),(1565,9150675064174335721653),(1566,116004315774998),(1568,1089973374069727248),(1569,1089973374606598168),(1570,1053944577587634200),(1571,74961702814824861019668632),(1572,100616052662407),(1574,7711315536895384223775),(1575,5866753748655728476206),(1576,8634040080387332194393),(1577,15101198496),(1578,6789226075724599992455),(1579,1053968767246000158),(1580,9150593984536695742522),(1581,123709823844553),(1582,1089999768120082543),(1584,1053968769125048378),(1585,1053968767111782428),(1586,1080990369439408224),(1587,1089994267609227360),(1588,1080966173405634672),(1589,1090003063702249584),(1590,9150666047630171045977),(1591,1116994970424639603),(1592,1117025760978100344),(1593,15772426450),(1594,1053965466362183739),(1595,1053965470590263392),(1596,995365892903272480),(1597,1117024664419237999),(1598,544997680473178137),(1600,8929007820690331992096),(1602,576491541783322641),(1603,120960306487484),(1604,837753100084658209),(1605,8855473063568490938479),(1606,725149912912068656),(1607,133056410042422),(1608,941322697374924832),(1610,1089950282312196145),(1611,1090003058869805073),(1612,941322697374892064),(1613,8929309629489828135026),(1614,8928940290337099792498),(1615,8670811988390866698375),(1616,8928940288138948984946),(1617,123709018079389),(1619,6604722601792438943887),(1620,4243142982560129671199),(1622,1085462078800461854),(1633,554652147967826359132396912671),(1640,136905037275306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2565243 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8c44e860506f9 0x1c02b8055133a 0xb8a1bec083102e 0x24741be82e381de) (w 0x2d9a1bec75b005e 0xbc041891d0256 0x20c34148178eb6 0x1a0c5bf899c8d07)) (q (w 0x205c3c38065186a 0xce406480ef01be 0xdf43ad802f123a 0x205e00389e08d07) (w 0x15940d885ab0509 0x2bb42268559054a 0x72c5bc82591232 0x245c3c9850d0012))) (q (q (w 0x180c40b85ff0bf2 0x20c323833905b6 0x273c2ba878e8c8f 0x17e43c982f70c76) (w 0x72c30189190f16 0x45409f813d153e 0x191c0c986e7022e 0xce43c3808302aa)) (q (w 0xc745bc413f8c0a 0x64c0e588b105b6 0x4ac0938119153e 0x24743418155027e) (w 0xdf43ad802f0106 0x15444e89e0827f 0x2d7c04889d28327 0x25f45ae855885b7)))) (q (q (q (w 0x20c0aa82db0122 0x2d7412c42db85c6 0xbc041813f05b6 0x2ed209fc91d0eb6) (w 0xf8a09fc13f0296 0x314a16dc3e5077e 0x2f0c31c42e387f6 0x1d41f1437d8c0a)) (q (w 0x156623984e6877f 0x23ea323cb210111 0x316a17ec2fd091a 0x1a0e1b384bf131e) (w 0x2623adc4c51519 0x6c36c83e307ce 0x1904547810f0066 0xbdc37b80e30c9a))) (q (q (w 0x2662208b2105ce 0x23fc12d831b0609 0x26404480810396 0x4c409786ab17a2) (w 0x1d1c2f78447087e 0x4cc3e8864d0faa 0x112c2fc87d90eb6 0x266605860306c6)) (q (w 0x4c4355808110ed 0x1444e6444786ce 0x1462f8847b088e 0x20447f86e116ed) (w 0x10e409888990d56 0x111e37f80510bde 0x111c22184c500a1 0x9e456640519816))))) (q (q (q (q (w 0x14430d80b68887 0x111e18d805880a3 0x18e45378acd04f2 0x222247dca5b0c37) (w 0x12cc3e880b708da 0x1eec263870f02e6 0x14460588fb097e 0x302c028861a91f7)) (q (w 0xcb402886388c37 0x1fda028cc0b0c36 0x110e196832f0886 0x83c098894f0d55) (w 0x302c028844315b6 0x251a221c051095a 0x19043bf844304ba 0x23ec22087d90c9a))) (q (q (w 0xb34410890e8887 0x12fc3dd84410886 0x23ec3ec80510966 0x2acc34e40518c82) (w 0xd9c4398237021e 0x38c17281f70a8a 0x1cd2221c2fb006e 0x32643dd461b8c82)) (q (w 0xbdc30d83150b6a 0x2edc3ad844314fa 0x18143b981250e9e 0x14404486410c06) (w 0x186e3048c0b0c9a 0x1dcc0e4874f176d 0x14430486030c36 0x724221461b9816)))) (q (q (q (w 0x1eec37b8bb70186 0x49423984790e9e 0x186c301890f0ee6 0xb3432680510112) (w 0x110e2fc87d91816 0x29f230dc9c50ec1 0x30c25f861b12b2 0x180c286890f0f76)) (q (w 0x17e43ec84410886 0x862221c641059a 0x866099831b120a 0x297234ec1b315d1) (w 0x1a7431c8a57057a 0xd9c460835e857b 0x22411b82908e6b 0x30c39a864d00a2))) (q (q (w 0x86415e48c1897e 0xbbc2398a268433 0x1442218218857b 0xc8420142199816) (w 0x1dfc32686410432 0x8663ec84410886 0x23ee22086411921 0x1bdc52b82b70575)) (q (w 0x6f416b80c90196 0xe6c1778aab159a 0x23ec2da853b0a8a 0x193402880891816) (w 0x1eec3ec84430efe 0x21cc14684b31182 0x86610c87f7120a 0x86415bc12f0e55)))))) (q (q (q (q (q (w 0x23ec2da42199816 0x21cc25f85410f76 0x2cfc2da42bb8966 0x86415d86390a86) (w 0xaec52d863b1936 0xf521cdcc0b0432 0xf241fb8367046e 0x2b342a185b50b62)) (q (w 0xaec52d839b065e 0x302c32084410432 0x86632680510112 0x1104320869f0efd) (w 0x1f6215dc21904ba 0x190415d85f90fe6 0xaee10c825d0882 0x2dc24684910eb5))) (q (q (w 0xf5615d86f70737 0x11043268641128d 0x1f643bf821904ba 0x11cc44443d587aa) (w 0x1eea221c7bb0882 0x12cc25f888908e6 0x42411b80c68d3f 0x2407181910222)) (q (w 0x143413f81ef03da 0x1d3c3dd8bb70282 0x1a7c37f81f50c36 0x17e448781250fb2) (w 0x1bdc1ea82cd0c06 0x302c320814b0576 0x110432680890fa2 0x302c15b80510432)))) (q (q (q (w 0x50609986aa80a3 0x7be32482651175 0x1443ea85f50ebd 0x7bc0de8aab0882) (w 0x7be02882cd0faa 0x1b641b983f307c5 0xd8c0f7806100c6 0x1444e787d483df)) (q (w 0x2d1c317831e83eb 0xd843a387db1506 0x1a742c3421986c6 0xbc40fa4237968e) (w 0x2b7c520863683eb 0x2e9c0c842bb8f4a 0x51c566810b038a 0x39415d832d065e))) (q (q (w 0x7d437b80390ff2 0x86425f84c70f76 0x52c004890b121a 0x19340f78089046e) (w 0xdd4605805106c2 0x51e47e82cd000a 0x2041b984ad07c9 0x7d632681ef0112)) (q (w 0xcbc18d88651599 0x2ca40fa863b0102 0x19340f78089046e 0x302c0288361059a) (w 0x12cc25f844283df 0x51c0f787d90432 0x1443e88c0b059a 0xf9c08941478012))))) (q (q (q (q (w 0x9641f1860304ba 0x192432081cb0102 0x110434f87d08227 0x1dfc2fc87d9181e) (w 0x154c53441ef828e 0x6dc0e888291556 0x1f543e886490c9a 0x198c3a341d180a2)) (q (w 0xbdc37b80e305ca 0x1f641b1836105ce 0x74402887d51642 0x44c04441d18fb2) (w 0x17e40f7837303a2 0x110402887d50c9a 0x1dfc30281470efe 0x44e60582b7028e))) (q (q (w 0x8dc3ec82ef12a5 0x144326864110fe 0x1dfc08988730882 0x94456641479816) (w 0x51a0e8c32f0636 0x51e0898873151a 0x1443ea887f0ebd 0x22408988730882)) (q (w 0xe841ef41ef8c9a 0x18c36c83f306f2 0x7820fac36500c2 0x1f54605875f17aa) (w 0x11040f781f500a2 0x51c08988730012 0x4bc5e8864d0112 0x2dcc4a141ef9816)))) (q (q (q (w 0x1f6417786010c72 0x1f54320832d14b6 0x1dfc089887300a2 0x23920facc0b028e) (w 0x18e419081d1192a 0x1f542f8864d0c82 0x7bc089887300a2 0x17dc0fa8c0b06ca)) (q (w 0xde416d41d1828e 0x2f2405041f58102 0xbbc1f1835304ba 0x8dc3ec808106f2) (w 0x51c0f781d110fe 0x302c32686410efe 0x44c439844100a2 0x181404c8c0e8143))) (q (q (w 0x21cc3028a8c8133 0xd9a0a3c0a10226 0x21cc05081470132 0x1aaa028c0510226) (w 0x4cc60540998262 0x1460288c0b0132 0x2b3204cc1310281 0x10c436c40a1865e)) (q (w 0x18ec1e186828227 0x5064d985eb097e 0x51e1b185eb0999 0x18e43db84b31041) (w 0x14431286411366 0x38c5078a7c83a3 0x17e43e983210c9a 0xb920f7c0510c4a))))))) (q (q (q (q (q (q (w 0x6a40e481ef0632 0x189419783170262 0x7be605832d00a2 0x56c10cc12f17a1) (w 0x14431283310e16 0x4cc0f742519816 0x29f20f7cc0b04a2 0x7bc17382fb140e)) (q (w 0xc5c190864d0c82 0xcc4385832d065e 0x7be02886251816 0x13b405b8a8d089d) (w 0xbb45034251897e 0x1c2c190864d0c82 0x7bc3bd8c0b0662 0x1eda15bc0510c4a))) (q (q (w 0x26fc0ab8173061e 0xc8432687d305de 0x1dec60583310e16 0x189415b86f303de) (w 0x17c5c0431980a2 0x2a3413b803d0266 0x24d425983e70daa 0x19043e784e309ce)) (q (w 0x5cc196832f062e 0x1bcc2fb83310e16 0x302c0288625056e 0xadc379839b0632) (w 0xf618c80510c4a 0xadc379839b0631 0x1f3a02fc0510c4a 0xf4044805f0242)))) (q (q (q (w 0xc84326864102e6 0x189460583310e16 0x19040eb403d80a2 0x12742fb825080bf) (w 0x1bcc18c803d0f6e 0xf60288625056e 0x100a0ebc9470fa5 0xc6632682518c82)) (q (w 0x20cc138839b0f9d 0x190436a83190fa6 0x1bcc0f7877b0642 0xc660288625056e) (w 0xa5a1eac5430b69 0xf543e78aa107d2 0x1e743a487bf07ce 0x2dc55087ce852f))) (q (q (w 0xba414b84e515c2 0x303c2388833069e 0x1efc32686410bee 0xc5c190879d0e92) (w 0xcc4385832d065e 0x11b40f7877b1816 0x14431287b7007a 0xa5c20187d2852f)) (q (w 0x1dec190864d0c82 0xcbc18b827703de 0x302c19680510c4a 0x189415b86f3110a) (w 0x302c10c831900a2 0x1edc44286d48433 0xa5e385817302de 0x4bc36a87dd17a1))))) (q (q (q (q (w 0x2241908641110a 0xadc37982970432 0x1443128c0b0662 0xc8412843198c9a) (w 0xa5c32681ef0ef6 0x302c19882b70de6 0x1f4a128c0510c4a 0x14431282510bee)) (q (w 0x110e09880c687ab 0x130c2f5831310fd 0x642189c36306ca 0xc044c6810d025e) (w 0x2f443478764889f 0x19041b3812f075e 0xc843ce87490f7e 0x11c432680890ef6))) (q (q (w 0xc4c3db8c0f08de 0xc6412887d307aa 0xf423682970432 0xc5c0f782b70de6) (w 0x1894198832d065e 0x66a10ccc0b00a2 0x6441d483f3073a 0x18c40978a450262)) (q (w 0x151c01f8623014a 0xc4c221844f0432 0x1f4c18085f507aa 0x11b40f7831904a2) (w 0xc5c15b86f3007a 0x302c198832d065e 0x237201ec0510c4a 0x314417b8a110b7a)))) (q (q (q (w 0x1924326864114fa 0x4bc5e880510c4a 0x315201fcc0f1816 0x17e43e9803f05f2) (w 0x6cc52b81cb0c0a 0xf409981310d76 0x66e02886251816 0x38c0e482fb05c9)) (q (w 0x131417e887283df 0x20b431d8adf07a2 0x38c0f78317045e 0x4c435d8125063e) (w 0xfc3e941ef8266 0x7bc2fc82198c0a 0x144312803d0336 0x4dc1a7419b9816))) (q (q (w 0x17e43e940ff81fe 0x1443128218826f 0x193432080fe83df 0x7be2fc81ee81ff) (w 0x1f3c56d8a690111 0x302c3268905046a 0x14431287d3007a 0xda453d42198ade)) (q (w 0x18e42888873095a 0x19242ec85bb0c1a 0x442117c03d00a2 0x9fc0c888070b8e) (w 0x8bc308852b03ee 0x86418b8305006e 0x190430182e11556 0x49418e80e30536)))))) (q (q (q (q (q (w 0xb9c2fc8adf0fa6 0xa54028862503de 0x7de01e8c0b0336 0x1f4c30a85d903a1) (w 0xf402886250c82 0x52c60781f70bf2 0x1f3c40d8aaa83a3 0x1f4c36a87610c06)) (q (w 0x504442856f11aa 0x74425f863b1366 0xa5401e80510c4a 0x7460f78c0b0336) (w 0x1f3c5558adb0d79 0xf9c0da87610c06 0x50444284ed0fa6 0x14431284bf0c76))) (q (q (w 0x302c18e81ef007a 0x7be0e8846d0336 0x7bc3db8473026d 0x303c028862503a2) (w 0x302c0978bd10c0a 0x4dc09986ba826f 0x1894605819b0536 0x494385413780a2)) (q (w 0x4dc0978bd102b6 0x4de02886251816 0x314c21f854d1015 0x289c3e9419b89de) (w 0x11b42458489044a 0x494385815b026e 0x4bc5e880510c4a 0xde423541d19816)))) (q (q (q (w 0x10641af823683df 0xff40c780e503de 0x4dc0e889f909da 0x4cc35d8125025e) (w 0x66c605863b0262 0x144312803d0c72 0x1d8413887ce83a3 0x22144e283530daa)) (q (w 0xf0c3e9803f05de 0x193432081d10282 0x1c2c0ad81370ef6 0x2f440288625024a) (w 0xf4605863b025e 0x50611b8c0a807f 0x29cc17680ff1361 0x1f4c0a0839b14fa))) (q (q (w 0x303c1e182bd01a6 0x1c2c0ad81370ef6 0x18ec0978bd1024a 0xfc3db803d1816) (w 0x2da07fc0510c4a 0x29b423541418906 0x1bcc29580e50b6a 0x1dec32088cd0c26)) (q (w 0xde40288625026e 0x56c32686411242 0x4bc5e881250e16 0x1edc01e86390bb2) (w 0x4c409986bb007e 0x1dec17780ff1816 0xfe0288625026e 0xbbc01f846d144d))))) (q (q (q (q (w 0x4dc3bd81410fa6 0x1894092870b02b6 0x302c0978bd100a2 0x18ec09b823701fe) (w 0x295a01fcc0b007a 0x3fc01f858503ea 0xf431d86391506 0x4c409986bb026e)) (q (w 0xfe60580510c4a 0x302c09b8595046d 0x21da07fc03f098a 0x3fc3e7813780de) (w 0x302c09881330d76 0xfc028862510e6 0x1f3c138891281ff 0x3fc36a8373183e))) (q (q (w 0x1aec32486410ade 0x21cc60581310266 0x12fc3db84ad0986 0x3fe0288625007e) (w 0xe415d8215021d 0x11b431b846b14e6 0x50401083e28283 0xf407f863707a2)) (q (w 0x12ac271884707ce 0x4c409986bb10e6 0x2f44092870b02b6 0x1edc2598c0b025e) (w 0x144312803f097e 0xfc43983730c82 0x302c09881330d76 0x316201ec0510c4a)))) (q (q (q (w 0x1824032847318ea 0x14606689b8807f 0x22540b386290f0d 0x1b2c31486d4819b) (w 0x5062ff803c81ff 0x179420d84810085 0xbbc30a41d1807a 0xf244f385d903df)) (q (w 0x190460a81d106ce 0x11b44d081411832 0x263a0e8c4bf09de 0x12fc27781d10176) (w 0x17cc01e40bb807a 0x106c2fe804283a3 0x3fa0fbc03d0bca 0xf243a3830902f2))) (q (q (w 0x8661e4892e842b 0x23840bb80a51889 0x305a052c1570236 0x8642c380a5019a) (w 0xe441ca82150bce 0x31dc01e83c906ce 0x1423981ee814b 0x306401e86410bfa)) (q (w 0x29431a85d918ee 0x4b451a40a5982a 0x7dc05241ef95ce 0x55c05d814103a2) (w 0x1c0c314870a814b 0x311409481ee842b 0x305c0b880ff02da 0x131c052415d82ba)))))))) (q (q (q (q (q (q (q (w 0x2ec63b815d042a 0x46c60b40a582ae 0x57410a84dd019a 0x3346298c76819b) (w 0x268a052c157014a 0x15cc32a40cd825e 0x33425f812f01b6 0x127a052c0a5024a)) (q (w 0xd9446240cd86ca 0x5b626286fe82bb 0x2172090c65f0241 0x196428641718cba) (w 0x8661e683c283df 0x90a117c33d1051 0xfec1d54237868e 0x9462c989328487))) (q (q (w 0xb5a035c15700d5 0x197c529427f868a 0xade1a387e8852f 0xe62053c507014d) (w 0x13c0c942bb893a 0x17e0b1805e8327 0xb12170c657085d 0x198405a42c5858e)) (q (w 0xbee32d859c816b 0x56215ec1670579 0xcfc0dc42fd8cb6 0x7be30481ee8373) (w 0x20aa117c58d045d 0xd0c12843058cae 0xa5e0b1829684a3 0x120c9c0070325)))) (q (q (q (w 0x143c1b643138bfa 0xade13182b68633 0xcfe20887390085 0xd1632686411241) (w 0x12c1a3c67d01fd 0x6bc60a8c530bba 0x12e3268ad10112 0x12c05d83910941)) (q (w 0x50460c80a50216 0x952025c1f701ba 0x19f4044425580fa 0x12c0c080ff04aa) (w 0x86c1a2811b018e 0x1c052864d035e 0x305417781f70012 0xd1a025c1411832))) (q (q (w 0x31a12acc150302 0x2412a81090236 0x20ac614410981ba 0xb40e78c2d15de) (w 0xfc08784a1071e 0x1f408d8af9018e 0x374004844b0c82 0x4240444255982a)) (q (w 0x12c1818c0904aa 0x7dc22580a50c9a 0x4bc60c8c1505de 0x31401f404b8282) (w 0x81c614410988da 0x19f41a9808904e2 0xcc01b80ff1812 0x1934320804b003a))))) (q (q (q (q (w 0x30641778009014a 0x760978c150282 0x2244ee82851449 0xd9c52a8c291642) (w 0x24052864d10e6 0x50460c82ef01ba 0x86c01e85e70362 0x161a01bc0070366)) (q (w 0x12e1b081b316ca 0x12cc25f84e318ed 0xf42f386410c6a 0x42400e80370096) (w 0x112c0528c1503ee 0x7601e85f3025e 0xde176864111b9 0xdc2ec8c370085))) (q (q (w 0x33c0e88c150e2e 0x112c01e801d188a 0x760a0812f1832 0x214c01bc0450cd1) (w 0xdc35d40458e6e 0xde02286290e92 0x9b41308c4f01fd 0x48c10a40458c9a)) (q (w 0x12e191832910a6 0x4263df86290f11 0x1e0a0fbc4731371 0xda103c79d0c52) (w 0xd3c1a98223008a 0x81c084864d0c82 0xdc025834e806f 0x33c06880d5188a)))) (q (q (q (w 0x104421181f70192 0xbbc01e864d0c82 0xdc1338042806f 0x112c052803d08e6) (w 0x306460a82ef003a 0x2d8201bc141025e 0x10c44c85e70252 0x1182022c4bf007a)) (q (w 0x22ca025c1830176 0x10440258c450e2e 0x112c01b8c77008a 0x7409781411832) (w 0x314a00ec03d0be6 0x11e402840378176 0xd7c14b8c28808b 0x63407f845508da))) (q (q (w 0x12fc01b8045188a 0x104420d81f718ee 0x7460b80d3007a 0xde0a08c1905de) (w 0x11b401f84bf1729 0x112c01b80430bca 0x176430a803d0c12 0x182417780370086)) (q (w 0x3064225803d0c82 0x17cc60a40378282 0x2e2201bc03d006e 0x287a01fc32f065a) (w 0x106c225841514aa 0xcbc1968b7b007a 0xa41f240458c72 0xb9c01a810f0042)))))) (q (q (q (q (q (w 0x2dac13f86b90df2 0x17c36d8133095e 0x31c0228089037a 0xc84197832d16f6) (w 0x4943e684ab0c72 0xdc32686410bf6 0x1e0400e872d01a6 0x74420d84230282)) (q (w 0xf42e6803d08da 0x1cb45658780806b 0xd4208801d0282 0xf7201ac03d0be6) (w 0x12b41b987bd189a 0x1162598873097e 0x1ffc13888431411 0x1ef43eb81910db6))) (q (q (w 0x11ec1f98391072a 0x12e39683e710d2 0x1b6c5d182631175 0x184040806f0112) (w 0xd9c1b9804b07c6 0x1cb402284b10742 0x4cc09883d10d72 0x10c2f285fb024a)) (q (w 0x193432080350be6 0x2940a0803d0c92 0xd601b801d0896 0x29a022c2ef0e31) (w 0x20843ba404b84be 0x104443e40518c82 0xa4432284ec80bf 0xc640518458814f)))) (q (q (q (w 0x1a0420282930147 0x19ac33486930d66 0xaac19581dd034e 0x1c1c00a834f06a6) (w 0x49438a827f10a2 0x21d443c80d30266 0x190405387b30e82 0x2942dc81410c9a)) (q (w 0x11b430483070896 0x4c401a847708e6 0x2c9200ac03d006e 0xaf401a40bb84e2) (w 0x190419f8aca819f 0x346304844b007a 0x21ba06ac015006a 0xfb44e986c917b6))) (q (q (w 0xaca07fc80107ce 0x139c1db84b507d6 0x19043bc852d1042 0x132c052803d0b72) (w 0x1dc43048037024a 0xd417781410efa 0x4c400a877d01fe 0x50401a82ef006e)) (q (w 0x2241958ac281ff 0x2b8454c80810cd6 0x4261bf813710ee 0xf42f2841b0085) (w 0x63601a86090896 0x74631a83c913d5 0x5432080ff0c29 0xaf443781d10bb2))))) (q (q (q (q (w 0xdc0988133006a 0x21bc5ef83a10282 0x5041d08133057a 0xdc098818d006a) (w 0xabc17a810883a3 0x2244108ac3144e 0x4dc43b86c90102 0x190423d89d310de)) (q (w 0x1ccc3b886090c9a 0x3fc32741098eee 0x50432087010212 0x4c400a8035014a) (w 0x7441b38037024a 0x352067c0cf031a 0x21ba06ac03505de 0x27141d0813313d6))) (q (q (w 0x29c4348a27044a 0x4c406780d50eea 0x2940a0803d002a 0x63401a8609006e) (w 0x2940a08050802b 0x5425f84b3006a 0x14417780d080a3 0x405140cf806a)) (q (w 0x1acc34084050526 0x69c33586690d26 0xd4c0ee82ab0656 0x34c5c28715069e) (w 0x1ecc3a0870705de 0x1904067847308ee 0x29401e85b90c9a 0x131c25f8037060e)))) (q (q (q (w 0x601a8051002a 0x12e43588acf0bbd 0xedc21983870d1e 0x208427386170c2a) (w 0xf42dc864d0c82 0x114391871d014a 0x11cc0a0801d0002 0x27f44064015806a)) (q (w 0x27141b3818f0716 0x4c462985fb1802 0x1c8425f80a710d2 0x6340008125002a) (w 0xdc00e844b007a 0xf40a083130003 0x1f8c26f83e0802b 0xd66448786803b))) (q (q (w 0x1dba01bc0450e59 0xbbc3eb40458d9e 0x9c436140518efa 0xdc59240a38e52) (w 0x2963948265176a 0x14da067c5e70979 0x329c12d40d184f2 0x3fe2c8897a81ab)) (q (w 0x255443d8b550b61 0x9241e741098106 0x148c2b3418d8ac6 0x4242d5818d04b6) (w 0x20c4078105133a 0x1de406987248213 0x1dbc313877e831b 0x7761d3803c83a3))))))) (q (q (q (q (q (q (w 0x2a0453f87df1489 0x7742fb85f5007a 0x88e091803a83ef 0x104a124c6870ad5) (w 0x1c0a12ac03d098a 0x88c220862702e6 0xe4c1c689ae84bf 0x26c46214261807a)) (q (w 0x12cc130862305fe 0x7dc2f68639099a 0x97e12f85f71862 0xf405b83a7059d) (w 0x188c2fa81b103ee 0x7dc2f6825f057e 0x7cc1ed8b8c84bf 0x17d412f8c67097e))) (q (q (w 0x7ce0fb81b10bda 0xf9c1c98a231325 0x192432084bf09da 0x14ac635825503ee) (w 0x25145018c2484bf 0x239c2fb8025081e 0x2b642fa81eb03e2 0xf443989930afa)) (q (w 0x9612f81f304aa 0x15f430c882d0acd 0x14fc2a3893915b2 0x960f9803d004a) (w 0x83410481691849 0x334401e81f315b2 0x7cc01e8ad90afa 0x110431380f082d3)))) (q (q (q (w 0x187431c41eb8446 0x5a411181af1682 0x17dc4d88c30841b 0x83425984bf18ce) (w 0x5a41808c4303d6 0x18b40ee856482d3 0x77452241eb807a 0x239c2fb85eb03d6)) (q (w 0x7dc01281690c46 0x262c63c863a804b 0xf9c1848c6717a6 0x15045648a3f14d6) (w 0x942ba899306c6 0xf412a822303e6 0x1f7c39d40258c82 0x5bc3684169887a))) (q (q (w 0x920eecbd30e0e 0xe1409c40258be6 0x133c20484fa8273 0x7ce01e815883d7) (w 0x2fdc2b9876d0439 0xff459c41f78d5e 0x164c451420d91b2 0x986300800484bf)) (q (w 0x1e32133c5490111 0x1dea149c78f0b12 0xb0408541d783ae 0xbc438a42ab8222) (w 0x1bd42db8646855f 0x11e44e442bd803e 0x15d450985ce857f 0xb3e0b186c88583))))) (q (q (q (q (w 0xbfe394815b0e19 0xf400f812f0c65 0x180c192430194b2 0x296431d85810602) (w 0xc062ff84bf065e 0x138a00cc0190a21 0x20fc1a784e50272 0x1ef209cc3270672)) (q (w 0x5cc37c86db110a 0x312189c16b02de 0xa6400a4319938a 0x134c0334323807a) (w 0x1b740b986ec80cf 0xd160b58706867f 0xd1e5408c0506cd 0x2221b6c5010ad9))) (q (q (w 0x15841288b830496 0x1fb2128c06103f2 0x35c15843858b26 0xac64ee892915a2) (w 0xe1e5a981430501 0x23a21c7c47308a9 0x1ca21c8c3fd07f6 0x1c621ccc6d702c6)) (q (w 0x2f435f42cf859e 0x15621cdc16102c6 0x2d6412c439d803e 0x55c62486728757) (w 0xf3609f84488787 0x327a1eac4b31475 0x163c37843db8102 0x19541a944058de6)))) (q (q (q (w 0x97400f82e7024a 0x1ff43e6441384b2 0x1ff437944158de2 0x207420a89270fa6) (w 0x2db41f283fb073e 0xa1417280e30052 0x7c09f81b1052a 0x974458820503f2)) (q (w 0xf6c301808104b2 0x1a42142c1cb0bf2 0x4fc1428b7704f2 0x9644588205003e) (w 0xf6c301803d0102 0x104c1a681cb0bfe 0x72c097801f027e 0xf6c301803d0102))) (q (q (w 0x180c22e42858bfe 0x2242ff801f007a 0x285a1a6c13f050a 0xadc2b7801f1292) (w 0x24e42b2856d03f2 0xf9c09f85510112 0x1f9a15bc3a713d6 0xe9c4f582b71122)) (q (w 0x22444678728856f 0x1b0c39282630b26 0xf9c3018939056e 0x2241a683a713d6) (w 0x17fc00f813f050a 0x2a2c31c4285825e 0x15b400e831b10e6 0x180c5b789390aca)))))) (q (q (q (q (q (w 0xade03785ff074e 0x7c2ff803d0d31 0xadc1ff834d827e 0x104e01e83cc87b7) (w 0x1f9413344158bfe 0xd341f1802b082a 0xadc301806f027e 0x1142133c28507b6)) (q (w 0x312440e428588e6 0x15643da42b782ae 0x1eea1a6c7a90f9a 0x1f9c45143db9002) (w 0xb844ea87ee882b 0x2e6c00f82651632 0x1ca40b387b885c3 0x2452170c2e10847))) (q (q (w 0x104378442f8042 0x8ea020c06508ea 0x8ee1a9834f04ba 0x23205fc2f9017d) (w 0xfcc060810b087a 0x29d402d8231012a 0xa962ff82a485f3 0xb406083730941)) (q (w 0x2c0e4880714ca 0x31244d180bf05f2 0xadc03780330c0a 0x2fe07185f902ae) (w 0x1cfa0e4c2a505c9 0x22444f542a5800e 0x2cda15bc141074e 0x2fc1e142e584ca)))) (q (q (q (w 0x215c1908c8c817f 0x10e454082710c72 0xff443488091882 0x178a17cc13f097e) (w 0x319c05f85f9020e 0x17fc63582f90c0a 0x50415b801f07ce 0xade133814117c6)) (q (w 0xbe62b681310349 0x4cc17c81310341 0xadc2ff803d074e 0x41c27089ae85f3) (w 0x319c0f7860106e2 0x1da425984bf10e6 0xf463883a70342 0xbe401282b7003e))) (q (q (w 0x2ac435d41078bfe 0xade0d288530c52 0xf41d38b970ad9 0x31aa083c1070bfe) (w 0x224444e856f1206 0x15402786c507ce 0xf449f893913a6 0xbe4324801f027e)) (q (w 0x2292083c5ff020e 0x1bf217cc00700f6 0x6c44c143c386d2 0xcf42f08a968867) (w 0x14b45eb443984ca 0x10fe0fc82de887b 0x25ea221c5f90d71 0x62c106444f8b12))))) (q (q (q (q (w 0x117609586aa841b 0x1122237c1270d55 0x1dc3554471807a 0x4fc0ac448380fa) (w 0x12ae2c9859a893f 0x11760938ae708b9 0xf40f1c1e30fa1 0x24fc61244b5827e)) (q (w 0x4a409686aa8973 0x1f62261c469097b 0x1f62265c8fd08e6 0x5dc64044cd9722) (w 0x20f43b444cf85ee 0xf41d38be30d56 0xe9c5f1899a89a7 0x134c27184b303c6))) (q (q (w 0x1dac09f83ff12b6 0x1f5423f8177003e 0x12d20f1c6f7099e 0x1f2a267c76b003e) (w 0x17d4486877f11a6 0x1f643b5813f0bf2 0xeca0f1c6f703c6 0xece26e86f7155e)) (q (w 0x1f82269c5f90efd 0x5dc30744df82ee 0x1f64269876b003e 0x1dac00f86d909be) (w 0x24a0f1c6f703c6 0x7c3f5809385da 0x1bdc36c81750ed6 0x7c09f835289a7)))) (q (q (q (w 0x20da270c44109bf 0x9745a941498292 0x1eec20684e109f7 0x1f520f1c4d303c6) (w 0x11043b581e31642 0x1dac25a86f70126 0x299c2b44093803e 0x5a42bb81f10a32)) (q (w 0x2714146821d112e 0xfec2798b2b1436 0xbbc5d94169910a 0x60c39586030efe) (w 0x17d43ec801f02d2 0x16443e885930f96 0x16343ea88850db2 0xa020b4c0930ed6))) (q (q (w 0x16cc1e9853d0466 0x27142bb80cd0746 0xfec44281690522 0x164c3e887d50f96) (w 0x24c3b585910b1a 0x5a615d803c819b 0x3341e680930522 0xc6018808683c7)) (q (w 0x18d2043c4bf03c5 0x23e42b788691516 0x1f5425f84ed07ce 0xf400f876b010e) (w 0x24c06683cd02d2 0x110424987ba810f 0x262066c4b3010e 0x133417d416997c6))))))))) (q (q (q (q (q (q (q (q (w 0x12e43ec893905de 0x11043dd813f004a 0x41c3bf803d010e 0x2a3c1738b8e83c7) (w 0x20241bd83790876 0xd1c1b380cd0132 0x2dbc1d8894107c2 0x99404980870f76)) (q (w 0x78c01e83a70ed6 0x3340378098819b 0x4fc2c6815903c6 0x323a066c01f0ed6) (w 0xffc27d41e381a6 0x1f543b585910fa2 0x12ac3b541f1819a 0x43c047810c843b))) (q (q (w 0x2d2456682e70172 0x50c549857504fa 0x1f64220813f16a6 0xffc5ed86ab0c02) (w 0x23e049808700d2 0x23c06c86890efd 0x1aac0f8821d0fb2 0x1f2c03483ff17b6)) (q (w 0x1dac2c885930fa2 0x1f540498441003e 0x182404740b9819a 0x1a45f186ab0156) (w 0xf3401e80cd0faa 0x24e4418408f8172 0xf3401e83a7011e 0xffc06687d50172)))) (q (q (q (w 0x5a2047c0cd0faa 0xf406687d507fe 0xf3404787d9004a 0x1804522408f8172) (w 0x233c49c81710966 0x1f54468858d074e 0x1eec00f83e71122 0x1b6413180870882)) (q (w 0x21e267876b011e 0x11345f189d30109 0x133c047814b010e 0xe1c5318904810f) (w 0x7c09f8350811f 0x12f2066c4410173 0x21c395809315ce 0x1cac261809281b3))) (q (q (w 0x4bc450410d810e 0x5ec06680870e56 0x36436c8263021a 0x21c39580930ed6) (w 0x24e11188a0810f 0xfb400f88f10b45 0x7c22084e504e2 0xcd447540d987da)) (q (w 0x3640958211024e 0x60c0bd87bb1142 0x4363ea86d9010e 0x24f447785251549) (w 0x2b4448386ab02d3 0x2282086c087021a 0x2774650845d022e 0x2282086c087021a))))) (q (q (q (q (w 0x1dfa0b8c1170256 0x1aac5b38b13156e 0x7c0aa80ab02e2 0x1104043813f00e2) (w 0x8765a1877e83e3 0x1f54138865f01d6 0x28543bf42818db2 0xa0435580e7051b)) (q (w 0x1f54138865f027e 0x45424142818db2 0x21c450828102aa 0x2c0c35542818882) (w 0xa0404381270906 0x5a408686f703e2 0x223c05a4169810e 0x7343ec82250c02))) (q (q (w 0x1b6406c88eb0bea 0x5fc01d817d0f76 0x11043ea813f1142 0x96c0b88169021a) (w 0x72c14640d9810e 0x97406c81270d56 0x21c09f825704b6 0x5c408686f70882)) (q (w 0x2d206cc7d50cbe 0x17d43ec82f708fe 0x1eec1e6858b0f96 0x4fc450817f0076) (w 0x53c06c403b8882 0x1f54043803b0422 0x5c40b4810d0dee 0xf942b183ce8077)))) (q (q (q (w 0xdec0e7835511ae 0x139a06cc0811032 0x1f6432184411722 0x1f542c587cb0bea) (w 0x109c23982b2821b 0xdc41bb83670f5e 0x1b6403a876707c6 0xfb41f583e90b2e)) (q (w 0x190c3d0810d07ce 0x162c3e585f50fb2 0x702086c0870faa 0x40416b86ad002e) (w 0x14cc15a842b0bbe 0x2b2c22b86170c2a 0x8f409f847905e2 0x1dfc0698441010e))) (q (q (w 0x26445040178e56 0x5c37b885b0312 0x4343dd860311fa 0x1f2c2fa87d901b2) (w 0x1f5404386430b16 0x188436c40178076 0xf0c1f14101910a 0xf9c1f686d900ea)) (q (w 0x4043dd8b9107b6 0x21c2fa87d90882 0x53e17782968203 0x1cac3ea8101191d) (w 0x127a01dcb4d0076 0x16dc04941018cae 0xec37b810105ee 0x4fc2fa87d90cae)))))) (q (q (q (q (q (w 0x5c22087d5010e 0x19a429785a08077 0x1c3c2b783290656 0x49447a862b04ba) (w 0x1d4404983070d2a 0x21c19085510f86 0x1f2c00b87d50c82 0x19d2080c03b1272)) (q (w 0x5c1e641698772 0x45c64e41018202 0x5c6043817b15a2 0x14f40e3827904d5) (w 0x7062c4844882f7 0x1f540bd82751599 0x21c28187d10b12 0x28619680a0839b))) (q (q (w 0x31720f8c4ad0c75 0x2d4c2da845b0a3a 0x4fc48d426b810e 0x11b405b84ca8503) (w 0x163c1fd87bb09ce 0x9ac1f382c30fa2 0x17bc31f428d8642 0xace1fb847b09aa)) (q (w 0xb0e301886d0efd 0x9d456685ab0565 0x1dfa159c08704f2 0x17b430187d913fe) (w 0x4fc51d863f18ba 0xe2416588ea85f7 0x2b3417d84d50e86 0xb2e043827904ea)))) (q (q (q (w 0xb2c2ba82c318b9 0xa3412e88a10566 0xc1c09f842d0642 0xcd600f897b051b) (w 0xdde01e889116a5 0x2b3451d84bf10cd 0xddc12e827504f2 0xcd60438335007a)) (q (w 0xcd409f810106a1 0x113c3e84351803e 0xcd43ea8351007a 0x100a1a8c01f04ba) (w 0x147c1f14377827e 0x84402c438784b2 0xbbc083877e8763 0x1f640498441135a))) (q (q (w 0xec4049c3cd004a 0xec604383cd007a 0xc841d8825d0199 0x2641338a5c819b) (w 0x21c01e8211019a 0x6dc06a43b1879a 0xa543bf80d305b2 0xa1c527813f0762)) (q (w 0x844097872b063e 0xf34043803d019a 0xde404083e4819b 0x3343d780d5874e) (w 0xf3401e80870132 0x14942b640938126 0x9745d44099933a 0x20c44e821c819b))))) (q (q (q (q (w 0x7c220808718ba 0x42210ec25d0126 0x2d2084c94b0a42 0x4242fa87d5044a) (w 0x4fc47583b3113a 0x20c04986490882 0x5c437b821d010e 0xd440fc80cd0e1e)) (q (w 0xacc16540cd8882 0x24c22085750666 0x21c13c8275159a 0x4bc06687908213) (w 0xa3400b842c819b 0x7c22082110f22 0x24c43d81f90c92 0x11ba00bc0cd010e))) (q (q (w 0x16d20b8c087116e 0xcd43c8421d870e 0x162440c87d502e2 0x7e400b87d118ba) (w 0x24c220808710f6 0x28bc4804017819a 0x220c4aa8b050046 0xf5c60385b48047)) (q (w 0x7bc3ec40cd84a2 0x5c604385f917c2 0x7e412b80cd0ad9 0x1dfc0118791051a) (w 0x1104043813f02e2 0x317449c8649003e 0x24c3e5858b0faa 0xedc1c084168047)))) (q (q (q (w 0x139c27184570852 0x1dfc0698b091596 0x27c30087af0c06 0x1f0c3d088190d56) (w 0x5c395801f0882 0x8e011808716be 0x15d431b8b331141 0x110414083210212)) (q (w 0x9d413c8acd003e 0x24c0868023010e 0x4261b88a7a819b 0x31740e681b10141) (w 0x4360118093019a 0x24c0668b0918b9 0x20452786aa82e3 0x21c086824b00f6))) (q (q (w 0x19bc273410d8046 0x78c08681b188ae 0x11040b886010f5e 0x317400b872b003e) (w 0x6c2086c093019a 0x78c4eb801f0882 0x33462e80170e56 0x16a429441718126)) (q (w 0xacc1b484b305f6 0xc84450845709c6 0x78c0b8824d0372 0x1cac00f844113ae) (w 0x734281825d002e 0x1f442c487d518ba 0x8c0438093019a 0x33462e8b4d021a))))))) (q (q (q (q (q (q (w 0x142c47e40178126 0x1dfc22083768047 0x17d43ec86570c06 0x251a01dc03b0faa) (w 0x4fc34a825d003e 0x1dfc05080870882 0x17d430187a70fb2 0x24e01d80870422)) (q (w 0x2860618571106d 0xc84220813f10e1 0x336301877f003e 0x43606682c90075) (w 0x22f2050c5f50141 0x4fc086825d003e 0x192a049c0930882 0x110409f86030bea))) (q (q (w 0x24c00f803b017a 0xb22049c0170f76 0xec066809304ba 0xf409f85048077) (w 0x24e00f803b0fa2 0x4fc22483fb04d5 0xec01e80170f76 0x24e04987d5060e)) (q (w 0x9b413486a30ccd 0x1d44d488a70db2 0x1dfc1c380d305de 0x14ac355809f0c06) (w 0xc5440c88b907f6 0x110409f87c30ea2 0x1f640498791003e 0x1eec04380230bea)))) (q (q (q (w 0x14143ea4023802e 0x1f4401e813f0046 0x11ba011c01f0076 0x325c5a1403b8256) (w 0x2be436c86f7066a 0x1eec2208087104e 0x2532049c01f002e 0x1e44049808716be)) (q (w 0x1cac0fc824f0076 0x21ec04381cf0046 0x2d5c011872b010e 0x323c011872b010e) (w 0x110409f82c28047 0x8e00f802304ba 0x110409f81010861 0x7c20986d90faa))) (q (q (w 0x5c3dd84070812 0x110409f81128077 0x1bdc5b5872a8127 0x5c3dd876d030a) (w 0x1f5400f81010126 0x28c411c40938826 0x1eec049809f86c6 0xec6298413002e)) (q (w 0xd3a01dc0170f76 0x1904220813f0202 0x24c12186068127 0x182417783cd10be) (w 0xb3401180170f76 0x9201dc03b0826 0x104c01189391432 0x56401d87d9010e))))) (q (q (q (q (w 0x301a01dc01f027e 0x50c56640938b52 0xfec25f8af11476 0xec62e858b0faa) (w 0x1f2c00b87bb010e 0x261a01dc0231272 0x3362ba809f0bf2 0x9d456684bf1095)) (q (w 0x1eec1fd85b304f2 0x1bda043c087002e 0x4fc23689c51392 0x1d8400b87bb0882) (w 0x21c2bf85f90fb2 0x1dfc00b87bb07f6 0x12dc3ea40178076 0x7c01187cb002e))) (q (q (w 0xec3bf8107027e 0x8e1b084ba802f 0x107a01dc5911145 0x21e243885f0f0a) (w 0x217c1c1856f0fb5 0x282c2ed801913c6 0x112c37786570a5a 0x26241d7848708da)) (q (w 0x5c24486f90902 0x5c27c89bb0dea 0x121c378858f010e 0x180437989890912) (w 0x21e2fe80168033 0x120443481e50031 0x112c19d88488033 0x43600c82388203)))) (q (q (q (w 0x6408684c90521 0x44e30286e4821b 0x50e413812b01d1 0x7c1a985f70449) (w 0x9c408c806b02e3 0x44c16681430d7e 0x44e080810d0dea 0x1bd4132810102e1)) (q (w 0x44c3718605021a 0x1b72089c11900d6 0x310a0a1c17f154e 0x640f441718bfa) (w 0x7c0a181548033 0x44c09680e90dce 0x1bd400c86bf04e2 0xb7428d4019821a))) (q (q (w 0x44c37381710032 0x25c200cc10d0dea 0xc8419386dd03fe 0x1afa074c01f0b32) (w 0x6436f820d029e 0x112c42485f70df2 0x7ca089c10d0dea 0x44c06d801f057a)) (q (w 0x6408080e90dce 0x212449285fd002e 0x17dc37c858b0896 0x43437a86010de2) (w 0x55c56080da8033 0x4061128a2681d3 0x15d451885350949 0x44e2fd8016821b)))))) (q (q (q (q (q (w 0x30820a1c5f3002d 0x53e19f86ed0236 0x12fc4c080b10541 0xfec1f04171802a) (w 0x73627c80168373 0x181a0f1c5e7002d 0x172c00b41e58b72 0x17f40e6855c83e7)) (q (w 0xc743e980150b1e 0xe7c3e681f90422 0x7361bc808107ca 0x1bac23587f90c95) (w 0x4bc09284af0e5a 0xde41f282db027e 0x9c12e801f0102 0x240e688b1144a))) (q (q (w 0x15bc2ec863c839b 0x166419085570b8a 0x1e0400b828f09f2 0x3054152858f0bfa) (w 0xe7c3e687d3095a 0x1e4c1bc808107ca 0x7fe1bc80811282 0x7360ff86050399)) (q (w 0x1f4a0ffc35509ad 0x5c49c8a9d160a 0x5942ff81b706d2 0x1ec02b82f904b6) (w 0x244400a42398f9a 0x4bc39680d302b2 0x7c09f87d30b1e 0x6dc13387811282)))) (q (q (q (w 0x2043e681cd0f62 0x8e435c88b10056 0xf20acc13103fe 0x340048015104a) (w 0x36c4428654801b 0x1b4a0ffc9a3039b 0x58435f423982c6 0x58c36f42438d86)) (q (w 0x22fa0bac24302ea 0xd0c2244243803e 0x9362ff80168497 0x5a127c299002d) (w 0x175c00b42518bd2 0x9ae27e801684d3 0x5a136c5b90be1 0x16e42814281904a))) (q (q (w 0xa662e88016851b 0xa8a159c01f06a5 0x179400b42a38b72 0xb0e00f8614857b) (w 0x184a165c01f0c2d 0x106c00b42dd803e 0xcd62dc842485f7 0x167a19fc5d5002d)) (q (w 0x7c2d0434f803e 0xa7e14f801686a3 0x20fa1a9c01f0b49 0x16e44b04377803e) (w 0xe062dc893886f3 0x5a1c1ca13002d 0x27c400b415d82ba 0xebe2dc8a44870f))))) (q (q (q (q (w 0x5a1d8c5b91349 0x16e448243b38ce2 0xc3e2dc830e876f 0x2c2a1dcc3bb002d) (w 0x7c5d943bb803e 0xf3e00f8bfe8787 0x30ea1e9c01f1825 0x16e463343db8b72)) (q (w 0x65600f819487d3 0x8621f5c5b9103d 0x16e40b642198b72 0x100e2dc8c1a82db) (w 0x30a203c01f0c95 0x10c00b40c38b72 0x102600f8c848087 0x26f2209c01f0ced))) (q (q (w 0x7c2db4417803e 0x107e2dc8a8c8837 0x5a212c01f1041 0x16e43ad40a7814e) (w 0x66e2dc819a884f 0xaea01ec5b90079 0x7c56142bb8b72 0x10ae2dc869c8853)) (q (w 0x5a12ac5b904a9 0x33c00b42c18582 0x7462dc81d0819f 0x5a07fc01f01fd) (w 0x16e4111442d9022 0x4e600f81388447 0x5a0ebc01f03ad 0x7c020406780ce)))) (q (q (q (w 0xd3600f834c8083 0x23a218c01f096d 0x7c21c408f8b72 0x110600f88f88873) (w 0x5a11dc01f0475 0x16e404c40178ca6 0x7e00f81b08133 0x11c2050c5b90141)) (q (w 0x16e435241b18b72 0x113e40a878e8897 0x115e3da83050f71 0x1cc22dc11503b9) (w 0x112222ec15702aa 0x84c4b9446b8676 0x2cf2237c00700ee 0x11c631d86390afe))) (q (q (w 0x11fe32885910111 0x12063bd85890ef9 0x1122241c3250891 0x1122244c0f900a6) (w 0x4c443744939186 0x178c1f38aa303ea 0x1fe4245877508da 0x1c04097871902b6)) (q (w 0x3e420d803c83eb 0x1c04097871902b6 0x1e0417e81f5044a 0x7d62fb80f900a6) (w 0x22463e844b0ef9 0x121c2fb878103ea 0x2624245801902d6 0xbf200cc70101f2)))))))) (q (q (q (q (q (q (w 0x31f43be8571007a 0x1e0402987f90dca 0xd944ca81b08837 0x1dd40b9841b06c2) (w 0x17dc30083810032 0x1c0402981f50112 0x74428d401981f2 0x6600c80530ede)) (q (w 0x14c20f83470361 0x7d6259801901f2 0x1c0423681731099 0x13141d741f583ea) (w 0x1b221b0c365074a 0x5ac4ac4365910a 0x1b943c084bf000a 0xec410c89c50892))) (q (q (w 0x12fc07c870100a6 0x86600c81f50eea 0x8644c783610361 0x3e402981f50eea) (w 0x60c11240198032 0x1224092822283eb 0x1c412c40198032 0x102a0e3c1c704ee)) (q (w 0x12cc38c83e702ce 0x86425f87748433 0x9de0b587008433 0x1b940bb877509a2) (w 0x5bc1b28774875f 0xebe1d7836582e6 0xebe1d784c70e01 0x4ea1d8c8851741)))) (q (q (q (w 0x1c0209dc3b115ce 0x1b9209dc13b06ca 0xab213bc13b04ee 0x1e04112877d0226) (w 0x7ac144846d0032 0x55c0bb877503b6 0x9dc09d86e5075e 0x9dc0b0871884ef)) (q (w 0xb3c09dc13b0dca 0x5bc38042778236 0x4ee09d86c904ee 0x19c19082250839) (w 0x2eb407c813b1622 0x76c00c818b03d6 0x402033c18b1946 0x1e0409d844909a2))) (q (q (w 0x21a07cc88b027e 0x2ec3be41018032 0x1b2409d81010522 0x3e411284d1027e) (w 0x9c420340bb80ce 0x1b2409d82910efa 0x1344029813f00ce 0x169c38c40538176)) (q (w 0x4940e840678eb2 0x2ed43be858b0892 0xa4205dc7790236 0x2ee05d801909a2) (w 0x2b040c485f500a5 0x50c05dc0190176 0x3e45e2805281f3 0x3e643c823a80a7))))) (q (q (q (q (w 0x28fc11881f30c6d 0x3e2080c8730b02 0x3e6212833b059a 0x11fc22486630001) (w 0x252c31b80f90fa6 0x8c4119833b03ba 0x6cc13e82751806 0x131c2598581035e)) (q (w 0xb340028a3f097e 0x4044398581070e 0x44c3b940f9810e 0x160407c863b0462) (w 0x1f7c05b40f98286 0x160443985410b5e 0x29bc11888ec8203 0x4062c081010c76))) (q (q (w 0x4041db82310ee5 0xf4235418981f2 0x8b429c41b381f2 0x62411885810b62) (w 0x76e07c8101076e 0xbbc53785d905b9 0x76c23f87d30fee 0x16042d8852b0366)) (q (w 0x3e408083b70462 0x6cc28b85668367 0x8c411681890b62 0x160407c8101076e) (w 0x406189871081f3 0x1e1a0b7c16f0025 0x25da0c4c70302e6 0x8140ec41b385de)))) (q (q (q (w 0xbbc16e41d9835e 0x241c08b86a083b7 0x1ed40b989d50e12 0x1bc20f5c15705c6) (w 0x1ed44ea817708d2 0x7ae0ab81eb05c6 0x16d20f9c57f1839 0x1ed42f183e70c3e)) (q (w 0x11fc0f581f3131e 0x7ce3e380b708da 0x1de2102c32106ed 0x194415982ed0bf2) (w 0xc940f9825d03d6 0x1d5a0f5c7c708fe 0x125c246849108f6 0xc9405b81eb0de2))) (q (q (w 0x7ce26389a283d7 0x8b6044847f1145 0x2afa118c58d0485 0x5dc1a2423381b2) (w 0x8ee26384bf029e 0x1c22121c4bf03b9 0x178a13bc7b502e6 0xd1c01e427d87ce)) (q (w 0x2142156c4890513 0x1de03b807d15c6 0x214a03ec84f0da1 0x7ba167c129025a) (w 0x11cc05a4313854a 0x290c428434585de 0xebe28487b486cb 0x2221d8c4f30ce5)))))) (q (q (q (q (w 0x844a082a50932 0x2bc09f80f304ce 0x97a079c467020e 0x2ac41d64407820e) (w 0x684083813f0892 0x2bc07980e3034a 0x102e504845481e7 0x232a079c60301e5)) (q (w 0x230c3e98291071e 0x10dc2fc83cd08fe 0x3241268335086a 0xea40b281070822) (w 0x2bc079813300ca 0x13c4a0441b88ce 0x30f2079c0f30836 0x324099806506d2))) (q (q (w 0x20e220dc0f308ca 0x106c1b4841108b2 0x2bc07984650052 0xfec21740f38192) (w 0x840148941064a 0x21a40d882fa8837 0xe842c141b1827e 0x6c41efc3df0952)) (q (w 0x84014894101ea 0x3cc05780fb0836 0x107e59784928363 0xfd41fd854f007a) (w 0x6c446b83cb0226 0xa44a08027027e 0x3cc05780fb0042 0x17d420d84488363)))) (w 0xf7c43482fb007a 0x250407a813f0362 0x2bc07d80210052 0x1b181e6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,128654806835287),(2,14362787926),(5,98967590600839),(6,128655411011707),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,15704932475),(11,128657961656434),(12,119309226369078),(14,130306356625550),(15,5239312214481717952534),(17,1117025214175772877),(18,16711630971),(23,10603716638),(24,43865984313248020936388526328663605254),(26,1008908581313396769),(27,1116992773749678110),(29,8188157999),(30,15704481907),(31,124807254859944),(32,4665484103397357312036675774824495),(33,74962403881174953736159346),(34,1116994974383554617),(36,6044430440735662447284741625708582),(37,277330306866150144393750110242),(38,63225878470685),(40,1117024661197946937),(41,123707273224246),(44,102816149790890),(47,950307354829053983),(50,14362820694),(51,100059182383134),(52,132506922918027),(53,7932942212247070113825),(59,8264929562377642434593),(62,8264825971336050040848),(67,1761394),(68,11677450286),(70,66498631664601462463430801),(71,74962293205210810155139187),(73,72846525437937515333279914),(76,71031845175188647159521395),(79,132506923573449),(80,8892389116449129758835),(81,1080950781651591198),(82,74962256073004386170961950),(83,1053966022628540530),(84,116560246309013),(86,98416425255046),(90,36876406899304394714972192),(91,16712081624),(92,4026925088),(93,1013409982253522998),(94,132506251927705),(95,123157584338977),(97,1117025213840203891),(98,123709554942105),(102,8892389115899374338231),(103,120958427046002),(104,1085466478256726191),(106,129207046103175),(108,129208119844999),(109,86871888822305),(112,968370137823649937),(116,1013428674018607137),(120,837755302798901281),(121,116010758946967),(122,963870386419859607),(124,16174653495),(127,67077390426159),(128,136349911810081),(129,936848789326848142),(130,8892380109248801398926),(131,1499259),(132,132506654949577),(134,9150670557277314531480),(137,1892466),(142,102813330579489),(144,62126433886240),(155,132504641216647),(156,247617327702699889313150402589),(157,12214255649),(159,63),(160,15704973435),(161,2039922),(163,16711852220),(164,1085491219214500000),(167,123155503128600),(172,1116995523670524024),(174,1080992568530608242),(175,96218408665227),(178,111063963394187),(180,269902968788146322503121567778),(182,136355616759923),(183,5387097863744825597981),(184,1053966020346560635),(186,86871620321313),(189,1085494518957334697),(196,1008908581581832225),(198,8486322015906839584791),(201,117660026527883),(202,9150666050926625734753),(205,1103505618529157235),(206,9187577554574280925337),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(216,1013427578063798423),(217,544998780790300694),(218,130307833077937),(220,132506252296334),(224,67077793472574),(225,1085468127255675049),(227,1040427732532715665),(228,56221839838157080735432850),(230,123705662603297),(232,837769594504372278),(233,819754099772031030),(234,1035927981531660455),(235,74962034712046915360784416),(236,8486344547104082747565),(237,66528238960695),(238,123155772473377),(239,1121528809910419486),(240,56523849661879034245808142),(241,16443154546),(242,1117019165787865203),(244,123709554942097),(245,1121524965511651430),(247,1035928528602734689),(248,15839355068),(249,123160134664225),(250,9150598470542459920441),(251,1013406134164463761),(253,8892375597402769924231),(254,123709554942109),(255,10604478497),(256,247605539200129040543652315146),(257,10994736881380184383498),(258,103907808641056),(259,128655343706179),(261,544969643799273504),(262,123709487816849),(266,1053944577856069660),(267,8634112172070593200299),(268,995410428829089846),(269,1053944578930204810),(270,8892267492317867663502),(273,102265118482547),(274,136351656902713),(275,1099010266179010769),(278,95665699774526),(279,62125561430054),(280,549501280637542431),(281,8671010142375350780042),(283,4058499894839557218318),(284,1035907085977788447),(285,14832304161),(288,1085491220019675281),(289,121506505031713),(292,71335294236808805858263178),(293,67077591719983),(294,1499250),(295,102816485367922),(296,134704470073458),(298,13758324851),(303,8188125231),(304,15503638614),(307,12550856839),(308,1099002567986659442),(309,129208120270962),(310,1117027411990839411),(313,1058442131310518414),(315,1035951070067343393),(318,114905475383328),(319,252231818252902422),(320,842271545871089778),(321,8855234388181939994758),(322,544988887064920134),(324,119310702829683),(326,15705333875),(328,132506252443864),(329,1080992565912526906),(331,62126165319697),(332,134705409843314),(334,824246153117777944),(335,102816350888050),(336,837769598330101906),(337,819754100241612915),(338,1053944579668435079),(339,132506923532405),(341,7969808679346279465096),(342,977393281540186166),(343,4464503909245218185241),(344,8892118861434395500689),(345,34088618950688),(347,6862954487630217134203),(349,1058469622054068339),(350,16443416690),(351,72845455022299458778169369),(352,8892389113149185663090),(353,66528238829624),(354,66498890031615083761713286),(356,132506923270320),(357,66527433523256),(359,102265252790330),(365,13758939278),(366,66528238960696),(367,67074169126954),(368,614090803521236661190160408609),(369,16175079584),(370,508963939007725615),(380,1035930730847658123),(381,14295916658),(382,67078330368062),(383,1080950782457413665),(384,123707608981677),(386,544997684231733304),(388,132505379938449),(390,4538407981329189961742),(391,1117016413384679539),(392,752164363649351735),(393,70730646787499860863950945),(394,132506722246832),(395,1053941280395296874),(396,123708749635737),(401,128655411290235),(402,131957100691567),(410,963886882650996851),(415,14161436786),(416,1022377595532795942),(418,302093943761077187263051784224),(419,15772360908),(421,136905372663966),(422,74961887327304886346448928),(423,508967238281003088),(424,508967238281003056),(425,508967238012370992),(426,127005338452103),(431,1085491220020134100),(432,129206979240051),(434,8264852994036614610977),(437,8707921663066107158703),(438,129207046324394),(443,32989308649504),(444,1103499570611110003),(446,74961518360890523954634904),(448,15436898419),(449,129757473316978),(450,463924642386993199),(451,15839436914),(452,132506990485703),(455,544988887064920086),(456,123709084278831),(460,1080950781652107297),(461,8892344039765488967711),(462,544988887064903712),(469,74962293209700666021634190),(470,8634112134683976319087),(471,1053968771675185248),(472,7969930276536554029089),(473,124259109658738),(474,792729753027223687),(475,1117025211356913779),(476,1058472919582457970),(477,9150404802557564420126),(478,16175161570),(479,114362498277521),(480,1013431426153185422),(481,30789479948305),(482,111611974221965),(483,1085491220020125900),(485,1053969871657287846),(486,999534),(487,32988570443808),(488,16442949781),(489,74962256289192566078259256),(490,132506923212893),(492,96768768680071),(493,9150670538033914617971),(500,1008908579367706720),(501,74962293205220706565341299),(503,129208119574663),(505,14228791441),(512,9150670557277851328681),(513,837756400364838942),(514,1053968766843346968),(515,12281765935),(516,30789479899153),(517,74961665921305919691046934),(521,32439351369757),(522,1080990366084055087),(523,32439351377949),(526,34088887451680),(527,72544183302535877992857662),(529,1080987066475348001),(530,544988887400505376),(531,14362976371),(532,279256165400182801),(533,842273197487636595),(534,9039967574837121597554),(535,13959880839),(536,67077793439806),(537,131953543487632),(540,36574175502952481587322912),(542,4464621029226963460151),(543,94016431939634),(544,508967238280806447),(545,824239005419749496),(546,995394484165582994),(547,103916399624367),(548,8188182590),(550,15772287118),(551,1080966175620202557),(552,48384350765126),(553,396364601467912214),(554,48384350765078),(555,72544035688024500303757368),(556,47834259308566),(557,1008893737571581985),(558,1008893737772933153),(560,123709018071193),(561,14430060686),(564,87971601784967),(567,8671005642625087955083),(568,1085488469898657973),(573,16174973137),(574,132505581207753),(575,11677851755),(576,1080992565644091446),(577,1080992568865407038),(582,136903761952921),(586,37178933583177474428526617),(593,1117015867454570648),(595,123709823385745),(604,129207784390830),(618,14832697501),(620,129754922918058),(621,968361891486376071),(623,3758489632),(628,1121528814205870288),(629,30789547065375),(639,15705358563),(649,1080990366889271354),(653,8188182587),(664,1058472370632261837),(676,128658296397871),(677,127007150432391),(682,36876517660846277668519979),(685,13959946379),(696,132506923507916),(700,1085496717980688557),(716,63225945612343),(723,100067303481398),(737,544983387358937119),(745,1053944579131490446),(753,53332220182560),(773,13288718475),(810,86871888756769),(818,1035945575596540038),(820,14315123789751604543522),(822,3318025),(825,123155906756641),(828,1837536275583549498),(829,132506990280849),(831,3186987),(834,80273610948675),(837,132506923581645),(838,12483674158),(843,9150670554528199868616),(845,10671480878),(851,134156593750204),(852,1058448728514674830),(858,1080944184179867760),(859,702641815480746012),(860,1116972981198831736),(861,1053922586415644778),(867,8486322008206566809616),(880,1085463728806281351),(894,396364600662482975),(898,1085496717980688559),(906,391843957598208031),(919,15101264080),(920,14362001441),(922,8892344074404670046384),(926,96768768655495),(930,98968060395688),(931,1099010266179010764),(933,5839020054),(937,8634112177563386011744),(939,126458200195277),(944,16175079640),(945,123709890822301),(948,14765605011),(953,1117025214175510701),(979,1085494515534741673),(981,544983388365709337),(996,8855473083357954695207),(1007,14832836817),(1009,13557637262),(1011,131956831797359),(1014,4058747620858488348719),(1015,9150621011627119288416),(1016,9150621011629736509529),(1018,4543715360910757142967413239840904),(1020,119311441690777),(1021,136905372819660),(1025,1053925883138334744),(1026,544992183452057647),(1028,15772385490),(1031,114362498277535),(1033,544997681010171936),(1034,1080949679992578107),(1035,15436791947),(1038,123155906691105),(1041,299615645720186729164356059168),(1047,132506923630800),(1048,132506923581642),(1050,96218677321867),(1051,132506252411040),(1053,1013430876867133593),(1056,1085491219751575712),(1058,1085494517749383337),(1062,53332488683552),(1064,1008886590141939808),(1066,15101305041),(1067,15101264032),(1068,1080947483117223969),(1069,15100805273),(1071,15101305032),(1072,8264857497636577525856),(1073,132506722107441),(1074,96218677321870),(1076,15101231313),(1077,6899915548466227757198),(1079,819735405792378934),(1081,1810632),(1082,9150593984536427307062),(1083,132504641192071),(1084,1117015865104793657),(1085,96768768688287),(1086,391858252256043039),(1088,1013430876934234265),(1090,15100747921),(1091,15772385427),(1094,1117024664621293736),(1096,16175161553),(1097,7933009772837879267466),(1101,1080992564033478686),(1103,1035930179346415677),(1105,8188182575),(1108,15100797081),(1109,16376365165),(1110,134156191015117),(1111,1080987063321100335),(1112,96218677297287),(1114,657603620183785518),(1117,4058499894839288782862),(1121,131957100232815),(1123,8188207151),(1124,1053965465556877359),(1132,123708816728209),(1133,1053965467771551777),(1135,1053965468711075873),(1137,34760712756848120325087279),(1140,131951059410991),(1143,1058442130840871051),(1145,118211057139847),(1146,1062978719843836079),(1147,65289669010057027776749704),(1155,96218006151315),(1156,1117021357562339383),(1163,1859767),(1164,8633913992245169733770),(1167,1058446529491361943),(1169,950326599302791218),(1170,136349642858551),(1176,1053965468308422689),(1178,508960090112655377),(1181,87971601760391),(1182,129207784300683),(1183,15772434571),(1184,15772205198),(1189,132506923581610),(1191,111062486999175),(1195,517946396499173414),(1198,134156593750236),(1199,127008023068814),(1202,14094516424),(1203,824254950418817166),(1204,4501523521823851372599),(1206,129207717478605),(1207,463901001410535438),(1209,8486322025257252274310),(1210,7933045819780329840787),(1211,517946396499173398),(1212,123155504037921),(1214,114362766712991),(1215,114362766647431),(1219,9150670557827942711496),(1221,851282596235452572),(1223,136904298930380),(1224,86871888371745),(1228,544997684567400496),(1230,111063963394207),(1231,132506252378321),(1232,123709823721632),(1233,123155906789409),(1235,132506923376816),(1237,544983387359035423),(1239,15772287174),(1241,16376406204),(1242,6715263390866586460175),(1243,436897548205604886),(1245,1117025214175748296),(1249,109412682498185),(1250,123709622419609),(1251,132505110650929),(1252,72845455022300008533983257),(1256,8892389113697934983342),(1257,1704075),(1258,1035914782559707169),(1260,15772434637),(1261,114362498146449),(1265,544997684231815238),(1266,896312544523829383),(1268,1117015863091470423),(1269,13960298631),(1273,1035945575999684808),(1280,11208482950),(1282,109413622153383),(1284,1117015867252736089),(1292,129207784399023),(1294,842269349062525062),(1298,96768768688274),(1307,15771746375),(1308,819735406262214710),(1309,132506923532469),(1313,5829828728713110102049),(1315,1085491220020101280),(1317,1085491220020125856),(1318,1085496717913694368),(1319,103366643761299),(1320,16376406077),(1332,544997684567400495),(1333,1085496718383653076),(1336,549505682375450686),(1341,132504708784326),(1346,132505916629165),(1348,80274080784430),(1349,16443597013),(1351,569517707961641409315949715604),(1352,36876296263881447094837295),(1354,127007553306825),(1356,1116992772810154000),(1357,36574249303446723945619494),(1359,788210208669253766),(1360,15089945614031377539106),(1364,134155519402141),(1366,96217066496030),(1368,15772434602),(1370,11031603344631304355874),(1372,508967234186854414),(1373,824246153117778006),(1374,8486511180284925698087),(1375,788217355763269766),(1376,123709554950301),(1379,1080987066341130273),(1384,788217906391621767),(1385,810744701695393960),(1389,846779546095444138),(1390,810742502202261534),(1395,87421443252359),(1397,65289410570967669760229511),(1398,6862977020473640075402),(1399,1117025214175502509),(1402,1008909131539595360),(1406,6899906541816527536296),(1408,752189109372567687),(1410,1058470170803527855),(1416,123709286916241),(1418,8892141388779454971934),(1419,1085496717980590253),(1422,8633913992795529773222),(1424,62126165450784),(1425,8892141388778314014750),(1426,508940846511816736),(1427,72543813863211107522830368),(1428,136905036882101),(1430,127004197142558),(1431,128104850071694),(1437,86869069840414),(1442,14361845782),(1444,72846488431799445792161824),(1445,102265185861767),(1447,129207717191825),(1448,132505916514461),(1457,8892389113697733558444),(1463,15772229774),(1464,72544220155513623159111822),(1466,1098999267841179804),(1467,810744151738220686),(1470,1058472370631721099),(1474,391843957598109727),(1475,1013431426757615773),(1476,124806650757288),(1477,842273747646120104),(1481,128655343706227),(1482,123709823844564),(1485,1117015863494377505),(1489,9150620988537844391975),(1490,33549979142802918573727766),(1493,67074236309554),(1496,1080992568462663776),(1498,1294399),(1502,9150670557278186832060),(1504,1035914785915191329),(1505,9150688561780017922200),(1506,15100780697),(1507,132504641413265),(1508,792729753027199111),(1510,69519064343934264601337886),(1515,544992736026746935),(1516,129206576341137),(1517,127007552839815),(1518,8633913992245169700999),(1520,100617126535303),(1521,15772287111),(1523,1121528813803282649),(1525,132506923573383),(1526,116004383023174),(1528,396364600662482969),(1529,9150404814659709632569),(1530,66524144861216),(1531,123709554950289),(1536,126458938441933),(1539,8597218666330316988586),(1546,1117021362931589240),(1547,1053944577990287390),(1548,1053944579600900150),(1551,132505379881158),(1553,9150422813660022513722),(1555,131953677680751),(1557,128655142281263),(1558,1053968769125146726),(1561,8670987639219748421766),(1571,74961702814824861019668632),(1572,100616052662407),(1577,15101198496),(1579,1053968767246000158),(1580,9150593984536695742522),(1584,1053968769125048378),(1585,1053968767111782428),(1586,1080990369439408224),(1588,1080966173405634672),(1590,9150666047630171045977),(1591,1116994970424639603),(1593,15772426450),(1595,1053965470590263392),(1597,1117024664419237999),(1598,544997680473178137),(1603,120960306487484),(1605,8855473063568490938479),(1620,4243142982560129671199),(1622,1085462078800461854),(1633,554652147967826359132396912671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2565243 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188c0ce886b1231 0xf7e01e83cc833b 0x3ec01480211282 0x1cf21fac0f3015e) (w 0x1524044819d0b5a 0x1c09f840f07ea 0x10bc0d88941004e 0x8416d80f5091a)) (q (w 0xde407980fb0052 0x3d6057833506c6 0xf407a83ff0905 0x842178941027e) (w 0x3cc05780fb0052 0x5422440f58286 0x11ec192813f067e 0xa44a0842f05f6))) (q (q (w 0x3cc05780fb0042 0x3d607a80f303ca 0x6763e9838f0f6d 0x4fc1ff841f1119) (w 0x414116433f807a 0x4fc0ce833f081e 0xf41c985f5000a 0xb6c07a83cb0226)) (q (w 0x9c20880c9085e 0x3ec01080291282 0x119c0d880f3015e 0x3d63f3844881e7) (w 0x10ba07dc13f0905 0x534277419d88f6 0x5364348437086a 0x118407b41b181e6)))) (q (q (q (w 0x5441f142db815e 0xb6c22f846509e6 0x54607981b1085e 0x10dc0d8c3350499) (w 0x54407780af09da 0x10d40d842db81e6 0x54407780af05b6 0x41c1e6415181e6)) (q (w 0x1940998aba8363 0x3ea16dc0f301de 0x5340a8433f820e 0x64c54f414d81e6) (w 0x3bc07580af0106 0x27a4229415181e6 0xe3e09680f286c7 0x214423a81770bc5))) (q (q (w 0x3ac0a680af053a 0xe3c1e5c2db01e6 0x3cc2ad838f87ce 0x26c0be83c487eb) (w 0xf8c1f089c3012e 0xf2c1f6801300e6 0x6ac0d486b50506 0x5441c783f510a2)) (q (w 0x3ac06f814d015e 0xbdc221415181e6 0x3241b4845282fb 0xa7416d84750822) (w 0x1024009428381e6 0x2afc044828313b6 0x3ac14e817d027e 0x5dc13e80af01e6))))) (q (q (q (q (w 0xb6c079829d08ea 0x28242fa804082fb 0x41c09f83e70bc6 0x106099855b02f2) (w 0xffc4bc807d0bc5 0x17d41b1407d87ce 0x53403e855a8507 0x5f40a882db01be)) (q (w 0x64c044407d81e6 0x37c0a6813f0082 0x1f407980ef02fa 0x32414186648083) (w 0x37c43082db0822 0x3bc0a680eb0082 0x214203ec0af01e6 0x3ac05780410752))) (q (q (w 0xda403e814d01e6 0x10443088510c16 0x53407980af01d6 0x10d405b87468083) (w 0xcd421384a9074e 0x102c002407d86f2 0x1040a684110192 0x10403e81428083)) (q (w 0x8b2020c467015e 0x2afc05686bb002a 0x10406e83a70752 0xf9407980af027e) (w 0xc5a020c0f302a6 0x6b415b84b9045a 0x6940d081ab0352 0x4b40208029157e)))) (q (q (q (w 0x3cc057813f025e 0x1f611184488083 0x224056c5931675 0x34c5a2402f805e) (w 0x2a4206ec795015f 0xd741ac868d08fe 0x37e3c18551040e 0x3be38e80d30e95)) (q (w 0x3ce3008795025e 0x15442e981cf1401 0x3bc07980df0106 0x3be300879481bf) (w 0x37438e40df81be 0xd5c43e80ee829b 0xc8416440ef86b6 0xbbc159820b04ba))) (q (q (w 0x135415381da82a3 0x15d42d889a70a56 0xd74313896882a7 0x60c050417d86b6) (w 0x11e423986e90f2e 0x1e8c1ad835708a2 0x44c30087950bea 0x37c3ce80ef0e3a)) (q (w 0x11e44db87968143 0x11a421786e907f6 0x241c0aa86850192 0xa1206fc08306ae) (w 0x1ba2077c35b06ae 0x3bc3cb81830f56 0x11bc0a187a301be 0x37e05082cd06ae)))))) (q (q (q (q (q (w 0x1e5406f80af0e39 0x37e0be80af810e 0xe0406f87050f05 0x1e0a057c0a1015e) (w 0xe143ae40df82fa 0x1e6c1ae8357015e 0xd5c1c240af8142 0x1d72077c79b06ba)) (q (w 0x17dc5a241938fda 0x76e1c489868357 0x3e40408bc90015 0xf4191828101a2) (w 0xb3417c80af002a 0xaa4008422d8142 0x804342827504f2 0x6ec11088b104a6))) (q (q (w 0x7e428a8557036e 0xc1c17c822d0aba 0x1e641ae835906ae 0x1e742c782cd0006) (w 0x8f4050879b015e 0xc10383cc8007 0x1e6c057879d0b1e 0x1e742c781930142)) (q (w 0xd5c050879b015e 0x278c3d1400386ba 0x44c0a1879b0143 0x1ba2057c35d06ae) (w 0x5843668797110a 0x92a0b1c16302ce 0x58c15941938b1a 0xc3cf82650686)))) (q (q (q (w 0x58c097871c82c7 0x3ba0b1c7a305de 0x3be3ae81630bea 0x1d720b1c52b06a1) (w 0x64e001879f0326 0x3bc3c1817d010d 0x1ba406287968377 0x1eac23684730e3a)) (q (w 0xd6c1ab845101ba 0x64c01287a30f2a 0x12e2062c0ef0376 0x2dbc4b240dd84d6) (w 0xd5c01280a081df 0x1124001879f06ba 0x1e7c3cd858b025e 0x21c0a6813f0006))) (q (q (w 0x64e50c803c8143 0x17243d182d10355 0xd5c0c989e30a2a 0x162c062835b06ba) (w 0xe0406f80030f3e 0x2ba050c79b0142 0x2be001879f02fa 0x189c3c180f30141)) (q (w 0x53206fc0a10226 0x1e0c05081270c02 0x20d401f40f3815e 0xc7c0798685127a) (w 0x44c1aa85c9050e 0x1e7405787830422 0xd6c1ae84490b12 0x28419d80030f3e))))) (q (q (q (q (w 0x1dc2001c0df018a 0x1142050c003049a 0x1e8a057c35b06ae 0x1dc405784730bf2) (w 0x18143ca40af8006 0x1e5c0018771015e 0xc3018770815f 0x37e1938baa818b)) (q (w 0x112400181070ee1 0xcf4062879b0b26 0x3343b840c58eba 0xfec2c7879d0006) (w 0x2bc3cd858b0f3e 0x2b44095868481e7 0x1e0c0628183024e 0x2be0578bb50672))) (q (q (w 0x2bc374847908a1 0x3cc22486050f2a 0xc3b8835b06ae 0xc3b886030f46) (w 0x2be00187710bf2 0x1e7c4cc825d00b1 0x1e6c47a87050ade 0x17e430187a3122e)) (q (w 0x189c01e87830422 0x1dc405080c5015e 0xc242d940038006 0x2be1d384628143) (w 0x4d2062c03d00c2 0x10644b240f38ed2 0x5ac20b413586ce 0x5ae11e8414829b)))) (q (q (q (w 0x98207ac23d01e9 0x60e3be817d81a6 0x228c0c18ba509d5 0x3d607a80510efa) (w 0xb520c1c0250799 0x2bf40054193827e 0x12fc21287b88357 0xbc416541bb8966)) (q (w 0x1e3c2cc81128403 0x81e08f8131089e 0x81e10386030ef9 0x88609f8c690891) (w 0x12cc25f81390f71 0x93411083251012 0x2cc3e0874d05fe 0x1c34098878f0252))) (q (q (w 0x15b2110c003023e 0xc941d3822d887e 0x4c43c7828f18d2 0x11241c082210efa) (w 0x88609f813118d2 0x943eb81bb1011 0x21c3d68449002a 0x88409880b30162)) (q (w 0x2cc63940b1827e 0x47c17f80b1064a 0x21c63641bb8252 0x6ec3dc884d0286) (w 0x2c419288090966 0x4a4059822105fe 0x25d2058c207023e 0xbb420b40b386de))))))) (q (q (q (q (q (q (w 0x536176814c8377 0x912103c13f0415 0x4fc123420b827e 0x91609f82d68443) (w 0x208a123c13f0839 0x4fc169424b827e 0x9ae09f82d884c3 0x2722141c13f1691)) (q (w 0x4fc0444285827e 0x12609f80488113 0x2c9214ec13f14e1 0x4fc05a42a7827e) (w 0xaa609f82fc816b 0x4e2159c13f0851 0x4fc0eb40038006 0x75e09f84308273))) (q (q (w 0xd1215bc13f057d 0x4fc03e42bf827e 0x70609f81c080fb 0x3d20a8c13f02a1) (w 0x1ec35a40f5827e 0xb462c48a9a827f 0x1952169c5f906f9 0xf3216ac81d0736)) (q (w 0x180c40b42d78a92 0x7dc06d42d98c0a 0x7de0ab89a30caa 0x257c003805512e5) (w 0xb6e16c807b0752 0x19940b2852702bd 0xea4003807b05b6 0x57e2c4870a80f7)))) (q (q (q (w 0x2df20b2c54907bd 0x13c02a83a906da 0xbc65c983cc85b7 0x4cc1788087102d) (w 0x1ec04482db0a92 0xbde60b851a85b7 0x259217ec11305b5 0x1c9c49f84f71246)) (q (w 0x22420180ff051e 0xb6438c87e300f6 0x4b438d804f0752 0xbc17b40ff8266) (w 0x1ec38d80ff0772 0xb6c096813300aa 0x11fc28d402f8752 0x104443e877b0ede))) (q (q (w 0xda43f1807b12ca 0x257c002802f07ca 0xb6402783a905b6 0xbe09982fd1726) (w 0xf940178521127d 0xbe1d4804f05b6 0x13e04484b90a91 0x69401788871865)) (q (w 0x64a02ac769005e 0x1ee17782c30b82 0x27ca07fc3c109e1 0x97426f413394f6) (w 0xb6e04f8bbc85b3 0x9640e481ed16ed 0x7245a784328393 0x24354800715da))))) (q (q (q (q (w 0xbde0e5808104b2 0xbdc17ec4bf1475 0x1aa457680090392 0x7260e58081000e) (w 0x26845bb833305a5 0x8ec06d80e912ce 0x18ea074c15702ea 0xfec2b08513040a)) (q (w 0x6c425f83e307ca 0x1c576860301d2 0x3ac12c825d04b6 0x1aa40e480e30052) (w 0x192003c1cb0102 0xa3c38a80298c02 0x2f8c1d3805481c7 0x3ae5808abe81d3))) (q (q (w 0x45c2348907157d 0x4c06b845c8393 0x20740ab811708d2 0x13740bb814f03ba) (w 0x11a435a401382f2 0x2242c680b1022e 0x26206bc1570392 0x6b4477821300ae)) (q (w 0x71c568811316ee 0x1634044890704e6 0x53c0ab80d7158e 0x4c03984dd02ee) (w 0x35c1ff844c81af 0x290a039c01300e6 0x1a603483ff17b6 0x290a06bc1670e51)))) (q (q (q (w 0x2504039837b005e 0x1a406b858d1512 0x1c6a009c0730026 0x241c119406982ce) (w 0xccc26a847081af 0x6b612e82a682f3 0x71e07280330555 0x2bd20e4c8c70111)) (q (w 0x189c1e641cb89b6 0x9ce55e82448467 0x2baa169c1b704d5 0x24ea17bc48f01ca) (w 0x222076c0ed02ae 0xdd447b42ff9232 0x17402d83670016 0x7b4302830280b7))) (q (q (w 0x71c088809d0bee 0xc5e07281570066 0x55c18b84f31039 0x3b40ab83b101da) (w 0x3b40ab83b0862f 0x1d8c0a282f6866b 0x30402d414589ea 0xcc0e381110216)) (q (w 0xcd40728145103a 0x16e0768157062e 0x55c02d84f31345 0x27543da405b81da) (w 0x1a60348786828b 0x18140a2896f0275 0x1b412e80890c02 0x17404a809d00c2)))))) (q (q (q (q (q (w 0x1fe44d1881d0066 0x16c07681570916 0x176106817480b7 0x16c339806d81b6) (w 0x1d8c277405b81da 0x5d440e86550916 0x16c1ca80ed02ae 0x19cc10680da812b)) (q (w 0x25607680950066 0x2b02036c0ed00d9 0x2760ab806d0916 0x42c04e844509dd) (w 0x1b4072848b0556 0x2604a800902ae 0x7b41da82e10111 0xf9c30285f70606))) (q (q (w 0xc243008111038e 0x55c072810b0182 0x20744d18673012a 0x1b602d80ed0012) (w 0x1fe41e487df0c69 0x16c004867300da 0x9b4043409581da 0x12142488095058e)) (q (w 0x3b4004867300da 0x16c3fc87df190e 0x3b4004867300da 0x16e08f89a28013) (w 0x2402d812306c9 0x55c41d405b9346 0x16c02e805b0982 0x21a02dc05b039a)))) (q (q (q (w 0xb3c35b813b009a 0x24096811b0c0a 0xf82026c05b0252 0x122c5fb405d87e6) (w 0x56c38d406d82ae 0x1d404440958e06 0x30613d8088813b 0x25611186270129)) (q (w 0x16a072c03d0075 0x5ba076c04d0232 0x3b403586b700da 0x16c09380090256) (w 0x4740e5406b809a 0x16c004815703ba 0x16c08c806b009a 0x45435d4009809a))) (q (q (w 0x5cc3858ae7022e 0x137446f893111b6 0x20c0208154809b 0x16e0e78bdc8083) (w 0x13409c89c70595 0x1f3c2f183e70c12 0xb3401e804d016a 0x1b613a808880d7)) (q (w 0x1c1a076c495055d 0x30541e6410b898e 0x1ee03d84548233 0x1ea08ecb050111) (w 0x100c1e6407b81a6 0xdc05a87288247 0x4ae0eb8728824f 0xebc1e641398e4a))))) (q (q (q (q (w 0x1f342c787d282df 0x72e2c7877a838f 0x63662b818d01a6 0x1de20ebc27503b1) (w 0xf320ecc77d0b16 0x57c386426d8526 0x9d619383ba82bf 0x78e0f183330d4d)) (q (w 0x2e412382711531 0xabe12b80888557 0x2e22163c1510edd 0x2112165cb51019e) (w 0x1c5403242e184f2 0xc0e13884de85ef 0x92e13883ed0495 0xa2138c60118b1))) (q (q (w 0x21e4654402988e6 0x52c03486030276 0x1a600481670e62 0xc261cc88850de9) (w 0x3a209fc081027d 0x1ec032427d84fa 0x9c6138876f0c02 0xc5e448887301d1)) (q (w 0x9f623984b304f9 0x4261d38109062d 0x1e1c3ba887901c5 0x37c08f871081c7) (w 0xa3c0e4854b0d72 0x31bc3c987810fae 0x1920e4c02f074e 0xcce2598601084a)))) (q (q (q (w 0x22407a858d0871 0x3cc1f3854b0446 0x52c19980e900aa 0x724071802f074e) (w 0x38e08986030212 0x221437380ed0551 0x2aa2076c2970d96 0x215c5ca80f31516)) (q (w 0x42601783a7097e 0x72642f88551529 0x88c07a82310175 0x152c08980890c06) (w 0x3a402a80f307f6 0x38c1d3802f0392 0x1a603480bb8296 0x38e1b883f907b9))) (q (q (w 0xb52034c0690225 0x9060ab814b0482 0x152c18482310111 0xe9c30180550276) (w 0x13041208161012a 0x2ec034814b039a 0x2ee1ef80698226 0x5860a5807d1345)) (q (w 0x86c08f83550d71 0x1c443c0802f01f2 0x1e0423f828f01be 0x180c01e87930fa6) (w 0x9c206fc0690176 0x21ba118c0df0c06 0x1c0410d811f06aa 0xbc1908327076e)))))))) (q (q (q (q (q (q (q (w 0xd9c162847084e3 0x16d42c0853b17e6 0x12cc1f382e10b66 0x9740178425073a) (w 0x11fc138805b0172 0x21e4177877b0032 0x8c43008065005e 0x1a406f80bb0c06)) (q (w 0x32a43bd40b982da 0x1ec1388246852f 0x11fc300806508e6 0x19405c82971986) (w 0x2ec30182310c02 0x1f5a05cc06901be 0x1ad206fc7d30b12 0xbbc14b85890162))) (q (q (w 0x230c032805b01be 0x2e424086010526 0xbc03480bb0c06 0x1d413d821c8173) (w 0xffc301816108fe 0x1a40a588df103a 0x16241ef40bb8172 0x237c0b380bb0f72)) (q (w 0x44c034814b0172 0x65c117874c8173 0x5861d580888177 0xb8c0cd822718a5) (w 0x5c6294197897e 0x89e0b883cc8337 0x894654807b0f25 0xab423689c500ca)))) (q (q (q (w 0x12fc0b68761078e 0x1e3a03dc6030172 0xa4c3b7804501da 0x19430180b90f26) (w 0x3b6034807b0c02 0x1cbc19383fd0555 0x14c00c87010efa 0xf340d980de8463)) (q (w 0x194076823101a6 0x180c0b8807b0c02 0x271203dc0b900d2 0xbc079818f0742) (w 0x1ee03d811281db 0x55c05c8069032d 0x129c0ba407b80f6 0x44a05cc157178a))) (q (q (w 0xf54426407b80f6 0x2043708c5916ee 0xfac58b81ef0c0a 0x3ce3c387930702) (w 0x1ec0cbc3810779 0x4d623e81348367 0x6cc03d8c6107bd 0x9c60e383cc8463)) (q (w 0x1de2155c03d00f6 0x218c26f41cb8396 0x16ac08142ad87ae 0xab412b891910ca) (w 0x318c263863b0126 0x4d42cc8321064e 0x13c017829700ca 0x24e0e582ef0702))))) (q (q (q (q (w 0x18e42ec855505bd 0x1664190889f098e 0x72c049858f051e 0x13c577821b0626) (w 0xf403d838107be 0x8c4155802f02da 0x6cc01e816f0366 0x31bc1e6404f80f6)) (q (w 0x1b2c1f38bd88127 0x15942b7824b069e 0x1e2c29684b9074e 0x13c04983810f1e) (w 0x31b45f6409380f6 0x23cc4b2836900ca 0x4fc35a8b6f1282 0x40e1d3802f0162))) (q (q (w 0xf32049c2330125 0x232049c09307d2 0x103c21d83770642 0x9745a5887312ca) (w 0x2045f08b6f003a 0x15944ec81ef17c6 0x21ca046c381074e 0x322c02a84210166)) (q (w 0xafc3f8806501aa 0xbbc081858b016a 0x1f9c324808d03b2 0xe044ec8c7b0a26) (w 0x24c63283a7005e 0x236027807b0296 0xf7a049c03d0539 0x13c04680b3864a)))) (q (q (q (w 0x31ec1e6404f80f6 0x2d61898088811b 0x15c43b040d58a92 0x13c13880c30207) (w 0x31bc046807b18de 0x2f4378413580f6 0x4f419b413f8e12 0x20dc16d84bf1476)) (q (w 0xfac0618b170ae2 0x4f6027807b0702 0xa1209fc803027d 0x12fc148846d07f6) (w 0x8c4e2840502db 0xf3425f83fb0522 0x4f409a804f00f6 0xd4c1148168826b))) (q (q (w 0xbcc17a83491332 0xd1c084413d8a5a 0xe040a589d90213 0x1ec09a83cd064a) (w 0x1dcc19b4135809e 0x27c17e8bbd1316 0xf412a8108813f 0x13e027814b026a)) (q (w 0x311a09ac4010581 0x8340c58b111342 0xf8a0b4c4d1110a 0x12fc085416f88f6) (w 0x62e027824c8217 0x261a0d9c3030d95 0x7bc1ce887707ce 0x20bc1c68986841b)))))) (q (q (q (q (q (w 0xc2c0c942298aea 0xa940444193848e 0xe00187108463 0x92e4488229135d) (w 0xa1c4d54257982a 0x19412580151832 0x1ec0278257010e 0xa125c18b079a)) (q (w 0x1d543e284b3098e 0x20451b84588007 0xe9c02a830d0112 0x28da12bc8090822) (w 0x104412b845900c2 0xc3de42579012 0x1940698257097e 0x1e4c3eb8781010e))) (q (q (w 0x137c15a8aa08007 0x1e3c33c83d3040e 0x1e2439b876f008a 0x12fc2128774840f) (w 0x95e3be82570966 0x81c12b82ef0325 0x64e2a8804f00f6 0x422103c27d0849)) (q (w 0x81c3ba41099802 0x1940c980d30212 0xf3403d8003010e 0x92c0a5804f0316) (w 0xa1c17782f68007 0x305400a8c19010e 0x13c1e6818b0006 0x62e5f080888007)))) (q (q (q (w 0x1e4c027824d058d 0xc03d8c610a26 0x92e15e895c8327 0x95e25f838306bd) (w 0xc5c1c38389183d 0x31ec0e38575074e 0x9ee13d867a84e3 0x267c53583970d2d)) (q (w 0x95e2ba838304ae 0xc5c44883890265 0x4ce1d380870aea 0xa8420885d90085) (w 0x47c06784550586 0x109420984b318c6 0xbbc032818d08e6 0x52c06a81cb010e))) (q (q (w 0x104c4e2813e8087 0x1d841778c0102da 0x9341d781cb010e 0x64c13881330086) (w 0x10e027807b0006 0x194084820718c9 0x52c0218325010e 0x13c03d800304e2)) (q (w 0x8e44428bc08007 0xbec1f940438296 0x2074085880901d2 0x2540b3815b18ee) (w 0x13e001814b079a 0x256456829913b1 0x13c05cc4c10171 0x13e001814b03fe))))) (q (q (q (q (w 0x164c1ff8bd90111 0x51440e8c65075e 0xc945a78398819f 0x10c120858b0fce) (w 0x13c06781cd0982 0xc03d814b02ce 0x10e04a896c8007 0x137a027c5f50005)) (q (w 0xb2204ac2eb04de 0x27444a58b630456 0x3562c081d2819f 0x25ca026c04d0f6d) (w 0x8b2074c3e513ca 0x42e1d38381051e 0x87209fc1cb0799 0x1de203ac3ff00ea))) (q (q (w 0xe0425c414584be 0x56e0ec83cc8297 0xd1a0b6c55f04d1 0xeb41e6418d9802) (w 0x10404180ee8327 0x3ac2e94041874e 0x2afa075c083120e 0x26ba077c90708de)) (q (w 0x224418b85750712 0x12e404180ae8397 0x25f2057c38103ca 0x20e1d3808316e2) (w 0x1e4a0e6c05b0d69 0x632100c6e70402 0x162c091418d810e 0x87639487250247)))) (q (q (q (w 0x292c5c388410ec5 0x75611e81d48457 0x222109c2130111 0x84404442098412) (w 0x20604080888423 0x2220e7c1cf0111 0x8f404241c5838a 0x8b61298088810b)) (q (w 0x22211cc2590111 0x96c044424184f2 0x83e107808884a7 0x22212cc23d0fcd) (w 0x8f4461407180e2 0x97e2e9808884b7 0x222137c99d0111 0x2194044427191de))) (q (q (w 0x416082808884f3 0x22213ecad10111 0x2c54044429195b6 0xa665128088852f) (w 0x22214ecad30111 0x253c04442a1955a 0xaae4078088854b 0x222156cb2f0111)) (q (w 0xdac044405980b2 0xb0611e83ea856b 0x222162c23d0971 0x8f406741c38386) (w 0xb1e6038088819f 0x222164cb770111 0x169c04442d590f6 0xb7e382808885b7))))))) (q (q (q (q (q (q (w 0x222070c0e10111 0xd5404442e18f4e 0xbce223808885d7 0x22217bc91f0111) (w 0x34404442fd87b2 0x5ee0bd808881a3 0x222047c23d011d 0xac404440d981b2)) (q (w 0xbe617c80888563 0x22204cc0990111 0x2874044415982b2 0x75e0eb80888613) (w 0x222185cabf0111 0x2c74044407780ee 0xc4e11e8c26861b 0x9220fbc1f70111))) (q (q (w 0x1c0444249847a 0x35e06b8088800f 0x372020c0410111 0x8f40a540dd847a) (w 0x1d603a80888297 0x22211ec3bf0111 0x73404440eb81d6 0x16e02d8088839b)) (q (w 0x222077c0ef0111 0x3a404443178a96 0x20e041808881d3 0x1cc2044c27b0111) (w 0xd04162427b8012 0x1e603c8b7c858b 0xb4e12f80c905a5 0x1209fcc19027d)))) (q (q (q (w 0x21c38f433397ae 0x1ca4091830508e6 0xdc392872d0e42 0x542091c2cd0006) (w 0xb042ba8089103a 0x48c001872d0702 0x78c14b81528113 0x78c59180a082a7)) (q (w 0x15d43908991103a 0x2240a881f30496 0x226001872d0246 0x2ba050c2070009) (w 0x282057c089059a 0x308c10040a1810e 0x1b2c199878701c2 0xb3402287870606))) (q (q (w 0x2243c587930a5a 0xd413e80ee81c3 0x22416680e102ae 0xb340228b20806b) (w 0x1145eb827a808b 0x1e3c3c9852d006a 0x28201ac7870f16 0xa92022c2cd015e)) (q (w 0x21c1d38665035a 0xbbc05780450f72 0x115a070c0890d36 0x9f40a78a0902ee) (w 0x3840ab800901de 0x3861778089059a 0x1160708045164d 0xbbc08d830504ed))))) (q (q (q (q (w 0x3bc08d8ac681df 0xb12077c27b08e6 0x1ed43dc8abd0fde 0x38412c804501de) (w 0x18fa022c089059a 0x74219842d066e 0xac17d823907e6 0x199443989650412)) (q (w 0x11344a0811b01d2 0x1a6c04383a716de 0x7604480af059a 0x46c3888327079d) (w 0x402015c7d704ca 0x11400e802b0236 0xcca00ec089006a 0x105c388402b810e))) (q (q (w 0x11611482aa806b 0x7600e80af0265 0x4aa044c22907c5 0xc057c72502a2) (w 0x5a405182a681c3 0xc9c4d986fb057a 0x28e39482470642 0x100c0518153013d)) (q (w 0xdc38d801d01c2 0x7fa070c2cd0006 0x422077c1571582 0x7407081018012) (w 0x4d4165809e81c3 0x100c25f80a3019e 0xdc38d801d015e 0x40400180e1059a)))) (q (q (q (w 0xfec02240a3803a 0x8ac05e810c815f 0x27e04f81fd02fe 0x3fa05ec56f03b5) (w 0x1e3a070c3fb0d36 0xc0c36040ff8366 0x3fc1238815064e 0x28c08d8041030a)) (q (w 0x63207fc2ef003a 0x23a45fa41018296 0x28c07f810103d2 0x28c00e809f003a) (w 0x28c0ab804081ff 0x4060b5804181fe 0xe0442f8383148d 0x4042ba80cf149a))) (q (q (w 0x3fc0ab801d0082 0x88c18c80f08083 0x5b2067c2550c4e 0x18e45ba84b10572) (w 0xd9c5e184350706 0x13bc4d080430632 0x55c021c4bf0236 0x3fc02080cf0012)) (q (w 0x234020c01d0146 0x55c0fa8034811b 0x31bc04380430236 0x1e4c00e82cd011a) (w 0x27c02080030e5a 0xc00e80410e5a 0x42a01ac183003b 0x50c289801d004a)))))) (q (q (q (q (q (w 0x36a01ac035003a 0x12744c7817511b2 0x27643fd404181de 0xe8c15a85b28087) (w 0x10a046c57707e2 0x50c00e80350702 0x30403a401d803a 0x10e04687fa806b)) (q (w 0xb3a03ac1810561 0x236034871b01b2 0x1cb43908473024d 0x27c094830a813f) (w 0xe9c18b8601000a 0x1a40468627005e 0x152046c2cd003a 0x2341d380d90392))) (q (q (w 0x47c009408d803a 0x2344d18721079a 0x4e00e80690806 0x23400980b903ed) (w 0x84c04c82708027 0x55c00980d700ae 0x7f2009c01d011a 0x90c44040578576)) (q (w 0x4a046c2bb110a 0x55c17140138396 0x1ca420188c68133 0x1e4c409878e813f) (w 0x238c28d40a38026 0x4c177862709be 0x231c3eb40b98146 0x28c31380130172)))) (q (q (q (w 0x15e02b808c8147 0x1e3c0c4858d00f9 0x22ba03ec0a30026 0x27c03e823300e6) (w 0x28c00e80690026 0x4c463878e80e7 0x216411d84a680fb 0x8cc2c6815700ae)) (q (w 0x27c03980cf00fa 0x28c00e80690026 0x61404740138396 0x44a02bc3fb05c6) (w 0x922009c01d0026 0x13141d2863b025a 0x17d400940698af6 0x5343854013803a))) (q (q (w 0x4c178401d8de6 0x4c5c980fa80e7 0x162415f87b680fb 0x2c401781cc811b) (w 0x1406f8b93011a 0xb3403e80130c02 0x6ec08d815e811b 0x45c0af408f8de6)) (q (w 0x2c437a81cd0376 0x234454808f0b12 0xa4c03e807b1136 0x1f42fa801300e6) (w 0x1c422d807680f7 0x59c0208bb080e3 0x55203bc89b0006 0xa3c03b869b05a6))))) (q (q (q (q (w 0x1ec0ab80730526 0x96c1e640778026 0x1de0098b9300ee 0x4c136407b8286) (w 0x30b4296802a80fb 0x4c60a878f00ee 0x1f40898025059a 0x89a015c0770f0e)) (q (w 0xac0098293059a 0x1f600980fa8057 0x91c193811b0429 0x18a460b82ef009a) (w 0xac009807d182a 0x1ec03b81130006 0x5c408980fa8057 0xb34009802b00ee))) (q (q (w 0x5fc08b80ea8057 0x1de34d825e809b 0xbc094805b0615 0x1cc630801300b7) (w 0x1ee001871b0026 0x2b742da83f702f1 0x4c186817b0a3a 0x4c146802b01f2)) (q (w 0xc0098c570006 0x207413a86fb05b2 0xb3401b8073006a 0x1f603d802b0006) (w 0x4c16a802f0435 0x137c12e802b01f2 0x1f400981c705de 0xc44186408d80e6)))) (q (q (q (w 0x1ec009802b01f2 0x23e17782d905de 0x1f4009805b0119 0x45c03a81dc80b7) (w 0x97c013819f01ee 0x2403881550156 0xb3403e805b02ae 0x1b7a013c02b0026)) (q (w 0xa0c2bf89c5050a 0xac1fd872f08da 0x1cb41668037004e 0x9c01580990006) (w 0x13420b8c62806f 0x13600981c705de 0x141b4846d17e1 0x1804155872f0df2))) (q (q (w 0x13404783fb1152 0x1ec01582cd00e6 0x382026c037004e 0x9c01b804d02ae) (w 0xaa439640278056 0xdc0898c56806f 0x9c0018013182e 0x5bc0da8386806f)) (q (w 0x9e41298a050556 0xb3434d8217055e 0x21c08980f90026 0x9e01380370056) (w 0xea01bc0351039 0xc0098727182e 0x228c013404d804e 0x9c4028c2c80b7))))))))) (q (q (q (q (q (q (q (w 0x1c60098015050e 0x1c40098b930225 0x16e009811900b6 0x1f4c484806b0225) (w 0x164446487d30052 0x9c009805b0a92 0x22a40bf801c8053 0x16c2c8878d05c6)) (q (w 0x4c014804d004e 0x9e0c1801d8056 0x32c00284910de5 0xa3c16689770e2a) (w 0x163c0a180b718c2 0xac00e801303d6 0x255c0db80768053 0x3e401481df0026))) (q (q (w 0x4c0a18c610a92 0x13a2014c02b003a 0x1bcc246857f07e2 0x163c05b802905da) (w 0x74015801303d6 0x17d400e4013804e 0x3040a440138026 0xc10e401d881a)) (q (w 0x1994048818a804f 0x5541d38083089a 0x2764302869b05ee 0x9c00982db0702) (w 0xa6009815a804f 0x1c6439680b50e41 0x1e02015c0030026 0xc9400987750126)))) (q (q (q (w 0xea4137404d804e 0x14440db836905fe 0x1d4c3db87ef05a2 0x6543dc87b50f7a) (w 0xac34d804d0462 0x1c62013c027064a 0x9c0018013049a 0x13412682da809b)) (q (w 0x1c62013c0270026 0x9c00180130c06 0x180c00982da809b 0xa2013c027009a) (w 0x9c2fc8027004a 0xbc09488b48053 0x17d4014404d8d36 0xbdc0aa4027804e))) (q (q (w 0x55c40b80ea8053 0x9428d405b8012 0x4c0ec876f0006 0x4e2035c01300ce) (w 0x17e403581070006 0x1c026407180d6 0x1e038806b004e 0x3ea013c69b0051)) (q (w 0x1e0358107000e 0x4c003804f0e31 0x1c301801305b6 0x1c640218002800f) (w 0x4c16d8013000e 0x13e00180668053 0xa60148013027d 0xa400985f5009d))))) (q (q (q (q (w 0x2042ba820c8053 0x1814032872d03de 0x13e0018029000e 0x13c39083fb0199) (w 0x13e01480070006 0x13e02785f90051 0xf8c1cf80bd0aad 0x3b2032c3fb0372)) (q (w 0xb8c3b084bf023e 0x13e403282a1013a 0xac3938c570e4a 0x1c0148107009e) (w 0x178c1d7404f8006 0x17e40274065879a 0x8145de404f8052 0x58407983f704ba))) (q (q (w 0xa42ba80af008a 0x116003804f0d36 0xa402282310099 0x93401485f9009e) (w 0x180c01440458052 0x7bc3904029808a 0x27140ba4045817e 0xfec00e88370a62)) (q (w 0x55c013872d008a 0x126c42f40278012 0x7441b84f102ea 0x9c02d802b07f6) (w 0xa409d8157000e 0x4ec30180030026 0x4ec2fc80130052 0x228a003c0130052)))) (q (q (q (w 0x1dd200ec01303a2 0x4c3c0813b0142 0x9c18c86e4804f 0x1c6400e806918fa) (w 0x4c09d877d0f02 0x7600382590006 0x1c00e810702d5 0x4c60c88a2803b)) (q (w 0x7600e800704b2 0x74083816b000d 0x1c642038724803b 0xe00180070026) (w 0x9e00380130289 0x4c60c81d10265 0x6c4013c01d004e 0x1ed402b824c8053))) (q (q (w 0xa42c987cd03de 0xc013801d000e 0xac2a480288057 0xf9c1a6402b800e) (w 0x1c01485930c0a 0x74015802717d6 0xc015807f0112 0x41c00382d7003a)) (q (w 0x4543884027804e 0xa60f781730d72 0x312442880e708b9 0x312401482e302ae) (w 0x55c00e800300f2 0x4c013813b0012 0x4ec083800705ae 0x1c9a001c013004e)))))) (q (q (q (q (q (w 0x74446340098076 0x1df400380dd0026 0xa00ec0030026 0x72c00e80038c06) (w 0x1dec01d8006803b 0xc00e80131832 0x1c2fa81448007 0x1e0018013004a)) (q (w 0x21cc5b780e30109 0x4e01783a700aa 0xe00185f9000d 0x2040d24007860e) (w 0xe9c0748131023a 0x934001821105f2 0xc1d3811d0702 0xa012c0b3003b))) (q (q (w 0x93c0014027852a 0xae19680028053 0xa01dc2110005 0x4c400140458502) (w 0x13e0928002809b 0xa02ac12f0005 0xc7c0014057863a 0x19e198800280b7)) (q (w 0xa034c0070405 0xa7c001406b841e 0x1ce14d800280e3 0xa03ac32f0005) (w 0xecc00140778636 0x1ee527800280f3 0xa03ec2910005 0x2e2c001407f9652)))) (q (q (q (w 0x1e00380488107 0xa024c0590005 0xb7c001405989b2 0xfe01f8002810b) (w 0xa044c2f30005 0x15e4001408d823a 0x2460f08002811f 0xa049c42b0005)) (q (w 0xc8c00140998602 0x27e5428002813b 0xa050c2670005 0x564001400d801a) (w 0x2ae18480028147 0xa057c1d70005 0x9e416440038356 0x2ce00e80fa8163))) (q (q (w 0x7405980570029 0x1d411a81f08167 0x20407480b1055e 0xf3404e8015008a) (w 0x2cc012801d064a 0x1d600e833f005e 0x2a058c24105f9 0x204058887707b6)) (q (w 0x684059c075015e 0x2d603b806b009a 0x11ec43b875706cd 0x94413440b78102) (w 0x2c405b800b05f6 0x1340d0800b810e 0x1ac03a80af016a 0x15e02b803b09fe))))) (q (q (q (q (w 0x1ae03a83810109 0x90401fc03f1295 0xa62042c05b0112 0xa4038808981a2) (w 0x15c03a806b010a 0x9745fa81d280d7 0x28c01580858482 0x1d402b8049015e)) (q (w 0x16c05981a28163 0x15c017804d0162 0xf3400583ac8163 0x2bc0178015009a) (w 0xbc0d4400b89fe 0x3443a2822d038a 0x2c4005802900e2 0x1d4057805700d6))) (q (q (w 0x1d201bc075006e 0xf8a021c0370086 0xf341f383ad0102 0x6437e836900ca) (w 0x2bc0ef834b08da 0x17dc002804d007a 0xdc03a81430086 0x1d401a881d005e)) (q (w 0x20c01f805a806b 0xec0e1804900da 0x71c0f783ae806f 0x17e4050824d07be) (w 0xd603a8035006e 0xd201bcbf50e31 0xb1c18a403580aa 0xde01b872c807f)))) (q (q (q (w 0x792021c04d0155 0x12fc07d80c3078e 0x12600e803d006a 0x27141c5823d031d) (w 0x12fc0cd8367014e 0x21c600815d002e 0x740248035009e 0x214014800a80cb)) (q (w 0x28c03280af007e 0x12401a801d00ae 0xa602781fe8017 0x2f9c3b0400b8016) (w 0x50c01a800b004a 0x2aa005c0550016 0x96005804d0142 0xac008800f0325))) (q (q (w 0x50404c800300b6 0x1d401281c3003a 0x222001c00b006a 0x1d4001802700e6) (w 0x153a001c00b004a 0xf8c2948393055a 0x2e0e7837b0102 0x204294810507c5)) (q (w 0x10a007c1cf06f6 0xc01d828d0016 0x13400780aa8017 0x2c01d828d0006) (w 0x232005c0030226 0xe9c026802f034a 0x3e005800305d6 0xbac35d81c10d69))))))) (q (q (q (q (q (q (w 0xc026802f007a 0xa72007c00f0016 0x68a008c07d0056 0x16c03d85ab13a6) (w 0x44042802b00b2 0xc17582e10126 0xa4005800f0146 0xc30180030226)) (q (w 0xe02a80030bea 0x1a005c8c701e9 0x982003c21f156a 0x188a007c28b05d2) (w 0x1fc2f6856f02c6 0x1ddc399813d0f02 0x1df41e78b2105ce 0x7611f82448023))) (q (q (w 0x1341d388931561 0x65c0b54025927e 0x6f41a640278006 0x1741108025028e) (w 0x8dc474839100de 0x1dc0fc83a71062 0x2ac40d08be307ce 0x96001802f009a)) (q (w 0x141b4805f12c9 0x184062894116de 0x19241c083a7004a 0x1c0904025804e) (w 0x1e1328095045e 0x23c015c1511959 0x154400780070e52 0x1a007c7230e26)))) (q (q (q (w 0x6f4007400785d2 0xc01287250b26 0xa8c048400f8702 0x164c00c85510022) (w 0xc3be82650ef2 0x1dd410387808023 0xfcc1fe8077028e 0x26d422680051562)) (q (w 0x1340088061018a 0x3c38c8197004e 0x2ea007c3810006 0x3c0b240118332) (w 0x74275400f8006 0xf7c2c8890902fa 0x2400780030bea 0x1dea004c03d0006))) (q (q (w 0x26001800901ca 0x29400480f90055 0x6600785f50006 0x3a00ec3ef0025) (w 0x11dc02540258c02 0xa2c3eb82c305ba 0x1c542758b210b7e 0xae2fa800e804f)) (q (w 0x294201aca8b1155 0x43c090819107a2 0x1bc00d82890222 0x144492804f0042) (w 0x4c00e836105ce 0x44015850b004e 0x2401280050032 0xc0058003001e))))) (q (q (q (q (w 0x240e580190056 0x86401a84408017 0x2f8c3ba83e710d2 0xc2c68013040e) (w 0x1401587810012 0x3e005800f0c02 0x2400781cb0ef9 0x2e30180098016)) (q (w 0x22007c5f90011 0xc4c00440118362 0x1ed2009c0030022 0x1f3434581ef0206) (w 0x164c007800b0702 0x28400980030022 0xc0088c2b0012 0x13c4d140098012))) (q (q (w 0x36a007c0410017 0x55c1878011809e 0x3c004800b0012 0x50c004c0550012) (w 0x3e004824c8017 0x44a009c009010d 0x1f242e140198012 0x2c8200dc7d70efa)) (q (w 0x6c394401d844a 0x4c002800b003a 0x64004824d0006 0x2400c81330037) (w 0x1142a281fa803b 0x228c000809d0e8a 0x6004800301f2 0xa0c5e3809d01a9)))) (q (q (q (w 0x43c086c9079a 0x2412680030786 0xadc3964001805e 0x11ec34b80010dbe) (w 0x152400d800500f2 0x6400e84ff0006 0x128c004824d044a 0x63a000c00b0026)) (q (w 0xe2c1f1808b009e 0x1e425f84a50e6a 0xb8c27f80130ec2 0x7400080170046) (w 0x6c00580190012 0x9aa000c0550022 0x2af2008c0031746 0x9fa00bcba3040e))) (q (q (w 0x1f143aa87d7000e 0x34c2a88003040e 0x1c43c8b84800f 0x140018259002e) (w 0xf9c4f540078026 0x1de4437852d05ca 0x1c3ba87810efa 0xe9c017804d014a)) (q (w 0x72c00580190006 0x2e8a003c009049a 0x5e27588bb05de 0x6e3638a9904fd) (w 0x98c00b825704b1 0x14069801b00c6 0x400188850026 0x1c00580090226)))))) (q (q (q (q (q (w 0xdfc0238030802f 0x19fc5de81bf00d2 0x19a43be820b0cda 0xca417a813d034e) (w 0x137c11b83210656 0x1b244da82630566 0x154400080fd110a 0x164c3c087770e66)) (q (w 0x14c38080030ef2 0x240058113002e 0x2c01b4017800e 0x6e44286c304c6) (w 0xc00b80070002 0x18ea003c009049a 0x9ca00bc57503e6 0x34c0b382ef0032))) (q (q (w 0x2c5cd827b0276 0x1c9200ec003000e 0x745968721087a 0x2c5cd80170846) (w 0x4ec00481ff00ce 0x216a00bc00704f6 0x5c000801d82ae 0x42003c007001e)) (q (w 0x26ac00a828701a6 0xf34007c015050e 0x4c00280030a92 0x460058019000e) (w 0x25c04d81870789 0x7544bf81e7035e 0x5e00080330006 0x1284547804f018d)))) (q (q (q (w 0x86000800905f6 0x25941d0807906cd 0x32401683730042 0x28e40198017003e) (w 0x24d417383e70d92 0xc2968b2105ca 0x1e043ba84ff0002 0x21c43a80050ef2)) (q (w 0x54022800d013a 0x1fd2006c02f0012 0x16d40f6804f0152 0x12cc04f81d30a8a) (w 0x1a5c09b8039084a 0x1df403c847b033a 0x5404e8045001a 0x1c00c84ff0002))) (q (q (w 0x1400587810eea 0xbc0048011010e 0x1c0018549079a 0x645e6400d8032) (w 0x1c640018015050e 0xc05680070552 0x2c006872d0012 0x360148009049a)) (q (w 0x1c009800f0009 0x2ae2002c00b0032 0x19240018a690aa6 0x271424d89ba801f) (w 0x1de4007877d06be 0x143bd89b50f02 0xc25f80790016 0x13fc00088850012))))) (q (q (w 0x6c003800d0032 0xf3400680010006 0x1c00180190a92 0x9340068001003a) (w 0x550012 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h32 h77 h95 h96 h97 h103 h109 h114 h123 h125 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2565243 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1044,Z2051,(R u127 (R u123 Z3061 123) 127)⟩,⟨(R u103 Z345 103),(R Z1229 u96 96),Z2250,Z3553⟩,⟨(R Z590 u140 140),Z1440,(R (R Z2538 u97 97) u114 114),Z3944⟩,⟨Z808,(R u34 Z1800 34),(R u126 Z2794 126),Z4048⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1083 18),(R u109 Z2103 109),Z3112⟩,⟨(R u1 Z420 1),Z1282,Z2270,Z3765⟩,⟨(R u77 Z652 77),Z1500,(R u123 Z2634 123),Z3972⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 (R u103 Z1880 103) 109),(R Z2881 u184 184),Z4097⟩⟩,⟨⟨(R Z190 u66 66),(R Z1151 u151 151),(R u98 Z2158 98),(R u63 Z3232 63)⟩,⟨Z498,(R u82 Z1328 82),(R u109 Z2359 109),Z3896⟩,⟨(R u77 Z703 77),(R u63 Z1566 63),Z2690,Z3999⟩,⟨Z940,(R u98 Z1936 98),Z2922,Z4145⟩⟩,⟨⟨Z300,(R u32 Z1187 32),(R u123 Z2204 123),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z545,(R u123 Z1382 123),(R Z2456 u176 176),Z3921⟩,⟨(R u32 Z783 32),(R u98 Z1735 98),Z2736,Z4025⟩,⟨(R u18 Z981 18),(R (R (R u103 Z2008 103) u111 111) u119 119),(R Z2991 u62 62),(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1053,Z2055,Z3071⟩,⟨(R Z376 u136 136),Z1236,Z2255,Z3633⟩,⟨Z612,Z1452,(R u34 (R u18 Z2561 18) 34),Z3955⟩,⟨Z816,(R u98 Z1826 98),(R u63 Z2808 63),Z4057⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1094 18),(R u34 Z2122 34),(R u63 Z3139 63)⟩,⟨(R u65 Z440 65),Z1288,(R u109 Z2307 109),Z3813⟩,⟨(R u109 (R u77 Z657 77) 109),(R u32 Z1512 32),(R Z2643 u119 119),Z3977⟩,⟨(R u82 Z901 82),(R u109 (R u103 Z1893 103) 109),Z2898,Z4118⟩⟩,⟨⟨(R u1 Z206 1),Z1156,Z2166,(R u63 Z3238 63)⟩,⟨Z512,(R u82 Z1334 82),(R u126 Z2367 126),Z3901⟩,⟨Z723,(R u32 Z1617 32),(R Z2695 u114 114),Z4007⟩,⟨Z951,(R u98 Z1943 98),(R (R Z2938 u59 59) u185 185),Z4154⟩⟩,⟨⟨(R u103 Z330 103),(R u32 Z1196 32),(R u123 Z2216 123),Z3325⟩,⟨Z551,(R u32 Z1395 32),Z2474,Z3926⟩,⟨Z788,Z1746,(R Z2749 u119 119),Z4030⟩,⟨(R u82 Z998 82),Z2025,Z3001,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1064,Z2064,(R (R Z3092 u59 59) u188 188)⟩,⟨Z399,Z1251,Z2259,Z3641⟩,⟨Z616,(R (R Z1470 u13 13) u157 157),(R (R Z2615 u59 59) u179 179),Z3959⟩,⟨(R Z827 u96 96),(R u98 Z1836 98),(R u63 Z2821 63),Z4062⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1113 82),(R u34 Z2132 34),(R u126 Z3222 126)⟩,⟨(R u77 (R u65 Z449 65) 77),(R u18 Z1302 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3848⟩,⟨(R u109 (R u77 Z663 77) 109),(R u126 Z1536 126),Z2656,Z3982⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128),Z4122⟩⟩,⟨⟨(R u65 Z232 65),(R Z1176 u95 95),(R (R Z2191 u59 59) u171 171),(R u63 Z3245 63)⟩,⟨Z528,Z1355,(R u126 Z2371 126),Z3909⟩,⟨Z755,(R (R u32 Z1630 32) u160 160),Z2700,Z4011⟩,⟨Z963,(R u98 Z1950 98),Z2946,Z4159⟩⟩,⟨⟨Z334,(R u32 Z1202 32),Z2228,Z3488⟩,⟨Z559,Z1404,(R (R Z2485 u111 111) u128 128),Z3934⟩,⟨Z792,(R u103 Z1778 103),Z2763,Z4036⟩,⟨(R u82 Z1009 82),(R u103 Z2040 103),(R Z3015 u114 114),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1072,(R u109 Z2091 109),(R u123 Z3099 123)⟩,⟨Z403,Z1268,Z2266,Z3651⟩,⟨(R u77 Z647 77),(R u77 Z1479 77),Z2623,Z3964⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),Z2866,Z4087⟩⟩,⟨⟨Z176,(R u82 Z1121 82),(R u98 Z2151 98),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z488,(R u82 Z1319 82),(R (R Z2354 u45 45) u62 62),Z3866⟩,⟨(R (R Z694 u13 13) u142 142),(R u63 (R u32 Z1557 32) 63),Z2678,Z3986⟩,⟨Z922,(R u34 Z1917 34),Z2912,Z4137⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1180 u95 95) u119 119),(R (R Z2196 u59 59) u171 171),(R u63 Z3270 63)⟩,⟨Z541,(R (R Z1367 u59 59) u155 155),(R u63 Z2392 63),Z3915⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),(R Z2722 u181 181),Z4017⟩,⟨Z967,(R u103 Z1991 103),Z2965,Z4165⟩⟩,⟨⟨(R u103 Z341 103),Z1215,Z2233,Z3495⟩,⟨Z563,Z1423,Z2499,Z3938⟩,⟨(R u32 Z797 32),(R u103 Z1790 103),Z2783,Z4044⟩,⟨Z1023,(R u103 Z2044 103),(R u127 (R u123 Z3051 123) 127),Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1048,Z2052,(R u127 (R u123 Z3062 123) 127)⟩,⟨(R u103 Z346 103),(R Z1230 u96 96),Z2252,Z3559⟩,⟨Z608,(R Z1442 u96 96),(R (R Z2539 u97 97) u114 114),Z3945⟩,⟨Z810,(R u34 Z1802 34),Z2795,Z4051⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1087 18),(R u109 Z2109 109),(R Z3123 u128 128)⟩,⟨(R u1 Z426 1),Z1285,Z2272,Z3793⟩,⟨(R u109 (R u77 Z653 77) 109),(R u32 Z1501 32),(R u123 Z2635 123),Z3973⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1881 103),(R Z2883 u184 184),Z4099⟩⟩,⟨⟨(R Z191 u66 66),(R Z1153 u151 151),(R u98 Z2160 98),(R u63 Z3234 63)⟩,⟨(R Z506 u66 66),(R u82 Z1329 82),(R u126 (R u109 Z2361 109) 126),Z3897⟩,⟨(R u77 Z705 77),(R u63 Z1571 63),Z2691,Z4000⟩,⟨Z948,(R u98 Z1937 98),(R (R Z2933 u59 59) u185 185),Z4147⟩⟩,⟨⟨Z308,(R u32 Z1190 32),(R u123 Z2210 123),Z3317⟩,⟨Z546,(R u123 Z1387 123),(R Z2458 u176 176),Z3922⟩,⟨(R u32 Z785 32),(R u98 Z1736 98),Z2745,Z4026⟩,⟨(R u18 Z983 18),(R (R (R u103 Z2009 103) u111 111) u119 119),(R u126 Z2992 126),(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1058,Z2056,Z3085⟩,⟨Z387,Z1239,Z2256,Z3635⟩,⟨Z613,Z1454,Z2594,Z3956⟩,⟨Z818,(R u98 Z1827 98),(R u63 Z2811 63),Z4059⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1103 82),(R u34 Z2125 34),(R (R Z3149 u45 45) u62 62)⟩,⟨(R u77 (R u65 Z443 65) 77),(R u18 Z1293 18),(R u109 (R u77 Z2309 77) 109),Z3823⟩,⟨(R u77 Z658 77),(R u32 Z1514 32),Z2647,Z3978⟩,⟨(R u82 Z902 82),(R u103 Z1894 103),Z2901,Z4119⟩⟩,⟨⟨(R u65 Z221 65),Z1158,Z2170,(R u63 Z3239 63)⟩,⟨Z518,Z1337,Z2368,Z3902⟩,⟨Z724,(R (R u32 Z1627 32) u160 160),(R Z2696 u114 114),Z4008⟩,⟨Z960,(R u98 Z1944 98),(R u123 Z2940 123),Z4155⟩⟩,⟨⟨Z331,(R u32 Z1197 32),(R Z2218 u111 111),Z3328⟩,⟨Z555,(R u32 Z1399 32),Z2479,Z3929⟩,⟨(R u32 Z789 32),(R Z1768 u39 39),(R (R Z2750 u119 119) u125 125),Z4031⟩,⟨(R u82 Z1000 82),Z2028,(R u126 Z3003 126),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1065,Z2067,(R (R Z3093 u59 59) u188 188)⟩,⟨Z400,Z1260,Z2261,Z3642⟩,⟨Z617,(R (R Z1471 u13 13) u157 157),(R (R Z2616 u59 59) u179 179),Z3961⟩,⟨(R Z829 u96 96),(R u98 Z1837 98),(R u63 Z2824 63),Z4063⟩⟩,⟨⟨Z172,(R u82 Z1114 82),(R u34 Z2134 34),(R u126 Z3223 126)⟩,⟨(R u77 (R u65 Z450 65) 77),(R u18 Z1303 18),Z2329,Z3849⟩,⟨(R u109 (R u77 Z664 77) 109),(R u126 Z1545 126),Z2665,Z3983⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128),Z4133⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1177 u95 95) u119 119),(R Z2192 u171 171),(R u63 Z3246 63)⟩,⟨Z531,(R (R Z1363 u59 59) u155 155),(R u126 Z2374 126),Z3912⟩,⟨(R u77 Z761 77),(R (R u32 Z1631 32) u160 160),Z2709,Z4012⟩,⟨Z964,Z1955,(R u123 Z2952 123),Z4160⟩⟩,⟨⟨(R u103 Z335 103),Z1211,Z2229,Z3489⟩,⟨Z560,(R u32 Z1407 32),(R (R Z2486 u111 111) u128 128),Z3935⟩,⟨(R u32 Z793 32),(R u103 Z1779 103),(R Z2778 u62 62),Z4039⟩,⟨(R u82 Z1011 82),(R u103 Z2041 103),(R u127 (R u123 Z3045 123) 127),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1074,(R u109 Z2096 109),(R u123 Z3100 123)⟩,⟨Z404,Z1273,Z2267,Z3697⟩,⟨(R u109 (R u77 Z648 77) 109),(R u77 Z1481 77),Z2624,Z3965⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z2869,Z4091⟩⟩,⟨⟨Z177,Z1126,(R u98 Z2152 98),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z489,(R u82 Z1322 82),(R u109 Z2356 109),Z3868⟩,⟨(R (R Z695 u13 13) u142 142),(R u63 (R u32 Z1560 32) 63),Z2679,Z3991⟩,⟨Z926,(R u34 Z1918 34),Z2917,Z4138⟩⟩,⟨⟨Z287,(R (R Z1181 u95 95) u119 119),Z2198,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z542,Z1369,(R u63 Z2401 63),Z3916⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1668 1) 34),(R Z2724 u181 181),Z4018⟩,⟨Z970,(R u103 Z1997 103),Z2968,Z970⟩⟩,⟨⟨(R u103 Z342 103),Z1218,Z2235,Z3496⟩,⟨Z564,Z1428,Z2511,Z3940⟩,⟨Z804,(R u103 Z1791 103),(R u126 Z2787 126),Z4045⟩,⟨Z1027,(R u103 Z2045 103),(R u127 (R u123 Z3055 123) 127),Z1027⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1051,Z2053,(R u127 (R u123 Z3063 123) 127)⟩,⟨Z347,(R Z1234 u96 96),Z2253,Z3613⟩,⟨Z609,(R Z1446 u96 96),(R u34 (R u18 Z2551 18) 34),Z3950⟩,⟨Z812,(R u34 Z1810 34),(R u126 Z2799 126),Z4054⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1088 18),(R Z2114 u97 97),(R u63 Z3135 63)⟩,⟨(R u65 Z434 65),Z1286,Z2273,Z3794⟩,⟨(R u109 (R u77 Z654 77) 109),(R u32 Z1502 32),Z2636,Z3975⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z1886 109),(R Z2884 u184 184),Z4115⟩⟩,⟨⟨Z194,(R Z1154 u151 151),(R u98 Z2161 98),(R u63 Z3235 63)⟩,⟨(R Z509 u66 66),(R u82 Z1331 82),(R u126 (R u109 Z2363 109) 126),Z3899⟩,⟨Z715,(R u63 Z1572 63),Z2692,Z4003⟩,⟨Z949,(R u98 Z1938 98),(R (R Z2934 u59 59) u185 185),Z4149⟩⟩,⟨⟨Z314,(R u32 Z1191 32),Z2211,Z3318⟩,⟨Z547,(R Z1388 u95 95),(R Z2459 u176 176),Z3923⟩,⟨Z786,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),Z4028⟩,⟨(R u18 Z985 18),(R (R (R u103 Z2010 103) u111 111) u119 119),(R u126 Z2997 126),(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1059,Z2057,Z3086⟩,⟨Z395,Z1247,Z2257,Z3637⟩,⟨Z614,Z1456,Z2600,Z3957⟩,⟨Z821,(R u98 Z1828 98),(R u63 Z2815 63),Z4060⟩⟩,⟨⟨Z139,(R u82 Z1107 82),(R u34 Z2128 34),(R u126 Z3220 126)⟩,⟨(R u65 Z446 65),(R u18 Z1297 18),(R u109 (R u77 Z2311 77) 109),Z3842⟩,⟨(R u109 (R u77 Z659 77) 109),(R u126 Z1533 126),Z2652,Z3979⟩,⟨(R u82 Z903 82),(R u109 Z1898 109),Z2904,Z4120⟩⟩,⟨⟨(R u65 Z227 65),Z1161,Z2172,(R u63 Z3240 63)⟩,⟨Z519,Z1341,(R u126 Z2369 126),Z3904⟩,⟨(R u77 Z751 77),(R (R u32 Z1628 32) u160 160),(R Z2697 u114 114),Z4009⟩,⟨Z961,(R u98 Z1948 98),(R u123 Z2941 123),Z4156⟩⟩,⟨⟨Z332,(R u32 Z1199 32),Z2223,Z3357⟩,⟨Z556,(R u32 Z1400 32),(R (R Z2482 u111 111) u128 128),Z3931⟩,⟨Z790,(R Z1769 u39 39),(R (R Z2752 u119 119) u125 125),Z4032⟩,⟨(R u82 Z1007 82),Z2031,(R u126 Z3004 126),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨Z88,Z1070,(R Z2086 u45 45),(R (R Z3094 u59 59) u188 188)⟩,⟨Z401,Z1262,Z2262,Z3644⟩,⟨(R u77 Z645 77),(R (R Z1473 u13 13) u157 157),(R (R Z2620 u59 59) u179 179),Z3962⟩,⟨Z830,(R u98 Z1838 98),Z2859,Z4081⟩⟩,⟨⟨Z173,(R u82 Z1115 82),(R u98 Z2145 98),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z459,(R u18 Z1306 18),Z2342,Z3854⟩,⟨(R u77 Z665 77),(R u126 Z1546 126),Z2670,Z3984⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1912 34),(R (R Z2910 u119 119) u128 128),Z4135⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R Z1178 u119 119),(R (R Z2193 u59 59) u171 171),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z532,(R (R Z1364 u59 59) u155 155),(R u126 Z2375 126),Z3913⟩,⟨(R (R Z775 u95 95) u111 111),(R (R u32 Z1632 32) u160 160),Z2713,Z4013⟩,⟨Z965,(R u103 Z1985 103),(R u123 Z2954 123),Z4162⟩⟩,⟨⟨(R u103 Z336 103),Z1212,Z2230,Z3491⟩,⟨Z561,(R u32 Z1412 32),(R Z2487 u128 128),Z3936⟩,⟨(R u32 Z794 32),Z1781,(R u126 Z2781 126),Z4041⟩,⟨(R u82 Z1012 82),(R u103 Z2042 103),(R u127 (R u123 Z3049 123) 127),(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1077 18),(R u109 Z2097 109),(R u123 Z3101 123)⟩,⟨Z405,Z1274,Z2268,Z3745⟩,⟨(R u77 Z650 77),(R u77 Z1490 77),(R u123 Z2629 123),Z3967⟩,⟨(R u18 (R u1 Z840 1) 18),Z1850,Z2878,Z4093⟩⟩,⟨⟨Z184,Z1129,(R u98 Z2154 98),(R u126 (R Z3228 u125 125) 126)⟩,⟨Z495,(R u82 Z1323 82),(R u109 Z2357 109),Z3872⟩,⟨(R u77 Z700 77),(R u63 (R u32 Z1562 32) 63),Z2680,Z3995⟩,⟨Z935,(R u34 Z1922 34),Z2918,Z4139⟩⟩,⟨⟨Z288,Z1182,(R u123 Z2199 123),(R u63 Z3272 63)⟩,⟨Z543,(R u123 Z1371 123),Z2435,Z3918⟩,⟨Z781,(R u34 (R u1 Z1669 1) 34),(R Z2726 u181 181),Z4020⟩,⟨(R u18 Z971 18),(R (R (R u103 Z2005 103) u111 111) u119 119),Z2969,(R u18 Z971 18)⟩⟩,⟨⟨Z343,Z1224,Z2240,Z3498⟩,⟨Z565,Z1430,Z2525,Z3942⟩,⟨Z805,(R Z1796 u97 97),(R u126 Z2788 126),Z4046⟩,⟨Z1038,(R u103 Z2046 103),(R u127 (R u123 Z3056 123) 127),Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1052,Z2054,(R u123 Z3068 123)⟩,⟨(R Z374 u136 136),Z1235,Z2254,Z3632⟩,⟨Z610,Z1447,(R u34 (R u18 Z2557 18) 34),Z3952⟩,⟨Z814,(R u34 Z1811 34),(R Z2802 u114 114),Z4056⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1089 18),Z2117,(R u63 Z3137 63)⟩,⟨(R u77 (R u65 Z437 65) 77),Z1287,Z2274,Z3799⟩,⟨(R u77 Z656 77),(R u32 Z1503 32),(R u123 Z2640 123),Z3976⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 (R u103 Z1892 103) 109),Z2897,Z4116⟩⟩,⟨⟨(R u1 Z200 1),(R Z1155 u151 151),(R u98 Z2163 98),(R u63 Z3236 63)⟩,⟨(R Z510 u66 66),(R u82 Z1332 82),(R u126 (R u109 Z2365 109) 126),Z3900⟩,⟨Z716,(R u63 Z1573 63),Z2693,Z4006⟩,⟨Z950,(R u98 Z1942 98),(R (R Z2935 u59 59) u185 185),Z4153⟩⟩,⟨⟨Z317,Z1192,(R u123 Z2212 123),Z3324⟩,⟨Z550,Z1394,(R Z2460 u176 176),Z3924⟩,⟨(R u32 Z787 32),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2748 u119 119) u125 125),Z4029⟩,⟨(R u82 Z997 82),Z2011,(R u126 Z2998 126),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1063,Z2063,Z3091⟩,⟨Z396,Z1248,Z2258,Z3639⟩,⟨Z615,(R Z1469 u157 157),Z2604,Z3958⟩,⟨(R Z824 u96 96),(R u98 Z1829 98),(R u63 Z2817 63),Z4061⟩⟩,⟨⟨Z141,(R u82 Z1109 82),(R u34 Z2131 34),(R u126 Z3221 126)⟩,⟨(R u65 Z447 65),(R u18 Z1299 18),(R u109 (R u77 Z2320 77) 109),Z3847⟩,⟨(R u109 (R u77 Z660 77) 109),(R u126 Z1535 126),Z2654,Z3981⟩,⟨(R u82 Z906 82),Z1905,(R (R Z2906 u119 119) u128 128),Z4121⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z1167,Z2183,(R u63 Z3244 63)⟩,⟨Z522,Z1343,Z2370,Z3907⟩,⟨(R u77 Z752 77),(R (R u32 Z1629 32) u160 160),(R Z2699 u114 114),Z4010⟩,⟨Z962,(R u98 Z1949 98),(R u123 Z2942 123),Z4158⟩⟩,⟨⟨(R u103 Z333 103),(R u32 Z1200 32),Z2224,Z3359⟩,⟨Z557,(R u32 Z1401 32),(R (R Z2484 u111 111) u128 128),Z3932⟩,⟨(R u32 Z791 32),(R u103 Z1777 103),Z2753,Z4034⟩,⟨(R u82 Z1008 82),(R u103 Z2039 103),(R u126 Z3010 126),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1071,(R Z2089 u45 45),(R (R Z3096 u59 59) u188 188)⟩,⟨Z402,Z1267,Z2265,Z3649⟩,⟨(R u77 Z646 77),Z1478,(R u123 Z2622 123),Z3963⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),Z2865,Z4085⟩⟩,⟨⟨Z175,(R u82 Z1120 82),(R u98 Z2148 98),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z486,(R u82 Z1316 82),Z2344,Z3865⟩,⟨Z690,(R Z1547 u96 96),Z2673,Z3985⟩,⟨Z917,(R u34 Z1916 34),(R Z2911 u128 128),Z4136⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R (R Z1179 u95 95) u119 119),(R (R Z2195 u59 59) u171 171),(R u63 Z3269 63)⟩,⟨Z539,(R (R Z1366 u59 59) u155 155),(R u63 Z2388 63),Z3914⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),(R Z2721 u181 181),Z4014⟩,⟨Z966,(R u103 Z1988 103),(R Z2963 u125 125),Z4163⟩⟩,⟨⟨Z340,Z1214,Z2231,Z3493⟩,⟨Z562,(R u32 Z1413 32),Z2488,Z3937⟩,⟨(R u32 Z796 32),(R u103 Z1789 103),Z2782,Z4042⟩,⟨Z1021,(R u103 Z2043 103),(R u127 (R u123 Z3050 123) 127),Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1081 18),(R u109 Z2102 109),(R u123 Z3105 123)⟩,⟨Z406,Z1280,Z2269,Z3756⟩,⟨(R u109 (R u77 Z651 77) 109),(R (R Z1495 u95 95) u125 125),Z2630,Z3970⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,(R Z2880 u184 184),Z4095⟩⟩,⟨⟨Z187,Z1136,(R u98 Z2157 98),(R (R u126 Z3229 126) u128 128)⟩,⟨Z497,(R u82 Z1325 82),(R u126 (R u109 Z2358 109) 126),Z3895⟩,⟨(R u77 Z701 77),(R u63 (R u32 Z1563 32) 63),Z2681,Z3996⟩,⟨Z936,(R u98 Z1932 98),Z2919,Z4143⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1184 32),Z2200,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z544,(R u123 Z1376 123),Z2446,Z3919⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),Z2732,Z4023⟩,⟨(R u18 Z974 18),(R (R u103 Z2006 103) u111 111),(R Z2990 u62 62),(R u18 Z974 18)⟩⟩,⟨⟨(R u103 Z344 103),Z1227,Z2242,Z3517⟩,⟨(R Z588 u140 140),Z1436,(R (R Z2537 u97 97) u114 114),Z3943⟩,⟨Z807,Z1799,(R u126 Z2793 126),Z4047⟩,⟨Z1039,(R u103 Z2047 103),(R u127 (R u123 Z3057 123) 127),Z1039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
