import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2387161 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3441023) (lf 90119) (lf 90119)) (lf 1876137) (lf 680003) (lf 108807751488355205353373736)) (node (node (lf 918828891648401546) (lf 12886237248) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315267629) (lf 99740291233316286277107722) (lf 13872528070710125199448)) (node (node (lf 954862087519248530) (lf 131954281152576) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225475784723) (lf 7852466261) (lf 3162407)) (node (node (lf 85837127663781805736280076) (lf 933989) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115288719541) (lf 12765570287955624935450) (lf 3473751))) (node (node (node (lf 4764852231) (lf 15369109520) (lf 4764852231) (lf 4764852231)) (lf 100617059377319) (lf 1876181) (lf 1630362445917470762)) (node (node (lf 113809185431691) (lf 15436374118) (lf 113809185431691) (lf 113809185431691)) (lf 1360113478899417126) (lf 15906480269) (lf 2007229)) (node (node (lf 47832446984199) (lf 868419) (lf 47832446984199) (lf 47832446984199)) (lf 12416622771) (lf 48934106488855) (lf 3408183)) (node (lf 1288081172622163990) (lf 7084382990303170461848) (lf 6376087639) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 10201284632) (lf 110511187435657) (lf 110511187435657)) (lf 3825606697) (lf 127008023060679) (lf 62129722695729)) (node (node (lf 720655664502898824) (lf 11677728814) (lf 720655664502898824) (lf 720655664502898824)) (lf 62125695688745) (lf 5302198289) (lf 3227907)) (node (node (lf 101715094462613) (lf 13825359950) (lf 101715094462613) (lf 101715094462613)) (lf 1396146674501828646) (lf 1777753) (lf 3277117)) (node (lf 35736342732825) (lf 4094074909) (lf 106994141370980030466244642) (lf 3342697))) (node (node (node (lf 11476787339) (lf 113260167282716) (lf 11476787339) (lf 11476787339)) (lf 3154485291) (lf 14564270279) (lf 1666395641519685682)) (node (node (lf 10403111059) (lf 15369420854) (lf 10403111059) (lf 10403111059)) (lf 106114751783057) (lf 63227623530515) (lf 3277079)) (node (node (lf 237595) (lf 16107044954) (lf 237595) (lf 237595)) (lf 35737953558569) (lf 136903762043093) (lf 3342663)) (node (lf 319523) (lf 11806492703664571351088) (lf 1612345848116068390) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 83572547584016) (lf 1335431) (lf 1335431)) (lf 1026919682631073954) (lf 1728707) (lf 136904835915977)) (node (node (lf 25839664226315) (lf 13825064995) (lf 25839664226315) (lf 25839664226315)) (lf 15906218155) (lf 113263322349706) (lf 136905641238745)) (node (node (lf 47830433718291) (lf 13826023502) (lf 47830433718291) (lf 47830433718291)) (lf 92487031301390908245950482) (lf 14832804051) (lf 3309867)) (node (node (lf 121506572181645) (lf 15435907174) (lf 121506572181645) (lf 121506572181645)) (lf 106115288719513) (lf 53332555817037) (lf 3211609))) (node (node (node (lf 13355786375) (lf 9664610320) (lf 13355786375) (lf 13355786375)) (lf 100617059360903) (lf 56630151028807) (lf 62129722712141)) (node (node (lf 113811198697611) (lf 16107462768) (lf 113811198697611) (lf 113811198697611)) (lf 97318524510375) (lf 5302214671) (lf 16443613373)) (node (node (lf 100615582834823) (lf 933955) (lf 100615582834823) (lf 100615582834823)) (lf 12685090997) (lf 12617996333166656798742) (lf 3522871)) (node (lf 1318945) (lf 4094058523) (lf 778327) (lf 3162467))) (node (node (node (lf 1138699) (lf 126454038577176) (lf 1138699) (lf 1138699)) (lf 11879653543) (lf 127007486173319) (lf 13577380161132188991536)) (node (node (lf 792721505079361672) (lf 11677810734) (lf 792721505079361672) (lf 792721505079361672)) (lf 62126769446957) (lf 7584096333) (lf 3350935)) (node (node (lf 119307280507017) (lf 14362124374) (lf 119307280507017) (lf 119307280507017)) (lf 101717107859607) (lf 66526963769431) (lf 3440961)) (node (lf 53328528744465) (lf 12953559221) (lf 827491) (lf 3506539))) (node (node (node (lf 13624500363) (lf 10469810204) (lf 13624500363) (lf 13624500363)) (lf 7181033515) (lf 14564270217) (lf 66528306159669)) (node (node (lf 14161240211) (lf 12214747190) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 63228026183699) (lf 3408159)) (node (node (lf 221203) (lf 1876064) (lf 221203) (lf 221203)) (lf 66524279136297) (lf 136903762043033) (lf 3342667)) (node (lf 1368227) (lf 106115557171377) (lf 127558852821158) (lf 3309941)))) (node (node (node (node (lf 1597579) (lf 100065222246416) (lf 1597579) (lf 1597579)) (lf 56628540153895) (lf 11953940565911115726914) (lf 132506789159081)) (node (node (lf 43433863553039) (lf 737315) (lf 43433863553039) (lf 43433863553039)) (lf 12684992653) (lf 7315497035) (lf 136905574121688)) (node (node (lf 47830433718279) (lf 1597530) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 16443449557) (lf 3457327)) (node (node (lf 8117414157133615939732) (lf 16107044970) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297241) (lf 53332555702301) (lf 3473755))) (node (node (node (lf 11208417415) (lf 10939990040) (lf 11208417415) (lf 11208417415)) (lf 6715398561535624495238) (lf 56630151012359) (lf 16175177933)) (node (node (lf 1187857) (lf 16644333688) (lf 1187857) (lf 1187857)) (lf 792729753094504590) (lf 13893189830) (lf 8658034785)) (node (node (lf 118209782145159) (lf 117661569302606) (lf 118209782145159) (lf 118209782145159)) (lf 16443220149) (lf 119311441649815) (lf 3359035)) (node (lf 6509830173) (lf 172627352502314) (lf 8657838173) (lf 3424615))) (node (node (node (lf 2885902347) (lf 136349643374616) (lf 2885902347) (lf 2885902347)) (lf 12416589993) (lf 8486466154191170060422) (lf 16175169712)) (node (node (lf 3422740499) (lf 105565330604086) (lf 3422740499) (lf 3422740499)) (lf 91882494582086001678942224) (lf 6510157841) (lf 3547567)) (node (node (lf 119309428007049) (lf 131955757547606) (lf 119309428007049) (lf 119309428007049)) (lf 101167352135830) (lf 66526963769429) (lf 3178821)) (node (lf 88521223381137) (lf 12685058205) (lf 1876195) (lf 3309933))) (node (node (node (lf 86321394720907) (lf 131951865233436) (lf 86321394720907) (lf 86321394720907)) (lf 96218878664843) (lf 50033081294923) (lf 16712114357)) (node (node (lf 10182981059645553156114) (lf 113262583201856) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030800529) (lf 118211795902611) (lf 3522847)) (node (node (lf 745499) (lf 933984) (lf 745499) (lf 745499)) (lf 66524279119897) (lf 977398781112287384) (lf 3178833)) (node (lf 434217) (lf 869298094524989600) (lf 62129454243913) (lf 3424633)))) (node (node (node (node (lf 1105927) (lf 113259361976336) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 1745097) (lf 59930565173291)) (node (node (lf 5301723143) (lf 1876003) (lf 5301723143) (lf 5301723143)) (lf 1433647) (lf 14832738507) (lf 136904768684216)) (node (node (lf 47832446984211) (lf 1597541) (lf 47832446984211) (lf 47832446984211)) (lf 4094107701) (lf 9003002018649834406036) (lf 3211569)) (node (node (lf 2214813719) (lf 136355548954736) (lf 2214813719) (lf 2214813719)) (lf 106115288604825) (lf 14832738461) (lf 3195229))) (node (node (node (lf 9740205152083120300038) (lf 10201096216) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1384489) (lf 98531217821732469624815622) (lf 1080994217999302828)) (node (node (lf 97316511015049) (lf 13087653934) (lf 97316511015049) (lf 97316511015049)) (lf 1450033) (lf 113813011087502) (lf 8657838145)) (node (node (lf 1253401) (lf 15369617486) (lf 1253401) (lf 1253401)) (lf 31339772796967) (lf 118761685926038) (lf 3506491)) (node (lf 4362346513) (lf 1548349) (lf 1859683) (lf 3178857))) (node (node (node (lf 10403029131) (lf 100066027552796) (lf 10403029131) (lf 10403029131)) (lf 15637881001) (lf 7047028807) (lf 64329148424243)) (node (node (lf 10134659219) (lf 117659958689846) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 1728595) (lf 3244303)) (node (node (lf 7969822186296669536392) (lf 827482) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 53332287234073) (lf 3293509)) (node (lf 88521156264080) (lf 35738222010401) (lf 1892455) (lf 3457393))) (node (node (node (lf 112711552835723) (lf 11678277678) (lf 112711552835723) (lf 112711552835723)) (lf 3288703019) (lf 58829174300683) (lf 66528306077785)) (node (node (lf 117108525703317) (lf 12885729344) (lf 117108525703317) (lf 117108525703317)) (lf 8855234388183685070992) (lf 1744981) (lf 3227941)) (node (node (lf 10470252682) (lf 868453) (lf 10470252682) (lf 10470252682)) (lf 66524279021593) (lf 51133398212635) (lf 3293523)) (node (lf 1417379) (lf 106115221553312) (lf 66528037642313) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3473791) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482925) (lf 811075) (lf 136905372803303)) (node (node (lf 918828892453707914) (lf 1597475) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315365933) (lf 113813212455051) (lf 13872528070710125199416)) (node (node (lf 1237015) (lf 12885835840) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 7852499029) (lf 3211559)) (node (node (lf 86322065875085) (lf 1876082) (lf 86322065875085) (lf 86322065875085)) (lf 101717107974297) (lf 12765570287405265141786) (lf 3490135))) (node (node (node (lf 2617434119) (lf 126453501706256) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 1026937276964864194) (lf 1630362445917274154)) (node (node (lf 96216999387271) (lf 868387) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899417102) (lf 1062970472097464460) (lf 1941725)) (node (node (lf 84023517546404981246148614) (lf 1597546) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12685058227) (lf 47834326425623) (lf 3424567)) (node (lf 1288081172622163982) (lf 9150418326558640242840) (lf 6376087631) (lf 3375457))) (node (node (node (lf 110512261177481) (lf 10201333784) (lf 110512261177481) (lf 110512261177481)) (lf 3288670217) (lf 118210990497927) (lf 7584194609)) (node (node (lf 792713258540826760) (lf 11677769774) (lf 792713258540826760) (lf 792713258540826760)) (lf 35737416622097) (lf 7584096335) (lf 3260675)) (node (node (lf 119307280507029) (lf 136353267253326) (lf 119307280507029) (lf 119307280507029)) (lf 1396146674501828630) (lf 53332287348821) (lf 3309885)) (node (lf 53328528777241) (lf 4094009373) (lf 1035953273856082082) (lf 3391851))) (node (node (node (lf 13624270987) (lf 117658213859356) (lf 13624270987) (lf 13624270987)) (lf 58827026571307) (lf 15638012103) (lf 1666395090623021106)) (node (node (lf 12013723795) (lf 126456051843126) (lf 12013723795) (lf 12013723795)) (lf 132504104607919) (lf 63228026216531) (lf 3490073)) (node (node (lf 6107144219) (lf 933978) (lf 6107144219) (lf 6107144219)) (lf 35737953558553) (lf 119311441764505) (lf 3162443)) (node (lf 352291) (lf 11806492703664571351072) (lf 1612345298024710182) (lf 3178869)))) (node (node (node (node (lf 1597575) (lf 85771570872336) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 1859779) (lf 136904835915945)) (node (node (lf 1140973575) (lf 13825761358) (lf 1140973575) (lf 1140973575)) (lf 12685025453) (lf 1679437) (lf 136905641238713)) (node (node (lf 1677910023) (lf 14362001475) (lf 1677910023) (lf 1677910023)) (lf 100617462112403) (lf 16443416787) (lf 3359023)) (node (node (lf 121508719730837) (lf 131956831289446) (lf 121508719730837) (lf 121508719730837)) (lf 136902151184567) (lf 53332555816989) (lf 3359067))) (node (node (node (lf 10134610055) (lf 136349106503696) (lf 10134610055) (lf 10134610055)) (lf 127005875364007) (lf 56630687899719) (lf 62129722712109)) (node (node (lf 113811198697607) (lf 933923) (lf 113811198697607) (lf 113811198697607)) (lf 97318524510351) (lf 5302181903) (lf 134156258083004)) (node (node (lf 118207768879239) (lf 1597554) (lf 118207768879239) (lf 118207768879239)) (lf 12416622741) (lf 12617996332616565440534) (lf 3277113)) (node (lf 2214830105) (lf 4093992987) (lf 778319) (lf 3309923))) (node (node (node (lf 1812062219) (lf 10201415704) (lf 1812062219) (lf 1812062219)) (lf 12416524455) (lf 127008023044231) (lf 132507057856689)) (node (node (lf 1204243) (lf 131953073193006) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 6510190609) (lf 3449251)) (node (node (lf 119307817394325) (lf 15369683030) (lf 119307817394325) (lf 119307817394325)) (lf 100617327796375) (lf 53332287348761) (lf 3506497)) (node (lf 53330676293657) (lf 106115557073053) (lf 860261) (lf 3539307))) (node (node (node (lf 7453250302387237781643) (lf 15369207836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 58827026554891) (lf 15638012041) (lf 13724904574675183108148)) (node (node (lf 14161436819) (lf 136351656640566) (lf 14161436819) (lf 14161436819)) (lf 132503030833297) (lf 102157552558725185994768402) (lf 3440927)) (node (node (lf 6107127827) (lf 15435874400) (lf 6107127827) (lf 6107127827)) (lf 66524279136281) (lf 136903762026649) (lf 3440975)) (node (lf 1400995) (lf 106115557171361) (lf 127008761233574) (lf 3342709)))) (node (node (node (node (lf 1335443) (lf 105562780467216) (lf 1335443) (lf 1335443)) (lf 30239724199943) (lf 1646787) (lf 8855486620552901755048)) (node (node (lf 3154239499) (lf 1335386) (lf 3154239499) (lf 3154239499)) (lf 15906349229) (lf 761933) (lf 136905574121656)) (node (node (lf 47832447000599) (lf 786499) (lf 47832447000599) (lf 47832447000599)) (lf 3825639475) (lf 14564368533) (lf 3506479)) (node (node (lf 8117414157133615939724) (lf 933994) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288703129) (lf 12839352759550854397980) (lf 3490139))) (node (node (node (lf 13355901063) (lf 95667712540696) (lf 13355901063) (lf 13355901063)) (lf 8486322024707362447522) (lf 56630687883271) (lf 16175177901)) (node (node (lf 3288473615) (lf 100067235512366) (lf 3288473615) (lf 3288473615)) (lf 96768768688270) (lf 113813011087502) (lf 8658034753)) (node (node (lf 819738705199775878) (lf 13825163342) (lf 819738705199775878) (lf 819738705199775878)) (lf 16443154581) (lf 118211661586583) (lf 3391803)) (node (lf 2214797329) (lf 172627352502298) (lf 6510321697) (lf 3457383))) (node (node (node (lf 5033385995) (lf 10469269532) (lf 5033385995) (lf 5033385995)) (lf 11879653513) (lf 1646665) (lf 16175136944)) (node (node (lf 5570224147) (lf 12214362166) (lf 5570224147) (lf 5570224147)) (lf 91882494649641645356941328) (lf 7583899665) (lf 3383707)) (node (node (lf 6789122479188201341064) (lf 14362230870) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828762948696850582) (lf 53332287332377) (lf 3195205)) (node (lf 106113677893785) (lf 12684992669) (lf 1908965) (lf 3342701))) (node (node (node (lf 112709673787531) (lf 10469916700) (lf 112709673787531) (lf 112709673787531)) (lf 95669055742114) (lf 58829979623499) (lf 16443416757)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607889) (lf 117661972979906) (lf 3277089)) (node (node (lf 6107127827) (lf 16643981408) (lf 6107127827) (lf 6107127827)) (lf 35737953443865) (lf 1117012018828214424) (lf 3244369)) (node (lf 827433) (lf 106115490054320) (lf 62129454243881) (lf 3449251)))) (node (node (node (node (lf 1006706695) (lf 117657408552976) (lf 1006706695) (lf 1006706695)) (lf 88858040197222780681601030) (lf 1876169) (lf 59930564976683)) (node (node (lf 5301985295) (lf 1335397) (lf 5301985295) (lf 5301985295)) (lf 26941189349415) (lf 15906480331) (lf 1121530463204868280)) (node (node (lf 3691175943) (lf 1876163) (lf 3691175943) (lf 3691175943)) (lf 7852204085) (lf 1761367) (lf 3162419)) (node (node (lf 2214813711) (lf 16643981426) (lf 2214813711) (lf 2214813711)) (lf 136902151184553) (lf 6510338139) (lf 3244381))) (node (node (node (lf 84122371432583) (lf 13087473688) (lf 84122371432583) (lf 84122371432583)) (lf 3288670247) (lf 118211393167559) (lf 1974385)) (node (node (lf 97317584773263) (lf 113261375242286) (lf 97317584773263) (lf 97317584773263)) (lf 35737416622125) (lf 6510207053) (lf 3162371)) (node (node (lf 84628054252200188107210772) (lf 126457662455886) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772796951) (lf 972895731106496662) (lf 3522875)) (node (lf 6509830161) (lf 4362575925) (lf 63229100089443) (lf 3211625))) (node (node (node (lf 11476770955) (lf 105563585773596) (lf 11476770955) (lf 11476770955)) (lf 15637749897) (lf 729161) (lf 63228563054643)) (node (node (lf 10403094675) (lf 12214550582) (lf 10403094675) (lf 10403094675)) (lf 106114751783081) (lf 50033618231379) (lf 3227925)) (node (node (lf 7969822190145161576584) (lf 1876058) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558581) (lf 66526963769369) (lf 3342661)) (node (lf 105563922071704) (lf 35738221944865) (lf 56631493189671) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 12214255651) (lf 95118293082253) (lf 95118293082253)) (lf 4094009387) (lf 58829979607051) (lf 66528306077753)) (node (node (lf 117110136348821) (lf 15369502784) (lf 117110136348821) (lf 117110136348821)) (lf 1466419) (lf 5973385299) (lf 3260709)) (node (node (lf 10403070090) (lf 1876074) (lf 10403070090) (lf 10403070090)) (lf 94298575369917379513745432) (lf 50033349713947) (lf 3342675)) (node (lf 1482915) (lf 1597507) (lf 66528037642281) (lf 3359103))))) (node (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (lf 1876141) (lf 1630403) (lf 132506789404873)) (node (node (lf 1171471) (lf 1335363) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 927853687049044106) (lf 13872528070710125068344)) (node (node (lf 1677910035) (lf 136352327729216) (lf 1677910035) (lf 1677910035)) (lf 7717969971) (lf 6241820693) (lf 3309863)) (node (node (lf 103914386186389) (lf 16643981413) (lf 103914386186389) (lf 103914386186389)) (lf 136901614297269) (lf 1810525) (lf 3539287))) (node (node (node (lf 4764917767) (lf 9664544784) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 1630279) (lf 1630361895557480490)) (node (node (lf 113809185431687) (lf 1335402) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899384334) (lf 1695823) (lf 1941693)) (node (node (lf 100615582834835) (lf 16107044931) (lf 100615582834835) (lf 100615582834835)) (lf 12148170901) (lf 12617996333166656897094) (lf 3473719)) (node (lf 1288081172622131214) (lf 9150449853405299277976) (lf 778331) (lf 3490145))) (node (node (node (lf 900812294115631238) (lf 10201374744) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046832169) (lf 127008023109831) (lf 70926084153393)) (node (node (lf 792721505079378060) (lf 15369355310) (lf 792721505079378060) (lf 792721505079378060)) (lf 62126769446959) (lf 6510206993) (lf 3293443)) (node (node (lf 119307817394327) (lf 14362034262) (lf 119307817394327) (lf 119307817394327)) (lf 1396146674501730326) (lf 66526426882133) (lf 3350935)) (node (lf 53328528777233) (lf 11658630518499183001628) (lf 125359560868002) (lf 3441003))) (node (node (node (lf 11476885643) (lf 10469720092) (lf 11476885643) (lf 11476885643)) (lf 7181017131) (lf 13490512009) (lf 2007157)) (node (node (lf 14161207443) (lf 12214681654) (lf 14161207443) (lf 14161207443)) (lf 132503030849681) (lf 50033618214931) (lf 3522845)) (node (node (lf 1946378259) (lf 16643981402) (lf 1946378259) (lf 1946378259)) (lf 66524816023607) (lf 136903762043081) (lf 3244363)) (node (lf 417827) (lf 11806492703664571285536) (lf 128108608413863) (lf 3228021)))) (node (node (node (node (lf 1204363) (lf 10939924496) (lf 1204363) (lf 1204363)) (lf 30239724216359) (lf 696393) (lf 136905372803273)) (node (node (lf 3154255887) (lf 14362001443) (lf 3154255887) (lf 3154255887)) (lf 11879686285) (lf 630859) (lf 136905641107641)) (node (node (lf 3691192343) (lf 14362894422) (lf 3691192343) (lf 3691192343)) (lf 98968060313746) (lf 14295916693) (lf 3408175)) (node (node (lf 6936696433977169445004) (lf 15435972710) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107875993) (lf 51133398229021) (lf 3391835))) (node (node (node (lf 11208351879) (lf 85772107743256) (lf 11208351879) (lf 11208351879)) (lf 127005338427527) (lf 56630687948871) (lf 13429720636300764741676)) (node (node (lf 783705509597364358) (lf 1335410) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524477583) (lf 43435743043599) (lf 25636634718)) (node (node (lf 118209782161559) (lf 16643981379) (lf 118209782161559) (lf 118209782161559)) (lf 16443187381) (lf 119311441748167) (lf 3309881)) (node (lf 2214830097) (lf 3422904347) (lf 6510321753) (lf 3342691))) (node (node (node (lf 2885804043) (lf 131951596797976) (lf 2885804043) (lf 2885804043)) (lf 11342766217) (lf 7896134315035445444742) (lf 16175169768)) (node (node (lf 1812111379) (lf 11677876270) (lf 1812111379) (lf 1812111379)) (lf 62126769446953) (lf 7583932433) (lf 3482023)) (node (node (lf 101715094446217) (lf 126458199326806) (lf 101715094446217) (lf 101715094446217)) (lf 828762948696850582) (lf 66526426882121) (lf 3522881)) (node (lf 53330676293649) (lf 12953559213) (lf 893029) (lf 3178861))) (node (node (node (lf 15944059559947) (lf 126454307012636) (lf 15944059559947) (lf 15944059559947)) (lf 7181000715) (lf 1044953874296258696) (lf 13724918087123332661300)) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751733905) (lf 102158438002440724053245970) (lf 3473695)) (node (node (lf 221195) (lf 868448) (lf 221195) (lf 221195)) (lf 35737953542169) (lf 136903761928345) (lf 3457359)) (node (lf 1466531) (lf 106115557105825) (lf 1908841) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 9664225296) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 1745091) (lf 9150634525732254580904)) (node (node (lf 5301723147) (lf 786467) (lf 5301723147) (lf 5301723147)) (lf 15906218125) (lf 893005) (lf 136905573990584)) (node (node (lf 3691175955) (lf 1597536) (lf 3691175955) (lf 3691175955)) (lf 4094074931) (lf 14832803989) (lf 3522863)) (node (node (lf 8117414155484147122316) (lf 16643981418) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136902151184565) (lf 12839366271999003951132) (lf 3539291))) (node (node (node (lf 13356032135) (lf 100065759117336) (lf 13356032135) (lf 13356032135)) (lf 8486285992611741450374) (lf 98530627489893313900199942) (lf 132507057627309)) (node (node (lf 79724190736521) (lf 105564793733166) (lf 79724190736521) (lf 79724190736521)) (lf 96768768655502) (lf 13893189774) (lf 8657969249)) (node (node (lf 963853893275631750) (lf 13825212494) (lf 963853893275631750) (lf 963853893275631750)) (lf 9002857885867424759956) (lf 118761685926086) (lf 3440955)) (node (lf 4362346521) (lf 172627352436762) (lf 6510288929) (lf 3506535))) (node (node (node (lf 5033517067) (lf 10940022812) (lf 5033517067) (lf 5033517067)) (lf 15637815465) (lf 598087) (lf 132506990739632)) (node (node (lf 3422773267) (lf 13087719478) (lf 3422773267) (lf 3422773267)) (lf 106114751783085) (lf 7584096273) (lf 3227913)) (node (node (lf 7969714099905612644488) (lf 136353804124246) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167352037526) (lf 66526426865689) (lf 3227973)) (node (lf 106113677893777) (lf 1581121) (lf 1941733) (lf 3285391))) (node (node (node (lf 95118293049483) (lf 136349911810076) (lf 95118293049483) (lf 95118293049483)) (lf 94569476931722) (lf 58829979639883) (lf 1117027413064843444)) (node (node (lf 117108257235091) (lf 12885639232) (lf 117108257235091) (lf 117108257235091)) (lf 7084346957107568115856) (lf 963886882651390098) (lf 3178789)) (node (node (lf 6107127819) (lf 15435874405) (lf 6107127819) (lf 6107127819)) (lf 66524816023593) (lf 51133398278219) (lf 3162451)) (node (lf 10773348927599370633250) (lf 106115490054304) (lf 66527500755017) (lf 3187075)))) (node (node (node (node (lf 1543626759) (lf 9664413712) (lf 1543626759) (lf 1543626759)) (lf 88859811084653856798556166) (lf 1745101) (lf 58830516477995)) (node (node (lf 81605370723237347941498886) (lf 1876131) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 26941189316623) (lf 13758980237) (lf 2007277)) (node (node (lf 5838659591) (lf 15435874371) (lf 5838659591) (lf 5838659591)) (lf 4094074901) (lf 48934106587207) (lf 3309875)) (node (lf 2214780943) (lf 136902151184537) (lf 6510338135) (lf 3277149))) (node (node (node (lf 92919001325703) (lf 113259898847256) (lf 92919001325703) (lf 92919001325703)) (lf 3825541159) (lf 127007486189767) (lf 70926084186217)) (node (node (lf 97316510998665) (lf 117659421818926) (lf 97316510998665) (lf 97316510998665)) (lf 26941189365777) (lf 7583948877) (lf 3187075)) (node (node (lf 84628054252200188107210760) (lf 13825294414) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772698647) (lf 118761685827734) (lf 3178813)) (node (lf 6510092321) (lf 4362575917) (lf 106993846205060452603936802) (lf 3260777))) (node (node (node (lf 13624254603) (lf 10469531676) (lf 13624254603) (lf 13624254603)) (lf 8560118009301034123400) (lf 860233) (lf 1666395641519816786)) (node (node (lf 12013707411) (lf 12214599734) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 63227757764691) (lf 3162391)) (node (node (lf 7969822190145161560200) (lf 15435874394) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813337) (lf 66526426767385) (lf 3162439)) (node (lf 105563922038928) (lf 35737953509409) (lf 1612345848116297798) (lf 3539313))) (node (node (node (lf 112710479126669) (lf 12215148598) (lf 112710479126669) (lf 112710479126669)) (lf 7315234859) (lf 99739700883462732043010058) (lf 66528305946681)) (node (node (lf 954848893111279762) (lf 126456722931776) (lf 954848893111279762) (lf 954848893111279762)) (lf 3691421747) (lf 6241820755) (lf 3309861)) (node (node (lf 1286173) (lf 16107044965) (lf 1286173) (lf 1286173)) (lf 94300641405253634983526424) (lf 12765570287955625001034) (lf 3408215)) (node (lf 1417385) (lf 581699) (lf 108807456308923179341512744) (lf 3383707))))) (node (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (lf 1876149) (lf 1663171) (lf 132506789404841)) (node (node (lf 1140973579) (lf 1597603) (lf 1140973579) (lf 1140973579)) (lf 12684992683) (lf 112163810721930) (lf 13872528070709319761976)) (node (node (lf 30238247673875) (lf 13825065027) (lf 30238247673875) (lf 30238247673875)) (lf 7717937171) (lf 14564368595) (lf 3244331)) (node (node (lf 103914386137229) (lf 16644874360) (lf 103914386137229) (lf 103914386137229)) (lf 106115288719529) (lf 53332555817045) (lf 3178841))) (node (node (node (lf 4765048839) (lf 131951059927056) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 47834058006599) (lf 1941613)) (node (node (lf 113811198713999) (lf 16107044899) (lf 113811198713999) (lf 113811198713999)) (lf 1360112928808026126) (lf 5302214727) (lf 1810621)) (node (node (lf 118207768879251) (lf 16107724912) (lf 118207768879251) (lf 118207768879251)) (lf 16443154611) (lf 12617996333166656897046) (lf 3506487)) (node (lf 1288081172219478030) (lf 4094058539) (lf 6376054863) (lf 3514795))) (node (node (node (lf 900812294652502150) (lf 15369175064) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046897705) (lf 118211393151111) (lf 7584161841)) (node (node (lf 792721505079378056) (lf 126455514972206) (lf 792721505079378056) (lf 792721505079378056)) (lf 62125695688721) (lf 7583948817) (lf 3326211)) (node (node (lf 101715094462601) (lf 14362083414) (lf 101715094462601) (lf 101715094462601)) (lf 1396146124410372118) (lf 53332287348809) (lf 3375425)) (node (lf 53330676293661) (lf 106115557138589) (lf 1876069) (lf 3457387))) (node (node (node (lf 13624369291) (lf 10469769244) (lf 13624369291) (lf 13624369291)) (lf 3154468875) (lf 15638143177) (lf 66528306159701)) (node (node (lf 12013756563) (lf 131953610063926) (lf 12013756563) (lf 12013756563)) (lf 106114751766673) (lf 63227757748243) (lf 3359007)) (node (node (lf 6107144219) (lf 827488) (lf 6107144219) (lf 6107144219)) (lf 31339772715033) (lf 119311441666201) (lf 3293515)) (node (lf 811043) (lf 11806492703664302850080) (lf 127558852821190) (lf 3277173)))) (node (node (node (node (lf 1335435) (lf 95667175669776) (lf 1335435) (lf 1335435)) (lf 56628003282983) (lf 696397) (lf 136905372803241)) (node (node (lf 5301739535) (lf 14362632278) (lf 5301739535) (lf 5301739535)) (lf 15906250925) (lf 6241755211) (lf 136904835801273)) (node (node (lf 5838675991) (lf 737347) (lf 5838675991) (lf 5838675991)) (lf 100067571941522) (lf 14832836821) (lf 3440943)) (node (node (lf 8117288054694580748428) (lf 136354877866086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136901614297257) (lf 53332555767837) (lf 3440987))) (node (node (node (lf 13355835527) (lf 10200834072) (lf 13355835527) (lf 13355835527)) (lf 127005875298439) (lf 47834057990151) (lf 13429734148748914294828)) (node (node (lf 927837190347636870) (lf 16643981347) (lf 927837190347636870) (lf 927837190347636870)) (lf 96768768688294) (lf 12322848423038629232654) (lf 8658034801)) (node (node (lf 118209782145171) (lf 16644595832) (lf 118209782145171) (lf 118209782145171)) (lf 12685058197) (lf 119311441748119) (lf 3326265)) (node (lf 4362346525) (lf 1414163271698956314) (lf 53332555800609) (lf 3408231))) (node (node (node (lf 5033287691) (lf 10201481240) (lf 5033287691) (lf 5033287691)) (lf 15637749927) (lf 8486430125394151096454) (lf 132506990739632)) (node (node (lf 1812127763) (lf 136351119769646) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 7584096329) (lf 3514795)) (node (node (lf 119307280490633) (lf 14362165334) (lf 119307280490633) (lf 119307280490633)) (lf 101167352135846) (lf 66526426882073) (lf 3547567)) (node (lf 87046201075363972785569808) (lf 12953559197) (lf 958565) (lf 3244397))) (node (node (node (lf 24740957921293) (lf 10469851164) (lf 24740957921293) (lf 24740957921293)) (lf 90068884478223274941366282) (lf 1663051) (lf 16712114389)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 102158438020455122562727954) (lf 3490079)) (node (node (lf 6107127819) (lf 16107044960) (lf 6107127819) (lf 6107127819)) (lf 66524816023605) (lf 1117012018962530504) (lf 3490127)) (node (lf 1859747) (lf 106115288670369) (lf 66528037642343) (lf 3375481)))) (node (node (node (node (lf 873787397950750854) (lf 13087408144) (lf 873787397950750854) (lf 873787397950750854)) (lf 56628003266567) (lf 1679561) (lf 9150666052578913616040)) (node (node (lf 3154239495) (lf 1335392) (lf 3154239495) (lf 3154239495)) (lf 8707709976289488486540) (lf 7315628109) (lf 1121530463204868280)) (node (node (lf 5838659603) (lf 1876035) (lf 5838659603) (lf 5838659603)) (lf 7852171315) (lf 16443416725) (lf 3178801)) (node (node (lf 8117414157133615890572) (lf 16107061360) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136901614280857) (lf 14832803997) (lf 3178845))) (node (node (node (lf 7305658333200028598407) (lf 105563317338136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486322021408760414342) (lf 98531217785703672605851654) (lf 15906480301)) (node (node (lf 97316511015053) (lf 11677491246) (lf 97316511015053) (lf 97316511015053)) (lf 96218677297294) (lf 13893157006) (lf 8657969217)) (node (node (lf 963870385950048390) (lf 13825253454) (lf 963870385950048390) (lf 963870385950048390)) (lf 1499191) (lf 972895731106496662) (lf 3473723)) (node (lf 6509830169) (lf 172626681348122) (lf 106390194929471084095537184) (lf 3539303))) (node (node (node (lf 9597722763) (lf 95667980976156) (lf 9597722763) (lf 9597722763)) (lf 12416524425) (lf 5973286983) (lf 64329148555347)) (node (node (lf 5570256915) (lf 113261912113206) (lf 5570256915) (lf 5570256915)) (lf 97318524526737) (lf 12396716463577138528272) (lf 3162383)) (node (node (lf 7969822190145161576596) (lf 786522) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 100617260679318) (lf 66526963769417) (lf 3260741)) (node (lf 106113677861009) (lf 35738222010417) (lf 2007269) (lf 3375473))) (node (node (node (lf 112710479093899) (lf 11677319203) (lf 112710479093899) (lf 112710479093899)) (lf 1417261) (lf 50033081278475) (lf 2039929)) (node (node (lf 99516339658901) (lf 12885688384) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497320616) (lf 116562394103954) (lf 3195173)) (node (node (lf 10470252690) (lf 15436914790) (lf 10470252690) (lf 10470252690)) (lf 66524816023577) (lf 51133398278171) (lf 3277139)) (node (lf 1384611) (lf 106115489988768) (lf 66527500754985) (lf 3219847)))) (node (node (node (node (lf 2617368583) (lf 9664462864) (lf 2617368583) (lf 2617368583)) (lf 88859811120682653817520134) (lf 1876173) (lf 1630362445917470794)) (node (node (lf 96216999387275) (lf 15435874339) (lf 96216999387275) (lf 96216999387275)) (lf 25841409253391) (lf 15906611405) (lf 2007261)) (node (node (lf 5838921751) (lf 15436636262) (lf 5838921751) (lf 5838921751)) (lf 7852236853) (lf 48934106587159) (lf 3359031)) (node (lf 1812127759) (lf 136901614182553) (lf 794719) (lf 3293533))) (node (node (node (lf 92919001391241) (lf 117657945423896) (lf 92919001391241) (lf 92919001391241)) (lf 7046766631) (lf 113812943986823) (lf 7584194665)) (node (node (lf 6493974569610265067656) (lf 11677679662) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622121) (lf 6510207049) (lf 3195139)) (node (node (lf 84122774184073) (lf 131955220676686) (lf 84122774184073) (lf 84122774184073)) (lf 30239992635415) (lf 118211594469526) (lf 3244349)) (node (lf 18143888220177) (lf 4362575901) (lf 106994141352965631956762658) (lf 3309929))) (node (node (node (lf 10403045515) (lf 13087506460) (lf 10403045515) (lf 10403045515)) (lf 1400875) (lf 598025) (lf 1666395641519816754)) (node (node (lf 14161191059) (lf 12214640694) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 63228026200147) (lf 3211543)) (node (node (lf 1269787) (lf 868442) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 103972048106303450790821912) (lf 3211591)) (node (lf 1335331) (lf 11806208974138999439392) (lf 1612345848116297766) (lf 3391859))) (node (node (node (lf 112711552966797) (lf 12885426211) (lf 112711552966797) (lf 112711552966797)) (lf 4094042157) (lf 99740291179273090748661770) (lf 66527500640313)) (node (node (lf 954862087250813074) (lf 12885770304) (lf 954862087250813074) (lf 954862087250813074)) (lf 7717953587) (lf 7852433491) (lf 3326245)) (node (node (lf 51129237069845) (lf 16108003440) (lf 51129237069845) (lf 51129237069845)) (lf 94300641436780481642561560) (lf 12765570287955625000986) (lf 3424599)) (node (lf 1482921) (lf 614467) (lf 108807751456828358694338600) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x267640f82c71181 0x250a316c5cd0c59 0x100c2ee499f8986 0x79c2ef49a187fa) (w 0x23415149a383c2 0x1b9e3fe86e6934b 0x1fcc38749a78e8e 0xa844d5c7b11353)) (q (w 0x25ac2f78972935b 0x26c62ad8848935f 0x21324d9c7fd0e8d 0x26d64cc896f0ab6) (w 0x6f44dbc1710341 0x1d324dcc9650b36 0x26c44b5474d8da2 0x1b3c3a549b1931e))) (q (q (w 0x1fc24ddc6ef07ce 0x1d263a487f18fe6 0x12da4dec3e70d06 0x159c21149bf8056) (w 0x1c2e3fe870a9383 0x25724e1c5ef0d01 0x1b9c3d149c582e2 0x1b4c3fd86ac938f)) (q (w 0x27263fe87ee8da7 0x1fea4e5c0850969 0x1ab43d189cd8ffa 0x1cc63fe8730939f) (w 0x262c4e8c4d51045 0x1d643d086fc93a7 0x1eca4eac41103ea 0x27662f189d78d9a)))) (q (q (q (w 0x1fba4edc08d1045 0x277635689cd939a 0x272438f49df9386 0x278621284b09393) (w 0x12c24f1c35906a1 0x93c30b49e5888a 0x27a602f84b493cf 0x12da378c6d10de1)) (q (w 0x85415049eb814a 0x25cc26a882a93db 0x1c2c3eb49ef9332 0x27ce01684b693e3) (w 0x21c24fac2c507cd 0x1ab24fbc9610b16 0x1bbc36789f9900a 0x1c443ed86ec93f7))) (q (q (w 0x6f408f89b693fb 0xefc43849ff8b3a 0x280e21284b69403 0x40c1a84a05810a) (w 0x178c1058356940f 0x282e095853c9413 0x6f4506c1710345 0x262c11388e6941f)) (q (w 0x167c2d289569423 0x285613482a29427 0x285e0de81b9103d 0x28664a2844512b9) (w 0xc2437a87f50e35 0xd941a0471b83ea 0x118c2f286149437 0x287e24184b0943b))))) (q (q (q (q (w 0x288601a84410469 0x692511c9fd0345 0x1d1a512c1b7021a 0x74c47b4a278e62) (w 0x1b6e3f686da9453 0x180c515c22b0bd1 0x240445a88d111fa 0x15a434c4a2d920a)) (q (w 0xf944d381a4945f 0x243444780169463 0x28d61c681529467 0x1d2c3d2c7a70f49) (w 0x1db63ed876c946f 0x210a51cc2ef07f1 0x1dba51dc8370d72 0x1b2c391476f8f4e))) (q (q (w 0x1e2e3fe878a8d97 0x1fe43994a3d8f46 0x23d251fc6e90e67 0x5a520c9570d72) (w 0x5a449c9111126 0x5a440c8ef1102 0x1ab2521c897122a 0x158c4e048019002)) (q (w 0x291636687109383 0x5de0bc800d02ed 0x5e6211889d002d 0x1c9a38fc7fd0e3d) (w 0x1fcc3bf47fd8d9e 0x14a444ec6eb0eff 0x292636586ea948f 0x5a525c0e1026d)))) (q (q (q (w 0x200a43ec8d510fa 0x1ab43888a4d8fb6 0x1c52528c2a5149f 0xb541fb47158da2) (w 0x255252ac3cd14a7 0x295e47988d906ca 0x1bba52cc22b06ad 0x15a434a4a5b8d9e)) (q (w 0x23dc1b2897294bb 0xb541044a5f91ba 0xa94367871294c3 0x223c10446cf8dde) (w 0x1d4420846ef9296 0x223e1e683f68e27 0x1b260fa86c90dfd 0xf9237fc2db14c1))) (q (q (w 0x7b41ab4a37946e 0x102429f4a6183d2 0xb8c1f94a63880a 0x299e3fc878c94cb) (w 0x111425b4a698efa 0x1abc35b890494d7 0x29be3b686ec94db 0x29c635786b512e5)) (q (w 0x2412539c6310ca1 0x25ca53ac8f70d62 0x29d653a86b90d66 0x29de46e86b111d5) (w 0x230410486ff111d 0x1c8a37fc89712d2 0xba41fb47239352 0x40244bc3cd111f)))))) (q (q (q (q (q (w 0x40619785150316 0x12dc25880630159 0x26a62028450865f 0x1c4436686ed0349) (w 0x291e52381a48e23 0xada3b5c7f30ed5 0x11440348a798456 0x29ee05484b7096a)) (q (w 0x263453ec4e312b9 0xf944d987fa94ff 0xefc43647fb8d5a 0x2a061df88729367) (w 0x2a0e47a84e31205 0x2a16202840b0bd5 0x692543c5ef0bc1 0x22e400b49bb9376))) (q (q (w 0x298400b4a8990f2 0x222c00b4a6194c6 0x16ec4b6488b9212 0x2a360b189569517) (w 0x1ac44c74a8f90ce 0x1c441524a9192d6 0x16641e981948e23 0x158c27885389527)) (q (w 0x8d60f48234952b 0x201254bc16110d9 0x27ec0d248058f4e 0x25bc35889989533) (w 0x175c3494a9b94e2 0x10842b74a9d8ba6 0x119c3294a9f8836 0x1f6636687d89543)))) (q (q (q (w 0x2a8e45e8549119d 0x194a552c449096d 0x27c43244aa78bda 0x2aa63f987e093e3) (w 0xbd2555c2590ca5 0x135440e4aad84a2 0x101420384b0955f 0x236c10a895c9563)) (q (w 0x2ad612c846c9567 0x254255bc7ef0d0d 0xcc25b4ab989aa 0x2af63a383e29577) (w 0x2afe1f18a270765 0x1aea560c723054d 0xc37a8ac38fea 0x98c1358ac583ea))) (q (q (w 0x9ae333868484c7 0x1942563c7f90fbd 0x9a41534ac98572 0x1af435d80029597) (w 0x1af639987ae8d77 0xa82566c035096d 0xa1413a4acf948a 0x2b4e3fc870c95a3)) (q (w 0x2b561b1836510a1 0x8ca56bca270769 0x9a4467423383d2 0x22cc1b288b495b3) (w 0x1b46368873a95b7 0x170a39dc2150bc5 0x1c922e1c1ef0ba2 0x135440c46cd8d9a))))) (q (q (q (q (w 0x2b7e1b283e695bb 0x2ada570c4d5127d 0x12d44984ab78bde 0x2ae655c881a95c7) (w 0x206a572c3050cc5 0x2b7449f4ae789aa 0x27c41514ae9926a 0x2bae288867493e3)) (q (w 0x544e081270a6d 0x1f7e56987de8a6f 0x1f1a576c08d103d 0xa2c1594aef8fb6) (w 0x9241594af1850e 0x1b3636687b295e7 0x188a57ac3050765 0x1fe43e14af784d2))) (q (q (w 0xfca57dc72115f3 0x16ec3124afd870e 0x1f843f987c495ff 0x2c0632e861f0fc3) (w 0xec2581c7e10c49 0x2b4c3e14b058da2 0x2b4e26a89968f87 0x1dd2583c2b90ca5)) (q (w 0x2c263a887758fea 0x1d8a585c5ed0bb9 0xdac48247638fea 0x1fce3f987b0961b) (w 0x108a587c4450971 0x95430a4b118a1e 0x14fa589c64d0ca2 0xbec1ab4b15888e)))) (q (q (q (w 0x2c660fe83a4962f 0x23fa58dc5090845 0x184a58ec8fd0b76 0x2c7e348869504b2) (w 0x8d2590caef0c45 0x2c8e1ab83510496 0x20c641d8831002d 0x20ee1fc832907ed)) (q (w 0x10440018ac30ea1 0xbf41818ac48ea3 0x1d41e5818c9587 0x7de0fb801680eb) (w 0xfdc1fa82510745 0x2c9e2f68692964b 0x2ca61fc828b07e9 0x10e10080430845))) (q (q (w 0x16da595c4610899 0x19c25c4a37946e 0x282e4e08a0a965b 0x2cbe34882590d29) (w 0x2cc629f84610a71 0x2cce459808d1021 0x271e0d089c70b6d 0x2cd62d4810f0341)) (q (w 0x1ba259bc30b06a1 0x273434247f98ff2 0x273c2db49cd8d5a 0x2ce653387fe939f) (w 0x1d4259dc6ad0afa 0x69259ec47108ee 0x198a59fc3431492 0x1a025a0c625075a))))))) (q (q (q (q (q (q (w 0x2d162f68b438cca 0x2d1e0148465008d 0x180c329425784ae 0x2d2e0e983f49693) (w 0x1d423c6c7f90f19 0x2a9a3fcc4e509b6 0xddc1f386870572 0x11d40b18580969b)) (q (w 0x1f1c3ed8790969f 0x1e4623a86250afa 0x20b23e3c1610341 0x14fa3edc809035a) (w 0x2bcc15b4b51888a 0x12dc016832e95e7 0x27a603389e896a7 0x28f62bf8a3d0b6d))) (q (q (w 0x11fc36387450ed1 0x1ff43c14b558006 0x2d5e4fd81a08ffb 0x232a5acc4c5101d) (w 0x29241a14b5b8ca6 0x2d7e0478a9896bb 0x232a5b0c2f31169 0x181c2f44b638986)) (q (w 0x12fc2084b65844e 0xbb41fc4b678eb6 0x2dae2c289ce96d3 0xfd25b6c2490469) (w 0x6dc4194b6f879e 0x1ab4402878296e3 0x26da5b9c529100b 0x1ffc3564b7593f6)))) (q (q (q (w 0x1d6e3ad84108fff 0x2d2a5bbc03b02a5 0x47c5b94b79879e 0x1ab452687b296e7) (w 0x1ece46585ef0bba 0x1e0a526c12d1065 0x1b444034b7b8f4e 0x2dfe35683b716fb)) (q (w 0x201c394c74f0e51 0x22d25c0c6ad0686 0xcc29c4b83969a 0x72c4e74b858a6a) (w 0x12d401784b0970f 0x2e2e17783f29713 0x14d25c6c729068d 0x11425c7cb85089e))) (q (q (w 0x8d2228c4b11712 0x2e461a783510062 0x215a5c9c7f30bb9 0x47c0d04b958322) (w 0x2e662f785dc972f 0x182c2f4824b0d31 0x2e7611385e89737 0x1d542084b9f8c16)) (q (w 0x17a401a844c8eab 0x11242f54ba18bce 0x179c4f385ea9747 0x2e96301869093cf) (w 0x21e400b812716e1 0x5c41db48799172 0x2ea61278612974f 0x15ca5d5c1710b01))))) (q (q (q (q (w 0x2eb629a853f025a 0x1ab23acc7590821 0x8fc30048039006 0x10425d7c5dd0bc6) (w 0xbcc4074b099612 0x2ec60de81bb116a 0x1ab23c9c7a70f25 0x1ed45854b7d96fa)) (q (w 0x1e0e3c187a70c9a 0x232a5d9c11f0685 0x1ecc4634bb593be 0x2ed65da88c68f67) (w 0x29325dbcb7d0765 0x293645a8adb06ee 0xfca3b5c76b0f61 0x2ce42bf47b18772))) (q (q (w 0x9641f94adb8d5a 0x111429a4b3985de 0x2eee301864c9773 0xf9a5dec08f0345) (w 0xe2c34a4bbf86c6 0x170e20585c29783 0x8c2186c1ed0619 0x102427a423183d2)) (q (w 0x19d62eb867489eb 0x11322e2c1ef0b89 0x102427b444d880a 0x9ce0f5827289ef) (w 0x13ca13ac1eb04e9 0x7a411b44f38812 0xc3e0f6830e846f 0x113a50ec5d31439)))) (q (q (q (w 0x101c243444f880a 0x18e62ea8638890f 0x1222242c4070909 0x174c3094489880e) (w 0x185e2e986168c27 0x2baa30ac5d30c29 0x7ac5684aeb8bae 0x2cae2028b2a95a3)) (q (w 0x2882137c1e304dd 0x1abc4e14a2183d2 0x17f62e585fc9387 0x10e2335c5cf0cd5) (w 0xffc240443987fa 0x11fe1ff847e8903 0x17fa23ec3ff08f9 0x172c30045ff8b96))) (q (q (w 0x19b62e7866c8c03 0x86a184c1e50611 0x1734317421b83c2 0x13be20084ee8c5f) (w 0x13b2275c40109d5 0x78410f44ed8802 0x8760f0821c843f 0x10d221bc3fd086d)) (q (w 0x79c2df443587fa 0x16f60f385bc8b7f 0x28922e0c1e70b81 0x49c54a4a258b3e) (w 0x2a4e03f8a92952b 0x283a4dbc5a5136d 0x79438d4a0f8b3e 0x2d561ff8b548e37)))))) (q (q (q (q (q (w 0x98a53dc01114f5 0xffc59e426383c6 0x28de35c8a36967b 0x28f23fcc4010ff1) (w 0x1b140014a3d8b36 0x1b1e36380028d8b 0xa35fc6bf0005 0x1b0c00146c18d82)) (q (w 0x1b0e37a81f48007 0x7d237ac6f703e9 0x1bec0fa46f78df2 0x7d637e81f48df3) (w 0x104237dc7530821 0x201c35644118eae 0x1b8e3d386e28d5b 0x1ea2372c74f0dc9))) (q (q (w 0x1fd43ae46fd8fea 0x1b5e3fa86d68e9f 0x1c0236ec7f50db9 0x1fdc3cc47018fea) (w 0x1afe3fb86be8ea7 0x1bea37ac7f70de9 0x1fb436a46fb8fee 0x1d5e3f687e48dab)) (q (w 0x1bda360c7ed0d81 0x1fb43aa46f78fda 0x1d763ea87bc8eab 0x1be2001c7d50005) (w 0x1f5420846f98faa 0x1d9e3d087668823 0x1e7a3bcc7a10ef1 0x1e8436247998f42)))) (q (q (q (w 0x1d663d087588d8b 0x1b1a397c7450e5d 0x7a400b46c78e8a 0x7ee0fd801683d3) (w 0x5a0f7c1ef002d 0x7ac00b41df83be 0x7b60f6801683d7 0x5a0fcc1f9002d)) (q (w 0x226c00b4745910a 0x1e8645080168f3f 0x5a3d3c8ad002d 0x215400b47a99152) (w 0x1f5645880168f7b 0x5a3f2c8a5002d 0x241044017901a 0x3e00782088013))) (q (q (w 0x822009c0130411 0x100c2df4209910e 0x16f620185bc8b7f 0x16fa2e0c4030b81) (w 0x17242de45bf8b92 0x17062e485c08b7b 0x28722e2c5d10b89 0x102c0f747ed849e)) (q (w 0x77e44181de83df 0x1e7a1fdc3fb0e89 0x246c10447459232 0x1e7e48f87a08413) (w 0x1ea23d0c92b0f4d 0x217c3de47a7924e 0x1ef649787d48f53 0x5a3eac9230fc9))))) (q (q (q (q (w 0x16a45cb4017902e 0x1fd60028a7a8fcb 0x12ba3fbc5a916e5 0x1db42c1852b033e) (w 0x20044018a670efe 0x240f648078ffe 0xefc1f1480d801e 0x215653387fe902f)) (q (w 0x22d242fc4751675 0x17dc4ea488387ea 0x39459148858bea 0x1b4c3a34887800e) (w 0x22860b187e49137 0x68a452c6311625 0x121a454c4af14de 0x12dc25888ad80c6))) (q (q (w 0x246e57788029163 0x69408e81170d8d 0x29ee23784b4943b 0x2cee21784270ea1) (w 0x13d25b9c3cb07ed 0x9143644b9781ca 0x2f1644d83e69787 0x11bc23a89e51175)) (q (w 0xf9c3a48686978f 0x4c0048a889793 0x57c2c14bcb801e 0x2d165a2864c979b) (w 0x187a5e7c2fb13c5 0xd643d84bd195f2 0x4bc0988a888f63 0x2f5632688ca97a7)))) (q (q (q (w 0xd3a5ebc12d0a71 0x112c29f4bd98492 0x2f762748b3c97b7 0xfd25efc74d07c5) (w 0x1e4c3da4be186b2 0xe541cd8bca97c7 0x226c1f14be5918a 0x144d484b69137)) (q (w 0x2fa62438be780c6 0xd641f94beb88a2 0x44c2934bed8572 0x2fc601681e897df) (w 0x19725f9c2fb140d 0x1d643df4bf58cca 0x1bd43dd85fc97ef 0x187c577878097f3))) (q (q (w 0x11d421685bb0a4a 0x18c5444bfb89c6 0x2ffe502852897fb 0xfe41fa828b05f1) (w 0x300e0af81909803 0x1d863638761086d 0x221a602c4d90a71 0x2aa43c7488781d6)) (q (w 0x30261c48b4a980f 0x65c0c980db01fd 0x302e017853e81ff 0x18ba21cc75f0871) (w 0x1894606c61f04fa 0x2f2e4628bca981f 0x13b2608c1c7146d 0x33c3634b099612)))))))) (q (q (q (q (q (q (q (w 0x11d4311858300a2 0x305612385fc9827 0x16ec32b89cd0d02 0x1f3c60788010fe2) (w 0x137c37d87550f76 0x1ffc57c847510be 0x11d42dd861e981f 0x108a60bc6271192)) (q (w 0x56a60cc5970b32 0x1b243e94c1b84b6 0x307e5a08582983b 0x1ffc53384751755) (w 0x17a412486529843 0x146407d8bcb0c0e 0x1434601858281f7 0x162c42b80fb09b2))) (q (q (w 0x305c21188c71842 0x1a9435186310c66 0x2d8c23a88c50d3a 0x17143ff8a6715f2) (w 0x3ee46688c91172 0xbcc2f68a4d0d0d 0x1314328864d101e 0x5c42c14a4d8a72)) (q (w 0x16b452684d91807 0x299c40087f108ea 0x293645f8c210ffe 0x300e45e84e31805) (w 0x300c5b180fb1499 0x11d446787ff14ce 0x3ee45f88cd1192 0x29360af81671729)))) (q (q (q (w 0x27341ac83771105 0x20cc52685830cae 0x187c21189c10a26 0x189c35286a30c62) (w 0x299c46488c51172 0x150446687ff15f2 0x12fc25d8c0e8caf 0x29360e583e29107)) (q (w 0x2d162a08b450d55 0x2f2c32686071625 0x215c5a283d307a2 0x195c44185850b16) (w 0x18ec60180fb0a82 0x1ffc3f88a6716c6 0x233446484751002 0x230445b88c3118a))) (q (q (w 0x3ee45f88bb119e 0x195e21284d90a69 0x14f429a80e509ed 0x2e5630285e6968b) (w 0x2643634c038882 0x10940b784af181f 0x1dbc43b88b70a6a 0x27e43c984750b02)) (q (w 0x1d6c42f84e909b2 0x155c2a888c90976 0x22dc46185411546 0x220c4644c21919e) (w 0x233c45b88c31842 0xbcc1fb48838986 0x215c611c3cf1843 0x7240e188b5101e))))) (q (q (q (q (w 0x220a612c1a90396 0x2e0c4194c278b5a 0x131440781d103aa 0x231c60180fb0352) (w 0x129445c8c170b8a 0x118c5a24b83919e 0x10642b38c038c9a 0x131440781d101f6)) (q (w 0x2d345b04c17894a 0x13144078b618ca2 0x2e0c60b8833184a 0x304c4644b83919e) (w 0x304e43b88b70c4e 0x305e30285c50bcd 0x203c0e88b611065 0x305c07d81a9098a))) (q (q (w 0x109c463875b1826 0x1494216842f084a 0x2e0c45e84e30a4e 0x1e4c3a687f115f2) (w 0x1ab440087ff16f6 0x22dc46188b913f2 0x161c2c488cf094a 0x232c441858b10ae)) (q (w 0x179a07dcc270986 0x118c32644278882 0x13b43bc87aa885f 0xbcc32948838b7e) (w 0x1a1c18d866a96c3 0x3ec4664b838d02 0x304e1ba81f481f7 0x149429480d309dd)))) (q (q (q (w 0x121624d8484982f 0x1a12613c4bf0eb1 0xfda60ac681182a 0x1eec60a4c2983aa) (w 0x1e6c2c94c2b8df6 0xf1c007479b8eaa 0x30be17983f8985b 0x12740604c3183aa)) (q (w 0x21e40958b709867 0x2dc60988bda90f3 0x14f25edc1030341 0x123c30f4c35884a) (w 0x1b243e04c37892e 0x3ee07d88be9873 0x30ee2f584630bd1 0x14f2608c3bf1821))) (q (q (w 0x1d1c1f3444b8896 0x3b607980ec987b 0x149261fc11d1679 0x11045a24c41885a) (w 0x40c6024c438832 0x3ee07d88c0988b 0x2d62623c6c90fd5 0x1c1c1374b5985e6)) (q (w 0xc1c33047078dee 0x312e1c583f29893 0x8c2626c2f30ca1 0x313e2f485e7006a) (w 0xd5c1aa83210619 0x11042b2853c98a3 0xd642a086948883 0x31561ac83e698a7)))))) (q (q (q (q (q (w 0x108a62bc60d0845 0x179a62cc5650ac2 0x18242134c5b8c12 0x112e098844a884f) (w 0x2e862f384611741 0x108a62ac74d18a9 0x1a622b5c56d0ad6 0x17941aa4c5d873a)) (q (w 0xe143494c5f8a7a 0x13f43ad4c618ce2 0x319604280c298c7 0x319e4008aa90cb9) (w 0x2f2a634c2510ca5 0xe3c34c4c6b9736 0x56a637c60b18db 0x11bc2c14c71807e))) (q (q (w 0x31d63018b6298e7 0x2f2a63bc64d16c5 0x3ea63cc3d107a6 0x31ee4608c7598ea) (w 0x307c13684e90d8d 0x230c2c485870eb6 0x31f63128877116e 0x177421884291756)) (q (w 0x2be463d88c70b76 0x1ffc3c987f31552 0x11d446689f91002 0x17b446088bf1192) (w 0x2d8c3198c6a98f7 0x2d8e348867118ee 0xe2c4198a4d1169 0xe9c18288b30722)))) (q (q (q (w 0x1a6433283590cbe 0x231c2dd86250d22 0x1d1c5548af916c6 0x233436988010ffe) (w 0x232423a88b90b8a 0x31ec07d88c1117e 0x2f7626f8bdc96c7 0x2f2c261863717a9)) (q (w 0x22e462c8c61173e 0x31d45b180fb118a 0x2d8c2528ba097ab 0x31ae45c85c518ea) (w 0x313c12484c316b5 0x17146358bd50bd2 0x2d6e4608c751172 0x16dc2618c251195))) (q (q (w 0x30962718c4097ab 0x1b4c3d18bd51181 0x309445e85691066 0x2d6c46389f916f6) (w 0x2d8c46688bf0a82 0x10a463e40fb81f6 0x2d8e2dd84750862 0x178c25f801f18f9)) (q (w 0x16ec07d8b63095e 0x2aa457c88c908ea 0x1ffc3b787930fe6 0x2d6c46389f91002) (w 0x3ee46688bf1182 0x19525adc8051849 0x4340d04b6385d6 0x278623789e097ab))))) (q (q (q (q (w 0x15fa620c2550c25 0x1e4c2938c6b8332 0x6dc4e74c7596f6 0x1a4a63bc5691066) (w 0x11142f34c7b8cca 0x12c4230845098ff 0x150463b88c09903 0x27e463a89ce98ef)) (q (w 0x31dc45e8c7589c6 0x31de2a088cd1182 0x22fa641c0850345 0x16ec2ee4c7798ee) (w 0x321e21288c7190b 0x3212644c4b113ca 0x321c29a4c8b884a 0x2832643c4d91772))) (q (q (w 0x323e25a8c8d810a 0xb4616886f50e31 0x1c6622389bf0a79 0x15f24dfc66f163d) (w 0x321e644846f190e 0x1d6c5e582770d91 0x232c45985f1071e 0x1a7432682ff060a)) (q (w 0x17b443b88b71186 0x8fc26f848b0ce2 0x178c32e865f0846 0x2d142dd84250876) (w 0x31fc332866f118e 0x321c2f686910d32 0x231445c88c90b8a 0x27e43c980fb1176)))) (q (q (q (w 0x23344008aa90fe6 0x26fe20c89be847f 0x8fa648c0a10971 0x1d8c23f423f98ee) (w 0x6642954c778e26 0x8d2649c4b1084a 0x287264ac60f0c06 0x22dc25a8c93010a)) (q (w 0x287607d88bb10ee 0x197433183170cd9 0x11cc50e875a862f 0x151c45b88c31192) (w 0x31d45bd8a5b0a86 0x15f42bf805308de 0x233427189f90f26 0x74403d818c88e7))) (q (q (w 0x8fc23988bc943b 0x152c5f7423f9182 0x8fe11f88be88e7 0x12da5f7c04b1589) (w 0x11144f2871917fa 0x1494012843697fb 0x39429e4c938a4e 0x2ff65dc844517fa)) (q (w 0x325e20c843b1689 0x1e3c3f889e30d0d 0x2eb426c80eb0afa 0x2a24118841d17a6) (w 0x119c031802d090e 0x279425b8bc70a82 0x232411f88cf17fa 0x11142f5824f0bda))))))) (q (q (q (q (q (q (w 0x22ec45c85c518fe 0x22fa5e3c8bf01f6 0x233445e8bd398ea 0x8fc4608bc71546) (w 0x9c3af8434978f 0x132433385df0df6 0x1ecc5da85ef099e 0x3ec45b88c31196)) (q (w 0x1ece40087f3118e 0x15f443c84d90a7d 0x12c425b846f00c6 0x17b45d8865290f3) (w 0x231c43c84250bba 0x22ec4e787b310f3 0x27e43c985bb01f6 0x233c46388010fe6))) (q (q (w 0x17bc64347b38a36 0x1e4c07d88bb1196 0x231c40087f313f2 0x2ec62a088bf119a) (w 0x13642bd8bdb0a71 0x19e4313865d0c3e 0x2ec443c8c871626 0x22fc3d98541192e)) (q (w 0x16ec07d88bb118a 0x1fcc4fc879314b6 0x1ffc57c88011552 0x1ece46688cf118e) (w 0x18ac32482790c41 0x177c3ac823d03ea 0x132433386690d0e 0x232c5da85ef099e)))) (q (q (q (w 0x16ec43b88b71186 0x1fcc36987ef0fae 0x231c3ff8af91002 0x22f45518bd290f3) (w 0x1ece46688c90f66 0x1eca551c6fb0ebd 0x8fe11f88c1178e 0x1ece1e683c91795)) (q (w 0x2ec616482cd0d91 0x2ed62fb82110bbd 0x1c6a5e3c11f0349 0xae43244bd38626) (w 0x2f6e34983f30bda 0xfd25fec1d507e9 0x21425b4c758716 0x326624c8b10990f))) (q (q (w 0x193264dc12f0a71 0x180c4f28c9d8936 0x279445684b6993f 0x10742b748ad888a) (w 0x47c4db4ca1882e 0x3296233856e9947 0x10ee20b843b1161 0x12e2653c1710afd)) (q (w 0x126458d4ca988de 0x27764ee86869637 0x30aa655c7590fd1 0x30ae3f7868108ba) (w 0x2d5a656c26d0c49 0x8bc5d14caf8206 0x296c64684b69747 0x323607d88bb13f2))))) (q (q (q (q (w 0x2ee2658c50709ed 0x32ce222853d01ca 0x22ec45e84451919 0x2d42646c8bf01f6) (w 0x177265ac0e901c2 0x31f431f85df004e 0x21e418b85750c3e 0x27e43c988c70b76)) (q (w 0x1fcc3ff8ac715f2 0x133c3ac87e91002 0x161c45b88c31196 0x232411f88c10b12) (w 0x13a401386c690f3 0x9b42ef85dd0fa6 0x9f42f6862f183e 0x18c430f86250c9a))) (q (q (w 0x22dc25888b108de 0x18ec45f858910ee 0x12d260fc8c90b76 0x187c23785791906) (w 0x17742f6864d0c4e 0x2b1c3f98c1f084a 0x200452d879315f2 0x23242dd89f90ffe)) (q (w 0x233464688c710f2 0x22ec11f88c1117e 0x16b4460457981f6 0x279a2bcc579047e) (w 0x324a43cc5e708ce 0x133c40287130e9e 0x3ec45b88c31196 0x2f2c6308230900b)))) (q (q (q (w 0x194c3268249051e 0x180c2f385e90892 0x1e2c5e681948893 0x199433a8c2b0666) (w 0x11bc24e8c790d56 0x12c4303841d0c62 0x22dc46185e71162 0x176445c85c5117e)) (q (w 0x323a3c5c8cf0c76 0x299c0b8858308de 0x14943c2877d0de2 0x215c2c2878b084a) (w 0x176440284490b16 0x171411f85890b0e 0x233445f84e31172 0x3ec45d88c10af2))) (q (q (w 0x31f423d86c681f7 0x9421580d10eb6 0x2b1c29385250cc6 0x1ffc5bd879315f2) (w 0x3ec46385bb13f2 0x21dc45b88c31192 0x230411f85870b12 0x22fc466857909c6)) (q (w 0x182c1cf869881f7 0x23042d680fa8893 0x10f462d40fb847e 0x15e61248230887b) (w 0x18e23beccab062d 0x191c1f34785883a 0x1b4c3f887470d0e 0x10fc25b478b9002)))))) (q (q (q (q (q (w 0x8fc2d980fa900b 0x138c29340fb9182 0x21de2718524847f 0x63255bc6d3156d) (w 0xbec1a74bcd878e 0x105c23088b0983f 0x1a3c3d983f49857 0x1ece328864d04aa)) (q (w 0x18cc3528be507e9 0x1a2435547b38f66 0xfb6328864d07da 0x2f94349864b07e5) (w 0x316e34e86330d4a 0x194263cc6710d29 0x1ae445a8c5b16b2 0x1ad446586b1119e))) (q (q (w 0x2f2c338869a96b3 0x194c31982ef17ca 0x2d6445d4c7d8c9a 0x19c434948bb9182) (w 0xba41778be51796 0x22ee45d80fa96b3 0xed259fc10d167d 0xfb43d94c838da2)) (q (w 0x127c32643ed98b6 0x1f9c3364c8d8846 0x137c268865f0822 0x2b1c459857f060a) (w 0x1ebc0b383550f26 0x215c11a85310f6a 0x2e242588c811912 0x16ec24584990b32)))) (q (q (q (w 0x203c46384230622 0x17b4301860d1796 0x9541f782e905e6 0x1ecc46686510c9a) (w 0x161428788c918b6 0x230c46288b907da 0x1ae445a88bf116e 0x1ad446586b1119e)) (q (w 0x2f9463c8bca87db 0x316c307865105d2 0x1b342ee47b398fa 0x232c1f687b28d9b) (w 0x1ac435a88b5119e 0x230445d80fb0d72 0xfb630185e681f7 0x1932407c6c50fd1))) (q (q (w 0xae41f948578d12 0x22ee19886929173 0x15fa45fc4c90eb5 0x3940f448c382ce) (w 0x131446b48c58062 0x2326223853c918f 0x235a465c4d51021 0x13544734be58986)) (q (w 0x31f626188dc98b7 0xaca644c37711d5 0x2f944734c8f84be 0x5a40b686c697cb) (w 0xaec15f86c2996f 0x5ac0b786c49973 0x32f624a862e9977 0xf8a608c58b1821))))) (q (q (q (q (w 0x7d265fc3bb06da 0x21f2660c2bb057e 0x330e4708013001e 0x15e2662c3750d91) (w 0xaba2bcc02d055a 0x246614cc785c6 0x332605484b89987 0x2bce5798237056d)) (q (w 0xada665c04f16a9 0x291a666c2b515a2 0x88c2f44a47821e 0x2e5e2838b96999f) (w 0x29a62c18a690a49 0x330a655ccab1705 0xe641fc4cc391c2 0xe4c1fa4cd185da))) (q (q (w 0x2dca66ac3c719a7 0x1ae44fc4b7385ce 0x336605382b499af 0x336e1e583c71985) (w 0x2f2616285ef1791 0x33760c980db032d 0xaba66fc24f046d 0xe646614ce18446)) (q (w 0x16940d14ce38726 0x142c33a4ce582c6 0x297c2b4884299cf 0xb8c3284ce986c6) (w 0x33b610582b699d7 0x33be22380a50965 0x14f2678c6650d2d 0x1942679c535118a)))) (q (q (q (w 0x2b5c1f24cf585b2 0x33de07181ec95af 0x14fc29c8461089d 0x33ee263881e99f3) (w 0xd5267ec27b1589 0x7a415b4cff8456 0x1a45794d0183d6 0x340e25b84b5088a)) (q (w 0x179c2f5824f0461 0x34160e588408463 0x25b2683c2690541 0x33a446e4d0984d2) (w 0x2c54283853c99d3 0x11142f54d0b888e 0x343e23281549a1b 0xd42118c4450461))) (q (q (w 0x8d40ff824b061a 0x83c5624d1198a2 0xc143304d13842e 0x345e54e89869a2b) (w 0x2a8e1fe8aa30869 0xa8268ccac70cc1 0xc141a04d1b8e2a 0x347e26a89569a3b)) (q (w 0x17442e98c7f12ed 0x2efe1628bbe9a43 0x2b12691c52d096d 0x12da692c4030b92) (w 0x118c29e4d278a62 0x8542de4d2988ce 0x34b657c87ae9a57 0x34be688802d18a1))))))))) (q (q (q (q (q (q (q (q (w 0x17aa698c5411869 0x14e2699c02d005e 0x82c60f4d358ae6 0x1b4460fc2a10762) (w 0x180c2f44d378e2a 0x9a42dd86209a73 0x34f61058b169a77 0x1a4269fc499090d)) (q (w 0x118c4d44d419616 0x351623089a89a87 0x1b6036806f1589 0x1932037c5bb0cbd) (w 0x17ac3094d478c1a 0x1adc16289f09a93 0x352e26188f093e3 0x13144134d4d91ee))) (q (q (w 0x23440c4d4f92de 0x130c47b4d518136 0x355667d89349aa7 0x2a626abca4f054d) (w 0x8545284d598136 0x356e08f852694a3 0x24026aec07d0191 0x6ec4094d5f9a9a)) (q (w 0x130c49c4d6191ee 0x3596261898a9ac7 0x35826b3c16110e1 0x6a40648a17942e) (w 0x254426189309ac3 0x2c1658286ac9ad3 0x240a6b5c09b11e1 0x1e826b6c82905c2)))) (q (q (q (w 0x35be4c1800f0012 0x35c616d82d50011 0xaba6b9c65111cd 0x3c00481eb03d2) (w 0x17c5f84d758412 0x35d25f8c2b3055e 0x4c4404d758026 0x204c26388f09aef)) (q (w 0x35ee26a88f69af3 0x23ec004800f1aed 0x8a409483569aef 0x35fe23a88f49afb) (w 0x204a6c0c2890ca1 0x30ec2264d83898a 0x35ee6bd88129b0b 0x361e47e842d11e5))) (q (q (w 0x3626128824b055d 0x13d26c5c4250bd5 0x13144a04d8d8a12 0x33d63198cf49b1f) (w 0x222a570c4c515c1 0x130c4b04d91898a 0x156c4164d939266 0x156c4204d9590ea)) (q (w 0x34a430a4d9792ca 0x366e3d685be9b33 0x209a6cecd4b1201 0x13544c84d9f8986) (w 0xe541cd80089b43 0x107427b8d349b47 0x131440e4d35882e 0x369e261883c9b4b))))) (q (q (q (q (w 0x20226d4c5bb11c5 0x11c43fc4dab89aa 0x33ec4b74dad88ee 0x367c40c4daf926a) (w 0x367e6d78ae195c2 0xad26d7c39b07f1 0xad2116cd33045a 0x2ea26d8c02b0062)) (q (w 0x36ce349869508ce 0x362415a806104e9 0x36d6128824b03fa 0xb146dbc5ef0c91) (w 0x36ee02081549b73 0x31a26dec6030c9d 0x183c3294c698c1e 0x370616f86529b7f))) (q (q (w 0x19c435583290d25 0x371623a85809b87 0x113a3b5c76b0bb9 0x371e27b8b45000e) (w 0x1a3c12c84670c2d 0x372e13486209b93 0x337a6e6c60b0bd1 0x373e00380e506a2)) (q (w 0x22c26e8c06702f5 0x374e22889a90932 0x375660c83d30d55 0x2f126ebc38b069d) (w 0x37660e586b906c6 0x27662dd89d91005 0x210a6edc38b0d31 0x25ca6eec5490a9e)))) (q (q (q (w 0x377e6ee88510a96 0x37864a3855b107d 0xb6c6f1c38707f1 0xc9c075830c9bcb) (w 0x377c6f089549bcf 0x20f42a589309bbf 0x37ae193834e9bd3 0x2e3a6f6ca611465)) (q (w 0x25c26f7c53508c6 0xfca6f8c84f0a96 0xaba6f9c2d5079a 0x38c1864df580c2) (w 0x1aaa6fbc355069e 0x2a46814df98c72 0x37d66fa82b49a07 0x37ee12a824f0569))) (q (q (w 0x105c6fec4870969 0x2f560d58bd49bff 0x368c00780130fa9 0x368e1cd839512f6) (w 0x38062a086991bbd 0x10842e985710d21 0x11220dc41b0bae 0xba46614e0388ca)) (q (w 0x1740414e0585de 0xb9c1768cc29c0f 0x382e25a88d69c13 0x38363ad80930d8d) (w 0x383e28980f70ae5 0x1854233846b02b9 0x171620585c49c23 0x2e5a462c4091189)))))) (q (q (q (q (q (w 0x174c5d44b978a5e 0x338e1c48ce29753 0x334266ac1d319a9 0x37746f04e1383ae) (w 0x32662038c989bbb 0x2eaa58dc4091635 0x4c4064bab8b4a 0x356e2d48d5a901b)) (q (w 0x2d3a6f0c5a1047d 0x16ac5de4b4f8b46 0x28362d28a0c977b 0x3ea612c5a31849) (w 0x16a45e34e159426 0x33a61ea8ce8978f 0x349266bc59f19ad 0x1abc6dc4d2583ce))) (q (q (w 0x293635c8a4c9b73 0x2c22505c00b1415 0x10844df4b098802 0x31de1ff8c76937f) (w 0x340a5adc5a316b5 0x2a746d94d03800a 0x37561028dd49b67 0x1e424efc6af13bd)) (q (w 0x168453447918b46 0x344e0f08d1294d3 0x291a442c5cb1109 0x1ae45c345a98b52) (w 0x201e2d58806948f 0x20325a6c6b31699 0x1674239480d8412 0x21de2d0887688e7)))) (q (q (q (w 0x30425c3c565192d 0x1adc5df4c118b36 0x217e2d1885e977f 0x2fea5acc2e316b1) (w 0x1adc5e445a78b4e 0x2fee1df87fa9793 0x27270bc2890c71 0x121a70cc6c10db2)) (q (w 0xac6054e1b80ce 0x38761148c509817 0x177a70fc28313a9 0x179466f4e218b76) (w 0x1e942db4e23806a 0x389e013821a9c4b 0xe04714c3c907e5 0x9d2716cd751c57))) (q (q (w 0x38c60348e2f8512 0x38be1578df51c5d 0x1782719c38107e5 0x1eb42e04e35885a) (w 0xe1c1c08bca9c6f 0x38ee26c8cf89c73 0x38f618680070469 0x38fe2e985d50c9d)) (q (w 0x1942720c44f0a79 0x8ac6d94e439c5e 0x37fe6ff89a89c8b 0xd52723c0690969) (w 0x70c42d4e499c8a 0x2fc60328bf09c97 0x185e2f48c3b0c2d 0x86a726c0a7096d))))) (q (q (q (q (w 0x30e42ff4e4f8e06 0x39461248df69873 0x10cc729c42b0ff1 0x395e67b834e9cab) (w 0x266a72cc0f7032d 0x340272dc98d0bde 0x35c40078d018026 0x35c616a82db0412)) (q (w 0x2400780130f79 0x17aa72fc9871cbb 0x37844a34d859b0a 0x160a730c97112ae) (w 0x11d43124e6388ea 0x399e31986509ccb 0x11a734c50b0a71 0x15845e04e6b88d6))) (q (q (w 0x39be25080829cdb 0xd32738c0a70185 0x39ce00380e1046a 0xd4257ec2ef15f9) (w 0x138c32e4e75825a 0x39e630886529cef 0x4d273dc24f1bed 0x134c3ac4e7d8066)) (q (w 0x3c00981ee9cff 0x185a740c5d10012 0x4c0f44e838456 0x3a1e104800f1d0b) (w 0x3a261cd82db07e5 0x12c2745c5bb1731 0x1a0a640cc81080a 0x42c3634e8d8bde)))) (q (q (q (w 0x2f5e26c8bd69d1f 0x1d6a748c2e50565 0x153c6f04e939762 0x19bc28786949d2b) (w 0x3a6611482b69d2f 0x185a727c6f51c9d 0x4bc1a84e9b84aa 0x3a7e115834e9d3b)) (q (w 0x194a750c0611c8d 0x181c3294ea385de 0x3a9618283428c0f 0x3a9e4fc876f095d) (w 0x211c00780131061 0x1f52754c8470012 0x25ec009800f0012 0x4c00481ea9d57))) (q (q (w 0x3c004888a9d5b 0x235a757c9390026 0x372a758c93b042a 0x34b610a85df1a5a) (w 0x290a759c64b0d25 0x101c00b84b11b22 0x2c2028011002a 0xedc35e85de9b23)) (q (w 0x9a443e8305042a 0x1e7c6fb85bb02ce 0x1e843d487d51126 0x363a35ec1fb1512) (w 0x109441489710962 0x21f62ef85e10b76 0x9a41828167076d 0x1fcc43e886d131a))))))) (q (q (q (q (q (q (w 0x341c386870f0e66 0x341c4d585de8e1f 0x1c3c47488e30b76 0x2241e18d128e1f) (w 0x1c543728a150302 0x784107821700da 0x11d42688aa280db 0x16042ee84e309be)) (q (w 0x1b43ca87b71186 0x238c0b385bb042e 0x23a446988df1022 0x1b650988dd10b2) (w 0x21404884b51275 0xedc39b8a45142a 0x25d4131830502ce 0x21b448e8823131a))) (q (q (w 0x1b410a8213041a 0xc2c1a7406d8e1e 0x8544d685de8303 0x257446d85bb04d2) (w 0x31da036c06d12c6 0x99c26f84c509a2 0x299c1db88c30b02 0x98e0b3870d0e66)) (q (w 0x21404884b51279 0xc1410a8263054a 0x23944b6899312be 0x21bc412898912f2) (w 0x3f2036ca1300da 0x24048c3350296 0x52e11986bd061e 0x32c009831100d9)))) (q (q (q (w 0x284c07d81a90296 0x4c64a818080db 0x4a40ec414b800e 0x584432423386aa) (w 0x1b960d18a0d04c7 0x8cc1058d510d9e 0x6a417982b91712 0x325435e42339426)) (q (w 0xae4036814b0466 0x326430185ed0b0a 0x1834211848b1832 0x3a5c33b8d170d26) (w 0x2e2c17982e91b22 0x1aac34a8a1301f6 0x1b653283f307ea 0x52e688814503b1))) (q (q (w 0x3c0a5830f0121 0x30640368005001a 0x1a4c34a860d0c06 0x19dc3558e971a2e) (w 0xbcc17483f51b22 0x3acc5328b8b07e6 0x1f8432f406d87e6 0x3812048c5bb1b96)) (q (w 0xc14048414b869e 0x8ce3018c4e8123 0xc3e32f87df0541 0x8cc3cf85bb042a) (w 0xae40a58337060a 0x9a410481e91d02 0x35bc75582e91796 0x2034009800f0012))))) (q (q (q (q (w 0x1b433285d70ce2 0xfcc1748b8b14ca 0x52e38a8a1480db 0x177c32f85ed18f5) (w 0x16ec10a89d71552 0xec43cf87370e6a 0xcdc14c82690466 0x331c5e546bd860a)) (q (w 0x7ac1dc8eab0d7a 0x240f48e811ade 0x19dc68b8013001e 0x1b41e483cd0412) (w 0x1af41a78cc28d7b 0x2034009800903d2 0x82433b8d17001e 0x1af603683c9079a))) (q (q (w 0x1b3e2e985d50c99 0xecc134816110dd 0x1b9437487330762 0x1a4c35486548e1f) (w 0x1af4177806d0c1e 0x1aa62dd895c80db 0x1af649a847512ad 0x1eca131c17104c5)) (q (w 0x330c3138d751a5a 0x1a3c32585ed0716 0x1e84301879f0b76 0x175400780130012) (w 0xe6c1ca86331d56 0x2bec1a047b380da 0xaba3efc2151b96 0x7ac0f48bcb16b2)))) (q (q (q (w 0x4c104800f0012 0xe6c1ca85d50c66 0x1f7a3f0c7b300da 0x1e7c3efc3050b76) (w 0x1ecc3f08299189e 0x4c0048eab0f42 0x18cc6618e81001e 0xe541ac85d50c4e)) (q (w 0x1ece036839b0716 0x180424884ff17ed 0x198c32f8459048a 0xa842ef85e30c4a) (w 0x29142dd82690fbe 0x2b1c3928aef13ae 0x85418283410e42 0x1c966b78da30e43))) (q (q (w 0x18ec3a283fb0f3e 0xe2c66183590cee 0xfee03683950736 0xd6433b863b0e49) (w 0xe541cd838b1986 0x171c48b897700da 0xe6c1ca83fb0012 0x1c944bb43fb80da)) (q (w 0xfec00785c7122e 0x330c1ac86770c76 0x1b41ca839b0716 0x260c3908eaa87f7) (w 0x4c2e3891712ee 0xd6433b863b07f6 0xe2c1cd83951986 0xe2c14c823300da)))))) (q (q (q (q (q (w 0x1b41ca839b1d02 0xb8c71f8d7487f7 0xe6c1ca83fb1796 0x43441f406d80da) (w 0x9a447243fb823e 0x1b417486508e4b 0x1c844c7406d8f66 0x39741c08c4f11d6)) (q (w 0x266c4968995130a 0x1ece1ac85c50c76 0x1f7c6e58a771235 0x273a3f0c5bb1426) (w 0x273a43ec6b10ab6 0x284c4b589b11522 0x25c443e884e935b 0x21f44254a899426))) (q (q (w 0x26b454487e112da 0x1f843cf49ad9426 0x4c0048eab1ade 0x313c4d68393001e) (w 0x3ec3d983590b8a 0x21f452149ad9426 0x3aa400780130012 0x1ecc4d683890702)) (q (w 0x224a43eca1301f6 0x243d48a430b16 0x21b24d6c00f0026 0x1f86439886f0fc2) (w 0x1f7c46d4afb8b16 0x2d664af896312ba 0x25c446e87df12d5 0x313c5ac8afb12da)))) (q (q (q (w 0xd642e289ad0702 0x290a3efca1301f6 0x2bee00780130012 0x219c0df88430726) (w 0x71400b41bf903e 0x3c00980090f52 0x7140e1880896b3 0xe4c1c08c4f0fc2)) (q (w 0x1f7c43e81bf16b2 0x284c07d83590b8a 0x64402c8080837f 0x1ac448d47df832e) (w 0x1e7c2dd8a431b96 0x8246b781e90bd2 0x3c00980091d56 0x1ecc0df87df0656))) (q (q (w 0xbcc1718a1301f6 0x17542e2825107de 0x9d415941bf8c4e 0x23623d9c005005a) (w 0xfee1fd8835021e 0x1f8610a810d1091 0x18cc31881bf0ca5 0x193a0dfc06d0c9a)) (q (w 0xfa61f4864f8d4a 0x21f60d981b7103d 0x246e15189fd1419 0x2bea5acc00f002d) (w 0x243cf4afb92d2 0x2e2e4bb800f0026 0x85415087231a39 0x23744b6896b04d2))))) (q (q (q (q (w 0x2fde351864c8e47 0xfca0dfc3e9037e 0xfd21f4c1bf0c9e 0x4c6b7464f8792) (w 0x3256046891a98f7 0x9a41e483f50352 0x25b440f8afb1182 0xbbc15c81bf12ae)) (q (w 0xfa417182e905e6 0x346e68d86ac998f 0x1ac4046814b0d59 0x284c4af881d12ca) (w 0x34b606b86628297 0x296c04681bb1419 0x20426a8ca1313f2 0x82c17d8305069e))) (q (q (w 0x9a40b882a1076e 0x1ccc38a8d51104a 0xbcc15c87ff0d5a 0x32526b7c6b11426) (w 0x20a46c7c2690376 0x363c4154d919326 0xae46c88d6f132a 0x284c07d814b05e6)) (q (w 0xae417982e3198e 0x52e03681bf07d2 0x22a20dfc4930ea1 0x540bd43e98b56) (w 0x47c1a248a98022 0xa840268cfc998f 0xd641f84d6f854a 0x36460b08bd49b1f)))) (q (q (q (w 0xf926d1c62d0c91 0xc0c1a34e05858a 0x8f418d81f49cbb 0x19c453a4e978b9e) (w 0x3ad604d89349d67 0xfd275bc09b0e21 0x138c68a4eb98352 0x175c2e986909a2b)) (q (w 0x239410a89889d77 0x266275ec2a5142a 0xbda75fc6b70d66 0x3b0606280c104a6) (w 0xfda5e2c3651789 0xb9c1fb4ec385c2 0x2c661018b189d8b 0x68a763c20b0c2d))) (q (q (w 0x3252764c171011a 0x272c5064ecb84d2 0x29361bb8a4c9d9b 0x3b3e32484c91c3d) (w 0x19ac768cbb10fd5 0x1a1c3418551063e 0xb743774ed387c6 0x4a41aa4ed585ae)) (q (w 0x91c61c4ed7845e 0x3a6a76cc649099e 0x87a74dca2b0456 0x3b6e15082a3003e) (w 0x18b276ec0230439 0x3b7e32484c904fa 0x3b3c2a886670d01 0xef41dd8cc49d9f)))))))) (q (q (q (q (q (q (q (w 0x331616283e513ea 0x3b862f48dfb0c2d 0x1bba771c0a715cd 0x1c40c64ee58442) (w 0x1b0c3808eda9dcf 0x3b6c28189c29dd3 0x1c542a88701139e 0xef4356875b0d86)) (q (w 0xdbc1f28269198a 0x2a92662c9f506ea 0x21453d4aa5814a 0x3bb60b884ea9dd7) (w 0x17bc5cc8e270bbd 0xe9c32086209c4f 0x22fe5d888be9ddf 0x3612778caef0c41))) (q (q (w 0x2ae44a34ef39a66 0x3bde0b686ba9deb 0x373277cc6030d25 0x58443142238446) (w 0x320e64186ac9b9b 0x3bee16f82d90ddd 0x226e2cf81bd1135 0x2d5a77ec1bd128d)) (q (w 0x1bba77fcbb70676 0xb8455c4f018796 0x2146474ab985c6 0x1bba781c1a3076a) (w 0xfdc1fc83cb0732 0x3c0a782c1d319aa 0x251a5bec9fb16fa 0xb543774ab99572)))) (q (q (q (w 0x3c0e7828cd505b6 0x3bd2780c3c71e01 0x3c0c41f4f0585c2 0x3c0e0d881b710c6) (w 0x194a783c3950d29 0x46c35d4f098c0a 0xac612f82b09e17 0x1bba614c2e11851)) (q (w 0x4da786c3d107a6 0x5845be4f0f81e6 0x3c460168cde96fb 0x2e02789cddf1399) (w 0x162c4614f158752 0x3c6635c87fa9e2f 0xae44798a13128e 0x3c7627f866c9e37))) (q (q (w 0x1aea78fc7010d85 0x2dfc08a811b009a 0x25140b889b7141a 0x1d341f383610d86) (w 0x1ae466b86ad14b6 0x25244858a13128e 0x23644a98305111a 0x23cc1dd83bd0572)) (q (w 0x3c8e35c89469e43 0xaca78dcf211e35 0x296c12f8a0d010a 0x3c860b889f916fe) (w 0xc1447989451e46 0x284c78d88d912a6 0x3c8e31986ee9e37 0x1ffa792c7ad0b79))))) (q (q (q (q (w 0xecc3998f279426 0x3cae30686529e53 0x3c6e4798efd1e35 0x3c4a796ca130da5) (w 0x5d45bf4f139426 0x3cc61828bb69e5f 0x3c8a55ccab91e35 0xc147904f239b6a)) (q (w 0x23647818953128a 0x1ac45098ab91e36 0x389255cc955128e 0x3a32712c7390b16) (w 0x1b47824e8d8d5e 0x1ad45098b7c9e0b 0x3c0c0368951128e 0x218c55c83b9128e))) (q (q (w 0x2ae47828f1b079e 0xc145c04b7d9e36 0xd641ce895307f6 0x3c1446c8b7d07e6) (w 0x25444a386b51426 0x2ae678d8ab900da 0x3c1a5bec3cd0ddd 0x46c0d24f038ce2)) (q (w 0x5a40b686bb012e 0x335c77f8cb914b6 0x3bfe0de889b0ff6 0x3bfe77f835b1135) (w 0x177c2f184590c01 0x2a8424f84229e0b 0x8341a04aa18ca2 0x67c1a34f0786d2)))) (q (q (q (w 0x5a477b4f1b854e 0x3c2a799c6c31def 0x8345614f0b822a 0x3cd613082670426) (w 0x16f2582c2691609 0x3bfa79bc6c30dfa 0x284c44689491216 0x22f446c89470d72)) (q (w 0x108a77fc8f31572 0x3c743314f398c62 0x1fac2de8f1d8cbe 0x1b0c36486fd1e77) (w 0x3cfe1b0835b1e7b 0x7415f80931585 0xd141d382a70542 0x1ab438a87291436))) (q (q (w 0x3d061de86b9042a 0x13ac36282671e5d 0x197c331866701a6 0x1de63bc87ff158e) (w 0x16f41348ef716fd 0x7d436186fd0ef2 0x1ca468e8f070426 0x254c18286ad1702)) (q (w 0x22344a4890b1e82 0x284c55c88bd11b2 0xeec1de89470d72 0x295c4aa88f31dfe) (w 0x14042818a3c94af 0x34c330866d128a 0x99c1d5801d0d8a 0x1b2415082a50fd6)))))) (q (q (q (q (q (w 0xd841ec83d703ea 0x254c1828d1d068e 0x1ab456387150e52 0x252448582150ffe) (w 0x251c35c8a13111a 0x3cbe33b83bb077a 0xd041eb8d071e7d 0x2512683c305077a)) (q (w 0x5cc4a24f3f82ea 0x9a45bf8f3f0d8a 0x1bf43f58f1d0b7a 0x8340fa86c30d92) (w 0x1c543948d070426 0xc143ff86ad158e 0x25244858f2f12a6 0x251c35c8a13111a))) (q (q (w 0x295c33b83bb077a 0x22f446c88f31dfe 0xf3c6e64a579572 0xd141ac8d0787e6) (w 0xa8415382b9033e 0x1ca44a78269076a 0x1ffc35687330e2a 0xf245be4eff842a)) (q (w 0xa9415c8d0696fb 0x34741a38359033e 0x19a432f4d07860a 0x3cbe3d581f50b7a) (w 0x84c79781690d89 0x3c1c13382611a0e 0xc1457a8b050762 0x2b1c38a872912a6)))) (q (q (q (w 0x3bfc3ff86ad0e66 0x236444689491216 0x295c5098ab9117a 0x341e4a389550d62) (w 0x254c1828b05129d 0x2ae445e8a1311b2 0x341c03689510d6a 0x1b12683c94714ae)) (q (w 0xa8277fc0970126 0xa9a7a0c27f04c2 0x1ab438a8b7f033e 0x3d0c1338f0a9e87) (w 0xd1c783835f0d86 0x1c543948f411a3a 0x242c4aa86b10d5a 0x3d16182888d1292))) (q (q (w 0x133c3e6874f0869 0x1ad42f08edf0986 0x1cac083837e9e8f 0x3d1c2f986f91ade) (w 0xc6410a82a5003a 0xd647a182691172 0x1f5c7a08d1d068e 0x1b4c38a87290fe6)) (q (w 0x254435a86ad1002 0xc147a2867700da 0x2524485821512a6 0x2ae445e88d9111a) (w 0x295c1ea89471426 0x254a7a3cd070772 0x284c4a38d071e8a 0x3d1646c8ab9117a))))) (q (q (q (q (w 0xee41e18b4b10c5 0x1d040b283c49e93 0x1b0c37c86bb02cb 0xdac1af883f1e92) (w 0x1544776474186b2 0x1b0c18f89cd0cc2 0x1b1c35d827f0ef6 0x3a940cf80cf142a)) (q (w 0x2b1c44689491216 0x1ab439487150ffe 0x3cfc3a083050d62 0x25244858b7f129e) (w 0xc1435883d5111a 0x19a4364474192a6 0x34c2de86610f5a 0x1ffc5638f2f0ef2))) (q (q (w 0xa7c79786c5034e 0x9a413382610756 0x8344a983050e82 0x296c5638f450426) (w 0x255435889f90ffe 0x236444689491216 0x251c5098ab9117a 0x1d067a38d0714ae)) (q (w 0x1de646c830512a5 0x1f32776c7ad1e75 0x9041238edf1e16 0x9a41338eed0d92) (w 0xd041a383191e86 0x22344a4890b1e82 0x1ca438a87ff158e 0x1ad436987d70d5a)))) (q (q (q (w 0xe740eb83f09dbf 0xae4163881b07f6 0x32da776c19f0546 0x17fa79dc88d1216) (w 0x9fc141864908ba 0x1be40b28d248bff 0x1fac78e8f3f0bfe 0x3c5418c8f3b0f82)) (q (w 0x22344a48b7f1dda 0x19dc1dc83d511b2 0x1c54563806d12a2 0x1de436987d70d5a) (w 0x34c75241658ffe 0x16f43d686c70632 0x3cf418f865f0cc2 0x594134826704c2))) (q (q (w 0x254c76f8213041a 0x1ab456387290ef2 0x22344a4890b0ffe 0x19dc6838a1311b2) (w 0x1ad455c88bd1e8e 0x295c3a0806d12a2 0x143c5504165928e 0xedc134894e8bff)) (q (w 0x27f415147418e66 0x226e35c889a8ef3 0x1bba46cc2691dd1 0x157a52bc385071e) (w 0x315a3c4c6fb0f12 0x2a8632886530c6a 0x2f4a55cc2690761 0x3561da83b101aa))))))) (q (q (q (q (q (q (w 0x33da5e9c07b0189 0x33fc1a78df51b62 0x23440d4c578456 0x20fc6ef8b4c9a0f) (w 0x1b4c3f7874712aa 0x3b7e50989470d72 0xe0c776cf230ca1 0x1d1c1f382b91dbe)) (q (w 0x1ae450983590da6 0x198a78ac165128e 0x25340698f238b76 0xd4467f86bb05f6) (w 0x283408180870116 0xdd43618945136e 0xf9c40d8311077a 0xae41728efb0ff6))) (q (q (w 0x59444689491216 0x1ab437886d30e8e 0x3bda79dc7ff158e 0x1b0c0d281a3004a) (w 0x177c15985f7010a 0x82c12f826513b2 0x19443138e2f0c42 0x2be435686f10622)) (q (w 0x16ec40087f30ffe 0x3cfc7728df69e7f 0x3cec62b894d19ea 0x242c78a894f12a6) (w 0x284c486888d1292 0x25540b289470d72 0xe9c65e86209dcb 0x37d413a82ae997b)))) (q (q (q (w 0x3b9677289509e2b 0x23ca79dcb0707cd 0x3bec7764ee59dca 0x1fea776c165070a) (w 0xee43554f3f8772 0x273c3fd8f418b0a 0x19c432586950a82 0x1ae415c8efb18c2)) (q (w 0x2d5a77dc16512a2 0x25140b88f2117e6 0x3bb40b286b91df6 0x251c5098ee512a2) (w 0x3b4c1f34bf391e6 0x3b4e35c87470fde 0x185a772c1251465 0x5946da822b0b8a))) (q (q (w 0xeec78f8e269ddb 0xf8c2dd82cd0592 0x1d1c76987f307ce 0x25342f786d31002) (w 0x59419b888d1292 0x3bb4769c9550d72 0x284c4798359129e 0x22f45f9863b128e)) (q (w 0x133c76789529ddb 0x242c15c8ecf8ff6 0x1fbc3eb888d1292 0x35277dc6b90da6) (w 0x24c42dd80a7191e 0x206c38184c31c4e 0xb2416783d70dea 0x22f419b888d1292))))) (q (q (q (q (w 0x1b441b7837502ca 0x284c40087f30d5a 0x3bec76789470d72 0xdd41b787d70fde) (w 0x253476985ef0da6 0x284c44689491216 0x3564aa89470d72 0x3a6a573ced515cd)) (q (w 0x18ec4868c570b8a 0x3bb44a780d502ca 0x35645e8bf311e6 0x177c2ee80270d89) (w 0x1884312864108f6 0x1fac78e8307074e 0x32fc1668bb103ea 0x2b1c3f983e707c6))) (q (q (w 0x1ffc400874715f2 0x254c4a285bb0da6 0x22344a4890b129a 0xd644a786770d72) (w 0x295c13b8391107e 0x3b8c6c2483f82ca 0x2b9c15a85c51a66 0x5941c2883f0456)) (q (w 0x184c2338694907f 0x318a573cc610ce2 0x150436489cf0992 0x197c633869905fe) (w 0x17b42f885f304ee 0x36cc2ef86ef0cca 0x242c6fb820b0442 0x59431d888d1292)))) (q (q (q (w 0x1fcc3ff8ac712a6 0x2b9a631c94d1002 0x254c2dd8c6303fe 0x251c5098165129a) (w 0x1fd467b4c638c76 0x30ec2f58033089a 0x8ac67f834f0b8a 0x3544a7883f18c6)) (q (w 0x59448688bd17e6 0x23cc4a386b91426 0x113612c8b9c81ab 0x19aa41fc20b06a5) (w 0x140634186870a02 0xdd4335cc1d0c5d 0x1fec1f383bd0776 0x124456486d30e8e))) (q (q (w 0x16ec6e586250c4e 0x22344a4863b12a6 0x2be44a6826912aa 0x251c35c8a130ffe) (w 0x13242678cc4917b 0x22f44a882c51593 0x242c36987470fde 0x59419b888d1292)) (q (w 0x25544a386b91426 0x124431748bd929e 0x2e7657c8dcb0c4a 0xeec1f383751dd1) (w 0x1fec3a38715077a 0x22344a486d30d5a 0x1ae45098165066e 0x17641348955128e)))))) (q (q (q (q (q (w 0x74407b819097e7 0x57c6e68f0d1832 0x252c30383b50dde 0x30767848269121a) (w 0x108c17d86730669 0x65c0af807d0e82 0x5941c180f70322 0x7444a5890d1832)) (q (w 0x3c346e683b48ce7 0x7440c947418772 0x57c6e6807b1832 0x24344a583b5183a) (w 0x19d260ecf0904d2 0x1ec6ea81970a2e 0x74433986ef0c66 0x30741df88631832))) (q (q (w 0x3b7c3688b650e82 0x3c242e286ad0ffe 0x2fcc15c82c31036 0x284c0b2890d1296) (w 0x253c13489470d72 0xb143fd4517917a 0x1d1c3f78ac88ce7 0x254416286b90da6)) (q (w 0x242c4aa894f0a2e 0x59419b888d1292 0x3544a38a1311e6 0x1244107866a8a2f) (w 0x29146e586250542 0x16ec3ff880315f2 0x1fec1de83bb12a6 0x9a431d888d1292)))) (q (q (q (w 0x12443e9862e8e83 0xbfc6e586250d92 0x16ec3ff8b0515f2 0x18ec446894912a6) (w 0x1d0415d82bf04d2 0x16ec5ce87fe917b 0xeec36487d312a6 0x1d0415f82bb117a)) (q (w 0x25244a6894f04d2 0x1d0631d86b9111a 0x1bbc45ec6331775 0x180c63085c5173e) (w 0x5944a38a130e82 0xb1435c8f3e8e83 0x2e763f58f1c9593 0x13c68986c9060e))) (q (q (w 0x189450a82a1047a 0x2be45638a4507ce 0x1b4c3ff88030e8e 0x252448589530b76) (w 0xef41dd8269111a 0xb1433b894d0ff6 0x307a5f9c94f12a2 0xf943a3870b0e62)) (q (w 0x253c13482c50d72 0x2b8a398c16514ae 0x27c4261849b010a 0x306435586270c72) (w 0x318433885ed0c12 0x218c2e28b9f0dde 0x24344a58731077e 0x2b245f9894f04d2))))) (q (q (q (q (w 0x1ae40b2874112a2 0x3c62398ca13128e 0x337451949f1858a 0x206c25181d10906) (w 0x108c26a8c1900fe 0x19bc2308ba10ae2 0xf9c1ac86930d32 0x8bc150870b0e8e)) (q (w 0x252c2f485e70416 0x5944a386b9121a 0x28ce3a08951058a 0x24c425b80851235) (w 0x37dc4a285e50986 0x28cc3048dd50d16 0xb140b28947121a 0x28ce101874112a2))) (q (q (w 0x1d1c3eb8ed907cd 0x37da52bc6b90e16 0x17b432487dd18aa 0x295c150820b0bd2) (w 0x218c2e28a330c4e 0x9dc4f883bf0776 0x2fcc2ec87310406 0xb144a782691592)) (q (w 0x145c33b874112a2 0x594446894901aa 0x23cc4a386b91426 0x18242b6869881ab) (w 0x2be431245178722 0x3522b6c5bb0ffe 0xd3a06ac8f31dfa 0x2832398c3230652)))) (q (q (q (w 0x3bfc66047418136 0x27c623a8af6911b 0x188a519c2211bed 0x40c1aa4a579dd6) (w 0x302564c1a50416 0x1ec0cb4ae38292 0x3c0476286ee95ef 0x59406a8381070e)) (q (w 0xfe41768f0097e7 0x2fce06a8bf307ea 0x27f60d289fd054d 0x239a60ec6c51981) (w 0x3ea60fccc30c1e 0x214105829d056a 0xb2c1f34c558572 0x1f92631c3610597))) (q (q (w 0x28c25aec11f16ba 0x130c4cb4a31811a 0x33161788dbe991f 0x2a62713c35b0d85) (w 0xb0c5184e9b811a 0x238c30188e69463 0x11ae23580449d9f 0x3b4e4a084c51051)) (q (w 0x26624e3c163138d 0x3b562db84d50a92 0x1a4c28784670ae1 0x322441a4ed98d2a) (w 0x2c3441b4c8995aa 0xe3c4064ad595aa 0x3b7e09a8354961b 0xad2771c09b0349)))))))))) (q (q (q (q (w 0x3ab2776c2dd0442 0x1a52756c209001e 0x15fa77dc671072e 0x378277ec7930a3e) (w 0x123c5aa4f01913a 0x3c661248c4e9e1b 0x13ec24680971c19 0x15fc2c08ce509d2)) (q (w 0x273c533845b0de2 0x58c2c587ff0d5a 0x25e449088a31c1b 0x21da790c99310de) (w 0x3bf45ab4f3f884a 0x271a77ec9cf13f2 0x15dc29349c78b16 0x27e44e78b5716f6))) (q (q (w 0x31ee4c18c7a9e87 0xd3a242c0690909 0x1aec3e641e983d2 0x16442c7875a9e8b) (w 0x243c42f89208b23 0x1ae4479485f8802 0x1bc46724f47928e 0x3d2e0b88efc9e93)) (q (w 0x1a027a6c2271bed 0x7d27a7c5cf0b96 0x1d641b78375077a 0x3d4e2d6857e9ea3) (w 0x236a7aac6030d31 0x1d427abc945023e 0x10142f34f5982d6 0x133c3ad440b8816)))) (q (q (w 0xbac5e94f5b8b0e 0x3d762e285e897a7 0x16027afc4cf0e25 0x1ffc5338f61891a) (w 0x18c47604f638b12 0x3d9e03d80c09ecb 0x3027b4c07b0325 0x2fa7b5c0710142)) (w 0x4dc0ab4f6d807e 0x3dc60a680c89edf 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(33,7822338328240803946633),(54,16712081601),(55,13651113095330943262770),(58,58337054090517623562469515),(72,35063092006408789804113967),(106,14362869846),(118,63475173277808086433841299),(125,11677712430),(127,544757697290793403921059741836),(128,121508719665298),(165,16175136961),(178,14362787926),(187,1278107),(188,64080595611984007657504902),(192,828762948898177171),(223,2028471242602572963435951522136070),(239,80273610948643),(244,58639691477385238230941830),(245,873792345753075846),(246,873796743799586950),(247,124804368777350),(250,14905419600110310195234),(251,873791246241448070),(252,873793445264703622),(253,873797843311214726),(260,107214464712872),(269,10846928735012546469894),(270,10847144907794660253702),(271,10847144912192706764806),(273,1121523315976298665),(278,1040455770549117063),(280,69823804979453883109982342),(281,75264524642109965081100456),(282,1035923583082487942),(283,1035927981128999046),(287,103367400751576146292432918),(299,109413823348873),(305,1277979),(309,113643749955256794804297784),(311,10994736874783114616842),(313,11678351531),(314,11544125578),(344,792729752825872427),(357,96718788228417968478093329),(360,2271877479334687806636249575604240),(388,11289920813158069854226),(390,12081062034),(391,287236849347309189185243791398),(395,112443752355270242096283730),(407,932353986194964614),(500,2914918868503589240846),(502,1121528813870399686),(509,117659959230487),(517,15571148995),(520,14794739153262386675778),(525,136904567341208),(531,1121523315976626377),(535,132506990485703),(538,12027664488512367419398),(539,12027736546106405347334),(540,14462706768234112671750),(541,14430101705),(542,1121523315976560841),(544,1121523315238314134),(548,1121523315305160857),(549,1040450275608289415),(550,1040455771153162409),(551,1035941177416278150),(552,8486466158039662133442),(565,1049431081818857606),(569,12618009843415447429145),(574,12175256455500821782538),(575,12175328513094859710474),(576,12175328519691929477130),(578,130305953980587),(579,13691871370),(580,13826089098),(629,12470404365078758055954),(630,12470512451469814947858),(631,12470512453668838203410),(633,14363033811),(634,117661972979858),(635,14228807826),(640,931043344366741608341088698420),(651,1121523314298642585),(667,68916704763853643288092819),(693,9187505488733100589209),(694,38689869460746878073782314),(700,100067437764751),(712,123314123386407213708361757),(723,284758853980834210783664201807),(724,3247018808625516978190),(734,194620672491619),(735,194621209362531),(736,194621209395299),(737,1884387),(738,227),(766,13282160193960348811304),(767,8892357585753643434160),(768,13282196226605859799080),(771,132506654736553),(777,1080992019110232232),(778,1117020816129196200),(779,9150666051479267508390),(790,1639370194860736556),(791,1639371844329504812),(796,131957301805228),(807,106115221594272),(811,118761684885575),(821,277331515718200797126260490274),(822,1675405039931916340),(825,38689795615202895076909088),(826,136355885252788),(852,1035891143395270746),(854,28992077918),(861,14351864145614343323654),(862,113256879095883),(863,14499438098204019736582),(864,14647012050793696149510),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,3449143),(870,1400676665629884486),(871,1974501),(872,3547451),(873,27717009502),(874,3252489),(875,3186959),(877,3252501),(878,3186967),(881,3514649),(882,1288115261643423758),(883,3383583),(887,963869287847886934),(888,3547423),(890,14499591230488700059682),(891,14647165183078376472610),(892,14794739135668052885538),(893,14499591248083033849922),(894,3187043),(895,7121253952754528550958),(896,3186983),(899,2150183021712667094620374800023562),(901,3383599),(903,47151575223099863796547598),(904,28411527860064937077555214),(905,14315123807345938333762),(906,3547439),(908,118761685901447),(909,282280554095039643588122443794),(911,3383607),(912,19940752691209069401735408180477222959),(913,69519949760650745286623279),(914,100059182391339),(916,3547447),(919,3350841),(920,103916131229862),(921,3416379),(925,13208332681418425950255),(928,1288079526509010976),(930,80273610948709),(932,3088705),(934,3547457),(935,3187015),(936,2028448957264014187361744988487686),(937,3219805),(938,14647165200672710262850),(939,3252597),(940,14942313105852063088706),(941,15052993570294320398402),(942,3285353),(944,2068998919981883390543564107759622),(945,3187019),(947,3318091),(949,1508763056686776390),(950,3481935),(951,3514703),(954,3187027),(956,1292559484488859662),(958,61479228978961233119319965065135325250),(959,3449175),(961,12655551931824233791558),(962,131957301878956),(964,2434136767347830231678982132613144),(965,316949224232488240312916312096),(966,2842911),(968,32342381650910976496230442),(969,3514715),(972,3318109),(973,247616118703174372530829410332),(975,1035908187906162790),(976,80273610948722),(978,3514721),(979,1080944184179867760),(980,702641815480746012),(984,106114683740217),(985,792729753228730503),(990,1116972981198831736),(993,2973999),(995,1288081172622188566),(1002,80273610948714),(1004,3481969),(1005,702645114417455128),(1007,544755279439118145865691332752),(1008,8486186851289478258711),(1010,1288077325875019802),(1014,136355079839911),(1016,3449209),(1017,3449191),(1018,7896138818633998917771),(1019,576509136654090295),(1020,2028466291749516060052333485178886),(1021,4722789856972772868128),(1022,2810167),(1023,27918336094),(1024,28186771550),(1025,28455207006),(1026,113812943519879),(1027,38688983926947801589170246),(1030,1026919683100868776),(1031,13761568335255637671942),(1035,11806492703664302719005),(1048,684627416971264024),(1053,106115020226720),(1055,828762948696719399),(1066,23287824478),(1067,1121531013564825817),(1071,70374918840387),(1083,12618090910408166268998),(1084,74962256293719262833090758),(1086,9663946777),(1088,864771402066083904),(1089,34458149440711615975153682),(1090,2454431560583041301546289728946210),(1091,1035943925054292115),(1093,927821796849270862),(1094,2028404388097315963414624241598479),(1095,1085473625686253728),(1097,80273610948698),(1099,132504104575136),(1101,53330676514872),(1102,2810143),(1104,10551947485560401297437),(1106,9150670554529273585864),(1108,1597595),(1110,127008023109836),(1112,13893206214),(1116,106115490054193),(1117,1121523863249158325),(1118,136905372786861),(1119,18777373921608059592012769921887248418),(1121,12765570287955625000989),(1122,116009685147786),(1123,927841585306451985),(1124,972895730904776839),(1125,819734304602726454),(1132,411078879733990671016301315874389947121698),(1165,3357523620038594265102),(1230,783705507583754289),(1231,1117005965339533409),(1232,196819561537603),(1233,196819561537571),(1234,1360113478899417105),(1235,2629919),(1236,1035945575462789254),(1237,2941231),(1238,8412526040113757782109),(1239,1117019159009239136),(1240,1117019161626460249),(1241,1035913683047817277),(1242,1117024659184681049),(1243,157236269940758),(1244,10552654568846659166230),(1245,316941062212147251711582584846),(1246,316949224343213728106459562016),(1247,1121528264047395029),(1248,8412692696941886718105),(1249,13872496542763753201752),(1250,15435874331),(1251,316941969976580766935808188438),(1252,3088695),(1253,13893189647),(1254,4722911482202540408888),(1255,4722803383716721393696),(1256,1035907086716551265),(1257,1080990364070625377),(1258,2028448957264014187371642338213922),(1259,3481959),(1260,38689869460746878073749542),(1261,1035907085977903119),(1262,4722911475605470642232),(1263,4464634545523806421080),(1264,13892149319),(1265,100617260548153),(1266,127008023109834),(1267,74962256293719262832951494),(1268,13892804747),(1269,113812742217863),(1270,11142297321521979711530),(1271,136355549151352),(1272,13355929156955451023407),(1273,113812742398087),(1274,96718788444595699400957984),(1275,1080949679992873053),(1276,28723642462),(1277,19261292638),(1278,28411490944058791521599502),(1279,10551974509359336529975),(1280,1080949679992610877),(1281,13892698183),(1282,13892116495),(1283,101167352135703),(1284,108205613165563492789141574),(1285,8412683683694915035271),(1286,157236269940750),(1287,1288082825849348110),(1288,8855198355534348337206),(1289,95),(1290,1360145914559586318),(1291,12886081569),(1292,932354531118497878),(1293,11437526296992653131814),(1294,56825896802486888877424785),(1295,113813212414091),(1296,7933005284633293947047),(1297,1364642366287462414),(1298,1288082823433101326),(1299,2629947),(1300,725165861937872960),(1301,1044962122311065775),(1302,559606930624056423382736355374),(1303,1121523864993988761),(1304,316941062212165265560336252945),(1305,828762948831142057),(1306,55314591967526261657600136),(1307,240188780772721979183956623392),(1308,1085473625417785504),(1309,105563317870616),(1310,316941969902793790644325449754),(1311,2580767),(1312,12885958746),(1313,80273610948704),(1314,3481903),(1315,3579091739248066830361),(1316,2547999),(1317,963870386218524806),(1318,11806461196059701379097),(1319,20335034462),(1320,38689426680315922522431502),(1321,869298093920985248),(1322,106114617548960),(1323,13356375013869389955087),(1324,1040432131183337622),(1325,3514655),(1326,1121530462063755417),(1327,1116998272918749241),(1328,7932924192900087103622),(1329,14430003350),(1330,1085473625686343855),(1331,3416411),(1332,27506309415048039130251290),(1333,127008023109774),(1334,136352327802993),(1335,2744607),(1336,16644055153),(1337,16174915760),(1338,16644571265),(1339,136351656714294),(1340,1040432130981970062),(1341,13892698187),(1342,1035891143059628115),(1343,126450683011155),(1344,85769557909565),(1345,105558955417664),(1346,15503745190),(1347,13208413754460270542886),(1348,684613671464960032),(1349,63228831621216),(1350,6442688539),(1351,10469769243),(1352,136354877939814),(1353,923333041904107668),(1354,118211795427475),(1355,126454307012635),(1356,576512431497592846),(1357,16644964481),(1358,16711983288),(1359,136354811551958),(1360,75264524628591470422917293),(1361,247614002861602096447494873094),(1362,127007485730951),(1363,16174678121),(1364,3449203),(1365,132503567728809),(1366,7084382987553988771984),(1367,79172421296218),(1368,1695939),(1369,1035927975893524519),(1370,7969898772231695442056),(1371,38690090848697360352739384),(1372,1414189110893363247),(1373,113809588076679),(1374,15200693613227128848416),(1375,38688024574644483155820570),(1376,1400645325454360590),(1377,2028404385074964498368057458114566),(1378,2028404384168011861222355525255174),(1379,3416435),(1380,86444985328475522579300366),(1381,1360145914492403726),(1382,113810661818503),(1383,1914056233065988134),(1384,11879669898),(1385,131949046538257),(1386,1116998270905163831),(1387,38688024574640084572438554),(1388,1116988373153439787),(1389,4722789871818260496410),(1390,927820695659618382),(1391,96718788480624496352821280),(1392,131955220938849),(1393,65590129361330985631858828),(1394,1666395090623021111),(1395,75264487744095128357609640),(1396,131955220938830),(1397,136355885293748),(1398,79171280035855),(1399,3481963),(1400,103915594293390),(1401,8486322025257252274310),(1402,1414193508939915290),(1403,66497856833787026402869393),(1404,3416427),(1405,98967590600800),(1406,1085473625686335657),(1407,13355960682153647882282),(1408,35063092006408789468790858),(1409,1670894292203814954),(1410,4722848419710847303727),(1411,16175136817),(1412,282280555275775397087943393298),(1413,1612416766616289350),(1414,75264044819574826139541676),(1415,1040449725315760270),(1416,8412710712439907877058),(1417,9150670557827942875336),(1418,968389382498336903),(1419,100616455241779),(1420,1116998273120706712),(1421,1026942225236975816),(1422,1035933475129811008),(1423,75264635363109006095352008),(1424,1914089222441615402),(1425,8486326530506415587462),(1426,74960522106096258303393944),(1427,136905573728361),(1428,106115221528736),(1429,977398780709625990),(1430,932353984919879819),(1431,136905573990569),(1432,118211594494102),(1433,819750799357165583),(1434,1288077324331466777),(1435,828762948898046099),(1436,1085495616254476457),(1437,16617114724944771795730637837180223498),(1438,2028466290842674116885172300431366),(1439,28411823044005510519136270),(1440,916185041101089603360561643547),(1441,13873054995715153789016),(1442,118761685942470),(1443,109412682498185),(1444,136905372786864),(1445,869298094524833945),(1446,931027632500050764523907579929),(1447,12765628834750780792861),(1448,1040449725517127830),(1449,932353986195153040),(1450,262466865186225991416331452422),(1451,576512431497625622),(1452,564555065922452710034360025104),(1453,38689869442725882091987023),(1454,3209985700644520198170),(1455,4722789864667475001361),(1456,132506721984657),(1457,1085497268139040913),(1458,1085494518957400233),(1459,123314123386402266375880770),(1460,869295894494970001),(1461,8154037394664548139040),(1462,1035925232752582790),(1463,106115221422237),(1464,1040449725516931207),(1465,869289846577012881),(1466,576512435457097750),(1467,55616491349509745386070151),(1468,106115221397657),(1469,3514711),(1470,963876435814318166),(1471,576512432705716250),(1472,4722789852024635015190),(1473,931043344366741608341088960596),(1474,118761685926023),(1475,136903627759817),(1476,13893189767),(1477,1035926881885814886),(1478,1950088878576943126),(1479,69521204589670402503540930),(1480,8486331036855090659496),(1481,1896072624640639046),(1482,1085494518957547718),(1483,14564352151),(1484,13208413754460270772294),(1485,1121523315976634537),(1486,123324084731801904668377138),(1487,1121523315976364201),(1488,70126220951343373106135234),(1489,1040455772629557383),(1490,1121530463808970968),(1491,172629432877098),(1492,1080992019110232231),(1493,190221686366282),(1494,74961333870937287085834423),(1495,7302553858654636807934968194465862),(1496,123616834470152191827386402),(1497,1396163716999209010),(1498,13208413748962376736809),(1499,576512433376870426),(1500,1040450275608510671),(1501,136905372827879),(1502,1288072926284955665),(1503,96718234826095207838384153),(1504,1121530462130938039),(1505,123616539322239865447612450),(1506,38690090763108074094198816),(1507,1288077325875019790),(1508,299615645461891771489036132384),(1509,810743601982406702),(1510,58337349238422802915295372),(1511,100615380738099),(1512,1878060425422848074),(1513,8892109854235006476430),(1514,10551960978765352484889),(1515,972895729294188627),(1516,828762948696940713),(1517,7464543302034975121872213387386988),(1518,2332724719933924086383570313297926),(1519,15975456864322930016288),(1520,106115489857593),(1521,2941275),(1522,1080977172481187894),(1523,8486466158039729242251),(1524,8486466158039796375752),(1525,8486466158039796351170),(1526,106115489013809),(1527,16616688715104353167133541411229655046),(1528,7158129430351393734795),(1529,963858291724787798),(1530,1666466560019808338),(1531,16175136989),(1532,2271889873848535090615370251567138),(1533,4722789856971967430685),(1534,869298094524833937),(1535,103370794952484059514847247),(1536,72542670448848202592682128),(1537,8892393611801749258441),(1538,118761685434451),(1539,3039579),(1540,869298094457725081),(1541,118211594018951),(1542,901329760518984575619112189995),(1543,123615579938415747535069194),(1544,3579078226248617820189),(1545,1000292125438272184708288053282),(1546,7627077366491404415415201427030088),(1547,6937420966373282454330931436748870),(1548,1026942224498704541),(1549,70427898814747242860322966),(1550,16616688747293212372292601787174699014),(1551,75264229273503114548084790),(1552,1085473625686147217),(1553,1085473623807074449),(1554,103367400792108542938767439),(1555,122407429021691294494851138),(1556,869298093920854161),(1557,14564319433),(1558,68915893012521213693763723),(1559,1085473625417711761),(1560,1085473625417687185),(1561,7564079388915934544008),(1562,118761685434439),(1563,1630361895557636173),(1564,2434149150677748454006948261855266),(1565,127008761258150),(1566,15200693613226860347424),(1567,16617195862012337906097615701350211602),(1568,1080992019110232241),(1569,127008090284233),(1570,118761684885527),(1571,13761721467540317995042),(1572,1666395641519685651),(1573,1121502422705299632),(1574,132506990420113),(1575,8560329705972183711912),(1576,100616455241874),(1577,136905572950073),(1578,51680335159311),(1579,8523269561548874842287),(1580,9187505488733838868674),(1581,1080963972637048849),(1582,1121523865061171353),(1583,70428452361209932601024662),(1584,136904768413877),(1585,96718788228417418722279441),(1586,792713258406576143),(1587,4722888963654916227154),(1588,136905372410025),(1589,104575551798932480008134679),(1590,1121523865061089449),(1591,1121523315305275561),(1592,65288783422205408773849233),(1593,12766061181414520012826),(1594,1121502422705299616),(1595,262473514573395310948597170186),(1596,136903694680245),(1597,98967590600818),(1598,100063142076470),(1599,1044962122311327951),(1600,1035947225669820618),(1601,576512433376804890),(1602,13208386729564038815814),(1603,13893156879),(1604,1116992773347090489),(1605,13208765036330985783399),(1606,72846340947973834312057026),(1607,131949046538319),(1608,932356186828841099),(1609,6937391252185562137352696987500616),(1610,3357523620038594265105),(1611,118761685901513),(1612,1026942225639629000),(1613,972895731106373779),(1614,132506722083019),(1615,9187564043225576104141),(1616,136354006221005),(1617,1288079527045947424),(1618,1117020815256895700),(1619,1558297154291458130),(1620,113812742193227),(1621,511805949951477851509452113648690531991618),(1622,1630361895557480459),(1623,680113918785617946),(1624,14564352146),(1625,1040450275608486035),(1626,1040449725315375251),(1627,1842008533760172038),(1628,117269494144196338226946082),(1629,14942272563556993163270),(1630,901329760518984575618105368620),(1631,11806492703664101392409),(1632,122105197422654854925770786),(1633,819754099772031030),(1634,136905372278929),(1635,1396163716999208998),(1636,932356186829086859),(1637,262466865186225991416331493382),(1638,96218408665226),(1639,1044962122311000233),(1640,869287647553724561),(1641,869298094323531929),(1642,106115020071065),(1643,28723388481),(1644,932341891634348177),(1645,7121294492848293650486),(1646,8117414157133615882380),(1647,1049465169229701254),(1648,1040428282691272873),(1649,869296444452053046),(1650,1288079523354746894),(1651,136355885244596),(1652,8006855301971831169081),(1653,132506990420143),(1654,96218677100583),(1655,968387732895309959),(1656,1121523865061097589),(1657,7969961822627082592394),(1658,16174669997),(1659,873796744135131270),(1660,8486470663288824971398),(1661,79172421288015),(1662,16616688737389691836617105506075492358),(1663,1040432681274695830),(1664,4624869764775942602002249773301894),(1665,968387731553378443),(1666,684600475714592801),(1667,963849490866233359),(1668,6442836011),(1669,968391031765778567),(1670,1040455773166624934),(1671,65289410746611903719719060),(1672,8486326528305781686406),(1673,2089335797133173826439968242941962),(1674,13651113095329869389879),(1675,15369437304),(1676,1878064824006098994),(1677,4722789847626051567654),(1678,1396179110161997862),(1679,7584038929),(1680,125908511481958),(1681,977399330801049742),(1682,29922832695026112912244742),(1683,977399330532155534),(1684,128107534688406),(1685,13060772240176380764199),(1686,13651108582381641228307),(1687,8486326528305781686415),(1688,118207567044679),(1689,127008760782983),(1690,9150553447189965881490),(1691,130873009199294453656182826),(1692,1121528813870399654),(1693,13355960682703672369199),(1694,100615380688935),(1695,14832722058),(1696,108208048433055081740124230),(1697,1049465171377447046),(1698,1035947225669755014),(1699,136905372827849),(1700,72544146377539579370864806),(1701,927847083938684992),(1702,113262583488576),(1703,131951059927119),(1704,576514084724662289),(1705,105560700215360),(1706,113259362263136),(1707,4722789847075960176654),(1708,4722789864668481716246),(1709,1540279456911474743),(1710,7563957791726800871560),(1711,131955221332032),(1712,864787894874734625),(1713,125907906732129),(1714,1080990361252012111),(1715,131951865233435),(1716,1080981572138311766),(1717,927847080649941007),(1718,797233348962942992),(1719,3367548648892260790728930442054176270729756678),(1720,8412584591307564245134),(1721,1062949579429642294),(1722,8412526042313250930856),(1723,864790096045736000),(1724,927847086019190848),(1725,105562780868672),(1726,824256600088977543),(1727,864749957629435968),(1728,132502963724459),(1729,864770299802542144),(1730,8523413693231168536710),(1731,8486466149785069477952),(1732,101716571013289),(1733,127008760971335),(1734,121510397894802),(1735,869298093987987513),(1736,1288081174165692441),(1737,131955220553818),(1738,9150287705671201398812),(1739,1116976276981891161),(1740,9150634525731381903510),(1741,224308023312483),(1742,1080977173152276544),(1743,16107815056),(1744,131948509667345),(1745,7464827993182210142120247191535660),(1746,79171347497039),(1747,927825093706129432),(1748,8486321992267675230262),(1749,684626315781611544),(1750,2028466291749516073564784185065478),(1751,1121502421899878560),(1752,96768768532615),(1753,9187577558973266985127),(1754,12416573609),(1755,111225898316026438285582384),(1756,111225640025577860217970735),(1757,65289410570967669760229521),(1758,1121528814205984944),(1759,136905372336297),(1760,132506721837225),(1761,1121526065158389941),(1762,104576031423286146071388186),(1763,69521204589671502350762184),(1764,131957033476281),(1765,1630362445917470767),(1766,117658213859355),(1767,70428415445186744212054163),(1768,13624369298),(1769,69521389052605890301542534),(1770,9003074067446503940253),(1771,1121502422369714342),(1772,3579091724402445123609),(1773,1121523865061171383),(1774,117657945710681),(1775,136353804386393),(1776,12618090910408166268950),(1777,869295345208991904),(1778,869295345141883040),(1779,16443400371),(1780,7896134288640320413774),(1781,1103483076057931942),(1782,6752183951195412414550),(1783,70428415467721786926940354),(1784,83570534850647),(1785,106115221545133),(1786,96768768655499),(1787,101167352152230),(1788,9003092092840800911532),(1789,128104850071694),(1790,113813144846474),(1791,69521130766659259036942470),(1792,1044952773643403353),(1793,896308694488260742),(1794,96718788444595699669393440),(1795,918845935957803149),(1796,7121262966551994310710),(1797,909827189817065526),(1798,174243681544441050604823563028229368578077),(1799,9150562451642387767445),(1800,614088687900872197106937569428),(1801,106114214731921),(1802,1425454),(1803,131957301805227),(1804,1582191371073917348503010435743750),(1805,13691871387),(1806,824254949143756935),(1807,18112759891526742782501747786997104674),(1808,13208386729564038815782),(1809,128106460790951),(1810,779940913955108980018349604893),(1811,960671696029278924051612762146),(1812,106115221594288),(1813,106115154485424),(1814,68915892985501815422681256),(1815,130303940485286),(1816,15906463915),(1817,869298094457921712),(1818,13208337187767973437478),(1819,224308023345251),(1820,7121276478999942758446),(1821,8486470661086043488339),(1822,8486313020257289437351),(1823,16175112368),(1824,69521204589668203077222534),(1825,132502963740838),(1826,75264635363083714307678375),(1827,113810930253963),(1828,75264635363083714307678358),(1829,7084252339176946802713),(1830,113812742463633),(1831,2028374673607142817089751238328326),(1832,828762948831158441),(1833,17115838912022541379696567684838801414),(1834,2089335804690251633263741172465674),(1835,58639691477378641496719494),(1836,66497856869815823421874316),(1837,1117019159076413545),(1838,1396146123604934675),(1839,1116991675178483832),(1840,1540348726748053526),(1841,104576031423285595711594522),(1842,13355924648408021327914),(1843,16174678189),(1844,1103500670391722134),(1845,1049431082355728518),(1846,9187577545228230860983),(1847,1067447680156934282),(1848,7637744776267170939016),(1849,569508035411287266775788642451),(1850,968375087236792473),(1851,13651113095330339184727),(1852,132504641470633),(1853,1049439880529477801),(1854,963879731866034322),(1855,122407908650548009623896081),(1856,124806650757288),(1857,74962256293718160435437736),(1858,564559297457987292910505246854),(1859,8412526040113757872262),(1860,1121502422705234089),(1861,108203325485551235583762502),(1862,13872496542763753201720),(1863,123615100178949695544115210),(1864,1085463728873414798),(1865,18777373889419200718953653516160606242),(1866,103367622207080622914215958),(1867,14905496164052754554914),(1868,824254950485901447),(1869,4722789847075288956945),(1870,968375087236792467),(1871,1040432681274720431),(1872,13892935819),(1873,132506721984681),(1874,1396179110161997846),(1875,4722789864670293966862),(1876,810742502202212376),(1877,98967590600810),(1878,1026919682631098536),(1879,927840490828922958),(1880,8486430115490425069607),(1881,134703060787329),(1882,113256140496911),(1883,28412671562706054902186006),(1884,106115490054177),(1885,16711983320),(1886,11142869348493644128270),(1887,136355549028417),(1888,594269253716565678909459382412),(1889,869298093920878737),(1890,869298093786661009),(1891,9150666051479267508263),(1892,10551960998557769793553),(1893,3948013085731368206353),(1894,1288143306438172704),(1895,9187527987483609186358),(1896,112736502093620529255030818),(1897,113259362271329),(1898,58491062446367912084334588903823769617),(1899,1040432681274515591),(1900,9187577548526832779416),(1901,747804643539490373091471999016),(1902,10847144907794660253719),(1903,64684320575451787437424774),(1904,74962256293718159898493070),(1905,10551960991960700026902),(1906,64684283546847403920375894),(1907,56825417187140972093513867),(1908,411078048925814595148352666896638757109794),(1909,13892149263),(1910,824254950418817166),(1911,896302744545095595916033155121),(1912,1914089222441812010),(1913,8523413693231168536719),(1914,131955757809750),(1915,1751936541212762118),(1916,1121530463808970936),(1917,136903694655641),(1918,316941969976585272188394012698),(1919,14942159963120948363279),(1920,10588949062300115591190),(1921,136903694753973),(1922,891425031574052344718489354278),(1923,11437526291494759424041),(1924,132506654941360),(1925,14351864157160289263626),(1926,262471398731836522570574807046),(1927,64684246671374755394920582),(1928,1049465169229701263),(1929,74961296707188076745490488),(1930,96768768704678),(1931,12765583799854018740253),(1932,70126220951324129169359015),(1933,767614100285683728870908674075),(1934,112443752355270242096021554),(1935,10884029392041627942946),(1936,386275981794412958375551033376),(1937,13651108587333000773682),(1938,224307486441571),(1939,3408000),(1940,70372771119130),(1941,136905372541104),(1942,3383424),(1943,549957784193497929607120731413282958934050),(1944,4722884448507866308634),(1945,247607957051759260403119644678),(1946,247607957162471253891663323170),(1947,262474119626695491017844785186),(1948,8892398121998244970690),(1949,96722957944719348637040672),(1950,503637843795665278203456558679590902759458),(1951,12618469225971206258775),(1952,134156257042493),(1953,316941969976580766939499200534),(1954,13466420430076284846086),(1955,117660630130774),(1956,1950108668578209806),(1957,38689205319407381858934816),(1958,1040432681274736809),(1959,1693423836756484184),(1960,20106601885204116591857460577044996130),(1961,104575662488404121990348826),(1962,1121528813870317752),(1963,117659958722583),(1964,16617195854582279560451134473835200518),(1965,1010193227901060132631034298434),(1966,15571148966),(1967,117269973917192982993928258),(1968,12765570287955624960026),(1969,4722803383716654194714),(1970,4807438689516412479535165075472524),(1971,6383294111765278867592),(1972,66497856833787026402918545),(1973,7637672708777528352904),(1974,53198971783200660266270860),(1975,4381530368342877992106098368331910),(1976,55919313131750608111542412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387161,get4 s2387161 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387161 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d66004801316b1 0x3dce002800702f5 0x63a7bac02b026d 0x19bc34a4f7780fa) (w 0x3da61e98f689ef3 0x3dee2518cdd1ba1 0x7a27bec0f702a5 0x19c477c41e983da)) (q (w 0x3dfe56c899483db 0x30727c0c11716ad 0x3076162897d124a 0x48a638c38d18e1) (w 0x3dc0ab46df8dbe 0xff41ff83e89f07 0x1acc1628bc49f0b 0x181e17886069f0f))) (q (q (w 0x25c77f8cbb1f01 0x39e61788e789f03 0x3062560cac1068d 0x3e260ab815308d2) (w 0x64a339c6b70ce5 0x2f742bf4f7b9ef6 0x2a9c2f04bdd8b02 0x3e3610a8e349f17)) (q (w 0x1ae41b285490d0d 0x143c28a81549f1f 0x3e4621685e28a2b 0x250a585cb0b0d31) (w 0x397a7c9c8d706ca 0x1ea27caccc306ca 0x3e5e00780090026 0x1e9a5fdc1c717f5)))) (q (q (q (w 0x3e6600780090026 0x3e6e18284e30cc5 0x27525fdc6b917f5 0x3e764ac8891121e) (w 0x229c4be892513a9 0xae404280c49f3f 0x3e8e1458e669f43 0x1d427d2c6311775)) (q (w 0x394c2944fa789ba 0x17d45c14e538a4e 0x1b1c2c387e90eb6 0x67408b89cf1f02) (w 0x152404b80931ca6 0x20043bf86d30fde 0x273c0cd8f609707 0x1ffc5338b830b12))) (q (q (w 0x6c442d4b838a92 0x2e9e1348ba69ec3 0x2d3a7c0c58b10b5 0x31ac6f04b4f8b16) (w 0x11ec2c14c6b89c6 0x3ab27d5c16f1f53 0x8547104285850a 0x24f461289889f5b)) (q (w 0x6c47a487949f5f 0x1b44ca4b4f969e 0x3b244124f499322 0x6c40dd880a9f63) (w 0xf341e48e5e9f67 0x3ede0eb83f69f6b 0x334a7dcc2691321 0x80c17c4cd38792))))) (q (q (q (q (w 0x75c6174fbb83fe 0x219c0b08bbc985f 0x1f1a7dec1a903a6 0x6b44334fbf8362) (w 0x3ec67d8895e9f83 0x3b227e1cecb1055 0xba41f94fc58376 0x6f40db88369f8f)) (q (w 0x152c0878f429f93 0x3f2e1e88d769e87 0x224a74dce9b1035 0x3f36009800f0012) (w 0x3f3e4b289c710e9 0x3f460db81b11059 0xfd41f982f303b1 0x3e664bf8f989fa7))) (q (q (w 0x397c7eac2e91ccd 0x20f42ad89429faf 0x25927ecc9b50986 0x256c7e64fdb82e2) (w 0x2b2656482a49f9b 0x3e5a7eec38518f1 0x3e627efcea90386 0x36ba7f0c2e705e6)) (q (w 0x20227f1c2ed03aa 0x28e27f2c1bb036e 0x130c7574fe7870e 0x21aa7f5cf991fd3) (w 0x70e7ef8ea90386 0x37127efc7311bed 0x20327f6c1a30f1a 0xf1c63d4fef9a2e)))) (q (q (q (w 0x2a643bf8bfe9fe3 0x3fce0878bff9002 0x3f327fac1d51651 0x2ff27fbc3cb078e) (w 0x359449d4bfd879e 0x3fe621685a89acb 0x124c3f885031955 0x20042f789df099e)) (q (w 0x22744db4ffb939e 0x356449989411bc2 0x3ff6087854b036e 0x43c2a581b717fd) (w 0xd467c454b9ffa 0x2fca7fec3550a7e 0x15943094bf383aa 0x2f061c58bc10d26))) (q (q (w 0xf2c1f9828d0329 0x30c14883f29fff 0x3ffc0ec500185ce 0x14d434485e69fff) (w 0x2d4e2228b52a007 0x22b44f2849b0ca1 0x12da803c2f3200b 0x21e429e50098142)) (q (w 0x2dce0ea8b72a017 0x11c12b84690a79 0x2340b8881c84af 0x15ca806c1a50342) (w 0x1c4062500f883a 0x7641e38e32a023 0x404e1018c0105f2 0x365a80ac9fb2019)))))) (q (q (q (q (q (w 0xf2c616501796ea 0x2fcc6e68b56985b 0x253c1348d1a9b9b 0x1084800880ca033) (w 0x14e45a38a210ae6 0x3407580af0a7e 0x402a510c351061a 0x279a800c4451a42)) (q (w 0x111469088791886 0x8bc6f648798bb2 0x267c4cc49e798a2 0xa9c02881a2a017) (w 0x40062ec9000a037 0x1ab452d87152035 0x344280dc09313f2 0x2b366288d2f159a))) (q (q (w 0x221c62880351a21 0x3d360ff8f4c9a5f 0x2d4a751c24f1d45 0x185a5a9cd0d200e) (w 0xe1c7a650078692 0x2ee42858b44a03b 0x111429e501f888a 0x3f1e1e68fc6a043)) (q (w 0x408e40680091645 0xae464acc951055 0x25947e783f317fa 0x409614c8fb51efe) (w 0x16dc2c28b430d55 0x1bac37387f10f46 0xfcc5fe864b201a 0x2d0e0a585ed1fa6)))) (q (q (q (w 0x3c10480091d09 0xf24813cdf71d0b 0x1b47e390251686 0x2d0e0a585d3203a) (w 0x3a6a812c06d1fad 0x27748124dcd9b9a 0x2d0c74dc3590702 0x52c2f6901d0206)) (q (w 0x1aac0088c189687 0xc9c6f68fd30c96 0x8bc1e4830b1c66 0x3f1c1a88355101a) (w 0x3a6c0a586050ba6 0x40740a585ed1686 0x38cc179900c8c0b 0x40c071830d0792))) (q (q (w 0x2e44751834e9687 0x7c40784e9b8532 0x1dcc36a86db0072 0x14140bf80cd09ae) (w 0xd6409e813b08be 0x23404b8b431d36 0x40c6ac8b571532 0x296c37184930c76)) (q (w 0x192c0a5403993f2 0xf2471983270d56 0x1c751823481e3 0xd441aa80f1061a) (w 0x40942f689dc81e3 0xd641c083870296 0x273c2c2803901e2 0x6dc2a582990c0a))))) (q (q (q (q (w 0xae47e140398272 0x1b47e983f317fa 0x3c41c08fd681e3 0x265480e8fb51b2e) (w 0x195c18b40f180da 0x10443dd87e7175e 0x189431084910df6 0x200457c8ac70fe6)) (q (w 0x3c44d885bb0ffe 0x18ec14c8f7f1336 0x26144968ddf0a82 0x15642ad806d132a) (w 0x6dc09c80390aa6 0x24cc4e388608073 0x24ca078c9f70986 0x68404d817f82e2))) (q (q (w 0xf344d6445f834a 0x271c4ae4505879e 0x27ec22f460590da 0x14fc23085728caf) (w 0xe2c7ec45738a72 0x2e4412483f28dab 0x6dc32b46db869e 0x2ff440d49ad8206)) (q (w 0x271c15c88631d96 0x253c5be89451896 0x13dc5cb8f78938f 0xcd45fe80fc9687) (w 0x16da5cbc3c92026 0xae43d18c4b0a0a 0x2140d287110dce 0x400c2b08b9714d6)))) (q (q (q (w 0x82c1a58b431772 0x271c222812f1a1a 0x171414c8103153a 0x21e46e645059e9a) (w 0x14162e281030a0a 0x14141c58387200d 0x6dc09c89ad0b8a 0x16da282c0390a96)) (q (w 0x2ff437387a301e2 0x13da078cae108be 0x26b60758de71cda 0x31d454982e703b1) (w 0x1a8407380dd1896 0x3184349830d101a 0x14e429f8c590bca 0xd541a88f4d135a))) (q (q (w 0x35a44e3ca63153a 0x141401c854b0272 0x18e428486aa9687 0x34d427b82030792) (w 0x2e5e0758de7061a 0x2ebe10183c91bf1 0x28840738fff1801 0x143c5d7830d101a)) (q (w 0x108420e85110a26 0xd447a685390ae6 0x2d0c5cb8355045e 0x141409c829906a2) (w 0x28862a580391ad2 0x2d0e2968dc90bcd 0x2144fdc9fb0dc9 0xa3c5708b730186))))))) (q (q (q (q (q (q (w 0xf345d7c6ab052a 0x13dc2108509001e 0x2dac35549e793ce 0x279c27884230c6e) (w 0x3fac1e6820514c6 0xe045a18c4319ce 0xe2c30b822f04ae 0x2eba4f3c3870b8a)) (q (w 0x14e42b98aeb0a1e 0x95c7f583cd13ce 0xe042e28617045e 0x35a451083870716) (w 0xe42a581b70272 0xae456742578a0a 0x2e9c62582690e6e 0x271c5be894f128a))) (q (q (w 0x82c1a882fb1e9a 0x22e480c49c786aa 0x82c4e3900116fa 0x22e62e28f4d06aa) (w 0x255480c864713b9 0x185c800820b12a2 0x22e41ac838b070e 0x152c09c850504ae)) (q (w 0x37a212bc0390b8a 0x312c5a282b91d6e 0x1a84081820b0bca 0x19c433789c71bee) (w 0x3f642a08ddb0d2a 0x4e436a81b70272 0xb9c765881a8a0b 0x25143778c4b0572)))) (q (q (q (w 0x19c480f86a1129e 0x377a36acf4d0d2a 0x171436a88b990f2 0xe2c45c46d58a82) (w 0x171412b85050daa 0xe42a581b70272 0x1416193830c84af 0x40c1a889ad1ff9)) (q (w 0x2e5c7fe40f181e2 0x3c432b810306a2 0x26c2f7893a81e3 0x402c37289f713ba) (w 0x273c52d8ae116e6 0xe2c1c38feb13f2 0x35a407883590702 0x2e44003830c81e3))) (q (q (w 0x19c46fb824f046a 0xe2c32bcddb0d2a 0xa6407885411fb2 0xe42a581b70272) (w 0x163c55140f184ae 0x177c2ee8863042e 0x372c40d863f17e6 0x2be43f984d50992)) (q (w 0x20044e785bb099e 0x25344a8894f0ffe 0xc3210bc94912a6 0x163e5c88bc10ce2) (w 0x36cc12486a11895 0x4bc2c781ff1bee 0x21cc7128ab88b1f 0x2a6236ac99312c6))))) (q (q (q (q (w 0x1d6c363810b012e 0x79c20185c909fa 0x133c36a865f0cc2 0x273c80d8ac713ee) (w 0x312c1dc83cf0ffe 0x2c5406582350492 0x19c46f3848b061a 0x82c6d98c590cca)) (q (w 0xd441aa8a6305f6 0x2a7432b82170b1e 0x163e2528299036e 0x26842818cb70eb5) (w 0x133c2f789df1346 0x3f3c4fb86051e9e 0x2d5c54c8bfd012e 0x1fcc36987ef202a))) (q (q (w 0x1b564e784931002 0xee41e780850e1d 0x92424383f3096a 0x344411a841d001a) (w 0xbec5cb8b150ae6 0x1b54081835106aa 0x163c2528299042e 0x32da2b9c1b70272)) (q (w 0x40c5ab8a99012e 0x1fa418b84d90a72 0x189424887590eb6 0x16ec57c8ac71b96) (w 0x26147bf89950ffe 0x26c44cd892d115e 0x156c32b858f9bbe 0x15cc2a085530ab2)))) (q (q (q (w 0x15ce14c81b70272 0x195e5758e690ce9 0x181236ac1d50321 0x273c7e789f7156e) (w 0x1b561e786d48c0b 0x40540af80ef0c0a 0x27e43718b570276 0x3be0db89cf0b0a)) (q (w 0x12d40ca80850dc9 0x2c8c24380e701ba 0x1c0068637052a 0x1aac2ea8acd2046) (w 0x383443546058b0a 0x3f347a78899122e 0xf347da902318f6 0x40c32b8605079e))) (q (q (w 0x273c52d87ef01de 0x6dc10b89f90da6 0xe041ac84a50532 0x3be2b9838b070e) (w 0x154c2ac855b0b1d 0x15cc1c580ef0a82 0x4e414c825701e2 0xe601c854b036e)) (q (w 0x3be01985311655 0x3ecc4108cd516b1 0xa3c17c40f18376 0x74c61683f0842f) (w 0xbe65ff8ae084af 0x312a2a5c125166d 0x8d22b9cfbb0662 0x39441fc458f806a)))))) (q (q (q (q (q (w 0x2e4471e8df68c0b 0x4b462f8a2e8caf 0xae44d288088e1f 0x22e61e783f317fa) (w 0x2dcc4048fc51081 0x22e41c083871d52 0x27e43568a5b0e2a 0x302401c884b04d2)) (q (w 0x383442048b9879e 0x20e44178845109e 0xe445c882d1fa2 0x26966898d1a8073) (w 0x3e5a4d6c4c31279 0x2ca443583c905da 0x6c47d983f507f2 0x26dc43249c78352))) (q (q (w 0x3c844af49e78f8e 0xd4417d8b7f04d2 0x1b944f38103033e 0x296c01c83891172) (w 0xe2445c89c713f2 0x16ec42540398072 0x271e0eb8b689173 0x3e5a510ca230545)) (q (w 0x152477a4a2390d6 0x2b3e2ad8daa959b 0x386a447c3cb111d 0x96c7354b2b8932) (w 0x2d0e14a8e6e966f 0x3f825acc1e11d2d 0x2fcc06a4b6985da 0x166e2cd8f1696d7)))) (q (q (q (w 0x3eaa2cfc59f1f7d 0x1adc4fa4b978b4a 0x2ebe3578db693eb 0x39ca5e0c5cb1871) (w 0x79479a4bf381ce 0x28c60dc8a309813 0x2b0a335c5cd0cd5 0x8145504ac383ca)) (q (w 0x16ae2d58d589543 0x3a9a2cec59d1da9 0x16846354c398b46 0x16862d08e5298bf) (w 0x3712635cf4f1955 0x3ac6e74cab8b46 0x16962d28ec899cf 0x17fa5e2c6b31789))) (q (q (w 0xbac55045ff9c7e 0x168e2d18bdc9a6b 0xff449488771215 0x35665d7896097bb) (w 0x35a640e858b1015 0x36de4e789f709aa 0x38ca6e2c2891d59 0x378a6e6c3c91f76)) (q (w 0xe043274dcf85da 0x7fc1c38e7a8c9f 0x7d26f1c14b1b32 0x199c3ac896d0c56) (w 0x1334269837106f2 0x244c32489dd0d02 0x20043f88967112a 0x2b221b8c8030fb2))))) (q (q (q (q (w 0xa6440f899d011a 0x210c5148a8e89a7 0xf5454c81a3021e 0x2b264fc8a5b0352) (w 0x377c421810f1cc1 0x2b24046881f03ae 0xe44a389f916f6 0x291452d84d29593)) (q (w 0xe2c0d4880313f2 0xe4564806d12de 0x43c5478b5689a7 0x134c0eb81d51086) (w 0x134e01c89470352 0x202a564c10f0f8d 0x6b4672480b8366 0x20a44b18873011a))) (q (q (w 0x33960d587c6835b 0x202a6f4c3c707e1 0x25723edc7db0356 0x202e2948de1085a) (w 0x1816269864f0c09 0x59c64182691d55 0xf3c3028a231f9a 0x193c1fa83b9079a)) (q (w 0x17bc46c460589a6 0x25b43348a450bf6 0x9dc789880313ba 0x25c44b78afb1bbe) (w 0xae44b9889512ce 0xd641c3838907ee 0x193c19b80390c0a 0x78c3a848d989a6)))) (q (q (q (w 0x444641858d00aa 0x2f7446185830212 0x153c2718e9502ce 0x1ffc53388010efe) (w 0x172c2fc86671f9a 0x288c2a789dd139a 0x2df463d8f991d52 0xee41e683cf1f6a)) (q (w 0xd641c3838911b2 0x426269864f0c0a 0x3f9c44b803915f5 0x42626981090c9e) (w 0xf346fb82491d09 0xe2c54e8c7507f2 0x426269864f0212 0x4466ee89af13b9))) (q (q (w 0x25444268d671669 0x3aa47f98fea89a7 0x2b24438458d95f6 0x2a1462b45f9909a) (w 0x3f0440f46058456 0x43c17c48d99f66 0x2124564886c85f3 0x17e44a8494d929a)) (q (w 0x214456488748bf3 0x3fcc4044ac992aa 0xf2c5294b7d9036 0x93e1278f1494a7) (w 0x37762ef80271545 0x6ac4334df99732 0x101420a8bac9c1b 0x37dc12486569c37)))))))) (q (q (q (q (q (q (q (w 0x18a410789d49c4b 0x274c0eb89b09c7b 0x7d42668e7e9ca7 0x36566ca8866899b) (w 0x28ca734cfbb1c49 0xb541f94a3383fe 0x5841d94e6b8796 0x39be15c8eca9cdb)) (q (w 0x28ca602c5411809 0x35644b24e73870e 0x9a45bf4d5992ba 0x219c4b682fb02c2) (w 0x39a40ff8bfd1722 0x3ec01c83ef1c4a 0x28541738aec9cd3 0x1c5415c8afb12da))) (q (q (w 0x193c71283870d5a 0x2bb607d80391cd2 0x372c2ef86691c79 0x16ec34185550aba) (w 0x25b413b89af156e 0x259c48988951086 0x25bc4b8896b12e6 0x1fc43ff8af915f6)) (q (w 0x2a8a712c8010fe6 0x42c2e68629095a 0x18942aa855d0346 0x5846728dcb1732) (w 0x288c13485bb156e 0x2e2c72f8ea918f6 0x27e452d8f991d56 0x20043f987ff15f2)))) (q (q (q (w 0xe241c38e248aab 0xe41f98e3306b2 0x38822aecaed01f6 0x25c44b5896d135e) (w 0x82c3f98e2592de 0x15741f58fdf1002 0x15521f5c0fb0072 0xe1c7548a230356)) (q (w 0xf3c1e683590712 0xfac1fb864f07f2 0x3ec084851b15da 0x15565ec8b9087d7) (w 0x128a2aec2fb174d 0x97c1d8407980f2 0x16343774aed8772 0x13545be8ae08b1b))) (q (q (w 0x133631584cc96fb 0x277c5d783790cce 0x25b44218111103e 0x25cc4b38913112a) (w 0x1f645be897112d6 0x21321bccddf1006 0xde44a8896f05f2 0x7641e783f30572)) (q (w 0x28cc6ef858d0622 0xbe61f581a91be6 0xbe41e482e107e5 0x28cc0d48ddf0b1a) (w 0x164217cc3eb1be6 0x8f41bd84cf0e5e 0x16dc33489a10bbe 0x3d3c4e185ef156e))))) (q (q (q (q (w 0x397c5c58afb0b76 0x288c63d8eab1f32 0x1fcc3f889f90f4a 0x8f426643799002) (w 0x277c55b8baf0cce 0x25cc4b588030fb2 0x25bc44a891312ce 0x25c44b68e25103e)) (q (w 0xf241f982b91b6e 0xf5419b83790622 0x37cc51988010fe6 0x152457d437b87d6) (w 0x1b1a266c6ef1cbe 0x45c2c8872f810e 0x167c2ce81a3023a 0x21d4415854702c2))) (q (q (w 0x2554457892d130a 0x14842ee459d959a 0x219c4d785bb0f8e 0x25bc4b8896b12da) (w 0x74c1bd859d128e 0x6a417c813903ae 0x1fcc4fc87a514b6 0x2adc4a642f99002)) (q (w 0x27421bdc5f91592 0x4466ef8111156e 0x9ac33484cb1f3d 0x25bc41385f50bee) (w 0x2774088898b132e 0x377c40087f11e26 0x9dc1bd81d513de 0x296c0d48ddf0b1a)))) (q (q (q (w 0xe041c4838713f2 0x25ba088c2f906b2 0xbe64cc89510a92 0x2bec75481b70b19) (w 0xb847d9837886f7 0x4e41fa83f9079e 0x2e2c55b837b06b2 0xcdc7398afb1cbe)) (q (w 0x44452a864f07aa 0xb6c1fc437987d6 0x37941bc8f9886f7 0x44432783eb14aa) (w 0x379452a864f099a 0x37ca088c3eb0222 0x25ac57d8ab706b2 0x16ec3338df886f3))) (q (q (w 0x31ec75585ef1386 0x24744ea44cd9716 0x396c3348667113e 0x27744e68ab70bf6) (w 0x133413b8df306b2 0x273c24984c3099e 0x1fcc3f88f4f06f2 0x162c4b243799002)) (q (w 0x135441581d510ea 0x16360d48973139e 0x2a8a2cec20b1c49 0x161c4db85dd004a) (w 0x209440e85ef0b76 0x130c26789d31ada 0x296c4e784d50926 0x1fc47a787f313f2)))))) (q (q (q (q (q (w 0xdc44b845f59002 0x17d4421881f135e 0x38ac17082b907aa 0x6a4739858d06f2) (w 0xdc608883eb0a36 0x4b41aa85f50b39 0xe0471582e106e2 0x39cc28d83d506f2)) (q (w 0x6a42c688010fe6 0x22121b8c3eb0222 0x27744e6826b0cd2 0xde613b8df306b2) (w 0x1d6c08581050e5d 0x21342c389b7141a 0x36dc26881d312c2 0x3e6471582e1104e))) (q (q (w 0x27e42498a5b06f2 0x25bc36989cf0fde 0x25f44cc898b132e 0x39cc1b888a7124a) (w 0x13321b8c1a907d6 0x1fcc26184cf0992 0x277c40085cf0fe2 0x1bfc5c58e5f1f32)) (q (w 0xdc43278a551bca 0xfac088851b0532 0x40c61a85dc86e3 0x213c42587c70b76) (w 0x2a1a1bcc5411b2a 0xd54266c4250416 0x163609683890a7a 0x16341bc81d5159d)))) (q (q (q (w 0x156c0d485410bde 0x20043f989f914b6 0xde608883711ca6 0x167608189b712ad) (w 0x1fcc2ee84250a7a 0x16ec4fc880114b6 0x25ac4b689af12e2 0x6a41b8854106f2)) (q (w 0x34f42f143798222 0x14f426c84250cc6 0x26dc6cb45f58a72 0x17d42fcc103025a) (w 0x200452d8ac70fe6 0x25cc2dd89f90ffe 0xde44c7899b132a 0x6a41b885410222))) (q (q (w 0x82c4ec899686f3 0xe2429e8355084a 0x262c4c889b5025a 0x1fcc2c643898a82) (w 0x397c2ad8ea91002 0x29546f286ff1716 0x15041c483790c9e 0xfac088829906e2)) (q (w 0xdc61058ccc8223 0x378a1bcc1030be9 0x27e452d81a90b3a 0x3ec01c81110212) (w 0x193c44b8afa8713 0x4441c48fe707d7 0x35d21c4c0fb0072 0x33d471f8e2b1ce6))))) (q (q (q (q (w 0x4441c4858d85c6 0x26c76382a68223 0x21e449a86ad0e2a 0xe413485c5203a) (w 0xe4084896d01f6 0x3b121c4c11101f6 0x39cc741459d879a 0xe2608883890b8a)) (q (w 0x1bc45a987411269 0xe42e289570d5a 0x4441c480fb0212 0x3ec01c83eb0352) (w 0x4260888389203a 0x38ac1f5ce671ae9 0x40742e9810905c6 0x42608883890296))) (q (q (w 0x386a088c2ed07e1 0x17d21c4c4130812 0x1a415944138b76 0x8846fa45fb896a) (w 0x1cbe03d80c88dff 0x31c061807103b5 0x26be1268234929b 0x27460538dff096d)) (q (w 0x104a4f7c12d1bd9 0x3ac6284413825a 0x27c8084ac986ae 0x133c04b8f58959b) (w 0x2a645ab86670b12 0x211442789df139e 0x2b3e4208839105e 0x23d25a9c12d1dc9)))) (q (q (q (w 0x2b3a5bec10316ea 0x2572567cbc906ee 0x405c5674bc996ea 0x3ec0848b7d1792) (w 0x24ca567c1030092 0x130c5ff8b7d96ea 0x2b3c09680d50a92 0x3d6a567c1090206)) (q (w 0x156c08285b70d8e 0xdbc2e68e1e97b3 0x13244d089a306ea 0x1f5c3f989f51b72) (w 0x1b4c40086730e8e 0x30647b44c358bde 0x30476080411a7b 0x345678d109b2b))) (q (q (w 0x35411f8b82959f 0x8fe081812d034e 0x1c400880a11b29 0x6c442d8d4b1b2b) (w 0x23ec26a88131f92 0x42456781bd0352 0x48c7ad8f4a9a97 0x2f6436380030dc2)) (q (w 0x296c50680970126 0x1b4c4fc8f630f46 0x23d4370c17116ea 0x23e447680fb066e) (w 0x42444080cb10fe 0x3da47e5819097b3 0x23ec01f80411832 0xf4c0c64db791de))))))) (q (q (q (q (q (q (w 0xe0c1c6801300f6 0x216c0798db702a6 0x3f2450b81250362 0x23ec4408bd90352) (w 0x277a5eccd4b0212 0x17342a88ffb0cce 0x133c6dc89a1186a 0x1b4c40087d70fe6)) (q (w 0x7440a94c358bde 0x30d407d4db981e6 0x227c19b86e09bbf 0x25740658975123a) (w 0x2f646a58ddf0f3e 0xf440094d4b81f6 0x377e60c8f690322 0x2f665ec81bd1a95))) (q (q (w 0x23c42598c8b11fd 0x23e44768ffb0986 0x322e40087f30bde 0x14e426c8f5311e9) (w 0x156c06a8837025a 0x1e4c64585410a92 0x19c02f88fd13f2 0x23b43704c8b82be)) (q (w 0x23d4065887f11f2 0x152429c80d48dc3 0x1b844404d4b8a82 0x1b8607d83371916) (w 0x23e4476823f1a21 0x27e45bd8a5b10fe 0x15fa11fc8fd01f6 0x15242d780d517ae)))) (q (q (q (w 0x27e43c9823f0a82 0x57c0068fc911ea 0xfc5f9423f8dc2 0x3847e481771b72) (w 0x27741ac84d51026 0x220407080e91a96 0x23f42f786e1047e 0x1d6460989f4847f)) (q (w 0xef41dd8587099e 0x19cc4e78f630e8e 0x26bc06145af8da6 0x227c2d746e196da) (w 0x3ec61a8975123a 0x3840748d4b12ba 0x8fc0af8c350f3e 0x2b3c07d810917b2))) (q (q (w 0x3845a988308b5f 0x8fc0de85ae935f 0x269211fc10917b2 0xc5406883bd183a) (w 0x26447dc8ba7076a 0x1b444be8925114e 0x36522d7c1710d5a 0x13646a549a583a2)) (q (w 0x21c44fb859b139e 0x25c04985ae959f 0x24044b08b75141e 0x3ec08489f914b6) (w 0x24040de823f1316 0x1c4a11fc109047e 0x133c2c385af8dae 0x130c4e784d5013a))))) (q (q (q (q (w 0x352c26c8f5297af 0x40c00e8f6317ae 0x23b45ba8a0d02e2 0x27e43c98a5b11f2) (w 0x2eba5ecc04911ea 0x2ec436487fb0506 0xdd41b785030eb6 0x26844d18ab713be)) (q (w 0x20043f987d70bde 0x2ebe36987ef1e9e 0x28345eb801d1791 0x133c5d7891d12ba) (w 0x1fbc4e78f4f0992 0x2f5e4fc8a5b0da6 0x31425f9ced10a01 0x3d4a609ca870416))) (q (q (w 0x1094609895d02e2 0x17e46a5853d09b2 0x2f5c2a0854901aa 0x296c024800d0212) (w 0x20043f989f90f26 0x2725ecc10917b2 0x2f622d7c4cf0b5e 0x2eba5ecc23f0532)) (q (w 0x2ebe4e784c9099e 0x12dc2128371150d 0x13544788813014e 0x304e40087f30986) (w 0x352c29e84cd1591 0x27bc41844cd825e 0x156c06a84cd13df 0x304c5d785410a92)))) (q (q (q (w 0x26ca266c8010fe6 0x2dfc1da82fb01da 0x3bdc36381a3009a 0x1d6c087811d1092) (w 0x40c26c84fd0e26 0x12dc21285290a4a 0x133c4e9893b014e 0x296c5bd86d10992)) (q (w 0x27e435689cf0986 0x25d448e889f01aa 0x2732076c0cb11fa 0x2dfc091865906ee) (w 0x1c4c0268b090dba 0x5d42c38a0f0b06 0x2f5c4ae8bc90002 0x296c4e78975123a))) (q (q (w 0x133c26489f90f26 0x24ec05384b508de 0x32c14c84c313a6 0x23f419b80ed0a36) (w 0x7440c640018212 0xee450e882281db 0xf8c5c5886d059e 0xd641c1859b07ce)) (q (w 0x3a744ae87470f26 0x3ac36989f90442 0x352c56484d901be 0x15244d880d5025a) (w 0x133447e879f0002 0x65ec823f0212 0x12d42378a0314d1 0x7ec09c83a48247)))))) (q (q (q (q (q (w 0xe244f781e903ee 0x26bc6f643a58a36 0x1e7c5d785490ab6 0x3e0447a46dd9102) (w 0x274c4e8893a935f 0x8fc5ec84cd0986 0xd643c549b18212 0x133447e89b11d3a)) (q (w 0x39c07080e91a96 0x2f6411f81090dba 0x6f47b040018002 0xc940d48ee7099b) (w 0x2a0a36ec30d0646 0x26c62a48527037a 0x26c24f7c1bd11e1 0x2adc1ac86dd140e))) (q (q (w 0x2dec50b80d50a92 0x34c455b4a1d93f2 0xd4410583590bc2 0x1fcc2f786dd18a2) (w 0x34f46bb4a839002 0x159c0de8b0991f6 0x8842f084250a7a 0x133450b81a90416)) (q (w 0x2ada5d7cfc9025a 0x4b45414bd78b6a 0x287650b8fc9143a 0x2874541c1bd11f9) (w 0x2f660de8880943b 0x2a7c6ef4a1d943a 0x36e40ab803f0082 0x3542a48ab706b2)))) (q (q (q (w 0xd5254fc0f3002a 0x49400a854b175e 0x2b246a54c139f92 0xd641c18ab7175e) (w 0x20043f98a9f1826 0x133450b80150bde 0x4240d48fc9024a 0x8fc0848a1d1506)) (q (w 0x40c4d84a1d8002 0x2a7e06a89f916f6 0xc8c1928f89032d 0x6a41a8830d040e) (w 0x13347e4800d0022 0x152455b8359153e 0x398c4784a9f81aa 0x6f45d7c8ff11ea))) (q (q (w 0x109429f84b909b2 0xd641aa820b0bc2 0x2a7c5eb8fc9025a 0x27e440087930fe6) (w 0x16402f8a830bde 0x2ada54fc15f00ce 0x3a46a58a8313c6 0x2a7c5ec80e701c2)) (q (w 0x60008109143a 0x296c08189b712c1 0x1e4c56749e393f2 0x27250ec96113f2) (w 0x1d6c36c84bf09a2 0x7408b86c70d82 0x27741de8884953f 0x1d1c1bb8a4d197e))))) (q (q (q (q (w 0x3d441f34a4d8da6 0x1d1c05984d10ff6 0xb747cc40b38da6 0x63c7b480c501ee) (w 0x2cc413807103a2 0x16142c38a4d109a 0x25f449288a7139e 0x18742ee4acf810a)) (q (w 0xef41dd826f110a 0x3442128bb7076e 0x1c24363853d0b06 0x352c3ac875b09b2) (w 0x15042a8855705f2 0x7450e8acf0c3b 0x2dd40b88a0f1ec6 0x2494453829912c2))) (q (q (w 0x1e4c52d804912fa 0x1fcc35686d113f2 0x287608489011002 0x2872567c0410181) (w 0x36e24f1c98b13c6 0x226c7cc8359007e 0x3da40c883b907a2 0x213441380f303a2)) (q (w 0x161c0818a4d0166 0x25844fb8b75141e 0x296c4be8925114e 0x273c249858513f2) (w 0x2cf40278c76943b 0x283c7b18583003a 0x16ec4b08b7502e2 0x265c6a585f509b2)))) (q (q (q (w 0x155c4da82f916a6 0x28742a085490aa2 0x296c3c98ac70fe6 0x24044fc87ff1002) (w 0x32c4be88a70212 0x21c26b49b58f4e 0x270464b8422943b 0x26d25a9ca95002a)) (q (w 0x44c5823f13c6 0x3c1dc8e58936b 0xfc15c82d70ff6 0x209c0e880c1018a) (w 0x161c52680b3109a 0x249445389cf0b0a 0x7430e897f12fa 0x1b443f98103141e))) (q (q (w 0x2d5c7b18a5b0f26 0xa644fc86ad1002 0x249445381091202 0x25840bb804912fa) (w 0x8fc02f805902be 0x18764da80011316 0xbe62a0853905f1 0x13c2c184e3132d)) (q (w 0x229c14c8951153e 0x3d8c5ab897d124a 0x296c0d1879312c2 0x54461949e393f2) (w 0x33e429c84b516a6 0x209c0e889e31cea 0x293404280b3109a 0x273c52d85870346))))))))) (q (q (q (q (q (q (q (q (w 0x25840bb89f91ec6 0x25fc4be8925114e 0x3a417c80e702be 0x26d430e87a701c2) (w 0x8fc08489011316 0x448081bd0002 0x344c6b740018212 0x2694428810506e6)) (q (w 0x283404d80971286 0x261449688af1372 0x266446782c5130e 0x24141dd83bd0092) (w 0x296c26a882b12ca 0x19cc356871513f2 0x27d41628bfb10ea 0x24144cc86d30e8e))) (q (q (w 0x44c788cf0212 0x17cc56c8da2847f 0x344c3e881f50542 0x28347b180931dfe) (w 0x261449688af02e2 0x296c36987d70196 0xef4356871513f2 0x233c16286730776)) (q (w 0x1ef44b28109120a 0x44c78999047e 0x13ec1898e92847f 0x273c7b18bb7099e) (w 0x2fec0b3859b07c6 0x1b4c3a383bf0b16 0x160a17cc9f90f26 0x1ac360846f01a6)))) (q (q (q (w 0x20ac04e80710db2 0xbec5bf825f09aa 0x2834081801d06a2 0x129405489b902e2) (w 0x296c024823f0532 0xbe443a89f90f26 0x22bc496898512ca 0x1b4c3a383e706b2)) (q (w 0x42400089051332 0xbe60008999133e 0x9c437b83111cbd 0x27477682b30db2) (w 0xa644c288af094a 0x267c415809f0092 0xb344dc8a0d003a 0xbe415c82cf0592))) (q (q (w 0x8fc084890512ca 0x44cc89f914b6 0xbe626a85ae84e3 0x266a189c3bd0d91) (w 0x12d4237858309c6 0x25540b88a0d010a 0x25944fc879314b6 0x44cc899f0002)) (q (w 0x273c602857e8b5f 0x17722bfc9f90f26 0xeec32d86c90be6 0x320c5bf84ed077a) (w 0x13c02687750b06 0xbe43ad87131546 0x1fcc4fc8793099e 0x742bf85871002))))) (q (q (q (q (w 0x2dd47b18a5b141a 0x261449688af13f2 0x146c0658109120a 0x259417cc171025e) (w 0x267c4cc8299094a 0x8fc13887bd0b5e 0x8fe0008999131e 0x9c65ab81030afd)) (q (w 0x8fc4cc89e9133d 0x40c5e745af8002 0x18765ab889b176e 0xc2236ccefd12a9) (w 0x320c5bf84e30776 0x1b1c027804d0b06 0x161c3ac875b0e3a 0x26e436c8a0d023a))) (q (q (w 0x3d8c2678a5b0f26 0x24b4457895513f2 0x2594065815f130a 0x24b60738b228db3) (w 0x42d787bd01c2 0xa6417c499f847e 0x1b6467c84a5133e 0x263c4cc833712ca)) (q (w 0x3a40708109120a 0x411f85af0f7a 0x4240008905037a 0x10642838e408003) (w 0x79c331423f89ee 0x1d6c36382f983ca 0x21dc08e81170856 0x3a42283c4e31bc2)))) (q (q (q (w 0x104c41b45af813e 0x104e47e890311fe 0x23fa36cc4e31e45 0x267e47e890313b2) (w 0x28324d2c7411275 0x32ba4dac8ab1706 0x3bac47849e382e2 0x16ec3a08a0d0c4a)) (q (w 0x3442551c8ff04d2 0x240a56cc00d13c6 0x22ac72a4aa39546 0x26346f085290a4e) (w 0x8fc67c4b839bc2 0x2ede54f8a0c847f 0x2dec52d85071156 0x161c4008aa913f2))) (q (q (w 0x1245e7c9cf0b12 0x227c5db4bd78532 0x2f747a78b8317ae 0x2dec3f885870b12) (w 0x27e440089cf14b6 0x3542a482990092 0x21cc4ec886c976f 0xc34192819510de)) (q (w 0xf9c1dc835906a2 0x109415c899f0ff6 0x12d425b82b300ba 0x31440548ea10416) (w 0x16142c589e3047e 0x1d1c5db800d139e 0xae42fd4bd78da6 0x1fcc2f0867f07ce)))))) (q (q (q (q (q (w 0x2a436987471002 0xb2e1ba82ca8bf7 0xeec36b86c9013a 0x74389875b077a) (w 0x5c45068f630c3a 0x227c48e89751792 0x1094252820b0bf6 0x14f4209823f18a2)) (q (w 0x156c2a885570bf2 0x2aa43a38bd70a82 0x20043698a5b0fe6 0xa64024800d13f2) (w 0x27656c8109176e 0x104e0f181e516fd 0x1bfa2fdc8a50845 0x2e5c283467f85be))) (q (q (w 0x250236bc4e31f5e 0x283237fc6d70e82 0x21dc56cc425190e 0x1e4c52d86ff136a) (w 0x1fbc7a788011552 0x1e8c2db85890b0e 0x2dec5ee80d50da6 0x26d608480fb13f2)) (q (w 0x324c0ba84790b05 0x1154389874f0d76 0x32c6f08877004a 0x1e7c4c68a7f1312) (w 0x3545ee89b5113e 0x2744fc879316f6 0x16242c387ef1e9e 0x42436987a30b6e)))) (q (q (q (w 0x212c54a85fa8f47 0x23f24dacba712f6 0x30ac4da8b4d1546 0x2c8c29c8cf905f6) (w 0xe241d2812f110e 0x296c3f787470f46 0x2be435686d113f2 0x1b4c000809d0ffe)) (q (w 0x26923d1c0fb0212 0x2f7476686ff8dfe 0x34bc6a549a581aa 0x152406a85f90a7a) (w 0x27e452d87a30a82 0x2b6444547a38212 0x1e7c3d08b5b10ee 0x15244fc8b7b14b6))) (q (q (w 0x107c24d8b128f3f 0x107e45884b1082e 0x1aea36bcf4f0dad 0x3ebc36b889f172e) (w 0x9422a8713083e 0x138c6f08877084a 0x20a236bc0cb1e9e 0x283404280b31d22)) (q (w 0x1e7c36b89031156 0x161c2c48f4f17ba 0x296c5bd87931552 0x27e440089cf0fde) (w 0x467a82750da6 0x2743d180d50a92 0x2141b840b38212 0x107c2128a0d13b2))))) (q (q (q (q (w 0x2eba1b8c10911fe 0x23c426c84751682 0x23fc2dd837119f2 0x1e4c52d812f0212) (w 0x2be44008aa913f2 0x327424343718ffe 0x21466684b50fda 0x3cea36bc41f141a)) (q (w 0x3a7411083591b32 0x1b5c67c80eb1592 0xdc448146d7825e 0x1d1c52d86d711fa) (w 0x4241d286d313f2 0x2743d180b30002 0x2ce20e85fa813b 0xc3419383230d55))) (q (q (w 0x12c4216893286e3 0x19342f68d430bba 0x1884237862712ba 0x2be413485bb0ada) (w 0x20043ff895f0fe6 0x2d621d2c96312ba 0x27742ef84d10eb2 0x9942d78885103a)) (q (w 0x189c26e862104be 0xbec1b886630cbe 0x15244488959121e 0x2be44008aa90fe6) (w 0x1b5e4b185bb0ffe 0x40c4058bff1265 0x24ca3cfc9f916f6 0x2764212842d083e)))) (q (q (q (w 0x1b5c3cf834d0416 0x257c42083110706 0x124c67a8b4d1f9a 0x273c3a387ef0b0a) (w 0x257408488f50da6 0x224c33f854912c6 0x42406a83a501f6 0x884157434d8002)) (q (w 0xe0c1a8467f85be 0x49433f80130616 0x33d45a682751082 0x23d436987470fde) (w 0x42406a854912b6 0xe9407d834d001a 0x274084800101aa 0x4b45a688408daf))) (q (q (w 0x1b4c3f787471a22 0x1e7e000810911ea 0x8fc3b184a508f9 0x15442ab85f90e26) (w 0x296c44980490f3e 0x1894310849113f2 0x9a42dd87ff15f2 0x25644ae896312be)) (q (w 0x2c4a2fcc0fb121e 0x221c2fa8cf91856 0x200455487f3025e 0x188431385f90002) (w 0x2be44af82690b76 0x25744ad80fb0ffe 0x2cc4e045f992c6 0x4b411f85f50876))))))) (q (q (q (q (q (q (w 0x21046cb8b4c8f3f 0x2aa44af85bb0f3e 0x20043a387ef0fe6 0x42447a80010da6) (w 0x258c4ae895b1222 0x9ac52688408f3f 0x273c1ac8383186e 0x17d4185854106a2)) (q (w 0x257c33f85bb1f9a 0x2aa457c8cf504ea 0x20043ff87ef0fe6 0x243c08488f50da6) (w 0x4bc006895d1122 0x258c36b85f90f3e 0xed204ec09d0002 0x361c478426b877e))) (q (q (w 0x1844021846c8bf3 0x11b64f4823e8087 0x141c2c184751275 0x2f3a283c4e31f5e) (w 0x12d4283898d0dfe 0xd345c1858717ba 0x1246e8815f01aa 0x296c04e817b00be)) (q (w 0x2aa44fc879316f6 0x3d3c4e784931002 0xd3608486d30fde 0x374425a89e3047d) (w 0x1e7c04e817b00be 0x32bc236434d869a 0x5ec2a480d502be 0xd36084809d069a)))) (q (q (q (w 0x13f424389a50f35 0x149420b84530802 0x296c06a84251352 0x2aa44fc879316f6) (w 0x1bfa229c4931002 0x296c06a858717ba 0x2aa44fc879316f6 0x114c20f84931002)) (q (w 0x1b4c3f78f4f01f6 0x340bb817d139e 0xd3407080e91a96 0xe940008109013a) (w 0x42406a800101f6 0x105c2438ecc874b 0x23c2229c41f1352 0x184647e890316b6))) (q (q (w 0x138c7d78fa90a0d 0x283404a8a9e8a0f 0x2dd422985071282 0x296c209858717ba) (w 0x2aa44fc879316f6 0x3d3c4e784931002 0x319a209c6d30fde 0x82c33285e30a46)) (q (w 0x2141c182b7066a 0x68c2dd83d11082 0x257c7e68b4d16ae 0x104c47a895d12c6) (w 0xa6467a82750cfe 0x1fbc52d87f3074a 0x1b4c4fc88010e8e 0x352c06d800d02be))))) (q (q (q (q (w 0x39c070817701d2 0x354000809d069a 0x3cec4cf43a58212 0xd5c1ac820b0fda) (w 0x1b4c3a384251d3a 0x14fc08480e70002 0xd3407483a501c2 0x7743ef409d813a)) (q (w 0x23f469d8902869b 0x6f447943a591fe 0x6f430888f48827 0x141e2a4841288a7) (w 0x107c06084651351 0x133403884530142 0x27400081a9142e 0x2f6408480d50a92))) (q (q (w 0x343a308c09d0212 0x114c20f89a908c2 0x104c09280f30a92 0x4243088fc9099a) (w 0x104e04e81a90002 0xd4a308c1bd1aed 0xfc30883830dba 0x2845e980c10dc2)) (q (w 0x6a45ec823f00e2 0x3f2409684cd142e 0xe342b38b088c23 0x36dc6dc81550706) (w 0x6f4369c0f3025a 0x133420983890c22 0x40848fc9142e 0x5521c4c09d0352)))) (q (q (q (w 0x26a4230846501b6 0x40c4f4841f17b2 0x3544d8854908a6 0x20043bf8fc90352) (w 0x4b42368bd881b7 0x36c096892d1f92 0x408483891f92 0x16ec73240db813a)) (q (w 0x2b32209c8f10713 0x285c17284cd0352 0x2744229446d8212 0x6a436980d50a0e) (w 0x3f245ec8015142e 0x27406d846d099a 0x2740de81090002 0x141e5f88bd888db))) (q (q (w 0x33e40a880a7018d 0x18461728e9d0a72 0x12dc06380411351 0x6a406a8453014e) (w 0x184450b82e51f92 0x39c07080e91a96 0x285c17288a90a0e 0x6a4084846d1f92)) (q (w 0x27600080db013a 0x3e9a06dc1bd11f5 0x11bc57f445389ce 0x250c25a89951efe) (w 0x2be45078741010a 0x25944fc87ff14b6 0x233c0848905037a 0x11b604e899b131e)))))) (q (q (q (q (q (w 0x255425a84e318e5 0x14fc21289d88a0f 0x17d46288d230416 0x1e4c3f98aa90a0e) (w 0x2dd44fc88010206 0x263c05489950b76 0x18460b8899b0f7a 0x16bc12f83891329)) (q (w 0x296c57c8bbd1056 0x18444a189f90ffe 0x6f44c7896502e2 0x11b43de8109120a) (w 0x16be04e899b0002 0x1e4c50780850a0d 0x241466b817114b6 0x2744b2899b0212))) (q (q (w 0x2d4c707834c8a0f 0x16ec0598e5f0bea 0x265421d867f1d22 0x21d467a808504ea) (w 0xee41df8585141e 0x15fc52d87f31552 0x261c4fc88010c3a 0x4bc00681bd125e)) (q (w 0x44cd850702e2 0x42448285af08da 0x10ee04e8965131e 0x150c4038c3f0a55) (w 0x138c5ad84bf085a 0x2652236c9f916f6 0x13640b8858308ea 0x11b44aa812f19f2)))) (q (q (q (w 0x10ec4a189f90f26 0x263c4c288af1336 0x2744b285af0196 0x8a40558ccc8877) (w 0x141e2e285ea88db 0x1c68584f71629 0x102420285348aff 0x113e231844e8b5f)) (q (w 0x32cc67981ef1a19 0x11347a641ef888a 0x126c2bc8650889b 0x27946868a6b115a) (w 0x17d600284868af3 0x2e82308cbb503e9 0x9246df461d8c06 0x19fe11986030bd2))) (q (q (w 0x1b4e13382611585 0x32aa36bcad511a1 0xac29e46dd90aa 0x23c40e46e1805e) (w 0x1bfe5098b751532 0x1e7e470810d108d 0x1bfe50986ff16f9 0x1e343d1ca13194d)) (q (w 0x5c413847bd936e 0x284c4fc42719426 0x3f9443e88428fbf 0x202e0788afa8fff) (w 0x23fa42ac9ef1269 0x22a64b6888b837a 0x210a467c1bd11e9 0x24b67e488f7036a))))) (q (q (q (q (w 0x24d447881cd1031 0x1c6e068871a92ab 0x267e42d81ab106d 0x23d24d2c1b51059) (w 0x284c4e749b19a0a 0xfc17680c8936b 0x284c10a8d56939f 0x233e467895693a3)) (q (w 0x284c49a86dd12d9 0x278e41d8afa8dbb 0x255a4f7c60f18d9 0x35ec48049f99b26) (w 0x2a7e1c88e74949b 0x2692551cebb163d 0xe641bd49a5835e 0x2b363a0895686f7))) (q (q (w 0x29b65368ebf1201 0x174410085d3189d 0x2af61df8abc95ab 0x133447b81af10cd) (w 0x2b6617282b4899b 0x2bfe079812702a9 0x2402584c2c507c1 0xeda58ac6b50d72)) (q (w 0x1ac44a14a3f947e 0x1ac472f4b1f926a 0x1ac44b64b5395f6 0x284c07d82691efe) (w 0x2594358895681f7 0x6a476187fe9707 0x2ed60b883b2975f 0x1ffa500ca011201)))) (q (q (q (w 0x284c3fd4bb79842 0x267e4d2899e8ff7 0x269641182151021 0x3fb2527ca13149d) (w 0x74c1d14bc99426 0x14242878b8e8747 0x262c10a88e6979f 0x2f5e0a0818c97a7)) (q (w 0x2f12400ca131001 0x6f44b94bc59426 0x2ffe0de88dc97f7 0x371a56dca1315b5) (w 0x2afa602cb8f179e 0x33fc1ab835905f6 0x284c0d04abf8456 0x69650981a48343))) (q (q (w 0x16da292ca130a49 0x284c0d145b79426 0x69e50981a68347 0x15f22c0ca130b01) (w 0x284c294457d9426 0x14ae509852a8a53 0x160a293ca130a4d 0x284c25745839426)) (q (w 0x2a665098a98895f 0x26ea388ca130e21 0x284c51b49bb9426 0x1f1e50987c6946f) (w 0x27325c0ca131701 0x284c35649cd9426 0x200e50988028d5b 0x305a5bfca1316fd)))))))) (q (q (q (q (q (q (w 0x284c5ab4c139426 0x305e5098c9296af 0x2762461ca131185 0x284c63349d99426) (w 0x291e5098a46983b 0x277a61aca131bb1 0x284c5ea49df9426 0x1b9650986e497ab)) (q (w 0x2c12633ca131b21 0x284c2b64b059426 0x31ce5098d1a8adb 0x294263bca131e95) (w 0x284c62a4a519426 0x322e5098f6298ab 0x28c2641ca131905 0x284c5af4a319426))) (q (q (w 0x324e5098f4296bf 0x2cfa64bca131f0d 0x284c3394b3f9426 0x32765098f308ce7) (w 0x2882653ca131f61 0x284c01c4a219426 0x2ade5098ab68073 0x27ea4feca1313f9)) (q (w 0x284c4f349fb9426 0x32be509900c93cf 0x2772659ca1319c9 0x284c22f49dd9426) (w 0x426509810888bf 0x204eca130139 0x284c3c540019426 0x2df65098b7c8f17)))) (q (q (q (w 0x3b8a5baca1316e9 0x284c21d4ce59426 0x284e3198dbc8877 0x265a682c02b1d31) (w 0x14a2685c6b500da 0x101430e4d0f96f6 0x9a44f643ed87da 0x16a60d985a88c3b)) (q (w 0x1dae216876b095d 0x34fa688c1b31025 0x346e6e98451000a 0x257a44ec89d0a55) (w 0xb411b4d3d84d2 0xabc78882b29a7f 0x25147c688da9aaf 0x23c0d2494592ba))) (q (q (w 0x154c2ac875a9af7 0xae462b8e149b23 0xf9470283e306b2 0xe146f5869498af) (w 0x365e1858e9c9b2b 0x76e061807b03b5 0x1e2464c1311191 0x34a430940798c6a)) (q (w 0x36660b081a29a53 0x28ca6d1c1050d8d 0x1de40d24db784a2 0x4d26e8c08d0ef3) (w 0x25026e9c005001a 0x35c3a84dd98966 0x8f415040d789fa 0x8c11e8cfc9bbf))))) (q (q (q (q (w 0xa9415180cf00a2 0x1bc438a81a50346 0x18cc63d4cfd8632 0x76e0ed80c69bc7) (w 0x31ea6f2c66f1749 0x9a43164deb85d6 0x2f061238bc08c5b 0xf926f6cddf1dd1)) (q (w 0x33f63a683e719fa 0x41409d80cd0341 0x118c5d48354819b 0x15a41c8853d0d32) (w 0xd6c1dd83e088c7 0x98413386c503ea 0xa94151820d0426 0x31ca1f0c74d0e2a))) (q (q (w 0x9a42f0837f048a 0x13fc5aa84351386 0x13b4207840d09f6 0xc396875f0eee) (w 0xc0c17e8eff0d7e 0x263410a8347068a 0x26c04b8941161e 0x1fbc4eb81a70b02)) (q (w 0x146c52d87930e52 0x1f7c3568f2d1006 0xe44748a4b15b6 0x40c48188ab1252) (w 0xfe21bfc6b502be 0x240c6b680bf028e 0xbb463d472d9052 0x50407b80bf1fea)))) (q (q (q (w 0x16140cb49c3827e 0x265c63d837f078e 0x270c17382f305da 0x95a1bfc903109e) (w 0xdfc05f803f028e 0x19c4b1872d119a 0x14024807100be 0x20a442789031306)) (q (w 0xe641c98c7a817f 0x38405f817a84af 0x2ff443940bf90e6 0xdfe439807b04ae) (w 0xf1c63d82ed1ed9 0xdfc4e1818d0796 0x12c44a0437f90e6 0x270e12b83f88e5b))) (q (q (w 0xbb463d80f71799 0x3fd2525c9c3016e 0x292c03d83cb17ae 0x20a443980bf06fe) (w 0x6dc0dd81b1109e 0x2fe0de89030352 0xf2c7fa8f710319 0x31ea1bfc2e700f6)) (q (w 0x273e1bf80f7139e 0x54c0c6803f1fe1 0x273e1bf8257139e 0x61c088c11118f5) (w 0x31ea525c25701ee 0x54c01f80bd1bd2 0xdfc12b89cf1496 0x6ec0d8882910e6)))))) (q (q (q (q (w 0x2fc0de89030352 0xfc66a8c7a86ff 0x4424e7c25702a6 0x95c4e7818501ee) (w 0x6c4414887316e6 0x6f448181a90376 0x213a05fc37f017e 0x1ab205fc0bf036e)) (q (w 0xdfe0d381118de2 0x42205fc0bf12e1 0x345f849cf9bb6 0x63c0a780c89497) (w 0x11a5d4c07d161f 0x9a45bf4bcd88d2 0x1ac4685899a97af 0x342e6f088f497e3))) (q (q (w 0x4d26edc1b3106d 0x301c2c14d059a0a 0x2744824c078cc6 0x37e611585ea9bd3) (w 0x69a6ffc4e315b5 0x2dec43b489d913a 0x386e27185829c1f 0x2342642cc851205)) (q (w 0x387e081811f06a2 0x18ba3c6c78d0b05 0x246804e259e8a 0x1745a14d01801e) (w 0x2bea5a1c4b50186 0x25b271ecd770d72 0x128a720c81f1d96 0x204a729c4830d3e)))) (q (q (q (w 0x390435c88ff1d96 0x396650b8a411cab 0x38f416c8e150572 0x1a6434a860f1d66) (w 0x1a447598e3c9cb7 0x351c3068e638c66 0xf7c1df88669cd3 0x321447f43df8d72)) (q (w 0x1fcc3a383df11fa 0x133437286eb0dce 0x2d142cc8085084a 0x8dc68186ab199a) (w 0x2ab471e83850652 0x327c1ac82b90e32 0x18c4326868b0bda 0x3aec1288e690846))) (q (q (w 0xf7e53a8e5b0b5e 0x3852642ca171ca9 0xae41ef82d91cb2 0x19443068f3887bf) (w 0x29d475d83df0ca6 0x1adc47b43df8b5e 0xf7c58acb1512de 0x39567d18e3c87bf)) (q (w 0x23fc481872111a1 0x396647c88ed11fa 0x2cbc72ac3291ca9 0x2c5453a866f0d2a) (w 0xe5b87be 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74962256289190918019350625),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(28,869295341987176495),(33,4888595568657619472939853511205009),(54,16712081601),(55,13651113095330943262770),(58,58337054090517623562469515),(60,8892321548159524642955),(72,35063092006408789804113967),(78,74961887142613322904313953),(89,74962293182703809215398082),(95,933921),(102,86448526675474819022266387),(106,14362869846),(107,16617236416925606785221221818539524102),(109,125906967076897),(118,56825306493165181198278796),(119,119310837670039),(120,58337017233056073467568161),(125,136351119843371),(127,544757697290793403921059741836),(128,121508719665298),(132,136352395354240),(136,2351232),(145,62567150450249943745183770),(165,16175136961),(178,14362787926),(187,1278107),(188,64080595611984007657504902),(191,13825064987),(192,828762948898177171),(208,157232310468630),(209,157232310468622),(210,157232310435854),(211,157231907782670),(214,1288115264999538735),(223,2028471242602572963435951522136070),(225,54408008319310178454085665),(237,58034933374622454298820744),(239,80273610948643),(244,7158165463545855164550),(245,873792345753075846),(246,1121528813870055605),(247,69823436044572409723961478),(250,14905419600110310195234),(251,873791246241448070),(252,873793445264703622),(253,873797843311214726),(260,107214464712872),(267,8855504605810728960144),(269,10846928735012546469894),(270,10847144907794660253702),(271,10847144912192706764806),(273,1121523315976298665),(278,1040455770549117063),(280,69823804979453883109982342),(281,75264524642109965081100456),(282,1035923583082487942),(283,1035927981128999046),(287,8486470661086043586694),(295,1049435481946030249),(299,869296444452053106),(305,1277979),(309,1414166019941048346),(311,10994736874783114616842),(312,7932676465779899326496),(313,11678351531),(314,11544125578),(322,1026919682966642856),(344,792729752825872427),(357,96718788480624495413166097),(360,2271877479334687806636249575604240),(380,203417369329699),(388,11289920813158069854226),(390,12081062034),(391,287236849347309189185243791398),(393,123616354697178089397747746),(395,112443752355270242096283730),(407,932353986194964614),(422,4462635250374772020399927075176592),(440,129757137494162),(444,7505377983709173572500941930512407),(445,869290946692645017),(447,70370489188366),(452,109412029908202684592807978),(465,614076596982460083579682824349),(466,13356478642840375132207),(495,65289927314018603883430017),(496,589390329183402365469957920360253899292686),(500,2914918868503589240846),(501,8892357563210903445672),(502,75264524642109967430238414),(509,117659959230487),(517,15571148995),(520,14794739153262386675778),(521,7342742365850772844723108072390698),(525,136904567341208),(527,1117025214175764678),(531,1121523315976626377),(535,132506990485703),(538,12027664488512367419398),(539,12027736546106405347334),(540,14462706768234112671750),(541,9150620989088540393569),(542,1121523315976560841),(544,1121523315238314134),(548,1121523315305160857),(549,1040450275608289415),(550,127008761110697),(551,1049465170840576134),(552,8486466158039662133442),(553,19109680895795185690677187267669344262),(559,1288142746280001558),(561,75264487744112170787610774),(565,1049431081818857606),(566,932345739924816007),(569,12618009843415447429145),(574,12175256455500821782538),(575,12175328513094859710474),(576,12175328519691929477130),(578,130305953980587),(579,13691871370),(580,13826089098),(599,1504245711217672206),(614,12886179873),(617,86447051503457458941984800),(629,12470404365078758055954),(630,12470512451469814947858),(631,12470512453668838203410),(633,14363033811),(634,117661972979858),(635,14228807826),(640,931043344366741608341088698420),(642,16443138194),(643,15503769766),(650,8154420235271450837128),(651,1121523314298642585),(658,1540279456911474758),(659,1540279456911474710),(660,1540279456911376406),(661,1540278906820018198),(667,68916704763853643288092819),(677,828762948898070675),(682,8486331036855090684078),(686,1414228696466415663),(693,9187505488733100589209),(694,4722884455657577725994),(697,616568195125877223662843969680),(700,8892371099301170503862),(702,1558296054712647754),(703,118211392749703),(704,1558296054712582170),(705,1558295504352788506),(710,132504104657071),(711,1035937327380496551),(712,123314123386407213708361757),(717,1558298803491717149),(718,106114483224721),(719,157236672569366),(720,465523393786755840861655188370248951742470),(721,57491443542417847953778846112267059206),(722,1288079524361404433),(723,284758853980834210783664201807),(724,3247018808625047150606),(725,576504186167099414),(727,14497276099),(731,12987084341976316444704),(734,194620672491619),(735,194621209362531),(736,194621209395299),(737,1884387),(738,227),(762,13691871367),(764,8486466157489234174016),(765,74962293182703809685160130),(766,13282160193960348811304),(767,1085489020795371696),(768,13282196226605859799080),(770,1040432681274704047),(771,132506654679185),(776,67133275189388981916361330632406958114),(777,1080992019110232232),(778,1117020816129196200),(779,9150666051479267508390),(782,11142315362309238030383),(790,13429720619804533293099),(791,1639371844329504812),(796,131957301805228),(807,106115154485408),(811,8486331036855224877224),(821,33853944681719847509622818),(822,1675405039931916340),(825,508942496047685664),(826,136355885252788),(831,9187564043226314096814),(852,1035891143395270746),(854,3539072),(861,14351864145614343323654),(862,113256879095883),(863,14499438098204019736582),(864,14647012050793696149510),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,3449143),(870,1400676665629884486),(871,1974501),(872,3547451),(873,247607957162471253891663331334),(874,8117436673482283974801),(875,9150449851754151936057),(876,111829881547431942942285874),(877,69520355917831526730317998),(878,7600635071903371583514),(879,118477903405421912725274630),(880,118761685377159),(881,3514649),(882,157240632016910),(883,3383583),(887,963869287847886934),(888,3547423),(890,14499591230488700059682),(891,14647165183078376472610),(892,14794739135668052885538),(893,14499591248083033849922),(894,3187043),(895,927820696665718806),(896,3186983),(899,2150183021712667094620374800023562),(901,3383599),(903,75264155639668449299849369),(904,1771099121151471960078),(905,14315123807345938333762),(906,3547439),(908,118761685901447),(909,282280554095039643588122443799),(911,3383607),(912,19940752691209069401735408180477222959),(913,69519949760650745286623279),(914,100059182391339),(916,3547447),(918,111063962894414),(919,6494033124652764766344),(920,103916131229862),(921,3416379),(925,13208332681418425950255),(928,1288079526509010976),(930,80273610948709),(932,3088705),(934,3547457),(935,3187015),(936,2028448957264014187361744988487686),(937,3219805),(938,14647165200672710262850),(939,3252597),(940,14942313105852063088706),(941,15052993570294320398402),(942,3285353),(944,2068998919981883390543564107759622),(945,3187019),(947,3318091),(949,31435871780660140250316814),(950,3481935),(951,3514703),(954,3187027),(956,1771099123350495215630),(958,61479228978961233119319965065135325250),(959,3449175),(961,12655551931824233791558),(962,131957301878956),(964,2434136767347830231678982132613144),(965,38690090848689112069111840),(966,1292583126337929242),(968,32342381650910976496230442),(969,3514715),(972,3318109),(973,247616118703174372530829410332),(975,125906296438807),(976,80273610948722),(977,190221686366290),(978,3514721),(979,1080944184179867760),(980,702641815480746012),(984,106114683740217),(985,792729753228730503),(990,414381199000338454),(993,2973999),(995,157232310493206),(1002,80273610948714),(1004,3481969),(1005,85772108693537),(1007,3506304),(1008,8486186851289478258711),(1010,1288077325875019802),(1014,136355079839911),(1016,3449209),(1017,3449191),(1018,7896138818633998917771),(1019,576509136654090295),(1020,2028466291749516060052333485178886),(1021,576496490458251296),(1022,2810167),(1023,10201727009),(1024,3440768),(1025,3473536),(1026,113812943519879),(1027,38688983926947801589170246),(1029,58337312398983898271449121),(1030,1026919683100868776),(1031,13761568335255637671942),(1035,11806492703664302719005),(1048,684627416971264024),(1053,106115020226720),(1055,828762948696719399),(1066,113262583201825),(1067,1121531013564825817),(1071,70374918840387),(1083,12618090910408166268998),(1084,9150666051479267893455),(1086,9663946777),(1088,864771402066083904),(1089,34458149440711615975153682),(1090,2454431560583041301546289728946210),(1091,1035943925054292115),(1093,105560230600737),(1094,2028404388097315963414624241598479),(1095,1085473624679514269),(1097,80273610948698),(1099,132504104575136),(1101,53330676514872),(1102,3210102802479558344718),(1104,10551947485560401297437),(1106,9150670554529273585864),(1108,12885770273),(1110,127008023109836),(1112,13893206214),(1116,684610372191936536),(1117,1121523863249158325),(1118,136905372786861),(1119,18777373921608059592012769921887248418),(1121,1558296054712647709),(1122,116009685147786),(1123,927841585306451985),(1124,972895730905047175),(1125,819734304602726454),(1127,12885639201),(1132,10470162465),(1165,3357523620038594265102),(1174,12886147105),(1186,886434589258986293865833160751),(1190,58034933280043013631991944),(1194,927847086018904097),(1230,783705507583754289),(1231,105563586494497),(1232,196819561537603),(1233,196819561537571),(1234,8486322008206566809616),(1235,2629919),(1236,1035945575462789254),(1237,2941231),(1238,113257281831009),(1239,864776896872423488),(1240,864774697849143329),(1241,1035913683047817277),(1242,576514084792107040),(1243,157236269940758),(1244,10552654568846659166230),(1245,38688024556625685391785998),(1246,316949224343213728106459562016),(1247,1121528264047395029),(1248,8412692696941886718105),(1249,7121235940555042791538),(1250,15435874331),(1251,869295894494912657),(1252,3088695),(1253,13893189647),(1254,576527280542253112),(1255,1044953873759264896),(1256,4722830383870988599310),(1257,1080990364070625377),(1258,2028448957264014187371642338213922),(1259,3481959),(1260,4722884455657577693222),(1261,1035907085977903119),(1262,576527279736946744),(1263,544999334170386520),(1264,13892149319),(1265,7121235940555579719776),(1266,127008023109834),(1267,157240632016918),(1268,13892804747),(1269,113812742217863),(1270,11142297321521979711530),(1271,1121528812863414441),(1272,13355929156955451023407),(1273,113812742398087),(1274,11806425149669892284448),(1275,1080949679992873053),(1276,16107815002),(1277,85770497163278),(1278,1734183115005916004366),(1279,10551974509359336529975),(1280,1080969474155085885),(1281,13892698183),(1282,13892116495),(1283,101167352135703),(1284,108205613165563492789141574),(1285,8412683683694915035271),(1286,157236269940750),(1287,1288082825849348110),(1288,8855198355534348337206),(1289,1121528813869990061),(1290,1360145914559586318),(1291,12886081569),(1292,932354531118497878),(1293,11437526296992653131814),(1294,101553901269623918823596043),(1295,113813212414091),(1296,1771099123350495248398),(1297,810742502202245148),(1298,1288082823433101326),(1299,2629947),(1300,725165861937872960),(1301,1044962122311065775),(1302,559606930624056423382736355374),(1303,1121523864993988761),(1304,4722659249833927426065),(1305,101167352111273),(1306,55314591967526261657600136),(1307,29319845722916825407553568),(1308,1085473625417785504),(1309,105563317870616),(1310,316941969902793790644325449754),(1311,157783274373146),(1312,12885958746),(1313,80273610948704),(1314,3481903),(1315,436899747295928345),(1316,2547999),(1317,873795096478441611),(1318,131954281414720),(1319,2482304),(1320,4722830383871055749134),(1321,869290946961080477),(1322,106114617548960),(1323,13356375013869389955087),(1324,1040432131183337622),(1325,3514655),(1326,1121530462063755417),(1327,1116998272918749241),(1328,7932924192900087103622),(1329,14430003350),(1330,1085473625686343855),(1331,3416411),(1332,27506309415048039130251290),(1333,127008023109774),(1334,136355549544577),(1335,2744607),(1336,16644055153),(1337,16174915760),(1338,16644571265),(1339,136351656714294),(1340,1040432130981970062),(1341,13892698187),(1342,1035891143059628115),(1343,126450683011155),(1344,85769557909565),(1345,1035933474257379361),(1346,15503745190),(1347,13208413754460270542886),(1348,684613671464960032),(1349,63228831621216),(1350,6442688539),(1351,10469769243),(1352,136354877939814),(1353,923333041904107668),(1354,118211795427475),(1355,126454307012635),(1356,70370891841550),(1357,16644964481),(1358,16711983288),(1359,1121514516997619865),(1360,9187564032778806100141),(1361,9187577558973267247304),(1362,127007485730951),(1363,16174678121),(1364,3449203),(1365,132503567728809),(1366,7084382987553988771984),(1367,79172421296218),(1368,1695939),(1369,1035927975893524519),(1370,7969898772231695442056),(1371,4722911480553876947000),(1372,1414189110893363247),(1373,113809588076679),(1374,15200693613226860216349),(1375,4685689757393953524971057843535898),(1376,16624574905800796888285198),(1377,247607957162471252242194317318),(1378,2028404384168011861222355525255174),(1379,3416435),(1380,116010759012502),(1381,1360145914492403726),(1382,1288082275288080416),(1383,7416311777693990502540),(1384,11879669898),(1385,131949046538257),(1386,127008962429102),(1387,38688024574640084572438554),(1388,1085463728604979342),(1389,576511335945879578),(1390,927820695659618382),(1391,96718788480624496352821280),(1392,131955220938849),(1393,65590129361330985631858828),(1394,1666395090623021111),(1395,75264487744095128357609640),(1396,131955220938830),(1397,136355885293748),(1398,172636010537010),(1399,3481963),(1400,103915594293390),(1401,8486322025257252274310),(1402,1414193508939915290),(1403,66497856833787026402869393),(1404,3416427),(1405,98967590600800),(1406,1085473625686335657),(1407,65289927079803932852248712),(1408,35063092006408789468790858),(1409,1670894292203814954),(1410,576519580202450991),(1411,16175136817),(1412,96718788444595699669467183),(1413,108208048306936699987705926),(1414,75264044819574826139541676),(1415,4462667431979057076604786407776396),(1416,8412710712439907877058),(1417,9150670557827942875336),(1418,16107700353),(1419,100616455241779),(1420,1116998273120706712),(1421,1026942225236975816),(1422,1035933475129811008),(1423,136353267327054),(1424,1914089222441615402),(1425,8486326530506415587462),(1426,74960522106096258303393944),(1427,136905573728361),(1428,106115221528736),(1429,14832722075),(1430,932353984919879819),(1431,136905573990569),(1432,118211594494102),(1433,819750799357165583),(1434,1288077324331466777),(1435,128103306305670),(1436,1085495616254476457),(1437,16617114724944771795730637837180223498),(1438,2028466290842674116885172300431366),(1439,2066283061724913541134),(1440,916185041101089603360561643547),(1441,71636492556932600411832456),(1442,118761685942470),(1443,109412682498185),(1444,136905372786864),(1445,869298094524833945),(1446,931027632500050764523907579929),(1447,3948040130970779885582),(1448,1040449725517127830),(1449,1116991675178483841),(1450,262466865186225991416331452422),(1451,70370891874326),(1452,1819518574713471015),(1453,38689869442725882091987023),(1454,3209985700644520198170),(1455,576504185160384529),(1456,132506721984657),(1457,1085497268139040913),(1458,1085494518957400233),(1459,123314123386402266375880770),(1460,869293696008462448),(1461,117658281451606),(1462,1035925232752582790),(1463,106115221422237),(1464,1040449725516931207),(1465,106114483200145),(1466,70374851346454),(1467,55616491349509745386070151),(1468,106115221397657),(1469,3514711),(1470,927811897217253398),(1471,70372099964954),(1472,576491542320398358),(1473,16644055130),(1474,118761685926023),(1475,136903627759817),(1476,13893189767),(1477,1035926881885814886),(1478,1950088878576943126),(1479,69521204589670402503540930),(1480,8486331036855090659496),(1481,1896072624640639046),(1482,1085494518957547718),(1483,1558304301049856011),(1484,13208413754460270772294),(1485,1121523315976634537),(1486,123324084731801904668377138),(1487,1121523315976364201),(1488,70126220951343373106135234),(1489,1040455772629557383),(1490,1121530463808970968),(1491,1414189112973738031),(1492,4462667440744359578133654846775441),(1493,190221686366282),(1494,74961333870937287085834423),(1495,869298093920813089),(1496,123616834470152191827386402),(1497,1396163716999209010),(1498,172629432959026),(1499,8892199941620918059041),(1500,1040450275608510671),(1501,136905372827879),(1502,1288072926284955665),(1503,96718234826095207838384153),(1504,297137347494716231541116469282),(1505,123616539322239865447612450),(1506,544971292731113504),(1507,1288077325875019790),(1508,32342160285471891928596494),(1509,810743601982406702),(1510,977373488317800582),(1511,69521389057112788866498754),(1512,1878060425422848074),(1513,8855473083357954695207),(1514,1288059731944095769),(1515,576519579531337754),(1516,7084207325725359611937),(1517,7464543302034975121872213387386988),(1518,1540348726412509251),(1519,15975456864322930016288),(1520,106115489857593),(1521,2941275),(1522,1080977172481187894),(1523,8486466158039729242251),(1524,8486466158039796375752),(1525,8486466158039796351170),(1526,106115489013809),(1527,16616688715104353167133541411229655046),(1528,106111530057825),(1529,4192714342002506581849561790602810795084881954),(1530,1666466560019808338),(1531,16175136989),(1532,2271889873848535090615370251567138),(1533,136347495440417),(1534,106115221397649),(1535,100059920646177),(1536,72542670448848202592682128),(1537,8892393611801749258441),(1538,69521389061617488005497026),(1539,34760233285631686878838810),(1540,30225580708309479234822183),(1541,118211594018951),(1542,901329760518984575619112189995),(1543,123615579938415747535069194),(1544,3579078226248617820189),(1545,846853145309220565352855535686),(1546,7627077366491404415415201427030088),(1547,846849518089030855946956030024),(1548,1026942224498704541),(1549,70427898814747242860322966),(1550,576524531696156754),(1551,75264229273503114548084790),(1552,1085473625686147217),(1553,1085473623807074449),(1554,103367400792108542938767439),(1555,122407429021691294494851138),(1556,869298093920854161),(1557,14564319433),(1558,8412584596254762442891),(1559,1085473625417654417),(1560,1085473625417687185),(1561,7564079388915934544008),(1562,436884901674221593),(1563,1630361895557636173),(1564,4722776353871411855374),(1565,127008761258150),(1566,15200693613226860347424),(1567,16617195862012337906097615701350211602),(1568,1080992019110232241),(1569,127008090284233),(1570,118761684885527),(1571,13761721467540317995042),(1572,1666395641519685651),(1573,1121502422705299632),(1574,132506990420113),(1575,8560329705972183711912),(1576,100616455241874),(1577,136905572950073),(1578,3288653839),(1579,6490943060106338717513495549018144),(1580,9187505488733838868674),(1581,1080963972637048849),(1582,1121523865061171353),(1583,856757874586225719177231654945),(1584,136904768413877),(1585,96718788228417418722279441),(1586,792713258406576143),(1587,157233853997081),(1588,136905372410025),(1589,62476312249936261170533370821792563266),(1590,1121523865061089449),(1591,1121523315305275561),(1592,65288746528717261354746001),(1593,576487143736950822),(1594,1121502422705299616),(1595,4722803382617142648864),(1596,136903694680245),(1597,98967590600818),(1598,100063142076470),(1599,1044962122311327951),(1600,1035947225669820618),(1601,70372771053594),(1602,7084198313575416463407),(1603,13893156879),(1604,1116992773347090489),(1605,576514084724908058),(1606,72846340947973834312057026),(1607,131949046538319),(1608,932356186828841099),(1609,4722803382067117948953),(1610,614061785242683174648071667744),(1611,4464621008333423632416),(1612,1026942225639629000),(1613,972895731106373779),(1614,576523978249003034),(1615,9187564043225576104141),(1616,136354006221005),(1617,1288079527045947424),(1618,1117020815256895700),(1619,1288108665379086368),(1620,113812742193227),(1621,12765628834750780792858),(1622,1630361895557480459),(1623,1288108661419540502),(1624,14564352146),(1625,157232109133846),(1626,1040449725315375251),(1627,1842008533760172038),(1628,117269494144196338226946082),(1629,14942272563556993163270),(1630,901329760518984575618105368620),(1631,11806492703664101392409),(1632,122105197422654854925770786),(1633,819754099772031030),(1634,136905372278929),(1635,1396163716999208998),(1636,932356186829086859),(1637,262466865186225991416331493382),(1638,96218408665226),(1639,1044962122311000233),(1640,869287647553724561),(1641,106115020095641),(1642,106115020071065),(1643,28723388481),(1644,932341891634348177),(1645,7121294492848293650486),(1646,8117414157133615882380),(1647,1049465169229701254),(1648,1040428282691272873),(1649,869296444452053046),(1650,1288072927291637782),(1651,8597218682273772396691),(1652,8006855301971831169081),(1653,132506990420143),(1654,96218677100583),(1655,968387732895309959),(1656,1121523865061097589),(1657,7969961822627082592394),(1658,16174669997),(1659,873796744135131270),(1660,8486470663288824971398),(1661,79172421288015),(1662,71947061667895796566125446952206467086),(1663,1040432681274695830),(1664,68915929865478614002499726),(1665,968387731553378443),(1666,64684283645937042022654098),(1667,963849490866233359),(1668,6442836011),(1669,103370241644737440403423254),(1670,1040455773166624934),(1671,1932092624492609558),(1672,864770297587572761),(1673,2089335797133173826439968242941962),(1674,13651113095329869389879),(1675,15369437304),(1676,1878064824006098994),(1677,8486497687085679968450),(1678,1396179110161997862),(1679,7584038929),(1680,125908511481958),(1681,977399330801049742),(1682,29922832695026112912244742),(1683,977399330532155534),(1684,8855486620552029077654),(1685,13060772240176380764199),(1686,13651108582381641228307),(1687,8486452642841458229398),(1688,118207567044679),(1689,127008760782983),(1690,9187564032778806075537),(1691,130873009199294453656182826),(1692,1121528813870399654),(1693,13355960682703672369199),(1694,6040182827),(1695,1035927981128999055),(1696,108208048433055081740124230),(1697,1049465171377447046),(1698,1035947225669755014),(1699,136905372827849),(1700,72544146377539579370864806),(1701,7748497284557959864409),(1702,113262583488576),(1703,131951059927119),(1704,576514084724662289),(1705,105560700215360),(1706,113259362263136),(1707,8597218666330316988586),(1708,111230326070596805665177648),(1709,1540279456911474743),(1710,7563957791726800871560),(1711,131955221332032),(1712,864787894874734625),(1713,125907906732129),(1714,1080990368231374945),(1715,131951865233435),(1716,702640713217318928),(1717,927847080649941007),(1718,797233348962942992),(1719,3367548648892260790728930442054176270729756678),(1720,8412584591307564245134),(1721,1062949579429642294),(1722,8412526042313250930856),(1723,864790096045736000),(1724,927847086019190848),(1725,1288072926284922897),(1726,824256600088977543),(1727,864749957629435968),(1728,132502963724459),(1729,864770299802542144),(1730,8523413693231168536710),(1731,8486466149785069477952),(1732,101716571013289),(1733,127008760971335),(1734,121510397894802),(1735,869298093987987513),(1736,123314123386405014953541657),(1737,131955220553818),(1738,1121515066753458342),(1739,968375087236817043),(1740,157232310493198),(1741,224308023312483),(1742,1080977173152276544),(1743,16107815056),(1744,131948509667345),(1745,123615100178949695544049670),(1746,79171347497039),(1747,927825093706129432),(1748,8486321992267675230262),(1749,684626315781611544),(1750,2028466291749516073564784185065478),(1751,1121502421899878560),(1752,96768768532615),(1753,9187577558973266985127),(1754,12416573609),(1755,100617193644201),(1756,55616380669045303061651592),(1757,65289410570967669760229521),(1758,1121528814205984944),(1759,136905372336297),(1760,132506721837225),(1761,1121526065158389941),(1762,1067478468093370536),(1763,69521204589671502350762184),(1764,131957033476281),(1765,1630362445917470767),(1766,8855306450726129352848),(1767,869295344739156113),(1768,1771099123350495215633),(1769,117657945956491),(1770,9003074067446503940253),(1771,1121502422369714342),(1772,909835985910382670),(1773,864774695634083857),(1774,487301631484064890391735115939970007236679),(1775,11142090152090762821673),(1776,12618090910408166268950),(1777,1085497814405152882),(1778,1121528813870317781),(1779,16443400371),(1780,614087779804550414239657631808),(1781,8892141388778985103474),(1782,411078048925822023393198867443441444667426),(1783,70428415467721786926940354),(1784,83570534850647),(1785,106115221545133),(1786,96768768655499),(1787,101167352152230),(1788,1040455772025577647),(1789,128104850071694),(1790,113813144846474),(1791,4722884447410435317786),(1792,1044952773643403353),(1793,896308694488260742),(1794,96718788444595699669393440),(1795,918845935957803149),(1796,7121262966551994310710),(1797,909827189817065526),(1798,85768349687833),(1799,15827824379233628250182),(1800,614088687900872197106937569428),(1801,106114214731921),(1802,1425454),(1803,131957301805227),(1804,1582191371073917348503010435743750),(1805,12765664862997775466522),(1806,824254949143756935),(1807,7084378484498277859351),(1808,13208386729564038815782),(1809,128106460790951),(1810,2271899769509577041454780643360774),(1811,960671696029278924051612762146),(1812,106115221594288),(1813,106115154485424),(1814,68915892985501815422681256),(1815,130303940485286),(1816,15906463915),(1817,869298094457921712),(1818,13208337187767973437478),(1819,224308023345251),(1820,7121276478999942758446),(1821,8486470661086043488339),(1822,864790096045736065),(1823,16175112368),(1824,5313094688823579107360),(1825,132502963740838),(1826,75264635363083714307678375),(1827,113810930253963),(1828,75264635363083714307678358),(1829,7084252339176946802713),(1830,113812742463633),(1831,2028374673607142817089751238328326),(1832,828762948831158441),(1833,9039967559442951667851),(1834,8892195438572724355201),(1835,58639691477378641496719494),(1836,569510453225771765016490868783),(1837,65289927291492359208042625),(1838,1396146123604934675),(1839,1116991675178483832),(1840,1540348726748053526),(1841,616566986089552803119559409793),(1842,13355924648408021327914),(1843,16174678189),(1844,75264524574542227446235265),(1845,869295894897729693),(1846,172627352502301),(1847,6530629337284243357713),(1848,7637744776267170939016),(1849,106115154436265),(1851,13651113095330339184727),(1852,132504641413265),(1853,1049439880529477801),(1854,963879731866034322),(1856,124806650757288),(1857,74962256293718160435437736),(1858,1026919682631073959),(1859,8412526040113757872262),(1860,1121502422705234089),(1861,108203325485551235583762502),(1862,13872496542763753201720),(1863,123615100178949695544115210),(1864,1085463728873414798),(1870,968375087236792467),(1871,1040432681274720431),(1872,13892935819),(1874,1396179110161997846),(1876,810742502202212376),(1877,98967590600810),(1878,1026919682631098536),(1879,927840490828922958),(1880,8486430115490425069607),(1881,134703060787329),(1882,113256140496911),(1884,106115490054177),(1885,16711983320),(1886,11142869348493644128270),(1889,869298093920878737),(1890,869298093786661009),(1895,9187527987483609186358),(1897,113259362271329),(1899,1040432681274515591),(1900,9187577548526832779416),(1901,747804643539490373091471999016),(1902,10847144907794660253719),(1903,64684320575451787437424774),(1904,74962256293718159898493070),(1909,13892149263),(1911,896302744545095595916033155121),(1912,1914089222441812010),(1913,8523413693231168536719),(1915,1751936541212762118),(1916,1121530463808970936),(1917,136903694655641),(1919,14942159963120948363279),(1920,10588949062300115591190),(1921,136903694753973),(1922,891425031574052344718489354278),(1923,11437526291494759424041),(1924,132506654941360),(1925,14351864157160289263626),(1926,262471398731836522570574807046),(1927,64684246671374755394920582),(1930,96768768704678),(1932,70126220951324129169359015),(1933,767614100285683728870908674075),(1934,112443752355270242096021554),(1935,10884029392041627942946),(1938,224307486441571),(1939,3408000),(1940,70372771119130),(1941,136905372541104),(1942,3383424),(1943,549957784193497929607120731413282958934050),(1945,247607957051759260403119644678),(1947,262474119626695491017844785186),(1950,503637843795665278203456558679590902759458),(1951,12618469225971206258775),(1952,134156257042493),(1955,117660630130774),(1956,106110926061674),(1962,1121528813870317752),(1963,117659958722583),(1966,15571148966),(1967,117269973917192982993928258),(1970,4807438689516412479535165075472524),(1971,6383294111765278867592),(1973,7637672708777528352904),(1975,4381530368342877992106098368331910),(1976,55919313131750608111542412),(1977,1269895),(1978,963870385950048399),(1979,66498483964537087903039633),(1981,71334740847996841953042572),(1982,55617266144289887205113992),(1983,136351119769643),(1985,65288783476248604570755222),(1986,355821206349496334),(1989,13208954221050171277350),(1991,113643491624268673533354039),(1992,13208332681419566997542),(1993,9150512902143969075257),(1994,74960116241692341310070841),(1996,1080962878159519856),(1997,13651108582384393183287),(1998,27203930336646697224339496),(2000,720655664367935503),(2001,16174784685),(2002,136905372786893),(2006,108203104088588605979025455),(2010,1116998823144915064),(2011,869298093987930257),(2012,131948911910955),(2013,1080963428250927248),(2014,86445317270822096967688209),(2019,132504104665261),(2020,105563317608481),(2022,98967590600794),(2024,85772108308513),(2026,16174817453),(2029,16643981339),(2030,136903694672053),(2031,103916198355110),(2033,1121502421430018193),(2035,1085473625350676640),(2036,7600869300870537158753),(2039,6789212565475876470904),(2042,869295894763380881),(2043,869298643206905946),(2044,31133086873890274567987214),(2050,1085494518219399344),(2052,113812742217867),(2055,1117012018358452376),(2062,127006546518185),(2064,1040450275608486038),(2067,8412544060560386654376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387161 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25b44b8872111b9 0x39d64b3891312d6 0x396673a86b91cb1 0x7ec11b8df51c2a) (w 0x192c71e8719070a 0x13c428486ab0c66 0x1a442d786770c76 0x19bc34a8359165e)) (q (w 0x142658a8a751bca 0x1b362dd86cd1d49 0x23f447f890311a2 0x25c436688dc9ceb) (w 0x39d435c896b12da 0x1a541ac86910bda 0x2e4c37546cd8206 0x216c2cf85bb1727))) (q (q (w 0x23dc47e88ff1206 0x16ec5c98cb29ceb 0x25b44b888671086 0x375473a86b912d6) (w 0xe441c28e3d0c66 0x14d408184250d9a 0x17b472d85090a72 0x37943488b2f0d2a)) (q (w 0x106458a8a750cde 0x290a1efc5af07be 0x4bc25b84b100c6 0x3f7a366c5310262) (w 0x326435584f719ce 0x2e4e32684b10a7e 0x1aac7d18d971c79 0x272c3724ce7962a)))) (q (q (q (w 0xd4224cc5990932 0x1bc424c8ce706e2 0x2e4c21285dd0f6e 0x25ac2b289710b76) (w 0x1a242f68c59193e 0x25a4326860f0d1e 0x1b362b08b150d9a 0x25c44db8a491d49)) (q (w 0x33a446e810d1482 0x1ae44b688430d9a 0xd9c62346cd8ad2 0x9ec18c84df0cda) (w 0xedc331865f1d4a 0x1ccc56386cb15ea 0x16ec18286e90dd6 0x29044818171136e))) (q (q (w 0x21fc47c88d1021a 0xd3c6058cf686cf 0x82c25b853f143e 0x2e4e2ee85df084a) (w 0x12644db8371140d 0x13dc5c987b70de2 0x385416c8e3d1b2e 0x29044818c850b76)) (q (w 0x183c34785ed0572 0x327c47e864d06ce 0x316458a85610ca2 0x23fc2b4883711f6) (w 0x19dc1ef8a170d9a 0xbd67d182f486cf 0x81c10082051c79 0x3164318836686e3))))) (q (q (q (q (w 0xd9e1ef8371162a 0xf7e48a86b911dd 0x9d21b3ca7506ce 0x1ae447e44999d42) (w 0xe5c75646cd92d6 0x1ae447f47b7873e 0x18345f54a0792da 0x19445a486530c62)) (q (w 0x346c3554b939562 0x1834301864b0d16 0x1a425f5cb931562 0x398c3264c0b9d66) (w 0x31a41b38e5517d6 0x1ae44b84c4794ea 0x1b3431083a50b76 0x23421d2ca0704d2))) (q (q (w 0x1a62642c8dd0d72 0x19ac0484c9f8c96 0x25c446e836106b6 0x3e6a048c6b9112a) (w 0x240c46885bb1606 0x195c72c82690122 0x38f413b82d91c2a 0x1b3434a86650ce2)) (q (w 0x122c7a38a41140e 0x183c2378be7090e 0x351c5dd864d08a2 0x2ac45c98c47193e) (w 0x29d433b83670c76 0x1e344504091962a 0xe5c34d4b0382c6 0x1ae4481469b9d66)))) (q (q (q (w 0x31a472a4c4792e2 0x30ac0484c6994ea 0x2ab41568f5c993f 0x18c421185111df2) (w 0x2e4c3018bbb117a 0x29d41ef8451096a 0xd9c0488c9f0d9e 0xbd43554511962a)) (q (w 0x2e4c32686890c1e 0xbd604883670c62 0x32641b38b1517d2 0x327c048851111f6) (w 0x2cc5f44ce78532 0x339c5f4ca6d0167 0x14442038c9f06ce 0x387c3de4ce791f6))) (q (q (w 0x138c42d858b038a 0x1a3c62383d10646 0x18c47598dc30d56 0xb6416f84871c7a) (w 0xd9c4798b9317ce 0x144464c88f51026 0x339c70a8c9f0122 0x2fa447b8b1511f6)) (q (w 0x101c64f836711f6 0x261c05941c58a22 0x101c64f836714da 0x2ce0e286b30a22) (w 0x23742a58d7d03d1 0xc8c4338a171606 0x38f427186ab07a2 0xb7c62386890d1e)))))) (q (q (q (q (q (w 0xbd42b8864d05b2 0x2e4c243841d0936 0x3d1c5208c9917ce 0x1ae40598b1506e2) (w 0x327c0488367038a 0x2ce288840708de 0x311c271817114d1 0x2eec31888b1084a)) (q (w 0x29d458a8f471482 0x11bc048854106ce 0x3962048c0b30a22 0x2eec34a838506b2) (w 0x385453a8e3d0cee 0x193412a82eb05ca 0x244351869f0ca2 0x1aaa059cb150c76))) (q (q (w 0x38f4759869518d2 0x29d4662865105d6 0x71658a80910166 0x2fac19585090a31) (w 0x38f421186910d2a 0x18cc31886a50d3a 0x29d46628e69038a 0x1b3c55880910166)) (q (w 0x2bbc1d240b3962a 0x1e0470a8c61189e 0x2e4c43b82e50c96 0x22c462c84251e8e) (w 0x189c31986311c7a 0x150436785c51562 0x33146238a410166 0x71658a809114ea)))) (q (q (q (w 0x31646a285f51901 0x177217acab11162 0x1c543f98ebd140a 0x12d21b3c7cb0f8a) (w 0x189423784a3016e 0xc8c5c882f506ce 0x385435585bb04d2 0x1a2434786cd1c7a)) (q (w 0xae417582e50bda 0x714328864d1776 0x29d45038c47198a 0x2cc58a86cf0122) (w 0x15a44cf8a20816f 0x350c042817104d2 0x281c52086031c2a 0x12c45c484b514ea))) (q (q (w 0x306432682b905ca 0x2dc35185ff1932 0x2c5436780b31856 0x24d2048c0911562) (w 0x2ce04888f10d72 0x169c61286270f05 0x207a05bc5bb085a 0x16c420087550982)) (q (w 0xeb4655858309fa 0x1d5c71e83111e3a 0x38543e782e505b2 0x399413282690c5e) (w 0x1ebc3c98af9158e 0x29d433b85dd0f6a 0x2cc23a8b150c76 0x160a0e2c5cd0b76))))) (q (q (q (q (w 0x1f4435d8cbb09d2 0x9b4132862f0f9a 0x1e4c57c8e6503c6 0xd9e23a87b50f5e) (w 0xe962748307180d 0x130613682651c49 0x14261da8f411955 0x1f2c3e486d10f26)) (q (w 0x11d41d284c11cca 0x2aa4281865c8a23 0x399426f87c50f22 0x5cc35d84c10e26) (w 0xd9c4d1851102ea 0x7141fe84290862 0x2cc58a863b0b9a 0x140c58041c58b76))) (q (q (w 0x1f145548577062e 0x1ae447c43678c3e 0x9b4284451192ce 0x5cc1d2417582ea) (w 0x160c1b3857c874b 0x1b1c3f5875b09be 0x9c2148175074a 0x26844d185df0bba)) (q (w 0x1f2436887f30f26 0x71430f87cb0f8a 0x19342f686890c1e 0x316424586310ca2) (w 0x15042dd80b71e8e 0x19dc1ef8371162a 0x2cc23a851114ea 0x216a05bca41188e)))) (q (q (q (w 0x2dc50341758d72 0x17145d040b78d9a 0x180c5dd863118b2 0x2c5453a8091016e) (w 0xc3a05bc3df06e2 0x38f20e2c215060a 0x1a24329430f85d6 0x180c20543678d56)) (q (w 0xa0c13e83b48a13 0x15de64486d68a23 0x1a422d3c5af1219 0x13ca2facba51bde) (w 0x17fe33784f39b8e 0x26842c184311975 0x1e4c3f485dd1346 0x1f143e4866d0fe6))) (q (q (w 0x311c2dd861f1602 0x38f436684f90622 0x183430786030846 0xf7c1b88b150bda) (w 0x281c23a8a750cee 0x17745f185828daf 0x207c35c88128eaf 0x138c2dd87568f03)) (q (w 0x10b423a8171188e 0x194c36685ed140e 0xb9453a8b151692 0x26c0478e150f02) (w 0x1b5a3abcb151482 0x189c319863109b2 0x2d2432986511bde 0xf7c58a80b70122))))))) (q (q (q (q (q (q (w 0x38543c082e514ea 0x29047a3809b011e 0x23da36bc757162a 0x1d5e51d8fc9036a) (w 0x5740ad80311e1d 0xe7c01f8a2f04ba 0x1e0630789ef05e2 0x27bc36b8bc71909)) (q (w 0x1e0e53a8b15016e 0x29043c8c475140d 0x1e0c376876d095e 0x2e6a3c1c6d7085a) (w 0x1e0c36647af8b8a 0x2dc53a87af1e8e 0x69453784ae8f07 0x3214503810d08ea))) (q (q (w 0x2d1451d84251482 0x2cbc34c866f073e 0x183c4f786d70f06 0xe7e53a80b7162a) (w 0x285c26687810ead 0x6a453a8b15016e 0xc3c329439f873e 0x29d458a80b70d36)) (q (w 0xc3e3ab8a17073e 0x18cc6ea866f1a69 0x1a6c77d8e3c8d37 0x13343ab830f0c1a) (w 0x2c5405b83df142e 0x2f42187c39f14ea 0x311c31386e90b76 0x281c3558475141a)))) (q (q (q (w 0x1d5e71e8eb307a2 0x19323c1c0b71815 0x2c543c18e3d0c66 0x3d1a3c1c39f14ea) (w 0x11d42dd8def0ed6 0x375450385ff188e 0x1b5c05b80910c66 0x18342f68a4107be)) (q (w 0x2c543c186030d9a 0x180c366875714ea 0x1b5c53a8b150f06 0x246520830f073e) (w 0x189461b89a30981 0x1fcc21883a50c3e 0x2f241f485bb15f2 0x311c37486eb1f0a))) (q (q (w 0x281c23a86e502e2 0x290418786d70c76 0x180c36685ed0122 0x2a3a1cfca75162a) (w 0x5d6520816302ea 0x160c2718b451e8d 0x311c52083e9084a 0x68c3748a67016e)) (q (w 0xc3c36b809102ea 0x2dc348866f0f22 0x2461cf8a4114ea 0x2de53a80b70d21) (w 0x30640ba8bc9140d 0x29d458a80b70c1a 0xf7c1b8830f0dae 0x2de04885851482))))) (q (q (q (q (w 0x2cc05b869f0121 0x1ebc45e8eae8123 0x5e2059cba50ce2 0x3c0048631087a) (w 0x22f45dd8e810026 0x1ebc2eb86710166 0x2e946f286030816 0x2de7968c3c8167)) (q (w 0x5d6326869d0d21 0x2be42ee89e10c3d 0x16ec4008f270fe6 0x18cc7558b8b18f6) (w 0x183c2f680910c4e 0x72c57d417982ea 0xd641c883e71d52 0x177c10a8c1f03d2))) (q (q (w 0x3cb440087470fe6 0x4c2f680911796 0x16ec6bb8009001e 0x6e41f3430f98f6) (w 0x2aa42ef865f0672 0x3cb440087470fe6 0x1a5433281e9183e 0x16ec6bb85ed0122)) (q (w 0x4c00487d518f6 0x18ec367860f001e 0x2dc0e68afa86e3 0xb9400b837106b2) (w 0x35dc5c587d5061e 0x244009800f0012 0x5d430786cf0c76 0x7360bc86510572)))) (q (q (q (w 0x2441ac8a17016d 0x19bc7298422861f 0xe7e04681a286e3 0xae41b8830f0d29) (w 0x7e4328828d05d6 0x5d43068179039a 0x1094197430f8d9e 0x16ec40087f30bba)) (q (w 0xc3c47f88fd1206 0xbac0ba85ed0122 0x5e432881cd05b2 0x221c64d8bea861f) (w 0xcbe3288b6d1bee 0x2c6c25a80851d79 0x2fac35581270a72 0x1834367868b0742))) (q (q (w 0x291432882b90c1e 0x238a1b8c0911006 0x197433085bb060a 0x5643ed81ad194e) (w 0x136407480df1526 0x285c65741598a72 0x12dc6a181590206 0x1a54332866f0846)) (q (w 0x183c02286cf06e2 0x296c4008aa90c1a 0x291475e80850fbe 0xc3c1978e151006) (w 0x3e8c0ba82eb05b2 0x5e432882b9039a 0x16ec47441598122 0x6b62f085dd042a)))))) (q (q (q (q (q (w 0xc3e50b8ca713b6 0x3af404284b7084a 0x200c3f98a5b148a 0x24470a88010fbe) (w 0xbac15c81750bda 0x5e40e6865105b2 0x3e8c5f58554865f 0xc34328871905b2)) (q (w 0x7340ac8007065e 0x2a620acc17502f2 0xd344fd4179810a 0x24404280a10ffe) (w 0xd3418789fa839b 0x296c0e6894d0ffe 0x7ec40087df0fe6 0x146470a842509e2))) (q (q (w 0x1a8c7218b931162 0xcac10185ed0122 0x18c4211864b0652 0x183c11b86cf0c1a) (w 0x2cdc3388695070a 0x7360ba81591df6 0x2dc47a827111ed 0x161460c899f0122)) (q (w 0x73432886ab0572 0xd6477d8beb0e32 0x56433886950652 0x56636781750c1a) (w 0x5620bac4e30a55 0x219a0accab10166 0x73604888f7102e 0x21840e08f2d1579)))) (q (q (q (w 0xd641c88dd5107a 0x242434886950c1a 0x27bc7ee8eaf0c66 0x197c554880084e3) (w 0x24c41bc8b7c861f 0x30743f98aa909c6 0x24cc4aa85bb1002 0x19bc4a08d35127a)) (q (w 0x3f7475782710cca 0x2424478809113de 0x9c605981591276 0x199426c85f51261) (w 0x2aa432f86631f36 0x250418285bb1002 0x24ec484893d1266 0x2cc0ac827111ae))) (q (q (w 0x10ac2ee40b38122 0xd367c988f0865f 0xdc62a7810f0a4d 0x2cd21bcc1b31531) (w 0xb3c70c43a1836a 0xf9c0b7816b0866 0xe8429581a513ea 0x14aa1d0c10f036a)) (q (w 0x2443ef43a596f6 0xfa616280b687bf 0x1892205cd191e4d 0x69a278c1e303ce) (w 0x12b429545198136 0x2f52256c583034e 0x2f7c35645ff82c6 0x218c0d889468cbb))))) (q (q (q (q (w 0x2c8440146cd96d6 0x206c0dd89468daf 0x4a451a46cd8d9a 0xac0aa4719807a) (w 0xec06480c70306 0x1d5e01580c68307 0x108a3b5c74713e9 0xca445d4783959e)) (q (w 0x7fc10182f68f23 0x1ed657788028f5f 0xaba3dec3b90cb9 0x200a3e2c2b31a7e) (w 0xfa23e5c5df13ae 0x162c2c047d18d6e 0x206e1228bf88fb7 0x26f219cc3391e09))) (q (q (w 0x194432682b90bda 0x1b5e23a86d6910f 0x299245dc1110345 0x11d42c1490d8726) (w 0x235c47284e31263 0x19f468a494d91b6 0x1ca408f8d5b1d4a 0x1e3c554877f0f2a)) (q (w 0x13c3a8467d89c6 0x230c5d580d309f6 0x68c00e87931916 0x5845ab87df14b6) (w 0x23f23c7c9b508b6 0x99456247959732 0x68c1da804d003a 0x1ccc3ef8a5b16ae)))) (q (q (q (w 0x151c3ad48c39e4e 0x194462d45438a86 0x59c3ed49559022 0x267e68787de8fb7) (w 0xc7456249a1885a 0x4ec121801b04fe 0x69409e83e7019a 0x132c26887128037)) (q (w 0x12dc2308c98819b 0x2ca4048413b896a 0x90e0d78816827b 0x19aa18ec2b9016d) (w 0x34cc53c48178922 0x6e00d83e29347 0x1e9a4dec5411615 0x3c9a3d3c12f0262))) (q (q (w 0x1ed431249db8122 0x21dc7ab85288f6b 0x27ee52782a493c3 0x281e47480bf178d) (w 0x1ab251ac17112c1 0x13c35d4a3b971a 0x293e1828b7e9483 0x3a92534c2c50541)) (q (w 0x1ff608985290ffa 0x14a429584fb09dd 0x264c1348c7289df 0x29b6535895289f7) (w 0xd841de8f330345 0x1fec378811b06b6 0x2443568a99016e 0x47c5364a6f87aa)))))))) (q (q (q (q (q (q (q (w 0xecc1dd86c294db 0x389a53ac19f1e16 0x29d45ab8b811dee 0x24435686d11586) (w 0x25404c8a7587aa 0xf9c53783bd06c2 0x244796874707ca 0xe9c1f14a8f87aa)) (q (w 0x24411d82410682 0x4345ba4abd87aa 0x2b3e0e88dba958b 0x2c42580c08d1441) (w 0x11a60a9815708d2 0x1c42581c09b095d 0x75c0644b0b811a 0x2c5616c880c9623))) (q (q (w 0xc3a58dcbd91229 0x1b4493430f8b76 0x2c8652180390d6a 0x25ac4a38ff91085) (w 0x2a2e545896a96d7 0x381a0bac42d02e9 0x342c479449d893a 0x31642b5813496fb)) (q (w 0x2e26037895e826b 0x2e3633084e312c6 0x1a545c8c50b09ed 0x36c4b44b939962) (w 0x2f2e2e28d0c9743 0x120c25985311351 0x440028135082e 0x2a741c8841a9353)))) (q (q (q (w 0x38e435880388837 0xe1c1c08afb1cbe 0x2f560888a0c97a3 0x2c2a5efcb0512d9) (w 0x2c2e40f899d0ffe 0x3ca25efc03917bd 0x2f8e081835105f6 0x1ac44b28f7f1929)) (q (w 0x255a5f3ce150072 0xbcc5f38be99c82 0x38ac03681a90572 0x2c7a5f5ce150c9e) (w 0x11745e04b1f80da 0x2fe617083f89783 0x12da603c509124d 0x14c46a24c0b9a8a))) (q (q (w 0xc9c6f98fee983f 0xd541a88e490442 0x30ae084838b0cee 0x30f6084838b1be5) (w 0x38cc574c2e115d1 0x8847228eaf0662 0xcc661e81090716 0xcc45748fdf07e5)) (q (w 0x3c52198c1090716 0x3912574cd750442 0xe2c1f98fdf0d42 0x3a840f54c3d8212) (w 0x311e15b84b70066 0x184c2f58d0d1cf9 0x3654630814508ce 0x3f7c6fb80e318ea))))) (q (q (q (q (w 0x1714084838b1bae 0xab43388d70989f 0xe2c54e8c4f1c8a 0xcc461e82db0212) (w 0x101c25c43319856 0x179425b4405880a 0x4241c58693080f 0x267c68387109857)) (q (w 0x150425b8a6b084a 0x30f60d481031c2a 0x30f44e7c407139d 0x3a1c14582e718ea) (w 0x2a7415c85550492 0xc410581090716 0x30c58545558696 0xfcc148820b0072))) (q (q (w 0x3a1c4e78145179a 0x15541fc8103153a 0xc411381090716 0x385401c896f1c2a) (w 0x273e3508db28523 0xe2c2aa83f30522 0x15cc61542918212 0x5845ab45558212)) (q (w 0x6a40ea857390ce 0x31d420387909617 0x155401c8b0b0212 0x385414881ff046a) (w 0x1b6a148c0310206 0xd2e1a5838b139e 0x6a44b7899d0e21 0x40c1c582271802)))) (q (q (q (w 0xe41a580850416 0x2ec63a434b9c2a 0x6a42b940bb9896 0x2a62203c1030072) (w 0x49442188670356 0xe41e38ab103f6 0x21401881031c2a 0xa441a580bb0142)) (q (w 0xa2c74341ab8212 0x101a2aacdcf07f2 0x2ec0d5855503aa 0x2a7401882910696) (w 0x6ae70a81090716 0x284148cb2119ed 0xa421a5c0e30056 0xe2c6fb429181c6))) (q (q (w 0x374c5358612880f 0x4d434981d7082e 0x1cc46ca832718ea 0xa44008840703fe) (w 0xd2c071838b153a 0x3f7c63a41359bae 0x40c01c8b0b0716 0x3eec6fb42918212)) (q (w 0xa44084838b1896 0xe2c7ef8e150356 0x3fba0d5c1ab0212 0x2a341db428b8516) (w 0x9a4150870d0e66 0xa4601c886712da 0xfe46e783230515 0xa2e1c5867718ea)))))) (q (q (q (q (q (w 0xc9e12482e71fdd 0xc9c1f983b917bd 0xd4417d83550cee 0x3854084838b0356) (w 0x312c15c8290864f 0xa2c0ea83270646 0xd4417d83550416 0x3854084838b0356)) (q (w 0x267404689fa8523 0x82c4b78291103e 0x4241c581ab06aa 0xe449a8e150072) (w 0x31d20d5c3311c2a 0xe2c54e864f0aaa 0x144c06c80fc8523 0x19c41e48c79066a))) (q (q (w 0xbb41738e8681b3 0xc9e05089a881fb 0xf347438227139d 0x75c06c80fd07e6) (w 0xd440188bfd0522 0x3661c58a9d1bae 0x12dc2f2813506a9 0x2a6c1c58935154a)) (q (w 0x111476f40fd8356 0x24fc55284b70bca 0x184c70a80fd0d6a 0x31e405d846705c2) (w 0xc8c1858c611c56 0x36414581d70716 0x312a05dc1ab1536 0x203207ec3cd05ce)))) (q (q (q (w 0x3f41c58a9d0176 0x2ee0d58a9b01b2 0x36cc332806f132d 0x40c1aa8a6b1422) (w 0x134c0d18cb3010a 0x1ce439a8a5b1552 0x21c46b383b31322 0xbec19b893f109a)) (q (w 0xa2c0ea81d70352 0xbb41f983b901b2 0x6ac54d838b0176 0x25c4545865e80df) (w 0xd545358db30cca 0x32cc04289470206 0x296c55481a3166a 0x5841d987390e6a))) (q (q (w 0x1ad449a88671086 0xbb41f983b900de 0x6a40eb81d50176 0xe2c06c82fb0516) (w 0xfca037c1ab1536 0xe1c1248227139e 0x2a6c1c381ff1bee 0x2a6c0d540bb8356)) (q (w 0x312c7378e1481b3 0x4d61c583cd1be6 0x311c68682ab1a09 0x119c0a281810c26) (w 0x38ac63c8e491c8a 0x3734327867118c2 0x4d20a2c5c50716 0x5147cc813d0352))))) (q (q (q (q (w 0x249c1c5899112c2 0x1bc0d5893f104e 0x2fa209ac0d90176 0x3a1c1e68c4b0572) (w 0x2a746fb8657045e 0x30040d48dcd1c2a 0x36405d806f0716 0x4d60d581350d6a)) (q (w 0x119c07785c51a91 0x318463c8e491c8a 0xe2c6f98eaf0ce2 0x2a140a28df68357) (w 0x409a0a2c38b0456 0x37cc0d5814515ce 0x2a7405d806f026a 0x27ca037c0d90716))) (q (q (w 0x2f4205dc2350b1e 0x1b41e783f31cce 0xba45f38afa81b3 0x2bf45f580d90572) (w 0x1b40ea81a9079e 0x207c358882a81b3 0x225c5e883f4826b 0x36603683cf01b2)) (q (w 0x3f9c44b864f16a5 0x1b47bf414580da 0x89e0b08b008357 0xfcc15c82f31056) (w 0x1ac40a281a91f6a 0x52a124c06d0212 0x924145c1ff1cf6 0x385435888750356)))) (q (q (q (w 0x1b45e8810901b2 0x926145806e8357 0xae41798227103d 0x219c1248afb1c56) (w 0x36470a8bd10356 0x42407d81450352 0x1bc7ea806f00da 0x6ae5f18b5681b3)) (q (w 0x38fc1c0838707d5 0x37cc716422785c6 0x89e17182271c7e 0x89c0ff81fd15d1) (w 0x1bc2c680d8844f 0x240c36c88f480df 0x36647f88fd11e6 0x23fc47e830f1205))) (q (q (w 0x183c6e042498122 0xc3e2a485b68523 0xc8e2528c5902b1 0x2ea198c5d51b89) (w 0x8be1178335844a 0xd2e176839907e1 0x2ca1c0cbf10121 0x2c7c04840b380da)) (q (w 0xd2e0eb834a870f 0x38121f5c3830a95 0x4452544078d6e 0x144e1c58bd089a7) (w 0x33ca0a2c1450121 0x1ac404e454b8b5e 0x15562528158813b 0x2c4a165c6b30595))))))) (q (q (q (q (q (q (w 0x16bc5c745738d9e 0x114655884508b1b 0x2f3a2c7c5af1bdd 0x2446f446db8832) (w 0x20361048d008e23 0x14e2383c1e30e0d 0x172c40d40eb81d6 0x60e0e881829037)) (q (w 0x10a4d4c1b71925 0x16bc60240438832 0x1e060e88780939f 0x315a1b3c63106cd) (w 0x100406b46b78d6e 0x27ce0e88ba881af 0x114a4f0c51b13c1 0x1ae43c544538802))) (q (q (w 0x13060f184c08d73 0xc9a13ec27d0c59 0x1acc4434327801a 0xf5404883e48c5b) (w 0x1ace0198c1e87cb 0x2ada04ec6770139 0x105436d46af8d5e 0x38e07180ea882b)) (q (w 0x118a075c38515cd 0xe4c0044463825a 0x26c70a46db8732 0x14ae212852a8f17) (w 0x8c61188d3314d5 0xa9a443c08514d5 0x2bea4fdc6230f86 0x399a145cfc70516)))) (q (q (q (w 0x2fac145851307de 0x4243588a9b028a 0x89e17182268517 0x2a6c35889690516) (w 0x33ac54d428b8212 0xa2e145897287df 0x6a42d881711791 0x89c70a45138136)) (q (w 0x1ac44b28f490a26 0x52c0a285d30516 0x1bc0848a711536 0x5166f986568213) (w 0x4241c5820303fa 0xe2c72842278bb2 0x2bea145c1ff0212 0x33ec037451381d6))) (q (q (w 0x39ec70045b18d6a 0x7fc2d881d716d6 0xe2c03781a90a26 0x176428d86b50212) (w 0x193c14590269423 0x19dc68b8a1107f2 0x89e11381090716 0x3a1415282211c29)) (q (w 0x3a141a742218416 0xe2c33b8d171fde 0x40744b54a118212 0x1aaa525c6b51422) (w 0x75c76c85710f0a 0x141a2b8c1090716 0x3924722878581de 0x3ac30485711b9a))))) (q (q (q (q (w 0x19c46308c790792 0x1bc2528a4b03fe 0x15c628d81090716 0x292e327828b1421) (w 0x4241c5857107f2 0x3f42d84227844e 0x3492113c109044e 0x1242f085df0862)) (q (w 0x191413c82ff060e 0x82c110897103d2 0xd441a7896b0062 0xbec11c901d1d3a) (w 0xf341d983b515f6 0x1bc6258e2b0772 0x4241c586771a2e 0x144a018c6b5122a))) (q (q (w 0x762024c1090516 0x285452e88c105c2 0x4074508896d0ce2 0xae4084838b0092) (w 0x385450a896c8093 0xc415c80491be6 0x1bb439987f3148a 0x36640b086e90dd6)) (q (w 0x1ad4084838b128e 0xc60be82270352 0x1261fc813d1495 0xc6084838b0062) (w 0xe2c0378df30f15 0x39cc508413d8212 0x89e1708e2b0443 0x26c04788c1103e)))) (q (q (q (w 0xc435a813d00de 0x4f6047806e8063 0x3f404d82271c29 0x424037813d104e) (w 0xe2c6f98220827b 0x2d3c4b042218212 0x19dc037896f1e92 0xc6018813d0212)) (q (w 0x126084838b0091 0x1ad44338bfd1aa9 0x4241c5806f094a 0x7546a7413d8062) (w 0x1bc024813d10e2 0x1e1407540318062 0x1bc25281ff18f2 0x126084838b06aa))) (q (q (w 0xa2c07581451421 0x284209ec1090716 0x1266f9822b0092 0x1f7c52d809b1b31) (w 0xc470a803910ce 0x312c1fc81a9079e 0x88403781090716 0xe2c02441459c56)) (q (w 0x51409e828b0212 0x26c684891a8093 0xae432781a912ae 0x385401c806f028a) (w 0x355209ec0310092 0x25bc09e8a1101fa 0xa2c0248e150072 0xc4084806f094a)))))) (q (q (q (q (q (w 0x1b40844031828a 0x2a2c3e540318062 0x29fa01cc96b12e2 0x1262058ac7171a) (w 0x7e2037cacd1269 0x210a07ec131025e 0x236a084cfd11c1a 0x2e0209ec841021a)) (q (w 0x210c4b9836b021a 0x1640cb414591ba 0x294a0bbc17b02ee 0x954670422183a6) (w 0x5c44984227999e 0x237456288428517 0x130c0bf438b92ae 0x31646364431946a))) (q (q (w 0x15c602f817a8a27 0x13322d8c0630911 0x2412322c1a90326 0xd944cc464f97f6) (w 0x1e3a3c2c8e71202 0x30c6cf478b8b16 0x1f2e0938db88f1f 0x207a460c9c115fd)) (q (w 0x65243ec87d1af6 0x64202bc0570ae2 0x221440d417782ee 0x246e16f8b14910b) (w 0x2072498c42d0a49 0xdcc1f349478586 0x1d643ad81f51762 0x335446c47898f12)))) (q (q (q (w 0x1ee2525c7ff1423 0x29623dccc170e9e 0x16e42e1866305f6 0x294e08f88e28b87) (w 0x29c617083951c51 0x592287c50f1919 0x212206ac0d50062 0x24c429388e30226)) (q (w 0x14413c870694ff 0x34da546c3b30762 0x2ade15d8261077a 0x24ca42bc8570d55) (w 0x256446d88f5151e 0x2652573c891121e 0x2b7e47f88e515be 0x2bf604880b711e9))) (q (q (w 0x12ba316c3650c59 0x552580c8030eda 0x822585c15b0656 0xefc47842099c26) (w 0x9a46414b1390c2 0x3a943d88af4962b 0x1bac36586e90e66 0x104624584108f63)) (q (w 0x2c7e420836311e9 0x187a590c17111b5 0x23fc23a880315de 0x262a59ac09111ea) (w 0x265c4b089910db2 0x29bc1e2495192a2 0xadc15c873f010a 0x82c11e82af0dee))))) (q (q (q (q (w 0xc6412f82651c2a 0xedc5d38ea5068e 0x1bac39986cb176a 0x21a442e89e70dd2) (w 0x21bc131886510a6 0x17725a7c873060a 0xc442d4b6b9bba 0x2e361b5837710b2)) (q (w 0x20b25c7c3911dad 0x46472e4b8d971a 0x123424a861e8233 0x91c11e85de892b) (w 0x2ed679584229753 0x20da5e4ca471c95 0x71e4168843038e 0x26be5e481cb135d))) (q (q (w 0x26bc47b81c110cd 0x36a447241c1838e 0x26be3b784ae838f 0x11d40488d871601) (w 0x320a580c8f511fe 0x11aa5e4cf291812 0x19f43d1446b84b6 0x27ac4404bcf89c6)) (q (w 0xcc62849eb8062 0x22044f580350067 0xc449640358062 0x138c0b8858293d7) (w 0x38525efc46f17a3 0x376c54c4be388da 0xc404881030252 0xa64117808d18a2)))) (q (q (q (w 0x22045f180311026 0x33f201ac0350062 0x24a4414822f811a 0x8be161822e97c7) (w 0x25225f3c031142d 0x17244ac89811cee 0x12479349498b9e 0x2fa604688268093)) (q (w 0x11b255dc02b1575 0x8bc356446d800a 0x2e8e2e28ba2845f 0x31425f5c0071c39) (w 0x1c5d1838f0176 0xd5205dcabb08da 0x2e8c55d80bb066a 0x4c42bf40bb88da))) (q (q (w 0x282c6198cee866b 0x2e8401d80a5088e 0x3df2505c1a90062 0x10fc2b74ba38706) (w 0x1c64638803701f2 0x2e8c7b38009044a 0xec50584cd1742 0xc40d48be7014a)) (q (w 0x64a01bc1290176 0x89603f8297093e 0x13b201bc03713d5 0x1e4c2c1858109fa) (w 0x1ad464587df16aa 0x2443588f48852f 0x127e01884cc887f 0x120c0398ea100d5))))))))) (q (q (q (q (q (q (q (q (w 0x185a035c0a113d2 0x2faa039c5e904b2 0x4345a744ed8252 0x3a0469c456f905a) (w 0x4344db49e99d0a 0xf1c1e5801293d7 0x361400380329417 0x228a019c5c50a0e)) (q (w 0x141e0f181e71cca 0xaca5a7cd811aad 0x134c02b819500b6 0x22c77b4057801a) (w 0x3cca269c1a50342 0x94c1fc4be7997e 0x2fee1c0897097e3 0xd12600c3b917c1))) (q (q (w 0xfe41dc83591792 0x2f26356872907ee 0x21ca602c0bf0e81 0xf2c5aa87db8fb6) (w 0xfe41dc8257162a 0x1f7c3c988ab07ee 0x187414b899684af 0xc447482b905e6)) (q (w 0x24a445580030eee 0x29b40eb898d04ae 0x24c08f8115109e 0x322c38a8085003a) (w 0x1ab45ea8b57158a 0x250401888e9017e 0x25c45fd88cd02e2 0x3544414425792c6)))) (q (q (q (w 0x2fec4b188cd04ae 0x30144b1425792e2 0x233412b87df14b6 0x2bbc52b425797f6) (w 0x221214bc8031532 0x9fc281845d0976 0x2dc4e689dd063e 0x24a4455865d1512)) (q (w 0x240c1bb81cb0122 0x1942442c84f0ab6 0x2b1252bccc51bc6 0x240c0e582570122) (w 0x29b6427896304ae 0x180c45e8c6118f5 0x20043f88b4d1336 0x17143568b650e9a))) (q (q (w 0x95c48181cb0122 0x33146f58a5697f7 0xd5419387a094af 0x8d452b83850302) (w 0x266c66280bb04e2 0x3cb43f88747169a 0x2444c18bfb1002 0x129412b89030396)) (q (w 0x133c189875a846b 0xdcc1b685870b12 0x265c1f48673136a 0x260449488ab046a) (w 0x240c0e58091119a 0x1e2211ac96304ae 0xdb43a384c9077a 0x22ac1f486731e5a))))) (q (q (q (q (w 0x24446689811252 0x154c12b89030396 0x265a193c55b0ab2 0x156c4cd832704e2) (w 0x129411a85411be2 0x29b44748257109e 0x31ec15c8e66846b 0xd641c2838f07ce)) (q (w 0x3cb43a389030396 0x195a138c2570122 0x266c1388c7b1426 0x250412b863b110a) (w 0x213c53688e9046a 0x180414d8e3484e3 0x144c3dd86d712a6 0x19541b386fb0c4e))) (q (q (w 0x16142c384bf131a 0x17144c989b516ca 0x24a430789ef0a82 0x1fcc49589831302) (w 0x18ec04884bb1002 0x233415f82b91336 0x264a193c2571206 0x9c4188866b13e2)) (q (w 0x2bbc45583b9064e 0x12ec31d88851006 0x8d44a080910396 0x213c4b18a6d11d2) (w 0x233415f82bb0572 0x309a138c2571206 0x1b246c889b50b0e 0x9c41f1836d1982)))) (q (q (q (w 0x24a445582bb057e 0x12ec79687471302 0x240c42781cb119a 0x24411a894112c6) (w 0xef4481427184ae 0x161c5b3432784ae 0xd9e25d8d91136a 0x233415d83270ff5)) (q (w 0xc9e12b80911206 0x1b241b6827107cd 0xd9c79687471156 0x24419389291302) (w 0x72c11a894112c6 0x9c612b8903109e 0xfa615f8373016d 0x25041f48271191d))) (q (q (w 0x72c04888cd046a 0x8d612b8903109e 0x26044558be30d59 0x20a416181cb0122) (w 0x213c46682571206 0x1c6a11ac971046a 0x13ec5d3823d067a 0x2dd446689811326)) (q (w 0x9c612b8091017e 0x161c06986bb1ebd 0x12d42378bab0b06 0x1f7c3c98b7502e2) (w 0x24c04289710992 0x33f404d8941012e 0x2fc16289290d5a 0x240c04889811156)))))) (q (q (q (q (q (w 0x160a161c8cd04ae 0x258a27dcb5701a6 0x5ac27d42c38586 0x258c27dc7df0f26) (w 0xd9404e88e88a27 0x254c2af8445088e 0x25c409c82571206 0x5644cd4139846a)) (q (w 0x135c2078139061e 0x25c42a0845b0b5a 0x1f7c3d28997017e 0x4e625282570122) (w 0x2dec609832704e1 0x1fec18c8f270e66 0x2fc04887df016e 0x188a138c2571206))) (q (q (w 0xa7c68985c10506 0x11144c685e10bba 0x103422e827112a6 0x4e42db849309ae) (w 0x1eac3b887870eee 0x25c477f86bb0006 0x1fcc3ef87a50162 0x12944018aef1002)) (q (w 0x12dc21284b508de 0x2dc3fd83190586 0x24a467e80970126 0x260445580bf0d5a) (w 0x233412b89030122 0x95c04880bf0a26 0x121a09cc4b508de 0x74431880c500e2)))) (q (q (q (w 0x25c42c588730ca2 0x258c5d58235096a 0x12d423781390572 0x95c04887df0f26) (w 0x25c209cc2c3132e 0x2143ef8a5b141e 0x95c04889030272 0x3e4652413992c6)) (q (w 0x31ec38c838d04ba 0xb40648ba300f6 0xb611a81d10076 0x31a12ec1d1161d) (w 0x3cc0a787a1005a 0x108a016c23503a2 0x3304020875909f2 0x226c1ac836f02a6))) (q (q (w 0x1c401681910772 0x254c4cd8a0704ba 0x260c4f989c10ad6 0xae42d581031256) (w 0x22ac356892919fa 0x26c0d1815f1302 0x8d40e88a5b119a 0x4e44a084bf0976)) (q (w 0x1e944b885b70b0a 0x240c05f80910fbe 0xd643de402d84ae 0x31ea138c1570322) (w 0x108c017807b0086 0xec6ae80c70192 0xbe0e8892b1306 0x108c63d86350945))))) (q (q (q (q (w 0x3240318041007e 0xbc3d08071018a 0x9c407980f901ee 0x260c2db8585005a) (w 0xb0c4cb89711256 0xae42d581030f4a 0x22ac356892919fa 0x26c0d1815f1302)) (q (w 0x2fc46681391282 0x2443ef8a5b1206 0xb611a81d104ae 0x31ec112818b00f1) (w 0x18c020803f0846 0x1c406280c900c2 0x3e407b802f0f42 0x744495898301e6))) (q (q (w 0x2b3c60c8270805f 0x7440168541005e 0x265c11a892b1306 0xae42d581030586) (w 0x22ac356892919fa 0x26c0d1815f1302 0x2fc46681391282 0x2443ef8a5b1206)) (q (w 0x58c4b1402d84ae 0x68c016802f90e6 0x296c09c89410136 0x2fc04888cd0fbe) (w 0x22ac117402d84ae 0x24446689811252 0x20a412b8903017e 0xf5c5f9402d805a)))) (q (q (q (w 0x213a021c9811156 0xd941bb88e90252 0x4e65ba896280f3 0xeec36182450a01) (w 0x2f1432e87f104fe 0x2444c088ab1002 0x33320b1c7e31206 0x2140d1418b9d42)) (q (w 0xb8c5698d6c844b 0x8d611284b4845f 0x1ecc11b85d90b7d 0x189c3198e2f0c42) (w 0x93a12bc993005a 0xe441a8424f83fa 0x139408b84ac84e3 0xb411789028587))) (q (q (w 0xc3e1908a58845f 0x286a193cda31b21 0x148454c438d874e 0x1784212854b12a6) (w 0x20043f980bf0416 0xdea206c5410702 0x2ed44cb440f83a6 0x1aac414866f09aa)) (q (w 0x654146829500f6 0xc3407380dd1526 0xa5649589830406 0x1aac325805703d1) (w 0x318407583250616 0xd4414a8c7b0ce2 0x28cc4958cff17d6 0x2fc09c4057805a))))))) (q (q (q (q (q (q (w 0xd641dc80570206 0x2a044da8585016e 0x15e05f83810ff6 0x28bc6818e231999) (w 0x12dc21287f712a6 0x29bc54780851282 0x15c4748c35109e 0xb44c089291156)) (q (w 0x2fc1c080b706b2 0x164c27e852680af 0x40c0968b7512a6 0x1e64276809d19fe) (w 0xdd4474884f03ea 0x15c4cd8bc506ee 0x26d424983bf077a 0x1dfc01689811156))) (q (q (w 0xd643fd83191002 0x15e05f8381016e 0x2a242a4812d12a5 0x4e214ac5ad017e) (w 0x4e605f83810206 0x21425584871bb1 0x374212840d1526 0x14142f0800d01ce)) (q (w 0xd442f68c7b0416 0x1a6434a8a331bee 0xe0440087f31fba 0xb467f898d0a82) (w 0x2a24276809c81bb 0x4e467f80dd1336 0x16b405b8359005a 0xe043fd8a8100ae)))) (q (q (q (w 0x2eac4b140dd817e 0x2144a084b508de 0x3744748a6f151e 0x299c4c089291156) (w 0x16b405f83811e4e 0x8a404e405780ae 0x206a06ec60506aa 0x352c34386b908ba)) (q (w 0x2742ec822b1592 0x265a09cc3d517d6 0x1ae42f6830d8ca6 0xeec09c82950d0e) (w 0xb445583e304fe 0x1d1c40087f1017e 0x15c15c83811e5a 0x37403c809c8273))) (q (q (w 0xb409c83590c0a 0x1e64cd80570572 0x95a021c6470085 0x390c127820b071a) (w 0x10c4cb86510ca6 0xb40b183bb0dfa 0x2bbc40086cb0fe2 0xf8c15c83d51006)) (q (w 0x1d1c05f88e906ca 0x15c1c080791e5a 0x129c39640439336 0x275203cc46f084a) (w 0x9fc22d8551063e 0x1fc41f189dd0d06 0x37679687471002 0x13544a08cd91051))))) (q (q (q (q (w 0xb472189970986 0x250472688288273 0x58e01684c309aa 0x250462c842d12a5) (w 0x18c457488b11fba 0x58c4cb86510c66 0x8ac4c685e1084a 0x24ac4c181390416)) (q (w 0xe0440087f3005a 0x17841058e428273 0x1f1412f862300f2 0x2d243138993131a) (w 0x1fcc01682910ca2 0xe044018aef1002 0x264a03cc2b90272 0x12d412f846f0c46))) (q (q (w 0x250441480a70566 0x265c26184d50c86 0x200c577802d00f2 0xc3203cc2b90702) (w 0x10c03c85ed0c8e 0x39c2021c0570572 0x7f41268fe3093a 0x2dcc3ed896280af)) (q (w 0x12d402b846f18f6 0x20a40538a71056a 0x265c26184d51282 0x3c9c533802d00da) (w 0x10c481822f0702 0x213c2ad89dc80af 0xf241f9890d06b2 0xe04016863318f6)))) (q (q (q (w 0x17b432880571336 0x10c481822f0ca6 0x1e64a084c3132e 0x30bc09cca25109d) (w 0x1e46fd8259010a 0x3b4c26189970ca6 0x1f7c52d802d1282 0xc4474822f0702)) (q (w 0x1fda03cc0431206 0x263422289530a92 0x1fb43298997150e 0xad425b820b084a) (w 0x20043f9802d014e 0xc4474822f0702 0x15c4cd80431206 0x388c25b405780f2))) (q (q (w 0x126c4e04163856a 0x388c66f84b103de 0x270c0e9802e83df 0x260c0f782af0512) (w 0x2fc11286511256 0x194c0b180ab0152 0x254c09c802d0062 0x194c0b18085140e)) (q (w 0x15c41484d5132e 0x8bc01888e900f2 0x1f7c52d80431206 0x2e02016c381005a) (w 0x2445ab865d0752 0xb44b8402f87aa 0x10e3188572805b 0x19ec32e4057882e)))))) (q (q (q (q (q (w 0x69203cc3d50122 0x194403940ab8366 0x22d430285c50456 0x35fc25740bf8062) (w 0x37e421288ff11e2 0x2aa09cc031116a 0x343440988f3021e 0x1bc43b68139014e)) (q (w 0xe4441b86ad1006 0x2141158091017e 0xc445a86050b8a 0x22d411582ab1c5e) (w 0xc46a640ab8062 0x267c2a08d94817f 0x28b405f8d0d11e6 0x176404883370cee))) (q (q (w 0x8ac2e28df9084a 0x2fe0818031116a 0x1bc441b81b31af5 0x23c46c286ad025a) (w 0x185c1728813096a 0x1a46288103017e 0x33341428005001a 0x24422680ab056a)) (q (w 0x22d42e2822b11f6 0x49458c40698062 0x2ae018827503f2 0x2fe54c80a71a21) (w 0x36145af812d0ffd 0x29e404880a911e2 0xb9440981031346 0xabc2e282270c2e)))) (q (q (q (w 0xc445a822b00d2 0x20dc2a785a88273 0x7ec097812511e6 0xb644098d770272) (w 0x23bc482861705ca 0x8ac1578df9084a 0x2142e289a3044e 0xc445a806914f2)) (q (w 0x361405f88368273 0xc4048812f024a 0x2fe08180850456 0x2204054809f1af1) (w 0x4e433b8a2d017e 0x17144d185d9066e 0xc445a806914f2 0x23cc0878378817f))) (q (q (w 0x20dc26388f11a1a 0x240403988130722 0xc846bb891b05ae 0x21405f8cff14b2) (w 0x1a453c82af044e 0x8ac47d80910b8a 0x69a034c031116a 0x138433140bf82e2)) (q (w 0x1f3c35d87550602 0x1904317866b0f9a 0x13c0108281048a 0x38841538c7308b2) (w 0x200c4eb86ad0e2a 0x1ed42488f27158e 0x93c329412f8b76 0x58e2d985808273))))) (q (q (q (q (w 0x6962c385890e25 0x210a0d9c2c50c39 0x1b442641ef837a 0x89635886b510a2) (w 0x1b0a113cfd11085 0x3c2c79483410632 0xb0413c82671586 0x21243f08a5113a2)) (q (w 0xdfc081811b16a2 0x1ca44228839105e 0x160423789cb0d5a 0x2b6c3ef84d90f26) (w 0x20dc1128031106a 0x21040b8884303de 0x8be42184c3107a 0x3ca464182390da5))) (q (q (w 0x20ec1dc811b1d52 0x223c1798c211792 0x211441c822f109a 0xc441a8843044a) (w 0x21040b881ef106e 0x3622117c1a9044e 0xee47548c8304be 0x2dcc1fc8baf1076)) (q (w 0x894113884102e2 0x20dc17081a91086 0x8ba0f7c83303de 0x7be42181ef0b66) (w 0x89e408808f11ad 0x8be47386b511b9 0x255a112c2251085 0x16da126c9610d6a)))) (q (q (q (w 0x398212bc4d51ad2 0x3422089c8430226 0x3ec0368fb90d6a 0x1b441340fb9c2a) (w 0x207c35886b51056 0xa4670a80fb1ba2 0xa564b686b5087d 0x3ee14c80fb0121)) (q (w 0x242155c46717ed 0x26ac7d64225844a 0xc36593830193da 0xc861318a3f0dc9) (w 0x52a1a8cde70a71 0x236419043798ba6 0x3f1c1d188968643 0x1b4018820303fa))) (q (q (w 0x2cfc5f682908703 0x292c66a8225021a 0x2d4a148c091079e 0xf3c1c082911672) (w 0x52c01683050642 0x244036803114ee 0xa6409a808d0523 0x4d6048806d01f6)) (q (w 0x434190c7b10341 0x75c0ea822504c6 0xf24610802d0352 0x4d4179803114ee) (w 0x2d0a1c6c09100da 0x6a408689fd010a 0x271c1fc8bfd044a 0x96c54882150122)))))))) (q (q (q (q (q (w 0xe345a9860704b2 0xbcc5b086510c66 0x1b453b80fb026a 0x4d61c380910062) (w 0x2441e683c916a5 0xa9c3e1862084b3 0x2a4401682150b76 0xc453b829501f6)) (q (w 0x12ba12dc09100da 0x1f24105876f1b16 0x2e0c23a862313f6 0xa5409a80fb0b8a) (w 0x96e12d809100da 0xa6404882f30521 0x194409a809b01f6 0x4d404d825b0c4e))) (q (q (w 0x21c435a8866826b 0xa461ac8eb884b7 0xe1e7cc86b515f5 0xa8c4d282c717a5) (w 0x3ec0488031054e 0x1ad45f442c7826a 0xe1a1c6c08d103e 0xe8e04882e705da)) (q (w 0x36bc1fb83cd070d 0x1994186440d8122 0x18f439081c506b2 0x2be4312862107fe) (w 0x16ec180870d0b96 0x262a0e2c67713da 0x17a2180c96b0d6a 0x4343bc430d9e32)))) (q (q (q (w 0x6a45a5838d044a 0x19c434583a307ea 0xae409a80fb0122 0x4d40b8824c887f) (w 0xe8c1ca8bfc888f 0x10fc60c86ab042e 0x10fe09a82990122 0xe541d1c3a30719)) (q (w 0x17fc11244598122 0x150443b816514ba 0xb412684590d2a 0x182c304843f04b6) (w 0xa6456a85c5061a 0x10fe09a80910062 0x109421f86710745 0xa8410585eb150a))) (q (q (w 0x291452d8b7b0546 0x111c1db87370e72 0x3ec18281c50602 0x4d42e2802d0572) (w 0x5c43d889ea8747 0x93421fc091021a 0xe7411281a9005a 0xfdc1f981350122)) (q (w 0xe8e14a80910746 0x2440188135045d 0x1a4a1d1c3a3088f 0x1ad448a44598d42) (w 0x224692445b924e 0xaf41ae801d020e 0x34741a382a70cbe 0x1a4c10586650542))))) (q (q (q (q (w 0xc1407d860b0bd2 0x226048839b0472 0x188415e835d102d 0x16ec0e287210c4a) (w 0x249441380890602 0x4d407d88a712fa 0x41e11c82950cee 0x207c0e280890601)) (q (w 0xa6408386b5133a 0x22614a813501f6 0x41e09a838d058d 0x179c0b2842513c1) (w 0x2e6c30585410ad2 0x2aa40448225020e 0x29145778b7b0d96 0xec439b87390e6a))) (q (q (w 0xb42e28387060a 0xee409a80fb0062 0x2441d183c9079a 0x384c1124089888e) (w 0xec439c8a5b18ce 0xe1c12d802d060a 0xf341dc813501f6 0x2441d183cf0792)) (q (w 0x4d454d8089088e 0xf0417f83b28113 0x41e1ca838681f7 0x41a05fc09b017d) (w 0x3852083c0910736 0x4d6048808907de 0x29dc016843f1705 0xb8c1fb81a90062)))) (q (q (q (w 0x18cc5a9890d044a 0x22470a8091026a 0xb8c5328aab1536 0x2440448e151536) (w 0x5944f28d9e826b 0x1dfc31c849b1bc2 0x27ac60c86eb0d56 0x116c11281d9021a)) (q (w 0xfd410382e11496 0x1a4c23386130a82 0xe1c78181070ce2 0x22470a82d51d12) (w 0x4d4036822f005a 0x22820e2c0910062 0x59412d811f1e02 0x15040e285691696))) (q (q (w 0x8bc0838a4b1e06 0xb54170802d070e 0x22470a8e890062 0x716048813500da) (w 0xc4036843f045d 0xe74112802d0122 0xfdc0d4813507e6 0x1b41268091038a)) (w 0x9ac091026a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,74962256289190918019350625),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,239478555724340992991440336951216474191485872852090890),(22,114),(23,292764765795909654),(24,1581239),(25,1040449175492681894),(26,932345737978658880),(27,113811735502881),(28,1035898290019500070),(33,1117025214175748296),(36,8486078798438089809970),(43,136355616964813),(52,127005874454574),(53,113813211979915),(54,16712081601),(55,1288142749568458784),(57,9150666051479267647654),(58,58337054090517623562469515),(60,4464639044722836865056),(68,1056815),(72,1572993),(78,1035928528602734689),(85,614076899213919485887660507270),(89,136905372663886),(91,576496490189815840),(93,136903090692231),(95,1288079526509010966),(102,14315123814493300736017),(106,1753174),(107,2028471242300489109506482273075206),(108,13651626560119993008178),(109,125906967076897),(110,11693362435305816404969172211718655187139170680864),(113,118761685672083),(117,9187559539074045223080),(118,56825306493165181198278796),(119,119310837670039),(120,58337017233056073467568161),(125,1414193508469940250),(126,7932973750639742083210),(127,544757697290793403921059741836),(128,121508719665298),(131,1121528261027135617),(132,10470228001),(136,2351232),(137,103371053468114267950211127),(140,1396163716931960851),(145,62567150450249943745183770),(151,1427404240707645428194422476832271544059478050),(154,1540225),(156,132502963740841),(157,1026942225639661710),(158,100065759412247),(162,9150404799263593463858),(165,16175136961),(172,9187564034978701901902),(177,12765583798203610046490),(178,14362787926),(186,103367400792108542871592982),(187,8117414157133615890578),(188,78623671582742),(191,13825064987),(192,828762948898177171),(193,65288488220254285113467015),(197,932341341610098830),(208,157232310468630),(209,157232310468622),(210,117269494288334069109948482),(211,157231907782670),(213,6789226048229694767130),(214,108205575952294483059064879),(217,91278068827006950388981807),(223,2028471242602572963435951522136070),(224,864776900563370017),(225,54408008319310178454085665),(227,1035927977571672118),(230,11806780984070918045728),(237,58034933374622454298820744),(239,80273610948643),(244,7158165463545855164550),(245,873792345753075846),(246,1121528813870055605),(247,968357492499423256),(250,14905419600110310195234),(251,873791246241448070),(252,873793445264703622),(253,873797843311214726),(260,7195099482442398113937),(267,8855504605810728960144),(269,10846928735012546469894),(270,10847144907794660253702),(271,10847144912192706764806),(272,869290946961055897),(273,1121523315976298665),(274,10201604120),(275,927841588460568591),(278,1040455770549117063),(279,131953610203190),(280,8523413693780991590574),(281,75264524642109965081100456),(282,1288143306437689370),(283,1035927981128999046),(287,8486470661086043586694),(289,1441222253865271325),(292,1035933475196633138),(295,128104917229737),(299,871556941077111500176368533536),(300,136352126795905),(301,131951865372700),(302,544759208005242478348265988236),(305,1277979),(309,1414166019941048346),(311,10994736874783114616842),(312,1121496924475826326),(313,11678351531),(314,11544125578),(318,1639370192847233067),(322,1026919682966642856),(325,1558304301049856079),(328,106115489013793),(330,1056874),(331,62566634017987515883192342),(341,132505983983817),(344,792729752825872427),(353,856757880895007686586643202067),(357,11806461178465904492561),(360,2271877479334687806636249575604240),(378,9187514501980541804748),(380,203417369329699),(384,131956831428710),(388,11289920813158069854226),(390,8560329705972183736494),(391,8523229028602338467990),(393,123616354697178089397747746),(395,112443752355270242096283730),(398,797207507151290400),(400,58337164568263999306809366),(401,616566985757434843652125376704),(403,16617317561419301641822431885672923142),(407,13208337187768711700553),(408,130304208887976),(410,118211393020039),(412,59822521210098784730594229708680224808),(421,869298093518168209),(422,9150512907648506642489),(424,1103500670391443606),(435,8275540061166663158907882950623257),(440,1540297598853333017),(444,16175112385),(445,869290946692645017),(447,70370489188366),(448,132504104575133),(451,1080962878159519873),(452,109412029908202684592807978),(453,819738703655862304),(463,1288055334098911249),(464,2096693378458565422175678352261156432077299289423905832985),(466,1932092074401251350),(495,3506368),(496,589390329183402365469957920360253899292686),(498,1441187618913386528),(500,4722659242686699274265),(501,100617461899411),(502,75264524642109967430238414),(509,117659959230487),(514,13893132430),(515,11806425149670160719904),(517,576524531696025650),(518,9187559511585784594561),(519,869290946692620441),(520,14795212040019890470978),(521,7342742365850772844723108072390698),(522,1035949424760234190),(525,136904567341239),(527,1117025214175764678),(531,1121523315976626377),(535,132506990485703),(536,131955220553755),(538,12027664488512367419398),(539,12027736546106405347334),(540,14462706768234112671750),(541,9150620989088540393569),(542,1121523315976560841),(544,1121523315238314134),(548,1121523315305160857),(549,1040450275608289415),(550,127008761110697),(551,1049465170840576134),(552,1035945575932575944),(553,2332724718724998253256490438705158),(556,136904768463032),(559,1288142746280001558),(561,9187559539076192723097),(564,4624936620792319960538468557439124),(565,128102769434758),(566,113811735830663),(569,12618009843415447429145),(574,12175256455500821782538),(575,12175328513094859710474),(576,12175328519691929477130),(578,130305953980587),(580,13826089098),(586,199018786078797),(588,13892944043),(591,12282200097),(599,1504245711217672206),(608,277331515976455221854708318214),(614,12886179873),(617,117578587792389118355488785),(629,12470404365078758055954),(631,846853145309220564801958363154),(632,199018785882147),(633,8486475167988299972808),(634,117661972979858),(635,14228807826),(637,576510785048805395),(642,16443138194),(643,199017712181283),(644,136905372786883),(647,72846340947973834647601346),(648,172630640795674),(650,8154420235271450837128),(651,1121523314298642585),(652,1288072927291588630),(658,1540279456911474758),(659,1540279456911474710),(660,1540279456911376406),(661,1540340479806816278),(667,68916704763853643288092819),(673,123314123386405015691821122),(682,1121528812863611072),(686,1414228696466415663),(693,9187505488733100589209),(694,4722884455657577725994),(695,702645108444758044),(696,10403070095),(697,1117025214578606280),(699,1116998272919207993),(700,8892371099301170503862),(702,1558296054712647754),(703,118211392749703),(704,1558296054712582170),(705,1558295504352788506),(710,8486475169637500305608),(711,8597218685024632193230),(712,123314123386407213708361757),(717,1558298803491717149),(718,106114483224721),(719,157236672569366),(720,465523393786755840861655188370248951742470),(721,57491443542417847953778846112267059206),(722,1288079524361404433),(723,14497112150),(725,576504186167099414),(727,14497276099),(728,13826089103),(731,12987084341976316444704),(734,194620672491619),(737,111834013960417611940257874),(738,227),(762,616567892931419408538531381442),(764,8486466157489234174016),(765,74962293182703809685160130),(766,13282160193960348811304),(770,1040432681274704047),(771,132506654679185),(776,67133275189388981916361330632406958114),(777,1080992019110232232),(778,1117020816129196200),(779,9150666051479267508390),(782,11142315362309238030383),(790,72846488039983529633177632),(796,131957301805228),(802,8117432186925086769185),(807,136352327729185),(814,576496490458316832),(821,33853944681719847509622818),(822,1675405039931916340),(825,508942496047685664),(826,136355885252788),(830,12802585385937366868023),(831,9187564043226314096814),(845,75264524502480783842451601),(852,1035891143395270746),(854,3539072),(855,544997684231733304),(857,126458401448087),(859,792351447766887042228163149856),(860,36574175444400737622622240),(861,14351864145614343323654),(862,113256879095883),(863,14499438098204019736582),(864,14647012050793696149510),(865,14315123789751604543522),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,3449143),(870,14362001441),(871,1974501),(872,3547451),(874,8117436673482283974801),(875,4722852930459380867114),(876,111829881547431942942285874),(877,8412584594056007590023),(878,7600635071903371583514),(879,118477903405421912725274630),(880,118761685377159),(881,3514649),(882,157240632016910),(883,3383583),(887,963869287847886934),(888,3547423),(890,14499591230488700059682),(891,14647165183078376472610),(892,14794739135668052885538),(895,927820696665718806),(896,3186983),(899,262473513392659557448776220682),(901,3383599),(903,75264155639668449299849369),(904,74961887183172657987985472),(905,14315123807345938333762),(906,3547439),(911,3383607),(912,19940752691209069401735408180477222959),(913,69519949760650745286623279),(914,100059182391339),(916,3547447),(919,6494033124652764766344),(920,103916131229862),(921,3416379),(925,13208332681418425950255),(928,1288079526509010976),(930,80273610948709),(932,3088705),(934,3547457),(935,3187015),(936,2028448957264014187361744988487686),(937,3219805),(938,14647165200672710262850),(939,6493974572909001244807),(940,14942313105852063088706),(941,15052993570294320398402),(942,3285353),(944,2068998919981883390543564107759622),(945,3187019),(947,3318091),(949,15200626059232449781792),(950,3481935),(951,3514703),(954,3187027),(958,61479228978961233119319965065135325250),(959,3449175),(960,75264524574524632911257745),(961,4624914337871612715603280488677516),(962,9150666030035837517881),(965,316942876781625930255452864541),(966,1292583126337929242),(967,8855364993670376947848),(968,136904768463029),(969,3514715),(970,886434588447054839993682411584),(973,247616118703174372530829410332),(975,125906296438807),(977,190221686366290),(978,3514721),(979,8855405529915917942896),(980,702641815480746012),(983,1080969475833340078),(985,792729753228730503),(986,576519582752784426),(987,9187505471138766872729),(988,893896075285153764909821575240),(994,8486322025807343861928),(995,157232310493206),(997,64986551913254707258335368),(1000,508942495779250208),(1002,80273610948714),(1004,3481969),(1007,3506304),(1010,1288077325875019802),(1016,3449209),(1017,3449191),(1018,7896138818633998917771),(1019,576509136654090295),(1020,2028466291749516060052333485178886),(1021,576496490458251296),(1022,34759864332729215900639257),(1023,10201727009),(1024,3440768),(1025,3473536),(1026,113812943519879),(1027,38688983926947801589170246),(1029,58337312398983898271449121),(1030,8412526041763293757582),(1031,13761568335255637671942),(1037,277330306866150144393750085666),(1048,684627416971264024),(1053,106115020226720),(1055,828762948696719399),(1066,113262583201825),(1067,9187564045974690799804),(1071,70374918840387),(1083,12618090910408166268998),(1084,9150666051479267893455),(1086,10552186181290064814102),(1088,864771402066083904),(1089,34458149440711615975153682),(1091,127008023109647),(1093,105560230600737),(1094,2028404388097315963414624241598479),(1095,1085473624679514269),(1097,80273610948698),(1099,132504104575136),(1101,53330676514872),(1102,3210102802479558344718),(1106,9150670554529273585864),(1108,12885770273),(1110,127008023109836),(1112,13893206214),(1116,684610372191936536),(1117,70370891874318),(1118,136905372786861),(1119,18777373921608059592012769921887248418),(1120,4624921765511848427887129443590280),(1121,174242352316368503129206535781290741022738),(1122,116009685147786),(1123,927841585306451985),(1124,972895730905047175),(1125,819734304602726454),(1127,12885639201),(1132,10470162465),(1174,12886147105),(1176,12618036865563303231567),(1186,886434589258986293865833160751),(1187,648567828727078959),(1188,24832032869),(1190,104579684274942151886290970),(1192,13651671604913836523570),(1194,8707682954689777508406),(1230,783705507583754289),(1231,576509136654090262),(1232,4722830402015615115286),(1235,2629919),(1236,576514084724989977),(1238,113257281831009),(1239,1932087675817869326),(1240,864774697849143329),(1241,1035913683047817277),(1242,576514084792107040),(1243,157236269940758),(1244,10552654568846659166230),(1245,38688024556625685391785998),(1246,108208048162776981355307078),(1247,1121528264047395029),(1248,8412692696941886718105),(1250,15435874331),(1252,3088695),(1254,576527280542253112),(1255,8486497688185728516296),(1256,4722830383870988599310),(1257,1080990364070625377),(1259,3481959),(1260,4722884455657577693222),(1261,3408064),(1262,576527279736946744),(1263,544999334170386520),(1264,12618392664777339625542),(1265,7121235940555579719776),(1266,127008023109834),(1267,157240632016918),(1268,75264524642111064458494120),(1270,11142297321521979711530),(1272,13355929156955451023407),(1274,11806425149669892284448),(1275,1080949679992873053),(1276,16107815002),(1279,10551974509359336529975),(1280,1080969474155085885),(1281,13892698183),(1282,13892116495),(1284,108205613165563492789141574),(1285,8412584596254762442899),(1286,157236269940750),(1287,1288082825849348110),(1288,869294244153655329),(1290,1360145914559586318),(1291,12886081569),(1292,932354531118497878),(1293,11437526296992653131814),(1294,101553901269623918823596043),(1295,113813212414091),(1296,1771099123350495248398),(1297,810742502202245148),(1299,2629947),(1300,725165861937872960),(1301,1044962122311065775),(1303,1121523864993988761),(1304,4722659249833927426065),(1305,101167352111273),(1306,16107044891),(1307,29319845722916825407553568),(1308,1085473625417785504),(1309,576490992228941846),(1310,316941969902793790644325449754),(1312,117570803266390011985125382),(1313,80273610948704),(1314,3481903),(1315,436899747295928345),(1316,2547999),(1317,106115019964449),(1318,131954281414720),(1319,576523977913352218),(1320,4722830383871055749134),(1321,1035927976699158551),(1322,106114617548960),(1324,1040432131183337622),(1325,3514655),(1326,1121530462063755417),(1327,1116998272918749241),(1328,7932924192900087103622),(1329,14430003350),(1330,1085473625686343855),(1331,3416411),(1332,11142342363015744405542),(1333,127008023109774),(1335,247607957531424150313515614222),(1336,1121502422235472017),(1337,16174915760),(1338,136123914217833421882641177194563043934214),(1339,136351656714294),(1340,1040432130981970062),(1341,13892698187),(1342,1035891143059628115),(1343,846820506821127387566534443087),(1345,1035933474257379361),(1346,15503745190),(1347,13208413754460270542886),(1349,126451555524704),(1350,6368939089060312347606961734664232),(1351,247611886577276425851256455200),(1354,118211795427475),(1355,126454307012635),(1356,70370891841550),(1357,16644964481),(1358,16711983288),(1359,1121514516997619865),(1360,9187564032778806100141),(1361,9187577558973267247304),(1362,127007485730951),(1363,16174678121),(1364,3449203),(1366,7084382987553988771984),(1367,79172421296218),(1368,1695939),(1369,1035927975893524519),(1370,7969898772231695442056),(1371,15975709130773584273453),(1372,1414189110893363247),(1373,13892771975),(1374,792375319291987964199147216928),(1375,4685689757393953524971057843535898),(1376,16624574905800796888285198),(1378,576510783773736985),(1379,3416435),(1380,116010759012502),(1381,1360145914492403726),(1382,1288082275288080416),(1383,65289410557456870878118033),(1384,11879669898),(1387,38688024574640084572438554),(1388,1085463728604979342),(1389,576511335945879578),(1390,927820695659618382),(1391,792356585627828932756778647584),(1392,131955220938849),(1393,65590129361330985631858828),(1394,1666395090623021111),(1395,7600923349558388719648),(1397,136355885293748),(1398,172636010537010),(1399,3481963),(1400,103915594293390),(1401,8486322025257252274310),(1402,1414193508939915290),(1403,66497856833787026402869393),(1404,3416427),(1405,98967590600800),(1406,864740610236874784),(1407,65289927079803932852248712),(1408,8486466149785069420558),(1409,1504245711217672239),(1410,576519580202450991),(1411,16175136817),(1412,96718788444595699669467183),(1413,7969808679346279465096),(1414,75264044819574826139541676),(1416,7121235930108675588232),(1417,927847086824210493),(1418,576519580202426394),(1419,100616455241779),(1421,7195094960148791214113),(1422,1035933475129811008),(1423,864774697379110967),(1424,12214255643),(1425,8486326530506415587462),(1426,74960522106096258303393944),(1428,106115221528736),(1429,14832722075),(1430,932353984919879819),(1431,136905573990569),(1432,118211594494102),(1433,819750799357165583),(1434,864750508660351040),(1435,128103306305670),(1437,16617114724944771795730637837180223498),(1438,2028466290842674116885172300431366),(1440,916185041101089603360561643547),(1442,118761685942470),(1443,109412682498185),(1444,136905372786864),(1445,869298094524833945),(1447,72846377850447738093035693),(1448,1040449725517127830),(1450,262466865186225991416331452422),(1451,70370891874326),(1452,1819518574713471015),(1453,38689869442725882091987023),(1454,3209985700644520198170),(1456,132506721984657),(1457,1085497268139040913),(1458,1085494518957400233),(1460,869293696008462448),(1461,59485062437019639940397353020015870024),(1462,1035925232752582790),(1463,106115221422237),(1464,1040449725516931207),(1465,106114483200145),(1466,70374851346454),(1467,55616491349509745386070151),(1468,106115221397657),(1469,3514711),(1470,103371053648268698405306390),(1471,70372099964954),(1472,576491542320398358),(1474,118761685926023),(1475,136903627759817),(1476,13651113095330674720818),(1477,1035926881885814886),(1478,702645112874147868),(1479,1121523313090437255),(1480,16443400338),(1481,136903359135890),(1482,1085494518957547718),(1483,1558304301049856011),(1484,13208413754460270772294),(1486,123324084731801904668377138),(1487,1121523315976364201),(1488,15369502753),(1489,55315034689386229911437448),(1490,1121530463808970968),(1491,1414189112973738031),(1492,1612345298024603689),(1493,190221686366282),(1494,74961333870937287085834423),(1495,869298093920813089),(1496,123616834470152191827386402),(1497,1396163716999209010),(1499,8892199941620918059041),(1500,1040450275608510671),(1501,136905372827879),(1502,1288072926284955665),(1503,96718234826095207838384153),(1504,36271648864092855810228258),(1505,123616539322239865447612450),(1506,544971292731113504),(1507,1288077325875019790),(1509,127008023109798),(1510,977373488317800582),(1511,4464630030378501595191),(1512,1558308699096408138),(1514,70374851346446),(1515,576519579531337754),(1516,7084207325725359611937),(1517,7464543302034975121872213387386988),(1518,1540348726412509251),(1519,1558357079218675799),(1520,106115489857593),(1522,1080977172481187894),(1523,3568293472953451970429802359976174214271148038),(1525,100617059221639),(1527,16616688715104353167133541411229655046),(1528,869295894494969993),(1530,1666466560019808338),(1531,16175136989),(1532,869295894897623185),(1534,106115221397649),(1535,100059920646177),(1536,106113609998393),(1537,8892393611801749258441),(1539,136904701403248),(1541,8486479672687170011270),(1542,901329760518984575619112189995),(1543,123615579938415747535069194),(1544,3579078226248617820189),(1546,7627077366491404415415201427030088),(1547,846849518089030855946956030024),(1548,1026942224498704541),(1549,70427898814747242860322966),(1550,576524531696156754),(1552,1085473625686147217),(1553,1085473623807074449),(1554,103367400792108542938767439),(1556,869298093920854161),(1558,8412584596254762442891),(1559,1085473625417654417),(1560,1085473625417687185),(1562,436884901674221593),(1563,1630361895557636173),(1564,4722776353871411855374),(1565,127008761258150),(1567,16617195862012337906097615701350211602),(1568,1080992019110232241),(1569,127008090284233),(1570,118761684885527),(1572,1666395641519685651),(1574,132506990420113),(1576,100616455241874),(1577,136905572950073),(1578,3288653839),(1580,9187505488733838868674),(1582,1121523865061171353),(1583,856757874586225719177231654945),(1584,136904768413877),(1585,96718788228417418722279441),(1586,792713258406576143),(1587,157233853997081),(1589,62476312249936261170533370821792563266),(1591,1121523315305275561),(1593,576487143736950822),(1595,4722803382617142648864),(1598,100063142076470),(1599,1044962122311327951),(1601,70372771053594),(1603,13893156879),(1605,576514084724908058),(1608,932356186828841099),(1611,4464621008333423632416),(1614,576523978249003034),(1616,136354006221005),(1617,1288079527045947424),(1619,1288108665379086368),(1620,113812742193227),(1621,12765628834750780792858),(1622,1630361895557480459),(1623,1288108661419540502),(1624,14564352146),(1626,1040449725315375251),(1627,1842008533760172038),(1628,117269494144196338226946082),(1629,14942272563556993163270),(1630,901329760518984575618105368620),(1631,11806492703664101392409),(1632,122105197422654854925770786),(1633,819754099772031030),(1634,136905372278929),(1635,1396163716999208998),(1636,932356186829086859),(1637,262466865186225991416331493382),(1638,96218408665226),(1639,1044962122311000233),(1640,869287647553724561),(1641,106115020095641),(1642,106115020071065),(1643,28723388481),(1645,7121294492848293650486),(1646,8117414157133615882380),(1649,869296444452053046),(1650,1288072927291637782),(1652,8006855301971831169081),(1654,96218677100583),(1656,1121523865061097589),(1658,16174669997),(1660,8486470663288824971398),(1662,71947061667895796566125446952206467086),(1663,1040432681274695830),(1670,1040455773166624934),(1673,2089335797133173826439968242941962),(1674,13651113095329869389879),(1678,1396179110161997862),(1679,7584038929),(1680,125908511481958),(1681,977399330801049742),(1682,29922832695026112912244742),(1683,977399330532155534),(1684,8855486620552029077654),(1685,13060772240176380764199),(1686,13651108582381641228307),(1687,8486452642841458229398),(1688,118207567044679),(1691,130873009199294453656182826),(1692,1121528813870399654),(1693,13355960682703672369199),(1694,6040182827),(1696,108208048433055081740124230),(1698,1035947225669755014),(1699,136905372827849),(1705,105560700215360),(1707,8597218666330316988586),(1708,111230326070596805665177648),(1709,1540279456911474743),(1711,131955221332032),(1712,864787894874734625),(1713,125907906732129),(1714,1080990368231374945),(1717,927847080649941007),(1719,3367548648892260790728930442054176270729756678),(1720,8412584591307564245134),(1721,1062949579429642294),(1722,8412526042313250930856),(1723,864790096045736000),(1729,864770299802542144),(1730,8523413693231168536710),(1734,121510397894802),(1735,869298093987987513),(1737,131955220553818),(1738,1121515066753458342),(1739,968375087236817043),(1740,157232310493198),(1741,224308023312483),(1742,1080977173152276544),(1743,16107815056),(1744,131948509667345),(1746,79171347497039),(1747,927825093706129432),(1749,684626315781611544),(1750,2028466291749516073564784185065478),(1752,96768768532615),(1754,12416573609),(1755,100617193644201),(1758,1121528814205984944),(1759,136905372336297),(1761,1121526065158389941),(1764,131957033476281),(1765,1630362445917470767),(1769,117657945956491),(1770,9003074067446503940253),(1775,11142090152090762821673),(1776,12618090910408166268950),(1778,1121528813870317781),(1782,411078048925822023393198867443441444667426),(1785,106115221545133),(1786,96768768655499),(1787,101167352152230),(1788,1040455772025577647),(1790,113813144846474),(1791,4722884447410435317786),(1793,896308694488260742),(1796,7121262966551994310710),(1797,909827189817065526),(1799,15827824379233628250182),(1800,614088687900872197106937569428),(1801,106114214731921),(1802,1425454),(1803,131957301805227),(1804,1582191371073917348503010435743750),(1805,12765664862997775466522),(1808,13208386729564038815782),(1809,128106460790951),(1815,130303940485286),(1816,15906463915),(1819,224308023345251),(1821,8486470661086043488339),(1825,132502963740838),(1827,113810930253963),(1831,2028374673607142817089751238328326),(1835,58639691477378641496719494),(1842,13355924648408021327914),(1843,16174678189),(1845,869295894897729693),(1846,172627352502301),(1848,7637744776267170939016),(1852,132504641413265),(1857,74962256293718160435437736),(1858,1026919682631073959),(1861,108203325485551235583762502),(1862,13872496542763753201720),(1863,123615100178949695544115210),(1864,1085463728873414798),(1871,1040432681274720431),(1872,13892935819),(1874,1396179110161997846),(1876,810742502202212376),(1877,98967590600810),(1879,927840490828922958),(1880,8486430115490425069607),(1882,113256140496911),(1884,106115490054177),(1885,16711983320),(1886,11142869348493644128270),(1889,869298093920878737),(1890,869298093786661009),(1895,9187527987483609186358),(1901,747804643539490373091471999016),(1902,10847144907794660253719),(1904,74962256293718159898493070),(1909,13892149263),(1911,896302744545095595916033155121),(1912,1914089222441812010),(1913,8523413693231168536719),(1915,1751936541212762118),(1916,1121530463808970936),(1919,14942159963120948363279),(1921,136903694753973),(1922,891425031574052344718489354278),(1923,11437526291494759424041),(1924,132506654941360),(1925,14351864157160289263626),(1926,262471398731836522570574807046),(1930,96768768704678),(1933,767614100285683728870908674075),(1934,112443752355270242096021554),(1935,10884029392041627942946),(1938,224307486441571),(1939,3408000),(1940,70372771119130),(1942,3383424),(1943,549957784193497929607120731413282958934050),(1945,247607957051759260403119644678),(1947,262474119626695491017844785186),(1950,503637843795665278203456558679590902759458),(1951,12618469225971206258775),(1962,1121528813870317752),(1963,117659958722583),(1970,4807438689516412479535165075472524),(1973,7637672708777528352904),(1975,4381530368342877992106098368331910),(1976,55919313131750608111542412),(1977,1269895),(1978,963870385950048399),(1979,66498483964537087903039633),(1981,71334740847996841953042572),(1985,65288783476248604570755222),(1989,13208954221050171277350),(1991,113643491624268673533354039),(1992,13208332681419566997542),(1993,9150512902143969075257),(1994,74960116241692341310070841),(1997,13651108582384393183287),(1998,27203930336646697224339496),(2000,720655664367935503),(2002,136905372786893),(2006,108203104088588605979025455),(2011,869298093987930257),(2012,131948911910955),(2014,86445317270822096967688209),(2022,98967590600794),(2026,16174817453),(2029,16643981339),(2030,136903694672053),(2031,103916198355110),(2033,1121502421430018193),(2036,7600869300870537158753),(2042,869295894763380881),(2043,869298643206905946),(2050,1085494518219399344),(2052,113812742217867),(2055,1117012018358452376),(2064,1040450275608486038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387161 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x385417182db070d 0x4d41e483cd0112 0x4e412c41c58122 0x22470a81c51536) (w 0x29741124139826a 0xc43f28c6702ca 0x2aa432f86650122 0x2bd439c873514b6)) (q (w 0xf3c12d81070772 0xc140e2840d0352 0x171411183010b76 0xb414a80891c2a) (w 0x4e403683cd070e 0x58404881350792 0xf3c09c806d04b6 0x8ba044c091026a))) (q (q (w 0x2440188a7700da 0x24608880898112 0x1602083c08902f1 0x26c45d41118952) (w 0x22458441358112 0x7940f08ac08273 0x11dc2c1417983c6 0x5ac16141c582de)) (q (w 0x8963ca890083b3 0x904182835b1519 0xc1414f8a3a845f 0xf9a126c089149e) (w 0x2242db42598112 0xa56044868484b7 0x1a0214fc0890d0d 0x22434142bd8112)))) (q (q (q (w 0xb1e04486488587 0x2a62180c08907c5 0x2244dd435d8112 0xe3604489b4870f) (w 0x28f21d1c0891701 0x2243fb43c18112 0xf9e044880687c7 0x27321f7c0891e59)) (q (w 0x22460a440d8112 0x111e04486ac887f 0x3c9a22dc0891001 0x2243ef44878112) (w 0x129e0448802893b 0x2d5a256c08916fd 0x2245ad44d78112 0x13b60448cbe89c3))) (q (q (w 0x276227cc08918d5 0x22460e45018112 0x152e0448f288a27 0x2c122a7c0891871) (w 0x2243fd45538112 0x156e044856c8ab3 0x217a2afc08918e5 0x22463b456d8112)) (q (w 0x16ce0448a508b53 0x322a2d5c0890b55 0x22464145b78112 0x17060448c628b7f) (w 0x26a22ffc0891461 0x22464e46018112 0x188e04489dc8c1f 0x2dd2000c0890001))))) (q (q (q (q (w 0x22421d462f8112 0x18d60448abe8877 0x2b6a31ec08913a1 0x22437f46438112) (w 0x19560448cfc8c93 0x2da32bc0891bfd 0x2241f040b78112 0x90e044824287c3)) (q (w 0x230a340c089149d 0x22456246838112 0x6e044801a8d0b 0xe82343c0891341) (w 0x2243da43a18112 0x1ab604486d68d43 0x2f6a358c0890f15 0x2241bf46b58112))) (q (q (w 0x1b4e044899e86ff 0xe20d5c0890355 0x22420540398112 0x1976044865c8817) (w 0x51236bc08917ad 0x2245ea41458112 0xe2e044838a8dd7 0xc7237dc08915bd)) (q (w 0x2241f4431d8112 0x1bf60448b1487d3 0x12236ec0890db9 0x2241b340498112) (w 0x1bfe0448be686cf 0x13ea14bc089052d 0x22456b44fb8112 0x37604480dc8e1b)))) (q (q (q (w 0x95a097c089025d 0x9e41f240898112 0xcec36183bd075e 0x1b443a6836106b6) (w 0x257c1348a6884af 0x12dc49e427992c2 0xb1c30c80850956 0x1f641628a69054a)) (q (w 0xebe21284a7148a 0x2a7c096856906a1 0x116a1a8c39114ba 0x97c34047198d96) (w 0x23f420988f48e37 0x1a5e2a086968827 0xb7616e82d7001d 0xe8a396c7191a39))) (q (q (w 0x1ab446b4735860a 0x23943568e0a8e6f 0xca3b8c62711b6 0x16ec77840338456) (w 0x24ec49e8779894e 0x1ab435486208f0f 0x2592354c4a715de 0x1aa23c4c9570a92)) (q (w 0x97c3c3825f0c4e 0x13cc2c6478b8c4e 0xcc47ee83fa8b1b 0x1a7434a8b2f0f6e) (w 0xa242ea895f02ea 0x30fc1f343fb81aa 0x26542a68545022e 0x138c0ba854107f6)))))) (q (q (q (q (q (w 0x354216895f09c2 0x12745bd88a312f2 0x23940c9849e87cf 0x5c431786810352) (w 0x8fc35286a30206 0x194006800512be 0xf9c144827500b6 0x97c3c3878b1312)) (q (w 0x365474143e78c4e 0x314429883310c96 0x28ac6fc844d056a 0x18400685c50456) (w 0x23921fdc28904e6 0xf9c0b883fb0e36 0x23940b8871a8f17 0x9cc1f3878b0066))) (q (q (w 0x5c434040338512 0xce019895e8e37 0x9d23c5c715088d 0x1dc2019c2890066) (w 0x97c53283590e5a 0xa241398061090a 0x1ab447844858d4a 0x189c105848511ea)) (q (w 0xf9c034803304be 0x121614482730532 0x192e717864b0bd1 0x236c39483651a39) (w 0x1dc6356844712ca 0x1dc446b8f930e59 0xcc12f8627090a 0x1714325822b0416)))) (q (q (q (w 0x2d241f3828904e6 0xf9c2e2864b0552 0x1e3a242c28904e6 0x1a443db864b979a) (w 0x16c00285d50d26 0x1714111869d00c2 0xa2413982a907ce 0x31f4767478f890a)) (q (w 0x15a4325479591ae 0x143c78e23168a 0x385c20e806100b6 0x8ac2e28223090a) (w 0xa2413982a907ce 0xc1408f83468c97 0x1cde39b88da8f1f 0x35422387290f1e))) (q (q (w 0x189c105822b0c96 0x9cc01983e704be 0x29c46cf464b8512 0x17141118331090a) (w 0xcc6144827307ce 0x1914573871b0f29 0x361415c83fb0662 0x97c3258e2f0bd2)) (q (w 0x141f385d90b8a 0xa24139805b00ca 0x23d202dc6a30d4a 0x3472198c9330ee2) (w 0xcc435688d7069a 0xd6468e87368663 0x111c394833107e6 0x3b84105822b0552))))) (q (q (q (q (w 0x97c313848500b6 0x18401983e70b8a 0x9d4352828904e6 0x352019c02d0512) (w 0x1364145405b8a7a 0x40c52c8f5680c3 0xcc144849884e7 0x2ae418f840a8067)) (q (w 0xa2622386d105fe 0x64e66e817b0325 0x2abc154c1d717f1 0x9541f9433192c2) (w 0x2acc1dc86170bd2 0x1b444af85c51572 0xb446d8305088e 0xcc44ab43e78416))) (q (q (w 0x210447a83e71c2a 0xd1c1ac836b06ca 0x1ca446d83050746 0xcc60168965088e) (w 0x150428e853501a9 0x13647ce8375053e 0xbec5c486630cce 0x23d46fb834f0622)) (q (w 0x257c01685bb0062 0x16d44ab43fb884a 0xfec1ac829f15fa 0x2e6471084550416) (w 0x16ec2f7862b0c52 0x36dc741895d1ab2 0x25844af85c50572 0x2b1c25389d70fb2)))) (q (q (q (w 0x259422d87f1090e 0xaba1fdc031005a 0x36c41a48df50156 0x82c6fa8e568157) (w 0x18144ae85ef1c42 0x24441fd8db10156 0x129c4eb896112be 0x40c198802d12ca)) (q (w 0x16ec6968d128157 0x185c36b895d0096 0xd3c1dd81ff05f6 0x171455b8d371bee) (w 0x121c5638959121e 0xb1415182790416 0x40c198803111ea 0x2ac70a826912c2))) (q (q (w 0xb4223871512be 0x11543338f9c8693 0x83c74686291732 0x35641de83bb0b76) (w 0xd64039813912ba 0x9e4162820b0692 0xc447a80ab1c2a 0x257c2e281030662)) (q (w 0x111c38a874d12c2 0x1fc425389d70fb2 0x2ae016896508b6 0x14843318b170661) (w 0x109429e80d50a3a 0x16ec3578b990a82 0x257c2e2807312ba 0x2b1c25389d712c2))))))) (q (q (q (q (q (q (w 0x2ac0168965090e 0x17bc710407386b2 0x3854741895d0693 0x236c01888f504f2) (w 0x1cc105824b1a3a 0x25844af85c506b2 0x275c22387290e2a 0x1ce0168965094e)) (q (w 0x8ac47a82791c29 0x1b5a125c20b0062 0x20721fdc2691e36 0xfec70a82a91a3e) (w 0x286c1b588f51082 0x92c46d83051a3a 0x257c105834912ba 0x111c394871512c2))) (q (q (w 0xb44b284a713ae 0x3c5470a42a980e6 0x17a40fe825507f6 0x17141a4895d0c2e) (w 0x1ca438a896112be 0x259425389d7088e 0xaa41aa88db060a 0xfee01680730156)) (q (w 0x150428f842500b5 0x16ec3578b990cc6 0x2fbc1f0405b805a 0x23d406783bd058a) (w 0x19a41f386d71572 0x95412782c31c2a 0x185c2f482390bda 0x8c19e805b12ba)))) (q (q (q (w 0x236c198830507f6 0x2ac03982a906aa 0x1b444eb8ac70fe2 0x111c253848708b6) (w 0x243c01685c512ca 0x25844af89591122 0x27d40cd82a280b7 0x1ce38a874d058a)) (q (w 0xae41f9839d0279 0x1cc47a819f142a 0x9a436b8ab90772 0x1ce22386d10e2a) (w 0x32c340816d0d7d 0x8740fc825f0e06 0x3c546fa82af045a 0x243c2e282b90476))) (q (q (w 0x176401689111122 0x27e2055ce150416 0x67c0cc8bc71432 0x19b2116c4470de2) (w 0x13fc18f80d3101e 0x1864136865f0cc6 0xb1c11686810c1e 0x17ac2f680730156)) (q (w 0xd0c10580230bd2 0x224448785c51a3a 0x16c33b896112be 0x111c3948305066e) (w 0x121c56384a70fb2 0x203a039c5d9005a 0x2ae3318f1d01a6 0x13aa116cbc1058d))))) (q (q (q (q (w 0x8e63f181210eea 0x3c7405584ff01a6 0x8b430c865f0cc6 0x183c13682650632) (w 0x129c3ec83050d02 0x8e2154c487158e 0x198c78e80ab09fe 0x2ae11686190cbe)) (q (w 0xd6c7e68df311e9 0x2aa11cc3590622 0x1f64182826d04ca 0x33c2438ac7094e) (w 0x2244ab40ab8552 0x1aac2a086091832 0x6a43388f030d26 0xfcc17083f51f9a))) (q (q (w 0x88c488895b1be6 0xf6453740898b8a 0x2564448890f11ea 0x189c34e86b4819f) (w 0xec41dc80cf0112 0x243c154819f0156 0xc1433b895f1122 0x12743d284470da2)) (q (w 0xd642ec84a70fb2 0xb42e282230472 0xfcc1e48fcc8157 0x9b478540cf9be6) (w 0xb241eb86c30762 0xae412080cf11ea 0x171411182390156 0x257c4ac8891121e)))) (q (q (q (w 0xb422386d1060a 0x67c36b40ab86b2 0xcf40558e151596 0x111c38a830512be) (w 0x18ac79940ab805a 0x22444878c55058e 0xaa625387d912b2 0xae416283f311e9)) (q (w 0xee418c82a9142a 0x1c5410986d71572 0xd1c11e83590da2 0xec2154c4470e52) (w 0xabc47a825f07ae 0x33e1ac82b9019e 0x23d41ec801f14dd 0x18641d883b90112))) (q (q (w 0x1c043f5821d1e3a 0x189c31586c30d92 0x385411c80cf058e 0x17a42f6860b0552) (w 0x2ac1a3820b047a 0x17142ec807306b2 0x257c4ac8891121e 0xc1402d867712c2)) (q (w 0x1e9422386d10e52 0x2b1c25387d9093a 0x93a039c02d090e 0x184c70a808984aa) (w 0x1a542f684671f5a 0x275c02d895f0d26 0x25745c48665094e 0x121c563830500e6)))))) (q (q (q (q (q (w 0x148c06a40ab805a 0x40c2f68d290bba 0x148c29f80d4819f 0x8e608184d9084a) (w 0x13ac62c84110eed 0x17742f889e101aa 0x33c34885410472 0x2acc0698e151b6a)) (q (w 0x2ac1ac8d1d0686 0x2e24331866509fe 0x2b1c039895d0b76 0x121c3948b7b13ae) (w 0xc14223849d094e 0x243c4ad802d066e 0x25844af891112b2 0x2ec45ce407380b6))) (q (q (w 0x255a055c25909da 0x210405580cf9362 0x199434983590722 0x19dc4ac88911712) (w 0xb42dd803111ea 0x3bbc32e423992be 0x93e2538aef04b2 0x50c266869f02ed)) (q (w 0x1a643498459024a 0x6a4067839104e2 0x16443cd42558062 0x255c523849309fa) (w 0x1be4364872b06fa 0x38545198fcd04ee 0x1994105851304f2 0x1a643498df70a82)))) (q (q (q (w 0xbfc12a824f06b2 0x17c4630823905f6 0x224448785ed0be6 0x16c33b896112b2) (w 0x1cc46d803111ea 0xfbc3a3895f0b76 0x121c56384470e2a 0x7fc0754239805a)) (q (w 0x1f4411d8e4e849f 0x33c13b84ed04b2 0xe3c1c88fcd1082 0x9c1278df706b2) (w 0x8e471085dd0416 0x16ec253874713ae 0x224401685d907de 0x16c4b0895f12b2))) (q (q (w 0x1cc46d803111ea 0x38bc6ea88648473 0x1f4415c83bf1c2a 0x1a2c48880b70cba) (w 0x23d44b085e91876 0x11341c28fcd06b2 0x33c2e2823912ba 0x1cc46d80310722)) (q (w 0x1dac70a425580b6 0x954125822b0e16 0x25841ac8391019e 0x236c01888f500b6) (w 0x33e11c895d00e6 0x1cc46d878b0495 0x352125c23912ba 0x36542a085310da6))))) (q (q (q (q (w 0xd546fb84250206 0x2574067824b0bd6 0x16c03988db0472 0x2dec24e40738b8a) (w 0x17ac2128877019f 0x35401685410b8a 0x224309423980e6 0xc140e3408988ce)) (q (w 0x19c46fb85130092 0x12601684e30cca 0x71a125cc871d79 0x138c24e8b7b1ab6) (w 0x3542a0802d00e6 0x18ac23d8d1284ab 0xbfc7108dcb0ab6 0x239c4718725060e))) (q (q (w 0x9547cd866311ca 0x129c57787f309c6 0x1cc24e8b7b17ba 0x116c55489490a82) (w 0x7fc6fb802d01aa 0x119c04486131c2a 0x8e402486930bda 0x356a024c0d500e6)) (q (w 0xb4271849d16f6 0x1d4211cc0d50a82 0x1e8c5cb8c370a06 0x1b642158513060e) (w 0x239443d88e3038e 0x2bbc22d8aa90f26 0x149c43b8025094e 0xb424e8b7b09c6)))) (q (q (q (w 0x12745bd8bdd0472 0x2aa44a4854100e6 0x212211cc0d508b6 0xe844254255821e) (w 0x79c12a85bb09c2 0x40c1ab82fb0cc6 0x36401684e30a4e 0xe441ab82fb12a2)) (q (w 0x149c08182390062 0x2dec554874d17ba 0x127422d844714b6 0x1cc06a84e30a82) (w 0x1246e485e906b2 0x22fa024c02d0b8a 0x8e62c380d9899e 0x72c5238c3509da))) (q (q (w 0x7320e5c4470e9a 0x706223874d0382 0x23720e6c6371ba9 0x36d41c78e150366) (w 0x6a405541b392da 0x23742508305032e 0x3ac194832b1b86 0x30640e681b315f6)) (q (w 0x2a2c42184230382 0x25a44b7889512ce 0xd6433b802d122a 0x1c543a6845b1552) (w 0x2642055c3d5088e 0x38bc70a87d11a76 0xee42c286ab0c4e 0x19741c68aef0572)))))))) (q (q (q (q (q (q (q (w 0xb405584a7016e 0xd642b085650a82 0xf54496868d1b92 0x8e2055c0490ad2) (w 0x2dc32e838d0776 0x25d448e898b12d6 0xf5449680ab113e 0xd642b4854100e6)) (q (w 0x73442c40ab8092 0x73475440eb9986 0x108c075856f021a 0x18bc081879f14c6) (w 0xe2c1c6858b01d7 0x1cc018839b072a 0x7341278b0c8367 0x40c42d88d106ae))) (q (q (w 0x18bc35886850846 0x21fc41b88ef11ee 0x6cc47d88f911da 0x1a342b085650a82) (w 0x1cc02485690156 0x3aa40db8afa8157 0x1ffc2ce839b072a 0x15a405581a9125a)) (q (w 0x310422c40ab8092 0x9220d9c3f507f2 0x23420e0c8d1060a 0x6cc49642399f5a) (w 0x6ce2b485650352 0x37dc2ba838d0715 0xb433286710a26 0x262c0e588e284ab)))) (q (q (q (w 0x227c4ba891d1092 0x21a442e81ca84e3 0x27dc416885310b2 0x93c6fb41cb8b16) (w 0x197c34288b884f3 0x18fc5b542a9860a 0x95430f84c3099e 0x239446f81c711ce)) (q (w 0x161c0e082710552 0x19941c5838d0926 0x15a428d854100e6 0x2aa43f980490366) (w 0x9e42538aef08b6 0x23fa0e0c02d0156 0x178211cc8fd0472 0x8544c885df075e))) (q (q (w 0x116c3f9802d1f5a 0x9c6138896a84ab 0xb14212824b1d61 0x23740d68e210986) (w 0x9c412a88e511ce 0x17b40448e150472 0x1fcc38a81c10d26 0x1504039845b088e)) (q (w 0x2ac13c80490ad2 0x2ff442c4089805a 0xe3426a858b1022 0x6b603988e711ba) (w 0x7065fe86851011 0x70426a86851099 0x1cc1c6858b0ade 0x15040d6838b0383))))) (q (q (q (q (w 0x2ac0d982790112 0x2f92044c0490ad2 0x1a1446e40ab8382 0x1cc05581ad9086) (w 0xf3c0e18afa8157 0x6a41fa83c9079a 0x6b403940ab8156 0x1ebc06141ad925a)) (q (w 0x1a04042825f056e 0x1f40b886eb01d6 0x3674570858b0396 0x2f94039802d071a) (w 0xd54055892d035a 0x1a245a380ef0846 0x34342e9860b1b92 0x22454285e90bd6))) (q (q (w 0x1242b285690ac2 0x21ba024c5c50a82 0xc1436b40898362 0xf3c57b8ce28157) (w 0x3ae04c81a68187 0x236a077c1b10719 0x403a0d6c8590b16 0x150407741b3882e)) (q (w 0x3be46e81ad10b2 0x386a067c0cf1bc1 0x5bc0d181ad809e 0xe3422a81a50d76) (w 0x296c0678117023a 0x3020e0c49d0f26 0x317c0b2414f829e 0x20d460c88db0ace)))) (q (q (q (w 0xe345bd8793036e 0x23544708585093a 0x70e46e80ef0a82 0xa3c67181b30c71) (w 0x17b4355814b07ee 0xd6420686230cca 0x72e2a083cf07ea 0x92e47580ef11a2)) (q (w 0x305c2dc887901a9 0x1d7c3ad84fd0a26 0xf941de86f50d92 0x130c32388e311ae) (w 0x21ec46f88e713be 0x2dec1f7874711a6 0x23741c68493093a 0xdd41b7845d0a82))) (q (q (w 0xf9212ac8eb0cf6 0x133c06c875b0626 0xef459085be84e3 0x15c4e0427984ca) (w 0x278404280d514d6 0x12fc22a8a0f11ae 0x1b243ce875b0b26 0x239c47282790df2)) (q (w 0xdbc1ba866704e2 0x237c14f82bd0aee 0x235447088d310f6 0x1d1c47580ef02fa) (w 0x12745bd8a5b0fde 0x15041c6849307aa 0x15e46e81bd07de 0x1d6c1de8bc3016d)))))) (q (q (q (q (q (w 0x199c33480790cf6 0x17640e3851280f3 0x1eec3ad843f09fa 0x21ec46f86f50d92) (w 0xfbc3f7854111a6 0x2c1c1f242718c76 0xdd412a8271077a 0x117403c840d06de)) (q (w 0xe3424980570bda 0xfbc3a3824b037a 0x234c43d88df11d6 0x15e0e188dd0a82) (w 0x70e46e84c31ae5 0x92e41a81b711b9 0x237212ac1b111b9 0x1ec58842718376))) (q (q (w 0xe4c6718e0904f3 0x2ffc46883cf07ea 0x306413888110082 0x2384125825510b2) (w 0x9e2154c1a911aa 0x30c6718e09029a 0x23441e783f50726 0x30e15481a917fe)) (q (w 0x30e061825510b1 0x9c4408414d8496 0x92a0a6c14d0497 0x275c25340c38186) (w 0x19441758a168497 0x9560d488970c66 0x1aaa138c3050815 0x37541e9846717ee)))) (q (q (q (w 0x9e61018aeb0c66 0x2c00880151635 0x1a6c3068b628553 0x18cc42b42bd8c66) (w 0x36f416c82328627 0x34544a241fd83fa 0xb642f681651c2a 0x19343f98aa90b1a)) (q (w 0x7f422d8d470ca2 0x171418980b3094a 0xcdc35586650cde 0x7f61e98633005a) (w 0x248c48f87211c29 0x306416c83591232 0x1a7c6a386510d2a 0x15b433b82050c76))) (q (q (w 0x2cc319802d117a 0x2452189c1fd0b0a 0x1dfc0894329871a 0x15ac0b2845b071a) (w 0xc4c2a0832918b2 0xcdc0fe85850b32 0xca2089c255040a 0x9e457586ab0b0a)) (q (w 0x95431982030a82 0x169a0fec11307a6 0x9e6488892f179e 0x3062189c42f1729) (w 0x7f4102858504f2 0x18cc08985c50626 0xca6081862e84f3 0x23d418283650745))))) (q (q (q (q (w 0xcae29c81030652 0x1aac33284e304e1 0x9c631983d304f2 0x954138862d11e9) (w 0x9e435586650702 0x592138c63307a6 0x95419b82710656 0x19d428581fd0702)) (q (w 0x9e435581130406 0x14e2138c63307a6 0x138c20543298652 0x2594182832902ca) (w 0x199433a850b04e2 0x80c19b82790d56 0x44c1e9863304aa 0x18744c741fd83fa))) (q (q (w 0x2f1430e88fc84e3 0x1d3438a86fb04e2 0x399c70a82b9088e 0xcdc1c081fd19ea) (w 0x44e016811304aa 0xb6470a82630155 0x7f601681131cce 0x23fc0b383bf0c1d)) (q (w 0x3f54089895f10de 0x3c72089c1fd005a 0x1b243f387c10672 0x7f61ad83610df2) (w 0xd9416187490601 0xd0c76e834084e3 0xca637588da84f3 0x2c6a195ca4b142d)))) (q (q (q (w 0x352198c00b0022 0x14d439186230a92 0x193c1ac83831c2a 0xae417285ed08ce) (w 0x19443268d471c22 0xcc460c8313085e 0x1a8c10381ff09ee 0x3dc2cb802d0b8a)) (q (w 0x1a9c61084cd125a 0x8e219cc32b0352 0x1fbc3f987231f1e 0x3a441f7845b1c2a) (w 0x107c17280ae867b 0xd645a280d5067a 0xae42f684670c9e 0x19443268d471c22))) (q (q (w 0x9d40a68313085e 0x5400683eb1832 0x165c07b8339000e 0x171461084cd125a) (w 0xb435186a70656 0x81c10181ff0352 0x9d600a88c08407 0x4a175c2eb0e5d)) (q (w 0x10410182eb1cf2 0x285c5d0892d1832 0x4a189c0150352 0x5423483930732) (w 0x63407083790673 0x308c3ff808101e6 0x166418983cf04aa 0x21aa189c00d0352))))))) (q (q (q (q (q (q (w 0x2c4219ec9690362 0xd5e17984230082 0x218c1bccbcf0059 0xdf60368875024e) (w 0x21941be80f50671 0x542c2808306ae 0xbcc539437d801a 0x49c1bc86cc8703)) (q (w 0x3d44ab89730672 0x4241be83570362 0x20c19e80150b0a 0x340d488d90702) (w 0xc40a6806d04aa 0x57207ac313099a 0x3a189c6db0076 0xfe419cc3930732))) (q (q (w 0x290c0d887a886f3 0xd5c3ab851486fb 0x20c1be800b0076 0xe0412a810906f2) (w 0x133446c833d05e6 0x5a041c0f50352 0xfc200bca430376 0x5c36d800905de)) (q (w 0x3084040818d01ee 0x166407a81a902f6 0x20612a8083079e 0x6a4040833907e9) (w 0x20612a8083079e 0x6a404183cf176d 0x159c58040818102 0x2940158855159e)))) (q (q (q (w 0x624038808517b2 0x6a47848d61018e 0x24b4020808301ea 0x35da0bdc1bd142e) (w 0x6f40bd82f10406 0x285c496804105d6 0x2bea0bdc1a90106 0x10417582f10406)) (q (w 0x290a101c1a90106 0x62403881550056 0x6a41018d61018e 0x285c0bd892d0082) (w 0x166407a83310846 0xaac04080830b2e 0x3d404083310846 0xae04185990b2e))) (q (q (w 0x174c4b4814b01b5 0x2ac4bd402b8056 0x3b0c0b8802d1c2a 0x6ec1e7882112b6) (w 0x5340d48969067a 0x5c405540818062 0x212a063ceab0107 0x31e0638cd50106)) (q (w 0x385476180f1175d 0x944018814d018e 0x6a41e783f707ea 0x20c70a40c7836e) (w 0x31c5b98a55104a 0xc40a681a90376 0x20e015802d00e6 0x3472063c5490d5d))))) (q (q (q (q (w 0x9341bf40db97c2 0x5ee1e48afa81eb 0x1b0c10682c10549 0xa8a0c4c19d1e16) (w 0xeac18c83c504fe 0x16f45ac865e8377 0xec42a982610407 0x1b143d587430376)) (q (w 0x66c0b482150426 0x3d41d1834702da 0x1b443948715060a 0x6ee22d8aa9088e) (w 0xc7c68e8d2b0cbd 0x1b140c487ab0632 0x183c340826104ce 0x46c08a81990dae))) (q (q (w 0x1c543948aa90376 0x626182844708b6 0x1e6a0ccc0b711a1 0x238c53f8c2509ba) (w 0x17141f688d311be 0x129426184bf11ce 0x2374077817d0a82 0x31640b2856b0926)) (q (w 0x7b20ddc8e111aa 0x333c12c8cc306b2 0x23442e282b9061a 0x1b45a488bd0c06) (w 0x7b60a683ef0e8e 0x7b40398f3f1161 0x23544708c5902ca 0x116c3bf81bb11ae)))) (q (q (q (w 0x5342a088dd071a 0x59430088dc8377 0x23842b5883518b2 0x140c28941ed91aa) (w 0x1174197424d89ba 0x71c126879b04ab 0x5940dd88e303da 0x235446988df18b2)) (q (w 0x124c077817d11c2 0x23742a0814d071a 0x305a0ddc45b0fe6 0x22b40b281ed89c6) (w 0x662155c5d911ae 0x2044122824716c2 0x130c26288e70bfa 0x6662f685d9029a))) (q (q (w 0x8c415680a712a9 0x27946868a6b0936 0x176446b81ed02ca 0xdd43928eda848f) (w 0x23ac46888b30c46 0x2eec15c82f305ca 0x239c40886310ca2 0x91c26184c50332)) (q (w 0x1d643a787010f7e 0x234c46f8587034a 0x116c3bf85d90b8a 0x150446e838d0926) (w 0x6662238715029a 0x140c27e87b9087d 0x1c4c3a782aa848f 0x22b40b282470f36)))))) (q (q (q (q (q (w 0x116c3f8877f0926 0x237c2ec8541071a 0x3bc0be814d11a6 0x23ac31d88d711ba) (w 0x6943a781ec848f 0x234c46f816511b6 0x133c22d877f071a 0x23744738541029a)) (q (w 0xaac2e288788557 0xaae46b85d90376 0x22b40b2887711b5 0xaac3bf824708aa) (w 0x150446b845b0376 0x169400f821a848f 0x109419485f70a02 0x71c472841f16d6))) (q (q (w 0x235c123870111c6 0x131426880cd11ce 0x20d4408860109aa 0x237c0e581d303aa) (w 0x161c2c280ef11a6 0x116c3f9838d0b12 0x6ec475849d14b6 0x5342a088db11ba)) (q (w 0x86e0e089e08397 0x188c206845d00f1 0x86c0b289c10aee 0x1dfc47581cb11a2) (w 0xe3422d81bb0b12 0x21ec46f854111b6 0x238446a814d11a6 0xc7c336407991ba)))) (q (q (q (w 0xc1c0b986610a96 0x1aec0498a0c82e7 0x1d6438987e902e6 0x21dc2c3802508aa) (w 0x1dfc1c680cf09c6 0x127452d845b1552 0x594650867711b6 0x234c43d88df0a82)) (q (w 0x22cc24588dd029a 0x74402b417380f2 0x15e03c81b301de 0x134447381991149) (w 0x238402b881109aa 0x6ce03c841711ba 0x161c55485750ef9 0xe3422d86a109a2))) (q (q (w 0x53446988df038e 0x8c446341bb91ca 0x22cc2e287250376 0x70a0ddc6770916) (w 0x215c1e88cc305e2 0x130c473869b0c62 0x166420b88dd11aa 0x330a0e1c07901de)) (q (w 0x18c442b8cc507a2 0x166420b88d50d36 0x6640e386a08397 0x1e423788e50e4a) (w 0x1c943bc41999166 0x128c471862711ca 0x239c267819913ca 0x1f40e188d70396))))) (q (q (q (q (w 0x6cc2a081bb1022 0x3bc2cc817311b6 0x3be46e80791166 0x45c3898a411c35) (w 0x161c0b88455004a 0x236c4f080cf0dd6 0x116c243877f14ce 0x237c2a08165071a)) (q (w 0x23740a688d310f6 0x239203cc0790916 0xedc2c1865b0d42 0x1ccc0b8804d009e) (w 0x534375848714ce 0xd9c0668e1882e7 0x4140b986c70d76 0x1bac31785870216))) (q (q (w 0x234c43d88df071a 0xa6446e8541029a 0x1e42b4883501de 0x12d4113407991b6) (w 0x236c375808500ae 0x1aea077c14d00f2 0x204423780cd09f6 0x161c00e805701de)) (q (w 0x236c375862f02e6 0x237c2a08079071a 0x23740a688d310f6 0x1e6554845a80af) (w 0x3364ab8d1511b9 0x27a201ec03d02a5 0xb647aa8ba5065a 0xd9418040ef85be)))) (q (q (q (w 0x6661d2849c82e7 0x15620d9c76d094d 0x81c1008d771742 0x152435c41bb840a) (w 0x4c45f541c386ca 0x174451580010263 0x72e36789690ba6 0x3a2a10dcd211ac5)) (q (w 0x2d146908987084a 0x130c2a089391d76 0x25a42108ba1071a 0x1b3c4bf845b0fe6) (w 0x1bbc0b88656848f 0x81c1008585048e 0x11b40004247840a 0x174c2e88a2b0836))) (q (q (w 0x2382155c6cf12d2 0x111c37882ab13fe 0x81410382011aee 0x1b3c039851b12d2) (w 0x1b3c4bf89691ac6 0x2a740e58f948557 0x252c5d0830106b2 0x91c35583b90556)) (q (w 0x17542eb83ef0e8e 0x81410382011aee 0x1b3c4bd8073005a 0x32ec27486428397) (w 0x1b0c0fa847b0d76 0x2e2c2dd820f0d42 0x28542f48585003e 0xef438a820b0d56))))))))) (q (q (q (q (q (q (q (q (w 0x111c2af83b90776 0x385416282690376 0xb4039897b0396 0x174c2e385d70ba2) (w 0x35dc48b88990baa 0x25fc10282070402 0x82c06d41bb8d9e 0x21ac2f483cf03a6)) (q (w 0x11cc2cd8977108e 0x1dfc5548a670db2 0x25ec27183050e52 0xb4223845b090e) (w 0x1744377814b00e6 0xc410288e10ba6 0x36e10082070376 0x3aec2128b99130d))) (q (q (w 0xe320e5c421168a 0x175c35585850102 0x16ec0e585410baa 0x116c3f9897b0436) (w 0xb42e9814b12fe 0x21aa040c1bb01b6 0xee41e7860f02ce 0x52c039802d0102)) (q (w 0x6ec01888e10ba6 0x2f64521408192d2 0x52e50b80a101b7 0x220441881b506b9) (w 0x40c25980850142 0x14bc464803101ca 0x285c1ae4167825a 0x2140b380310206)))) (q (q (q (w 0x6ee15c838682cf 0x1e320b3c1670965 0x207465781cb82e2 0x72e0e589b68403) (w 0x7a41ac81bb055d 0x23140f58881015a 0x285c25b808500c6 0xc407284090206)) (q (w 0x59e0b3852f1192 0x6d4083c107096d 0x39408188811062 0x4b429788c90062) (w 0x6ee0e588f4836b 0x59e0da900902cd 0x41a0dac26309ad 0x4a452141078206))) (q (q (w 0xd408381bd125a 0x63a01ac03101ca 0x52c50b8071165a 0xc426681a9000a) (w 0x174033818e820f 0x13d428681068397 0x10643fa41079b1a 0xd4072816709ea)) (q (w 0x2194134826a83d7 0x299c2c188f512be 0x279c13186e90e66 0x8042ff81ba840b) (w 0x72c0ca81d10772 0x19c0f58e15040a 0x1364081846f00ba 0x36346e981070062))))) (q (q (q (q (w 0x59c01a84f50a1a 0x244657406781ca 0x135a048ccc91c2a 0x744038818f02be) (w 0x143403381b50122 0x41c0818d8d09ea 0x3940b380351ba6 0x109426c8198806b)) (q (w 0xd4299810301aa 0x39455d8136806b 0x26e44824035806a 0x2d1420e88b080cf) (w 0xd601a852f0a66 0x3244241805d0f05 0x18f202ec0810142 0x3354007409184d2))) (q (q (w 0x2bca072c08116e6 0x2a46938bb91c8e 0x41e01a80050062 0x238c4ae817101e9) (w 0x854182834682cf 0x53431788da832b 0x116c3658167032a 0x40c5dc802d0062)) (q (w 0x4dc01a81071c2a 0x2702083c031000a 0x440838531143e 0xc40028133026e) (w 0x1dc06041078102 0x27040e98d9f00be 0x2c420b3c0810022 0x3c6cf819585da)))) (q (q (q (w 0x59c0c683c70796 0x50c0a489c100ee 0x4cc0e981370022 0x2040838031000a) (w 0x51c0e98bf080ef 0x4de01880050266 0x2d2c0a1c0811859 0x4cc0a381370293)) (q (w 0xce209bc031000a 0x74c09b815d00ea 0x1dc01880050266 0x74c59440758102) (w 0x51e1a58d9e826f 0x5040838137001e 0x14099807501ee 0x367a09bc0810062))) (q (q (w 0x61c0ca8141820e 0x1d409f81370286 0x1d601880050266 0x61419c8bf102b9) (w 0x2040e983cb0286 0x51c0728140826f 0x41c03b8075026e 0x1d601880050266)) (q (w 0x74c03bc3991471 0x524447833881cb 0x4cc0e9807501ca 0x1d60408031000a) (w 0x39604082211ae9 0x41e09585af03f1 0x270209bc0810845 0x20429b41418102)))))) (q (q (q (q (q (w 0x4e0408012828f 0x22007c081001d 0x20462c40098102 0x576040856a8293) (w 0x35d20b3c0811831 0x2046b841958102 0x6ee04085fa836b 0xbd20e5c0811019)) (q (w 0x20409d41eb8102 0x7e604082848277 0xc8a100c0811d09 0x20436d42058102) (w 0x86e040850e840f 0x282a123c08113d1 0x20416e426b8102 0x9d60408274850b))) (q (q (w 0xce2155c0810625 0x20407742dd8102 0x3be07b818c8103 0xc46df8b49046d) (w 0xfd416d817a846f 0x2bea0bdcdf307f2 0x5ec52a83950736 0x2374182802c85bf)) (q (w 0xc41c981450062 0x295457d414585be 0x5160bd8db5028a 0x82c7358499056d) (w 0xc14752834706b2 0x24d4042845b0d96 0x296c0e9884310fa 0x58443381d5093a)))) (q (q (q (w 0x59408f84d706ba 0xc446e81450352 0x5ec50184ee82f7 0x22c49a8cb70ef6) (w 0x754421881f10fa 0x5a4042886703a6 0xd7452d8b7b02c2 0x47c24e84d70c5e)) (q (w 0x2374489889502ca 0x22e0a281a90062 0x5ee0d4862f12ad 0x2a2c1e186111e39) (w 0x225418280fb0c1e 0x1f8c016896b12ce 0x21c5358f0b0d8a 0x207c0b08d99010a))) (q (q (w 0x210c51481d710ce 0x5ec08d8115021a 0x296c3f98aa90da2 0x225424e845b088e) (w 0xc446e83d51226 0x22e04581450352 0x210c0eb8fbd103d 0x12740bd8a5b021a)) (q (w 0x22c49a803111ba 0x14b46a2408b828a 0x385413486a0828b 0x40820bdc40307fe) (w 0x39201acbb9006a 0x396171840f19aa 0x1e4200840315c9 0x10041fe819883ab))))) (q (q (q (q (w 0x6e60dc80b685bf 0xb203cc0790cc5 0x100c03c41d583aa 0xbec03cc02d0802) (w 0xbd61df8e6c85d7 0x23b40de83a90ab1 0x234c01880791226 0xad445b430183aa)) (q (w 0x82c18082b9053a 0x135c3f980850bc6 0x100c1fe845b06ba 0x234c01888ed037a) (w 0x40c48e891303aa 0xbec3f98a088603 0x2474180807908b6 0x754469840307fa))) (q (q (w 0xa640bd892080f3 0xc06042838682f7 0x2144928ad91029 0xff425784c3098a) (w 0x8ac48981b307fe 0x5ec45b81d511a6 0xbac52c41b380f2 0x234c03c817b116e)) (q (w 0x2f2c48542eb83aa 0x241c175810305be 0x5ec45b822b0366 0x1e603c81d511a6) (w 0x5be04a816f0345 0x5ee03c81051d1d 0x6841ae816b181d 0x24b41b3816f02f6)))) (q (q (q (w 0x23dc43f88f9106e 0x5ee03c84470de2 0xe8c067866518a5 0x2c7435041b38816) (w 0x210c08684d683ab 0x6e616781b885bf 0x198c21284d90a75 0x269c12c42cf8bba)) (q (w 0x19a440d42eb8346 0x149a186c29f052a 0x1e406c431381ae 0x11141f1816481b3) (w 0x32a42c04323884a 0x5ac0108760865b 0x135c0cc85470096 0x1e427180cf06ba))) (q (q (w 0x160c02581be82d7 0x151459e854f0afa 0x6fe03c84e30a9a 0x7840f38f91113d) (w 0x5bc78581a483cf 0x12741c68a5b097e 0x12fc21c432f80f2 0x1dbc08d84af0d7e)) (q (w 0xcc603c849d06ba 0x37da19cc0791675 0x29240d041818302 0xe44387433d8686) (w 0x24040de896e86af 0xd42b4887886f3 0xe06170890086fb 0x1b121c1c4ab0da5))))))) (q (q (q (q (q (q (w 0x2ecc1a38b590432 0x28521c3c079023e 0x38544c883958f16 0x2b2c446855e8743) (w 0xe9603c84a7148a 0xec21d7c5bb1321 0x2bb41f843e18772 0xc1419e43e7855e)) (q (w 0x303473243eb946a 0xb9c7db43fb88ea 0x1dcc0b78a1c87fb 0x161c0d287551e16) (w 0x1e436043ff80f2 0xe03c80028803 0x1b1a201c0790d89 0x1e43ac440980f2))) (q (q (w 0x103e03c8712881b 0x1aea208c0790eb5 0x1e435f441b80f2 0x108603c8cb6883f) (w 0x344a211c07909f1 0x1e46b7442f80f2 0x116603c8efe8873 0x3bda233c0791e15)) (q (w 0x1e465d446980f2 0x121603c865488e7 0x1a0a24dc0790981 0x1e453a44a180f2) (w 0x6e03c801a8957 0x150a257c079151d 0x1e435844c180f2 0x13a603c8e1889a3)))) (q (q (q (w 0x1bfa1b3c07906cd 0x1e426944ed80f2 0x37603c80dc89a7 0x692097c079025d) (w 0x1e419341a580f2 0x70603c81c0864f 0x240203cc0790311 0xc466d4189837a)) (q (w 0x1d6006807489eb 0x81227cc0311649 0x1ecc78a420580da 0x13460d884d08a07) (w 0x142e01a8cb116a1 0xf94287c3ab0545 0x1d3438a81a307cb 0x144e1ef844714b6))) (q (q (w 0x2092259cd450965 0x68c1cf8b330156 0x145670a849d14b6 0x2a1a28ec41b081d) (w 0x388228fc6af1a62 0x124c06b424b8496 0x19641a140d788aa 0xd7214ac365052a)) (q (w 0x2045a443838706 0x8ac0538ad88103 0x8ac1728e428a43 0x11e623c8cac8a47) (w 0xeca296c4670d85 0x135a028c3b100a2 0x7f219dc54b0676 0x16ec1de89d71552))))) (q (q (q (q (w 0x1564253845b016e 0x229c4be8991178a 0xd8c08683ea8767 0xef402687068a5f) (w 0xc142a586810dd6 0x12aa298c35b06c2 0x1d1c394826d157a 0xfbc22386810dd6)) (q (w 0x25f44c583b30a6b 0x12ba29bc991114e 0x14dc1be893f0a6a 0x17144c888a712fa) (w 0x14d41de865c8a6b 0x46c297884d12c2 0x28d45ae80d507d6 0x9a447f452f860a))) (q (q (w 0xe0617283808a6b 0x6a4447807701e1 0xf4c0cb453b8ffe 0xf641d8454380f6) (w 0x111c36586d11d4a 0x14022b2c30508b6 0x26bc24e456b8416 0x43419e456d885a)) (q (w 0x68637381a08adf 0x33fa1b5c36b0add 0x36940bf430f861e 0x15d602684e88adf) (w 0xd6453c808505d5 0x36dc15c8df703f2 0xc141b545778456 0x2bd4513817286d7)))) (q (q (q (w 0x137c2ab851c8afb 0x166c12d848d009e 0x1e4c3d281a31756 0xd02246c58b14b6) (w 0xfcc15783590416 0x2bd41db83b904be 0xabe18287270e72 0xae41628b49127d)) (q (w 0x68c04c85a28683 0x14760b888f487e7 0x135c0d183ff07e5 0xffe20d81a487e7) (w 0x2642c6c41f0dbd 0x16460b78a0d136e 0x119c1978551081d 0x165e24e8a5b02de))) (q (q (w 0x12ec25f84c307e5 0xfce24e879314b6 0xeec1de823b05a1 0x166e0b98bc51436) (w 0x111a2cec1351c29 0xb5450b45a3890a 0xb8407885a585ae 0x3c60d4837b07ee)) (q (w 0x16d6095803b1615 0xc143078c010745 0x5341ea80788b8f 0x7bc3ff40798062) (w 0x173c36141ef836e 0x984133865f0836 0x278a133c1e3060a 0x17460f781a916e6)))))) (q (q (q (q (q (w 0x7fc1cd83cf09f1 0x7fe2e881a907f2 0xf1c14887350059 0xbb41738afb021a) (w 0x210c018814d03fe 0x4263ff810903de 0x7be66a8b730411 0x7de095807503ed)) (q (w 0x56c080818704b9 0x1f2c0fb8153030a 0xbb41a5803f0732 0x4060d4810903de) (w 0x61607985430025 0x61e1e78fb70211 0x33720ffc12b16ed 0x55c05e81410b32))) (q (q (w 0x2f607b81270f96 0x65c104c56702cd 0x7ec03a807102ae 0xe4c07b81ff017a) (w 0x77c03c802c817b 0x3c00480130e8a 0x7bc0be80bd16d2 0xb9c08081a90212)) (q (w 0xf3c0c382e11c2a 0x288c0d88afa80f3 0x147c0818344817b 0x3b1405e4101842a) (w 0x1e408481a90696 0x384c05e4187879a 0x1e603c8109030e 0x1e41c983f50792)))) (q (q (q (w 0x284403cc1a90212 0x5400b40bd8212 0x22008c00b0022 0xf60958207007a) (w 0x4240938075002d 0x202a0c3c07911b2 0x6c646c83cb0732 0xe640a9825307e1)) (q (w 0x9d4701814683bf 0x3a40ef801300fe 0x1647b98187002e 0x4240d48191032e) (w 0x16605e807911b2 0x9ac0a3c39917e1 0x42403c88d900b2 0xb745f841918352))) (q (q (w 0xf40c880170286 0x1e446c80590796 0x50e0d48109017a 0x61c0a181b102a5) (w 0x6a402c83cb007a 0x2f403c88d90212 0x159c232853c80b3 0x50c0a380448287)) (q (w 0x61c03c81090352 0x50e0d883f6808b 0x2364174853b15f5 0x1141048154828f) (w 0x236408481a9030e 0x11602c80790022 0xf2c1468f730319 0x23640d480bd007a))))) (q (q (q (q (w 0xfdc084804500f2 0x2f4022803d0796 0x1e408481a911b2 0x6a40a183f8807b) (w 0x11605e80790212 0x5a02cc2ef028d 0x11200bc009001e 0x11603c80bd00b2)) (q (w 0x31741ce81f71835 0xa423540598ad2 0x41a014c15b0a7a 0x16400b802900ea) (w 0x6a42b4839d18ba 0xf407980bd0022 0x4603c88d90212 0x23402cc39512d9))) (q (q (w 0x207c0458e15133a 0x236022896f00f2 0x85c04186750d55 0x6a41fa83f70732) (w 0x11401e80f9017a 0xf3c04680f10022 0x46084807911b2 0x2ad201ecaa70c45)) (q (w 0x1ec09b80090886 0x302004c00b00fa 0x285c0d4803b0dc2 0x116008892d0022) (w 0x2203cc0111259 0x16d40ad815501f2 0x1e40958a170076 0x133400881a9008a)))) (q (q (q (w 0x2a0c4b540098022 0x2141ca88a8808b 0x28c70a80c90572 0x1f40d4803b0182) (w 0x285c266800b0282 0x4449680090022 0xadc12881f88013 0x150401a4083856a)) (q (w 0x183c1ec8734811b 0xf4c1e8800e8147 0x3c60088a16817b 0x3a42083c0a71c29) (w 0x42605385731c62 0xad415b8ea115a1 0x2a1c10580f1014e 0x12dc212810906f2))) (q (q (w 0x116c3f980a7096a 0x44022864f01e2 0x38e0718b228213 0xde407181010299) (w 0x2e41ac86150ca6 0x3cc57f8157007e 0x240d4814b024e 0x1fcc2238729099a)) (q (w 0x11432780f108b6 0xb2095ce150022 0x5341ac82151a3a 0x49c07980e302ae) (w 0x38e70a80090352 0x30c096855d1645 0x31445482b90c3a 0x4ac07180db00e2)))))))) (q (q (q (q (q (w 0x1c5439481091c2a 0x6a44ed84470e66 0x233c26680f10012 0x36a061c011008a) (w 0x105c0208f6b04ea 0x440d484cd0186 0x19aa061c0f10012 0xc5410783bd1732)) (q (w 0x140437e85bb0ef2 0x22a40168269174e 0x1fcc00889db0e66 0x23dc212817108b6) (w 0x233c04e8bad112a 0x159c2b181370916 0x193c70a80090552 0x38e00880c3008a))) (q (q (w 0x22a430e8fa11595 0x1c54071814d042a 0x1140d48e15088e 0x159c2b1813700fa) (w 0x4426680f10552 0xf4400940e38186 0x4ec01f85a50326 0x38c05380c1018a)) (q (w 0x240d4806b01b6 0x159c2b1813700fa 0x30c26680f10552 0x1e4c3d140e38022) (w 0x3a40c7849d0b0a 0x51402e80db01e6 0x4dc03e80e309b2 0x159c26688cf0552)))) (q (q (q (w 0x440d480c30ac6 0x4449680f10012 0x15cc20c8c0280bb 0xd242d88cec8187) (w 0x59c03e83790946 0x158c2b381410376 0x49c06d40e38022 0x109415b853d013e)) (q (w 0xde41a48b990416 0x189c70a80e30186 0xe2430f825f04d2 0x2445485bb08ea) (w 0xaa44678a17099a 0x1fcc4ed8af90c9e 0x4442a804508b6 0x22a202ec07900ba))) (q (q (w 0x17401640798516 0x13345c3816680bb 0x532061c0110552 0x40c09683590e6a) (w 0x9d4227823f0d32 0x105420b8041168a 0x2401680c3139e 0x24b42b48a17099a)) (q (w 0x28ba061c0110352 0x1cd41ac8b930b1e 0x8fc081812d029a 0x13ca071c5690012) (w 0x3cc54a8cf9159e 0x133400480e3024e 0x444968569142e 0x4dc0748f7681c7))))) (q (q (q (q (w 0x49c0798a950a72 0x2e442128d4081e3 0x5da084c5390a7a 0x1fcc084813f017a) (w 0x22a401f85bb08b6 0x2e1c07880db1ed6 0x285c266800901c6 0x24b42b480450552)) (q (w 0x17400881a90186 0x540b3405d805a 0x38e2b38ace8187 0x160c30f84fd1105) (w 0x276c3c98af90b02 0x11d42518627093a 0x342ec88a90912 0x2154467815f0196))) (q (q (w 0x29640578f648213 0x6a4149860f029a 0x2be00883b90012 0x153c3c981631d69) (w 0x183c0a6412b893a 0x11bc0958e1514b2 0x109408480af0946 0xee4467853f10aa)) (q (w 0x57c07480e7196a 0x30c03e818f032e 0x6a428d80e3026e 0x49c00680150022) (w 0x285c079805d152a 0x2be00884cd0022 0x146c2d38c4302cd 0x30e00884cd00ba)))) (q (q (q (w 0x38e060803f0179 0x6a40c781770ae2 0x2405780db00e2 0x30c0088a17099a) (w 0xe84261805881cf 0x21405e8e1505e2 0x32406082b9050a 0xd442a81a9027e)) (q (w 0x2bc06d807100ba 0x39c07b8a170012 0x56a02cc011099a 0x2f401f80c904a2) (w 0x36c03881a900b2 0x133450b8009015e 0xa3c7bd40598022 0xfc020800f026e))) (q (q (w 0x19142b880c1018a 0x39c07b80f900b2 0x285c06d80710186 0x6a428d85a7099a) (w 0x3e05780090022 0x19140cb8571029d 0x59c50b84cd0352 0x36c03882a90ace)) (w 0x285c2668009015e 0x1fc011001e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150666050926625734753),(1,1805962143481282566),(4,14429511713),(7,118761685458977),(8,14429986849),(9,98967590600851),(11,6641602578040122114081),(13,3568508561317665567577431767834423961730596874),(20,576945348234175100076168495248),(21,16175046689),(22,114),(23,292764765795909654),(24,1581239),(25,1941675),(26,127008090284239),(27,113811735502881),(28,126450817302566),(30,1085464275340427320),(31,118210117705761),(33,1117025214175748296),(34,126456722931745),(36,136905305563302),(40,172627352502283),(43,119309226369078),(45,16644964442),(48,1558361476728315983),(51,10552654608430621532182),(52,127005874454574),(53,113813211979915),(54,16712081601),(55,1288142749568458784),(57,1966170),(58,106113409409163),(59,1085473624411078809),(60,12766011640168747491361),(64,1121528813870317743),(65,833264898855452814),(68,85769021300769),(69,12953444448),(70,127008023109721),(72,481941788668846094),(78,1035928528602734689),(81,4243043901167760523286),(85,517972784711065626),(87,118207768846369),(89,136905372663886),(91,35737886392352),(93,136903090692231),(95,1288079526509010966),(99,4464621029226963460152),(102,13651410333456642342999),(103,517963990832963606),(106,1753174),(107,247616118444861385610975330310),(108,279804675603032996262539829282),(109,864771402066083873),(110,164713947582160563927398367292871430914080),(113,467989697675625098690767716491),(114,1085473624813707417),(117,1288072925882269703),(118,56825306493165181198278796),(119,56826191963904516446953612),(120,36558151416934245607417879290962927761),(122,517944196871700502),(125,1414193508469940250),(126,7932973750639742083210),(127,544757697290793403921059741836),(128,7261870225915882372859095769604143),(131,113809185431598),(136,12765561280205808680975),(137,16174653495),(140,1396163716931960851),(145,62567150450249943745183770),(151,19109863487005265641663488428377161762),(152,118209782341767),(154,43433863675930),(155,116561924391106),(156,11806425149670160793647),(158,100065759412247),(160,977399330331181209),(164,1121515618656944322),(165,7637816817918155997217),(166,12214255649),(172,9187564034978701901902),(174,1121515617918664857),(178,14362787926),(179,121509458231453),(181,2332729673507765141262236760932374),(183,1288079526508888075),(185,11806461178467179749408),(186,103367400792108542871592982),(187,8117414157133615890578),(188,247723820377620494),(189,864774697446400064),(191,13825064987),(192,101167352037523),(193,65288488220254285113467015),(194,544748025146276650297196699793),(196,1080969471202172961),(197,932341341610098830),(201,8117414157133615825034),(202,810744701695393960),(204,47834259308566),(208,227051298832406),(209,157232310468622),(210,14315123814493904920648),(211,157231907782670),(213,828762940776906778),(214,104576326557677773400432651),(217,616528899539132577154924429334),(218,869293696008708238),(220,62126769504273),(223,3858193635121068443402515334027711944998404102),(224,2332724721747608004249687077175328),(225,36574175444400187866800160),(226,1558295504352829451),(227,1035927977571672118),(229,810744151738220686),(230,9002934455858055454877),(234,69520318695538267999698986),(236,104584702257691367991533587),(237,58034933374622454298820744),(243,1612415116274950179),(244,7158165463545855164550),(245,1121522765616767180),(246,6937391256114866212516770131591240),(250,14905419600110310195234),(253,873797843311214726),(254,33801217360022313011377338762068873468206637219874),(256,98967590600871),(257,67133519155187911042231414372339908647),(258,9187564034428946186434),(269,8892375600152152965314),(270,10847144907794660253702),(271,10847144912192706764806),(272,869290946961055897),(273,1121523315976298665),(274,886437612163876186140134916160),(275,927841588460568591),(278,61146921975065661993044060364001869858),(279,52174531574135881825911141957540126766),(280,8523413693780991590574),(281,75264524642109965081100456),(282,1288143306437689370),(283,9187564022332237602950),(284,886434588447329560670866243631),(287,8486470661086043586694),(289,175926222979101),(291,9187564043223227007144),(292,1035933475196633138),(293,517972787999858726),(294,517967839459205205),(295,1121528264047124661),(298,1612345298024849481),(299,71952335094392443473864382451326074903),(300,1441187618644951072),(301,1585320401323098144),(305,1277979),(307,61479127524809651412527141993708666886),(311,10994736874783114616842),(312,36574286156377732552253472),(313,8523359630242349793303),(316,767611684168065468537604784168),(318,1639370192847233067),(322,810745251450986635),(324,517972786523054127),(325,1558304301049856079),(330,7626953570371634206016490975977494),(331,7637438494102201303062),(335,1693419987324829752),(340,13087801377),(341,534848433988481306033139097735),(343,129362183934707522983092250),(344,792729752825872427),(350,9187564022881792008337),(353,1693419988130267192),(355,1657386792527921200),(357,11806461178465904492561),(359,61484056442545548688442607980019204146),(360,2271877479334687806636249575604240),(367,684599923609698330),(373,2398328957551801221134),(378,172627688046621),(380,203417369329699),(384,5276061569846257909782),(388,11289920813158069854226),(390,511804786755282129721090455014657052999714),(391,1040432131384664214),(393,3813563557349565451057300626683036591835922438),(395,112443752355270242096283730),(398,97311141593120),(400,58337164568263999306809366),(401,8523328116590300037175),(403,2028481147634191950828891317288966),(404,100059182268430),(405,12147884065),(406,104579721240502737086144538),(407,2028481148239097785172451578347543),(408,138851324337674628005423502894393509134346),(410,118211393020039),(412,2028456387322359838346022978994186),(413,270247317414871066),(414,2066283061724913549334),(416,75264155594557128492589103),(420,108203325485551235583762470),(421,869298093518168209),(422,9150512907648506642489),(424,136903627563161),(427,9187518998982964994201),(430,2147663886),(435,123314123386406114666217497),(437,4464630010033576558617),(440,1540297598853333017),(444,131954281152545),(445,869290946692645017),(446,8855477611153751400601),(447,1745010702),(448,797233351043711040),(449,396364601266274326),(451,51509958133631061579194132508990128138),(453,100065759461408),(454,53332488683552),(463,1288055334098911249),(465,30790016974870),(466,2170465435245549053231000375803922),(471,1080927140004552803),(473,594245979606831031550730436640),(480,29319845736440270149648410),(495,3506368),(496,172636009545770),(497,48384350666807),(498,792372901440317208643156271118),(499,777484682131209767372270600242),(500,292759817054060569),(501,72539792432448651961565206),(502,75264524642109967430238414),(503,413),(505,2332724721747607963699695761752090),(509,901329760518984575620118863948),(510,869298093786603665),(511,2028481148843671343907465085403142),(512,1787947744971800582),(513,1823976541990764550),(514,13893132430),(515,11806425149670160719904),(516,1841990940500246534),(517,63779392602162),(518,1824012830304206920),(519,1747451636638908488),(520,1837523629186318408),(521,896338109278166472930401714218),(525,1751918947952836614),(527,1769933346462318598),(528,224852409802758),(529,930967483754975380807849967688),(531,1121523315976626377),(535,255045873156951779398740230154),(536,131955220553755),(538,12027664488512367419398),(539,12027736546106405347334),(540,411077715827796721407849408258558233034758),(541,1117019163707097185),(542,1121523315976560841),(543,931039717331005828323848421448),(544,1121523315238314134),(547,432),(548,1121523315305160857),(549,1040450275608289415),(550,127008761110697),(552,1035945575932575944),(553,2332724718724998253256490438705158),(556,1823983689890152463),(557,420),(559,1288142746280001558),(561,9187559539076192723097),(563,1751930493898776586),(564,213857293524998),(566,113811735830663),(569,1824007879146037254),(572,1630361895557521419),(574,12175256455500821782538),(575,12175328513094859710474),(576,12175328519691929477130),(578,1072086299564922611997169942542),(579,416),(582,4783674560860089318632130621110426024649310214),(586,199018786078797),(588,13892944043),(589,33853944821344630030352390),(590,428),(591,12282200097),(592,2170465433734391747183118066597906),(595,424),(597,16616668440122389751175401861950816262),(598,3355787290),(599,30226060368693591047159840),(601,69521241478653300758921350),(608,15052993577442018517068),(614,12886179873),(616,450413295158181917),(617,14352854937533304455185),(619,2147696662),(624,4243215057748501389391),(628,193132550029904561722414415878),(629,12470404365078758055954),(630,53171148233302504850202539672243216390),(631,846853145309220564801958363154),(632,199018785882147),(634,869298643206905910),(635,14228807826),(637,50032745381907),(640,517972787932479526),(641,96768768704647),(642,16443138194),(643,199017712181283),(644,136905372786883),(645,1040449725315334290),(647,11142108166489272180750),(648,172630640795674),(649,7083842484671680348174),(650,6715398548337994235930),(651,1121523314298642585),(652,1288072927291588630),(654,12885426203),(656,8892371088853662294161),(657,1085494516071653521),(658,1540279456911474758),(659,1540279456911474710),(660,1540279456911376406),(661,1540340479806816278),(662,247604632505755320172889169930),(663,72539792432453599831187488),(664,19109802622441666067862917694374543386),(666,105557411618859),(667,326709289881734171750388352207558719782918),(677,4026941466),(681,58827899027503),(682,1121528812863611072),(684,35738154827808),(685,517972787932512298),(687,26391433527334),(690,4243043901168364560406),(693,752164366870962246),(694,463918595677175822),(695,927820694585819163),(697,1117025214578606280),(698,193132550362018013742803050502),(699,571983613147718156169251127322),(700,8892371099301170503862),(702,36574249087246450550898714),(703,118211392749703),(705,1558295504352788506),(710,212942008510136900825406062598),(712,5800994477726347630950192597106706),(715,164713282907300588285135744695686408699927),(717,3568541202006726980070526003906363196805742608),(718,95662813478938),(719,157236672569366),(720,465523393786755840861655188370248951742470),(721,30225543783293934528364558),(724,436899747497435168),(725,43433863675926),(727,14497276099),(729,463901001410535438),(731,53332421484570),(734,194620672491619),(735,4026875930),(736,11806208971389213605905),(737,111834013960417611940257874),(738,227),(739,7121163851617876000790),(762,616567892931419408538531381442),(764,8486466157489234174016),(766,13282160193960348811304),(771,132506654679185),(775,63225945579546),(782,11142315362309238030383),(791,6107168790),(794,571983612963129057768741535770),(798,463901001343385614),(801,50583642456090),(804,113259361599510),(807,136352327729185),(811,517964540790104090),(814,35738154893344),(821,33853944681719847509622818),(825,508942496047685664),(830,12802585385937366868023),(831,9187564043226314096814),(832,63225609928730),(834,50031470313497),(835,463919145969901590),(843,1121530463204606041),(848,58830449360938),(852,8486020247244350545962),(855,544997684231733304),(857,126458401448087),(859,792351447766887042228163149856),(860,36574175444400737622622240),(862,113256879095883),(865,14315123789751604543522),(868,15089887040847405711394),(869,3449143),(870,14362001441),(872,3547451),(873,48384350666774),(874,8117436673482283974801),(875,58827227914266),(876,111829881547431942942285874),(878,927794305971216410),(881,3514649),(882,157240632016910),(883,3383583),(885,6107168782),(888,3547423),(891,14647165183078376472610),(892,14794739135668052885538),(893,96723216019022085041291296),(894,58827899002906),(902,2398346971950981840922),(904,74961887183172657987985472),(906,3547439),(908,311),(911,3383607),(914,100059182391339),(916,3547447),(918,63225677144102),(920,103916131229862),(921,3416379),(925,13208332681418425950255),(928,1288079526509010976),(934,3547457),(935,3187015),(937,3219805),(942,3285353),(945,3187019),(947,3318091),(951,3514703),(956,517973337956999210),(959,3449175),(960,75264524574524632911257745),(962,9150666030035837517881),(963,8486430078658799058986),(964,136345482371159),(967,1396179112242372646),(968,136904768463029),(969,3514715),(978,3514721),(979,8855405529915917942896),(994,8486322025807343861928),(995,157232310493206),(1000,508942495779250208),(1002,80273610948714),(1004,3481969),(1010,1288077325875019802),(1016,3449209),(1017,3449191),(1018,7896138818633998917771),(1020,2028466291749516060052333485178886),(1022,34759864332729215900639257),(1026,113812943519879),(1053,106115020226720),(1055,828762948696719399),(1066,113262583201825),(1083,12618090910408166268998),(1091,127008023109647),(1093,105560230600737),(1095,1085473624679514269),(1097,80273610948698),(1099,132504104575136),(1101,53330676514872),(1102,3210102802479558344718),(1108,12885770273),(1118,136905372786861),(1125,819734304602726454),(1127,12885639201),(1174,12886147105),(1176,12618036865563303231567),(1187,648567828727078959),(1188,24832032869),(1190,104579684274942151886290970),(1238,113257281831009),(1241,1035913683047817277),(1243,157236269940758),(1244,10552654568846659166230),(1246,108208048162776981355307078),(1247,1121528264047395029),(1250,15435874331),(1252,3088695),(1257,1080990364070625377),(1259,3481959),(1261,3408064),(1263,544999334170386520),(1267,157240632016918),(1270,11142297321521979711530),(1272,13355929156955451023407),(1274,11806425149669892284448),(1276,16107815002),(1280,1080969474155085885),(1282,13892116495),(1286,157236269940750),(1287,1288082825849348110),(1290,1360145914559586318),(1291,12886081569),(1293,11437526296992653131814),(1296,1771099123350495248398),(1301,1044962122311065775),(1303,1121523864993988761),(1305,101167352111273),(1306,16107044891),(1307,29319845722916825407553568),(1314,3481903),(1318,131954281414720),(1321,1035927976699158551),(1322,106114617548960),(1325,3514655),(1326,1121530462063755417),(1327,1116998272918749241),(1328,7932924192900087103622),(1329,14430003350),(1330,1085473625686343855),(1331,3416411),(1332,11142342363015744405542),(1333,127008023109774),(1337,16174915760),(1340,1040432130981970062),(1341,13892698187),(1342,1035891143059628115),(1349,126451555524704),(1355,126454307012635),(1360,9187564032778806100141),(1361,9187577558973267247304),(1362,127007485730951),(1364,3449203),(1366,7084382987553988771984),(1368,1695939),(1369,1035927975893524519),(1372,1414189110893363247),(1379,3416435),(1380,116010759012502),(1381,1360145914492403726),(1382,1288082275288080416),(1388,1085463728604979342),(1390,927820695659618382),(1393,65590129361330985631858828),(1400,103915594293390),(1402,1414193508939915290),(1404,3416427),(1405,98967590600800),(1409,1504245711217672239),(1416,7121235930108675588232),(1417,927847086824210493),(1422,1035933475129811008),(1423,864774697379110967),(1424,12214255643),(1429,14832722075),(1432,118211594494102),(1434,864750508660351040),(1435,128103306305670),(1440,916185041101089603360561643547),(1442,118761685942470),(1443,109412682498185),(1444,136905372786864),(1445,869298094524833945),(1447,72846377850447738093035693),(1448,1040449725517127830),(1450,262466865186225991416331452422),(1452,1819518574713471015),(1458,1085494518957400233),(1462,1035925232752582790),(1463,106115221422237),(1464,1040449725516931207),(1468,106115221397657),(1469,3514711),(1470,103371053648268698405306390),(1474,118761685926023),(1475,136903627759817),(1476,13651113095330674720818),(1477,1035926881885814886),(1478,702645112874147868),(1479,1121523313090437255),(1483,1558304301049856011),(1484,13208413754460270772294),(1487,1121523315976364201),(1489,55315034689386229911437448),(1490,1121530463808970968),(1491,1414189112973738031),(1492,1612345298024603689),(1493,190221686366282),(1497,1396163716999209010),(1502,1288072926284955665),(1503,96718234826095207838384153),(1506,544971292731113504),(1507,1288077325875019790),(1512,1558308699096408138),(1519,1558357079218675799),(1522,1080977172481187894),(1525,100617059221639),(1530,1666466560019808338),(1539,136904701403248),(1541,8486479672687170011270),(1544,3579078226248617820189),(1556,869298093920854161),(1559,1085473625417654417),(1560,1085473625417687185),(1563,1630361895557636173),(1565,127008761258150),(1569,127008090284233),(1570,118761684885527),(1572,1666395641519685651),(1574,132506990420113),(1584,136904768413877),(1586,792713258406576143),(1591,1121523315305275561),(1599,1044962122311327951),(1603,13893156879),(1611,4464621008333423632416),(1617,1288079527045947424),(1619,1288108665379086368),(1620,113812742193227),(1621,12765628834750780792858),(1623,1288108661419540502),(1624,14564352146),(1626,1040449725315375251),(1628,117269494144196338226946082),(1630,901329760518984575618105368620),(1632,122105197422654854925770786),(1634,136905372278929),(1635,1396163716999208998),(1637,262466865186225991416331493382),(1638,96218408665226),(1639,1044962122311000233),(1640,869287647553724561),(1641,106115020095641),(1642,106115020071065),(1643,28723388481),(1650,1288072927291637782),(1652,8006855301971831169081),(1654,96218677100583),(1656,1121523865061097589),(1660,8486470663288824971398),(1663,1040432681274695830),(1670,1040455773166624934),(1678,1396179110161997862),(1681,977399330801049742),(1682,29922832695026112912244742),(1687,8486452642841458229398),(1692,1121528813870399654),(1694,6040182827),(1699,136905372827849),(1705,105560700215360),(1707,8597218666330316988586),(1709,1540279456911474743),(1711,131955221332032),(1714,1080990368231374945),(1717,927847080649941007),(1723,864790096045736000),(1729,864770299802542144),(1730,8523413693231168536710),(1735,869298093987987513),(1737,131955220553818),(1738,1121515066753458342),(1739,968375087236817043),(1740,157232310493198),(1741,224308023312483),(1742,1080977173152276544),(1743,16107815056),(1744,131948509667345),(1747,927825093706129432),(1749,684626315781611544),(1750,2028466291749516073564784185065478),(1754,12416573609),(1761,1121526065158389941),(1765,1630362445917470767),(1769,117657945956491),(1770,9003074067446503940253),(1775,11142090152090762821673),(1776,12618090910408166268950),(1778,1121528813870317781),(1782,411078048925822023393198867443441444667426),(1787,101167352152230),(1788,1040455772025577647),(1790,113813144846474),(1799,15827824379233628250182),(1802,1425454),(1805,12765664862997775466522),(1815,130303940485286),(1819,224308023345251),(1821,8486470661086043488339),(1825,132502963740838),(1842,13355924648408021327914),(1848,7637744776267170939016),(1857,74962256293718160435437736),(1871,1040432681274720431),(1874,1396179110161997846),(1877,98967590600810),(1879,927840490828922958),(1882,113256140496911),(1884,106115490054177),(1909,13892149263),(1913,8523413693231168536719),(1916,1121530463808970936),(1922,891425031574052344718489354278),(1923,11437526291494759424041),(1926,262471398731836522570574807046),(1933,767614100285683728870908674075),(1934,112443752355270242096021554),(1935,10884029392041627942946),(1938,224307486441571),(1943,549957784193497929607120731413282958934050),(1947,262474119626695491017844785186),(1950,503637843795665278203456558679590902759458),(1951,12618469225971206258775),(1962,1121528813870317752),(1975,4381530368342877992106098368331910),(1976,55919313131750608111542412),(1978,963870385950048399),(1985,65288783476248604570755222),(1989,13208954221050171277350),(1991,113643491624268673533354039),(1997,13651108582384393183287),(2002,136905372786893),(2011,869298093987930257),(2012,131948911910955),(2029,16643981339),(2030,136903694672053),(2031,103916198355110),(2033,1121502421430018193),(2036,7600869300870537158753),(2042,869295894763380881),(2043,869298643206905946),(2050,1085494518219399344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387161 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10615481670999 0x128c31389f11151 0x1c44ed8af90082 0x215470a8a17099a) (w 0x233c0a58063013e 0xaa42b18567026e 0x285c00480af01b6 0xfc0718011001e)) (q (w 0x133450b80db00e2 0x2400881a9015e 0x168a004c011125a 0x348c29f400f858a) (w 0x334475540118a7a 0x222c0d483c70796 0xe4c75c888a807f 0xfc1a5807b1d56))) (q (q (w 0x3dd457140419116 0x12cc19184b680b3 0x1640a9803b0172 0xee595803111ca) (w 0x3fd401882ab1edd 0x150401d89ac80b3 0x2644076819700b2 0xfc475582f301ee)) (q (w 0xd2c00481a91fea 0xee020888b007e 0x1f5202cc1511621 0x164062818300be) (w 0xb9c02081a901da 0xd2c01d83931d56 0xb9c7b8888b007e 0x6a401d83931d56)))) (q (q (q (w 0x104445803f0696 0xe4c1fe8eaa8077 0x33c01640598696 0x47c02c81570a82) (w 0x3cc07680e112be 0x6a401f80410076 0xc447280090d9a 0x6dc425403b9116)) (q (w 0x2d2c425403b8076 0x222c01d88250392 0x3aac03b8da0807f 0x212c01f83c70796) (w 0x20940d4888b0392 0x223c6d0403f8076 0xfc1cc83931d56 0xec41281c91096))) (q (q (w 0xee044888b0352 0xfe26b8c450c85 0x1f1c3ea807510dd 0x14e45c28103024e) (w 0x296c182840b09b2 0x2974332802d093a 0x239401d8569073a 0x1d43ea40418062)) (q (w 0x16629c8b85024e 0x1b0c3848f0704dd 0x1341e184670806 0x454340860f01f6) (w 0x167c6cc81610236 0x40479b405d860a 0x29544c88e151e0e 0x3aac3348277112e))))) (q (q (q (q (w 0xe641c9840b0cc6 0x1645bc84d906b2 0xc1402e886f03a6 0x239401d89791146) (w 0x1b4439486f10062 0x2b1c0208995088e 0x16622d87f3090e 0x46c08a848d12bd)) (q (w 0x21bc0b082af0642 0x25e445182e301ca 0x265401888e50076 0x1d94240405f8082) (w 0x5b4198811b0802 0x26c2d5832f02d2 0x3854118893d026a 0xec4bc88a300be))) (q (q (w 0x171428d803111ca 0x1640a0848b0a82 0x26b202fc5d91246 0x17c2e2899106fa) (w 0x504020804280bf 0x17c02c85671246 0x2dbc02e886e80c7 0x1b4426a882503ae)) (q (w 0x111c1ac86f10e52 0x262403189910d5e 0xec4bc88a300be 0x1044ca803111ca) (w 0x1942020c0590a82 0x10401640338066 0x18bc25d85968083 0x47c01d862e80b3)))) (q (q (q (w 0xc44728041129e 0x1d3c21b404192be 0x264210405d881e 0x355c5a7849880bf) (w 0xec34240638ca6 0x257c47280411096 0x194c4c840418062 0xae416185ed0c8e)) (q (w 0x85401a898880eb 0x132c25d82d1127a 0x364396823b01ba 0x9fc03a86790cd2) (w 0x23fc37d894f0cba 0x228c02085490aa2 0x1fbc3a3833712f2 0x1d62a0867707de))) (q (q (w 0x1de00f80210a01 0x385203dc2411bbd 0x37844b2408985b2 0x6e025801a815f) (w 0x95205cc3bd1bd9 0x2f66d684091c6e 0x1b2c3bf82950a4d 0x70470740c18fe2)) (q (w 0x124c18940c399ae 0x2dec22a80210096 0x1b4c26b835d071a 0x22444ac8957093a) (w 0x222406b40c5819e 0x841c1838d126e 0x149c26b835d0096 0x6a025c49d16f6)))))) (q (q (q (q (q (w 0x2c7c3718a5b0e8e 0x12741f784d706ba 0x22444ac88f511b6 0x24d402585288037) (w 0x12e24e868716f6 0x12e02583831275 0x11540f6874f0349 0x12741c68b7b10ee)) (q (w 0x106020896c8193 0x15b206bcb970835 0x114c04a81a300a6 0x1dfc24984bf1262) (w 0x116c1c6811d0de2 0x1c12029c687088e 0x255a06cc21d0806 0x332c0d140db82e2))) (q (q (w 0x1e4c52d85b71c36 0xf5c11740dd893a 0xdfa071cea501c3 0x1c0c20f809502da) (w 0x3a941a38369043a 0x39e2238729060a 0x2ba074c3971f05 0x1dfc5be877f0182)) (q (w 0x3062268e82815f 0x17b414f89c91a39 0x47c07184ae81db 0x22544b3893511ba) (w 0x1ca4243873311ee 0x135427440e3888e 0x45c08e840881e7 0x3240b585b70982)))) (q (q (q (w 0x3dc3c98b9681ef 0x79c02940f9893a 0x3e207dc45b0fe6 0x257453e898902e2) (w 0x47406b40f9913e 0x138c2d481a5022e 0x1e240338995115e 0x19e06a85470a92)) (q (w 0x257c45180c311fd 0x229c061896081af 0x2d641a441019202 0x103408080c713be) (w 0x35c2dd824d04aa 0xe34249845b0fe6 0x78c0f082a6818f 0x3dc0d686ea8213))) (q (q (w 0x12743c988dd1642 0x138c2438ac705f2 0x1f940b580da824f 0x252417c8127023e) (w 0x12742438a5b158e 0x5a093c16509c6 0x1f944a640178026 0x4b614381948257)) (q (w 0x18d43a381030341 0x219c4b783bf0d6e 0x4fe0418cfe8277 0x4fa0a0cf1f04f1) (w 0x236a09fc22b061e 0x237c43d885909a2 0x21409f414391ba 0x296c26b81a30206))))) (q (q (q (q (w 0x51e0b88145893a 0x51c26285231039 0xcba0a7c14501b6 0x261447581518b5a) (w 0x2394030853882a7 0xfec4bc406180ae 0x119c2cb87cd0b92 0x54c25f806102ab)) (q (w 0x68c0b784bb0222 0x135c081849d14b6 0xc142cd41578a0e 0x259c47b897311ba) (w 0x4ac28380d502ae 0x129431d8171177a 0x296c4ed8af914ce 0x111c394874d093a))) (q (q (w 0x166a0abc14f0532 0x236c182815b898a 0x25644ab88f512ca 0x18ec0a781571122) (w 0xa6422387290e9a 0x1e62718078829f 0x53c00486cd119e 0x1baa0a7c9db14ce)) (q (w 0x53c70a81578136 0x2403c86cc82bf 0x1e64ed8a6702be 0x199c1dd8271043d) (w 0x104465c87030bfa 0x102420d841f0f82 0x2c0a011c2bf0046 0x1d9c2018481004a)))) (q (q (q (w 0x2b2c15383ad1e5e 0x5a415f82bb0046 0x4d422f83e502da 0x23d44b284bf0976) (w 0x1e44ac8957119e 0x53c70a809b0212 0x296c3b7874d0e2a 0x276c24e8447158e)) (q (w 0xb4252863b0bb2 0x11d427d841a8047 0x5bc46f88e5081e 0x12fc0aa849d14b6) (w 0x12ec08881530b0e 0x26426b816f0a0e 0x9624e8a5b0346 0x45c70d82f91e19))) (q (q (w 0x29ac06a84e30cae 0x2b1c0428093012e 0x276c31786eb0f26 0x2da03cc171093a) (w 0x11640fa8cc106ea 0x1bf418382ff077a 0x1bac70a86d1174e 0x250c49e8145088e)) (q (w 0x23c449b888902fe 0x29ec70d414f8046 0x54e0428a6b01aa 0x5c44ed86eb14ce) (w 0x9b4255414f829e 0x347408d83bd0476 0x1bac2be8bc50d02 0x24f446b834d0c5e))))))) (q (q (q (q (q (q (w 0x24dc444817f1286 0x556223872911e2 0x17142ec8579024d 0x53e011814f02aa) (w 0x1baa046c08d01a9 0x62c53c415f910e 0x3cfc25841638456 0xc2422c871c82d7)) (q (w 0x53e0a7802c8307 0x1fd415c83011999 0xae480241879c86 0x111c13487150542) (w 0x34346fc820b1c2a 0x62e22285c512be 0xd641858273030d 0x224c16c81810026))) (q (q (w 0x30ec0b180a91c86 0x8ac23685c516ca 0x21456540138316 0x58e2f584b70416) (w 0xbec3a982f50b25 0x82c10f83530e06 0xd641b78375074a 0xf20c3c269066e)) (q (w 0x149426e8187063a 0x45c08e8163084a 0xe3406284930206 0x2dec3c9895700ce) (w 0xf7c38a86f10da2 0x38542e2895f088e 0x17640c580d50026 0x259447a89591122)))) (q (q (q (w 0xb4011814f1266 0x150410580ec8027 0x3b601a8d0d18fe 0x1e247c7845d0619) (w 0x25941b2889112ae 0x1fbc0b98259077a 0x3545d9871f0e8e 0x18ec2ec85c501da)) (q (w 0x25941b280231266 0x4c46d830511ea 0x2852009c02d029e 0x1c541ed85831dd6) (w 0x127422386fd0f26 0x148470a80db1152 0x138c50b802310aa 0x6f400486cd119e))) (q (q (w 0x2d40c940ed8026 0x4940c283b91746 0x48c0a580a10dfa 0xac47b85491116) (w 0x2a940d48607125a 0x1b3427185211c2a 0x3b428e89050012 0x215424f8a17119e)) (q (w 0x28601680130046 0x53408f80db0145 0x6f400486cd0142 0x109444e40b58026) (w 0x11bc25a84b1010a 0x1474482867d1c36 0x215446784e3016a 0x2840a6811f0046))))) (q (q (q (q (w 0xb400980090d9a 0x8e0a28e148027 0x5c42ce85c50181 0x9a423f84fa8143) (w 0x1b0c6f6858d0ec6 0xdd41de871501ee 0x24c04b837706de 0x19cc31784470b6e)) (q (w 0x3854162800f0fa2 0x24dc4448943028e 0xcdc2ec80a1127e 0x4d401140a182e2) (w 0x5c405089350047 0x14b2050c01313f2 0xef41dd804d059a 0x12b425786eb0c5e))) (q (q (w 0x23ac4cc83050a96 0x2d60b88985115e 0x16602c8557065d 0x3c427b850d02ed) (w 0x3b60e885391886 0x25f43c2805907d5 0x4c05a88e7114e 0x3b456e40b58986)) (q (w 0x15040818c4302ce 0x20f41dc8b1301aa 0x15f40e186b9067a 0x235c1a6830506d6) (w 0x2d449f89091286 0x2d600980a102e2 0x2f1404a82cd0955 0xcf41de811b0dd6)))) (q (q (q (w 0x25cc4b783050afa 0x237452f889512ce 0x4c0b880b5126a 0xee407640a18142) (w 0x4c05089f8816b 0x29ac07b80d48143 0x51470a80850126 0x5c425285d90dd6)) (q (w 0x2614457897301e3 0x229c4be80f081ef 0x7946f6412392de 0xef44a486d704d2) (w 0x29ac162807906de 0x21470a89f5080e 0x5143a68715158e 0x176422389db0dd6))) (q (q (w 0x48c0b88337094a 0x1e6050801301ee 0x16e03c801300b5 0x49a03cc0850dd5) (w 0x28425285d902be 0x23435c40f780b6 0x255c46d81c306ca 0x4c07b896512c2)) (q (w 0x54a02dc05b0142 0x5c424e86eb0f26 0x16c0098378811b 0xa94081883e8143) (w 0x3a7c70a8eb50a32 0xf641ee854b05f6 0x1bc438a81bd06b2 0xce40cc40f7888e)))))) (q (q (q (q (q (w 0x16e42e1824d0206 0x48e00486cd0182 0xe9c2048f250cc5 0x146409c82a3023a) (w 0x48c70a8eb5058a 0x225436685d901ee 0x1c543a681bd12ce 0x3de00484470de2)) (q (w 0x3dc0a6811f0145 0x160c14581c508e2 0x2dec3c98ac703b2 0x12744ed86570de2) (w 0x233c06d84e3088e 0x6f4366801310aa 0x286050805b0012 0x1e5c010804f0835))) (q (q (w 0x16541838199034e 0x170c12686630206 0x111c37880c10b72 0x1e4c2c1848f05f2) (w 0x5c432b84e3093a 0x842a2805c8147 0x66406781a708ae 0x123c22386f10a32)) (q (w 0x138c24e87930b06 0xc940bb40218cae 0x6041a78df71fbe 0xa8c02a8b5480bb) (w 0x67408e8117142a 0x123c70a82c50042 0x1e4c56385830146 0x12744ed86570e2a)))) (q (q (q (w 0x6bc0de85d9088e 0x129400486cd09c6 0x25bc4b388950c9e 0x14ac25c4021837a) (w 0x38542378b7b014e 0x3a9407a85830e4e 0x53452f811f0cfa 0x285c06d84e30042)) (q (w 0x1b34009864f119e 0x28402d8009037a 0x234402c88f68043 0x21fc478862f0046) (w 0x23428e88f511f2 0x131c0e7405591ea 0x2fc08e80030de6 0x76426184e3038a))) (q (q (w 0x1b343c984470de2 0x16624e8b7b0012 0x53408f80eb01cd 0x7641b8805900d2) (w 0x12743788b7b0f26 0x21fc2ec88f1088e 0x2436684e30a3a 0x154266817d11ea)) (q (w 0x23dc2a4816a80b3 0x11bc00486cd120a 0xf7c5bd87931c36 0x15400486cd0a3a) (w 0x4c480805911ea 0x1032009c021120a 0xb2010c1f50b0e 0x173416340138026))))) (q (q (q (q (w 0x9a46f640558b96 0x374c39880ee80b3 0x4fc142806500e2 0x8ac15a8ccd14f2) (w 0x100c384405b814e 0x199c624406584de 0x106c20884d701a6 0x2b1c36186c908d2)) (q (w 0x133c04b8093077a 0x276c1b783750992 0x1a63e8800f0ce6 0xb3404a80990955) (w 0x1c6257835d0592 0x24fa046c5331591 0x1a649b888900d2 0x259c4b78eb5001d))) (q (q (w 0x9941d840a1912a 0x29e0c081e88147 0x90a05fc3b90df9 0x1d1c0b083bf0676) (w 0x29a445340c187de 0x17c26b40cf83c2 0x454204405f86ba 0xd1a02fc05f0236)) (q (w 0x26c00740d3875a 0x261445789431332 0x4242348cb8801f 0x255a075c1a307ca) (w 0x1af470d40ef8dba 0x134443740f792ae 0x4264af896d1146 0x1d040818beb1c29)))) (q (q (q (w 0x24f44ca862f013a 0x127452d895f12da 0x496098809c8247 0x117c4b289571c2a) (w 0x2fac697413f936e 0x51629e85390876 0x5144ab828b1269 0x12743c9853909b2)) (q (w 0x189c3548786828b 0x385459882690ae6 0x10ec0038beb1962 0x187c04c849a800f) (w 0x30dc3758e6509f6 0x36c35e893501de 0x5140038a8b12ae 0x18ec091813f0206))) (q (q (w 0x1e22003c49d14b6 0x127452d804b136e 0x115417c83fe8097 0x1bac43b84e30126) (w 0x116c554849d16f6 0x14c499413f871a 0x385409f889112ba 0x296c033843b17d6)) (q (w 0x2aa44a4849d0f26 0x45c08e810308b6 0x12e00980d50096 0x48c02580db01ed) (w 0x354009849d0f26 0x4c4ed8af9000e 0x235c5908024800f 0x2be400388db11ba)))))))) (q (q (q (q (q (q (q (w 0x18ec24e89db0f26 0x1e4c0b88024800f 0x56c4b24025893a 0xcdc012889112b2) (w 0x116c36583ef0e8e 0x554499404b860a 0x257c04d80908247 0xcdc012804b12ba)) (q (w 0x2b345de859a804b 0x36c44a896712e6 0xcdc1828123004a 0x127452d83ef0e8e) (w 0x276c57c845b0d96 0x18ec00380258026 0x187c27d849a800f 0x18bc375801d0d42))) (q (q (w 0x21457c8a7b0097 0x16ec048c9db0b6e 0x263c4ca81710dd6 0x51631d801312ca) (w 0x1440280431bf9 0x28344a38512800b 0x296c0028085014a 0x2742368e1507be)) (q (w 0x160038013028a 0x187c5d584970095 0x21457c8a7b0087 0x127437589db0f26) (w 0x18ec545895712da 0x71c04883288097 0x1446d8b2111ca 0x1c31d80130096)))) (q (q (q (w 0x2141588e14800b 0x5c43758ba70d02 0x12e22386d1060a 0x2e242dd8679059d) (w 0x150403a804b12ba 0x286c01e80d50416 0x2aa415c8103023e 0x2f1401786cb0fe6)) (q (w 0x5141b2830508b6 0xf600280070026 0x1d1c25582cb09d1 0x1dc08a826504da) (w 0x18bc34080ab07de 0x259c4b9896b0dd6 0x255c06d896d112a 0x12940098005007a))) (q (q (w 0x2fac0004005800e 0x26e44758e150206 0x1e24e8a5b001e 0x3e218813500d1) (w 0x40426188890185 0x3544a485491b26 0x1b0a01ec45b1552 0x12e0b8846912b2)) (q (w 0x2f4408b848f1995 0x3852034c01d0cae 0x1c01e8125001e 0x1e0028013066e) (w 0x130c002802511cd 0x31a003c0070246 0x372c4b289610c56 0x35c08b85bb027e))))) (q (q (q (q (w 0x252407c8067018a 0x11b419a8e1501aa 0x1e4c52d80010032 0x2be422d8aa9093a) (w 0x1294009800513b6 0x17042554001800e 0x1a04132826d09d2 0x1bac08d81150156)) (q (w 0x26544dc88eb02e2 0x1d1c4c288af12ca 0x3e24e8a5b07de 0x663c2852f11cd) (w 0x71c1948a051731 0x6422d87f311c6 0x1c2528001001e 0x13a2012c0050026))) (q (q (w 0x12c34081a304da 0x78408d811500ea 0xb2416686b90776 0x325c0b98a1b0686) (w 0x941828bc506ca 0x4007801909aa 0xfbc3a38007094a 0x116c365849d14b6)) (q (w 0x137c2074001800a 0x10a461b84fb0836 0x3bc35e84790516 0x255c24e8793126a) (w 0x321c4b3889512da 0x1bac1a48425004e 0x25cc4b5896f1732 0x2a2c4ab80db12da)))) (q (q (q (w 0x2be422d87f30002 0x6009800513b6 0x26244ba889f00b1 0x1e23486c2800b) (w 0x1f4c3f58cbd1e39 0x2aa41dd83bd0d92 0xa04310400f88b6 0x8ec125401984ca)) (q (w 0x197405b800f048a 0x13c20140258b76 0x135c0d186a1003a 0x3c7418383a9074e) (w 0xef436481f50fd6 0x2aa424e8a5b0776 0x21c0d1403d88b6 0x42c08284ed0806))) (q (q (w 0x7d436182d109a6 0x1282025c24106da 0x135c2a580d105fe 0x12d459a88f080b3) (w 0x11bc1d581a3010a 0x296c47e861f0ef2 0x2c744ed8af9093a 0x12d4209406791fe)) (q (w 0x23d4021846f0c36 0x19c28e81a3010a 0x12743c98a5b0c76 0x4c58e89db15f2) (w 0x92a021c00111fe 0x97c04285f719da 0x16fc0d180591c2a 0x23fc021851d0dfa)))))) (q (q (q (q (q (w 0x23e443f849d14b6 0x400988fd120a 0x385409288d08087 0x35ac2fc84bf0b2e) (w 0x19e47c887f11e2 0x13ec134826d01e5 0x1294654887f03aa 0x2be447f849500ce)) (q (w 0x177c013842513b6 0x1fcc47e85ef163a 0x89447a808508b6 0x135c22d87f31202) (w 0x296c58e851d0346 0x241402188f7093a 0x601680130002 0x442013c4c90981))) (q (q (w 0x10e24e87930b16 0x25416682c90955 0x119c12b4067895e 0x135c22381b9010e) (w 0x21e1ac81aa80eb 0x1972048c46d1c29 0x4740df4087810e 0x138421681d902ea)) (q (w 0x12743c98b7b14b6 0x1dc08e81a6813b 0xc1c2ca87970836 0x2a2c36c8b97049a) (w 0x2aa470d848f12da 0x116c32b8a5b0f26 0x4c02281af093a 0x1b3427181bd112a)))) (q (q (q (w 0x233c06d80010012 0x1fe2052c001037a 0x26404a86870a9a 0x1b342c1856d033a) (w 0x11d424980998012 0x29401640c39956 0x11dc08e80bc814b 0x1e4c0f380c30d0e)) (q (w 0x139422d87f3093a 0x24c404c80090d9a 0x1b342a4809d0976 0x12743c98b7b0012) (w 0x23dc01b87108133 0x38541c08652806f 0x17b42f780930312 0xcb42c484230b42))) (q (q (w 0x1094215843309b6 0xdfc1f18d5b010a 0xdc468811f015e 0x2dec3c9809910aa) (w 0xfbc24e845b0fde 0x23e443f88f50a3a 0x152450b801311fa 0x1b34052890511ee)) (q (w 0x3d52000c0010012 0x4da01bc081155a 0x3e9428481491bca 0x2d22040c001084e) (w 0x20445e83ed006e 0x8ca01bc0010b8a 0x181c12382e518c2 0x20630188bd1692))))) (q (q (q (q (w 0xde00085c5006e 0x20a04cc66f026d 0xb7a04ecfdd0456 0x171451540a581b6) (w 0x2f601b8d9e815f 0x14e43d380fd1fd1 0x37e404e808d013e 0x3f7411585c51bee)) (q (w 0x25f41f9408d8b5e 0x364c51a893f114e 0x20f42c280b4813f 0xfc307810310c2) (w 0x5fc31780c10d0a 0x364c2d7809f0986 0x2d142f28df6807f 0xa3c6ea866f0d16))) (q (q (w 0x1c340428b1303b6 0x3abc49e82691442 0x182426182c502fe 0x2342258b371c2a) (w 0x2f947ee83570c16 0x16bc01b80bd007e 0x8c49f40b58002 0x2f9405a80c3946a)) (q (w 0x2d605e8037007e 0x37dc717868b1ba9 0x1824115813b0aee 0x9f2063c60b15f6) (w 0xb1c06bc6f70f9e 0xbac3ee837306da 0x3ad41628a21090a 0x210c13b80c71c2a)))) (q (q (q (w 0x17b47ee835715f6 0x259c44a85af0c16 0x19a063c96f01b6 0x237403886eb003a) (w 0x25bc25e80c700e3 0x22544b3893512ae 0x2d601b8001016a 0x171477980831bed)) (q (w 0x16b406440838456 0x127452d85a90e82 0x20e7ee8082818f 0x49c5f284c3013d) (w 0x364c0638e150106 0x116c55489490bb2 0x8c071408381aa 0x255c06d80f70e82))) (q (q (w 0x296c3c98083126a 0x405a80d5093a 0x8ac02440b5806e 0x130c51a8022818f) (w 0x2cdc6328a208047 0x32c449e8b7104d2 0x1f417b8eaf1b2e 0x5246088861039a)) (q (w 0x8c484817f0682 0x150430586091b26 0x38542b4868f0d12 0x8b2011c001018e) (w 0x9841b9836d01ae 0x1bb451082eb0fb2 0x210c50684bd058a 0x24d44ab80db12de))))))) (q (q (q (q (q (q (w 0x32675a889512ce 0x19dc0638e150046 0x15a405e80370bb2 0x369a011c0b50002) (w 0x2946c9809f0d0a 0x15a4011809f80ae 0x8e05a80370002 0x284052c13f1b25)) (q (w 0x252402b8cff1c2a 0x40c08f811d022e 0x35422d80c51552 0x2d42a0868f0046) (w 0x96a011c0370002 0x414193841b034a 0x25c37387a5136e 0xbac3a3874b0126))) (q (q (w 0x24dc444817f107a 0x130c26782c513ea 0x23470a80c30143 0x463783571b26) (w 0x3ad416282ea811b 0x36c4b780af1c2a 0xd6405e8037011a 0x16bc09b848b0d32)) (q (w 0x8c348866f1886 0xfc5f2408d8002 0x255c038896e807f 0xfc44a8967126a) (w 0xfe05e8037011a 0x1c3451b82610041 0x137c2c383c08043 0x841de86c90822)))) (q (q (q (w 0x20f4050837306da 0xb1449b888902fe 0x30c26184c9099e 0x385406485411b26) (w 0xdc2ec8677018e 0x27c000803f0ad2 0xdc000803f0ad2 0x20c1c888428043)) (q (w 0x385422f810f0d32 0x35424e8a5b015e 0x1504052806e807f 0x117c08e8117007e) (w 0x127452d80af1c2a 0x35422d8aa91292 0x20c33280cc807f 0x35422d8aa90d22))) (q (q (w 0x47c062406f807e 0xfc037854100ae 0x4011802101aa 0xb3412c4021806e) (w 0x84016402386c2 0x2fac71d80d4806f 0x38545e88583007f 0x4d43c981030952)) (q (w 0x5c424e862f0dd6 0x2ea4007805880df 0x16ec3f98af9004a 0x222449e845b13b6) (w 0x433b893b126e 0x18ec0b8806f00e3 0x20e1c28d9680df 0xb2046cd9703f5))))) (q (q (q (q (w 0x2102037c03700de 0x18ec14c804b06a2 0x19aa025c9591122 0x2ae46e582ff0976) (w 0x26f204fc4470da2 0x12c06a80fb085a 0x156400c809f1c2a 0x945d48359001e)) (q (w 0x18ec33b895f0b76 0x1d1c49989591122 0x1fcc24e8a5b07de 0x276c57c895d08b6) (w 0xb403780370002 0xa2c4bc83668097 0x32c26c85910812 0x254283823f19f2))) (q (q (w 0x1e4c57c8103003a 0x276c31786eb14b6 0x1be19b851b093a 0xf41668ba9016d) (w 0x116c04385bb0fe6 0x24dc49f8889127a 0x19dc098806f1276 0xf2037c00102e2)) (q (w 0xfa433980958b76 0x24dc49f8889127a 0x118c0ab883d1276 0xdc33b806f1c2a) (w 0x21da037c04b0002 0x10442608d650856 0x13c00e81170812 0x18bc37585b70b0e)))) (q (q (q (w 0xbe40b885a917a2 0x2dec3c98aa91292 0x354271849d08b6 0x364c025803700de) (w 0xa2a025c02d0096 0x40c70a80f7007e 0x127426b81350f26 0x25b406d8957126a)) (q (w 0xfe01b804b005a 0x1fac78e85c902a1 0xc1457a805f0776 0x1840b785070222) (w 0x4ac08180d500e2 0x19dc0b8862f0dd6 0x2aa424e879314b6 0x2be422386d108b6))) (q (q (w 0x12e31d800113b6 0x15a408a801b1081 0x146c2fa84eb0a82 0x6e26c88db1222) (w 0x6c06a84e7070d 0x17c33284ff0ef6 0x11e400c8b890cc6 0x257c25783050b76)) (q (w 0x22444ac893311b6 0x2aa4365804b12ba 0x44ed8af908b6 0xef426185368033) (w 0x12743c9806115ea 0x40c0b884470da2 0x6e375862f003a 0x24f4011809515e9)))))) (q (q (q (q (q (w 0x24dc49f888911ae 0x4ac06a801b1276 0xfbc3a3867702e2 0x1b4424e879314b6) (w 0x400c8d93088e 0x66016803f006e 0x1e04074811315f5 0x207c2b4896f03a2)) (q (w 0x23c43380d500ce 0x304081811f0236 0x23741c5862f0dd6 0x22544b3893512ae) (w 0x66000803f0032 0x28ca00dc8bd0401 0x17cc01e4037871e 0x1714040403f8bba))) (q (q (w 0x16bc2b481328097 0x2e005801514c6 0x5655184d917e9 0x13e11e81e101b1) (w 0x20746148fe31fed 0x2c470a89b713ce 0x127452d864908be 0x6d418883c480bf)) (q (w 0x119c15980430e7a 0x78c12f827b0116 0x1a0430780851c2a 0x5c4375816f0e82) (w 0x10e24e8a5b07aa 0xa2030c06d13f2 0xee40b381d301da 0xe742b48a2f10c2)))) (q (q (q (w 0x5fc41e84d10c1e 0x24cc49b89351112 0x354005844100c2 0x17c081811f021a) (w 0x39a005c02d0062 0x5fc0b48891003e 0x18bc22f83471fb6 0x127452d835d09ae)) (q (w 0xa6182845b0d96 0xd7c79780ab04f1 0x24d426883c503e2 0x1c0c0218943126e) (w 0x119c20f84030e7a 0x183c0f1827b009a 0xf540b886eb0d02 0x116c55486cb0bb2))) (q (q (w 0x10e08d8115060a 0x29541708cd30329 0x10fa02fc1d706f6 0x10442a886670986) (w 0x4d425d84210f82 0x131440e805f1c2a 0x255c499813d097e 0x10c4b2889112b2)) (q (w 0x176401880290236 0x2c01683ef0fde 0x89c6148e148017 0x50c3758135079e) (w 0xc459088d711b6 0x13c1a3400b8016 0xa61828ea502d2 0xdf2021c4f51851))))) (q (q (q (q (w 0x198c09e85b901ca 0x136401883050dd6 0x40c535808516a2 0x296c372845b1552) (w 0x3545358085093a 0x2b2027c00b023e 0xe342c2804f0daa 0x296c0d186e501b6)) (q (w 0x12740068cb501be 0x2d442a0850b0afe 0x3545358085006a 0x360058103023e) (w 0x135c06d85490189 0x2147ed8a6b01aa 0x34005835d09ae 0x214506813c801b))) (q (q (w 0x35401a8a6b0ad2 0x9c4b0404f823e 0xd6400f8f550842 0x22442a08ea50f1e) (w 0x252409380c501b6 0x135c0428a6b01aa 0x1764018804f06ba 0x127452d800b094a)) (q (w 0x3422d8aa90d96 0x9e09388da801b 0xd425285d90062 0x34018800b00ae) (w 0x10246cd400b805a 0x2be413484f10d42 0x394131400d890e 0xb54195801680bf)))) (q (q (q (w 0x6a41fc82db05c2 0xc141d18359002f 0x1b34018814d023e 0x99a030c00b0012) (w 0x2aa41518a150b7a 0x19e223871508b6 0xae414d83e107e1 0x16f418d865e80db)) (q (w 0x1eb40368a1500ce 0x1e3c109820d0842 0x1c54368835902f2 0x66c0b486cb1552) (w 0x3d422d84470746 0x47c0d485d9060a 0x243668031029a 0x18470a400b8016))) (q (q (w 0x1eb4101400b8016 0x5a421082610806 0x183c55c80510762 0x1b4422d8aa9060a) (w 0x18610981e1088e 0x18407a819b0a1d 0x1b4438a81a900da 0x47c1d18359088e)) (q (w 0x116c365878f060a 0xc40a680090d9a 0xee01d896c80c3 0xf9a005c00b0059) (w 0xe8c1a383590416 0x111c368845b0d96 0x18410a878e80cf 0xc400486cd029a))))))))) (q (q (q (q (q (q (q (q (w 0x1b6201874280c3 0x24c06882ff078a 0x2e9c37e8511012e 0xca43bc817d0c5e) (w 0x21ec0a188db1642 0x1b4413483d511c6 0x116c3658061088e 0x3c6a037c00b0062)) (q (w 0xc140558ba71566 0x1b2c38a86d100de 0x2c018845b088e 0xd12037c04104d2) (w 0x187410a82b91b1e 0x3854037802c80e3 0xf3c61488ca80df 0x239c037808b0286))) (q (q (w 0x13fc27540818062 0x274a047c6630cbe 0x2c54b83cf1852 0x27e0b88072812b) (w 0x8840e9837b1715 0x2124268886d19aa 0x2864ba889f12ba 0x3c741e2848d011d)) (q (w 0xc7c39e87e30eee 0x197c23380030b9e 0x16ec13d81e304da 0x2aa430783050d02) (w 0x127452d87e508b6 0xe26b811b022a 0x135c08680a1005a 0x2c1ea8081013e)))) (q (q (q (w 0x206037808b0082 0x1884312849108f9 0x1dec277842d0bb6 0x25410c84210ed2) (w 0x331c75281e5075a 0x5a400b83591766 0x22c020817102da 0x534366811f00de)) (q (w 0x116c365849d16f6 0x204004848715f2 0x47c2e3406f8062 0x1b340a6806f005a) (w 0xc404081a90012 0x13413d806480df 0x183c340811503c6 0x13441e2404d803a))) (q (q (w 0x385438c806080cb 0x854069863c80c3 0x24366811f0336 0x23e0188b208103) (w 0x4f204ac1710add 0x126202fc03100be 0xd141ac8a6515e2 0x21415982b50416)) (q (w 0x116c365809506ba 0x1bc0b8805f05c6 0x21401982b2812b 0xb8c24e8a5b0346) (w 0x25603780950067 0x2c01882e300c5 0x25440884c511ae 0x10a031c06f0062))))) (q (q (q (q (w 0x21d2021cc311b6a 0x2bc45c68503046e 0xd645328c31185e 0x21456c820b068a) (w 0xb8c22d835d0d96 0xcc0b0817100be 0x10c01881428067 0xce03780630066)) (q (w 0x10e0cf863d12b9 0x296c1348171195e 0x17e70a800b093a 0x4415c84251f15) (w 0x40c06a80850abe 0x68c19f88231032 0x4d41cf84d70fca 0x296c134805f0dae))) (q (q (w 0x2c22d87f3093a 0x33940bf405f9c2a 0x5c4021849d14b6 0xa5a031c00b04d2) (w 0x10c03186510c4e 0xbcc005826902e2 0x178421280108087 0x914032895d1266)) (q (w 0x1cf413f82d303e6 0x24c233855f0e2e 0xcfc08180d5010a 0x1f940d181e505fa) (w 0x1b5c09a86fd09ae 0x1fcc02f80b10086 0xf5424e845b14b6 0x3854134800b0c76)))) (q (q (q (w 0x23c62685148087 0x385413487790c4e 0xc4005804311c6 0x18e021808e80bf) (w 0x34418a81830345 0x1b5c37e84d714b6 0x17c0318065893a 0xcc70a804310f6)) (q (w 0xce03780310082 0x36a021c04d0345 0xae47db404d8066 0xe7c30e83b9103e) (w 0x385452d87150dfa 0x22c24e844705be 0x25ac01888dd0082 0xce026800b0066))) (q (q (w 0x47c0d482e300cd 0xc40a680090d9a 0xc40a6830500c2 0x1f12026c06f0066) (w 0xfdc41d8db5025a 0x2c01882e3002e 0x2044e240178352 0xc422d86cb029a)) (q (w 0x29ec49d405f8016 0x25c0498071001a 0x146418183b9010a 0x17c36b86fd06fe) (w 0x111c52d86cb0e2a 0x5c70a849d08b6 0x2c0d4806f0082 0x53400486cd023e)))))) (q (q (q (q (q (w 0x2e02680330062 0xeda006c12f0e75 0x1b4417f82890af6 0x346e54017888e) (w 0xc61148e14801b 0x3852019c22b1c29 0x2a470a4041855a 0x17e16b8e14809b)) (q (w 0x3852030caf11c29 0xa645b640639ce2 0x1be14c867e80cf 0x3852038c2231c29) (w 0x333c70a40818396 0xde01b8e148117 0x3852047c09d1c29 0x24366405b80b6))) (q (q (w 0x27627181b2812b 0x26630480990d29 0x204fc00b1abd 0x2c00c40a18016) (w 0x78c0908438814b 0x8544f683470232 0x5244df81368153 0x227c79e40ad970e)) (q (w 0xc6418283bd0152 0xb1433980230fa2 0x1ca438a83ef0e8e 0x2a622d8aa9088e) (w 0x2be2e785c90cbd 0x3cf2058c2151a39 0xef468e83bb041a 0x4e4058889f060a)))) (q (q (q (w 0x7c0f08006816b 0x1e5e3878f0fca 0x4641a3801d0835 0x3cf436182150b66) (w 0x1441d881e304c2 0x2d41ec836106b6 0xc140578095058a 0x102c2f68cf080a3)) (q (w 0x14e421284d90bc2 0x1ca41a381030a7a 0x2f622d87f3088e 0x46c36184690085) (w 0x2dc017827f0776 0x2bc22386f11136 0xbe182845b1552 0x10e0b285690179))) (q (q (w 0xeec11d81e10281 0x197405b8d1d077a 0x2aa405784470e52 0x1a6205ec30508b6) (w 0x91a04cc15d0132 0x5747aa8449072e 0x16ec78e40c18a12 0x5b4014835b0fc6)) (q (w 0x47c3f28bb308d2 0xc1422387290de2 0xa061c45b1552 0x23f447b88ff0a3a) (w 0x5c429840038016 0x2bc451802f12be 0x31622d8aa9060a 0x2a8c0b88569163d))))) (q (q (q (q (w 0xf433280590cba 0x2bc33b85bb0cbe 0x8c22d8aa9060a 0x15d202cc3ef0e8e) (w 0x1a0403a81150236 0x25744e289b7141e 0x111c378800b00b2 0x116c5548305015e)) (q (w 0xfbc3a38023018a 0x22442bd868080eb 0x1d40f182f909e2 0xfbc3a38023018a) (w 0x121c57c845b1552 0x941eb860e80eb 0x262c4c883b3146a 0x2bc2438af9114e))) (q (q (w 0x31622d8aa9060a 0x22544b5805912d9 0x12940058b8700ea 0x16633b8003018a) (w 0x7c0f080c312bd 0x5945e3878f1946 0x1bc419b800300b2 0x28433b84470e52)) (q (w 0x2c00c800280b3 0x3e6c467405980b2 0x25445480450b76 0x116c554800b00b2) (w 0x1d61d7898a80b3 0x372a003c00702c9 0x2c7411c861d0c82 0xcdc47e890111fe)))) (q (q (q (w 0x8541ac80428187 0x262405a884b0152 0xfbc3a383371322 0x2aa418280af0e52) (w 0x121c57c80590186 0x111c38a845b0fe6 0x2efc4ca86770016 0xfbc3a38991192e)) (q (w 0x121c57c80590186 0x111c38a845b0fe6 0xf5c68e40a98016 0xc142a982150c3a) (w 0x84c2398072816b 0x262c0118a6903ea 0x33c1dd83bd016a 0x2a413480ab0aa6))) (q (q (w 0x2c18280af0186 0x1ca438a83ef0e8e 0x116c55487f3088e 0x8e02c848715f2) (w 0x111c38a800b0185 0x121c57c845b0fe6 0xd9405840a980b2 0x1d1c4c8898900a2)) (q (w 0x111c368872907de 0x2a402c845b1552 0x294c2b240518046 0x2540288269016a) (w 0x1ca438a83370046 0x8e0548059088e 0x2932028c00b0026 0xa202cca6b020e))))))) (q (q (q (q (q (q (w 0x2f1c3f2816d003e 0x59400fc78f023e 0x176419b80590053 0x367422387290de2) (w 0x166005802311ee 0x23d2009c00b0025 0xc1404a811f013a 0x8c00580590026)) (q (w 0x21340838daa80b3 0xd41be8a6b19d2 0x2a400580208153 0x176405e8363066e) (w 0xa401180590b8a 0x111c39486f1066e 0x272010c0230bb2 0x2c02888cf023e))) (q (q (w 0x84014c305012a 0xc145d380728043 0x111c368800b11fe 0x13c31740218042) (w 0x111c3788073066e 0x8405280230026 0x860f180ce8027 0x4e01680290025)) (q (w 0x25b2011c5c500dd 0x7841088025005e 0x111c3948d1d017a 0xc14057848715f2) (w 0x1a014c45b1552 0x15640ac83bd0ad2 0x3844258019095e 0x1bc419b800b1146)))) (q (q (q (w 0x2bc22386d10e52 0xd6c22d8aa9060a 0x19dc014836106c6 0x1e009863b0142) (w 0xf4017c0a303f9 0x1fcc22386d10b76 0x116c5548305015e 0x15a42aa404f86c2)) (q (w 0x212400f81650032 0x1ca437883370016 0x19dc0148363088e 0xc009863b0142) (w 0x1f9c3ae8f048033 0x16ec0278f1d03c2 0xd6c1b080070032 0x1fcc33b863b0052))) (q (q (w 0x284009845b1552 0xba001c003060a 0x111c36885bb001e 0x2bc2438af90fe6) (w 0xd8422d8aa9060a 0xe001802c800f 0x19c468e83591df1 0x1c42f482470416)) (q (w 0x6630181130b8a 0x111c3948003005a 0x32001c0a10026 0x23f458e8269042a) (w 0x2be43f9887f11fe 0x2aa418280af090e 0xa74075400d88b6 0x197405b82130776))))) (q (q (q (q (w 0x1c541f787471a3a 0x2bc22387290de2 0x3422d8aa9060a 0x212a00fc00b0006) (w 0x85405a878f0086 0x111c3948715066e 0x34940074029860a 0x3c6c1de8213113e)) (q (w 0x1b5c2a9816902da 0x19dc014898904d2 0x2be422387290e2a 0x2aa418280af090e) (w 0xd6c1b1836108b6 0x2c006801f06b2 0xc05080130c76 0xcdc0018023005a))) (q (q (w 0x2102001c0a10026 0x643fe87271c1e 0x370c318814902ca 0x11841ac83970436) (w 0x19c45d28ef90a82 0x179c0458425048e 0x44c19b85c500de 0x284301863b180e)) (q (w 0xa0c1d8400d8026 0x1f9c37c82650ef2 0x2c7418d8f1d1752 0x21fc47f824911fa) (w 0x2bc3f984470da2 0x2eca007c45b1552 0xc04a84470e52 0x1c0224019860a)))) (q (q (q (w 0x3c1ec83b103c6 0x111c36883050032 0x19dc009863b0016 0xb4001803b0142) (w 0x2a82001c02d001a 0x10243f540078112 0x45c2c38b97062e 0x116c55485a909c6)) (q (w 0x5429c400d8c5e 0x40c0068165170e 0xca446d80770c5e 0x15c46e887b0cee) (w 0x12743c981c711ca 0x28422d8aa911c6 0x17c031400f8006 0x2d1c009c0ff03ba))) (q (q (w 0xd440b3841d00fe 0x3545c380ad0022 0x21442d800d00c2 0x1bac2688103003a) (w 0x23dc58e8d770c5e 0x21fc47c88ef11fe 0x93c01b86770016 0x12743c9800f00e6)) (q (w 0x1fc009400d8142 0xfa009c41d02ce 0x16ec500886910a6 0x1094009886f1366) (w 0x2b41a88011008e 0x2ec33b800b170e 0x18bc081845b0fe6 0x2140408061080a)))))) (q (q (q (q (q (w 0xefc01b824f0dd6 0x3c0398171010e 0x12d2006c00d0142 0x21400680d517be) (w 0x12743c980730dd6 0x1e4c5a08e1a801b 0x2be422d8aa9093a 0xb2007c4e3090e)) (q (w 0xd4013400d801a 0x1764252800300ae 0x1e40474011801a 0x1cc0248fdd1bee) (w 0x3400880330142 0x3c467400d805a 0x41c2dd84b508de 0x3e04a8a17008a))) (q (q (w 0x34005803b005a 0x285c02d84cc8023 0xc0a680090352 0x3600680110016) (w 0x400180570165 0x6252802d0016 0x2446054011801a 0x120c0418a608027)) (q (w 0x1c25a86b30102 0x4c1028561096e 0x562003c091001a 0x1294006800b03d6) (w 0x1a3c05340138142 0x18c4539864d0082 0x244003804d0026 0x2c0ac8011006e)))) (q (q (q (w 0x1e25280a1001a 0x1c20280791221 0x4e2e28d38800f 0x1c019800d0142) (w 0x3c45440078022 0x4a007c0070016 0x34050800f0066 0xb40018007029a)) (q (w 0x360058534800f 0x1f4438a83bb0171 0x3e16284470ce6 0x25b447b896f04d2) (w 0xc0058967112a 0xf438a807a8023 0x71c22386730fa2 0x23940a688df10f6))) (q (q (w 0x23440508677005a 0x1c39288e70016 0x176400740138006 0x21ec46887250026) (w 0x239c005814d11be 0x600080070006 0x23e447b80f111e9 0x4e000800b10fe)) (q (w 0x258200ac3910131 0x25c036401981e2 0x11ec3158307078a 0x1b5c00b84d10dd6) (w 0x23d435087790dfa 0x3447b8b1d0a3a 0x23e448088fd11fe 0x5e003800b10fe))))) (q (q (q (q (w 0x257c06e84550869 0x9a41d580390bc2 0x10bc0fa855f0be6 0x107c3af845b0fe6) (w 0x154049809708b2 0x212a00ec3ef0fae 0x45c08280d508c6 0xc1c0b486d709ae)) (q (w 0x1200fc0070142 0x144c18c83bd003a 0x2c16286730fa2 0x1c5400384a50006) (w 0xf41da4005888e 0x1d451a802500f6 0x25f44c58fb91322 0x1c54010801f000a))) (q (q (w 0x276c223873315f2 0x405086770016 0x192002c017000e 0x2c43f88ff0a3a) (w 0x7d200bc0070006 0x2b2c15084590582 0x14016401d885e 0x4e00b8013000b)) (q (w 0x1540788d3d001d 0x17640038003058a 0x62007c3ef0fae 0x1764008800f12fa) (w 0x1c22387150042 0x40028013005a 0x16ec03d803c800b 0x3e223871504d2)))) (q (q (q (w 0x24c37b820f054d 0xbfc1e2801d0e7e 0x147436b86fd060e 0x111c38a800b10fe) (w 0x9a43bc862b0b9a 0x82c6fb4011800e 0x114127801114d2 0x24b41c8849f02fa)) (q (w 0x1c5445482690002 0x2841bc8007088e 0x64a008c00b000a 0x233c0358171017e) (w 0x10f400a816700fa 0x6a400380a10022 0xaa44968001093e 0x171400588a9142e))) (q (q (w 0x8d2002c02d000a 0x340ea851d08de 0x127452d800b11fe 0xe14046400d800e) (w 0x7ac75580d500d6 0x1bac66282bd00d2 0x329c08481710c5e 0x2ec4bc88a312be)) (q (w 0x12940ac8ab10002 0x2c4ed8a67000a 0x1c050849d14b6 0x1a247ef86aa8023) (w 0x18c4033864d0d1e 0xe342c281eb14e6 0x150400380010176 0x284002800b02b2)))))))) (q (q (w 0x3c37e4013894a 0x22544b580db004a 0x34008801312ce 0x18ec33b89db15f2) (w 0x284002800b000e 0x34e45cf801a801b 0x43018c610b8a 0xb40508005001a)) (w 0x1b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1695926),(1,55),(2,1966287),(3,1695790),(4,1761313),(5,193),(6,1695776),(21,16175046689),(22,114),(24,100616522227758),(25,127005875298350),(34,126456722931745),(37,136905372786833),(41,2332732150294759442171193404440608),(46,8117396155380094206109),(74,704545),(79,16107814976),(80,248),(82,13824958496),(96,9187564043224837619865),(106,1753174),(166,12214255649),(189,864774697446400064),(192,101167352037523),(269,8892375600152152965314),(291,9187564043223227007144),(424,136903627563161),(444,131954281152545),(552,1035945575932575944),(557,420),(595,424),(614,12886179873),(640,517972787932479526),(642,16443138194),(651,1121523314298642585),(685,517972787932512298),(693,752164366870962246),(738,227),(764,8486466157489234174016),(835,463919145969901590),(843,1121530463204606041),(956,517973337956999210),(968,136904768463029),(1066,113262583201825),(1108,12885770273),(1118,136905372786861),(1127,12885639201),(1174,12886147105),(1259,3481959),(1291,12886081569),(1314,3481903),(1364,3449203),(1368,1695939),(1479,1121523313090437255),(1634,136905372278929),(1699,136905372827849),(1705,105560700215360),(1729,864770299802542144),(1730,8523413693231168536710),(1738,1121515066753458342),(1787,101167352152230),(1916,1121530463808970936),(1962,1121528813870317752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2387161 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x189c2378d4708a1 0x9a401687790ab6 0x3e00480451152 0xccc03e8791032d) (w 0x3be410d80c1048e 0x180c45e85171eaa 0x285c1c88cc5001e 0x4005892d099a)) (q (w 0x28400280071562 0x27c000c00d0352 0x1e00080a4800b 0x354c42a4005800a) (w 0x1a1a006c00b0002 0x17b408185050d2e 0x17741aa834f0302 0x22a428085bb0416))) (q (q (w 0x2154216892d0722 0x2c02284a713ae 0x5340508001012a 0xd52007c003000a) (w 0xb2008c1290062 0x2c50b400f801e 0x442e28d848027 0x3c00480010066)) (q (w 0x534005892d0722 0x460508003000a 0xbec33184e3119d 0x46c2834f0b72) (w 0x2e3c04a83910012 0xc0a6800b125a 0xb1404d82a48013 0x2aa4004820b001a)))) (q (q (q (w 0x129c522800f08b6 0x4050837910aa 0xb400580050022 0x26005892c800b) (w 0x17841058d951bed 0x14c2a086990bda 0x17e401684a713ae 0x23f41c8835101aa)) (q (w 0x23e447888d111ee 0x4001800b10fe 0x23d2006c0a1000e 0x400688f102f6) (w 0x360a006c0070016 0x23dc47880050096 0x284006800b0002 0x15ac4544007800e))) (q (w 0x6a4002802b00ba 0x2c2668003029a 0x2540008855085a 0xc0a68391008a) (w 0x1c05080090016 0xb405080050096 0x70026 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h29 h31 h40 h55 h59 h61 h62 h79 h95 h112 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2387161 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3883,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z909 82),(R u34 (R u1 Z1668 1) 34),Z2673⟩,⟨⟨(R Z296 u66 66),Z3988,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1089 18),Z1877,(R Z3092 u59 59)⟩,⟨⟨(R Z510 u66 66),Z4075,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1245,(R u34 Z2131 34),Z3498⟩,⟨⟨Z695,(R Z4147 u121 121),Z695,Z695⟩,Z1421,(R Z2300 u61 61),Z3721⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3911,(R u1 Z101 1),(R u1 Z101 1)⟩,Z948,(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z330,Z4006,Z330,Z330⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1950 98),(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨Z532,(R Z4093 u117 117),Z532,Z532⟩,(R u82 Z1316 82),Z2179,Z3574⟩,⟨(R (R u15 Z747 15) u31 31),Z1441,(R u63 Z2394 63),Z3756⟩⟩,⟨⟨⟨Z185,(R Z3930 u109 109),Z185,Z185⟩,(R u18 Z981 18),Z1780,Z2872⟩,⟨⟨(R Z401 u104 104),(R Z4025 u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1189,(R u40 Z2018 40),Z3321⟩,⟨⟨Z594,(R Z4111 u121 121),Z594,Z594⟩,(R (R Z1363 u31 31) u59 59),Z2223,Z3602⟩,⟨Z789,(R u29 Z1506 29),Z2513,Z3800⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3949,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1025 29),(R u98 Z1827 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4043,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1216,Z2074,Z3427⟩,⟨⟨(R u29 (R u15 Z621 15) 29),(R Z4129 u109 109),(R u29 (R u15 Z621 15) 29),(R u29 (R u15 Z621 15) 29)⟩,Z1399,Z2252,Z3651⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1628 u31 31),(R (R Z2619 u55 55) u59 59),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3895,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 (R u65 Z1694 65) 98),Z2681⟩,⟨⟨Z303,Z3993,Z303,Z303⟩,(R u82 Z1109 82),(R (R Z1904 u109 109) u117 117),Z3111⟩,⟨⟨Z516,Z4080,Z516,Z516⟩,Z1259,(R u98 Z2148 98),Z3524⟩,⟨⟨Z715,(R Z4153 u117 117),Z715,Z715⟩,Z1426,Z2331,Z3726⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3915 u121 121),(R u65 Z118 65),(R u65 Z118 65)⟩,Z960,Z1752,Z2756⟩,⟨⟨Z342,Z4010,Z342,Z342⟩,Z1156,(R u40 Z1962 40),(R u126 Z3221 126)⟩,⟨⟨Z546,(R Z4097 u121 121),Z546,Z546⟩,(R u82 Z1325 82),(R Z2195 u59 59),Z3579⟩,⟨Z777,(R u29 Z1453 29),(R u63 (R u15 Z2401 15) 63),Z3765⟩⟩,⟨⟨⟨Z194,Z3934,Z194,Z194⟩,(R u82 Z997 82),Z1791,(R Z2881 u55 55)⟩,⟨⟨(R Z405 u104 104),(R Z4029 u117 117),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1197,(R u40 Z2025 40),Z3328⟩,⟨⟨Z600,Z4116,Z600,Z600⟩,Z1375,Z2229,Z3616⟩,⟨Z795,(R u126 Z1539 126),(R u34 (R u18 Z2551 18) 34),Z3808⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3953,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u29 Z1038 29),(R u98 Z1840 98),Z2969⟩,⟨⟨(R u65 Z450 65),(R Z4047 u121 121),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1223,Z2083,Z3462⟩,⟨⟨(R u29 (R u15 Z630 15) 29),(R Z4134 u112 112),(R u29 (R u15 Z630 15) 29),(R u29 (R u15 Z630 15) 29)⟩,Z1403,Z2259,Z3670⟩,⟨(R u82 (R u65 Z859 65) 82),Z1643,(R (R Z2642 u119 119) u123 123),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3901,(R u65 Z30 65),(R u65 Z30 65)⟩,Z926,(R u34 (R Z1729 u2 2) 34),Z2692⟩,⟨⟨Z310,(R Z3997 u109 109),Z310,Z310⟩,(R u82 Z1119 82),(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z521,(R Z4084 u109 109),Z521,Z521⟩,Z1288,(R u98 Z2157 98),Z3540⟩,⟨⟨Z720,(R Z4158 u117 117),Z720,Z720⟩,Z1430,Z2344,Z3738⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3921,(R u65 Z128 65),(R u65 Z128 65)⟩,Z964,Z1765,(R u126 Z2793 126)⟩,⟨⟨Z353,Z4014,Z353,Z353⟩,(R Z1178 u119 119),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u63 Z3270 63)⟩,⟨⟨Z558,Z4103,Z558,Z558⟩,(R u82 Z1332 82),Z2205,Z3589⟩,⟨(R u15 Z781 15),(R (R (R u29 Z1469 29) u31 31) u61 61),(R u40 Z2449 40),Z3787⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3938,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1007 82),Z1796,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4035,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1205,(R u40 Z2029 40),Z3339⟩,⟨⟨Z611,Z4120,Z611,Z611⟩,(R (R Z1390 u95 95) u123 123),Z2235,Z3632⟩,⟨Z814,(R u126 Z1545 126),(R u98 (R u82 Z2577 82) 98),Z3816⟩⟩,⟨⟨⟨Z275,Z3957,Z275,Z275⟩,Z1052,Z1854,(R u126 Z3004 126)⟩,⟨⟨(R Z484 u2 2),Z4067,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1227,Z2094,Z3467⟩,⟨⟨(R u29 (R u15 Z634 15) 29),(R (R Z4138 u112 112) u121 121),(R u29 (R u15 Z634 15) 29),(R u29 (R u15 Z634 15) 29)⟩,Z1410,(R Z2271 u112 112),Z3689⟩,⟨(R u18 Z891 18),(R Z1653 u95 95),Z2653,Z3860⟩⟩⟩,⟨⟨⟨⟨Z88,Z3906,Z88,Z88⟩,Z937,(R u98 Z1736 98),Z2707⟩,⟨⟨(R u15 Z318 15),Z4002,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1129,(R u98 Z1936 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z528,Z4089,Z528,Z528⟩,(R u18 Z1299 18),Z2166,Z3546⟩,⟨⟨(R u15 Z725 15),Z4163,(R u15 Z725 15),(R u15 Z725 15)⟩,Z1437,(R u126 Z2375 126),Z3743⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3926,(R Z164 u2 2),(R Z164 u2 2)⟩,Z970,Z1770,(R Z2802 u117 117)⟩,⟨⟨Z385,Z4021,Z385,Z385⟩,Z1182,(R (R Z2010 u111 111) u119 119),(R u63 Z3274 63)⟩,⟨⟨Z565,Z4107,Z565,Z565⟩,Z1343,(R (R Z2219 u111 111) u123 123),Z3595⟩,⟨(R u15 Z785 15),Z1500,Z2488,Z3793⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3944,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1011 82),(R u34 Z1802 34),Z2922⟩,⟨⟨(R u65 Z434 65),Z4039,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1212,Z2064,Z3385⟩,⟨⟨Z615,(R Z4125 u109 109),Z615,Z615⟩,Z1394,Z2241,Z3639⟩,⟨(R (R Z825 u79 79) u112 112),Z1618,Z2594,Z3829⟩⟩,⟨⟨⟨Z283,Z3982,Z283,Z283⟩,(R u18 Z1077 18),Z1868,Z3085⟩,⟨⟨Z498,Z4071,Z498,Z498⟩,Z1231,Z2117,Z3491⟩,⟨⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R Z4143 u117 117),(R (R (R Z668 u79 79) u93 93) u109 109),(R (R (R Z668 u79 79) u93 93) u109 109)⟩,Z1414,Z2285,Z3704⟩,⟨(R u82 Z902 82),(R (R Z1657 u95 95) u128 128),Z2664,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3884,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z910 82),(R u34 (R u1 Z1669 1) 34),Z2678⟩,⟨⟨(R Z298 u66 66),Z3990,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1094 18),Z1882,(R Z3093 u59 59)⟩,⟨⟨Z512,(R Z4076 u121 121),Z512,Z512⟩,(R u29 Z1247 29),(R u34 Z2134 34),Z3500⟩,⟨⟨Z702,(R Z4148 u121 121),Z702,Z702⟩,Z1423,(R Z2302 u61 61),Z3722⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3912,(R u1 Z102 1),(R u1 Z102 1)⟩,Z950,(R u98 (R Z1745 u66 66) 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z332,(R Z4007 u117 117),Z332,Z332⟩,(R (R Z1153 u31 31) u55 55),(R Z1955 u104 104),(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨Z536,(R Z4094 u117 117),Z536,Z536⟩,(R u82 Z1319 82),Z2185,Z3575⟩,⟨(R (R u15 Z748 15) u31 31),Z1444,(R u63 Z2396 63),Z3758⟩⟩,⟨⟨⟨Z186,(R Z3931 u112 112),Z186,Z186⟩,(R u18 Z982 18),Z1781,(R u40 Z2875 40)⟩,⟨⟨(R Z402 u104 104),Z4026,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1190,(R u40 Z2019 40),Z3323⟩,⟨⟨Z595,Z4112,Z595,Z595⟩,(R (R Z1364 u31 31) u59 59),Z2224,Z3603⟩,⟨Z790,(R u29 Z1508 29),(R Z2538 u121 121),Z3803⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3950,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1027,(R u98 Z1828 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4044,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1217,Z2076,Z3437⟩,⟨⟨(R u15 Z622 15),(R (R Z4130 u109 109) u121 121),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1400,Z2253,Z3661⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1629 u31 31),(R (R Z2620 u55 55) u59 59),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3896,(R u65 Z27 65),(R u65 Z27 65)⟩,Z917,(R u98 (R u65 Z1695 65) 98),Z2682⟩,⟨⟨(R u15 Z305 15),Z3994,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u82 Z1113 82),Z1905,Z3112⟩,⟨⟨(R u15 Z517 15),Z4081,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1264,(R u98 Z2151 98),Z3536⟩,⟨⟨Z716,Z4154,Z716,Z716⟩,Z1427,Z2333,Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3916,(R u65 Z125 65),(R u65 Z125 65)⟩,Z961,Z1754,Z2757⟩,⟨⟨Z345,(R Z4011 u121 121),Z345,Z345⟩,Z1158,(R u40 Z1965 40),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z547,(R Z4098 u121 121),Z547,Z547⟩,(R u82 Z1328 82),(R Z2196 u59 59),Z3585⟩,⟨(R u15 Z778 15),(R u29 Z1455 29),(R u63 (R u15 Z2402 15) 63),Z3773⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3935 u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z998 82),Z1792,Z2898⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,Z1199,(R u40 Z2026 40),Z3333⟩,⟨⟨Z604,Z4117,Z604,Z604⟩,Z1381,Z2230,Z3618⟩,⟨Z796,Z1540,(R u34 (R u18 Z2557 18) 34),Z3809⟩⟩,⟨⟨⟨Z244,Z3954,Z244,Z244⟩,Z1039,(R u98 Z1841 98),(R Z2990 u62 62)⟩,⟨⟨(R u65 Z452 65),Z4048,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1224,Z2086,Z3463⟩,⟨⟨(R u15 Z631 15),(R Z4135 u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,Z1404,Z2265,Z3683⟩,⟨(R u82 (R u65 Z862 65) 82),Z1644,(R (R Z2646 u119 119) u123 123),Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3903,(R u65 Z31 65),(R u65 Z31 65)⟩,Z934,(R u98 Z1730 98),Z2696⟩,⟨⟨(R u15 Z314 15),(R Z3998 u109 109),(R u15 Z314 15),(R u15 Z314 15)⟩,(R u82 Z1120 82),(R u40 (R u34 Z1916 34) 40),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z522,(R Z4085 u112 112),Z522,Z522⟩,(R u18 Z1290 18),(R u98 Z2158 98),Z3542⟩,⟨⟨Z721,(R (R Z4159 u117 117) u121 121),Z721,Z721⟩,Z1432,(R Z2354 u62 62),Z3739⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3922,(R u65 Z129 65),(R u65 Z129 65)⟩,Z965,Z1766,(R u126 Z2794 126)⟩,⟨⟨(R u40 Z363 40),Z4017,(R u40 Z363 40),(R u40 Z363 40)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2006 u104 104) u111 111),(R u63 Z3271 63)⟩,⟨⟨(R Z559 u79 79),(R Z4104 u109 109),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1334 82),Z2211,Z3591⟩,⟨(R u15 Z782 15),(R (R (R u29 Z1470 29) u31 31) u61 61),(R u40 Z2450 40),Z3789⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3941,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1008 82),Z1799,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4036,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1208,(R u40 Z2030 40),Z3341⟩,⟨⟨Z612,(R Z4121 u121 121),Z612,Z612⟩,(R Z1391 u123 123),Z2236,Z3633⟩,⟨Z815,(R u126 Z1546 126),(R u98 (R u82 Z2583 82) 98),Z3817⟩⟩,⟨⟨⟨Z277,(R Z3958 u121 121),Z277,Z277⟩,(R (R Z1071 u93 93) u117 117),Z1860,(R u126 Z3010 126)⟩,⟨⟨Z486,Z4068,Z486,Z486⟩,Z1228,(R (R Z2111 u109 109) u121 121),Z3472⟩,⟨⟨(R u29 Z637 29),(R Z4139 u112 112),(R u29 Z637 29),(R u29 Z637 29)⟩,Z1411,(R Z2275 u112 112),Z3691⟩,⟨(R u18 Z893 18),(R (R Z1654 u95 95) u128 128),Z2654,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3907,(R u1 Z89 1),(R u1 Z89 1)⟩,Z938,(R u98 Z1737 98),Z2710⟩,⟨⟨(R u15 Z320 15),Z4003,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1130,(R u98 Z1937 98),(R Z3123 u128 128)⟩,⟨⟨(R u15 Z529 15),Z4090,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u18 Z1303 18),Z2170,Z3553⟩,⟨⟨(R u15 Z726 15),(R Z4165 u121 121),(R u15 Z726 15),(R u15 Z726 15)⟩,Z1438,(R u63 Z2385 63),Z3745⟩⟩,⟨⟨⟨Z172,Z3927,Z172,Z172⟩,(R u18 Z971 18),Z1777,Z2859⟩,⟨⟨Z387,Z4022,Z387,Z387⟩,Z1184,(R u40 Z2013 40),Z3317⟩,⟨⟨Z588,Z4108,Z588,Z588⟩,Z1344,(R Z2220 u123 123),Z3596⟩,⟨(R u15 Z786 15),(R u29 Z1501 29),Z2499,Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3946,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1012 82),(R u40 (R u34 Z1810 34) 40),Z2932⟩,⟨⟨(R u65 Z437 65),(R Z4040 u109 109),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1213,Z2065,Z3415⟩,⟨⟨Z616,(R Z4126 u109 109),Z616,Z616⟩,Z1395,Z2242,Z3641⟩,⟨(R (R Z826 u79 79) u112 112),Z1620,Z2610,Z3830⟩⟩,⟨⟨⟨Z287,Z3983,Z287,Z287⟩,(R u18 Z1081 18),Z1872,Z3086⟩,⟨⟨Z504,Z4072,Z504,Z504⟩,Z1235,(R u34 Z2119 34),Z3493⟩,⟨⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R Z4144 u117 117),(R (R (R Z670 u79 79) u93 93) u109 109),(R (R (R Z670 u79 79) u93 93) u109 109)⟩,Z1415,Z2294,Z3706⟩,⟨(R u82 Z903 82),Z1659,Z2665,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z912 82),(R u98 (R u65 Z1689 65) 98),Z2679⟩,⟨⟨Z300,Z3991,Z300,Z300⟩,(R u82 Z1103 82),(R Z1901 u117 117),(R Z3094 u59 59)⟩,⟨⟨(R u15 Z513 15),Z4077,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u29 Z1248 29),(R u34 Z2135 34),Z3505⟩,⟨⟨Z703,Z4149,Z703,Z703⟩,Z1424,Z2329,Z3724⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3913 u117 117),(R u1 Z103 1),(R u1 Z103 1)⟩,Z951,Z1746,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z333,(R Z4008 u117 117),Z333,Z333⟩,(R (R Z1154 u31 31) u55 55),Z1958,(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨Z541,Z4095,Z541,Z541⟩,(R u82 Z1322 82),(R Z2191 u59 59),Z3577⟩,⟨(R (R u15 Z749 15) u31 31),Z1446,(R u63 (R u15 Z2398 15) 63),Z3762⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3932,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z983 18),Z1789,Z2877⟩,⟨⟨(R Z403 u104 104),Z4027,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1191,(R u40 Z2020 40),Z3325⟩,⟨⟨Z598,(R Z4114 u109 109),Z598,Z598⟩,(R (R Z1366 u31 31) u59 59),Z2226,Z3613⟩,⟨Z792,(R Z1526 u62 62),(R (R Z2539 u117 117) u121 121),Z3805⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3951 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u29 Z1032 29),(R u98 Z1829 98),Z2965⟩,⟨⟨(R u65 Z447 65),(R Z4045 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1218,Z2077,Z3458⟩,⟨⟨(R u29 Z624 29),(R Z4131 u109 109),(R u29 Z624 29),(R u29 Z624 29)⟩,Z1401,Z2257,Z3665⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1630 u31 31),Z2630,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3899,(R u65 Z28 65),(R u65 Z28 65)⟩,Z922,(R u34 Z1720 34),Z2690⟩,⟨⟨(R u15 Z308 15),Z3995,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u82 Z1114 82),(R u40 (R u34 Z1906 34) 40),Z3113⟩,⟨⟨(R u15 Z518 15),Z4082,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1286 u93 93) u121 121),(R u98 Z2152 98),Z3538⟩,⟨⟨Z718,(R Z4155 u121 121),Z718,Z718⟩,Z1428,Z2338,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3918,(R u65 Z126 65),(R u65 Z126 65)⟩,Z962,Z1763,(R Z2778 u62 62)⟩,⟨⟨(R Z347 u79 79),(R Z4012 u121 121),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1161,Z1971,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z548,Z4099,Z548,Z548⟩,(R u82 Z1329 82),Z2198,Z3586⟩,⟨(R u15 Z779 15),(R u29 Z1464 29),(R u40 Z2446 40),Z3774⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3936,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z999 82),Z1794,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨(R u1 Z411 1),(R Z4031 u121 121),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1200,(R u40 Z2027 40),Z3335⟩,⟨⟨Z605,Z4118,Z605,Z605⟩,(R Z1388 u95 95),Z2231,Z3619⟩,⟨Z797,(R u126 Z1541 126),(R u34 (R u18 Z2560 18) 34),Z3810⟩⟩,⟨⟨⟨Z249,Z3955,Z249,Z249⟩,(R u29 Z1043 29),(R Z1850 u104 104),(R Z2991 u62 62)⟩,⟨⟨Z455,Z4065,Z455,Z455⟩,Z1225,Z2088,Z3464⟩,⟨⟨(R u29 (R u15 Z632 15) 29),(R (R Z4136 u112 112) u117 117),(R u29 (R u15 Z632 15) 29),(R u29 (R u15 Z632 15) 29)⟩,Z1406,Z2269,Z3684⟩,⟨(R u82 (R u65 Z864 65) 82),Z1646,Z2647,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z935,(R u98 Z1732 98),Z2697⟩,⟨⟨(R u15 Z315 15),(R Z3999 u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,(R u82 Z1121 82),(R u40 (R u34 Z1917 34) 40),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u15 Z524 15),(R Z4086 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u18 Z1293 18),(R u98 Z2161 98),Z3543⟩,⟨⟨Z722,(R Z4160 u117 117),Z722,Z722⟩,Z1433,(R Z2355 u62 62),Z3741⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3923,(R u65 Z130 65),(R u65 Z130 65)⟩,Z966,Z1768,Z2795⟩,⟨⟨Z380,Z4019,Z380,Z380⟩,(R (R Z1180 u95 95) u119 119),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u63 Z3272 63)⟩,⟨⟨(R Z560 u79 79),(R Z4105 u112 112),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1337,(R (R Z2217 u111 111) u123 123),Z3593⟩,⟨(R u15 Z783 15),(R (R (R u29 Z1471 29) u31 31) u61 61),(R u40 Z2453 40),Z3791⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3942,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1009 82),(R u40 (R u34 Z1800 34) 40),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4037,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1210,(R u40 Z2031 40),Z3353⟩,⟨⟨Z613,Z4122,Z613,Z613⟩,(R (R Z1392 u95 95) u123 123),Z2239,Z3635⟩,⟨Z817,Z1606,(R u98 (R u82 Z2586 82) 98),Z3823⟩⟩,⟨⟨⟨Z281,Z3959,Z281,Z281⟩,(R (R Z1074 u93 93) u117 117),Z1866,(R Z3015 u121 121)⟩,⟨⟨Z489,(R Z4069 u109 109),Z489,Z489⟩,Z1229,(R Z2112 u109 109),Z3488⟩,⟨⟨(R u29 Z638 29),Z4141,(R u29 Z638 29),(R u29 Z638 29)⟩,Z1412,Z2281,Z3697⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1655 u95 95) u128 128),Z2655,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3908 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,Z940,(R u98 Z1739 98),Z2719⟩,⟨⟨Z323,Z4004,Z323,Z323⟩,Z1135,(R u98 Z1938 98),(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨(R u15 Z530 15),Z4091,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u18 Z1305 18),Z2172,Z3560⟩,⟨(R u15 Z729 15),Z1439,(R u63 Z2388 63),Z3746⟩⟩,⟨⟨⟨Z175,Z3928,Z175,Z175⟩,(R u18 Z972 18),Z1778,Z2870⟩,⟨⟨Z391,Z4023,Z391,Z391⟩,Z1185,(R u40 Z2014 40),Z3318⟩,⟨⟨Z590,(R Z4109 u117 117),Z590,Z590⟩,Z1349,(R (R Z2221 u111 111) u123 123),Z3598⟩,⟨(R u15 Z787 15),(R u29 Z1502 29),Z2511,Z3797⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3947,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1021,(R u40 (R u34 Z1811 34) 40),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),(R Z4041 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,Z2067,Z3422⟩,⟨⟨Z617,(R Z4127 u109 109),Z617,Z617⟩,Z1397,Z2243,Z3642⟩,⟨(R (R Z828 u79 79) u112 112),Z1623,(R (R Z2615 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨Z288,Z3984,Z288,Z288⟩,(R u18 Z1083 18),Z1874,Z3087⟩,⟨⟨(R Z507 u66 66),Z4073,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u29 Z1236 29),(R u34 Z2122 34),Z3495⟩,⟨⟨Z671,Z4145,Z671,Z671⟩,Z1418,(R Z2297 u61 61),Z3718⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1663 1) 34),Z2670,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z914 82),(R u98 (R u65 Z1692 65) 98),Z2680⟩,⟨⟨(R u15 Z302 15),Z3992,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1107 82),(R (R Z1903 u109 109) u117 117),(R Z3096 u59 59)⟩,⟨⟨Z515,Z4079,Z515,Z515⟩,(R u29 Z1254 29),(R u98 Z2145 98),Z3521⟩,⟨⟨Z714,Z4150,Z714,Z714⟩,Z1425,Z2330,Z3725⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3914,(R u1 Z104 1),(R u1 Z104 1)⟩,Z952,Z1751,Z2753⟩,⟨⟨Z336,Z4009,Z336,Z336⟩,(R (R Z1155 u31 31) u55 55),(R u40 Z1959 40),(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨Z542,Z4096,Z542,Z542⟩,(R u82 Z1323 82),(R Z2193 u59 59),Z3578⟩,⟨(R (R u15 Z750 15) u31 31),(R u29 Z1452 29),(R u63 Z2399 63),Z3763⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3933,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z985 18),Z1790,(R u40 Z2878 40)⟩,⟨⟨(R Z404 u104 104),Z4028,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1192,(R u40 Z2021 40),Z3327⟩,⟨⟨Z599,(R Z4115 u112 112),Z599,Z599⟩,(R (R Z1367 u31 31) u59 59),Z2228,Z3614⟩,⟨Z793,Z1538,Z2541,Z3806⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3952 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u29 Z1037 29),(R u98 Z1839 98),Z2968⟩,⟨⟨(R u65 Z449 65),Z4046,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1222,Z2080,Z3460⟩,⟨⟨(R u29 Z628 29),(R Z4133 u112 112),(R u29 Z628 29),(R u29 Z628 29)⟩,Z1402,Z2258,Z3668⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1631 u31 31),(R (R Z2641 u119 119) u123 123),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3900,(R u65 Z29 65),(R u65 Z29 65)⟩,Z924,(R u34 Z1723 34),Z2691⟩,⟨⟨(R u15 Z309 15),Z3996,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u82 Z1115 82),(R u34 Z1910 34),Z3117⟩,⟨⟨(R u15 Z519 15),(R Z4083 u109 109),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1287 u93 93) u121 121),(R u98 Z2154 98),Z3539⟩,⟨⟨Z719,Z4156,Z719,Z719⟩,Z1429,Z2342,Z3737⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3920,(R u65 Z127 65),(R u65 Z127 65)⟩,Z963,Z1764,(R Z2779 u62 62)⟩,⟨⟨(R Z352 u79 79),Z4013,(R Z352 u79 79),(R Z352 u79 79)⟩,(R (R Z1177 u95 95) u119 119),(R Z1984 u55 55),(R u63 Z3269 63)⟩,⟨⟨Z554,Z4100,Z554,Z554⟩,(R u82 Z1331 82),Z2200,Z3587⟩,⟨(R u15 Z780 15),(R (R u29 Z1468 29) u31 31),Z2448,Z3786⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3937 u121 121),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1000 82),Z1795,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4032,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,(R u40 Z2028 40),Z3337⟩,⟨⟨Z606,(R Z4119 u117 117),Z606,Z606⟩,(R (R Z1389 u95 95) u123 123),Z2233,Z3620⟩,⟨Z803,(R u126 Z1542 126),(R u34 (R u18 Z2561 18) 34),Z3813⟩⟩,⟨⟨⟨Z261,(R Z3956 u117 117),Z261,Z261⟩,Z1046,Z1852,(R u126 Z3003 126)⟩,⟨⟨Z459,Z4066,Z459,Z459⟩,Z1226,Z2089,Z3465⟩,⟨⟨(R u15 Z633 15),(R Z4137 u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,Z1407,(R Z2270 u112 112),Z3686⟩,⟨(R u82 (R u65 Z866 65) 82),Z1649,Z2652,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3905,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z936,(R u98 Z1735 98),Z2699⟩,⟨⟨(R u15 Z317 15),(R Z4000 u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1126,(R u34 Z1922 34),(R Z3121 u123 123)⟩,⟨⟨(R u15 Z525 15),Z4088,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u18 Z1297 18),(R u98 Z2163 98),Z3545⟩,⟨⟨Z723,(R Z4162 u121 121),Z723,Z723⟩,Z1436,(R u126 Z2374 126),Z3742⟩⟩,⟨⟨⟨Z139,Z3925,Z139,Z139⟩,Z967,Z1769,(R u126 Z2799 126)⟩,⟨⟨Z382,Z4020,Z382,Z382⟩,(R (R Z1181 u95 95) u119 119),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u63 Z3273 63)⟩,⟨⟨(R Z564 u79 79),Z4106,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1341,(R Z2218 u111 111),Z3594⟩,⟨(R u15 Z784 15),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2458,Z3792⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3943,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1010 82),(R u34 Z1801 34),Z2920⟩,⟨⟨(R u1 Z424 1),Z4038,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1211,(R u40 Z2034 40),Z3382⟩,⟨⟨Z614,(R (R Z4124 u109 109) u112 112),Z614,Z614⟩,(R (R Z1393 u95 95) u123 123),Z2240,Z3637⟩,⟨Z820,Z1617,(R u98 (R u82 Z2587 82) 98),Z3826⟩⟩,⟨⟨⟨Z282,Z3981,Z282,Z282⟩,Z1076,Z1867,Z3071⟩,⟨⟨Z497,(R Z4070 u112 112),Z497,Z497⟩,Z1230,(R (R Z2115 u109 109) u121 121),Z3489⟩,⟨⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z4142,(R (R (R Z667 u79 79) u93 93) u109 109),(R (R (R Z667 u79 79) u93 93) u109 109)⟩,Z1413,Z2283,Z3703⟩,⟨(R u82 Z901 82),(R (R Z1656 u95 95) u128 128),Z2656,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3909 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,Z941,(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z329,Z4005,Z329,Z329⟩,Z1141,(R u98 Z1948 98),(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨(R u15 Z531 15),Z4092,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u18 Z1306 18),Z2174,Z3572⟩,⟨(R u15 Z735 15),Z1440,(R u63 (R u15 Z2392 15) 63),Z3747⟩⟩,⟨⟨⟨Z184,Z3929,Z184,Z184⟩,(R u18 Z974 18),Z1779,(R u40 Z2871 40)⟩,⟨⟨Z400,(R Z4024 u109 109),Z400,Z400⟩,Z1187,(R u40 Z2016 40),Z3319⟩,⟨⟨Z593,Z4110,Z593,Z593⟩,Z1355,(R (R Z2222 u111 111) u123 123),Z3601⟩,⟨Z788,(R u29 Z1503 29),Z2512,Z3799⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3948,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1023,(R u40 (R u34 Z1812 34) 40),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1215,Z2070,Z3424⟩,⟨⟨Z618,(R (R Z4128 u109 109) u117 117),Z618,Z618⟩,Z1398,Z2247,Z3644⟩,⟨Z830,(R Z1627 u31 31),(R (R Z2616 u55 55) u59 59),Z3835⟩⟩,⟨⟨⟨Z293,Z3987,Z293,Z293⟩,(R u18 Z1087 18),Z1875,Z3091⟩,⟨⟨(R Z509 u66 66),(R Z4074 u117 117),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u29 Z1242 29),(R u34 Z2125 34),Z3496⟩,⟨⟨Z678,Z4146,Z678,Z678⟩,Z1420,(R Z2299 u61 61),Z3719⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1666 1) 34),Z2671,Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
