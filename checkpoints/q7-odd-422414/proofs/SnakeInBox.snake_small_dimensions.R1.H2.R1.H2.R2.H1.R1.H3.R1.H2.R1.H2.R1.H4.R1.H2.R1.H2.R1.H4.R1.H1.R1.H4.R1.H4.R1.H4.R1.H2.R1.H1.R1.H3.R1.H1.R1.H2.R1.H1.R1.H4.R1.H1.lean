import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 101717107859607) (lf 15906726093) (lf 17314168838)) (node (lf 14429659287) (lf 3825606689) (lf 3178785) (lf 14429659287)) (node (lf 10625473221738958618640) (lf 5302181903) (lf 3309923) (lf 10625473221738958618640)) (node (lf 15906349229) (lf 12765570287955625001034) (lf 126454441230366) (lf 15906349229))) (node (node (lf 112161730035853) (lf 466985) (lf 134156727894194) (lf 112161730035853)) (node (lf 32437673631771) (lf 56630151012359) (lf 3277107) (lf 32437673631771)) (node (lf 56628540203047) (lf 63228026216531) (lf 3375473) (lf 56628540203047)) (node (lf 3288719405) (lf 6376087639) (lf 128655343566906) (lf 3288719405))) (node (node (lf 113811198828687) (lf 103916399648939) (lf 206715166064696) (lf 113811198828687)) (node (lf 14698373275) (lf 15638143177) (lf 3547567) (lf 14698373275)) (node (lf 12416524455) (lf 14832836821) (lf 3219847) (lf 12416524455)) (node (lf 1378133375436881971) (lf 57731273252903) (lf 1378133375436881971) (lf 1378133375436881971))) (node (node (lf 1728691) (lf 103916399599773) (lf 3293443) (lf 1728691)) (node (lf 86441664369572064459407374) (lf 128656686547147) (lf 3359063) (lf 86441664369572064459407374)) (node (lf 10994736874783114616842) (lf 972895731106496662) (lf 128652524994576) (lf 10994736874783114616842)) (node (lf 7852204085) (lf 15638003880) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 2617434119) (lf 828762948696850582) (lf 7315726385) (lf 2617434119)) (node (lf 12282224791) (lf 1441185969645944864) (lf 3260709) (lf 12282224791)) (node (lf 88521223381137) (lf 113813011087502) (lf 3424615) (lf 88521223381137)) (node (lf 11142112670088899674150) (lf 120960977617098) (lf 1425454) (lf 11142112670088899674150))) (node (node (lf 43433863553039) (lf 101717040857256) (lf 7852679253) (lf 43433863553039)) (node (lf 50029859659787) (lf 118211393167559) (lf 3506487) (lf 50029859659787)) (node (lf 100617059377319) (lf 14430150867) (lf 3424627) (lf 100617059377319)) (node (lf 3288702993) (lf 6376054815) (lf 1785946) (lf 3288702993))) (node (node (lf 720655664502898824) (lf 103366643826858) (lf 2007229) (lf 720655664502898824)) (node (lf 8117414157133615939732) (lf 58829979623499) (lf 3260741) (lf 8117414157133615939732)) (node (lf 11879653513) (lf 48934106587159) (lf 3408255) (lf 11879653513)) (node (lf 12282405043) (lf 1612345298024710182) (lf 12282405043) (lf 12282405043))) (node (node (lf 99516339658901) (lf 12684992669) (lf 3449251) (lf 99516339658901)) (node (lf 87971601793174) (lf 6241755211) (lf 3391835) (lf 87971601793174)) (node (lf 129205167055019) (lf 1777753) (lf 117657945423896) (lf 129205167055019)) (node (lf 16443154611) (lf 1630362445917274154) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 109962438312073) (lf 3825655861) (lf 1666395641519816786) (lf 109962438312073)) (node (lf 1253401) (lf 1745101) (lf 3309863) (lf 1253401)) (node (lf 1417385) (lf 647245) (lf 3391851) (lf 1417385)) (node (lf 97318524510375) (lf 1567303803253391388) (lf 119858981978166) (lf 97318524510375))) (node (node (lf 25840603750407) (lf 33539064487963) (lf 16443662517) (lf 25840603750407)) (node (lf 102815008792731) (lf 117661570236615) (lf 3473723) (lf 102815008792731)) (node (lf 100067236446375) (lf 16309248211) (lf 3342709) (lf 100067236446375)) (node (lf 401425) (lf 194620672491619) (lf 1982578) (lf 401425))) (node (node (lf 1269909) (lf 1548349) (lf 778303) (lf 1269909)) (node (lf 1302559) (lf 58829979607051) (lf 3211591) (lf 1302559)) (node (lf 1400875) (lf 47834326425623) (lf 3539327) (lf 1400875)) (node (lf 12550856883) (lf 127558852591782) (lf 12550856883) (lf 12550856883))) (node (node (lf 47830836387863) (lf 516127) (lf 3383707) (lf 47830836387863)) (node (lf 1318945) (lf 7315628109) (lf 3178845) (lf 1318945)) (node (lf 3288703019) (lf 5973286937) (lf 128653330300956) (lf 3288703019)) (node (lf 1499191) (lf 129758144512202) (lf 1499191) (lf 1499191)))) (node (node (node (lf 2885902347) (lf 466999) (lf 134706483716307) (lf 2885902347)) (node (lf 7969822186296669536392) (lf 56630151028807) (lf 3408175) (lf 7969822186296669536392)) (node (lf 30239724216359) (lf 1728595) (lf 3178861) (lf 30239724216359)) (node (lf 96768768688270) (lf 121510733389981) (lf 113262180548666) (lf 96768768688270))) (node (node (lf 81605370723237347941498886) (lf 11584834534455804051498) (lf 7852466233) (lf 81605370723237347941498886)) (node (lf 120409073885339) (lf 729161) (lf 3375425) (lf 120409073885339)) (node (lf 3288670247) (lf 7852466261) (lf 3449251) (lf 3288670247)) (node (lf 1466419) (lf 15705358563) (lf 1466419) (lf 1466419))) (node (node (lf 1466519) (lf 4094009373) (lf 3195139) (lf 1466519)) (node (lf 17044242358287) (lf 129206509478091) (lf 3490127) (lf 17044242358287)) (node (lf 58827831894059) (lf 12617996333166656798742) (lf 100065222246416) (lf 58827831894059)) (node (lf 1482805) (lf 7047274537) (lf 1482805) (lf 1482805))) (node (node (lf 47832447049751) (lf 4228243487) (lf 3359007) (lf 47832447049751)) (node (lf 2214846481) (lf 15906611405) (lf 3318163) (lf 2214846481)) (node (lf 11879686315) (lf 119311374647496) (lf 113260301500446) (lf 11879686315)) (node (lf 11437260579666835947542) (lf 1941613) (lf 11437260579666835947542) (lf 11437260579666835947542))))) (node (node (node (node (lf 1543626759) (lf 828762948696850582) (lf 15906726061) (lf 1543626759)) (node (lf 100615985504407) (lf 11806195463340117327904) (lf 3244321) (lf 100615985504407)) (node (lf 88521357631641) (lf 12322848423038629232654) (lf 3342691) (lf 88521357631641)) (node (lf 1433647) (lf 12765570287955625000986) (lf 128653464518686) (lf 1433647))) (node (node (lf 1171471) (lf 466969) (lf 134156727763122) (lf 1171471)) (node (lf 50029859676187) (lf 56630687883271) (lf 3326259) (lf 50029859676187)) (node (lf 56628540137479) (lf 1522279351986061395) (lf 3457393) (lf 56628540137479)) (node (lf 3288719401) (lf 6376087631) (lf 1687630) (lf 3288719401))) (node (node (lf 113260302041231) (lf 103916399583387) (lf 1693417238545760312) (lf 113260302041231)) (node (lf 1286173) (lf 15638012041) (lf 3178821) (lf 1286173)) (node (lf 11342766217) (lf 16443449557) (lf 3416479) (lf 11342766217)) (node (lf 1378164161762459699) (lf 1612345848116297798) (lf 1378164161762459699) (lf 1378164161762459699))) (node (node (lf 945853788618670228) (lf 12685107373) (lf 3326211) (lf 945853788618670228)) (node (lf 88521357615255) (lf 128657491853515) (lf 3424599) (lf 88521357615255)) (node (lf 10994736881380184383498) (lf 118761685926038) (lf 86871619387416) (lf 10994736881380184383498)) (node (lf 7852236853) (lf 1925227) (lf 7852236853) (lf 7852236853)))) (node (node (node (lf 4765048839) (lf 101167352037526) (lf 860209) (lf 4765048839)) (node (lf 14429708439) (lf 1441185969377509408) (lf 3309861) (lf 14429708439)) (node (lf 88521290514576) (lf 13893189774) (lf 3457383) (lf 88521290514576)) (node (lf 11142112670088899674126) (lf 120960977617050) (lf 102266795671606) (lf 11142112670088899674126))) (node (node (lf 25840603750411) (lf 101716906541208) (lf 7852679221) (lf 25840603750411)) (node (lf 50031738740763) (lf 127007486189767) (lf 3522871) (lf 50031738740763)) (node (lf 127005338443943) (lf 133605361377491) (lf 3228021) (lf 127005338443943)) (node (lf 401453) (lf 6375989279) (lf 126458467762266) (lf 401453))) (node (node (lf 792713258540826760) (lf 103366643826842) (lf 1941693) (lf 792713258540826760)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 3293509) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 52232775721031) (lf 3441023) (lf 15637815465)) (node (lf 133602945179827) (lf 127008828350631) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 117108525703317) (lf 516155) (lf 3482023) (lf 117108525703317)) (node (lf 87971601793166) (lf 7315497035) (lf 3440987) (lf 87971601793166)) (node (lf 102266259734699) (lf 5973401685) (lf 1245208) (lf 102266259734699)) (node (lf 12685090997) (lf 1630361895557480490) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 1812062219) (lf 3825655861) (lf 1666395641519816754) (lf 1812062219)) (node (lf 119309428072601) (lf 14228750536) (lf 3244331) (lf 119309428072601)) (node (lf 1482925) (lf 647241) (lf 3441003) (lf 1482925)) (node (lf 97318524510351) (lf 14832853205) (lf 1490998) (lf 97318524510351))) (node (node (lf 43432789794823) (lf 33539064422427) (lf 134706416484532) (lf 43432789794823)) (node (lf 120407194837147) (lf 126457663258823) (lf 3522875) (lf 120407194837147)) (node (lf 126455515512999) (lf 5973385299) (lf 3252619) (lf 126455515512999)) (node (lf 97318524526737) (lf 194621209362531) (lf 128658296356966) (lf 97318524526737))) (node (node (lf 1466517) (lf 4094124085) (lf 25636356158) (lf 1466517)) (node (lf 18144022454295) (lf 12175256455500821782538) (lf 3342663) (lf 18144022454295)) (node (lf 32438747504683) (lf 12617996333166656897094) (lf 83572547584016) (lf 32438747504683)) (node (lf 133603213631667) (lf 127008761233574) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 47832447000599) (lf 4228341791) (lf 3211535) (lf 47832447000599)) (node (lf 18144022470681) (lf 14832738507) (lf 3244381) (lf 18144022470681)) (node (lf 4094009387) (lf 12691760790363645214744) (lf 95668115193886) (lf 4094009387)) (node (lf 31339772796951) (lf 129758144512170) (lf 31339772796951) (lf 31339772796951)))) (node (node (node (lf 5033517067) (lf 3825655849) (lf 134706483716275) (lf 5033517067)) (node (lf 7969822190145161576584) (lf 56630687899719) (lf 3457327) (lf 7969822190145161576584)) (node (lf 56628003282983) (lf 50033618231379) (lf 3244397) (lf 56628003282983)) (node (lf 96768768655502) (lf 14832853149) (lf 119859250413626) (lf 96768768655502))) (node (node (lf 96217938927759) (lf 11584834534455804051482) (lf 206715971502168) (lf 96217938927759)) (node (lf 12550660251) (lf 14564270279) (lf 3440961) (lf 12550660251)) (node (lf 3825541159) (lf 7852499029) (lf 3473785) (lf 3825541159)) (node (lf 32439284441139) (lf 16242229475) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 1728663) (lf 11658617006051033448476) (lf 3227907) (lf 1728663)) (node (lf 86441664369572614550798358) (lf 129207314784459) (lf 3244369) (lf 86441664369572614550798358)) (node (lf 58827026554891) (lf 12617996332616565440534) (lf 102264245534736) (lf 58827026554891)) (node (lf 4094074931) (lf 7047274537) (lf 4094074931) (lf 4094074931))) (node (node (lf 47832446984199) (lf 4094107697) (lf 3440927) (lf 47832446984199)) (node (lf 2214830105) (lf 1062970472097464460) (lf 3514795) (lf 2214830105)) (node (lf 12684992683) (lf 119311240331416) (lf 117658348077086) (lf 12684992683)) (node (lf 11437260579666835849238) (lf 7315742797) (lf 11437260579666835849238) (lf 11437260579666835849238))))) (node (node (node (node (lf 2617368583) (lf 101167352135846) (lf 130307833036972) (lf 2617368583)) (node (lf 118208171548823) (lf 1441185969646010416) (lf 3178789) (lf 118208171548823)) (node (lf 88521357631633) (lf 113813078204559) (lf 3359079) (lf 88521357631633)) (node (lf 26941189316623) (lf 12765570287955624935450) (lf 133051511095326) (lf 26941189316623))) (node (node (lf 17043571204107) (lf 101717107974297) (lf 133605831098546) (lf 17043571204107)) (node (lf 50031738724379) (lf 12027664488512367419398) (lf 3359031) (lf 50031738724379)) (node (lf 10847144907794660253702) (lf 1522279352254496851) (lf 3482023) (lf 10847144907794660253702)) (node (lf 3288719377) (lf 6376087583) (lf 119861129461846) (lf 3288719377))) (node (node (lf 113261375897743) (lf 102816351084699) (lf 2007277) (lf 113261375897743)) (node (lf 6936696433977169445004) (lf 1663051) (lf 3195205) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 1761367) (lf 3359103) (lf 15637749927)) (node (lf 1378164162030895155) (lf 1612345848116297766) (lf 1378164162030895155) (lf 1378164162030895155))) (node (node (lf 10537345173) (lf 12685107357) (lf 3350935) (lf 10537345173)) (node (lf 88521357615247) (lf 128657491869899) (lf 3490135) (lf 88521357615247)) (node (lf 102816082665643) (lf 118761685827734) (lf 100065759117336) (lf 102816082665643)) (node (lf 12416622771) (lf 1630362445917470794) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 92919001391241) (lf 100617260679318) (lf 202317388120112) (lf 92919001391241)) (node (lf 14429905047) (lf 178126521466952) (lf 3326245) (lf 14429905047)) (node (lf 88521156264080) (lf 13893157006) (lf 3539303) (lf 88521156264080)) (node (lf 11142112670088899641358) (lf 120960977551514) (lf 113261912113206) (lf 11142112670088899641358))) (node (node (lf 43432789794827) (lf 1531963) (lf 1675403390463148084) (lf 43432789794827)) (node (lf 10404368998033204142090) (lf 127008023060679) (lf 3359035) (lf 10404368998033204142090)) (node (lf 127005875314855) (lf 14698602707) (lf 3277173) (lf 127005875314855)) (node (lf 3288670225) (lf 1859683) (lf 1884262) (lf 3288670225))) (node (node (lf 792721505079378060) (lf 103366643761306) (lf 1810621) (lf 792721505079378060)) (node (lf 8117414155484147122316) (lf 50033081278475) (lf 3342661) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 52232775720983) (lf 3473791) (lf 15637881001)) (node (lf 12550840499) (lf 127558852821190) (lf 12550840499) (lf 12550840499))) (node (node (lf 1237015) (lf 516151) (lf 3514795) (lf 1237015)) (node (lf 87971601760398) (lf 761933) (lf 3490139) (lf 87971601760398)) (node (lf 128654538801323) (lf 5973401673) (lf 102265050841116) (lf 128654538801323)) (node (lf 12416622741) (lf 130307900137643) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 2885804043) (lf 3825655849) (lf 1666395641519685682) (lf 2885804043)) (node (lf 6789122479188201341064) (lf 1630279) (lf 3309867) (lf 6789122479188201341064)) (node (lf 12081004712) (lf 647185) (lf 3457387) (lf 12081004712)) (node (lf 96218744414351) (lf 121510733455517) (lf 126456051843126) (lf 96218744414351))) (node (node (lf 43433863667727) (lf 32439015923739) (lf 7852597337) (lf 43433863667727)) (node (lf 12550643867) (lf 126458200129735) (lf 3277117) (lf 12550643867)) (node (lf 126456052383911) (lf 6241820755) (lf 3375481) (lf 126456052383911)) (node (lf 97318524493969) (lf 194621209395299) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 1728661) (lf 4094124077) (lf 3162371) (lf 1728661)) (node (lf 18144022454287) (lf 12175328513094859710474) (lf 3244363) (lf 18144022454287)) (node (lf 58827026571307) (lf 12617996333166656897046) (lf 86871082516496) (lf 58827026571307)) (node (lf 16308953267) (lf 1908841) (lf 16308953267) (lf 16308953267))) (node (node (lf 30238650327047) (lf 4228309039) (lf 3244303) (lf 30238650327047)) (node (lf 2214846493) (lf 15906480331) (lf 3277149) (lf 2214846493)) (node (lf 7315234859) (lf 119311441764505) (lf 100066161770526) (lf 7315234859)) (node (lf 30239992635415) (lf 129758144315562) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 95118293082253) (lf 3825655833) (lf 134706483585203) (lf 95118293082253)) (node (lf 7969822190145161560200) (lf 56630687948871) (lf 3522863) (lf 7969822190145161560200)) (node (lf 56628540153895) (lf 63227757764691) (lf 3342701) (lf 56628540153895)) (node (lf 96218677297294) (lf 14832803997) (lf 1523770) (lf 96218677297294))) (node (node (lf 113810124972175) (lf 11584834534455803985946) (lf 206715971502136) (lf 113810124972175)) (node (lf 14698143899) (lf 15638012103) (lf 3473729) (lf 14698143899)) (node (lf 3825606697) (lf 14564368595) (lf 3539321) (lf 3825606697)) (node (lf 63225610018867) (lf 16242262243) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 1466523) (lf 103916399665309) (lf 3260675) (lf 1466523)) (node (lf 86441664369572614550798350) (lf 129207314800843) (lf 3293523) (lf 86441664369572614550798350)) (node (lf 58827831861259) (lf 119311441748167) (lf 119856431841296) (lf 58827831861259)) (node (lf 7852171315) (lf 860233) (lf 7852171315) (lf 7852171315))) (node (node (lf 10671562903) (lf 4094107681) (lf 3490079) (lf 10671562903)) (node (lf 2214830097) (lf 1695823) (lf 3162467) (lf 2214830097)) (node (lf 15906218155) (lf 1794139) (lf 119857371365406) (lf 15906218155)) (node (lf 11437260579116744491030) (lf 7315742765) (lf 11437260579116744491030) (lf 11437260579116744491030))))) (node (node (node (node (lf 4764852231) (lf 101167352135830) (lf 893033) (lf 4764852231)) (node (lf 118209782161559) (lf 1441185969646010400) (lf 3227941) (lf 118209782161559)) (node (lf 88521357598865) (lf 13893189830) (lf 3408231) (lf 88521357598865)) (node (lf 25841409253391) (lf 12765570287405265141786) (lf 102266258800686) (lf 25841409253391))) (node (node (lf 25839664226311) (lf 101717107875993) (lf 2007157) (lf 25839664226311)) (node (lf 32437673615371) (lf 12027736546106405347334) (lf 3424567) (lf 32437673615371)) (node (lf 10847144912192706764806) (lf 133605092925651) (lf 3391859) (lf 10847144912192706764806)) (node (lf 401455) (lf 6376054863) (lf 1753174) (lf 401455))) (node (node (lf 1187857) (lf 846779546229620890) (lf 2007261) (lf 1187857)) (node (lf 8117288054694580748428) (lf 50033081294923) (lf 3227973) (lf 8117288054694580748428)) (node (lf 12416589993) (lf 48934106587207) (lf 3383707) (lf 12416589993)) (node (lf 102816619602099) (lf 1612345848116068390) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 14295441557) (lf 12685058205) (lf 3416479) (lf 14295441557)) (node (lf 88521357582479) (lf 630859) (lf 3211609) (lf 88521357582479)) (node (lf 129204361732267) (lf 118211594469526) (lf 102264782405656) (lf 129204361732267)) (node (lf 12685058227) (lf 1630362445917470762) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 110511187435657) (lf 1515577) (lf 1990771) (lf 110511187435657)) (node (lf 118209782210711) (lf 1679561) (lf 3162407) (lf 118209782210711)) (node (lf 160532187676712) (lf 113813011087502) (lf 3359083) (lf 160532187676712)) (node (lf 11142112669538808283150) (lf 120410617757850) (lf 117659958689846) (lf 11142112669538808283150))) (node (node (lf 43433863536651) (lf 33539064487979) (lf 16443662549) (lf 43433863536651)) (node (lf 10671595675) (lf 127008023109831) (lf 3391803) (lf 10671595675)) (node (lf 127005875364007) (lf 16309215443) (lf 3309941) (lf 127005875364007)) (node (lf 401449) (lf 63229100089443) (lf 1917034) (lf 401449))) (node (node (lf 792721505079361672) (lf 102816283967642) (lf 134156258083004) (lf 792721505079361672)) (node (lf 8117414157133615890572) (lf 58829174300683) (lf 3162439) (lf 8117414157133615890572)) (node (lf 15637749897) (lf 48934106488855) (lf 3506559) (lf 15637749897)) (node (lf 16308936883) (lf 127558852821158) (lf 16308936883) (lf 16308936883))) (node (node (lf 30238650343447) (lf 516143) (lf 3547567) (lf 30238650343447)) (node (lf 87421510402190) (lf 893005) (lf 3539291) (lf 87421510402190)) (node (lf 128655344107691) (lf 5973401625) (lf 1277980) (lf 128655344107691)) (node (lf 16443187381) (lf 129207851638955) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 5033287691) (lf 3825655833) (lf 1666395090623021106) (lf 5033287691)) (node (lf 7969714099905612644488) (lf 47834058006599) (lf 3359023) (lf 7969714099905612644488)) (node (lf 1368103) (lf 1513252360850833424) (lf 3539307) (lf 1368103)) (node (lf 96768768688294) (lf 14832853197) (lf 128655075131446) (lf 96768768688294))) (node (node (lf 81605370651179753903570950) (lf 94902964506261946789871642) (lf 7852597305) (lf 81605370651179753903570950)) (node (lf 14698127515) (lf 5973286983) (lf 3350935) (lf 14698127515)) (node (lf 126456052433063) (lf 6241853525) (lf 3424633) (lf 126456052433063)) (node (lf 97318457409704) (lf 133606435250403) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 1269911) (lf 4094124061) (lf 3187075) (lf 1269911)) (node (lf 18144022421519) (lf 120410416455883) (lf 3342667) (lf 18144022421519)) (node (lf 32438747488267) (lf 12617969311018801217558) (lf 95667175669776) (lf 32438747488267)) (node (lf 16308986035) (lf 860263) (lf 16308986035) (lf 16308986035))) (node (node (lf 47830836371463) (lf 4228309023) (lf 3277083) (lf 47830836371463)) (node (lf 2214846489) (lf 13758980237) (lf 3342685) (lf 2214846489)) (node (lf 7315365933) (lf 119311441666201) (lf 102265185058846) (lf 7315365933)) (node (lf 11437260579666835947558) (lf 129207784521898) (lf 11437260579666835947558) (lf 11437260579666835947558)))) (node (node (node (lf 112710479126669) (lf 466997) (lf 134156727894226) (lf 112710479126669)) (node (lf 1269787) (lf 47834057990151) (lf 3162419) (lf 1269787)) (node (lf 30239724199943) (lf 63228026200147) (lf 3285391) (lf 30239724199943)) (node (lf 1450033) (lf 14832738461) (lf 126456320278586) (lf 1450033))) (node (node (lf 113811198713999) (lf 11584834533905444192282) (lf 206715971371064) (lf 113811198713999)) (node (lf 120409073901723) (lf 13490512009) (lf 3522881) (lf 120409073901723)) (node (lf 11879653543) (lf 16443416787) (lf 3187075) (lf 11879653543)) (node (lf 63225878470707) (lf 1892455) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 1728667) (lf 12685107381) (lf 3285391) (lf 1728667)) (node (lf 86441664369572614550765582) (lf 119860593524939) (lf 3342675) (lf 86441664369572614550765582)) (node (lf 10994520702001000833034) (lf 118761685926086) (lf 1179664) (lf 10994520702001000833034)) (node (lf 4094107701) (lf 860201) (lf 4094107701) (lf 4094107701))) (node (node (lf 12282175639) (lf 4094042145) (lf 3522847) (lf 12282175639)) (node (lf 2214797329) (lf 5302214671) (lf 3260771) (lf 2214797329)) (node (lf 12685025453) (lf 51133398278219) (lf 1294366) (lf 12685025453)) (node (lf 101717107957927) (lf 1639370194860736556) (lf 101717107957927) (lf 101717107957927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155e0d881a70aad 0xaa42dac32f06bd 0x14122dbc2d90526 0x151c23c45058a8e) (w 0xd8a2ddc4b90b73 0xf5c2d645bd8102 0x17062a384b88b7f 0x170e13880ab01b5)) (q (w 0x14ea2e2c0570495 0x864285843d08d6 0x14ee2d685930786 0x14ea25fc46f097d) (w 0x10641b1808d0b7e 0xa4c16c83f1075a 0x109c14a82af0552 0x14ee1b4842f088a))) (q (q (w 0x12ec2e3c5390a6d 0xda429d85b48b93 0x16d6055859c8a77 0x92c1d280f701b6) (w 0x16a404580570afe 0x14f22e5c06d05ba 0x172c23f843f08de 0x14f6111842700b2)) (q (w 0x16fc2e6c3b70799 0x5a42ce45cf87aa 0x1746137826b0b12 0x174429e832f06cd) (w 0x15ac224844507e6 0x167229ec3070a76 0x172c12485d384d6 0x106420d83ef06ce)))) (q (q (q (w 0x14d423884790a7a 0x15ac11183070886 0x173c29d8449084e 0x11e604083668887) (w 0x16dc29ec3770525 0x11e420c83f105b2 0x125a23cc42f088a 0x16e429a45b78a8e)) (q (w 0x172e1eb843a8b73 0x114a2e7c0590849 0x11f423685d58a9e 0x114a2ecc0df0baf) (w 0x177623885db8a8a 0x151c29a45df8a6a 0x110e23c84428bc3 0xf0c23cc5050a69))) (q (q (w 0x12b22f1c3d70b96 0x177c21f44ad8a8e 0x142e235850a8bbf 0x59c09945e58792) (w 0x8341038141022a 0xeb42f185ac8bcf 0xaa414982d907e2 0x14ec2218295055e)) (q (w 0x110e2178445084e 0x4540b381d50261 0xaac1e983cd028a 0x125e2e084968a77) (w 0xe222f0c5e10949 0x16e406d45e385ba 0x110c2d345b9887a 0x17a615783068887))))) (q (q (q (q (w 0x16ba2f5c14507c1 0x9ac2ed44438886 0xb6418545db88e2 0x11fe237847e8bdb) (w 0xffc24385330a35 0x17be0b4819c8a37 0xfc22f8c1210311 0x111416e83890832)) (q (w 0x69c1454419888e 0x12ec2e88589088f 0x3c421e853708d2 0x81c107822b012e) (w 0x15408a81670262 0x51416182c100b6 0xf341e9842507aa 0xb6414982ab0a76))) (q (q (w 0x10bc21383b707e2 0x179a02ac4450862 0x1542d6422b83aa 0x14ee03f85e68a6f) (w 0x3aa2e8c295061d 0x92a2f9c0ed00ae 0x8aa2fac1d70176 0x8642b5859300fa)) (q (w 0x14d42e5843d06de 0x109c229854508e2 0x8ae1d085bf0862 0x6e42b5853b0b25) (w 0x10f411f836f0432 0x119c29a84af0b96 0x114c2a2854908e2 0xe840a884270156)))) (q (q (q (w 0x86403c85b888cf 0x15bc2f380f50b26 0x92c04f80b500ae 0x15fc233859d03ae) (w 0x16fc2d483a10456 0x10642188449084e 0x15da115c53700aa 0x179a233c57302d2)) (q (w 0x17d42c581d50112 0x9c4135826d08ce 0x112402a822b04de 0x4fc09a40558862) (w 0x104115c199033a 0x45c102859288cf 0x10f41e2820f0432 0x11c423485350a12))) (q (q (w 0xe8422985450a96 0x9ac2d685bf0b52 0xfcc1d684270b3a 0x106c2248249088a) (w 0x110c02a83f3076e 0x1562d78419088a 0x16a220cc0bd0715 0x37220dc5a70742)) (q (w 0xe942bf44438156 0x5640c544458b52 0x14de07c855e88e3 0x14ee137826b0b0d) (w 0x70c242853f093d 0x23c07741c3821e 0x161e10c81f6893f 0x68e0d183df0819)))))) (q (q (q (q (q (w 0x131a2dcc4ad0971 0x4bc1e745e78a66 0xa242dd80de8bef 0x99412545bb84e2) (w 0x17ee02080ea8bf3 0x13622fec26b0511 0x11a425344d989f6 0x17fe2a184ae894f)) (q (w 0x114a300c2650b39 0xb5c1c6454b8a96 0xdd429e4603872e 0x1816235849a8a7b) (w 0x169a303c4bd031a 0x1042c443a7874e 0x1292305c5a30c13 0x17840fd44a58a8e))) (q (q (w 0x183e2e4843e8c1b 0x7ec308c4a50971 0x138e29c84e28c27 0x14d4270c54709c1) (w 0x11ea30ac43f06b2 0x14942a6447b894e 0x63424dc4530936 0x1276237849c8c2f)) (q (w 0xa4a30cc12f0419 0x11b423e4397872e 0x11f610c859288db 0x12240e2845f0941) (w 0x117e261828c838b 0x119608784650919 0x1236126805d0491 0x9b42ba44a182ca)))) (q (q (q (w 0x187603e80e88c37 0xea42bf461f8176 0x188e13685928c43 0x43a312c04101dd) (w 0xedc1f9451b8a36 0x18a605e80e88c4f 0xc32274c54309d1 0xaa4186462b855e)) (q (w 0x11a428483c68c5b 0x164c309828288d3 0x18be09783d08507 0x1512318c12f0339) (w 0x151622982890b82 0x15ce138826f0ae5 0x169a2e0c3d7078d 0xebc2c146218c42))) (q (q (w 0xebc2d746338b0a 0xd8a31bc5b10c6b 0x153a31cc3750652 0x744103454f89f6) (w 0x11ac291463b80fe 0x143e2a3850e88d7 0x11440d286070515 0xb1418c838e8a47)) (q (w 0x14a629c85288a8f 0x8a608881130451 0x110231ec1210a45 0x7ac125463f8a6a) (w 0x16e411d464183ca 0xe8c2d44643850e 0x14fc22a46458b46 0x43c00084850c8f))))) (q (q (q (q (w 0x5560aa815b0c93 0x63a0adc5430a4d 0x125c144452782b2 0x6e410144978316) (w 0x115c22a80008c97 0x115e2ff850688ab 0x17860fd85e10881 0x8f22ffc17902dd)) (q (w 0x6fc11f464d8b72 0x4840c7464f88a2 0x11be23784b28ca3 0xc2a259c1210791) (w 0xb742d1465385ba 0x110232ac3a70836 0xeac2bf465787ae 0x111416e83ab8b46))) (q (q (w 0x114412b86428cb3 0xe4c1cb4643837e 0xe3a1cbc3890727 0xe9c2d1465b817a) (w 0x194622886508cbb 0x7e232fc05b01d1 0xe2a330c2870c22 0x149428a46638182)) (q (w 0x193c1f584b10a2b 0x12c62d8859d02b2 0x14960bd817f0331 0x193a332c13f0331) (w 0x8ea22bc3c908ae 0x150c2884667837e 0x19a623782388a23 0x1672335c3930719)))) (q (q (q (w 0xcac1c7466d8176 0x142629c85088cdf 0x4ce0998141040d 0xc2a29cc3410525) (w 0xbcc20c46718082 0x19ce05e80ee8833 0x83233ac51507d1 0x3a402e86778266)) (q (w 0x191c26146798112 0x1922261c28d0002 0xeb421046478376 0x19f60e9820c8cf7) (w 0xd8a33fc1d3049d 0xb7418346818656 0x7e4308828a8d07 0x7160e2810e8c23))) (q (q (w 0x1a161c782f30715 0x15220e4c1c9040d 0xb34261468789d2 0x10742194689858e) (w 0x183c14341e983d2 0xfac11a8416883b 0xa342f384da846b 0xc6c2614317862e)) (q (w 0x136e15783668867 0x6722f3c0550845 0x12dc26b460f8cca 0xb5600082d508c6) (w 0xfc226bc2230881 0x1a2e16c86658802 0xc22346c10701d9 0x153c27243098046))))))) (q (q (q (q (q (q (w 0x175c2e1454f88a6 0x15262a484528b87 0xd8a266c4cd0519 0x153422945d780b2) (w 0x1a3e07880e88a9b 0x1542272c4fb09c9 0x8fe229823f08de 0x1544255c4c10955)) (q (w 0x874260c45303f2 0x12ac0fe469180e6 0x1a5603c80da8d27 0x81a34bc3d70785) (w 0x131c146469980b6 0xf342f583d2898f 0x12bc2a185488bd7 0xdea2a1c23d095f))) (q (q (w 0x1a6e1af8367010e 0x13b2265c4cb0519 0x1e40fc44ed89f6 0x1a7616f83f089f7) (w 0xe0a257c4af0475 0xd7a1c1c4530d0e 0x50c0084687855e 0x182e30586208023)) (q (w 0x161a31cc0810c71 0x9dc34a458784da 0xa0e31182828d2b 0x2230c4610001) (w 0x1164000446388c6 0x116e22d800088b3 0x43a000c45d0001 0x121c087445d890a)))) (q (q (q (w 0x121e244810e890b 0xa32087c48b021d 0x13241464489898a 0x114e2a88452851b) (w 0x133a245c53f09f9 0x14fc24744c58a7e 0x11662a08458891f 0x14aa244c5410911)) (q (w 0x14cc22d44c98a66 0x1216299848488b7 0x13fa263c533098d 0x147c00044cf8a3e) (w 0x121e28f84868003 0x1372146c51f0519 0x13e423044dd89f2 0x132e27c84ca88c3))) (q (q (w 0x118a251c4b70945 0xcfc0f44463896e 0x12de1d3860a83d3 0x132a27cc3a90d29) (w 0xa1a27ec36d06d6 0x16c33b44ff84ae 0x92c0bd816c8a3f 0x177425c452b849e)) (q (w 0x108419f84248a67 0x14fe1718306867f 0xa5e14f82970985 0x140a299c5330515) (w 0x1724220454188c6 0x6e433d45518516 0x175423680da8b93 0x19ee25f82868c17))))) (q (q (q (q (w 0xa4a28fc0610a3d 0x14021cec39d073e 0xc8e1d9832309ba 0xfc21cfc225040d) (w 0x78421644dd876e 0xc9c20f41e18882 0x78421d4327885e 0x10be043836483c3)) (q (w 0xb8221dc4310841 0xa541b2469585ea 0xbc417483e48d3f 0xf4c15e83ce85e3) (w 0x93c131816c8d43 0x1a9605c824a8d47 0x18a353c1d7049d 0x17410346a980ca))) (q (q (w 0x1ab614e83528d57 0x14c2357c2c50719 0xe5414946b188ca 0x124c0b043998732) (w 0x4c41e74161890a 0x1ace05b838a8927 0x104216dc2db0cc9 0x832332c54b0a52)) (q (w 0xc8435646b583a2 0xcc4212454f8a9e 0x1ade0e9824a8d5b 0x1ae620f80610841) (w 0x178a35dc2d9060d 0xb5c2f446bd867a 0x5ae0be816a8bd3 0x1a1c157805b06c9)))) (q (q (q (w 0x1af61a086bc8d7f 0x113a360c2ab060d 0x17c1c646c383d2 0x18a362c2dd0bc6) (w 0xb042f546c780ce 0x134624484d08d93 0x1b2e0d581af08c9 0xf6e1ed811d0789)) (q (w 0xc32366c07901bd 0xbcc29c46cf8046 0xa3c14883788da3 0x132e265852e86f3) (w 0x1aca0aec15d07d5 0x16c343452f8662 0x17c02b84da8d67 0x1b2636483cc8da7))) (q (q (w 0x12e4220840b0515 0x102e2a585dd0b8e 0xd521c4c05f0711 0x75c12546d58642) (w 0x1b6604480e88daf 0x17ac18382d90779 0x128c26646db851e 0x1b7604180ec8947)) (q (w 0x10f236fc03d01d9 0xc141c746e188fa 0x93a371c32d06ce 0x79c12746e582d2) (w 0x2e412641e7849a 0xc2616283088dcf 0x1ba61a1833d083d 0x1ba2375c1690499)))))) (q (q (q (q (q (w 0x1f407746ed876e 0x5c16a46ef817a 0x1bce111843e8de3 0x17fe0cd85ff0339) (w 0xf3a1c4c3890719 0x10418646f58256 0x1be6270863e8def 0xfdc1f982f505bd)) (q (w 0x69c1eb855085bf 0x110423c83c68aa3 0x33a1e3c22307ae 0x1ab223cc0cb00a2) (w 0x4ac0cb46fb83ae 0x28c1d280dc8dfb 0x54417c83f48147 0x8f42f186590526))) (q (q (w 0x108c25683b90686 0xa1c2d884b9084a 0x17404f84510c86 0xd9c15483630da6) (w 0x18841d5832d00ae 0x15bc12b857f01ea 0x1114060859d016e 0xa2217cc59308fa)) (q (w 0xe4c1c545e384a2 0x1c061a0838a8dff 0x23431047038526 0x1c1e28483c48e0b) (w 0x1352384c3070755 0x45c2f044d5890a 0x1c2e1e683d307aa 0x1c2c1de80590845)))) (q (q (q (w 0xdd41a1856b043a 0xda4036868308a2 0xabc34387050b26 0xeac31084db088a) (w 0x10fc08b860c8687 0xa4c16083d1043a 0x19bc21182d7084e 0x164c1b4806d08a2)) (q (w 0x15ac02c86d30e0a 0xabc34383430102 0xeac31084db088a 0xb042f48292887f) (w 0xd0c21f83bd079a 0x188415786870d06 0x195a1a1c4450756 0x17a6252843f8a6a))) (q (q (w 0x1836331844d0495 0x17a40fc81bf0b3a 0x11442d8805700b2 0x1b41b483430b5a) (w 0xd9c3828593043a 0x1c2416b853d0ad6 0x18841af84450756 0x1a0c1b383b90b9e)) (q (w 0xd0c22283ab0c42 0xb5e16b839686bf 0x18841d5835f0552 0x15c1b14397888a) (w 0x196435e866f0b9f 0xaa41cb8293088a 0x17a631083ab06be 0xee437485d7067d))))) (q (q (q (q (w 0xd0c1cb82930bd2 0x18841d5835f0552 0x1743808362867f 0x8ac2c4439780b2) (w 0x16bc2ce80a10962 0x164c2bf85ad0c6e 0x67c2f144b1849e 0x178e228819b0496)) (q (w 0x178c2ce80a10c9d 0xf2408b81210b12 0x144c25f846f0a12 0x12c40a883eb0a2e) (w 0xe3c2c982c5060a 0x15bc02b870501e6 0xa541a0839506c6 0x18dc2d7857f0b62))) (q (q (w 0x15ac1a185ad067e 0xeac1af83970c72 0x10fa079c621088a 0x83c08b83c90a0a) (w 0xd8c1b48207041a 0x3cc1c5805705f2 0x18dc14a8445072e 0xd7c1a185ad067e)) (q (w 0x173c1c740f38c42 0x111407986590d7a 0xa4a079c3ab0c42 0xd7c15480f305ae) (w 0x3ce1d584450c42 0x3ca16bc49d0315 0x3ce3108445065a 0x104322832d0cb5)))) (q (q (q (w 0xbe60798183096e 0xd9c15d84190e05 0xcb405e808b06c6 0x1043228183096e) (w 0x19ca17cc2f901e6 0x19342fe433f8116 0x67c0a882570683 0x3c4228819b033a)) (q (w 0x191419f865c8687 0x19821afc0f305f2 0xe2a1cac451042e 0x92c02d8397889a) (w 0x1b407883950372 0x2fc077807d0ad6 0xe5607982f90b3a 0x3bc1ca80890b25))) (q (q (w 0x3cc2ce82f9017e 0xeae04580f2872b 0xeae1d5866d01dd 0x3cc17c83950836) (w 0x3cc17c83aa872b 0x106610b86108757 0x3bc222c0590495 0xeac20d80bf089b)) (q (w 0xbe4079839504a2 0x19b407543958b3a 0xe5617c839501e6 0x8ac09a811102dd) (w 0xc341af43ab8bfe 0xaac37f44b185f2 0x22c32a83ab0962 0x8b402b808900b6)))))))) (q (q (q (q (q (q (q (w 0xbe4079835f072a 0x19cc1af80f30ce2 0xdea258c2f901e6 0x24c18582e30522) (w 0x17402f820706c6 0xc3415782a90756 0x106c1ca822d06be 0x3cc07680ef0962)) (q (w 0xf1c2b5429185f2 0xd8c14a83690126 0x16b4115820706ce 0xd7c369805d00be) (w 0x3b407784b10836 0x24e17c80f3022e 0x84008804b0219 0xaa418582d90a7a))) (q (q (w 0x6440b3836706c6 0x3bc04980af00be 0x12c420d829101da 0x4607982f906be) (w 0x4405783430add 0x3cc07780ed013e 0xa1a008c39505f2 0x22c00840218c26)) (q (w 0x4607984b10836 0x24e322833f01e5 0xaca0c8c08b0c51 0x8ae1b383630576) (w 0xc542af4291865a 0xcfe21285b085f3 0x19221a1c32b0849 0x114420c435f82e6)))) (q (q (q (w 0x191405e80f286f7 0xeae3428702872b 0x821e3c12f0415 0x3a2010c4510432) (w 0x1914079808b0da6 0x51409844198836 0xed2098c3cd07a6 0xc0df83cd8a82)) (q (w 0x7dc1e4815902ae 0x14140c4818d03f6 0xa2c25c85b7094a 0x16ba258c12108a2) (w 0x8342c944b782b2 0x16dc0c681170242 0x3f412b85fd0972 0x1742af856f034a))) (q (q (w 0x8c01e866d015e 0x16b404580ed01d2 0x191407984510832 0x106600885890836) (w 0x3cc05e86d901e5 0x12dc2ce45138832 0x5441c7824f05ba 0xa2c25c85b70316)) (q (w 0x16c2b5821701fe 0x1144074807d00b2 0x8c28985930832 0x3cc01e855f034a) (w 0x3cc07580110b12 0x3cc05e8418842f 0x22c0744217842e 0x85c32e83950833))))) (q (q (q (q (w 0x4c42d6421781e6 0xfdc0b583f0872b 0x115a1f8c3ad02d7 0x115e0908159075e) (w 0x12de00881a70b11 0xf8c22b83b9067d 0x115e00885890b5a 0x179c23e86430b61)) (q (w 0x3c42b7859308ae 0xa540088677013e 0x85c07980e306ce 0x19b4057805d00be) (w 0x1542071c0f30da6 0x6fc20a44578446 0xa9626882a48a27 0x3cc071808b01dd))) (q (q (w 0x10560ad841481c7 0x7da268c49d0311 0x442c44517837e 0xd761ae830c8a83) (w 0xd922e7c2af07a1 0x141a15ec2c1057a 0x178e1e483eb0a22 0x105a049c0e30125)) (q (w 0x14440ad83eb0a8e 0x38e1d786510932 0x85c07980e70521 0x1a7a2a3c6450126) (w 0x114422b45e786d2 0xd8c15683aa88af 0xd921d5c32d06ce 0xeac2a342ad855a)))) (q (q (q (w 0x24c07380e50c8a 0x125a1d5c21701e6 0xa4a2a3c15104a2 0xcf41db82bd0db6) (w 0x136c1b283d307a2 0x24c1d580e7055e 0xa4a15ec0f3042e 0x39c1b28367067a)) (q (w 0x17a610b80f30126 0xeac345832f0775 0x150422b85ac8c23 0x18442f483770ad6) (w 0x3c41b3836506d2 0x3cc10b809301ce 0x15ac1b484568bd3 0x3c4194863906c6))) (q (q (w 0x1504079821701ce 0xb5c28644578126 0xeb41fa83c302a2 0x115c149868b0802) (w 0x11442a085ad07ae 0x4401e85570046 0x17a418282a9052a 0x24c1d580f3057a)) (q (w 0x17ac19783bc857b 0x18f216bc2af09b6 0x85c01180f10432 0xeac01e855f0a82) (w 0x15421fac0f30126 0x184107836306d2 0xfd42c986770416 0x11442a082d70b5a)))))) (q (q (q (q (q (w 0x85c07380f10022 0xaf407980930756 0xaa4371853e85af 0x39415e82d7051e) (w 0x85c079809301ce 0x6942a042a98756 0x24c01e855f034b 0x92a15ec3ab01e6)) (q (w 0x6fc2ce824f0a8e 0x7c409883ad082e 0xabc07280f10022 0xcbc2d880610632) (w 0x3cc07383ab09b6 0x63424c815b042e 0x15041548117057a 0x4c6049802308a2))) (q (q (w 0x164c103820f0a45 0x3c426d80610262 0x39c15481170046 0xf42af8541042e) (w 0x4c607980930756 0xf241d7816b0b5d 0xeec0e885ad022e 0xc1414a81d50b62)) (q (w 0x4dc33b806106ce 0x39c15480110262 0x24c1d5821701e6 0x12740d2818c8263) (w 0x15042af81310a1a 0x45c01e802308a2 0x3cc04983ab0552 0x2cc1cd838c8127)))) (q (q (q (w 0x83c08b85228167 0xe3c0308207041a 0x1954185413181e2 0x125a09bc0930cba) (w 0x30c08641a582a2 0x11dc01b80ad008e 0x1164000808308e6 0x1144111828a8003)) (q (w 0xde25b821701e2 0x113c213836f0de5 0x143c2e383e907f2 0x56401b84b90976) (w 0x15ac16282dd0b5e 0x15bc081839b0166 0x197410b80f304ae 0x24c2d385410836))) (q (q (w 0xc641ab403784a2 0x16c41e882950846 0x6fc2d6842707aa 0x107422081170372) (w 0xdbc010837b0aa2 0x169c2a0845100e6 0x171c25c84e10126 0x3c425b85fd0976)) (q (w 0x8610b8219006e 0x2f40ac86af07d5 0xedc15585af0726 0x3cc1e783d1075a) (w 0x24c20d865d0a82 0x55c0138646815b 0x62429181f702a6 0x1954335402788a2))))) (q (q (q (q (w 0x24c20d81590b5e 0x8c37740b38a82 0xaac05e80b30316 0xf7c013811707a2) (w 0x154422085ad07aa 0x150420d865d08a2 0x12e425285b70126 0x12dc2fe84bb0b8e)) (q (w 0x157c10c803701e2 0x3cc010856b020e 0xbbc2654021842e 0xf54370840d085a) (w 0x6fc0dd85b1015a 0xa0c0fc85ad022e 0xdb41a5834d0962 0x114410c802106d6))) (q (q (w 0x129404985a70a82 0x12ec2e384b90a1e 0x164c2fe84bd08d6 0xdc10b80f1096e) (w 0x27c00080ee8043 0x8f40118013000a 0x344228818b0312 0x24c20d837d074e)) (q (w 0x16dc07980210a82 0x12dc2fe84b9095a 0x601b821701e2 0x39c01e81310abd) (w 0x1954185802301ca 0x85c00081590b5e 0x1504049841b0cba 0x812000c0f30042)))) (q (q (q (w 0x9e105802180b2 0x125c011813702d9 0x93c128815102f6 0x4422881d10496) (w 0x12dc2a0821701e2 0x42ce80f3017e 0xe5201bc0930836 0xc142d783bd01c6)) (q (w 0x5442d8838f05ba 0x9340dc81d700c2 0x2fc2a080110496 0x164c20d80010b3a) (w 0x3cc32e8023006e 0x1841cb40378126 0x106c000859d017e 0x2b601b809301e6))) (q (q (w 0x94405681a5049d 0x3c42288023006e 0x2fc25b8541042e 0x106c000859d01e6) (w 0x2fc35140378126 0x3bc09b801100b2 0x42ce80bf006e 0x1114049841b01e6)) (q (w 0x167405f803701de 0x24c20d80f30002 0x4609085ac8003 0x3b201bc05b0845) (w 0xbd41fb40938046 0x442c940ad87e6 0x2ce03c83548023 0x1252071c66908a5))))))) (q (q (q (q (q (q (w 0x1872072c15f08c2 0x128408a40e7817a 0x4c6138861a81e7 0x3cc09bc2630229) (w 0x15dc11382250ae6 0x3ce138813104d6 0x1f40afc0bb01dd 0x93c0bd824a82db)) (q (w 0x85e030838e834b 0x1b6211ec6a10561 0xf3a141c20d00ba 0x7ac12442a9876e) (w 0x51c0a08196857b 0xbd6131848c85af 0x834182c1d10ba5 0x14ec0d281148697))) (q (q (w 0xd2c0ff8227044a 0x93c0ca816c834b 0x59c20183f2869b 0x6941a685d286af) (w 0x696079834b03fe 0xd2e0b285250499 0x1f413681a50b25 0x79415e41a581e6)) (q (w 0xd36135866c857b 0x1062079c0f3034a 0xcbc11541a5815e 0xe5605d841886f7) (w 0xb821cbc195049d 0x932170c38f0d0a 0x5a416f43a7817e 0xbe617c85a285bf)))) (q (q (q (w 0x1602170c65f05c1 0xf5c20643ab878a 0x25a1fac1a707d3 0x9943734419801e) (w 0x107616583848837 0x1732222c15907cd 0x1532160c2c10576 0x15aa22bc3af0bca)) (q (w 0x224141445986de 0x11ae22c85a68507 0x66a239c3b90849 0xc2a0a2c14b028a) (w 0x15fa171c28f05c6 0xea405944778a6e 0xe861d086d48167 0x1b32221c3a50885))) (q (q (w 0xe8c2a743a98752 0xb8605e82e0892f 0x110a24cc26f0aa1 0x9dc1d4427384e6) (w 0x5f60be84048753 0xe622d84750071 0x1b62221c3af0789 0x754106445b815e)) (q (w 0xb8c15a44758112 0xf82252c6f7056b 0x80a256c3cf0d42 0x1be41ac44b180da) (w 0x22435586d8896f 0xa743178580897b 0x8f41e944cb852a 0x189404486aa847b))))) (q (q (q (q (w 0xb2c1f5450d8112 0x18c19e80988a47 0x21c103406380ce 0x21e0e3811480cf) (w 0x92a0e3c4870969 0x123210bc0c1042e 0x2e41c6433d82d2 0x81c02b824e890f)) (q (w 0x1ad402b8246896b 0x5940cb817f03a2 0xdbc14a8614848f 0xee408a814d0c5e) (w 0x108c2128641084e 0x23402d80570af6 0x11440e9867d00da 0x15cc0b281690262))) (q (q (w 0x158c107826b0aee 0xdbc25b452581e6 0x1ad4046806d0af6 0xf3c1e983d5052a) (w 0x83c135857708a2 0x1902228c0f30ac6 0x454043820d00ae 0x9ac2bb813102ca)) (q (w 0x138421f44b78ae6 0xe84306857c887f 0x1b42bd836f087e 0x1ad4046805b00ae) (w 0x3cc2b1820f03a2 0xef422885810b0a 0x9ac2bb81690262 0x15f221fc5250ae6)))) (q (q (q (w 0x15dc16282cb042e 0x83c32b445184d6 0x70421484a289c3 0x70613584170822) (w 0x1144187c30f0af1 0xf241f58295058a 0x138429a85050a1e 0x4a40ca811503d6)) (q (w 0x5940a8843f022e 0x9ac2bb81690b06 0x1602208c1310ae6 0xef409884110bee) (w 0x9ac2bb8169081e 0x14141d544118ae6 0x12dc29a8117025e 0x4c41ea814d0882))) (q (q (w 0x10821d5c20f0ae6 0x4bc08a83b903de 0x4c40e985250252 0x15dc2b9816502d2) (w 0xeac208445184d6 0x4c409785810c66 0x15cc135857702d2 0x56c0e04411881e)) (q (w 0x178c2be85070592 0xa5418c832d0792 0xda41b8836506c6 0x16040ec86330822) (w 0x4a40978201022a 0x5940a8826d022e 0x9ac2bb81690b06 0x103c07985630ae6)))))) (q (q (q (q (q (w 0xc3a0e0c43f0262 0xfac14a84cb058a 0x14d4282850f0792 0x18cc1b783ab09c2) (w 0x45c09781950b02 0x160c0a88131087e 0x15cc135857702d2 0x15ec20780f30ac6)) (q (w 0xaec29c40f38382 0x13320e0c36306ce 0x3cc2c241d98622 0x15dc12480f388a2) (w 0x91c043430f84d6 0x21e13585770ae6 0x21a09bc1eb026d 0x15dc09b830f03fe))) (q (q (w 0x3cc0cb408784d6 0x21c2b981470282 0x74425a40878262 0x4c4043826b0aee) (w 0x91402b820681e7 0x4c4043826b0aee 0x744125413781e6 0x9ac2bb813103d7)) (q (w 0xb141c74137826e 0xc3e12f8114848f 0x21c12082050252 0x3cc2b981650262) (w 0x21e1358577026e 0x1782079c12f0409 0x4c610e836f00e6 0x7e209bc08f078d)))) (q (q (q (w 0xb5c08a4205837e 0x97c125421d857a 0x175426c83028483 0x168c16585a8857b) (w 0x1e4037856886e3 0xeae135851680df 0x1bc2b280710b1d 0x1046268845280df)) (q (w 0xcac34281c10715 0x10fe17684c28383 0x12ba228c07903f5 0x109c2e444a384d6) (w 0x142421e8587078a 0x15aa257c5c7094e 0x69c14444b58c76 0x75401b8206896f))) (q (q (w 0xde02c80368997 0x144a268c0350b45 0x9c404344e18642 0x1240a481b68a0b) (w 0x86429941b7809a 0x143e0e984228a0f 0x1772289c0610bad 0x149625c85178002)) (q (w 0x4bc010c021078d 0x14de08c85868a67 0x6240c58005024d 0x12b40a680208a73) (w 0xa2a010c5f7025e 0x24092453b8a4a 0xf3c0a284ac8a7f 0x86c1098464828b))))) (q (q (q (q (w 0x150601186528427 0x14e22a3c0af0c39 0x17fa29cc45d091e 0x3aa2a7c12f007e) (w 0x14541f345518076 0x57e0ca815e87cf 0x11522abc0a708a9 0x123c22e456980ea)) (q (w 0x163e28183b08ae7 0x5aa2dbc26b0ccd 0x155c22e45c785ba 0x9ac0ac80e28b93) (w 0x173625c828481c7 0x11822ebc3fd0889 0x15ea2f0c0310056 0xedc11e457b80de))) (q (q (w 0x17961d784168bc7 0x10ea104c1170411 0x10b22f4c3b70396 0x10b621e84410672) (w 0x1274135809308e1 0x152428883ea8127 0xd413945eb875e 0x17f60ea86ac8bef)) (q (w 0x614306c19b0b11 0x6160cf8023022e 0x96a308c1ad0515 0x84422e41c7838e) (w 0x184e0d9819884b7 0x159610c82230ac9 0xd1403780730ac5 0x186e01a80de8c2b)))) (q (q (q (w 0x4a60da81290335 0xb5230ec1a70a89 0x98c187462185d2 0x185e0908616861f) (w 0x1a52314c2190ab1 0x83c10543ed87da 0x18be0c6828b022e 0x16962d280790b21)) (q (w 0x32a051c46d0145 0x322065c269003a 0x141a319c06904ce 0x89c08a4637834e) (w 0x18f60df84a28c77 0x190e0cf80230099 0xe1a261c31d0985 0x452322c0a905a2))) (q (q (w 0x484221417982f2 0x193e058824c8c9b 0x194615786c906c9 0x195615786c90d65) (w 0xf5c2eec5dd0c7d 0x72603f81c88c7f 0x8ea30ac1f10c29 0x9ac11b423b84d6)) (q (w 0x8e61358238846f 0x1912238c26b08e1 0x1642e243a5874a 0x185e13a86168b8b) (w 0x8fa31bc2750c6d 0x9b4283423f84d6 0x150e13585428a0f 0x107a15ec3a30579))))))))) (q (q (q (q (q (q (q (q (w 0x9dc2284645876e 0x816135820488a3 0x13ea223c26f088d 0xe8c20e44fb84ee) (w 0x107632a86508747 0x16aa328c49d08e1 0x88c24c45ab87d2 0x19560d381888933)) (q (w 0x4ce0e981330cf9 0xc3232bc1050db1 0x41c30f4659856a 0x196e01d868c8c3f) (w 0x43232ec0610419 0x9940f5410d8076 0x194084809483d7 0x99e13381148cbf))) (q (q (w 0x3c1ce80cb0192 0x93a007c065001a 0xe2a330c16903a2 0xc842f246638736) (w 0x184611086108bcb 0x262333c0610d31 0x109204cc2bb057e 0x148a15fc05d00be)) (q (w 0x2341484669875e 0x111c0d386068523 0x19ae0d3840c8c0f 0x196a2bdc6150af5) (w 0x4142af4615810a 0x15ac07f855e8cdb 0x48424d818e8cdf 0x4740fd418f8002)))) (q (q (q (w 0x17dc2bf411d8436 0x3d42bf421b8b52 0x20404b449b8ade 0x87c22e45f780ca) (w 0x1a160d382848ce7 0x14aa25bc26f096d 0x2d435b468783ae 0x1a3605a86d68d17)) (q (w 0x1a5614382510919 0x18da257c219095d 0x99434646378002 0xe0e00083828d33) (w 0x436074810d01dd 0x36a34fc08d0419 0x406f40db8002 0xd4e000835281bf))) (q (q (w 0x38206ec00101b9 0x41c240e18002 0xe060008380870b 0xd6a1acc00106b1) (w 0x41aa435b8002 0xe1e000838686ab 0x16ea181c0010605 0x42ec45bb8002)) (q (w 0x130600084c08bb3 0x177a348c0010d21 0x422945df8002 0x152e000854a88a7) (w 0x17522a4c0010a91 0x42a645d58002 0x8fe000823e8a9b 0x176a305c0010c15))))) (q (q (q (q (w 0x422b45db8002 0x1996000866488af 0x141a251c0010945 0x407145078002) (w 0x1516000854481c7 0x10422f5c0010bd5 0x430b44118002 0x150e00085428c2f)) (q (w 0x18f230ec0010c39 0x431f463d8002 0x177600085dc8c7f 0x170a205c0010815) (w 0x430d45c38002 0x28e05185d48003 0x162230dc4ed0ba9 0x13941ac46a38332))) (q (q (w 0x1bc2bd85748d57 0x83c299858880df 0xef2299c4b7050e 0x6cc0cb823d02ce) (w 0x1ab609d81888af7 0x64004813b06bd 0x37c06e818d0316 0x260ef847f093a)) (q (w 0xffa00cc51f0455 0x1ab429c40df82b2 0xa2c00482888277 0x12743174009897e) (w 0x94c142435f897e 0x55c230810f0422 0x62c08c811f02a6 0x9b425f849d031a)))) (q (q (q (w 0x18be23685d48a3f 0x145c2e646ad81c2 0x1876137861c8b9b 0xe1a359c159047d) (w 0xc841c144e989d2 0x1b2619083868d7b 0x1a52366c32106b5 0x59c30946d582d2)) (q (w 0x184e272835a82cf 0x136407083510605 0xc8420a85488db7 0x1b8e01a80e0882b) (w 0x1532373c67b08a5 0x51c02746758cea 0x1ba628a854c809f 0x1a0a329c6530771))) (q (q (w 0x76c0e242ab8556 0x12fc255828703ee 0x14ec22981af0356 0x76e1658674838b) (w 0xc8433ac2cb070d 0x16442c685970d07 0x160c34185848b1b 0x13822bcc5790afa)) (q (w 0x1e405982050872 0x14a427184ef0956 0x762059c32109d6 0x1aac2ea41d98626) (w 0x6b43394439853a 0x6a614482870352 0x1b420d6c43306a5 0xaee185830d0576)))))) (q (q (q (q (q (w 0x1752270c5050a91 0x1ba41f544eb89ca 0x15f6282853a89df 0x11f22c1c07d0ad5) (w 0x12d61078223096a 0x161628280890c45 0x94422984b50cf5 0x161402c80570496)) (q (w 0x126c07d8582896b 0x92c25a86010ade 0x12d602c80570b3a 0x8fa2c1c69308a5) (w 0xfc3154585837e 0xd6c19983248b2f 0x94c087432586b2 0x9542e480dc8667))) (q (q (w 0x11fc03a8211042a 0x114c2ec853b0a8a 0x8ec129845c8b93 0x96a300c0d90ad2) (w 0x180430584c10aae 0x96e229846f0c8e 0x95410a802d0066 0x12e4144828b0b92)) (q (w 0x8bc14345578a2e 0x4f609c813d03ee 0x121a13bc277010d 0x42420c44878736) (w 0x66409f85ee8213 0x994327419982d2 0x172605a80c48833 0x152a300c0f101d9)))) (q (q (q (w 0x3dc2bf464f8e0e 0x18d42d646738ad6 0x19ee14e86cc8c6b 0xfca341c26f0ba9) (w 0x18bc139469382d2 0x504320811484e7 0x34413b86ac8c83 0xd66039835884ef)) (q (w 0x1042fd805701d9 0x1ab613785888d57 0x21c044834d0c49 0x1662366c6230d5a) (w 0x1b34043826b0176 0x1ab2368c08701de 0x1b341358599072e 0x1b4405d81d1041a))) (q (q (w 0x21c13586cd0b32 0x21c31180890c46 0x21c0688504810f 0xcbc0468366810f) (w 0x190410642af855e 0x5ec0e980370996 0x143c02f86b70cfe 0x19fc0bd8640872f)) (q (w 0x74c224842082f7 0x143e22483968997 0x83c011849b0c0d 0x162409983cb061a) (w 0x143c34584a10bea 0x45c1cb81ef022a 0x74c10682070282 0x132c15f86b68267))))) (q (q (q (q (w 0x1712099c13303df 0x21c2d181330a1e 0x8340bd86b6810f 0x1012099c1d3040e) (w 0x126a0bdc17d05ea 0x994352417d8cc6 0x72611281c883a7 0x195a000c2790001)) (q (w 0x9d42f8420d815e 0x9e613584fe844b 0x170a1cbc26f0ca9 0x104252426b84d6) (w 0x37e0ba80de8797 0xd7a004c2710011 0x9d40c7426f84de 0x660468018831f))) (q (q (w 0xa9a046c2190ae9 0x61422842718782 0xf06011862a86bf 0x193a202c0a50add) (w 0x12962d685b10c6a 0x1bf2265c2230acd 0x19d227fc6f50296 0x75c212450f8156)) (q (w 0x16fc3704425865e 0x15d610c858a8acf 0x197a2ccc1b10aa9 0x14f42fb45c38102) (w 0x1346268857e8be3 0x18622fac29d06a5 0xeb41dd84170372 0x1e42c04607881e)))) (q (q (q (w 0x3f42af45818b2a 0x1942e446418ade 0xcbc15784728b93 0x75c37242af83aa) (w 0x186e30d83a288e7 0xa74327c3af0d2d 0x26c0f680968cab 0x195e23686da83db)) (q (w 0xc9232fc1590a85 0x195c274429f853e 0x141416584e10d06 0x95c2a14325806a) (w 0xbbc1f240a5814a 0x15c30c42e785ce 0xedc15f44e983aa 0x19fe07d856e8ceb))) (q (q (w 0x1a2e2d083af0b3d 0xc0a352c1590449 0x12540b1430389b2 0x125631780dc82c7) (w 0x84c2ee834f03f5 0x142c1e283b50a06 0x84e22984ab0a9a 0xb0637682c10525)) (q (w 0xd3e04f81b90d65 0xf1619080ab070d 0xb4a26cc5d106b5 0xb4e175817709aa) (w 0x5aa175c4990ad5 0x69c351449985b2 0x69c29d44d5833e 0xf3c0a684ac8ba3))))))) (q (q (q (q (q (q (w 0xb0c0a783e0879f 0xa2c1af83a8829f 0xb0e25f847f0956 0x15aa0afc15f049d) (w 0x168a098c5930262 0x146a1afc5af0c36 0xdbc1ac44ad85de 0x7960f2861886b3)) (q (w 0x4fe0a5813f07a1 0x13020bfc17f0439 0xdbe30586e70462 0x9221e8c0410479) (w 0x4bc0cb80f302fe 0x146e0d3847082ff 0xc641c682c50469 0x104211ac6630736))) (q (q (w 0x153428584430812 0xd0e1a185b08813 0x442d683d70261 0x186e35385b08263) (w 0x1b5a1bdc37b0b61 0x75c15f84210892 0x2342cc857c8d47 0xf840a6809c8afb)) (q (w 0xd424a409d829e 0x1ce039856a829b 0x3de2aa80f70aa5 0x3dc07f80f90ac5) (w 0x2a4166838681ef 0x6fc0c3858281ff 0x16c213ac2750b0a 0xcac2d842cd8c4e)))) (q (q (q (w 0x72e0e585b08657 0x16c20e7c1cf0b61 0x10842d843e18862 0x107e20f85b08843) (w 0x16c2211c4230b61 0x75c2d843b7876e 0xef620783bc83af 0x16c202ac0550b61)) (q (w 0xcbc2d843318662 0x7560ea85b0865f 0x16c21ddc40f0775 0xc9c2d844318cfa) (w 0x125626e85b0864f 0x16c226ec6b90b61 0x1bec2d8452f8a5e 0x155636b85b08aa7))) (q (q (w 0x16c221dc43b0b61 0x7042d845638d02 0xde01b85b08383 0x16c22c1c5e90b61) (w 0x17f42d845998c8a 0xafe15f85b08bd3 0x16c22fec68d0b61 0x1a1c2d844af895e)) (q (w 0x15ee207857a8c4f 0x16c2154c2a90b61 0x103c2bc46458d6e 0x21e04385b08af3) (w 0x1292099c1330b61 0x1a642d8440f881e 0xabe15785b0894b 0x16c2212c4250b61))))) (q (q (q (q (w 0xb042d846758cea 0x11ce23985b08583 0x16c2274c4e90b61 0x11d42d841ef83de) (w 0x178e2f185b088eb 0xa222d8c6a30b61 0x117412a823702e2 0x12fc10a821103e6)) (q (w 0xc842d441f388de 0x8de05786408423 0x3bc01d862505f1 0xf9a33ec08b0176) (w 0x167a1f3c54d075e 0x110a340c5a108ae 0x19342c5444387ae 0x1302326c5a10b3e))) (q (q (w 0x6fc3594687837e 0x1a6601980e08d1b 0x66a1d0c4eb0741 0x13ae09581b50076) (w 0x107a351c1b90845 0x10142d446a78632 0x7e429f81f6880b 0x9d613a82768a7f)) (q (w 0x15aa0d2c0f10349 0x1640e0467f8cfe 0x1a8a35bc343057e 0xcec33246a3884e) (w 0x14c064431d863a 0x2ec33046b98496 0x512366c021077a 0x87404c414587a2)))) (q (q (q (w 0xc3c09f810d0562 0x1064020805900a6 0x17bc37286eb032e 0x2ec0a283bd02d2) (w 0xc3c24640418b12 0x1594078840a8133 0x6540b680eb08d6 0x164c13680bb0132)) (q (w 0x162436680410256 0x26610c82868083 0x12f2086c6130ba9 0x151434280f1041e) (w 0x1a3a09fc525034e 0x109c20f416d80da 0x87623e84fa832b 0x9b604780bd0381))) (q (q (w 0x1542158c3b70041 0x3043304105820a 0xb405480dc87a3 0x6c407c853a8153) (w 0xd2c0f381148833 0x1b1a20fc1690332 0x3ec13c43298652 0x158c16d82c081f7)) (q (w 0xb0415642db876e 0x2942ce42ad8526 0x1124066856f0b52 0x109419f859900a6) (w 0xbdc17982bf065e 0x2b42008151092a 0xedc19382db055a 0x33631b8592814b)))))) (q (q (q (q (q (w 0x14141828089040d 0xafe1a68504855b 0x174c28280890d69 0x7fc0af850485b7) (w 0x174c15682db0402 0x57e31186ad057e 0x10820ffc3e10b31 0x10fa100c1b9084e)) (q (w 0xaf41c083870026 0xc841b6836b0d12 0x57c31742ad82be 0x7e423d80da857f) (w 0x60c33b42db82be 0xd0c329837a85e7 0xd6a182c05d00ae 0xc9e0af845703ea))) (q (q (w 0xaae36282ab0725 0x145a197c15f0a91 0x57c35e433f82be 0xd3609784748687) (w 0x177a045c08b0149 0x2d40f5438182be 0x6360af818c83d7 0x6220c5c15f0315)) (q (w 0x57c145418982be 0xa260af82888517 0x36a142c15f0509 0x57c06e40db82be) (w 0x3860af80e081bb 0x7ea0fcc15f03f1 0x57c14341fb82be 0x7de0af81f6850f)))) (q (q (q (w 0x17620fec15f03f9 0x57c260439382be 0x10060af869087c3 0x152a210c15f08a5) (w 0x57c2ea442582be 0x114e0af854c887f 0x125a23ac15f0c15 0x57c22b447b82be)) (q (w 0x12560af866488af 0x151215ec15f0579 0x57c2f5449782be 0x10460af84108983) (w 0x14e2282c15f0c7d 0x57c2ee451782be 0x102e0af840a8a4b 0xe0a29cc15f0d29))) (q (q (w 0x57c08e438382be 0x4ee0af813a823b 0x14ea299c15f0a65 0x57c0e2453b82be) (w 0x96e0af825a838b 0x6a22a2c15f0c21 0x57c21c41a982be 0x15260af85568873)) (q (w 0x28a09ec15f0279 0x57c27740a382be 0x76e0af81da89df 0x103a2a5c15f0da9) (w 0x57c373440f82be 0x9ce0af82728a9b 0xd7a2abc15f0cad 0x57c2e8435f82be))))) (q (q (q (q (w 0xb0e0af82c28ac7 0xd02109c15f0425 0x57c204434182be 0x5360af814c8813) (w 0x4c20f9c15f03e5 0x57c1b7413182be 0x16660af868486df 0x26209fc15f027d)) (q (w 0x57c086409982be 0x17460af8686821b 0x1b8a1d0c15f0741 0x57c34c45d382be) (w 0xf9e0af83e68bab 0x1a02293c15f0a4d 0x57c2e645d982be 0x14fe0af853e8b9b))) (q (q (w 0x2a218ec15f0639 0x57c20c40a982be 0x57e0af84148833 0x10562c4819f0335) (w 0x17761c086a307c1 0x1022efc0bb083d 0x8cc0c545eb8cfa 0x12fc24e80dd0512)) (q (w 0xa26341842108da 0x4d22f7c0a10a85 0x6c431441118222 0x12fc09ac497050e) (w 0x1274210460b8842 0xea61d485928c23 0x1702309c05f018d 0x3922f3c5050bce)))) (q (q (q (w 0xb2c29183e502ea 0x5d62ff858881cb 0x192a004c0090841 0x8ee143823b041e) (w 0x172c2fa84270d4d 0x576167815c884f 0x582167c2530c91 0x9a40674523802a)) (q (w 0x9f411c4269803a 0x1084253846f040a 0xf9a11cc1bf084a 0x4442ff43e78812) (w 0xc0c21f411182de 0x7941e3416f853a 0x16dc2dc809883cb 0x6ce0d984768607))) (q (q (w 0x43a035c06b0525 0x9a408a44098bc2 0x44208426980ca 0x167432884208823) (w 0x51c0bc45b98b5e 0x5f20a3c19b033a 0x5e624d832d016e 0x5e60bc80f10321)) (q (w 0x16ba0c8c0850c01 0x27c1bd86750cbe 0x18f409f85928337 0x95c0c8803d0336) (w 0x16242ce809f0ade 0x19fc04286410cb6 0x19fc04280f101d2 0x9f42e84085834a)))))))) (q (q (q (q (q (q (q (w 0x17c007413f8c7a 0x6bc22e41918bee 0xe0c18c85bc8337 0x83c033847c834b) (w 0xcb601f858880cf 0x19c2e6859909aa 0x128c2a181b902a2 0xc5a033c33f0972)) (q (w 0x141417782b9066e 0x19c13f827d081a 0x148402382fd0b7e 0x11dc05581a5067e) (w 0x16a42ce857f0b5a 0xaba023c08502f2 0x109428485af0c9e 0x5ac1d6869680cf))) (q (q (w 0x1a6c14a806705b2 0x14241bb83750526 0x19e02385ad084a 0xf240a883ad0159) (w 0x1aec0118295031e 0x48421285090bda 0x1a943218526815b 0x164c09080ad0b5e)) (q (w 0x1624210849d00ce 0x7c2d6859d01e2 0x11dc1bb83750526 0x19e04280470936) (w 0x340d9826708f1 0xfc024804d0576 0xa4c00f80f100ce 0x126c23b837706ea)))) (q (q (q (w 0x31a024c085008e 0x124032805f073a 0xddc24d8293003e 0x11dc078804706ea) (w 0x11e0428673010a 0x1332024c0850ce5 0x10ac214804d88ca 0x164c0df83db0826)) (q (w 0x1a5c14a8299085e 0x14241d783fb07fa 0x6441b04067884a 0x1a7414780810566) (w 0x2b623b849b01e2 0xebc165806707c9 0xdcc24484e680cf 0xc4c282843d0672))) (q (q (w 0xfe41f482810622 0xf5c03385af015a 0x16a41dd8091068a 0x144419f85350a42) (w 0x168c2d684e102b6 0x21402380490b3a 0x184c115406782f2 0xe7400f808100ca)) (q (w 0x11dc03383770a7a 0x11c04280f10936 0x2041bd40678092 0x11e023804900ce) (w 0xc8a024c3770211 0xe141c383e5066a 0x10fc27084ed0a22 0xb9416582fb07f2))))) (q (q (q (q (w 0x27c1df86750b5e 0x6da033c5a30b52 0x18f42c98619008a 0x11612880f10302) (w 0x164a048c4d10579 0x2442c486190c7a 0x19c02282fb058a 0x16a41b385a3052a)) (q (w 0x17436982510b3a 0x31c067809f00be 0x124149839d003e 0x2140bc80f1068a) (w 0x19402386390102 0x21424d808508ee 0x312022c0850ce6 0x1722023c06904ba))) (q (q (w 0x114078801d04c2 0x7623b849b0ce6 0x454006804f0b85 0x11407880b5008e) (w 0x7423b849b0ce6 0x4540e68328808f 0x194084800d0526 0x14f42f880b50102)) (q (w 0x11dc00e8047003e 0x11407886730936 0x740788394803b 0x69c004401d808a) (w 0xd941ae83668013 0x84c2348424803f 0x11e3558588808b 0x12622f84c5054d)))) (q (q (q (w 0x13e002800708ad 0x162202ec1650b11 0x6642c440678696 0x21612a813a80d3) (w 0x1622048c39b0add 0x16d42d440ad883e 0x11b42c984f9018b 0x1632063c5a7087e)) (q (w 0x51c1e340cf89f2 0x51e03c84748213 0x75403f80b70d51 0x15cc29f41658662) (w 0x6060d3818c82f3 0x42609781e50211 0x42207dc22301f5 0x11d406e806d0046))) (q (q (w 0x169a0c7c43f08da 0x6460368079014a 0x169c1a186210d91 0x8c01580310c56) (w 0x2ac21f827309da 0x6661e082728063 0x6a42a282550665 0x16220d2c45508c2)) (q (w 0x168c0a6c14d031e 0x6a62ce85a90156 0x141c01681af04b5 0xb6c12a807504e6) (w 0x164c23e81bf0606 0x6a42ce80ab0b46 0xfbc31841b38b52 0x4ee0ac813a836f)))))) (q (q (q (q (q (w 0x69c018821f04aa 0x12742c48447096e 0xefc210818f097e 0x6cc05581f105fa) (w 0x102a018c5a90b3a 0x1afc1b481990aea 0x16a401881b3018e 0x63403682088063)) (q (w 0x3cc2c484d10ba6 0x9f414084a30372 0x11fc24e80d1041e 0xa5c08640c78842) (w 0xeb4303831d00da 0x3ce00e85a70042 0x8bc231858f082d 0x174c2cc818b00ee))) (q (q (w 0x3cc2c484d1034e 0x169c1df80d1018e 0x108423f849d097e 0x1e409f40f3803a) (w 0x3fc16380f30b26 0x13b40ad83870a1e 0xc8421f84e10686 0x168c2ce85a9018a)) (q (w 0xc400e85a701a2 0x1c00b845481e7 0xe4408680e109e2 0xeb4303831d00da) (w 0xba4210847f0042 0xc8421f84ed070e 0x12207fc0ab0686 0x38415b800706d6)))) (q (q (q (w 0x11fc2e9810d0742 0x13b41c382e90842 0x1261a18321087e 0x11c40c5801b05a9) (w 0x69c02480d700ee 0xe1c07f82e90b12 0xd0c24e84ed02b6 0x344210843f09c2)) (q (w 0x169c19080f5077e 0x6e2ce82fd003a 0xb14272803f09b1 0x9d41c384a90b12) (w 0x11f403c80b3040a 0x314190801b0b26 0x3442ce85a908ee 0x3cc018801d0b4e))) (q (q (w 0xc608485888037 0x87c11082550811 0x954129819a8093 0x164c2a6853b0ad2) (w 0x9cc135802d08fa 0x16a42d181a90b3a 0x69c02482888167 0x63c2c485630c3a)) (q (w 0x4ea024c59d0156 0x3ce2c48563034e 0x9aa024c0490b51 0x6642d3859300f2) (w 0x3fe2ce80490166 0x16242d285970ab9 0x86431b836f0832 0x12407f859b0b22))))) (q (q (q (q (w 0x45c2f140498166 0x108424e818d0167 0x168c2c481a7006a 0x17fa07fc01d0562) (w 0x155c09781098046 0xb2c192850f0b12 0x169c06885a30b5e 0x10fc27680ab003a)) (q (w 0x12400d859d01fe 0x2cc22840ab8b52 0x6c23e84210956 0x12400e85a70b26) (w 0xe441d982f08167 0x118c19a850109ee 0x1754287802d08c2 0x3142d7835f04ee))) (q (q (w 0x126c06185a30b3a 0x11fc2d3859300f2 0x144421f84ed0842 0xefc00e80d109c2) (w 0x12405580b30036 0x1ac04e40ab8b52 0xb041db82a90d42 0x54420182cc80d7)) (q (w 0x45c0968397022a 0x1264035809d8b06 0x19cc2c48421093a 0x126c07883b70562) (w 0x2ac024801b01a2 0xdb41b583168167 0xf7c0d1852507f6 0x9f412a82530386)))) (q (q (q (w 0x153c2c486b30cbe 0x3142d7833f0a42 0x742d3859d08ee 0x12407c801b01a2) (w 0x2cc05581f105fa 0x114408b806a8167 0x108401184ab0bda 0x31423e807904ee)) (q (w 0x34424d80f10ce6 0x2cc2c980ab0036 0x6e024801d0b4e 0xac08c82550c8d) (w 0x1408485890b32 0x12fc2558451022e 0x11f413b842107c2 0x164c03c859d018a))) (q (q (w 0x2cc00d801d0b4e 0x6dc010401b8092 0x12601180350b12 0x24035c0210b11) (w 0xe3420b8049075a 0x15bc331839b0632 0x53412b809f0462 0x1262ed84b90a66)) (q (w 0x95412981af02f1 0x18dc04c85490157 0x1242c9847d037e 0x138425c84ab02b6) (w 0x16742d185db0842 0x12600d83bf01a2 0x6bc016803304b5 0x2ce2a483930356))))))) (q (q (q (q (q (q (w 0x2207fc47d0a99 0x4261588589006a 0x4242c981910165 0x1262d180490b3a) (w 0x6a084c3990d89 0x14ea024c0490556 0x8641b7412d841e 0xd541b58296827f)) (q (w 0x29c1c58319021a 0x139423685d3013e 0xe6c24d40a7887e 0x9c0e4863a829b) (w 0x29a013c12f0af6 0xd2429240a78622 0xec4093841707be 0xa142808491045e))) (q (q (w 0x34c03b80c708c2 0x62c0c68157014e 0x9c2c484d1034e 0x12e4294849d029a) (w 0x7c42ed84250842 0x169c00d83e3077e 0x7423b859d0ce6 0x9e02480d10b46)) (q (w 0x164c23e80790ba1 0x16742d38027014f 0x422013c049003a 0x6c01382dd0d82) (w 0x9e06880490936 0x6c063c14d0a5d 0x9c02480d10936 0x262688008804f)))) (q (q (q (w 0xef406880210b12 0x2ac04c4049804e 0x18dc28381bf0157 0x129c2ce859308fa) (w 0x12419f84250972 0x29c2d34049877e 0x16e2053c01d0b3a 0x842c48035034e)) (q (w 0xef402485a3014e 0x4ec2d74049804e 0x18740ef859d04aa 0x842c48563034e) (w 0x108424e83bf03e2 0x13ea084c027077a 0x16742c9847d037e 0x169c21284a70212))) (q (q (w 0x12401383bd083a 0x94406a865e8213 0x2dc0d380c908e2 0x12742a7858900ca) (w 0x16bc21080a7029a 0x19cc2ce849b08ee 0x9c068810901e2 0x13ba024c01b0092)) (q (w 0x15bc119839b0d5e 0x12e404f80a10a66 0x841d6833f031e 0x34400440218b5e) (w 0x2401085888013 0x26013801b0b3a 0x24063c0c70935 0x2600d804901a2))))) (q (q (q (q (w 0x572084c079027d 0x43c35b8461075a 0x1d42d3851104a6 0x13842a681ab035e) (w 0x11f42a480b30212 0x16bc2ce85a30b26 0x124013801b01a2 0xf7c21640b38012)) (q (w 0xb423186470a62 0x95411882770baa 0x10fc236833f0a6a 0x492093c3e10376) (w 0x137c247829f0b32 0x6ac0d786cb08ba 0x139419f84b90b9a 0x6ec2288127087e))) (q (q (w 0x11f421283e1094e 0x16742d1859300f2 0x24059801d0b4e 0x12400d837d077e) (w 0x94c01080f28013 0x12e424e853304aa 0x16bc2ce833f0842 0x6c0f88027077e)) (q (w 0x19cc0b2849a8043 0x6c02480d10042 0x136c03685dc8043 0x164c19583690432) (w 0x4242d340b38d7e 0x242ce85930166 0x31c00d80490042 0x26068801b0092)))) (q (q (q (w 0x17ba00dc35f0b51 0x8d42b7402184ae 0x179a024c09f0142 0x19743338117041e) (w 0xa7415640b38456 0x582063c3210bea 0x141c2158171027a 0x2cc2c985670b0a)) (q (w 0xcc03680c70b4e 0x86c139826b0152 0x16a406285ad0b46 0xcfc29a84b901a2) (w 0x10fc27684e508da 0x242128509094e 0x614096820a818f 0x7c14a85c1022e))) (q (q (w 0x3ce01184250a12 0xd0c1e282e90de1 0x6bc29141098006 0x161431b842b0356) (w 0x3cc2c985670a0e 0x9ac03681090b4e 0x16a406285ad04e6 0x14d427680c705fa)) (q (w 0xf8c004833f087e 0x3640b740c78b3a 0xe3418c82c5021a 0x2842b7839b0cc6) (w 0xffa06cc29d013e 0xfa412a85190622 0xb40c2823b08aa 0x11d406e806d00ee)))))) (q (q (q (q (q (w 0xa742e0811701b2 0x16b41f182910b4e 0x16742ed85210972 0x1094284843f08da) (w 0x3662d1842108de 0x10ac21486cb03b1 0x3642c985670a0e 0x176c29a80c70b46)) (q (w 0x1b1206cc0090b3a 0x544010856f0736 0x167406c82dd07ee 0x8606380090776) (w 0xbc422a831f08bd 0x6c0ae850f0532 0x16a421f84ed0b46 0xa5400586cf0b5e))) (q (q (w 0x16b434b82730886 0x16a406285af0b3a 0x144421285090c6a 0x2401080d109c2) (w 0x86431b80aa8017 0x12e42ca81bf0a0e 0x6e21284a7067e 0x13bc129802b05a5)) (q (w 0xc042d1402b8236 0x564015861c8157 0x5d419f852107ea 0x45c01180ab05fa) (w 0x12434b844301ba 0x18d42d7859d0b5a 0x14a4288800b06fa 0x1094270846d0a12)))) (q (q (q (w 0x240688021087e 0xfa40bb84ac8017 0x8610f822104f6 0x1624015c61d0ac6) (w 0x2ae331856e8093 0x11f42c9807906dd 0x2ac0058330818f 0x3142ce809f0142)) (q (w 0x36631682928143 0x42623285310859 0x1064012856903e5 0x69208dc4750842) (w 0xbfc1c34025804a 0x8ac2d485a30632 0x374036843f09da 0x28400482bf01b6))) (q (q (w 0xb41e6869681b7 0xf8c2d685a3053a 0x11d403b84250a12 0x49621f846d01ba) (w 0x16a42878349084d 0xee42d785ad0b46 0x14d427284ed024a 0x169c19f843f08ea)) (q (w 0x1674005800901b6 0x3cc2d640db8142 0x72c1cf40f380da 0x59c0948114824f) (w 0x942af81270092 0x148425c85ad0ad6 0x1b41f18023067e 0x3cc2d380710006))))) (q (q (q (q (w 0x11d421f846d01ba 0x8c15a86ce804b 0x9421f846d01ba 0x11d423680dd01e6) (w 0x16740058009087e 0x8fa012c0db0142 0x46c0fa8039002a 0x7c14a85c10b26)) (q (w 0x8c03682fd0306 0x10fc23680dd0006 0x7e212850908ea 0x16b400f80cd0b11) (w 0x7c06385a6803f 0x28400480db004a 0xc140e0401f8b3a 0x8c23a806d004b))) (q (q (w 0x12621f846d01ba 0x494038c3b90bd1 0x1c2024c0490b4e 0x11b406e80490a82) (w 0x2840058009087e 0x13e42c94049803e 0x2c00f80250b4e 0x11b406e802300da)) (q (w 0x240248475087e 0x1dc156400b8142 0x139423d829d0cf6 0x5aa00fc43f09da) (w 0x9623b830b007e 0x1154027807701c1 0xe9418e839109e2 0x168c01285af0c6a)))) (q (w 0x1b2416282e9003e 0x10fc1a1846d09da 0x242d683bb01ea 0x742d3832101a2) (w 0x962d480c50016 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10551893420373096783894),(4,15503671327),(5,12482510879),(7,5903665253401217867913),(8,126456051392551),(12,1035946125621125294),(13,8486321992267339358240),(14,1761313),(15,4243215057748434214943),(16,1657382943901327417),(18,119859250618399),(19,129208119935007),(21,1657382943901212704),(24,1040432129304018990),(27,16375799922),(28,2877899249878648832006),(32,69823362131476081516896302),(34,282282369328673176275783090214),(35,113810192195630),(38,3099395317540793450536),(42,134704066871402),(46,102815948431406),(49,64382089098023535004270728),(51,842268248410013742),(52,1058448728111824942),(53,127008761110574),(55,963870386419859479),(57,83568722632727),(66,50180425797706665224329715836525076522),(67,102816619053134),(69,1058472920454783090),(70,100066161795102),(72,14832853020),(73,1072104436920664117441204715567),(76,175925887426592),(78,91282570391051276624216111),(81,409845160357371918),(82,1058472920454709362),(83,837769593966829599),(84,10551947481160811274251),(85,120410617364508),(86,1058448727105191982),(89,108207347326170399394414695),(98,119859249930267),(101,8117346603139205382289),(102,12214198304),(103,470998320466051795553780915749505871372314),(108,968390482010407054),(110,1288047087694594062),(111,13429720619805338624043),(112,1288046537603203086),(113,481918149437308975),(114,7342497225312352008643822783381510),(115,120407261962393),(123,86871620321313),(125,175925820104729),(127,12214304800),(130,788217356501598353),(132,113643233369829099262279720),(134,47834259308566),(135,222104838832168),(136,70730646787499311108546702),(142,1396172513025007638),(152,1035927980054601775),(153,842273745968218226),(154,1441251945980854304),(155,8523364137141049614495),(162,8523413693229088161951),(163,391843406298734618),(167,1908873),(170,3947837444795876573190),(174,13355924648407215857675),(175,522480784801194034),(177,14905446625006609326090),(182,87421509443607),(183,463918595677175822),(188,6287799533827022899667315317899304),(189,130307833036987),(190,986403777719517217),(191,8523238035801391882410),(192,166029410222094),(194,3288653839),(196,1360113478899417126),(197,1360113478899417102),(202,124258907758706),(214,6936809416135599331503817682403334),(226,4206118888374182133792),(227,2250764014361208225820),(231,12148170866),(233,120409074057373),(234,12282388594),(235,12550824050),(237,486447589735653418),(240,13873626945170107465812),(243,102816485294234),(244,16443400371),(245,12550856861),(246,7969808679346279465096),(247,124257364795506),(251,1396146674501828646),(252,1396146674501828630),(253,1396146674501730326),(254,1396146124410372118),(255,1058472920119418994),(256,124252666609715),(262,100615985537169),(264,119854485659731),(267,120410080772283),(270,11437801028664550637599),(274,11142297321521979711530),(276,12416630957),(283,87421577461793),(284,4243016879570600337430),(286,1040455773099507878),(288,102816485359770),(291,120410617364555),(308,66497561663363848913232017),(310,986406528176349298),(311,130872972157180921396854798),(312,98531328466168114862940166),(315,247715023680618510),(316,1441184320109936669),(321,100616455323807),(323,175925887434784),(325,175925618933792),(326,220457719136328),(338,25995004526041467670028294),(340,1058473471284396146),(350,409871001766641678),(352,1058472920589369458),(353,15975272211790069760031),(359,2250768513562520403974),(361,269898132273184108093777444874),(363,101716571013289),(367,8670987648019868377263),(368,1053962723153674399),(369,1053962173465305230),(371,199018786078797),(373,684603774115110944),(377,1035928531555762223),(378,12550774954),(380,1687696),(388,113812741644303),(391,12685107368),(403,6936868843000473018281953585455155),(406,113809185431598),(407,416),(414,129205234262191),(415,413),(416,2213875027614258954266),(422,1040432130981879922),(423,806229552631603247),(425,1540279456911474758),(426,1540279456911474710),(427,129207784300717),(428,1540278906014588953),(429,1540278906820018198),(440,119860592730187),(444,14564376781),(448,7785349176),(449,50583642456090),(450,1558296054712582170),(451,1558295504352788506),(452,14765744330),(457,17594266599438),(459,166029410254886),(462,14832697501),(464,517963990832963606),(465,12765628834750780792858),(467,986391685037899935),(468,10552357313124948500494),(469,11437499272096421175334),(475,129208120270962),(477,15436898419),(478,15705333875),(485,70730646931632093517963423),(487,127008761127078),(488,1058466321506164911),(496,30790016974870),(499,4243233078741328805926),(502,130305953980587),(504,1058456975590146147),(512,47832447205401),(514,119857236893723),(519,1053968764360261670),(520,1035927973074952234),(522,91268994965550),(524,3758350353),(525,120409073991837),(526,127008761372879),(528,432),(529,134154512908402),(530,420),(534,13873626945170107203636),(536,842273746773524594),(537,27506272503542194532073478),(540,463919145969901590),(541,124256962101362),(543,428),(545,1612351895698726950),(546,13355929156955920621615),(547,175925618925600),(550,846779544954421390),(552,11437373169657520111647),(553,424),(556,10201276503),(557,100616052662429),(560,27179171846),(562,224853617901608),(563,8486434619096563007647),(565,14362542169),(566,3514655),(567,3547451),(568,11142315338119512449038),(569,1058448728514576498),(571,10604380193),(573,4243215057748501389391),(574,1491001),(575,3547423),(578,218256548134952),(579,120410080764061),(581,3187043),(582,12617998506),(585,8560329705972183711912),(586,63779392733266),(587,4026925088),(589,10604478497),(590,3547439),(591,968374535870169230),(592,103366643802285),(593,32989308665882),(594,12550643826),(595,3449143),(597,3547447),(599,15532671977602480005158),(600,828762948696850455),(601,13208332681418425950255),(602,1237050),(606,101167351988383),(607,3547457),(608,517972787932512298),(609,34759827421229969580310534),(611,218258695880776),(612,3252597),(613,102264782405689),(615,3285347),(616,113260301246479),(619,206715166064665),(621,1040449725517127830),(622,16376414322),(625,3449175),(626,3514711),(628,1040432130981847154),(629,1040427732532715665),(630,3514715),(631,58830449360938),(638,222657078026316),(639,1040455770481967273),(642,6912933944),(643,3691380768),(644,3449191),(645,3481959),(646,932346290217803935),(648,3416427),(649,14497276083),(650,3481963),(651,6125540256393235927987932551790632),(653,1360145915297783822),(655,15975146110450277933070),(658,6980042808),(660,3449203),(661,1053945129088696474),(663,120960977182834),(665,1441278886632980512),(667,1396146124410445865),(668,1441254696504721440),(669,3758489632),(673,32989308600346),(675,87971601817753),(677,11806974655902626807840),(678,4026990624),(680,788217906391629969),(681,124259512311922),(682,103366643630194),(689,3758481440),(690,12215058489),(691,206723622551668),(700,7018293144695921463842028973703194),(702,819742003263963166),(704,8486322015906839584791),(706,517946396431958042),(707,170427993702438),(716,175925887434799),(725,13577839586018541125680),(728,15168135282),(731,11585073225236054728730),(732,1053944570607689742),(733,2213825479221526577166),(735,1884265),(736,196819494158374),(738,12617998487),(739,8670987648569691291822),(741,206715971493976),(742,4026990640),(743,1044962121573064870),(746,10551893411576601034759),(747,13355924648405873582125),(748,70730646787462470421659686),(749,3383355),(751,1058448728514617486),(753,8671010163818981802098),(754,111829881547431942942285874),(756,124259512279154),(757,69822365953252905672663086),(761,10738720910),(762,12618036865563303231567),(764,102816283861146),(765,932341340871843994),(766,103366643654770),(769,120410416455834),(770,3481903),(771,111834013960417611940257874),(772,113810124955694),(773,100065222295584),(774,96768164479022),(775,96218677321870),(776,303),(778,968370137823649937),(779,463901001410535438),(781,102815746965618),(782,4026916896),(783,102815008759953),(786,932341340804694166),(787,1053945128820097138),(793,8117382631936224346265),(794,128658296430691),(795,3691372576),(800,10470162465),(802,846779546565034098),(803,17833685210871661313736710),(804,234211372563513350),(806,7261682063565781206096727329161263),(810,13208386729563971575887),(812,8634112174271495790734),(813,788217356233130129),(814,116010759012502),(816,1058448729051619482),(817,120410617389210),(820,109412029908202684592807978),(821,202317388120111),(822,88521357631504),(823,10201727009),(824,113813010899103),(825,10604445729),(828,1035928531287408799),(830,118210050777247),(831,10470228001),(837,8634112156672665083962),(838,4243233054552609906714),(839,87421510402081),(841,1062978719843836079),(843,196819494387782),(847,118209782366374),(848,127008761258150),(850,91277847448039477437923375),(856,205062408601640),(860,8117414171977224265882),(865,1062970472500002995),(868,12765664862997775466522),(873,127008023109787),(876,100616052662426),(878,824246703410585742),(879,932333094467453073),(885,1058449279075868826),(890,1044962122311000233),(892,188573224206392),(894,1040428282691272873),(895,120410617741466)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xb421c836d0865 0xe1c0b780d70066 0x782024c01d0b4e 0xe1418d82c709fa) (w 0x13b419f85350706 0x133c2968501087e 0x13f41bf85f4809f 0x140402782ed0092)) (q (w 0x169c21f84ed09ca 0xbb4024404f803a 0xed2024c3a30596 0xf5c34b8049009e) (w 0x742d385a3053a 0x142421f84ed0b52 0xdb40f04049884a 0xe4427984c9098e))) (q (q (w 0xe1c1c2833505da 0xfc2038c3d7009f 0xc2c14a8697007e 0x169c03882c5060e) (w 0xcfc29a80f5003a 0x1094284843f09da 0xe4414684f4807f 0xcfc29a804e80e3)) (q (w 0x1702027c43f09da 0xd1c0708433000a 0x172a002c34906da 0x1618c8005032a) (w 0x1de1b6836b00e1 0xd4c19d829b00e1 0x141c180770b96 0x16bc02782c905a2)))) (q (q (q (w 0x3d42d3803f0772 0x11b419f853508ee 0x1094284843f09ca 0x242d683d7003a) (w 0x9402480d10016 0x31400485ad0b52 0x19404b40058016 0xd54006805b06d2)) (q (w 0x18cc0658319022a 0x169c078809102fa 0x19cc21f84e5003a 0x27c06884770936) (w 0x130a012c0f501a6 0x17541ad802d0622 0x11b400e85a701c2 0xb6189843f09ca))) (q (q (w 0x35c0b782c50711 0xa7407a8091005a 0xb600e85a70b5a 0xb4068852f0935) (w 0x24400480250b46 0xb6002800b01ea 0x18cc04a822704d1 0x2dc032800f00fe)) (q (w 0x11dc24d867301e2 0x10b412a86b0801f 0xe400a83d70a86 0x38400881230376) (w 0x1e408e845103f2 0x3c053859308fa 0x169c048802d05fa 0xcfc29a80f501f2))))) (q (q (q (q (w 0x1094253843f08da 0x9406885ad003a 0x2400580050b3a 0x8540d7828a800b) (w 0x3e1bc82c08017 0x48c1c980070b81 0x1e212850900ea 0x6f41f382a302a9)) (q (w 0x19340fe85d907b2 0x16842c5859f0242 0x962128509094e 0x171a016c46102c5) (w 0x13ba01cc2dd0ce2 0x14a420b8319048e 0xadc026403f884a 0x1360b485888093))) (q (q (w 0x1622027c1970b11 0x4bc2c44075833a 0xee01d858880ef 0x162203fc1930b11) (w 0x6d42c440918256 0x2863078588812f 0x1622053c1830925 0xb5c2c440b78dfa)) (q (w 0x31e16f8588818b 0x1622065c6250b11 0xf2c2c440d18a1a 0x35e09b858881a7) (w 0x19e206dc4a10b11 0x19842c440e18306 0x3e60c1852a81e7 0x162208dc1830c4d)))) (q (q (q (w 0x60c00c411d8aa2 0x49619e85888033 0x1622093c6eb0b11 0x17ec2c4412986ae) (w 0x4b634985888257 0x1622097c54b0b11 0x1bd42c441378c2a 0x4f632d85888277)) (q (w 0x162209fc6070b11 0x13fc2c4414d8bbe 0x56e233858882af 0x16220b0c4730b11) (w 0x5fc2c4416389d2 0x5160a2858882cb 0x16220b3c4eb0b11 0x17ac2c441698cfa))) (q (q (w 0x5be1e8858882d7 0x16220b8c34d0b11 0x4442c44105820a 0x5d600e85a68223) (w 0xe20bbc0050afd 0x182430640398776 0x67c2c381170242 0x1084283801b0956)) (q (w 0x5dc2ce81bf03e2 0xb1436485aa82fb 0x9fc1f983f707f2 0x27c2c285b702a2) (w 0x13b4237806d0d1e 0x10fc21083e10a42 0x5d410c83bb0bb6 0x5f42ce817f837e)))))) (q (q (q (q (q (w 0x105201cc1770072 0x12ac1d5853b022e 0x60e10c817d8842 0xec17c418d8c12) (w 0x8640f880cd02fa 0x1cc07880e6819b 0x8641f080cd02ea 0x5fc0664073837e)) (q (w 0xe40bb859d00e6 0x1ce07880468073 0x12740a981a10311 0x4841eb8421008a) (w 0x6ac1298108808b 0x141c2a68535035e 0x3362df8219067e 0x1cc073c59d0072))) (q (q (w 0x1142d6407382ee 0x1cc0738175008b 0x1ce2ce803907c6 0xd62084c2570add) (w 0x169c2b5846b0df2 0x336066859c82a7 0x3a40bec13d046d 0x16fc14e815300fa)) (q (w 0x5d410c85ad0b46 0x1cc07380f1003a 0x1142ce407382ee 0xe41f180e702ea) (w 0x151c320403980e6 0x1ce10081f6808b 0x5400181730059 0x185c11283ab03f6)))) (q (q (q (w 0xe0d385990242 0x15fa00ac0af0209 0xe4013859d031a 0xe4013857e805b) (w 0x4160d8853a81cf 0xb417c41538abe 0xb401d8182805b 0xe4013859d0afe)) (q (w 0x94c09c8178805b 0x153429d83ab04aa 0x4e60df84210956 0x15ac036817d02d9) (w 0x5d410c840107c2 0x5f62ce8179837e 0x1612016c02d01ce 0x43c0c384610026))) (q (q (w 0x94c1d585370a3e 0x1734255807b04aa 0x6fc21083e102ea 0x2342bb8563034e) (w 0x18dc016408d83e2 0x9fc0c3851e81cf 0x1a3c04f84a30b0a 0xf84255806d0756)) (q (w 0x2342ce81bf0842 0x39c01c8027005a 0x47c0fe402d8432 0x18421d408d80f6) (w 0x514048811503fe 0x15fc04583b70252 0x39e0168039004e 0x12ac03941298c6e))))) (q (q (q (q (w 0xaa2039c4210702 0x1cc292811707aa 0x50c0534073876e 0x29e1db814f0552) (w 0x7b411481410229 0x9c2bf807d0136 0x39c053812901e2 0x5060f88039005a)) (q (w 0x5041e7807d0135 0x4a407880270afe 0xb407383b7014e 0x1ca013c1f10072) (w 0x3c10c802708d6 0xb401c8129003a 0x9e05e80ca801f 0x7c4304811102b5))) (q (q (w 0x6ac167402d801e 0xeac29d854d0246 0x12e400584210956 0x11f42d1815d067e) (w 0x7c42d7801b075e 0x3c016832f0a22 0x5dc0be859d02ee 0xb60d884968037)) (q (w 0xeaa01cc6370035 0x38c09086a504f6 0x77424a4073837e 0xe5c1a88155082e) (w 0x48425983d900f6 0x1a2c32685a1004a 0x108424e81f10b3e 0x3c21285290a12)))) (q (q (q (w 0x86400140258036 0x127419f84b90b66 0x6c00784210956 0x27c0b685808007) (w 0x56434680730472 0xe40ba80250006 0x1084255849d03e2 0x86409c40038036)) (q (w 0x6e001859d077e 0xe00180090afd 0x2607880450cdd 0x5e400140258076) (w 0x18dc001c01b0b3a 0xe6c03280c88037 0x95408c86488073 0x38c009839704a6))) (q (q (w 0x16bc2dc81590d1a 0x12ac0df808d093a 0x69c0ba800f0842 0xe00d80030b3a) (w 0x942f94013819a 0x1400dc57f01e2 0x69c20840138026 0x1674009815903e2)) (q (w 0x157a009c00f0b5e 0x9e40d8856f002a 0xcfc25c82190a0e 0x5631b81770b3a) (w 0x175a00dc0050036 0x120c24584850766 0x6b416940258902 0x9c41fd801709fa))))))) (q (q (q (q (q (q (w 0x10b422283eb07ba 0x140c26985310766 0x139429a8465021e 0x11c41978511087e) (w 0xe5c08f8119034e 0x94c210849d02b2 0x12e410c859904aa 0x10040804017867e)) (q (w 0xc5401780250c8e 0x95c1298255002e 0x16642388119023e 0xefc10c81a7072e) (w 0x127419f84b902ea 0x56419785110842 0x142ce801b0b5e 0x3c00a80030026))) (q (q (w 0x158407e85708007 0x2bc084854c801f 0x32c068820f0b3a 0xc0bb85930112) (w 0x5600185928027 0x15fa00bc089004d 0x4c0788005008e 0x6e04480ec8027)) (q (w 0x962ad84cb0209 0x16b2013c32d0c19 0xbe19f85210056 0x5da022c01307c6) (w 0x5402280f101c2 0xac2d940458026 0xbca015c33f0a42 0x23c24f8047869e)))) (q (q (q (w 0x11e02380ee80cb 0xbaa039c0230a35 0x19403dc5ad08d6 0xac2ce80470106) (w 0x540bb8013008a 0x94041826e808f 0x8c01e8073034e 0x5dc210849d008e)) (q (w 0x4c02280150056 0x6e078801a804b 0x6c01e845b001d 0x6c2bf400f81e2) (w 0x6e00a8025000a 0x156c07e845b0ad9 0x3c00d803d00e6 0x15fc210849d01e2))) (q (q (w 0x140228015004a 0xbbc06f40058026 0xec420984370cd6 0x119411785030a3a) (w 0x148424e85290a2e 0x109412982550442 0x18742b1833f0842 0x94c042400f834e)) (q (w 0x108430e8563093a 0xc0074015834e 0xf8c00283bf0026 0x15426e401b8b3a) (w 0x6c00283e3076e 0x16bc0ac80148037 0x4c00ac59d0006 0x1600d8005077e))))) (q (q (q (q (w 0x1b7a009c2570681 0x3c4320867f0106 0x142c980f108b6 0x4f2002c00302ee) (w 0x2cc2d6401b8106 0x960018593000a 0xc4107803b02a5 0x1094284802501ae)) (q (w 0x960018593011e 0x6c22c84d70ad5 0xae18a85bf0abe 0x197409f80ab0421) (w 0x95c2b78089015e 0xac03580770a66 0x168c2ce80030b26 0x14a419f85350972))) (q (q (w 0x5dc01285a7084a 0x19b42b74025800a 0x83c12b8029097a 0x10842b1861d04de) (w 0x3a014c08f034e 0x20c08180930042 0x69c2c982230ad6 0x176c29085630842)) (q (w 0x167430e82570ade 0x3e0bb8003004a 0x272010c17102ed 0x9600285e30c22) (w 0x4dc2b780fb0ad5 0xac2af85a7041a 0xcfc25f8535062a 0x167400185930842)))) (q (q (q (w 0xc60bb80050b46 0x1ec17c81070125 0x5dc014802f0842 0x168c2ce80030b26) (w 0xa601881a7000a 0xa4047808300f5 0xc4001859302ee 0xc01085928053)) (q (w 0x4a010c029001e 0xbe4106856f080a 0x9b405285af02b2 0x52009c1a7011e) (w 0x560108029077e 0x5400180250b25 0x167401480210026 0x5dc00780030b26))) (q (q (w 0x2bc33f4005800a 0x3c400d811d001f 0xa0c08b81808027 0x164c07886dd0046) (w 0x1422986050006 0x5dc10680130cfe 0x4e00180050b26 0x164c078845b0c81)) (q (w 0x4c0bb8003000a 0x4ba002c22d0007 0xc19f84b908fa 0xc026841b0936) (w 0xa009c00302de 0x5ec227401582c2 0xe6c331860303d2 0xc05c826503a6)))))) (q (q (q (q (q (w 0x10a415b82a48037 0x141416182e70d2e 0x11f431a8567000e 0x164c2bf85ad0b5e) (w 0x142c19f853505fa 0x4c21084530a2a 0x198c1f686c28043 0x99424381d30736)) (q (w 0x122012c0030172 0xf0c215842904b2 0x2c04c850505ce 0x11f42df86350ace) (w 0x942b785930b5a 0x14d425c80210b5e 0x114c28a850b067e 0x6c01240218026))) (q (q (w 0x6e00980210936 0x12e4010c47d0a71 0x96001849b067e 0x6c20d849b0041) (w 0x6e001833f0972 0xa010c0230751 0x97c0014029839a 0xc60268002805f)) (q (w 0xa01dc1d70005 0x2e400140458182 0x12605f8002808f 0xa026c2450005) (w 0x2ec00140558162 0x1ce05a800280cb 0xa03ec2490005 0x92c0014085849a)))) (q (q (q (w 0x23613280028113 0xa047c24f0005 0x98c001405d80ba 0x26612180028127) (w 0xa04dc4310005 0x1234001409d8c36 0x29e1d38002814b 0xa055c0c70005)) (q (w 0x1714001406780ce 0x2c610b8002815f 0xa059c2410005 0x154c00140b581b6) (w 0x2ee00281c68173 0xa05ec30f0005 0x187c00140bf81e6 0x31e2fe80028183))) (q (q (w 0xa064c0f90005 0x49400140cd8236 0x35e093800281a3 0x71206dc0050969) (w 0x4b400140df800a 0x38e322800281c3 0xa034c0690005 0x74c0014087810e)) (q (w 0x3b6226800281cf 0xa077c1330005 0x53400140f385ea 0x3ee0f7800281f3) (w 0xa07ec5b10005 0x79c001410182ca 0x41625280028207 0xa083c6b90005))))) (q (q (q (q (w 0x5a400141098aaa 0x4460b58002821f 0xa020c0410005 0x2b4001411b83a2) (w 0x4760f58002815b 0xa002c00501c9 0x28408a40038bf2 0xb601685588143)) (q (w 0x19e08180670141 0x6c00983b90171 0x83c02d82028037 0x944162854d071e) (w 0x103c04484ef022e 0x1142d785bf0c6a 0x54417e80870236 0x6e4026803e80b7))) (q (q (w 0x195408b85a70d3e 0x16b40a88635081e 0x17a4229850b0b5e 0xee402d85a30b7e) (w 0x23a026c01b0026 0x13402dc11b008a 0x39c24d404d8036 0xfc0a8805a811f)) (q (w 0x23c0dc81d5075e 0x16b424d80470b5e 0x4e009801b009a 0x6e06b844b01c1) (w 0xbdc025403f8776 0x34031830b01b2 0x83c2b2832d0102 0x94408a8287026a)))) (q (q (q (w 0x108425f80890166 0x14142d6400d80ba 0x34289836908fa 0x1964010857e801b) (w 0x108423f800d0b4e 0x1962006c013007e 0x3400e8477065a 0xa2a006c013007e)) (q (w 0x67c21084bf08fa 0xe740834021801a 0x84078849b011a 0xfc006807f05c6) (w 0x234012400d8026 0x360068021810a 0x16a2012c25101fd 0x16bc2d185ad0cd2))) (q (q (w 0x2ac229851502a2 0x8400983bb001a 0xfe082849a801b 0x157c08b819f004d) (w 0x11f420c80df0a76 0x3401f85930afe 0x2c0f18648804f 0x164c07f80070152)) (q (w 0x108423f84bf0b5a 0x14d42b3803f000f 0x16a40ed833f07fa 0xc42bf85a30b5e) (w 0x9c006801302a2 0xec03e400b8042 0x14ec0c285c0801b 0x8c186847d052a)))))))) (q (q (q (q (q (q (w 0x114c23f850b01ba 0x16b42bf809f0842 0x1cc24d40218016 0x860058021004f) (w 0xa2c2b381ab000d 0xcfc23e84bf0a6a 0x9c2d185a90842 0x4c005857f0042)) (q (w 0xe4c03c802c800f 0x861dd80aa8017 0x2f4051802300d1 0x1cc03e849b0ade) (w 0xc400380bf0236 0xb600985a90afe 0x10641c9820f0961 0xcb42af84770236))) (q (q (w 0xa5408b830d0046 0x114c28586970886 0x16b431a85af0afe 0xaf2025c007005a) (w 0x2a400280330542 0xdc42d1801f02ea 0x16b42d485af0c6a 0x114c23f85150afe)) (q (w 0x4c016804b0842 0x1c01683b901f6 0x45404980b4800b 0x4e024801a800f) (w 0x29c16281510981 0x16bc07f82510162 0x141dd80130b5a 0x3c409582e08037)))) (q (q (q (w 0xeec02480130036 0x182407c4013800a 0x4c069801b8042 0xc9a00fc005021e) (w 0x168c14e85e50642 0x164c2d685a90b5e 0x7c21284e30a52 0x43c009801b0b4e)) (q (w 0x19400a4013800a 0x3f200ac013000a 0x4e00a83b90026 0x43c2d385350055) (w 0x1400b85a3067e 0x11ac1d040158026 0x194065806d0106 0xbf404385a90b4e))) (q (q (w 0x10d424a4017821e 0x142c190847b0786 0x16bc22980fb075e 0x16b414e85a90772) (w 0x19405f401b8b4e 0x5400b85a30036 0x160098005021e 0x2ca005c00b0af9)) (q (w 0xcb40054013839e 0x50c027400b8046 0x1e408640158292 0x169c2d485930642) (w 0x6e0128088802f 0xe00d80030935 0x15fc14a86ff002d 0xef420e83d30d42))))) (q (q (q (q (w 0x45404880610062 0x1402e80030052 0x7e10e85928037 0xf541b4847d0a49) (w 0x24411e813b0a26 0x1740028029022a 0xc00d8031077a 0x8604a80f68037)) (q (w 0x6e001801b0075 0x42c04a806f0b75 0x10c26d80258afe 0x31400a819f012e) (w 0x140468007016e 0x35c12880ad0046 0x164029810300c2 0x2a003c0030036))) (q (q (w 0x169c042806704a2 0xef400d8005083a 0x40c08a4007800e 0x10a005c01b01e6) (w 0x24405b8075012e 0x6c00280070016 0x14c02c8020800f 0x2dc0628015012e)) (q (w 0x1400380f10016 0x6c04e801b0006 0x1e0a385928007 0x15fc1de841d0b4e) (w 0x140018031013e 0x6e02280028017 0x16a4220840703b5 0x14d42d7847d0b46)))) (q (q (q (w 0x17c1b18369067e 0x86001815100ae 0xa600d80310016 0xa42d380cf0af1) (w 0x10fc23684ed0036 0xc4001809f0016 0x15fa005c003004e 0x1b4c003c5a7000e)) (q (w 0xa60028003013e 0x6c01480310041 0x1e001809f000e 0x2c00380c70935) (w 0x92003c0030132 0x31400a819f00a2 0x454011832d016e 0x1cc128802f0142))) (q (q (w 0x14001805701e6 0x2dc0a585cf000e 0x3cc01781150122 0x2e003800501a2) (w 0x2dc04b804300d1 0x5405e80a4802b 0x2e00280070016 0x55c08a802f0149)) (q (w 0x1c0798005077a 0x9c001400b8016 0x1124211400b8016 0x1c01d800d00be) (w 0x402001c0030016 0x1ac1de80310236 0x2e0028003000f 0x26c0718449006d)))))) (q (q (q (q (q (w 0xc005816300ee 0x4440824003800a 0x2e002800300ba 0x94400586410c15) (w 0x44408a81670212 0x2e001800500ba 0x2c08780f30081 0x2c04e80050006)) (q (w 0x44c08880128017 0x19400180050016 0x14003800b8006 0x14001800b02e2) (w 0x1604680388007 0x1e22986050315 0x2e2c986370005 0x94408d80af040d))) (q (q (w 0xc2b1861d041e 0x11c002400d8016 0x34078849b0ce6 0x1c0b980ba800b) (w 0x1c2009c1bd0232 0xe0c0af82c70676 0x1f404f81b9070e 0x10fc276808d010a)) (q (w 0x1c0a883130642 0x168c2d484d1034e 0x1407a81750936 0xe1a00ac00d0006) (w 0x10fc27682770612 0x166406a80128037 0x86400d801f08a2 0x12fc2558295034e)))) (q (q (q (w 0x30c00e8421002e 0x1e42d483210936 0x126a009c1750b26 0x340018013023a) (w 0x162bf8015000a 0x3b40a88023000d 0x36c0744007810a 0x1a006c00501e2)) (q (w 0xc30e8251034e 0x1e0028065000a 0x1400380650019 0x1e07886d8800b) (w 0x3c4075803d0011 0x3f2006c0650013 0x3ba009c005076e 0x406e806d013e))) (q (q (w 0xd400280870006 0x600280870006 0x2a00ac5630005 0x42bf40178ce6) (w 0x19cc000c43f08da 0x1540664017802e 0x6e00280030cfe 0x12ba00fc0050115)) (q (w 0x164c00885ad0b7e 0x12ec00f80050006 0x5c001801d088e 0x4c09840118aca) (w 0x4600885a70006 0x442b2801b0ac5 0xa008c0170006 0x4c03d80130032))))) (q (q (w 0x322009c0110006 0x75400b800300ca 0xe00980050022 0xc33f8055000d) (w 0x52001c011002e 0xc17e80870aca 0x3c0044007800a 0xe0018017000e)) (q (w 0x1401f80010015 0x406080028003 0x4005800d05f2 0x20c03280ee800f) (w 0xc0028001000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h32 h40 h48 h55 h59 h61 h67 h69 h73 h95 h96 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z1375,(R u126 Z2787 126),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u73 Z542 73),(R u32 Z1623 32),Z3469,(R u73 Z542 73)⟩,⟨(R Z799 u48 48),(R u40 Z1965 40),Z3773,(R Z799 u48 48)⟩,⟨(R u82 Z1120 82),(R Z2297 u61 61),Z3975,(R u82 Z1120 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u60 (R u32 Z1412 32) 60),(R (R Z2960 u123 123) u125 125),(R (R Z298 u66 66) u69 69)⟩,⟨Z621,Z1765,Z3559,Z621⟩,⟨Z935,Z2076,Z3826,Z935⟩,⟨(R u56 Z1186 56),(R u63 Z2394 63),Z4060,(R u56 Z1186 56)⟩⟩,⟨⟨Z346,Z1478,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z346⟩,⟨(R u73 Z663 73),(R u98 Z1839 98),Z3620,(R u73 Z663 73)⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3868,(R u82 Z998 82)⟩,⟨(R (R Z1256 u9 9) u17 17),Z2604,(R (R Z1256 u9 9) u17 17),(R (R Z1256 u9 9) u17 17)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1534,Z3325,(R u73 (R u65 Z452 65) 73)⟩,⟨Z750,(R (R Z1901 u69 69) u97 97),Z3716,Z750⟩,⟨(R Z1046 u17 17),(R Z2218 u111 111),Z3913,(R Z1046 u17 17)⟩,⟨(R u18 Z1303 18),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1391 u123 123),(R u56 Z2872 56),(R u1 Z102 1)⟩,⟨(R u73 Z550 73),(R (R u32 Z1630 32) u64 64),Z3493,(R u73 Z550 73)⟩,⟨Z814,(R (R Z2007 u104 104) u119 119),Z3787,Z814⟩,⟨(R Z1151 u55 55),(R (R Z2323 u111 111) u125 125),(R (R Z4025 u48 48) u112 112),(R Z1151 u55 55)⟩⟩,⟨⟨Z310,(R (R Z1442 u96 96) u124 124),(R u60 Z2968 60),Z310⟩,⟨Z633,Z1777,Z3578,Z633⟩,⟨Z948,(R u73 Z2094 73),Z3837,Z948⟩,⟨(R u32 Z1196 32),(R u63 Z2401 63),(R (R Z4124 u48 48) u112 112),(R u32 Z1196 32)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z1495 u95 95) u125 125),(R u128 (R u126 Z3216 126) 128),(R Z401 u104 104)⟩,⟨Z720,Z1860,Z3637,Z720⟩,⟨(R u82 Z1008 82),Z2174,Z3882,(R u82 Z1008 82)⟩,⟨(R u73 Z1264 73),(R (R Z2620 u55 55) u59 59),(R u73 Z1264 73),(R u73 Z1264 73)⟩⟩,⟨⟨Z497,(R u126 Z1546 126),Z3333,Z497⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1910 34),Z3735,(R (R Z773 u95 95) u111 111)⟩,⟨Z1064,Z2223,Z3929,Z1064⟩,⟨(R u82 Z1323 82),(R (R Z2724 u55 55) u61 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u32 Z1395 32),(R (R Z2933 u59 59) u61 61),(R (R Z191 u66 66) u67 67)⟩,⟨Z565,(R u98 Z1739 98),Z3505,Z565⟩,⟨(R u82 Z906 82),(R u56 (R u40 Z2014 40) 56),Z3803,(R u82 Z906 82)⟩,⟨Z1156,(R (R Z2355 u48 48) u62 62),Z4040,Z1156⟩⟩,⟨⟨Z317,Z1453,(R u126 Z2998 126),Z317⟩,⟨Z647,(R (R Z1794 u67 67) u97 97),Z3594,Z647⟩,⟨(R (R Z964 u67 67) u81 81),(R u73 Z2109 73),Z3849,(R (R Z964 u67 67) u81 81)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4138 u48 48) u112 112),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1500,(R u63 Z3246 63),(R u73 (R u65 Z437 65) 73)⟩,⟨Z724,Z1872,Z3644,Z724⟩,⟨Z1023,Z2185,Z3886,Z1023⟩,⟨(R u73 Z1273 73),(R (R Z2645 u119 119) u123 123),(R u73 Z1273 73),(R u73 Z1273 73)⟩⟩,⟨⟨Z519,(R u63 (R u32 Z1563 32) 63),Z3341,Z519⟩,⟨Z777,(R u34 Z1922 34),Z3742,Z777⟩,⟨(R u18 Z1077 18),(R u60 Z2243 60),Z3956,(R u18 Z1077 18)⟩,⟨Z1341,(R (R Z2747 u119 119) u125 125),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u60 (R u32 Z1401 32) 60),Z2946,(R u1 Z211 1)⟩,⟨Z615,Z1752,Z3538,Z615⟩,⟨Z922,Z2064,Z3810,Z922⟩,⟨(R (R Z1179 u95 95) u119 119),Z2364,Z4053,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z323,(R Z1469 u61 61),(R u60 Z3087 60),Z323⟩,⟨Z654,(R u40 (R u34 Z1810 34) 40),Z3614,Z654⟩,⟨(R u18 Z971 18),(R u34 Z2131 34),Z3861,(R u18 Z971 18)⟩,⟨Z1235,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1235,Z1235⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u32 Z1514 32),Z3319,(R u73 (R u65 Z446 65) 73)⟩,⟨Z735,Z1881,Z3686,Z735⟩,⟨Z1038,(R Z2195 u59 59),Z3901,Z1038⟩,⟨Z1288,(R u56 Z2654 56),Z1288,Z1288⟩⟩,⟨⟨Z531,(R u63 Z1573 63),Z3460,Z531⟩,⟨(R u32 Z785 32),(R u98 Z1948 98),Z3756,(R u32 Z785 32)⟩,⟨(R u82 Z1103 82),(R (R Z2270 u112 112) u124 124),Z3969,(R u82 Z1103 82)⟩,⟨(R Z1364 u59 59),Z2753,(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1388 u95 95),(R u126 Z2788 126),(R u1 Z99 1)⟩,⟨Z544,(R u32 Z1627 32),Z3471,Z544⟩,⟨Z804,(R Z1984 u55 55),Z3774,Z804⟩,⟨Z1129,(R Z2299 u61 61),Z3976,Z1129⟩⟩,⟨⟨Z300,(R u60 (R u32 Z1413 32) 60),(R (R Z2961 u123 123) u125 125),Z300⟩,⟨Z622,Z1766,Z3561,Z622⟩,⟨Z937,(R (R Z2088 u9 9) u33 33),Z3829,Z937⟩,⟨(R u56 Z1189 56),(R u63 Z2396 63),(R (R Z4105 u48 48) u112 112),(R u56 Z1189 56)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1481,(R (R u60 Z3097 60) u64 64),(R (R Z348 u67 67) u69 69)⟩,⟨Z671,(R u98 Z1841 98),Z3632,Z671⟩,⟨(R u82 Z999 82),(R u98 Z2157 98),Z3875,(R u82 Z999 82)⟩,⟨(R (R Z1259 u9 9) u17 17),(R (R Z2615 u55 55) u59 59),(R (R Z1259 u9 9) u17 17),(R (R Z1259 u9 9) u17 17)⟩⟩,⟨⟨(R u73 Z455 73),(R u126 Z1535 126),Z3327,(R u73 Z455 73)⟩,⟨Z751,(R (R Z1903 u69 69) u97 97),Z3719,Z751⟩,⟨(R Z1048 u17 17),(R (R Z2219 u111 111) u123 123),Z3919,(R Z1048 u17 17)⟩,⟨(R u18 Z1306 18),Z2700,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1392 u95 95) u123 123),(R u56 (R u40 Z2878 40) 56),(R u1 Z104 1)⟩,⟨(R u73 Z551 73),(R (R u32 Z1631 32) u64 64),Z3495,(R u73 Z551 73)⟩,⟨(R (R Z827 u96 96) u112 112),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3789,(R (R Z827 u96 96) u112 112)⟩,⟨(R Z1153 u55 55),(R (R Z2325 u111 111) u125 125),Z4034,(R Z1153 u55 55)⟩⟩,⟨⟨Z314,(R (R Z1446 u96 96) u124 124),(R u60 Z2969 60),Z314⟩,⟨Z634,Z1778,Z3579,Z634⟩,⟨Z950,Z2102,Z3845,Z950⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u63 Z2402 63),Z4127,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z1496 u95 95) u125 125),(R u128 (R u126 Z3218 126) 128),(R Z402 u104 104)⟩,⟨Z721,Z1866,Z3639,Z721⟩,⟨(R u82 Z1009 82),Z2175,Z3883,(R u82 Z1009 82)⟩,⟨Z1265,Z2636,Z1265,Z1265⟩⟩,⟨⟨Z498,(R u63 (R u32 Z1557 32) 63),Z3335,Z498⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1911 34),Z3737,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u60 Z2226 60),(R (R Z3931 u48 48) u112 112),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1325 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u60 Z1398 60),(R (R Z2934 u59 59) u61 61),(R u1 Z205 1)⟩,⟨Z610,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3521,Z610⟩,⟨(R u82 Z910 82),(R u56 (R u40 Z2017 40) 56),Z3805,(R u82 Z910 82)⟩,⟨Z1158,(R u126 Z2361 126),(R (R Z4041 u48 48) u112 112),Z1158⟩⟩,⟨⟨Z318,Z1455,(R (R Z3015 u114 114) u124 124),Z318⟩,⟨Z648,(R (R Z1795 u67 67) u97 97),Z3596,Z648⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z2119 34),Z3854,(R (R Z966 u67 67) u81 81)⟩,⟨Z1211,(R (R (R Z2512 u17 17) u33 33) u50 50),Z4153,Z1211⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u32 Z1501 32),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R u73 (R u65 Z440 65) 73)⟩,⟨Z725,(R Z1874 u33 33),Z3651,Z725⟩,⟨Z1025,(R Z2191 u59 59),Z3895,Z1025⟩,⟨Z1274,(R (R Z2646 u119 119) u123 123),Z1274,Z1274⟩⟩,⟨⟨Z522,(R u63 Z1569 63),Z3384,Z522⟩,⟨Z778,(R u98 Z1936 98),Z3745,Z778⟩,⟨(R u18 Z1081 18),(R Z2245 u48 48),Z3963,(R u18 Z1081 18)⟩,⟨Z1344,(R (R Z2748 u119 119) u125 125),Z1344,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u60 Z1403 60),Z2947,(R u1 Z213 1)⟩,⟨Z616,Z1754,Z3540,Z616⟩,⟨Z924,Z2065,Z3813,Z924⟩,⟨(R (R Z1180 u95 95) u119 119),(R u126 Z2365 126),Z4055,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z334,(R Z1470 u61 61),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z334⟩,⟨(R u73 Z656 73),(R u98 Z1827 98),Z3616,(R u73 Z656 73)⟩,⟨(R u18 Z972 18),(R u34 Z2134 34),Z3862,(R u18 Z972 18)⟩,⟨Z1236,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1236,Z1236⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1525 u62 62),Z3321,(R u73 (R u65 Z447 65) 73)⟩,⟨Z747,Z1886,Z3691,Z747⟩,⟨Z1039,(R Z2196 u59 59),Z3902,Z1039⟩,⟨(R u18 Z1293 18),(R u60 Z2656 60),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z532,(R u32 Z1617 32),Z3463,Z532⟩,⟨(R u32 Z789 32),(R Z1955 u104 104),Z3763,(R u32 Z789 32)⟩,⟨(R u82 Z1107 82),(R (R Z2275 u112 112) u124 124),Z3970,(R u82 Z1107 82)⟩,⟨(R Z1366 u59 59),(R u56 Z2756 56),(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z1389 u95 95) u123 123),(R (R Z2802 u114 114) u120 120),(R u1 Z100 1)⟩,⟨Z545,(R (R u32 Z1628 32) u64 64),Z3488,Z545⟩,⟨Z805,Z1997,Z3784,Z805⟩,⟨Z1135,(R Z2300 u61 61),Z3978,Z1135⟩⟩,⟨⟨Z302,Z1423,(R (R Z2964 u123 123) u125 125),Z302⟩,⟨Z628,(R Z1768 u33 33),Z3572,Z628⟩,⟨(R Z940 u17 17),(R (R Z2089 u9 9) u33 33),Z3830,(R Z940 u17 17)⟩,⟨(R u32 Z1190 32),(R u63 Z2398 63),Z4114,(R u32 Z1190 32)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1490,(R u128 (R u126 Z3214 126) 128),(R (R Z352 u67 67) u69 69)⟩,⟨Z718,Z1852,Z3633,Z718⟩,⟨(R u82 Z1000 82),Z2170,Z3880,(R u82 Z1000 82)⟩,⟨(R (R Z1260 u9 9) u17 17),(R (R Z2616 u55 55) u59 59),(R (R Z1260 u9 9) u17 17),(R (R Z1260 u9 9) u17 17)⟩⟩,⟨⟨(R u73 Z486 73),(R u126 Z1536 126),Z3328,(R u73 Z486 73)⟩,⟨Z752,(R (R Z1904 u69 69) u97 97),Z3722,Z752⟩,⟨Z1051,(R (R Z2221 u111 111) u123 123),Z3923,Z1051⟩,⟨(R u82 Z1316 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1393 u95 95) u123 123),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z184⟩,⟨(R u73 Z554 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3496,(R u73 Z554 73)⟩,⟨(R (R Z829 u96 96) u112 112),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3792,(R (R Z829 u96 96) u112 112)⟩,⟨(R Z1154 u55 55),(R (R Z2326 u111 111) u125 125),Z4038,(R Z1154 u55 55)⟩⟩,⟨⟨Z315,Z1447,(R (R Z2990 u50 50) u62 62),Z315⟩,⟨(R Z640 u9 9),Z1780,Z3589,(R Z640 u9 9)⟩,⟨Z952,(R u73 Z2103 73),Z3847,Z952⟩,⟨(R u32 Z1199 32),Z2488,(R (R Z4135 u48 48) u112 112),(R u32 Z1199 32)⟩⟩,⟨⟨(R Z403 u104 104),(R (R Z1497 u95 95) u125 125),(R u128 (R u126 Z3219 126) 128),(R Z403 u104 104)⟩,⟨Z722,Z1867,Z3641,Z722⟩,⟨(R u82 Z1011 82),Z2177,Z3884,(R u82 Z1011 82)⟩,⟨(R u73 Z1267 73),(R (R Z2641 u119 119) u123 123),(R u73 Z1267 73),(R u73 Z1267 73)⟩⟩,⟨⟨Z512,(R u63 (R u32 Z1560 32) 63),Z3337,Z512⟩,⟨(R (R Z775 u95 95) u111 111),(R u40 (R u34 Z1916 34) 40),Z3739,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u60 Z2231 60),Z3945,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1328 82),Z2736,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u32 Z1399 32),(R (R Z2935 u59 59) u61 61),(R u1 Z206 1)⟩,⟨Z612,Z1746,Z3524,Z612⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u56 (R u40 Z2021 40) 56),Z3806,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1167,Z2362,Z4044,Z1167⟩⟩,⟨⟨Z320,Z1464,(R u60 Z3085 60),Z320⟩,⟨(R u73 Z650 73),(R (R Z1796 u67 67) u97 97),Z3602,(R u73 Z650 73)⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z2122 34),Z3858,(R (R Z967 u67 67) u81 81)⟩,⟨Z1214,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1214,Z1214⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u32 Z1502 32),Z3317,(R u73 (R u65 Z441 65) 73)⟩,⟨Z726,(R Z1875 u33 33),Z3665,Z726⟩,⟨Z1027,(R Z2193 u59 59),Z3897,Z1027⟩,⟨(R u73 Z1277 73),Z2647,(R u73 Z1277 73),(R u73 Z1277 73)⟩⟩,⟨⟨Z529,(R u63 Z1571 63),Z3385,Z529⟩,⟨(R u32 Z780 32),(R u98 Z1937 98),Z3746,(R u32 Z780 32)⟩,⟨(R u18 Z1083 18),Z2253,Z3964,(R u18 Z1083 18)⟩,⟨Z1355,(R (R Z2750 u119 119) u125 125),Z1355,Z1355⟩⟩⟩,⟨⟨⟨Z287,(R u60 Z1404 60),Z2948,Z287⟩,⟨Z617,Z1763,Z3543,Z617⟩,⟨Z926,Z2067,Z3817,Z926⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 Z2374 126),(R (R Z4056 u48 48) u112 112),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z335,(R Z1471 u61 61),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z335⟩,⟨(R u73 Z657 73),(R u98 Z1828 98),Z3617,(R u73 Z657 73)⟩,⟨(R u18 Z981 18),(R u98 Z2145 98),Z3864,(R u18 Z981 18)⟩,⟨Z1239,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1239,Z1239⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1532,Z3323,(R u73 (R u65 Z449 65) 73)⟩,⟨Z748,Z1892,Z3704,Z748⟩,⟨Z1043,Z2198,Z3908,Z1043⟩,⟨(R u18 Z1297 18),(R u60 (R u56 Z2664 56) 60),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u73 Z539 73),(R u32 Z1618 32),Z3465,(R u73 Z539 73)⟩,⟨(R u32 Z791 32),Z1958,Z3765,(R u32 Z791 32)⟩,⟨(R u82 Z1109 82),Z2276,Z3971,(R u82 Z1109 82)⟩,⟨(R Z1367 u59 59),(R u56 Z2757 56),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z1390 u95 95) u123 123),(R u56 (R u40 Z2871 40) 56),(R u1 Z101 1)⟩,⟨Z548,(R (R u32 Z1629 32) u64 64),Z3491,Z548⟩,⟨Z808,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3786,Z808⟩,⟨Z1141,(R Z2302 u61 61),Z4018,Z1141⟩⟩,⟨⟨Z306,Z1428,Z2965,Z306⟩,⟨Z632,(R Z1769 u33 33),Z3575,Z632⟩,⟨(R Z941 u17 17),Z2093,Z3835,(R Z941 u17 17)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u63 Z2399 63),(R (R Z4115 u48 48) u112 112),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z353,(R Z1494 u95 95),(R u128 (R u126 Z3215 126) 128),Z353⟩,⟨Z719,Z1854,Z3635,Z719⟩,⟨(R u82 Z1007 82),Z2172,Z3881,(R u82 Z1007 82)⟩,⟨Z1262,(R (R Z2619 u55 55) u59 59),Z1262,Z1262⟩⟩,⟨⟨(R u73 Z489 73),(R u126 Z1545 126),Z3331,(R u73 Z489 73)⟩,⟨Z755,(R u40 (R u34 Z1906 34) 40),Z3726,Z755⟩,⟨Z1053,(R (R Z2222 u111 111) u123 123),Z3924,Z1053⟩,⟨(R u82 Z1319 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z185,Z1394,Z2912,Z185⟩,⟨Z557,(R u98 Z1735 98),Z3498,Z557⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2010 u111 111) u119 119),Z3801,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1155 u55 55),(R (R Z2328 u111 111) u125 125),Z4039,(R Z1155 u55 55)⟩⟩,⟨⟨Z316,Z1452,(R u126 Z2997 126),Z316⟩,⟨(R u73 Z645 73),Z1789,Z3591,(R u73 Z645 73)⟩,⟨Z961,(R u73 Z2106 73),Z3848,Z961⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2499,(R (R Z4136 u48 48) u112 112),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z1499 u95 95) u125 125),(R u126 (R Z3228 u125 125) 126),(R Z405 u104 104)⟩,⟨Z723,Z1868,Z3642,Z723⟩,⟨(R u82 Z1012 82),Z2179,Z3885,(R u82 Z1012 82)⟩,⟨(R u73 Z1271 73),(R (R Z2642 u119 119) u123 123),(R u73 Z1271 73),(R u73 Z1271 73)⟩⟩,⟨⟨Z518,(R u63 (R u32 Z1562 32) 63),Z3339,Z518⟩,⟨(R (R Z776 u95 95) u111 111),(R u40 (R u34 Z1917 34) 40),Z3741,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u60 Z2233 60),(R (R Z3952 u48 48) u112 112),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1329 82),Z2745,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u32 Z1400 32),(R (R Z2938 u59 59) u61 61),(R u1 Z207 1)⟩,⟨Z613,Z1751,Z3536,Z613⟩,⟨Z917,(R (R u40 Z2033 40) u48 48),Z3809,Z917⟩,⟨(R (R Z1177 u95 95) u119 119),(R u126 Z2363 126),Z4045,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z322,Z1468,(R u60 Z3086 60),Z322⟩,⟨(R u73 Z651 73),(R u34 Z1801 34),Z3613,(R u73 Z651 73)⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z2128 34),Z3860,(R (R Z969 u67 67) u81 81)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2525,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u32 Z1503 32),Z3318,(R u73 (R u65 Z443 65) 73)⟩,⟨Z729,Z1880,Z3670,Z729⟩,⟨Z1037,(R Z2194 u59 59),Z3900,Z1037⟩,⟨(R u73 Z1280 73),(R u60 (R u56 Z2652 56) 60),(R u73 Z1280 73),(R u73 Z1280 73)⟩⟩,⟨⟨Z530,(R u63 Z1572 63),Z3446,Z530⟩,⟨(R u32 Z783 32),(R u98 Z1938 98),Z3749,(R u32 Z783 32)⟩,⟨(R u18 Z1094 18),Z2258,Z3965,(R u18 Z1094 18)⟩,⟨(R Z1363 u59 59),(R (R Z2752 u119 119) u125 125),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨Z288,(R u60 (R u32 Z1407 32) 60),(R (R Z2959 u123 123) u125 125),Z288⟩,⟨Z618,Z1764,Z3553,Z618⟩,⟨Z934,Z2070,Z3823,Z934⟩,⟨Z1182,(R u126 Z2375 126),Z4059,Z1182⟩⟩,⟨⟨Z336,(R Z1473 u61 61),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z336⟩,⟨Z660,(R u98 Z1829 98),Z3619,Z660⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),Z3866,(R u82 Z997 82)⟩,⟨Z1248,Z2594,Z1248,Z1248⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u126 Z1533 126),Z3324,(R u73 (R u65 Z450 65) 73)⟩,⟨Z749,(R (R Z1900 u69 69) u97 97),Z3706,Z749⟩,⟨(R Z1044 u17 17),(R (R Z2217 u111 111) u123 123),(R (R Z3909 u48 48) u112 112),(R Z1044 u17 17)⟩,⟨(R u18 Z1299 18),(R u60 (R u56 Z2665 56) 60),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R u73 Z541 73),(R u32 Z1620 32),Z3467,(R u73 Z541 73)⟩,⟨(R u32 Z794 32),(R u40 Z1962 40),Z3771,(R u32 Z794 32)⟩,⟨(R u82 Z1113 82),Z2281,(R (R Z3972 u48 48) u112 112),(R u82 Z1113 82)⟩,⟨Z1369,(R (R Z2778 u50 50) u62 62),Z1369,Z1369⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
