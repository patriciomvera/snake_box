import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 1499191) (lf 1990771) (lf 155655)) (node (lf 30238650327047) (lf 47834058006599) (lf 3506487) (lf 30238650327047)) (node (lf 2214846481) (lf 114912656949392) (lf 85771570872336) (lf 2214846481)) (node (lf 15772016811) (lf 120960977617098) (lf 15772016811) (lf 15772016811))) (node (node (lf 1400987) (lf 466999) (lf 206715971371064) (lf 1400987)) (node (lf 7969822186296669536392) (lf 15638012103) (lf 3293509) (lf 7969822186296669536392)) (node (lf 88521156264080) (lf 7852433491) (lf 126454038577176) (lf 88521156264080)) (node (lf 1360113478899417102) (lf 14832853149) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 13892722831) (lf 1414163272302936090) (lf 3482023) (lf 13892722831)) (node (lf 120409073901723) (lf 14698537163) (lf 3514795) (lf 120409073901723)) (node (lf 127005875314855) (lf 12617996333166656798742) (lf 100067235512366) (lf 127005875314855)) (node (lf 97318457409704) (lf 63229100089443) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 3422740499) (lf 12685107373) (lf 3195173) (lf 3422740499)) (node (lf 10551960966121102983190) (lf 12322848423588720623686) (lf 3309941) (lf 10551960966121102983190)) (node (lf 11879653513) (lf 5973385241) (lf 119860592590926) (lf 11879653513)) (node (lf 133053390684339) (lf 1908841) (lf 133053390684339) (lf 133053390684339)))) (node (node (node (lf 2617434119) (lf 1396146674501828630) (lf 133605898215603) (lf 2617434119)) (node (lf 100615985504407) (lf 118211393167559) (lf 3506491) (lf 100615985504407)) (node (lf 2214830105) (lf 63227757748243) (lf 113259361976336) (lf 2214830105)) (node (lf 4094042157) (lf 120410617757850) (lf 4094042157) (lf 4094042157))) (node (node (lf 95118293082253) (lf 3825541145) (lf 1941693) (lf 95118293082253)) (node (lf 50029859676187) (lf 14564270217) (lf 3359055) (lf 50029859676187)) (node (lf 12081004712) (lf 14832804051) (lf 86871887822876) (lf 12081004712)) (node (lf 96768768688294) (lf 778327) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 11745353871) (lf 103366643826858) (lf 3244303) (lf 11745353871)) (node (lf 51131384569877) (lf 6241755211) (lf 3457383) (lf 51131384569877)) (node (lf 126456052383911) (lf 118211661586583) (lf 102266795671606) (lf 126456052383911)) (node (lf 63225610018867) (lf 16242229475) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 117108525703317) (lf 4094107681) (lf 3162407) (lf 117108525703317)) (node (lf 88521357615255) (lf 114363102478534) (lf 3449251) (lf 88521357615255)) (node (lf 1400875) (lf 119311441764505) (lf 133054732320846) (lf 1400875)) (node (lf 4094107701) (lf 15638003880) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 109962438246537) (lf 100617327796375) (lf 133605831098546) (lf 109962438246537)) (node (lf 100066162573463) (lf 117661570236615) (lf 3375425) (lf 100066162573463)) (node (lf 270361) (lf 133605361361107) (lf 1179664) (lf 270361)) (node (lf 12684992683) (lf 6241869853) (lf 12684992683) (lf 12684992683))) (node (node (lf 43432789811215) (lf 101717040857256) (lf 3162371) (lf 43432789811215)) (node (lf 50031738740763) (lf 58829174317131) (lf 3424599) (lf 50031738740763)) (node (lf 56628540153895) (lf 16443449557) (lf 128653330300956) (lf 56628540153895)) (node (lf 1450033) (lf 6376087631) (lf 1450033) (lf 1450033))) (node (node (lf 44533509398543) (lf 1548349) (lf 3490077) (lf 44533509398543)) (node (lf 6936696433977169445004) (lf 14027432139) (lf 3441003) (lf 6936696433977169445004)) (node (lf 3825541159) (lf 118211594469526) (lf 128655075131446) (lf 3825541159)) (node (lf 11289920813158069854226) (lf 1612345848116297798) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 17044108140563) (lf 175925887369248) (lf 3506479) (lf 17044108140563)) (node (lf 87971601793166) (lf 113813011087502) (lf 3359103) (lf 87971601793166)) (node (lf 58827831894059) (lf 51133398278171) (lf 126458467762266) (lf 58827831894059)) (node (lf 12416622771) (lf 1630362445917470762) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 1663117) (lf 100617260679318) (lf 1675403390463148084) (lf 1663117)) (node (lf 84628054252200188107210772) (lf 5973352521) (lf 3522881) (lf 84628054252200188107210772)) (node (lf 88521357598865) (lf 133055538430163) (lf 102264782405656) (lf 88521357598865)) (node (lf 26941189349391) (lf 14832853205) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 43433863667727) (lf 33539064422427) (lf 3293443) (lf 43433863667727)) (node (lf 14698127515) (lf 13893214411) (lf 3244381) (lf 14698127515)) (node (lf 10847144907794660253702) (lf 1761367) (lf 117658348077086) (lf 10847144907794660253702)) (node (lf 3288702993) (lf 1585318752055656480) (lf 3288702993) (lf 3288702993))) (node (node (lf 6493974569610265067656) (lf 11658617006051033448476) (lf 3473695) (lf 6493974569610265067656)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 3482023) (lf 8117414157133615890572)) (node (lf 12416524455) (lf 729175) (lf 126456320278586) (lf 12416524455)) (node (lf 133603213615283) (lf 127558852821190) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 47832447000599) (lf 1745097) (lf 3359031) (lf 47832447000599)) (node (lf 2214846493) (lf 5436465169) (lf 3473791) (lf 2214846493)) (node (lf 12550774955) (lf 12765570287955624935450) (lf 1884262) (lf 12550774955)) (node (lf 12685090997) (lf 129758144315562) (lf 12685090997) (lf 12685090997))))) (node (node (node (node (lf 17314234374) (lf 31339772796951) (lf 1666395641519816754) (lf 17314234374)) (node (lf 47830836371463) (lf 56630687948871) (lf 3522871) (lf 47830836371463)) (node (lf 2214846481) (lf 1728595) (lf 86871082516496) (lf 2214846481)) (node (lf 15772115115) (lf 990912328639266970) (lf 15772115115) (lf 15772115115))) (node (node (lf 1663131) (lf 3825655833) (lf 206715166064696) (lf 1663131)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 3342661) (lf 7969822190145161576584)) (node (lf 160532187676712) (lf 5973385237) (lf 128653061865496) (lf 160532187676712)) (node (lf 1360113478899384334) (lf 14832803997) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 96217938927759) (lf 1414162721943142426) (lf 3514795) (lf 96217938927759)) (node (lf 14698373275) (lf 15772278987) (lf 3539297) (lf 14698373275)) (node (lf 127005875364007) (lf 12617996332616565440534) (lf 113261375242286) (lf 127005875364007)) (node (lf 97318323159184) (lf 194621209395299) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 5570224147) (lf 12685107357) (lf 3260709) (lf 5570224147)) (node (lf 10551960966121102983182) (lf 12322848423588720623630) (lf 3252619) (lf 10551960966121102983182)) (node (lf 15637815465) (lf 729161) (lf 126457662455886) (lf 15637815465)) (node (lf 3825639475) (lf 7047274569) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 4764917767) (lf 1396146674501730326) (lf 134156727894226) (lf 4764917767)) (node (lf 118208171548823) (lf 127007486189767) (lf 3522875) (lf 118208171548823)) (node (lf 2214830097) (lf 63228026183699) (lf 119856431841296) (lf 2214830097)) (node (lf 3288702989) (lf 1810525) (lf 3288702989) (lf 3288702989))) (node (node (lf 1171471) (lf 466985) (lf 1810621) (lf 1171471)) (node (lf 50031738724379) (lf 15638012041) (lf 3457359) (lf 50031738724379)) (node (lf 1368103) (lf 16443416787) (lf 100066027552796) (lf 1368103)) (node (lf 96768768688270) (lf 778319) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 13892837519) (lf 103366643826842) (lf 3424537) (lf 13892837519)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 3211625) (lf 85837127663781805736280084)) (node (lf 126456052433063) (lf 118761685926086) (lf 113261912113206) (lf 126456052433063)) (node (lf 63225878454323) (lf 16242262243) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 116560313385109) (lf 4094042145) (lf 3211559) (lf 116560313385109)) (node (lf 720663361889681550) (lf 936862535504150670) (lf 3187075) (lf 720663361889681550)) (node (lf 32438747504683) (lf 119311441666201) (lf 119861129461846) (lf 32438747504683)) (node (lf 3825639445) (lf 1925227) (lf 3825639445) (lf 3825639445)))) (node (node (node (lf 1171597) (lf 101167352135846) (lf 2007157) (lf 1171597)) (node (lf 117658348617879) (lf 126457663258823) (lf 3440961) (lf 117658348617879)) (node (lf 270353) (lf 133605361377491) (lf 85772107743256) (lf 270353)) (node (lf 15906218155) (lf 6241820701) (lf 15906218155) (lf 15906218155))) (node (node (lf 43433863553039) (lf 1531963) (lf 3187075) (lf 43433863553039)) (node (lf 10671595675) (lf 58829979639883) (lf 3490135) (lf 10671595675)) (node (lf 30239724199943) (lf 14564368533) (lf 1277980) (lf 30239724199943)) (node (lf 3288719405) (lf 6376087583) (lf 3288719405) (lf 3288719405))) (node (node (lf 44533509398541) (lf 4094124085) (lf 3359007) (lf 44533509398541)) (node (lf 8117288054694580748428) (lf 14832738507) (lf 3457387) (lf 8117288054694580748428)) (node (lf 3825606697) (lf 1777753) (lf 1490998) (lf 3825606697)) (node (lf 11289920815357093109778) (lf 1612345848116297766) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 17044108140551) (lf 175925618933792) (lf 3522863) (lf 17044108140551)) (node (lf 87971601760398) (lf 1712209) (lf 3383707) (lf 87971601760398)) (node (lf 1342130966160048171) (lf 51133398212635) (lf 128657491050586) (lf 1342130966160048171)) (node (lf 12685058227) (lf 1630361895557480490) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 1269903) (lf 1515577) (lf 16443662549) (lf 1269903)) (node (lf 6789122479188201341064) (lf 7047094345) (lf 3547567) (lf 6789122479188201341064)) (node (lf 88521223381137) (lf 133055538446547) (lf 113259898847256) (lf 88521223381137)) (node (lf 26941189316623) (lf 121510733455517) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 9961593105863934074886) (lf 32439015923739) (lf 3326211) (lf 9961593105863934074886)) (node (lf 120409073885339) (lf 129207314784459) (lf 3318163) (lf 120409073885339)) (node (lf 10847144912192706764806) (lf 12617996333166656897094) (lf 119857371365406) (lf 10847144912192706764806)) (node (lf 3288670225) (lf 1585318752055590944) (lf 3288670225) (lf 3288670225))) (node (node (lf 7674566190327676371080) (lf 103916399665309) (lf 3490079) (lf 7674566190327676371080)) (node (lf 1302559) (lf 1695823) (lf 3391859) (lf 1302559)) (node (lf 11342766217) (lf 5973401625) (lf 128655343566906) (lf 11342766217)) (node (lf 133603213631667) (lf 127558852821158) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 30238650327059) (lf 1745101) (lf 3408183) (lf 30238650327059)) (node (lf 2214846493) (lf 5436416017) (lf 3506559) (lf 2214846493)) (node (lf 129205167038635) (lf 12765570287405265141786) (lf 1917034) (lf 129205167038635)) (node (lf 12416622741) (lf 129207784521898) (lf 12416622741) (lf 12416622741))))) (node (node (node (node (lf 1543626759) (lf 31339772698647) (lf 1666395641519685682) (lf 1543626759)) (node (lf 47832447049751) (lf 47834057990151) (lf 3359035) (lf 47832447049751)) (node (lf 270367) (lf 63227757764691) (lf 100065222246416) (lf 270367)) (node (lf 3288703019) (lf 120960977617050) (lf 3288703019) (lf 3288703019))) (node (node (lf 1663147) (lf 3825639449) (lf 2007229) (lf 1663147)) (node (lf 1269787) (lf 15638077641) (lf 3162439) (lf 1269787)) (node (lf 1482921) (lf 7852499029) (lf 1245208) (lf 1482921)) (node (lf 1360112928808026126) (lf 14832738461) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 113810124972175) (lf 103916399583387) (lf 3547567) (lf 113810124972175)) (node (lf 981886983952629915) (lf 15772377291) (lf 3342691) (lf 981886983952629915)) (node (lf 100067236446375) (lf 119311441748119) (lf 119858445107246) (lf 100067236446375)) (node (lf 1466419) (lf 133606435250403) (lf 1466419) (lf 1466419))) (node (node (lf 3422773267) (lf 12684992669) (lf 3309861) (lf 3422773267)) (node (lf 10551960966121102950414) (lf 12322848423588720590862) (lf 3375481) (lf 10551960966121102950414)) (node (lf 15637881001) (lf 5973286937) (lf 128656685744206) (lf 15637881001)) (node (lf 4094074931) (lf 7047274537) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 92919001391241) (lf 1396146124410372118) (lf 134156727894194) (lf 92919001391241)) (node (lf 118209782161559) (lf 127008023060679) (lf 3277117) (lf 118209782161559)) (node (lf 270365) (lf 120410953392339) (lf 126453501706256) (lf 270365)) (node (lf 7315267629) (lf 6241869909) (lf 7315267629) (lf 7315267629))) (node (node (lf 17043571204103) (lf 466969) (lf 16443482301) (lf 17043571204103)) (node (lf 32437673615379) (lf 1663051) (lf 3490127) (lf 32437673615379)) (node (lf 30239724216359) (lf 14295916693) (lf 102265050841116) (lf 30239724216359)) (node (lf 96768768655502) (lf 778271) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 13892968591) (lf 103366643761306) (lf 3375389) (lf 13892968591)) (node (lf 85837127663781805736280076) (lf 5436448781) (lf 3342697) (lf 85837127663781805736280076)) (node (lf 1384489) (lf 118761685926038) (lf 117659958689846) (lf 1384489)) (node (lf 32439284424723) (lf 1892455) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 116560313417877) (lf 175925887434800) (lf 3309867) (lf 116560313417877)) (node (lf 720663361889681550) (lf 114363102478478) (lf 3219847) (lf 720663361889681550)) (node (lf 58827026571307) (lf 119311374647496) (lf 128657222615126) (lf 58827026571307)) (node (lf 7852236853) (lf 58830516477995) (lf 7852236853) (lf 7852236853)))) (node (node (node (lf 1269901) (lf 101167352135830) (lf 7852679253) (lf 1269901)) (node (lf 117659959230615) (lf 126458200129735) (lf 3473729) (lf 117659959230615)) (node (lf 88521357631641) (lf 119861130461395) (lf 86871619387416) (lf 88521357631641)) (node (lf 12685025453) (lf 6241755165) (lf 12685025453) (lf 12685025453))) (node (node (lf 25840603750407) (lf 33539064487979) (lf 3195139) (lf 25840603750407)) (node (lf 102815008792731) (lf 120410416455883) (lf 3391835) (lf 102815008792731)) (node (lf 56628540203047) (lf 16443482325) (lf 100066161770526) (lf 56628540203047)) (node (lf 3288719401) (lf 6376054815) (lf 3288719401) (lf 3288719401))) (node (node (lf 114910844559497) (lf 4094124077) (lf 3408159) (lf 114910844559497)) (node (lf 8117414157133615939724) (lf 15906480331) (lf 3539307) (lf 8117414157133615939724)) (node (lf 7046832169) (lf 5973401685) (lf 113262180548666) (lf 7046832169)) (node (lf 102816619602099) (lf 1612345298024710182) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 30238650343447) (lf 178126521466952) (lf 3162419) (lf 30238650343447)) (node (lf 87421510402190) (lf 5436465229) (lf 3408255) (lf 87421510402190)) (node (lf 102816082665643) (lf 12765570287955625001034) (lf 1785946) (lf 102816082665643)) (node (lf 12148170901) (lf 129758144512202) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 1400975) (lf 3825655861) (lf 16443662517) (lf 1400975)) (node (lf 7969714099905612644488) (lf 14027399367) (lf 3178821) (lf 7969714099905612644488)) (node (lf 88521290514576) (lf 1744981) (lf 117657945423896) (lf 88521290514576)) (node (lf 25841409253391) (lf 14832853197) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 10671497359) (lf 1414163272303001642) (lf 3350935) (lf 10671497359)) (node (lf 12550660251) (lf 14698520779) (lf 3375457) (lf 12550660251)) (node (lf 100617059377319) (lf 103366625961301253300994070) (lf 128653464518686) (lf 100617059377319)) (node (lf 97318524526737) (lf 1585318751787155488) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 7674638256168252850316) (lf 12685107381) (lf 3522847) (lf 7674638256168252850316)) (node (lf 18144022454287) (lf 44535523139655) (lf 3424627) (lf 18144022454287)) (node (lf 15637749927) (lf 5973401625) (lf 1523770) (lf 15637749927)) (node (lf 102266796671155) (lf 127558852591782) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 47830836371475) (lf 14228750536) (lf 3424567) (lf 47830836371475)) (node (lf 2214846489) (lf 114912858316945) (lf 3539327) (lf 2214846489)) (node (lf 12550791339) (lf 121510733439179) (lf 1982578) (lf 12550791339)) (node (lf 12685058197) (lf 15906726093) (lf 12685058197) (lf 12685058197))))) (node (node (node (node (lf 4764852231) (lf 1396146674501828646) (lf 1666395090623021106) (lf 4764852231)) (node (lf 47832446984199) (lf 12027736546106405347334) (lf 3391803) (lf 47832446984199)) (node (lf 2214830105) (lf 63228026216531) (lf 102264245534736) (lf 2214830105)) (node (lf 4094009387) (lf 120960977551514) (lf 4094009387) (lf 4094009387))) (node (node (lf 10537279629) (lf 466997) (lf 1941725) (lf 10537279629)) (node (lf 32437673631771) (lf 15638143177) (lf 3342663) (lf 32437673631771)) (node (lf 1482925) (lf 14564368595) (lf 133051108442136) (lf 1482925)) (node (lf 792729753094504590) (lf 778331) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 113811198713999) (lf 846779546229620890) (lf 3383707) (lf 113811198713999)) (node (lf 1286173) (lf 5436448843) (lf 3424615) (lf 1286173)) (node (lf 126455515512999) (lf 119311441649815) (lf 1425454) (lf 126455515512999)) (node (lf 32439284441139) (lf 15705358563) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 99516339658901) (lf 4094107697) (lf 3326245) (lf 99516339658901)) (node (lf 10551960965571011592206) (lf 12322848423038629232654) (lf 3424633) (lf 10551960965571011592206)) (node (lf 15637749897) (lf 729113) (lf 1687630) (lf 15637749897)) (node (lf 7852171315) (lf 1621353597059530792) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 110511187435657) (lf 101717107957911) (lf 134156727763122) (lf 110511187435657)) (node (lf 118209782210711) (lf 127008023109831) (lf 3350935) (lf 118209782210711)) (node (lf 2214797329) (lf 133605092925651) (lf 128652524994576) (lf 2214797329)) (node (lf 11879686315) (lf 6241869901) (lf 11879686315) (lf 11879686315))) (node (node (lf 25840603766799) (lf 101717107875993) (lf 3129438) (lf 25840603766799)) (node (lf 50029859659795) (lf 50033081294923) (lf 3359063) (lf 50029859659795)) (node (lf 56628003282983) (lf 14832836821) (lf 119857237147676) (lf 56628003282983)) (node (lf 96218677297294) (lf 6376087639) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 113811198828687) (lf 102816283967642) (lf 3391773) (lf 113811198828687)) (node (lf 121508719730837) (lf 7315628109) (lf 3391851) (lf 121508719730837)) (node (lf 3288670247) (lf 118761685827734) (lf 119858981978166) (lf 3288670247)) (node (lf 63225878470707) (lf 56631493189671) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 1237015) (lf 175925887434784) (lf 3457327) (lf 1237015)) (node (lf 87971601793174) (lf 114363102445710) (lf 3416479) (lf 87971601793174)) (node (lf 58827831877675) (lf 1794139) (lf 1753174) (lf 58827831877675)) (node (lf 7852171285) (lf 1630362445917470794) (lf 7852171285) (lf 7852171285)))) (node (node (node (lf 1400973) (lf 101167352037526) (lf 7852679221) (lf 1400973)) (node (lf 117659959279767) (lf 5436416071) (lf 3506497) (lf 117659959279767)) (node (lf 88521357631633) (lf 133055269994707) (lf 100065759117336) (lf 88521357631633)) (node (lf 1433647) (lf 12839352759550854397980) (lf 1433647) (lf 1433647))) (node (node (lf 43433863536647) (lf 33539064487963) (lf 3227907) (lf 43433863536647)) (node (lf 12550643867) (lf 129206509478091) (lf 3490139) (lf 12550643867)) (node (lf 56628003266567) (lf 14832803989) (lf 102265185058846) (lf 56628003266567)) (node (lf 3288719377) (lf 6375989279) (lf 3288719377) (lf 3288719377))) (node (node (lf 114910844690577) (lf 4094124061) (lf 3440927) (lf 114910844690577)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 3285391) (lf 8117414155484147122316)) (node (lf 11879653543) (lf 5973401673) (lf 119859250413626) (lf 11879653543)) (node (lf 133602945179827) (lf 127008828350631) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 47830836387863) (lf 1679561) (lf 3309875) (lf 47830836387863)) (node (lf 1318945) (lf 5436465225) (lf 3441023) (lf 1318945)) (node (lf 129204361732267) (lf 12765570287955625000986) (lf 128658296356966) (lf 129204361732267)) (node (lf 16443154611) (lf 129758144512170) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 1663119) (lf 3825655833) (lf 206715971502136) (lf 1663119)) (node (lf 7969822190145161576596) (lf 14564270279) (lf 3227973) (lf 7969822190145161576596)) (node (lf 88521290481808) (lf 5973385299) (lf 119856968712216) (lf 88521290481808)) (node (lf 1360113478899417126) (lf 121510733389981) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 11745239183) (lf 1414163272303001626) (lf 3449251) (lf 11745239183)) (node (lf 14698143899) (lf 129207314800843) (lf 3490145) (lf 14698143899)) (node (lf 127005338443943) (lf 12617996333166656897046) (lf 1294366) (lf 127005338443943)) (node (lf 97318524493969) (lf 1859683) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 1812127763) (lf 103916399599773) (lf 3178789) (lf 1812127763)) (node (lf 17044242358287) (lf 44535523106831) (lf 3539315) (lf 17044242358287)) (node (lf 12416589993) (lf 729173) (lf 117661569302606) (lf 12416589993)) (node (lf 133053122248883) (lf 127008761233574) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 47832446984211) (lf 1630279) (lf 3473719) (lf 47832446984211)) (node (lf 2214846489) (lf 114912858284177) (lf 83572547584016) (lf 2214846489)) (node (lf 129205167055019) (lf 121510733439131) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443220149) (lf 15906726061) (lf 16443220149) (lf 16443220149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9f22bfc3130695 0xa7417645818546 0x13cc229458385e2 0x14822c2c49108a7) (w 0x13cc248452186ce 0x16261b385248b0f 0xbb22c5c0b101c1 0xbf4176458d803a)) (q (w 0x126622284988b1f 0x116c1398443092d 0x164e052824a8b23 0x124c273c4e909cd) (w 0x16561e283d88927 0xef21b5c36b04f9 0x12f22cbc105075a 0x13c4217459988a6))) (q (q (w 0x13cc2724447888e 0x167627984bc8b37 0x13c22cfc5990b2d 0x168621784bd09e6) (w 0x13cc24245a3877a 0x128425d8464890b 0x169e13a85a58246 0x10842d4c44709c9)) (q (w 0xf5422084c88b57 0x167e2cf80e08993 0xfa22cdc59b08f1 0xc4c1c045ad82ba) (w 0x16c616885808b5f 0xbfc13e45b385de 0x8c07845b585fa 0xbc42c182948b6f)))) (q (q (q (w 0x16e6222845c852b 0x67a2ddc17f035d 0x76c12445bd826a 0x15d41c885328b7f) (w 0x170e27d842e8b83 0x1174217844509f9 0x11bc26c845888bb 0x171e12b85328b8b)) (q (w 0x15aa2e4c5b505d1 0x38a2e5c3a70752 0x173e08285cd8162 0x154a2d9c5b305e1) (w 0xe1a2e8c5790282 0x174e16082f10036 0x14ee1d383ad0a75 0x11d22eac1710341))) (q (q (w 0x48c0e8845f09d6 0x175e04780f488eb 0x164a2ecc221040d 0x7c40ee459384a2) (w 0x121624284908bb7 0xf6a2d8c3270b61 0x161407245dd8286 0x22c07945df84e2)) (q (w 0x224045854c8bc3 0x13c07845e381de 0x179e26084be8bcb 0x13642554497892e) (w 0x12b626084ac8957 0x10fc23e447188e2 0x11f62218488887f 0x12da243c4ef090d))))) (q (q (q (q (w 0xa3c174447d88fa 0x13de27b842e8913 0x17a61ce82b5070d 0x15821b5c36906d5) (w 0x15822f5c545009e 0x110423745ed8096 0x125624a81a30883 0x17be24884f308f1)) (q (w 0x110c24045f18416 0x12c627484b08903 0x12ba2f9c34108ae 0x17d627284af89e6) (w 0x13e22fbc43f08ad 0x11be217846f09b2 0x862239c44508e5 0xe7413e45f98286))) (q (q (w 0x12be25784bc8bf7 0xeea22dc44308b5 0x3c2221c443097e 0x13c0d544bf8096) (w 0x17fe24e82748bfb 0x10f6091843d08cd 0x119e13a81eb0b49 0x3c22d2c01b035d)) (q (w 0xd2417846018092 0x8412446038712 0x7412746058496 0x182602480f48c0f) (w 0x3d2305c17f07f1 0x1254138460d809e 0x12f427984a88c1f 0x13ce27784b48953)))) (q (q (q (w 0x1b2308c4ab08b1 0x33e0fe8337019e 0x7f6177801f05d1 0x94309c143035d) (w 0x9c42c384f08c2b 0x164407244f1885e 0x7d60fa806c8b0f 0x16460d185c501c9)) (q (w 0x39227dc4c109f5 0x9ec18045c588ba 0x6dc139461784f2 0x6dc24a82728c33) (w 0x137627484dc892b 0x186e045811501dd 0x142a26fc44509bd 0x17ac0228135092a))) (q (q (w 0xac1d583a70ac2 0x7c40fc824a892b 0x187627584308bd7 0x187e091800308be) (w 0x13bc26d416d82da 0x18860b881a489b7 0xa036c33300d9 0x108a199c4330862)) (q (w 0x15a2218c20b0b36 0xeac2a544338756 0xe9c1d585608b37 0x1116222848a8c47) (w 0xfea245c13507a9 0xbc2312c0210046 0x7c1fd4627857e 0xe642fd4629803a)))))) (q (q (q (q (q (w 0x822315c3810bf7 0x134a316c26f0bde 0x6540d544d389b2 0x55c0d544d98322) (w 0x18be0e7823e82af 0xfca267c4ef099d 0x111411e46318782 0x18d61d585548c67)) (q (w 0x17b231bc0c1049d 0x17b631182db074e 0x158a31cc3a70ae1 0x6dc288463b8756) (w 0xe1a31fc5470c7b 0xc4c1c44641817e 0x131e27484c68c87 0x9f2322c28f05e1))) (q (q (w 0x13c1764647865e 0x120c26f84068c93 0x70a26fc20d0782 0x16c41a74127824e) (w 0x192e0e282188b63 0xbc2326c181035d 0x5640a3464f809e 0x864329c2150ca3)) (q (w 0xc30e849c8cab 0x73430f449d84ea 0xf4078461d838e 0x19660ed82188caf) (w 0x159232dc1db049d 0xeac2a1465d8756 0x198601182f08cbf 0x198e1ce82bb070d)))) (q (q (q (w 0xd32332c2bf05d1 0x9ca333c351053e 0x14122f7c2090bde 0xee22a0c541005e) (w 0xe122ccc0e10b32 0x382169c38905a6 0x1042334c3b500ee 0x13bc22a466b83b6)) (q (w 0x16862d083b88cdb 0x10bc1ba84f309e9 0xabe157849c8cdf 0x19c6152829d07b9) (w 0x19ce1c280230701 0x101a33ac0c10495 0x12d233bc3f30476 0x29c07044b58cda))) (q (q (w 0x1dc1ad85f28cdb 0xa3c1a846698cd2 0x55e0ab81ae8cf3 0x19ee011801b05d9) (w 0xbba33ec3fd07e9 0x16a4211467f808a 0x1a0608c80f28b53 0x3aa341c1db0819)) (q (w 0x12ca075c03d0232 0x17dc10444818902 0x17ce2f980e08d0b 0x60c32d4687810a) (w 0x1a2e17b83bc8d13 0x13ee21784fb0965 0x10ba22ec45d0b15 0x128c13a44f589ea))))) (q (q (q (q (w 0x11e62ce84788947 0x3ba2cec04b05e1 0x1304259468d81ee 0x1a3e22284fc8967) (w 0x3c2348c42f0486 0x126c241469381ee 0x10bc10484fd0907 0x1a5608885a08937)) (q (w 0x38234bc4830419 0x12ec2704699810a 0x106613a84190942 0x9d2270c14107b5) (w 0x16b41ef449f893e 0x2c412145ad87b2 0x9d625082748d37 0xeea250c4f9085d))) (q (q (w 0xc601882e30952 0xe22254c4c1096d 0x1a3c21744b78186 0x124c13744f9847e) (w 0x1a3e147834a8927 0x162a2f6c5ed0a75 0x124326458b8766 0x173e1d685ce8c9b)) (q (w 0x19a224ac4950a75 0xeb42cf453b875a 0x10e621c80028b3f 0xa21dc43b0005) (w 0x10dc0014435886a 0x10de22f81228007 0x48a22fc4610245 0x1194091446188c6)))) (q (q (q (w 0x10be27e842e8247 0x112a227c4ef089d 0x1304228444b89d2 0x118e27584a488a3) (w 0x10d2232c4eb08d1 0x13b422f443589da 0xe271800288bf 0x1182234c4e3093d)) (q (w 0x12ec21c446189ae 0x9d625d82748873 0x1a6221dc48f0875 0x3fc29d448f876a) (w 0x127e12b826e81ff 0x12961f183e50b4d 0x11da25dc4470921 0x4ac10b44c18872))) (q (q (w 0x1034195841089af 0x138e05a824a8657 0x13a614282810939 0x382275c4bb04e5) (w 0x9ba276c5c308b6 0xa0415744ef8976 0xf9a27ec285055f 0xa1a265c45f0996)) (q (w 0x19ba253c43b094e 0xe9413e453b8566 0x44413743a38746 0x19a618c834a874b) (w 0x102a337c3c507e9 0x103234cc41b061e 0xe5a20ec1d7083a 0xe1a1cbc4690972))))))) (q (q (q (q (q (q (w 0xb241f744698172 0x125c1dc42cf859e 0xb141c343ef84de 0xf6a34ec0c30973) (w 0x77a150c3df0542 0x93c34fc24d03e6 0x1a8e05b824c8d43 0xa3433446a58306)) (q (w 0xab41c346a784f2 0x1aae0ed82128d53 0xe7e1cf839b04f9 0xf6a221c4430b85) (w 0x7c40f046ad828a 0xd0a357c219042e 0x1602184c30900fa 0x19f2197c32f05ae))) (q (q (w 0xb5c13e42bb8576 0x19f60ed824a8b03 0xf62358c0c10499 0x10417846b3851e) (w 0x122400f82ee8d6b 0x3c235cc28f0d6f 0x7fc12546bb8166 0xcec005828683ff)) (q (w 0x16341fd400b867e 0xb0c32242878586 0x1afe15385ac8d7b 0x4c61f2813107a5) (w 0xf721e9c08501c9 0xb0c17643e587c2 0x163a361c0410d83 0x9ec1b642b7856e)))) (q (q (q (w 0x16dc178427784ee 0x163e16182f086db 0xbba2dbc6bf07b1 0xb6413e46bf8082) (w 0x1b16113843c85b3 0xcfa363c2c10b05 0xc1c19d46c9860e 0x11f623e82408d97)) (q (w 0x3ca366c4450481 0x11407946cf8112 0x1b4e05583768da3 0x1b561c882630a55) (w 0x180e160860301e9 0x62c166832308cd 0x62e06680cb02a6 0x14d4166c03d0d75))) (q (q (w 0x43408285050a56 0xfea191c0f70226 0x60c1274467878a 0xd9c11683ee8d77) (w 0x6cc0da843687df 0x1b6605784388daf 0x1b6e129822504dd 0x1b760d981b50245)) (q (w 0x93436fc1f3049d 0x2ee05d824c8dc3 0xcc619883270815 0xcc2371c2630499) (w 0x1341784331878a 0x55c0a481ae8dcb 0x1b9e02782ee8293 0x1ba605483b301c5))))) (q (q (q (q (w 0x14a2145c28b04f9 0x17ec1c2410b8216 0xf8409584308dd7 0x14fa218c3d907be) (w 0xa7c37546ed875a 0x188a377c351069a 0x18b2378c6ed017e 0x93c12881c5043e)) (q (w 0x87c2f7462d849a 0x1bce0be824c8bdf 0xe241c383290b01 0x77214ec29d0b03) (w 0x1bd6208840b03ee 0x6ba37bc0210291 0x16c417746f98042 0x87c2f8826e8b63))) (q (q (w 0x2fc07845f184ae 0xa7c14946fb8dda 0x10421a8c351069a 0x7de189840b03ee) (w 0x10420c3c1870c3d 0x77618981f703ba 0x159a0fbc17d0d41 0x50c10b46fd8756)) (q (w 0x193c14e86488dff 0x2fc37686fd0582 0x19261d385750dda 0x3ca1b6c04b06d9) (w 0xdb437645ed8bda 0x193e2e58623051e 0xf641ef815d0289 0x155c2f8852e87b3)))) (q (q (q (w 0x22c05e851f0166 0x125407980f100de 0x1254088851e892b 0x4d411085ed0116) (w 0x19242a285cb0dda 0x17b224ac64f0c72 0x15162e586ed011e 0xe9c2a284950a9d)) (q (w 0x15161df83f2892b 0x7140e7824f0aa9 0x172e15383dc8aab 0x17b637880ef0dd9) (w 0x10cc2aa81b70bdd 0x742848643021e 0x154c28d803d003e 0x17b4037808f0116))) (q (q (w 0x1bb42af85430de2 0xeac1d484950c92 0x142614783de821f 0x43e376804b021d) (w 0xa76178829d05d9 0x43e08786fb0929 0xf6224ac28d04f9 0xc0c2034543851e)) (q (w 0x5640f082148aab 0x17b63578147024a 0x9022f7c3a70ae9 0x2fc2f745f184ae) (w 0x4bc30f46398dda 0xb5c180412f826e 0x101626d840485af 0x81a0cfc473033d)))))) (q (q (q (q (q (w 0x16c433c464f839e 0x180a2d8c28f0c8a 0x17be2f786ed0c72 0x17bc37686f101e9) (w 0xd4c146857e8c07 0x104c19a842104fa 0x88410481c5081e 0xe14047859b00de)) (q (w 0x3a42f7862305a6 0x139c08786ed0c06 0xfcc26a84d10906 0x23c0ee83bf078e) (w 0x197c0b88233055a 0xe24162865d0c92 0x1bb4301810f01d2 0x146a268c5ef0c46))) (q (q (w 0x1bac31144d58756 0x146c14683d88a37 0x134c1f983c10c76 0x73c110820908fe) (w 0x5c426884330796 0x166c03786490cbe 0xb1432e82ad011e 0x180c08780e90712)) (q (w 0x11fe2f786230dda 0x9423f862d0c69 0x1bc31180f70712 0x23c2cd810f01d2) (w 0x1bb4301808b09aa 0x4d426f447f8bde 0x13441ec863a89a3 0x60c268c65d0796)))) (q (q (q (w 0x7140ef81f3049a 0x3a403786490cbe 0x1bb4047859b021e 0x10cc30183490606) (w 0x17bc311847f0626 0x94215838683bf 0x3a40ef824f0496 0x188c30186ed021e)) (q (w 0xb1426841df8bde 0x1bc324865f070e 0xd24181810f01d2 0x10cc0ef8635039e) (w 0x166c311847f0626 0x17bc3768603011e 0x18ec1e0865c81d3 0xefc21383d907ea))) (q (q (w 0x82423d84db080e 0xc0c03786490442 0x77c31a81cf0692 0x23c2cd83130866) (w 0x3a41be86ed0c06 0x3a62f7862308fe 0x1bf2087c28d069d 0x3a637680e90096)) (q (w 0xa720efc3a1070d 0xca41c3437d8582 0xc5a1fac4b7062e 0xea42b7442b8652) (w 0x4ac32540e981d2 0xfdc16a83fa8753 0x10ce01c85c485ab 0x157429f80a70a65))))) (q (q (q (q (w 0x11fe319842e88f7 0x93425bc01b0355 0xdfc194831889a3 0x135602480f286ff) (w 0xf6a148c2a10521 0x7e412444df878a 0x57c0ac81a88a37 0x17be0ac82308b37)) (q (w 0xfda301c3290629 0x9320bbc17707fe 0x146a0bac17509b2 0x5640d343f783e2) (w 0xbe42b343ff82be 0x188e1b385128a37 0xb82316c3910a59 0x7407a42e18566))) (q (q (w 0x741264633811e 0x190a31ac0bd01e2 0x1b404d4639803e 0xfc0d5406d8146) (w 0xb14234463b82fa 0x2ee13180ba88d3 0x1652324c0e90d29 0xf62153c2a7053e)) (q (w 0x87c2754595832e 0x1324250464b8222 0xa941f444c98782 0xd641b3851c8cbb) (w 0x1bae00e81a88cbf 0x6b20f0c1e10425 0x5740d646eb8dd6 0x2f42eb46ed82c6)))) (q (q (q (w 0x41408985028de3 0x1b261d786c88df7 0xc222e6c3b30b99 0xed41e94309876a) (w 0x1bf61d685c287a7 0x14ea365c3af0d95 0x4441f7453b8762 0x1c0612b84f087df)) (q (w 0xe00184490075 0xd3a01dc38b0709 0x9414a44498526 0x1c1601084b68e07) (w 0xa861ed82a107d1 0x362383c08901dd 0xa441ef40d980ce 0x1c2616182948523))) (q (q (w 0x4a2385c2b307e5 0x1184246470d83aa 0x12361ae86c888c3 0x924127801b09b1) (w 0x58e0b182a08e1f 0xea388c1430425 0x73c104403b8606 0xfdc2cd81288e27)) (q (w 0x1c5e12e824a8e2b 0x190a0ffc1ff0d05 0x14ba321c021004a 0x147238cc0b1014e) (w 0x154228ec08500ea 0x14a238dc54902e2 0x14b238ec0ab0162 0x1dc2a6471f8152)))))))) (q (q (q (q (q (q (q (w 0xb8a03bc51d0a2e 0x10ba238c1a108e2 0xc4c377419f833e 0xa0c01c82e68a3b) (w 0x1bbe042820a8a9b 0x161a0e6c1cd0419 0x15da390c1b7005e 0xb9417182830566)) (q (w 0x16c0b081c08aef 0x884275416180ba 0x13ae0ed840e8383 0xde2391c28305c9) (w 0xe2c06a447d88fa 0x2c401780e28e4b 0x1ca611683a48e4f 0x1244395c0e9088d))) (q (q (w 0x76c21286048e5b 0xb141fd472f8d06 0x1a2e1b1868a8e63 0x58a399c1430dd5) (w 0x58e39985dd0286 0x4e22eec72d04e5 0x1bb415041398012 0x5f438746ed87b6)) (q (w 0x70607481c08e1f 0x181239ac02b05dd 0x10c078460583b6 0x1ce60c081aa8e6f) (w 0xbb239dc3910885 0x1b34217473d8582 0xeb408284ee8d9b 0x104419583148e7f)))) (q (q (q (w 0x104604083328657 0x10da369c3910da5 0x3a427a474188ca 0x1d16074842e8e87) (w 0x9ba3a3c0e909f1 0xb5c176472d8e5a 0x2b419942d78b06 0x10423a5c4370e93)) (q (w 0x5c423f441180f6 0x1d3601a843888ff 0xa7229cc0770a71 0x1d3e1fd86290042) (w 0x101a3a8c1710479 0xe2c2d047538782 0x13860b284e08eab 0x84a20ec3c50839))) (q (q (w 0x17320f9c1f303f2 0x13040e947578072 0x13060be86a283a7 0x74a351c4390db9) (w 0x6ec139406580ca 0x214342848e83a7 0x96623082588d0b 0x122a230c02f0bbd)) (q (w 0x6dc230448b8506 0x1d66017850088c3 0x166228dc51b0a21 0x8b428b45998152) (w 0x1e428a45178442 0x39219cc33900ee 0xd424e475b8072 0x1ba4185831f058e))))) (q (q (q (q (w 0xa642dc837706f2 0x110c21785a109e6 0xc2e054839109ea 0xcfa18fc3910b31) (w 0x168427684b306e2 0x166616283f886e3 0xe561ca83930945 0x48a0f0c14103c1)) (q (w 0x9d4113822b04aa 0xbec30c84f10dd3 0xe54362826e8ebb 0x111c2d082f70922) (w 0x86c10b43958b46 0x1b160d182730256 0x13be29a822109dd 0x110c27982c706f1))) (q (q (w 0x352163c38f09ea 0x1c3438b40298052 0x99401440d58252 0x1a603480d28053) (w 0xdc437e42658736 0x11bc0d24371820a 0xe6e0e784f886f3 0x11be08681130a01)) (q (w 0x1c3611083590845 0x96e12f825b0251 0x152a12fc11309e1 0x3ac31f47178442) (w 0x1d8608687008ebf 0x12720a3c15b028d 0xac417b8137060a 0x1c8c18484c90676)))) (q (q (q (w 0x12ac14183590a9a 0x4de27b84b10942 0x4a2158c1710d35 0x40c280418f831e) (w 0x5c42bd430581f6 0x42c28143098aba 0x3ec336410b860a 0x12760888524860b)) (q (w 0x12ae08281110a29 0xdc62b783710ae9 0x15362ae87570ae9 0x64e23381930cdd) (w 0x1462233c02f0a0d 0x16241dc451986ce 0x149408485328d37 0x146418286228213))) (q (q (w 0x1c8e2db834e8c47 0xbc28580b10a0d 0xe0a3abc0e501c2 0xa3c39143838172) (w 0x1d9616186b48ec7 0x197435382c10911 0xa3c35985b70b5a 0x78609281e08b5b)) (q (w 0x159a2dbc28f069d 0xa3c2d9465d8866 0x18b631685568d4f 0x14ba097c12f033d) (w 0x15d23b3c66d0b16 0xc2e2be85330616 0x12fa3b4c32d0141 0x23c07944bf8166)))))) (q (q (q (q (q (w 0x2fc28e476b807a 0x1dbe02580f48edb 0xb8219cc2010671 0xe9c36942e18762) (w 0xc161d683048763 0x7fa166c1170599 0xeac34541d583aa 0xeae1da868683ff)) (q (w 0x1c821d6c10108c1 0xebc2bb43b58202 0xc7e1d3831e875f 0x102a1d3c3b70865) (w 0xecc39343b7878a 0xc7e07d831e8767 0xa82205c2830ae1 0x5742d644338286))) (q (q (w 0x4ea0aec6b30a12 0x117c23a846b0002 0x6940c481e5029e 0x5c42ea82b10482) (w 0x115422c84870882 0xd642b740018162 0x101c1d483d488b3 0xd341a7830304fe)) (q (w 0x18e21eac3c10753 0x117e32181ab096e 0x11860ed86530cb1 0x11d607b808909a9) (w 0x14cc29f80b50e0d 0x1a0225bc10d020a 0xd042b744d58086 0x3d22b8c06f011a)))) (q (q (q (w 0x10b41c34577807a 0xf1c01286830656 0xcae344824b049e 0x16b6126826101a9) (w 0x1aaa31cc2630981 0x6c094813d07fe 0x16fc127825d04c2 0xcaa2dfc1db02fa)) (q (w 0x1d541c3432b83b6 0xbfc1754653804a 0xe241c383490bf6 0x18d232cc0410582) (w 0x33c050468184c6 0xb042f4838706d6 0x16b40bc80d4819f 0x74371812081ab))) (q (q (w 0x5e607a80ef007a 0x16b614485e904f9 0x9340b484d7033d 0x123627d848c89af) (w 0x111c12884910749 0x15d41fa8025049a 0x15bc195857d091a 0xdcc31843a5845a)) (q (w 0x1a54276857d099e 0x15ec0b481db09ea 0x98c352824d0496 0x92e2ba831f0a66) (w 0xee40f780c904b1 0x12f421080990e52 0x6cc273844b0922 0x3942c3845708a6))))) (q (q (q (q (w 0x92c32c85670072 0x23c29f83b50a22 0x8cc2a3806f074a 0x8b406a814d0af2) (w 0xe341f184a28133 0x1a542d4843b071e 0x15d4125807100e6 0xe2c34a4071845a)) (q (w 0x1cfa039c025070e 0x1c4039824d04a2 0x8b404c81790a7e 0x1c62bc85890a4a) (w 0xdc41fa82c10cb9 0x22422c832b0a7e 0x1ce2a3806f011a 0x144426b825104bd))) (q (q (w 0x8bc2a380eb0ebe 0x46c02c409981aa 0x740d8863d001a 0x98c12684d7002e) (w 0x16606a822f0616 0x15ec2b38039026d 0x15bc1fa82c50582 0x6cc1ca40c98afa)) (q (w 0x33c2b380390c1e 0x93405d82510a66 0x51c095814d0ca6 0x15e423080c9042e) (w 0x33e06a822f0a8e 0x132413186a50af5 0x284186827f03ea 0x19541a9834d069e)))) (q (q (q (w 0x85c0958147019e 0x26429f80590192 0x8bc03984610afa 0x15e42a380d500e2) (w 0x1624046845880b3 0xc2c230806f063e 0x30c29f85330aea 0x1642a380bd016e)) (q (w 0x3dc25b849c80b3 0xe8c014405980b2 0x1c602d8161001e 0xbf41d1806904f9) (w 0x9c020807105fe 0xd641a6856e80d3 0x18f43ae407186a6 0x17041c682cd0a22))) (q (q (w 0x12442d185a10596 0x14ca039c575088e 0x2243af81150ec2 0x8041ac85890bc6) (w 0x1bc19f856e8133 0x7c18180f50bae 0x1cc1c58387070a 0x15742a380990b42)) (q (w 0x4ba04cc5c30966 0x79403082550d46 0x15ec18482b10482 0x1574058842f088a) (w 0x170408d80688143 0xbcc2cb84430b12 0xd428880a10d86 0x11742e783b30ace))))))) (q (q (q (q (q (q (w 0x15742a385750a9a 0x170c22d8447097a 0x6941e782e680d3 0xc242b383f30072) (w 0xab416282c10af6 0x1d840cc86cc8193 0x33e29980e304ae 0x3241c383a108f6)) (q (w 0x133c04c853f00d2 0x13d422d84ad08e6 0x15742a385c3085e 0x1b72034c57900b2) (w 0x32c13a826f03d6 0xd7c1b182570ec2 0x2cc03985330b82 0xb1c223844d0922))) (q (q (w 0x1c2039c0a50aea 0xf242cb827d061e 0xadc1fd82f305fe 0x144405086c30e12) (w 0xecc03780350ace 0x14fc27680e30a9a 0x15742a3857500e6 0x8400d8023014a)) (q (w 0x170c22d8447097a 0x33c29f40738af2 0x116c03980bf0172 0x2942ae85470b86) (w 0x1c202cc05900d2 0x17041d885a10606 0xb3429f40698a66 0x44c08285330a22)))) (q (q (q (w 0x1baa02cc059021a 0x188c28a40738362 0x19da04cc06f011a 0xc4c29185270782) (w 0xe1415682c50606 0x14641d084ed070e 0x1bc04680990a2a 0x136c26785c308b6)) (q (w 0x604398409989ea 0x32611685aa8143 0x32e08681050a51 0x32a067c3a10709) (w 0x1b9c2b340eb816e 0x168c13f828305e6 0x1bc2b784590682 0x170c07a85d70966))) (q (q (w 0x4be02c85790092 0x33209bc4590b41 0x1d8439d844d00a6 0x13542888257088e) (w 0x95c1f785250112 0x157429985750b82 0x29405e80b3017e 0x13c2029c059025e)) (q (w 0x354128813d00e6 0x1492039c17d049a 0xe5c2b883250192 0x16842d182cb05be) (w 0x12f40ff85c30966 0x26422c40c9888e 0xb042b380c906ce 0x11ec2ba83a1070e))))) (q (q (q (q (w 0x38433680e50b16 0x170c22d853f00de 0x12a403440998aba 0x1a62ba855d0b86) (w 0x1b6c2d482550949 0x111c248822d0e52 0x13c437482728193 0x111c248805105f6)) (q (w 0x3360df812880a3 0x34c014805d00ce 0x14428880270236 0xe3417980c90a4a) (w 0xac2d085a30716 0x12941f683d08053 0x90c12a825302e6 0xdec030827f09f2))) (q (q (w 0xc0c236843b069e 0x116403882750946 0x1c61a9835f06c6 0xb1c00280690052) (w 0x15d422e80b10b9e 0x170c254845b032e 0x13dc263842f088a 0xcca014c0730aba)) (q (w 0x13e42ff800500c2 0x95c182839301c6 0x116c29f853308f6 0x16a034c55d0b86) (w 0x149408d800f801e 0xc9413e85ab045a 0x1a40638397063a 0xaf42b3851b03fe)))) (q (q (q (w 0xe1c00f82c10032 0x168c1c582f30596 0xdbc22384bd0b42 0xf04050857a80d3) (w 0x14741e4857d0752 0xa4034835308b2 0x136c26380730132 0x14fc2bc84f509ee)) (q (w 0xf52014c05300b2 0x136c263806f06a6 0x13dc27685a10af6 0x15f409b83fb09ea) (w 0x30c2df85c10792 0x14fc2bc8059016e 0x8401180a500a6 0x94406c40698052))) (q (q (w 0x6c40de84f10252 0x46c02d805d001a 0x32402885250a22 0x168c1c5838d05e6) (w 0x173c00280710b42 0x12a422284c700de 0x13dc27682c708b6 0x15740cb85c3085e)) (q (w 0x29429f8575018a 0x187a006c01b002a 0x89c1158061030a 0x1d8439f84f90d9a) (w 0x3405c853304ae 0x13b422d80e3000a 0x164034855d0b86 0x294029853f0af2)))))) (q (q (q (q (q (w 0x1421c400d8052 0x11d429f40158246 0x164006849d020a 0xa625d8618801b) (w 0xc6413c83270891 0x14e012858c80a3 0xd4202cc3070ea5 0x8ac0e9405180a2)) (q (w 0x1ac401283f480b7 0x8c00d829480bb 0x44c08884fe80d3 0x17431986b080e3) (w 0x1ce05f876e80bb 0x1b0204cc0c307e9 0x2f430340a18096 0x782062c6f103b6))) (q (q (w 0xb0404c40c789c2 0x32619c85388133 0x135206cc1350bb1 0x3642bc412f8116) (w 0x25407a40d98aa6 0x51e05f84b8826f 0x15fa06cc0d90a8d 0x5f40a4414d892a)) (q (w 0x5ce31480f082c3 0x14f20bcc1130a1d 0x3e429741bf820a 0x78607e851283a7) (w 0x1c404580b301dd 0x4d41bc41eb81ee 0x3e40f041ef81d2 0x170c2f3869a83c3)))) (q (q (q (w 0xb3428d41f581d2 0x36074800c8457 0x7aa120c227086d 0x41429f41eb859a) (w 0x92e08685328487 0x78428a81070a51 0x143409a850483c3 0x3a417c803084b3)) (q (w 0x97e05a861a8063 0x3a417382b30af5 0xc6081803084f3 0x9bc0d8825109a1) (w 0x15e409a85528507 0xa0e14182728563 0x392070c0e901c1 0x3a419d40e581d2))) (q (q (w 0xaf607483bc856f 0x38a17cc0e90771 0x3a407340e381d2 0xbee074837681cf) (w 0xeea17ec0e906e9 0x3a41a0430581d2 0xc6607483428617 0xdea18ec0e9067d)) (q (w 0x3a419e431f81d2 0xb8e07482e28657 0xb9a172c0e905c9 0x3a42ef42e781d2) (w 0xcee07485c48673 0x168219ec0e90b21 0x3a424d433f81d2 0xd0e07485aa8683))))) (q (q (q (q (w 0x170a1a8c0e909ed 0x3a4250436781d2 0xdce074869086e3 0xfba1bac0e909d9) (w 0x3a4005437781d2 0xde607485a28017 0x192a1bdc0e90991 0x3a4380439581d2)) (q (w 0xe9607484428747 0x11f21d4c0e908e1 0x3a423f43b181d2 0xed607484f08767) (w 0x13ba0cfc0e9033d 0x3a416343b981d2 0xeee07486cc858f 0x1d821d6c0e90759))) (q (q (w 0x3a41cd43bd81d2 0xf3e07487668737 0x16a21e8c0e90ead 0x3a401443d581d2) (w 0xf8e07485f28053 0x1d6a1f6c0e908b9 0x12cc18540e981d2 0x1dc064853487df)) (q (w 0xfd60d685468193 0x15b21d8c0ab0761 0x1c7a1d7c2b3075e 0x392217c0e10b16) (w 0x9c0694443805e 0xd841b284a2888f 0xacc0b883a886c3 0xea624b82bc86cb)))) (q (q (q (w 0xc12224c7330a8d 0x38a225c2f5071e 0x5440c3444d814e 0x68c0d0805f0012) (w 0x16e423980e501c6 0xea430c415183d2 0x2d408b80ee830f 0x9cc0a88270816b)) (q (w 0x11cc36240ef8932 0x94c13641518932 0x5ac21c8123043a 0x68c0d0812d0266) (w 0x1d12099c49908e6 0x117607381e98b72 0xdca230c0bd0d75 0x6c06a446d82e2))) (q (q (w 0x11d637f800c88e3 0x4a223ec1430019 0x11fe0be815702ea 0x1b2a180c0570601) (w 0xc1c18f448d8966 0x126e25a831e892f 0x352250c1cf0ab9 0x12c39e44b5817a)) (q (w 0xf3c2178556896f 0xc662598318879f 0x1d0a1d7c3af05c5 0x9740944405880a) (w 0x10be2c280e084bb 0xa2a25cc4d306e1 0x16d417682ef056a 0xad60bf82828517))))))))) (q (q (q (q (q (q (q (q (w 0x132a25dc61705d5 0x12b41b3415582aa 0xc1c159831e8993 0x132e2a7854b0aa2) (w 0x128a26bc44106e1 0xaf21aac35506ae 0xfbc1b3435b86b6 0x6e40dd824087df)) (q (w 0x11c20dcc27104de 0x5f423a81af0b36 0x6c12741bb88fa 0x6ec107817d07fe) (w 0x5f41fb43ff8252 0x6ec107870f07fe 0x136412e420f8426 0x93c107813d0036))) (q (q (w 0x14fc0808338827b 0xfc0d880490a22 0x8440d781a90056 0x6ec0378251027a) (w 0x93410885a4827b 0x5f40dd813d0492 0x6ee25c83f2827b 0x83e2ba80b10ab9)) (q (w 0x84e23081830d3d 0xdca12ec6970e89 0x94c0914339839e 0xfce15f874e86e7) (w 0x11a21fbc4af0579 0xaa432343ff8742 0x138a04dc09b013e 0xe4173409f84c6)))) (q (q (q (w 0xb9e017833c8553 0x157a221c1010885 0x15a42b2856300b2 0xec18e40598ac2) (w 0xee1a884b1067e 0xaa2230c3910749 0x111a234c0e90c22 0x3dc06586fb016e)) (q (w 0x191416183ca88e3 0x7a42e644af8a12 0x5642f581288973 0x138e03c830a89b7) (w 0x13b601286130019 0x13be010861300d1 0x13c638280570cf5 0xb4617882d105dd))) (q (q (w 0x93a27ac4b106a1 0xcaa27bc0530cf6 0x1094275830307ee 0xf1c322856f06b2) (w 0xcae302806f0e5e 0x24a117c22f0251 0xf1c322832b0d26 0xbc413f822f0e5e)) (q (w 0x6440c1801d004a 0x76c27b82f3048a 0x8be30281f30d56 0x32c137842f0a7d) (w 0x93c05280b7017a 0x944355821b045e 0x8be03781db0c0a 0x12f417985c10609))))) (q (q (q (q (w 0x114c070853e848b 0x2dc05280cb048a 0x76c27b80c3017a 0xd24335424580de) (w 0xa561788295078e 0x5041eb81d50251 0x7401282f1052a 0x91432d86890322)) (q (w 0x136a0eac605045e 0x10320c8c65b0322 0x1942117c1db084a 0x8bc1eb81290e1e) (w 0x644011801b05e2 0x86410a815903f2 0x159c0ed860503aa 0x8640c8867c82b3))) (q (q (w 0xbe20c8c1db042a 0xd6415e41d586b2 0x8be00d84ee83f3 0x11fa02ec0bd00b9) (w 0xbb2122c049017a 0xd0a14ac58305b2 0x102c2b542bd8826 0x1c9216cc3af05ca)) (q (w 0xcae18f82fd014a 0xd0a019c0330a21 0x78c03243af8446 0x78e106820b00cb) (w 0x38a1ebc2210aa5 0x47403643f788b6 0x47601c856680db 0x11e4182440b8a7e)))) (q (q (q (w 0xe1c2158388881b 0x10ae01581ee884b 0xed218ec65f0639 0xa640c5442f8c7e) (w 0x3360de80cc8317 0x13020dec1250c76 0x6f60de80cb04b6 0x7ee05181fb0139)) (q (w 0x155c054871d0a59 0x5c41dd425b8e32 0x144408080ee8533 0x62c17c41018c7a) (w 0x9c4137830508f3 0x114c2278491097a 0x732227c25708aa 0x43428941cd80fe))) (q (q (w 0x136e1ac837888ff 0x16f2275c04f0291 0x19ec3b744ef82e2 0x13e620086a089ef) (w 0x13ee14782c30dc9 0xa9e19882a704f9 0x14160db802f01dd 0x14fa04ec3270139)) (q (w 0x1772193c511005e 0x14143a245098c7e 0x276196809c8a0b 0x17820b0c04d02c1) (w 0x444237847f007a 0x49e09281268a27 0x5961ed81650541 0x59e155816707d1)))))) (q (q (q (q (q (w 0xa861ec83490de9 0x1bcc122817d0dbd 0xaae168827c848b 0xaaa168c04b0d4d) (w 0xaae347830f051e 0x1d2a1edc1430521 0xbdc25143e98db6 0xd8419f8379071a)) (q (w 0xd861b385e70896 0x14560da82290bb9 0x2bc1ba8063063d 0x1802031c3670952) (w 0x45608a85198166 0x138a291c2230415 0x7c42fc435d86ba 0x1186086846083e3))) (q (q (w 0x69a271c02505e1 0x65438a41a782d2 0x1cb411b8340832b 0x654124423786ea) (w 0x6560a181a90e22 0xb82293c63d0ba9 0xe3c2ff42e18992 0xb3423f44c9871a)) (q (w 0x19fa23fc0710956 0x14e62da827d0512 0x152e29280790aa5 0xdd419d80a708cd) (w 0x1802233c33b0eb2 0xfdc1b3454d817e 0x171c06583b487ef 0xe41fb45518aba)))) (q (q (q (w 0x13f627e82e287ef 0xe0e160839f0705 0xce40e7819d04b9 0xce019856684bb) (w 0x15f2189c3130af9 0x7642be41d783ae 0xe7e207857c83b3 0xf2a1e2c3c50af9)) (q (w 0x10242be43cb8802 0x103e20d857c8813 0x15f2187c30f0af9 0x100418b43118622) (w 0xc6e200831a862f 0xf220edc1db0af9 0x1a242be43c98802 0x157e20086688837))) (q (q (w 0x15f22b0c6990af9 0xcc42be45638cde 0x7760ee857c8663 0x1aba2b2c4010bd9) (w 0x10040fb45698802 0xdfe200837e83ef 0x15f22b5c6830af9 0x1bd42be456d8d56)) (q (w 0x15fe321857c8ae3 0x15f228ec51d0af9 0x64c2be441d883a 0x576200815c8327) (w 0x1421dbc3b70af9 0x117c2be40518802 0x176200805c88bf 0x15f2063c401018d))))) (q (q (q (q (w 0x100404c40c5818a 0x16162d7857c8133 0x15f22c3c6050af9 0x196c2be414d829a) (w 0x137e26f857c8b1b 0x15f2109c4010425 0x100402c415982b2 0x6460c8857c80b3)) (q (w 0x12ba2c8c76d0af9 0x100421244af8802 0xa9e153857c8803 0x15f2150c2a10af9) (w 0x171c2ae42ab8556 0x15f61e0870a884b 0x522122c0bd0489 0x18222cbc0490302))) (q (q (w 0x942fe459b8166 0x17722d0c04f0c8a 0xdec2ac45a38a2e 0x73c1a0437b8ab6) (w 0x16960e7846c8ab3 0x151a15ec2bd073d 0x13d436442b5856a 0xa5c19984c889eb)) (q (w 0x1f40418379067e 0xcdc04d45a989ea 0xac19d409b84f6 0xcde086852c84f7) (w 0x107e1108493083d 0x3e607c80a907ed 0x4e61048139040d 0x1ce214fc29f0b95)))) (q (q (q (w 0x49609281450092 0xa42005c3070015 0x9ba027c6ed009e 0xc1c20241458442) (w 0x1d1424c826c8523 0x101602086fa84db 0xb6c0ac80990635 0x124e2da86be8637)) (q (w 0x23403784ab04f5 0xbc19d427b8a7e 0x9ee13d82f08b57 0xf4424dc0b10935) (w 0x9ca2d7c50b0a0e 0x12440b68199044a 0x145403181bb006a 0x5641e0833b0e56))) (q (q (w 0xb0c28585af0a1e 0xb6c27f850d0582 0x18e18185ab055a 0x5b625786710555) (w 0x16ba0ddc1b705cd 0x4ac10881bb049e 0xb04012802302da 0x1bec156830300c6)) (q (w 0xd14046827b05de 0x162a031c06f0a7e 0x91c28381bb8936 0x89628583b504a2) (w 0xcaa173c4f30e85 0xc0c18f825b023e 0xb41f4411f85ce 0x9cc07280e10452))))))) (q (q (q (q (q (q (w 0x9543a284990b72 0x91c08f851f0aae 0xed2016c6fb04a2 0x89400c802d0df6) (w 0x6ac0d881af0422 0x151c16080250046 0xab404686fb00c6 0x1bc181853f04f6)) (q (w 0x32016c27b003e 0x16d418783cb02ba 0xb0c016804105de 0x12c418e402d84f6) (w 0xc0c037856f06a2 0xbac17f858080c7 0x32c05c84050df6 0x1984069411f8582))) (q (q (w 0x3dc20286fb004e 0x8c06941ab8196 0xcb40d542118032 0x47e08f8603062a) (w 0x17c20d5c01f09d9 0x15cc2ab852f02e2 0x115424384f3063e 0x16ba112c3cf04b6)) (q (w 0x35c08d8251075a 0x6ac2a382250422 0xab416180190046 0x24c08f830300de) (w 0xc5419686030a7e 0xf420d5c02d0636 0x1b94112c54703d2 0x96c1ba42298d6a)))) (q (q (q (w 0xc6c0d58228848f 0x14fc016811f00de 0x1b9423385468357 0x77a114c2c10b92) (w 0x1bc18882290172 0xb418d853f023e 0x174a08fc1ab0582 0x6ac08f83170652)) (q (w 0xc641b3402d805a 0x2e40138264823f 0x111a0d5c0f70196 0x47c2b7411b8236) (w 0xd24037827f0606 0x25c016c02d0453 0xc3c1a4849284cb 0xac419e427384ca))) (q (q (w 0x18f429f802b080a 0xf6213dc04d0a8e 0x9ea173c4fb078a 0xd24173827300de) (w 0xd242c7802d04ca 0x185c0fe427384ca 0xd24139855f04f7 0xd243b28265068a)) (q (w 0x39429f427384ca 0x42c18284c30b72 0x6c1c3838b0742 0xbcc313802b057e) (w 0xc3433285b50cca 0x9941a4806f04e6 0xc9c08180e484e7 0xd9c22d853f0a22))))) (q (q (q (q (w 0x1bc2e486e50a8e 0xb04132830d0692 0x40e27181ae81cb 0x6ee2a781bb0a91) (w 0x52a15fc4e30291 0x91a0a5c1f70a86 0x8c08d814b0196 0x7f430b804105e2)) (q (w 0x14fc016806f0122 0xca419682730796 0x9941a283490abe 0x134081414b81ca) (w 0xf4408d83ce8207 0x84400984ba83fb 0x18b2009c0d30236 0x74c07382fb04ba))) (q (q (w 0x3dc191801304b6 0x6c330401383fa 0x116c254801301a7 0x244081854706ce) (w 0xcb429f830300de 0xd141a4855f0652 0xb4132814b01ca 0x29401284f88027)) (q (w 0xcec01582f106ea 0xcb4194801308e2 0xd14016806f0abe 0x14fc13280e50692) (w 0xd412c81e28027 0x5842a38541005e 0xdd419d84830466 0x1024127402f8e8a)))) (q (q (q (w 0x9415286b301cf 0x40e35b82f10556 0x13400e80e70a85 0x124c01780d30206) (w 0xc3c29f834500de 0xb413283490026 0x1bc39a833a803b 0xf4415f8546805f)) (q (w 0xd9c19d845b0056 0x120c110820a81a7 0xab409581bb0e8a 0xc0c02686e502da) (w 0x89418785b501a6 0x1bc00e802f0b6a 0xc3c29f80e5068a 0xb413283490026))) (q (q (w 0xc3c2da86fa803b 0xbe00e82650026 0xae400c800f04f9 0xbc37d80410b92) (w 0x9941a48013061e 0xb400e80f70122 0x3c047856e801f 0x127417984db0027)) (q (w 0x47a00ec00f0112 0x1bc177802d84fe 0x7402580130606 0x145c1054013801e) (w 0x10fc2a982b100de 0x5242a3401d86a2 0x3c0258013003a 0x16841808600803b)))))) (q (q (q (q (q (w 0xbe3598543054a 0x8841c5840d0415 0x154c03584d901ae 0x180409381c30242) (w 0xbcc02585a102ae 0x18f42d140d3861e 0xc3c29c80d30a8e 0x5b4095802f0796)) (q (w 0x4c037801d0d72 0x94007804b068a 0xb0c01182b90032 0x9fc13d401980c6) (w 0x3c408c8303023e 0x12c18a856f00de 0x3c00c808b0046 0x8a42ce40198582))) (q (q (w 0xdb200cc00f0032 0x3dc00980950692 0xdb2009c00f0032 0xc0c037802d01ee) (w 0x3c009808b0ade 0xda42d9400f8032 0x19c0684013868e 0x7603c85228033)) (q (w 0x16da011c4fd05c9 0x922016c68f001e 0x138c309402f84a2 0xb4197848880c7) (w 0x108420b815480cf 0x45c3b540798846 0x83403286ee81a3 0x1962dc8483091e)))) (q (q (q (w 0x154c28881130381 0xe3c1c6841881a7 0x6cc0f2843c81cb 0xd841a0872d0a2a) (w 0x39e088821f072a 0x40e13e82a7021d 0xff416a80250ac5 0x40e1e285610206)) (q (w 0x43e19f83910ae9 0xcca08dc3d70e59 0xbc2ae4149806e 0x694017c169046a) (w 0x1840f286d70292 0x82c10381c1038a 0x159c2a982b107ae 0xdc42208351087e))) (q (q (w 0x714017414b8236 0x7bc0028332805f 0x82c0308579005e 0x79436b82b107ae) (w 0x46c1a8843f01b2 0xbe2a981970382 0x1bc2b780410b61 0x116c2a9833b07a6)) (q (w 0x79421b40d986ce 0x66c10582070822 0x6cc31e81b501b2 0xd4408d81c1087e) (w 0x36601783d70aa6 0x177401a819b00c9 0xd6042833b0e8a 0x1960f281ed0521))))) (q (q (q (q (w 0xd5c0578007094d 0x13d419d8375023e 0x9841264007860e 0xbdc20884c8815f) (w 0x38208fc379067e 0xcea0b6c2090bee 0x14fc2058105023e 0x69616d855306a6)) (q (w 0x170412881170c69 0xd4c10f86490e5a 0x154c2ba8547034a 0x144428d81868377) (w 0x149424e821f0376 0xb6c2a3855306a6 0x14cc125810e830f 0x15d40d2818704be))) (q (q (w 0x1cb20c3c54706a6 0x66422641a5884a 0xd9c2a883bb08b6 0x1094299855d0a7e) (w 0x5422641998196 0x116c0e5818502a6 0x1d1c1dd81a50aa2 0x157429f836706ea)) (q (w 0x5606584250a66 0xdd40d282030e8d 0xde20a9c4250aba 0xad20c2c3ef05be) (w 0x6ee395814b0922 0x175200ac47b0029 0xbe20e5c57b09ae 0x1cda084c5c10212)))) (q (q (q (w 0x197c08441d3822e 0x83c0e7816c8213 0x79c07241e38aba 0x139c25e842105f2) (w 0x1a1422b8453052e 0x21424783ab0b3e 0x11642a983d7020a 0xa6c07241ef8ade)) (q (w 0x108421182f903ce 0x115c22984e7097a 0x396070859f02da 0xac43a284830415) (w 0x9ba0b6c5530a8e 0x3a412884530922 0x38a0f3c06f0b0e 0x64424880a508a6))) (q (q (w 0x14720f3c1e704de 0x9441bb41fd8186 0x7f404586b10a4a 0x15fc18983850716) (w 0x33422f42038186 0x9fc23485470dc2 0xc41b585110696 0x80c29f82430122)) (q (w 0xb041c5858d0ace 0xb4c037857f055a 0x30c0fe8389070a 0x97c29f40318626) (w 0x7f6125849d020a 0xbe0b0802f0a8d 0x7f416d802d02b2 0x18e420585468407)))))))) (q (q (q (q (q (q (q (w 0x170428d8279016a 0xd9c29d82e1095a 0x15d414981030af6 0x80c2b3827f0062) (w 0x2d61a6834f0606 0x15ec26085c10a75 0x5140dd854704a2 0x154c1eb814b0932)) (q (w 0x159c2ba800d0e8a 0x80c0fe80b5051a 0xc41a7834d0606 0x151c0d881ac816b) (w 0x18e40c881868377 0xc40878533016e 0x159c05a835303fa 0x14fc06c8546816f))) (q (q (w 0x19e418782d1009a 0x564017810f8b62 0x7f405a80b705b6 0xb6c0ac8160805f) (w 0x2d41eb816c816b 0xb6c0ac802f00de 0x14fc0fe80d8816b 0xb6c0ac802f0116)) (q (w 0xe7c20983ae816f 0xb41a98341038a 0x151c05b8525043e 0x154c017800f00de) (w 0x2de05a82db02b2 0x914048804d0025 0x56405a802d016e 0x1cb2009c02f05b6)))) (q (q (q (w 0x7140fe80e10b26 0xf5c1b3834108b6 0x14fc2a9802f00de 0x22c29f4091848a) (w 0x7f407383a70a4a 0xbc03780310aea 0x159c04885470aa6 0x8b40f340318026)) (q (w 0x14fc205825101fa 0x23c2c385470a4a 0x159c018813d011a 0x3aa009c02f0026) (w 0x1742c3402f817a 0x5405c84008063 0x562b7853f00fa 0x151c01580410201))) (q (q (w 0xfbc13f86e505e2 0x1d1429f82c1002a 0x1cc22c80990ade 0xe0c23d8374802b) (w 0x10414585830356 0x14fc04984430a22 0x1d142dc80990582 0x17600a800f00de)) (q (w 0x3c429280f706b5 0x2fc025808905e6 0x12f400a805d096e 0xe2200ac56f0e56) (w 0xb0405f8073001e 0x151c052819880bb 0x56402e80b9045e 0x1132039c31305b6))))) (q (q (q (q (w 0x1414280408d83d2 0x23428285068123 0x6dc1d1408d8122 0x23428185370a52) (w 0x682046c5470196 0x2d613880918472 0x116c24c847301c6 0x77a05bc3670e8a)) (q (w 0x13404640fd8582 0x10416d81590056 0x10602e80fd06fa 0x18ac020801b0d8d) (w 0x106160804100e6 0xe24039c00f0ac9 0x32046c0410582 0x264061838700ce))) (q (q (w 0x23204cc0410582 0xb04200838700ce 0xd2a033c0990082 0x17ec14482ef0546) (w 0x1cc1c0408d86fe 0x1041608645011a 0x1ce033801b0132 0x3c2b280150a8d)) (q (w 0x10404c80730702 0x160c2fd40158582 0xb04033801b002a 0xdec1d18532802b) (w 0x6c41e4812b07e6 0x1c140658613035e 0xa7413f80210172 0x26400a804d0dca)))) (q (q (q (w 0x56160804100ba 0x13416086450dee 0x10602682c1053a 0x1b403b835907c5) (w 0x4409382310a7e 0x9fc2c185b50216 0x2e4052856f05da 0x55c00a80bf012e)) (q (w 0x10437280210e0a 0xfba008c2c1009a 0x18ac04e80c906b2 0x185c27880550ade) (w 0xbb413f85830022 0x1c1400a80bf012e 0xb0402680410dca 0x46160804d053a))) (q (q (w 0x1061be804b0809 0xe2c17482f30749 0x16b402082c1070e 0x1561608389061a) (w 0x154c01580850675 0x1041be804b0a7e 0x10602a80150ade 0xf2414a83990b09)) (q (w 0xb041f983f90e12 0x156020801b0042 0x1541e381dd00d1 0x17600a80410186) (w 0x1522033c0850aa5 0x29438d852b0be2 0x30c3a284450172 0x151c02a80150082)))))) (q (q (q (q (q (w 0x16942ae40698022 0x14c412b839a80db 0x174034806d0ab6 0x442a380b9014a) (w 0x15602080c300aa 0x117412e80fb0a59 0x151c05c80c3014a 0x15bc19180850022)) (q (w 0x6c16080550c8a 0xe7a02ec0150082 0x19cc19a809b0bb6 0x42c0f0828b0622) (w 0x191404b80c30172 0x3dc05f80150036 0x1a602a80410582 0xfcc1df85550c55))) (q (q (w 0x73c1a8853d09ba 0x1a402e85370b4a 0x29400885470646 0xb042c180bf0186) (w 0x136c00a80410036 0x1914176856f05e6 0xb04020801b00aa 0x7b40c481548023)) (q (w 0xf5439f85dd05ee 0x5608284db0686 0x14da020c3c50ae1 0x9a411e4055820a) (w 0x1d1421f84450e26 0x166202ec1cf06a2 0x1a60a384270302 0x1bfa036c4a10aa5)))) (q (q (q (w 0x12140a2407383e2 0x11440c540778c5e 0xcfc1d2873f076a 0xe92046c0a90dfa) (w 0x12b417a82e30592 0x1b74224409786ce 0x9e42ba40998362 0x47c1af85fe8137)) (q (w 0xfdc2a3409d8822 0x2e607787448153 0x8fc1dd816b0c39 0x19ca077c745088a) (w 0x57c0c740fb8bf6 0x144a07ec1ad035e 0x1562080c1eb01ee 0x90a09ec39b04d2))) (q (q (w 0xb3429841018202 0x4360df8179021a 0x12f41f6844b0139 0x30c06a41478e56) (w 0x35610d872c8187 0x2620afc1750a8d 0x61419d409984ea 0x39605880e482d7)) (q (w 0x12320bac2830a8d 0x82a0bcc6fd0b52 0x118c26441818256 0x12cc36582970016) (w 0x2e1b3833f06f2 0x10ea063c0c70865 0xb1c1aa807d0106 0x132a03ec00b000e))))) (q (q (q (q (w 0x3f437f4185891e 0x62e3a08138830f 0x63e1e1843b0989 0x1ce0a18073030d) (w 0xdd4071806f0056 0x4ea0c3c36708b6 0xf9c20a8253083e 0x133425186d708d6)) (q (w 0x2421d8333086a 0x9541b9413b836a 0xccc21c81b900b6 0x7443a684768333) (w 0x1861f681e500c2 0x1732031c04d00c5 0xac31040018002 0x6861ef82ef0256))) (q (q (w 0x61a0d5c28f00c5 0x2a605880a90162 0x151a0d7c06f0bf1 0x2a42b341b7830e) (w 0x6de1fb81b68153 0x15d20dcc1430ad1 0x47a054c55d0152 0x78c08fc14706c6)) (q (w 0x15742b3855307ae 0x15ba054c5750152 0x1bc01585b100fa 0xb6c1e684b907da) (w 0xb42b741478162 0x2a20dfc35306b2 0x4142ba855d028e 0x154c08f83ec8153)))) (q (q (q (w 0x15d42ae8567036e 0x1cc2a34147841e 0x77e1e2816283a3 0x14920f0c06f00e5) (w 0xedc0b3806f0ed2 0x103c26f859f01fe 0x15bc22c827f0662 0xbc414a814109c2)) (q (w 0x158c09482f30c8a 0xb0c14386290326 0xf8a07fc3c5083a 0x116413f804d03c2) (w 0x83c0d580630ade 0xa640308000809b 0x15ec026854708da 0xf342ae820f01fe))) (q (q (w 0x15d40a380a90402 0x394037810e8003 0x7bc2a9802d06a6 0x40a380a907ae) (w 0x62ba855d0162 0x9c04981f30031 0x184c03980cd0042 0x200cc143035a)) (q (w 0x11c00c4001820a 0x36c1ff847a8033 0x171a023c001004f 0x1244138804d87fe) (w 0x15a403780e108a6 0x11c1fb85470286 0x1122023c0010aba 0x11c0d8802707ee))))))) (q (q (q (q (q (q (w 0x13403b40478002 0x11c0008553004e 0x902013c5670aba 0x6d40d980150e92) (w 0x5ac1fb80b70106 0x532023c3590072 0x11c2b7404d8ac2 0xf3415d82a7009a)) (q (w 0x77c2a38001078a 0x5aa026c55d004e 0xf140ee856f06b2 0x7742b780670002) (w 0x9c1e28001009a 0x9e00080110ace 0x2026c221046d 0x9c06d80cb07fe))) (q (q (w 0x15ec09d8620804f 0x7fc05b8097015a 0xf3401c81b7074e 0x1cac25e874508e6) (w 0x31c2a3855d0ace 0x4e2030c0270796 0x10dc232874907ee 0x9541298081029e)) (q (w 0x7040a282370c9e 0x159c2a983d700da 0xd4421f872b0922 0x414030855d079a) (w 0x532030c0010022 0xe742fd8399053e 0x6ba031c3130ce6 0x2941c2803b0812)))) (q (q (q (w 0xd6419f81870716 0x50c0b180630ade 0x11341c5844e80c7 0xe4299847b0ce6) (w 0x19ca033c56701b6 0x19c036c3130742 0x11c2b340678626 0x18c2a380670ade)) (q (w 0x15740308001079a 0x5541ea4047820a 0x136042804c80c7 0x1474052806d02a5) (w 0x154c110823700de 0x15bc026855280cf 0x184000855d00ce 0x40088105008e))) (q (q (w 0x2d43a486d68003 0x95c1d8404781c6 0x69c2a3404d8722 0x19e006855280c3) (w 0xce4015819b00c1 0x240a7874b01c6 0x8dc12982550256 0x8840a285d90362)) (q (w 0x342a981cf0382 0xd9c22d872b0922 0x15740008351087e 0x186000800c8013) (w 0x1b60b7818d07e1 0x1ce18980cf0a65 0x11c2a3847507ad 0xc941a1821b044e))))) (q (q (q (q (w 0xc0c15b8297072e 0x1bc06f8083070a 0x75401d838b0596 0x1cc2b7835909b6) (w 0x12f424880a706de 0xd9c259845b0e56 0x2942ae874508e6 0x3f2023c009041e)) (q (w 0x862039c47508fa 0x151c23e807303ae 0xac1ba806f023a 0x241b3845b01c6) (w 0x47c2a94073808e 0x1cc1ba85670aea 0xa039c0470aba 0x154c06c807b0332))) (q (q (w 0x1cc2ae800505b6 0x38c395849106ea 0x11c030836708b6 0x15bc24785528007) (w 0xc4c33380fa800b 0x1bc0048003000a 0x1841ba836708b6 0x1aa2001c105008e)) (q (w 0x9fc14682a90bf6 0xd3c1868494800b 0xf941ea4009869a 0xdac00440478256) (w 0x18613b82a68013 0x15c2039c0dd0121 0x84275400f801e 0x4bc28d40218bca)))) (q (q (q (w 0x5ca03bc1f5074a 0xb1420040918c4a 0xb42904093817e 0x63a016c65f06a6) (w 0x5fc2a340a7810e 0x2b60d485468153 0x151a058c17d0a8d 0x1242a340b58286)) (q (w 0x10e02185468093 0x151a01fc03f0a8d 0x19342a340b7827e 0x3360ab8546818f) (w 0x151a067c1970d59 0x1bdc2a340db8c16 0x3860fb854681bb 0x151a072c1970a85))) (q (q (w 0x16ec2a340fb89a2 0x3fe375854681fb 0x151a087c6f30a8d 0x184c2a3411f8c1a) (w 0x4ee0b185468273 0x151a09fc6090a8d 0x17942a3414382ee 0x4be0978546828f)) (q (w 0x151a0a6c4d50a8d 0x65c2174153837a 0x58e0cb850882af 0x151a0b5c1970541) (w 0xf6c2a3416f89d6 0x5860b0854682e7 0x151a0bbc5190a8d 0x18e42a3417d832a)))))) (q (q (q (q (q (w 0x61e23e854682ff 0x151a027c04f0a8d 0x165c2a34115822a 0x63e1228546831b) (w 0x151a0c9c59b0a8d 0x74c2a341958df2 0x5b60cb816c8333 0x151a034c0690a8d)) (q (w 0x6e42a3407780ee 0x69e30a8546832f 0x151a010c0210a8d 0x642a341a98a9a) (w 0x6ae080856e8033 0x122a0d6c04b0e11 0x9fc02340a7814e 0x6be001853e808f))) (q (q (w 0x4ac09a804b07e9 0x15e424181b10bb2 0x15740e787450382 0x125c2ba41b7835e) (w 0xce40b483fb055a 0x12a4037868d014a 0x8841e483670682 0x15740dcc1cf0356)) (q (w 0x6de0d78011036e 0x193c2ee812b0375 0x8840ddc7450906 0x6320e9c04b037b) (w 0x24a0ebc2010296 0x75a049c1d70202 0x6bc2ae80930372 0x8040c64093836e)))) (q (q (q (w 0x1bc079418d835e 0x6940b68045022e 0x45e110820102c6 0x6b20b1c18d035e) (w 0x58e0d781630202 0x6b6100818d0296 0x159c0b681cd014d 0x120c26385790562)) (q (w 0x8042ae874506a2 0x6340d681ab0442 0x24e1f5809302c6 0x29411d842b01d9) (w 0x82c037808701de 0x1d1424181350bb2 0x21e110826d036a 0x44c28380b30331))) (q (q (w 0x1bc34640a7866e 0x2e1ac800a81db 0x9c2ae81d30a7d 0x9c29f40ef8126) (w 0x4542c441138126 0x456166851b06f2 0x58e28d85c10749 0x10c09785170375)) (q (w 0x44c034811502c6 0x1a607782010aba 0x3be077851b09b5 0x14fc07780430379) (w 0x15bc04980270aba 0x53c0c5406980d2 0x1774327825504a6 0x73c3a284830e5a))))) (q (q (q (q (w 0x176409580c681df 0x29c0e787450906 0x34a034c0690226 0xb340d240d38c7a) (w 0x14fc10080d30227 0x1a41108093004e 0x9ac0ce8132822b 0x1a3405287470672)) (q (w 0x120c037807f0c9e 0x73c0d587450682 0x9c034853f0aba 0x1a611081150126) (w 0x145c1a485890861 0x40c037808b0082 0x1a429f83c50402 0x252020c093004e))) (q (q (w 0x2440e1813f0232 0x2dc09481250c4a 0x1041e28143009e 0x80404980270a7e) (w 0xbcc050402780d2 0xf140b581028083 0xc2c13f8594809f 0x94c031409180de)) (q (w 0x70439684590366 0xa6c1ea40638442 0x15bc031845909b6 0x9c02783cd0442) (w 0x1574100809300d2 0x137c0ad80ce809f 0x17ba031c3c502ce 0x82a04ac0a303f6)))) (q (q (q (w 0x25403780910902 0x24204ac2010256 0xf84051870d0bea 0x11fc04a84df02ca) (w 0x3dc1e2811106b2 0x88410080630356 0x13c0808061004e 0x1442013c0690126)) (q (w 0x152027c1a5059a 0x22c28b4055814e 0x47c03787130e06 0x5bc0b48339014a) (w 0x1d1424182010096 0x1dc0ea856e80c3 0x7fc03685a680c7 0x7042b38131082e))) (q (q (w 0x1cac25e8063059e 0xc843a184cf098e 0x15e41e08403080e 0x15ec0e7835109ba) (w 0x15740d7802700c2 0x18e07b81a880c3 0x3c403780a50279 0xb62034c0f701e6)) (q (w 0x1a401580430a36 0x13741b384ad00b2 0x18c0e7810106a2 0x18407b80550042) (w 0x860138201035e 0x193a021c0270af5 0xecc09a84ef04ce 0x15740218579039e)))))))))) (q (w 0x843a2848308e6 0xf3411080ee8043 0x14fa021c0210aba 0x1a2000c0210002) (w 0x10c02a80010092 0x43 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,102265185525815),(1,1523743),(2,6774896802114429387439021291331615),(3,284757040001736913736574427158),(4,8523382168583398432918),(5,4243210554148806836256),(6,1884343),(7,8338860668706379456626),(8,1794255),(9,14429937778),(10,3763532155638015000607),(12,4685766519349013404740321694326830),(14,1396163716931960857),(16,102262299353134),(17,826971452515142071626267508750),(19,15772106807),(20,30789479956497),(22,113809654857817),(23,12550627361),(24,986391685038006431),(25,113259361722383),(26,282276625233717865230715060255),(29,8080367507011749019670),(31,9731956782),(32,129206509101137),(35,1040379897199394855),(36,10671480878),(38,409868251980709917),(39,837756945623678992),(40,8486484176836486152307),(41,13960339627),(45,175924612169745),(46,4243016879570600337430),(50,517963990765641781),(51,1884214),(56,10201727009),(57,747734222024050808454564274203),(59,7933027780635694317600),(60,930965669923452034703048450092),(62,284757040001736913736574427162),(67,396188871173072494818471895087),(70,3394610770116144783389),(75,43435876941838),(76,69822217969419967508414513),(77,12323479003402854776846),(78,225328966239105987573581078551),(79,102816283877533),(84,129205167022126),(86,96768433111086),(87,102815948423322),(88,12550758446),(90,127005875298350),(91,127004935774254),(92,216198622784774158),(93,120409073991837),(97,120409074098344),(98,968376736504078450),(99,129203757637678),(100,963870386419859479),(101,10604478497),(102,93469830922286),(104,968374535870193809),(105,12214992943),(106,12415631392),(108,932345181578199071),(109,1062978718233223214),(110,1035927980256378926),(112,842273196212117550),(113,1288047087694594062),(114,8523413693780991590447),(115,3357663236025424748566),(116,10551893420373096783894),(117,102814941667361),(118,87421509443607),(124,409870999954382877),(125,846779546095403054),(126,1058448727910498350),(127,11812519982),(128,1761313),(129,1058472920454709362),(132,1585386929964417176),(133,86871888756769),(134,15704342561),(135,103366643630126),(137,837756951596564512),(139,69520872417644638856667168),(141,12214304800),(142,113252852031503),(143,932332544376094766),(145,222104838832168),(147,12148154512),(155,7896026206101379940494),(156,1040432130646196270),(157,127008761110574),(162,175925887426592),(163,932333094467485742),(164,1751943688910684175),(165,1035941176207073312),(166,716156463458951214),(168,130872972157180921396854798),(169,842260001468039201),(170,3874275662226906292268),(171,79168864116768),(172,102816619053134),(174,1040455773166624883),(175,842268248410013742),(176,1035941726299537454),(182,1035927973611823126),(185,8523413693231168675886),(186,11806758473766678151200),(187,87971601817646),(188,4243161012903637942303),(190,8523238035801391841326),(191,12550643758),(192,1396207697464320022),(194,470998320466051795553780915749505871372314),(195,12282290222),(199,12550660142),(200,842273745968218226),(201,87421711728686),(202,91269868142638),(203,8523233532199884972078),(207,26391433527334),(208,6125859696912937899834266526113839),(210,102265050824736),(211,1040443126634889262),(213,704545),(215,1523870),(223,15503843417),(224,3691380768),(229,1053874751619325966),(232,1040432129304018990),(234,193520221216800),(236,102816485367922),(237,102816619585650),(238,8338914727845095194738),(244,287),(252,193519885615136),(255,193519348686880),(265,8670811987840037240947),(277,113260369256529),(289,1294369),(293,1277985),(310,4026990640),(343,225331384385924658206408327174),(344,126456051392551),(347,1540279456911474758),(350,945853785933807672),(358,10671595665),(363,995409330659524750),(382,1558296054712647754),(388,128655343083563),(389,1540279456911376406),(399,1558295504352788506),(401,12214255649),(413,17594266599438),(415,6174736416),(416,30790016974870),(417,7785349176),(424,420),(430,1540278906014588953),(434,264946674421302480245042307086),(435,428),(440,424),(442,17594266632214),(444,5906235424),(467,355810211233259542),(468,176477522493472),(473,481918149437308975),(474,4026925088),(476,819741997626818590),(478,3959816221),(484,15436898419),(485,15705333875),(490,6980042808),(491,1491001),(506,96768164479022),(507,355810211233259546),(517,113260301246479),(520,213858702843927),(525,1058448729051447410),(539,213308745809960),(540,27179237382),(543,3449143),(546,3547451),(552,3514653),(556,1753177),(557,3514655),(560,6107562013),(567,10470162465),(569,3547439),(572,58491792246669185672391099458015961114),(577,3547447),(580,1040449725382910154),(583,10551929453568162258970),(588,3547457),(590,1245217),(591,1441184320109936669),(594,3874280172425214066732),(596,3514715),(597,10604445729),(598,3514703),(601,3514711),(602,102816619495583),(607,113810192195741),(615,3416427),(617,3481963),(621,5839126560),(622,3449203),(628,3210111814629971255314),(631,91277847448039477437923375),(635,114363102126230),(651,12215058489),(653,13825605713),(659,11142481997694742421518),(674,1630427866859126826),(677,100065759387671),(682,1666447868322136114),(693,1099002566443196530),(694,842274297670320242),(699,87421510402193),(702,109412029908202684592807978),(708,1245273),(712,986406526565662834),(722,4243233054552609906714),(723,3099395317540793450536),(732,3547423),(736,14631010397),(739,10469482555),(744,92919940562998),(747,968374535870169230),(750,3758489632),(755,3514721),(757,102816753819802),(779,14295900304),(782,2176963526717732093958),(786,15772434587),(794,103366643679391),(795,986391134678106271),(798,9664077871),(800,120960977551519),(811,87971601793169),(815,14362542169),(817,129207314784410),(826,986391685037965471),(828,1040449725517127830),(832,102815075917981),(846,129207382007995),(850,129205234262173),(862,1058472920455176334),(868,12618090910408166268950),(869,12618090910408166268998),(871,824246703410585742),(872,932333094467453073),(874,6973711533054328791094),(875,213308745850927),(876,1824007878944710662),(878,222104838873135),(880,102816485294234),(887,11437373169657520111647),(893,10604380193),(899,824246703410593945),(902,206715166056503),(907,113261912113209),(913,1040455773166551190),(916,21475328025),(917,413),(918,4026990624),(929,416),(930,432),(936,11585037196439035723823),(945,1040455773166624918),(951,113810125045910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x14cc0e082cd0c79 0x84100811b04ae 0x14fa000c55d0002 0x294135807301da) (w 0xc242d283b300ba 0x11cc2ae81cf0af6 0x401380210e8a 0x374007811e8003)) (q (w 0x9c1e382010096 0x7fc02d85a6801f 0x159c1c7838d0a22 0x3c03b82cd0aea) (w 0x12f41e3800103ba 0x8041eb81a50a7e 0x51412981c10312 0xc013872b0922))) (q (q (w 0xc94252400f8aba 0x7e438683430596 0x3c2b7845903aa 0x7040a2818904a6) (w 0x1574100857907ae 0x1cac27284bd0922 0x14fc08b814a801f 0x3e0018201001e)) (q (w 0xc12581770a7d 0x13ba010c00f01ee 0x14fc2bc808704d6 0x3dc0d5810d0042) (w 0x15743a28473001e 0x602007c0270006 0x6c40c980ff00de 0x1d140e081a50906)))) (q (q (q (w 0xc29f820107ae 0x84014804e8043 0xc10083d70a7e 0xa603f81488043) (w 0x5541818281056d 0x1d440e281c7057a 0xf540d5826b0366 0xd02021c745088a)) (q (w 0x95430e84370052 0x9b401b812d04a6 0x159c02181cb033e 0xd9c18484b3097e) (w 0xf5c29f845902ee 0x4040d5810d0496 0x1574013802101ee 0x80400783cd0006))) (q (q (w 0x11c1ae40018002 0x1d142418223003a 0x19a007c3670966 0x42a9401d8002) (w 0x9441d482708043 0x49c30b806b01ae 0xbcc02b812105ae 0x14c0a381b10cbe)) (q (w 0xfd40478089002e 0x74409c8195034e 0x6bc0258021016a 0x341914017803a) (w 0x32a013c0170002 0x40407b86fb0032 0x51a00cc0010646 0x2d400c8049032a))))) (q (q (q (q (w 0x5c07b8323004e 0x11429340178002 0x11e423040198056 0xef424f83910156) (w 0xd9c2f3845104ae 0x13da013c72b0922 0xab42a2402980de 0x5c414784890342)) (q (w 0x6fc0208378806f 0xc2a020c1af003a 0xbbc2b7827f0052 0xbcc2bd8019006e) (w 0xde42598473099e 0x15741b387450e86 0x6fc0d78041002e 0x2243684017803a))) (q (q (w 0x12fc07b846f093a 0x6bc00b832301ee 0x37c00340178002 0x23c0cb400780fa) (w 0x5cc0064019801a 0x31a014c0170796 0x8400c8029030e 0x2240a64019835e)) (q (w 0xf431e81508053 0x14ca01bc08f0056 0x2fc0598575004e 0x157401080370bae) (w 0x6600c8745035e 0xed41c982270131 0xb342e38533034a 0x75428d82f5001a)))) (q (q (q (w 0x7fc00c856f09b6 0x1574010872b097a 0x6600b8567035e 0x23c006804903a1) (w 0x9e04785908043 0xa4292822d0225 0x842b784db0a36 0x6bc0008553002e)) (q (w 0x18f401983648043 0x13429980d10a36 0x15d42bd83090566 0x154c04780270206) (w 0x5c2b3855d0002 0x3d405f85c0804f 0xcfc28d803d059a 0x11642b7801709b6))) (q (q (w 0x64010801d004e 0x8ac0d24029835e 0x224292822d09b6 0x74013856f0052) (w 0x6bc00085530032 0x15da00bc0170042 0x41c2924019817e 0xb3401e85330d9e)) (q (w 0x6c367401d81ee 0x14fc00e80710e0e 0x5c19180f70006 0x22400c40018002) (w 0x5e11980008007 0x5d200cc0b10001 0x6405d80cb07ae 0x76000872b0922)))))) (q (q (q (q (q (w 0x2010c1d90001 0x60c000402782f6 0xce05480008053 0x2020c0c10001) (w 0x9340004043817a 0x11e1318000808b 0x2025c24f0001 0x106c000404d83b6)) (q (w 0x14e34e8000809f 0x202ac0db0001 0x38400040578daa 0x16e31a800080b3) (w 0x202ec0fb0001 0x57c000406181fa 0x19e2f5800080c7 0x2034c10f0001))) (q (q (w 0x15b4000406b8ad6 0x1c6075800080db 0x2039c1750001 0x84c0004077896a) (w 0x1fe0ac800080fb 0x2043c1910001 0x19d4000408f813e 0x24e0a980008123)) (q (w 0x204ac1610001 0x5f40004099818a 0x2863708000813f 0x2051c6810001) (w 0xc400040a78c6e 0xbe01780008063 0x2054c17f0001 0x5c01a40ab831e)))) (q (q (q (w 0xd63528000802f 0x2057c0af0001 0x30c00040138026 0x18c06681288003) (w 0x3400e40638142 0x14ac02b808c803b 0x11c0a283b90a9e 0x15e3a2849904a2)) (q (w 0x236121801d00d2 0x7e214801f00a9 0x154c009848f0add 0x15f42b340558a7e) (w 0xcc2bd85790aea 0x741b884d302d2 0x1bc02840a1812a 0x16e40c283750ade))) (q (q (w 0x1461b384a90e8a 0x6c402881c10a69 0x284052805700ba 0x23404a83c90c4a) (w 0x16e402a401d803a 0x234052801d0e8a 0x7404986fa803b 0xd640bc401d801a)) (q (w 0x1a4128814480a3 0x10c2a9872b0922 0xbc0784055803a 0x7402a80f70092) (w 0x42c1da401d801a 0x18c056803f0362 0x12600c804a807f 0xfa02ac019015d))))) (q (q (q (q (w 0x2dc02282510152 0x12401080550252 0x8600c801d00b2 0x1d1424c83d700e5) (w 0x8601080710032 0x184019801f0089 0x8405a813b0796 0xf2c030801b003a)) (q (w 0x74010813b016a 0x13400c809e8037 0x2ac00e80210036 0xac41eb86ee8033) (w 0x874103401b8a7e 0x1044105401d8392 0x1c5c00e81c10dae 0x7e01c8351087e))) (q (q (w 0x6429f80d90295 0xd4421f801a8043 0x6401081ab0646 0x8606c80188037) (w 0x702019c019023a 0x1b7200fc01f0336 0x120c0d18439003a 0x11cc19d808100f6)) (q (w 0x26a00ec0190e8a 0x1600c827f000a 0xd3c1f0835307a9 0x8142b3800507ba) (w 0xd9c256801d0256 0x16e407180a500de 0x2142b7815d0e8a 0x6c01983cb0676)))) (q (q (q (w 0xfe200ec5530a7e 0x22014c2c50052 0x7fc04e85750cc6 0x15bc0528525012e) (w 0x1bc03a808507ee 0x1cac19d8567097a 0x14fc00d801d0032 0x2600c853f003e)) (q (w 0x154c00480210a7d 0x14c21380288013 0x14cc02380348037 0x642b3857501f2) (w 0x1442ba401b8036 0x5040138128803b 0x85410c804b00ce 0x6e00d853e803f))) (q (q (w 0x12b41e580050e45 0xfdc052833b00de 0x162b3801906ce 0x86c10b85d10001) (w 0x116402880150aea 0x8041e680050ade 0x342b3833b00de 0x6c00c80090816)) (q (w 0x1c2ba40018a7e 0xefc0e28554800b 0x1e3b1801f0cf2 0x1c2b780110039) (w 0x137403780e3014a 0xd9c1a8833b08b6 0x12003c0010012 0xac35e856f0022))))))) (q (q (q (q (q (w 0x41e682db000e 0x89c032872c800f 0x6d404186d90246 0x2e42b785750366) (w 0x116c19d80e30022 0x15ba00ac01906ce 0x5400882db000a 0x1c1e683cb02ba)) (q (w 0x14fc004800d0002 0x8c16582fc8003 0x1614284e9055e 0x629f81050001) (w 0x1e00080430cad 0x195c08c803d026d 0x5601b85d68013 0x24237401b8e8a))) (q (q (w 0x407b81010146 0x1e408c8588803b 0x177431e81b3000e 0x159c1e683d703fe) (w 0xd9c2f380010296 0x1e00c872b09ca 0xf2c28b80e502d9 0x1dbc03e806f0116)) (q (w 0x1e00380010032 0x2431e83d70bb9 0x10c0008019000e 0xc29240078002) (w 0x126412881570e52 0x400c87450062 0xb7c0024003800e 0xe3416e831f00be)))) (q (q (q (w 0x136c18386c90d96 0x6c2b7845903aa 0x12b425984a90bce 0xc2b3857506ce) (w 0xe00380010032 0x15bc00683cd0015 0x443a280150aea 0x400c800305b6)) (q (w 0xe0008043000e 0x400180430039 0x3dc383849c800b 0x40218005000f) (w 0x29404340018006 0x6407480e300de 0x6401c800100fe 0x62001c00100fe))) (q (q (w 0x40094005874e 0x32400285668017 0x1629f84ab0016 0xd9c22d80030a7d) (w 0xea002c0050956 0x39c2ba400d8082 0x154c292854b001a 0x15bc24e865f0ace)) (q (w 0x3600280190016 0x1b2008c54b02d9 0x403b814101aa 0x1904216806b078e) (w 0x1c027802504a2 0x1402080a70122 0x1e000800d009a 0x400680990009))))) (q (q (q (w 0x1cac25e8108802b 0x134002808f002a 0x160038001001a 0x15bc1e6802d001d) (w 0xb6c03f85530016 0x1e2928001000a 0x6400880130add 0xb6c03f80070a2e)) (q (w 0x15ba002c001000a 0x4c2a983d7002e 0x1e00c80010a7e 0x14fc00381e90005) (w 0x46402d40038486 0x9440698003000a 0x22003c0190236 0x404051846f005e))) (w 0x1e001800701ee 0x1c0448043010d 0x280010006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h32 h48 h55 h56 h59 h61 h67 h69 h73 h95 h97 h112 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1341,Z2912,(R u1 Z9 1)⟩,⟨Z529,Z1751,Z3578,Z529⟩,⟨(R u32 Z785 32),(R (R Z2063 u112 112) u120 120),Z3896,(R u32 Z785 32)⟩,⟨(R u69 Z1065 69),(R (R Z2323 u111 111) u125 125),(R u69 Z1065 69),(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u60 (R u32 Z1401 32) 60),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u69 (R u65 Z237 65) 69)⟩,⟨Z615,(R u98 Z1828 98),Z3639,Z615⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z2125 34),Z3934,(R (R Z829 u96 96) u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u126 Z2365 126),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1471 u31 31) u61 61),Z3335,(R u69 Z330 69)⟩,⟨Z660,(R u69 Z1893 69),Z3763,Z660⟩,⟨Z952,(R Z2195 u59 59),Z4017,Z952⟩,⟨(R (R Z1230 u96 96) u120 120),Z2499,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z420 1),(R u126 Z1535 126),Z3489,(R u1 Z420 1)⟩,⟨(R Z747 u31 31),(R Z1979 u55 55),Z3848,(R Z747 u31 31)⟩,⟨(R u82 Z1008 82),(R u48 Z2236 48),Z4104,(R u82 Z1008 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2647,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1364 u31 31) u59 59),Z2958,(R u1 Z102 1)⟩,⟨Z544,Z1777,Z3595,Z544⟩,⟨(R u48 Z790 48),Z2080,Z3906,(R u48 Z790 48)⟩,⟨(R u18 Z1087 18),(R (R Z2328 u111 111) u125 125),(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨Z287,(R u32 Z1411 32),(R u128 (R u126 Z3218 126) 128),Z287⟩,⟨Z622,(R u98 Z1840 98),Z3680,Z622⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2148 98),Z3940,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 (R u48 Z2388 48) 63),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z340 69),(R (R Z1495 u95 95) u125 125),Z3385,(R u69 Z340 69)⟩,⟨Z690,(R u34 Z1910 34),Z3789,Z690⟩,⟨(R (R Z967 u67 67) u81 81),Z2211,Z4034,(R (R Z967 u67 67) u81 81)⟩,⟨Z1239,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1239,Z1239⟩⟩,⟨⟨Z498,(R u32 Z1618 32),Z3498,Z498⟩,⟨Z751,(R (R Z2005 u111 111) u119 119),Z3861,Z751⟩,⟨Z1023,Z2253,Z4111,Z1023⟩,⟨(R u18 Z1299 18),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1381,(R (R Z2964 u123 123) u125 125),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1794 u67 67) u97 97),Z3614,(R (R Z559 u67 67) u73 73)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2096,(R (R Z3914 u56 56) u120 120),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u82 Z1107 82),(R u48 Z2333 48),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z309,(R (R Z1442 u96 96) u124 124),Z3317,Z309⟩,⟨Z634,Z1855,Z3719,Z634⟩,⟨Z926,(R u98 Z2157 98),Z3956,Z926⟩,⟨Z1182,(R u63 Z2396 63),Z1182,Z1182⟩⟩,⟨⟨Z363,Z1500,Z3456,Z363⟩,⟨Z718,(R u98 Z1932 98),Z3805,Z718⟩,⟨(R u18 Z972 18),(R (R Z2222 u111 111) u123 123),Z4045,(R u18 Z972 18)⟩,⟨(R Z1259 u17 17),(R (R Z2615 u55 55) u59 59),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z513,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3542,Z513⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3880,(R (R Z774 u95 95) u111 111)⟩,⟨Z1038,Z2283,Z4127,Z1038⟩,⟨(R u82 Z1316 82),(R (R Z2722 u55 55) u61 61),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1393 u95 95) u123 123),(R (R Z2990 u50 50) u62 62),(R u69 (R u65 Z227 65) 69)⟩,⟨Z588,(R u34 Z1810 34),Z3619,Z588⟩,⟨Z808,(R (R Z2115 u73 73) u97 97),Z3924,Z808⟩,⟨Z1132,(R u126 Z2361 126),Z1132,Z1132⟩⟩,⟨⟨Z320,Z1455,Z3325,Z320⟩,⟨(R u69 Z653 69),(R u69 Z1882 69),Z3745,(R u69 Z653 69)⟩,⟨(R Z940 u17 17),Z2170,Z3970,(R Z940 u17 17)⟩,⟨(R u32 Z1196 32),(R (R u48 Z2458 48) u64 64),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨Z400,(R Z1525 u62 62),Z3464,Z400⟩,⟨Z723,(R u98 Z1943 98),Z3830,Z723⟩,⟨(R u82 Z998 82),(R u60 (R u48 Z2229 48) 60),Z4059,(R u82 Z998 82)⟩,⟨Z1268,(R (R Z2641 u119 119) u123 123),Z1268,Z1268⟩⟩,⟨⟨Z522,(R u98 Z1736 98),Z3572,Z522⟩,⟨(R u32 Z780 32),(R u48 Z2020 48),Z3884,(R u32 Z780 32)⟩,⟨(R u69 Z1057 69),(R Z2300 u61 61),(R (R Z4154 u56 56) u120 120),(R u69 Z1057 69)⟩,⟨(R u82 Z1325 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z1344,(R (R Z2934 u59 59) u61 61),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z530,Z1763,Z3579,Z530⟩,⟨(R u48 Z786 48),Z2064,Z3897,(R u48 Z786 48)⟩,⟨(R u69 Z1069 69),(R Z2324 u111 111),(R u69 Z1069 69),(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u60 Z1404 60),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u69 (R u65 Z238 65) 69)⟩,⟨Z616,(R u98 Z1836 98),Z3641,Z616⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2132 34),Z3935,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u126 Z2374 126),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z334,(R (R Z1473 u31 31) u61 61),Z3337,Z334⟩,⟨(R u69 Z664 69),(R u69 Z1894 69),Z3764,(R u69 Z664 69)⟩,⟨Z961,(R Z2196 u59 59),Z4022,Z961⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),(R u126 Z1536 126),Z3493,(R u1 Z421 1)⟩,⟨(R Z748 u31 31),(R Z1982 u55 55),Z3854,(R Z748 u31 31)⟩,⟨(R u82 Z1009 82),(R u60 (R u48 Z2240 48) 60),Z4108,(R u82 Z1009 82)⟩,⟨(R u18 Z1290 18),(R u60 Z2655 60),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1366 u31 31) u59 59),(R (R Z2959 u123 123) u125 125),(R u1 Z103 1)⟩,⟨Z545,Z1778,Z3596,Z545⟩,⟨(R u48 Z792 48),Z2083,Z3908,(R u48 Z792 48)⟩,⟨(R u18 Z1088 18),Z2329,(R u18 Z1088 18),(R u18 Z1088 18)⟩⟩,⟨⟨Z300,(R u60 (R u32 Z1412 32) 60),(R u128 (R u126 Z3219 126) 128),Z300⟩,⟨Z628,(R u98 Z1841 98),Z3684,Z628⟩,⟨Z917,(R u98 Z2151 98),Z3944,Z917⟩,⟨(R (R Z1179 u95 95) u119 119),(R u63 (R u48 Z2390 48) 63),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z1496 u95 95) u125 125),Z3434,(R u69 Z341 69)⟩,⟨Z694,(R u34 Z1916 34),Z3794,Z694⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2217 u111 111) u123 123),Z4038,(R (R Z969 u67 67) u81 81)⟩,⟨Z1242,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1242,Z1242⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u32 Z1620 32),Z3500,(R (R Z509 u66 66) u73 73)⟩,⟨(R Z771 u95 95),(R Z2006 u111 111),Z3866,(R Z771 u95 95)⟩,⟨Z1025,Z2258,Z4114,Z1025⟩,⟨(R u18 Z1302 18),Z2700,(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1389 u95 95) u123 123),Z2965,(R u69 (R u65 Z221 65) 69)⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1795 u67 67) u97 97),Z3616,(R (R Z560 u67 67) u73 73)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2102,Z3918,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u82 Z1109 82),(R u48 Z2342 48),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨Z310,Z1447,Z3318,Z310⟩,⟨(R u69 Z646 69),Z1866,Z3722,(R u69 Z646 69)⟩,⟨Z934,(R u98 Z2158 98),(R (R Z3957 u56 56) u120 120),Z934⟩,⟨(R u32 Z1184 32),(R u63 Z2398 63),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨Z369,(R u32 Z1501 32),Z3460,Z369⟩,⟨Z719,(R u98 Z1936 98),Z3806,Z719⟩,⟨(R u18 Z981 18),Z2223,(R (R Z4046 u56 56) u120 120),(R u18 Z981 18)⟩,⟨(R Z1260 u17 17),(R (R Z2616 u55 55) u59 59),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z517,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3543,Z517⟩,⟨(R (R Z775 u95 95) u111 111),Z2011,Z3881,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1046 u5 5) u17 17),Z2285,Z4128,(R (R Z1046 u5 5) u17 17)⟩,⟨(R u82 Z1319 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1394,(R u126 Z2997 126),(R u69 (R u65 Z231 65) 69)⟩,⟨Z612,(R u34 Z1811 34),Z3620,Z612⟩,⟨Z814,(R (R Z2116 u73 73) u97 97),Z3928,Z814⟩,⟨Z1135,Z2362,Z1135,Z1135⟩⟩,⟨⟨(R Z323 u5 5),Z1464,Z3327,(R Z323 u5 5)⟩,⟨Z654,Z1886,Z3756,Z654⟩,⟨(R Z941 u17 17),(R Z2191 u59 59),Z3971,(R Z941 u17 17)⟩,⟨(R u32 Z1199 32),(R (R u48 Z2459 48) u64 64),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨Z401,Z1532,Z3465,Z401⟩,⟨Z724,Z1958,Z3835,Z724⟩,⟨(R u82 Z999 82),(R u48 Z2230 48),Z4060,(R u82 Z999 82)⟩,⟨Z1274,(R (R Z2642 u119 119) u123 123),Z1274,Z1274⟩⟩,⟨⟨Z524,(R u98 Z1739 98),Z3574,Z524⟩,⟨(R u48 Z781 48),(R u48 Z2029 48),Z3885,(R u48 Z781 48)⟩,⟨Z1058,(R Z2302 u61 61),(R (R Z4158 u56 56) u120 120),Z1058⟩,⟨(R u82 Z1328 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1349,(R (R Z2935 u59 59) u61 61),(R u1 Z99 1)⟩,⟨Z531,Z1764,Z3589,Z531⟩,⟨(R u48 (R u32 Z787 32) 48),Z2067,Z3901,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u18 Z1077 18),(R (R Z2325 u111 111) u125 125),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u32 Z1406 32),(R u128 (R u126 Z3216 126) 128),(R u69 (R u65 Z239 65) 69)⟩,⟨Z618,(R u98 Z1837 98),Z3642,Z618⟩,⟨(R u82 Z907 82),(R u34 Z2134 34),(R (R Z3936 u56 56) u120 120),(R u82 Z907 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u126 Z2375 126),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z335,Z1481,Z3339,Z335⟩,⟨(R Z667 u73 73),(R u69 Z1898 69),Z3774,(R Z667 u73 73)⟩,⟨(R (R Z964 u67 67) u81 81),Z2200,Z4024,(R (R Z964 u67 67) u81 81)⟩,⟨Z1235,Z2525,Z1235,Z1235⟩⟩,⟨⟨(R u1 Z423 1),(R u126 Z1546 126),Z3495,(R u1 Z423 1)⟩,⟨(R Z749 u31 31),(R Z1983 u55 55),Z3858,(R Z749 u31 31)⟩,⟨(R u82 Z1011 82),(R u48 Z2241 48),Z4109,(R u82 Z1011 82)⟩,⟨(R u18 Z1293 18),(R u60 Z2656 60),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1367 u31 31) u59 59),(R (R Z2960 u123 123) u125 125),Z184⟩,⟨Z548,Z1780,Z3602,Z548⟩,⟨(R u48 (R u32 Z793 32) 48),Z2091,Z3912,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u18 Z1089 18),(R u48 Z2330 48),(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨Z305,(R u60 (R u32 Z1413 32) 60),(R u126 Z3222 126),Z305⟩,⟨Z630,Z1852,Z3686,Z630⟩,⟨Z922,(R u98 Z2152 98),Z3945,Z922⟩,⟨(R (R Z1180 u95 95) u119 119),(R u63 (R u48 Z2392 48) 63),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1497 u95 95) u125 125),Z3451,(R u69 Z342 69)⟩,⟨Z695,(R u34 Z1918 34),Z3800,Z695⟩,⟨Z970,(R (R Z2219 u111 111) u123 123),Z4039,Z970⟩,⟨Z1247,Z2594,Z1247,Z1247⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3524,(R (R Z510 u66 66) u73 73)⟩,⟨(R Z772 u111 111),(R (R Z2008 u111 111) u119 119),Z3868,(R Z772 u111 111)⟩,⟨Z1027,(R (R Z2270 u112 112) u124 124),Z4119,Z1027⟩,⟨(R u18 Z1306 18),Z2719,(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1390 u95 95) u123 123),(R u60 Z2968 60),(R u69 (R u65 Z225 65) 69)⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1796 u67 67) u97 97),Z3617,(R (R Z562 u67 67) u73 73)⟩,⟨Z804,(R (R Z2112 u73 73) u97 97),Z3919,Z804⟩,⟨(R u82 Z1113 82),(R u48 Z2344 48),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨Z317,Z1452,Z3319,Z317⟩,⟨Z647,Z1880,Z3735,Z647⟩,⟨Z935,(R u98 Z2160 98),Z3964,Z935⟩,⟨(R u32 Z1187 32),(R u63 Z2401 63),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z398,(R u32 Z1502 32),Z3462,Z398⟩,⟨Z721,(R u98 Z1937 98),Z3809,Z721⟩,⟨(R u18 Z983 18),(R u48 Z2224 48),Z4053,(R u18 Z983 18)⟩,⟨Z1262,(R (R Z2620 u55 55) u59 59),Z1262,Z1262⟩⟩,⟨⟨Z518,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3553,Z518⟩,⟨(R (R Z776 u95 95) u111 111),(R u48 Z2013 48),Z3882,(R (R Z776 u95 95) u111 111)⟩,⟨Z1051,(R Z2297 u61 61),(R (R Z4129 u56 56) u120 120),Z1051⟩,⟨(R u82 Z1322 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u32 Z1395 32),(R u126 Z2998 126),(R u69 (R u65 Z232 65) 69)⟩,⟨Z613,(R u98 Z1826 98),Z3632,Z613⟩,⟨(R (R Z827 u96 96) u112 112),Z2117,Z3929,(R (R Z827 u96 96) u112 112)⟩,⟨Z1141,(R u126 Z2363 126),Z1141,Z1141⟩⟩,⟨⟨(R u69 Z328 69),(R (R Z1469 u31 31) u61 61),Z3328,(R u69 Z328 69)⟩,⟨(R u69 Z658 69),(R u69 Z1887 69),Z3758,(R u69 Z658 69)⟩,⟨Z948,Z2192,Z3976,Z948⟩,⟨Z1211,(R (R u48 Z2460 48) u64 64),Z1211,Z1211⟩⟩,⟨⟨Z403,(R u126 Z1533 126),Z3467,Z403⟩,⟨Z726,Z1959,Z3837,Z726⟩,⟨(R u82 Z1000 82),(R u60 Z2233 60),(R (R Z4061 u56 56) u120 120),(R u82 Z1000 82)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2645 u119 119) u123 123),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z525,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3575,Z525⟩,⟨(R u32 Z783 32),Z2041,Z3886,(R u32 Z783 32)⟩,⟨(R u69 Z1063 69),Z2307,(R (R Z4162 u56 56) u120 120),(R u69 Z1063 69)⟩,⟨(R u82 Z1331 82),(R u126 Z2787 126),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z1363 u31 31) u59 59),(R (R Z2938 u59 59) u61 61),(R u1 Z101 1)⟩,⟨Z532,(R Z1769 u33 33),Z3591,Z532⟩,⟨(R u32 Z789 32),Z2076,Z3902,(R u32 Z789 32)⟩,⟨(R u18 Z1081 18),(R (R Z2326 u111 111) u125 125),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R u69 Z275 69),(R u60 (R u32 Z1407 32) 60),(R u128 (R u126 Z3217 126) 128),(R u69 Z275 69)⟩,⟨Z621,(R u98 Z1839 98),Z3651,Z621⟩,⟨(R u82 Z910 82),(R u98 Z2145 98),Z3937,(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),(R u63 (R u48 Z2385 48) 63),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨Z336,(R Z1494 u95 95),Z3341,Z336⟩,⟨Z671,(R u34 Z1906 34),Z3787,Z671⟩,⟨(R (R Z966 u67 67) u81 81),Z2205,(R (R Z4030 u56 56) u120 120),(R (R Z966 u67 67) u81 81)⟩,⟨Z1236,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1236,Z1236⟩⟩,⟨⟨Z497,(R u32 Z1617 32),Z3496,Z497⟩,⟨(R Z750 u31 31),(R Z1984 u55 55),Z3860,(R Z750 u31 31)⟩,⟨(R u82 Z1012 82),(R u60 (R u48 Z2242 48) 60),(R (R Z4110 u56 56) u120 120),(R u82 Z1012 82)⟩,⟨(R u18 Z1297 18),(R (R Z2670 u50 50) u56 56),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨Z185,Z1370,(R (R Z2961 u123 123) u125 125),Z185⟩,⟨Z557,Z1789,Z3613,Z557⟩,⟨(R u48 Z795 48),Z2093,Z3913,(R u48 Z795 48)⟩,⟨(R u82 Z1103 82),(R u48 Z2331 48),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z308,Z1428,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z308⟩,⟨Z631,Z1854,Z3716,Z631⟩,⟨Z924,(R u98 Z2154 98),Z3951,Z924⟩,⟨(R (R Z1181 u95 95) u119 119),(R u63 Z2394 63),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z346,(R (R Z1499 u95 95) u125 125),Z3452,Z346⟩,⟨Z716,(R u34 Z1922 34),Z3803,Z716⟩,⟨(R u18 Z971 18),(R (R Z2221 u111 111) u123 123),Z4040,(R u18 Z971 18)⟩,⟨Z1248,Z2610,Z1248,Z1248⟩⟩,⟨⟨Z512,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3540,Z512⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2009 u111 111) u119 119),Z3875,(R (R Z773 u95 95) u111 111)⟩,⟨Z1032,Z2276,(R (R Z4120 u56 56) u120 120),Z1032⟩,⟨(R u18 Z1308 18),(R (R Z2721 u55 55) u61 61),(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1392 u95 95) u123 123),(R u60 Z2969 60),(R u69 (R u65 Z226 65) 69)⟩,⟨(R (R Z564 u67 67) u73 73),(R u34 Z1800 34),Z3618,(R (R Z564 u67 67) u73 73)⟩,⟨Z805,(R (R Z2114 u73 73) u97 97),Z3923,Z805⟩,⟨Z1129,(R Z2354 u62 62),Z1129,Z1129⟩⟩,⟨⟨Z319,Z1453,Z3321,Z319⟩,⟨(R u69 Z652 69),Z1881,Z3739,(R u69 Z652 69)⟩,⟨Z936,(R u98 Z2161 98),Z3965,Z936⟩,⟨(R u32 Z1190 32),(R u63 Z2402 63),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨Z399,(R u32 Z1503 32),Z3463,Z399⟩,⟨Z722,(R u98 Z1942 98),Z3823,Z722⟩,⟨(R u82 Z997 82),(R u48 Z2228 48),Z4055,(R u82 Z997 82)⟩,⟨Z1265,Z2636,Z1265,Z1265⟩⟩,⟨⟨Z519,(R u98 Z1735 98),Z3560,Z519⟩,⟨Z777,(R u48 Z2016 48),Z3883,Z777⟩,⟨Z1053,(R Z2299 u61 61),Z4153,Z1053⟩,⟨(R u82 Z1323 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u32 Z1400 32),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u69 (R u65 Z233 65) 69)⟩,⟨Z614,(R u98 Z1827 98),Z3635,Z614⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z2119 34),Z3930,(R (R Z828 u96 96) u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2364,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1470 u31 31) u61 61),Z3333,(R u69 Z329 69)⟩,⟨(R u69 Z659 69),Z1892,Z3762,(R u69 Z659 69)⟩,⟨Z950,(R Z2193 u59 59),(R (R Z3977 u56 56) u120 120),Z950⟩,⟨Z1214,Z2488,Z1214,Z1214⟩⟩,⟨⟨(R u1 Z417 1),Z1534,Z3488,(R u1 Z417 1)⟩,⟨Z735,Z1965,Z3841,Z735⟩,⟨(R u82 Z1007 82),(R u60 (R u48 Z2235 48) 60),Z4103,(R u82 Z1007 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2646 u119 119) u123 123),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z528,Z1746,Z3577,Z528⟩,⟨(R u48 Z784 48),Z2044,Z3895,(R u48 Z784 48)⟩,⟨Z1064,Z2309,Z1064,Z1064⟩,⟨(R u82 Z1332 82),(R u126 Z2788 126),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
