import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138553901154406) (lf 141838208024582) (lf 141838208024582)) (lf 100617462112403) (lf 118761685926086) (lf 14020102025498824900700)) (node (lf 26939175854089) (lf 1414163272303001642) (lf 139103322218709) (lf 3391803)) (node (lf 14832345237) (lf 14564270217) (lf 66528037642281) (lf 3375473)) (node (lf 58827026554891) (lf 123709085573325) (lf 13577380161131920359472) (lf 123155772080156))) (node (node (lf 891803995215036551) (lf 12416622771) (lf 66526963769369) (lf 210015311609918)) (node (lf 1220755) (lf 139100906021037) (lf 6376054863) (lf 3440975)) (node (lf 123705863905425) (lf 981897982156300426) (lf 59930564976683) (lf 3252619)) (node (lf 12684992683) (lf 8855378520966094717072) (lf 133605898215603) (lf 113262180548666))) (node (node (lf 1171595) (lf 11437260579116744491030) (lf 136904298930329) (lf 3514795)) (node (lf 48929945346069) (lf 14228750536) (lf 1013430876934635680) (lf 3539291)) (node (lf 100616656707719) (lf 15906611405) (lf 13429788193594314162220) (lf 3408255)) (node (lf 11879702695) (lf 120410953375891) (lf 136905641320629) (lf 1982578))) (node (node (lf 43433863536651) (lf 101717107974297) (lf 68725987057755) (lf 3359023)) (node (lf 1532061) (lf 127008023044231) (lf 1612345848116297798) (lf 3424615)) (node (lf 12416524455) (lf 113813078204559) (lf 1925327) (lf 1245208)) (node (lf 132503030800529) (lf 16443449557) (lf 13872496542763149099064) (lf 123159932829786)))) (node (node (node (node (lf 9799024774) (lf 133057014022256) (lf 9799024774) (lf 9799024774)) (lf 133603213631667) (lf 14430126278) (lf 139104664527069)) (node (lf 44533509529617) (lf 12685107371) (lf 139103322218653) (lf 3162431)) (node (lf 18143888220177) (lf 50033081294923) (lf 136904835915977) (lf 3482023)) (node (lf 102816082649227) (lf 132506252353743) (lf 16175145169) (lf 1425454))) (node (node (lf 110511187370119) (lf 12685090997) (lf 119311441764505) (lf 8658034801)) (node (lf 14161436819) (lf 851282596235411612) (lf 53332555735073) (lf 3342675)) (node (lf 1417385) (lf 1679437) (lf 1630361895557480490) (lf 3449251)) (node (lf 15906250925) (lf 63228026200147) (lf 1099011914909499570) (lf 126456320278586))) (node (node (lf 15944059559947) (lf 12349530290) (lf 9150593986187708924056) (lf 3522833)) (node (lf 84628054144109948558278664) (lf 56630687948871) (lf 1859683) (lf 3440993)) (node (lf 127005338427527) (lf 44535523139599) (lf 139104396091597) (lf 3539327)) (node (lf 792729753094504590) (lf 981902380739747986) (lf 139104933028021) (lf 119860592590926))) (node (node (lf 96216999387271) (lf 136901614297241) (lf 68725718605853) (lf 3506479)) (node (lf 1794195) (lf 5436416071) (lf 15638257891) (lf 3309929)) (node (lf 11879653513) (lf 1712209) (lf 1695919) (lf 123155503644696)) (node (lf 1080961228892078224) (lf 9003002018649834406036) (lf 136905641107641) (lf 133055537627226)))) (node (node (node (node (lf 4764852231) (lf 138555109113976) (lf 4764852231) (lf 4764852231)) (lf 1089971177462849682) (lf 53332287348809) (lf 139104597409980)) (node (lf 7674638247921714299016) (lf 33539064504349) (lf 9298167940976811344028) (lf 3195205)) (node (lf 1297054836503805968) (lf 58829174300683) (lf 136904835670185) (lf 3391859)) (node (lf 1053944578930204810) (lf 123709085556881) (lf 1990771) (lf 117659958689846))) (node (node (lf 900812294652502150) (lf 1499191) (lf 136903762043081) (lf 3187075)) (node (lf 810733705035423890) (lf 4228341815) (lf 106390194929471084095471648) (lf 3473751)) (node (lf 1368103) (lf 7315529805) (lf 1941613) (lf 3219847)) (node (lf 1433647) (lf 63227757748243) (lf 66528306159701) (lf 138550948364346))) (node (node (lf 112711552868493) (lf 1515577) (lf 1558297154291458130) (lf 3522845)) (node (lf 119309428007049) (lf 118211393167559) (lf 133606435250403) (lf 3539297)) (node (lf 1035927981128999046) (lf 12322848423588720623630) (lf 1135039063399415980) (lf 113259361976336)) (node (lf 26941189333009) (lf 7852433491) (lf 1135043461982617780) (lf 133054732320846))) (node (node (lf 11745222795) (lf 1116994424628740264) (lf 68725987057693) (lf 3424565)) (node (lf 14698373259) (lf 14027399367) (lf 15504007335) (lf 3441003)) (node (lf 15637749897) (lf 44535523123217) (lf 62129722695729) (lf 133051108442136)) (node (lf 32439150206995) (lf 48934106488855) (lf 136905573990584) (lf 128657893703776)))) (node (node (node (lf 13355786375) (lf 4094107701) (lf 66526426882073) (lf 1139544861982818492)) (node (lf 1204243) (lf 68723570860061) (lf 6510338135) (lf 3342661)) (node (lf 10805780625) (lf 129207314784459) (lf 1117024664621220008) (lf 3539315)) (node (lf 4094042157) (lf 132505178546321) (lf 1666395641519816754) (lf 131953610063926))) (node (node (lf 5033287691) (lf 30239992635415) (lf 123709622493337) (lf 3350935)) (node (lf 47832447000599) (lf 178126521466952) (lf 123709890961569) (lf 3391835)) (node (lf 56628003266567) (lf 15906480331) (lf 68726792478765) (lf 3441021)) (node (lf 11142112670088899674126) (lf 133605092925651) (lf 13724918087124272185396) (lf 1835104))) (node (node (lf 1171471) (lf 66524279136281) (lf 14832853195) (lf 3309861)) (node (lf 972878684850651272) (lf 118210990497927) (lf 1892455) (lf 3309923)) (node (lf 3825606697) (lf 14027448523) (lf 1974503) (lf 133050571571216)) (node (lf 97318524526737) (lf 14832804051) (lf 66527500640313) (lf 123159664394326))) (node (node (lf 13892968591) (lf 1531963) (lf 123709890977949) (lf 3473719)) (node (lf 10478164998020239958028) (lf 14564335817) (lf 66528037642343) (lf 3178861)) (node (lf 58827026571307) (lf 62128917192781) (lf 13577380161132188991568) (lf 1277980)) (node (lf 63225610002451) (lf 12617996333166656798742) (lf 2072701) (lf 128658296356966))))) (node (node (node (node (node (lf 1138823) (lf 131957099724906) (lf 1138823) (lf 1138823)) (lf 133602945179827) (lf 14497276114) (lf 14020102025498824900668)) (node (lf 44532435656719) (lf 1414164371814629418) (lf 123709890928797) (lf 3473723)) (node (lf 1319055) (lf 15638012041) (lf 13282160193960348811304) (lf 3408241)) (node (lf 102816082665643) (lf 114912858316945) (lf 16175177961) (lf 128653330300956))) (node (node (lf 13745036271623) (lf 12685058227) (lf 66526426767385) (lf 8658067577)) (node (lf 12013707411) (lf 139100906021021) (lf 1843297) (lf 3457359)) (node (lf 1008894837687255184) (lf 1053955576194228362) (lf 1630362445917470794) (lf 3375481)) (node (lf 11611234445) (lf 8855446076609906933904) (lf 134156727894226) (lf 117660227125306))) (node (node (lf 13624270987) (lf 101717107957927) (lf 136903761928345) (lf 3547567)) (node (lf 48930482233367) (lf 1630279) (lf 123709823844512) (lf 3318163)) (node (lf 127005875314855) (lf 14832738445) (lf 139104396091627) (lf 3441023)) (node (lf 11745452199) (lf 133605092909203) (lf 139104664576213) (lf 2031736))) (node (node (lf 43433863536647) (lf 136901614297269) (lf 53332555816989) (lf 3408175)) (node (lf 1794205) (lf 1035941177416278150) (lf 1612345848116297766) (lf 3457383)) (node (lf 11342766217) (lf 13893197967) (lf 1925295) (lf 113259898847256)) (node (lf 1080961229026328744) (lf 16443482325) (lf 13872528070709319761976) (lf 126458467762266)))) (node (node (node (node (lf 1105927) (lf 136355548954736) (lf 1105927) (lf 1105927)) (lf 133602945163411) (lf 1777753) (lf 139104664395965)) (node (lf 82209907429036952849072136) (lf 12550824107) (lf 139103053717661) (lf 3350935)) (node (lf 53328528777241) (lf 58829174317131) (lf 136904835915945) (lf 3506545)) (node (lf 129205167055019) (lf 123709085573265) (lf 16175145137) (lf 102266795671606))) (node (node (lf 92919001391241) (lf 16443187381) (lf 123709622509769) (lf 8658034785)) (node (lf 15944596496403) (lf 1135011022429913244) (lf 53332287299617) (lf 3359063)) (node (lf 1482921) (lf 6241755211) (lf 130307900334251) (lf 3473785)) (node (lf 12684992653) (lf 63227623530515) (lf 133605831098546) (lf 128655343566906))) (node (node (lf 24740957921293) (lf 101167352135846) (lf 1794139) (lf 3375385)) (node (lf 84628054252200188107210760) (lf 47834057990151) (lf 63229100089443) (lf 3473761)) (node (lf 127005875298439) (lf 52232104534087) (lf 139104396091565) (lf 83572547584016)) (node (lf 1450033) (lf 1089988771796639890) (lf 1135043461982863540) (lf 123159127523406))) (node (node (lf 113809185431687) (lf 136901614280857) (lf 68725987057749) (lf 3522863)) (node (lf 1532043) (lf 7047028807) (lf 128108608643271) (lf 3342697)) (node (lf 15637815465) (lf 53331750412365) (lf 1080992568866095278) (lf 126454038577176)) (node (lf 1466419) (lf 1761367) (lf 136904835801273) (lf 136354072559706)))) (node (node (node (lf 79187223900077411688054791) (lf 1089973376486105234) (lf 66526963769431) (lf 139104597278908)) (node (lf 7674638256168252850316) (lf 68723570860085) (lf 9298167940976811278492) (lf 3227973)) (node (lf 10805813401) (lf 12175328519691929477130) (lf 1117024664621465768) (lf 3424627)) (node (lf 1053944579064422538) (lf 132505178579089) (lf 64329148424243) (lf 119858981978166))) (node (node (lf 900812294652559497) (lf 31339772796967) (lf 119311441666201) (lf 3285391)) (node (lf 954862087519248530) (lf 4228341807) (lf 106390194929471083827036192) (lf 3490135)) (node (lf 56628003282983) (lf 7315628109) (lf 68727060930667) (lf 3375485)) (node (lf 34637770743847) (lf 63228026183699) (lf 66528306159669) (lf 1687630))) (node (node (lf 774704907479523466) (lf 66524279136309) (lf 1558297154291458122) (lf 3293473)) (node (lf 828750302635262088) (lf 127007486189767) (lf 15705358563) (lf 3162467)) (node (lf 1035927981531652230) (lf 12322848423588720590862) (lf 1080994218401956012) (lf 119856431841296)) (node (lf 62125695688745) (lf 7852466261) (lf 2039929) (lf 136353267253326))) (node (node (lf 13892706443) (lf 1116994424628740248) (lf 123709890978005) (lf 3359031)) (node (lf 981886983818330250) (lf 14564270279) (lf 15503777959) (lf 3457387)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 62129722499121) (lf 136349643374616)) (node (lf 63225475784723) (lf 47834326425623) (lf 1121530463204868280) (lf 131956428636256)))) (node (node (node (lf 11208351879) (lf 7852204085) (lf 66526963769429) (lf 1056863)) (node (lf 3422740499) (lf 68723570810909) (lf 6510338127) (lf 3162443)) (node (lf 15100813465) (lf 120410282221707) (lf 1925227) (lf 3277173)) (node (lf 7315267629) (lf 132506252353681) (lf 1666395641519685682) (lf 133053121708086))) (node (node (lf 9597722763) (lf 11437260579666835947558) (lf 136903762026649) (lf 3416479)) (node (lf 47832446984211) (lf 1679561) (lf 123709890896033) (lf 3440987)) (node (lf 10846928735012546469894) (lf 13758980237) (lf 68727060930637) (lf 3506557)) (node (lf 11142112670088899641358) (lf 118211795902611) (lf 13724936101522781667380) (lf 1884262))) (node (node (lf 43431850270731) (lf 66524279119897) (lf 14698569931) (lf 3326245)) (node (lf 972878685320454280) (lf 127008023109831) (lf 57731273482279) (lf 3342691)) (node (lf 7046832169) (lf 14027448519) (lf 1974479) (lf 138548129792016)) (node (lf 132503030849709) (lf 16443416787) (lf 13872528070710125199448) (lf 128657222615126))) (node (node (lf 7600842263877932630150) (lf 11584834534455804051498) (lf 139103053766869) (lf 3522871)) (node (lf 10805813389) (lf 15638077641) (lf 62129454243913) (lf 3244397)) (node (lf 58827831877675) (lf 53331750395921) (lf 13577380161132188991536) (lf 113260167282716)) (node (lf 11289668611578937106450) (lf 12617996332616565440534) (lf 70926889492573) (lf 131956831289446))))) (node (node (node (node (node (lf 1204359) (lf 133056611369066) (lf 1204359) (lf 1204359)) (lf 133603213615283) (lf 118761685926086) (lf 14020102025498824769596)) (node (lf 44533509398543) (lf 103916399648939) (lf 139103322218701) (lf 3506491)) (node (lf 1310862) (lf 8560262142083443769480) (lf 13282196226605859799080) (lf 3441009)) (node (lf 102815948431499) (lf 123709085573321) (lf 16175177937) (lf 131951865233436))) (node (node (lf 84122371432583) (lf 12148170901) (lf 123709622509781) (lf 8658067569)) (node (lf 1466515) (lf 139100905971869) (lf 53332555800657) (lf 3490127)) (node (lf 434217) (lf 1053962173263995018) (lf 1630362445917470762) (lf 3408249)) (node (lf 15906218155) (lf 1728595) (lf 134156727894194) (lf 119859250413626))) (node (node (lf 1400971) (lf 101167352135846) (lf 9150593986187843240136) (lf 3383707)) (node (lf 48929945346057) (lf 47834058006599) (lf 123709823778976) (lf 3375457)) (node (lf 100617059360903) (lf 8707854109071898132620) (lf 139104127639757) (lf 3473791)) (node (lf 11745452175) (lf 133605361344659) (lf 139104664576181) (lf 2064508))) (node (node (lf 9731956875) (lf 101717107875993) (lf 51133398294557) (lf 3440943)) (node (lf 14698127507) (lf 1035945575462789254) (lf 1612345848116068390) (lf 3506535)) (node (lf 15637749927) (lf 13893165199) (lf 1892559) (lf 117657945423896)) (node (lf 1080961229026328720) (lf 14832803989) (lf 136905641238745) (lf 128657491050586)))) (node (node (node (node (lf 1543626759) (lf 138554572243056) (lf 1543626759) (lf 1543626759)) (lf 133603213598867) (lf 53332287348821) (lf 139104127525053)) (node (lf 97317584773257) (lf 103366643826858) (lf 139103053652125) (lf 3547567)) (node (lf 53328528777233) (lf 58829979639883) (lf 136905372803273) (lf 3539313)) (node (lf 837765199746654346) (lf 132505178595473) (lf 132507057856721) (lf 1490998))) (node (node (lf 110511187435657) (lf 16443220149) (lf 136904298930391) (lf 8657969249)) (node (lf 29138736029715) (lf 1135011022429847708) (lf 106390194929471084095537232) (lf 3408215)) (node (lf 1482925) (lf 7315497035) (lf 15772442795) (lf 3506553)) (node (lf 15906349229) (lf 63228026216531) (lf 2007157) (lf 131953878499386))) (node (node (lf 95117487743115) (lf 12349530278) (lf 51133398278219) (lf 3522841)) (node (lf 119307817394313) (lf 56630151012359) (lf 194621209362531) (lf 3490145)) (node (lf 1035927981531660455) (lf 43435743043599) (lf 132507057627309) (lf 85771570872336)) (node (lf 26941189365777) (lf 1089990970819895442) (lf 1117027414004367540) (lf 126457662455886))) (node (node (lf 11745239183) (lf 136901614182553) (lf 53332555767837) (lf 3277107)) (node (lf 1794187) (lf 5973352521) (lf 15638257863) (lf 3359083)) (node (lf 12416524425) (lf 44535523155985) (lf 1974385) (lf 128653061865496)) (node (lf 32439284441139) (lf 48934106587207) (lf 136905574121688) (lf 138553095848026)))) (node (node (node (lf 9597689991) (lf 3825639475) (lf 53332287348761) (lf 139104060407996)) (node (lf 7674638256168252850312) (lf 33539064438813) (lf 9298154428528259072156) (lf 3260741)) (node (lf 10805813393) (lf 120410416455883) (lf 1080992019110232232) (lf 3473779)) (node (lf 1417261) (lf 132506252353737) (lf 63228563054643) (lf 126456051843126))) (node (node (lf 1138699) (lf 31339772796951) (lf 136903762043033) (lf 3293443)) (node (lf 47830433718291) (lf 4228309039) (lf 106390194929469984315408416) (lf 3539287)) (node (lf 56628540153895) (lf 14027432139) (lf 62129722712141) (lf 3391869)) (node (lf 11142112670088899674150) (lf 12470512453668838203410) (lf 68727597867093) (lf 1753174))) (node (node (lf 918820095555379338) (lf 31339772715033) (lf 1558297154224275530) (lf 3178789)) (node (lf 972865490711117960) (lf 113812943986823) (lf 16242229475) (lf 3228003)) (node (lf 1384489) (lf 12322848423038629232654) (lf 1135037413930401964) (lf 123154966773776)) (node (lf 62125695688721) (lf 7852499029) (lf 66528305946681) (lf 138552290541646))) (node (node (lf 11745222791) (lf 1116994424628641944) (lf 123709890977997) (lf 3408183)) (node (lf 10478164982626875768844) (lf 15638012103) (lf 1044962122311188646) (lf 3506539)) (node (lf 1400875) (lf 53331750412305) (lf 70926084153393) (lf 138548666662936)) (node (lf 32439284424723) (lf 12617996333166656897094) (lf 136904768684216) (lf 136354475212896)))) (node (node (node (lf 13355835527) (lf 7852236853) (lf 66526426865689) (lf 1056831)) (node (lf 5570224147) (lf 139100906021045) (lf 6376087639) (lf 3359055)) (node (lf 15100813457) (lf 129207314800843) (lf 59930565173323) (lf 3309941)) (node (lf 90673421238059478307651596) (lf 8855446076609906966728) (lf 1666395090623021106) (lf 136351656640566))) (node (node (lf 1155211) (lf 11437260579666835947542) (lf 136904298930377) (lf 3449251)) (node (lf 47832446984199) (lf 1745097) (lf 123709622460577) (lf 3473755)) (node (lf 100617059377319) (lf 14832771277) (lf 68727060930605) (lf 3359103)) (node (lf 11142112669538808283150) (lf 133605361361107) (lf 139104933028083) (lf 1917034))) (node (node (lf 43431850270727) (lf 66524279021593) (lf 120960977617098) (lf 3326247)) (node (lf 1286291) (lf 118211393151111) (lf 57731273252903) (lf 3359079)) (node (lf 7046897705) (lf 114912858267791) (lf 1974447) (lf 85772107743256)) (node (lf 97318524493969) (lf 14295916693) (lf 13872528070710125199416) (lf 131955757547606))) (node (node (lf 1187857) (lf 1414164371881812018) (lf 139103053766861) (lf 3277113)) (node (lf 12684894365) (lf 14027399305) (lf 62129454243881) (lf 3342701)) (node (lf 32438747488267) (lf 62128917192777) (lf 13577312604388730732592) (lf 117658213859356)) (node (lf 11289920815357093109778) (lf 119311441748167) (lf 68727329366109) (lf 133056342933606))))) (node (node (node (node (node (lf 1204363) (lf 136355146301546) (lf 1204363) (lf 1204363)) (lf 102816619585683) (lf 14497276102) (lf 14020102025498287898684)) (node (lf 44533509398537) (lf 12685107379) (lf 123709890863261) (lf 3522875)) (node (lf 1318945) (lf 1663051) (lf 136905372803303) (lf 3457393)) (node (lf 129205167038635) (lf 114912858284177) (lf 16175177905) (lf 138548935098396))) (node (node (lf 92918464454791) (lf 16443154611) (lf 136903762043093) (lf 8658067553)) (node (lf 1728659) (lf 139100905906333) (lf 53332555800609) (lf 3539279)) (node (lf 160532187676712) (lf 1053962173398212746) (lf 1630362445917274154) (lf 3424633)) (node (lf 12685025453) (lf 50033618231379) (lf 134156727763122) (lf 123157785346106))) (node (node (lf 1663115) (lf 101167352135846) (lf 9150562459341049888920) (lf 3522823)) (node (lf 48932092911641) (lf 56630151028807) (lf 123709555343520) (lf 3408225)) (node (lf 127005875364007) (lf 1695823) (lf 139104127639725) (lf 3506559)) (node (lf 11745419407) (lf 1089990970954121427) (lf 139104933028053) (lf 117661569302606))) (node (node (lf 9731956871) (lf 136901614297257) (lf 51133398229021) (lf 3457327)) (node (lf 1532051) (lf 1646665) (lf 1612345298024710182) (lf 3211625)) (node (lf 12416589993) (lf 936862535504150670) (lf 1892527) (lf 119856968712216)) (node (lf 1080961229026295952) (lf 16443416725) (lf 136905641238713) (lf 131956025983066)))) (node (node (node (node (lf 2617368583) (lf 136355683172466) (lf 2617368583) (lf 2617368583)) (lf 837769598330101906) (lf 48934106603545) (lf 139104597410012)) (node (lf 114909770817673) (lf 1548349) (lf 8265136760400524181660) (lf 3178821)) (node (lf 53328528744465) (lf 50033081278475) (lf 136905372803241) (lf 3359091)) (node (lf 1053937981860438154) (lf 132506252353741) (lf 1085497268139327664) (lf 113261912113206))) (node (node (lf 900812294115631238) (lf 16443154581) (lf 123709622509721) (lf 3162371)) (node (lf 29139004497941) (lf 1135011022027194524) (lf 106390194929471084095537184) (lf 3424599)) (node (lf 12081004712) (lf 6241787981) (lf 1062978719843958954) (lf 3187075)) (node (lf 8707709976289488486540) (lf 50033618214931) (lf 68727597867123) (lf 136351925076026))) (node (node (lf 95118293082253) (lf 12282380454) (lf 12765570287955625001034) (lf 3490077)) (node (lf 119309428072601) (lf 56630687883271) (lf 194621209395299) (lf 3514795)) (node (lf 1035923583082487942) (lf 12322848423588720623686) (lf 139104127393965) (lf 1179664)) (node (lf 62125695688749) (lf 6241820755) (lf 1135041812513849524) (lf 131955220676686))) (node (node (lf 13892722831) (lf 833265998702641304) (lf 68725987057741) (lf 3309875)) (node (lf 1794235) (lf 7047028745) (lf 15504007367) (lf 3391851)) (node (lf 15637881001) (lf 53331750412361) (lf 70926084186217) (lf 131951596797976)) (node (lf 63225610018867) (lf 48934106587159) (lf 136905574121656) (lf 126458870415456)))) (node (node (node (lf 11208302727) (lf 7852171315) (lf 48934106505241) (lf 1139544861982818492)) (node (lf 7674638256168252833928) (lf 68723570860077) (lf 6510338139) (lf 3293509)) (node (lf 15100813469) (lf 129206509478091) (lf 1117020816129196200) (lf 3506547)) (node (lf 4094009387) (lf 123709085524113) (lf 1666395641519816786) (lf 128655075131446))) (node (node (lf 2885804043) (lf 34638307680295) (lf 136904298930389) (lf 3326211)) (node (lf 47830433718279) (lf 1432179320012849198) (lf 123709890961617) (lf 3359067)) (node (lf 56628540203047) (lf 14832738507) (lf 62129722712109) (lf 3416479)) (node (lf 11142049619144025096206) (lf 120410953392339) (lf 68727597867061) (lf 1785946))) (node (node (lf 918828892453707914) (lf 66524279136297) (lf 14832853203) (lf 3260709)) (node (lf 972878685320454292) (lf 127008023060679) (lf 16242262243) (lf 3260771)) (node (lf 7046766631) (lf 114912858300615) (lf 1974507) (lf 131951059927056)) (node (lf 62125695639569) (lf 14564368595) (lf 70926621024313) (lf 119861129461846))) (node (node (lf 13892706439) (lf 1116994424494424216) (lf 139103322218715) (lf 3424567)) (node (lf 10478164998020239958036) (lf 13490512009) (lf 1908841) (lf 3539307)) (node (lf 32438747504683) (lf 62127843434513) (lf 62129454063665) (lf 102265050841116)) (node (lf 63225878470707) (lf 12617996333166656897046) (lf 1121530463204868280) (lf 138553498501216)))) (node (node (node (lf 13356032135) (lf 93091568025198314593337364) (lf 66526963769417) (lf 778303)) (node (lf 5570453523) (lf 103916399599773) (lf 6376087631) (lf 3408207)) (node (lf 123705863938193) (lf 1053962173398221003) (lf 59930565173291) (lf 3342709)) (node (lf 11879686315) (lf 8265082710607389065360) (lf 134706483585203) (lf 1523770))) (node (node (lf 13624254603) (lf 11437260579666835849238) (lf 123709622395033) (lf 3482023)) (node (lf 1253401) (lf 1745101) (lf 123709823844560) (lf 3490139)) (node (lf 96218610196615) (lf 15906513101) (lf 13429788191944845393964) (lf 3383707)) (node (lf 11879702699) (lf 133605361377491) (lf 136905641320661) (lf 1966192))) (node (node (lf 43433863553039) (lf 11511025036863824265240) (lf 1810525) (lf 3457325)) (node (lf 1286283) (lf 127007486173319) (lf 56631493189671) (lf 3408231)) (node (lf 11879653543) (lf 13893198023) (lf 1925351) (lf 100065759117336)) (node (lf 132503030833297) (lf 14832836821) (lf 13872528070710125068344) (lf 136353804124246))) (node (node (lf 44531361898509) (lf 1414164371881812010) (lf 139103053766813) (lf 3359035)) (node (lf 14832378013) (lf 15638143177) (lf 66527500754985) (lf 3285391)) (node (lf 58827831894059) (lf 62128917192721) (lf 13577380161132188794928) (lf 119857237147676)) (node (lf 102816619602099) (lf 118761685926086) (lf 68727329366077) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e22409c3bf07fd 0xd3a40ac74f03aa 0xb0240bc3730936 0xb0c270481985f2) (w 0x207616884069037 0x1b7240fc8150b01 0x1ca433248218e7e 0x1daa412c6e11047)) (q (w 0x10843b748278842 0x1fba414c80b0fe6 0x1c9a3f7c7ff104e 0x1ca438247ff8e52) (w 0x10cc16048278e4e 0x20ae39f86608867 0x20b639387290d91 0x13e42ed482f8966))) (q (q (w 0x1d1e3a386209063 0x1cf431048338c82 0x20de39188358c8a 0x1b1241cc73f0e45) (w 0x1cfc39e483b8e7e 0x12cc41ec6210d8a 0x21064108722907f 0x1962421c73f0cfd)) (q (w 0xae409386970d86 0x211e41b85de908b 0x139c371c63f0dc5 0x212e07380089093) (w 0x20c2426c1610491 0x20e4339484f906e 0x1df6089877c9073 0x922428c31d08b9)))) (q (q (q (w 0xefc22e485384a2 0x215e19a881890ab 0x1cf442cc73f0e01 0x13e4310858110b7) (w 0xe0c1c382c090bb 0x217e1a282c0870f 0x1bea430c20b0491 0xae429f86930e42)) (q (w 0x219609b81b490c7 0x1c02433c2090491 0x824146482b9056 0x1884321874890d3) (w 0x21b6159878890d7 0x104c437c4030f69 0x101c3da48718816 0x125c24c87d690e7))) (q (q (w 0x207e27c881e90eb 0x1df243bc17f0371 0x10843eb876508c6 0x41c25984b10826) (w 0x21e610680088efb 0x174243dc11d0209 0xa4c301487d8456 0x15ea43fc6230b6e)) (q (w 0x101a280c1d30a02 0x1b72440c2f105f2 0x13e4272857910b2 0x15ea441c6230a66) (w 0x14cc27c85e3104e 0x13cc20348858c46 0x2226110820e910f 0x222e0d081a50c21))))) (q (q (q (q (w 0x1edc3dc84770f89 0x223e1eb8856911b 0x131a448c5bd0b4d 0x14342f64893887e) (w 0x225e0388008912b 0x1a8a44cc6cf0d99 0xe54263489b8e12 0x1a9636786a4913b)) (q (w 0x18f433b46698cd2 0x1ade39f86b6913f 0x190434248a18d8a 0x228e39b86808c83) (w 0x1cca320c6410d7d 0x37c00448a58d6e 0xb02454c0dd114f 0x131c2428481070a))) (q (q (w 0x1d0c31048ab8986 0x12141c084c48e87 0x22ac21f84390582 0x21ae435867a915b) (w 0x22be24284810581 0x199a214c4290865 0x1cc00444338c7e 0x1ee424c87b49163)) (q (w 0x22d62b487889167 0xe0416048b78f66 0x2245dc7b31173 0x22fe07488bd81da) (w 0x230624f84a10fae 0x1aba461c73f0ce5 0x1cfc35546af8e52 0x1c32462c7230d57)))) (q (q (q (w 0x231e2c0870d8c86 0x188433387090e89 0x19aa464c1bb0ccf 0x1ad40dd88cb8c86) (w 0x233e35786a0919b 0xb02468c35307f2 0x1aac36248d388fa 0x235e39b873491ab)) (q (w 0x114400480ed0f6d 0x92246cc3a5014e 0x3ac00448db84d2 0x7f4319866c91bb) (w 0x1a3c15c41fd8cae 0x49c31c865a8c67 0x39c46e879e8c73 0x16f42f8465b8f3e))) (q (q (w 0x237e022828c8cdb 0x1eca470c0eb1095 0xad43c448b19162 0x9f4451867491c7) (w 0x16f42d248a38482 0x239e074800891cb 0x1b14474c73f0d39 0x22ba476c35311d7)) (q (w 0x1cdc35c48ef872a 0x1144478c6ad0d73 0x23d631187c291e7 0x22bc160838f097d) (w 0x139247bc5c70a1a 0x16f42f648f98dc2 0x23f631487c291f7 0xb04457838f0989)))))) (q (q (q (q (q (w 0x23e247fc7c50f7e 0x18ac3e148f98c7a 0x1b8c35849018f72 0x19da482c4e51207) (w 0x1ca435048239046 0x1ff41d687e2920f 0x1edc1d687c09213 0x243627c84e49217)) (q (w 0x1ed4074849d0f6d 0x2ca460c8c11162 0x40605083e50202 0x23463da88d10f65) (w 0x922112c2250165 0x18fc383490f840e 0x1fdc23487e08e0f 0x1cfc37647818f02))) (q (q (w 0x15e441385e29223 0xa640bf827e9227 0x9d40958272922b 0x9d6394871284e7) (w 0x9c239fc73f0e1d 0x8248bc129025a 0x1cdc33a491985ba 0x1c8c2f1491b8e22)) (q (w 0x14cc27c8912923b 0x235c39249138c36 0x177448fc6010e4b 0x248e397862e9243) (w 0x195609380010caa 0x177a492c1790302 0x1cdc38849278b62 0x24ae39f87229253)))) (q (q (q (w 0x1b7a496c17f0379 0xba36fc7110e6e 0x7ac122492f8602 0x18c431780009263) (w 0x18c646b87028c5f 0x6f2499c5af0b35 0x192c33280cb0102 0x19cc33b86450c7a)) (q (w 0x187c12c8419047e 0x20e42f140818172 0x1cdc331464b847e 0x8fa41cc6810cef) (w 0x190c3434935826e 0x1a1e2d786048c87 0x1cca49bc13709cd 0x1dc08249399086))) (q (q (w 0x24f641581ba9277 0x12d625a882d0bc5 0x160248ec4f91239 0x178a49fc37f03aa) (w 0x216434e494189f2 0x183a42cc5810d3b 0x11ec46949438b5a 0x17324a2c45d11a7)) (q (w 0x19dc388494787c2 0x252638486f28e23 0x2536294894b8d06 0x253e30a822d0c1d) (w 0x1854307822d0b99 0x254e0fb827c92a3 0x9fa4aac17f0a4d 0x255e0bf85271296))))) (q (q (q (q (w 0x19d44acc7370ddd 0x9fc4a5852492b7 0x257626585289297 0x1c4e38987290de1) (w 0x9ea4afc5970a46 0x20ac0dc49618c86 0x19de33b86ee9057 0x18524b1c1370475)) (q (w 0x13e425a496587c6 0x16b42ef44b586fe 0x1a6e397869a92cf 0x181a4b4c61b1281) (w 0x29c45e496b8a66 0x15843d9496d88ba 0x25c63da84a112df 0xb041c288c106cd))) (q (q (w 0x22cc4b6847308ea 0x12743db84a10f66 0x13dc2f648c18f6a 0x207c2c087c312e7) (w 0x1984322870112eb 0x1e7c1ed817f036a 0x12ec077881508ba 0x1efc3dd82c1097a)) (q (w 0xe141c0838b020a 0x15a42b288b706d2 0x230403b83670ab6 0x22cc098861f0c36) (w 0x12743db84a10f66 0x23064b887bd0f6a 0x22fa4bbc5d10b49 0x1ed424e87b7003e)))) (q (q (q (w 0x14cc3e248c19182 0x25ee12c87c292f3 0xa6429886150f89 0x25f613f8527051e) (w 0x198c31d86810dde 0x1efc40a817f036a 0x1e7c2ad8569116e 0x1164077811d0ef2)) (q (w 0x4c430f810501c6 0x1edc25087b31166 0x25c43de87b5093a 0x54a4b8c8c1060e) (w 0x25c24bfc5690aca 0x1ed425087b306c6 0x109416048c19182 0x25c6204840305a2))) (q (q (w 0x24053835f0811 0xb8a4c0c8c1008e 0x2616201898385e6 0x22fc3db49878812) (w 0x26043d98989893e 0x262e215881c9303 0xf6425f8357080d 0x262c4b882c107ae)) (q (w 0x1694115827686af 0x45c07982090492 0xc5c26283cd09a6 0x52c0028003062a) (w 0x10b421788570282 0xf5c21582c1066e 0x230400f84070812 0x116c3db498d9302))))))) (q (q (q (q (q (q (w 0x263a4c8c49f131f 0x26343dc898f892e 0x7c20489910f66 0x207a4c6c8c11302) (w 0x6d43e1866b0e1a 0x1e7c091817f086a 0x1edc08280ef01c6 0xe0c3dc8815092e)) (q (w 0x1efc3de82c11176 0x156c2b083691102 0x187c30d834706ce 0x1eec00d898d0262) (w 0xf5c0a287890296 0x230400f84070812 0x14a41a584e68e1b 0x18ec31e86ef0dc2))) (q (q (w 0x5fc0de86630cca 0x207a1a5c61f0996 0x1efc1bb8815127a 0x17c1a587bd0aae) (w 0x1d3c3e187c10f3e 0x47421683bf01de 0x127c3dc87b7020a 0x1e2438687b30936)) (q (w 0x51420384090f76 0x186c00d801f0296 0xd2e46081310c3e 0x2622377c5330afd) (w 0x1ca4370470d8696 0x26361a588be927b 0x294426c84d029d 0x26463d988b100f2)))) (q (q (q (w 0x5fc0da882509c9 0x1efc3de881509f2 0x156c2b48561116e 0x1e7c4c88105023a) (w 0x10b43dd87c311c2 0x102420182c305b6 0x1ecc1a581310c3e 0x125c3dc88c10e1a)) (q (w 0xa0a412c98d0f6e 0x20540bf81b51072 0x156c2b087bf0f7a 0x53c0b0824903d6) (w 0x1ecc098861f0f12 0x41408e88e10f3e 0xd2c41280a71162 0x1edc24b87b90e1a))) (q (q (w 0x84c124434b931a 0x1ecc2b4834a904b 0x1c343d985650e1a 0x1ecc1c288ba8697) (w 0x22ee23a82c08e1b 0x1de24c6c47508b9 0x100c46049918532 0xd1c38688c1084a)) (q (w 0x265600f84089327 0x22fa4cbc3df0581 0x125c4ccc7b7132a 0x264e46089930f72) (w 0xd2c4cdc56902a5 0x7c1b3499d8aca 0x264c4ce899f8036 0x1ecc24f89989327))))) (q (q (q (q (w 0x22c24c9c8c11326 0x101a458c7b300ee 0x1ecc4bf8999803e 0xedc21287b7093e) (w 0x25fe4c9834b1182 0x1c342b2899f1335 0x266e4bf834b0f66 0x266a4cec2d7080d)) (q (w 0x184c3e249899312 0x9f42d685af051e 0x18ec39186810bbe 0x8ec33986750c8a) (w 0x11d4077879f03ee 0x1d843e182c104b2 0x102c217842d0856 0x1e34098861f0c36))) (q (q (w 0xefc3e0897f0696 0x264c4cd849f0f6e 0x262400f84071182 0x1c442ce46739182) (w 0x2054265817f036a 0x1efc3dd87bd0706 0x15942b088b70582 0x267c440855b0ad2)) (q (w 0x1ecc1d281310c3e 0x1e340fb849b076e 0x1edc1df87c10696 0x264c33987b9092e) (w 0x3bc3cf497f9182 0x125c3db897f1313 0x1edc45f86730f72 0x19ce33987b9092e)))) (q (q (q (w 0x16b42d785ed0f85 0x1d3c1bb888292ff 0x1f0c25f8091111a 0x1efc2fa87b9007e) (w 0x126c24f87bd0646 0x7042b1855d02c2 0xbcc17882f705ea 0x54c0a887b30576)) (q (w 0x13cc1af87bb05c6 0xb0c339834b0262 0x3a43db4153803e 0x10c3d98009093e) (w 0x19cc00f815306c2 0x54e4c086728087 0x101a1b0c12d03d1 0x19cc4608995111e))) (q (q (w 0x19ca279c1530086 0x23040a98995131e 0x138c28f857a911f 0x198436e8705036a) (w 0x1c9c28fc6450c7a 0x13e440a89690e46 0x1d843e1809104b2 0xd5c217842d0676)) (q (w 0x102c0af888f0f72 0x1eec0a687bf0f7a 0x15a42ad8561080e 0xd1c2798565116e) (w 0x2304098861f0c36 0x10c339834b0f1a 0x10e0a980170036 0x19cc460845b1329)))))) (q (q (q (q (q (w 0x1ecc24f87b702a6 0x1bb44be40438086 0xb020a6c61f0cfe 0x12fa0a9c3e10602) (w 0x22fc010815306b2 0x184c1af84091166 0x18fc341827f051e 0xc94379845b08b2)) (q (w 0x14c419c85270646 0x11c18380430c3e 0xd64191434b8f7a 0x22fa1acc047066a) (w 0x10c19281530042 0x10243da4153808e 0x3cc24e80a709e7 0x54c30746738f6e))) (q (q (w 0x11644598359097e 0x1ed425087b3062a 0x11c339845b0812 0x11c1af832282a7) (w 0x69c2c787be86b3 0xaa43dd883109ee 0x102c3e187230bb6 0x19142d6822d05c2)) (q (w 0x185445f84bf085a 0x1ee43da814d0c1e 0x1ecc193849b0942 0xd6419b833506be) (w 0x186c3de834b02a6 0x1de43cf8047060e 0x1ecc24f87b682a7 0xb0218bc3170632)))) (q (q (q (w 0x100c1a5c4250856 0x116c3dc87b506b3 0x1ecc190849b0942 0xd5c3dc46ed808e) (w 0x1edc24e84970f6a 0xc5e18b86ed063a 0xc5c02385690645 0xd5e0d382a8863b)) (q (w 0x183c30a822d0392 0x1e2418e83370672 0x10c0a9817502fe 0x54e3cf83170f7a) (w 0x964376c24d0f19 0xddc489488f84a2 0x6f426d85289183 0x1c8c33186f30bc6))) (q (q (w 0x1a0c322863b0c7e 0x5fc13f814d0d02 0x1efc2ae878900be 0x1eec3a7888f1182) (w 0x102c08e87610f86 0x1024217842d05c2 0x1ed445f84bf098a 0x126c250845b0f72)) (q (w 0x187c30d87b3064e 0x1ef402383070086 0xcd419b8299062e 0xc541af86729183) (w 0x1de43cf80471182 0x1efa1afc1530f8a 0x1bcc29385330ab6 0x5fc13f86830c7e))))) (q (q (q (q (w 0xd7c191831d0f12 0x1de40a987c50532 0x1ef402383070c3e 0x10220a9c79f062e) (w 0x45c262431d85ba 0xcdc19a87b906bf 0x38c3db8325092e 0xc9a339c317008e)) (q (w 0x147a460c04701de 0x1e343918727026e 0x93427c8969102a 0x156c0b687bb0f7e) (w 0x223c2b288b70ad2 0x24643b087c30066 0x102c217842d023a 0x1ee425f84c511c2))) (q (q (w 0xaec19b83350f6a 0x1edc192849d092e 0x54c460834701de 0x186c18b87bd0ce6) (w 0x54e02380430c3e 0x6d218bc0a701e5 0x964040823f1046 0xb02040c0b90c3e)) (q (w 0xd8c0a9451f887a 0x20609b808086c7 0x125c3db83c11161 0x208e09482768ce7) (w 0x16b42d7860f0f89 0x1edc22d84089183 0x1ecc25087b5093e 0x7445f491386c6)))) (q (q (q (w 0x127c3db81531226 0x101a0a9c3630f66 0x12f408243638696 0x177c495859a9227) (w 0x1e343e281f70b5e 0xaa44a3824d0c26 0xcc094812b02da 0x3bc010888f0f3e)) (q (w 0x54c021861b12da 0x1f0c3b0840b0f82 0x244c2628117023a 0x1e7a489c2bb074a) (w 0x40c262492b82fe 0x101c217842d1226 0x13524bec3bf06c6 0x1ef44c0c52f0abe))) (q (q (w 0x177a4c7c17502fe 0x198432287231182 0x1e2440a898f0372 0x3bc03a888f0f3e) (w 0x10c30f861b12da 0x1efc02c87c102a6 0x25f41c7833f0722 0x1d8420583bf1226)) (q (w 0x101c21687c3085e 0x1e32460c40906c6 0x17cc12687c30102 0xcc1ed816d02e2) (w 0xe14386874f0ec2 0x5fc08384bd0236 0x1e7c0828367011e 0x1ef407780770042)))))))) (q (q (q (q (q (q (q (w 0x22dc2b0896d0f76 0x12843d9845d0aca 0x54c02188c10f6a 0xe0c06681228103) (w 0x41416080e31232 0x22c41b3888112da 0x126c1db83c10f66 0x22cc3dc8409080e)) (q (w 0x2060a980430102 0x23e1b3838106c5 0x13e44b4884109c5 0x1d843e18259026e) (w 0x10bc216878d0996 0x93c3df87bd0816 0x1eec2ad8561097e 0xf0c38687c10aca))) (q (q (w 0x22c402180a90776 0x1ee404780790f12 0x54c24e87b5092e 0x2043db849f0f66) (w 0x1edc24e87b50812 0xf6416040818102 0x20419e84091102 0x22140378814811f)) (q (w 0x1d843e187c5111e 0xd2c217842d090a 0x1ef420586730f72 0x158420484070f7e) (w 0x15943dd85690ab6 0x10c3d9808f06ce 0xd8a047c08102a6 0x127c3dc87b708ea)))) (q (q (q (w 0x23e040808f0936 0xd9c066c0e91161 0x1ecc3db84730e1a 0x1ed445984a1093a) (w 0x2060a98081011e 0x17b42fa822b0b9d 0xb5425087b2811f 0xbcc20188bf0f6a)) (q (w 0x11d416084570102 0x14921b1c7b708e6 0x1bcc2bd81b509b6 0x18ec31f87010cc6) (w 0x19fc34086830c8a 0x186c14c853304fe 0xaa21c1c17f0c3e 0x184c2d2854f0446))) (q (q (w 0xe0c3e285bd0c1e 0x1efc3de84d3102a 0x15a42ad85610f76 0x111c16f879f0ef2) (w 0x3bc07187b3116e 0x128408d811d12da 0xff416087b50796 0x117405382f307ae)) (q (w 0x54c1b184c5097e 0x117216fc7b70102 0x11cc45d436382a6 0x138428e857a8c77) (w 0x18f436e814d0e0a 0x5fc39187270c8a 0x1e7c27c8969102a 0x158447087bf0f7a))))) (q (q (q (q (w 0x1d843e1888f0ab6 0x474205842d0ef2 0x131425f81170236 0xb7416180430c36) (w 0x1eec2b487890102 0x1ed424f87b30aca 0x1eca0a6c2df093a 0x20416f849f06ca)) (q (w 0x1de440a838286cb 0x4743df87bd0f3e 0x156c2b088e101fe 0x22bc3e28365020a) (w 0xb743c487bb029a 0x1ed42b485651316 0xb7c24f849d0f66 0x10642ef414d8102))) (q (q (w 0x79c09481e485bf 0x205430d897483cb 0x5341ad808083cf 0x187c4a5435b8f66) (w 0x165c27b897e86cb 0x191436e870f09c2 0x7240e5857f0e02 0xa64299836502ea)) (q (w 0xd9626580430c36 0xaa40d381a10391 0x1f143078615045a 0x10c3de856b06ca) (w 0x1efc3dd87790f3e 0x191438081e68087 0x6e430a86610b9e 0x63402f812d0342)))) (q (q (q (w 0x14bc3c4881502ea 0x1d3c3df80430ac6 0xb0419f8391071e 0xff41db87c109aa) (w 0x1eec1b183a5077e 0x3bc071801d05c2 0x54c30f80ed117e 0x53417883690586)) (q (w 0x127c3db83470102 0x10e1ad84a10f6a 0x127c3d9835d0209 0x12ec16084730f6e) (w 0x5341788043067a 0xb7445f40438102 0x126c3d984970f6e 0x10c45980810f72))) (q (q (w 0x1eec26587bc8087 0x5360b3826e8103 0x14520a9c5ad0bd9 0x6362f685f102de) (w 0x22e20f3c9490a4d 0x231c335435b870a 0xd8e0b0814e86bb 0x2941b2c84d049d)) (q (w 0x4491868e8707 0x158c26943b78572 0x195230dc56708e7 0x174231ec1ed03ea) (w 0xb0231fc60b045a 0x8241274645872a 0x131c19e84c28cc3 0x131417c84c28cd7)))))) (q (q (q (q (q (w 0x19fe1f0860e8ce7 0x1a3e1c785850582 0x1f1236ec5110bd9 0xafc24947058c4e) (w 0xdfc25944918922 0x1c3e367870a8927 0x101a393c3bf0805 0xf8c2d148418852)) (q (w 0x17b40b785f0910b 0x7f60fe8126911f 0x22ce19e83430121 0x92245cc2090b55) (w 0x16bc42342018402 0x230641e84ae9177 0x113c463c6b90e81 0xc3c1db49138c42))) (q (q (w 0x10b420143098612 0x117402383229233 0x252e0d6812e9247 0x17c4447860f0452) (w 0x89c2cf85cc92d3 0x130c08f83a092eb 0x25f615f82bd097e 0x148a2aac3410aa9)) (q (w 0xbdc018498b8a66 0x12ca00cc16d0032 0xeda46ac3f911aa 0x4ea4c7c3af074e) (w 0x10e4160413b89fa 0x10dc28f44fd887e 0x19161c786448a3f 0x1bce37987090d79)))) (q (q (q (w 0xc344c9c529089e 0x89c116828c9337 0x108441785e29343 0x5401849a389f2) (w 0x1022018c0970126 0x1d0431049a585b6 0x114445084ae8e83 0x165c3678716934f)) (q (w 0x20cc35f49a98d7e 0x26ae08c81049067 0x1692387c70f0d99 0xdf42bc49ad8412) (w 0x21ac11e44fb89f6 0x12cc475834e90d7 0x1d163a2862091d7 0x15e2351c6a30e12))) (q (q (w 0xdbc25949af86e6 0x26ce23888c09363 0x1cd439bc7370e81 0x23024dac6010e6b) (w 0x1a6415c49b788c2 0x26e60f0812e8d33 0x1cf639e883b0959 0x130a359c6cf0d65)) (q (w 0x190c3a4483b8236 0x18024ddc6210506 0x1a3433d49bd8e66 0x26fe08381048cf7) (w 0x1b34367873b0c0d 0x205c34e85788d9b 0x10b40c6473b86e6 0x270e21684be9383))))) (q (q (q (q (w 0x16ea4e2c8a10961 0xcfc25f421b8436 0xf6c0c649c78682 0x216e42d86209393) (w 0x16924e5c4f909c1 0x184a4e6c5c10406 0x1a4c15c496992d2 0x1a0639b86808d27)) (q (w 0xa14107473784fe 0x273e28385ec850b 0x183a4e8c3db0bd9 0x17a412449d38b7a) (w 0xc6618c898c93ab 0x130a4c6c1650a29 0x1a5c15c49d7822e 0x16ac11385d08d2f))) (q (q (w 0x66c43149d98b46 0x139c0ab850490c7 0x1cf4310415789c2 0xebc1d383088e7b) (w 0x23b647684b2875f 0x9f235fc6cf0d7d 0x11ec30746818d02 0x2776212840293b7)) (q (w 0x183a370c9070dc1 0x277e2e189078902 0x11424f0c83d0961 0x131a463c621118e) (w 0x183a4f1c4c507be 0xb241a749e5915e 0x205e164881693cf 0x93a4f4c0410209)))) (q (q (q (w 0x504127436386c6 0x896051822493d7 0x20c231fc3e30c7d 0x18a428048318c52) (w 0x124e31684928a03 0x1cea4bec48312f9 0x21d43be473b8c5a 0x21d615888a28efb)) (q (w 0x1a3a451c49911a9 0x126c47544b7896e 0x235624b89b68d1f 0x2362475c497134d) (w 0x18ac4d148d98086 0x234602188d09347 0x225ac62d0969 0x18dc00046358c6a))) (q (q (w 0x4e32380128003 0x49a31bc657024d 0x197c0ce41278cb2 0x87e338821e833b) (w 0xae215bc689056d 0x1a5415c46478d22 0x18863a486208573 0x67210fc729043d)) (q (w 0x1b3c327419d8e12 0x192634686488c9f 0x1942326c68d0c99 0x1a3400946518d1a) (w 0x195e39786d28027 0x191a15bc72f056d 0x1c8436a46478e62 0x197e39086928cb3))))))) (q (q (q (q (q (q (w 0x18da338c6ff0dad 0x1bfc15c46378dfe 0x194e36186528573 0x1a5a31ac6c30c69) (w 0x1a2c32e46898d86 0x634580008cbb 0x2452345c3db12e9 0x18ac3be468d8566)) (q (w 0x1a4e314881e8d23 0x235225bc395096d 0x68409746958c4e 0x1b0e18689e68d2f) (w 0x168a367c6b90d3d 0x24e430146d389a6 0x1b5e00d824e8dab 0x1bfe1e480a90b49))) (q (q (w 0x63a176c2ed1089 0x141b24709808a 0x1ca63ff85e28e43 0x2212397c8cf06a9) (w 0xf6c2d5473187b2 0x23c422a47498b4a 0x184c0d685528efb 0x114a442c907103f)) (q (w 0x11a430388a5914a 0x16fc4e748d58532 0x245642d8578920f 0x1b6a46fc8df031d) (w 0x1a8c1a849398002 0xe4408f84c48d47 0x18c43014975890e 0xe942d346318afe)))) (q (q (q (w 0x3ca4dbc1eb134f 0x20cc22949cf800a 0x27b6170800893cf 0x10224f7c3c30811) (w 0x10dc48349f185c2 0x165c13a86a0920f 0x174166835293e7 0xece1d98308859b)) (q (w 0xfda4fac6cf089d 0x11424fbc45111e2 0x1c2a4fcc7170d7e 0x1c2e2bc844f0d7e) (w 0x138422786bf0dc9 0x18024fdc30d0592 0x235c22785970a3a 0x27fe44d835493fb))) (q (q (w 0x1ba2500c0b907ed 0x437546e98d12 0x148c4a486b08dd7 0xc3416484cb07ea) (w 0x19c0824a03875a 0x281e0238008940b 0x2112504c11b0209 0x15e2505c53d0a76)) (q (w 0x16244e84a0d8a66 0x4ba508c923141f 0x207c3074a138452 0x183a50ac5c7103f) (w 0xe942014a178b8e 0x1c8605487209433 0x113a50dc2750d75 0x7420449a99352))))) (q (q (q (q (w 0x244e1868912943b 0x140a50fc3730e79 0x1234160415d82ba 0xee42014a218916) (w 0x1bf631c86fc9447 0x19fa347c30d0d1d 0x77c097467f87be 0x19fc4a84a2583c2)) (q (w 0x28a62998600944f 0x101a515c3a508a1 0x86c2f14a2d8586 0x170c1dc85a28437) (w 0x86e10d85da945f 0xd3a518c5c50b49 0x2519c32f0656 0xd4c1a78039001a))) (q (q (w 0x2741da86a90003 0x177a006c3f507f2 0x7ea0aec5db02ba 0xe418941fb846a) (w 0x218a189c353069e 0x13e42bc85810666 0xccc1958522876b 0x1aa60a5824e8667)) (q (w 0x101a431c87d0491 0x29c1e54a3585c2 0x28de15f83190797 0x131251cc0a50491) (w 0xb241fa4a3b8c8a 0x14ee29d8578947b 0x28fe51d84250985 0x7ac520c3a50b35)))) (q (q (q (w 0x29161e589229487 0x4ba523c209048d 0xddc3494a498542 0xc4c34d86329497) (w 0x1a6e16c84068627 0x11c414c86cd0961 0x29362a4860e8d9b 0x93c12682210425)) (q (w 0xb02528c14b149f 0xb02529c431084e 0x23a52ac4430876 0xcf440c4a5787c6) (w 0x1434047481987be 0xf2c22e4a59857a 0x24c612889308797 0x296e2a382a10c29))) (q (q (w 0x29762e4829d0c25 0x297e14680a50421 0x29863a182750b2d 0x81c1274a638996) (w 0x299e13185f094cb 0x1852534c22d0b9d 0x29b62a38a6b854e 0x17d2537c267025d)) (q (w 0x29ce2858a7184ce 0x173a53ac1670be9 0x12fa53bc5150256 0xea41d94a7986d2) (w 0x12bc45084528767 0x28f61d68a3c9143 0x299a4eac9d50b49 0x61c1464a678b82)))))) (q (q (q (q (q (w 0xf142d54a7b8412 0x29fe46989d294fb 0x1534540c1df0b1d 0x2a0e0d686128a9b) (w 0x2a161a0833908b9 0x1bd2543c47d13a5 0x2a145294a899132 0xdcc5064a8b877e)) (q (w 0x170410285a6941b 0x294c5458a86951b 0x2a2e2a58610950f 0x2a3e160854913a5) (w 0x168a548c3bd11a6 0x5ac28a46ff8dfe 0x2a5618a83ca9527 0x2a5e16184cb09c1))) (q (q (w 0x63254cc2dd080d 0x214254dc2bd0b8e 0x280254ec3e307b6 0x28541604a01882a) (w 0x2a5615f8a94942b 0x285e4698a170581 0x12ba16dc2db080d 0xe94204482d905a)) (q (w 0x2a8615e848e953f 0x4d627f813509c5 0x2a8e344871d0b71 0x100a10ec21d07a6) (w 0x16fc2d14aa58786 0x1802554c3b9154f 0x1bfa10ec607043a 0x134c3984aab89a6)))) (q (q (q (w 0xaec15f8444955b 0x20de41b85e2888b 0x1c72557c5090bd9 0xf5c1e6471d8d12) (w 0x269605389a49563 0x2ace15f854912a1 0x160255ac2bf0aa5 0xeb41fb4ab78e1e)) (q (w 0x2aee1d683f49573 0x247255ec4f90b01 0x23c41fd491d906a 0x190413f4abf889e) (w 0x10b423a83ca8c83 0x18242f64ac18a3e 0x2b162e485f09587 0x17b2563c3e30581))) (q (q (w 0x22ba564c60f1032 0x2b2e26384c5087a 0x2b3618689f50d85 0x8fa567c6a50de9) (w 0xf5c4914ad18cf6 0x2b561c0851e95a7 0x173a56bc37f0d99 0x18743184ad987c2)) (q (w 0x16dc2da8a0a8c63 0x2b6e06e80089417 0x181a56ec42f080d 0x120c1604adf8532) (w 0x118c4754ae1890e 0xf841eb85a295c7 0x2b9e1eb83c895cb 0x23ca574c2230c25))))) (q (q (q (q (w 0x1172479cabb075a 0x1cbc51e4aeb814e 0x1df451e472f8592 0x23c41fa477d875a) (w 0x13e439448f188aa 0x86e38e821a8e53 0x23a425086c30019 0xc0c018471d8d56)) (q (w 0x1852018c09702e2 0xa32576c1a70352 0x5b40194aef814a 0x1ac1b34af181a2) (w 0x295c2f64af385ba 0x23c53b818c94af 0x1b7e36f859694ef 0x16b42f94af589ce))) (q (q (w 0x165c48d823e8be7 0x17b42fa85ad04a2 0xd761ae81ba9237 0x20ae377817f1055) (w 0x101a57bc335073d 0x89c1074af99562 0x180a57dc5ab0b46 0xf044c34afd8a72)) (q (w 0x2bfe1df85aa8783 0xefc2d182270b55 0x65e0cb86549603 0xefc580820f0b55) (w 0x2c0e0a3824c9603 0x101a582c83904fd 0x2c1e16e831d07ae 0x149a584c83904f5)))) (q (q (q (w 0xb0c27346778cee 0x4ac0b088249617 0x1952412ca4f029e 0x4ce27281390266) (w 0x184c3088341091d 0x2c3e2d28287161b 0x17b2588c1f70b35 0x24a42cd4b138816)) (q (w 0x6d258bc1f7162b 0x7dc11d4b199196 0x2536265894c9637 0xbfc58ec2f5080d) (w 0x223c114826e963f 0x182c5344b218be2 0x100c00e898294d3 0x6c52749838812))) (q (q (w 0x2c240de4b23904a 0x2c962058a2c9613 0x180a593c5af0bb9 0xa4c13d47258e4a) (w 0x18520f6c2b103da 0x132c29242938a9e 0xbd41724b2982fe 0x124025865485cb)) (q (w 0x12e26585988093 0x14ba595c5bd1359 0x184419b8223050a 0x184a142c5450c1e) (w 0x17bc4448457050e 0xb0452982ff0dfe 0x16942d180a9050a 0x1842142cae50b7a))))))))) (q (q (q (q (q (q (q (q (w 0x88409785470542 0xa142f8888f1112 0x16f42d285a30152 0x2cb61648352850b) (w 0x6f2597c3770b01 0x10b43dc46678cce 0x238e471878c9663 0x1e2234ac6950f6d)) (q (w 0x11c4257496392c6 0x2cd60b385ee9667 0x125259bc6250af1 0x2ce625f84c701fe) (w 0x2cee2bc83730f65 0x18824d7c62d135d 0x2714229496192c2 0x271630f861d08c6))) (q (q (w 0x54259ec0750209 0xd420a8c1c90ace 0x2cfe30f84530d9e 0x2cfa5a0c41311d5) (w 0xc344e24b43861a 0x2d1e1ec83cc968b 0xf8c2e64b4988ae 0x2d3630a8b4b8c22)) (q (w 0x187418688a512d5 0x1c942ee48a58c3e 0x60c09747258c3a 0x2d460a2824e969f) (w 0x1c9629984f90e49 0x2d4e2d2874910f9 0x1d40044b558f82 0x1e240e489e916af)))) (q (q (q (w 0xaac10582b30226 0x2d66330824f0f3e 0xacc3cf8287049d 0x1c943df855d0f12) (w 0x17e45ac87c10b5e 0x6843e1828f0f76 0x2d0a5acc12f034e 0x1edc238837500be)) (q (w 0x3bc3bc874f0f72 0x41414f81190236 0x53c159801b0f3e 0x156c2ae87b30f12) (w 0x1f042d787250f7e 0x4bc5ac824316a6 0x1eec2fc825104ca 0x8a4147851b09a6))) (q (q (w 0x2cf432d429f8f86 0x245c15882af0226 0x17e414f88e30f1a 0x1184452429f8452) (w 0x46c07787b90f6e 0x157445b8b3d0f7e 0x212a48bc1b1051e 0x1e7c48b815100e2)) (q (w 0x4bc15881a1034e 0x9a413688e30f1a 0x27120a8c229053e 0x46c3a787b906ee) (w 0xc3459e81070232 0x3843db80090ef2 0x2bbc3df80ef01d6 0x238c0d8855d116e))))) (q (q (q (q (w 0xa7e3c682b10f3e 0xac43cf88e3169e 0xc343db49178f1a 0xb0c07787b90e76) (w 0x2459e80210236 0x71429984f901ce 0x22dc14f87bf0312 0x9b40b687c30aba)) (q (w 0x238c0d881510f76 0x7163c682b10f3e 0x1de42d784691241 0x1f0429984f90f6e) (w 0x2d4c3df80ef01c2 0x17e4128861d0aba 0x1f0c28d84d30f76 0xc341ba89c4853f))) (q (q (w 0x884135829e8e77 0x1e7c0a881c5122e 0x716471878d0562 0x1efa490c07116ad) (w 0x177427c8b438aba 0x132c2cc873f0e46 0x7ac10587c10b5e 0x1f0c3dd82510c3a)) (q (w 0x1e2412781c504d2 0x714532879f0566 0x2d66052824e96af 0x27e25adc4130f71) (w 0x1edc3bc859b08d2 0x198407780e10f82 0x14cc4de49f98c3e 0x118422887bf0d6e)))) (q (q (q (w 0xefc3c487b70aba 0x27e43cf8a4f0566 0x104c3da8403074a 0x26f630f861d0816) (w 0x41439281131321 0x1e242ae89210f7e 0x12c3e047258566 0x1cfc392879f0cc2)) (q (w 0x18744de85df0e46 0x1de456b874e8e4b 0x14cc08381130232 0x157449087bf020a) (w 0x19843cf82b30f12 0x187439285af0f82 0x286c22947258c3e 0x132c18684690b32))) (q (q (w 0x1f043db87790b5e 0x1e7c33080ef01c2 0x22c449087890566 0x33c08249bd8c3e) (w 0x1ed45aec40315af 0x1f043db83a5075a 0x2d7e33080ef13f2 0x1c94082811b0f71)) (q (w 0x2d5c12781eb137a 0x9440e282690f86 0x29c49041c58f76 0x90c5a94725820a) (w 0x16bc3e085d30bf2 0x2d5e39d87b8937b 0x26f4138822116a5 0x134c2fc85af0f82)))))) (q (q (q (q (q (w 0x174c0e281610a36 0x88414f879e937b 0x238c3c682710562 0xa7e2e981c502c2) (w 0x2bd616483ad15e9 0x46c51f898b0f7d 0x118438a87b91292 0x187c4d4859708be)) (q (w 0x10244ca898496c3 0x1ed45b083a5130b 0x4c43dd84cb15ea 0x1d3a57ac30d068e) (w 0x46408d877916ae 0x2d525b0c1070226 0xa7c12185d315ea 0x146c26989bd038a))) (q (q (w 0x20b42ef4af58bf2 0x100c23487b50826 0x46c06787790f72 0x187c30e81070226) (w 0x1e40a7482d84a2 0x21125b1c1051276 0x181427f837b0536 0x1b1439985dd0962)) (q (w 0x1adc20f841b0ffe 0x11a422888eb0d76 0x1de43a787b9074a 0x44c08c811b105a) (w 0x2bd43d98b63020e 0x654128861f0c3a 0xa7c0b08261025e 0xa6e3dd89bd038a)))) (q (q (q (w 0x2415981450f11 0x3a407780ed0f3e 0x13fe20987b486f7 0xa7c14d837b0f6d) (w 0x43439d429b838a 0x9a41358916853f 0x7140b0829b0f86 0xacc3cf415182a2)) (q (w 0x51c0a5878911c2 0x524158865a838b 0x5260e288e30f1a 0x15943d941c582a2) (w 0x20b6436879e8537 0xacc48bc5670f11 0x1cec3db80ef0f3e 0x41c08c874f0536))) (q (q (w 0x46c3dc81130ef2 0xeb43da429b82a2 0x27e458f87b70e77 0x13d42ac851901de) (w 0x1f042d7824f03d6 0x238228cc7c30cc2 0x198426b8519003a 0x71428d826904ca)) (q (w 0x1d432d415182a2 0x5463cf815111c6 0x1e343c48b591241 0x7140a882b10566) (w 0x2d7a0a8c29b020a 0x1f042d7824f03d6 0x1e24159879f0cc2 0x71647182690f86))))) (q (q (q (q (w 0x1ee420384ff0969 0x46408d80cf0e9e 0x155c08287bf020e 0x1edc00f877908d2) (w 0x3bc47080e10f76 0x1f0c12881c50292 0x1e24159879f04d2 0x7160a887bd11c6)) (q (w 0x13ca14dc01b11c1 0x1edc00e83a5075a 0x1f0407788e113f2 0x16bc12781eb0cc2) (w 0x71414d86610f82 0xacc134879f0f86 0x1ed20e2c78911c6 0x71225ac7bb0592))) (q (q (w 0x5460a887bd0ac6 0xa320e2c5630f79 0x2d2c52d44f38452 0xa3410482a10a8e) (w 0x1e7c09781870542 0xacc130826904ca 0x1f142b1878911c6 0x464502451982a2)) (q (w 0x2bd62d587c0937b 0xeb45a04b4b874a 0x212435e4b418c3a 0x2d961508a5e96bf) (w 0x17325b3c3d90791 0x15943dd496592ca 0x177418684f90f66 0x1cfc35f872308aa)))) (q (q (q (w 0x152c2cd87bf0e2e 0xf8c3da8615075a 0x1a2c2e689470806 0x1f0430f861d0b5a) (w 0x2d0239fc7c303d6 0x100c3dc87b5021a 0x2da622f83df0902 0x46c27e802901a9)) (q (w 0x153c5b4848f0582 0x184c30881011692 0x9943e1812f0e7e 0x1f14128821104d2) (w 0x1f0428c87bd02a2 0x26f43a787790f6e 0xd042ae85528053 0x222c3098611031e))) (q (q (w 0x154c2ae818e81ab 0xafc1f18615034a 0x2d3c471410181aa 0x4042e6826904da) (w 0x384014828d01aa 0x238407580ef01ce 0xa628c81510f8a 0x8ac14680eb01a9)) (q (w 0x5443e280290442 0x1d40e440298a32 0x58447188e10512 0xa84097816704ca) (w 0x5443e280290452 0x41c08d8b568053 0x1d3c0d88b3d116e 0x101c1e44211937a))))))) (q (q (q (q (q (q (w 0x41445c8749019e 0x52400f801b09a6 0x84447182090cc2 0x39c07087b70ef2) (w 0x1ef401488e101de 0x2a0c30740298a32 0x1cfe34584570423 0x1ed42ee8413105d)) (q (w 0x1cfc2d184030b5a 0x3a41bd8a4f049e 0x1d3c3dc87b706ee 0x46408d80cf16c2) (w 0x94430f861d020e 0x14643de81510f8a 0x994097861b116e 0x15743df84f904c2))) (q (q (w 0xacc3c485670f76 0xac43c682690f86 0x2d620a8c0290f3e 0x2cf40828009038e) (w 0xacc3c4815113d2 0xa43cf82b10f1a 0x13d42af84d68053 0xdee11084f282a3)) (q (w 0x13ce0b381610391 0x1f3a28cc9650b95 0x1e1a2e5c37506fe 0x260a39fc46108c6) (w 0x2b5c203478793e2 0x24127801f0036 0x1f3e02280e70516 0x44c5ae83bf01e5)))) (q (q (q (w 0x2d4459e80750426 0xd92417c261000a 0x29412789658292 0x10b413b4a838012) (w 0x15a41714b4f8246 0x100c1798a83028e 0x29412780a70812 0x186c2d24a838012)) (q (w 0x235618688d496af 0x4745a7822b16ad 0x2d8612181610052 0x1ee25b4c61d15c5) (w 0xf5c1e68b6916c2 0x1de41d281070816 0x16f413b4b618f6e 0x132459c85a50456))) (q (q (w 0x12fa59cc02909ce 0x1b9435f88d908be 0x98c09748d99672 0x24421081d90f86) (w 0x23643dc812316d2 0xaec15e82f1079a 0x101c161801905c6 0x1de43db87bb16c2)) (q (w 0x37c00380290ec2 0x41408380ed007a 0x5840988a830082 0x25940a38987074a) (w 0x90c4b285690486 0x236658f85ec8033 0x7640918b4f1382 0x261c2cf8277025e))))) (q (q (q (q (w 0x7242b3855d0ad2 0x293c110882d09e6 0x37c0828019049e 0x2a0c0038041008a) (w 0xdd447640198052 0x93a476c61f0c3a 0x20b413b81450442 0x158c0c849658052)) (q (w 0x58441680750392 0x2a0e001812902ce 0x2ce600c896592ca 0x101c010843115e1) (w 0x6941d1885e96c3 0x15a45548191064e 0x7242ae85630c36 0x2aa4193885e96d7))) (q (q (w 0xe8c0d485630c36 0x3ec16c8b6b03d2 0x48c5b080ff01c6 0x3ee03a81050006) (w 0x3fe20185e90b45 0x3cc08b811501f5 0x15a430d80ff077e 0x1d452781050aba)) (q (w 0x2a0c59c882d028a 0xa400c8003000a 0x3ee158878c8033 0x118c3bb41e98f3e) (w 0x23a41a842b18f4e 0x1dde2b389868747 0x217e31c86db0999 0x261a541c30d069d)))) (q (q (q (w 0x640f44aa98786 0x2dae49081049673 0x2dbe59c8b6d81ce 0x2dc64ca801f15f1) (w 0x27125a2c3731689 0x47418687b906e6 0x1de43d987bd0f7e 0x1574083874f0f6e)) (q (w 0x15a41bd89c58316 0x2dbc59c80e101de 0x13cc2b489c496e7 0x3bc0148b7304de) (w 0x2dbc59c892101c2 0x2dce0ec812e938b 0x100c16c89c90799 0x9dc5b98b4f16c2))) (q (q (w 0x13cc0e485670aba 0x198412782210516 0x3844e28009028a 0xa449080eb01de) (w 0x2ce40738b6f1672 0x27264ff86bc938b 0xd3a4ffc44f0586 0x11541bb86bd1136)) (q (w 0xb0c5b0c7bf061a 0x1edc2ae88b7074a 0x1ef42168403080e 0x48c4258b5104e6) (w 0x1f40d880290c3e 0x3bc0c58189138a 0x2bc20c4cb390516 0x101c010818b8602)))))) (q (q (q (q (q (w 0x2ce4070818884e7 0x9ba0c4cb3916da 0x62449084f306f6 0xf32578c0291672) (w 0xb64201851513a2 0x2d3c13b85670aba 0x3bc070820904e6 0x2d440a2837b09e6)) (q (w 0x1f4578800900ea 0x6245b780eb138a 0x2ce407380291672 0x1ee457187788313) (w 0x41c205842d0f6e 0x7c08283a5080e 0x384004801b132a 0x9dc07580ef01ce))) (q (q (w 0x2ce430e816106f6 0x19c00449c58052 0xa1c59c49d180ca 0x2b8e0c488e3049e) (w 0x1dc00e8af90f0d 0x3ac07780090f0f 0x2714532866115e3 0x2be659c818911c6)) (q (w 0xe844fc858912fd 0x1f0430984bf0f8a 0xf341fe82bf07b6 0x3bc0f583a51692) (w 0x2416c82dd049e 0x238c3308a6501d6 0x11a448f85de92ff 0x1f043e187c50b5e)))) (q (q (q (w 0x247e30e87b70ef2 0x1cac3df87071495 0x16bc29885df0b1e 0x1eec3e187c5123e) (w 0x5bc3a787b30f82 0x2d3c4a3861302ce 0x246420584bd0972 0xb74170897f0806)) (q (w 0x3ac077800904e6 0x2be408280e1023a 0x299433082510c3a 0xa412782211672) (w 0x2714571818911c6 0x14c427d87be84e7 0xecc3de852f0aae 0x1c1c2298307061a))) (q (q (w 0x12bc36286cb0d6e 0x1f043dd846316d2 0x1edc3dc87790f66 0x102c26a861f0c3a) (w 0x2c20189f1063a 0xece2ab87be85bb 0x12c426583730f7a 0x1adc13a86c50b3a)) (q (w 0x1eec23184510d76 0x1ee43bc87b30f82 0x28d430f861d0f6e 0xe941e683d7160e) (w 0x3bc070800905ba 0x1984082810701d6 0x93c0f58b3914ca 0x9cc0c488e3138a))))) (q (q (q (q (w 0x27143308a6515e2 0x9ce0c488e31672 0xa2c0048995049d 0x2ce216ec0e701d6) (w 0x14b42d244d581ce 0x9dc096822b031e 0x61c269452d8052 0x14b413189d5025e)) (q (w 0x7c20383d7079a 0x24127814b02c2 0x135407580ef0516 0x2ce4471827305ba) (w 0x27d41aa42738312 0x11c43f642dd8c3e 0x134a26ac73f0efe 0x177e2ab852d8ab2))) (q (q (w 0x1cae261866b0929 0x184239fc61f13ed 0x2724229477f8b7a 0x2cf447147ed8c3e) (w 0x25fe0df837a923f 0xa324e2c3410aa5 0xac04a49c9853a 0x247e48f88e08057)) (q (w 0x1f024d3c5ad134d 0xeb456649d58b4e 0x187c3da87b70f82 0xaec15e849493eb) (w 0x135626a8780892b 0x1e0630889c50c25 0x77409f80690391 0xe441cb82c080d3)))) (q (q (q (w 0x22bc469848e827f 0x7761f18a21067a 0x17bc2f882ff1319 0x86419782ec931b) (w 0x18042bc819902b2 0x866312857b0c06 0x12c2176c2bf073d 0x13e42bd49c586e6)) (q (w 0xfd4467834e93ef 0x85404d81fa93f3 0x7ee286858e8137 0x77630881dd0c29) (w 0x1a8e24f830d0d45 0x292e2c785590a2d 0x2b8e2e4829d0c21 0x12fa578c2750b39))) (q (q (w 0xc342294af98c8a 0x2db61cc82c09673 0x13825b7c6e109c1 0x1417146df8dbe) (w 0x24525b9c3cd080e 0x184a48ac6250a66 0x5fc29242a5854a 0x2dde33481ba96eb)) (q (w 0xab25bcc5090581 0x1ee2155c2ab025a 0xa9c30c42ad8e0a 0x21243a247059442) (w 0xacc4f348498996 0x2dee01480d693cf 0x1d7e3ce84190ebd 0x825bec4190f85)))))))) (q (q (q (q (q (q (q (w 0x1da25bfc075028a 0x1fd23b4c4130832 0x1dce3b48773082a 0x1d963ec84210ec9) (w 0x6241338b7d0f69 0x2daa3ecc13d049a 0x8c00947f596b2 0xd4c18486a7016e)) (q (w 0x1d3c3db82c9167e 0x1b407487b30132 0x4145b180591242 0x1fd409881470f76) (w 0x131c261836908be 0x103c20a84170f72 0x187c20581890f6a 0x130c17d8ac68027))) (q (q (w 0x100a011c4c70cd6 0x8c2fa40998e4a 0x1f0c3dc80238be2 0x2643da8419082a) (w 0x102c3b087d90026 0x2a4109401381f6 0x1ef204cc2270b3e 0x1efc2348299114a)) (q (w 0x1edc3e28563116e 0x84c07685bd0aba 0x89c15982790012 0x9340a280a50313) (w 0x17c408b87790492 0x158c1e486d28b3f 0xc0c5bf800901da 0x293c28a82bd05ea)))) (q (q (q (w 0x99c12780a50aba 0x159c2cf82790bce 0xaf415f83a08cd7 0x295c04784bf0da7) (w 0xeb44f986c2811f 0x2912392c4cb0c3e 0x1f6625d83cb066a 0x1edc3ec888d097d)) (q (w 0x23c2fc85c70e4a 0x157445b87bf06ee 0x1f042b187bd0ad2 0x16b408e874f0566) (w 0x1ee42f685670f76 0x2b410f408f8f6a 0x1a64317863903e2 0xb3402d830b0c66))) (q (q (w 0x1ce44748353069e 0x18c430181d70e66 0x1efc16483770a66 0x158c2ae88b70f7a) (w 0xa64159861f0c3a 0x1eec04785bd0f8a 0x19ac2f685ad0ace 0x1d3c08b87790f6a)) (q (w 0x4bc0ca8251023a 0x1ee42cf826704c6 0x2b341d285aa811f 0x1edc3da861f13ea) (w 0x65647287c0815b 0x11a422a87c5075a 0x1b0c34f80ad0d72 0xddc45f87b7061a))))) (q (q (q (q (w 0x157445b87bd0f7e 0x5143dd861b0ac6 0x167c04781470486 0x45c08e87790e9e) (w 0x105420b87c30f72 0x102c3da8419081e 0x4c07d82b30c3e 0x2d843de408f8ec2)) (q (w 0x2b62b1855d116e 0x1edc3dc811d0e9e 0x243e180ed0842 0x26405481450be2) (w 0x92412682c3074a 0x23c00c84070806 0x187c13c840b0ec2 0x4e00980fb0566))) (q (q (w 0x663b987650fbd 0x23e3b184150f8d 0x15e20ebc227048d 0x4c41641f18e02) (w 0x28c44b401384f2 0x1ed210fcb7b020a 0x17d43e184131082 0xbc15d830305ee)) (q (w 0x102c126813d028a 0x17c427f87c2859b 0x8941ee83e70806 0x46408982cd01b2) (w 0x51410f82490816 0x7a43dc824d0492 0x9e441680290816 0x28449041e98026)))) (q (q (q (w 0x20b408d8a0916f6 0x4c13c840b03d2 0xaec27e889c8027 0x132c5af845483d3) (w 0x22da10fc61f061a 0xfc02b42258362 0xb361a584c680af 0x29a217bc11d0989)) (q (w 0x29c5a4430b87c6 0x167e2e189da89ff 0x1bba2a6c3930a99 0x188c34346318c4a) (w 0x1a1e312896a8cd7 0x1b0a377c49d1571 0x127c51e46c3893e 0x1ce631689c48e4b))) (q (q (w 0x28323b2c00514a1 0x18a442747738c5a 0x1f7e31188ba8fb3 0x287a3fac49f1335) (w 0x127c3be48418c5a 0x213e24e88f08efb 0x2cea44bc49d157d 0x12844fc48a58c5a)) (q (w 0x23c60678b4e9177 0x27ea4b5c4371581 0x6c4056499b8942 0x13ee31684fa815b) (w 0x2aea4e2c4991401 0x10c440e49db893a 0x1dde2b48776903b 0x210239cc49b0e71)))))) (q (q (q (q (q (w 0x127c48948418936 0x1b3631386cc9227 0x1cba479c49d11e5 0x1284566472f8942) (w 0x27e62508a0293eb 0x20aa417c003105d 0x10c056482b8c4a 0xed631483b4815b)) (q (w 0xd4a4fdc1a50aa5 0x1264164837500be 0x11c22c83248933 0x25de3a4897688b3) (w 0x2da2500c145149d 0x132c2714a03875a 0x273e00189ce941b 0x9e450fc55d1059))) (q (q (w 0x294616484e4947b 0x92400480a9130d 0x2941094a6984e6 0x84c002814e9573) (w 0x2afe17184069577 0x16aa560c1471319 0x89c55c4ac7814e 0x1df43e04ab98492)) (q (w 0xaac3db85bd061a 0x51408280fd117e 0x1ef42b387bb038e 0x29449042ab8ac6) (w 0x68459dc1c9159b 0x9341278267025e 0x1dda155c22d0556 0x9241268099028a)))) (q (q (q (w 0x4c15587b504e6 0x22dc13c882d01f6 0x2b0412642ab8566 0x1edc1d6821e967f) (w 0x90c2d288bf0f82 0x186c07d8131028a 0x1ed416485630f7a 0x20b42b387bb04e6)) (q (w 0x2d2615988b704f2 0x6845a48b3b049d 0x2cfc1318267025e 0x20b407d8a3d0556) (w 0x38c3db41a184f2 0xa6418687790557 0x190c4a482810a4e 0xe941fa86b50d62))) (q (q (w 0x84c3e285a30a66 0x72405281751116 0x93c16481eb159a 0x99c5a487b5025e) (w 0x187c59f827304c6 0x28f43df80fb0026 0x1eec30d82b3116e 0x20b42b187bd0ace)) (q (w 0x1b541404b3b84f2 0xdcc34742818c3a 0x45c07187b90f6e 0x14cc14082990ef2) (w 0x694109877f0f8a 0x72408380a502ea 0x4bc1648acd020a 0x98c13381eb0f6a))))) (q (q (q (q (w 0x1874126824f04e6 0x28f43df80fb0026 0x159c3dd82b3116e 0x9e441685630f7a) (w 0x68659d85ad0342 0x240c480df0ef1 0x20b407d8145014a 0x2d2c427418984f2)) (q (w 0x9cc3da82c90efa 0x1edc18681890492 0x2cec0d08145117e 0xacc45b80fb0026) (w 0x1ef42b387bb0c36 0x62613c882d0ac6 0x1ee41bb811d0e9d 0xb2430f8817069e))) (q (q (w 0x5144b2824c8343 0xa0607680e90012 0x22dc07d830d0f6e 0x20b42b187bd0566) (w 0xa0407d468f84f2 0x412140c279105a 0x248439188e90342 0x16ac2d680a51062)) (q (w 0x213c3e083a50b46 0x4c14087b70efa 0x1eec164861b0f86 0x22dc13c882d0ace) (w 0x183a0d0c68f0566 0x14cc20387c50972 0x2b42bc82c30a62 0x1af43a7870706ee)))) (q (q (q (w 0xc343dc8455023a 0x2643db877916d2 0xa0408380df074a 0x5140828a690eee) (w 0x9cc124824d038e 0x1ef427c81a10f6a 0x159c2b185690f76 0xacc30f861d116e)) (q (w 0x9e441680fb0026 0x28f43df81a18f86 0x42c3bc41898312 0x200427c88108503) (w 0xf641d084be8d1f 0x2236ac2bd057e 0x22823bbc24d028a 0xacc45b48a188c6))) (q (q (w 0x22da51ec37312cb 0x29a6159874f06ee 0x1b4566c87b0f71 0x28f651e886d14d2) (w 0x1f2a534c22d0bdd 0x21ea3aac75506ee 0x89c1244b3b80da 0x13e44074b498bde)) (q (w 0xf3c300480f8ffa 0x1c7446b83f507a2 0x14cc38087030d56 0xb243de87c50c62) (w 0x22dc2b185910efe 0x18740048145149e 0x4c15982790c3e 0x69c51e81cb01f6))))))) (q (q (q (q (q (q (w 0x180643681890352 0xa6423486870389 0x37c07687790f6e 0x22da38ec70311ae) (w 0x1f143bf87c10e4a 0x1aac076871d0f6e 0x69c00982b30e02 0x159c3dd86010352)) (q (w 0x3ec131812f10da 0x9cc3da818902ce 0x1ef43bf89788567 0x9e40e08563149e) (w 0x4bc0d481a710da 0x15fc0b380fb04c6 0x6240e58a3d0566 0x7045ac42b38c3a))) (q (q (w 0x3ec3e182b30c03 0x2cfa159c86d0312 0x1f0431887c50b7a 0x22ec47483ad0e02) (w 0x3ec00982c90d86 0x15b443681890396 0x2b02009c30d147a 0x9340a289870132)) (q (w 0x21b407d82790492 0x4c0e241898ada 0x25941a381890f6a 0x4e3db886d09b2) (w 0x3ec0098b030f75 0x143bb401390da 0x3ec00980ed117e 0x4e15987c310da)))) (q (q (q (w 0x68207dc30d08a9 0x14a2009c0130ba6 0x18744504189861a 0x9cc12441a18c3e) (w 0x187e4c387b48567 0x4e0098b4310d9 0x211238ec3db0805 0x8245a9425d84ba)) (q (w 0x152c28c8a8a90db 0x2286243834a8a33 0x6ba45dc4f9165d 0x90c146496580aa) (w 0x7fc09749798392 0x1d641bb87d0947b 0x20342d788088eb3 0x2b062b384d29517))) (q (q (w 0x29da3afc75f0f21 0x13e42ee479187c6 0x2ac057804894ef 0x922024c0f901ee) (w 0x265a057c141147a 0x3de201840905e6 0x1bba07cc3770c61 0x115c1e44b038832)) (q (w 0x2d3455a85cc88af 0x6c1264ab58f02 0xbec17c85f4967f 0x2d3e1d6899a9697) (w 0x19ae31187350cd5 0x1cd622889a70c09 0x1d1c41a86bf0e66 0x36164800c934f))))) (q (q (q (q (w 0x96420c80b90c95 0x2d4e1318a6e8c97 0x173e56c871d0b9d 0x169a38ec26f0be1) (w 0x19dc43b4ad9814e 0x166233bc01302fe 0x1c4e2658b750e26 0x1c440da4b5f83ee)) (q (w 0x16f42f747118b32 0x255e009895696c3 0x2d8e3e5830d0fc1 0x2dae00982b50f15) (w 0x4dc5ba895b0475 0x256e0fb82b50996 0x141419683d10dd1 0x16742cc82eb02b6))) (q (q (w 0x6d427184e70a52 0x10cc265817f12b6 0x24a433c89490dc6 0x4dc0fb823b0cea) (w 0x64c4b24505856a 0x19e631589e08ceb 0x1ba6086810b0e95 0x2c6a3a5c62b107d)) (q (w 0x19a41a8495b8026 0x2c6431049658372 0xbc417c88129633 0x4c31287449637) (w 0x6d401b819696f7 0x4c34040378376 0x7d60fa8240832f 0x1a0615685c91201)))) (q (q (q (w 0x8a588c3ad1621 0xc343fc40238882 0x2df61a983510592 0x1fe25c0c8150f7d) (w 0x6ec43b8797026e 0x78e0b381e28ff3 0x169a5c1c53316e9 0x46c4494b858412)) (q (w 0x208e09688229127 0x1a22320c64108a5 0xde429d4b8788d6 0x11bc23586988a77) (w 0x2e26436886688d7 0x2e1a4d8c41f1361 0x52c1264b8788de 0x95c12986389717))) (q (q (w 0x138a5c6c53d0c73 0x25242924b8f826e 0x2e4e23084b09723 0x1982532ca650011) (w 0x4c41a4b958036 0x14cc5c88b7a972f 0x16ac3a483c89723 0x181c29084529733)) (q (w 0x235c35c87348a43 0x18941bf8b928e6b 0x2e6e35c8a2a9727 0x147a5cec35b097d) (w 0x118c2284b9f8a92 0x29062d68a409743 0x2e8e51d84370985 0x4fa4a9c01312a5)))))) (q (q (w 0x2e9626184c50872 0x65a5d3c5bd0c25 0x18a453b4ba983ee 0x4c23189e09757) (w 0x4c0bf8960975b 0x131c243851e92c3 0x2a41074487898a 0x2ec62e18612975f)) (q (w 0x2ece08e839b0989 0x2c4a5dac8af0985 0xe4c5b64b1389ee 0x9ee0bf827a96db) (w 0x2ede11582290c21 0x2a4a5dcc4cb0b39 0x2a4e3368b6105fe 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1012735900909727103666564030482),(6,465561775529117577133050984819696410951759),(9,516155),(12,1117015867252736089),(17,1121520014622720153),(20,12416393279),(21,62870636635070971071570062),(24,70427603630808318149271692),(27,50179614501320403205255507223513284614),(33,95),(36,5760432126539666088248067861127174),(37,13651113095330943262770),(43,918845935957803149),(52,788223404620783751),(64,128658296430691),(71,7896134288640320413774),(76,134704335896755),(77,1378133375638200343),(86,788179968072400913),(87,6899911046515666509959),(102,14698012750),(106,9335151508261589835914),(123,121510464995532),(124,111225787599529898527817745),(125,12765628835850292445263),(127,9187573047676051800249),(128,9335106460720444039306),(147,222104838832168),(153,7261360160767892004330337663598602),(154,13208413748962376736809),(157,727942899128487870845396770822),(159,123709286916241),(164,15503515711),(166,833265998702715032),(168,1089998668676251814),(169,136904768684149),(171,891425031574052344718489616454),(174,7627077366491404415415201427030088),(196,13355924648408021327914),(197,119309427933321),(198,9187577558973267247304),(202,1139547610090455154),(203,576512433376944178),(206,128452353101016640017219596),(208,29319808829433625991970845),(226,1433706),(235,1103483076057931942),(238,1139540462124204220),(241,1080965627274182828),(242,131953275027600),(243,1914089222441615402),(244,1085491218744606873),(246,11585118260682304167978),(248,15200693639618629533776),(250,93694038682141518159069203),(253,9187564045973885362352),(254,34456525915544702910005266),(256,101167352160403),(264,139104597278893),(268,63145794036037720617211347521329856569),(269,62476312257366017395436919340032163912),(270,63140926257734053179022696360545189960),(271,2332742054721546701969483549368358),(274,1433678),(302,299606879753503323454850826265),(313,14429921343),(314,3449203),(317,94904624722236330264117295),(320,85768416796697),(322,9335174031210683580598),(329,1139531665762648237),(333,12550725775),(335,32342344752912631104512017),(338,1139544860908757149),(341,1286234),(342,16913268865),(344,8264979100320718872634),(345,118209782366271),(347,1751934893556154414),(348,220457719136328),(358,1013428127618662560),(365,127008090284239),(366,227808473316528056540720521230),(367,113643749955257344492765209),(370,1049465171377447046),(374,8265100726655300206736),(379,123709823778961),(388,27506161805062804009533446),(389,134706416558269),(393,55497418992198156086805039802011418694),(395,981900729727025290),(396,1058469622188753101),(398,118211594543239),(409,1630361895557636173),(421,123709622509772),(427,851282596235452572),(428,123709488251084),(429,123709286916303),(430,2596428235151315378489095767769102),(431,123709823778973),(432,1080963428250878096),(433,8486335540454718029958),(434,1035928531555958918),(445,102816753819818),(449,1035928531287302278),(451,116562259992721),(465,15237433987234829778958),(471,27506272503543844001349638),(473,1925232),(474,61147003124512628533347499552801423432),(475,3099395317538511470598),(480,8486488680436113498246),(485,8929215044004330766538),(532,119311441690777),(537,3481903),(546,1117015867454570701),(555,995413179621859474),(556,128657693180107),(565,1837537373954220104),(569,15436898479),(579,1121520016233332893),(584,1135030266232520860),(585,106389641527148872540094481),(586,1135028616763613340),(588,100949106403997718168330257),(602,126458199138375),(603,1139543211977154769),(618,1135030266030686301),(633,833262149740863630),(637,13577312604388663763017),(638,123709622419609),(639,16242155731),(640,13577348635934796931113),(642,2434173912501107104681488659439663),(652,76473708765689468830515373),(655,136904298930380),(656,63145347830456800377844449370605846571),(662,16175153379),(669,111225898334040836526579789),(678,1085495067303846033),(682,1135037413930541228),(719,1139544312226996437),(741,1080977166776803345),(743,1135041812513874100),(751,1974499),(761,1121523865061097589),(768,100617193644179),(781,1859759),(783,1035943376841654358),(784,237503102304318),(791,213856219643910),(792,13577366650333239574576),(793,213310893555784),(794,222652312666118),(795,220455571390504),(796,1842038771873669164),(797,123709890977992),(798,17833685210871661313736710),(799,136355885326525),(800,232760536037143350028504883242),(801,3547451),(802,132506252378321),(803,216059672625224),(804,3547409),(805,316949223900415307494430392345),(806,3547417),(807,3514653),(808,3547421),(809,3318049),(810,1918659564040838266886),(811,3187043),(812,3252579),(813,1097786),(814,3350823),(815,218258695880776),(816,133603213631654),(819,38689094494803009225408526),(820,2744623),(821,37783396492988639789695036),(822,1139547611231617208),(824,3285347),(825,123709823721632),(826,321265438430319699119964784956359499186314),(827,32644945066125572801159182),(828,36573585135081780064796704),(829,3547447),(831,139104060383445),(832,134705208270977),(835,14020088508102268911676),(836,222656742391880),(837,136355885244595),(838,11585118287070851620893),(839,9298276032309361516649),(840,106393515870362343802937424),(841,111227595520068409375907920),(842,8043343419423005851680),(843,103915929821352),(844,224306009833544),(845,118761685852295),(846,3023183),(849,38689574240771459292577806),(850,3514703),(852,127005875388551),(853,3383639),(855,3449175),(857,3514711),(859,3383643),(860,3416411),(863,3514715),(865,100949254004974105169363023),(870,309517654397566396361548759069),(871,2842959),(873,1080981022584717456),(874,72543851184605551442641040),(875,100617260490887),(878,1121530462131003561),(879,35063091988392191936053318),(880,2941263),(881,3481959),(884,684626314707345437),(885,198463056855046),(886,12349390902),(887,12618090910408166268950),(889,2974043),(894,200664362090536),(895,9003105606939157643476),(898,9335151509361906786461),(899,3481969),(900,128654538801323),(901,21269940112270350630573205797030461514),(902,123709286916174),(903,3023201),(904,2353044269853599608671035514503206),(905,287236849716500806075570077743),(910,75264635254996223537774744),(912,1035943925054292115),(914,103367400792108542938767439),(915,133605361385687),(916,127244165425920274514772024),(917,76170628652458287555674268),(919,284757342233196325944452268046),(920,133605831188693),(922,8458366497383761163935109322858556),(923,4722789855323505516586),(924,12987016787981905813536),(925,117655462436947),(926,38689205319407381657550910),(927,27808651554922487624491030),(928,228707009282110),(929,230906032537662),(930,233105055793214),(931,235304079048766),(932,133605831123122),(933,36573585135079581041541152),(938,8265069165717538734161),(940,8929151952371149840465),(943,9150548930945954291766),(946,1089998115900416135),(948,1008889887535603799),(953,111225787599529900205940815),(955,828762948495360138),(958,34760417753075723381891146),(959,1139547611231781052),(960,9335151511563211866284),(963,8929206034601488801927),(968,5111783788315420822729688700616904),(999,7932942226542533370009),(1004,36574286196931022201487422),(1007,37783396492988639521259576),(1014,27808651514382943347269646),(1015,9150621011629736509529),(1018,32342381650910976496230442),(1020,6125867125761139547940346212507662),(1023,3449209),(1031,9150675058121249792105),(1033,1094495120471548102),(1034,95667176218673),(1035,100949475365906288218857546),(1036,14832836817),(1037,1612398074985767010),(1038,136903627759817),(1039,9335151511563212128460),(1040,3383655),(1041,136351858401432),(1042,73148498426729119146459270),(1043,3088753),(1044,9150666047626010296409),(1045,2535581007247054731934273276076046),(1046,12483674175),(1047,64986625826348286216446087),(1048,13872496542763753201752),(1049,190773858123838),(1050,227057741840446),(1051,38690090808160015501213752),(1052,2580783),(1053,123709823844505),(1054,194072393007166),(1055,38689205319405182097276960),(1056,4169401060405654708286),(1057,3383611),(1058,3099395317540793450536),(1059,38690090862203211029659704),(1060,316947410622438425180156444710),(1061,12550488198),(1062,8486326530506415726726),(1063,3357703786016606339142),(1064,1058466873409683663),(1065,12282380345),(1066,1094495670428688586),(1067,119311240405195),(1068,12359895052267089952816),(1069,202868486029374),(1070,316949224232528776009104212016),(1071,4206317070397085155368),(1072,133603012305043),(1073,9298276040561604878514),(1074,91277699689437103546294314),(1075,133603213639863),(1076,1094478076094898346),(1077,38689094494807957900247062),(1078,76171477315281164759933111),(1079,14497235030),(1080,115456841883737),(1081,14497136726),(1082,2213875031463086571542),(1083,91277847263391892245962766),(1084,1094477525801844870),(1085,15100682382),(1086,1135043461982617785),(1087,14020088512500382261301),(1088,14430118089),(1089,309521583996834513706021339174),(1090,626471413208890032881827225804),(1091,127008090284199),(1092,837771247731761298),(1093,139104596893867),(1094,121504357154906),(1095,136905573990569),(1096,1139547611231568050),(1097,123709018415257),(1098,1121530463808848073),(1099,27808651550416138681237526),(1100,3514721),(1101,3481935),(1102,1085491219751575712),(1103,3449143),(1104,1013431426757615773),(1105,316941969755201819257287737366),(1106,13577731441903123890273),(1107,10537287814),(1108,1286278),(1109,1139534415280070816),(1110,1139534414675706009),(1111,139103322218696),(1112,9799065678),(1113,8154384215269987958920),(1114,1695790),(1115,639022),(1116,1094498968359362743),(1117,911162559004888579685101207569),(1118,14698037382),(1119,1794182),(1120,38689205319407381657403424),(1121,3383607),(1122,3088727),(1123,4722789871818260496446),(1124,38689094494803559316766734),(1125,3547439),(1126,12654745684133082873870),(1127,2810191),(1128,64685131804301781553561614),(1129,139103053766856),(1130,2596457946922180315549132560752669),(1131,3416445),(1132,1121530462131118281),(1133,136901480038553),(1134,12550553734),(1135,70729097265498520043225259),(1136,1532038),(1137,12215238719),(1138,1139547611231699122),(1139,14697971846),(1140,3383631),(1141,38689205310399632647012384),(1142,240186966904296145429062623246),(1143,1139543211977187537),(1144,537330963638765373199603695760),(1145,4243165518152600313926),(1146,16644055165),(1147,76473745672688418151997656),(1148,1896072624640409638),(1149,1139547611231748312),(1150,16644055153),(1151,8301989706252201984112),(1152,16644833409),(1153,2941271),(1154,1544791853705510950),(1155,9187573055923462873301),(1156,8929260079443331440723),(1157,133055537406035),(1158,13208413754460270542886),(1159,102816686727315),(1160,3383659),(1161,38689574245281106435366974),(1162,37783101309060161110409278),(1163,1892398),(1164,136904298914002),(1165,41376927422658410936198717563786805270),(1166,316949224232528776009641082936),(1167,102816552321087),(1168,11745247375),(1169,8634067138824709456076),(1170,32340684347767820887670790),(1171,113643749955256794804297784),(1172,3416435),(1173,102261762416683),(1174,91277847263391892178780174),(1175,977373487780929670),(1176,100616454479923),(1177,13651153631026661179442),(1178,93695551328666912121282582),(1179,13208332681418425950255),(1180,195164521971718),(1181,13892845703),(1182,3449191),(1183,111225898279992692725637137),(1184,113643749955255696299327544),(1185,139104060407925),(1186,1139531116342493384),(1187,1117027414004408500),(1188,3481963),(1189,130304812941480),(1190,11621966739224950030378),(1191,139104060407989),(1192,9335169527061367455956),(1193,1414193508939948087),(1194,13355929156954310008879),(1195,3984978645767349035055),(1196,3416427),(1197,11437499272096421175334),(1198,13355960682153647882282),(1199,35063092006408789468790858),(1200,38689574254271261716135983),(1201,93698170950976262201860146),(1202,1906744597028558015456429025345550),(1203,13873054995715153657912),(1204,1139547611298758872),(1205,9187568543526937108682),(1206,120960977551494),(1207,1925198),(1208,1013428127752904908),(1209,136905573990505),(1210,123708816728209),(1211,9298276039463032750258),(1212,465521978879489530049099808910),(1213,136343267500057),(1214,8855450584058294812829),(1215,842274847292006575),(1216,1090000867967975594),(1217,1035946125889749135),(1218,1035946125889749159),(1219,1035946125889749126),(1220,1794106),(1221,13356005721448725102666),(1222,9187577558973266985127),(1223,27506272503542194532073478),(1224,85770296074299),(1225,264948790558054204299589271594),(1226,118211594215559),(1227,121510599164104),(1228,118761685573767),(1229,2170475350252355925755882562535503),(1230,127008090284233),(1231,936862535503896711),(1232,134702725243050),(1233,2454451367624149564049094705676313),(1234,127008023109779),(1235,4929066279031579845472555744346172),(1236,287236849347507371761057022026),(1237,10268844174),(1238,1099011914909311159),(1239,13577312604388730871887),(1240,871548477747684348346489184288),(1241,316950432568012044583183843357),(1242,38690238436163497690366014),(1243,134156726722611),(1244,1085466478122467473),(1245,4722789855323438333994),(1246,10268844167),(1247,1163297),(1248,75264635363109005894017224),(1249,1121520017039089872),(1250,12618009843415447429145),(1251,130307229155533),(1252,1139513522210095274),(1253,13208413754460270772294),(1254,1121529913046130869),(1255,119859250954375),(1256,9799082127),(1257,1139547611231781084),(1258,134154512908402),(1259,123709823844509),(1260,9298276039463033012434),(1261,12618090910408166268998),(1262,123709488275666),(1263,1139544312227045589),(1264,38689205319407381120532512),(1265,123709354016928),(1266,1139544861982859464),(1267,38689094629935189449990191),(1268,1310859),(1269,100617260703879),(1270,1040449724778430602),(1271,133605092802707),(1272,127008023134343),(1273,1508769654561849426),(1274,264950301641537240492568870991),(1275,111225898316026438285582384),(1276,284758853980834210783664201807),(1277,1080994218401956011),(1278,4650209049288385189583074884517069763633700946),(1279,492728548786953075409384194062),(1280,8929061901823173083271),(1281,284755528844466903999616122909),(1282,10738606215),(1283,13624295558),(1284,15100747918),(1285,37783396502006285545832488),(1286,13208386729564038815782),(1287,9187564034979104710865),(1288,41377110008942423982986738212496064716),(1289,103916265373864),(1290,76473745650166570851860680),(1291,9335174027361318961352),(1292,14497275987),(1293,3039579),(1294,118211594018951),(1295,16174759999),(1296,139103053611165),(1297,133605160050901),(1298,132503232192657),(1299,9335169527061367455961),(1300,114852675792886373922201692),(1301,1558361475855908955),(1302,14497275975),(1303,1139544311555875029),(1304,1139544311555596466),(1305,12322848430735546228806),(1306,127008090284167),(1307,8929282601297611768013),(1308,12349530259),(1309,1085491220020101280),(1310,842273747646120104),(1311,1085491220020125856),(1312,1666466566462398514),(1313,1666447872617250931),(1314,599233709292125307270466224332),(1315,1094477526137757862),(1316,1139514622124392616),(1317,74962293209714411527602344),(1318,1139544862318362829),(1319,1089973376687325330),(1320,13208337187767973437478),(1321,136903762043084),(1322,136903761952921),(1323,9298280542513307295960),(1324,9298280542513911234761),(1325,1139539913106481325),(1326,1139547609687875765),(1327,8929070911221921120426),(1328,38689906390261073732845630),(1329,316947713149059253364725530686),(1330,842273746773426310),(1331,1121529912375042229),(1332,1121523863249158325),(1333,1139540462862180509),(1334,1139539913106366621),(1335,1121498024323219628),(1336,1121523865061089449),(1337,1121523315305275561),(1338,1121523865061040297),(1339,113643749955257346237980728),(1340,123709823844433),(1341,8966176069101918019757),(1342,1094498968963268755),(1343,9335174031210750632136),(1344,8892393620597372199057),(1345,100949253964441708053258310),(1346,130306826453197),(1347,9335174031209609765079),(1348,2974049),(1349,9298249016208954138736),(1350,1121529911972421813),(1351,76473745663681218024734920),(1352,76473745663681217957617864),(1353,76473745663680668939780273),(1354,8929215044004330725581),(1355,13208765036330985783399),(1356,118761685901447),(1357,9335174029561080512725),(1358,1103511116020621519),(1359,14430027859),(1360,8265136760399987286172),(1361,36272091640008665385730100),(1362,133605160050835),(1363,1121529913046376658),(1364,8966153565948462915718),(1365,73753441168080973772538068),(1366,1094503367748329685),(1367,1121530463137759433),(1368,1089990971155439762),(1369,9335169527061703000269),(1370,626472622208523650349258932396),(1371,13023977838920633810992),(1372,1103514962096488631),(1373,599232499111751435999570624679),(1374,111225898316026437949849648),(1375,8486475169637231820934),(1376,15705333935),(1377,9335174027911947329752),(1378,1139547609419415733),(1379,133605830836371),(1380,9335174031760506552529),(1381,1139547610023592096),(1382,9731948640),(1383,2974031),(1384,15975159621799385546774),(1385,70730278001255868624650444),(1386,1121520016837714127),(1387,119309428007054),(1388,134156727500947),(1389,10537222278),(1390,123709488152729),(1391,114852675792881974466011165),(1392,123709890822301),(1393,1139547610761617589),(1394,133605831155925),(1395,981904030141407378),(1396,1139544860908757171),(1397,120960977551507),(1398,139102986313901),(1399,103366643761299),(1400,1896078671618916402),(1401,7933036814230610911367),(1402,124258908258418),(1403,8265082710607321956496),(1404,1085491220020134100),(1405,8966135548799832473746),(1406,114852675792886373519163437),(1407,1094498968963571890),(1408,73450582456316567458594962),(1409,103367622207080622914215958),(1410,1364624775980736554),(1411,118211795869831),(1412,153522700935622380045549748238),(1413,1612398074918617126),(1414,76473561110659443088392348),(1415,5132053817913626361669021955743900),(1416,111829918476942290041921591),(1417,136905573081177),(1418,1878064824006098994),(1419,15385107038257963032631),(1420,38689094494803559316799526),(1421,1094495120404390089),(1422,128107601912009),(1423,15638126793),(1424,9187577545776375971992),(1425,73148498426729119146459279),(1426,14429134919),(1427,113643749973274493660758072),(1428,109412029912708484048576559),(1429,9335174031210079281335),(1430,100949106390486919353589774),(1431,111225898279992691517685777),(1432,136903762042976),(1433,871548477895258300936769241117),(1434,1121530463204548777),(1435,13577366650333306880080),(1436,12765628835850359627855),(1437,15100928145),(1438,11745362055),(1439,101167351849095),(1440,299616249703458678613350015008),(1441,1433712),(1442,279806791223248854758306611229),(1443,1089992620489990290),(1444,1121523862913605813),(1445,136903225057464),(1446,9335169527061367193780),(1447,2332742055024220950795652145274959),(1448,100617260753031),(1449,136901614297260),(1450,9298276030114432434290),(1451,134156727500975),(1452,12282282131),(1453,123153423212631),(1454,968389381021966478),(1455,287236849716500806075570118703),(1456,1139547611231748280),(1457,8265123242997524987979),(1458,76473487157030168680571050),(1459,995415378779332754),(1460,29319808829438024038481949),(1461,102266795712559),(1462,132505379938449),(1463,1508763056686776390),(1464,8929206034602898112647),(1465,4908912642396202648349303235002568),(1466,13355929156955920621615),(1467,12359597778953730048014),(1468,1121524415823773900),(1469,1909594969065898043),(1470,6774904233074746505169469876854798),(1471,891813343278465159),(1472,131953073455153),(1473,109412398870107956040917039),(1474,1099011913835569335),(1475,1824026575072108616),(1476,9298276039463032807607),(1477,127005942538375),(1478,123617277286611945135743031),(1479,13208337187768711438383),(1480,37783101309056862575353898),(1481,871547570758171732196060299281),(1482,1094477526070321287),(1483,227057741840443),(1484,8966135553199758000274),(1485,1878117049399214171),(1486,1013430876934668495),(1487,9335174030111306162393),(1488,12765583799854018740253),(1489,1121528813467697312),(1490,1013430873176088721),(1491,1139547611231649980),(1492,4722884448507866341431),(1493,13872496542763753201720),(1494,316941969976580762539573641245),(1495,950361788171845811),(1496,1139544311153205436),(1497,132506252443793),(1498,1139534415280013472),(1499,139104060121269),(1500,13651108587333000773682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15025ddc2031461 0xc1c1b346fd8dfa 0x2efe2e48780977b 0x132c3a089590a51) (w 0x255618689549783 0x9325e1c51f0985 0x4845d24bc58262 0x5fc58288768243)) (q (w 0x2e961cb8892960b 0xaba5e3c6950f89 0x104c3e142af834e 0x2f2e16489369793) (w 0x228a288c5110be9 0x228e162841106de 0x1d5a5e6c30d0f79 0x172e2e5875106e6))) (q (q (w 0x1fca185c30b0be1 0x10543b047518c4a 0x25ee4bd8760979f 0x4ba5e8c5bd0dfd) (w 0x4ba5e9c5bd111e 0x23225eac2a1053a 0x237c14648c9826e 0x2f5e1b9883e91bf)) (q (w 0x2f663d9805f0e9d 0x2f764658bdb8376 0x2ce05083e70165 0xf9e1b98ab70e71) (w 0x1d6e3ad84610ea5 0x2cb21a4c34908a5 0x65a55bc13716ee 0x5fc3de4b7783d6)))) (q (q (q (w 0x2f86113812e97bf 0x1dfa5f1c00305c5 0x9225f2c547054e 0x225f3c2610406) (w 0x17c25f4c4d30296 0x29425f5c26b0b82 0x142c2f74a51826e 0x2a4444450b84da)) (q (w 0x1d3a5f6c5a30b4a 0x118c3bc4bef83be 0x2fce09b8a0c97e3 0x211a5fac28f0c29) (w 0x8b42d24bf78826 0x18b4313880c845b 0x2c260bf8b0897f3 0x1d325fdc2631589))) (q (q (w 0x1ba6374875d021e 0x20423a6c4d10f81 0x1f523aec7750842 0x1d4a3bdc77b08e2) (w 0x1dd23eac7c900be 0x1d6c087876708c2 0x128c00c85cb0e7a 0x1d6e57286fe8e7b)) (q (w 0x9323bac3d50435 0x2b944ec4811930a 0x21f654e887c930b 0x11222e8ca9d0ba1) (w 0x1f7c4044a9d857e 0xdcc3bd480d901a 0x20923bdc4af0966 0x2ff63908a4f003e))))) (q (q (q (q (w 0x202a54fc2c3153d 0xdd41d1480d901a 0xbcc22443a38d8a 0x1e92179c4030812) (w 0x17f40f842b18562 0x13e43ec8841106a 0xdf43ba41f186e6 0x23043ec872306f2)) (q (w 0x1dd627c88350e96 0x1e960ea885b165d 0x13ea42dc4f9127d 0x19f431b82b90a7a) (w 0x20dc2da85b704be 0x13e429d87231062 0x93212fc8350e02 0x25722dbc2491576))) (q (q (w 0x26d233ec30702fe 0xc079493f8a66 0x9341df814f12bb 0x1f724dac8611022) (w 0x20fa55dc76f082a 0x2239ec5cb0e7a 0x41406f8bff967e 0x2e2c004486190c2)) (q (w 0x30062d787d89717 0x22601c9d10209 0x414020807b134a 0x116619b8458934b) (w 0x238a059c22f0165 0x6c45c0422f844a 0x9f6009827c9703 0xa0a13fc01304fd)))) (q (q (q (w 0x4c15b42838026 0x21de0098876856f 0x2a0a596c4a11659 0x125c5d04a83893e) (w 0x2d261318b489743 0x26c229dc6250a75 0x18a44fb449b8936 0x125e24b8b929363)) (q (w 0x216a4fbc0131609 0x1204442485b8c52 0x14660968518910b 0x20aa36ac3d70da9) (w 0x4c320482b8026 0x2b661068ad88c83 0x26ea464c2b51191 0x4c3fc49bb8026))) (q (q (w 0x127624e8b7c8ff3 0xd2239bc0130e6d 0x4240244349893e 0x126e315849a8093) (w 0x9ea24fc49f1671 0x170c442427b8026 0xf9e31683e6910b 0x3255bc2b5156d)) (q (w 0xdd41a8400d8942 0xbb615e82ec8943 0x2c160778b7111c1 0x9f259cc9cf130d) (w 0x28e45ff4b718c86 0x1fc25bec1050082 0x24a44fe4b938a66 0x13dc2c749fd8d72)))))) (q (q (q (q (q (w 0x14940d984e297ff 0x208448888350996 0x6ce29989b10e02 0x6ca488ca391715) (w 0x278c22341b389f2 0x158419049e3898e 0x1c1c4d84c059302 0x20dc3ef868e980f)) (q (w 0x131442b83ca8d1f 0x215e21c8a3a8fbf 0xb243f14c098986 0x140443f885e9817) (w 0x2cb242fc5331706 0xddc415487f86ee 0x26c441388309057 0x1e8c20987a6904f))) (q (q (w 0x20dc347880e8f47 0x203e10c85dc8d1f 0x2002347c68f1019 0x51447048018eea) (w 0x9340af85b6901b 0x9f44db8450981b 0xd62421c8430d6e 0x3ca18cc3bf0632)) (q (w 0x754415435993d2 0x26de2058a189057 0x1fca607c17f1375 0x1f7640587dd0826) (w 0x2432413c531104d 0x21da608c2c30262 0x9cc5be4c1380be 0x255e1478956982b)))) (q (q (q (w 0x1c8c3b884f9164d 0x10843f7875d1052 0xbca347c68f106a 0x2a9410585a707c2) (w 0xdcc59643e18786 0x1f1460087c08ee3 0x43e087874e8fdf 0x128c06f80ed09a9)) (q (w 0x1fbc3df4b279182 0x300641687ef8f76 0x238460bc0130f3d 0x128c00c87ef1833) (w 0x1e7c00987ee9837 0x291c0e189a0983b 0x186c5ab886d12ee 0x213433041c38412))) (q (q (w 0x70e0e1884d8412 0x1a54400486d9836 0x21b460b8b268d2b 0x53a400c4a30032) (w 0x21f42e8824b0256 0x53c41e877a829f 0x169c2d584d301ca 0x2004004820b078a)) (q (w 0x305c2c887bf0d2a 0x128c00c8c1b10da 0x53e5eb822481cb 0x64072886d182e) (w 0x1cf2072c7bf0946 0x128c00c806500e6 0xe0c0044019820a 0x394039c10713d2))))) (q (q (q (q (w 0x660768018844b 0x374082806d0dd1 0x4c11280190012 0x39408388e10f3e) (w 0xacc10388dc8033 0x10843b040e58032 0x39607287ef044b 0x20a43b685330431)) (q (w 0x1754210841b0eba 0x1fbc38087330bb2 0x86625188350d1e 0x3002072c1c301c9) (w 0x305c10c8563044a 0xf84503845c8433 0x230434a845f077e 0x305c2c884a30f7e))) (q (q (w 0x1cc07280190432 0x92e0a787be8433 0x1e449080a71305 0x8641258107020a) (w 0x8940728019182e 0x3ac48780088033 0x10400440e58052 0x39607280188433)) (q (w 0x290c1b2424b8fde 0x1f043da85af0806 0x24a4209840b0f8a 0xf1612580e50e82) (w 0x13e42d78533101d 0x1eec3e287c10f7a 0x1c8c380841b0ac6 0x298a1f0c8350e66)))) (q (q (q (w 0x158c2018803074a 0x1fec54588090fba 0x92c20583c507c2 0x3960e184a301ca) (w 0x4c449841c39802 0x24342d7859b0bba 0x1eec3e287c109f2 0x101c5fe84028497)) (q (w 0x70c20584130f6a 0x1b44d541c381ca 0xf860728c1c878b 0x174612780a9149d) (w 0x1c8c494893d0495 0xe9441a87410e86 0x102c20184070586 0xf8460b84130f6a))) (q (q (w 0x158c401424b81ca 0x92c3fd88091092 0x101c16185d10262 0x102c20987b50806) (w 0x3940e18c1707c2 0x14cc2b087bc8387 0x97c3d987070a02 0x1f143cf81f116f6)) (q (w 0x1e2411880bf0f76 0x7c600c80e5182e 0x2dec2998159180d 0x1e7c3de825f123a) (w 0x7c42b187bb0f8a 0x39460b80bf0462 0x172a0acc7bf0032 0x4c42b48883078a))))))) (q (q (q (q (q (q (w 0x1ea42b1824d0f56 0x20b401487b10f5a 0x7c620382c30026 0x1f143db8461118d) (w 0x7c420183bf074a 0x56420584130f6a 0x6600c80e50386 0x1ef2072c10f0ec1)) (q (w 0x1ecc2b08367152e 0x1d2c3ba8bd706d2 0x5663a1893d09f2 0x12942bc851d0769) (w 0x106c27c845508a2 0xefc41241c3883e 0xe9427081c30f6e 0x1ed420384030586))) (q (q (w 0x24f40ac840b0826 0x1d1c3a187010d7e 0x1eec27c85f9106a 0x70e0238041000e) (w 0x7c623180dd0ef1 0x2144575867d0f79 0x117c3d981f10f6e 0x17e4460877517ae)) (q (w 0x21c43a08959014e 0x1e240e18009014e 0x26fa0e1c7bb0f3e 0x92e0e181f18082) (w 0x20dc128810716f9 0x92c00480a710e2 0x23843dd84f90386 0x70e3df80191832)))) (q (q (q (w 0x2e820acc1590f75 0xe943bc87b71066 0x37c076815910e2 0x642fc8041008e) (w 0x30442e840199832 0x1ed45528871080e 0x240a7840b0826 0x53e3dd8743127a)) (q (w 0x23040accbf10f6d 0x53c00c884a8497 0x6600c81c31832 0x1ef43db80fb0f65) (w 0x35c49780d281f7 0x41409e806d0dd2 0x29405080dd048a 0x104c48e82510012))) (q (q (w 0x70c00c81f1020e 0x1e459c40a19832 0x239c08280a701ba 0x1eea0a7c7b50012) (w 0x41c470814f0142 0x1efc0e1801903e2 0x2861058a7c8033 0x1afc46089b708a1)) (q (w 0x643e1414f8e8e 0x70e16487d08033 0xf3415e83d7157d 0x97e1d68bb8848b) (w 0x1eec3e088490f79 0xfe40e187fc87c3 0x9144c341c38dde 0x82c39085aa848b))))) (q (q (q (q (w 0x1ef2280c009094b 0x2a412445d58aae 0x89e1138ae88bb3 0x1ed233ec4b50f65) (w 0x1a3e20584130e4e 0x1a563e284710ef1 0x238400c8a1f0495 0x156c122424b914e)) (q (w 0x6412584130f6a 0x15741b18a388497 0x92c00c8363814a 0x92c07488bd0497) (w 0x1e7c59487c08497 0x237239ec7bd0f76 0x134c12588b9014e 0xac460787828ebb))) (q (q (w 0x2e64158c1eb01be 0x118c26984a30012 0x20b43c487b71182 0x2fda3bdc7b50826) (w 0x29c2d485ad10a6 0x134c416877b014a 0x92c00c855d0f6a 0xac41b2477b8eba)) (q (w 0x118c3c484d30a02 0x20b4251877b029e 0x15743ae824b0f6e 0x294563414f8032) (w 0x53e45e814e814b 0xac61d2845f08b9 0x92c26980a5029d 0x92e08a8c02829f)))) (q (q (q (w 0x53a280c3df0805 0x1cc0a7c0190aae 0x1ecc265818880e7 0x1f043db87bd0ebb) (w 0x1de4086874e8ef7 0x374082806d0f07 0x53c08381f10012 0x53e3e1807380e6)) (q (w 0x11dc10882a90c25 0x1452747b18b7a 0x1fbe08b81048fbb 0x184c30a85ad104d) (w 0x5140778a4e9003 0x5040974803800a 0x2c1c1e6831c901f 0x143c34825800a))) (q (q (w 0xa2c279812e8f0f 0x209e5a8882303fe 0x20a615d854513c9 0x12fa41ec5bf1381) (w 0xee44b84851915e 0x16aa429c38106b6 0x9fa105c20b0786 0xce41e5486d82fe)) (q (w 0x27bc0044871857e 0x300c4d2487d89ae 0x229e16888ae9107 0x20aa3c8c7910319) (w 0xef4491482b80be 0x159426948e7857e 0xee61dc8918925f 0x24c62de8b21174d)))))) (q (q (q (q (q (w 0x16a61ec83e30b51 0x20d24b8c34b1155 0x25ec3c649a58086 0xc7e19b831e9357) (w 0x1f14299862511a9 0x1de43db87bd0f66 0x20ca46ac0430f7e 0xa6432048338086)) (q (w 0x27be18689e98086 0x1d1c503c6bf093d 0x10c3128013143f 0x2b8408b889c9487) (w 0x4c5bb89a694c7 0x15743c44a7d8086 0x1de44f7817f1517 0x1ecc22f87b70f7a))) (q (q (w 0x2a5e2ab8a630f8a 0xdd402f83a30961 0xe9446343a38086 0xab43db8abf8806) (w 0x10c54b801308be 0x10c09b8666952f 0x2b1e2878a708ccf 0x1d0435c849f0f79)) (q (w 0x1ecc021801315d3 0x12544ae82e29643 0xa6453e42e3880e 0x2afa53ec77912bb) (w 0x2afe22f80430026 0x2afc593c6250f7d 0x13ac2d14a97952e 0xf641f183ff0bda)))) (q (q (q (w 0x1f1454b87b687ff 0x10b447a8a7c89d7 0x2284275845f0f6e 0xab459048a189d6) (w 0x2a5e5c987f294fb 0x1edc22f88a114f9 0x2c8642087be94fb 0x102c009845f0aae)) (q (w 0x228453e87b30f72 0x2e6c50e44eb89d6 0x228602180090e82 0x1f9a53ec53312a9) (w 0x2322594c7c906e6 0xc344c54b7780be 0x13ae27587c49727 0x231a5cdc04308a1))) (q (q (w 0x18425dcc0430026 0x1eda1abc58f06ae 0x117c20183a51772 0x236046830497e3) (w 0xd5429484df0379 0x226c4a4817f061a 0x1b0435e87bd1196 0x1eec3a7845100be)) (q (w 0x2fde02187890026 0x22742ac811d1432 0x3006457845f0aba 0x300447ec8fd0f7d) (w 0x13ac5f887b30f6e 0x2e5e0218b9697e3 0x2f8e0798be3080d 0x1edc600c9130f79))))) (q (q (q (q (w 0xe943d9890108be 0x2fc65f880130806 0x2fc455f855711f9 0xaec5504abf8f6e) (w 0x7ac5b886d09543 0x17b458f88ae97e3 0x13b42034c078b7a 0x2a945f185bd0bda)) (q (w 0x2afc60382791542 0x2c7c51044ed89d6 0x2afc2de85ed09da 0x18b43df44ed89d6) (w 0x39607287b8957f 0x2ce25f1c42b115d 0x24045dc83a50ab2 0x13ac13c8be308be))) (q (q (w 0x3da59cc7b709da 0x1ecc5dcc913074a 0x2404009845f0f7a 0x2ce42758489091a) (w 0x1eca59cc5570f6e 0x4c22f87b91642 0x13ac5f18b390816 0x2b044724b2189da)) (q (w 0x190c3c4827d03d6 0x127c32086c102fe 0x10b43e587f116c6 0x15744da427d8086) (w 0xd5c10785eb0a1e 0x23942d182230786 0x2c3413c855909a6 0xd0419e84eb0b7a)))) (q (q (q (w 0x2c8421683df091e 0x190c13f435789da 0x1efa4dac17f0da2 0x2d8e3d98b3986e6) (w 0x303e0218abf095a 0x168a4dac9b50f79 0x1e242b384d31456 0x303c36286b7136a)) (q (w 0xa3c13e840b06ae 0x10b42de83df161a 0x117c27584ed1642 0x13ac51087b70086) (w 0x9f62768b210862 0x303c36280431085 0x16f42058b310aae 0xf7c58687b7051e))) (q (q (w 0x117c275827d0b7a 0x28842768b21085a 0x13ac2768b210862 0x238c60087b284fb) (w 0x13ae47a87c486af 0xe942ae882d1225 0x1e843d5840309db 0x218a416c4eb08be)) (q (w 0xd5c421c9ad0412 0x100c26983a50aba 0x20b4275845f0ab2 0xf64201435784fa) (w 0x13b44ec435786ae 0x1e843d5855909a6 0x231a276c4eb08be 0x15741d2884311c6)))))))) (q (q (q (q (q (q (q (w 0x13b42ac84d313b2 0x9f422f835707be 0x23821abc04309d6 0x9f4276c79f146a) (w 0x238c57487b28f57 0x20b602184eb08be 0x82407386a91105 0x9f43cf8567105a)) (q (w 0x1aa624887ab0972 0x14cc27c83770e15 0x1ef43dd874f061a 0x1f143d987c30f7e) (w 0x10c275845f023a 0x3ac45081048e17 0x1c2c4ec83c3123e 0x134c4ec83a51086))) (q (q (w 0x1e7c27584910d52 0xd5e22f827d06ae 0xd5c354c3d913b9 0x9f43cf43578922) (w 0x1d3c45d87ba8e17 0x1c043d987c30f7e 0x1eae02188e3106a 0x20b633089991099)) (q (w 0x13ac08e8b810f56 0x124425c85630f12 0xd5c2af870b0aae 0x1eec4d5891c8f57) (w 0x13ac48f87c30f7e 0x2e5400448358086 0x10bc41a80eb020a 0x1244073872b0816)))) (q (q (q (w 0x157c354870b0aae 0x1edc3d5849106ae 0xc3402f835486af 0x10c3d987bd0e9e) (w 0x1af4161889b0f57 0x10b408e8451080e 0x1e243db8043074a 0x2464395845f0aba)) (q (w 0xd5c248842d0772 0x9f421684ec8773 0x1d3a228c49106ae 0x47420382c3015a) (w 0x15ac48c83a5085a 0x12441ab84510f6e 0xffc41e40ad8772 0x2b439543ff885a))) (q (q (w 0x10b424a83b907fe 0x155c056c49106ae 0x1eec5bb878c8773 0x2e043d980430e9e) (w 0x20b417143ff964e 0xb8c1ff87c485c7 0x158c2488789023a 0x1aa41e1872b0772)) (q (w 0x10b4056855f1232 0xe8a056c49106ae 0x1ecc3de874f061a 0x101c1d289fe85c7) (w 0x19821abc0430806 0x38438543a38296 0x1fda056c0ad0773 0x50c12343ff952e))))) (q (q (q (q (w 0x1f12228c20916a6 0xf642804491964e 0xf641f18b8489db 0x2fe43a887f68a03) (w 0x2a34447871c8d53 0x1d0a38ec3d907c6 0x17c1ab472b8086 0x4743de874f061a)) (q (w 0x22743c487b30f6e 0x117c2ae8be3115e 0x117c5dc4357815a 0xe5c08e84c68e87) (w 0x1edc3a187bc8ea3 0xd5c05688fd090a 0x28b41a747438f66 0xe9422786bd1136))) (q (q (w 0x117c3df80f706ee 0x1d3c021830d090a 0x1edc48f84b9023a 0x1ecc1ab87430f7a) (w 0x287a1abc70b015a 0x4123a1c04308be 0x1d0c3de47f79306 0xd5c3d987b71202)) (q (w 0x2a0c54f844e8e87 0x1ce436288e90d6e 0x1efc021830d06e6 0x247c083855d045e) (w 0x1ef43dc87b711c6 0x1c2c22f83570e86 0xddc02f835c86af 0xd763df874f1702)))) (q (q (q (w 0x2f8c09b84f90ea2 0x1eec3e187bf115e 0x158c3c487b311fa 0x2b41ab855f0aae) (w 0xd5c2b188e30f1a 0x14fc32c86fa8e87 0x1c1c27189af099e 0x1b1436581cf1042)) (q (w 0x1efc27c873907ce 0x1e241948557026e 0x117c2768563091e 0x146c05685f90b22) (w 0x1ee43e187bb0f66 0x1d3c4de88e08a7f 0x14fc085810d0ec2 0x1c2c3bc878d0f72))) (q (q (w 0xd5e3a183570abe 0xd5a29fc56311c5 0x10c46343578772 0x19662168c068773) (w 0x2c3a365c1671525 0x1c2c2b384d3145e 0x2b41ab86590b7a 0x177c2768b0e8e87)) (q (w 0x2b41ab870b0b7a 0x1c761ef871c9043 0x78c0b689d10121 0x78e274812f16c2) (w 0x2afc37482e30f6d 0x15ac3c481e30f72 0x117c56c8821161e 0x2c34150829d0e86)))))) (q (q (q (q (q (w 0x123c1a1833d0b7a 0xd5c32c870b0e3a 0x292458641e3815a 0xd5c2de870b09da) (w 0x19b4447826b015a 0x16f432c81e3086a 0xd5a0f1c0ad06ae 0x1efa135c0ad0cb2)) (q (w 0x2e043dc86e907ce 0x40c45942e38f66 0x5c417183e7812e 0xd0c19e845f09ee) (w 0x1d3c328804885c7 0x303c36887790ec2 0x3ac004800b0f72 0xa3c073840b02aa))) (q (q (w 0xb8c5b0816d07ce 0x1e2422f85570d96 0x123c1a1833d0ac6 0xa84097888f086a) (w 0x157c2768b0d053a 0x16f40f1870b04d6 0x23620f1c357015a 0x288424685bd14a6)) (q (w 0x78e056835703c6 0x63c43387cf1045 0x26b431f8869008a 0x21a2135c55d0bbe) (w 0xe8c47042e3808a 0x221abc1e30e16 0x26b45a8863f05c6 0x8241ab84d30ad6)))) (q (q (q (w 0x9ae0f1870b04d6 0x82c43e84ef130d 0x9ac00280070786 0x1a6c470426b83c6) (w 0x1c2c05688af17c6 0x6c56b844886af 0x1984426882d0492 0xa8453d43e78412)) (q (w 0x157c2b183e68893 0x9ac28083571542 0x1c2c07081e30e16 0xa84228812e84d7) (w 0xe8c00482e3053a 0xd5e2de8b850786 0x134c2248b530491 0x1c2c595820906ae))) (q (q (w 0x78e05681e304d6 0x78c20184ed16e5 0xd5e02183f484d7 0x12ba1d1c0430965) (w 0x10c22943c38086 0xfd6021844e87cf 0x12b2227c0430961 0x10c1fc44518086)) (q (w 0xfee02183fa87f3 0x11521fbc04307ed 0x10c1a844538086 0xd4e021835286a3) (w 0xd521a7c043069d 0x10c46043558086 0x124e021849288ab 0x21aa256c0431345))))) (q (q (q (q (w 0x10c42344af8086 0x12ce02186208963 0x1d1a276c0430e81 0x10c3a244ef8086) (w 0x188602189a88a03 0x26ea000c0430001 0x10c519463f8086 0x1b3602186cc8cb3)) (q (w 0x264a189c0430625 0x10c41f46e98086 0x1c7602189e68e17 0x21223a0c0431229) (w 0x10c53047438086 0x1d1e02189e08e8b 0x25923ecc0430fb1 0x10c33548218086))) (q (q (w 0x65e02181968cd7 0x269a320c0430c81 0x10c3a5482d8086 0x19e602186788e97) (w 0x2e4241ac04316f5 0x10c290483f8086 0x210e02189608a43 0x2eb239ac0430e69)) (q (w 0x10c5e048478086 0x218e0218b189093 0x2ada435c0431191 0x10c39b487d8086) (w 0x220e0218ba88e6f 0x6ca3bac0430ee9 0x10c48e41b38086 0x22ce021893e9143)))) (q (q (q (w 0x12823d2c0430f49 0x10c59944a18086 0x20de02188369177 0x27f2460c0431365) (w 0x10c03948c78086 0xf8602183e080e7 0x70a07dc04301f5 0x10c00c41c38086)) (q (w 0x23260218bd68033 0x53a42ec04310b9 0x1744c740438086 0x1b0c1aa836d00b6) (w 0x9aa02dc2c9061a 0x2e7c2c7405d8c76 0xfe20a7c64515f2 0x177c2d148d98d66))) (q (q (w 0x244e077888891eb 0x4dc33e890506ad 0x13dc3da878d0f76 0x10b420589130bde) (w 0x45c3bc49058ab6 0x190c13d82991227 0x1e7c51d83570d6a 0x1ed43e2867d0f7a)) (q (w 0x15743c48905135a 0x2a42ac855b0aae 0x177c2d286ff03d6 0x10b420588f5074a) (w 0x27a2482c43d151e 0xc3433b491588d2 0x4dc46683f88cef 0x1e7a466c61d0172))))))) (q (q (q (q (q (q (w 0x1eac3db80ef0d1a 0x1ad435886431136 0x5fc48a491d8f7a 0x22e43db879f061a) (w 0x2e41d2878d150a 0x1ef448e83f906ae 0x20e413d49158f66 0x1e7c0f5829910ee)) (q (w 0x23343c688670492 0x1de448a858f0396 0x1ed426987bd0cfa 0x2f6420587c50f76) (w 0x1d8451d8645022e 0x1e2428f8a3b023a 0x10b42ac855b0aba 0x179421e8a8f0882))) (q (q (w 0x20e62ab89050bd2 0x22562de8895151d 0x12fa41cc83915f1 0x17b2482c839086e) (w 0x10dc2df89050b12 0x1eaa41cc7c11072 0x294437289058d4a 0x5342c749158592)) (q (w 0x1e3448a84f70bea 0x24143db414d8f66 0x1e7c14c827a920b 0x9ee3e287bd0ef2) (w 0x22e40f589050d0a 0x53425283c91732 0x131c3db811d0236 0x1eec3d982c90f12)))) (q (q (q (w 0x1cc437f85c10f6a 0xb044e387c11072 0x177c2ac855d0e62 0x2b843e0855b0aae) (w 0x298c24a414d9072 0x26e20a6c839029a 0x7ac13d49058a9a 0x1e34321824910ce)) (q (w 0x2f643d588cd0d4e 0x17a42c781cb120a 0x1e2416485c10bca 0x177c2ae87b30dfe) (w 0x1ed43db855b0aae 0x1d842ac87bb0816 0x10dc21e8ae10882 0x53428f83410f82))) (q (q (w 0x156c056414d9072 0x2b63e08839029a 0x191448385571559 0x2b641c87c1015a) (w 0x4a40b385550b1d 0x7443278048829b 0xa6434689f70d0a 0x1de43de874f0f3e)) (q (w 0x2c077888d0093 0x2f6445e844b08be 0x224c3b0826f0142 0x15743c4814d023a) (w 0x17042ad85570bbe 0x143444e85ed0bea 0x11e431d843d072a 0x20e43e084a3015a))))) (q (q (q (q (w 0x11dc2ef86fe815b 0x22ba0a6c5bd0902 0x53421685ed0a1a 0x2b4435a414d8b7a) (w 0x20e40a680ac872b 0xafc50844798f82 0x155c2ad8af9097e 0xc3424e87da8aab)) (q (w 0xc2e18584be893b 0x20822e0c22b04dd 0x17c2327c30d02fe 0x14520ebc26303ae) (w 0x1c844c34685963e 0x17a455c47db800a 0x11444d286c49043 0x260241cc62b0826))) (q (q (w 0x235c27648bd867e 0x241e0bf863e920b 0x102c06c80b30be1 0x2c1400b87b51406) (w 0x1e7c487824d11c2 0x2ce01487790026 0x1ab448ac6b901f5 0x112c28d834707f6)) (q (w 0x1eac15b491d8592 0x105c35e86331136 0x1d8407d884f0172 0x1a7a15bc44b1412) (w 0x1641aa884f922a 0xd1c2338465056e 0x1de2232c44b00fa 0x1e7c232891581c2)))) (q (q (q (w 0x118c48a44658026 0x4c3cf84650f72 0x2474164851b061a 0x118c0338acc88cb) (w 0x1d3c070877911c2 0x1196009879f08ca 0x47408c8bcf0f71 0xd5c16e8059020a)) (q (w 0x11941fa86bb0d5e 0x1d8248ac2c9061a 0x1ee450482b7081e 0x24543a7836d06ea) (w 0x1aec02c86af06ae 0x11941fa82dd13ea 0xd1c28d830d123a 0x1fc1a742b78592))) (q (q (w 0x30418480f505ba 0x226c35783fb016a 0x1b0435e86bb0ca2 0x30620b840f1736) (w 0x2f6435386490115 0xda43c48b81069e 0xc2425f85630aae 0x2d405b80c50186)) (q (w 0x103c205807d068e 0x22e20a87b9082e 0x1e22061ca79069d 0x3d602f80c58ac6) (w 0x1ac444d8a7906a6 0x102c22f808b07f6 0x30216ec4150f72 0x1ef21b6c417075e)))))) (q (q (q (q (q (w 0x238207ac30d01ea 0x46c50480db002a 0x1cd43e240158052 0x82443485bd051e) (w 0x14c427b89810bda 0x23a4380857f0b02 0x2e041bb887f0d3e 0x10643e185570f7e)) (q (w 0x1eec3c4807d0c3a 0x238c00a87610abe 0x100a06dc40b0ac6 0x78c139890f168e) (w 0x75c538812e881f 0x6dc2c0813109ee 0x1a9c47488cb0e02 0x1efc5c0837710fe))) (q (q (w 0x5d40c387c30aae 0x103c3da80db0832 0x157c3dd80150ec2 0x112c2b1878911c6) (w 0x1f41a3861d08be 0x1ef418380f50816 0x1b5c1b24015861a 0xe945c287c081b7)) (q (w 0x42c11588eb1406 0x5843b0812f082a 0x1ed4124824f0052 0x18740c3828b0566) (w 0x1edc070877908c6 0x1cd436340f581de 0x280c1e187c50f82 0x1d8409784150542)))) (q (q (q (w 0xa3c014837b02c2 0x18741468249049e 0x2cc3b0410b88c6 0x280c5a084150f86) (w 0x118c08582090f82 0x3bc3db80e10ef2 0x28143a740f581ea 0x2c12085c107021a)) (q (w 0x6de126810d90ce 0x39c07a87b504e6 0x238407087790216 0x1abc060872481eb) (w 0x75e1d68b9b0d76 0x2cb41ab8371075d 0x139c37286a50d66 0xdb41048b990992))) (q (q (w 0x19f40eb87ed0f82 0x1ecc3dd87b70f6a 0xdb4139810c86db 0x1d843a7856117b2) (w 0x28243c48107023a 0x6c0a28149020a 0x1de407780e70262 0x1ee4470800b01c2)) (q (w 0x19f40eb410d81ea 0x75e3da87b30f76 0x3061d680c111e5 0x135c019830309e9) (w 0x238a207c55f14e6 0x10643e1840f0ace 0x9da20bc0bf0816 0x62c0b681ff081e))))) (q (q (q (q (w 0x2e43c68b8b049e 0xb0c01084170e7e 0x2fc0eb81490182 0x1e7c3d981070016) (w 0x1400181030026 0x1edc3da87c1075a 0xdd422740bf80fa 0x2fc3b0811b0f72)) (q (w 0x1b1430e87b3020e 0x1f041d68b9b0d6e 0x280a05fc7b70f6a 0x4643dc8761082a) (w 0x1f0405f874f023a 0x2fe3db87b5020e 0x1ef405c80f50f19 0x6841d7830d1146))) (q (q (w 0x1edc3dc841511d6 0x187408380ef023a 0x62e00580130f3e 0x62e0c581190ec1) (w 0x103e3dd887f0f7d 0x71216fc8c505bd 0x7163d983ad056e 0xb7e58185af05bd)) (q (w 0x11843dc84691225 0x11961bb8350882f 0xd42324c74f17b2 0x99c12446518d3a) (w 0x1edc00989888d3b 0x1a7c35c84528d6f 0xeb4363c3510d83 0x15643dd46d78d6e)))) (q (q (q (w 0x12fc205872f0dcb 0xddc1ba87bf0f72 0x1b5e35b86d706d2 0xc343de83770765) (w 0x233c392472f8d6e 0x157c3dd4735965a 0x10643f6c7350e7f 0x228e35b811b0ec2)) (q (w 0x130c3dd840b0e69 0xc343de88a30abe 0x228e36b872f0d6e 0x4c3cf80f5123d) (w 0xc3407a87bc918b 0x23ae009879f0d6e 0x16c4337809b0b35 0x4c1848635124e))) (q (q (w 0x1e3204dc30f0c3a 0x1bbc04d80bb11d6 0xb1416586ab0ffe 0x1a4447686c50d92) (w 0x1ee420988c5020e 0xeb422583eb1146 0x1cbc35b830d0f7a 0x19f204dc9290dae)) (q (w 0x26c34f83530abe 0x1b5c18687bd0e5e 0x26e1a386b707d6 0x4c3cf8a0511c1) (w 0x1da45018778858b 0x47408c81150f72 0xb2e16286b7020e 0x71635b81c50f75))))))))) (q (q (q (q (q (q (q (q (w 0x1e242b38309868e 0xb2c3a7809b17b2 0x104c5b4409b868e 0xa1c4f5812e8597) (w 0x1f1440082a1053a 0x1d845c084190366 0x22c449d8a09023a 0x1e2430e80e711c2)) (q (w 0x4c3cf85610f7a 0x15a447185650f76 0x26c3d9855b0f7e 0x38416587788367) (w 0x4c3cf893b020e 0x6cc3dc88e10d6e 0x4c3cf809b0f66 0x1ef204dc6b7075a))) (q (q (w 0x2cc5e741b38abe 0x3843bc810b1406 0x4c3cf88e311c2 0x2ce3dc86b70b22) (w 0x6c42b38309116d 0x1f0c059c0b30217 0x250c3e242cb8136 0x252413a898b0b2e)) (q (w 0xce422986bd0d76 0x105c3e24309860e 0xa1c4798613061f 0x93412782c30bd2) (w 0x102c184899f06ce 0x1adc1d68381097e 0x15843de88e1020a 0x238c16580130f3e)))) (q (q (q (w 0x1efc04d87c30216 0x231c38143098ab6 0x1f142d684170c62 0xd6c1c28a9b031a) (w 0xc2428f84bf06d2 0x1ef43df8b810996 0xeb430e85610ab6 0x41408e87890d6e)) (q (w 0x1f0c165810b0f76 0xddc39a409b8136 0x1ef42ea82dd0f7e 0x2f6433e81d7056e) (w 0x2c3a7809b0f66 0x1d843bc8107023a 0x2824070810511c2 0xeb41f580130f3e))) (q (q (w 0x42c3c482cb0d6e 0x22c1fd409b8f76 0xddc35087350d5e 0xa43a7876110fe) (w 0x1efc60c8b3f00ce 0x12d415b87bd0aae 0x16406d82071162 0x4c3cf87bb0136)) (q (w 0x238c35b83ad07d6 0x19442c0408b8216 0xc3427b87bf06ee 0x13d42ac874f1702) (w 0x6c00e80671162 0x238402c861d000a 0x1adc3c4855f0f7a 0x157c26b80130f3e))))) (q (q (q (q (w 0x26e2c8810b0116 0x156444d84650f7d 0x2f6407d830d0d7a 0x4742b2874f0f66) (w 0x157c3de809b020a 0xb2c08587890116 0x22e35b844b075a 0x134c1b68449061d)) (q (w 0x2e64005874f17b2 0x5243bc8107023a 0x38408280e711c2 0x4c435b844b07d6) (w 0x92401487610cc2 0x26e009879f0412 0x1984104814901b5 0x42e009879f11c6))) (q (q (w 0x52407a84d31731 0x42c04d87b901ce 0x92434e8263025e 0x1e2447182090cc2) (w 0x1e7c35b844b07d6 0x2034330409b8026 0xa7c0c5874e8217 0x1adc070877908c6)) (q (w 0x158c3de810b123e 0x22c3e083470136 0x1e7c47080130f3e 0x28a2085c7b90026) (w 0x16f446b87c5082e 0x168c34f891f0b5a 0xddc1d286c31172 0x134c3de87bf056e)))) (q (q (q (w 0x158c2ae874f0f76 0x26c0858b3b0ace 0x22c3e086b70c3a 0x26e1a380130f3e) (w 0x32c02d82ef0bc5 0x1aac326889b0e46 0xadc1fc86b50d62 0x106435b861d0592)) (q (w 0x75e2b387ba8217 0x238c4d580b90216 0x4743a781070f1a 0x42e3e1811b0ec2) (w 0x3ac4708145031d 0x208c0b0827706f6 0x1e7c10486610492 0x46c08582078026))) (q (q (w 0xa6c330410b8a36 0x4c3cf891f020a 0x14ac4ef87c48537 0x2e142d284170792) (w 0x8ac1bd80e7021a 0x1984124816104ee 0x1adc22583eb0412 0xa6c08d80130f3e)) (q (w 0xa6c08587bd0a7e 0x4c07a879e8217 0x3d608587b90a7e 0x1e7c07081a10ef1) (w 0xa410341a18026 0x4c3cf82090492 0x247c08381a0840f 0x3d43de830d040e)))))) (q (q (q (q (q (w 0x1f0c08587b90826 0x1adc009879f0136 0x8bc04dc08b0f82 0x5242b084d281eb) (w 0x3d410486611732 0x1adc22583eb01ce 0x26c3d980130f3e 0x1982045c08b0f82)) (q (w 0x1e7c2b188e3021a 0x26e045845f0026 0x19845cc814909a5 0x1adc22583eb0412) (w 0x26c009879f01ce 0x1b0c1b8805a81eb 0xadc35e874f1136 0x117c35b849f0316))) (q (q (w 0x3843bc88e10116 0x3d448f809b0f7a 0x8ba02dc0130f3e 0x16c0eb409b81ea) (w 0x16e07a88e30136 0x1e243df8b81165d 0x13d42b3855909ee 0x42426480c10586)) (q (w 0xa40f587610b3a 0x18740a48b8b049e 0x1c1c00580eb01ce 0x2e6c35d82750d7a) (w 0x2fc48f87c1075a 0x22c22f88e1068e 0x1adc22580e10ef2 0x4c3cf805b07d6)))) (q (q (q (w 0x541aa400b8e9e 0x1e2424c8bd90f72 0x1eec0e284b50e4a 0x4c3cf874f0016) (w 0x1abc35e889b07d6 0x1f041d68b9b0d76 0x1adc045845f00b6 0xd1c05f82c5068e)) (q (w 0x117c35b844b07d6 0x3843bc88e10116 0x2e02d80130f3e 0x1ee40598b410f85) (w 0x1f04045845f0d6e 0x1ecc49d810700b6 0x4c3cf88e10016 0xd9c2b08458802b))) (q (q (w 0x1f0c2ad87908053 0xb544ed88af0832 0x15943b080290586 0x5425c84bb0236) (w 0x2c3d988b11276 0xeb45cd86bb0d5e 0x39c470805b0f82 0x1e7c35b808b08be)) (q (w 0x6dc471400b8026 0x1ecc07382730ad2 0x2c3da80130f3e 0x1ed425e8406802b) (w 0x1ca435d405b8016 0x159c2b180fb0f76 0x157420583a50f7e 0x1f0c4d584070812))))) (q (q (q (q (w 0x46c077861d1386 0x2c3da8015068e 0x238c02d80130f3e 0x12e427f840080b7) (w 0x39c0db408b83c6 0x3bc045805a8137 0x9cc04d8015068e 0x4c3cf800b0f6a)) (q (w 0x1aec11b8af080b7 0x3bc3db80fb043e 0x132c1a380130f3e 0x1b84541408b8f7a) (w 0x1f0c5a183771396 0x132c04583a51232 0x1e3408e874f0f82 0x1ef417087bb0586))) (q (q (w 0x26c471805b0ac6 0x2c3da827311c2 0x4c3cf80ef0f6e 0x26ac4b3408b802a) (w 0x24642d1840b0f86 0x1ffc07d83a50806 0x2a0c34f86a10d72 0x18742ae87bf06ee)) (q (w 0x1d3c08d80ef0f6e 0xb0c00a8347023a 0x238c2b184d30f7a 0x16c17082730136) (w 0x1ed4009879f11c2 0x247a00ac08b0016 0x1ed400a805b982a 0x56009879f0016)))) (q (q (q (w 0x15743de8b450f7d 0x1ed402d81070ac6 0x1ee4009879f0016 0x1de407787b7002a) (w 0x238c2b480e10f66 0x93200ac0130f3e 0x544878209160a 0x1e7c00587b504e6)) (q (w 0xacc00a405b8026 0x2e00587b500b6 0x1ed200ac3ad0771 0xe4c50b405b880a) (w 0x28c43e0408b8732 0x2ce1d684528137 0x2fe0d381ab012d 0x1312060c4cb1335))) (q (q (w 0x3d622f84691226 0x1eca085c5570921 0x526186810d8ab6 0xd5c2ad85590cf9) (w 0x10b43da83ad0816 0xab42758491015a 0x1ae40a483f48317 0xe3c07a818b0d5a)) (q (w 0x42c3e287bd0a3e 0x2b421687b5075a 0x3d615684eb0922 0x18ec5d98bd91515) (w 0x124421e80f50f6e 0x1e220a4c2ad09d6 0x17ec05b80ef0092 0x1abc29183f90aba))))))) (q (q (q (q (q (q (w 0xd5434f86a112b2 0x5244b587bd060e 0x16443dd867d0996 0x10b43da840b015a) (w 0x42c3de84410ec2 0x131408b8bb30f8a 0x10f407a87b70c76 0x1244275851f071e)) (q (w 0x12442ac87b3055a 0x1242024c4910ab6 0xcdc19040f58ab6 0x5260dd87888217) (w 0xda41d689f31505 0x155425f85ad0f6e 0x1242c88a570bda 0x1ed407a87b30592))) (q (q (w 0x1ef42ac87bb0996 0x13ac24880ad0aae 0x2d3c3db418b855a 0x162425f845f0c76) (w 0x1ef4265818b09ee 0x15642ab8a590f76 0x16443da80f50f66 0xab42758491015a)) (q (w 0x283c25f40f58092 0x1564201805d15f2 0xc34360418b8ab6 0x164452c818a8343) (w 0x13ac02480f5015a 0x1ee2024c2ad0922 0x229c20340ad957e 0x156c056835b097e)))) (q (q (q (w 0xb6c54d40f58092 0x6de2ad88fd0092 0x1ef43e085050f19 0x6dc07a41c58f76) (w 0x6de2ad80ac81eb 0x184207ac0f5085a 0x81e0248ae31492 0x3d410fc55b11f9)) (q (w 0x8be37f87c081eb 0x8de2b4855b03c9 0x2b2139c5c70bd9 0x223c34b429b8e1a) (w 0x27ec30c85f10452 0xe0414d85c70902 0xa7e1a38049015a 0xa7a156c50f040d))) (q (q (w 0x223214fc21f0ab6 0x1242fc87b5075a 0x206c1b342b3957e 0x6e429280590ade) (w 0x1c5446586e31292 0x17c215bc61d0e32 0x1b7444587811426 0xc1c15b85970b5a)) (q (w 0x223445784cb0dd2 0x17e43de87bf0f76 0x117c55f81750092 0x15a43c480ad097e) (w 0xade05684bf0566 0xadc162cbd10f81 0x134c2b487891702 0x156c05684bf0902))))) (q (q (q (q (w 0x12407a821f053e 0xd9a14fc5610aca 0xc01d803f05ca 0x18240d786750aca) (w 0x12142f8830b0bea 0xee33684bf0912 0xfe0d7803d00a9 0xec15085f10c12)) (q (w 0x121414f80f503ca 0x156c05684bf0912 0x15842b48049043e 0x2c4450d8b9a8077) (w 0x4bc28888ae856f 0x12fc024821f0076 0x87c562855b015a 0x19ec49a403b8092))) (q (q (w 0xfec2b486b50f12 0xb4c3e087bb0566 0xc1447d80b90586 0x9b40b6816f0ec2) (w 0xec128821f0c3a 0x12445780f50f6a 0x5b62ad80ad097e 0x172411485610f01)) (q (w 0x87c3c6816d025e 0x2d4c2ad80490076 0x2e6a01dc03b043e 0xa20b6c73d0de6) (w 0xacc0b68aef1162 0x184437f85310f82 0xbd426985690f12 0x117c1a385ed0a12)))) (q (q (q (w 0x2b425f87b70902 0xfa014c0490ac2 0x3d40148609046e 0xec4578485053e) (w 0x156c05684bf0912 0x2ef2014c21f0092 0x5fc4fb864100b2 0x1e7c17a88b7102a)) (q (w 0x182c15085ed0ad2 0x15843de8029051e 0x1efc22f821f068e 0xec02488af0f6e) (w 0xa62ad80ad097e 0x12410f85651535 0x156c1a380290536 0x171c23d89688053))) (q (q (w 0x11dc5ce403b8092 0x12401d855b015a 0x2b2014c21f0052 0x156c01dc8fd087a) (w 0x147c056403f8052 0xa418a855b11fa 0xaa411385a482db 0x3f42a780ef125e)) (q (w 0x29fc2de8ba71052 0xd6c1e582c1098a 0x23f40568477086e 0x12401f802901ea) (w 0xa0a0b6c55b02da 0x2d4c0e2421f83d6 0xa6e1a3829a8507 0x4dc05c839507ed)))))) (q (q (q (q (q (w 0x8a409782670f1a 0xa7e47e861d04a2 0x2e4271890307ed 0x13dc37682b3826e) (w 0x153c14f898d0bde 0x121447e86130c1e 0xeb43dd8049015a 0xb0c0818366853f)) (q (w 0x165c38b86b313b6 0xeb4265829f0b5a 0x1ef42698bd10f82 0xd1c2b087bb116e) (w 0x12414d8acb0816 0x1ed401f84370582 0x1d840b687b701ea 0x23f401480ad0882))) (q (q (w 0x138a14dc5650ab6 0xacc371878d178a 0x257c2cb856f0e2a 0x1eec3de83ad0996) (w 0x1ed43df87b70ec2 0xcdc30785ad0bd2 0x2f4416087c10672 0x2b426984370882)) (q (w 0x156c2b0878911fa 0x102c07a80490ad2 0xc1c0b6803f0052 0x15bc29140298536) (w 0x1594014403f89c2 0x3d60db82f70053 0xa41c6838b0159 0xb0401d875082db)))) (q (q (q (w 0x6dc24084850ab6 0x5b4014804901ea 0x1dec50386f48053 0x1edc014827d0f66) (w 0x3d63de817f08be 0x1baa0b6c0290f65 0x55c030800f0762 0x24f443b81b506ae)) (q (w 0x1bdc37888cb0d5e 0x174c30e817f0e7a 0x9e4056856d1202 0xb243de87c10996) (w 0x1d6a0abc16d0f76 0x1edc4fc87c10b7a 0x5b4480840b0092 0x182452241b78f6a))) (q (q (w 0x99c444427d8b7a 0x168c11080a9025e 0x2a6480804911ca 0x174c2f782510506) (w 0x155c2ac856d1202 0x2b42ae87890bbe 0x3c406a42838f3e 0xdec5378a5e81ab)) (q (w 0x152c522860d01aa 0x2404056855704fa 0x1e3206ac0490052 0xd5c35a867b12c6) (w 0x168c4d681eb074a 0xa0c12880d511ca 0x18742a5827d0bde 0x240420580290092))))) (q (q (q (q (w 0xb242ae85df0aae 0x2b42ac87bb0f6a 0x2cd410340d582da 0x69c14142079202) (w 0x55c2de877f04fb 0x163c0e580ef0f3e 0x10c43da81b701aa 0xaec15e82e705fe)) (q (w 0x177c480840b0092 0x155c3de85590f76 0x356056855d0f12 0x183c10885830505) (w 0x55e056804911a6 0x6dc52980f51499 0x177c480804902ae 0x155c3de85590f76))) (q (q (w 0x1e7c056855d0f12 0x7ac124878c81eb 0x17a43e08b5f0e26 0x1e7c07a85ad0b7a) (w 0x15643dd89010092 0x15743c485570f7a 0xeda07ac0d5015a 0x139c0c08063058e)) (q (w 0x232c49e81b50376 0x257c37b86f10752 0x132c30e830d0a46 0x60607787b682af) (w 0x15643dd816d02ae 0x15743c485570f7a 0x7e40e580ad0652 0x1e242ac87bb026e)))) (q (q (q (w 0x148a0abc0ad0aba 0x25240dd84e7069a 0x1c6438a88cb0dc6 0x1e3409b81570b32) (w 0x15743c4816d0492 0x15643dd84cb0c3a 0x72c05685570f7a 0x234c143861482af)) (q (w 0x2524291830d0f6e 0x55c0f585990e2a 0x1f042a484cb0b1e 0x16f42f285e90582) (w 0x240402485ad0b8e 0x1ef42ac87bb02da 0x3d406a80ad0aae 0x162c2c3820682af))) (q (q (w 0xab42c741f9815a 0x2b4a103c0ad1202 0x294c16081b707be 0x55c0fc82070a92) (w 0xa402480d501ea 0x15643dd85df1202 0x35605685570f7a 0x1edc0bf830d0c81)) (q (w 0xa3c22f847d0f3e 0x184430782070582 0x24042c785e505fe 0x1e242ab87bd02da) (w 0x14c433f80ad0aba 0x184207ac04901aa 0x162c02481f904fa 0x7dc3884157815a)))))))) (q (q (q (q (q (q (w 0x1e320dbc61d026e 0x1e7c0bf81b7181a 0x1f0426581cb0f12 0x2f640dc41b78f76) (w 0x166438c88cb03f3 0xa430e81eb144a 0x2512103c1cb015a 0x1edc1d287b50862)) (q (w 0x6242cb8bcb060e 0x2564494893d0a52 0x4dc0da86630cca 0x5b410382490f1a) (w 0x72c30e855d0f12 0x132c2f485c90b5a 0x3d40ab85bd0f82 0x240402480d50a62))) (q (q (w 0x155c3de85590f76 0x21f43da4207815a 0xca4198806314a6 0x27c0f786fd124a) (w 0x15b42fc85970b32 0x1f0426581cb02da 0x1e343c481790f76 0x5d45b2812f02aa)) (q (w 0x16f42f481b7040e 0x15742ab87bd0b5a 0x55c2e480ad0ab2 0x240406a853101ea) (w 0x2f7438c427d8092 0x4dc09781e104fa 0x1eec014878d16ca 0x6dc0e5861d0f12)))) (q (q (q (w 0x24042e485bd0bd2 0x14c40ab85ad0092 0x155c3de80f501aa 0x5d405685590aba) (w 0xa45ec41b7840e 0x81c5e281ba840f 0x28942cc87191196 0x132c0db824903d6)) (q (w 0x17242de85e90f82 0x3d40e581570b5a 0x1ef43c480d50a62 0x15642ab855d0f76) (w 0x2b448080490c3a 0x1f0439a87b681ab 0x15644e9808b0f76 0x5b405689010092))) (q (q (w 0x109c3da858506d2 0x102c40c890116da 0x1e7a045c0d5015a 0x1c6432180ef10da) (w 0xa3c2d684cb0b2e 0x77430787bd074a 0xcfc57b855708ba 0xbb454787c1073e)) (q (w 0x240402480ad0052 0x155c5ef827e81eb 0x55e3cf80ad051e 0x5fc1a88acf0a51) (w 0x155c3de84cb061a 0x6de0b680ad0f3e 0x1bf40f78b7d0f19 0x14a4291859902f2))))) (q (q (q (q (w 0xd4434f89591252 0x155c3de84cb061a 0x48c2d685e902aa 0xa84151860f025e) (w 0x10d430a81b7053a 0x3d43db87350f6a 0xcfc3e085590f76 0xbb41cf8a8f0652)) (q (w 0xa402485f90116 0x2b42b689010816 0xbe440c836902da 0x161406a408b81aa) (w 0x3545b6867f015a 0x22c10380ad0092 0x122045c0ad1516 0x2b9206ac08b096e))) (q (q (w 0x2e43c641b78bbe 0x27e437241dd8ec2 0x5b42058a270a62 0x1ed40db87c10f7a) (w 0x155c49187b7084a 0xa41ef82bf07ae 0x6de04584370092 0xfd20f7c4771489)) (q (w 0x14c435c8a2708be 0x1c944fc83ad0d5a 0x1ed40f787b7061a 0x102c024834b0f76) (w 0x1ef401487b30116 0x9f62428ab2840f 0x9f42ab8559040d 0x22c3e081b70092)))) (q (q (q (w 0xa0e045851f040f 0x165c3dd84cb0ba9 0x1e3a14dc6ad1252 0x1d8c0af80b9049a) (w 0x9343ca429f825e 0x4bc3b5815f0172 0xa6c0e1829f0e4a 0x70e3da8029075a)) (q (w 0x69c097815f0499 0x1f5446687928537 0xd7c154429f8ece 0xa7c156c0ef0547) (w 0x70c14d81cb0f12 0x17940a78441034e 0x157452685ad0bd2 0x12144a7861501aa))) (q (q (w 0xa0c02485590a92 0x22c3e08207085a 0x2ecc014840b036e 0xa0c04584850592) (w 0x10b43da816d0092 0x1f8a14dc08b040e 0x69c0e1829b055a 0x16b42f285e9029e)) (q (w 0x1524526894f0c2a 0x1241418559090a 0x1f040db80d50816 0x22c1038441085a) (w 0x70e2f087c2829f 0x102c4b188c30e46 0x1874024860f0b5a 0x164423c878d1356)))))) (q (q (q (q (w 0x114a103c08b029e 0x81c0f585ab074a 0xc3426984f70d7e 0x5bc52380290f66) (w 0x4a42ae82a302ca 0x253c17f84d90a2e 0x3542c884790f7a 0x1240a786150116)) (q (w 0x81c39681c2840f 0x102c1518a471356 0x185430785ad129e 0x5940b7812909ee) (w 0xbfc06a84d90a2e 0x22c0a7859108f2 0x3f415441658092 0x5943db8aff050e))) (q (q (w 0x35426281b7088e 0x134c0248615129e 0x11e426c85170252 0xbfc045814f0b22) (w 0x22c06a84c50236 0x46c04541658dca 0x6de1d280fa82df 0x258c0f585ab15fe)) (q (w 0x198c33286b9113e 0x26ac3c681370376 0xa45ec87bb0bbe 0x69c097816f03c2) (w 0x1e24024894f0c2a 0x163c0e5861d0aba 0x35426281650ab2 0x22c0a7859108f2)))) (w 0x4bc0b3815f049a 0x1244a78615034e 0x57e06a81650b1e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123624987840968476690931730),(5,63),(6,56831271426894235342291427456484769871),(9,516155),(10,4722884447410435317822),(12,74962256289190918019350625),(17,1121520014622720153),(20,1695873),(21,62870636635070971071570062),(24,70427603630808318149271692),(27,50179614501320403205255507223513284614),(29,131955959603329),(31,7343118680582060154419973536170054),(33,9150620989088540393569),(36,2064513),(37,13651113095330943262770),(43,918845935957803149),(45,118761350283350),(46,69521536658088626178605256),(52,788223404620783751),(57,74961887142613322904313953),(64,128658296430691),(69,15034163329),(70,574469467897426504580433453201),(71,7896134288640320413774),(76,134704335896755),(77,1139534962686836850),(80,1094498968963309715),(82,16309305491),(84,604188189753744392773382275201),(86,16107962497),(87,6899911046515666509959),(89,1558308699096408138),(95,7674696810111240904840),(96,2332742055024220923773504356761679),(97,100953607963565375965708358),(98,1925166),(102,14698012750),(106,132505715482753),(109,1035928531555958927),(114,123155504037921),(122,4543804511031660006007996779651119),(123,121510464995532),(124,111225787599529898527817745),(125,1558374128562061394),(127,9187573047676051800249),(128,9335106460720444039306),(133,995415378242396298),(134,1974350),(135,79171347030041),(144,123709823328401),(147,222104838832168),(153,7261360160767892004330337663598602),(154,13208413748962376736809),(157,727942899128487870845396770822),(159,123709286916241),(164,11142617080943813640206),(166,9335174031211086225629),(167,133057081974913),(168,1089998668676251814),(169,136904768684149),(171,11585564188522461536303),(172,119857237205085),(174,7627077366491404415415201427030088),(175,72846488548947472332546177),(178,72846488548954619359469697),(182,1056846),(183,119307817394305),(192,1531994),(196,13355924648408021327914),(197,9187564039927108395208),(198,9187577558973267247304),(202,1139547610090455154),(203,70372771192882),(206,128452353101016640017219596),(208,1508764705148780623),(217,1892458),(219,1558374128562102478),(226,4908922549542039583741427319242799),(235,1433702),(238,100065759387671),(241,1094496220117393614),(242,131953275027600),(243,1914089222441615402),(244,1085491218744606873),(246,11585118260682304167978),(247,5132048863433349210006662137102540),(248,1138721),(250,93694038682141518159069203),(252,91281500088015305449005098),(253,9187564045973885362352),(254,34456525915544702910005266),(256,101167352160403),(261,1094498968694874259),(264,139104597278893),(268,9799065734),(269,62476312257366017395436919340032163912),(270,63140926257734053179022696360545189960),(271,172635338530858),(274,83571004678233),(275,139102986346675),(278,1094498966950027442),(279,9003029041347177382002),(283,13892984976),(290,73148498570861901555843206),(293,10537287825),(302,299606879753503323454850826265),(303,111829881547431942942285874),(309,69521389070625237620080840),(313,1139547610493419733),(314,3449203),(317,94909975052706117683920943),(318,9335169527061703041229),(319,172627352576042),(320,85768416796697),(322,9335174031210683580598),(329,1139531665762648237),(338,1139544860908757149),(341,1286234),(343,1135011022027235484),(344,120410079993939),(347,287236849126132929328277053495),(348,220457719136328),(354,76473745587107379573063794),(358,1013428127618662560),(365,127008090284239),(367,2596457950851484363688857282224150),(369,1094478076094898315),(377,9150593985088197378200),(393,6774587278111916776881606179225670),(395,981900729727025290),(396,1094503917168582871),(398,118211594543239),(399,1053963823470985419),(409,1630361895557636173),(420,12765561280205943332879),(421,123709622509772),(423,1504246261309063238),(424,1504246261309063182),(425,1504246261309030414),(426,1504245711217672206),(427,1540279456911474758),(428,981886984086847634),(429,123709286916303),(430,594254744909323559267631226918),(431,123709823778973),(432,1080963428250878096),(433,1085493966315610246),(434,1035928531555958918),(445,102816753819818),(449,1035928531287302278),(451,116562259992721),(465,12987084341976047943712),(471,27506272503543844001349638),(473,1925232),(474,61147003124512628533347499552801423432),(475,3099395317538511470598),(476,576511335945879614),(480,8486488680436113498246),(481,12987084341976316444704),(482,11745304721),(485,8929215044004330766538),(496,73148646198809848877400102),(499,190221686366282),(506,1558296054712647754),(507,1540279456911474710),(508,1540279456911376406),(509,1540278906820018198),(511,9298240005718076661856),(519,100954161410852665025503246),(532,119311441690777),(537,3481903),(546,1117015867454570701),(548,9335147005211651268781),(551,12987084341976316379168),(552,12987084341976316444752),(553,190221619183690),(554,4722803382616941117472),(555,995413179621859474),(565,1837537373954220104),(569,15436898479),(572,1121528813466951794),(579,1121520016233332893),(585,12987016787981636993041),(586,1135028616763613340),(587,106390084321065885076029457),(588,100949106403997718168330257),(589,12987052816778052313120),(590,6774904233079173723743311811403790),(591,1558304301117038671),(592,12322861933837510909966),(594,8966153571994233585811),(598,299615645461932312132019552281),(599,4722645736836559159318),(600,4722911482202137542712),(601,28992077886),(602,126458199138375),(618,1135030266030686301),(630,27918336062),(631,28723642430),(633,833262149740863630),(637,13577312604388663763017),(638,123709622419609),(639,16242155731),(640,28455206974),(645,1121530463137374361),(652,9335169527061702738093),(655,136904298930380),(656,7708172342585058639872490432069675),(662,16175153379),(669,13577366650333038387277),(678,1085495067303846033),(682,9187564039927376863448),(719,1139544312226996437),(724,1094498969097773234),(731,599232499111769452597506064552),(736,1103483625746530456),(741,1080977169931051089),(743,1135041812513874100),(744,1089987120784138406),(746,1974378),(748,116010826260627),(751,1974499),(761,1121523865061097589),(768,100617193644179),(781,1859759),(783,1035943376841654358),(784,35063091961364546388115530),(791,213856219643910),(792,13577366650333239574576),(793,213310893555784),(794,222652312666118),(795,220455571390504),(796,1842038771873669164),(797,123709890977992),(798,17833685210871661313736710),(799,70372704010282),(801,3547451),(802,132506252378321),(803,216059672625224),(804,100952906644960378473758767),(805,316949223900415307494430392345),(806,3547417),(807,2170443156859309931684232843091982),(808,1661872248267030542),(809,3318049),(810,1918659564040838266886),(811,3187043),(812,1504253408134668358),(813,1097786),(814,3350823),(815,218258695880776),(816,133603213631654),(819,38689426536200734379425806),(820,2744623),(821,4612231017210392854588),(822,1139547611231617208),(824,3285347),(825,123709823721632),(827,267427390608980068933149515790),(828,4464548965584470523936),(829,3547447),(830,126458200178759),(832,134705208270977),(834,1080992019110355112),(835,14020088508102268911676),(836,222656742391880),(837,136355885244595),(838,11585118287070851620893),(839,1094495114095239257),(841,111227595520068409375907920),(842,138548934877277),(844,224306009833544),(845,118761685852295),(849,38689574240771459292577806),(850,3514703),(852,138554573062273),(855,3449175),(857,3514711),(860,3416411),(863,3514715),(865,100949254004974105169363023),(867,3357676760570350092302),(869,76473745663680668939722921),(870,37782916796570231252451357),(871,2842959),(873,1080981022584717456),(874,8855450582408893153424),(879,35063091988392191936053318),(881,3481959),(882,1974374),(887,12618090910408166268950),(894,37480832969660159670714408),(898,9335151509361906786461),(899,3481969),(900,128654538801323),(901,4722803380417380991008),(903,3023201),(910,4722780864068108902447),(912,1035943925054292115),(915,133605361385687),(917,28186771518),(920,133605831188693),(923,70372771192874),(924,12987016787981905813536),(925,117655462436947),(927,1925222),(928,4612194984016132833342),(929,38689869460746876463071270),(930,4722888963654916128830),(931,4722803382616404246560),(932,133605831123122),(933,4464548963385447268384),(934,129208120270962),(936,123709555286161),(938,8265069165717538734161),(940,8929151952371149840465),(942,109415387251655096578826282),(943,9150548930945954291766),(946,1089998115900416135),(952,100949475365906288218857486),(953,111225787599529900205940815),(954,21270163250965454835942610632910028832),(955,828762948495360138),(958,34760417753075723381891146),(959,1139547611231781052),(960,9335151511563211866284),(961,85771571437601),(963,1089990971020664967),(977,8265105217604838694970),(978,38689795660246588066226193),(981,100953939941868726341124143),(984,626472924476804479913089728668),(999,7932942226542533370009),(1004,4464634545523806371902),(1005,8486470661088258408595),(1006,1089973376687325319),(1007,599230989209031176004224843936),(1014,581866578439146435807833350158),(1015,15100780686),(1018,32342381650910976496230442),(1019,1035946125889749152),(1020,747786514375139103323181146126),(1023,3449209),(1025,1089991518629257351),(1031,824257699399393415),(1032,8486470663288825249975),(1033,1094495120471548102),(1034,95667176218673),(1035,100949475365906288218857546),(1036,14832836817),(1038,136903627759817),(1039,9335151511563212128460),(1040,9187582063671533584567),(1041,136351858401432),(1042,1089990971021189255),(1043,614074783593735162485695168647),(1044,1139544861915750605),(1045,37783101309046414865981457),(1046,601692661014597148005957615676),(1047,64986625826348286216446087),(1048,13872496542763753201752),(1049,23287824446),(1050,233104854622267),(1051,4722911475605067776056),(1052,4464548965584940433470),(1053,123709823844505),(1054,616567590663134072626495529160),(1055,4612194984015730008106),(1056,4169401060405654708286),(1057,4722848401019082522671),(1058,3099395317540793450536),(1059,38689205305889983759122461),(1060,38689869460746876731506730),(1061,12550488198),(1062,8966153550553756844166),(1063,1508834532660985938),(1064,1139534415280079048),(1065,1094498418939273423),(1066,1094495670428688586),(1067,8892344074405005230233),(1068,12359895052267089952816),(1069,111225640025575111036100625),(1070,38690090848697359413002288),(1071,4237642543515028428393852329292736487647207468),(1072,1094475876803018909),(1073,4722645732437975711782),(1074,91277699689437103546294314),(1075,133603213639863),(1076,1094478076094898346),(1077,4722830383871055749134),(1079,14497235030),(1080,8929291605748087439565),(1081,14497136726),(1082,2213875031463086571542),(1083,11142315338119512449038),(1084,1094477525801844870),(1085,15100682382),(1086,255041945181199821217651351566),(1087,100949475365900790123339790),(1088,14430118089),(1089,576523978249035831),(1090,76473524289237686672859340),(1091,127008090284199),(1094,121504357154906),(1095,136905573990569),(1096,1139547611231568050),(1097,123709018415257),(1098,76473745663681218024767700),(1099,27808651550416138681237526),(1100,3514721),(1101,3481935),(1102,1085491219751575712),(1104,38690090848697359949873208),(1106,13577731441903123890273),(1108,1286278),(1109,1139534415280070816),(1110,1139534414675706009),(1111,139103322218696),(1112,9799065678),(1113,38690238436166247341850686),(1114,1695790),(1115,639022),(1116,1094498968359362743),(1117,106390195055573522660458525),(1118,8929282592500579123370),(1119,1794182),(1120,38690238350584107506073629),(1124,38689795628726339617931296),(1125,3547439),(1126,21435890738124688206222996670974730254),(1127,2810191),(1128,64685131804301781553561614),(1129,139103053766856),(1130,76171182126839191989092411),(1131,3416445),(1132,1932092624492609558),(1133,136901480038553),(1134,12550553734),(1135,8633923006042299809964),(1136,1532038),(1138,1139547611231699122),(1139,8966171583096624423118),(1140,3383631),(1143,1139543211977187537),(1144,537330963638765373199603695760),(1146,134156728017106),(1147,76473745672688418151997656),(1148,1896072624640409638),(1149,1139547611231748312),(1150,16644964481),(1151,8301989706252201984112),(1152,16644833409),(1154,25569525822),(1155,576519580135342127),(1156,8929260079443331440723),(1157,133055537406035),(1158,13208413754460270542886),(1160,127005942538378),(1163,1892398),(1164,136904298914002),(1165,41376927422658410936198717563786805270),(1168,11745247375),(1169,8634067138824709456076),(1172,3416435),(1173,102261762416683),(1174,91277847263391892178780174),(1175,15705333967),(1176,76473745663669672883962008),(1177,13651153631026661179442),(1179,13208332681418425950255),(1180,195164521971718),(1181,13892845703),(1182,3449191),(1184,113643749955255696299327544),(1187,1117027414004408500),(1188,3481963),(1189,130304812941480),(1190,11621966739224950030378),(1191,139104060407989),(1192,9335169527061367455956),(1193,1414193508939948087),(1194,109411771653779054783848495),(1195,6973355707450805149743),(1196,3416427),(1197,11437499272096421175334),(1198,73446966471072129072193565),(1199,35063092006408789468790858),(1206,120960977551494),(1207,1925198),(1208,9335065929424584671392),(1209,136905573990505),(1210,123708816728209),(1211,9298276039463032750258),(1212,465521978879489530049099808910),(1213,136349642858551),(1214,8855450584058294812829),(1215,842274847292006575),(1216,1090000867967975594),(1217,1035946125889749135),(1218,9298276039463033053394),(1219,1035946125889749126),(1222,9187577558973266985127),(1224,85770296074299),(1226,118211594215559),(1227,121510599164104),(1230,127008090284233),(1231,936862535503896711),(1232,134702725243050),(1234,27717009470),(1237,136351656902713),(1238,1099011914909311159),(1239,13577312604388730871887),(1240,13577348635934797389872),(1243,14429134931),(1246,10268844167),(1247,1163297),(1248,75264635363109005894017224),(1249,1121520017039089872),(1250,12618009843415447429145),(1251,130307229155533),(1252,1139513522210095274),(1253,13208413754460270772294),(1254,1121529913046130869),(1255,119859250954375),(1257,1139547611231781084),(1258,134154512908402),(1259,123709823844509),(1260,9298276039463033012434),(1263,1139544312227045589),(1265,74961702814824861019668632),(1266,1139544861982859464),(1270,1040449724778430602),(1271,309517351981630540618521722909),(1272,127008023134343),(1273,1508769654561849426),(1274,264950301641537240492568870991),(1280,8929061901823173083271),(1282,10738606215),(1284,15100747918),(1285,37783396502006285545832488),(1286,13208386729564038815782),(1289,103916265373864),(1290,76473745650166570851860680),(1291,9335174027361318961352),(1292,14497275987),(1293,3039579),(1294,118211594018951),(1296,139103053611165),(1297,133605160050901),(1298,132503232192657),(1302,14497275975),(1303,1139544311555875029),(1306,127008090284167),(1307,8929282601297611768013),(1308,12349530259),(1310,842273747646120104),(1311,1085491220020125856),(1312,1666466566462398514),(1313,37783101309053563839307835),(1314,599233709292125307270466224332),(1317,74962293209714411527602344),(1318,1139544862318362829),(1319,1089973376687325330),(1320,108202698242195238399959087),(1321,136903762043084),(1322,136903761952921),(1323,9298280542513307295960),(1325,1139539913106481325),(1326,1139547609687875765),(1327,8929070911221921120426),(1330,842273746773426310),(1331,1121529912375042229),(1332,1121523863249158325),(1333,1139540462862180509),(1334,1139539913106366621),(1338,1121523865061040297),(1339,113643749955257346237980728),(1341,8966176069101918019757),(1342,896306371543924372040243961903),(1343,9335174031210750632136),(1344,8892393620597372199057),(1345,12322906976431257542726),(1346,130306826453197),(1347,9335174031209609765079),(1348,2974049),(1349,1974318),(1352,76473745663681217957617864),(1354,8929215044004330725581),(1356,118761685901447),(1357,9335174029561080512725),(1358,9150593986187239162008),(1360,1008927827197239452),(1361,36272091640008665385730100),(1362,133605160050835),(1363,1121529913046376658),(1364,8966153565948462915718),(1365,73753441168080973772538068),(1367,1121530463137759433),(1368,1089990971155439762),(1370,626472622208523650349258932396),(1372,1103514962096488631),(1373,8855401009271242760281),(1374,111225898316026437949849648),(1376,15705333935),(1377,9335174027911947329752),(1379,1121528812863414441),(1380,9335174031760506552529),(1381,1139547610023592096),(1382,9731948640),(1383,2974031),(1386,1121520016837714127),(1388,134156727574675),(1389,10537222278),(1390,123709488152729),(1391,114852675792881974466011165),(1392,123709890822301),(1395,981904030141407378),(1397,120960977551507),(1398,139102986313901),(1399,103366643761299),(1401,7933036814230610911367),(1402,124258908258418),(1404,1085491220020134100),(1405,8966135548799832473746),(1406,114852675792886373519163437),(1407,1094498968963571890),(1408,73450582456316567458594962),(1411,118211795869831),(1412,264937908971150434294726705166),(1413,1612398074918617126),(1414,76473561110659443088392348),(1416,111829918476942290041921591),(1417,136905573081177),(1418,1878064824006098994),(1419,15385107038257963032631),(1421,1094495120404390089),(1422,128107601912009),(1425,73148498426729119146459279),(1426,14429134919),(1428,8855419053355559501905),(1429,9335174031210079281335),(1430,12322888959833724805134),(1431,111225898279992691517685777),(1435,13577366650333306880080),(1436,131947905556559),(1437,15100928145),(1438,11745362055),(1444,136904768413877),(1445,136903225057464),(1446,9335169527061367193780),(1448,100617260753031),(1449,136901614297260),(1450,9298276030114432434290),(1451,134156727500975),(1452,12282282131),(1453,123153423212631),(1454,968389381021966478),(1455,287236849716500806075570118703),(1456,1139547611231748280),(1457,131955220553809),(1459,995415378779332754),(1461,102266795712559),(1462,132505379938449),(1463,1508763056686776390),(1464,238048294428722),(1465,4908912642396202648349303235002568),(1466,13355929156955920621615),(1468,1121524415823773900),(1471,891813343278465159),(1472,131951059410991),(1473,109412398870107956040917039),(1475,1824026575072108616),(1476,9298276039463032807607),(1478,123617277286611945135743031),(1479,13208337187768711438383),(1481,109412398870107956041179215),(1482,1094477526070321287),(1483,27717009467),(1484,8966135553199758000274),(1485,190221686366290),(1488,1558298803491717149),(1489,1121528813467697312),(1490,123708548259985),(1491,1139547611231649980),(1493,13872496542763753201720),(1495,950361788171845811),(1496,1139544311153205436),(1497,132506252443793),(1498,1139534415280013472),(1499,139104060121269),(1501,1139544311555612853),(1503,76473745650166568704188588),(1505,1121520017038999712),(1507,9298140851200600817696),(1508,136345952133207),(1509,108202661326189092844003375),(1510,128648968003659),(1512,76473745663672971553325268),(1513,9335174031209408135340),(1514,139100906021032),(1516,113259361722383),(1517,91281500088015305449005094),(1520,134702188298408),(1521,1139534415615697111),(1522,9335174031210683146397),(1523,133602945179801),(1524,8634098644228005576842),(1525,1121529912375025817),(1526,9003105606937009922230),(1527,132503030833168),(1528,194075815280699),(1529,108203104088588605979025455),(1530,139104060407869),(1531,4746653352266148384040906849378363),(1533,1139547609419407541),(1534,73148498539327906729353390),(1535,1085497266528452713),(1537,10738614417),(1538,73148720008353628869181578),(1540,1085491220019675289),(1541,8486484108109022879815),(1545,91277847339953085911261201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e341af88670551 0x57c3da867d119a 0xa45ec816f0ec2 0x1eec0e584c50816) (w 0x7842ae87890ab2 0x18540d3812f02ce 0x1240a7894f0116 0x57e06a81650b1e)) (q (w 0x102c37282c91199 0x1ed43c680290f66 0x1f0a0b2c08b0696 0x22c0a7859108f2) (w 0x1e7c186818082cf 0x232c44d887706aa 0xa43d986b50d62 0x1e7c33b87b682df))) (q (q (w 0xd5c1d288b91246 0x15642ef867d02de 0x1ef401487b30816 0x5941a587b50a62) (w 0x1e2404584fd0ec2 0x53c024815f0a92 0x5be5d98bd882cb 0x96c05583110265)) (q (w 0x32c06483550bae 0x21c326889b0dc6 0xfe446886b50d62 0x21e0e680290cfa) (w 0x1edc3d58acf12a9 0xaa4309868b1246 0x12412786610f3e 0x2ae3de80290f66)))) (q (q (q (w 0x18d45848291024d 0x213401a81eb0f3e 0x5840a080090492 0x129409780ab0262) (w 0x1e243de80491776 0x2d40ee87790c3a 0x7440e68087016e 0x2ecc1af874f0ef2)) (q (w 0x15642ef87bb0cfa 0x59c3b0816f02ca 0xa43d9840b0f12 0x1ef406a84c5020e) (w 0x1ed427e854b0a62 0x1240af85490696 0x22c0a7859108f2 0x127a01ac5570aba))) (q (q (w 0xa43d986ad0d72 0x129445c8358810f 0xd5c1fc83a503ba 0x1eec164855d010e) (w 0x1ef43da855909a6 0x12e421f85570f6e 0x22bc23b848917c6 0x53c3d9803508be)) (q (w 0x22c20580290092 0x10b45608bd0806b 0x22c01a88fd086e 0x21e225851b0092) (w 0x21c3e0877d03ad 0x23f421687b50816 0x21e18680350116 0x2ae08e813f0989))))) (q (q (q (q (w 0x2f643a783770d8d 0x1e2418680290f7e 0x1ed405583ad010e 0xb040248485085a) (w 0xd447e84370076 0xd43df40b58116 0x2dc0558648816f 0x132429186f50d4a)) (q (w 0x1f044e98bd10a62 0x12142168029016a 0xec47e84370582 0x112c024808b006a) (w 0x21e0438789061a 0x226c01082c3069d 0xcc43a86830262 0x1e3409481f712a6))) (q (q (w 0xaa4004837703ba 0x3a43a78ab90f3e 0x1104055810301de 0xc1c3e087bf0f6a) (w 0x17a44a783cb0636 0x1f7c07e828f0c1e 0x121421688710c2a 0xec47e84370582)) (q (w 0x1edc024808b006a 0x13a426940b5810e 0x89c11488e50bde 0x3f42de80ef0f62) (w 0x2e9c4e9833f1596 0x23f421b82c1090a 0x12404580350076 0x146c04387b7016a)))) (q (q (q (w 0x2f641bb87ec810f 0x158c05587890e9e 0x1efc3da840b0052 0x274c51b87b70f82) (w 0x10b402484850a8a 0xec47e84370582 0xd40b680870f7a 0x233c1fd40358116)) (q (w 0xa430e8bda8077 0x7740fb8240810f 0x21c3c48b7f0f1a 0x19ec49e84e50aea) (w 0x30c35386a11196 0x1ed409887bb0cfa 0xc8c20080210abe 0x3b422d80090f3e))) (q (q (w 0x187408180e901de 0xbf4183811b0f7e 0xbec47d87c105e2 0x130c08e83350742) (w 0x2b423b84bf0052 0x22e02488fd006a 0x1e342d68b170d3d 0xb0c5fe818d06a6)) (q (w 0x28d420388810f82 0x12fc1b488fd10aa 0x3bc3cf845d074a 0x22c57580ed0012) (w 0x474014878917b2 0xd402484770986 0x299c3d840b5815a 0x12423b88fd1262)))))) (q (q (q (q (q (w 0x1c6205bc0ad006a 0x18542cb828f16e2 0x271c2d684cb03ee 0xb040c687bd0f1a) (w 0x22042b187bb1006 0x1f041e58a35016a 0x3b43cf8009016e 0x117457580ef074a)) (q (w 0x46c08e86d30116 0x11dc25f84c3022e 0x23f401a80290092 0x2f64062408b815a) (w 0xa454183530f7a 0x20540ba81f8816b 0x18742b189810f12 0x132c01f40b78052))) (q (q (w 0x24f405b87bd061a 0x1a7c35088cb12b2 0x17b430480b50d4e 0x1d3c16182f506ee) (w 0x1d443e084070f76 0x12445781e3133a 0x1efc05680350052 0xfe47e808b0f6e)) (q (w 0x274c061c0a70799 0x220420182c1138e 0x12fc261811d0da6 0xd40148049007e) (w 0xfe04580ad11fa 0xeb436184cb13e5 0x2dc33480b48193 0x1b0a05bc74f06ee)))) (q (q (q (w 0x19f405b87bd0342 0x1d3c1bb80290f76 0x1ed43e083ad0f7e 0x2de04587b7007e) (w 0xd42065ca1b1621 0x159c3c48bd9109e 0x1efc3a783770052 0x1edc2af87bd061a)) (q (w 0x1edc3e083ad0116 0xfc3da80b70116 0x4a42af8552816f 0x193c0a5865a81ab) (w 0x1ef426b8bd909ea 0x159c2a38789102a 0x172406a826f025e 0x14241788b4b0bda))) (q (q (w 0x12fc26183a10236 0x23f401480490c3a 0x1d3c1bb808b0f6e 0xd405689c70f7e) (w 0x22bc3048aae81ab 0x23f401a804901aa 0x136c2be40d5815a 0x1e2440a80870b2e)) (q (w 0x158c46589290e02 0x1ef4353869f11d2 0xddc2d680c9016a 0x21e29883ad0e9e) (w 0x158c38088150af9 0x27d405a87bd11d2 0x13dc17d84bf08be 0x19f416080870bda))))) (q (q (q (q (w 0x271c06a8a9b0f76 0x1f041d680b70a62 0x23f401a80290092 0x1ed404587b7015a) (w 0x1efc3a78377007e 0x2d42648b6e810f 0x2a6c3dd867d17a2 0xddc04587b70052)) (q (w 0x23ec27b87bf0e9e 0x2d602488fd006a 0x22bc50a89c713c9 0x16f405a855f0a12) (w 0xd4024808711f6 0xfe01f80ad11fa 0x21e08e87511769 0x12401a80ad007e))) (q (q (w 0xd3c36783f4807f 0x187c05bc2c9075a 0xddc3db8591079a 0x1efc01a80870e9e) (w 0x2b4240845f060e 0x42c00380030092 0x136401f80290116 0x1f040f180b481ab)) (q (w 0x22c01484d901aa 0x12401a80ad010e 0x22c014831f0e7e 0x11c19040b5807e) (w 0xa401f83350116 0xd405680b5097e 0x11e24489d6807f 0xeb41d2803510dd)))) (q (q (q (w 0x2b644e8bb48117 0x23d205ac0350805 0x35602487c10b7a 0xa41f386cf0f55) (w 0x155c3de830d0f12 0xb2422f80870aba 0x78c3da85590f76 0xd402489df15f2)) (q (w 0xa42258901007e 0xe9404580d50f82 0x89c05840fd807e 0x170c1f485a70146) (w 0x136455540b18902 0x182437283eb0896 0x46c2a180b115f2 0x24043e08047015a))) (q (q (w 0x35402480fd006a 0x11e01f83a50116 0x1ed40f18585097d 0x24043e080fd008e) (w 0xa4225808b01aa 0x11e1d2803f006a 0xcd4045c5571245 0x1edc23b845d097e)) (q (w 0xd401480491202 0x1edc23b85548163 0x11c0588049006a 0x55a07ec03f074a) (w 0x225430a87c1129a 0x1eec15f854902fe 0x155c2ac89230f7a 0x117418380350052))))))) (q (q (q (q (q (q (w 0x15743c4879f0092 0xe64091410b81de 0x7c00b8105060a 0x3b400487dd1646) (w 0x9440e2826901d2 0x155c2ae85f50f12 0x11fc2e9856d0ab2 0x42c469850d11f6)) (q (w 0x42e3cf8049006a 0x1243408bb70bed 0x42c3db4133806a 0xe9402380b101fa) (w 0x11c3db80ef007e 0x2404085803e808f 0xd42f640fd81de 0x2d7c3c4410b9202))) (q (q (w 0x1e7c2ae87bb0f1a 0x4bc0778559158e 0x1f0408585ad0b92 0x14c4480803511f6) (w 0x1242a187bd0a96 0x55a085c03f0b06 0x1e242cb87190c86 0x4bc150855d0996)) (q (w 0x18543e085ad0f7a 0x1eec5268557129e 0x141c50b88d31522 0x124480850d0a1e) (w 0x157407a8788829f 0x15640d387bb0b1e 0xaec23e854d0c2a 0x101c52240f58092)))) (q (q (q (w 0x69c2c7855705e2 0xd447d80290c2a 0x12407a8a17057a 0xd447d84ff1202) (w 0x13fa07ac0491202 0x2404024803511f6 0x185407182a882af 0x53c09980f502ae)) (q (w 0xfc02380fd0216 0x2207ac0491202 0x3bc07a40fd8d36 0x183c2e380c281eb) (w 0x124480803511f6 0xf1a061c0f502ae 0x4ce2e3810b96e6 0xa402489d30c1e))) (q (q (w 0x141c28680f5006a 0x53e480803f0186 0x42c0f185df17a1 0x1434283814f07b2) (w 0xd401480490186 0x30e07a8901007e 0xd402480a90cd9 0x1afc22940a99202)) (q (w 0x1f0426585230dea 0x171c1ec8a5d0152 0xb0409787bb09a6 0x124286850f0a0e) (w 0x1ef41868901007e 0x132c0a9895e8153 0xd447d87c1061a 0x1b940a7c0491202))))) (q (q (q (q (w 0x15242a187bd0152 0x12406185310a96 0x3d43db8047007e 0x30e2ac803e8153) (w 0xb240d38bff0dbd 0x253c3da85ad025e 0x12405a86150c1e 0x155c3de84cb008e)) (q (w 0x2a406a80c30f76 0x3220a9c03f1202 0x2d430787b50b5a 0x1240a983690193) (w 0x155c3de87bb0f6e 0x240405480d50186 0x1220a9c03f01ea 0x1ef43dd87b70192))) (q (q (w 0x2a406a80c30aae 0x32601f80f51202 0x3241b48a750b1d 0x240401a81530a1e) (w 0x25cc06040c9807e 0x2d431087b50b5a 0xc3426580c908be 0x11c01a85570f7a)) (q (w 0x35406187bb0f6e 0xfc07a89010152 0x1384164886e816b 0x148c27b86f1127a) (w 0x1ef418684cb029e 0x1eec05a85310a86 0x1edc05480d50186 0xd4024890101ea)))) (q (q (q (w 0x2142054c047007e 0x2be205ac50d0b1a 0xd401f80b51586 0x2d413980a90092) (w 0x12401a803f0152 0x3061398af8816b 0x132c3db830d0c41 0x117c01f8479008e)) (q (w 0x1242d680a908ee 0x3042ab87bd0f76 0x12401a803f0152 0xfc2ac80350bda) (w 0x23dc28689e48183 0xfc05480b50182 0x2da05ac049006a 0x5543da86fd0662))) (q (q (w 0xa7427f812f01ee 0x14c410b86110542 0x1fd4291859d02f2 0x1e24265879f0b2e) (w 0x15642ae87bb17ee 0xd4043856d0bf2 0xfc054859104fa 0x9d435e89490092)) (q (w 0x1ef418683f50d76 0x155c22f8047016a 0x183a05bc7b7007e 0x2dc25f80c18b0a) (w 0x12401a803f0152 0xf6c361886e816f 0x12fc57c889b06d2 0x18842cb845f0e2a)))))) (q (q (q (q (q (w 0x1eec3de830d0996 0x2dc2d685590aae 0x11c01f80350f6e 0xf6c06040b78152) (w 0x11dc05884bf15f2 0xfc05a80b70896 0x2c60548049006a 0x14c4309830d12ad)) (q (w 0x239c4ef85c30f6e 0x12405480290902 0x2d63de80b10f82 0x117c23b8bf70f6d) (w 0xfc3c480b515f2 0xd40548087008e 0x1e7c2ae80c30092 0xb2401d40b5807e))) (q (q (w 0x26b43da86c303ba 0x239c2e18a2f0f6e 0xa425f8af906d2 0xfc056811b008e) (w 0x1f040548049006a 0x134c3de87bb0162 0xf2201dc0b50186 0x225c0ee88b9014e)) (q (w 0x78c18687b50592 0x117c23b84810f6e 0x1ef426980b50076 0x2b408d80470052) (w 0x2a40248035007e 0x30c3dd80b10f82 0x163a014c03f0aae 0x152c53540359586)))) (q (q (q (w 0xa6014816c8077 0x1fe43d4886b0f15 0x11e1d68b9a807f 0x1d1a024c029172d) (w 0x9d439540a98052 0x269438040b18b32 0x5ac28940b58b02 0x306234895c816f)) (q (w 0x13b2061c0290c7d 0x35635c80c98052 0x12ba07ac02909dd 0x1acc1fd414f8052) (w 0x556482860282a7 0xd420abc5ad0e89 0x2c54276415f893a 0x14020b3c3ad02cb))) (q (q (w 0x79c280416b9136 0x5be18684a082db 0x29a20bcc02908a9 0x17042fa41818452) (w 0x252428041a18bda 0x14cc31281548387 0x71608d88ac82ab 0x22ba0e6c02910d5)) (q (w 0xe8a0e8c121174a 0xa44d241d786e6 0x184c2e3835a83c3 0x4b45df41e7897e) (w 0xdec2a1870883f3 0xc340b64207976e 0x16ac052845682db 0x9be01484b28453))))) (q (q (q (q (w 0x155c2ef822d11bd 0x3ea102c205025a 0xc34229422d9216 0x1e4c3c78797075a) (w 0xa0e4e587ba84e7 0x1a62148c01f0cc1 0x1e5214dc40d0822 0xa7e3ce86291282)) (q (w 0x1d1a151c16b0d85 0x1c2a156c62708e2 0xb2e00982b38052 0xb4e16488d909dd) (w 0x139a16ac0290e55 0x17209cc4cf0272 0x14a202ec9c3085a 0xb7601481c38386))) (q (q (w 0x218a172c0291085 0x19442bf42e78052 0xbbe4be839c85db 0x34c06b8301132d) (w 0xbde1b984ac81a7 0x2f0a058c4cb0161 0xbe65708975023e 0x2b2a02bc33b00ad)) (q (w 0x2a6a17dc8ab15aa 0xa4a184c35b15aa 0x22f2149c4850542 0x12c3f2430b866a) (w 0x2c277404b8fd2 0xc46359830f8052 0xc3a18dcabb0fe5 0xeb4025431f91b2)))) (q (q (q (w 0xf6c1e6404b8b36 0x6160c281ae8643 0xc8e2e587550fe5 0x23e18d8373011d) (w 0x15e218dc37706a5 0xfe2174c2e905d6 0xcc620a83298172 0x299203cc0790209)) (q (w 0x10a0e3c075038e 0x41c49d40438052 0x186c278884c866f 0x824002824f014a) (w 0x13c44b784d286bf 0x2e621b6c209049e 0x17a4203837181de 0xa441af82a11712))) (q (q (w 0x5842d2822b025e 0xdee104824f0492 0x9da1b8c20906e1 0xdc454c85e90f9e) (w 0xdec4348a7b0ad6 0x5841af814b025e 0x9242d2822b049e 0x43446e81618412)) (q (w 0x23721b6c36d06be 0x824127836d028a 0xab43dc436d86be 0xe1c08087c50ef2) (w 0x2e04048811d06d2 0x24ec070810710c6 0x93c06d8131002e 0x1ecc2ad856506ca)))))))) (q (q (q (q (q (q (q (w 0x1140c3819f0346 0x1e24014828d02ea 0x97c3db41018016 0x1ef43dd87b50f82) (w 0x97e39582750347 0x15942b0802901de 0xab61b681eb0016 0x1ef43dd80b10f81)) (q (w 0x79c0f740b18052 0x2a520f7c4770a3e 0x104c418437188fa 0xe1620983c286f7) (w 0x5041c6c2670499 0xe562de85a2871f 0x2212102c55d0409 0x189c45d439d857e))) (q (q (w 0x8061308200873f 0x2192130c0050781 0x18b40eb43a9856a 0x1ce315807283af) (w 0x27ba1b1c00506c5 0x2c1f043b188d2 0xf1e15e883c8783 0x193a1c1c0050705)) (q (w 0x188c16f40138026 0xf2600584b285bf 0x22ca103c12d040d 0x189c46043cb8c4a) (w 0xf66314885c87af 0xbba114c5a90451 0x2c05842ef857a 0xd76005835c8163)))) (q (q (q (w 0x21ea099c5e50265 0x174c03943e180de 0xd8e2ac836280e7 0xf021f3c6291141) (w 0xad433343c18052 0xfa631688c8856b 0x71a177c2bf05dd 0x16f4099407180e2)) (q (w 0x102407489ec8267 0x2bf20e3c3bf01da 0x302c3eb43eb852e 0x1b320afc15f06a6) (w 0x2644c644018a66 0x5ae0b5887e8133 0x594494804b1211 0x101612c84b08097))) (q (q (w 0x1f2c3f883ff02d9 0x274a1ffc6a90fc2 0x1efa20bcba71296 0x1eec3e1876105ee) (w 0x274a17bc7b90f66 0xa92213cba7035a 0xb241ab42a58b8a 0x45608a8a04887f)) (q (w 0x1074211825b04b9 0xd9c16184e484b7 0xea409b80590aee 0x1ee212ec369056a) (w 0x2ce422840438086 0x1e5405c876a883b 0x1ee2211c43f07ee 0xdcc3d644478f06))))) (q (q (q (q (w 0x116618180d888af 0xc4e1a7832b0625 0x288416085490c29 0x2f405d86548657) (w 0xe5c17c445b84ae 0xe6c17742f9890e 0xb341a5838b027e 0x216459642ef92ea)) (q (w 0x1d7c14f438b89f2 0x17c0ea887c853f 0x1eec53b87c288bb 0xa44d287230f7e) (w 0x1eec55e87c288c7 0x2de2232c0290f7e 0x2bb423cc4850902 0x2c014801488f7))) (q (q (w 0x2bb424ec45f0923 0x1c0459787c88943 0xa40f289a50ad2 0x13dc0e587510ea6) (w 0x1284457850d0fce 0x12860058aed08ee 0x1d62252c0290a01 0x129444d86c30ea2)) (q (w 0x11dc3f48809068e 0x1d440f244ad95da 0x22bc25687d10ad2 0x1dfc3fe880515da) (w 0x128400581a70352 0x2bb423d88af0a1a 0x2bb445782f510e6 0x1e3c1d682b683cb)))) (q (q (q (w 0x1c7215bc7c90f42 0x1e4c3c5847b8052 0x294437184a48943 0x1ea406583f4895b) (w 0x128425687e31212 0x1e6a065cb6b056e 0x32c3fe87d1095a 0x16dc3da878916d6)) (q (w 0x30142b0840701d6 0x22bc28482f50ac6 0x184418385ad0bce 0x4b427b81e51302) (w 0x121422f819f0252 0x11dc0d381a90efe 0x1dfc3e040cb95da 0x7960d381a9033f))) (q (q (w 0x124457684770f6d 0x1ed40f28aed08be 0x914300872083cb 0xb6444981a101ee) (w 0x22bc17882d705a2 0x1dfc06581e5080e 0x12140d381a90252 0x1192065caed08ee)) (q (w 0x1efc3a787b306ee 0x32c2e686108343 0x6a40d38aed0902 0x23411b41e5825a) (w 0x156c1688565016e 0x7940f1835b12e2 0x11dc2428481115e 0xd52046c0cb15da)))))) (q (q (q (q (q (w 0xd4205bc5011136 0x132c4e541e5861a 0x14cc59b42378592 0xb5e2de888e856f) (w 0x8b601488330459 0x1eea17ac17f0e6d 0x1f421a8c7bf07ce 0x59e3e387c902ce)) (q (w 0xc3428089490a45 0xfd601487b70f7a 0x2c0b3851f03cd 0x24121802082cf) (w 0xe845a582f105fa 0x12fc261811d0206 0x3ac0b383470a3e 0xa4c01483211232))) (q (q (w 0x2bbc2a582110b5a 0x18540d2828d03d6 0x147c07e41038542 0x40c07881ef142a) (w 0x296c10882930b8e 0x18540d28aef0a96 0x21c36940f18542 0x7ac2d680b10aca)) (q (w 0x152c52d81a5051a 0x12fc2e682a10c2a 0x4b410880f1128e 0x7ac014825e81e3) (w 0x15940d282a1051a 0x3dc00580f108ee 0x2bbc24083cd0526 0x3c423b81a50542)))) (q (q (q (w 0x4040f580b081fb 0x18442b485ad068e 0x15842b282a101fa 0x61c0758c0481fb) (w 0x3c423b82930a8e 0x147c06581848203 0xf61508293007a 0x32c0e085e90499)) (q (w 0xf459d8055035e 0x2d34308856b0306 0x12241508293025a 0xf607e810101e2) (w 0x15ac3bb807112f1 0x8dc3f1405595de 0x1c63f587e50fae 0x6a40d280eb00a9))) (q (q (w 0x3f408082a1007a 0x1561a5899c807b 0x1f043da849d01e1 0x3c425185f9111a) (w 0x3f402a88ae81fb 0xf60788293007a 0x1204457864503f5 0x14642a5851f0196)) (q (w 0xa8414980f1007a 0x2e545048822807b 0x694004877f10ce 0xf443482e306be) (w 0x2e0407c403d8542 0x2aa202ac7bf0e9e 0x18415a40cb800a 0x2ec0fa40f182fa))))) (q (q (q (q (w 0x19b416b8a1281f3 0x134405240fd974e 0x40e2458bb08203 0x1ee20b3cbed0be1) (w 0xaa20bec7610502 0x2eec2138ba71656 0x61e209870a830b 0x2da0d2c17f0751)) (q (w 0x2de0058029096a 0xeca0d4c067117d 0x2c3da802902d6 0x1d3c02c873f02d7) (w 0x22fa066c0cd0352 0x33606683bf143a 0x16443585571701 0x1e242af87bb0052))) (q (q (w 0x21020d4c06700ea 0x1f0c21687b908c2 0x1edc2ab87bf06a2 0x105a0e0c40b0016) (w 0x17541a887c304ce 0x80c12881c10f8a 0x6a43c680db049a 0x146c0f184070816)) (q (w 0x6c00e855f0016 0x22c403b8075019a 0x22c43a7816b000a 0x1eec002805900ce) (w 0x2e9431d40cd8abe 0x3f621380fc82d7 0x1edc3de830d016d 0x20dc1f8823e8353)))) (q (q (q (w 0x138c26786db0c72 0x12cc33d85010dc6 0x79e07184468383 0x1d2a0f7c4f917e5) (w 0x7ee20981f58016 0xc120c3c029030d 0x285410880ef1042 0xda422f815906e2)) (q (w 0xe7c1d184550f8a 0x41c08e87790f72 0x2694362893b022a 0x5c00f80290016) (w 0x13e43e18b49025e 0x4c4506814109ee 0xa400585010dc6 0x7e3de87bf0f82))) (q (q (w 0x102c1f681570bd9 0x13dc27c87c3003e 0x1ed40988a0d0e86 0x1f043de84cb0f7e) (w 0xa400585010dc6 0x293c156824e803f 0x1eec00f8157868e 0x242b085650ab6)) (q (w 0x80e0f58906803f 0x1ac566425f849e 0x117c07e87c28503 0x1d1c192840b0d1e) (w 0x41c19d87c50746 0x25404885330ae6 0x218c18381cb0a4e 0x1ac0988017133e))))))) (q (q (q (q (q (q (w 0x1ef40bf855b0f7e 0x269436288b70f3e 0x2c2b085011292 0xa412f8029068e) (w 0x15843de88b70f3e 0x1d2200bc34706da 0x134c00b83870406 0x15842b288b70f7a)) (q (w 0xd1c1b6879f0052 0x1ae1a887c2802f 0x2400f80170501 0x1efc5c08630802f) (w 0x218c098825e803f 0x2c0bf855b1702 0x1ef43cf80918052 0x80e2b08347116e))) (q (q (w 0x55a12fc01701de 0x156c40f8381133e 0x11a418387b90f8a 0x114c3bc845f02b2) (w 0xa400580e1002a 0x1f043da87b7075a 0x1d142d6834706da 0x132c12f87b7075a)) (q (w 0xc3c35f85650f76 0xd1c005836d0f82 0x5c10180090052 0x562b087bd0f6a) (w 0x5200bc04b09d9 0xfda025c003000a 0x1450041578d66 0x97e2168a988407)))) (q (q (q (w 0x264124404b8096 0x156c2b2831d049a 0xa0601483c88133 0x4bc5e3870502b1) (w 0x99c2f483150672 0xda404c8af304c6 0x1e7c38584550122 0x15a400587890052)) (q (w 0x10c4205804b0f72 0x1400a8a9914a6 0x2462b087bd0006 0xda41bf8af30e9d) (w 0x584412870b062a 0xa42b084d30122 0x156c3df800b0ad2 0x102c2b2804b0f72))) (q (q (w 0x1400a8a9914a6 0x1efa025c3370006 0x2463dc874f0926 0x82445c80a71731) (w 0x4ae09583608133 0xf9a0b0c9850805 0x17c0f242678826 0xab608f82ee8553)) (q (w 0x6b40d580310b1d 0x7a431d8c088063 0xa842a586148357 0xb2420983f8835b) (w 0xbbe12c823e85c7 0x1cda178c4190651 0x4f41c642fd8052 0xa344d08a3d156a))))) (q (q (q (q (w 0x11341a7413d8f02 0x5140a38072860b 0xc560148836828b 0x1672192cb8110ed) (w 0x18bc32f81f30756 0x150437e86f90df6 0x440cd815b0ae2 0x6f443182eb0072)) (q (w 0x1b8c25988cb141a 0xcb427689290a02 0x1f620e1c4cb0386 0x288c57c41f38016) (w 0x3f423c88fa85d7 0x78c58d863a8653 0x35606a849e865b 0x104425583af069d))) (q (q (w 0x1a9416482d307f6 0x2e6a169c4ef0d66 0x10fc1fd84a707de 0x18c16943378592) (w 0xcdc25583ef165a 0x13bc35286b30d7e 0xc16182845085a7 0xd541868139075d)) (q (w 0x12a431986570692 0x1b8c182836f06d6 0xc3c28086bf1132 0xb241d383ad0016) (w 0xa1614287c08273 0x1e62182caff0f81 0x121a19bc76f0172 0x28fa19cc4830c8a)))) (q (q (q (w 0x215a19dc0ad17c6 0xd260f480ad115e 0xd46409855b03c5 0xe94264859515e9) (w 0xdbe1d2815686c3 0x274a1b8c8910f81 0x1bbc3da438183c6 0x11721c3c40b085a)) (q (w 0x32c3e0438d86ee 0xe7e46a879e8197 0x1efa05ac0290169 0xefc3e042838506) (w 0x84e2c88212874f 0x1f021d4c5a50f81 0x21e43e043ab8b46 0xefe2d087c0875f))) (q (q (w 0xe8a1e4c5910799 0xa41e143a38052 0xf362de87c08787 0x176a1f6c5c30f81) (w 0xa42ee43fb8052 0xef61de87c08863 0x181a226c0290af1 0xa42bd44538052)) (q (w 0x1176014860288ab 0x1142227c029089d 0xa430244518052 0x82610487c088cb) (w 0x1f0223cc5bf0f81 0x16444a3420d841a 0x122e45c87c08903 0x1f02249c9d90f81)))))) (q (q (q (q (q (w 0x19843e0449d93a6 0x129e4ef87c08943 0x25421cec39d0f81 0x28bc3e044ab8b22) (w 0x12be01484b0895b 0x1f020aec02902b9 0x1d243e044b18e62 0x12d62cf87c08967)) (q (w 0x1f0210ec0290439 0x16443b244b79026 0x134654387c08977 0x1f0226bcaa50f81) (w 0x164452744e79602 0x86e014821a89d7 0x295a276c5911645 0x3fc3e044ef8b22))) (q (q (w 0x13d62c884fe81ff 0x1d0a27ec0290d45 0x2d5c3e044ff8052 0x14164bb87c08a03) (w 0x192a283c5910a31 0x16442e7450f8052 0x144e2c88b4c8a23 0x1f0228bc5911569)) (q (w 0x2bec3e0451996c2 0x14a653f87c08a47 0x1f020cbc029032d 0x1f02295c029105a) (w 0x2b643e0453f94f6 0x148601485208a83 0x1f022a1c9cd0f81 0xa442345499732)))) (q (q (q (w 0x154e01488488a9f 0x297a2aacbe70f81 0xa4441456f8b22 0x15d601487748ae7) (w 0x2ff22bbc0290f49 0x21843e045798b22 0xc6618c87c08af7 0xf022bec02915bd)) (q (w 0x21343e043c18b22 0xf1e1e387c08aff 0x1f0200cc0290031 0x2843e0420b8416) (w 0x16062c887868143 0x20922c2c5910ba1 0x214c3e045878b22 0x9162c882448b13))) (q (q (w 0x1f02052c0a50f81 0xa415a41e383c6 0x162e47387c0856b 0xd722c6c8550f81) (w 0x2f943e0435d8052 0x112622487c08b2b 0x1f021dcc0290771 0xa406045979262)) (q (w 0x1b2c3e040c18f82 0x167e2c887dc8b37 0x54213ec59104f9 0xa401f41518b22) (w 0x42e2c8810a807f 0x1f021cac3950f81 0x5343e045a191f6 0xbb601482ec829b))))) (q (q (q (q (w 0x5b2114c2290f81 0x8143e0416d8052 0xa8e01482a2840b 0x1f021c2c0290709) (w 0x16440d1436d86da 0x2c62c880b08347 0xc2a174c02905d1 0x1644558430b8b22)) (q (w 0x71e0e387c08b47 0x5921afc35f0f81 0x2e543e041658052 0xc862c883208b4b) (w 0x1f021f5c02907d5 0x2a9c3e042918522 0x109e21387c08b4f 0x1072116c5910459))) (q (q (w 0x2f4c3e0441d8052 0x16ae39387c08b53 0x1f0212ec02904b9 0x105c3e042a5854a) (w 0xe2e014838a882f 0x10122d8c029120d 0xb5c3e044058052 0x16de34787c085af)) (q (w 0x3c22dec8670f81 0x40c3e040f18052 0xbd601482f48207 0x1f02080c1010f81) (w 0xa400b40cd819a 0x164410140178b22 0x3f607e87c08407 0x1f020b3c1670f81)))) (q (q (q (w 0x6143e0416182c2 0x26604c87c0830b 0x4f20e0c0290381 0xa40e1413d8b22) (w 0xbae17587c08387 0x1f02194c3290f81 0xa4169432d865a 0xa6014813885a7)) (q (w 0x1f0209cc3510f81 0x2fac3e043518702 0x52640a81488703 0xba090c16b0241) (w 0x35c06c81630232 0xbe12180a3000a 0x84c01780a308b1 0xbe1348bfb0bea))) (q (q (w 0x3d4051c6bf01f5 0x15a44ca83a50016 0x118a06cc0ef0ac6 0x14040b1c5ad0016) (w 0xcc0b481c90516 0x10ac1fe89ab0042 0x862b3855d085a 0xe844e381630c1d)) (q (w 0x165c25f82d91356 0xf240f18021080e 0x159c2ae80050daa 0x282406c80ef0ad2) (w 0x8603a8105023a 0x102c4d5800b00d5 0x157401084031232 0x8603a8a090ace))))))))) (q (q (q (q (q (q (q (q (w 0xf4143828b0279 0x157401084a116a2 0x9da010c0d90ac6 0x13cc34288f10bda) (w 0x2d44110828b0a22 0x1574070824d0942 0x47450480d90ace 0xce0108075020a)) (q (w 0x72409582af0add 0x4ae36a83c880d7 0x12e425e83450695 0x14c2a8812b0806) (w 0x384002806b0306 0xc2b483270aba 0xcc08e80d90ac6 0x3bc0108075020a))) (q (q (w 0x3d41d280a28067 0x1ae005816100a7 0xcc03580531231 0x15a430d80210016) (w 0x6da010c0ef0ac6 0x158c07a86bf0ad2 0x100c20580908067 0x784362855d0066)) (q (w 0x1d408281070016 0x932019c02101de 0x26ac17b4053904e 0x159c2ae810700a6) (w 0xf1401080d90ad2 0x14e03a81050066 0x1ae2f281330805 0xc840b985e90805)))) (q (q (q (w 0x143c0819500d6 0x100c1d283b880d7 0x5e4054840b1652 0x157426a800b07fe) (w 0x1aa051c5690ac6 0x4bc204802705b2 0x1e040ca81f90642 0x6fc0c182890146)) (q (w 0x157430d800502ea 0x9e2b485670ac6 0x7643428181025d 0x9c0e4828d00d2) (w 0x157408380ef01c2 0x41401080d90ace 0x86019805300ea 0x2f84097897f0bdd))) (q (q (w 0x72403481d90d0a 0x159c2ae80210516 0x14c03a803301b2 0x1eec3ae87b68043) (w 0xce0ac849e804f 0x14e005846901a9 0x39c07580210011 0xa64290827e8043)) (q (w 0xdd4054406988d2 0x117c5fa406b8f66 0x1ecc1d887788147 0x13e450640d58f7a) (w 0x4ce0fb80b081b3 0x2fcc3c6413d8f1a 0x16c20b1c7bb0f7a 0x16b4257416983ee))))) (q (q (q (q (w 0x1214222416b93aa 0x60615d8a9c82e7 0x34a0c1c4f702a1 0xbb2069c2bf07ca) (w 0x7ac4ea41b7861a 0x72623080a8837f 0x128c2238bc902f1 0x1ee4209817883b3)) (q (w 0x77c22387c30016 0x84e23b847f08be 0x24f41b48bff09c9 0x117c16482d51072) (w 0x15743c481370016 0x1ee43d987bb0a96 0x84c2ad85590f86 0x3da109c4770f6a))) (q (q (w 0x3de23e8213074e 0x148a109c3691071 0x19f41ab4243814a 0x2c16a86af0f6a) (w 0xa263da8b5b04ff 0x9fc144840b15f1 0x90c1d283a70f86 0x6b425a855b0bbe)) (q (w 0x15642a580f70462 0x1434564858e81ef 0x67c23e81a7142e 0x152c07b8427079a) (w 0xdd45f7858e81ef 0x2a628680a906d2 0x76c3c4805f0399 0x2a43dc405f8396)))) (q (q (q (w 0x11dc469810d0153 0x76e005854b08be 0x76a121c3991501 0x234c2868243088e) (w 0x76e23f84770a96 0x16b42ab81330f3d 0x76c0d682110ab2 0xb943de413381ee)) (q (w 0x155c3c4879f03ee 0x141c150828f0aba 0x12ba07bc0f70266 0x53c0fb87af0f46) (w 0x12ac1538aa08267 0x76e15e854b0a0e 0x1e8c1f781f702c9 0x1ed43e184af0266))) (q (q (w 0x4ce08380ad0016 0x84422f88390f71 0x1f0c0ef8a4b06d2 0x152c0948705088e) (w 0x41c056800b0f6a 0x2b40ed81330b5a 0x141a099c10701ee 0x69c28341db854e)) (q (w 0x5cc16082ff0b1e 0x8442a5881907be 0x4ce09681330902 0x4cc09682a10a25) (w 0x104c25741338a96 0x1ed400587c30f72 0x5ce2a586110b5a 0x123c55083931495)))))) (q (q (q (q (q (w 0x163c17f84c68423 0x102c257427f9496 0x5cc3e18645098e 0x18442d683ed0016) (w 0x5ce09981070a96 0x4a4253864504fd 0x292a13fc1070a96 0x4a401880bf005a)) (q (w 0x34c0be402d834e 0xb45b683ed0c1e 0x69c138827f088e 0x8c40998173054e) (w 0x41c2a58129025a 0x35c1ee84028063 0x5f45b681070852 0x152c223802d0726))) (q (q (w 0x4b413882a7020e 0x41c118833b0252 0x18542ad81e2817f 0x2fc06bc54b0a0e) (w 0x22018c0f70062 0xc3423d413383e2 0x13c3db87bd02b2 0x1ecc3c48193035e)) (q (w 0x77c2ad83c50aae 0x1e7c00380f70a96 0x1e018897b01ce 0x1c027c0dd088d) (w 0xdd441c40078f72 0xec22f855b0f66 0x2c3a784470f86 0x1ee407b80d70f6a)))) (q (q (q (w 0x25ec0038133137a 0x1140d740078062 0x1162a581df009a 0x41c4bd8349000d) (w 0x56410940078062 0x1f0c3dc8447005a 0x41c07b854b0692 0xc44bd800b054e)) (q (w 0x1e00380bf0f6a 0x1eec5d082d30051 0xa600587b70ef2 0x226c1a887b50f72) (w 0x1ecc06486b9094a 0x1e243cf85730016 0x3dc2a5855b0aba 0xa841538559051e))) (q (q (w 0x23bc565402d800e 0xb4018c1071746 0x26f4004402d800e 0x9aa05fc0e7009b) (w 0x1ee401487b50852 0x14430a87b31542 0x1e2405f8193035e 0x129444d83c5008a)) (q (w 0x5f400580c90d72 0x77c2ab855b0ab2 0x152c07b802d088e 0x11628682428053) (w 0x152c0228a210075 0x2fe59e8788808b 0x22043da40d78012 0x15642ab858f002e))))) (q (q (q (q (w 0x5e2d6850d033e 0x1eec0b2899d0e75 0x17b42d6801700be 0x288452a850d021a) (w 0x1d843a787b7091a 0x3843cf81f7021e 0x3dc0058029008a 0x1c2a5802d033e)) (q (w 0x16b42ac813c802f 0x1e7c00b861714da 0x3842a5819f0462 0x1ee4003802d0052) (w 0x1852003c0070062 0x5e153854b0912 0x2884086854b0151 0x117c00b800b000e))) (q (q (w 0xa60ed80178076 0x1ed40f182d10271 0xcac0bc83850816 0x78436281030f72) (w 0xa430a845f0912 0x3dc00382a70a96 0x5e00b87c30016 0x2c3dc806b0e9d)) (q (w 0xb65c787ba8053 0x15ba018c00b029d 0x4343de818902ea 0x1e7c3de82a10996) (w 0x4b411885570f6e 0x3dc00584a51292 0x16b409e403b8f76 0x15cc14785570c22)))) (q (q (q (w 0x156401d854b0462 0x11620581668077 0x117c1e685df02f2 0xbd42ea405f884e) (w 0x842054c55d0f12 0x18543a784b103be 0x1ee40ac806b0542 0x156c2a581290f3e)) (q (w 0x5c00380f70bbe 0x40e054803b0016 0x1e9a087c1d90f69 0x40c0cf82a100be) (w 0x1c2a582310152 0x109a003c03b0016 0x6b43cf405f829a 0x163c04682288207))) (q (q (w 0x8ec21881eb09ee 0x12bc33d87ff0816 0x155c269826f05aa 0x18442d687bb026e) (w 0x15743c4879f0542 0x2c05481030ab2 0x1c2a584a70c8a 0x224c4bd41338076)) (q (w 0x40c45781330273 0x17c05484a70c8a 0x1f0c2a580070076 0x1e01d800700be) (w 0x17e3d98bd90351 0x156c04685d50a36 0x102c27b82430b1e 0x1ffc3e184af0862))))))) (q (q (q (q (q (q (w 0x16b400580f705aa 0x22bc2ac855d0f12 0x185430883e30c8a 0x152c003828f033e) (w 0x22bc32281390076 0x18441f1803b033e 0x152c003828f0c2a 0x156c0f1810e811b)) (q (w 0x77c3dc845f0016 0xf8c247833d1496 0x23455081290c22 0x67c00b861501ee) (w 0xec2a58007051e 0x5e1bc8450800f 0x205201dc08310ed 0x1eea041c1b1009a))) (q (q (w 0x52418d84dd02a2 0x2d446586a509ee 0x2e04005826f01ea 0x1d3c1bb87890ada) (w 0x6c00e80590942 0x23645880671242 0x1ef407784fd0f6d 0xddc02c800b019a)) (q (w 0x2a645880670e9e 0x1eec05481830169 0x164005878d039a 0x15b45c0801b003a) (w 0x1d3c1bb89210f12 0x23604688b100ce 0x2382054c1cd0f75 0x294273408d811a)))) (q (q (q (w 0x3de2d681be814b 0x1b14081c00b03c1 0xaca094c3c3021f 0x54c07a41338016) (w 0x1de4234866a81eb 0x116a09cc7c50f6e 0x26443e2414d8072 0x11e2348046829f)) (q (w 0x54e2fc82ab029d 0x59e34388d70191 0xfea0b9c42f0805 0x2c07a41798816) (w 0x1ee40c387c281eb 0x53e0a7879e8307 0x1efc3cf84010f89 0x61e3bc87b90f7a))) (q (q (w 0x125a0c4c0190f71 0x83a0c9c6310e1e 0xdfc0c941a7844e 0x6a61e481e28327) (w 0x3f20d6c0b905dd 0x9320d7c40b08be 0x2be0968263015e 0xf3407e8a4d14a5)) (q (w 0x2bc1c7812e825b 0x2c04082dc837f 0x4fc4e141d98a36 0x11ec05182f483b7) (w 0xd5426f892c8147 0x14c405141df97b2 0xc340bf800b02da 0x4b60f1812c83c3))))) (q (q (q (q (w 0x77c0f8c0dd0495 0x9bc16e86a51196 0x7843e280d5061e 0x1eec28d83470016) (w 0x19520efc30d02fe 0xc3405141e182b6 0x146c0bf80d50f8a 0x14c40b640a3868e)) (q (w 0x28e0bf800b0146 0xbca06ac22d0f69 0xfda0b6c40307be 0x184317420f8622) (w 0xb2418f421180c6 0x7ac2d683a88427 0x8a620982ca844f 0x2722121c4150745))) (q (q (w 0x322125c12f147a 0x72c04b40c98016 0x43c227426386d2 0x65404d8276821f) (w 0x2c09b81ac8137 0x130c241835a835b 0x2c257426b898e 0xb3424284c484df)) (q (w 0x6ee00581ba84e3 0x6d20dcc00b0371 0x2c0de41b58016 0x8f6005823c837b) (w 0x8ea11fc00b047d 0x2c120423b8016 0x9fe00588408483 0x1292144c00b05a9)))) (q (q (q (w 0x2c48d428b8016 0xa660058740851b 0x143a153c00b09fd 0x2c01b42af8016) (w 0xace005852a806f 0x154a15dc00b0cf1 0x2c17342bd8016 0xb060058574857f)) (q (w 0xf2a166c00b07cd 0x2c2bb42d18016 0xb56005831485a7 0xfa216cc00b07ad) (w 0x2c1ec42e78016 0xbbe0058bc685db 0x552179c00b1071 0x2c16e41558016))) (q (q (w 0xa8e00582a285bb 0x8b20b2c00b02c9 0x2c1fa422d8016 0xc46005840485ff) (w 0x2d207cc00b01f1 0x2c0e040b58016 0x70e00581c28383 0x4e20a4c00b0291)) (q (w 0x2c0c141398016 0x99e00582668307 0x722035c00b00d5 0x2c0b341c98016) (w 0x5ae005816a82cf 0x35218ac00b1259 0x117c094400b8016 0xc7e010878881ab)))))) (q (q (q (q (q (w 0x3de13780f70061 0x2e8a0d4c1a916cd 0x8441743218672 0xc261c483088043) (w 0x2432193c8cb0501 0x27c2195c2cd164a 0xa6a19cc4d3077e 0x2ec1f880010cb2)) (q (w 0xc3c2c981568003 0x96405c83110062 0x1c0426d84548063 0x6aa05cc103057e) (w 0x2d5412341578236 0x168416b86848357 0x96649587bc848f 0x1662188cb3d15b5))) (q (q (w 0x4c41e0433b89b6 0x4e609c87c2868b 0x27521a4c5df0a09 0x1e12115c22b0442) (w 0xcaa1a8c7570212 0x33407d435b826e 0x1afc2c08a1d074a 0x2b7422380e3061e)) (q (w 0x1de03b801d00ce 0x1d3c066816f0f79 0xe2602c87b70f72 0xe3e20385a30811) (w 0x1de08380770209 0x13dc4d582d50f85 0x6c0728151085a 0x102c03b89bf00ce)))) (q (q (q (w 0x12ea0a8c2e1146a 0x141c7815101de 0x2341a8415185c2 0x78c0708761147e) (w 0x281449d810501ca 0xd4603b8005020e 0x1edc3de83770025 0x22c43cf874f0f7e)) (q (w 0x28fc3c48b8100b2 0x41407281e300ea 0x140838a051276 0x157c1a8c35100ee) (w 0x5441708409074e 0xd2c23a858082a3 0x5d418584c48727 0xe4c51f8b810372))) (q (q (w 0x16408382811196 0x2872185c0e50696 0x6c02c803f0b0a 0x2e0407780750f12) (w 0x232c215863b147e 0x1d43c4830b0502 0x394083801d080e 0x16040a8807700ce)) (q (w 0x1d3c08487788037 0x41c00d8104803b 0xfe0838a048037 0x19e3c68bd90151) (w 0xefc1a881750a5d 0x36c02c8a1d0372 0xa044658067020a 0xcd42c6833f02a2))))) (q (q (q (q (w 0x1e245c088810742 0x6c2c4832d147e 0xfc083807701ca 0x414066835080cf) (w 0x124a03ac1070036 0xc64216842509a6 0x9c403a85ab074e 0xfc0728b3d00ce)) (q (w 0x41c03b81510036 0x2d8a01fc8bf0037 0x102416183530baa 0x29c0b4830f0d4a) (w 0x19e3c4803f01e6 0x232c1a982630375 0x14418782810d4a 0x50c06882c3025e))) (q (q (w 0x28e41c184090262 0x19c3c6820116b2 0xf143c4879f020e 0x100c21487b300b2) (w 0xfc07980a700de 0xd52028c17d088e 0xb0c18786a5179a 0x14406581010812)) (q (w 0x111c02c806f0f66 0xfc3db80f3014e 0x19e05187bc80a3 0x41203ac14f0ae5) (w 0x1463dc810700a2 0x144032c0650209 0xb6a028c107088e 0x7ac17240778816)))) (q (q (q (w 0x100c1dd80088153 0x37c00d8ada819b 0x1d82028c05101a3 0x10418b4101803a) (w 0x34408081731412 0x4fa068c051007e 0x100a066c01b019a 0x41c26081e309ea)) (q (w 0x41c0f184c48213 0x3740a781388287 0x24216810704e2 0x42600d81090286) (w 0x41c084806f0209 0xe441a580cc8213 0x344028803f0212 0xfc0838064807f))) (q (q (w 0x10d407e403f81a2 0x13e445287b880a3 0x3461c8834a819b 0xfa069c0d3027d) (w 0xfc075801b1096 0xfe2a2849c8037 0x2d8c1738b2506a5 0x1a9400d87b90f66)) (q (w 0x23e41444109861e 0x66422941398382 0x113422a81270952 0x16d429d8a0b0d12) (w 0xbcc2fe844c8287 0x94c1fd814306fa 0x235c380872304ae 0x104c064810305aa)))))))) (q (q (q (q (q (q (q (w 0x1e603c87888287 0x3e0078011054d 0x3f42d0850911a5 0x9040f583608023) (w 0x3da0a8c1371796 0x1eea07bc30f06de 0x6663d981758426 0x9fa0ddc3bd0b4d)) (q (w 0x1efc3d987c508c2 0x1f3417387fa8383 0x95e1be81328403 0x50a131c4130581) (w 0x2d8c099414389f2 0x1ce41c287d2854f 0x29542a2852885ab 0x24e426742f38886))) (q (q (w 0x1de03b87b48617 0x102c20982db0f69 0xdac237844e85b7 0xcb60c187b4862f) (w 0x202a19ac1d10e9d 0xea216ac38505aa 0x16b4292833f8992 0x5ee0bd83eb0a72)) (q (w 0x176409882510655 0x80c4c382450b0a 0x106c20f83b48657 0x13dc0bc43518e02) (w 0x278a0bcc58f097e 0xab408f813f0ce6 0x932156c48903a2 0x9441664145828a)))) (q (q (q (w 0xe9c2d588110816 0xe9c18e800886a7 0x10fa050c0a101da 0xac62db83850562) (w 0xc760eb840b0b55 0x104c17181d70ff5 0xb9c1a882ba86ab 0x115c3d043518206)) (q (w 0x1460f1805086c3 0xdbe01f8a5301f9 0xe5201ac50d0069 0x1344201437d88e6) (w 0x2a143074391874e 0x16742d683a5103e 0xe940b543938b32 0x74c0e7863c8733))) (q (q (w 0x8761bc821c8743 0x95a1bcc1371615 0x50c3da4257883e 0xe1403b41438036) (w 0x1de18788990252 0xad20e1c1c3126d 0x2160bf81a5010a 0x21dc14b807f0339)) (q (w 0x7540c9407f90be 0x1ce416483128327 0x676208840d06e6 0x2dd2189c41305cd) (w 0xf1419b41c38386 0x7ec1aa82e70646 0xc3c44c86b30826 0xf3c07883b6866f))))) (q (q (q (q (w 0xd841b580bb017a 0xb541aa8201087e 0x126c359841303f6 0x6b205dc30f1132) (w 0x1fda100c6b50cf6 0x54407a42d5874e 0x3c407c830b017a 0x146c09b82c91796)) (q (w 0xa2449e82810cf6 0x2940e384d28593 0xcdc05d87888617 0xb9c0d7810e8177) (w 0xcde29680a4835f 0xd5629984710af9 0xd860ca8baf0729 0x90e12180a50f69))) (q (q (w 0x16bc4ad833b0861 0x24f41ad433b83ee 0x1064018435b8512 0xabe27c82ae8063) (w 0xdce40382f10ed9 0x63a03dc1b100f5 0x51c3c4418f8362 0x1b60368788828f)) (q (w 0x1a4a1d1c1b10ad5 0x186c3c443b18362 0xd960d88364876b 0x1e221dbc1b109d9) (w 0x843c443b99242 0xeee27987888043 0x1e221decb510f11 0x2cec3c443bf8eee)))) (q (q (q (w 0xf260d885788787 0xe0a1e5c1b10afd 0x6c406d43838362 0xf3e0d887da81b7) (w 0x1e22103c1b1040d 0x6c40a443c5878a 0x6c618887888293 0x1e220a2c1450f11)) (q (w 0xdf43c443118656 0x80e10187888657 0x4121bec01b0f69 0x41c59683d780b2) (w 0x41c06b43d986fa 0xa5c054817a87bb 0xee044803a8153 0xaa2044c0a910bd))) (q (q (w 0x78c51f417b86ee 0x99c1be8350852f 0xb8c0a6877084cf 0xdf4129819b102e) (w 0x1c0435286b3135e 0x13e41a880b504ce 0x2d8c3d98049061e 0x1e7c3dd87b90f7e)) (q (w 0x1f0c2b085f90a36 0x73c0da40498aae 0xa0409c88cb02ee 0xf6205ac13709f2) (w 0x2d8c3d9830f0d4a 0xcea09cc7bb0f72 0x11ac226831d171a 0x1b14391867b04ea)))))) (q (q (q (q (q (w 0x95c15d87070f6a 0x2ec08182810512 0x13e40e488350f6e 0x1efc5b187c50f66) (w 0x8c43cf87bb0f72 0x1f1205dc5610092 0x1eec3dc87bf0286 0x1263e180bb0092)) (q (w 0x12205dc1130449 0x89c11d40498aae 0x1c8c5d5895b0287 0x1324140867b0206) (w 0x24f427c813709c6 0xd743d9414d8512 0x5344d581c503a2 0x1eec3df813709f2))) (q (q (w 0x1e7c2ab81778462 0x6c20cdc0c50092 0x102c02d41b5822e 0x9040f983a507e6) (w 0x19ec0fb85af1266 0x243416182750502 0x1ed202dc289127a 0x26ac02d80b515ba)) (q (w 0x4dc48682c3029a 0x8c43cf87bb0f8a 0x24f40cd80490a36 0x1261d980c50512) (w 0x1f0a02dc1770f3d 0x290420140498092 0xe042d440b58be2 0xe440f141778b2a)))) (q (q (q (w 0x123401f419b86de 0x1ed20bbc17714aa 0x102c0008251016a 0xb9c39c823b0482) (w 0x1ecc5b181f7026e 0x1e7c3dd87b90f7e 0xa0433d81030d8a 0xa2413a830f0d4a)) (q (w 0x1eec16487b28003 0x66c3da82258f3e 0x12406285610002 0x1ecc1eb87708003) (w 0x1a943dd87b90f7e 0x4e4000423b861e 0x10b405a40018ac2 0xe3419a81dc816b))) (q (q (w 0x90412880b50f6a 0x1efc3d9813712b6 0xa0433d82310f76 0x1e7c0fb828904ea) (w 0x12406280010ac2 0x168427b802c8273 0xa1441484c90a3e 0xa2449e8139079a)) (q (w 0x1241188001018a 0x59427b85f28003 0x100c16183a509ca 0x1ed4144893d080e) (w 0x256c205819d04a2 0x2d8c09b82e70392 0x1eec3df87c50f66 0x19ec08186c503ee))))) (q (q (q (q (w 0x158418786a50502 0x146c06287b90f3e 0x8ea016c0010092 0xb41be81070ac2) (w 0x47e08f82f8805b 0x45c1358ad5090d 0x1d3c06984c68273 0xe34220883b0236)) (q (w 0x1ecc05a87b503ba 0x256c12082510ac2 0x7dc3dd87bf026e 0x19ec01682310f3e) (w 0x31414482750502 0xc743da402d8092 0xb43df82250f66 0x31408186c50f72))) (q (q (w 0x7243db40b58ac2 0x1584069c7c516c6 0x2d600087b9016a 0x29425b84c906f1) (w 0x1eec11287b5085a 0x124144893d0462 0xb405a80c50ac2 0x78c4eb877882cb)) (q (w 0x1edc3da80c1085a 0x5942b087c5044a 0xb405a80c50f3e 0x312000c0490002) (w 0x41be802d044a 0x1ac3a740018ac2 0xb607183c50d2a 0x1d3a000c5570001)))) (q (q (q (w 0x44c0d8404983e2 0x1de43b080b581be 0x1edc173854f0842 0x1ee43df8b630f66) (w 0xc4c3d940c18f86 0x5963e187b90f7e 0x24416d8bd90211 0x2463df87b903e2)) (q (w 0x5642a7807716c5 0x50a03bc7790f6e 0x426140826f0cf6 0x1ee2000c55f0001) (w 0x117c1c9414381a6 0x1ee45b18081021e 0x40fb828904ea 0x16720cec79f116a))) (q (q (w 0x2040d181d7136e 0x1b143dc87bf0f66 0x67414482750206 0x1e7c0fb8001116a) (w 0x1e7c0718074833b 0x50a0d8c19d00eb 0x6760ce81b1116a 0x79c071804d02f9)) (q (w 0x68a026c0ed01d2 0x7dc00d828904ea 0x40ce879f009a 0x11dc0408392833b) (w 0x674000828904ea 0x1d603a879f03ee 0x21120d8c81d1381 0x272c09a85b3058e))))))) (q (q (q (w 0xe941e889190f86 0x68c2ce85370a6a 0x1ef4040813d05fe 0x8c43dd87bf0f66) (w 0xa2413a81f7127a 0x21c0688270826b 0x409a40d1823a 0x22d43cf8075033a)) (q (w 0x6942b88b7480eb 0x1efc3de808102c6 0x232c3cf82310f76 0x2564144893d0502) (w 0x245c03a80010192 0x1b402783b880eb 0x1d40b487bc809f 0x7a036c79f0002))) (q (w 0x1d63df874f06fe 0x4d619886530221 0x6541b0822303f1 0x4f603680010462) (w 0x19d876a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15772106807),(3,139104395567159),(5,1053962173935108211),(6,56831271426894235342291427456484769871),(7,517972787932028935),(8,9335174024612539990130),(9,264946674421302480245042307086),(10,963884131992879242),(11,12987016787981905887309),(12,9150666050926625734753),(13,1761313),(14,85771570913305),(15,111230030490288337657135151),(16,7932933218241753440302),(17,1121520014622720153),(19,109416273159295822887477290),(20,1008919575893082144),(21,62870636635070971071570062),(22,76170407237451565177880608),(23,5132066189152294008878099034480755),(24,544998782669348889),(25,104580126879701933228777551),(26,626472924402999487571951165616),(27,6125438744705404038538038238920710),(29,91277847348960285098778641),(30,1139534413333717165),(31,9335174026811630264434),(33,1117019166458962054),(34,75264635300034418968510553),(35,12765709912188457246749),(36,1286160),(37,136903090692231),(38,15034179617),(39,123154899255329),(40,76473745551076932749303922),(41,563008783400951837),(42,111230030490288337657126959),(43,111611974221965),(45,5132063720527393858438840277458991),(46,75264118786712700137881800),(47,70730646931632093450600495),(50,10738606219),(51,8633778838071021101103),(52,940939013525403961419945697309),(53,927794855726546961),(54,131953878523959),(56,59487983428382150590640564383324520527),(57,1035928528602734689),(58,111230030490288337657274415),(59,594281042366548320992616734752),(60,13892845614),(61,7600707155339020124207),(63,1432403508107330042181900375915180327583513747116402656373032150712337),(64,128658296430691),(65,5645361287974604906543),(66,747748126294438480562763456529),(67,139103322177681),(68,517290349550174368700421426915617247027247),(69,8892321555856643178700),(70,102814136262769),(71,594278926599015239825683587153),(72,7140002461527976164211480418705440),(76,8338910223695779127410),(77,76472896852210410891444338),(80,8338914727846504489074),(81,5755866086190589894703),(82,8338914727845095194738),(84,940943842255763620476385353773),(85,123709823811729),(86,1139543211977146528),(87,1121499123834855559),(88,1053968764427460658),(89,1558308699096408138),(90,10537345070),(91,1035945567341592590),(92,34156139364758386114945066),(93,725165859790397529),(95,10738524206),(96,614090803299848737094751338528),(97,3959832618),(98,1925166),(100,416),(101,1035946125620830322),(102,111229440473698957228081255),(104,139103322169489),(105,9298239996920775581728),(106,121502545149984),(107,87970729246766),(108,108203325485551235583762470),(109,1035928531555704879),(114,123155504037921),(120,3800385095994014294027),(122,47834259308566),(123,36574212297355938035589142),(124,11437373171306787553299),(125,1558374128562061394),(126,1139547609688113266),(127,9187496480434736799858),(128,85772108693537),(129,413),(132,68308773433751125872795686),(133,569518312498392242719450267763),(134,1974350),(135,53332488618016),(138,10537279623),(143,136904298438801),(144,123709756219537),(147,222104838832168),(148,53332488683552),(149,594279228978066643760893263987),(150,76473745654661374050680946),(153,53332220182560),(154,8215222669785458896212463420932112),(156,136904298848413),(157,727942899128487870845396770822),(158,9335174029560811831351),(159,123709286916241),(161,9298240000220116664352),(162,828762944871079982),(163,127005875298350),(164,11142482000992471924750),(166,36574175471406391864254511),(167,138550948626493),(168,7261870192064704909931283600498710),(169,68725517033531),(170,563013732679901244),(171,132506252435609),(172,119857237205085),(174,931039717331005828323848421448),(175,827014676889565655717609332750),(176,9298276030116445962354),(177,108207494967663784778072111),(178,9150666047629633970208),(179,563012083009683516),(180,517972784979566639),(181,7748434218219788238904),(182,9150593988386933588120),(183,100949253977952506867752974),(185,123709488251033),(186,1035876298645954582),(187,9335174026807401980018),(188,7626782769406889015699237510258804),(189,100949475383917387656323089),(190,123155772538913),(192,1117015867454496920),(193,1117015858729320480),(194,76473745587108477003858034),(195,623994323983093671377293148192),(196,9150666050929377599622),(197,9187564039927108395208),(198,9187577558973267247304),(199,1053936882281431087),(201,309519165923789312967598931985),(202,1139547610090455154),(203,4027015218),(204,1035941169899167766),(205,9335174026811294728306),(206,9335174029558126403630),(207,1139547610761625714),(208,111230326070596812242288688),(210,91277847448039477437923375),(211,9335043395481851289746),(212,8154442781860782784658),(213,76171477238696330990502002),(214,93696215596118192817561625),(215,626472919717040038660436254752),(216,75264635363109005894017231),(217,1892458),(218,123705595346990),(219,279807093823638640440621006862),(220,1360113478899417102),(221,1121520566727778418),(222,1360112928808026126),(223,1121499123834781831),(224,9298239990316390899800),(225,4036922185888840249218562394648995687376961574),(226,139103322103961),(227,127008291610738),(228,563003285842821152),(230,463901001410535438),(232,139103321661585),(235,12987016787981637378080),(236,1035891143395065898),(237,9187491979584224264337),(238,100065759387671),(239,8485984209099603533871),(240,31736221446968253834412038),(241,995415378846400626),(242,12322906976431257542670),(244,1085491218744606873),(246,11585118260682304167978),(247,886401642377635721902182293551),(248,1286289),(249,544999334170386520),(250,544988887132012576),(252,9335174029561348718773),(253,544988887064903712),(254,34456525915544702910005266),(256,103669853607938883508887577),(257,837770145065492526),(258,132503701987442),(259,9335137971623983226927),(260,102816619585650),(261,1017931725567844466),(262,102816350888050),(263,48384350765078),(264,1751943688910684175),(265,463919145969901590),(268,9799065734),(269,7626493056676983223126425174900808),(270,517249969341432040698140380590894528208968),(271,172635338530858),(275,124252666609715),(276,4464548962835691429920),(277,115461137539186),(278,1053962173397491799),(279,9003029041347177382002),(283,886401642377635721902182555727),(286,1396146674501828630),(287,1396146674501730326),(288,1396146124410372118),(289,58490616181380682658020269913045991449),(290,69521278376644494291419251),(291,76473745650164371560259698),(293,9334894775044209459368),(300,128655343083563),(301,4464512927989814886425),(302,59489078611643519304379446552884011050),(303,1121520016703479943),(304,1035948325248549011),(305,307045703955184262902547406880),(313,856725237389638863760793460790),(317,94909975052706117683920943),(318,9335169526510873321587),(319,508960090381549647),(320,432),(321,13208949747138566045766),(324,420),(325,424),(326,5050894460773731803735194545209366),(328,896319142465953906),(329,1139534414541709485),(331,72846082648517507166765170),(332,563012083009781840),(333,1837521980254511180),(335,7626800098753644282063944331755574),(337,3948067152569081397327),(338,1139531664151781490),(339,1080977166776860704),(341,1286234),(342,9335169517713907490961),(343,36574175471421784959795225),(344,479174401563849029259797566406695989141536),(345,6567603902872359231548),(346,463901001343385614),(347,13577366650333239771216),(348,220457719136328),(350,517972787932512298),(351,26391433527334),(352,307045703955184262902547415072),(354,76473745587107379573063794),(357,436897547735752736),(358,544997684231733304),(360,563013732679901276),(361,508963937799495697),(362,8486488680436113604722),(363,1139547609419292786),(364,563003285641101341),(366,58830449360938),(367,309521584070549423609117614102),(369,103367622153040725921095702),(370,481918149437308975),(371,508960090113040416),(372,1657386792527667271),(373,8892344074404938571890),(374,544997684231667760),(375,1135026959375073312),(376,12618117929805699014681),(377,76473745627640326176055410),(378,58827899101231),(379,614090803521236687583271387168),(380,1121520013012082833),(381,1139547610023583904),(382,4027015210),(386,1017933926738837618),(388,9335174024063186772175),(389,8634062633024448020594),(391,428),(392,3992146486540372919012540509454868265164398638),(394,11142315338119445266446),(395,12987070831176561827872),(396,1058469622188793970),(397,12322933991431280402446),(399,14429937710),(400,1121528813467205789),(401,1080987069696835665),(402,91282754466637057448337422),(403,303),(404,9335174024612942643314),(405,9335174024062179360814),(406,1117015867252146208),(408,12618009843414642122777),(409,1630361895557636173),(411,72846414694414432224067698),(412,8634098661820996837490),(415,134152364900451),(418,1053968767850012742),(420,9298276038360434098290),(421,123709622509772),(423,1504246261309063238),(425,4665496491564454881138220001534055),(426,114852565058373787259985949),(427,1540279456911474758),(428,981886984086847634),(429,64984227425315542352191535),(430,8855085730906832756774),(431,102816619323506),(432,76473745587089785239273586),(433,16174735507),(434,1035928531555631151),(438,102816619053134),(440,1139547609016713330),(441,846825948905777046959218540599),(445,113643491678320666228826199),(446,704545),(448,1121515066619011186),(449,126456119320623),(450,12987052816778924843040),(451,103372345069028722682322966),(452,827011654131961455974246400079),(453,299615645461887276137289482254),(454,34155954825249060334985233),(455,981902929555505267),(456,1139547609620996210),(458,1139547610090717298),(460,6567585888473581248568),(462,9335133493865563725938),(463,76171182126839191989338268),(464,279792282563706816537764642822),(465,1080992568866095151),(467,120410953375858),(468,134155586650226),(469,134155586912370),(471,842271545871089778),(472,111226488611836796655501359),(474,1859630),(475,69520097640875603253944367),(477,833259400894464046),(478,100617260425262),(479,828762946549137454),(480,1053968764359983142),(481,15100682286),(482,10268844078),(483,75264487744117670493724786),(484,69521020050158875686363183),(485,8486344547651019489327),(486,139104933027954),(487,8486470661088258187311),(494,80273610227745),(496,15101190289),(507,1540279456911474710),(508,1540279456911376406),(509,1693419988130267224),(519,100954161410852665025503246),(523,9335174018562608398450),(526,12987588745134581940303),(529,846820506821127387566534443087),(531,1139547609687761010),(537,3481903),(543,12618036865563303231567),(547,123155772473377),(548,9335110950026084720754),(550,1657386792527921232),(554,1657386792527921200),(558,1711436585663037500),(562,1711436585662906428),(572,136905641074802),(579,1121520016233332893),(581,1017928977057505394),(584,63228093358167),(586,1135028616763613340),(588,100949106403997718168330257),(589,12987052816778052313120),(590,1139547610761887858),(591,1558304301117038671),(592,102816619479154),(598,1139534964968824946),(601,124259109585010),(618,1135030266030686301),(619,118761685409906),(629,837770147146121331),(631,9298280537015010918515),(637,13577312604388663763017),(645,1121530463137374361),(648,1135041810701647987),(651,626472622134709627167352127603),(652,1139547610493157490),(671,8670816494190054449266),(672,134152969150578),(673,1121520564311597170),(676,8338910223695174844530),(678,1085495067303846033),(682,100617461899378),(701,828762947488817266),(706,950361788238839923),(707,981902930159394931),(709,8634067138824910782578),(717,76473745650164368942637170),(719,837770147146031219),(720,1139547610493419634),(722,842273745229897842),(724,9335174016363585175666),(725,120411020517490),(728,58827831918639),(734,102816686727282),(746,1974378),(751,1974499),(793,213310893555784),(795,220455571390504),(796,1842038771873669164),(797,123709890977992),(801,3547451),(802,132506252378321),(803,216059672625224),(809,3318049),(810,1918659564040838266886),(814,3350823),(824,3285347),(829,3547447),(830,126458200178759),(838,11585118287070851620893),(842,138548934877277),(845,118761685852295),(850,3514703),(857,3514711),(863,3514715),(881,3481959),(882,1974374),(899,3481969),(924,12987016787981905813536),(934,129208120270962),(936,123709555286161),(952,100949475365906288218857486),(953,111225787599529900205940815),(1015,15100780686),(1031,824257699399393415),(1032,8486470663288825249975),(1038,136903627759817),(1041,136351858401432),(1045,37783101309046414865981457),(1053,123709823844505),(1055,4612194984015730008106),(1064,1139534415280079048),(1069,111225640025575111036100625),(1088,14430118089),(1091,127008090284199),(1094,121504357154906),(1100,3514721),(1101,3481935),(1108,1286278),(1111,139103322218696),(1114,1695790),(1119,1794182),(1125,3547439),(1129,139103053766856),(1130,76171182126839191989092411),(1133,136901480038553),(1136,1532038),(1151,8301989706252201984112),(1158,13208413754460270542886),(1160,127005942538378),(1163,1892398),(1164,136904298914002),(1175,15705333967),(1181,13892845703),(1182,3449191),(1188,3481963),(1196,3416427),(1206,120960977551494),(1217,1035946125889749135),(1219,1035946125889749126),(1226,118211594215559),(1237,136351656902713),(1240,13577348635934797389872),(1246,10268844167),(1248,75264635363109005894017224),(1249,1121520017039089872),(1250,12618009843415447429145),(1253,13208413754460270772294),(1255,119859250954375),(1258,134154512908402),(1266,1139544861982859464),(1282,10738606215),(1284,15100747918),(1292,14497275987),(1298,132503232192657),(1302,14497275975),(1306,127008090284167),(1308,12349530259),(1313,37783101309053563839307835),(1320,108202698242195238399959087),(1321,136903762043084),(1322,136903761952921),(1342,896306371543924372040243961903),(1348,2974049),(1349,1974318),(1361,36272091640008665385730100),(1381,1139547610023592096),(1395,981904030141407378),(1402,124258908258418),(1404,1085491220020134100),(1411,118211795869831),(1414,76473561110659443088392348),(1417,136905573081177),(1422,128107601912009),(1449,136901614297260),(1450,9298276030114432434290),(1452,12282282131),(1454,968389381021966478),(1457,131955220553809),(1459,995415378779332754),(1462,132505379938449),(1466,13355929156955920621615),(1472,131951059410991),(1473,109412398870107956040917039),(1475,1824026575072108616),(1481,109412398870107956041179215),(1488,1558298803491717149),(1493,13872496542763753201720),(1497,132506252443793),(1514,139100906021032),(1516,113259361722383),(1524,8634098644228005576842),(1528,194075815280699),(1537,10738614417),(1545,91277847339953085911261201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x68e09e891709a5 0xb4409483d30b71 0x2d45d0877883cf 0x100c3b087b7074a) (w 0x1ed42058421014a 0x1ee43e182630582 0x1b411885f90f76 0x418786bf09a6)) (q (w 0x28b43da42258f7e 0xb04131890d0816 0x1eec3dc87c3026e 0x1b4144893d0bf2) (w 0x412112c7bf044a 0x89411dc107009e 0x8d41e883f684af 0x18e438f85b10b76))) (q (q (w 0x6942098253039e 0x1ee43e1814d06f6 0x40c39185f90f76 0xc3c35982811196) (w 0x1e7c12b837d00da 0x1efc00082250f7a 0x159418580c0844b 0x1b4112879f0462)) (q (w 0x22d40b240c18002 0x30606087b504a7 0x8c4048830b00ed 0x2264112879f00da) (w 0x1ee400080c1061e 0x15940b240778f86 0x89403b80918f6a 0x304a060c23b00ef)))) (q (q (q (w 0x15c41fd41d583aa 0x13242d682bf16ea 0x5ac57a89d50466 0x3244ac81030e46) (w 0xe820b5c1eb02fe 0x1ecc18a82bf00c2 0xfdc2b280bd0472 0x104c2d8816b074a)) (q (w 0xa04465837d0f72 0x1ef40bf830f0d66 0x8943cf80c10f86 0x1efc000807700da) (w 0x1ecc5b181ae80c3 0x2f60ce806080ef 0x4030892f0279 0x102c00887b68183))) (q (q (w 0x1ee43d9827f061a 0x127422f80c10f7e 0xb744ac8b750a62 0x2f43de817f0192) (w 0x18409e84c909a6 0x1863cf806d0002 0x22d427c87730f65 0x1eec3e287b90f86)) (q (w 0x40c38087bf0f7a 0x2f648b800100c2 0x334293830704b9 0x1f0c27c85330532) (w 0x232c38087bb0f8a 0x2564144893d0502 0x1ef40bf87bf0192 0x1e7c00080610206))))) (q (q (q (q (w 0x2243e140c1817a 0x1ef406084d90f8a 0x1c0439989590f7e 0x1b405e81030192) (w 0x2f600080610f3e 0x22d40a18b630485 0xd543bc80b50ec2 0x134c08186c50e66)) (q (w 0x1efc3cf806d0462 0x1843e280010f7a 0x30611d89170f72 0x18dc5c3871b03cd) (w 0x7b40e981cf024e 0x1c0432180b909f6 0x1eec0818281107e 0x1ee405e85d300da))) (q (q (w 0x1efc03087c50a66 0x1ef43cf80c102fe 0x118415540cd8002 0x19c43bc871b03ce) (w 0x190c266835503da 0x40c140883f0e66 0x1b406684d902fe 0x1efc05e85d30f3e)) (q (w 0x1843e280010f7a 0x4d2066c0c10f72 0x73c32a8127059e 0x2e407c803903a6) (w 0x19ec1be8137056a 0xe618786b30502 0xb4400b83d11545 0x271419882e9170e)))) (q (q (q (w 0x1b643298111082a 0x149c03e8039099a 0x256403a835503da 0x1c0439986430d66) (w 0xc3c064883f0d8a 0x3341be81030502 0x1ee429980c102fe 0x1b43df87bd0f8a)) (q (w 0x174c00080610f3e 0x32c1ac4017817a 0xd3a01cc11b05aa 0xe433e82830a3a) (w 0x1ecc3a78377089a 0x13e40e281d1016a 0x1f0c3df89170f76 0xea40f181a68073))) (q (q (w 0x1ed445a80a509ae 0xb342d6840b0832 0xe43b089ab1756 0x1f0c48b84d30f76) (w 0x1b43de87bf0462 0x40c3918701002e 0xa2449e830f0d4a 0x18600081a30002)) (q (w 0x2fc03c88bf11a9 0x1e7c000811b016a 0x37c0da4079802e 0x1edc034877900fb) (w 0xb3420c87b5014a 0x1eec03c87611356 0x5c3cf806d09a6 0x1f0c3e287bd0f7e)))))) (q (q (q (q (q (w 0xa0432181030e66 0x4118830f0d7e 0x1e2034c061122e 0x16b4022407980c2) (w 0x19f40aa81dd07f2 0x38c052814f0f6a 0xa8c3da40458f8a 0x121c2618369085a)) (q (w 0x2354521811708be 0x22d43d980450f6e 0x8c426987bb00f2 0x1f143de87bf0f3e) (w 0x5c034806d00c2 0x245c000830f0d66 0x2ac051888c808b 0x1ecc0ea874f055a))) (q (q (w 0x1ef43e1805b0aca 0x114251879f0f7e 0x4036839d0bf2 0x16e14088cb002e) (w 0x1d3c00f89b100fd 0x7e299817f1702 0x4844d5814d0111 0xf843d98a7d0f6e)) (q (w 0x1b43e187c5003e 0x1ccc380828b002e 0x3244ac82811196 0x16c08187bd0f7e) (w 0x1143cf82310002 0x14c45ba87bc803f 0x134c194843d13ca 0x1e7c09e83cd0992)))) (q (q (q (w 0x3244ac801700da 0x16e0008045003e 0x5c09c814f05e9 0x7c3de805b0f3e) (w 0x552030c001008a 0xbe40a7827b044e 0x1843d98055023a 0x1ef43e28b830992)) (q (w 0x1b400b879f0f7e 0xa0432181030e02 0x11400f80c912b2 0x2a2c00bc05b0002) (w 0x7a421c88fe803f 0x17e42b6811b015a 0x7c0b4879e808b 0x43202dc0010f7a))) (q (q (w 0x1863db87bd03be 0x15943d98bd902dd 0x7c43db874f00c2 0x1a943cf8231066e) (w 0x7c00087bd061e 0x1a63dc805b002e 0x72c3a780590055 0x5fc0d28085056a)) (q (w 0xa9409786e506d2 0x1ed40fd838508be 0x1e7c003811300d2 0x232c18788990f86) (w 0x5c3de801f0502 0xae3dc805b0002 0x1842b280a30f65 0x5c11883370f6e))))) (q (q (q (q (w 0x43de801f0f3e 0x15c4b6406980b6 0x46404a8093004a 0xad40e5874f00b2) (w 0xda40bf81a5010a 0x57409285ba804b 0x86c38d86e70a06 0x1ecc24d82b90c8e)) (q (w 0x11b401287bb0aca 0xe14197845f02b2 0x1a43da841303f6 0x17e42b6802b0ef2) (w 0x22643e1879f000e 0x232c0818723061e 0x5c3de801f0502 0x1e3dc805b0002))) (q (q (w 0x84c21f82350731 0x1f0c3dd855b0f66 0x104c2d8855903d6 0x1e7c3e1800706fa) (w 0x1ef400f830f0d66 0x1ee402d8001002e 0x1eec09b8108800f 0xae2ac802589a6)) (q (w 0x1c4d587610842 0x1f0c11887b900b6 0x1e0008017003e 0x6b43da833700c1) (w 0xa0433d87c30f76 0x8c402281690ec2 0x43de801f000e 0x5a003c0170f3e)))) (q (q (q (w 0xcfa003c0070ab2 0x14c41728b7503d6 0x15e309860f051e 0x70a02dc3910259) (w 0x1eec040817f026e 0x3244ac893d0f7a 0x17e400080618512 0x1462034c01f0f3e)) (q (w 0x88c110819f0b06 0x134c034819506c2 0x1c00b80010462 0x1ee406a8056800f) (w 0x1a606489590f7a 0x1e00b8559000d 0x18417285ff16e9 0x25643de80b10102))) (q (q (w 0x7c3cf81f70192 0x45c19040618002 0x214024877880db 0x1e63db81c90d1a) (w 0x3c4528806303c1 0x1ed407c855b0f66 0x134c11880a50152 0x24f433d81030e66)) (q (w 0x69406489590512 0x190c0f681371196 0x5fc15a87c50502 0x1c3dd879f0f7a) (w 0x18400b801f0002 0x1f1432187b900f2 0x7c3cf87bd0f76 0x400382811196))))))) (q (q (q (q (q (q (w 0x25418084c680f3 0x2ecc08e87b70c76 0x1ecc5ec81df0736 0x72c03c855b00b2) (w 0x1eec0bf81a5056a 0xa0446580170f7a 0x1e600f879f0002 0x18c0ad80a90ca9)) (q (w 0x156c3d980f114a2 0x4dc0f682b501f2 0x1f1400f817f034a 0x18400b879f0f76) (w 0x19ec46581030e66 0xa2449e82810c86 0xdf400380c912b2 0x156403c80010f7a))) (q (q (w 0x1e3c68001802e 0x214200bc4fb0439 0x7e216881d0612 0x1d3c030c115139d) (w 0x1f0c3dc885b0032 0x52031c7bf0f76 0x1e600180050b0e 0xec203fc7ef01e5)) (q (w 0xb0c1f0836706d2 0x5fc15e8283060e 0x1ef43dd87c30102 0x1c042b0879f0f7e) (w 0x22d4144893d0206 0x21600380190f72 0x1bc5c082590371 0x232c2b0808500b2)))) (q (q (q (w 0x167a042c8b50502 0x1eec3e180d90262 0x24f42b087bf0f7a 0x21604280070512) (w 0x2261b281eb0b61 0x22d42b087bd0f3e 0x1bc1924093800e 0x1fc031406f80b2)) (q (w 0xc00280150142 0x1c04465806f0126 0x1e7c3de81030502 0x1c2b084d3116a) (w 0xe2b2855b010a 0x1be5738b6701f9 0xe7426981b1045d 0x2243de407f879a))) (q (q (w 0x1c00188b50096 0xe2b2879f0ac2 0x8a025c1590921 0xc0cd402384d2) (w 0xe9445f80fa810b 0x1afc0018203130e 0x43c68917061e 0x1974007813a8113)) (q (w 0xa6c3b883c109c2 0xccc04487b50cfa 0x256406287bd0102 0xb9c08786a5127a) (w 0x1eec18782890192 0x1efc3d98b63122e 0x912007c0030002 0x80c2758147117e))))) (q (q (q (q (w 0x3c3dc40898006 0x161444383c8801f 0xb9c20584070806 0xc00780070f66) (w 0x61c4158048801f 0x50c07186948093 0x236c126802f0127 0x102c20a876104d2)) (q (w 0x2d8c1738165021e 0x1ed400380030f66 0x3e3dc87bf001e 0x514128802105ed) (w 0xc48b87c30032 0x43a00cc0010f1a 0x1ecc00781af0126 0x64010c00316c6))) (q (q (w 0x6bc01681428033 0x104c20a87c30ec2 0x2d8c00c87b50596 0x3c001879f0f66) (w 0x9dc0c883ba8033 0xce41de402d9046 0x20444c380ff018a 0x1c04031402f874e)) (q (w 0x1eec3e1810306a6 0x6400780070006 0x93c5f881d680c7 0x261c4ca840b02a6) (w 0xe441d385ab0f8a 0xc3d9879f0896 0x1ef404281428127 0x1ecc04987b703be)))) (q (q (q (w 0x6400380030f3e 0x1f0a031c063001e 0xc3cf8b630452 0x8601080630f6a) (w 0x7c45c08bd90025 0x71c3db80138146 0x1ecc5b1855f0f7a 0x8400c80030f3e)) (q (w 0xc5b1832d001e 0x52c10f824e80c7 0x75c3688643117e 0x1f12042c0110816) (w 0x1ef412c80850092 0x8400c800f0abe 0x43c687b30f3e 0x3e031800316c6))) (q (q (w 0xc3d980130f3d 0x8400c81b30027 0x1eda00cc00316c6 0x18ca007c019001e) (w 0x3c3df40198422 0x984044400f8f72 0x3143de40218006 0xa2c37182370093)) (q (w 0xc3d987bb0f86 0x1c01080638f6a 0x1eec18887c2810b 0xa2c37180070006) (w 0x2163df8063010a 0x8600080210f19 0xf04098859f117d 0x31400180938cfa)))))) (q (q (q (q (q (w 0x3a010c021000e 0x29c48c40958786 0xa8c02440898112 0x1ecc3db874f06ee) (w 0x25404487b50006 0x840078085000e 0x612010c7bf0f76 0x78c0ed404988ee)) (q (w 0xe741624085878e 0x3b4115802c8113 0x5cc40889830632 0xc000878d074e) (w 0xd3c28e89ca805b 0x1c1c44d86e3089a 0xddc06287bd0516 0x19f427c83c30e9e))) (q (q (w 0xc3d987bb0f86 0x84007802d805a 0x2c4c00640958f7e 0xddc2d683d5056e) (w 0x1f143a7815502ce 0x1ecc3dd83c30f7a 0xbc3da80c50896 0xed4024814f0006)) (q (w 0xa2c44d870701c6 0x1c3df830f0d66 0x36010800f012a 0x7cc5d5829504b5) (w 0xeac0f585ad032e 0x1d841d2846715ea 0x1de401c80fb093e 0x1edc3de807d073e)))) (q (q (q (w 0x1efc3d987bb0f86 0x226c38384d30f3e 0x40c391828b0dc6 0xbe001830f0d7e) (w 0x152201cc0df01ad 0x314017409583d6 0x2860078021001a 0x6a2051c07d001d)) (q (w 0xe740c280890416 0xe7c06284d30656 0x8400780c50146 0x2840018007001a) (w 0x52426e831a801b 0x3b450280088043 0xb4a050c11d01d2 0x863a78bd90042))) (q (q (w 0xe0c032c0650011 0x1d3c051c11d140a 0x1eec3e184f905a6 0x29600187bf0f66) (w 0x1c00680a3001d 0x1ecc01087ba814f 0x29c010c0030f7e 0x3414584331136)) (q (w 0x19a053c917001b 0x7c405087b70abe 0x1d3c0ea81b28153 0x3c14584330152) (w 0x1ecc3cf800d014e 0x130a006c7bf0006 0x3e08e87510c76 0x10dc21e863b0155))))) (q (q (q (q (w 0xddc009400f801e 0x1ecc3a787b70f7a 0x28140c440138006 0x4006878d020e) (w 0x13c041838a814f 0x37408280df00b2 0x3943e187bb0646 0x41c00187b3088e)) (q (w 0x13e053800d06fa 0x20e00080a50f19 0x18e006801b00c5 0x314031802d005d) (w 0xb60278083009e 0x28141e288a902f9 0x12c3db402f820e 0xc9c18a404b8f72))) (q (q (w 0x2d64098855f0f7a 0x41402c80410012 0x41c502879f005e 0x4006878d005a) (w 0x1e7c05487b2805f 0xb401783c30006 0x1e7c12c80c2805f 0x52c127855f03d6)) (q (w 0x41c082804100f6 0x1e3401689170006 0xb6017800d0002 0x742af80e30025) (w 0x1efa009c00d0ec2 0x28e410c401d805a 0x5f2016c269020a 0x41c502802d03e2)))) (q (q (q (w 0x15ec48883b6805b 0x37c1348105077e 0xb422380e501ba 0xb6000878d020e) (w 0x7401680a30785 0xbe00680010f1a 0x21c5658437027d 0x13c2af839e809f)) (q (w 0xc00782f9005e 0x3400e802d020e 0x13e03e802c805f 0x226c219802f0041) (w 0x74006804f0516 0x8400980388043 0xb401187bf01ba 0x41c000878d003a))) (q (q (w 0x8c080800d005e 0x41c00e802d005e 0x36000800d0f1a 0x155c00640139516) (w 0x864de88be803b 0x1752011c5590019 0x342758131062a 0x55c080402f8f3e)) (q (w 0x13ac1a683448073 0xc3d983cf005e 0x1ef40ec80270126 0x252414088cb04b2) (w 0x4c00e80030516 0x760068559000e 0x2d740b681810115 0x16ac1d388111306)))))))) (q (q (q (q (q (q (q (w 0x740018007001a 0x27400c80b6804f 0xd5c1b5830708da 0xac4209838505c6) (w 0x1eec33e81830936 0x1ecc3e187790f72 0x40c36287b50006 0x34545830f0d66)) (q (w 0x6600e802701c6 0x4140fa80bb02b1 0x1d3c1c4837500d6 0x1f0c3dc807300c2) (w 0xa2c44d80190f66 0x66001801d000e 0x2dd2013c0611151 0x102c1fd853109b6))) (q (q (w 0x191457c85ad02f2 0xc23b858b00ae 0x6aa017c00d003a 0x72c017827b03d6) (w 0x1ef40de81b90262 0x1e7c3dd8bd904b2 0x1c8c2ef80e30006 0xa2c4a486430206)) (q (w 0x28414088cb0f86 0x740068a8b0aae 0x2a2a00cc019000e 0x1ecc3db87bd03be) (w 0x342ab80030f3e 0x660118019005f 0x28401c4023809a 0x64006802301c6)))) (q (q (q (w 0x1a941c480088047 0x1ecc082830f01be 0x41c001802701ba 0xe600c801d0046) (w 0x41402083630011 0x3401c844700c2 0x643c68023020e 0xec0f240018002)) (q (w 0xc3c14086a51196 0x1edc3de874f17b2 0x9c3cf80030f66 0x42ab802300fa) (w 0xba000c00d0032 0x1eda00cc023122e 0xc3cf87b300ce 0x155c0008019004f))) (q (q (w 0x2042000c00d0046 0xd200cc3a701fe 0x1a44698a250816 0x150c3cf83cd030a) (w 0x12643a78b6d01c6 0x1ee400980190f6a 0xa2c44d87b3005a 0x15643dd85570006)) (q (w 0x7400385df0376 0x2a8a011c00d0002 0x1194208840d042e 0x53c13d82d9062e) (w 0x1de401187c50d2a 0x1b14399864301c6 0x1ecc2e981030502 0xb43dc80130aae))))) (q (q (q (q (w 0x15642ef80190f6a 0x740008007001a 0x15640ef40198006 0x1ef400980190f6e) (w 0x155c001879f0f66 0x1bc1ca4003801a 0x155c12c82fc8033 0x1b4024814f0026)) (q (w 0x1c00685df0006 0x1e3cf801d0002 0x1c0098557004d 0x34000800300da) (w 0x2001c2790003 0xa74000400783fe 0x4e1d78000801b 0x200ec0ef0001))) (q (q (w 0xa1c000402381d6 0xb60708000804f 0x2017c0e70001 0x83400040358412) (w 0xee15080008073 0x2020c8e10001 0x128400040498916 0x13e29f8000809b)) (q (w 0x202bc5410001 0xf2c000405997aa 0x18e102800080c3 0x2033c2070001) (w 0xdb400040698526 0xe00181fc80d7 0x2039c35f0001 0xa44000407b8b4a)))) (q (q (q (w 0xf601e800080fb 0x2041c5bd0001 0x112400040878132 0x24e18f80008117) (w 0x2046c08d0001 0x6fc0004099815e 0x61258000813b 0x1f9a050c3a702c1)) (q (w 0x94a038c7c900e2 0x28e04987b51516 0x102052c0230011 0x28e0518107017e) (w 0x7445a80c50459 0x23a053c0930f6a 0x43c0948323137a 0x642a484d50026))) (q (q (w 0x31426980a71516 0xb400e80930146 0x1ee445a802f0046 0x4e017802307ba) (w 0x24c06288b50015 0x23c1da8086811f 0x1452047c01d0126 0x42c20140a382e2)) (q (w 0xf6c4e040a99102 0x10b444084030152 0x270c58e84ee8153 0x17621680a900ba) (w 0x4fc1cb84790319 0xd3418683728153 0x12fc3d9836902be 0x1244059845f1076)))))) (q (q (q (q (q (w 0x1a943da801304e6 0x1c418786bf0d66 0x31414586e3116a 0x1eca056c093003a) (w 0xbc06b40af8846 0x102c01180af0236 0x1b8c03883ad015a 0x4c187828b0d66)) (q (w 0x7406288b50f6a 0x1e62038ca8b0126 0x19f417840ad853e 0x35a057c7610f86) (w 0xbc01180130236 0x77404a823c8163 0x2b4140867b0f6a 0x2c408187231356))) (q (q (w 0x134c00e80710126 0x1c6545802f018a 0x1edc3bc80530f89 0x224029c7bd0f66) (w 0x22d400980a71516 0x74016807109a6 0x145a009c093018a 0x4a003c007004e)) (q (w 0x11c3db4013811e 0x245c00940478f8a 0x1e340ee82408027 0x1e340f787bc80e3) (w 0x2702044c7bb0f86 0x10b404c869b0a22 0x3600681f8811f 0x1ce2049c02f1805)))) (q (q (q (w 0x2563d987b902b2 0x2663df830f1132 0x24a053c2e1071d 0x2543df40ad8232) (w 0x23604687be812b 0x12e2c3804b0f69 0xb422380ad02f9 0x25601680948163)) (q (w 0x102044c5650111 0x7401680990096 0x13dc146404b8162 0x1eec0408163026e) (w 0x155c02540818f1a 0xbc00e80a68133 0x1edc01987bc814f 0xc3c35f87b90f66))) (q (q (w 0x156c00e802d0132 0x2f6420740338096 0x1a943d987b50e9e 0xc43e1404b861e) (w 0xb7c3e140318ec2 0x1d843e281dd0f6e 0x2243df40999356 0xc6018878c8113)) (q (w 0xcc049c11d0125 0x1d3c1c687be8167 0x2d63c687b30f76 0x2e62af80b78f6a) (w 0x246405c803d0139 0x2da05cc5570256 0x1762af855700ba 0x1742ab808f0095))))) (q (q (q (q (w 0xcc009855f0172 0x2cc020801d005e 0x1ed405387ba8097 0x1e340188bd9039a) (w 0x1c040d040319702 0x157c2ab8b810206 0x12e02580b30026 0x14a023c0470ef1)) (q (w 0x2a02ec02d003a 0x1afc07d83a51232 0x12c00e8033061e 0x3ec1a58a18811f) (w 0x2e00e80330016 0x1afc020803104fa 0x23c009804b061e 0x93a018c0330166))) (q (q (w 0x2a003c03d000e 0x1c13e830f0d7e 0x63c02080010282 0x8c0198031007a) (w 0x14c04780130096 0x6016801d0096 0x232003c0470f69 0xcc0178a09008a)) (q (w 0x6025805d0002 0xe1c040400b8ac2 0x1ed43db81dd075a 0x24f418786b3003e) (w 0xcc00085650512 0x54005801d0026 0x8c0198565003e 0x22200ac001005e)))) (q (q (q (w 0x40098289127a 0x2005c0150016 0x1e402040158ab6 0x400e80150016) (w 0x1afc12f80068017 0xb400e8041061e 0x1e01980010016 0x742c380990f69)) (q (w 0x74011800900f2 0x1c0058001005e 0x46c49d8040800f 0x60008033000e) (w 0x1d843dd8201015d 0x1344078060800f 0x270c1a5834900d2 0x12cc0d4864505d6))) (q (q (w 0x177c0318049060a 0xd400980730ab2 0x74069400b8002 0x42ab819b002b) (w 0x6c03b401f8036 0x52018c0010f7e 0x127a00ac0310036 0x1afc00e87b708c2)) (q (w 0x5402d87c5061e 0x1ecc000801f0f7a 0x155c2af82f6803f 0x6c15340318036) (w 0x1d843dc87c30842 0x1f0c21080310056 0x4c000801f1356 0x7e3dc878d0ec2))))))) (q (q (q (q (q (q (w 0x4ca015c02d02f9 0xce3b087b9082a 0xcc5b1855902e9 0x10540ee87b30056) (w 0x1d843dc801f0f6a 0x2e045ec81cc803f 0x155c009801d010a 0xae2af87bb0002)) (q (w 0x66420580a9098d 0x1ed40ee80b5023a 0x4c2ab855f0056 0xae00f878d0002) (w 0x4c1d18a350081 0x7424a4033885a 0x1b402d818b05d6 0xf6000842d0066))) (q (q (w 0x741bb81b70f6d 0x14c45c0874f17b2 0x10f445789e50156 0x1ecc1e6839d0652) (w 0x41d187bf0f7a 0x47c02940458026 0x40c3808055001e 0x1ecc00980450f8a)) (q (w 0x24f40a8400f8f7a 0xa0414480f50cf6 0x3c2ac87bb0cfa 0xac01e87b503ba) (w 0x7c3c680130f66 0x13e4049835c801f 0x4c2af87bb026e 0x7c3c687b30f7e)))) (q (q (q (w 0x1ed2015c00f0f86 0x155c0154007800e 0xc3c352817a8057 0x3443a7801d0f6e) (w 0x15201ec7bd0026 0x1f1408187010126 0x1efc3de8013007a 0x77420c80f6807b)) (q (w 0x1ecc000803d0f6a 0x26ac00f878d0ec2 0xf6015800f0f86 0x78c25f840b0049) (w 0x4c256801d0c8a 0x116000855909a6 0x78c012840b05d5 0x1e3400980450142))) (q (q (w 0x42ac84d30f86 0xac01e8559000e 0x7c00789ab0f86 0x34a003c0130f1a) (w 0x78c091854d084e 0x742f5810514a6 0x1f404e802d080e 0x6c020824900f6)) (q (w 0x1ee40008007006a 0x22c5a98082801f 0x7043db401b8002 0x1054003801b003a) (w 0x74037401f8ec2 0xd41e6837100ae 0x2a2420e40258002 0x1edc26484611726))))) (q (q (q (q (w 0x943e2801d010e 0x43df801f0f7a 0x1ed420a80070f66 0x7e3b087b9001e) (w 0x1564269801d010d 0x3c00f80258aae 0xc2007c0070002 0x1c01a824904a2)) (q (w 0xbba00fc00f0002 0x9dc0be82f700ce 0x9240a0802d04a2 0x21c3a68043009a) (w 0xd4009801d003e 0x1f0c2108001000e 0x7e3b087b9001e 0x5045f4809b16a9))) (q (q (w 0x1040268249000a 0x7c002c0350046 0x3e0008007001e 0x13c234828f0565) (w 0x1fbc3db809d0ef2 0x23400e80090f8a 0xd42ab80230036 0xca00dc00100e6)) (q (w 0x132005c01b0016 0xe8c00e808709e2 0x2c00d80010026 0x2e000800b004a) (w 0x414098811d06b9 0x1eec27c804d01b6 0x4c2ab87bf0abe 0x1f0c00080350f66)))) (q (q (q (w 0x3c00580050016 0xaba002c001000e 0x1efc3dd87c3026e 0x12003c7610f1a) (w 0x1584002400b8aca 0x645838b0c801f 0xb4020802700fe 0x6542ad8057003a)) (q (w 0x6e2698001079a 0xbbc23080170391 0x40c39987010002 0x1f143de85330f6e) (w 0xeac2168ae6802f 0x13dc2d685ed00ae 0x2e04234845505a2 0x1ee409c83e10ef2))) (q (q (w 0x174c3df8533002e 0x1f14081870109a6 0x43dd87bd0036 0x3c00e87b70026) (w 0x3e002855b0016 0x1c3df835b0f69 0xd1c035878d1356 0x3c3e18001000a)) (q (w 0x156c009800b0f76 0x1594003400f800a 0xb40be855b05f6 0x141a3806b0026) (w 0x3c1be81070002 0x14f401b845c800f 0x275400185ad039e 0xfe41d2809f059e)))))) (q (q (q (q (q (w 0x8540638255041e 0x1c411f87bf03d6 0x232c33d86b30ab6 0x40c140830f0e66) (w 0x1f1400587bb026e 0x4c3b081dd000e 0x1ac007878d06fa 0xe0008005068e)) (q (w 0x16a402c8547033d 0xc000838105ae 0xc00082f3000b 0x2e18180a2800f) (w 0x3e3df84f906b9 0x5e001800102ed 0x2954285847d082d 0x40068011079a))) (q (q (w 0x10d412340118006 0x40ca80390032 0x40e3401b8006 0xd0452a85a0803f) (w 0xec00c819f09d2 0x15940978051084e 0xf34006850b00ae 0x3600080030022)) (q (w 0x40c380802100e9 0xc3dc87bd0f8a 0x462af800d0026 0x1edc0c980ad0e9d) (w 0x1ee43de87bf0f8a 0x4400cc0030026 0x242006c55f001a 0x252006c00d003e)))) (q (q (q (w 0x3408186c50aca 0x2b4223400d8ab2 0x36001800d005a 0x2c05a8119012d) (w 0x164136859b0a32 0xfc19e8343161a 0x66c52a843b0f6a 0x158400b8007000a)) (q (w 0xf3400680030026 0x7400d40058002 0x16006800509a6 0x3a003c0ad0005) (w 0x1eec3e187b3026e 0x2e003800d0f1a 0x1efc3a7837f05d9 0x2e043dc87bb0f86))) (q (q (w 0x340098005000e 0x158400a80b6800b 0x3400380130f72 0x2e2b080130016) (w 0x7400580050031 0x2e0168446800b 0xa2002c0b10009 0x740ac400d89aa)) (q (w 0xb400387b90052 0x1c00580050ab6 0xbc0468a08800b 0x140018559000f) (w 0x1400380028017 0x192007c557000f 0xbc009805f137a 0x55c14b80030236))))) (q (q (w 0x4007800b000e 0x1e00180050236 0xbc003893b0149 0x1600180050236) (w 0x21c269808b0019 0x41422380cf080e 0x1f44de814b1412 0x994004812f00f6)) (q (w 0x8c00e802d005e 0x1341248555068e 0x4002803500d6 0x6) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h75 h77 h79 h95 h96 h97 h111 h119 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4157,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1264,(R (R Z2218 u75 75) u111 111),(R Z3198 u61 61)⟩,⟨Z359,(R (R Z1472 u13 13) u61 61),Z2367,Z3591⟩,⟨(R u77 Z704 77),(R u98 Z1840 98),Z2665,Z3826⟩,⟨Z1039,Z2039,(R Z2884 u55 55),Z3952⟩⟩,⟨⟨(R Z139 u75 75),(R u82 Z1316 82),Z2242,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u77 (R u65 Z437 65) 77),Z1535,(R u63 Z2399 63),Z3683⟩,⟨Z821,(R Z1900 u97 97),Z2710,Z3854⟩,⟨(R u82 Z1107 82),Z2060,Z2958,Z4053⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),(R Z1367 u59 59),Z2268,Z3337⟩,⟨Z569,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2483 u111 111),Z3741⟩,⟨Z951,(R u98 Z1948 98),(R Z2779 u50 50),Z3882⟩,⟨(R u119 Z1162 119),Z2103,Z2995,(R (R Z4076 u32 32) u96 96)⟩⟩,⟨⟨Z316,Z1423,Z2332,Z3536⟩,⟨(R u79 (R u77 Z647 77) 79),Z1792,(R (R Z2615 u55 55) u59 59),Z3787⟩,⟨(R u82 Z998 82),Z1997,(R u127 (R u119 Z2846 119) 127),(R (R Z3925 u32 32) u96 96)⟩,⟨Z1227,(R u98 Z2157 98),(R Z3095 u59 59),Z4124⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4162,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1274,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3220⟩,⟨Z373,(R u77 Z1481 77),Z2371,Z3606⟩,⟨Z788,Z1854,Z2681,Z3830⟩,⟨Z1063,Z2045,(R u119 Z2891 119),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z176,(R u82 Z1325 82),Z2253,(R u63 Z3269 63)⟩,⟨(R u65 Z452 65),(R Z1547 u96 96),Z2450,Z3706⟩,⟨(R u82 Z906 82),Z1905,(R (R Z2726 u55 55) u61 61),Z3861⟩,⟨(R u82 Z1115 82),Z2070,(R Z2962 u123 123),Z4059⟩⟩,⟨⟨Z249,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2275,Z3399⟩,⟨Z587,Z1763,Z2488,Z3760⟩,⟨Z962,Z1962,Z2793,Z3886⟩,⟨(R Z1176 u95 95),(R Z2112 u97 97),Z3004,Z4104⟩⟩,⟨⟨Z332,Z1430,Z2339,Z3542⟩,⟨(R u79 (R u77 Z657 77) 79),(R u34 Z1800 34),(R u119 Z2621 119),Z3799⟩,⟨(R u82 Z1008 82),Z2011,(R u127 (R u119 Z2852 119) 127),Z3931⟩,⟨(R Z1234 u96 96),Z2166,Z3113,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4167,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1285 u81 81),Z2228,(R (R Z3225 u125 125) u128 128)⟩,⟨Z402,Z1506,Z2378,Z3633⟩,⟨(R (R Z798 u15 15) u32 32),Z1868,Z2693,Z3835⟩,⟨(R Z1074 u81 81),Z2052,Z2912,Z4039⟩⟩,⟨⟨(R Z191 u66 66),Z1341,Z2257,Z3318⟩,⟨(R Z506 u66 66),(R u63 Z1566 63),Z2459,Z3721⟩,⟨Z917,(R u34 Z1917 34),Z2753,Z3868⟩,⟨Z1129,Z2080,Z2968,Z4064⟩⟩,⟨⟨Z289,Z1394,(R (R Z2299 u13 13) u61 61),Z3458⟩,⟨Z611,Z1777,Z2525,Z3764⟩,⟨(R Z967 u81 81),(R Z1982 u55 55),(R Z2801 u114 114),Z3906⟩,⟨Z1188,(R u34 Z2125 34),(R Z3017 u114 114),Z4111⟩⟩,⟨⟨(R u79 Z340 79),(R Z1442 u96 96),Z2345,Z3566⟩,⟨(R u77 Z664 77),(R u98 Z1826 98),(R u119 Z2633 119),Z3805⟩,⟨(R u82 Z1012 82),Z2018,Z2872,Z3937⟩,⟨Z1241,Z2179,(R (R Z3120 u123 123) u128 128),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1299 18),Z2233,(R Z3229 u128 128)⟩,⟨Z406,Z1510,(R u63 Z2388 63),Z3641⟩,⟨(R u79 Z808 79),Z1886,(R Z2699 u114 114),Z3841⟩,⟨(R u18 Z1087 18),Z2056,(R (R Z2934 u59 59) u61 61),Z4046⟩⟩,⟨⟨(R u1 Z207 1),Z1355,Z2262,Z3328⟩,⟨Z522,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2474,Z3735⟩,⟨Z936,(R u98 Z1937 98),Z2762,Z3876⟩,⟨(R Z1153 u55 55),Z2093,(R Z2989 u50 50),(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z300,Z1404,(R u77 Z2311 77),Z3495⟩,⟨(R Z615 u75 75),Z1781,Z2594,Z3773⟩,⟨(R u18 Z981 18),(R u119 Z1987 119),(R u127 (R u119 Z2837 119) 127),Z3915⟩,⟨Z1211,(R u98 Z2148 98),Z3091,Z4115⟩⟩,⟨⟨(R u79 Z346 79),Z1447,Z2359,Z3577⟩,⟨(R Z695 u13 13),(R u98 Z1836 98),Z2652,Z3810⟩,⟨Z1027,Z2025,(R Z2880 u55 55),(R (R Z3946 u32 32) u96 96)⟩,⟨Z1251,(R Z2195 u59 59),Z3177,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4158,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1265,(R (R (R Z2219 u75 75) u111 111) u123 123),(R Z3199 u61 61)⟩,⟨Z362,(R (R Z1473 u13 13) u61 61),Z2368,Z3594⟩,⟨(R u79 (R u77 Z752 77) 79),(R u98 Z1841 98),(R Z2670 u50 50),Z3827⟩,⟨Z1051,Z2041,(R u119 Z2886 119),Z3956⟩⟩,⟨⟨Z146,(R u82 Z1319 82),Z2243,(R u63 Z3265 63)⟩,⟨(R u65 Z440 65),Z1536,Z2435,Z3684⟩,⟨(R Z829 u96 96),(R Z1901 u97 97),(R (R Z2721 u55 55) u61 61),Z3858⟩,⟨(R u82 Z1108 82),Z2062,(R (R Z2959 u123 123) u125 125),Z4054⟩⟩,⟨⟨(R u65 Z233 65),Z1369,Z2269,Z3339⟩,⟨Z572,Z1746,(R (R Z2484 u111 111) u128 128),Z3756⟩,⟨Z952,(R u98 Z1949 98),Z2781,Z3883⟩,⟨(R u119 Z1168 119),Z2106,Z2997,(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z319,Z1424,Z2333,Z3538⟩,⟨(R u79 (R u77 Z648 77) 79),(R Z1795 u97 97),(R (R Z2616 u55 55) u59 59),Z3789⟩,⟨(R u82 Z999 82),(R u119 Z2000 119),(R u127 (R u119 Z2847 119) 127),Z3928⟩,⟨(R Z1230 u96 96),(R u98 Z2160 98),(R Z3096 u59 59),Z4127⟩⟩⟩,⟨⟨⟨⟨Z88,Z4163,Z88,Z88⟩,Z1277,Z2223,Z3222⟩,⟨Z378,(R u77 Z1490 77),Z2374,Z3613⟩,⟨Z790,Z1855,Z2682,Z3831⟩,⟨Z1064,Z2046,(R u119 Z2892 119),Z4034⟩⟩,⟨⟨Z184,(R u82 Z1329 82),Z2254,(R u63 Z3270 63)⟩,⟨Z460,(R Z1549 u96 96),Z2453,Z3716⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),Z2733,Z3862⟩,⟨(R u82 Z1119 82),Z2074,(R (R Z2964 u123 123) u125 125),Z4060⟩⟩,⟨⟨Z261,(R (R Z1391 u75 75) u123 123),Z2276,Z3432⟩,⟨Z590,Z1764,Z2499,Z3761⟩,⟨Z963,Z1969,Z2794,Z3895⟩,⟨Z1182,(R Z2114 u97 97),(R Z3013 u114 114),Z4105⟩⟩,⟨⟨Z333,Z1436,Z2341,Z3543⟩,⟨(R u79 (R u77 Z658 77) 79),(R u34 Z1802 34),Z2623,Z3800⟩,⟨(R u82 Z1009 82),Z2013,(R u119 Z2855 119),Z3934⟩,⟨Z1235,Z2170,Z3117,Z4131⟩⟩⟩,⟨⟨⟨Z113,(R Z1286 u81 81),Z2229,(R (R Z3226 u125 125) u128 128)⟩,⟨Z403,Z1507,Z2379,Z3635⟩,⟨(R u79 Z804 79),(R Z1877 u33 33),(R Z2695 u114 114),Z3837⟩,⟨(R Z1075 u81 81),Z2053,Z2922,Z4040⟩⟩,⟨⟨(R Z193 u66 66),Z1343,Z2258,Z3324⟩,⟨(R Z510 u66 66),(R u63 Z1568 63),Z2460,Z3722⟩,⟨Z924,(R u34 Z1922 34),Z2755,Z3873⟩,⟨Z1140,Z2083,Z2969,(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨(R Z294 u66 66),Z1398,(R (R Z2300 u13 13) u61 61),Z3473⟩,⟨(R Z612 u75 75),Z1778,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3765⟩,⟨(R Z969 u81 81),(R Z1983 u55 55),(R Z2802 u114 114),Z3908⟩,⟨Z1189,(R u34 Z2131 34),Z3071,Z4112⟩⟩,⟨⟨(R u79 Z341 79),(R Z1443 u96 96),Z2356,Z3572⟩,⟨(R u77 Z669 77),(R u98 Z1827 98),(R u119 Z2639 119),Z3806⟩,⟨Z1021,Z2019,Z2875,Z3938⟩,⟨Z1245,Z2185,(R Z3121 u123 123),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1303 18),Z2235,(R u63 Z3235 63)⟩,⟨(R u1 Z420 1),Z1519,(R u63 Z2390 63),Z3661⟩,⟨(R u79 Z810 79),Z1887,Z2700,Z3847⟩,⟨(R u18 Z1089 18),Z2057,(R (R Z2935 u59 59) u61 61),Z4047⟩⟩,⟨⟨(R u65 Z221 65),(R Z1363 u59 59),Z2265,Z3331⟩,⟨Z528,(R u98 Z1735 98),Z2476,Z3737⟩,⟨(R Z938 u17 17),(R u98 Z1938 98),Z2767,Z3878⟩,⟨(R Z1154 u55 55),Z2094,(R Z2990 u50 50),(R (R Z4073 u32 32) u96 96)⟩⟩,⟨⟨Z304,Z1410,(R u77 Z2320 77),Z3496⟩,⟨(R Z616 u75 75),Z1789,Z2598,Z3774⟩,⟨(R u18 Z983 18),(R u119 Z1990 119),(R u127 (R u119 Z2840 119) 127),Z3917⟩,⟨Z1212,(R u98 Z2151 98),(R Z3092 u59 59),Z4119⟩⟩,⟨⟨Z349,(R Z1469 u61 61),Z2361,Z3579⟩,⟨(R u77 Z699 77),(R u98 Z1837 98),Z2653,Z3813⟩,⟨Z1032,Z2026,(R Z2881 u55 55),Z3949⟩,⟨(R Z1256 u17 17),(R Z2196 u59 59),Z3191,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4159,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1268,(R (R Z2220 u75 75) u123 123),(R Z3200 u61 61)⟩,⟨Z363,Z1478,Z2369,Z3595⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),Z1850,(R Z2673 u50 50),Z3828⟩,⟨Z1057,Z2042,(R u119 Z2888 119),Z3957⟩⟩,⟨⟨Z172,(R u82 Z1322 82),Z2250,(R u63 Z3266 63)⟩,⟨(R u77 (R u65 Z449 65) 77),Z1545,Z2446,Z3686⟩,⟨(R u18 Z891 18),(R Z1903 u97 97),(R (R Z2722 u55 55) u61 61),Z3859⟩,⟨(R u82 Z1109 82),Z2064,(R (R Z2960 u123 123) u125 125),Z4055⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R (R Z1388 u75 75) u95 95),Z2270,Z3341⟩,⟨Z574,Z1751,(R (R Z2485 u111 111) u128 128),Z3758⟩,⟨Z960,Z1955,Z2787,Z3884⟩,⟨(R u119 Z1171 119),Z2109,Z2998,(R (R Z4078 u32 32) u96 96)⟩⟩,⟨⟨(R u79 Z328 79),Z1428,Z2336,Z3539⟩,⟨(R u77 Z651 77),(R Z1796 u97 97),(R (R Z2619 u55 55) u59 59),Z3791⟩,⟨(R u82 Z1000 82),(R u119 Z2003 119),(R u127 (R u119 Z2849 119) 127),Z3929⟩,⟨(R Z1232 u96 96),(R u98 Z2161 98),Z3111,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4164,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1280,Z2224,Z3223⟩,⟨Z396,(R (R Z1495 u95 95) u125 125),Z2375,Z3620⟩,⟨Z792,Z1866,Z2690,Z3832⟩,⟨(R Z1070 u81 81),Z2047,Z2897,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z185,(R u82 Z1332 82),Z2255,(R u63 Z3272 63)⟩,⟨Z462,(R Z1550 u96 96),Z2456,Z3718⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),(R u119 Z2739 119),Z3863⟩,⟨(R u82 Z1120 82),Z2076,Z2965,Z4061⟩⟩,⟨⟨Z276,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2281,Z3439⟩,⟨Z609,Z1765,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3762⟩,⟨(R Z965 u81 81),Z1971,Z2795,Z3896⟩,⟨Z1185,(R Z2115 u97 97),(R Z3015 u114 114),Z4108⟩⟩,⟨⟨(R u79 Z334 79),Z1440,Z2342,Z3559⟩,⟨(R u79 (R u77 Z659 77) 79),(R u34 Z1810 34),(R u119 Z2626 119),Z3801⟩,⟨(R u82 Z1010 82),Z2015,Z2859,Z3935⟩,⟨Z1236,Z2172,(R (R Z3118 u123 123) u128 128),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1290 18),Z2230,(R (R Z3227 u125 125) u128 128)⟩,⟨Z404,Z1508,Z2380,Z3637⟩,⟨(R u79 Z805 79),Z1880,(R Z2696 u114 114),Z3839⟩,⟨Z1076,Z2054,Z2932,Z4044⟩⟩,⟨⟨Z194,Z1344,Z2259,Z3325⟩,⟨Z516,(R u63 Z1571 63),Z2461,Z3724⟩,⟨Z926,(R u98 Z1932 98),Z2756,Z3874⟩,⟨(R Z1151 u55 55),(R Z2089 u33 33),Z2977,(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨(R Z295 u66 66),Z1402,(R (R Z2302 u13 13) u61 61),Z3488⟩,⟨(R Z613 u75 75),Z1779,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3769⟩,⟨Z970,(R Z1984 u55 55),(R Z2804 u114 114),Z3909⟩,⟨Z1192,(R u34 Z2134 34),Z3087,Z4113⟩⟩,⟨⟨(R u79 Z343 79),(R Z1445 u96 96),Z2357,Z3574⟩,⟨(R Z693 u13 13),(R u98 Z1828 98),(R Z2644 u123 123),Z3808⟩,⟨Z1023,Z2020,Z2877,Z3939⟩,⟨Z1247,(R Z2191 u59 59),(R (R Z3122 u123 123) u128 128),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1306 18),Z2239,(R u63 Z3236 63)⟩,⟨(R u1 Z421 1),Z1533,(R u63 Z2394 63),Z3680⟩,⟨(R u79 Z812 79),Z1892,Z2706,Z3848⟩,⟨Z1100,Z2058,(R (R Z2938 u59 59) u61 61),Z4048⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),(R Z1364 u59 59),Z2266,Z3333⟩,⟨Z532,(R u98 Z1736 98),Z2479,Z3738⟩,⟨Z948,(R u98 Z1942 98),Z2768,Z3880⟩,⟨(R Z1155 u55 55),Z2096,Z2992,(R (R Z4074 u32 32) u96 96)⟩⟩,⟨⟨Z307,Z1414,(R (R Z2323 u111 111) u125 125),Z3506⟩,⟨(R u79 (R u77 Z645 77) 79),Z1790,Z2604,Z3784⟩,⟨(R u18 Z985 18),Z1991,(R u127 (R u119 Z2841 119) 127),Z3918⟩,⟨Z1214,(R u98 Z2152 98),(R Z3093 u59 59),Z4120⟩⟩,⟨⟨Z353,(R (R Z1470 u13 13) u61 61),Z2363,Z3585⟩,⟨(R u77 Z700 77),(R u98 Z1838 98),Z2654,Z3817⟩,⟨Z1037,Z2028,(R Z2882 u55 55),Z3950⟩,⟨(R Z1260 u17 17),Z2198,Z3194,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4160,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1273,(R (R (R Z2221 u75 75) u111 111) u123 123),(R Z3201 u61 61)⟩,⟨Z372,(R u77 Z1479 77),Z2370,Z3596⟩,⟨Z777,Z1852,Z2678,Z3829⟩,⟨Z1058,Z2044,(R u119 Z2889 119),Z3960⟩⟩,⟨⟨Z173,(R u82 Z1323 82),Z2252,(R u63 Z3267 63)⟩,⟨(R u77 (R u65 Z450 65) 77),Z1546,Z2448,Z3688⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1904 u97 97),(R (R Z2724 u55 55) u61 61),Z3860⟩,⟨(R u82 Z1113 82),Z2065,(R (R Z2961 u123 123) u125 125),Z4056⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R (R Z1389 u95 95) u123 123),Z2273,Z3349⟩,⟨Z584,Z1752,(R (R Z2486 u111 111) u128 128),Z3759⟩,⟨Z961,Z1958,Z2788,Z3885⟩,⟨(R u119 Z1174 119),(R Z2111 u97 97),Z3003,Z4103⟩⟩,⟨⟨(R u79 Z331 79),Z1429,Z2338,Z3540⟩,⟨(R u79 (R u77 Z656 77) 79),Z1799,(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨(R u82 Z1007 82),(R Z2006 u111 111),(R u127 (R u119 Z2850 119) 127),Z3930⟩,⟨(R Z1233 u96 96),(R u98 Z2163 98),Z3112,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4165,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1282 u81 81),Z2227,(R (R Z3224 u125 125) u128 128)⟩,⟨Z397,Z1500,Z2377,Z3632⟩,⟨Z795,Z1867,Z2691,Z3833⟩,⟨(R Z1072 u81 81),Z2051,(R Z2911 u128 128),Z4038⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1334 82),Z2256,Z3317⟩,⟨Z471,(R Z1552 u96 96),Z2458,Z3719⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1916 34),(R Z2751 u125 125),Z3866⟩,⟨Z1126,Z2077,Z2966,Z4063⟩⟩,⟨⟨Z287,(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2297 u61 61),Z3456⟩,⟨Z610,Z1766,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3763⟩,⟨(R Z966 u81 81),(R Z1979 u55 55),Z2799,(R (R Z3903 u32 32) u96 96)⟩,⟨Z1186,(R u34 Z2122 34),(R Z3016 u114 114),Z4110⟩⟩,⟨⟨(R u79 Z335 79),(R Z1441 u96 96),Z2343,Z3560⟩,⟨(R u79 (R u77 Z660 77) 79),(R u34 Z1815 34),(R u119 Z2632 119),Z3803⟩,⟨(R u82 Z1011 82),Z2016,Z2870,Z3936⟩,⟨Z1239,Z2174,(R (R Z3119 u123 123) u128 128),Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1297 18),Z2232,(R Z3228 u125 125)⟩,⟨Z405,Z1509,(R u63 Z2385 63),Z3639⟩,⟨(R u79 Z807 79),Z1881,(R Z2697 u114 114),Z3840⟩,⟨(R u18 Z1081 18),Z2055,(R (R Z2933 u59 59) u61 61),Z4045⟩⟩,⟨⟨(R u1 Z206 1),Z1352,Z2261,Z3327⟩,⟨Z521,(R (R Z1574 u15 15) u32 32),Z2472,Z3733⟩,⟨Z935,(R u98 Z1936 98),Z2757,Z3875⟩,⟨(R Z1152 u55 55),Z2091,Z2978,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨(R Z298 u66 66),Z1403,(R u77 Z2309 77),Z3493⟩,⟨(R Z614 u75 75),Z1780,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3771⟩,⟨(R u18 Z974 18),Z1985,(R u127 (R u119 Z2834 119) 127),Z3914⟩,⟨Z1201,(R u98 Z2145 98),Z3089,Z4114⟩⟩,⟨⟨(R u79 Z344 79),(R Z1446 u96 96),Z2358,Z3575⟩,⟨(R Z694 u13 13),(R u98 Z1829 98),Z2647,Z3809⟩,⟨Z1025,Z2021,Z2878,Z3945⟩,⟨Z1248,(R Z2193 u59 59),(R Z3123 u128 128),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1311,Z2240,(R u63 Z3246 63)⟩,⟨(R u1 Z426 1),Z1534,(R u63 Z2396 63),Z3682⟩,⟨Z818,(R Z1899 u97 97),Z2707,Z3849⟩,⟨(R u82 Z1103 82),Z2059,Z2948,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1366 u59 59),Z2267,Z3335⟩,⟨Z565,(R u98 Z1739 98),(R (R Z2482 u111 111) u128 128),Z3739⟩,⟨Z949,(R u98 Z1943 98),(R Z2778 u50 50),Z3881⟩,⟨(R u119 Z1159 119),Z2102,Z2994,(R (R Z4075 u32 32) u96 96)⟩⟩,⟨⟨Z310,(R Z1415 u32 32),Z2329,Z3531⟩,⟨(R u79 (R u77 Z646 77) 79),Z1791,Z2610,Z3786⟩,⟨(R u82 Z997 82),(R u119 Z1996 119),(R u127 (R u119 Z2843 119) 127),Z3923⟩,⟨Z1224,(R u98 Z2154 98),(R Z3094 u59 59),Z4122⟩⟩,⟨⟨Z357,(R (R Z1471 u13 13) u61 61),Z2365,Z3589⟩,⟨(R u77 Z701 77),(R u98 Z1839 98),Z2656,Z3823⟩,⟨Z1038,Z2031,(R Z2883 u55 55),Z3951⟩,⟨Z1262,(R (R Z2217 u111 111) u123 123),Z3195,Z4156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
