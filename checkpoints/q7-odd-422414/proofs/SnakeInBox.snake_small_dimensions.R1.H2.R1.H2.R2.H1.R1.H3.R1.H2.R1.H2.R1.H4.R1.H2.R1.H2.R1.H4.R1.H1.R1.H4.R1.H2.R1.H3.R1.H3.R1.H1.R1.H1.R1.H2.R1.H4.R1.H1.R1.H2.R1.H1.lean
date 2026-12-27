import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12214255651) (lf 90119) (lf 90119)) (lf 8560118009301034123400) (lf 1974417) (lf 1761463)) (node (node (lf 43432789794823) (lf 1876035) (lf 43432789794823) (lf 43432789794823)) (lf 7583703081) (lf 16711885015) (lf 3309861)) (node (lf 100615985488019) (lf 136901614297257) (lf 1941733) (lf 3490139)) (node (lf 10671538318) (lf 1876181) (lf 139104396091565) (lf 119856431841296))) (node (node (node (lf 2617434119) (lf 16107044899) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 120410953375891) (lf 14020102025498824900668)) (node (node (lf 792713258540826760) (lf 14362124374) (lf 792713258540826760) (lf 792713258540826760)) (lf 63225475784723) (lf 12765570287955624935450) (lf 3277107)) (node (lf 972878684850667656) (lf 103916399648923) (lf 62129454243913) (lf 3506539)) (node (lf 1368227) (lf 1646665) (lf 1990771) (lf 10201186328))) (node (node (node (lf 110511187435657) (lf 126455514972206) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 14832836821) (lf 1056889)) (node (node (lf 12013756563) (lf 15435874405) (lf 12013756563) (lf 12013756563)) (lf 8929061900174174208146) (lf 68725718491165) (lf 3473729)) (node (lf 50031738707979) (lf 4094074909) (lf 1925227) (lf 3277173)) (node (lf 1368103) (lf 58829174300683) (lf 16309182643) (lf 12482723868))) (node (node (node (lf 13624369291) (lf 136351656640566) (lf 13624369291) (lf 13624369291)) (lf 97318524477583) (lf 12617996332616565440534) (lf 3383707)) (node (node (lf 30238650327059) (lf 138553901154406) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 1802456) (lf 3457359)) (node (lf 51129237069845) (lf 175930450870320) (lf 1941613) (lf 3383707)) (node (lf 6715398561535624495238) (lf 1810637) (lf 139104664576181) (lf 100066161770526)))) (node (node (node (node (lf 1138823) (lf 639011) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 63228026200147) (lf 13872528070710125199448)) (node (node (lf 96216999387275) (lf 16643981379) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849709) (lf 14564368537) (lf 3309863)) (node (lf 118209782210711) (lf 833265998702641304) (lf 57731273252903) (lf 3162467)) (node (lf 2214846493) (lf 56630151028807) (lf 9298226494919463764140) (lf 128652524994576))) (node (node (node (lf 11208302727) (lf 16643981347) (lf 11208302727) (lf 11208302727)) (lf 6862972516324592599178) (lf 1089990970819895442) (lf 139104664395965)) (node (node (lf 3422740499) (lf 131955757547606) (lf 3422740499) (lf 3422740499)) (lf 63225878437907) (lf 121510733373595) (lf 3473719)) (node (lf 32437673631771) (lf 103366643826858) (lf 57731273269289) (lf 3285391)) (node (lf 368681) (lf 1646791) (lf 63228563054643) (lf 15369175064))) (node (node (node (lf 1138699) (lf 136351119769646) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 117108257235091) (lf 16107044965) (lf 117108257235091) (lf 117108257235091)) (lf 4094074901) (lf 139103053766869) (lf 3178821)) (node (lf 102815008776339) (lf 8389107741) (lf 1630362445917470794) (lf 3375481)) (node (lf 30239724199943) (lf 129207314768011) (lf 66528306159701) (lf 14630469660))) (node (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (lf 96768768688270) (lf 972895731106496662) (lf 3244315)) (node (node (lf 47830836371463) (lf 138554169589866) (lf 47830836371463) (lf 47830836371463)) (lf 170427993604118) (lf 106994141352965631956762658) (lf 3293523)) (node (lf 18144022454287) (lf 581699) (lf 68726792478797) (lf 3506559)) (node (lf 7046766631) (lf 43435743043599) (lf 139104664330421) (lf 117658348077086)))) (node (node (node (node (lf 1335435) (lf 14630469667) (lf 1335435) (lf 1335435)) (lf 90067113590792198824411146) (lf 63227757748243) (lf 16712114409)) (node (node (lf 96217938911371) (lf 1876046) (lf 96217938911371) (lf 96217938911371)) (lf 132503030833297) (lf 9150562459341049888920) (lf 3359023)) (node (lf 10330573015638421454868) (lf 33539064487963) (lf 1612345848116068390) (lf 3424615)) (node (lf 18143888220177) (lf 56630687883271) (lf 1657395039200706664) (lf 138548129792016))) (node (node (node (lf 13355835527) (lf 100067235512366) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 7852433491) (lf 139104597278908)) (node (node (lf 5570453523) (lf 14630559834) (lf 5570453523) (lf 5570453523)) (lf 102816485367955) (lf 120960977551514) (lf 3391803)) (node (lf 32437539397643) (lf 102816283967642) (lf 108807751456828358694338600) (lf 3457393)) (node (lf 1482915) (lf 1908937) (lf 1666395090623021106) (lf 133051108442136))) (node (node (node (lf 2885902347) (lf 117659958689846) (lf 2885902347) (lf 2885902347)) (lf 26941189316623) (lf 52232775721031) (lf 3293443)) (node (node (lf 30238247673875) (lf 16643981413) (lf 30238247673875) (lf 30238247673875)) (lf 16443154611) (lf 1135028616763703500) (lf 3162439)) (node (lf 120409073901723) (lf 139100906021045) (lf 130307900334283) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 128657491845258) (lf 64329148440629) (lf 15704342556))) (node (node (node (lf 43431850270727) (lf 128655343566906) (lf 43431850270727) (lf 43431850270727)) (lf 3288719405) (lf 66526426882121) (lf 3440927)) (node (node (lf 87421443301523) (lf 136355683172466) (lf 87421443301523) (lf 87421443301523)) (lf 100617327796375) (lf 1089999767986790562) (lf 3424599)) (node (lf 10551960966121102983182) (lf 630857) (lf 110016382146554406048989228) (lf 86871082516496)) (node (lf 12416524455) (lf 1504253957890424846) (lf 2040039) (lf 126454441230366)))) (node (node (node (node (lf 1006706695) (lf 15435874339) (lf 1006706695) (lf 1006706695)) (lf 96218878664843) (lf 120410953392339) (lf 68727329366109)) (node (node (lf 1187857) (lf 16241279054) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 51133398212635) (lf 3506479)) (node (lf 828746454143238280) (lf 1414163272303001626) (lf 15504007335) (lf 3342697)) (node (lf 319523) (lf 127007083520135) (lf 16175177961) (lf 10939990040))) (node (node (node (lf 84122371432583) (lf 117659421818926) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 14564368595) (lf 8658067577)) (node (node (lf 14161191059) (lf 131956025983066) (lf 14161191059) (lf 14161191059)) (lf 133603213598867) (lf 68725718605909) (lf 3350935)) (node (lf 32437673615371) (lf 4094124061) (lf 136905372803273) (lf 3391859)) (node (lf 1482925) (lf 50033081294923) (lf 134706483716307) (lf 286748))) (node (node (node (lf 10403045515) (lf 126456051843126) (lf 10403045515) (lf 10403045515)) (lf 1360113478899384334) (lf 47834326425623) (lf 3449251)) (node (node (lf 47830836387863) (lf 128658296356966) (lf 47830836387863) (lf 47830836387863)) (lf 12685058197) (lf 6376054863) (lf 3391821)) (node (lf 981871590588432522) (lf 138551150198956) (lf 129758144512170) (lf 3416479)) (node (lf 127005338443943) (lf 12249124504285601153036) (lf 112434676543674628493180980) (lf 16912449564))) (node (node (node (lf 25840603750411) (lf 138550948364346) (lf 25840603750411) (lf 25840603750411)) (lf 62125695688721) (lf 12691900403601361141784) (lf 3178789)) (node (lf 100615985504407) (lf 828762948696850582) (lf 893029) (lf 3178841)) (node (lf 87421510402190) (lf 1745097) (lf 132507057873069) (lf 100065222246416)) (node (lf 11879653513) (lf 16174915729) (lf 1990871) (lf 136350046027806))))) (node (node (node (node (node (lf 155655) (lf 12215148598) (lf 155655) (lf 155655)) (lf 1400875) (lf 131955087179920) (lf 1117025763931635894)) (node (node (lf 43433863536647) (lf 15435874371) (lf 43433863536647) (lf 43433863536647)) (lf 7583703057) (lf 14564384921) (lf 3326245)) (node (lf 118208171532435) (lf 136901614297241) (lf 2007269) (lf 3539291)) (node (lf 87421510402190) (lf 125358554317000) (lf 139104127393965) (lf 9664503824))) (node (node (node (lf 4764917767) (lf 16107462768) (lf 4764917767) (lf 4764917767)) (lf 129205167055019) (lf 133605361344659) (lf 14020102025498824769596)) (node (node (lf 1204243) (lf 15369683030) (lf 1204243) (lf 1204243)) (lf 32439284424723) (lf 12765570287405265141786) (lf 3359031)) (node (lf 972878684850651272) (lf 103916399583387) (lf 62129454243881) (lf 3178861)) (node (lf 1400995) (lf 5973286983) (lf 64329148555347) (lf 117657945423896))) (node (node (node (lf 110512261243017) (lf 128654538260526) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 16443449557) (lf 1056881)) (node (node (lf 14161240211) (lf 15436914790) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 14832853205) (lf 3506497)) (node (lf 85231410240267290920763402) (lf 8389107765) (lf 59930565173291) (lf 3309941)) (node (lf 30239724216359) (lf 58829979607051) (lf 1099011914909499570) (lf 548892))) (node (node (node (lf 13624500363) (lf 138550679928886) (lf 13624500363) (lf 13624500363)) (lf 96218744414351) (lf 14564384979) (lf 3293463)) (node (node (lf 47830836371475) (lf 131957099724906) (lf 47830836371475) (lf 47830836371475)) (lf 30239992635415) (lf 1859683) (lf 3490127)) (node (lf 51131384602653) (lf 175930450870304) (lf 68727060930667) (lf 3408255)) (node (lf 8486322021408760414342) (lf 1941709) (lf 139104933028053) (lf 102265185058846)))) (node (node (node (node (lf 1204359) (lf 1335374) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 63227623530515) (lf 1693423836756607080)) (node (node (lf 87420906365063) (lf 14362001486) (lf 87420906365063) (lf 87420906365063)) (lf 97318524493969) (lf 16711885001) (lf 3162411)) (node (lf 7896026202252887867526) (lf 1116994424628740264) (lf 56631493189671) (lf 3309923)) (node (lf 18144022437905) (lf 56630687948871) (lf 9298240007367613317292) (lf 131951059927056))) (node (node (node (lf 13355786375) (lf 16644333688) (lf 13355786375) (lf 13355786375)) (lf 8633913991695816810658) (lf 1744981) (lf 139104127525053)) (node (node (lf 5570224147) (lf 133055269191766) (lf 5570224147) (lf 5570224147)) (lf 92484965266054652776169490) (lf 120410684874907) (lf 3506487)) (node (lf 50029859676187) (lf 103366643826842) (lf 66528037642313) (lf 3375473)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 1666395641519816786) (lf 126454038577176))) (node (node (node (lf 1812062219) (lf 138550143057966) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 1761367) (lf 3227907)) (node (node (lf 116560313360530) (lf 16108003440) (lf 116560313360530) (lf 116560313360530)) (lf 12416622771) (lf 139103053766861) (lf 3227973)) (node (lf 120407194820755) (lf 68723570810909) (lf 1630362445917470762) (lf 3424633)) (node (lf 56628540203047) (lf 128657491853515) (lf 66528306159669) (lf 827420))) (node (node (node (lf 17043571204107) (lf 12483076154) (lf 17043571204107) (lf 17043571204107)) (lf 96768768655502) (lf 1777753) (lf 3277083)) (node (node (lf 47832447049751) (lf 133057014022256) (lf 47832447049751) (lf 47832447049751)) (lf 1396146124410372118) (lf 106994141370980030466244642) (lf 3342675)) (node (lf 18144022421519) (lf 614467) (lf 68726792478765) (lf 3539327)) (node (lf 3288670217) (lf 52232104501263) (lf 9150688575524852891828) (lf 119857371365406)))) (node (node (node (node (lf 1335443) (lf 14631067738) (lf 1335443) (lf 1335443)) (lf 90068884478223274941366282) (lf 63228026183699) (lf 16712114393)) (node (node (lf 96217938911367) (lf 15435874382) (lf 96217938911367) (lf 96217938911367)) (lf 132503030800529) (lf 1794139) (lf 3408175)) (node (lf 10330573015638421454856) (lf 33539064422427) (lf 1612345298024710182) (lf 3457383)) (node (lf 2214830105) (lf 98530627489893313900199942) (lf 13577380161132188991536) (lf 10200776728))) (node (node (node (lf 11208417415) (lf 102266258800686) (lf 11208417415) (lf 11208417415)) (lf 3288703019) (lf 6241853525) (lf 139104060407996)) (node (node (lf 10134659219) (lf 15369715802) (lf 10134659219) (lf 10134659219)) (lf 133603213615283) (lf 990912328639266970) (lf 3506491)) (node (lf 50031738724379) (lf 1548349) (lf 108807751488355205353373736) (lf 3482023)) (node (lf 1417385) (lf 1646729) (lf 16443662563) (lf 136349643374616))) (node (node (node (lf 5033385995) (lf 119858981978166) (lf 5033385995) (lf 5033385995)) (lf 25841409253391) (lf 52232775720983) (lf 3326211)) (node (node (lf 47830433718291) (lf 16644874360) (lf 47830433718291) (lf 47830433718291)) (lf 12685090997) (lf 6376087639) (lf 3211591)) (node (lf 120409073868947) (lf 139100906021037) (lf 130307900137643) (lf 3219847)) (node (lf 88859811120682653817520134) (lf 6241755211) (lf 68727597867093) (lf 16107044892))) (node (node (node (lf 25840603766799) (lf 131953878499386) (lf 25840603766799) (lf 25840603766799)) (lf 3288719401) (lf 48934106505241) (lf 3473695)) (node (node (lf 100615582834835) (lf 138554706460786) (lf 100615582834835) (lf 100615582834835)) (lf 12282388647) (lf 1876069) (lf 3473751)) (node (lf 10551960966121102950414) (lf 696397) (lf 110016824881924623227781164) (lf 9663963152)) (node (lf 11342766217) (lf 12322848423038629232654) (lf 2040023) (lf 128653464518686)))) (node (node (node (node (lf 1543626759) (lf 15436374118) (lf 1543626759) (lf 1543626759)) (lf 129204361732267) (lf 118211795902611) (lf 68727329366077)) (node (node (lf 26940249612303) (lf 16643981390) (lf 26940249612303) (lf 26940249612303)) (lf 32439284441139) (lf 52232909905947) (lf 3522863)) (node (lf 972861642219094152) (lf 1414163272302936090) (lf 1044962122311188646) (lf 3359083)) (node (lf 352291) (lf 126458200129735) (lf 16175177905) (lf 95667712540696))) (node (node (node (lf 110510650499207) (lf 119858445107246) (lf 110510650499207) (lf 110510650499207)) (lf 7315267629) (lf 14832804051) (lf 8658067569)) (node (node (lf 10403111059) (lf 133055537627226) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 51133398294557) (lf 3375425)) (node (lf 50029859659787) (lf 8389107771) (lf 136905372803241) (lf 3424627)) (node (lf 1876141) (lf 58829174317131) (lf 134706483585203) (lf 1335324))) (node (node (node (lf 11476787339) (lf 128655075131446) (lf 11476787339) (lf 11476787339)) (lf 1360112928808026126) (lf 12617996333166656897094) (lf 3482023)) (node (node (lf 30238247673863) (lf 131956831289446) (lf 30238247673863) (lf 30238247673863)) (lf 16443220149) (lf 6376054815) (lf 3359055)) (node (lf 981886983751221386) (lf 138551150149804) (lf 1062978719843958954) (lf 3473789)) (node (lf 100617059360903) (lf 1679563) (lf 112434676557187076642734132) (lf 10603487262))) (node (node (node (lf 43432789794827) (lf 639043) (lf 43432789794827) (lf 43432789794827)) (lf 3288702993) (lf 14564384981) (lf 3195173)) (node (lf 118208171548823) (lf 101717107974297) (lf 958565) (lf 3342681)) (node (lf 87421510402190) (lf 1876169) (lf 139104127639757) (lf 102264245534736)) (node (lf 15637815465) (lf 1974473) (lf 1990839) (lf 138549069316126))))) (node (node (node (node (node (lf 155659) (lf 12482723875) (lf 155659) (lf 155659)) (lf 32438747504683) (lf 1728595) (lf 2039929)) (node (node (lf 43433863667727) (lf 16107044931) (lf 43433863667727) (lf 43433863667727)) (lf 91882494582086001678942224) (lf 119311441666201) (lf 3162407)) (node (lf 100615985488007) (lf 136901614280857) (lf 1892455) (lf 3318163)) (node (lf 18144022470681) (lf 1630279) (lf 9298240007368016167116) (lf 15369109520))) (node (node (node (lf 4765048839) (lf 16241279011) (lf 4765048839) (lf 4765048839)) (lf 129204361715851) (lf 981902380739747986) (lf 14020102025498287898684)) (node (node (lf 1812111379) (lf 126458199326806) (lf 1812111379) (lf 1812111379)) (lf 63225878470707) (lf 121510733439179) (lf 3408183)) (node (lf 1269787) (lf 102816351084699) (lf 66527500755017) (lf 3244397)) (node (lf 1466531) (lf 7047028807) (lf 64329148555315) (lf 119856968712216))) (node (node (node (lf 900812294115631238) (lf 131953073193006) (lf 900812294115631238) (lf 900812294115631238)) (lf 12685025453) (lf 16443482325) (lf 3162371)) (node (node (lf 14161436819) (lf 15704342629) (lf 14161436819) (lf 14161436819)) (lf 4094074931) (lf 14832853197) (lf 3522881)) (node (lf 85232590831888008332066826) (lf 4094009373) (lf 59930564976683) (lf 3342709)) (node (lf 56628003282983) (lf 99739700883462732043010058) (lf 2007157) (lf 639004))) (node (node (node (lf 42333143965709) (lf 12482887738) (lf 42333143965709) (lf 42333143965709)) (lf 792729753094504590) (lf 119311441748119) (lf 3490073)) (node (node (lf 47832446984211) (lf 133056611369066) (lf 47832446984211) (lf 47832446984211)) (lf 170427993702438) (lf 63229100089443) (lf 3539279)) (node (lf 1302559) (lf 1441222253529661472) (lf 62129722712141) (lf 3441023)) (node (lf 1384489) (lf 1679501) (lf 139104933028021) (lf 10603749406)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 58827026554891) (lf 63228026216531) (lf 1693423836756607064)) (node (node (lf 96216999387271) (lf 14630469710) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849705) (lf 14564270233) (lf 3309867)) (node (lf 7896026205551422750854) (lf 1531963) (lf 1612345848116297798) (lf 3342691)) (node (lf 2214846489) (lf 47834057990151) (lf 1974385) (lf 133050571571216))) (node (node (node (lf 10134610055) (lf 16912449571) (lf 10134610055) (lf 10134610055)) (lf 8633859947400709554314) (lf 5973385299) (lf 139104597410012)) (node (node (lf 3422773267) (lf 136353804124246) (lf 3422773267) (lf 3422773267)) (lf 92487031319405306755432466) (lf 120960977617098) (lf 3522871)) (node (lf 32437539397651) (lf 103366643761306) (lf 66528037642281) (lf 3408241)) (node (lf 1384611) (lf 13490512009) (lf 1666395641519816754) (lf 128653061865496))) (node (node (node (lf 2885804043) (lf 102266795671606) (lf 2885804043) (lf 2885804043)) (lf 26941189349415) (lf 52232775721043) (lf 3260675)) (node (node (lf 1237015) (lf 16241279077) (lf 1237015) (lf 1237015)) (lf 12685058227) (lf 16980353237) (lf 3293509)) (node (lf 102815008776331) (lf 68723570745373) (lf 1630362445917274154) (lf 3449251)) (node (lf 56628003266567) (lf 119860459298954) (lf 68727329415253) (lf 1875996))) (node (node (node (lf 43431850270731) (lf 15369453626) (lf 43431850270731) (lf 43431850270731)) (lf 96218677297294) (lf 66526426882133) (lf 3359007)) (node (node (lf 47832446984199) (lf 136355548954736) (lf 47832446984199) (lf 47832446984199)) (lf 12416639155) (lf 1053968771944571042) (lf 3359063)) (node (lf 17044242358287) (lf 680003) (lf 68727060930637) (lf 83572547584016)) (node (lf 7046832169) (lf 1504253957890457670) (lf 9298276040562678857908) (lf 10604027934)))) (node (node (node (node (lf 89070240874630) (lf 1876003) (lf 89070240874630) (lf 89070240874630)) (lf 90068884532266470469812234) (lf 102157552558725185994768402) (lf 1121530463204868280)) (node (node (lf 711647915559436422) (lf 15704342606) (lf 711647915559436422) (lf 711647915559436422)) (lf 797232803100295312) (lf 52233044189267) (lf 3440943)) (node (lf 101715094462601) (lf 32439015923739) (lf 128108608643239) (lf 3539303)) (node (lf 2214830097) (lf 98531217821732469624815622) (lf 1657395039200706608) (lf 86871619387416))) (node (node (node (lf 13355901063) (lf 11677491246) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 7852466261) (lf 1056863)) (node (node (lf 10403094675) (lf 126458467762266) (lf 10403094675) (lf 10403094675)) (lf 102816619585683) (lf 120410617757850) (lf 3522875)) (node (lf 32437673615379) (lf 4094124085) (lf 132506789404873) (lf 3539313)) (node (lf 1482921) (lf 14564270217) (lf 16443662547) (lf 138548666662936))) (node (node (node (lf 5033517067) (lf 12214640694) (lf 5033517067) (lf 5033517067)) (lf 1360113478899417126) (lf 48934106488855) (lf 3350935)) (node (node (lf 17044108140551) (lf 16912449637) (lf 17044108140551) (lf 17044108140551)) (lf 12416622741) (lf 6376087631) (lf 3342663)) (node (lf 120409073868939) (lf 103916332548268) (lf 129207851638955) (lf 3375485)) (node (lf 100617059377319) (lf 7315497035) (lf 68727597867061) (lf 16241279004))) (node (node (node (lf 43432789811215) (lf 133053390143546) (lf 43432789811215) (lf 43432789811215)) (lf 3288719377) (lf 66526426882073) (lf 3490079)) (node (node (lf 118207768879251) (lf 138555109113976) (lf 118207768879251) (lf 118207768879251)) (lf 12282388631) (lf 827491) (lf 3490135)) (node (lf 10551960965571011592206) (lf 11953940565911115726914) (lf 139104396091627) (lf 10939924496)) (node (lf 15637749927) (lf 1974477) (lf 2039991) (lf 131951999451166)))) (node (node (node (node (lf 2617368583) (lf 15704342563) (lf 2617368583) (lf 2617368583)) (lf 102815948431499) (lf 133605361361107) (lf 68727329235005)) (node (node (lf 9731956873) (lf 16912449614) (lf 9731956873) (lf 9731956873)) (lf 63225610018867) (lf 12765570287955625001034) (lf 3211569)) (node (lf 972878684850667668) (lf 1414162721943142426) (lf 1908841) (lf 3391851)) (node (lf 417827) (lf 117661167575174) (lf 16175145137) (lf 100065759117336))) (node (node (node (lf 110511187370119) (lf 11677769774) (lf 110511187370119) (lf 110511187370119)) (lf 7315365933) (lf 16443416787) (lf 1056893)) (node (node (lf 12013723795) (lf 136354072559706) (lf 12013723795) (lf 12013723795)) (lf 8929061901273753084066) (lf 68725718605901) (lf 3408193)) (node (lf 50031738740763) (lf 68723570860085) (lf 9150634525732254580904) (lf 3506547)) (node (lf 1876149) (lf 58829979639883) (lf 16309313747) (lf 11677319196))) (node (node (node (lf 13624270987) (lf 131953610063926) (lf 13624270987) (lf 13624270987)) (lf 97318524510375) (lf 12617996333166656897046) (lf 3514795)) (node (node (lf 47830433718279) (lf 133056342933606) (lf 47830433718279) (lf 47830433718279)) (lf 16443154581) (lf 6375989279) (lf 3408207)) (node (lf 33537319477275) (lf 4094042145) (lf 129758144315562) (lf 3539325)) (node (lf 127005875364007) (lf 14832738507) (lf 139104933028083) (lf 10940039198))) (node (node (node (lf 43433863536651) (lf 14362001475) (lf 43433863536651) (lf 43433863536651)) (lf 7583703085) (lf 119311441764505) (lf 3227941)) (node (lf 100615582834823) (lf 136901614297269) (lf 1876195) (lf 3359067)) (node (lf 10671571094) (lf 1745101) (lf 139104127639725) (lf 9664315408)) (node (lf 12416524425) (lf 1646737) (lf 1892567) (lf 11677319203))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483584058) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827026571307) (lf 50033618231379) (lf 66528306077785)) (node (node (lf 87420906365067) (lf 16241279043) (lf 87420906365067) (lf 87420906365067)) (lf 97318524526737) (lf 16711885013) (lf 3211559)) (node (lf 118208171532423) (lf 136901614182553) (lf 57731273482279) (lf 3514795)) (node (lf 18144022470673) (lf 47834058006599) (lf 8855504637150434525356) (lf 126453501706256))) (node (node (node (lf 9597689991) (lf 16241680498) (lf 9597689991) (lf 9597689991)) (lf 129205167022219) (lf 1089988771796639890) (lf 139104664527037)) (node (node (lf 1812127763) (lf 128657222615126) (lf 1812127763) (lf 1812127763)) (lf 63225610002451) (lf 121510733439131) (lf 3424567)) (node (lf 17044376608779) (lf 846779546229620890) (lf 66527500754985) (lf 3342701)) (node (lf 1859747) (lf 7047159881) (lf 64329148424243) (lf 10201374744))) (node (node (node (lf 900812294652559497) (lf 133052584837166) (lf 900812294652559497) (lf 900812294652559497)) (lf 15906250925) (lf 14832803989) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 15705350250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852171315) (lf 16980353243) (lf 3547567)) (node (lf 85232590957988797898440714) (lf 8389107757) (lf 58830516477995) (lf 3252619)) (node (lf 56628540153895) (lf 129207314784459) (lf 68727597867123) (lf 14362001436))) (node (node (node (lf 112161729912970) (lf 117660227125306) (lf 112161729912970) (lf 112161729912970)) (lf 96768768688294) (lf 14430134423) (lf 3522841)) (node (node (lf 30238650327047) (lf 136355146301546) (lf 30238650327047) (lf 30238650327047)) (lf 170427993702422) (lf 106993846205060452603936802) (lf 3162451)) (node (lf 18144022454295) (lf 175930450772000) (lf 62129722712109) (lf 3473791)) (node (lf 3288670247) (lf 15906611405) (lf 136905641074869) (lf 10603839518)))) (node (node (node (node (lf 1204363) (lf 14362632278) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 50033618214931) (lf 1693423836756508760)) (node (node (lf 96217938927759) (lf 827470) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849681) (lf 16711884953) (lf 3326251)) (node (lf 1253401) (lf 33539064487979) (lf 1612345848116297766) (lf 3359079)) (node (lf 2214846481) (lf 56630151012359) (lf 62129722695729) (lf 136349106503696))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (lf 8633913990596238000266) (lf 6241820755) (lf 139104597409980)) (node (node (lf 5570256915) (lf 138552827412566) (lf 5570256915) (lf 5570256915)) (lf 102816619602099) (lf 120960977617050) (lf 3359035)) (node (lf 50029725442067) (lf 846779546229620890) (lf 108807456308923179341512744) (lf 3441009)) (node (lf 1417379) (lf 1777865) (lf 1666395641519685682) (lf 131951596797976))) (node (node (node (lf 5033287691) (lf 12214452278) (lf 5033287691) (lf 5033287691)) (lf 26941189349391) (lf 48934106587159) (lf 3285391)) (node (node (lf 17044108140563) (lf 16242221170) (lf 17044108140563) (lf 17044108140563)) (lf 12148170901) (lf 16980353229) (lf 3342661)) (node (lf 120407194820747) (lf 95509714816837451367415836) (lf 1630361895557480490) (lf 3539321)) (node (lf 56628540137479) (lf 128656552321162) (lf 68727329415221) (lf 15435874332))) (node (node (node (lf 17043571204103) (lf 126456320278586) (lf 17043571204103) (lf 17043571204103)) (lf 1450033) (lf 48934106603545) (lf 3408159)) (node (node (lf 84023517438318590189256710) (lf 138554572243056) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12416639143) (lf 1089997568963535010) (lf 3408215)) (node (lf 10551960966121102983190) (lf 811075) (lf 68727060930605) (lf 9663905808)) (node (lf 11879653543) (lf 1504253957890457614) (lf 2040051) (lf 15369224222)))) (node (node (node (node (lf 1105927) (lf 1876131) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 102158438020455122562727954) (lf 2072701)) (node (node (lf 783705509597364358) (lf 16107044942) (lf 783705509597364358) (lf 783705509597364358)) (lf 1080961228892078224) (lf 51133398278219) (lf 3457327)) (node (lf 119307280507017) (lf 1414163272303001642) (lf 15638257831) (lf 3178857)) (node (lf 2214797329) (lf 118210990497927) (lf 1657395039200673840) (lf 10200834072))) (node (node (node (lf 7305658333200028598407) (lf 11677581358) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234859) (lf 7852499029) (lf 25636634718)) (node (node (lf 12013707411) (lf 128657491050586) (lf 12013707411) (lf 12013707411)) (lf 133603213631667) (lf 1810525) (lf 3277117)) (node (lf 50029859659795) (lf 4094124077) (lf 132506789404841) (lf 3359091)) (node (lf 1876137) (lf 1663051) (lf 16443662515) (lf 10603446300))) (node (node (node (lf 10403029131) (lf 15369420854) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417102) (lf 52232641470487) (lf 3416479)) (node (node (lf 30238650343447) (lf 16913309820) (lf 30238650343447) (lf 30238650343447)) (lf 16443187381) (lf 6376087583) (lf 3342667)) (node (lf 837756402512576650) (lf 138551150198964) (lf 129758144512202) (lf 3391869)) (node (lf 96218610196615) (lf 7315628109) (lf 112434528969722038816768052) (lf 16643981340))) (node (node (node (lf 43433863553039) (lf 136351925076026) (lf 43433863553039) (lf 43433863553039)) (lf 7583703087) (lf 12691760790363645214744) (lf 3522847)) (node (lf 87421443301511) (lf 12282290327) (lf 860261) (lf 3539287)) (node (lf 87421577519247) (lf 1679561) (lf 132507057873101) (lf 95667175669776)) (node (lf 12416589993) (lf 1679505) (lf 1990887) (lf 133051511095326)))) (node (node (node (node (lf 4764852231) (lf 15704809578) (lf 4764852231) (lf 4764852231)) (lf 129205167038635) (lf 133605361377491) (lf 14020102025498824900700)) (node (node (lf 11879456905) (lf 119861129461846) (lf 11879456905) (lf 11879456905)) (lf 63225878454323) (lf 12765570287955625000986) (lf 3162419)) (node (lf 7969822186296669536392) (lf 103916399648939) (lf 66528037642343) (lf 3457387)) (node (lf 811043) (lf 126457260597382) (lf 132506990739632) (lf 102264782405656))) (node (node (node (lf 92919001391241) (lf 15369355310) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 14295916693) (lf 8658034801)) (node (node (lf 14161207443) (lf 138553095848026) (lf 14161207443) (lf 14161207443)) (lf 8929043885775664726162) (lf 68725718605853) (lf 3440961)) (node (lf 50031738707987) (lf 68723570860061) (lf 9150666052578913616040) (lf 3539315)) (node (lf 1026919682631073954) (lf 50033081278475) (lf 16309313715) (lf 12214255644))) (node (node (node (lf 11476885643) (lf 133053121708086) (lf 11476885643) (lf 11476885643)) (lf 97318524510351) (lf 12617996333166656798742) (lf 3547567)) (node (node (lf 47832447000599) (lf 136354877866086) (lf 47832447000599) (lf 47832447000599)) (lf 9002857885867424759956) (lf 1810649) (lf 3440975)) (node (lf 51129505521691) (lf 175925887369248) (lf 129207784521898) (lf 3359103)) (node (lf 127005338427527) (lf 15906480331) (lf 139104664576213) (lf 95668115193886))) (node (node (node (lf 25840603750407) (lf 14630469699) (lf 25840603750407) (lf 25840603750407)) (lf 3288670225) (lf 14564384969) (lf 3260709)) (node (lf 118207768879239) (lf 101717107875993) (lf 1908965) (lf 3391835)) (node (lf 10671571086) (lf 1876173) (lf 139104396091597) (lf 117657408552976)) (node (lf 15637881001) (lf 16174882961) (lf 1892535) (lf 11678277678))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23de14182770eed 0x23e60cc819f0a1d 0x165a47dc3af0705 0x1d8438748fd91ee) (w 0x19b63b0866c91ff 0x1d3434a49018d76 0x24163b086ba9207 0x1b12483c13d02dd)) (q (w 0x197436146c58cbe 0x1d2a361c67506ce 0x242e35f89098e9a 0x1cbe3a5874d0e5d) (w 0xe0a3a5c28306cd 0x1d84348490d890a 0x24461418596921f 0x18da489c51f0c11))) (q (q (w 0x245e32e89158ed2 0x246e0b989198cea 0x2476330875f0c6d 0x1d843a4491f8e92) (w 0x248e47f87489243 0x1a02357c7610d5d 0xdd40d586cd0e0a 0x249e48f860c924b)) (q (w 0x144c494c65b0e25 0x247e48f89129257 0x1a42496c7490c15 0x24843514691920a) (w 0x24be1ed88fa9243 0x165c3af87610e55 0x19da498c51f0c6e 0x88c13646778cbe)))) (q (q (q (w 0x24d60e582549267 0xd9a49bc90f0e55 0x197c3b5493984ee 0xce43e9493b8c6e) (w 0xd8c19c87c8927b 0x1f7c11187e2927f 0x250e09e81709283 0x95a47ec51f11f9)) (q (w 0xae400a49458416 0x1d4434f4947834a 0x252608481828d3f 0x17b24a5c33b06c1) (w 0x1a444a5494d85ae 0x1aea4a7c27704aa 0x10e449749518d5e 0x254e25884af09c2))) (q (q (w 0x5ca4aac5750aad 0x6024abc3651202 0x3ec0be495981f6 0x2576407801492b7) (w 0x3ec08d495f8122 0x24400a49618906 0x46a4b1c82f1096 0x1b82242c0fb090a)) (q (w 0x18f43fd49658e66 0x25a638386e292cf 0x196435346998d32 0x1d5c3ac86bc92d7) (w 0x1bf24b7c36512db 0x1d6435846fd8ec2 0x524b9c66f12e3 0x1bf43aa48139026))))) (q (q (q (q (w 0x25d641780148dfb 0x18da403c8070029 0x24ec35649778eca 0x133c26683829277) (w 0x11f623e890c92f3 0x243626a84d9113d 0x9644bdc65b0d2d 0x136c445497d8d82)) (q (w 0x13643f4497f8fce 0x524bfc97f09ba 0x53c00a4817902e 0x203c44f89818296) (w 0x1a8a4c1c4d509b2 0x242c30649858ec2 0x26264c286ba930f 0x1974355498b85d2))) (q (q (w 0x1404281862c8d57 0x131c256892f131b 0x26463a686f0931f 0x1bb63a487610dd9) (w 0x1cd2338c96b0ce1 0x4324c9c5970cbe 0x200c00a410d8176 0x265639987669007)) (q (w 0x96434bc6370d2e 0x266632f869a932f 0xe0a4cdc9910dbd 0x1d643ab499d8996) (w 0x197632e8674933f 0x19fc156864f0d41 0x228c40781be855b 0x1404281862e8c9f)))) (q (q (q (w 0x235c41781be901f 0x6ac32a8682905f 0x1a0e048817e8cab 0x5244d0c0f102f9) (w 0x5340a488129347 0x88c13349a582a2 0x5340488182934f 0x26ae111855c9353)) (q (w 0xc644d6c9710d49 0x26c60a5817c935f 0x25e236dc7610db5 0x1d6437f49b387f6) (w 0x1fea4dac6ef0dff 0x26cc3fa49b78c72 0x1fe24dcc7ef0ff6 0x1c4428849bb8c82))) (q (q (w 0x26fe32088ac937b 0x215c43189b310b9 0x19ce4b286729383 0x1a9a4dec6591379) (w 0x103445a49039206 0x1f624e2c8dd1387 0x1d7a4e3c33b0672 0x241631b8365120a)) (q (w 0xce43e749c98692 0xce443a49cb90de 0xd2442549cd8faa 0xd2447449cf8f7a) (w 0x147c28849d18fa2 0x1fe426e889a93a7 0x1b0e361817293ab 0x32a4ebc7ff0029)))))) (q (q (q (q (q (w 0x276e05a89d9888e 0x1fca405c80b0029 0x277e3fb89dd89ca 0x14f24f0c22104d1) (w 0x1f3a4f1c59f0762 0x279643787f10252 0x1cc23b4c7070ed1 0xf8c2c549e78cb6)) (q (w 0x1d8438d49e98a02 0x1644397860e8e37 0xcfc105831a8e5f 0x27b613a836693d7) (w 0x1cea4f7c5430c41 0x1d8439b473b8e9a 0x16224f9c6bb13e3 0x6dc0ff859f07c6))) (q (q (w 0x6cc0dc830a93eb 0x12d41ee83ce93ef 0xad419549f9895e 0x25b64b6836293f7) (w 0x1d2430749fd8c46 0x22a42fc88ea93ff 0x162628085889403 0x280e2fe85f911b9)) (q (w 0x280c45285f71155 0x158c28f872e9407 0xb4c195472f8c6a 0x254418c4a058596) (w 0x96a504c363140f 0x90411649039206 0x1912505c32b0662 0x1c33c8a0d8ea2)))) (q (q (q (w 0x81c1068a0f8356 0x284e28e860a9423 0x1fe250ac5c90c19 0x1d6439c4a178b8e) (w 0x286e21089f89433 0x1a94306845305cd 0x1ce433086570e92 0x1832229c6350e6e)) (q (w 0x115c22682e71242 0x113631a84530b5e 0x22942e385f11159 0x27b2229ca03115e) (w 0xed402244578d76 0x237c2fe88ac8caf 0x17c42f988a48d4b 0x285c3fd46a58d4a))) (q (q (w 0x17bc2f988aa8e6f 0x23c42fc88ac8e73 0x17ec45549218e72 0x217a50ec851142f) (w 0x287650e86010bf2 0x287e12b869106c9 0x19163238645000d 0x1cb2323c2a51405)) (q (w 0x171c2d7472d933e 0x9ac11f822e9443 0x68c1364a2384da 0x288e5118a258342) (w 0xd8c513c9510635 0xc72514c6350676 0x197c35a4a2b854a 0x1ad62e386228cbf))))) (q (q (q (q (w 0x222c516c5f31135 0x28c60e58512945f 0x28ce0d384fd09dd 0x1aa251ac6af0ea9) (w 0x1842af4a378cb6 0x15842ac4a3980be 0x28f6101831a9477 0x28fe02d805d0abd)) (q (w 0x113615285c70899 0x183a520c51f13fd 0x15d42ac4a438a3e 0x291e32d86c0948b) (w 0x2822524c5c50c59 0x9a2504c6350672 0x291c3984a4b8446 0x18c2526c367148f))) (q (q (w 0x2822527c5c50666 0x1aec1b34a09854a 0x294e2ba862c94a3 0x29562fa85f310a1) (w 0x295e2f885ef09dd 0x29662fd85ff09dd 0x5f24cec4c91339 0x110c2f54a5b817e)) (q (w 0xd8c4c482e694bb 0x11f407a846894bf 0x16ac2b08a4888fb 0x29862e286309493) (w 0x1c7a531c153095d 0xb6c316471f8e66 0x91c1344a658c66 0x9141344a678486)))) (q (q (q (w 0x7bc1344a698482 0x7bc01981e294d7 0x9b2536c26904da 0x1c4a537ca2300be) (w 0xa9418c4a37946e 0x1c763ac871c94e3 0x29ce264841d0959 0x161a53ac43d084d)) (q (w 0x197c18b4a778b36 0x24de49b825694f3 0x1b9a53dc1510661 0xdd420a86c90ea2) (w 0x29f62e3889c8dcf 0x52c41b80931015 0x6040be8059111a 0xcc40d18a0a94ff))) (q (q (w 0x2a0631a874a9417 0x2a0e42282750f15 0x2a0a542c24b04ee 0x18d452148f791ee) (w 0x2a1e2b186249507 0x1c42544c5630b29 0x13141c14a8b8e9a 0x2a3e2208382951b)) (q (w 0x60a548c4c50959 0x6e414b4a938296 0x143c2a18592952b 0x11fc1c1454384aa) (w 0x122c1c14a9788f6 0x2a6e54b84689533 0x1832546c4c31519 0x26b41734a9d88ea))))))) (q (q (q (q (q (q (w 0x29265248548953f 0x28de2888a3705d1 0x1cac34a87130a85 0x1aa433086590cb6) (w 0x147c17486a30d4e 0x150e13c81cb0c6a 0x12d232cc22504d9 0x1c7c2a6465b8792)) (q (w 0x1a564bd82568cc3 0x5234dc9930d35 0x135445946a38f32 0xa9454f46a79122) (w 0x283436446a99456 0x283a364c375000e 0x17b23ccc29b0546 0x22f22f6c62905b6))) (q (q (w 0x1382314c89b09aa 0x6b400a49938876 0x204c26a880a835b 0x28ae1fd8382941b) (w 0x213a54fc08702fd 0x1e92550c85309aa 0x1382551c7a109aa 0xdf42488aa587c2)) (q (w 0x134c4454aa786ee 0x2242486c90d111a 0x2572554c8a309b2 0xcc2555c80b09b2) (w 0xebc2704aad856e 0x2ac6221862c955f 0x2ace44a84d9114d 0x2ad63bf84d90ef9)))) (q (q (q (w 0x2ade41b84d91071 0x2ae645484d9112d 0x2aee44f81330f8d 0x2af641c84d31075) (w 0x13b255fc1cb0f55 0x2fc08544ed89fa 0x281e50383649583 0x6aa561c4c70c61)) (q (w 0x1aec1b142ad855a 0x12d41ee84ae958b 0x3041908156958f 0x136c06c816e9593) (w 0x2b362e389269597 0x1274567c6ff0ec5 0x17f42774ad18c6e 0xefc36444ef8bf2))) (q (q (w 0xd245624ad38772 0x18b2562c6410312 0x1841e74ad58492 0xd8a56bc4af095a) (w 0x2b6e31e8ad98692 0x261e320898706c5 0x16c256ec1510655 0xcc256fc54f062a)) (q (w 0x158c2a44ae18aaa 0x103c20386c895c7 0x12342448382880f 0x2a662438a9895cb) (w 0x1282515c3f51455 0xca2573c3bd0256 0x5ba574c2d105b6 0x61c3c94aeb8252))))) (q (q (q (q (w 0x29ac1364aed8eda 0x2bbe3b1863694d7 0x11248bc9170e01 0x15ec2ab4af183fa) (w 0x24ee49d82e695e7 0x1aae17386ab0de9 0x1ccc57ac7670c6d 0xfcc57cc6e115ef)) (q (w 0x2bf648c816e95f7 0x212a57fc67105cd 0x1d448d4b018aea 0x18e458088449607) (w 0x1da437a4b018c7e 0x2c1622f87698c6e 0x8a2583c919120d 0x2bba584c9470486))) (q (q (w 0x2c363ab8b0b8eb2 0x1d643b14b0f8c3e 0x1b3c1ba47578eae 0x18dc4ca87128d9f) (w 0x1c4e422851f0a1a 0x147c28689230c1d 0x2c223b1c841108a 0x248e2df855f00b6)) (q (w 0x1644398caf70e61 0x2bde422851f132b 0x2c12584c7070de9 0x1d5c3124b0581d6) (w 0x89c4a347578c6e 0x1d8439585909623 0x1c3e28f850d0e1e 0x2c4e221844509c1)))) (q (q (q (w 0xc7c15d800f0451 0x162c4bc8631059a 0x2c562e1855f0486 0x1ffc58a84e30ec5) (w 0x5fa3b1c37d107e 0x248c58882291472 0xfb2491c5c30abe 0x3b4286852515a6)) (q (w 0x1d3422f871101ca 0x1c1c3b286e30dea 0x1ff441a89150c6e 0x13541c5842b107a) (w 0x1f7c4918b1789c6 0x2c4c3b18579160a 0x17bc424838b09aa 0x20ec41b85f91072))) (q (q (w 0x1ffc2fd88311082 0x2c54271870e8ec7 0x158441f87ff108a 0x197c3b5470f86fa) (w 0x4ac18ec637063a 0x80c58887df1066 0x170c2af89230532 0x103c56949238ffe)) (q (w 0x5d41f684610102 0x1c1c33a86e30dea 0x20d4075812b122a 0xe2c26a883d0ffa) (w 0x187c303850c8ceb 0x1d843a687550e22 0x138c31b875f0eca 0x212c38785791246)))))) (q (q (q (q (q (w 0x12dc26684450f7a 0x17ec3b1846b09c2 0x20e41c585ef1092 0x20ec41b84d50bf2) (w 0x12b2303c8410ac2 0x181e30386e38986 0x5fa356c6c70d59 0x37c49d46f580ba)) (q (w 0x1d8e1c583ec8e1f 0x1d9c39986e1106e 0x1382491c3b70c6e 0x2af44914b1192f2) (w 0x17e441c86071082 0x260458287de9247 0xcfc3ab49818ffe 0x1ef42e189471066))) (q (q (w 0x1382419c4b7088a 0x12bc4c08b1588d6 0x20ce55b88391066 0x177c25780c10b85) (w 0xe2c419884b0992 0x248c1e48837002a 0x17ec2fc88311072 0x15843ff86070aa2)) (q (w 0xcfc18c46079082 0x21042b08af69067 0x17e455e85ef1092 0x2606066817c9247) (w 0x157c14c83251276 0x2c5c2fd88310b86 0x2c143ef85ef1092 0x20e42fd88310716)))) (q (q (q (w 0x2c5c2af4af78bf2 0x15e441b8af70452 0x2442087ff1246 0x212441c85fb1062) (w 0x20ec3038b130bde 0x46a491c5f9157a 0x1f7c07b8181004e 0x138422387bd0cea)) (q (w 0x11d4238879b106e 0x2104215892308d6 0x212441c85fb1062 0x17e441d86070bde) (w 0x1d863b089fe8ceb 0x241be83cd0ce9 0x1b8e37186758c0e 0x1f7c07586ab08bd))) (q (q (w 0x248e14c883102a2 0x1c3c22484890f35 0x2c5449182bb059e 0xa641c584c3095e) (w 0x15442e18837156e 0x20e458986750dc6 0x2c2fd85f91062 0x17dc3ff88410c0e)) (q (w 0x2c042f78848859f 0x1d843af42cf859e 0xf8c1c144498c6e 0x5ba167c83f059e) (w 0x147c286460781d6 0x1b2e36583748ceb 0x1b8e2c8872d0c3d 0xc6c358cb0b0d61))))) (q (q (q (q (w 0xe0c21c89928ebf 0xb3e167883f07c6 0x25e43b0c5dd0c59 0x1ffe41f863b1096) (w 0x101c56980e508c1 0x248e1e38a90880f 0x117c4ffc0cd0301 0x1a43b2874d0de2)) (q (w 0x1d9c39986e107e2 0x1b341ba4a918716 0x144c0f4853286eb 0x1c1c38046cd8a1a) (w 0x2bde0aa84b48e03 0x2112580c0eb05cd 0x1c4c4204b0b923e 0x2c2e58588408e27))) (q (q (w 0xf32358c6b10631 0x2c4e2ac855700c6 0x177c58bc4cd0c59 0x2c6e31c884b1633) (w 0x127a389c4e30e25 0xee42034b1d824a 0xfb429281cf077e 0x1c44370850d0a26)) (q (w 0x1d9c3a687330de2 0x2c4c27186370eca 0x20f43fe88350926 0x17bc42485fb1062) (w 0x20dc1c5842b06fa 0xfb21dcc5f91072 0x130c25683b715f2 0x20dc1c583b91076)))) (q (q (q (w 0xb3c2fc88391082 0x18dc567849e8773 0xf743898556880f 0x210441b838b162a) (w 0x2c1454887de8dc3 0x1bc6420838b0c6e 0x1bc2388c9790c59 0x28ac41b88310dc2)) (q (w 0x17e441c85fb059e 0xee41c185ef1092 0xee62fc8ab7107e 0x18fc58d8a2b1089) (w 0x20fc2f788490772 0x5c21dcc5f7059e 0x18fc42446e180ea 0x69c27646f18ffe))) (q (q (w 0xb060d282c089db 0x17aa0f0c1a103c1 0x69c27845eb8a06 0xafe0d282be89e3) (w 0x8aa114c1a30451 0x68c117422b8346 0x8b60d1822c845f 0xaf20f1c1a103c5)) (q (w 0x69415d42bd834a 0x1c4e281894c8577 0x14fa2c3c5010b0d 0x14042c5453f89fe) (w 0x161628085848b17 0x297229ec4ff0a79 0x69c52b47338a06 0x1d960d38a588e9b)))))))) (q (q (q (q (q (q (q (w 0x13ba2f6c4450bd9 0x66c10944ef834e 0x1d9e31f89128427 0x1762297c4f70a5d) (w 0xda41ca45d989f6 0xf161b583c4872b 0x14c210ac19b0429 0x13dc299453189ee)) (q (w 0x176e27d85da8a67 0xaaa2ebc4fb0bad 0x13e42b942ab833a 0x15c627c85708ae7) (w 0x105220bc36d082d 0x66c108441586da 0x74e0cc81d28423 0xe4a0e8c19903a1))) (q (q (w 0x67c274439386d2 0x139e0cf84e689d3 0x29da275c19f09d5 0x135c48347ff8a02) (w 0x19660488658920f 0x253a489ca2514d9 0x66c508494d8c86 0x28461b58ad2929f)) (q (w 0x1a4e4c63d1391 0x194c00346518ca2 0x192632480068ca7 0x1a325c64b000d) (w 0x19e40d540078c9a 0x19e633d81aa8c9b 0x6aa33dc67d0355 0x1a040d5467d8cfe)))) (q (q (q (w 0xf6636c83d88357 0xf6231bc76b0c6d 0x1c1c33243d98eb2 0x199e36386668ccb) (w 0x1b4233fc7510e11 0x1d4434246818ea2 0x1a2e3a8868a8d0b 0x19e2324c7530c91)) (q (w 0x1d1c32546798ea6 0x19ee3a3867a8c97 0x1a363c7470d95 0x1ca433e40078e52) (w 0x198e38286628cfb 0x1942365c7050dd1 0x1c141ba46518e0a 0x1a3e35c868e86eb))) (q (q (w 0x52329c6b90ca5 0x6c400a41a18342 0x69e0d380148363 0x520d1c1a30029) (w 0x6bc00a41a5834a 0x1ae63ee8014835f 0x52368c81b0029 0x208c00a46d9904e)) (q (w 0x1c163dd80148dd3 0x52383c82b0029 0x1dd400a4709903e 0x3600681be802b) (w 0x6fa008c011037d 0xdbc27440138026 0x139e1b784e6837f 0x6fa274c36f09d5))))) (q (q (q (q (w 0x13d427341bf89ea 0x13a627a84e889cf 0x17b2275c4fd09e1 0xf8c3ff44f18a06) (w 0x1ca631e894a8bdb 0x23f2303c4db0c0d 0x16f458947478c7e 0xb3c41f8383083a)) (q (w 0x11b41ba47518772 0x18f4425475388e2 0x11840b683f28eb3 0x1bfc4c889650946) (w 0x1dae577897715ea 0x1d442de83db0aad 0x2122167c3b9059e 0xef43b143b98c82))) (q (q (w 0x212a3b1c8370ea3 0x16442b085630e22 0xb3c421883f0a3e 0x1eee37f86dc8eeb) (w 0x24b23eec1331065 0x340d247ff923a 0x1dd4422481b8022 0xce41b1477587ea)) (q (w 0x14942938924903f 0x209e016810a9047 0x282a415c05f0459 0x1aea419c00f0186) (w 0x1cc42ca48fd923a 0x289652385949297 0x295e30686ed08b9 0xf8c1fa86f11089)))) (q (q (q (w 0xb3c3b188428de3 0x17e455e883b1072 0x2af44208af512ca 0x212432087638bf2) (w 0xb3c56b4a598bde 0x20fc1c184c3083a 0x266c1f942cf94b2 0x2976095860694b3)) (q (w 0x1dd2378c6f1059d 0x12b455b85b50e62 0x17bc42485f907b6 0xb3c3788763098a) (w 0x19cc0b842cf9082 0x128a378c3f30ce7 0x4940bf4731936a 0x1f7a3bac0690ec7))) (q (q (w 0x2b9c25080690ec6 0x24544b2870107de 0x2bd2536c3bd15ea 0x210c4228ae30e3e) (w 0x2a46124858694ef 0x1952567cb170c62 0x12fc5734ad3868e 0x2c6e47e8366960b)) (q (w 0xfba58fc6530e19 0x16c1164af995f2 0xd9c485860e9643 0x4c00689d69647) (w 0x19cc1f749d78022 0x2c96005815a8ce7 0x19ca593c0690301 0x4ac565467380ea)))))) (q (q (q (q (q (w 0x21142b187569653 0x158c4a547579086 0x2cae56d87bc9297 0x2cac596c1930f79) (w 0x49420284ae9657 0x2cc61ed84ac965f 0x2c4a167c5f7059d 0xe3c1f84b338ac2)) (q (w 0x104c508407180e2 0x1eee3dd849c966b 0x2cde4e78b0d0c45 0x20ec25b883709aa) (w 0x211c42485c70986 0xe0c266884b059e 0x1bf424f4b39907e 0x2cde25b8b369677))) (q (q (w 0x1d5a52bc0df14ad 0x212c4e786251666 0x133451984b7161a 0xb3c41f83830986) (w 0x2af2599cb390be2 0x130c5998abd8be6 0x2cce59c883f0706 0x65459ec8fd06c5)) (q (w 0x1ef42008777139e 0x20fc1c18b33099a 0xe0c2618b39157a 0x2cec31149cf907e) (w 0x155a55ec33f0266 0x10f43184b338ac2 0xd244b786229673 0x25be0ca85c7097e)))) (q (q (q (w 0x157c59dc2430b15 0x273c2704b3f8aae 0x2d0e2b085909683 0x128a5a2c02f0341) (w 0x284432283ef0096 0x20dc06980dd0c9a 0x117413e82810a56 0x2c242e583610b22)) (q (w 0x1aec39586ff12d2 0x24745778915124e 0x10343fe8835107a 0x18c431683330ac2) (w 0x17fc41840d39096 0x34a06eca571616 0x273c21580dd0b8e 0x110c23588451092))) (q (q (w 0x20e420684890f36 0x20fc1c18b4108f6 0x2cf2069c2cf108e 0x284206ec6310666) (w 0x212a52bc38d070e 0x1ddc0cb8acd01ba 0x1224221879b0802 0x20fc1c18b4108d6)) (q (w 0xb3c4238849139e 0x15d458940d381a6 0x2c2e58f84e681bb 0x152458fc71f0de5) (w 0xef41c584e508b6 0x22c0c04b47881a 0x2d2e0a884b09693 0x1b82595c8fd1655))))) (q (q (q (q (w 0x2cb459e49199232 0x2cac4258ac30666 0x2d0424484430f36 0x20fc1c180d31076) (w 0x138423d8ab681a7 0x273c41f838301a6 0x273e25f8abc81a7 0x24924ffc06913fd)) (q (w 0x2d0255ec56f0ada 0x20fc1c180d3090e 0x2cae2f1862c81a7 0x167a596c48709c1) (w 0xcec4824b418af2 0xd9c5238596969b 0x4ac25f849e969f 0x2d4e16d863296a3))) (q (q (w 0x34a5aac2db0bd5 0xa641954b57954a 0xef45684b59824a 0x171c235892695a3) (w 0x2124167884716b7 0x18b45aa863296bb 0x212c26783e316ab 0x34c1be82cf16ba)) (q (w 0x20fc4eb4b5796ae 0xe5600f839493af 0x210c1de84e50a91 0x5ea5aec5610aea) (w 0x1c9a5afc12500d2 0x11045584b618caa 0x182a5b1cb551563 0x1c942b84b658a5a)))) (q (q (q (w 0x2d9e1d8859e8ae3 0xe561f7839507d9 0xe3422f801b07e5 0x2dae2fb884096d3) (w 0x2db62ba857f15ad 0x194a5b7c3d307d9 0xfc41f6804f0036 0x117c05584170dd6)) (q (w 0xf7c1e74b7188b6 0x2dd638584e696e7 0x2dde2bb83c70aad 0xf4e1eb83d30a91) (w 0x5f25bcc6550e31 0xd4c1164b7b82a2 0x16cc2ac4b7d8662 0x2e0616682be96ff))) (q (q (w 0x2e161988b83865a 0x2e1e25880c3084d 0xdf426283c71246 0xde441f8a2a9713) (w 0x2e361fa80d29717 0xb3a5c7c2810e51 0x2e2c5c64b919716 0x2e361c5845a9717)) (q (w 0x2852419c0c51065 0x15b40d58abd0ea6 0x187c3de823d0696 0x2d9455784b70c46) (w 0x20e43fe8835107a 0x267c4bb8909108a 0x212c42385c715de 0x21245c58b570742))))))) (q (q (q (q (q (q (w 0xff43a38b6a942b 0x2bd44f387479092 0x28545c582cf108a 0x2af41408360942b) (w 0x189431185d50ba6 0x2e4e2b6859096d7 0x2e56515847b09c1 0x212c4238b5b09c1)) (q (w 0x211c2e38b371092 0x2d5a59bc8491096 0x17e459b4b5787f6 0x10142d74a15942a) (w 0xf8c1be8b54966f 0x28425adcaaf01a6 0x1174230846d071a 0x4bc3ef817d019a))) (q (q (w 0x127c24e81250256 0x25dc57789910dfe 0x21243fe883d081a 0x2d0c589412f8742) (w 0x2bd453689e71086 0x21144208a330a3e 0x4bc41c8b570bfa 0x133c26387bd1076)) (q (w 0x20fc5ad84b712f2 0x4be4248847142a 0x30c50ac3cf0961 0x29b656b8427001e) (w 0x2d0e2e283331585 0xb3a5abcb91025d 0x2bd44f3812f0e8e 0x32a097cb57108a)))) (q (q (q (w 0x2ce09081230166 0x1d1e4938a4f06c5 0x2cea527c5f11081 0x2cee2ab855f07ce) (w 0x4ba5abc5f31071 0x15fc3164b5b8be2 0x10141db8a489723 0x1182524c4af0962)) (q (w 0x23ea5cbc41101c6 0x12b247dc44107c2 0xcec1b14b87970e 0x2e6e19d83649733) (w 0x8442e7829f0b59 0x1ff441e868f0caa 0x15f41a986328d1f 0x17941a88630973b))) (q (q (w 0xcb406082be973f 0xedc5c34ba18652 0xe2c06983ed06f2 0x17cc5d1c8391712) (w 0x2d6c420891512d2 0x16aa5d2c83b025e 0x1a3c20286cf0b9a 0x12b429085230466)) (q (w 0xeec2ca85910a96 0x1cec38e83b70782 0x25dc5778a770e56 0x2d6c42084e5123a) (w 0x158c4238835107a 0x21144258ba51086 0xfb2347c83b1716 0xe2c1fd8b3b076e))))) (q (q (q (q (w 0x25a451985f31072 0x34c2f88841122a 0x4bc41d868f098a 0x1934345821096b7) (w 0xd341e0854b1717 0x29dc2b1834b067e 0x7a41fd88450eae 0x20f41c5850d0a26)) (q (w 0x1ef425b884b0ffa 0x2bbc38e89771516 0x2104423884309ca 0x1a3c26280d30be2) (w 0x4bc5ab812f1076 0x2e8c52741e996b6 0x7a4263891512d2 0x4bc2f9883b025e))) (q (q (w 0xf6c2f98b868697 0x7a4263812f06fa 0x1cec2d5434d9076 0x17cc536468f92ee) (w 0xd2c1a680d306f2 0x20ec09781e9098e 0x7a64978b8681a7 0xa521a5c3b71665)) (q (w 0x12dc58e4295847e 0x3ac3ef84e102fa 0x2c243808461019a 0x2104418838b122a) (w 0x34c20685f10bea 0x4bc5ab812f108e 0x1e6c06f8830869b 0x2cd2180c301060e)))) (q (q (q (w 0x10345c644098812 0x293c3b4c7690eaf 0xd3423584811072 0x34e097884701a6) (w 0x12b21a6c0d702dd 0x34a3dec3e707be 0x8a2069c12f0bde 0x19e434e412f8486)) (q (w 0xb1c2ed4285850a 0xe0a34ec5ab0b62 0x16b23efc99d1656 0x2d5241ec5cf053a) (w 0x1952527c3830af6 0x143a53bc27d0502 0xb9a58ec527038e 0x3ac0b94b2b8b4e))) (q (q (w 0x2cd61ee8a8e9667 0x15d41d78ab10705 0x2d6e030817e96af 0xaea5c6c0eb120d) (w 0xae419842bb859a 0x2e9619084ae9747 0x177c20e86310b86 0x2ea635082aa974f)) (q (w 0x1cf25d5c20f0a9d 0x15fc5aa473d9612 0xf8c5484bad86fa 0x161a548c6310c5a) (w 0x103422e4baf86fa 0x2ece206845a9763 0x5f25dac5c7130d 0x24745204bb78202)))))) (q (q (q (q (q (w 0x12042628b869483 0x25e45274bb99532 0x34e0698836949f 0x1eec3a847598eb2) (w 0x190c42247bb877a 0x17843174bbb81a6 0x1d444b48720977b 0x294c41c8b5d1086)) (q (w 0x17c442085f30c5a 0x28ac26688370bc6 0xfec1678847107e 0x20ec3ac8bbb0772) (w 0x1ab4174472181a6 0xe0c21c8ad696bb 0xb3c5b1857f0aea 0x2e1a5dfc4c7107e))) (q (q (w 0x2a64240848707b6 0x2efc31f88449783 0xebc1678bc11092 0x20fc31e884b098e) (w 0x1d0a422c72101a6 0x1a74153806d0ca2 0x286417383f100e2 0x1bcc37786ad12ca)) (q (w 0x275c18084610dee 0x139420282d31062 0x2b5c30a85f50716 0x166442388411086) (w 0x2b0c52988390b02 0x1f7c3bb82cf0be2 0xfec21585e30be6 0x2eec51583f50802)))) (q (q (q (w 0x18143ac8617098e 0x1c843fe8835107e 0x34c1dc8837108a 0x1c6123862e80db) (w 0x602032c06507b1 0x174c55e40d381f2 0x4cc24f42cf8baa 0x6240bf87e08603)) (q (w 0xf66110832c8773 0x68a34ec2230661 0x23f4394472180be 0x1d6619f86248e87) (w 0x1dde295852d1579 0xcc23fec1950f7d 0x291c5444835844e 0x21061a18362907f))) (q (q (w 0x210e13882730c99 0x211619d8a271735 0x212609b813b0ca1 0x6aa425c33506c5) (w 0x12d247ec27104e6 0xb3419849d782a2 0x200a5ddc32d157b 0x3442b80130022)) (q (w 0x2f0628b8266977f 0xcb25e1c08d04d5 0x166c1344bc58446 0x9a25e3c2231356) (w 0x78c1364bc98512 0xb343184bcb94d6 0x12c406184ac979b 0x13b42e18602979f))))) (q (q (q (q (w 0xe2c52c875697a3 0x1034398875694b3 0x5340a488028e63 0x15641ef83cc8eaf) (w 0x215c5df4bd38abe 0x2f5615c832a977f 0x2c8e13b851f1645 0x2f5e12282470c65)) (q (w 0x99a5ecc1f503c5 0x3041944bdb83b2 0x135c0b84bdd865a 0x26742574bdf8256) (w 0x2f8e1a487b697c3 0xafa5f2c2a50b59 0x15842ca4be785a2 0x2f401681a497d3))) (q (q (w 0x6cc14489e297d7 0x2fbe0e0826c97db 0x164c287824d0a95 0x18d44f389290e3e) (w 0x2fce4cc825697e3 0x24da34dc69b04b1 0x1d6a49bca890416 0x40c549475b97e2)) (q (w 0x2fc651383649527 0xd6a52fc63514bd 0xce452f4bf5859a 0x2fde4c5836694bf) (w 0xd8a5fcc0bd0349 0x262e31a83391316 0x2e125fdc1031361 0x20fc5cd4bfd8442)))) (q (q (q (w 0x684136483f8506 0x64c4c54bff8346 0xce40ca83649317 0x300e0cb8a809803) (w 0x155a602c3e70b15 0x5f2097c55f025e 0x40c3514c078206 0xce43e34c098f46)) (q (w 0x30360a7817e9817 0x283a607c4050b61 0x16aa0e2c1cd038a 0xa942d74c1189ca) (w 0x30562b0855c9827 0x95260bca190b5d 0xa941724c199332 0x1a4634882549837))) (q (q (w 0x30761b784f5141d 0x307e35d898505c9 0x2e6a610c2490b15 0x4044ae4c2384ea) (w 0x2df41954c25820a 0x309e1018c1496fb 0x30a6213843b0961 0x3c0854c2b95ee)) (q (w 0x2ce45f04c2d8012 0xc5a59cc3790992 0x204a19ec29b067a 0x1f22617c0f101ee) (w 0x171c45f4c31832a 0xa9452f4c339176 0x30d63628a8094bf 0x11d41b3890b1505))))))))) (q (q (q (q (q (q (q (q (w 0x13942d64a838c6a 0x15641ef855e986f 0x1dc04287709873 0x1f9c039877c9877) (w 0xe2c1f84c3b9876 0x1a5e34b825a987b 0x117261fc0851235 0x4a43e24c4181d6)) (q (w 0x1f4a621c8650fce 0x311643987f50252 0x23ba623c5790ab1 0x18ec2c84c498c86) (w 0x236c1c583f29897 0x30841964c4d912e 0x18da610cc390ab2 0x313e19d8a7994f2))) (q (q (w 0x84610886510d19 0x233c008800d0db1 0x21b44d187ee98a3 0x344034c538026) (w 0x60262ac86d0022 0x316607b8c578126 0x99a62dc14b1341 0x4400681a30342)) (q (w 0x99c02c8b4498bb 0x4c62a4b4584d2 0x12fc319886298ab 0x5341964c5f896e) (w 0x318e5ee8b4498c3 0xcb262ec01318b9 0x10ec2144c6398c6 0x4435c4c65894e)))) (q (q (q (w 0x1fbc00987ef001a 0x18bc22285ea98cf 0xca2635c63318d3 0xf8c2c44c6d85da) (w 0x24c5344c6f8b3e 0x3c40a4818298e3 0x24404981b098e7 0x31de3b28bd298eb)) (q (w 0x99a63cc2d30651 0x2e7263dc1f703e2 0x2e761a9857d18d2 0x1092634c3531741) (w 0x86c51144258876 0x16045f64a2384da 0x86c2be855897db 0x85c534832c8afb))) (q (q (w 0x31e61658c7898fb 0x278a63fc1db04d9 0x167a640c1bb0af2 0x1c340df4c838aea) (w 0xef41f64c858caa 0x3226537817e990f 0x244a645c3bd07dd 0x11ac3074c8d80be)) (q (w 0x5246034c8f89c2 0x23c0488014980f 0x5441964c918126 0x32564f885ae9927) (w 0x226264bc0630345 0x171c3c64c9994fa 0x16c1964c9b8f22 0x134264ec14d02fe))))) (q (q (q (q (w 0xcaa64fc4e1154a 0x18ba5f5c17f17d6 0x139442c4ca18bba 0x2841f280669947) (w 0xf9664e8bea80cf 0x2f4a5f5c3e70b0d 0x88c2af4ca58446 0x32a62fb8bd0994f)) (q (w 0x32ae0078a5b13f1 0x32b61bb837909a1 0x17dc2764caf955e 0x30c5ee85c30446) (w 0x158c3f94cb197aa 0x18bc5f586309967 0x2c5265ac2d717d7 0x129c2124cb7896e))) (q (q (w 0x32e62e185f9084b 0x319c65dc1d71785 0x32f610b82210346 0x99c04680890341) (w 0xd8265eccbd04d2 0x123c2704c1f983e 0xfdc1fe8382997f 0xb4019826a9983)) (q (w 0x331610d8c469987 0x164a663c1f70b3d 0x332e13b8cc98a3e 0x266e22d899b07d9) (w 0x2d4e2ba8b5314a5 0x2be2666c9790c65 0x9a257cc4d5077a 0xd443174ccf80d2)))) (q (q (q (w 0x185c4dc4cd18bca 0x334e27089b98b1a 0x184c316857f1531 0x26e64dc87ef19a6) (w 0x1faa669c5750c5d 0xef42504cd5877a 0x33661ff838299af 0x265631d85631329)) (q (w 0x1abc12b804b0635 0x152a66dc20b121e 0x1a6412c4cdd8416 0xd5c0dc835899bf) (w 0x13944958af486af 0x21dc23a879e86b3 0x1e7430087a29257 0x218423a879c99c3))) (q (q (w 0x14fe1d8853e99c7 0x339635184750e0d 0x339e0dd824913c5 0x33a61bc837d0805) (w 0x99a675c3bd11d1 0xecc0224ced80b6 0x33b6676826a99df 0x16c2678c4011875)) (q (w 0x1cf62068bb10e7a 0x33ce0fd81f504d5 0xd3267ac53b18dd 0x98c198434d830a) (w 0x33de08082b50306 0x2fe267cc09113c1 0x33ee195832d0442 0xe0a67ec085109d)))))) (q (q (q (q (q (w 0x3dc4014cff8bd2 0x13f43a64d0181e2 0x1d9627e87648e9b 0x17b2277c4fd09dd) (w 0x30c63245ed848e 0x30960848c2498cb 0x2e6a680c0f91a01 0x18ec5444b9b8c7a)) (q (w 0x206e009881a9513 0x2a1a35ac6390d69 0x136c6204a878c76 0x2ec62698bb09883) (w 0x2fb2681c0f71691 0x86c5e44bed8376 0x2b9e26a8ae69a0b 0x2d423a8c4d50ea1))) (q (q (w 0x13743704b5189ae 0x2c1626a8b048dc3 0x2e5a4a1c4d71285 0x6145944b9789b6) (w 0x210631c88409653 0x307226dc4db1665 0x6e45ce4b33833e 0x307631f8cca973b)) (q (w 0x20fa3b4c4d50ed1 0x66c108483f8c86 0x297e0c98a5e8423 0x320259cc3811671) (w 0x52c6554c818366 0x332e0d98cf49957 0x2b3248fc63f123d 0x18ec3714acd8c72)))) (q (q (q (w 0x2da626c8b688dc7 0x2d92339c4dd0ce5 0x18e44b74b658c7e 0x27f631e89fc92df) (w 0x1dda398c4d50e61 0x13245d3477789ee 0xb3e27c82ce8993 0x208a0e2c1990389)) (q (w 0x13644cd482389ee 0x2e9e2438bb89337 0x1ffa3b5c4dd0ed5 0x18ec5c947ff8c72) (w 0x2ece2698bb29727 0x21125dcc2b91961 0x18f461148458c7a 0x2ff60078bfc9847))) (q (q (w 0x2b4249cc6431271 0x136452c4ad189aa 0x1eee26c87ba94b3 0x313a5a6c63d1699) (w 0x13645a34c4f8c7a 0x2c8e3218b22968f 0x161a49bc63b126d 0x16fc5194cb18486)) (q (w 0x21b462a4cf58a32 0x24005815698ab 0x341e1a489fc82af 0x13942874d0990f2) (w 0x2c960048b249a17 0x99c6768243045d 0x16261bb85889a1b 0x9aa687c38b0a21))))) (q (q (q (q (w 0x13a2688c0690382 0xf6c1e64d138e1a 0x13fc280859e9a2b 0x22741c588e09a2f) (w 0x7740ea89e29a33 0x14f62c4853c9a37 0x23d22c4c05f1689 0x5f268ec8e10a3e)) (q (w 0x18c1144d1f81f2 0x14c2114c5590aae 0x4145ff453196f2 0x23c0c04d218202) (w 0x349619f86b49a47 0x349e2ac8c390b15 0x34a646e851f11e1 0x34ae46c851f11cd))) (q (q (w 0x1c1a696c01317fd 0x234c00680110026 0x22ac2e388ae9a5f 0x34ce1de854e9a63) (w 0x318a69ac379073d 0x86c1334d378446 0x2d4437e86229a73 0x34f602c80949a77)) (q (w 0x16aa69fc0bb0655 0x131c3194d41881a 0x233c2e388d69a87 0x171c6284d4591a6) (w 0x44009870712ea 0x69a6a3cd45001a 0x13f400680110026 0x352e157881a9a93)))) (q (q (q (w 0x23aa6a6c0130341 0x22ea6a7c8ef0b8e 0x1ada6a8c7d5097e 0x171c43046b78cfa) (w 0x355639b87f69aa7 0x182a671cce310a1 0x26ac42d4d578a3e 0x2a1a6acc5610ac6)) (q (w 0x17d46aa4d5b8692 0xf2457b4d558bf6 0x2a1c3968a8895ef 0x357614782688e5b) (w 0x9b26afc9e71511 0xadc1944d61811a 0x35962ff8a329ac7 0x32d26b3c0590d71))) (q (q (w 0x11d45d84cb58372 0x31ac5d785ea9ad3 0xb46b34baf97d6 0x35ae2b085929acf) (w 0x31aa6b6ca3f1265 0x15626b7cbaf048e 0x31ba6b8cd27048e 0xedc25a453d8a7a)) (q (w 0x18e458686b49ae7 0x35d60a98b44961b 0x2dc26bbc38b0fcd 0x1d6c3104b718716) (w 0x158c31d85c70a3e 0x35e615282e68eb7 0x35ee63c8c7b1a91 0x12d26bec3510655))))))) (q (q (q (q (q (q (w 0x41c604814f0dea 0x1bd63d187a91536 0x1bd4253846702f9 0xe0c1d484dd0f2a) (w 0x2a8c3d484c50986 0x119e3d084d90f46 0x1bd622581071811 0x1a8a4bec97d06c1)) (q (w 0x343d480110026 0x2b543184a9b8f52 0x44006870895ab 0x68a604c8c70026) (w 0x202a6bfc013001a 0x22440098011001a 0x224c0e5884e9b03 0x361609487c89b07))) (q (q (w 0x22d26c3c1711286 0x4f46c24d8989ca 0x3ac06b87a29b0b 0x28de0e58a369b17) (w 0x24017822f04d1 0x4cc09e87b69b1b 0x135426b87e69b1f 0x364e09587c09b23)) (q (w 0x1e7c3f180d910cd 0x1e7406c88509b2b 0x35c3d54d979b16 0x322c4274d998396) (w 0x4400a4c8b90b6 0x4c00686d09b37 0x31426cec8c30022 0x1a641f74c518026)))) (q (q (q (w 0x306431b469984ae 0x21840e588de9833 0x219c075884c9b3f 0x1bc26d0c5f90bf6) (w 0x18ec57a46f189ba 0x369607582e89b47 0x293613b8a4d1839 0xd8260ec09304d9)) (q (w 0x6243034da78d22 0x35ae1378d6a9b53 0xd92378c38b0de1 0xa8c1754dab84ee) (w 0xc6402882129b5b 0x3fc0d14daf862e 0x10346094db181ea 0x25fc09486b09827))) (q (q (w 0x2740224db38fd2 0xef446c4db58766 0x36de1f883ef0716 0x251442d81cb11b1) (w 0x1ca44744db984b2 0x1d0e31e87429b77 0x36f6321864111d9 0x36fe3d5818d0fe1)) (q (w 0xd2425f863d1a75 0xc141838d809a77 0x370e0478d5c9b83 0x18920ebc1d704d5) (w 0x228c5154dc58c7a 0x372635682e49b8f 0x5f2569c34315a5 0x92463143e587ca))))) (q (q (q (q (w 0x373653b87449b97 0x32126e7c3c90abd 0x742642c5c70baa 0x306c0108daf0352) (w 0x1abc4c28d79054a 0x374e01081d09ba3 0x186e305861b0b25 0x37564558d3117c9)) (q (w 0x125624a842f0dcd 0x25fa373c08f02fd 0x8941344dd7811e 0x278604489e09bb3) (w 0x9aa6edc71f0a95 0x155425a4ddd83b6 0x19126efc4230b86 0x19ec2b841398272))) (q (q (w 0x19ee0c487c68ae3 0x18f448e86bb06c6 0x37863f4897f0676 0x378e2b18ddb1b45) (w 0x379614682890c9d 0x1dfa6f0cde110cd 0x1a346e84de78802 0x374602886510d12)) (q (w 0xf1e2bb83c70ab9 0xc5c05380211ba1 0x1abc6bc8c1b0632 0xa941b186bb130a) (w 0x37a635d87289ba3 0x12bc6f5c4c31455 0x2444ae89830846 0x1aec48e88a30126)))) (q (q (q (w 0x28f26f6c63d06c6 0x6040bf8913024a 0x1abc4458ded147b 0xd8c35d891d121a) (w 0x219c6f0863d0676 0x1dfc0478a3c9bdb 0x37b4454851f1222 0x1aec36086af13ce)) (q (w 0x219c19d863d06c6 0x16846f08921114a 0x37be0ca87c69bdb 0x37ce0478df18efe) (w 0x2574394826f1985 0x244c05d86bb044a 0x28f40c0817f0d5e 0x219c19d8ded1be6))) (q (q (w 0x17c4ae4a3d9bc2 0x322448980331beb 0x37cc0c0817f0176 0x17dc6f08a3d1bda) (w 0x15642cd8d70947b 0x13946074c898c2e 0x99a607c8a713f2 0x60c0488c0f1912)) (q (w 0x3340e081250406 0x306c18c8317121a 0x1abc4f8891d1af2 0x18f41b186bb130a) (w 0x214445582a50676 0x303e4338a33114a 0x244c09282030d51 0x37cc0c0817f019a)))))) (q (q (q (q (q (w 0x22ac607886710a2 0xc5c4f78dd48d53 0x1af435789f1133e 0x21f46e883630d76) (w 0xa9419d863d101a 0x1a9430b84531156 0x4944d78d7888a7 0x37cc0c0817f019a)) (q (w 0xa9419d824b08a6 0x28f435485051156 0x114e6f0886710a2 0x37d2354c90d1239) (w 0x26be05d82691986 0x99a4f7c06904d5 0x7041324a3d8382 0x303e175806904cb))) (q (q (w 0x1912644c4bf113d 0x14dc6414d7181ce 0x22b42e28a129ba3 0x37863b0862d0b3e) (w 0x18cc2b08a2506cd 0x28aa512c64304de 0x2b942704ded8bbe 0x37d61f185869be7)) (q (w 0x22926fbc6411635 0x2d9c4ce4df98bee 0x2f660178bd89bf7 0x168459e86411241) (w 0x219c3e3833912fe 0x28f61018a3c9bfb 0x22b26ffc3e315c9 0x176a65fc641197e)))) (q (q (q (w 0x1a1432645db8862 0x22ac1528db29c03 0x379a6d9c33910a2 0x190c454888b0dc2) (w 0xc64359865d1b66 0x1fa43e383390252 0x21446fe88ab054a 0x171459b46b390ce)) (q (w 0x22a259bcac3095e 0x1aca6d9c6431366 0xd8a33dc7e90cf6 0x3c44af46b38d8a) (w 0x5f24afc17d02fe 0x2cb45154dfd824a 0x6044d7817e965b 0x33242cd88a8935f))) (q (q (w 0x17bc4528561115a 0x114c45785f70c5a 0x380e1b286c113ce 0x9bc43387c70672) (w 0x22ac122835505b6 0xd9435d86af14e2 0x21443e3833904de 0xa344544e0590ce)) (q (w 0x91c512864f1c0f 0x381431886330bc2 0x257c0928a711156 0x114c457885118b2) (w 0xd9435d86af0cf6 0x9bc43387c70672 0x12246604a25997e 0x1dfc702c4e1197f))))) (q (q (q (q (w 0x28964518a251bde 0x28943d181931c05 0x9bc43387c70672 0x380e122835505b6) (w 0x2441ef8575079d 0x60c31684b1052e 0x49455d80cd1a46 0x380c4558a711af2)) (q (w 0x9141aa81b505b6 0x261433d8453115e 0x21441af86bb0d5e 0xce451287a30326) (w 0xb6e13788670f8e 0x22b43278cc91c0d 0x17742f08561048e 0x17dc3188633114a))) (q (q (w 0x2cdc55d4e0384de 0x22ac1528a71024a 0x114c45782db1c06 0x279c35d89f10d5e) (w 0x64c428835f0d82 0x1f1c19c8a250f46 0x2aea16dc26f10ce 0x29c427281251492)) (q (w 0x17c42f788a51156 0x229c4f8871b0d5e 0xa24146864f16a6 0x190432188ad1152) (w 0x2b02701c7c70672 0x5f40bf84af005a 0xb6a55dc1251576 0x1aec22988af1c06)))) (q (q (q (w 0x1e8c0c9885106be 0x219c3e38339144a 0x6d40f142db84de 0x9246868d8d06aa) (w 0x22bc6f08575144b 0xc5a560c2db08a6 0x1d3a51ecc1b147a 0x1f1c19c8ac10d66)) (q (w 0x323a560c5f710ce 0x147c1b186bf1212 0x2b0445485ef115a 0x1f1c19c85f7114a) (w 0x260c4454ac190ce 0x31644af81250d62 0x2aec50486b092bf 0x2b0445582a512be))) (q (q (w 0x1f1c19c867b10a2 0x28ac454467b90ce 0x1afc484860b0a3e 0x177c2ee88ad06c6) (w 0x17dc31888a50b8a 0xce422988af1146 0x177633d88670f8e 0x29c44868125166d)) (q (w 0x1aec35789f1123a 0x177445582a506c6 0x114c45788510cf6 0x177643387c70672) (w 0x189e31386110b3d 0x189c3168a531449 0x178c51546278be2 0x22a431386310cf7)))))))) (q (q (q (q (q (q (q (w 0x228c3208643115a 0xb6e16d8453115e 0x64c3bf8e050f45 0x228c16d85dd1bde) (w 0xa9435842db8f8e 0x189e1fe89788bbb 0xb6c22988af1146 0xd8c35486ba92bf)) (q (w 0x131c4af877f032a 0xce416d8453115e 0x29c2354c8670f8e 0x1aa24afc6bb0d5e) (w 0x114c45788a31b66 0x18fc6ab42db85b6 0x1aa613b8b4c88a7 0x14ca4c1c1cb0d49))) (q (q (w 0x28962878513074a 0x2c7255dc2770e51 0x1944326870b09d2 0x824102801b0c8a) (w 0x261447f825505d2 0xa9414d82a3121e 0x1ca460f897d0d76 0x2b060e5833b0c7a)) (q (w 0x9d459bcde71151 0x8243294c8f84ee 0xc5c0e480a70e1a 0x306c6bc8a7109ce) (w 0x21f44558dd5054a 0x1abc4f88df9101a 0x2b0439486bb130a 0x21f4450880d191e)))) (q (q (q (w 0x22bc19d88ad0a82 0x219c42882db1072 0x1a4634887289583 0x22a434882751bcd) (w 0x82c45781cb129a 0x6fc66e494d914e 0x1944326870b0ad6 0xcf415282a30c8a)) (q (w 0x1abc38d8cdb062e 0x1a4435d81c90386 0x323c105833b0e52 0x21f456088a7129a) (w 0x20e4428880d1142 0x253643382db115e 0x144c29483eb0725 0x1c2c36a84e90a1e))) (q (q (w 0x191432886530c9a 0x261447f82e90036 0x814152829b0546 0x307c4be86bb0412) (w 0x18f43a187290d22 0x1ce21f5c1cb0676 0x1a4c4b88317054a 0x21f41f5452984aa)) (q (w 0x1504457880d1142 0x181442886a5191e 0x260c19d852887d7 0xfac453820b191e) (w 0x20e4428894d0c0a 0xfae43388af05b6 0x4e2294c1c305c9 0x4e63268135826a))))) (q (q (q (q (w 0x29e2348c0e11ae1 0x344c58e46938416 0xa8e15187990ca6 0x16c239ccc831151) (w 0x139c2edc5ad0bb6 0x193432a867f0e8a 0x147428f87388e87 0x8c12c851104de)) (q (w 0x172c2d647398036 0x253638581ab09ce 0x25f603f80790ca1 0x23fc151873905d1) (w 0x824102890f130a 0x323c1b08da70d76 0x2034450887d114e 0x369a151c1cb0c82))) (q (q (w 0x1904151820b191e 0x323c60f42a38396 0x1ce415282a28e73 0xa8e60581cb0c82) (w 0x20e41f588ad0c8e 0x191e433885105b6 0x814328894d1405 0xc6418b80a70412)) (q (w 0x261435789f105ce 0x21f464783610d76 0x724151880d1142 0xa8e32087390386) (w 0x1abc35d8c8f06c1 0x191c151820b062e 0x20e41f588ad0c82 0xa8e433885105b6)))) (q (q (q (w 0xa8a323cd970fd1 0x32e2151c8671816 0x2d8a39cc5c30186 0x243e26384e11bfe) (w 0xa8a53cc1971bcd 0x126c20a4ac18bde 0x139c2d685b10ba2 0x194c3a1870b0dd6)) (q (w 0x82c10482050ca2 0x35e45388317014e 0x261435789f1123a 0x1aec0e581c90386) (w 0x126e1528361183e 0x123c2e8c3fb1621 0x26144c18c1a983f 0x1e8c53c835f0d76))) (q (q (w 0x126c32188a9183e 0x203445188a110fa 0x20e464786050c2e 0x2b044558c0b10a2) (w 0xa8c1f582db10ce 0x193a16dc5fb0547 0xfe466c43eb8a76 0xb5c169862e87f3)) (q (w 0x260e27285b08937 0x29e6676822f04cd 0x2d9c6664ac183aa 0x183c21a85d8983f) (w 0x2d842b944358c16 0x2d861ea85728bb3 0x19541ea87270ae5 0x2512641ccdd0a9e)))))) (q (q (q (q (q (w 0x153a65cc999164e 0x33662728aef0e3a 0x195466dc7191449 0xcec31e8b3c99bb) (w 0x167a686c867115e 0x97c17c89e303fe 0x49414c818304c6 0x25fc4228317184a)) (q (w 0x228c2ac8203044a 0x17ec51988670676 0x284c2cf41ff8546 0x18842b081ff04de) (w 0x1afc357899f1212 0xcec31e86bb0d7a 0x18f41b188ad10ce 0x1d9a0ffc8670676))) (q (q (w 0x267c48486b5196e 0xd8c3b3c6bd0d7e 0x22ac69881ff1152 0x22bc19d863d0bf6) (w 0x343415188ad10ce 0xe8c30441ff914a 0x15ac41184950a1a 0x10bc058829f07a6)) (q (w 0x304461b86b50c42 0x1c6c4f8899f1212 0x1aec35e86bf11fe 0x34c41b1849589ca) (w 0x228443e85fb1156 0x22bc19d863d101a 0x343415188ad10ce 0x20e40ff88a7114a)))) (q (q (q (w 0x32020ffc2a30bfe 0x208e1148559047e 0x1d743628c8f1735 0x18f441185610c42) (w 0x28cc12588670676 0x9dc3b38b9a8ebb 0xcec452875d1152 0x22ac0ff8867115e)) (q (w 0x17fc45682db1a62 0x308c59b475d8546 0x21f427284950eb6 0xcec31e880d1142) (w 0x1d6e2ff88a4892b 0x34c43ae88a7092a 0x7fc68682db1156 0xa8c43388af115a))) (q (q (w 0x100a0ffc2a30bea 0xd9a16dc5750af6 0x302c1b144958c82 0x190448e86bb0c82) (w 0xa8a3aec867115a 0x2b5a3aec75d0bea 0x24343ae4767887a 0x131c5b184e09047)) (q (w 0x7fc15185fb1046 0x22a4526875a908b 0x29b421c84e08eb7 0x21142ba857f15ae) (w 0x7fc41185fb098e 0x291c24a41ff8546 0x375c4d744959992 0x15fe13782830efe))))) (q (q (q (q (w 0x1252411c6c506cd 0x7fc454897f0afe 0x18d415185ff114a 0x21142b088ad0eba) (w 0x20e40ff875a892b 0x22b44228561092a 0x17d43ae86350546 0x2a6427041ff8546)) (q (w 0x15fe1fb8a98892b 0x219c19d8b0d142d 0x64c3e3475b8546 0x37bc3bf8e050f46) (w 0x21160ff875d9146 0x1dfa3adc4b70eb5 0x130c3e381951982 0x1d6c45649af9146))) (q (q (w 0x22bc15188450bea 0x284e6af86c08eb7 0x1f1c0ca83fd0efd 0x228c3ad884512f2) (w 0x26bc486475b83fe 0x7fe0ff875b0eba 0x28823adc07704ad 0x1d426d475d881a)) (q (w 0x26be10b8c6e908b 0x51a50bcb5905cd 0x11820a3c64b0cd2 0x1b2523c36906da) (w 0x1a40e0825104d6 0x9fc1b34a4d84de 0x3ac57f8606966f 0xd3e35b834e95ff)))) (q (q (q (w 0x28c235bc3490f89 0x2040a34b598716 0x88c6b04b9b80f6 0x308e2068b509817) (w 0x9a222bc91d08ad 0x1f82612c217050e 0x37c3ca4c8199fa 0x5ca647c44b1b2e)) (q (w 0x343606c8cfd810a 0x35fa689c2771209 0x440ac4d5f8022 0x72c4cb4d618026) (w 0x12dc53085ae932f 0x31464678c5094c3 0x154e031855316e5 0x2dce3e9834911dd))) (q (q (w 0x35c63e9812b1171 0x35fe0e58cdf1879 0x369e44681330f89 0x36ce27d84f70c11) (w 0x375644f80eb10a5 0x2f7a6ebc1370d91 0x2c0ac4de18cba 0x352c6be4de78012)) (q (w 0x4c6cd4def8022 0xce43b74d9b801a 0x190413b8b1a9bf3 0x240e48182ea9637) (w 0x50a689c6431a25 0x1ae20a1c64b0cd2 0x72c687464b81e6 0x1104223811a8cd3))))))) (q (q (q (q (q (q (w 0x37fe1c585129a1f 0x380e44a8563112d 0x4400680130e09 0x3400986e89c0f) (w 0x10342d84e098022 0x21fc4924e0b854a 0x31ba43fc8b11022 0x1942492c59f0492)) (q (w 0x12ca09fc13f0282 0x128a0a0c3b7096e 0x357a1e1c13b0786 0x72c68544b3847e) (w 0xef409586729c1b 0x21cc6ab88768ce7 0x82c4714e0f90de 0x250c3fd4e1190e6))) (q (q (w 0x2143f14e1390f2 0x9e43be4e1590ca 0x344094e17912e 0x1eca009c0130022) (w 0x232c7044e1981b2 0x386e1c588da9c13 0x366a009c8b30025 0x310c5654d9b8f0a)) (q (w 0x380c44e4e1d8f42 0x227470186249c3f 0x8a62ba82289c43 0x22fa709ce13117d) (w 0x23aa711c879027a 0x23a2712c8ef159a 0x23b2713c8790416 0x346a64e259c4a)))) (q (q (q (w 0x1c45f54d4d8022 0x17ac2c1876680e3 0xb022c1c6310c66 0x14dc637476785a2) (w 0x1f0409588689c53 0x238c6a78c369c57 0x158c5874e2d91d6 0x381e3e68e069c5f)) (q (w 0x2d6a718c0871819 0x4145a44b5b810e 0x38d60a58bb69c67 0x38de3c780771135) (w 0x359a6dac0271b69 0x3ec37a4d6782ee 0x323e1708c8e8deb 0x32d261ec4d91879))) (q (q (w 0x13546434cb585a6 0x24463218910990f 0x34fa1e1c4d70785 0x18fc66444d7817a) (w 0x278e68b89e29993 0x14c2567c4cd159d 0x66c5c5453189ee 0x33de0a48cf69717)) (q (w 0x15c2642c19f1909 0x1364686457189f2 0x19ce0c386729a1b 0x36da2ecc4f90bb1) (w 0x6743cc4d3f89a6 0x30fe26e8c3e8f33 0x246257dc4d515f5 0x190c5b5491989ba))))) (q (q (q (q (w 0x359e05d8d6696d7 0x2b3a66bc4d519ad 0x13ec6424acf8bbe 0x36de32089ec990b) (w 0x252a269c4d30e79 0x13645b8473d8c76 0x2dc602e8c2a9297 0x38e608281010345)) (q (w 0x38b64768e2d11b5 0x109c21d837d1429 0x353c54e4a1593f2 0x38ee3d788ed1152) (w 0x2dc471c81a50661 0x5fc0be8bb7005a 0x332445c4e3d82a2 0x39061218d5e9c7f))) (q (q (w 0x26743188bad19fd 0x3c5b84cff837a 0x35de6bb87f096e3 0x390e5618ce90bd5) (w 0x100a722c0d915d5 0x24ac4334e47954e 0x392609987d890cf 0x392e43484bf0f81)) (q (w 0x39362248acd1a39 0x2f7a0c5c18b0edd 0x22ec3ea8073030e 0x3812727c7f70f1a) (w 0x2bb43ca4e51896e 0x1fd40c287d295db 0x38142618cc09ca7 0x2bb40c2818a9cab)))) (q (q (q (w 0x62e1c588b4830b 0x21f272bc45f1762 0x4cc45a4a47948e 0xad40d24e598f9e) (w 0x2ea60038ba89cb7 0x39362248e4d1a51 0x397645284750f55 0x48a29ec53d13c5)) (q (w 0x39347124cef99de 0x1f3c72287f09c9b 0x3916452886f0f56 0x1eba673cce70a79) (w 0x1545c54e539ca6 0x398672586b49cbf 0x398e19f81290631 0x22f2692c4bf1a49))) (q (q (w 0x1dc271fc8b51c7e 0x61457687b70322 0x2bb670e87e6830b 0x38766c78d850fd5) (w 0x33b2732c2171abd 0x68c6934e6783aa 0x1b4459186e89cd3 0x95613b82549cd7)) (q (w 0xad40808cf705f1 0x33dc4d486e899ef 0x39b630081fe99ef 0x39be19683531bdd) (w 0x37be737821d1bdd 0xcb419582b50345 0x39c60a687b69cdf 0x1c12325c0f90c95)))))) (q (q (q (q (q (w 0x373421a4e738292 0x373e1128dce9b9b 0x39d60d281a30661 0x195e08e86570231) (w 0x1c1a4a4c0911291 0x226273bc149029a 0x67c2d84e798716 0x2246ae4e7b833a)) (q (w 0x260e20689829abb 0x2ec422f8e7911b9 0x399e1468e669cf3 0x39f614681d504cd) (w 0x1d1e48e86bb0e8d 0x39fe52282410451 0x2df21ecc3d91cdd 0x18ac6fd4e6f834a))) (q (q (w 0x2f361688bcc9bf7 0xeae1d583ad023d 0x281a740c4e51a65 0x13744464a078c6a) (w 0x14426c8cd910fd6 0x6ac293860f08a2 0x8241028651038a 0x1abc47f89090636)) (q (w 0x1aec35f829f0552 0x18d413a8c01140e 0x300214fc1950672 0x9bc101831b944e) (w 0x76c049826b04da 0x1f1419c829f156e 0x219440488991126 0x136444d888f10f6)))) (q (q (q (w 0x17d400b863503fe 0x17ec0928e33156a 0x38f4082817d0bfe 0xb4c17c429f8bf6) (w 0xa7e14f897e88a3 0x14463f784dd1121 0x281e3f884dd1125 0x289e3fa84dd112d)) (q (w 0x9ac13681f71cc9 0x2434300829e9c7b 0x22d426a8892853f 0xddc2bd87109ccb) (w 0x22e426a88969d07 0x3a1e26a87809d0b 0x30ce64c84d51865 0x1f0214fc601053d))) (q (q (w 0x8841984d099a12 0x1fec26e889c9d13 0x34244e389fc9d17 0x1d2430d83609a13) (w 0x1c5447f86c50e56 0x18d428f8b4e91ff 0x2a046fc877a9d1b 0xad45be4a8186c6)) (q (w 0x3c0aa8c2a96fb 0x30a661484b49857 0x160a6fcc4c70b15 0x2d542c381b90492) (w 0x160e2638ad70832 0x1394747c4dd1131 0x1cac38d8ae313be 0x1c6e31a85630b22))))) (q (q (q (q (w 0x3a463f984dd1129 0x3042747ce8f0fed 0x1cac25689f1080a 0x171c38d8591076e) (w 0x3a442b186350a3e 0x18044bf44ad9d1e 0xdf41ef8b868e37 0x2a0e54187a09d27)) (q (w 0x3a5645684d91135 0x226a74bce350e35 0x2a0e26c88931506 0x3a5c5558c0d0e35) (w 0x1746144e99853e 0x3a5c555814f1d32 0x180438d85fb053e 0x1c6e31a8a80853f))) (q (q (w 0xa7e14f86011219 0xcc2540c349130d 0x13544344e9785ea 0x135444e4e9990ca) (w 0x10845314e9b917e 0x20dc26a883a9d3b 0x20ee743877c906f 0x3a1e3e284d50f91)) (q (w 0x13763be84dd0ee1 0x120454b83e316c5 0x1882750c4e11d3f 0x32524b6c63512da) (w 0x18344918749080a 0x325631a846b152e 0x160a598cb3115ad 0x289a2c1cb5507c6)))) (q (q (q (w 0x2cc425684191456 0x281c2f989d50a22 0x160a256c97f0bfa 0x2cc42c1c4191456) (w 0x17cc28884ad1d16 0x118c49144ad92fe 0x144425684e1152e 0x25fc2fc8d9112fe)) (q (w 0x191e6478646895b 0x6143058c350e9d 0x12941e484691b62 0x158c7488b3b0ab2) (w 0x171c28f86e30ac2 0x17cc2fe89d5140e 0x289c1d484dd09de 0x3a2c51583831982))) (q (q (w 0x12dc31a85111d1e 0x137c26184c5098e 0x36444bf85f9095a 0x3a6c6198a80894b) (w 0x13160a883e4895b 0xccc4e3834910f2 0x6543b644dd894a 0x1d3e0838b488a23)) (q (w 0x64c2564923894a 0x120c551846b1d0e 0xd240c98986895b 0x25fe46b8d450f9a) (w 0x158c4c3c4d5116d 0x22524eace851c06 0xa741724987930e 0x205e5fd8816940f)))))))))) (q (q (q (q (q (q (w 0x2b5a513cc6502f9 0x2a0a540c37d083a 0x136444e4b498506 0x364623a87a0986b) (w 0x36c60c981970edd 0x1eba288c5110f25 0x1dba701c78b032e 0x3a2e64d87911a0e)) (q (w 0x39a2747c10708d1 0x2fe40be4e69835e 0x28341cb8e8e9d23 0x11fc1bc84a50852) (w 0x135445d4e8f921a 0xa0c39644d59132 0x3a2e745878e8e5b 0x3a8e1a485c713f9))) (q (q (w 0x39a2746c2831d19 0x16f425a4e69834e 0x22ba752c3c9147e 0x13643e24c35986a) (w 0x136444c4ea78f8e 0x377c5d14ea99156 0x131626284a49bbf 0x25b2541ca831149)) (q (w 0x1364427496d8692 0x1e8a755c29f10a2 0x2132756c7a109b2 0x27ae42d87bf13d6) (w 0x1e22757c5f31219 0x297c4324eb19222 0xa7c15184d901be 0x1a0c2524a5f9d56)))) (q (q (q (w 0x275428f86e29d67 0x7f46da46e39d0a 0x25644b081fd823a 0x275626f84a501f6) (w 0x275455181911a0d 0x111c37184011076 0xe0c74d8c331d0e 0xf8425b86a712f2)) (q (w 0x17f473285f90c52 0x289c23446e3921a 0x3aca513c4df094a 0x129414f8091191a) (w 0x3acc2a188369d67 0x289c06681031d1e 0xff41d48e851076 0x17f473286e307f6))) (q (q (w 0x243425286290bf2 0x17cc14f8aa1130e 0x284c6014543921a 0x64c4b646e38506) (w 0x25b624184e0906f 0x1384742846b0e5d 0x18a4353890d172a 0x41c506472f9d36)) (q (w 0x283648684a50206 0x17f47328ea10e5d 0x1a9c4c3890d0bf2 0x150e48685f30a86) (w 0x1b8c4738e8d11b1 0x18d41418b4f1a3a 0x534374472f832e 0x17bc5d049878292))))) (q (q (q (q (w 0xfec5468b949427 0x300e0ca8d069543 0x130c66087d30f16 0x300c3e64d07896e) (w 0x118c5984c03896e 0x353c683846389c2 0x17e42a18aa111da 0x130c20c8b309543)) (q (w 0x150c55088ef1456 0x30444f983669543 0x2cc43d48405032e 0x9bc3c28c0312da) (w 0x233c6a288c30802 0x231c46b88cb1a2e 0x18d42fc85fd1542 0xf6c1e749f38a86))) (q (q (w 0x300e4a985429543 0x3a2a41fc195107d 0x3ec233872f1b62 0x2a3466083a9144e) (w 0x150c25284b70986 0x17e44f9854308c6 0x248c40b44638bfa 0xdfc20184a51c62)) (q (w 0x27cc2c6846306f6 0x107c2c144638a86 0x118c263898d1662 0x1cb2231c5f30a86) (w 0x330455c8ab50692 0x2acc5548c351456 0x131c25b84631d4e 0x1cb62a185838986)))) (q (q (q (w 0x2192397c8cb0705 0x10e45984817889a 0x1cb45548a2b09c2 0x2ad2491c4630a86) (w 0x3aa45408cc1107e 0x2acc7558543089a 0x136443284631552 0x300c0a882a31d4e)) (q (w 0x1cb42a184a5053e 0x248c55c8aa91d2a 0x82c18d444d88c6 0x219455b833304f2) (w 0xf8c26c8c590c66 0xa8c7538aab156a 0x52c0a78cc10706 0x10e4248812502a2))) (q (q (w 0x2cc455784e112a6 0x248c55c844d186a 0xa7c31a8ab31552 0x1cb42318543094a) (w 0x11365468a808637 0x2aa42a183fb1456 0x130c540472d88c6 0x2ae43718ab51982)) (q (w 0x2aa455985430e5a 0x297c3e246e388c6 0x3ab461a86e31d52 0xa7c23182a309b2) (w 0x13fc18486148dc7 0xc260de81b70a06 0x5fc0be8cab104d 0x12940a88463053e)))))) (q (q (q (w 0x3aa2231c6e30a86 0x1b8e7538a5f0bde 0x2a645d383e30ec1 0x2cc44a984e10956) (w 0x118c263831b131a 0x160c27044638a86 0x150c231831b091e 0x118e2fc890c8637)) (q (w 0x30cc4fe81931d0d 0x3a6c25b833b08c6 0x2d22255c6291d32 0x2ad46d882a30bee) (w 0x28ac66085f91572 0x150e2618467053e 0x150e2a185f91551 0x23b44778d4f1a0d))) (w 0x325a2c1c4c31456 0x289c2ac8557020e 0xc6c25284ef17f6 0x396ca8d0752))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,981883686357368922),(10,657604719695413264),(50,126034501605918514608316433),(51,6494028612805793497224),(54,11677712430),(56,9335151511563211866289),(89,7969948304130679447688),(105,100615985504398),(110,9335137998015014060236),(134,7896026205551691227270),(151,8670987639222433071242),(154,117570471193471488694116358),(156,16616688732437931716369072554770653190),(159,122407096840672632358789126),(160,986403777450582091),(161,1338782645162543749576811622776838),(163,1825580289944514897476308764278790),(171,102265185853575),(194,86871620321313),(197,8486484108109022879815),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(223,194621209362531),(226,2089335797133173826439968242941962),(232,10847144907794660253702),(233,10847144912192706764806),(235,792729753027199111),(240,819750800968704134),(241,1035927981128999046),(244,73148424792895005734387924),(254,7969682573058819350665),(255,14362820694),(264,163425616307353245215308726278),(265,10994736874783114616842),(266,10994736881380184383498),(276,76473450479738993033724076),(277,1053944579064430763),(278,1053937981860438154),(279,1053944578930204810),(298,1360149213027319846),(306,792729753094307879),(322,2271877479334687806636249575604240),(330,797232803033186448),(335,1499231),(337,117660227911766),(341,11289668611578937106450),(342,2312442300355490579888528234397714),(349,851282596369686674),(350,1089973376620331187),(351,1089971177462849682),(352,1089973376486105234),(359,2535600817311215543840439949131810),(365,1139541013624848528),(384,104575551798932480008347677),(388,1121522215793639576),(397,1917023),(398,4722789853673566847002),(414,11585118260682304167978),(421,129207783759947),(422,86441664338046867269173273),(423,2515266397298923014271456770277404),(427,16912982202),(428,38689869460746878073749542),(442,14942313105852063088706),(457,12027664488512367419398),(458,827042477460491792596377092168),(469,7416487435122425118868),(476,6715308475241841565725),(481,12765628834200420605963),(482,12175256455500821782538),(483,1085496717511073962),(489,1630361895557636173),(492,6936818045462168944774),(498,103366643671194),(501,75264524651110567131840598),(508,132506453704849),(515,4722789871818260496410),(516,2332724719933924086383570313297926),(522,12470404365078758055954),(523,12470512453668838203410),(530,995413179554291858),(538,931043344366755122988932988980),(548,576527279736995928),(550,8966171587494670934216),(552,6973693518111768363158),(553,1693419988130340967),(555,576512432504307729),(561,16309239903),(563,121506236194840),(574,68916704763853643288092819),(578,7933005262641651941512),(586,136904500281548),(589,139104060121269),(594,1294431),(597,76171477216197574843424793),(598,76171255841757343637250143),(601,1026919682966642856),(610,120409141239903),(612,9335147000265996673211),(617,34760233285634986286137366),(618,133055537627231),(619,103366643605651),(621,10551929453568162258958),(622,1135027508996448285),(627,194620672491619),(628,194621209395299),(629,16242262243),(630,15705358563),(631,1859799),(632,136355885326525),(648,83572547657752),(660,1396146124410445865),(663,13282160193960348811304),(664,297137347494716228791800496162),(665,13282196226605859799080),(670,623996742093032377854448730280),(671,136355549880488),(673,74962366929142758329483359),(681,15906463915),(696,277331515939561726010775109666),(697,13429788193594314162220),(702,1139539913509036205),(703,136904500256913),(705,76171477310778666926170224),(706,1135039063399416012),(707,1080994218401956012),(708,792729752087707787),(709,1135039063399170220),(744,139104396017880),(747,13724918087124272185396),(748,307042983687456028022492430370),(749,921139219441970303187357696050),(750,38689869402176441069002778),(757,1117027414004367540),(758,15906717873),(771,10551929453568162258970),(781,7627097173532180577970737516093488),(787,139103523545233),(788,136354072559711),(795,28992077918),(802,14351864145614343323654),(803,7896026205551489114135),(804,14499438098204019736582),(805,6752197464743073595422),(806,14315123789751604543522),(807,963869287847886934),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,55616786497414924738887814),(812,1058442130840871051),(813,1058466323049431179),(814,3514655),(815,3547451),(816,1914089222441615402),(817,3318039),(818,3514649),(819,3547417),(820,108202698242195238399959087),(822,3383583),(824,2547999),(825,3948013102772724670481),(826,13208413754460270772294),(827,3547423),(828,14499591230488700059682),(829,1139547611366039780),(830,14794739135668052885538),(831,3187043),(832,3187015),(833,96217939001483),(834,3186983),(837,3186987),(839,4722888963654916227154),(840,117570471175457090184601610),(841,38689574254271261716135983),(842,1914056233065988110),(843,4722789847075960176654),(844,28412671679800195573694478),(845,38689795660229544629288974),(846,1058448728716075162),(847,3186995),(849,684627416971264024),(850,8053899350),(851,15369715807),(852,4612194976866287083552),(853,188569935560726),(854,3547447),(855,3383611),(856,4722789854223926706202),(857,238052857839648),(858,14020088512500852293692),(859,8389247037),(860,711649014735487006),(865,38689094431744367366684686),(866,3547457),(867,14647165200672710262850),(868,2028448957264014187361744988487686),(869,3318099),(870,7302553858654636807934968194465862),(871,15052993570294320398402),(872,1035908187906162790),(876,1089951383434608754),(877,3383631),(880,10551893412126692425745),(881,1121513967442452505),(883,96217939001489),(884,1080944184179867760),(886,3088727),(888,255041945144283802426570653710),(890,968361341193633816),(894,3121499),(895,3416411),(896,3514715),(898,80273610948636),(899,1116972981198831736),(900,1053922586415644778),(903,4722789869067065245721),(904,1139544861982884040),(905,1135043461982617785),(909,11806753955877225226272),(910,3416427),(911,3481963),(912,94018647244934),(916,175930249535536),(918,73148719976830081752031327),(919,1080980472493310064),(920,284757342233196325944452268058),(921,1117027414004408500),(923,9298275992726473170974),(924,9003105606939358675099),(925,3449203),(926,563012083009699888),(929,4125806661722910743014263376384913609589063714),(931,76472675234545006568734752),(933,1441222257086300177),(934,2040035),(935,118208171483271),(936,12322906983029065572431),(937,122408203798455938494070850),(939,6899902026121131114550),(940,114852675792881974466011165),(941,11142189231282564972561),(942,111830250545370408986271794),(943,4722789854223926640666),(945,10671472667),(946,1859767),(947,1103514962096447634),(948,38689869442725882091987023),(949,316940156329556390618482655263),(954,10670530575),(955,2535600816102142132265419658395682),(972,2028404386284037923462673126735878),(989,32342566118351713927315535),(990,130306826453197),(1006,11585118278274758623261),(1007,76473745632148873740386504),(1022,100059182276625),(1023,563016481660272734),(1025,819735405792378934),(1027,837749804301860922),(1029,80273610948686),(1031,16980418748),(1033,981864992377716826),(1035,460551478010654451451684306999),(1037,1026919683100868776),(1039,1441222253462421533),(1041,238052857741344),(1043,7896026202252887867535),(1045,1053937981860438171),(1047,1135006073687965820),(1049,1053958323832209555),(1050,1058448728715903115),(1051,4612208495364166361113),(1053,119856431882256),(1054,13651153627726985224245),(1056,1441220608355901472),(1057,14315123789751940145186),(1058,86441406191729420733243409),(1060,122407096840658888262115334),(1061,1441222253462593568),(1075,9150548933144977547322),(1087,539769061058762446553242501160),(1147,131953073455153),(1148,196819561537571),(1149,15302631641),(1150,14905419600110645796898),(1151,108505815239912319534039088),(1152,2629919),(1153,16624574905800796888285198),(1154,576512433376854048),(1155,10551947470165694996502),(1156,3449209),(1157,3088705),(1158,14631485535),(1159,9335169527060830576793),(1160,202317723664401),(1161,8486322025257252348046),(1162,28723642462),(1163,23287824478),(1164,4722722284834474115089),(1165,4722789838828884639758),(1166,27717009502),(1167,4464634545523806421080),(1168,8053997654),(1170,9298244509318241558704),(1171,576527280542302296),(1172,3481959),(1173,9150422813659485626426),(1174,1855553423341944936),(1175,125358889926859),(1176,4722911480553876996144),(1177,1058448728514674830),(1178,11142297321521979711530),(1179,37783101309035419011506190),(1180,175929444130848),(1181,576512433041326102),(1182,131948912025659),(1183,11806898062267664261152),(1184,8670739917045080899614),(1185,10551947470165694996494),(1186,11142315338119512449038),(1187,1094477525801844870),(1188,7932924206644854997131),(1189,465561775529117575924051373723523167567906),(1190,549957784193497929607120731413282958934050),(1191,2170465435547780508135207559380998),(1192,2629947),(1193,125359091310746),(1194,1139543212648317130),(1195,316941062027643773381307973646),(1196,118208171548814),(1197,118208171557017),(1198,963850593868234838),(1199,11843327642267988451354),(1200,968361341327933576),(1201,76168193357941247314985006),(1202,3481935),(1203,138549069357086),(1204,3514703),(1205,3449143),(1206,14765711513),(1207,37783396492986987569192977),(1208,3416379),(1209,2580767),(1210,1134987379708313724),(1211,28186771550),(1212,139103523545288),(1213,3481903),(1214,122406174417886809864421391),(1215,76171477310779209970024473),(1216,10671570967),(1217,111829881547431942942285874),(1218,3383607),(1219,8855279415932480438384),(1220,2629943),(1221,28714165179367012799029270),(1222,16980418780),(1223,1139531116812337362),(1224,3449175),(1225,14497259731),(1226,563012083009781854),(1227,38689426680315922522431502),(1228,3547439),(1229,3247018815225741262918),(1230,1139536064883155144),(1231,3416445),(1232,87421510426771),(1233,102815008759955),(1234,842260551895662682),(1235,1058448728581857446),(1236,842269348257251467),(1237,1062978718233223343),(1238,2580791),(1239,623994626214584604382704558251),(1240,120407194779795),(1241,139104396017885),(1242,2842967),(1243,1134993976173994014),(1244,1139547611096924190),(1245,136350046101534),(1246,1896072624640409638),(1247,136353804197974),(1248,995395581529423926),(1249,8486484121853924925523),(1250,8929260079443331440723),(1251,16911933499),(1252,563001633689305117),(1253,126456320278589),(1254,133053390143549),(1255,316950433268988321034756644893),(1256,138554169442365),(1257,13208413754460270542886),(1258,995413725417734239),(1259,986403780672577695),(1260,121508115685522),(1261,121508115734677),(1262,8633787858466026315806),(1263,8929278060856559296542),(1264,842269899086766219),(1265,9150670557827942449320),(1266,1035930179480633371),(1267,3481969),(1268,138554573168812),(1269,777497073694674787718605955098),(1270,1441222252657115153),(1271,96768768655375),(1272,3383667),(1274,76171219020309195453202601),(1275,136351858475181),(1276,1053962723422060682),(1277,846779546565034131),(1278,563013731270230048),(1279,10670497807),(1280,131949046661206),(1281,7651246166),(1282,102816753819802),(1283,1396179110094872614),(1284,34760122461037210319953946),(1285,8633918497494601515146),(1286,119856901996639),(1287,2028404384168011861222355525255174),(1288,2028466290842674116885172300431366),(1289,9187325328253854843050),(1290,73148646149317537614151818),(1291,11437828105237896060950),(1292,3416435),(1293,8634062633022300250250),(1294,7651115062),(1295,38687840053155602192662542),(1296,13651153631026661179442),(1297,6862977020473640075402),(1298,891425031574052344718489354278),(1299,8929219545403860631647),(1300,4612113892830399954970),(1301,16175104212),(1302,14429388878),(1303,8053768270),(1304,13208332681418425950255),(1305,16242229475),(1306,3121467),(1307,3837386676579804241942),(1308,129207784136843),(1309,129207784259693),(1310,6369444191570174390306302847279154),(1311,129207784038539),(1312,4722911480553876996184),(1313,13872528070709923864664),(1314,1139543212648317098),(1315,1540348726613663766),(1316,7505387898412236316570225952514146),(1317,1058448728581857422),(1318,51680335159311),(1319,76473708765686172980248776),(1320,226507985649696),(1321,1139544862318485724),(1322,16710811702),(1323,2028466291749552967052931537059858),(1324,284757342233196325944452268046),(1325,116009148301459),(1326,86441553801710807428620317),(1327,7896044196306673180697),(1328,111834973213594453799485490),(1329,990912328639144083),(1330,139104060407989),(1331,130303873360014),(1332,103915594293390),(1333,96218677321870),(1334,73148646153823890047664332),(1335,8633913992245169840270),(1336,11585073225236054728730),(1337,1139544311086096586),(1338,1103514963975757970),(1339,15089945614031377539106),(1340,8633913992795529773222),(1341,986391134678106271),(1342,1134973634403524686),(1343,716154810164428846),(1345,5030607098806825208609279828164640),(1346,131951059410991),(1347,14020088508102268911676),(1348,1657393389933256752),(1349,3449191),(1350,125359158419656),(1351,1026942225639637192),(1352,1139544862251368668),(1353,986406526565638286),(1354,1080963428250878096),(1355,125358889951436),(1356,136904500256972),(1357,810742502202212376),(1358,13872528070710125060121),(1359,87421510361227),(1360,15705137290),(1361,119856968753176),(1362,1769677),(1363,136353804820632),(1364,15369683039),(1365,963850593868234847),(1366,1094477526070542490),(1367,1802441),(1368,139104060383445),(1370,117657408626704),(1371,117659421892654),(1372,131955757547615),(1373,1441220607819079727),(1374,851283146058317978),(1375,8486186851289478258712),(1376,70729023460506727251017897),(1377,139104597270716),(1378,1855551774073806877),(1379,120410617782426),(1380,851278746468180106),(1381,10551929440923711389721),(1382,563016481593081944),(1383,9335147007963584700620),(1384,4722848418613416312911),(1385,15089999657227509891106),(1386,139104597278893),(1387,1053963273782313164),(1388,1441222257891606557),(1389,175930249314333),(1390,986391685037965471),(1391,7505387856700126030729720984199195),(1392,8670992143371883397274),(1393,13356005721448725102666),(1394,125358889861273),(1395,104576031414278396255133725),(1396,134702725243050),(1397,86441664356061815668711446),(1398,86445059002893715792052256),(1399,27918336094),(1400,900821639964467334),(1401,1139539913509281994),(1402,28455207006),(1403,1058466323049701515),(1404,576519582283063310),(1405,4722776353871411855374),(1406,4722789838828884672534),(1407,3209981194294905790490),(1408,1396163716932059167),(1409,38689094571355955815170065),(1410,104576695564619044209549341),(1411,38689094625413994817773590),(1412,3514711),(1413,262474119589653374185372729350),(1414,4612231017210527318076),(1415,4722929496601989464156),(1416,139103523504328),(1417,1062978719844090060),(1418,1802329),(1419,139104597410005),(1420,139104530301141),(1421,544997683627417632),(1422,13208413748962376736809),(1423,2974039),(1424,1053937981860438159),(1425,4464621029226359152672),(1426,119859250946183),(1427,10671538191),(1428,10551947485558790660121),(1429,11437508310083813433366),(1430,136905372762332),(1431,120960976576539),(1433,29922832695026112912244742),(1434,1026942225639629000),(1435,1441222252254461969),(1436,1139531116543705242),(1437,9298240006267967611082),(1438,70375052902432),(1439,9298240006267967471818),(1440,1085496718383251629),(1441,139102918713405),(1442,792729753094414482),(1443,284758853980834210783664201807),(1445,990912328102273183),(1446,563001634427633696),(1447,576522881690107936),(1448,12765709898993713274909),(1449,1139543212648267957),(1450,9335169527061367455956),(1451,9335137998015148269772),(1452,108202661326189092844003375),(1453,111611101716619),(1454,238047958712342),(1455,87421240958991),(1456,13429788193594314154028),(1457,9335169527061367455961),(1458,1693419988130340905),(1459,132506990485680),(1460,103375480398456633684475911),(1461,517282369375258677201055587897399556145186),(1462,9335137999114123043026),(1463,12322848430735546228806),(1464,73148092724462484783751307),(1465,138554572144701),(1466,222108463186019),(1467,1085496717980950733),(1468,13318999609771288756258),(1469,120409073901718),(1470,626468388938756412872705859722),(1471,1103515515208163498),(1472,1089975025887764626),(1473,73146911988722182323912850),(1474,8929066404872709161106),(1475,8929215044004330766538),(1476,1090000317138518221),(1477,247605539200129040543652315146),(1478,86441553801713007995387935),(1479,1441220607819079721),(1480,1139544862318362829),(1481,1657393389933232205),(1482,132506453770455),(1483,12618090908207934595091),(1484,1441222257891827744),(1485,14955417426364607916704153666395979791),(1486,9335169527061300076717),(1487,1139547609687875765),(1488,8929070911221921120426),(1489,1094477525197996179),(1490,8117553796212002873523),(1492,1338782651207984607975840436797446),(1493,13355924648406880313355),(1494,9335169527061703000269),(1495,626472622208523650349258932396),(1496,12618090910408166268950),(1497,12618090910408166268998),(1498,4612231017210124402720),(1499,100615985512595),(1500,9003105586046356021395),(1501,102816485294234),(1502,1139544312226742453),(1503,819754099772031030),(1504,1049465718582927530),(1505,792729752825897095),(1506,1058449279075868826),(1507,8892389100503661142158),(1508,1085463729074946190),(1509,8486322025257252274310),(1510,139102986346675),(1511,120960977551507),(1512,614092012594657280801826586802),(1513,1058470171877130378),(1514,1094478076094660755),(1515,139102986313901),(1516,1049465169229701263),(1517,1040428282691272873),(1518,103366643761299),(1519,10551947455322220896270),(1520,9335079442422691332250),(1521,86869807702046),(1522,13651113095330338922551),(1523,1103514961828012178),(1524,1657454963591094320),(1525,9335151511563211866284),(1526,9335169526511208620205),(1527,96218677100583),(1528,38687840102695747849551898),(1529,1950085030084952078),(1530,138551150141612),(1531,4722614207239980056598),(1532,98416425255046),(1533,120410952949907),(1534,8929066404873044705419),(1535,788210208669253766),(1536,11806492700365230940177),(1538,1135039063399309484),(1539,118210050646163),(1540,1053941280395296874),(1541,8670811983992216232071),(1542,120407194714251),(1543,767576023550124882096065527823),(1545,111829918476942290041921591),(1546,129206173646957),(1547,1878064824006098994),(1548,4722789847626051567654),(1549,1396179110363324454),(1550,788223404419571847),(1551,9335137998564903846064),(1552,76171182131347188388020378),(1553,104576695600647841765384221),(1554,842269349196734606),(1555,129206173147179),(1556,8929210537655118545042),(1557,8929210537655118815371),(1558,963870386017198219),(1559,8043496572600890507354),(1560,119852807495697),(1561,9298249004114326233183),(1562,138552827412575),(1563,13651113095330943262770),(1564,129207784546474),(1565,86871082655759),(1566,1504258906229694478),(1567,4722722293080878473238),(1568,12617969311018801094687),(1569,102265185222683),(1570,1080966175754420251),(1571,1085496717980573866),(1572,138554572284028),(1573,1657393389933265000),(1574,827016490277817630130642173966),(1575,563001634427650090),(1576,1089970077414260850),(1577,54408008319308528850780190),(1578,837768498281513018),(1579,96217938968711),(1580,96217938993287),(1581,120407194804371),(1582,8412526042313250930856),(1583,71333560152741101678542877),(1584,846779545692659851),(1585,846779546095444138),(1586,133055739748507),(1587,810742502202261534),(1588,76473487157030168680571050),(1589,9335169527061367193780),(1590,846779546699489450),(1591,9298244509318241452204),(1592,851276548451590279),(1593,842260551761551502),(1594,815247750492995727),(1595,8670996655217579475082),(1596,102816753819818),(1597,101716571013289),(1598,842269349196808334),(1599,824254950485901447),(1600,819741997224288271),(1601,33067857343278268256500813882572209388418291269666),(1602,37783396502000237560561704),(1603,1504261105521385542),(1604,8043744255183340355613),(1605,100953939833754847493406734),(1606,69519950030899164897984651),(1607,711652309847171095),(1608,788217355763310608),(1609,986391685037899935),(1610,39050697307854865712761597436984287282),(1612,1135040155125456974),(1613,9298248963432396005392),(1614,103366643671179),(1615,138553096601812),(1616,1139547611231781052),(1617,8486321992267675230262),(1618,8670987648018593210506),(1619,1058470170803527855),(1620,614092012926716688527107997874),(1621,128657558593683),(1622,138553297944777),(1623,16913219785),(1624,1080994218401956011),(1625,8633787863964255625246),(1626,1139542662825058485),(1627,761945),(1628,130872086713497819736834095),(1629,792729753027223687),(1630,463043982848657011876903919646),(1631,125358889443473),(1632,15302557841),(1633,96768768532615),(1634,1085496717980590253),(1635,1085497268139139241),(1636,13577348635934797389872),(1637,9298280541963685331113),(1638,1139540463399272636),(1639,96768768688143),(1640,1139547610761617589),(1641,1139544862318485692),(1642,8043492043707663343646),(1643,12765628834750780792858),(1644,38689869460746878073782314),(1645,1010267275345448851108805279782),(1646,487304290122605574901487157182466651111458),(1647,1508732266602610702),(1648,83568655515672),(1649,9150548930945954291766),(1650,74959009283906837427200087),(1651,623996742093032377855321178280),(1652,16107872400),(1653,9298212923638247186507),(1654,96768768655499),(1655,65288783417697960520188038),(1656,132501754732559),(1657,128104850071694),(1658,15235178663),(1659,4868241350068433632791428345151600),(1660,842269899086880907),(1661,6936818041062713122950),(1662,86441664446142054620454934),(1663,626472622208528145703354466485),(1664,716156463526002742),(1665,87421443252359),(1666,1085496714558021774),(1668,9297996751407567044640),(1669,13208386729564038815782),(1670,86441406191725022686732313),(1671,995412625906122888),(1672,96768767614991),(1673,508958438966288416),(1674,14631395466),(1675,16175112368),(1676,1135033558256771143),(1677,614091105974070521880817033383),(1678,9298276032309361516649),(1679,100615985512601),(1680,6752296548333794738314),(1681,96217938968721),(1682,114852565094406981922807837),(1683,9298240006267967209642),(1684,9150675058121249792105),(1685,9150639029324163661929),(1686,564555066033151200969620537478),(1687,1116991675178483832),(1688,9298249001915302977622),(1689,13355924648408021327914),(1690,126458133012614),(1691,1058449279075877039),(1692,1058442681200779430),(1693,4612208486017445126173),(1694,711653962940539014),(1695,100953940049925980071518222),(1696,13651113095330339184727),(1697,139104060399804),(1698,1135043461781430389),(1699,76171477310752275358351477),(1700,124806650757288),(1701,8412557571359201657000),(1702,1026919682631073959),(1703,9298249016208954138736),(1704,1089990964980629597),(1705,9150404784419448447030),(1706,1135007722015465502),(1707,13872528070710125273191),(1708,500184299868763656465291255862),(1709,14020088508102268911645),(1710,1085463728873414795),(1711,1026919682631098536),(1712,68916815309192502525018267),(1713,1094478076094898346),(1714,16242204855),(1715,85222285762590),(1716,103367622207080622914215958),(1717,13577871088677286715496),(1718,8670987630975357599883),(1719,626472622208523650349258932401),(1720,1080983764852793371),(1721,120410617364555),(1722,8080516174183870578843),(1723,1035914781552861214),(1724,1396179110363324438),(1725,8375664084311025746090),(1726,1139513522210095258),(1727,255044061059638563850640809998),(1728,98967590600782),(1729,1035927975088218151),(1730,119850727104539),(1731,86446239306232926069579790),(1732,8486484121854260568154),(1733,963853886832238615),(1734,70729023428980979902242951),(1735,86867525984283),(1736,684613669787197518),(1737,837719562362544155),(1738,7896044219949998620695),(1739,963870386016215063),(1740,69518842685763405895426071),(1741,810742502202146832),(1742,1035926881885814886),(1743,9150620988537844391975),(1744,1094476967924981783),(1745,233104854622302),(1746,1396163716931960863),(1747,119852002402331),(1748,10551929453568095133722),(1749,11806492730052850343968),(1750,11437247068317056942099),(1751,777516413555760094553181634604),(1752,9663946777),(1753,1693423836756484184),(1754,11275460745),(1755,1441218404366417937),(1756,747786514375139103323181146126),(1757,11807051242930184871984),(1758,16644964481),(1759,1035914785915191329),(1760,1121498023584800846),(1761,1085463728873529489),(1762,1711436585126035516),(1763,132505514180694),(1764,238047958810662),(1765,8744598960837414461610),(1766,511805950012342414503751356693258778845218),(1767,1058470171944280203),(1768,9335137998015349260457),(1769,10847144907794660253719),(1770,8043744286519219970071),(1771,136128068440738034159215693611858126782470),(1772,1058442681200525451),(1773,1914089222441812010),(1774,824255500577259655),(1775,604188190085763268651303256211),(1776,15827716260403152658446),(1777,4612194984015730294826),(1778,8892294512816187367510),(1779,119857371897991),(1780,226507784413232),(1781,132506453778651),(1782,1139545412208566500),(1783,76472970648196653763477643),(1784,117657408552993),(1785,125359091187865),(1786,131957302050988),(1787,66526762106912),(1788,8855504630003004965036),(1789,76473450448211049077776560),(1790,10671538203),(1791,13208332681419566997542),(1792,10884029392041627942946),(1793,1080947483117223969),(1794,125359090770065),(1795,98967590600732),(1796,1080962878159519856),(1797,111829881506892948957519927),(1798,108203104088588605979025455),(1799,931005871798895159291025457210),(1800,8855491099955487432747),(1801,708177872841491411418101317646),(1802,837756396002205711),(1803,1080943080641011759),(1804,9150269673679834308631),(1805,8855473044873370263623),(1806,119857371111451),(1807,1135039063197065294),(1808,940910601039015798629649203260),(1809,9298140900131283918875),(1810,76171477310785256680046680),(1811,9298212957725321977899),(1812,76171219020334484220641449),(1813,981886977240719387),(1814,7505115550093248009750285254524978),(1815,38690238436166247341867100),(1816,120407194738827),(1817,100615985438855),(1818,120408805466259),(1819,1116971880478531599),(1820,824252750724522122),(1821,7626810007715158032282968411603056),(1822,68915671633582329186009230),(1823,911198831170329092483483123760),(1824,1067478468093370536),(1825,626472622208523642102921724048),(1826,5801338663746843266005759119048736),(1827,9150666042131673710736),(1828,1134975281925677083),(1829,981886981737521210),(1830,5111781311528574055189794104524888),(1831,86447125308449251264446511),(1832,125354594410589),(1833,1080950782188978209),(1834,125359023661201),(1835,6937153602757642903437406078885910),(1836,1035947767908229147),(1837,842273747645841542),(1838,8486466127797655748697),(1839,247610677356250354299502420008),(1840,940900323176809818114901901370),(1841,11585118260681968443421),(1843,1085468127255666827),(1844,9298240006262598221958),(1845,4868347801425356497520979045900320),(1846,12483747926),(1847,626468388938715869480406302854),(1848,842258351797813276),(1849,6899798441129537486876),(1850,842257802512646278),(1851,9150427321111833264248),(1852,846824135369212455401122619414),(1853,203417369329699),(1854,1085468127255675049),(1855,76473450479738993235148974),(1856,109412029908202684592807978),(1857,1139544861915775181),(1859,14630510620),(1860,842270998598467723),(1861,76171477310732478779228176),(1862,4464621029226828791825),(1864,806231754809622662),(1865,8929291605748087439565),(1866,136353804124255),(1867,842273747041992855),(1868,119859250454586),(1869,138553095848031),(1870,990912328974688403),(1871,9335142497765948072151),(1872,1139543761934319831),(1873,4612231017210392608797),(1874,8966176086142133330059),(1875,14362075164),(1876,133055269191775),(1877,14362075190),(1878,117657945497624),(1879,16711893087),(1880,13577857559735456055400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d867538a5f1d51 0xa0c4f38be90e59 0x36c438d8e8b0d82 0x12dc31a8cc10b06) (w 0x34222c1c4c308ce 0x235c6a287cd0326 0x12dc2a187610b06 0x205a255c4670956)) (q (w 0xa8c74a8ea909b2 0x150e14f8eab186a 0x119c25585f30dc5 0x33040cb883a88cf) (w 0x2434235847b176a 0x3a6c19d84e10d4e 0x2a8c23184d50c52 0x24342f98e9908ce))) (q (q (w 0x80c60e8ab68957 0x17dc514880b1b06 0x254c092814b029e 0x136455484a5053e) (w 0x37c0c9898b0382 0x219461a8ea71d56 0x12ac2fc82a309b2 0x17e4756829f08ce)) (q (w 0x21d426e8bb489ab 0x137651488770f82 0x1f6443c8a0911e5 0x36c410184dd10c6) (w 0x24bc66083e30aba 0x494235847b152e 0x12ac18d895309c2 0xa7c26a854308ce)))) (q (q (q (w 0x1384235897e89bb 0x119c26a84dd11a6 0xc6c64a84e089bb 0xa943d985c70f52) (w 0x1e7c3d8829f0f3a 0x135426e8ead0f6a 0x125226ec4670956 0xc6c2f984959712)) (q (w 0x160e2f98aa88a87 0x12ac26e84d50a86 0x53454f446788ce 0x42c4a38dde8957) (w 0x13c401685f9185a 0xa7c262817d02fe 0x135618d84a502a2 0xa0c2fb8e8d1505))) (q (q (w 0x330455c8ab5032e 0x3ab474a841d1456 0x13542fc84af1552 0x119c252846302a2) (w 0x28e451f817e89ab 0x158441b8e8689bb 0xc6c1f084ef1626 0x12b448643e1921a)) (q (w 0x18a461983e109c2 0xf8626a8e9b1546 0x2e0419882270345 0x25a256c31b053e) (w 0x2aa41988cc10446 0x12b40078103017a 0x13140be817f005a 0xc6c25281510986))))) (q (q (q (q (w 0x1384232817c8a87 0x11962528151095e 0x150c2328aa912a5 0x129426a83e102a2) (w 0x11962f783e188ce 0x3abc0a8854312a5 0x119c1f0858308ca 0x111c4ea43e1894a)) (q (w 0x2cea232ca2b172a 0x13bc4b68aa5079a 0xc6c0c0817d00b2 0x119425280fb0906) (w 0x11961f0890d0d4e 0x6c2233c96d07c1 0x275423489db0062 0x6040be8059094e))) (q (q (w 0x120c25280fb18b6 0x13f42808556894f 0xf84253846689ab 0xfd45468df288cf) (w 0x3a940bf44a787f6 0x150e18d84a5029e 0x385c6c180690d35 0x340c07b8a7f0302)) (q (w 0x224c28f85431016 0x18d42f785f71d2a 0x129462d8493053e 0x160e55484a71572) (w 0xc6c252814f0cb5 0x48416a89da8c53 0x3dc31ac17d0236 0x109c1d986291016)))) (q (q (q (w 0x2b9427084c3151a 0xc6c62d85831712 0x136455484a507c2 0xa7c23284670546) (w 0x48416a80ca8b07 0x150c55546298236 0x268c0be80f7095a 0x119c2c18151098a)) (q (w 0xf8625283e108ca 0xf821b7c36f1615 0x137450644659d42 0x25e427783a9144e) (w 0xf84252846308ca 0x118e353890d0636 0x131c4c68ded14a5 0x170a233c3e10636))) (q (q (w 0x29cc2a88ac30576 0x124458c85df083a 0x254c0a8814b0bde 0xa7c2fc8aaf09c2) (w 0x118c263898d094a 0x119215dc3e10636 0xaec1f084c7131a 0x26b4538446588c6)) (q (w 0x37c19988651af2 0x110c1518ac309b2 0x254c1c1812502a2 0x3aa45c48aaf09c2) (w 0xa7c2328eab1d5a 0x118c263898d094a 0xa7e15d83e10636 0x24bc74185b915e5)))))) (q (q (q (q (q (w 0x13846748403131e 0x119c15d8e05155e 0xc6c23184c7131a 0x125448742bb87c2) (w 0x263415d829f12da 0xc6c1f08463098e 0xaee6d88510853f 0xc6e3cf81930f81)) (q (w 0x23ba1f0c29f1239 0x22fa231c63f0c72 0x1196474889d19ae 0xf2a233ce49117d) (w 0xa7c59e43cb87ba 0x18e431d88ec892b 0x63c0c4876e894b 0x1f9c56887f2895b))) (q (q (w 0x4f424f44c58fd6 0x1d43c844d9853e 0x150e14f8b4c8a23 0x245a2c1c12519ad) (w 0x64c3e445b9853e 0x6243e4465b8f4a 0x1e4a353c7eb0d37 0x72c34b46e3831a)) (q (w 0x71c1744697853e 0x2a1c37e8cd68e37 0x1cb665987f48dfb 0x1b8a3b0c46311e9) (w 0xef457146e38312 0x20de14f8c4e902f 0x226a41dc51f1221 0x190445e483f8c82)))) (q (q (q (w 0x245e1378d16921b 0x2d9a48ec28f04d5 0x6543c049238aea 0x25b613b8360925f) (w 0xc624bfc6750fe1 0x11fc4bc498b9b1e 0x241614f8904931f 0x26b631e864111e9)) (q (w 0x65435184ab0ed9 0x2a7c6d849d58326 0x27543c987051ce2 0x64c3db49d582ca) (w 0x22c15d49f38f2a 0x301c4ea81070302 0x27ce37189f293ab 0x1f6235bc6b71139))) (q (q (w 0x12943b04a098312 0x283631e88be8ec3 0x1de2513c0850d2d 0x206a514c7870396) (w 0x38a252fc2b3042e 0x297c1954a738366 0x77c5e14a5f865a 0xa441498c5494ff)) (q (w 0x2a064a38a0a8523 0x3122541c28d03ad 0x8840d14aa38c7a 0x9bc1998c629553) (w 0x36643f84aab86c6 0x72c42e4ab38396 0x289c3fa4ab591b6 0x25da513c8db10ba))))) (q (q (q (q (w 0xa0c3614977853e 0x37da361c29f00ea 0x6543b84ab7853e 0x2aac1b34ab98f6e) (w 0x101e14f84069557 0x2ae2579ccd50fe5 0x2c2e2008ab9895a 0x1f72598cc991135)) (q (w 0x5ba3eecd25146a 0xa7c0b9416f853e 0x116e14f845a82e7 0x5d20b8c29f02e1) (w 0xa7c2504175853e 0x127e14f849e8943 0x117a24ec29f0939 0xa7c230445f853e))) (q (q (w 0x117614f845c88c3 0xfba251c29f0945 0xa7c1f843ef853e 0xfb614f83ec87e3) (w 0x255a1f9c29f07e5 0xa7c48d4957853e 0x272614f89c89237 0x2baa51ac29f1599)) (q (w 0xa7c49d4acd853e 0x1c3e14f870e9277 0x249a4e7c29f139d 0xa7c3ff4927853e) (w 0x18de14f86368fff 0x2452575c29f15dd 0xa7c57a4915853e 0xe5614f839495df)))) (q (q (q (w 0x2bf218ec29f0639 0xa7c5b74af5853e 0x1b614f806c95fb 0xc0259ec29f1899) (w 0xa7c4ca4301853e 0xd6614f8358932b 0x247a347c29f0d1d 0xa7c1a6491f853e)) (q (w 0x2d2614f8c8a869b 0x2c3a34cc29f0d31 0xa7c6c34b0f853e 0x2c3614f8b0c969b) (w 0x368a358c29f0d61 0xa7c6f14b6f853e 0x1a4e14f8692974f 0x1aa239ec29f0e79))) (q (q (w 0xa7c66c46a9853e 0x2fa614f8c189787 0x35fa4cbc29f132d 0xa7c5264c03853e) (w 0x1d7e14f875e949b 0x2c6a581c29f1605 0xa7c6894b1b853e 0x177614f85dc9823)) (q (w 0x290260cc29f1c99 0xa7c7124a41853e 0x30ce14f8e2e983b 0x391261ac29f1cad) (w 0xa7c2244c49853e 0x291e14f8a468893 0x39e222bc29f08ad 0xa7c4984c4d853e))))))) (q (q (q (q (q (q (w 0x2c1e14f8b069263 0x1d1a627c29f19f9 0xb4136429f853e 0x1d1e15a82f1034a) (w 0x2c12645cde11229 0x23ca64ac63d0b72 0xef42a64c978c7a 0x2b5c13388bb0406)) (q (w 0x118413a840500da 0x1b1438e899106be 0x226437286dd0dbe 0x38f4036435f91ca) (w 0xd7c61e806900ee 0x7c418387b101be 0x18541698c5106aa 0x17b42cc85810666))) (q (q (w 0x18c442f838b0ac2 0x18142fa89210c5a 0x6545298899119e 0xd7e2f888dd0faa) (w 0xd7a2a6c26900d9 0xfd41fd89790bc6 0x28ac24384010f1a 0x117a1afcc97119e)) (q (w 0x191c3f045ed9612 0x18f445746479b2e 0x326631e8862992f 0x2382355c6ab08b9) (w 0x13f45154cb38c7a 0x235e31e88d699ab 0x18f444e80770f21 0x33f631e889c99b3)))) (q (q (q (w 0xd7a683ca4d1879 0x18f44744d098bde 0x35161c584609a27 0x78a355c0df0d55) (w 0x9a26bfc269005e 0x229a5ecc26717b2 0x364a6c3c3bd1a7e 0x5ca483c16f120e)) (q (w 0x8f42984d9380ea 0x5c211ec5970b2a 0x30060948c011202 0x1f526ccc08507e1) (w 0x5c26d1c8f30692 0x2bc3644db18252 0x2940b74ddf885e 0xd82052c0cf0222))) (q (q (w 0x82432881ab066a 0x95c0e181c9040a 0x3786362899904b2 0x378e07b80f10db1) (w 0x18da6f6c12502e9 0x37de0ba8df38cee 0xedc712c2030ab9 0x2f260488bc89c53)) (q (w 0x276e27089db0235 0x157241ac14d1069 0xff43c64e2f87c6 0x233c4bc87d5032a) (w 0x1e340ca87d49c7b 0x1d5460a87589c8b 0x1bf443a88e507c2 0x49402f814d1176))))) (q (q (q (q (w 0x12dc54f8e3116b6 0x39143ea83490c7a 0xd8237ece3d11e6 0x9dc5adc6370d8a) (w 0x1bf46f18d23108e 0x39143ea83490c7a 0x1bf644c8e3d11e6 0x1bf43fb81890fa9)) (q (w 0x30561f086ba8dfb 0x23aa6f1c26f16b5 0x1bf672286fd0802 0x1d7a71ec99f15d5) (w 0x3c2c44e498676 0x1bf44678e048b13 0x80c3af46fd9c8a 0x1ec40c987d49c8b))) (q (q (w 0x19dc0b946fd8dfa 0x395e105831c9c9b 0x399623485fd073d 0x2412738c0bb0db1) (w 0x190414f4e798666 0x54c05f89f8853f 0x2a763768a9c9d0b 0x42743c2231795)) (q (w 0x3a2e1108a6b18fa 0x15e62ac85791841 0x3332746c40d080d 0x128a747c5751246) (w 0xb4c3184e95881a 0x3a6e4dc87f89d33 0x482750c4e511cd 0x21743c580410606)))) (q (q (q (w 0x297437080cd0f5e 0x1cba020c16f1652 0x1b84020878b07ee 0x26b41fa8a988083) (w 0x3262181caa311ae 0xf741e64b298bea 0x3a9e31e88789d4b 0x1c0c32f8a711651)) (q (w 0x271c3ec84670602 0x3424506840d0c7a 0x1c0e75389ad1546 0x334075817d12cd) (w 0x264424f8461024a 0x326436e86df0dfe 0x17d41c58c3d081a 0x17c45468cb3141a))) (q (q (w 0x26b468488d7096e 0x2a8c1fd8cfd192e 0x1a418184e112cf 0x9a411187029653) (w 0x166c4b38cd900da 0x17c45468a331626 0x26b468485a1096e 0xfec1fa8401192e)) (q (w 0x138459488d71546 0x3469647038606 0x2ca668289678022 0xc0c64cca8d09c1) (w 0x235e55188d707f6 0x1bfc24e84b709c1 0x10341de8c870dba 0x2a8c68488d7141a)))))) (q (q (q (q (q (w 0x33f464b8303135a 0x32ca181c7031a26 0x26b4181838b0be2 0x26b42f98cfd192e) (w 0x1b7632088768607 0x1cba381c64111e1 0x190c475472f8c86 0x22a420688b891af)) (q (w 0x35fc13349ad8c86 0x2a8e3a68558941b 0x21ca64bc5ef11ad 0x131c2704cb3854a) (w 0xc16182861499b3 0x239a245c48b1b79 0x19046974cfd8c82 0x344e136806c9a0b))) (q (q (w 0x2e1a696c98d1531 0x17dc3814d7f8bde 0x29965328d049d4f 0x22e2754c6430fa5) (w 0x190c3fa4eab8c86 0x3abe32187ae9d5b 0x325a759c6431151 0x19bc37f849f135a)) (q (w 0x3ade3808cd69d6b 0x30aa75cc7230ae5 0x18b2615c22d00c6 0x2a6467e4ebb8c26) (w 0x20fe54c883e99fb 0x237a1afc35f0e05 0x28aa381c6411532 0x1aaa75ec3031562)))) (q (q (q (w 0x190443087b3054a 0x3af668b8ebc8d57 0x34b426f8a650605 0xc0c75e8289051a) (w 0x2a62532c3f509be 0x34b61fa8a650a02 0x34141a886ab0db9 0x266c1c2851b03b2)) (q (w 0x1aae2ff8303081a 0x18c435586410d49 0x11ac18185a109d6 0x1604753850509be) (w 0xef42218ae50b32 0x28ac21c8ad7121a 0x33f441f8d2d09be 0x299428083030aea))) (q (q (w 0x61472646ab87ea 0x24437289bb0c8e 0x1a401781a107de 0xae418f826904ce) (w 0x18c45e685fb06aa 0x166c2c084010b86 0xef42218ae5152e 0x28ac21c8ad7121a)) (q (w 0x33f441f8d2d09be 0x1aac27683f50a02 0x1b761818a650aea 0x1b741af8b47137d) (w 0x2b5c48686ab0e06 0x34b45158a970872 0x15842ba883f19fa 0x11ac1818a650a02))))) (q (q (q (q (w 0xfba355c3f509be 0x1e3c71b827519be 0x1c0c28d81c10c82 0x10042b08599168e) (w 0x266c1c286ab00da 0x20fc1de89bf081a 0xfd41818b5719fa 0x2b5c4868b6308d6)) (q (w 0x11ec2438b5709d6 0xfd426f83030702 0x2634181435f86be 0x28ac21c835e8c83) (w 0x32a21afc4df0c82 0x191a355c5c30eca 0x264422f80cd02fa 0xe2c3a883210dbe))) (q (q (w 0x17dc2fd870306aa 0xc0c5e6883f08d6 0x18c42c0890d0d56 0x2c644df8cfd15ae) (w 0x2b945ab84430872 0x16846848a2b152e 0x137c1fa864106be 0x6ec682435f8606)) (q (w 0x2eb2320c1bd036e 0x17bc6de46dd899e 0x17c46de46df86be 0x190c46d46e586be) (w 0x7405682108e07 0x134c2a78adf046e 0xe2c5a385130096 0x221446d8b3d09ca)))) (q (q (q (w 0x1bcc38f892912ca 0x1bbc37f84a31432 0x190c1de840d08ba 0x235c125846b0dca) (w 0x36f42408eb30dbe 0x2d7c39844d386be 0x17c4381473194b2 0x3647568731107f)) (q (w 0x1b7c46b84d3019a 0x3abc2408eb308d6 0xef41af8dbd091e 0x1b7e0c68d0c89a7) (w 0x1e2c03b8a59192d 0x1b9438186431982 0x11ac1de84d300da 0x1cbc1bf84811d66))) (q (q (w 0xd7c2458dbd090e 0x133c1ef8eba89a7 0x36f4243848b0e5e 0x12046bf835f0606) (w 0x36f4243872f099e 0xd7c2698eab0916 0x190c44b44d38606 0x238c2bd8eba8dcb)) (q (w 0x121c39784cf0c86 0x134c181848b1b7a 0x2c421afc35f0dca 0x24cc036448b87fa) (w 0x1c0e1af84e089a7 0x1bfc1f88775093d 0x1bce37986ef12ca 0x33406f86350f5d)))))))) (q (q (q (q (q (q (q (w 0x235c4d686f308c2 0x12dc6de83b30bde 0x1c0c2638eab12f2 0xc0c1af88cb1d66) (w 0x32c08d46358c86 0x18d41c5883e8197 0x190c7598dbd10ba 0x10231acdbd0bea)) (q (w 0x3ab46b881891d6a 0x36f41af8eb30c6a 0x3aac32184cd096e 0xc0c3818ea9098e) (w 0x1742020cdbd0be6 0xd7c18186358c82 0x1742379c0410c83 0x1041af83031146))) (q (q (w 0x1bce20686f30be6 0x1043798d090c81 0x1bce1af85d08c83 0x22ca381c0410606) (w 0xc0c381898d098e 0xa344b346418c82 0x1cbe122859e8e07 0x1742398c04b0c89)) (q (w 0xc0c1af80410a02 0x178e2f18b168eeb 0x178c31685031455 0x104281867a8bc7) (w 0x1eec604483f8606 0x7dc32780131b3a 0x18bc2cf80dd0e5e 0x20fc30a85f30936)))) (q (q (q (w 0x178c25b84c7099e 0x19041af83031466 0x1dd40208d090b42 0x13fc388449b8be2) (w 0x1dd424d86110a72 0x10431a83030082 0x8aa020c30306be 0x1034453422b9856)) (q (w 0x1b9444886f286bf 0x2942020c0410606 0x5346f7430387c2 0x1ce03981708937) (w 0x36e443789971099 0x127e206849e89ff 0x118229cc0411235 0x1041f045e3881a))) (q (q (w 0x18d602084948c23 0x331c30a46418666 0xf6c58946e58a76 0x2db431646f38aae) (w 0x1c46206888d098e 0x16c42e28405145e 0x1cec30282a50b5a 0x1042fa884f12ee)) (q (w 0x226420287108e5f 0x1c462e28605145e 0x4940a88da90fcd 0x1cec3e284c71492) (w 0x1974575871d12ee 0x17d44278041122a 0x28bc44c872f10ca 0x64c3d047758c0a))))) (q (q (q (q (w 0x14ec30a8dc106c6 0xccc1a98d810f8a 0x360229dc631173e 0x35f431583530dca) (w 0x12dc74681250656 0xa643ba888d0a76 0x1cec2e287110b62 0x1041f086bb12ee)) (q (w 0x28bc44c872f10ca 0x1dd4446453b8c0a 0x28bc29d868f081a 0x139444c80410c0a) (w 0x17c444985ef1132 0x294c2638ea48a77 0x29142ba855700c6 0x224433d853b112a))) (q (q (w 0xa64580453b8e9a 0x19ee1118aaa8c2b 0x3a92372c277112d 0xa0c2ca471180c2) (w 0x1dd61418ab68e5f 0x2baa3ddc0410639 0x235e37f883f8082 0x2272486ca19107d)) (q (w 0x10448a499b8c76 0x26ee020893a935b 0x63456549bf854a 0x29265848460945f) (w 0x1a3a528ce3d0c41 0x29962728a598082 0x1f1256fcb091359 0x9dc1814b118312)))) (q (q (q (w 0x286453084c4962f 0x1fa43fb8aeb081a 0xd7c7274a618082 0x101c37f865d19ae) (w 0xd7e0208aeb122a 0x2baa59ecd8707dd 0xf0c6eb4b47982e 0x1bfc25e84b90946)) (q (w 0x2bac568838d070e 0x1a3a1c3c3bd0ed6 0x153a1e1c4fb09ea 0xe1a5afc19b033e) (w 0x10343b583c306d2 0xef4575871d16be 0xf0e0428174870f 0x128c0ba83e908c1))) (q (q (w 0x1dae020890482eb 0xfbc5afc96515dd 0x305e020882296db 0x2f6c28a8b410c9d) (w 0x2d061118de504ce 0x268c68184ab12b9 0x1e8c0ff81890fd2 0x198457744ab8326)) (q (w 0x37c425587c68cc3 0x5bc32e89ac8957 0x325e1378ab69857 0x32e1bc83af0195) (w 0x2bba1cec0310739 0x18ec5284ca98e3e 0x29341744a518ac6 0x337e1998494998f)))))) (q (q (q (q (q (w 0x33f612482471a6d 0x12ac0c080cd17ed 0x1fa4042888a97ef 0x1a4020827717ee) (w 0x2fde41c88510396 0x16002800101dd 0x21440208277132d 0x265a077cbf71072)) (q (w 0x2c6c3524bf78082 0x3be07788390956 0xafa682c4ab0605 0x189c7024d0d818a) (w 0x34b63218b168c4f 0xab26bfc0a90559 0x348c3234d87858a 0x16a42514da9819a))) (q (q (w 0x36a26dcc3bd1a66 0x25dc4b582e90c4e 0x1aec1b382830efe 0x3bc02088a30956) (w 0x36a602083e110a2 0x1f1a6decc150cf5 0xf8435d8dc195b6 0x12ac0208da9115e)) (q (w 0x12ac19983629b53 0x2faa6ebc0410d76 0x37026f8c1b90bca 0x370645786bb0956) (w 0x10435d84ab0e95 0x38de45186268e97 0x704077808f04d5 0x285c1a640ef9b52)))) (q (q (q (w 0x214407787e90c8e 0x38dc3d1826f0546 0x1d2c3bf83030f8e 0x19743568dd71b82) (w 0x10425589150c6e 0x1d2e2e2845281df 0x3be02083e101dd 0x2ada3d1c3330ed5)) (q (w 0x2ba43174a178956 0x88c5224ae986a2 0x18c42f48a2a9b53 0x1aec1b183331366) (w 0x12ac45488a307c2 0x146c1d4839c9b83 0xe7629b81d904d6 0x85c1ce8dc10c9d))) (q (q (w 0x12ac1f086bb1556 0x9bc15180ef1152 0x307a29bc041142e 0xccc101854b0ac2) (w 0x1aec38f83631556 0x229427283e115de 0x10450b826f0a6e 0x229c45588a30956)) (q (w 0xa8c07788a91b52 0x33441f5859e8a6f 0x80c10b854b0ac2 0x1aec15184ab1556) (w 0x104577871f07c2 0xd9a1f5c0ef1152 0xf8435d83eb04de 0x229c25588a509ca))))) (q (q (q (q (w 0x14dc45685f10082 0x22a415188ab1b52 0x141435243eb81de 0x30c2548a628a6f) (w 0xb344ae83cd0d3a 0x269c631802f147e 0x30e42af859b1496 0x1f1a50bc2230ab2)) (q (w 0x1af44cf86210692 0x18e4255826f06ce 0xa8c11185590ac2 0x2f6c50b864e9497) (w 0xa8c66282231496 0x31ba50bc0ef1152 0x325a525c59f1b96 0x242c5554c1f8956))) (q (q (w 0x307c525851d0c16 0x3bc45482a30956 0x22bc50b88af0c72 0x14741f0892c9217) (w 0x85c60f892d98de 0x18e46988a171216 0x3bc45482a30a6e 0x24b229bc3eb115e)) (q (w 0x22a41518223042e 0x242e457863901de 0x2f640d98dbd18dd 0xa8c255890b141a) (w 0x22bc31c80ef1152 0x242e29b83eb183e 0x222a496c26f1a09 0x1a42af83b716da)))) (q (q (q (w 0x22a450682691996 0xf044454a1781de 0x15ac15381ab0ca2 0x152c2d68025038e) (w 0x1cec28682c30a1e 0x147432789290e3e 0x13945e18aef12ee 0x85c4538c6f1996)) (q (w 0x24b450b82030446 0x21f440688a10082 0x22a415188ab10a2 0x22941f588af01de) (w 0x9648588ad0a6e 0x195436783891115 0x152c0e3856b0ad2 0x24a438f850d0a1e))) (q (q (w 0x31bc2728aef0a3a 0x80c1118217114e 0x203445082a3142e 0x3bc454885110fa) (w 0x1042e685cf114a 0xe2645785c7115a 0xe242b4c26f0605 0xfac29b80250082)) (q (w 0x22b2012c8ab0956 0x35d46444389983e 0xb343e3869d13fa 0x34c41c48c630666) (w 0x17c445684ab115e 0x3bc4548a331682 0xa8c01284eb0446 0xe242ba8ae88713))))))) (q (q (q (q (q (q (w 0x13ac5198b410446 0x3bc45482a3004a 0x100422b877e804b 0x20e407788a90956) (w 0x1aaa012c041004a 0x6d41598a5f084a 0xef433043899772 0xfac561889e87d7)) (q (w 0x379463182031116 0x15842ba88a70712 0x10445186310c5e 0x10962ef8dc68713) (w 0x22a415180250712 0xa8e01285ef01de 0xa8e15184ab0c81 0xe266db83f90efd))) (q (q (w 0x9407784251151 0x228c2558388884b 0x18c42668839182a 0x10466f85a11242) (w 0x12ac07788a9004a 0xca2012c2a3084a 0x2b6a077c32b1056 0x22bc02084ab182a)) (q (w 0x5c2012c7c7004a 0x10431b42a39be6 0x10964d78a4a8713 0x25229bc1b506b5) (w 0x9a42c48b450292 0x1f1e4db87f88cc3 0x20ae20683bd0945 0x20e6429884f10b6)))) (q (q (q (w 0x20ac3fb485190be 0x20ae3f387eb0fe6 0x24fa43ece3d0c49 0xf7c5aa48a58082) (w 0x27e42588419079e 0x290c42c43cf898e 0x1d421efc8610c7e 0xcc5fc475196be)) (q (w 0x244a453c9330d3a 0x242e1108bfd0bee 0x24b62fb84eb0a35 0x146c2ce8cf30a7d) (w 0x16e4428493f8be2 0x17f428c802517a6 0x9b453581e30bee 0x213419c81331c8a))) (q (q (w 0x26be4298041001e 0x44442881610939 0x1bdc37786670dfe 0x2184671840d1ad2) (w 0x1e742fb85f110be 0x216c42783bd004a 0x171454e416190a6 0x21846718bd108be)) (q (w 0x199e012879d0082 0x13942308b1f1a65 0x199c2f7885f081a 0x80c0b088590716) (w 0x229c198802510b6 0x3345fc8103017e 0x1d5c4d181830772 0x3c4278853135e))))) (q (q (q (q (w 0x5840a5817e82c3 0x1d7c1018bca82c3 0x200c60688530266 0x213419c804102c2) (w 0xee451c88508ccf 0x53c48a89050e02 0x9b41378519024a 0x940bf805f0b12)) (q (w 0xce433385f70bfa 0x21340b088030082 0x1d5c48589a88ccf 0x5860b088030cce) (w 0x1efc426833917e1 0x317c75b4667824a 0x214c1f58561122a 0x24cc0a8832310b6))) (q (q (w 0x213c02081930cce 0x3dc3ce817f024a 0x9b41018cc304de 0x6043df81610066) (w 0x199e19c876a82c3 0x1de43df86ef832a 0x200c0a4884d011e 0x229e0b080930122)) (q (w 0x2a5a4d7cc3d14a9 0x21724dbc5d10dba 0x215c30189b70506 0x168461e8a1c936f) (w 0x216448a8969136e 0x38a442d49b7909e 0x335c250875f0ac2 0x218c25f833f0c4a)))) (q (q (q (w 0x1c043aa89af136e 0x216448a83e112d2 0x26be4298125109e 0x2d8a4dbc5c7139d) (w 0x12dc2708aaf05b6 0x217c20688510602 0x218c2dc82db90a6 0x2184012840d136e)) (q (w 0x17dc2f885fd10be 0x214c02088a7135e 0x4940a4814b109a 0x24440180690f7e) (w 0x58404787790126 0xb6c4da8d688603 0x4cc249886110be 0xe2c2f6891485b7))) (q (q (w 0x10344db88628b73 0x21642fb885f05b6 0x104430884f0b72 0x17dc586885e85b7) (w 0x218c19f85b910b2 0x214c4a984b7098e 0x334427885705b6 0xb6e020886102fa)) (q (w 0x214c48a89691691 0xb6c426869d1956 0x1a43df804119c6 0x34043ce8bf9011e) (w 0xc040be8103004a 0x58404980911006 0x21744b28b6e85b7 0x2a341fd886307e2)))))) (q (q (q (q (q (w 0x10342708853098e 0x2b7c22f846108d6 0x17c442f88590716 0x40c01282db0bde) (w 0x213c42b817d019a 0x24c048880300d2 0x99a0b0c30102c2 0xa0c2a142db99ea)) (q (w 0x214602089768603 0x6411c82c9141d 0xd9c052811103d6 0x21f200cc1730226) (w 0x171c58740a58676 0x44e2ba89aa8223 0x318a0f5c189103d 0x1cec2d685c500e2))) (q (q (w 0x104471897709ca 0x23ac51980610abe 0xca46b186e90532 0xf640ee88db17ba) (w 0x1394347406183b6 0x22a447588b9081a 0x17ec2e2804102a6 0x238c5f586e90c02)) (q (w 0x18411182170442 0x76c1ec81dd11b6 0xd441a98e0880c3 0x1a3a030c1d500c2) (w 0x1ba427280c7080a 0xcc434e822111c6 0x1164347407191b6 0x238c272835915ea)))) (q (q (q (w 0x1c409283231a4e 0x353c67b87f50312 0x1d9445488ed11d6 0x1f4c02085f50bf6) (w 0x382416982d90c02 0x7540e088cb1a96 0x77446d806103b6 0x1a464588b880e3)) (q (w 0x9041228a691aea 0x1fd43e981890082 0x31e03881db130e 0x6543fa8d230f15) (w 0xcc2164c7d30312 0x1c412080c705e6 0x1c40ed83d880e3 0x85c1798328818f))) (q (q (w 0x17c194424180e2 0x1d8474688ea90fb 0x18042fa85fb1152 0x1ba40a988b9097e) (w 0x232c1208d4b10fa 0x1c403088ef03aa 0x76c06387d3024a 0x1040c78e7880c3)) (q (w 0x9bc3fa878b07b2 0x99c4d4808900b2 0x884004806104da 0x31ec1228e0880e3) (w 0xbe2063c2d304ce 0x1cec716424198da 0xc7c4bb8baf10fb 0x229e14c89a704ce))))) (q (q (q (q (w 0x21f66b7887d12ed 0x1fd444b818f0de1 0x1a40498125076e 0x24cc1118bc50abe) (w 0x1bc651988db10fa 0x1fd44d7c18f1209 0xccc18f826d0126 0x9bc145878b0de2)) (q (w 0x1bc614c81b3114e 0x914123855910f9 0x1bc4704821704ce 0x28cc2fa86011152) (w 0xa6403085fb0bfe 0x1c415a86e9055e 0x31c12040718082 0x31e030807105f2))) (q (q (w 0xf8435d82c906c5 0x3822120c3330082 0x2eba164c2fb05fe 0x11d460e86f1996a) (w 0x85c12082c90f5e 0x23b445480c70446 0x1c417c85f50c02 0xd8a030c0610bf6)) (q (w 0x199432e86bb0032 0x24541f08af50096 0x22143fa818d1236 0x6602088c91042) (w 0x41437489871d11 0x22a2038c0610202 0x63448d40c78c02 0x1040c48af48483)))) (q (q (q (w 0xcc409287d30fea 0x1c603080cd00e2 0x1043fa818f12ad 0x22413780910f16) (w 0x9b4133874700d2 0x334199807105e2 0xbd4194407180c2 0x1f4a038c06100e2)) (q (w 0x9bc48282c98312 0xccc3fa82f704d6 0x1c41108e390082 0x104120466580c2) (w 0xb437480f30f5e 0x1fd4066866500d2 0x1c403082211c72 0x1ebc23a801881e7))) (q (q (w 0x22a405d86e901fa 0x33430082f50656 0x1841108e3911da 0x662fa807101e6) (w 0x1f42030c90d0b59 0x153a038c8e9097e 0x6243e840f39952 0x199655b87f88483)) (q (w 0x22923a3c0410605 0x1f5a43ec8690d4e 0x1bf426d48858312 0x21ca452c85f0fee) (w 0x15c2453c8b9027a 0x89c5c1490d87ae 0x13c42574957906a 0x17bc2db85b50656))))))))) (q (q (q (q (q (q (q (q (w 0x26d602080f28b6b 0x274a349c0410d25 0x16044f149b788aa 0xa9418e49fd8366) (w 0xe661cc851a863b 0x245250bc9731cc5 0xa345ed4a438c76 0x35e44c48b989497)) (q (w 0x29560208be89313 0x117c230842d082d 0x188421b85d6882f 0xf843aa833b014a) (w 0x250e6f989428baf 0x1a4418c83350c99 0x197c3cc893b02da 0x27e2534c0410c6e))) (q (q (w 0x20ce00781531066 0x88c13481ef1265 0x4741da8a8e953b 0x17468a43b58232) (w 0x12242468a4e951f 0x2c7e1138c60949f 0xfca51bc51f146d 0xa2440d4b41810a)) (q (w 0xabc73e82671693 0x224c4c1888a96db 0x2e0e4468899112a 0x30fa5e1c0410b71) (w 0x9dc5444bd18082 0x2f661c585e29513 0x1fd21edc3db1c5d 0x8845b64bf184ee)))) (q (q (q (w 0x22ec61b88b6981b 0x17b62f689ac982b 0x16be2d7840d1829 0x10a260acc351119) (w 0x2143f84c1d887a 0x30fe71e8a86983f 0x1fdc3f889df00c1 0x277e1a4876e80c3)) (q (w 0x25da62fc2230ab1 0x275c4464c619212 0x37c22f4c6390ca 0x2b065608c5c98db) (w 0x225a50bca171599 0x1045ad499b9336 0x2c5e58b88ea96b7 0x161c634c1b918d1))) (q (q (w 0xd4c6284c899962 0x24c0828182992f 0x110c74f81e89953 0x135c0c141e989c2) (w 0x32d62808e408887 0x8b2665c93900d9 0x192a66fc087011e 0x534739464b81fa)) (q (w 0x87e10f8c4699ef 0x2eb2567c37d159d 0x18f45cc44cb8996 0x2eb63218daa9733) (w 0x3a0a5e4c2191791 0xf9c7494c4786fe 0x34c60078e849a0b 0x317a5bec00f16f9))))) (q (q (q (q (w 0x17d45094cfd99fa 0x358e68b88fa9427 0x1b0a666c80f1999 0x6dc51546c38c86) (w 0x30060c48c009ad3 0x2622065c3b30195 0x123c52749898c7a 0x16166448584949f)) (q (w 0x38ea4cdc99b1c41 0x18ec61947618ec2 0x2d3e3218b4e9867 0x3992498c63f1261) (w 0xdb46ef4c8981f6 0x36a60a68e8a86db 0x255a1cec28d0739 0x18fc30d4957801e))) (q (q (w 0x118e2318c188c37 0x290260cc04106c9 0x63c3614a418c7e 0x44631c81108d87) (w 0x2dc2052c63d0149 0x2446d4463d82aa 0x137e26f8e9e96e3 0x118a2bcc2230af1)) (q (w 0x21403644638c0a 0x16d62da85c29b53 0x36ae1a983511a91 0x27ba6a2c0eb1a89) (w 0x106451549ef84de 0x37061db83ec9b7b 0xfd421c8b5715ad 0x274a6e3c98d1456)))) (q (q (q (w 0x62c44f4dcb949a 0x319a0c5cb3d07e2 0x274a6ebcd9b00ea 0x1fe43fa87f11aee) (w 0x1d743fc4ddf8fd2 0x14443fd4de58fd6 0x37ce03b878a8a23 0x2712710cb5f1879)) (q (w 0x16be5a38a190b5e 0x206a4e2ca3f1539 0x27146524e29979a 0x162e2c58b12938b) (w 0x214a2bbc5770de5 0x2192716c7a501ae 0x38be3f3888d027a 0x5c271bc21b1419))) (q (q (w 0x2525a6cb4d1c56 0x1efa715c00b001e 0x33ac45f4e3b8256 0x38f60b483ee99d7) (w 0x39063f88d570ff1 0x372722cd8f0ebd 0xa0c3b840dd8aee 0x21444b4e4d8fea)) (q (w 0xd2443c4e4f8fea 0x2d224e3c9c70f82 0x32d42af4b49851a 0x10418e4cb58aae) (w 0x35962d08d649ce7 0x15562aa825d127d 0x225a49fcd5111e5 0x3ac3f84d519c36)))))) (q (q (q (q (q (w 0xce44c54e1b90b2 0xa2c633498b8f6e 0x1fbc3134e83850e 0x111c0914e8593e6) (w 0x123c1838c9f0247 0x12dc5468b0d0ff2 0x1fbc3fb8e0507fa 0x1c4a744c03f0ff6)) (q (w 0x46c08c8489091e 0x2f545dc84d7016a 0x1fec3db83491d12 0xd6c7418cbd007e) (w 0x16e2389ce850366 0x16e63f4864708ea 0x3d408680bd0661 0x1224064811b0c96))) (q (q (w 0x30940058cc1013a 0x85c3f789e1197a 0x1cb204ec9f318ce 0x18942b084011356) (w 0x2a347528aeb133e 0x1fbc70283fd096e 0x1043fd833313c2 0x2764f9809d06a2)) (q (w 0x1fbc064c3fd1931 0x43625f8c3e81eb 0x1fec1a480f50fd6 0x100424487f50c4e) (w 0x1fcc02087ef1982 0x27cc3db809d1a6e 0x27cc0da8712813b 0x330424480f48c97)))) (q (q (q (w 0x1fbc3f9810d0fd6 0x1fec1a487f50082 0x16b42f8873681eb 0x1fdc5198aeb1432) (w 0xca427182990566 0x92c07a89411a4e 0xa3c3138041061a 0x3d63f78e83050e)) (q (w 0x3942086c1df04d9 0xccc5ad47138fde 0x1edc04e826f01ea 0x24ea04ec64b13e6) (w 0x16e43ca40f5819a 0x192e56f8bb08b73 0x2c323e3cd090f8d 0xa943ee49418692))) (q (q (w 0x12dc4a087f88fbb 0x17dc4bc87fb0fee 0x2ee62f887ef0f6e 0x1edc3fd84b71281) (w 0x1fdc3f789790ff2 0x18941a5849c984b 0x2bac26287550dfe 0x17cc3f4840d07c2)) (q (w 0x1fdc54687eb096e 0x1046128bb91466 0x25e43fd87b70692 0x309c3ac434b8fde) (w 0x2f1c3f1833f1c8a 0x1a403b83b700da 0x30f41f687710fe6 0x35dc3db84010ea2))))) (q (q (q (q (w 0xf843aa8aef12ca 0x1f1c3f385f90fd2 0x2ee43f8834b0b42 0x2a343f589790ff6) (w 0x377a262c4b70fde 0x25a43f487e71a0e 0x165c57789291486 0x1cac3f887f90a3e)) (q (w 0x17e43fa863b07c2 0x2ee41a584c50bde 0x13163f789790ff6 0x18ee3b889110fe9) (w 0x14341db84e31675 0x1d664b2892907da 0x1f1e3f781890f99 0x300a1efcce307bd))) (q (q (w 0x216a13cc07704f2 0x19ce3df87790ce6 0x3a325dcc04115a1 0x1045774bc78082) (w 0x199a612c9291807 0x32843ea86fd04de 0x284a333c245048e 0x8fc33388750372)) (q (w 0x199e12282471942 0x309e02083391bc5 0x1efc20682a5168d 0x2f5c2638c270f92) (w 0x914123862f0b8a 0x309e33385f50082 0x91c650823f18d1 0x29944384c3f848a)))) (q (q (q (w 0x30fc2f88aa310de 0x17d431785c5081a 0x2996122823f048e 0x17d45328c6910d1) (w 0x328411f8667184e 0x2f5c2638245048e 0x91c50981fe848f 0x17cc122823f0372)) (q (w 0x199e1de83ee848f 0x284e1c584e50ce9 0x2462532c5631895 0xb5408d49198082) (w 0x17475241218242 0x4ac6c787c085ab 0x309e3e6897897af 0x21a261fc4c50312))) (q (q (w 0x332a5ebcd8517ae 0x312e02087af0cf6 0x1de264cc3390f89 0x3ac32e884f0dc2) (w 0x1bba650caf5122a 0x82c3af4cbd84ea 0x3426273868e9997 0x35a62ba8b191ad1)) (q (w 0x1b426c2cb5f0315 0x35dc2f14d8f9426 0x37422f1c7eb0fee 0x6246454de3851a) (w 0x1fd445c87d3010a 0x1041b14e458082 0x105e1c684169ca3 0x1fd43fc8d7712fd))))))) (q (q (q (q (q (q (w 0x3a0e16487f492ff 0x1382513c041144d 0x6e456a85f50e66 0x238c4c188da9d0b) (w 0x3a2645488eb1172 0x31aa745c2770b29 0x17d45ce4e938bea 0xd4c0dc8e929d3f)) (q (w 0x222c74688989d27 0x1046c24c6398c6 0x18040c080691b0b 0x56430082f518c6) (w 0xf2c25b830d0082 0xcb4092832917ba 0x1b8c5ef87d085eb 0x298466b8627010a))) (q (q (w 0x197441f86ff06be 0x9dc71f8041122a 0x2bbc03689e71c8a 0x10430085f514ce) (w 0x4941948299096e 0xbd424d832d00b2 0x90c2668bdd0852 0x131c74f8e930ac2)) (q (w 0x6cc0dd83531d0a 0x227c50988b485eb 0x222a1afc8bd116e 0x223444c8e8d0c02) (w 0x90c196812505ea 0x12dc1a980411d26 0x26cc2ff8e85098e 0x90e2fd81bb1d0a)))) (q (q (q (w 0xbd63fc84750f29 0x1e3a1e5c2d71d31 0x64c0ca87b30c4e 0x3946d6449b91a6) (w 0x227e5728cd88dc7 0x37a22bbcb770aed 0x13944374a6187c2 0x328c42d4a6790e2)) (q (w 0x328e105893498c7 0x1c8266cc26700d9 0x1b9c6e18c5901e2 0x1c6429947219a46) (w 0x370e0208b5e9b5b 0x1a726f4c68d0429 0x11541744e45928e 0x115631b86ad0892))) (q (q (w 0x304a742c51f1c19 0x158c4704e8d8b8e 0x3a6637e83029d27 0x46a411c2751045) (w 0xd243e744398872 0x26347144e9f91c2 0x23346a088a09c53 0x22c627d84f51162)) (q (w 0x1e043c7875d0f21 0x35066f287fa8ebb 0x1e222d7c5af15d5 0x1fca753c7871306) (w 0x3aa63f887eb1306 0xc0a753cea70f01 0x24e446d4eab91ee 0x1ecc0c687f89d5b))))) (q (q (q (q (w 0x229c51787ae9d5f 0x2c2422e48a78fea 0x1fec7118aca945f 0xa0c3774acb8f6a) (w 0xb062fd82c09c47 0xbe221cc43f0871 0xa2413342c18582 0x1c12759c1db042e)) (q (w 0xe2c4e94eb58312 0x38f671e84a09d6f 0x1f3c28f838b0eb1 0x38f41de87d10bee) (w 0x20fc57786ff12ca 0x1f1c3138041110a 0x12dc3db8ab913e6 0x38143e285ef0fa6))) (q (q (w 0x1a9c55c89f30f8e 0x2fd45e247599616 0xa0c1814e3d8d3a 0x2a560da8a949d7b) (w 0x174c49384330c3d 0x1aec1b08ad30d9e 0x164c29583e10eaa 0x18822e9c3e10e56)) (q (w 0x253230fc3610b1e 0x355c2968777058a 0x15bc2e3863f0c16 0x44439d856d06ea) (w 0x1ee43e58977161a 0x171c619863f0f86 0x171c31f860c8f87 0x31863eb863f18c2)))) (q (q (q (w 0x3afe31f852b0c15 0x193433f883b09cd 0x327c064876f16ca 0xb143dc87cb0f9a) (w 0x10ac2168b470d1e 0x1d242b78ebf0f86 0xf8458681110e56 0x18fc6198c6108d6)) (q (w 0x15be3eb85c70c2e 0x13843e1c46b1469 0x15bc619c4b716cb 0x33f4693456f8fae) (w 0x71c4db844898c3 0x18dc356851f0e36 0x88455e41c78c7e 0x199a4dbccfb16e2))) (q (q (w 0xa0c3c44abd80ee 0x1c2c2e68d0899fb 0xefc1de86511422 0x3dc59281788b9b) (w 0x34cc40e41798126 0x175a684c19b033e 0x29dc2d285d78e8a 0x158c19e854b106e)) (q (w 0x18dc32f8b6f0e3e 0x175a2d2c33b14a2 0x59c17345d794ee 0x1b1414d8b990d62) (w 0x349e19d86370d5a 0x116c75fc5fd03fd 0x117a22dcb090b46 0x105432883f10036)))))) (q (q (q (q (q (w 0x2b8c24b80af078a 0x148446f845b0b62 0x20a436783a5074e 0x2c244b488d11112) (w 0x28645b7871f122a 0x10dc2c684a515d6 0x158c052833b14a2 0x1bac36b8877041e)) (q (w 0xf4c2728530878b 0x2dbc38f83c506e2 0x158c2eb8a77014a 0x6ac43b858d094a) (w 0x2344140882904fa 0x175c1528a71132a 0x23444148a610b4a 0x163425286370cbe))) (q (q (w 0x21dc47385630676 0x1fe40668dfc814b 0xa6c69382e70d62 0x129431b86ad014a) (w 0x29643b833b0b1a 0x5cc0b7806f0269 0x1040c78ebc80df 0x4e64258138826b)) (q (w 0x1b621b8c22318c1 0x24436c43c58292 0x37ac596445b8126 0x12961398302892f) (w 0x211a290c04108ad 0x1ec40cb804108ae 0x1bf43a344578f1a 0x2c5c20084568a63)))) (q (q (q (w 0x115e37e8041108e 0x12543c686271b45 0x115c42388cf13da 0x1bf402083e10d76) (w 0x2bd405584a288af 0x168e48a8701026e 0x16961998b1f1399 0x1b6436bc5691985)) (q (w 0x1040c080bb0b4a 0x1bf422b808f0dce 0xa0c32183028b4b 0x1bf43c688eb0c87) (w 0x17fc42f45a58b4a 0x115c33d89cc908f 0x18fc1f086bb0dfa 0x212e47585f111e2))) (q (q (w 0xd9c46688251b99 0x35ac62f48cd866a 0x147c46688751a6e 0x2732466c33308ae) (w 0x217c3038125178a 0x233447885f51242 0x1aec39587490cee 0x115c02083e10c6e)) (q (w 0x23ac30b83330dfa 0x28cc46e85a50fee 0x233c4db45a59096 0xb449948cd88ae) (w 0x1bf461549958066 0x5343fb8125019a 0x22646c987f6936f 0x115c4f08cf90f1a))))) (q (q (q (q (w 0xbc4175885e962f 0x31860e080cd0532 0x9b46308e79064d 0x23343fb891b00d2) (w 0x19743568b1704de 0x88406689150c6e 0x1bf44db804108ae 0x226457c88e4864f)) (q (w 0xccc37e8494919b 0x2ec020845719f6 0x115a193c3270db2 0x1bf419380410dae) (w 0x1b5e06682e8864f 0x12ba359c6fd0d65 0xcec31a46d9898e 0x2c5e28c8cc4936f))) (q (q (w 0x25ce73189731b61 0x325a630c47518d9 0x37ec5294c6d86a2 0x325e0208e4894a7) (w 0x165a5b3cb671999 0x1043af4cc59a52 0x85c1218c68999b 0x103c071817499f7)) (q (w 0x88c64b887482eb 0x21d2207c4570406 0x1bf422b867b1732 0x349e0ef8c0a992f) (w 0x321a501c5051405 0x18fc3594d6b9b86 0x23c431f863711e2 0x18fe42585f111d6)))) (q (q (q (w 0x2bfc3fb845b0301 0xca45ee81250532 0x88c19386fd178a 0x24c1e246b388ae) (w 0x181c3fb89a90302 0xc9c37e8457024a 0x2d2458b8266864f 0xc9c34e8bbb18a2)) (q (w 0x10464b86bb0cda 0x217c3598c6d11e6 0x233c11185ff1496 0xc9e31f8a0308ae) (w 0xf1636e8b570ba1 0x17c419388cf06ae 0x14542ac43578c7e 0x26c449f45158b3e))) (q (q (w 0xba4312845b019a 0x19b44c2899f114a 0x15841b186bb0d7a 0x774034885f0a2a) (w 0x1bf413382690382 0x23cc19f80411406 0x233c74787d510ea 0x115c1ab863f064e)) (q (w 0x22ec6f5895286c7 0xd8c20781250266 0x18fc4678e8f11e6 0x1f541ab832710ea) (w 0xd8e2f883c486af 0x9bc1b1854311e5 0x18fc37e88cf06ae 0x24ea193c32710ea)))))))) (q (q (q (q (q (q (q (w 0x10457a84950622 0x3ac6638ab68623 0x280c37e885f114a 0x18dc356867702ca) (w 0x17c447885ff0082 0x115c2c48e7086af 0x1fdc131818102fe 0xd8e22b81df06ae)) (q (w 0x37c3d889a31399 0x18dc35682e9092a 0x7041b1826908b6 0x10450184570dfa) (w 0x22ea1b1c3570fee 0x1a422d88cd1956 0xc9c22b836304d6 0x211c1ab87f70082))) (q (q (w 0xc9c1378e98864f 0x25e46d143278082 0x1bf42708495119e 0x15fc3c643578082) (w 0x1cf453282831a52 0x31321b1c327119e 0x252c1e2c7b101be 0x226421584891156)) (q (w 0xd8c4758a2b172a 0x20941ab846b11f6 0xc9c46e88cf110e 0x25a41f0872b11ca) (w 0xd5e02089151612 0x122445583c51175 0x233c5158b951b8e 0xd8e270846b064e)))) (q (q (q (w 0x121c4788d290891 0xf162358041064e 0x33043c682830a61 0x13841b188eb078a) (w 0x233c1ab88f312f2 0xd5e02089151612 0x3af43c6436387fa 0x23aa1b1c6fd06c6)) (q (w 0xde446783631456 0x16921abc04106ae 0xccc13788f31d1e 0x1aec24a8303192e) (w 0x1bf4467804107c2 0x11d414f430386ae 0xd5c06987b086af 0x30f403480750fee))) (q (q (w 0x10437e891512d2 0x287419388dd1132 0xc0c42f85f511e2 0x1e3446783fb12f2) (w 0x372c61e43638802 0x1cac4b48a8b198a 0x23ac1f0891512ee 0x17d41c588f106c6)) (q (w 0xc0c42f8041143a 0xc0e19388dd1132 0xf8435d8adb0fa9 0xc0c47980410dfa) (w 0xc9e02084488607 0x17b21b1c4c70961 0x102c2d843c588ea 0x1c9432286c70542))))) (q (q (q (q (w 0x163c2b985d90e46 0x13c00f823b03da 0x342c12d8be9074a 0x2bbc49486371332) (w 0x3cc1ea8aeb1432 0x57435a423b89ca 0xcfc586415d82be 0xcfe2e38a508543)) (q (w 0x247c2e384df0f69 0x1ecc3d787a908d6 0x1eac2fc83030902 0x1ea423d8a2b0bfa) (w 0x103e2fc83028817 0x1e4a22bc7b30b8e 0x18e425b86230692 0xf843aa84e10f6a))) (q (q (w 0x1ecc31c84570816 0x321a22bc5f30f6a 0x174422b445b96be 0x1bd222bc40b0f52) (w 0x137e69186e7029a 0x1d1a28ac6f502f9 0x137c3b6828313aa 0x1eba26fc4570f5e)) (q (w 0x137c3cd84571a5a 0x265c3d544df93aa 0x177420745318bfa 0x5fc09287930672) (w 0x137c3cf80410f3a 0x14c43ce45738c02 0x2443cd88f70c02 0x115c2b98069010e)))) (q (q (q (w 0x3382298c5150082 0x112c2fc83030bba 0x122c3da833b024a 0x1e7c020840b0f52) (w 0xc0a205c53109be 0x112c2fc8ce1054a 0xa0c37787928a63 0x137c3cf840b0eda)) (q (w 0x1e4a205c4570f5e 0x137e02085dd0672 0xccc4f98a7706c9 0x33ec23b8beb0df6) (w 0x3834286806d0746 0x1e9c3cb87ad09ca 0x24a4520851f0816 0x171431b86c515de))) (q (q (w 0x171c3da85c90b96 0x33844bb89091aae 0x17f43d580410896 0x17cc3d984570f5e) (w 0x312a1b2c5f90606 0x18dc362836513e6 0xd9622b840b0082 0x1e9424a8b430f69)) (q (w 0x4f40b38b991aae 0x137c49d86bb0e92 0xd943cf853107c2 0x338418187ab0f66) (w 0x112c2fc85fd0be6 0x1e5402084570f5e 0xa0c3b641678816 0x102e3ba876c86cb)))))) (q (q (q (q (q (w 0x124222bc4e5102d 0xebe2ba83af1562 0x28f223bc8d719ad 0x124615286ad0cbe) (w 0x2fa226fc5f70605 0xc0a298c75f06ba 0x93418b45738bde 0x2d1a2bfc2a51836)) (q (w 0xc76152831d165e 0x16263bc8075109d 0x167e3c780751135 0x21722d2c0f70195) (w 0x22f22e4c7af01be 0x118420687a508ea 0x16dc5f3445f88be 0x371c2e840c18182))) (q (q (w 0xa744a745b7898e 0x35c0b345d9854e 0xeac01580448c73 0xc0a015c469023e) (w 0x3ac0124045889a 0x18e631c8d8a889b 0x11ac2408bb10049 0x16ce2d983028c7f)) (q (w 0x30f2359cb7f0c59 0x53c34146b580ea 0x1b1e4d7878e8d7b 0x9b4133808904de) (w 0x2dc43fc832d0666 0x1bd602088d31776 0xccc020818f0929 0x2eec5b887f9065a)))) (q (q (q (w 0x7bc4f0878f11a6 0x1bd4556800903c6 0x239c57c88bc83df 0x303c48d46f58082) (w 0x18de02086370d5a 0x248237dc26f04cd 0x2414137863701d6 0x1fe419980410b42)) (q (w 0xcb4198829910c2 0x18de3fc8885155a 0x24c6388a6b1a5d 0xcb40f789470c6e) (w 0x1b1a0f7c3311776 0x32a43fc8c7f011a 0xccc5c081db0df6 0xcb4020800b03de))) (q (q (w 0x18dc5ee87068c6f 0x2be45a48cce8d8f 0x1c7c469845711da 0x125222bc04115de) (w 0x115c47a87d70936 0x18dc38382b11136 0xc0c46f86c70666 0x22f224ac04103de)) (q (w 0x314473849513f2 0x23d224ac6370e0e 0x3a7425b862b0c4a 0x1a41f9838b115a) (w 0x15841248d2f153a 0x329c6528c5f076e 0xf844b48755092a 0x28cc46f889b122a))))) (q (q (q (q (w 0x18dc38382b103de 0x125602086c70666 0x28fc4e28b2906e1 0x234c47a845711ce) (w 0x322a22bc8bd1136 0x8443fc88850102 0x22b411b84131292 0x260c69985b10a92)) (q (w 0x35b447384e5077a 0x115c6f787d703aa 0x25dc577873b0e3e 0xc344698889117a) (w 0x124519889b0496 0xc0c14c8bfd1776 0x10424a81ef11be 0x2a1c0a08ae288af))) (q (q (w 0x2ac0f68a0e8283 0x342c11889050046 0x1fe40c78b0306b2 0x2dc43c781c118ba) (w 0x35746068b491cce 0x23d42e7814111da 0x16c42d684050db2 0x2a2c39d87550e3e)) (q (w 0x13944bb83e115de 0xccc22b8dcf11ce 0x1245dd832d17fa 0x23444448299092a) (w 0x237c44d88d31052 0x1040f78a330606 0x2b4430c868e8283 0xef4577871f0a92)))) (q (q (q (w 0xe3c22d41ef8082 0x1041de80f30422 0x5060a0833088af 0x2eec19683531a5d) (w 0xcc40d98bf486a7 0xb6a22dc223065a 0xcc41968d2f048a 0xb6e22d82231776)) (q (w 0x2eec54e8c7d1a5d 0xb6c2bc445b8446 0x88c5dd83531a5e 0x38ac2ff8b8085b7) (w 0xd4c0498e9086a7 0x17dc22d832d0662 0xb6c0a08bdb0516 0x17fc5fe42db8446))) (q (q (w 0x88c0a085f705b6 0xd4e0498e7685b7 0x245432e888502e1 0xd4c3fc812500d2) (w 0x5f216dc04105b6 0xd4c03486f51a62 0x24c38382db1136 0x221472843538122)) (q (w 0xcac1f083330d76 0x3c0a989f9018a 0x10416d83530ff2 0x234044870688b7) (w 0x1e3c0c787f88113 0x23d456c8146892b 0x3cc1e780170782 0x139410182210346))))))) (q (q (q (q (w 0x29c2fe88df0282 0x1aec32e86e1024a 0xc0c1f089151606 0x20a4444830d0bf2) (w 0xb6c44d87f911ce 0x22424a878f0926 0x3ce020835308b6 0x4940a0c63d1429)) (q (w 0x1fe448a865d0dc2 0x12543c782db1136 0x3cc1a9845b0112 0x17ec43041478082) (w 0x22b40a38b0301d6 0x2243c7849501e6 0x226c1a987f908b6 0x1a437a40898082))) (q (q (w 0x22604482db1136 0x1d1a079cba30605 0x3a0c48241479c9a 0xb6e0208873127a) (w 0x39521a9c48f0191 0xf3e4f98ab90f8e 0x17e425581890eb1 0x32655c87c70192)) (q (w 0x2dac29584710891 0xd241f086bb0eaa 0x1fe431387fb0e26 0x1fb43f287db0fea) (w 0x17e425580c90f6e 0x17bc4f98ab90f8e 0x131470240c98082 0x104295844887c3)))) (q (w 0xd8602083608893 0x2ae43e38cbf0191 0x29dc1b040c993e6 0xfec1f0445b8d9e) (w 0x125655c87c707c3 0x32655c84010191 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10256777031044749778955),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,981883686357368922),(10,657604719695413264),(12,1080966727188471920),(18,14362787926),(21,4381532852081048213366829793575056),(32,129),(34,8634103167621929697394),(48,73148646198826344638726174),(50,126034501605918514608316433),(51,6494028612805793497224),(54,1425454),(55,7890565457472423925014783756255249),(56,1135035756072116315),(57,10551749296938616569873),(68,1116995523670302840),(78,6899870500373311791134),(82,74962034730071763123576887),(89,7969948304130679447688),(96,134702389682331),(99,131953677172822),(100,16308748321),(101,905322491416854674),(105,100615985504398),(110,1139543212648317146),(119,8633923006042299809964),(121,842266599142613106),(122,83021718282290),(134,1040427732599685255),(136,563016481593196636),(137,9335137998013403193519),(144,972877035583225992),(145,8154433775209471484040),(151,8670987639222433071242),(154,7583555601),(156,3568293472953451955574521888551610915750109190),(159,122407096840672632358789126),(160,599233709255209286277610487951),(161,1338782645162543749576811622776838),(163,1080950781651451934),(171,102265185853575),(174,114852565094406978030247963),(176,100067303481398),(179,14429650968),(183,1288047087694594070),(184,1288047087694594062),(185,1288047087694561294),(186,7018560560291902968517781446934547),(188,8043618181885994410119),(194,86871620321313),(197,100953940049995807582707726),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(223,194621209362531),(226,2089335797133173826439968242941962),(227,108203325476538537428312105),(232,10847144907794660253702),(233,10847144912192706764806),(235,792729753027199111),(240,819750800968704134),(241,1035927981128999046),(244,9335156016261948473563),(245,1441222253462413341),(247,37783175096033157212422223),(254,7969682573058819350665),(255,14362820694),(264,163425616307353245215308726278),(265,10994736874783114616842),(266,10994736881380184383498),(271,1085496717980688557),(276,76473450479738993033724076),(277,73148646149317538956542123),(278,1053937981860438154),(279,1053944578930204810),(285,11693395901397533929811390012770551132068507861026),(286,500916914189722934589397835936150573088802),(288,128649974259743),(289,139100771770541),(291,139104932470957),(298,1360149213027319846),(306,792729753094307879),(316,34155954825249060334985233),(322,2271877479334687806636249575604240),(328,8892168412026620747834),(330,797232803033186448),(335,1139531660124684320),(336,4612231017210392829981),(337,576478346570055694),(341,11289668611578937106450),(342,2312442300355490579888528234397714),(349,10201727009),(350,1089973376620331187),(351,1089971177462849682),(352,56221839838157080735432850),(356,131948911796255),(359,2535600817311215543840439949131810),(362,121510666264719),(365,1080966175754420272),(378,9150296712869919252510),(384,563012079787966481),(385,1982578),(386,9187577554574280925337),(388,1121522215793639576),(392,265742616732360726),(397,102264782405665),(398,544759810697080185555228483626),(403,8121024600),(414,11585118260682304167978),(415,4612231017211802509372),(421,1089992619281596446),(422,10551785325185745502233),(423,2515266397298923014271456770277404),(425,1121521666238914705),(427,9335043359741346840601),(428,4722884455657577693222),(431,59487983428382150590640564383324520527),(432,21475328048),(433,139102919409818),(434,684626315781218328),(438,2028471242300489109506482273075206),(439,32040297801453765893636102),(440,9298240006267967332527),(442,14942313105852063088706),(451,316950433232153379682829066271),(452,432),(457,12027664488512367419398),(458,100957333674372041009610824),(460,8560329705973458714759),(462,8892371099301103132841),(469,7416487435122425118868),(471,76473708761182572614697112),(474,68916926097749931902288020),(476,6715308475241841565725),(481,10551893420373029634070),(482,544983388365463574),(483,1085496717511073962),(485,139102986379445),(487,14698135585),(489,1630361895557636173),(492,6936818045462168944774),(493,15772262570),(495,931005871429888218025383829558),(496,8892357551114731790366),(498,103366643671194),(501,4722852930459380867114),(502,183623744045126),(503,183623744045070),(504,183623744012302),(505,1504245711217672206),(508,132506453704849),(515,576511335945879578),(516,2332724719933924086383570313297926),(517,5608458783282082086936),(519,1761394),(522,12470404365078758055954),(523,6937420966373134866862590713282567),(530,76171219020335034714685615),(538,931043344366755122988932988980),(540,959382729375531144),(545,6936818032266620067982),(548,66528037503049),(550,963870379506655255),(552,6973693518111768363158),(553,1693419988130340967),(554,38690090808156166069608486),(555,145657968840508863277921778094286139703306),(557,53171411991295245658427545308035973154),(558,1540279456911474710),(559,846825948315481241548315213846),(560,1540278906820018198),(561,9298249016216269037656),(562,104581381609640741120475162),(563,1135026961186775067),(571,481935743771074586),(574,68916704763853643288092819),(578,7933005262641651941512),(581,139103523504273),(584,130872714015390714659561527),(586,1085454381882810398),(587,136905372762331),(589,1139547053219913757),(590,1558296054712647754),(591,12765664863547799822362),(592,1558296054712582170),(593,1558295504352788506),(594,70371898630176),(595,132506453762201),(597,14362001441),(598,9663946783),(601,1026919682966642856),(610,121509457936414),(612,9335147000265996673211),(613,9335169527061702992077),(617,1058448727910498350),(618,15772459210),(619,103366643605651),(620,12765561280206010277919),(621,10551929453568162258958),(622,129207784169611),(623,1892466),(627,194620672491619),(628,194621209395299),(629,16242262243),(630,15705358563),(631,1859799),(632,136355885326525),(639,6125867125761287662362824324538382),(648,9297870661063897899023),(650,968361341394960408),(656,3154378769),(660,1396146124410445865),(663,13282160193960348811304),(664,38687803155161106098692122),(665,13282196226605859799080),(667,138551150084265),(668,17594266599438),(669,1139547611097399374),(670,623996742093032377854448730280),(671,136355549880488),(673,68723436552224),(678,96768432914478),(681,15906463915),(682,581901641420481378008249491598),(692,11879317536),(695,1116961434783064092),(696,277331515939561726010775109666),(697,2039922),(699,132506923581645),(700,76170997623352613364146330),(702,1139539913509036205),(703,777520040665260331767813251119),(705,12765845015779298992207),(706,73148867591322213893497014),(707,1080994218401956012),(708,819734300642762767),(709,76171182131347190468673708),(719,1116971880478400527),(721,4722776351119813894163),(722,7416401852985609699463),(727,4908922549543367785345734207529010),(729,16443531378),(730,73450582456313818746601626),(731,139104396017883),(732,4340886313113935610648314830774302),(740,8855256894083166822423),(742,95792390568091402064855578647472985836203183930753030),(744,139104396017880),(745,174245343505406001739179358949715225149474),(747,174245343485126069527058789792326628024354),(748,19109822904843713564198842739080888326),(749,921139219441970303187357696050),(750,4722884429816101527578),(753,846824135369770938588488515606),(757,1117027414004367540),(758,48384350666774),(771,10551929453568162258970),(776,413),(778,1396214296614461471),(781,931042135330241528719900909616),(783,940931148645387675859636002876),(787,139103522988177),(788,7969948287086235893896),(794,491552),(796,83566574952471),(797,13577884589031882031134),(798,8929210537654111821963),(799,103372345032980684209872918),(800,1548320),(801,7583563793),(802,14351864145614343323654),(803,963870386419859479),(804,14499438098204019736582),(805,517963990832963606),(806,14315123789751604543522),(807,963869287847886934),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,55616786497414924738887814),(812,1058442130840871051),(813,119856968712225),(814,3514655),(815,3547451),(816,56523776109121263360934022),(817,3318039),(818,1116979572227964958),(819,1504261105521385486),(820,108202698242195238399959087),(822,3383583),(824,2547999),(825,70728875710867016419557407),(826,13208413754460270772294),(827,3547423),(828,14499591230488700059682),(829,11806974655902627397664),(830,14794739135668052885538),(831,3187043),(832,3187015),(833,96217939001483),(834,3186983),(837,3186987),(839,576524531696156754),(840,117570471175457090184601610),(841,481918149437308975),(842,1914056233065988110),(843,4722830383870988599310),(844,2914918856409968099342),(845,119852807495711),(846,1058448728716075162),(847,3186995),(849,684627416971264024),(850,8053899350),(851,119857371365409),(852,563012079788089376),(853,74962403921718345767469234),(854,3547447),(855,3383611),(856,576493741612089370),(857,9335147005764628611242),(858,12322888959833657303057),(859,16912072765),(860,711649014735487006),(862,120408268595339),(865,508950190682718225),(866,3547457),(868,2028448957264014187361744988487686),(869,3318099),(870,7302553858654636807934968194465862),(871,15052993570294320398402),(872,1035908187906162790),(875,170434436194342),(876,139102919475354),(877,3383631),(878,1139547061408899277),(879,10551929466763308425241),(880,10551893412126692425745),(881,11437373171306787553299),(882,131946630225967),(883,96217939001489),(884,1080944184179867760),(886,3088727),(887,32438814482449),(888,626472622208523650349258973356),(889,129758144512218),(895,3416411),(896,3514715),(897,72846193157824270782791822),(898,80273610948636),(899,1116972981198831736),(900,1053922586415644778),(903,576508584750628889),(904,121510666264731),(909,1396172513025007638),(910,3416427),(911,3481963),(912,1085463728135282833),(916,175930249535536),(918,8855491084563197567006),(919,1657395039200706577),(920,117570471080877648846643206),(921,1117027414004408500),(923,9298275992726473170974),(924,9003105606939358675099),(925,3449203),(926,68727060914224),(929,4125806661722910743014263376384913609589063714),(931,393248),(933,1693488158186807399),(934,2040035),(935,118208171483271),(936,4722848424660730306639),(937,122408203798455938494070850),(939,6899902026121131114550),(941,11142189231282564972561),(942,7505115550092362133623752429551632),(944,931007081019916751987667042416),(945,10671472667),(946,1859767),(947,1103514962096447634),(948,38689869442725882091987023),(949,4026925088),(955,2535600816102142132265419658395682),(972,2028404386284037923462673126735878),(977,12683968544),(989,32438948806682),(990,130306826453197),(993,119305401213043),(995,15369224225),(1006,37783396492986988307603485),(1007,76473745632148873740386504),(1022,100059182276625),(1023,68727597858920),(1025,819735405792378934),(1027,837749804301860922),(1029,80273610948686),(1031,16980418748),(1033,981864992377716826),(1037,1026919683100868776),(1039,1441222253462421533),(1041,1950129010549981201),(1043,7896026202252887867535),(1045,856727655831627933377357922330),(1047,1135006073687965820),(1049,1053962721878720659),(1050,1058448728715944075),(1051,68723436568618),(1052,856725237389530740534217719834),(1053,1657391190909968401),(1054,13651153627726985224245),(1055,416),(1056,1441220608355901472),(1057,14315123789751940145186),(1058,86441406191729420733243409),(1060,122407096840658888262115334),(1064,420),(1075,9150548933144977547322),(1086,1441271740009529434),(1087,539769061058762446553242501160),(1090,136347495178271),(1103,1139536064748814489),(1107,708174246064032567532456902743),(1112,1666464917665529957),(1131,347),(1148,196819561537571),(1149,15302631641),(1150,14905419600110645796898),(1151,108505815239912319534039088),(1152,2629919),(1153,16624574905800796888285198),(1155,10552375329722481238038),(1156,3449209),(1157,56523997470041351514079371),(1158,277331515939638287204440408098),(1159,9335169527060830576793),(1160,202317723664401),(1161,8486322025257252348046),(1163,16175112241),(1164,355801964828901393),(1166,1085463728604979342),(1169,1139543212648112304),(1170,9298244509318241558704),(1171,70376865300568),(1172,3481959),(1173,9150422813659485626426),(1174,1053969871657287846),(1175,981863889644036125),(1176,66528037625904),(1177,1058448728514674830),(1178,11142297321521979711530),(1179,37783101309035419011506190),(1180,175929444130848),(1182,131948912025659),(1184,563016481593065501),(1185,4722776342873476685838),(1186,11142315338119512449038),(1187,1094477525801844870),(1188,7932924206644854997131),(1190,549957784193497929607120731413282958934050),(1191,2170465435547780508135207559380998),(1192,2629947),(1194,1139543212648317130),(1195,73148682898672905106964619),(1196,118208171548814),(1197,118208171557017),(1198,963850593868234838),(1199,11843327642267988451354),(1200,968361341327933576),(1201,76168193357941247314985006),(1202,3481935),(1203,8412526041763293757582),(1204,3514703),(1205,3449143),(1206,1441222257086529583),(1207,37783396492986987569192977),(1208,3416379),(1209,37781108803955435071840270),(1210,1134987379708313724),(1212,139103523545288),(1213,3481903),(1214,122406174417886809864421391),(1215,886440030384621453999480692766),(1216,10671570967),(1217,111829881547431942942285874),(1218,3383607),(1219,8855279415932480438384),(1220,4612203964823819780118),(1221,11585266897062461849630),(1222,16980418780),(1223,1139536064883138775),(1224,3449175),(1225,14497259731),(1226,1058448728514551943),(1228,3547439),(1229,114857251103395480815124540),(1230,1139536064883155144),(1231,3416445),(1232,87421510426771),(1233,102815008759955),(1234,842260551895662682),(1235,1058448728581857446),(1236,842269348257251467),(1237,1062978718233223343),(1238,428),(1241,139104396017885),(1242,58830449360938),(1243,8389091360),(1244,1139547611096924190),(1245,3691397142),(1246,1896072624640409638),(1247,63225878470678),(1248,995395581529423926),(1249,8486484121853924925523),(1250,8670987648018593210537),(1251,16912957501),(1252,68722698223645),(1253,126456320278589),(1255,38690238436154151035953181),(1256,138554169442365),(1257,13208413754460270542886),(1258,968376734893408289),(1259,986403780672577695),(1260,121508115685522),(1261,7969804172997873025160),(1262,8633787858466026315806),(1263,79173226307600),(1264,842269899086766219),(1265,9150670557827942449320),(1266,1035930179480633371),(1267,3481969),(1268,138554573168812),(1269,777497073694674787718605955098),(1270,1441222252657115153),(1271,96218407903247),(1272,3383667),(1273,10604445729),(1274,76171219020309195453202601),(1275,136351858475181),(1276,1053962723422060682),(1277,846779546565034131),(1278,9335169526511208628397),(1279,10670497807),(1280,131949046661206),(1282,102816753819802),(1283,1396179110094872614),(1284,138546786869279),(1285,8633918497494601515146),(1286,8486322025807343861928),(1288,2028466290842674116885172300431366),(1289,886401642377635721902182555727),(1290,73148646149317537614151818),(1291,37781108803955435071840278),(1292,3416435),(1293,8634062633022300250250),(1295,38687840053155602192662542),(1296,13651153631026661179442),(1297,6862977020473640075402),(1298,891425031574052344718489354278),(1299,594280738806936846278479700010),(1300,8486322008206566809616),(1301,16175104212),(1302,14429388878),(1303,1932092624492707862),(1304,13208332681418425950255),(1305,16242229475),(1306,68727597850712),(1307,36574175471412439111032854),(1308,129207784136843),(1309,129207784259693),(1311,129207784038539),(1312,66528037625944),(1313,28723617905),(1314,1139543212648317098),(1315,188030850195478),(1316,1932092074401251350),(1317,1085494515534741673),(1318,3288653839),(1319,9335142501614775640217),(1320,563013732679901244),(1321,626471413245788026278073835696),(1322,26391433527334),(1323,2028466291749552967052931537059858),(1324,63779392733266),(1325,116009148301459),(1326,86441553801710807428620317),(1327,73450656103665879947215002),(1328,70377133269040),(1329,990912328639144083),(1331,8634112156672665083962),(1332,136123914096138964260731154650329780404230),(1333,96218677321870),(1334,73148646153823890047664332),(1335,8633913992245169840270),(1336,11585073225236054728730),(1337,9298244509318174343337),(1338,1103514963975757970),(1339,15089945614031377539106),(1340,8633913992795529773222),(1341,986391134678106271),(1342,1134973634403524686),(1343,1040428282691068039),(1344,73450877460084016599351430),(1345,1085463728806281351),(1346,131951059410991),(1347,14020088508102268911676),(1348,1657393389933256751),(1349,3449191),(1350,125359158419656),(1351,14631395471),(1352,1139544862251368668),(1353,986406526565638286),(1354,131953543487632),(1355,125358889951436),(1356,136904500256972),(1357,810742502202212376),(1358,1058448728514699406),(1359,87421510361227),(1360,15705137290),(1361,136905037275306),(1362,1769677),(1363,136353804820632),(1364,842269349062525062),(1365,11806758476523108302880),(1366,1094477526070542490),(1367,1802441),(1369,69519064483545852848431127),(1370,8855473083357954695207),(1371,8120565792),(1372,10604380193),(1373,1441220607819079727),(1374,12322906976431190171665),(1375,8486186851289478258712),(1376,579424854020289055635369484460),(1377,139104597270716),(1378,1855551774073806877),(1379,120410617782426),(1380,851278746468180106),(1381,5801393134317497642352485331558432),(1382,10551803340134145040406),(1383,1139544312495554773),(1385,15089999657227509891106),(1386,139104597278893),(1387,1053963273782313164),(1389,175930249314333),(1390,986391685037965471),(1391,343),(1392,8670992143371883397274),(1394,125358889861273),(1395,104576031414278396255133725),(1396,1139540460647653546),(1398,86445059002893715792052256),(1400,900821639964467334),(1401,8634058098081557733406),(1403,1058466323049701515),(1404,576519582283063310),(1405,4722776353871411855374),(1406,1504253408134668358),(1407,3209981194294905790490),(1408,1396163716932059167),(1409,4722722284834474082321),(1410,104576695564619044209549341),(1411,4722776342873476685846),(1412,3514711),(1413,16174530593),(1414,563016481593065532),(1415,576529479565672540),(1416,5234761759),(1417,1062978719844090060),(1418,1802329),(1419,8892389116445774422183),(1420,139104530301141),(1421,66528037167136),(1422,13208413748962376736809),(1423,1058449279075737739),(1424,1053937981860438159),(1425,4464621029226359152672),(1426,119859250946183),(1427,10671538191),(1429,11437508310083813433366),(1430,136905372762332),(1432,1135043461780512846),(1433,29922832695026112912244742),(1434,1026942225639629000),(1435,1441222252254461969),(1436,1139531116543705242),(1437,9298240006267967611082),(1438,100953940049993600305061902),(1439,9298240006267967471818),(1440,12322780866295170981919),(1442,792729753094414482),(1443,576524531696025650),(1444,8892357563211104788655),(1445,990912328102273183),(1446,10552519497137359413262),(1447,62129386684448),(1448,12765709898993713274909),(1449,1139543212648267957),(1450,9335169527061367455956),(1451,9335137998015148269772),(1452,108202661326189092844003375),(1453,491568),(1454,238047958712342),(1456,13429788193594314154028),(1457,9335169527061367455961),(1458,120954668654707),(1459,1139543212715114672),(1460,103375480398456633684475911),(1461,517282369375258677201055587897399556145186),(1462,596756014607177867081553363110),(1463,28455182449),(1465,138554572144701),(1466,222108463186019),(1467,1085496717980950733),(1468,13318999609771288756258),(1469,120409073901718),(1470,76473192009125538680750227),(1472,1089975025887764626),(1473,916148777717380262761916383282),(1474,8929066404872709161106),(1475,8929215044004330766538),(1476,1090000317138518221),(1477,247605539200129040543652315146),(1478,86441553801713007995387935),(1479,1441220607819079721),(1480,1139544862318362829),(1481,1657393389933232205),(1482,132506453770455),(1483,12618090908207934595091),(1484,175930249535520),(1485,14955417426364607916704153666395979791),(1486,9335169527061300076717),(1487,1139547609687875765),(1488,8929070911221921120426),(1490,8117553796212002873523),(1491,563012083009732650),(1492,1338782651207984607975840436797446),(1493,13355924648406880313355),(1494,1441214007192444960),(1495,626472622208523650349258932396),(1496,12618090910408166268950),(1497,12618090910408166268998),(1498,4612231017210124402720),(1499,100615985512595),(1500,481935743771099215),(1501,102816485294234),(1502,1139544312226742453),(1503,819754099772031030),(1504,1049465718582927530),(1505,463919145969901590),(1506,1058449279075868826),(1507,517964540790104090),(1508,1085463729074856075),(1509,8486322025257252274310),(1510,139102986346675),(1511,120960977551507),(1512,355810211233259542),(1513,1058470171877130378),(1514,1094478076094660755),(1515,981886983951605787),(1516,103367400792108542871592982),(1517,1040428282691272873),(1518,103366643761299),(1519,10551947455322220896270),(1520,9335079442422691332250),(1521,86869807702046),(1522,13651113095330338922551),(1523,1103514961828012178),(1525,9335151511563211866284),(1526,9335169526511208620205),(1527,96218677100583),(1528,1080950775276232734),(1529,1950085030084952078),(1530,138551150141612),(1531,463901001410535438),(1532,98416425255046),(1533,120410952949907),(1534,8929066404873044705419),(1535,788210208669253766),(1536,38687803159658657807998990),(1537,424),(1538,1135039063399309484),(1539,118210050646163),(1540,1053941280395296874),(1541,8670811983992216232071),(1544,62126433886240),(1545,111829918476942290041921591),(1546,846820508149126328786988228630),(1547,29058531360),(1548,175925887369248),(1549,1396179110363324454),(1550,1103514964244193426),(1551,8486213898727913283599),(1552,76171182131347188388020378),(1553,104576695600647841765384221),(1554,359),(1555,139103053611036),(1556,8929210537655118545042),(1557,17594266632214),(1558,963870386017198219),(1559,8043496572600890507354),(1560,119852807495697),(1561,68727597850717),(1562,846820508149126327687409426454),(1563,13651113095330943262770),(1564,129207784546474),(1565,86871082655759),(1566,1504258906229694478),(1567,1139532215182671905),(1568,12617969311018801094687),(1569,102265185222683),(1570,1080966175754420251),(1571,139104597401805),(1572,708171223601909578369843642400),(1574,103372086837060417840930838),(1575,10551893420373096783894),(1577,54408008319308528850780190),(1578,837768498281513018),(1579,96217938968711),(1580,96217938993287),(1581,120407194804371),(1583,1062978719843836079),(1584,12618117929805699014681),(1585,8634112154473641828406),(1586,133055739748507),(1587,810742502202261534),(1588,9335142475223409205418),(1589,9335169527061367193780),(1591,9298244509318241452204),(1593,842260551761551502),(1594,815247750492995727),(1595,8670996655217579475082),(1596,102816753819818),(1597,101716571013289),(1598,842269349196808334),(1600,819741997224288271),(1601,33067857343278268256500813882572209388418291269666),(1602,37783396502000237560561704),(1604,65289927305007554123473030),(1605,4722776328030002585614),(1606,69519950030899164897984651),(1607,711652309847171095),(1608,788217355763310608),(1609,986391685037899935),(1610,4612167953620597465117),(1612,5234991163),(1613,9298248963432396005392),(1614,103366643671179),(1615,138553096601812),(1616,55011438031267439006965786),(1617,91277847448039477437923375),(1618,8670987648018593210506),(1621,128657558593683),(1622,138553297944777),(1623,16913219785),(1624,1080994218401956011),(1625,8855274888140710928435),(1626,1058470170803470504),(1627,761945),(1628,130872086713497819736834095),(1629,792729753027223687),(1630,32438747373585),(1631,125358889443473),(1632,15302557841),(1633,96768768532615),(1636,13577348635934797389872),(1637,4722848401019082498074),(1638,32989308600346),(1639,96768768688143),(1640,1139547610761617589),(1641,1139544862318485692),(1642,16175096020),(1643,12765628834750780792858),(1644,96768433111086),(1645,1010267275345448851108805279782),(1646,487304290122605574901487157182466651111458),(1647,8633850939650893553807),(1649,9150548930945954291766),(1650,74959009283906837427200087),(1651,623996742093032377855321178280),(1652,16107872400),(1653,9298212975317508284491),(1654,96768768655499),(1655,65288783417697960520188038),(1656,132501754732559),(1657,128104850071694),(1658,15235178663),(1659,842260551895662620),(1660,842269899086880907),(1661,1139543759182487725),(1662,1053921485226065969),(1663,626472622208528145703354466485),(1664,716156463526002742),(1665,87421443252359),(1666,1090001416650145997),(1667,12322888959833657450535),(1668,1630431714076123171),(1669,13208386729564038815782),(1670,1089987120515678387),(1671,995412625906122888),(1672,96768767614991),(1673,93469629595694),(1674,14631395466),(1675,16175112368),(1676,1135033558256771143),(1677,614091105974070521880817033383),(1678,9298276032309361516649),(1679,100615985512601),(1680,6752296548333794738314),(1681,96217938968721),(1682,114852565094406981922807837),(1683,8671010148973494280327),(1685,9150639029324163661929),(1686,7583686688),(1687,1116991675178483832),(1688,1053962721878532243),(1689,13355924648408021327914),(1690,126458133012614),(1691,1058449279075877039),(1692,1058442681200779430),(1693,4612208486017445126173),(1694,711653962940539014),(1695,100953940049925980071518222),(1696,7505115550092362196674147212738590),(1697,139104060399804),(1698,103366957998188231465033759),(1699,76171477310752275358351477),(1700,124806650757288),(1701,8412557571359201657000),(1702,1026919682631073959),(1703,9298249016208954138736),(1704,1080990361923018823),(1705,9150404784419448447030),(1706,1135007722015465502),(1708,500184299868763656465291255862),(1709,14020088508102268911645),(1711,1026919682631098536),(1712,68916815309192502525018267),(1713,132505983983792),(1714,15235211379),(1715,85222285762590),(1716,1139544312562671785),(1717,58829979639878),(1719,626472622208523650349258932401),(1720,1080983764852793371),(1721,120410617364555),(1722,8080516174183870578843),(1723,1035914781552861214),(1724,1396179110363324438),(1725,8375664084311025746090),(1726,1139513522210095258),(1727,2312442300355490579888528234397719),(1728,98967590600782),(1729,1035927975088218151),(1730,8634112174271494742030),(1731,2312442301262406305528384630046738),(1732,8486484121854260568154),(1734,70729023428980979902242951),(1735,487322567697236210098364656279447784841295),(1736,684613669787197518),(1737,10551893412126692392977),(1738,7896044219949998620695),(1739,963870386016215063),(1740,1504245710949048351),(1741,810742502202146832),(1742,1035926881885814886),(1743,9150620988537844391975),(1744,1094476967924981783),(1746,1396163716931960863),(1747,119852002402331),(1748,95662813470735),(1749,1139535512979595432),(1750,15053083657681976754216),(1751,777516413555760094553181634604),(1752,10551803340134145040398),(1753,1693423836756484184),(1754,11275460745),(1755,1441218404366417937),(1756,7343088965789655503642497999257626),(1757,11807051242930184871984),(1758,1085492869220458707),(1759,1035914785915191329),(1760,183632065585222),(1761,335),(1762,1711436585126035516),(1764,238047958810662),(1767,1058470171944280203),(1768,9335137998015349260457),(1769,10847144907794660253719),(1770,8043744286519219970071),(1771,54408008319311277428695055),(1772,1058442681200525451),(1773,1914089222441812010),(1774,824255500577259655),(1775,886440030384621484789832400926),(1776,589390329183402363656569190938310137233422),(1777,9335137998015349252265),(1778,7505105637502890508614596360028190),(1779,119857371897991),(1780,14905446625006609326090),(1782,1288114707659669518),(1784,9335174029561348718773),(1785,8855085735304879267855),(1786,131957302050988),(1787,576477796478664718),(1788,8855504630003004965036),(1790,10671538203),(1791,13208332681419566997542),(1792,10884029392041627942946),(1793,1080947483117223969),(1794,125359090770065),(1795,98967590600732),(1796,1080962878159519856),(1797,111829881506892948957519927),(1798,108203104088588605979025455),(1799,931005871798895159291025457210),(1800,8855491099955487432747),(1801,708177872841491411418101317646),(1802,837756396002205711),(1803,1080943080641011759),(1804,9150269673679834308631),(1805,8486322015906839584791),(1806,119857371111451),(1807,1135039063197065294),(1808,576517382991372302),(1809,62126366629905),(1810,129758144315435),(1811,9298212957725321977899),(1812,1139531664017686696),(1813,86871284777103),(1814,8043600154838469697559),(1815,981886983951990811),(1816,120407194738827),(1817,100615985438855),(1818,120408805466259),(1819,71032878224385271357874344),(1820,824252750724522122),(1821,819705163584626715),(1822,9298217461878128738458),(1823,911198831170329092483483123760),(1824,931005871429635986757021212702),(1825,626472622208523642102921724048),(1826,73450914353572713774268550),(1827,9150666042131673710736),(1829,981886981737521210),(1830,1080950781651591198),(1831,1080950779504091151),(1832,21475328032),(1833,1080950782188978209),(1834,125359023661201),(1835,4722848400468722704410),(1836,1035947767908229147),(1837,842273747645841542),(1838,8486466127797655748697),(1839,247610677356250354299502420008),(1840,940900323176809818114901901370),(1842,7969961829224554872966),(1843,1085468127255666827),(1844,9298240006262598221958),(1845,4868347801425356497520979045900320),(1846,12483747926),(1847,626468388938715869480406302854),(1849,517946396431958042),(1850,842257802512646278),(1851,9150427321111833264248),(1853,203417369329699),(1854,1085468127255675049),(1855,76473450479738993235148974),(1856,109412029908202684592807978),(1857,131951999451169),(1858,886401642377635721902182293551),(1859,71032878246906568029356166),(1860,7505090788874315469965556129333298),(1861,1657395039200706607),(1862,916113412467674390415538610231),(1863,9335137998015148032176),(1864,806231754809622662),(1865,9298194903193631940710),(1866,12765664862997775466522),(1867,842273747041992855),(1869,1139543207480066078),(1870,990912328974688403),(1871,138553900974141),(1872,9150638968851158327395),(1873,4612231017210392608797),(1874,121510666264714),(1875,7505070978810781671668024774901776),(1876,7505070978810781734718419558088734),(1877,1080959577745260576),(1878,11806997197535364636704),(1879,1116979579208007713),(1880,13577857559735456055400),(1881,8892172917275381571719),(1882,657601420891267103),(1883,108203325476538537428508710),(1884,14315231909132372639788),(1885,1139547610761887961),(1887,15503671382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8a001c003082d 0x1f8a151c041010a 0x25b220bc7fb0e52 0x10458145cf8082) (w 0x6740cc89028bdf 0x34ac47145f78336 0x10342e3868e8bf3 0xcec18c46198082)) (q (w 0x15b45874625827a 0x128a2b6c041097a 0x5d21dfc13b077e 0x295c1f74175826e) (w 0x1a3e1448d388c6f 0x3d2363c0f7035d 0x1dc6c140f58082 0x37cc44b46f59452))) (q (q (w 0x107e20f83028df7 0xc0a2fdc5fb0605 0x178418142b38566 0x170e2e183028bc3) (w 0xc0a2f5c5a10bd5 0x168427546fd928e 0x16f62de830289d7 0xd9a2dfc5bf0605)) (q (w 0x168415f43678082 0x10a62d08428857f 0x18322efc5df0605 0x104307460d8082) (w 0x182602086088c1f 0xc0a305c0410c15 0x1684213441d883a 0x108e2118302884f)))) (q (q (q (w 0xc0a2e0c5c10605 0x1042ca45bb8b76 0x164602085908b2b 0x18822c9c0410b25) (w 0x10431146218082 0x180e2d086028c47 0xaf215bc2b70605 0xae418142bd8b42)) (q (w 0x165e02085968573 0x28ca389c5a114e9 0x168439947238b42 0x1c3e020870e8e4b) (w 0xc0a399cb190605 0x16845aa4759959e 0x1dd602089ce8ebf 0x29b23c6c041124d))) (q (q (w 0x16845c3479b8b42 0x1f562d08b888f63 0x2d8a3b4c0410ed1 0x132418147f78b42) (w 0x205e0208a1e8993 0x3192412c5a117f9 0x1ce418148478b42 0x212e0208af88e73)) (q (w 0xc0a1acc04106b1 0x16845ce485f97aa 0x221e2d08c9a90eb 0x351a444c5a11a9d) (w 0x168463548998b42 0x22ae2d08bae914b 0xc0a456c5a11add 0x10435848bb9b42))))) (q (q (q (q (w 0x23360208afa8d63 0x10d2467c5a1121d 0x1046d944358082 0x239602089ec91bb) (w 0x383a475c041166d 0x1042ee48f18082 0x1d862d087608bbb 0x390a231c5a108c5)) (q (w 0x168467f48f38b42 0x18f62d0863c91ef 0x2c1a481c5a11899 0x168468249058082) (w 0x132e2d084ca921f 0x2aaa34bc0410d2d 0x297c18149158082 0x247e2d08b809237))) (q (q (w 0xc0a203c041080d 0x168459849219502 0x1b762d086dc924f 0xc0a11ec0410479) (w 0x1684115493b955a 0x24fe2d08a148457 0x37824a3c5a11741 0x10427f494b8082)) (q (w 0x1aae355830289ff 0x7aa4a9c5a117cd 0x10460041eb8082 0x207e020881e92db) (w 0x322a1c3c041070d 0x1041f549778082 0x19ee020867a87d7 0x255a415c5a11055)))) (q (q (q (w 0x1043a849578b42 0x16162d085848ea3 0x2e0a4cbc0411bed 0x16845c249af8b42) (w 0x7a62d081e89363 0x1824e6c5a1149d 0x1045a340618b42 0x16d62da8302939f)) (q (w 0x30724f6c0411c41 0x16846344a038b42 0x28562d08c28941f 0x328250ec5a11d11) (w 0x35a41814a1f8082 0x16e602085b89467 0x395a397c0410e5d 0x1047204a3d8082))) (q (q (w 0x250e0208942949f 0x178a1a5c5a10695 0x1042b445e38b42 0x129602084a48ad3) (w 0x3aaa52bc0411995 0x1045304a5f8082 0x168402085ae94c3 0x22c62d088b08b5f)) (q (w 0xc0a30fc0410c3d 0x1044114a659c8a 0x29b60208e8a9047 0x4e22e9c0410ba5) (w 0x1042e641398082 0x1d9e2d087668b9b 0x175a53ac5a11a19 0x1042d145d78082)))))) (q (q (q (q (q (w 0x115602084548b47 0x33ea47fc04111fd 0x10411d4a818b42 0x14c602085308477) (w 0x1bc2020c0410639 0x2ef4181431d8b42 0x1ace35983028de3 0xc0a0a0c5a10281)) (q (w 0x24f443940c98192 0x168619c86348607 0x24f604981070301 0xcb24fac1b313e9) (w 0x11da42fc85f1552 0x64c31a4477897e 0x2ab60ca8ab69557 0x2ffc73b826f1922))) (q (q (w 0x33dc55485f3168a 0x2ac60a6893d0292 0x182a49ec93d1cea 0x301c49e4acf8b8e) (w 0x26a4048890a927b 0x242e558893d1292 0x2404882251795 0x1aec4c28d78844b)) (q (w 0x8bc5e6832a927b 0xfac42749498372 0x300c2728dda9353 0x2b4644988951563) (w 0x1c7c1f58d890a95 0x26641c44ad99806 0x2bae6e4838895c7 0x21ba4d4c9a910b5)))) (q (q (q (w 0x342a577c87106b2 0x38344264af58a3e 0x217257cc87110de 0xa9451e4afb937e) (w 0x11a4423840e947b 0x2c1e0998bc69607 0x263a587c67b00d9 0x2504431498f90ae)) (q (w 0x12dc2408861131e 0x1f0c43049418f7e 0x1f0c14f88628f87 0x11ac24181670326) (w 0x17cc43089410f7e 0x1e7431387788f87 0x250642b8193032a 0x2b944bc83e30fed))) (q (q (w 0x263e42b848f091a 0x9bc1418d6310b9 0x1aec430836706ae 0x217258cc79d0c22) (w 0x2c6454c83f50c86 0x263c3df894110ae 0x217258cc7c3004a 0x2ca619c8c110802)) (q (w 0x6040be808b0ead 0x348c0368b29109a 0x263c3238b190ef2 0x2c245d88941019a) (w 0x214c012846b135a 0x1e724a0c7bf0f86 0x1fdc1ab890f15ca 0x1f0c012885710c2))))) (q (q (q (q (w 0x3aea4c7c941098e 0x131c42b8a99121e 0x263a58cc7c31282 0x2b943ce87bf0326) (w 0x1f0c26387f7121e 0x1f0e58c88571282 0x1aec3df819315b5 0x37f45e349418c22)) (q (w 0x123c4a0879c931f 0x21824a0c7c310c6 0x1f0c4318941146a 0x13bc2ab47c388d6) (w 0x11a405c862889df 0x13341d483b3090a 0x2e607d88fb12f2 0x189a1d4c1930f7d))) (q (q (w 0xea43ce448590ae 0x1ff43bc43a9890a 0x2c1c2b943a98752 0x38946664485804a) (w 0x1ff6431884d13d6 0x32fa4a0c26f06c1 0x9bc5ad49eb90ae 0xea443183491633)) (q (w 0x15c54f4b298f7e 0x343c68080870142 0x39544f58c9f1c0a 0xea40c9879d10ae) (w 0x6543bc81890fc2 0x60202bcb290f7e 0x15c01f8db5022a 0x6243f081930f3a)))) (q (q (q (w 0x15e3df81950ef2 0x2861be84470769 0x121442c893110c1 0x2134418827709be) (w 0x4940a68269178e 0x9442e83b900be 0x100404f8db51a02 0x110421d80a11912)) (q (w 0x214c70284b707fa 0x215c0c487e11caa 0x1de401c803f00ae 0x1efc0c9879d032a) (w 0x4943ab87fc80bf 0x348c0be865f1062 0xf741f381170712 0xe402f84d1193e))) (q (q (w 0x1de472a8e050692 0x64c3ce8857032a 0x218c3df81890fc2 0x48c660405f8752) (w 0x381402b805f11f6 0x64c0ca879d0ef2 0xc2a02bc8570f7e 0x333c036405f85a6)) (q (w 0x2861998e50813f 0x2cea08ac5fd0c8d 0x45e20785fd0e46 0x48e12284df13f9) (w 0x1f5a1dac1bb0b6d 0x6ec2e843b98936 0x2b540dd88fa87bb 0xf760dc83dd0e4a))))))) (q (q (q (q (q (q (w 0x28aa220c4cf0705 0x16040dd862f0bbe 0x48e1ee812307ba 0x6ec09189b31659) (w 0xf76612850e8247 0x12166d28c1b0fc5 0x219224dc0eb1855 0x257a267c7c50b42)) (q (w 0x21c4099881f0672 0x17722c0c8b70fa2 0x9cc66e45df8672 0x6cc10b8a0c8e4b) (w 0x39642ef87ce8eaf 0x1ff6290878e8f3b 0x111c08e8af11a1d 0x62409582a2888f))) (q (q (w 0x24c61c7894e9063 0xb941ac829d054e 0x1f940e58d33163a 0x1fb43f889dd0ff2) (w 0x214454583890d5a 0x199a3f2cc030e3e 0x300c4b287e5010a 0x1f4441887f28fcb)) (q (w 0x2aac00247e58fca 0x1a2c19482150666 0x23f442182030cc6 0x2c9c5fb869704e2) (w 0xa6414e80cd10e2 0x72c17282e91836 0xe2435688c511b2 0x2c742ec82e4800b)))) (q (q (q (w 0x383427b81cb09ca 0xccc13983608bb3 0xa741538329129e 0xb94331c2030532) (w 0xda41c785d910ee 0x34cc28984f70416 0x1b142728e0d0396 0x214454583890d5a)) (q (w 0x199a2eccc030e3e 0x3346018965164e 0x524368495f9376 0x198c1988017029a) (w 0xa6446088830406 0xccc0af86348cc7 0x4942d4832b093a 0xa643318db91a66))) (q (q (w 0x17643ce895f10de 0x20c43f28005077a 0x1bfc1c486c50926 0x300c38f8d09107e) (w 0x2c744988358800b 0x16a627281cb1a66 0x198e1738dd305c9 0x1f323cec35d0afd)) (q (w 0x2f1a3f2c7a90326 0x1f946604831824a 0x24c626688838576 0x20d44d88b2102fd) (w 0x6b24afc14d104a 0x13340db84410b4a 0x366c0ca8e0693d7 0x347c15f895e93fb))))) (q (q (q (q (w 0x24c44d189eb029a 0x1654439495f93fa 0x18444dd872b054a 0x19642b0806d150a) (w 0x32a555cbeb0c5e 0xd540078aab019a 0x3c44ed817c86ab 0x17ac1aa89eb15ab)) (q (w 0xbfc0f883070752 0xfec02180b312be 0x27f40db8441091a 0x3762021c4cd1262) (w 0x2aac0f0c1e118ea 0x6d414b805f17d6 0x6d40f0405f8362 0xb645f58aab0362))) (q (q (w 0x6d414b805f19de 0xb74677405f8362 0x17a0f0c1b505ae 0xea407880cd07f6) (w 0x48407b81e101f2 0x6f4220848d0766 0xc144988043099a 0xecc09080f703c2)) (q (w 0x6f4220848d0762 0x17e4988043099a 0x6c402f83511939 0xecc09080f701e2) (w 0x10c0de8441091a 0x1b1a021c4cd1262 0x268c50780cb043a 0x6ba02fc1b90486)))) (q (q (q (w 0x16920f0c1b915aa 0x8f42e741f18016 0x22c40e288730386 0xa9415382e9148e) (w 0x2c2439d819d053a 0x26ec36286ad0e56 0xe2430889ad10a2 0x864134421d950a)) (q (w 0x91c10e806d0122 0x3e41d489f70c0a 0x3c02480cb019a 0x2cc02f81f103c2) (w 0x12341fd80b90766 0x6ec11884410742 0x133449880430372 0x30fa021cab9098e))) (q (q (w 0x1f5a02fc04307fa 0x298a059c78f032a 0x17f401240b98c56 0x80c5f782e48197) (w 0xa94428896b1ce6 0x7c62068bb883c3 0x43210cc14d1049 0x98c221410d8126)) (q (w 0x18d210ec14917ba 0x8c61318c730fca 0x8c4198829915d5 0x87419983511a9a) (w 0x70410c81a10292 0x17fc0b081d903be 0xa5c6d58a448463 0x271405c8c5e847b)))))) (q (q (q (q (q (w 0x11641f8888c848f 0x27c417385b1081a 0xd8435d89850db6 0x1d7a14bc06913ae) (w 0x1b641e682d506fa 0x91c27182970aa2 0xccc14c80c5047a 0x8640a48bdd0d3a)) (q (w 0x8f6047822304de 0x6940d38a7b1949 0x88c499810d047a 0x5842f88219134e) (w 0x1c1211ec2310bfe 0x91e0498c91155a 0x91c0a48e910661 0x24c10c826f04be))) (q (q (w 0x5dc32b8ce4848f 0x6d43c6832b0292 0x22ac2e282dd05a2 0x18d4199831d17d6) (w 0x1c241de880a82ef 0x5244d282979d2a 0x7c440942d1824a 0xac425b87091016)) (q (w 0x7c61a8832b1292 0x2aa2168c8d705a1 0x30c40bb42d58126 0x940098781073a) (w 0x24c27585ff0432 0x1e4a009c089011e 0x5dc0ca81971346 0x1e246048177873a)))) (q (q (q (w 0x13ac2ff8219004a 0xc1e044808f0126 0x212c3be81771b01 0x7c416a8013060e) (w 0x1a4275824704ce 0x24c1688089011e 0x4e2ff80250432 0xb440098cab0281)) (q (w 0x17fc01282190126 0x203c38188ac8027 0x146c147853e8283 0x3dc01a81b50576) (w 0x60419182d10282 0x13ac2ff821902fe 0x9bc3a3826b04da 0x17c411e801304d6))) (q (q (w 0x4e2ff80250462 0x1b20a0c1fb0a7d 0x29244d640138026 0x9416883e482ef) (w 0x24c13382230bfe 0x25bc64841f18122 0x7ee4d28cf712c6 0x17c41968bdd0112)) (q (w 0x7c4137825f0126 0x2f40be41f18026 0x7ea10cc3311362 0x17c404482190292) (w 0x4c133826f0bfe 0x268c15d41fb8126 0xccc0fd82d50c6a 0x38f20f8c08f03e2))))) (q (q (q (q (w 0xcfc41741fb8cc2 0x31bc5dd8e091812 0x7ee19981fb05a2 0x324c1968ca505a1) (w 0x146428b808903f6 0x23c04880930be2 0x94130826303b2 0x77600981f103ba)) (q (w 0x2c64134832302fd 0xb440bf41f18666 0x9ac67c81df03f7 0x68210ccb5b04de) (w 0x24cc58f821d021a 0x86401242318446 0x68210cc1f10462 0x1a0a10ec1df043a))) (q (q (w 0x2b7210ec21d029a 0xc9c4dd88bd0532 0xe1428d851d02c2 0x14fa11ec64b0bda) (w 0x117c1c2851b0b3a 0x338c4dd829915ba 0x944288991047a 0x8f407b81fa847b)) (q (w 0x6d411884eb004a 0x334136822104d6 0x1f320fdc21d0302 0x20bc4b3821d8692) (w 0x135c01a81ac847b 0x29ac28d82210302 0x7ec11e81d919e6 0x7c411884eb0432)))) (q (q (q (w 0x17c4009c01303ba 0x201a01ac06d0bfe 0x127a0ecc14b029e 0x18744e741dd897e) (w 0xa9420685dd178e 0x2a1c4cf883e83e3 0x2c4c3a888c683f7 0x14041bf84fd1122)) (q (w 0x2b743e342199166 0x1f34268835b15b6 0x6dc417838106fe 0xa6443681bb037a) (w 0x1ab436289bb1af2 0x36d44ed42318712 0x3ac3f7817d0302 0xc242708231019a))) (q (q (w 0x17d442b85f3004a 0x8c60db81bd0ae6 0x10c4d88cdf02fd 0xedc31a8c5309aa) (w 0x1bfc3f7849d0612 0x20fc092812b10da 0x22cc2068bc7160e 0x309c19984b7098e)) (q (w 0x6f4118862f131a 0x6ec28181b706f6 0x17cc01285730a02 0x131c4c6412b8bea) (w 0x37c5e188908463 0x4ac235848f0f52 0x17d46ce802510ae 0x6dc0de85f10be6)))))))) (q (q (q (q (q (q (q (w 0x874586412b8376 0x12dc09588d3047b 0x6f40dd81b7105e 0x6ec10e882e848f) (w 0x232a10ec1bd036e 0x234c5208361122e 0x6dc0dd84df1b3a 0x4ac1c486c5037a)) (q (w 0x20540e382ce84c3 0x2c6468b41c79102 0x98423881c71196 0x267c10e8dc50c46) (w 0x234c428883f1516 0x367425b882f0256 0x6f40db81bb09be 0x71e12385fb10ae))) (q (q (w 0x71c451823d081d 0x6dc417812b11a6 0x71e25b81bd0376 0xd46338b151881) (w 0x6f42068c1310da 0x112c30181bb036e 0x234a10ec2e10256 0x71c417812b16ca)) (q (w 0x8f60dd81b7037a 0x4ac4698b151481 0x6dc11e84df1b3a 0x8f60e381bd0376) (w 0xe2c4b28dc10f61 0x17fc6ce8c030432 0x6ec0db81bd0bf6 0x112c44881c70702)))) (q (q (q (w 0x2d2c394886c848f 0x30f41f68dd7076e 0x6dc0de82190716 0x224468b826f0376) (w 0x300c4b283890d8a 0xe142aa806c84c3 0xfbc1f6806900ee 0x1ec43cd83b70ab2)) (q (w 0x14041c0837f09fa 0x231a131c4df1122 0x22cc589821d157a 0x230c26f889904c6) (w 0x264439d896504c2 0xdfc27e88511806 0x6ec0db882f0256 0x1e1468b81c7037a))) (q (q (w 0x232c44885010802 0x91c42b844b047a 0x91e485806c843b 0x10449a8dd710da) (w 0x2c4c1db820307de 0xdfc27e8cb50ab2 0x215c20788910a02 0x6ec2fe8d9d0c02)) (q (w 0xe244cc81bd036e 0x375a020cc0312ca 0x22cc33385a9048e 0xa741528ad710da) (w 0x29642d684050162 0x259402088c709ca 0x300c545873b0e3a 0x367444c8851107e))))) (q (q (q (q (w 0x18042fe840f10ae 0x9bc448821d1146 0x8f44658d170802 0x6ec0db81bd038e) (w 0x234c44084f306fe 0x1403640418256 0x4cc42b886d1216 0x335c30085fd0fde)) (q (w 0x103437f88a315ce 0x309c0958bb9107e 0x22cc4c684b706f6 0x224446380410462) (w 0x4ae13b8b5a800b 0xdfc27e8b130009 0x1602082310a02 0x103c32782191b39))) (q (q (w 0x8c40db81bd0376 0x1600284df0082 0x189a020c5631561 0x37b46b34133800a) (w 0x183a0dbc069019a 0x34b443941bb8dda 0x71e6228c2a837b 0x1fd210cca2905d1)) (q (w 0xa94510421d9a5a 0xe2437a8bf28463 0x141c1423d94aa 0x98e002897884c3) (w 0x11f2134c0051339 0x1454b426d800a 0xb560028a2a85a3 0x2b92183c0051531)))) (q (q (q (w 0x140084309800a 0x36002800c8023 0x2d5a1aac0050fbd 0x145ca437b800a) (w 0xdfe002881a86fb 0x33021c0c00517c1 0x1463b4383800a 0xec60028b348753)) (q (w 0x346a1d9c0051a95 0x144674441800a 0x12360028e0488fb 0x357a268c0051ac1) (w 0x1448d44d5800a 0x13f60028a8c89e7 0x259a1fcc00507f1 0x147474501800a))) (q (q (w 0x122e002848a8a07 0x26ca28bc0050ba1 0x142594519800a 0x146e0028ac08967) (w 0x2db229fc0051a99 0x140f44551800a 0x155600289cc83d3 0x227a2acc0051b79)) (q (w 0x1447d45a5800a 0x17460028b488b53 0x294a253c005094d 0x1424b45eb800a) (w 0x17b60028b2c892f 0x11230ec0051ca9 0x141f04045800a 0x16de00285b687c3)))))) (q (q (q (q (q (w 0xba2002c00506a5 0x27d429e435381be 0xccc30a832a8c4f 0x7ac4808acc8c2b) (w 0xfc2327c18901d6 0x27455c43f18c6e 0x26b44b483ec8c6f 0xda643d836b06d2)) (q (w 0x394413783330a05 0x370c1f9436b86ce 0x131c2e084ae8cc3 0xd9c4f781728d8f) (w 0x5c236dc6c50cee 0x3942376c07b0276 0xd9a37ac16f1202 0xca2381c1711202))) (q (q (w 0x2ffc6d4445188a2 0x1e16034880b0d72 0xafa3cdcc1f1b05 0x2eec28047a9979a) (w 0x1ec61118a9d18fa 0x36920d9c1b31c6d 0x64c40f47c78d5a 0x1f7e0cb88e48f9b)) (q (w 0x1f964778b9910e5 0x19123f7cd2d112d 0x1f61b4808300fa 0x80c187832910e5) (w 0xb14421807d04b6 0xb9455b82990152 0x217455a88ed05d2 0x1fbc69688c91042)))) (q (q (q (w 0x300c4bd885112d6 0x1f1a03ec6350666 0x14e41c4874704a2 0xe8c304408381d6) (w 0x2912292c5250a1a 0x154c3af47ef844e 0x183e28f860e8aa7 0x128c0258afd0d91)) (q (w 0x11b450888cd093a 0x1b261b4840d08e2 0xfcc25187310df1 0x11e61b48a1108f2) (w 0x6640cf8dff1031 0x1a409287b08947 0x5ba37cc4db0c0e 0x3662338c2e70ce2))) (q (q (w 0xc0c31a47319b86 0x19741278db08ebf 0x1fd44d682db199a 0x3a0c18187d310e6) (w 0x203e741875e85b7 0x71a0a5c1530296 0x22a43fa80eb1d06 0x52c36c41c7881e)) (q (w 0x316c3d748138846 0xcec31a87d30326 0x71c439881311de 0x16d20e3c5fb10ba) (w 0x71c00586fd15c2 0x3c0a58423096a 0x204c26f84ec9027 0x2c0e386fd0b6a))))) (q (q (q (q (w 0x71e211814b001e 0x1ac2297c7190a5d 0xa644398303188a 0x195a38cc14b1a3e) (w 0x3a0c50b46578016 0x204e3fa82990fa6 0x3ac409813311dd 0x2dc32b8d230fea)) (q (w 0x21cc005800f17f2 0xaf416581b510ba 0x3a0c6274657838e 0x52c0be87f501d6) (w 0x225c005800f17f2 0x195c03689ad0cba 0x195e454871910ba 0x71c43985c915f5))) (q (q (w 0x23b232bc6571152 0x1f4c47785f50542 0x21cc25784b70db2 0x195c0e380c50296) (w 0x2a4c06b87f48543 0xfcc1d580690f5e 0xb442348385073e 0x2b1c25a83b705ce)) (q (w 0x52c44b800b0bfa 0x21444b4896b10ba 0x180415e82cb135a 0x2fe405b82990542) (w 0x71c062800b001e 0x21444b58b008543 0xb2e0be8e82857b 0x184403e86bb161d)))) (q (q (q (w 0x3c2fe89f90596 0x2c5fc814b0be6 0xa84062800f056a 0x195e07585388757) (w 0x1c660e38641128d 0x195e3fa8e4f0cad 0xb2c15a82b10e31 0x2c0078bf90542)) (q (w 0x5f432b47198296 0xb2c38c822300da 0xad442e800b17f2 0x52c062800f13f2) (w 0xa861d588a90542 0xb2e2fa888911d9 0xeae4718ae31289 0x19040a582a10655))) (q (q (w 0x1ebc0c987d28543 0x195c4d18e828caf 0x139447142a18542 0x204e150880e8e33) (w 0x204a0a5c14b1342 0x2fec45448159c6a 0x52c40a8afb0b92 0x204c0e382a110e6)) (q (w 0x71e49e881e8297 0xa864d6896907e1 0x138424188a9164e 0x28c25b84bb112e) (w 0x3c445c88c91042 0x11a225dc7d30296 0x120c4b08c89075a 0x236c5938c3c875b))))))) (q (q (q (q (q (q (w 0x2c1c4d6896909be 0x22e444b83ad1152 0x21cc06180b501e2 0x1f4c0a5800b130e) (w 0x306a25dc4bb1342 0x1f343e94813956a 0x184435d84bb0f5e 0x206e300885c902b)) (q (w 0xcaa417c1cb06a5 0x205443981490c82 0x524007800b1d22 0x1ebc0c9881510e6) (w 0x1b225dc7d30976 0x35c461548158a42 0x3a0c0a584bb0fea 0x3a9408b484b8976))) (q (q (w 0x238c099800f091a 0x22e409988ef08ee 0x18e40a58d710fa6 0x1fd442580eb1152) (w 0x25da08bc8970976 0x45c3c5818700ea 0x52c3e988b9112e 0x206c08bc4bb0fea)) (q (w 0x10341658d3a9037 0x22e4477881b1152 0x21740a587f50fa6 0x203a165c4bb022e) (w 0x6440a480f8976 0x1ebc099878b101e 0x217474187f501b2 0x30ac16584bb022e)))) (q (q (q (w 0x3a0c0a587f51ae2 0x45c42e80c70976 0xab2165c5fb018f 0xb141a286bb11d6) (w 0x193c33886f50cda 0x208442e80eb14ba 0x1e2c16581871192 0x1f4c45c80a30266)) (q (w 0x28040a587f51ae2 0x2b120c3c4bb018e 0x23b40c388ef0c22 0x15cc25d87d30fea) (w 0x18e46154187818e 0x61c72982cb10ba 0x12ec0a587f51ae2 0x61e1b4894e8297))) (q (q (w 0x1a165c3690ea5 0xda4328400786d2 0x19461b486528c9f 0x1b3a1bac36906e9) (w 0xda4322465386d2 0x19261b486488c8b 0x1dda338c36916d5 0xda442446cf86d2)) (q (w 0xb3e1b482ce8ea7 0x712108c3690421 0xda44be41c586d2 0x1a461b486908eef) (w 0x2e6a3ccc3690f31 0xda409f480f86d2 0x50e1b48142827f 0x29a240ac3691295))))) (q (q (q (q (w 0xda42e9481b86d2 0x4e61b481388ba7 0x2ea22e6c3690b99 0xda4037484986d2) (w 0x8ee1b4823a80df 0x116a22bc36908ad 0x2d741c4436986d2 0x21740368ab508b7)) (q (w 0x215e30886ba9097 0x2f5a436c1950fa5 0x363453c487b82ca 0x15e62be85789103) (w 0x4a2becb170d1d 0xc4c12b40139216 0x1a3e137876a8627 0x842444c2a705d5))) (q (q (w 0xef46998549046e 0x8de13a875a8423 0x28ba3adcc251a15 0x1e344dd89ad0b4e) (w 0x2cac30645a781be 0x22660a689c69123 0x63428f861b0f69 0x2d6c20b8eaf1b7e)) (q (w 0x1d2439586bb06ce 0x3774036461b8c22 0x186e30d826f04ee 0x1e7a44fce4d082d) (w 0x1b7e43287e30dbe 0x24722f1c5e30fd1 0x1d9465248a3811a 0x262c3f548ad8012)))) (q (q (q (w 0x38a402f8b4d0fc6 0xe2432f86770532 0x6145a681469167 0x19dc45982f905f6) (w 0x6145a648b38712 0x21ba44fc2fb113e 0x20dc6f288650d6a 0x25a41c486771c26)) (q (w 0x214439d875d135a 0x227c17c82991572 0x234034800d1166 0x18040ff85f50126) (w 0x241d4821b0406 0xe2433b86110d76 0x22b401681db0bfe 0x14e406c876c8d6b))) (q (q (w 0x229c3a381470506 0x6d416082ff030a 0x1a41c486770d6a 0x18040ff8093011a) (w 0x22b4005802d03b6 0x21bc6ca8bd881b3 0x2b2c5cc886910ca 0x26b435d86771612)) (q (w 0x6140ff86110712 0x18040da82c105fe 0x2d346aa862085ff 0x18443aa8e13138e) (w 0x158455c83890cee 0x36406e82ff13c6 0x1c8c2fa83a904be 0x1a40ed800b0012)))))) (q (q (q (q (q (w 0x22b42ff8093011a 0x109a06cc5fb005a 0x27940b842ff99d2 0xea61f98d770716) (w 0x21943f38db10f89 0x55c50a83b70752 0x26b433b89691572 0x3640ff800b0712)) (q (w 0x24c2fd85ff0c02 0x320abc069011a 0x3acc73e855108a2 0x35941b843a983b6) (w 0x17ec63d800d0486 0x23401683a9152a 0x76c0ab822304ce 0x131c5d288f287e7))) (q (q (w 0x1c8c300837105fe 0xfcc2ff82f90bea 0x17ec13383a9152a 0x23406c81570446) (w 0x3660ed800b005a 0x9ac16081f70a01 0x1d2430d876082af 0x17fc2fd81f78c22)) (q (w 0xb4c16b8ac30c02 0x2a5469182fb05fa 0x2c0048a2302ae 0x7da133c1db04d6) (w 0x1d9c166861d1586 0xbe42fa86010bf6 0x2a5469182670bfe 0x24cc0048a2302ae)))) (q (q (q (w 0x76c06c826b0016 0xdc01c8aa684cf 0x2a542c583770736 0x2c0048a2302ae) (w 0x1d942fa85ff04d6 0x76c06c89330c02 0x136417a42c184ce 0x117c20687691b2a)) (q (w 0xe1471f8c4915da 0x1cac33b8b090e02 0x18441c489ad006e 0x98c49885610076) (w 0x4cc714862f096e 0x1d9c16681ff0582 0xbe42fa86010bf6 0x2a5469181b504de))) (q (q (w 0x2c0048a2302ae 0x24cc13385ff04d6 0x1d1a01dc1db01b2 0x17ec0fb83cb1262) (w 0xec17d82fd0c02 0x9bc54a8d230bfe 0x24511815704d6 0x2c0ed80d91266)) (q (w 0x9ac2cd86f28077 0xec2fd85ff0e46 0x11a0fbc1db01b2 0xfec1cd8037094e) (w 0x18042ff88a3036a 0x24511815703ee 0x76c06c89330016 0x2e5c40740378076))))) (q (q (q (q (w 0x9aa01dcbd90716 0x27cc0ed80d90ad2 0xde01b80fd020a 0x2eaa023cc4505b5) (w 0x14418c40d98782 0x2bfc75f40fd862e 0x7de322864c82af 0x2f6211dc23b1561)) (q (w 0x7041ac4267819a 0xb361c586608583 0xb4e3d78d5118c1 0x16b216bccb310b9) (w 0x254472842db8a0e 0x29dc32942fb94e2 0xaac1628e5085fb 0x814104879885ff))) (q (q (w 0xe2432f8319199a 0x1e440c887d88633 0x2c3425f856e86ef 0x6443c743858c0a) (w 0x192436941918fae 0x1f642b787d28737 0x9c24189da8753 0x4821e5c10702fa)) (q (w 0x9c08383cb0906 0x5f21e5c1070302 0x41c23484e1108e 0xec41f384ee87e7) (w 0xf6a1d8c2d108fe 0xdf454282570406 0x1a41c489990762 0x180427f43b185a2)))) (q (q (q (w 0x2dec049806d00d2 0x41c27e837d150a 0xec41c4899908fe 0xc41f9809300da) (w 0x1e1a1bec5fd0116 0x1df43c087890bb2 0xdf4300819700ae 0x59c1f984810762)) (q (w 0x22c049803100da 0x41c0c085fd0796 0xdf655c8107881e 0x41c1be803913e5) (w 0x41e08389f286fb 0x48408d89d909c1 0x2c08380ff0906 0x2c340c840ff86fa))) (q (q (w 0x103c1c185f306ee 0x59c27084b70986 0x41c23d8882820f 0x271c0be80fb0db2) (w 0x177c20741078db2 0x18040ec870500ae 0x3fc0838125029e 0x177c02b410797f6)) (q (w 0x53c30081d90e0a 0x107c5fd80ff024a 0x64c28a4107820e 0x4865fd80ff0e0a) (w 0x4844ad8e310575 0x1772083c3cf020e 0x68c5e94121938e 0x2d41d64191834e))))))))) (q (q (q (q (q (q (q (q (w 0x5f402c815b0186 0x3fc15d80fb12b2 0x6c41854377820e 0x106c08e803f0c02) (w 0xe0c644843f0872 0x120c2f980ff07fa 0x64c703403f81f6 0x3fc0d881af035a)) (q (w 0x3ec081818081f7 0x40c20d8e6481f7 0x24dc2ad8c088207 0x25d4374827713d2) (w 0x201c0d881af035a 0x1b408181a70346 0x122c07d8069011e 0xff420080ff0706))) (q (q (w 0xfdc68a82d102ce 0x3ee1bb8107007e 0x348c37385fd1919 0x1f4a081c601010e) (w 0x59c20081930256 0xfdc168848b138e 0xddc07d810300da 0x3ec4c98c8881f7)) (q (w 0xfdc1fe838305a2 0x27cc07dc37701fe 0x47650487fa8207 0x1f8a095ce1d0bb9) (w 0x4ac185c7c10312 0x3244e3860100ae 0x3ec08381030266 0x29605288f48207)))) (q (q (q (w 0x2ae2083c1170dd1 0xea207dc0fb0206 0xa3c03641038312 0xa3e1fb82d0822f) (w 0x182a1bbc39f1605 0x4cc55c437d8c3e 0x17cc1d4439f93e6 0x2c2c1fe834b0312)) (q (w 0x120c270840f1572 0x2a6a1a5c39f13e6 0x6b40d7819712b2 0x242c00a80970362) (w 0x3fc07d834b180e 0x275401f834a81ff 0xfe07f834b01f6 0x16c08489b1081d))) (q (q (w 0xfc0a6817f02fa 0xfe07d834b180e 0x3ee22a89bd10a1 0xd6207fc1371855) (w 0x26d200fc01d003e 0x1b2029c05100a6 0x31f40364109842e 0x85e54e806c835b)) (q (w 0x1b21a5cbb11179 0x240437c439f922a 0x1b21d6c06d0cf6 0x38ec61543b18f62) (w 0x224422e43cb90a6 0xf6e484896b1322 0x1faa1f3c1c105d1 0x1fa43f887e70ed2))))) (q (q (q (q (w 0x106e06f8bc287e7 0xd2a213c64b1829 0x1e1a1a5c99107b6 0x1d5a1edc859108a) (w 0xa642d742898512 0xb5c50e44398b8a 0x1c5a21fc83f1432 0x10340f744518c8a)) (q (w 0x27743f587fb0fe6 0x2e3443c41ef8fd2 0x1efa22ac8bf10c6 0x96a23dc8531846) (w 0x77223fc19b0332 0x10343ba415d82ba 0x136630388388903 0x2982277c2870365))) (q (q (w 0x380433144ff8bae 0x15464db87fa8a2b 0x13a627486510e19 0x3afa2adc9c70c69) (w 0x12343bd456f89b2 0x21ec48386e10c72 0x19742ff884d0a32 0x271c7304519935a)) (q (w 0x20fc4cf851910f2 0xdac2b7451990ee 0x1bfc32e85ff027a 0x184441f89ad0d76) (w 0x594585855b0a32 0x7ac3df451989be 0xe24362887c8adf 0x364a28cc1650a32)))) (q (q (q (w 0x162e35d877b0cda 0x175e36e837b0a2d 0x17661c486c506d5 0xcdc0f3820f1035) (w 0x2adc7398c1b01ce 0x213c482894305f6 0x2194717889b112a 0x1ab40b2888f1012)) (q (w 0x14642ff85d90712 0x21dc51a8878841f 0x2d445c687c08bbf 0x7fc206845508f6) (w 0x26b437f865d0bfa 0x137c10785ff107e 0x83c28c888c841f 0x83c28c8b10841f))) (q (q (w 0x1156348864c841f 0xcdc19a804d0502 0x1eec3a38943120a 0x218447682a50d62) (w 0x11ee09e88d11052 0x241a28cc2811035 0x30aa30dc1330c72 0x1a441ca81110932)) (q (w 0x1b54295858f0596 0x15b430581ab0c9a 0x177c2e3834315a6 0x1dec376861b10f2) (w 0x25a413e82810e92 0x184431a81350cba 0x213443989ad156e 0x21ac402886510ee)))))) (q (q (q (q (q (w 0x217416b8156872b 0x83c2ff8395027a 0xcdc28c41578a0a 0x18d43b98783156e) (w 0x18e42b742d78b12 0x146455b44998266 0xcec431882d11aa 0xe144314519866e)) (q (w 0xb5c24c85190bba 0x2414362807b0102 0x55c48c83891286 0x17fc1ca813d08f6) (w 0xbea0abc505041e 0x4f40ab884f1932 0x83c28285ff072a 0x38b40998780827b))) (q (q (w 0x2e646bc8135117e 0x1b1435685ff10a6 0x4f443488b90712 0x83c164413d841e) (w 0x3ac4df4157827a 0x193c1c68bb2841f 0xefc273870b0596 0xe1c30c856d02ea)) (q (w 0x19dc58487010b8e 0x4cc1c489ad10f2 0x219443b877b0f3e 0x26fc206886b100a) (w 0x12ac075818d031e 0x26fc43442c9807e 0x17fc02b80eb0592 0xfc255850502ae)))) (q (q (q (w 0x1efa09ec4df027a 0x10f41c041578b42 0x140c49182610bd6 0x210448642618996) (w 0x267c35d86210c46 0x1a32164c66f0cda 0x374462a42d78c9e 0xffc1348b530522)) (q (w 0x378c6974269876a 0x1d0c19a86348523 0x20fc13e82811432 0x218447682a50e8e) (w 0x23d21c0c8d11052 0xa0428a4395936e 0x96a1dfc337066a 0x206a21ec1d300a2))) (q (q (w 0x9f4140807b0102 0x262203dc7470a72 0x2c3443c408181d6 0x11ee25b84c7138e) (w 0x1ff45e8861d1c31 0x25ca24cc1ff1136 0xffc3eb88f50b3e 0xa421ffc4fd098e)) (q (w 0x1f5a148c3b516a6 0xffc14888f5142e 0x126407582a500da 0xa460ff887710c2) (w 0x156c1b582690b15 0x7fc432884d01d6 0x9a609e85ff0bfa 0x2063df80810fb1))))) (q (q (q (q (w 0x25b413d827f0591 0x10042c4877902e2 0xbec40088630b8e 0x16344e380810252) (w 0x7fc14882690b6e 0x17fc09e85410bfa 0xe0430b83948103 0x4cc3b7426990ee)) (q (w 0x4cc495829e8523 0x11ec361877b0ab6 0x2194439884d01d6 0xb260758310853f) (w 0x17f40ff829f02ae 0x17fc040850504d2 0x20626f813d0a82 0x55e02b89bf0ef5))) (q (q (w 0x59404083cf0279 0x9a61df8e508103 0x7aa14fc5ff00ad 0x7420f5c6110d76) (w 0x1bac34280030b9e 0x9f41408a770c9a 0x2c2430886bb16b6 0x9544104003935a)) (q (w 0x7a454843118332 0x21e20f4c4c70b6e 0x1cac43888731512 0x7a409e43818c22) (w 0x271c72843958102 0x184435d8395076b 0xcfc43c439589be 0xefe43b887110e6)))) (q (q (q (w 0x55c4df861d0f3d 0x3ac0c7818d00ae 0x17fc02b803f0956 0x4f626f813d072a) (w 0x1a3a0abcad915a1 0x99403643958666 0x2adc58d826884cb 0x230440c8859054a)) (q (w 0x25ac30886bb11b6 0x2d844da426990a2 0x1d142ed830f0a96 0xcd419b86550e4e) (w 0x1d6a1ffc8510e76 0xffc0f6847b83ce 0xffe27286350e8e 0x21dc24cc81f0fad))) (q (q (w 0x5c228cc6110d76 0x33c09c864f00d6 0x1934142806f01aa 0x10043c8406b8356) (w 0x33e31c8d7880df 0x156a06ac309023d 0x2ce416a411f8bae 0x1d43708b4d024a)) (q (w 0x4cc3bd88650273 0x1522295c9ad0cba 0x15842938ab11cbe 0x29e40e084411a16) (w 0x1106125887110d6 0xd3414285ef1885 0x11044268b1d0c72 0x16340b287c10682))))))) (q (q (q (q (q (q (w 0x214454589ad0cba 0x9bc3cf880510d6 0xa1612587470472 0xd3628d82c30881) (w 0x299c4378bed0509 0x2b5a142c3330a56 0x110626584c70ab2 0x385436f8b4d03fe)) (q (w 0x14ac142806d02ca 0x18d44d6865d0666 0x20fc38e811f0a32 0x4e43e24285827a) (w 0x11ea09cc1330ede 0x1f2c3c9806b0a4e 0x16343e887cf0f72 0x26b432e86110d76))) (q (q (w 0x197409c824b0e8e 0x82c641406b935a 0x1e1c3b9878309ca 0x9d413984010f12) (w 0xcdc3a3806b00da 0x14641998339066a 0x20fc38e811f0b1a 0x1ae31a8285027a)) (q (w 0x156a08fc4050db1 0x15842c8406b80d6 0x23c42e2862f0273 0x18443a4872b0666) (w 0x146403588730a3e 0xa1631a813d10de 0x1efc52084751cd9 0x33c3e783030f26)))) (q (q (q (w 0x33e19c885112d6 0x33c18181350521 0x155427040cf8672 0x14640678634826b) (w 0x1ae142813d00d6 0x33e2fc859711c5 0x18b2035c06b0ab5 0x279c22985c50272)) (q (w 0x394435f86c11212 0x185c2ad41398a3e 0x9ac036406b80d6 0xccc3a5863084d7) (w 0xccc3a58ac2850b 0x1d242db88730c6a 0x21dc43c886f0c22 0xb243df4291827a))) (q (q (w 0x132e03585fa88f7 0x1b6420f81ff08f6 0x21ec09282910252 0xa4409487d900d6) (w 0x22ec615412990f6 0x10d2148c12900d6 0x1e1a20fc6550e8a 0x15ba21ac7ab0266)) (q (w 0x1aec20781ff0c0e 0x132c4d6865d0c22 0x4a6094829100d6 0x2902148c06b081d) (w 0x234036447b88d6 0x1ddc47e8746811b 0x146e30886bb1082 0x14ae27d84f90c41))))) (q (q (q (q (w 0xd1c056871b1b0d 0x214431a89bb12d6 0xa440ff80eb0a97 0x2014435806b0252) (w 0x132c426813d10de 0xa4424d81fe80d7 0x26dc265884d00d6 0x1ccc16a406b8252)) (q (w 0x2f6407486c88253 0x19743b4838b02ea 0x26b43808b0912d2 0x237c5ec88bc81d3) (w 0x10cc0b582a08523 0x2f1c5ec81750ed2 0x20a446f88bd1136 0x1c04584865d0956))) (q (q (w 0x214439d88b1135a 0x6243e74433807e 0x156609e806b0997 0x128c2ac80e90d35) (w 0x1cec4588a8b0956 0x21ec219803f10a2 0x1ac588813d00d6 0x15661de82cc81d3)) (q (w 0x11222b7c5fb00ad 0x162e01f84ab08e2 0x21e21bec5d506f9 0x163e3bd879f0266) (w 0x1ac0b280e90191 0x1ac0b283ce81d3 0xa041b3406b81d2 0x8a411f850281d3)))) (q (q (q (w 0x23a20b2ce7f148a 0x20dc4704229936e 0x20745d3882c847f 0x23ba2efc19b033e) (w 0x364444d45eb9732 0x22fc2e388bc8bdf 0x169c3cf461b8b5a 0x188e55784028c3f)) (q (w 0x10520b4c1690625 0xc4e2d885ad0862 0xbaa218c19f09d1 0x21444b585391a22) (w 0x3841cd839289d3 0x8ea1cdc0eb01ce 0xa740c3462d8082 0x14e4175807f054e))) (q (q (w 0x61a330c85112d6 0xa9c14e862d0722 0x2be41758aef0a46 0x21bc402886b0396) (w 0x2a2c4b58871109a 0x193c6f4462d90a2 0x1a5c5fb80510466 0x8ce07080e702da)) (q (w 0x224c44d85ef0c1d 0x15d4094460f912e 0x21a45ec88648cdf 0x1ad656f867b90de) (w 0x1afe0e583530f3d 0x21bc43282790ef5 0x21cc52088768d83 0x19cc42746c390de)))))) (q (q (q (q (q (w 0x3b41b78e0a8ce7 0x382c09f8b7486df 0x53c1e48a14827f 0x382c30d43c9801e) (w 0x29f461b461b854a 0x26d2369c8931136 0x1cec2d884051ae6 0x142419346d590a2)) (q (w 0x182a284cc6106a6 0xa942e38c1b05b6 0x21cc09986c085b7 0x169e23a85a68d83) (w 0x1eb2361c8670d85 0x19ea36fc8e718c2 0x19a2375c79f01be 0x21bc43b88650a3e))) (q (q (w 0x316473446f390e6 0x8f237cc6bd18b6 0xe4470b84310412 0x147c4e9866907ba) (w 0x72c37188511516 0x30f21c8c3890d5a 0x1e3a1eec8970df6 0xf741c8889b04f2)) (q (w 0x1b221c8c9ad12d2 0x1da41c580e501da 0x25a443488650cf6 0xf764d687011612) (w 0x237c4e1823111c1 0x147c169423190de 0x277439b8be48e37 0x1312393c7e30fe2)))) (q (q (q (w 0x1d162f68497195e 0x187e433861f10ed 0xf607b803d0c51 0x28d230fc61f03fd) (w 0x15b4273870b0596 0x21dc43485c70c32 0x1b2314c87310f2 0x86c03641d583aa)) (q (w 0x88e111806c8437 0x1b20edc1db00d9 0x24c03641df83be 0x25e12580968127) (w 0x8b2146c28d00d9 0x884036422d8496 0x246048806c8443 0x1b2047c08f00d9))) (q (q (w 0xa2c036425f84be 0xa1e143806c8517 0x1b212ec25d00d9 0x244c036470b94de) (w 0x196632c806c8e97 0x1b23abca6b00d9 0x2f0403647619356 0x4be125812e8ecf)) (q (w 0x1b23b9c82500d9 0x3164036477597b6 0x1ec65f6806c8f07 0x1b23f4cb4500d9) (w 0x329403647fd98f6 0x2096676806c9037 0x1b2422cd2100d9 0x330c03648479ab2))))) (q (q (q (q (w 0x21f6691806c90f7 0x1b20ebc1d700d9 0x35ec03648819102 0x227e6ba806c9123) (w 0x1b2453cc0b00d9 0x1a0c03648ad9cfa 0xf661ec806c8d07 0x592459c24b1cdd)) (q (w 0x399c03641658496 0x230e6e7806c9177 0x282a279c4f300d9 0x92c49048c78496) (w 0x233653f806c9197 0x1b214ac24b0529 0x92c11546e78dce 0x1406280806c8457))) (q (q (w 0x1b2467cbc500d9 0x15e4036469d8d3a 0x234e5e4806c8af3 0x3ba475c24b16f9) (w 0x58403640ef8496 0x6600c806c82c3 0x1b2479cc5f00d9 0x34dc036439d873a)) (q (w 0x2406506806c91f7 0x1b2212c42500d9 0x92c41941138226 0x2416541806c9067) (w 0x1b2483ca4b00d9 0x274036490b93c2 0x17462e8806c813b 0x1b2486ccbb00d9)))) (q (q (q (w 0x92c52f457d8afa 0x1c86390806c9227 0x1b20bcc17900d9 0xdc4036491594ca) (w 0x245e71e806c86e3 0x1b248cc99500d9 0x349c036491b9502 0x226044806c923b)) (q (w 0x1b2248c49100d9 0x78403649219552 0xa26144806c83c3 0x1b242fc85f00d9) (w 0x4340364225844a 0x4e009806c821b 0x1b2495ca7900d9 0x1b6c03646378c6e))) (q (q (w 0x24ce743806c8db7 0x212a0d9c1b300d9 0x228c036424b8496 0x228e62b806c9097) (w 0x1b201bc03700d9 0xd3403644e989d2 0x13be277806c869b 0x1b235ec6bd00d9)) (q (w 0xfc255406d8df2 0x5f4413817e8957 0x340c73446f9807e 0x9aa413cc5b1c62) (w 0x306c3a381c104de 0x107a49bc3890d5a 0x1d24140827d066a 0x107e3088ab70c6a)))))))) (q (q (q (q (q (q (q (w 0x2a2c371843116b1 0x10c61c488510d5a 0x1a5a371c5d506d1 0x49418a817b00d2) (w 0xd1c1388b5a82f7 0xb9417480a9055a 0x1e3435685270baa 0x72c1c48327146a)) (q (w 0xab6402886b10de 0x3b418ac17b0631 0x72c17282e9019a 0x2d6c13983890d5a) (w 0x3b413983148633 0xba45ad82e5019a 0x1eda18ac3890d5a 0x1f8c31a893d8672))) (q (q (w 0x17c064494380d6 0xfd41bd494789c2 0x251c2358a410fea 0xb3c2c8437b8fe2) (w 0x279c3a48281149e 0x2dbc3088b5b08e2 0x1fc43ed851f1482 0xb6c06442818676)) (q (w 0xe2450c87490d5a 0xdec3fd883f0c22 0x1ac3f189430fe2 0xdee245877a859f) (w 0x21cc520828308d6 0x184455b86bb06d6 0x11ec4e5459190de 0x1f4c141876f0916)))) (q (q (q (w 0x164455b8635103e 0x1aec1b586110d76 0x1dea2c8c55b0c22 0x11d40dd49498802) (w 0xa0c5a741bb98c2 0x21bc439877b0a3e 0x6ee1c581ba9297 0xa0c07d8d070ef9)) (q (w 0x147c235848b0b2e 0x25a4308872b1482 0x1e0c37440fb935a 0x2c2407d84bb05a6) (w 0x3ee1708225135a 0x1f3c0ca81930869 0xb3c25580fb0b2f 0xb84301866f0b22))) (q (q (w 0x1bca07dc591007e 0x19be4288a8b054a 0x122c099847b0f5d 0x2a2c17086f30722) (w 0xe24356882f10a2 0x15040e582e50cde 0xe2435685910956 0xe462c8859701f6)) (q (w 0x15d40b287230251 0x122a07dc0fb0722 0xb6c3da412988d6 0x1d24356873b1cba) (w 0xe2442884630e1e 0x1b436182a50c22 0x3ec2c884ab007e 0x20141ee4391859e))))) (q (q (q (q (w 0x227436488be87bb 0x67c28580e501da 0x186c6bc8c1b05b6 0x1ab4308874907ba) (w 0x26b438089690712 0x8c416dc8510e76 0x2144231873b1162 0x1644255803f0722)) (q (w 0x2e4c371423181f6 0x11b427d87b50676 0x1c6c52084530376 0x18443a4872b0d76) (w 0x128c4d68b0905a6 0xa0ddc8511516 0xcec06f835306fa 0x6ec46088e10f56))) (q (q (w 0x183c169858b0946 0x1d543568b091516 0x26b442886bb0e92 0x1b436186110712) (w 0x1644255803f0926 0xe11882cf01f6 0x11ac05a81fd0235 0x3c4520817d0302)) (q (w 0x46e3c18e690976 0x183c169858b0375 0x12ac01f811b0d86 0xb3c11280fb0b22) (w 0x2c24308874905c2 0x12f41ba411b935a 0x9f433881ab0972 0x2e3c394837d0b16)))) (q (q (q (w 0x236c47088b50676 0x46c43788191182 0x184435d87490eaa 0xe07d85910006) (w 0x129c08dc4010575 0x186c28383268377 0x22c41ee82db1836 0xe2442886ad0e76)) (q (w 0x22d43ee87ce83fb 0x8c60fe886f11c2 0x3c45fc81a70b85 0x1384223843b088a) (w 0x1e0c1fa82d50612 0x2192169c72107f6 0xfc3cf88670836 0x17bc28442db8956))) (q (q (w 0x2c241c486ad0f42 0x26c3b64353935a 0x1ed43948401187a 0xb6c1a9838b18c2) (w 0x1aec4b48b0905a6 0xb4e2558611135a 0x1c843e781950f0d 0xdd6200878686a7)) (q (w 0xb4c1a987ab032e 0x12ac01f81bb0462 0x3ec00182e1044a 0x23c2001c2cf0b22) (w 0x23820ddc8790b8e 0x35e40e5844f1442 0x118c0dd8c1b054a 0xe2435686110e92)))))) (q (q (q (q (q (w 0x225a118c8510e76 0x82418784310b9e 0x3b4379817b0a62 0x72c17282e9019a) (w 0x1ab430886bb059e 0x8c44288a8b0712 0x12ac07d80030a82 0x2aec47042318b22)) (q (w 0x1aec118886f11b6 0x8c600180fb0c22 0x306c3cf84a703f9 0x72c11880fb007e) (w 0xc1c486ad105e 0xc620fec5910956 0x129c35f87a7138e 0xb4e1c486ad105e))) (q (q (w 0x113c5088e4b0939 0x2194434846d08e2 0x3b44358879055a 0x10c44478318855b) (w 0x5ec2988209061e 0x3b40fe82d3055a 0xba40ce80a9019a 0x26b4356870105ca)) (q (w 0xb3c2a081cb0712 0xc07d85910956 0x9d41ba41fd8462 0x238419d8b5b0413) (w 0x3ec0fe886f059f 0x1262001c2310006 0x27b207dc6110d76 0xee407d41fd964e)))) (q (q (q (w 0x1c1a118c00310ee 0x21f437380bb10f6 0xb4e13782830f1e 0x23b417082250e52) (w 0xcec2e786110d76 0x184435d823111ea 0x23b403587f910ee 0x26c3c7430f8006)) (q (w 0x1ca42558401187a 0x18444d686bb12d2 0x8c447a89b71136 0xc3c00188df10ee) (w 0x21f204dc5f30007 0x1dec0e082e9019a 0x1d1c137828304d6 0x1b42118c3890d5a))) (q (q (w 0x202c034830f93da 0x13ec27a85ac86a7 0x85405482d68723 0x13400d819b046a) (w 0x24d460d82e505d2 0x1d0a16bc1cb17ee 0xcdc60d83350386 0xb5c4378819054a)) (q (w 0x173a1eec2770b9e 0xa16bc27705ae 0x49408f44318ae6 0x3ac30386b502ee) (w 0x21941c583890cee 0x23c3bd411f90de 0x8c63a382310506 0x21cc08f843b8fc6))))) (q (q (q (q (w 0x47e170809b004a 0x35e40a38133191d 0xb261c486ad0592 0x24dc141808f0edd) (w 0x184435d8747103e 0x24c49b44458592 0x11141648225020e 0xb8404d8025023e)) (q (w 0x1cbc183837a8137 0xedc2ab85610af6 0x21cc432838b07da 0x61208fc4ab10de) (w 0xdee247830707ee 0x28ec2ca43ed928e 0x1774739835d0406 0x35e4066817d024a))) (q (q (w 0x7821fbc6ad0e46 0xfdc08380930ec6 0x25a408f83ed044a 0x18441c489ad0e56) (w 0xc17087230136 0x204a04dc0030ae6 0x1ab417081bd1a5a 0x78604d81078712)) (q (w 0x25a4308872b023d 0x7843918003135a 0xa941c883dc823f 0xb8408f881303c3) (w 0x1aec30b86050a82 0xe2435689990c22 0xc04d88510e76 0x1e4204dc0030ae6)))) (q (q (q (w 0x1d1c49b8283011e 0x1fd435487fa823f 0x1aec0f088ee87bb 0xe2435689990c22) (w 0xea0f0c8510e76 0x3ac26d860715b6 0x1aec43285f3004a 0x290c308865d1612)) (q (w 0x21bc43c88730fc6 0xc04d82e1100a 0x1fec0f587d88077 0xee04d803b136e) (w 0x23ba0f5c8730462 0xec0f589b7023e 0x83c3fd403b8136 0xe0c55c411f8956))) (q (q (w 0xc1c0f5c4e10986 0x4aa107c03f0faa 0xc2c107811f0676 0xec107c0030136) (w 0x118e036831a888b 0x13840be84b71061 0x1ad437580cd091e 0x290c584846310d2)) (q (w 0xc04d887910e6 0x118e222803b0956 0xfdc26183831c05 0x1f54183806d09c2) (w 0x2f6461743f7807e 0x1b9c4c0817d0576 0x17740928da71cb2 0x26b458484ab138e))))))) (q (q (q (q (w 0xe2439583f708e3 0x111411284630c22 0x26c00182e10076 0x1aec69685ea8077) (w 0xec04d81bd0c22 0xb5c439420f841e 0x266430886bb10de 0x26ea1fbc3890d5a)) (q (w 0x1774222c1251302 0xfdc15281e10676 0x18142a0803b041e 0xee218809b0006) (w 0x306a04dc0d70db5 0x1ab447081e18396 0xfde4db820f8712 0x12cc19985e519a5))) (q (q (w 0x80c4918317051a 0x2ddc2ba8a4506aa 0x118e6e089548863 0x3b40a280070cd5) (w 0x26ec35880fd01ca 0x3720a2c3890cbe 0x392c4c744318862 0x19ec06680eb0fc6)) (q (w 0x118c43c849710d2 0x21942f980250716 0x1c8c01d82e110de 0xc4d68b0912d2) (w 0x271c23385dc88c7 0xa9421889b7092e 0xc1c4865f08c6 0xfda218c03b0e46)))) (q (q (q (w 0x118c391803b02ca 0xfde00185730862 0x123c3908447193d 0x1bac6568179019a) (w 0x125c2f680dd0cf6 0x12ac001803b0616 0x11c20bcc72307ee 0xb844e3812b044a)) (q (w 0x3744d68b0902f2 0xec1fb8723092e 0x10ac23c41798006 0x39424783a7193e) (w 0x1da420680df01da 0x19ec375838b0cd2 0x2014437886510d2 0x1c0458489690c0a))) (q (q (w 0x10c64288a8b135a 0x39644c081cb05d5 0xa941c486ad0256 0x83c19d85dd024a) (w 0x5e439d88b10862 0xfc39180dd10a2 0xec1fb84970956 0xe00185730006)) (w 0x3b8bfa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,129208052826167),(2,136903895752849),(3,1805962143481282566),(6,98967590600839),(8,98967590600843),(9,614088081851533394453029871662),(10,657604719695413264),(12,1080966727187955758),(15,517972787932028935),(18,14362787926),(21,4381532852081048213366829793575056),(26,69823362131476081516896302),(27,129204898291758),(29,129207046193207),(30,65289816583988174828748935),(31,1761313),(32,4612203994514123972650),(33,1139532211424223265),(34,1053962723623764082),(35,1080966175754420271),(41,58830448975883),(43,12214255649),(47,1139532212363747361),(48,70730646661362233630933022),(50,126034501605918514608316433),(51,6494028612805793497224),(53,16644522015),(54,76171182131343338218135598),(55,138554639351824),(56,1135035756072116315),(57,10551749296938616569873),(61,2292159897098957734867316498489366),(62,9150666050926557913120),(64,1117021915707818015),(65,391843407305375775),(68,1116995521522630702),(70,79724190687278),(71,87420906364974),(72,87420772114478),(73,87420772081710),(75,648596970684858415),(77,130872344540039350153633817),(78,6899793932026177134622),(79,96768432128015),(80,21476384800),(82,76171477274726773384159287),(89,136349106503713),(92,76473302833720013427794067),(96,134702389682331),(99,131951261278320),(100,10604134433),(101,15503638614),(103,111230326070599012875845680),(105,100615985504398),(106,7527100328527640297608),(108,13355924648407215857675),(110,1139543212648317146),(116,175929444081696),(119,8633923006042299793455),(121,842266599142613106),(122,10133889074),(125,136347495391264),(126,1414163272303001611),(127,409845160357314579),(129,9298276037806315020319),(131,72544035516884413176995872),(132,102815948431406),(134,1040424983082360878),(136,563016481593196636),(137,9335137998013403193390),(138,1040431580085157911),(139,132503030603822),(141,16174481441),(142,138549069316129),(143,76168156365358509897211937),(144,9297996745906183397402),(145,16980517037),(148,16979730521),(151,8670987639222432776239),(153,16979796113),(154,1139539913106202739),(156,76472675203015411734380576),(158,136354945515551),(159,503637012845616319352831089184252593659910),(160,136355549880497),(161,143611321533501596293037899782),(162,1825632284031550252068689989058588),(163,1080950781651451934),(165,16107331696),(171,70730646931577661048053802),(174,7708172341678216737237175869120541),(176,100066228879406),(178,9335137998015013797935),(179,14429650968),(180,747734222024050808454564274203),(183,1288047087694594070),(184,1288047087694594062),(185,1288047087694561294),(186,856757880895007686586643243027),(187,47834259308566),(189,393710271011281497814148177947),(194,86871620321313),(195,264949393471234821048244518918),(197,100953940049995807582707726),(200,1058465768998518918),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(213,14905419600110310195234),(214,842268248410013742),(215,95117554827398),(216,99515601338502),(217,8671005642625155178542),(219,157240565883023),(221,7626810007715084200255282056421434),(222,1080966169043001376),(223,194621209362531),(226,255045873156951779398740230154),(227,4243016879569929216022),(232,10847144907794660253702),(233,10847144912192706764806),(234,100616656707630),(235,792726452680319022),(236,8080511661237051899962),(237,100616522227758),(238,104576695600647841765367834),(239,127004801294382),(240,11437499296285878313007),(241,1035927981128999046),(244,139103926182003),(245,120411020050465),(247,5111746641952959591896167779786782),(248,37783175023969513712836634),(251,247603725516224686323537100806),(253,563012083009683516),(254,716154811036917839),(255,14362820694),(260,1085493960878989359),(264,60149737269758787654810196241998233606),(265,10994736874783114616842),(266,10994736881380184383498),(267,1058448728111824942),(268,767592344306827003031344824336),(269,129204227498030),(270,1080950775141892126),(271,1085496717980688557),(272,102815813951534),(273,129205167022126),(274,8671005642624014049326),(276,1135035756071837728),(277,70730241085224981237751855),(278,1053936882281431087),(279,1053944578930204810),(280,56220917185634343682687008),(281,2150190451166623591223145204506647),(283,1360130521329647633),(285,20605366676720917908702815054700265506),(286,8486322008206633984042),(287,9298194897142962077738),(288,128649974259743),(289,139100771770541),(291,118210050646062),(293,8855473083357954695190),(298,1360149213027319846),(302,97318256042030),(303,97318255845422),(304,626472622171607635956560248947),(305,16980353224),(306,792727002435403815),(307,103368729011731642826022991),(308,594280738806770214743078035488),(309,96768164479022),(310,7933045819780329840787),(316,34155954825249060334985233),(320,5030607081880867645859334862626846),(322,113648362087134885514633277),(323,97318390079534),(324,8892366574258851520558),(325,97318121644078),(326,132503030800430),(327,14564384913),(328,6937198172229634782358807857717270),(330,797231153564221487),(331,7018293122932747845498288541982746),(335,15502589985),(336,247615514129584102420701659150),(337,355810211233259546),(341,11289668611578937106450),(342,31607783114271793267646837416827649108498184331282),(345,102816485367922),(347,102816619585650),(348,102816350888050),(349,10201727009),(350,47832447205407),(351,819754100241612915),(352,752164366870962246),(356,626470201257268385931520827424),(357,14942407690241203429452),(358,463918595677175822),(359,9298244507110493085743),(360,14564384972),(361,74959267502285175327694894),(362,1974484),(363,6491138687271034112440052677533743),(365,74960263689506200886894625),(378,9150296712869919252510),(381,4243021385370123370522),(382,279804675123381625397363220514),(383,96725355237781912846336018),(384,563012079787966481),(385,131953878499389),(386,9187577554574280925337),(387,16711885004),(388,14564294809),(389,102265185058849),(391,69518621698681122429984782),(392,1360219032015683619),(393,916177787546131378791088799762),(394,3225158172855063879827213930324006),(396,393696066022346665017970450479),(397,102264782405665),(398,626472622134709627167687671923),(403,8121024600),(414,11585118260682304167978),(415,4612231017211802509372),(421,1042420474522404676952757035030),(422,18180681344891995824495029708321428840195743824613513428844588),(423,2515266397298923014271456770277404),(425,8486159878076333342807),(426,9335174027361318961352),(427,9335043359741346840601),(428,517972787932479526),(431,59487983428382150590640564383324520527),(432,21475328048),(433,139102919409818),(434,684626315781218328),(435,21475229728),(436,6490650877843657917288518311641122),(437,1441290985154633760),(438,2028471242300489109506482273075206),(439,4125794409231288888138392282597397246993645578),(440,9298240006267967332398),(442,132506587021328),(443,569519219192770458439476494470),(445,136903761575969),(446,940948080690412007721328410677),(447,98968060395688),(448,9298240005715526107183),(449,1736849),(450,4612231017211802378300),(451,37783175096029308653264927),(452,432),(456,203417369485362),(457,12027664488512367419398),(458,12685025312),(460,8560329705973458714759),(461,193140409412957761349448032266),(462,8892371099301103083566),(463,1441254696504639520),(468,1135043461646278684),(469,72544182757539843632652302),(470,71031291376486438624559135),(471,76473708761182572614697112),(472,1058448727105191982),(473,842273747646120104),(474,175938773401632),(476,139104864895009),(479,623996742056138865513679257658),(481,10551893420373029634070),(482,544983388365463574),(483,1085496717511073962),(484,8670956120620299018355),(485,8043600100958507622422),(487,14698135585),(489,1630361895557636173),(492,6936818045460759494702),(493,5801338654073886930349219314401311),(494,76171181784478198463201310),(495,931005871429888218025383829558),(496,1085454381883727902),(498,103366643671194),(499,170435509936150),(501,486447589735653418),(502,139104932315169),(503,183623744045070),(504,6774572423133787505700802631188494),(505,69521278372114504304230430),(508,16174973073),(511,492749472769627473792103545274663564492832),(515,50583642456090),(516,2332724719933924086383570313297926),(517,5608458783282082086936),(519,1761394),(522,12470404365078758055954),(523,11807051216545395376158),(525,3800425643785434095641),(526,120410819158130),(527,2515318406800869486202915372941344),(529,120410684416114),(530,76171219020335034714685486),(531,103371644061172647422779414),(532,981901281160478835),(537,614087780763497368844293627930),(538,1139537156407230480),(540,74055340563570306096980055),(541,56219219837479933027024926),(542,50184320121860138040179832348880232454),(543,4868357730336064831845895062315120),(544,76473708761182022993109107),(545,6936818032266620067982),(546,87414865805339),(547,547234787217611050929297162374),(548,66528037503049),(550,963870379506655255),(552,1625818158386462726),(553,1693419988130340967),(554,2028377149487147582856308617043978),(555,17780513774476179599319650408302002186),(557,3691298838),(558,1540279456911474710),(559,846825948315481241548315213846),(560,1540278906820018198),(562,104581381609640741120475162),(568,343042845583210642852999051619218634424353),(571,4612167953620597448730),(574,1139547059864674419),(575,166029410197518),(576,37783212025546253091168285),(578,93698613920561149874987046),(581,16980312209),(582,14765203601),(584,130872713745144500380426286),(586,1085454381882810398),(587,16712081627),(588,1441288228253949984),(589,391843406298734618),(590,1558296054712647754),(591,12765664863547799822362),(592,1558296054712582170),(593,1612415116274950179),(594,3154452512),(595,16175030425),(597,704545),(598,9663946783),(605,131952066846832),(610,121509457936414),(612,9335070435223637811314),(613,126450682568735),(615,12482887712),(616,8043591158639566766235),(617,1058448727910498350),(618,98967590625448),(619,103366643605651),(620,57494912166266087438690674832132268058),(621,10551929453568162258958),(622,129207784169611),(623,1892466),(627,194620672491619),(628,53194765430097064021450774),(629,15705333875),(630,15705358563),(631,8671005642624953622574),(632,136355885326525),(633,6936818037214422122542),(638,14832853192),(639,2535598340524442603880711335608354),(640,810742502202130478),(641,1139543212648005808),(648,9297870661063897899023),(650,51509653890049695051188111275354030114),(651,16980517080),(652,136351925076000),(653,2535600812170845502468571661484047),(656,3154378769),(658,113652235457531251960594505),(660,1396146124410445865),(661,208915598712892),(663,15053047625036465766440),(665,13282196226605859799080),(667,138551150084265),(668,17594266599438),(669,1139547611097399374),(670,623996742093032377854448730280),(671,98967590600871),(673,68723436552224),(677,20771499883880000182899046885772976150),(678,96768432914478),(680,1134993971475644446),(681,76473708666594335116320883),(682,1139539912904876147),(684,3948067152569081389070),(685,16912957472),(692,1450016),(694,563013732679770189),(695,7650852897),(696,277331515939561726010775109666),(697,2039922),(699,132506923581645),(700,8670987630975223283758),(702,1085496718316118062),(703,777520040665260331767813251119),(704,70730204065604703808315424),(705,12765845015779298992207),(706,72544293987523164351414387),(707,1080994218401956012),(708,819734300642762767),(709,66528037380129),(711,837737704304345104),(713,1657386792527921200),(714,202317723697200),(719,1116971880478400527),(720,3959685149),(721,409868250168680467),(722,139102919426201),(723,544998782669348889),(724,1810649),(727,70730646931578211273465906),(729,16443531378),(730,68312389427989571186147442),(731,16980517083),(732,529893348768790964247219265566),(733,134704335839346),(734,15235440754),(735,15235178610),(736,14161436786),(740,8855256894083166822423),(742,1393953121746632990587091135090559083788517382),(743,175929444237359),(744,1085466478256726062),(745,2535600816102105216254874847871010),(747,1139547061341741171),(748,139104396075040),(749,921139219441970303187357696050),(751,138554169499683),(752,139104664068210),(753,846820508149572222535304724502),(759,1116976276444995662),(763,247723820377620494),(764,9150666053128802877545),(765,1499250),(769,1117019165787865203),(771,10551929453568162258970),(772,1693419988130267224),(773,206716307144808),(774,206716307144792),(775,113648177709826066967355470),(776,413),(778,93698650796019503876988959),(780,4612231017210795745367),(782,14698094737),(783,74961296860323657812492343),(784,1711436585663037500),(785,131956160954512),(786,11585118278274758623263),(787,623996742093032377855052742828),(788,343045836792493406515964790512139501232186),(790,38884584291486334148847883814657450006),(794,491552),(795,842259994824155166),(796,83566574952471),(797,13577884589031882031134),(798,8080637777418975797363),(799,103372345032980684209872918),(800,1548320),(801,7583563793),(802,1751918947952836614),(803,963870386419859479),(804,1769933346462318598),(805,517963990832963606),(806,14315123789751604543522),(807,1823976541990764550),(808,1841990940500246534),(809,1837523629186318408),(810,15089887040847405711394),(811,131951596797985),(812,1058437182568620078),(813,119856968712225),(814,3514655),(815,3547451),(816,156547669236452464418905822690118446866454),(817,93702598165046504173453352),(818,1116979572227964958),(819,1504261105521385486),(820,108202698242195238399959087),(822,3383583),(825,8633895960799196135455),(826,13208413754460270772294),(827,3547423),(828,14499591230488700059682),(830,14794739135668052885538),(831,3187043),(832,3187015),(833,87421510311982),(834,3186983),(837,3186987),(839,11878760480),(840,14351814606019314769930),(841,481918149437308975),(842,1914056233065988110),(843,463901001343385614),(844,2914918856409968099342),(845,119852807495711),(846,1058448728715903022),(847,3186995),(849,684627416971264024),(850,8053899350),(851,119857371365409),(852,563012079788089376),(853,74962403881174953736159346),(854,3547447),(855,3383611),(856,32989308665882),(857,9335115480016474161266),(858,69521278245990073358565398),(859,16912072765),(860,711649014735487006),(862,120407194689582),(863,767579045015821967696052281391),(864,5132043910462827105525779290054703),(865,74962256289207963939438650),(866,3547457),(867,1139531114261725298),(868,31608697296444705490859237808514012121835503763462),(869,3318099),(870,7302553858654636807934968194465862),(871,309521583996843522005055995938),(872,1035908187906162790),(873,916151800548438076766691115058),(874,66194370739048437453832234),(875,170434436194342),(876,139102919475354),(877,15975627990661530378262),(878,1139547061341495411),(879,846825948905777046959218540599),(880,10551893412126692425745),(882,131946630225967),(883,87421510361134),(884,1080944184179867760),(886,10551947481160811274251),(887,32438814482449),(888,1139540460714762354),(890,270233571908861974),(892,6715330999843625779233),(893,1080943082922696719),(894,842271545871089778),(895,3416411),(896,3514715),(897,216190376380416014),(898,80273610948636),(899,1116972981198831736),(900,1053922586415644778),(901,8633913987296629211182),(904,121510666264731),(905,1103499570611110003),(908,8855491060922825105507),(910,3416427),(911,3481963),(912,1085454931639541806),(913,15436898419),(914,3991996744684384869592982791661288652735299618),(915,61481906586361469475084013708197158942),(916,175930249535536),(918,8855491084563197567006),(919,202317723697169),(920,43435407302687),(921,139104060350578),(923,9298275992726473170974),(924,9003029042994028437618),(925,3449203),(926,68727060914224),(930,1135044011469553694),(931,393248),(933,8486322022507198136366),(934,2040035),(935,118208171483271),(936,481941791085092943),(937,14942272545964605792262),(939,93469830922286),(940,1139542662825287794),(941,517972787999858726),(942,7505115550092362133623752429551632),(943,131953878499360),(944,1062978718233223214),(946,1859767),(947,1049465718582886446),(948,4243215057748501389391),(949,4026925088),(953,6899902023371278147630),(954,1040428282355720238),(955,14942074387581001416719),(961,87421443170350),(962,711649014735486991),(966,8121122904),(972,247605841542286926641138581510),(973,69519949954308827194384399),(974,777520040665255825968759955489),(977,12683968544),(980,9335043393282626437235),(984,9335169526511208603694),(989,32438948806682),(990,130306826453197),(993,119309226369078),(995,1950106471098531871),(998,175925820104729),(1002,1058466323318284403),(1007,175925014765585),(1010,11807051246234088898592),(1012,792727003308638254),(1015,9335137998015013806219),(1019,9335169523761758806131),(1022,101716235460654),(1023,68727597858920),(1025,819735405792378934),(1027,837749804301860922),(1029,80273610948686),(1031,1825612476385536330874805383479311),(1034,8782530964222715566986650928168974),(1035,2213825487468602064910),(1037,8670987648018592907310),(1039,175925820129309),(1041,238047421792273),(1042,96768164454446),(1043,76171182131343338218135697),(1045,856725237389422654143160631322),(1047,11437445244293988343833),(1049,1053962721878499375),(1050,1058448728715944075),(1051,68723436568618),(1052,856725237389530740534217719834),(1053,1657391190909968401),(1054,13651153627726985224245),(1055,416),(1056,1441220608355901472),(1057,14315123789751940145186),(1058,6752224486341106286638),(1059,500184299868538469886584078382),(1060,143617366974359995321851920390),(1061,1085458779393286190),(1064,420),(1067,321),(1071,6936818029516498550830),(1078,131948911796241),(1082,9335169523209788039283),(1085,96767157788718),(1086,87421241925678),(1087,539769061058762446553242501160),(1088,8633913992795328143406),(1089,14228324385),(1090,136347495178271),(1091,9297807598024261525520),(1092,11437499269896189689875),(1096,8375664084310824402990),(1100,1134994527674785853),(1103,8080516174183534911534),(1105,87421241843758),(1106,9335169523759611019379),(1107,8670811979043004538926),(1109,626472622134709627167352127603),(1110,1085468126920122414),(1112,1666451723256750181),(1113,626468388938625793089275478063),(1117,1085468126852767790),(1121,1058470171943985198),(1123,8633918497493259206703),(1125,70729060223369592003510319),(1126,1040428280677720110),(1127,1058449279075696686),(1129,1085462628623540270),(1131,347),(1134,206716307021912),(1138,175925014822929),(1141,76473192009125537338515503),(1145,1062978719843835950),(1147,626472622171535567917967384691),(1148,196819561537571),(1149,1058449279075876910),(1150,14905419600110645796898),(1151,13245325261404917006384),(1152,8486322025807008301102),(1153,103371643597288691664085014),(1154,1085460428459401262),(1155,1085494515199189038),(1156,3449209),(1157,842269897073451054),(1158,792726452881645614),(1159,1067473522573025395),(1160,202317723664401),(1161,131951059394592),(1162,71031291678273249297186862),(1163,9298217461877927264302),(1164,1058448726903808046),(1165,1139513521672708142),(1166,8671010148971480932398),(1167,851280397144834163),(1168,842267148361449518),(1169,1139543212648112304),(1170,9298244509318241558704),(1171,1135043453391888462),(1172,3481959),(1173,8633913992795328397358),(1174,1053969871657287846),(1175,981863889644036125),(1176,139103053217825),(1177,71032878246906565814698030),(1178,11142297321521979711530),(1180,175929444130848),(1181,842273747041992818),(1182,86865512718366),(1183,70730241085215083955568755),(1184,21476286524),(1185,136351925387296),(1186,11142315338119512449038),(1187,139102717722657),(1188,132503633870864),(1189,72544035516900360524873760),(1190,549957784193497929607120731413282958934050),(1193,1103481976277581939),(1194,1139543212648317130),(1195,71031291804385585078034547),(1198,963850593868234838),(1202,3481935),(1204,3514703),(1205,3449143),(1208,3416379),(1210,1134987379708313724),(1211,409845160357371918),(1213,3481903),(1215,886440030384621453999480692766),(1216,10671570967),(1217,111829881547431942942285874),(1218,3383607),(1221,11585266897062461849630),(1227,17044175241230),(1228,3547439),(1229,114857251103395480815124540),(1231,3416445),(1233,102815008759955),(1234,842260551895662682),(1236,8633895941007986835498),(1238,428),(1239,916146359718113035512695078962),(1240,6899902032168378056819),(1242,58830449360938),(1244,1139547611096924190),(1245,3691397142),(1247,63225878470678),(1248,995395581529423926),(1251,16912957501),(1252,68722698223645),(1253,126456320278589),(1255,63779392602162),(1256,138554169442365),(1257,13208413754460270542886),(1262,8633787858466026315806),(1263,79173226307600),(1265,9150670557827942449320),(1267,3481969),(1270,56630687948814),(1273,10604445729),(1276,1053962723422060682),(1277,846779546565034131),(1279,10670497807),(1281,1103501769634365555),(1282,102816753819802),(1283,1396179110094872614),(1287,9334894774494520754291),(1289,886401642377635721902182555727),(1290,8080637785666051260531),(1292,3416435),(1293,8634062633022300250250),(1295,6715263409007521685530),(1296,13651153631026661179442),(1298,891425031574052344718489354278),(1299,594280738806936846278479700010),(1300,8486322008206566809616),(1302,14429388878),(1304,13208332681418425950255),(1305,1139543212647850098),(1306,68727597850712),(1307,36574175471412439111032854),(1308,129207784136843),(1310,4243233054552609906714),(1311,129207784038539),(1312,66528037625944),(1314,1139543212648317098),(1318,3288653839),(1319,113648177664750485859344414),(1320,563013732679901244),(1322,26391433527334),(1323,481918149437284378),(1324,63779392733266),(1325,116009148301459),(1328,8389091376),(1331,8634112156672665083962),(1334,202317723697199),(1337,9298244509318174343337),(1338,950359589014364275),(1339,15089945614031377539106),(1346,131951059410991),(1347,14020088508102268911676),(1348,1657393389933256751),(1349,3449191),(1351,14631395471),(1354,131953543487632),(1359,87421510361227),(1360,15705137290),(1361,136905037275306),(1362,1769677),(1363,136353804820632),(1367,1802441),(1368,517973337956999210),(1369,69519064483545852848431127),(1370,8855473083357954695207),(1371,8120565792),(1372,10604380193),(1374,12322906976431190171665),(1375,8486186851289478258712),(1377,139104597270716),(1380,851278746468180106),(1383,1693422187489157224),(1384,8634112117639532363818),(1385,15089999657227509891106),(1387,1053963273782313164),(1389,175930249314333),(1396,1139540460647653546),(1399,70730646787462470421659686),(1401,8634058098081557733406),(1402,108203325485551235583762470),(1403,1058466323049701515),(1404,7261682063565781206096727329161263),(1407,3209981194294905790490),(1408,1396163716932059167),(1410,104576695564619044209549341),(1412,3514711),(1413,16174530593),(1414,563016481593065532),(1416,5234761759),(1421,66528037167136),(1422,13208413748962376736809),(1423,1058449279075737739),(1425,4464621029226359152672),(1426,119859250946183),(1433,29922832695026112912244742),(1438,100953940049993600305061902),(1439,9298240006267967471818),(1440,12322780866295170981919),(1453,491568),(1459,1139543212715114672),(1460,103375480398456633684475911),(1465,138554572144701),(1468,13318999609771288756258),(1477,247605539200129040543652315146),(1479,1441220607819079721),(1480,1139544862318362829),(1481,1657393389933232205),(1484,175930249535520),(1487,1139547609687875765),(1494,1441214007192444960),(1498,4612231017210124402720),(1499,100615985512595),(1500,481935743771099215),(1501,102816485294234),(1503,819754099772031030),(1505,463919145969901590),(1507,517964540790104090),(1511,120960977551507),(1512,355810211233259542),(1513,1058470171877130378),(1516,103367400792108542871592982),(1518,103366643761299),(1519,10551947455322220896270),(1521,86869807702046),(1525,9335151511563211866284),(1528,1080950775276232734),(1530,138551150141612),(1531,463901001410535438),(1532,98416425255046),(1537,424),(1538,1135039063399309484),(1539,118210050646163),(1544,62126433886240),(1547,29058531360),(1548,175925887369248),(1549,1396179110363324454),(1552,76171182131347188388020378),(1554,359),(1557,17594266632214),(1558,963870386017198219),(1561,68727597850717),(1562,846820508149126327687409426454),(1564,129207784546474),(1565,86871082655759),(1566,1504258906229694478),(1568,12617969311018801094687),(1571,139104597401805),(1581,120407194804371),(1584,12618117929805699014681),(1585,8634112154473641828406),(1591,9298244509318241452204),(1596,102816753819818),(1600,819741997224288271),(1602,37783396502000237560561704),(1610,4612167953620597465117),(1612,5234991163),(1615,138553096601812),(1617,91277847448039477437923375),(1621,128657558593683),(1624,1080994218401956011),(1627,761945),(1628,130872086713497819736834095),(1630,32438747373585),(1636,13577348635934797389872),(1638,32989308600346),(1640,1139547610761617589),(1641,1139544862318485692),(1642,16175096020),(1643,12765628834750780792858),(1644,96768433111086),(1645,1010267275345448851108805279782),(1646,487304290122605574901487157182466651111458),(1649,9150548930945954291766),(1650,74959009283906837427200087),(1651,623996742093032377855321178280),(1652,16107872400),(1653,9298212975317508284491),(1656,132501754732559),(1658,15235178663),(1659,842260551895662620),(1662,1053921485226065969),(1665,87421443252359),(1669,13208386729564038815782),(1671,995412625906122888),(1673,93469629595694),(1674,14631395466),(1676,1135033558256771143),(1678,9298276032309361516649),(1679,100615985512601),(1682,114852565094406981922807837),(1686,7583686688),(1688,1053962721878532243),(1690,126458133012614),(1694,711653962940539014),(1695,100953940049925980071518222),(1696,7505115550092362196674147212738590),(1697,139104060399804),(1698,103366957998188231465033759),(1700,124806650757288),(1704,1080990361923018823),(1705,9150404784419448447030),(1709,14020088508102268911645),(1717,58829979639878),(1723,1035914781552861214),(1724,1396179110363324438),(1726,1139513522210095258),(1727,2312442300355490579888528234397719),(1728,98967590600782),(1729,1035927975088218151),(1730,8634112174271494742030),(1731,2312442301262406305528384630046738),(1735,487322567697236210098364656279447784841295),(1739,963870386016215063),(1742,1035926881885814886),(1743,9150620988537844391975),(1746,1396163716931960863),(1749,1139535512979595432),(1750,15053083657681976754216),(1751,777516413555760094553181634604),(1755,1441218404366417937),(1757,11807051242930184871984),(1762,1711436585126035516),(1768,9335137998015349260457),(1770,8043744286519219970071),(1775,886440030384621484789832400926),(1779,119857371897991),(1784,9335174029561348718773),(1786,131957302050988),(1788,8855504630003004965036),(1797,111829881506892948957519927),(1798,108203104088588605979025455),(1800,8855491099955487432747),(1805,8486322015906839584791),(1806,119857371111451),(1807,1135039063197065294),(1809,62126366629905),(1811,9298212957725321977899),(1812,1139531664017686696),(1813,86871284777103),(1816,120407194738827),(1817,100615985438855),(1818,120408805466259),(1820,824252750724522122),(1821,819705163584626715),(1827,9150666042131673710736),(1829,981886981737521210),(1831,1080950779504091151),(1832,21475328032),(1836,1035947767908229147),(1837,842273747645841542),(1838,8486466127797655748697),(1844,9298240006262598221958),(1845,4868347801425356497520979045900320),(1846,12483747926),(1849,517946396431958042),(1851,9150427321111833264248),(1853,203417369329699),(1856,109412029908202684592807978),(1857,131951999451169),(1858,886401642377635721902182293551),(1862,916113412467674390415538610231),(1865,9298194903193631940710),(1866,12765664862997775466522),(1867,842273747041992855),(1869,1139543207480066078),(1870,990912328974688403),(1871,138553900974141),(1872,9150638968851158327395),(1873,4612231017210392608797),(1874,121510666264714),(1875,7505070978810781671668024774901776),(1876,7505070978810781734718419558088734),(1878,11806997197535364636704),(1880,13577857559735456055400),(1882,657601420891267103),(1883,108203325476538537428508710),(1884,14315231909132372639788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2043f182c90aa1 0xb8401d80250006 0x145201dc8730462 0xcdc19a81e70332) (w 0x1ab431a87471836 0x214439d83910712 0x141401d812b854a 0xcdc07e403b8006)) (q (w 0x74434386490cf2 0x39429685cb090a 0x1e344b886ad01da 0x20fc1c489bb064e) (w 0x251c3fd4179854a 0x2864235844f1442 0x12ac41f89bb02f2 0x1f8c15287ed0fb6))) (q (q (w 0x14143fc87f502f3 0x74601d80030102 0x1b9c09981d90c51 0x1f043c181950ef6) (w 0x14142a0886b0636 0xc01d81d10956 0x271c021813483b3 0x21f409282bb0d62)) (q (w 0xa944dd80cd1302 0x79e09286e6826b 0x7640e881350075 0x4cc02184e08077) (w 0x2ec0ad41358aaa 0xaec43e86e7185a 0x6a46d740bb807e 0x193c344868d0cc6)))) (q (q (q (w 0x1abc172802102b7 0x1aec098812d130a 0xce440f81c705f6 0x1f6c28285410f6e) (w 0x10040c2412d854a 0x1f8c09684950263 0x4b601d80030102 0x66401080a702b5)) (q (w 0x1abc60d8d7901fa 0x394417d86bb130a 0x6a62eb803a82b7 0x21e47518cb71769) (w 0x21dc3e081a9138e 0x175c4e3815a8353 0xa9400185050a82 0x1dea0adc03b0352))) (q (q (w 0xc6c3e08721032a 0x6a60ad812d0076 0x71e3ec81950f21 0x12420e8c92f0f91) (w 0x1cfc0ecc6c51282 0x2cc0e381d11d1a 0x271c08d84a70e42 0x56c25581a90bae)) (q (w 0x39ca01dc03b025a 0x6ac129864f0096 0xcd460d8529102a 0x1ab407680e5066e) (w 0xe244dd84ab16b6 0x1fb46968277054a 0x4b63fa87e30fb6 0x1d7a0adcd2d11d9))))) (q (q (q (q (w 0xec0ad803b1636 0xd74129881482b7 0x5f409286b11ce6 0x39460d83910332) (w 0x26ec356873b019a 0xa94255838910a2 0x2d6c09a89c68353 0x9dc0ad803f0c3e)) (q (w 0x1ca2107c03b10e6 0x1b14356865f0afe 0x6a410742318676 0xc040803b025a) (w 0x14844a4412d82b6 0x1ba0adc12d0076 0x12641b58b991b6e 0xec0ad86110d76))) (q (q (w 0x724175406f825a 0x14a44a6415b81da 0x8140ad864f0772 0xccc18b80fd0336) (w 0x16b420885c519a6 0x197c39d83910b62 0x15041c488510d5a 0x138c15284ab0a0a)) (q (w 0x57443c40fd82ca 0x1d5438088690f82 0x18444d684a7026a 0x12ac01f812d0c3e) (w 0xa102c06f10ee 0x1bc096803b01fa 0x8c43fd40fd840a 0x3f4096c3890352)))) (q (q (q (w 0x1bc01d80030102 0xee00184df040a 0xea037c2770b25 0x12aa001c0030be2) (w 0x51201dc2a5057a 0x382c01d87db0676 0xa94428873b09ca 0x9a446f403b8956)) (q (w 0x9f419a81f68103 0x18d40cc81cf0156 0x1ab460d8d790e8e 0x1cec15283910712) (w 0x184435d80e910a2 0x4820a2c0d901fb 0x3344df4121824a 0xc0f441998302))) (q (q (w 0x83e38c88da840b 0x94e3d687cd0fa1 0x156a134c06b0e6d 0x17cc2264205840a) (w 0x224c040807b057b 0x67c10784e50fe2 0x1cec152839105c2 0xc043c3419f90a2)) (q (w 0x51436942c991c2 0x13942d8883f0e3a 0xbee15288510e76 0x115c026c04d07dd) (w 0x26b44b485b10826 0x159c74088510e76 0x20fc38e83bd0a92 0xa740268b8a862f)))))) (q (q (q (q (q (w 0xef42a48567062e 0x26b44b488651d02 0x21bc435883f0e3a 0x814434887114ce) (w 0x184435d887301d2 0x128c03d404d8006 0x944d78ea901d6 0xa941c88a8b05c2)) (q (w 0x160203dc8510e76 0xa3c24543178006 0xe8c06c8392851f 0x19d452080fd039e) (w 0x1a043a085db15ea 0x1c74545864d0cfa 0x1aec0748391107e 0x1cec27285b10c22))) (q (q (w 0xcdc19a82a510a2 0x2044740880881b3 0xd7c4d740e98336 0x18d406c844b1306) (w 0x2a2c170808101d2 0x20fc38e88510e76 0x26ba06cc2a50006 0x13942d885f3028a)) (q (w 0x20fc38e88510e76 0x36409580e9854a 0x8140268617062e 0xc0c72840d98006) (w 0x36630886bb01b2 0x1ec2d685f304d1 0xa94428873b033e 0xc06c82050452)))) (q (q (q (w 0xbec040407b809a 0x79c0f8408185c2 0x9447088b50592 0x1ec04085f301d2) (w 0x364102822905c2 0x3643f2804d0006 0x2bba026c6110d76 0x21941c5898305c6)) (q (w 0x21bc43888690d6a 0x1a459e407b8006 0x1ac1af8ea90332 0x12ac54589ad12d2) (w 0xc428873b007e 0x1a40c54081854a 0x2041f680d98332 0x10fc03d82a5135e))) (q (q (w 0x26b44b482e103d2 0xfc00188510e76 0x21da040c04d0956 0x1418d40e98376) (w 0x3a403d872f0ef6 0x21c443988790ac6 0x1cec30887490e56 0x134255800310a2)) (q (w 0x1ac39340058102 0x35e4090898081d3 0x48612087f281fb 0x51644a89ed11b1) (w 0xe2435680fd079d 0x67e0268081000a 0x6241c3803b1169 0x12ac08f8ea90242))))) (q (q (q (q (w 0x1cec04082a5135e 0x67c01f800510a2 0x26bc06c8003009a 0xfc00282a5033e) (w 0x1cec4d68969009a 0x41c002c00310a2 0x16c41638a588077 0x39412a8459030e)) (q (w 0x72c518852301da 0x2be443888730c5a 0xb84435886f14ce 0x1cec54583891332) (w 0x136002800310a2 0x1aec47182d711b1 0xe2435689990c22 0x386a040c0050006))) (q (q (w 0x7844df81251302 0x12ac0268081147a 0xe2435682e10076 0x78411f4005800a) (w 0x10ea01dc2a50416 0x1364398005027a 0x13602685f10009 0x1db2040c5050255)) (q (w 0x20402640d99222 0x3940a1404d800a 0x11746208b690096 0x57c270846b0cce) (w 0x103474a849d096e 0x7a44328869077a 0x25a4255880510e2 0xc4d687011612)))) (q (q (q (w 0x4f40bc87f8820f 0x14141f6811f9d06 0xdba095c04d000a 0x3a5402a80e50a8e) (w 0x26b43808e73137e 0x12ac2068e7b1c16 0x111402ac8510e76 0x7a409ec2a503a2)) (q (w 0x41c0958199011e 0x13400285050006 0x14282811e8257 0xdec270411f809a) (w 0x47419d8a87096e 0xc2c08f81211d06 0x18443aa804d0256 0xd7439e411f8006))) (q (q (w 0xc438804d077e 0x17c4095887910e6 0x1ab407e404d800a 0x4ac026811f0712) (w 0x3f60cd8310809b 0x1f4a08fc1bd0099 0x13431a83391a5a 0x18fc30f411f823e)) (q (w 0x12dc09980df09c2 0x10345dc877b0b1e 0x7a44348865157a 0x2c244b482e110e2) (w 0x47c255803f135a 0x4ae02680030c2e 0xcdc07281c303ed 0x12c4df8255066a))))))) (q (q (q (q (q (q (w 0x22dc09f80548097 0x15625588510e76 0x28f4349804b1289 0x9dc0f480550416) (w 0x214439d83911332 0xe2435682a502b6 0x1fd2025c4ab0006 0x4941ae81691302)) (q (w 0x238c51e8693137e 0x3f409582a50096 0xe244cc80050a0a 0x1608f8003009a) (w 0x12e02680030702 0xc30886bb1b75 0x1fea02ac04b000a 0x26fc09281691302))) (q (q (w 0x15451e869314c2 0xe244cc8005023e 0x1e74026804b054a 0x1ab432f811f0096) (w 0x15cc002c04d0712 0x1dec0948a408097 0x2adc26f828310de 0x21cc002804b10ee)) (q (w 0x24442c7404d8ab6 0x1cac43b810f0a3e 0x21bc308804b05b6 0x21cc002861709be) (w 0x175417e4055809a 0x114c2c58cc91726 0x21ac40288770a3e 0x15cc30887490e56)))) (q (q (q (w 0x3345e18177085a 0xe2c397877b10fa 0xc2c002886f10ca 0x21c443988790ac6) (w 0xc02a86110e56 0x1c2a02ac04d0956 0x152087c0cd07ce 0x1b0a02ac00509be)) (q (w 0x12ac01f804b0d82 0x21e2026c04d00aa 0xc438804d0e7a 0x136439805504ee) (w 0x1cbc03b854507dd 0x137c0264055846e 0x147c20f404d800a 0x4a60e482e8823f))) (q (q (w 0x543748e230e09 0x1e0c0998c5b0d7a 0x1f2c3dc811e8257 0x207c07d875f1396) (w 0x137c30886bb0c6a 0x12c0028617009a 0x1406480fb8ab6 0x1e240ca87d0823f)) (q (w 0x1e1c3a8877c827f 0x1f143a887ce8287 0x50e2558143032a 0x4ac0adc1d1027e) (w 0x1341c182bb09be 0x3ec00180050eb2 0x1124329411f823e 0x10dc64283d30596))))) (q (q (q (q (w 0x9f45288a770356 0xcec1be8a870a0a 0x1fec1408417171e 0x1fd43f987db0fda) (w 0x1c74026806b0ff2 0x1d2435d883f133e 0xc07d84ab0c22 0x26ec24786468257)) (q (w 0x13fc25b829b09c2 0xcec2b1852b1b8a 0x3a0c2ef811d0242 0x20fc4cf812b0c0a) (w 0xfc026800505c2 0x57e001811f01f6 0x1c2466680490425 0x1b9c34580f1024a))) (q (q (w 0x33f41be864d10fa 0x36ec19d8b8f04fa 0x1aec2ef88c511d2 0x3c630887550e92) (w 0x21f4373808f021d 0xc1c486ad02be 0x162c2608368821f 0x14ac21b82830ede)) (q (w 0x7ec528837d16b6 0x3c408789c7038e 0x1342ef815f0f06 0x1d543a486bb014a) (w 0xc08f80fb0c22 0x1e440cb87b4814b 0x29408782ba81e3 0x21b43c540a581f6)))) (q (q (q (w 0x3ec052810f023f 0xe0a052c0050ae6 0x15464c410f8eb2 0x4fc2e783390ede) (w 0x25a4002804d021e 0x184439586bb135a 0xc07d83891332 0x1bec1d5410f814a)) (q (w 0x1d640878383150a 0x29402680050006 0x26ec05387ba821f 0x26d402787990c8a) (w 0x1954326870d037e 0x251412a801d0386 0xcdc46a8e271946 0x173c3948dbb066a))) (q (q (w 0x1aec026800504ee 0xe244cc80fd0c22 0x760528003021e 0x14c3cc80ed0251) (w 0x9cc421867f037e 0x20dc18c8a5704e2 0x384419d8a61067a 0x7446488ef11c6)) (q (w 0x1ab402680050256 0xe244cc80fd0cbe 0xc07d84ab021e 0xc22002c04b014a) (w 0xfba00ec51707ea 0x153403488650782 0x36c3228049045e 0x9fc326801d0f3e)))))) (q (q (q (q (q (w 0xa74066887d0ef6 0x70417282e9054e 0x25a413782391256 0x41c55b86350d5a) (w 0x140918389135a 0xc438886b100a 0x12603587e310ee 0x12e0e0826f1255)) (q (w 0x13600182e5156e 0x239c41483ff11bd 0x48c30b858d009a 0x20fc38e83890d5a) (w 0xa94428873b0722 0x20400280030092 0x197c4c5404d8092 0x1ac2db87eb0712))) (q (q (w 0x20602482a5000a 0x4f42828d3f135d 0x1cec034808f03a2 0x26b4428819912d2) (w 0x16dc255803f054a 0xc0248081009a 0x743cf4049800a 0x21bc432838b18c2)) (q (w 0x2c24207802510ee 0xb8402484df135a 0x31843c9404d800a 0x133c4e5801d0716) (w 0x103c0128e51103e 0x26b458486110d76 0x14170804909be 0x1aec0268499009a)))) (q (q (q (w 0x4cc0ad404d8c22 0x16dc00182e10176 0x32426f8081800a 0x1dc2024c049009a) (w 0x1f9c11b804d8802 0x1fcc10583891332 0x1403580030fc6 0x328c4e540a58092)) (q (w 0x6a426f40bb86ba 0x20bc147802481b7 0xb84437858f0ef6 0x1dba076c0490c2e) (w 0x1aec4a4881f0802 0x1402486110a42 0x41e200878e81f7 0x2640a1410f84ea))) (q (q (w 0x16dc43880ed10d2 0xc1c486ad01f6 0x4cc1294099800a 0x1b5c0bd40ed827e) (w 0x1a4c52b8e590396 0x12404c80ed0176 0x1aec07d85b7014a 0xe2435689990c22)) (q (w 0x163a04cc0050006 0x185c3e08193032a 0x12406d80988177 0x12605280fb0176) (w 0x79404cc29d069d 0x22040e081e305ca 0x1d1c13782391256 0x185c00182e10c6a))))) (q (q (q (q (w 0x1443588050246 0x14ca052c3890d5a 0x7941d280db96f2 0x7040f18aef1a16) (w 0xd04137892b1102 0x163431a8747068a 0x21ac40286050246 0x2144545886f10e2)) (q (w 0x1402480030ae6 0x9cc04c40ed85c2 0x18d43a382e50472 0x24d204cc3890d5a) (w 0x1c9207dc20704e2 0x18d43a380990682 0x185c002858d14ce 0x72c43588050c0a))) (q (q (w 0x266407d88511516 0x21c443780490712 0x12c3a340998006 0x1ab409180031836) (w 0x292025c0050712 0x12c04cc09901da 0x23940e583748097 0x1aec0028c1b0096)) (q (w 0x2641c486ad0c22 0x1242f880490ae6 0x2ec0d480808097 0x15cc025804907da) (w 0x12602485f10092 0x1c92025c5a91721 0x1aec72887470686 0x3ec4288a8b0c22)))) (q (q (q (w 0x1aec02483b48103 0x12407440998c22 0x129c30f40a58006 0xfc002807b092e) (w 0x214439d80990956 0x189424b86a680f7 0x14052811d0e8a 0x214439d83890cbe)) (q (w 0x1ec15280990092 0xfc1708602814b 0x125c23840bb8132 0x2640cc8091000a) (w 0x2ec052807b0092 0xec11888e8814b 0xe2435680a500f6 0x35fa01dc0030092))) (q (q (w 0xb94174834304e6 0x184435d8e510e8e 0x15ca03dc3890d5a 0xd7418a40a58076) (w 0x23544708ca30396 0xec06440bb8956 0x1c8409f40e98132 0x236444a838b0dbe)) (q (w 0x10040e340ed8956 0x1140a181d081f7 0x2c2407683fb05aa 0xec022c401135a) (w 0x1404c80e90006 0xab201dc03b0ae6 0x72c25382e901ca 0x201443786bf10ee)))))))) (q (q (q (q (q (q (q (w 0x1c041c486ad000a 0x2642558049135a 0xcec18c40e58076 0xc52076c8c511d2) (w 0x3b405d833b0a56 0x1d5416784ab0396 0x3941c489990c22 0x2640018049000a)) (q (w 0xe05280e90076 0x10043bd81950f81 0xcec0ec84de8077 0xe2404c803b01f6) (w 0xee0018049000a 0x2c32052cad30a5d 0x187c25389c71c96 0x21e404c803f000a))) (q (q (w 0x2ee00184df0092 0x1ac05d812d09bd 0x124001803b0132 0x23d40878a608133) (w 0x12401d809910ee 0xe00185f1000a 0x582002c41d095d 0x33f42a1403b8006)) (q (w 0xc14f404991d2 0x1efc2d0884c8133 0x3962ff80bb8006 0x39aa074cd2d10b9) (w 0xce460840ed99ca 0xccc40b40fb8f7e 0x4a63548974821f 0x1ba207dc0fb10b9)))) (q (q (q (w 0x3ec42641298252 0x17d402b40fb8006 0x4b607c887c8257 0xedc2ab8df9179d) (w 0x293466c82cd0436 0x1f543a381c104de 0x1ae430081ff1bbe 0x1f9c39180371186)) (q (w 0x300c494806b0fe2 0x284c736413d8176 0x1fe43f3813d0fe6 0x24a403587f50fe2) (w 0x350209ec0bb1806 0xbd436481330552 0x377c1f980210716 0x1fac30085e303fe))) (q (q (w 0x1bfc3f687db027a 0x24a44b2883f1432 0x2ec4d68b091806 0x1fe428f89110ee2) (w 0x1fc4308872b0fce 0x4f603587f50fc6 0x36209fc94b10ed 0x1f5a06cc51f06ae)) (q (w 0xb4c3c781438dde 0x131c2d280d882bf 0x1dac3e6836481b3 0x1aec03689c70752) (w 0xd5c3d541698c22 0x5a426385a501b2 0x7fc1e487d502be 0x180409f86110e56))))) (q (q (q (q (w 0x227206cc13d0176 0x147c50989270ffe 0x23d20afcc031252 0x1240af878f0602) (w 0x4fc06c81e90592 0x12605d860103fe 0x1b444058ce51785 0x3340828101029e)) (q (w 0x12443e86e7025a 0x4f405d860103fe 0x36630080ba8093 0x21dc437883b0ef5) (w 0x19640518014825b 0x274c01081c10d92 0x1e041c58bd90ed2 0xdc3a382830efa))) (q (q (w 0x26b43808b0912ca 0x300c494851f11f2 0x279c488877c827f 0x3ac20a7cc030a3e) (w 0x147c09f814f1426 0x4fe601892913ce 0x21f409f81fd1135 0x4fc3218786827f)) (q (w 0x17bc481413f90fa 0x397461a414f911a 0x117c0a7838b0522 0x4fc06680f902bf) (w 0x1cec06c81ff1162 0x1244d688511612 0x1ba2024c13d0176 0x36625d83c9006e)))) (q (q (q (w 0x209413580930dd1 0x70409fc5690976 0x354406c88e306b2 0x4f405d860103fe) (w 0x60206cc04911b6 0x76c0d081698122 0x7fc5ec80cd027e 0x2c2406c88b90c02)) (q (w 0x12ec44b88db135a 0x12605d813d0092 0x12406cc5f50175 0xee2fa803a8093) (w 0x4f63fc82f51481 0x4fe1fe84c50919 0x1242fd413d827a 0x41445140498176))) (q (q (w 0x3ee07d804882f3 0x131c60889090509 0x1f8c3fa83dd10a2 0x12403587f90fe2) (w 0x5ec2fa80fa82f7 0xa8c64c8c1082f7 0x5ec0de8e1d008e 0x24f460840478092)) (q (w 0x1240de80470fea 0x4a409980ec808f 0x38cc38381ff100e 0x11c71a8e310c02) (w 0x122076c04901f6 0x3ec2fa80ed1226 0x4a6696804881db 0x21c0ff82670301)))))) (q (q (q (q (q (w 0x236c45c86e90c02 0x2c2409484bb112e 0x11c71980ed135a 0x244c07d85fb01f6) (w 0x1eba023c0e50092 0x21c3e980d30f9a 0x1dec02a88708093 0x21e243838280ab)) (q (w 0x12aa02ac05510c9 0x11c03587f1027a 0x3b6001856e81cb 0x1844072872b0c75) (w 0x1ac3fc87f10a3e 0x39404c804681cb 0x211417b86588133 0x53a072c08f10fa))) (q (q (w 0x122c0f4846b186a 0xbdc38540fb8956 0x21f4373808f01ca 0xc02380570132) (w 0x1fdc2b08a6c811f 0x39624581331262 0x95c101882717a5 0x347c069806900b2)) (q (w 0x39a471a83cc8253 0xfc55384dd025e 0x4a4001804700ae 0x300c4f3897b01ca) (w 0x11c02b8e330e46 0x23c04c82770006 0xc02380570bf6 0x33c65c831a81cb)))) (q (q (q (w 0xe2409980fb019a 0x26b45848c0313ce 0x22644ba40cf808e 0x5fc0928a570676) (w 0x32e44a2810100d2 0x1aec06783811b76 0x300c308838912f6 0xc02380571c66)) (q (w 0x394047809904ee 0x11c00180570bf6 0x33e09a82ba811f 0x3334072c20317a5) (w 0x34c03681250122 0x33c0e3833b1a3e 0x300c4f3812d0576 0x15c04c808f0e46))) (q (q (w 0x15c2fd8003008e 0x56a036c0470006 0xcfc05940fb83d2 0x12ac0698069028a) (w 0x3ec0e3833b0576 0x15c60189e7025a 0x1b42fd8003008e 0x11c04c800300ae)) (q (w 0x12a4311406d811e 0x80c5e9812f1872 0x34c034805904ae 0xc02380571a3e) (w 0x1ca407840fb950a 0x25ec35d812d01f6 0x33c601861113ce 0x23c54280470e46))))) (q (q (q (q (w 0x11c076809900da 0x32e40348144819f 0x15415d80f901a6 0xe244f3897b12ca) (w 0xc02b84ab1806 0x1b40678a85008e 0x15c2ff8099011e 0x12202ac003008e)) (q (w 0x21cc71986e910ae 0x15c03587f50976 0x11c08f8003008e 0x11c02b85f500aa) (w 0x21c24540478006 0x15620080468093 0x250c0358495008d 0x1ae4a180470262))) (q (q (w 0xc035812b01b2 0x1e2465e87d080d7 0x1df465e87c480db 0x8dc40f876e810f) (w 0x1aec036820b010e 0x1b61c489990c22 0xd5c3cf881f0f25 0x2ec263860103fe)) (q (w 0x184435d8047094e 0x2702043c5190ab6 0x1efc27087551a4a 0x21843e188530c22) (w 0x11c2c68003109a 0x122422384e0811f 0x26607c83fb05aa 0x21c39180dd0ab5)))) (q (q (q (w 0x1e0c04c40cf808e 0xd3206cc04700d6 0x299c3a3826f04f6 0x24a4023877b10de) (w 0x1da2076cc030e3e 0x272c3c987c908ea 0x184435d8635103e 0x3b430081ff099e)) (q (w 0x15406c80cf0f62 0x156c043808f008e 0x1464043808f0bfe 0x1dbc2408790819f) (w 0x9d43bd8781110e 0x156206cc9c70ed6 0x21a4437887100ee 0x59403688650ef6))) (q (q (w 0x1c8c30081ff01b2 0x23c0678055008e 0x21c04785ff010e 0x1e3c13a814280db) (w 0x154067806d10ee 0x100404c82ba80db 0x15c035804702f2 0x397203bc00300da)) (q (w 0x53c22f8c350716 0x1642008096810f 0x1ac0238d1f01a6 0x1dc001806d00ae) (w 0x1dc02a82ba80ef 0x129c15d405580da 0x414719817d164a 0x1ac0018057008e))))))) (q (q (q (q (q (q (w 0x1eaa02ac06d00aa 0x1b63d087a517b2 0x1de4d68b09084d 0xee02a803b00d5) (w 0x9d4035c4010ef1 0x15c3df83390ed6 0xec0238003109a 0x17ec01dc0550bea)) (q (w 0xec001856f0176 0x234c45d80108007 0xee18680028023 0x22a2023c4a90f51) (w 0x217420787f5075a 0x11c4d840558006 0x31405c40478006 0x11e001804717ba))) (q (q (w 0x23e46f804111e9 0x239c47485f9159d 0x180a04cc6110e92 0x23c47640b9807e) (w 0x1dcc53a89f88177 0x33e0018bbb0662 0x2382069c0410ff5 0xabc00140d989ca)) (q (w 0x3c6158800281db 0xa07cc2b30005 0x89c00140fb86a2 0x4a61118002823f) (w 0xa095c6fd0005 0x54c001412d82aa 0x4c60a88002825f 0xa09ec14d0005)))) (q (q (q (w 0xc840014143864a 0x5260a48002828b 0xa0a6c3290005 0xcbc001414f865a) (w 0x54e195800282a3 0x8520aac3310005 0xec15541658076 0x65e15b800282f7)) (q (w 0xa084c1090005 0xae400141998442 0x6a615a8002833f 0xa0ddc31f0005) (w 0x268c00141bd8646 0x73e4d28002837f 0xa0ecca050005 0x1d8400141e1973e))) (q (q (w 0x79e264800283c7 0xa079c0f30005 0x308400141f197ba 0x7fe3b9800283fb) (w 0xa102c9fb0005 0x206c001420b87ca 0x85643a80028427 0xa10dc4d30005)) (q (w 0x334400141ad835a 0x88e60380028443 0xa113cc790005 0x2bdc00142298766) (w 0x8c64238002845f 0xa11bcd7d0005 0x227c001423f9122 0x94e01d834e8483))))) (q (q (q (q (w 0xa133c03b101d 0x18f40014269914e 0x9f61ec800284f7 0xa13fc8b30005) (w 0x33dc00142819cee 0xa161cf80028507 0xa148c4f30005 0x232c001429b918e)) (q (w 0xa9649d8002853f 0xa154c8cf0005 0x1a7400142ab906a 0xabe2bc8002855b) (w 0xa158cd310005 0x23ac00142b39d2e 0xade5748002856b 0xa077c0ef0005))) (q (q (w 0x23cc00140198032 0xb1e47d80028573 0xa164c4250005 0x85c00141138226) (w 0xb2e4198002842f 0xa167c4d70005 0x161400142d392ae 0xbd658f800285b7)) (q (w 0xa17bce9d0005 0x110c00142fb9b56 0xc064d8800285fb 0xa10fc21f0005) (w 0x283c00143038b6a 0xc3648580028617 0xa04ec09d0005 0x245400142438486)))) (q (q (q (w 0xc5601d88488623 0xa18bc3710005 0x24640014319922e 0xc7e48d80028637) (w 0xa190c91d0005 0x22400143239776 0xc9649080028113 0xa144c2890005)) (q (w 0x91c001432990be 0x4e0098002848f 0xa01ac0350005 0x18dc001432b8c2a) (w 0xcbe72d8002865b 0xa198c9330005 0x1fbc00143358762 0x84601d82108007))) (q (q (w 0x152a17fc03b05fd 0xec11943378076 0xce601d8d868467 0x140201dc03b00f5) (w 0x318c2d8407b8eae 0xcee07080a90156 0x6b619181ad00f5 0xc9409584230605)) (q (w 0x181c07583368607 0x208446488db11de 0xcde1c4867710ba 0x99219ec28b1219) (w 0x3ac26d82eb00d2 0x16aa132c6ad0cee 0xcfe63188631aa6 0x237a1a0c26f06cd)))))) (q (q (q (q (q (w 0x1b1460c43459d42 0xd3e1ca8240869b 0x200c1c582c11095 0x181c70d885b109e) (w 0xe2433b8a1f1856 0x189c0ea82f88583 0xccc0a643518a7a 0xda6050815286cb)) (q (w 0x22aa1b7c3890d8a 0xdd60dd837181e2 0x218a1bec95317d5 0x53a1c0c8590082) (w 0x213a1c9ce510666 0xe5642c88531d02 0x236c45c8e81112d 0xeae51c8212873f))) (q (q (w 0x7c60f8837d0299 0xd7e446835f1171 0xeb6391840d0756 0x4a418d82270231) (w 0xeac0ff8212844f 0xe6c38b86cc8763 0x168c10843b38d22 0xed670f8ad08423)) (q (w 0x16fc35987110559 0x29142ba81130e46 0x1c8c1d841138252 0xefe14c81528763) (w 0x23a467584e50421 0x1bb4601871f11c2 0x180a108c3890cee 0x24c19a43d3848e)))) (q (q (q (w 0x202a1ecc2250622 0x49414181cf08ee 0x60a1eec149027a 0xf62082c1050126) (w 0x55c45b43e58762 0x88425b8561178e 0x286c19241e183c2 0xb5460242218252)) (q (w 0x108417b86d90986 0x33c18082b9055e 0x1c8c30181ff0442 0x131c2a984b08443) (w 0x1b5451080d885ef 0x394419981530532 0x1aec10180990176 0x101420c82f70c22))) (q (q (w 0x24fc4fc88510e76 0x2c0ff83010252 0x27e420c82d50442 0xc040ff8129127e) (w 0x1205dc2210016 0x16f446140058986 0x91418c40d9845e 0x364188802f19b2)) (q (w 0xcd415682a90d8e 0x664181402f8252 0x3642e0815481b3 0x88605d802f09da) (w 0x12d4117c05d0359 0x3cc0aa81a50442 0x2ec01784ed01b2 0x3ce55084b081b3))))) (q (q (q (q (w 0x244fc85c106dd 0x2ee05d802f01b2 0x4a419a8a8f0abd 0x6ec45540d98e46) (w 0xbde1ba836e8443 0x11a4181cd3505a9 0xb441b780c517f2 0xc9417b86dd0c06)) (q (w 0xbde0cc810901b2 0xc461b7891f06f9 0x1fcc06680330db5 0xe5c214815708d2) (w 0x18bc13184cd0ac2 0xdbc48f89530f52 0xc4436e860305a2 0x3641c482f70016))) (q (q (w 0xce08482030176 0x34e3f880d30fe5 0x22d445f8041116d 0xbde7408e9285a3) (w 0x52c168809902ae 0x1c7c0198203076a 0xc9405d80d91806 0x14f40fa826a8623)) (q (w 0x100471541f598de 0xc94188834103ea 0x184435d80330212 0x22e2188c0bb01b2) (w 0xbdc1cf42d185a2 0xed4168809902ae 0x364601871f0406 0x1f9c74087ea82af)))) (q (q (q (w 0xda217bc7f10fe6 0x9bc29e81b5057e 0xc4400581570e8e 0x42401986110d76) (w 0x53a019c0bb01b2 0xce01980d98c82 0xca20abc2311351 0x3e411b42318c82)) (q (w 0x136c3398dd48623 0x9403483198a72 0x197420781d7067a 0x197418c41d7935a) (w 0x8c218cc025135a 0x135405d812903ae 0x75e08480330622 0x1f9c099840f0b71))) (q (q (w 0x8c63f887f9028e 0x103c18c8ab70b3d 0x8c40eb826f0516 0xc4426a81290176) (w 0x30620ebc1090066 0x8c63df88630692 0x1f1c03481c104d5 0x55c43141c189b6)) (q (w 0xcc207415790a6 0x26b432e81c08633 0xcdc0ab80250712 0x80c0198319004a) (w 0x4a405d83d103ae 0x1cb41f541578332 0x1fcc3fd87e70fd6 0xc642b481568633))))))))) (q (q (q (q (q (q (q (q (w 0x4a410180bb03ae 0x191c099858882af 0x214c3df83cb17be 0x26b41c4865d0382) (w 0x706146840f004a 0x1f9c3f58d771ad5 0x13540e081d78fe6 0x42409480bb0622)) (q (w 0xcc0ab840f004a 0x136c71d8dd48383 0x1974012853902e2 0x2bcc1664311935a) (w 0x1a418887f10fce 0xa42166c02503ea 0xb34137828d0f46 0x4240ab840f0382))) (q (q (w 0xce01980bb0252 0x1efc4318b05109d 0x36205dc85310b6 0xe0442e40338066) (w 0x34c3fa415790b6 0x18cc1f182da81a7 0x1043c341c1898e 0x106288878b0f12)) (q (w 0x30ac37086390c3a 0x34c4d6865d02e2 0x7060e08157076a 0x5c4034834103e9) (w 0x26b432e86110d76 0xa741e081f6859b 0x26d458e856b0162 0x27745588a590b5a)))) (q (q (q (w 0x1fcc3fd87370fce 0x1fb43f887e10ff2 0x180c22082cd0fb6 0x4bc19280170382) (w 0x6f40848203024a 0x1cec60189290066 0x280a19bc12910a2 0xe5442d43758186)) (q (w 0xdd40da802a8703 0xc74455813305ba 0xdda015c48317d6 0x120c24683fd1bce) (w 0xac1da86e10082 0x197426c802502e2 0x18e406689ad0e02 0xbdc0928c2b0702))) (q (q (w 0x9b2015cc030e3e 0x56436e80c30606 0x18e401582cd1bce 0x136461580250702) (w 0x1c0438f833705ee 0x6f44d68c030cba 0x80c09481090332 0x532015c033024a)) (q (w 0x19040f840418c82 0x1aec01582848187 0x7cc66c402b8c22 0x4cc323415983f2) (w 0x7ce0128a1f1856 0x16520fcc6470de9 0x2b0a136c34d0e6a 0x9b2060c14d0182))))) (q (q (q (q (w 0x1acc2b080c10666 0x9bc01584c700aa 0x30601981290482 0x9a4014822703f1) (w 0x9141ad8a9505b2 0xa2c1bf42278666 0x181c2c4424589de 0x2bfc118426982e2)) (q (w 0x914134866d0d76 0x89c0a6829901f2 0x103c012826f0252 0x1fec28f88fe844f) (w 0x89c3f887f912fe 0x138c2078055004a 0x9bc06083171cd2 0x494096812f0482))) (q (q (w 0x306094802b0066 0x18ac0fc81390fe1 0x2541e6813303c6 0x379c10b808900b2) (w 0x534623833305f6 0x103c02a85bf0b66 0xeac094802b024a 0x103a02ac0330182)) (q (w 0x14dc48040598056 0x25609481b3058e 0x8c2060c49b0049 0x30433241b390ae) (w 0x16404a826f0366 0x156019812500aa 0x4a4120859b0571 0x9c014821a8183)))) (q (q (q (w 0x35dc63087948053 0x191c37a87e10ff2 0xa41a680d50dee 0x53418d82d90666) (w 0x8fc2df81a71a92 0xf1c137828d0182 0x494096812f0482 0x9414481290066)) (q (w 0xa60158055081e 0x45c6f38d3d0661 0x1540148113012a 0x293c3fa40298066) (w 0x1d2456181f30b8a 0xe403340558c22 0x9a40b7808d0c8e 0x2b6c3db4039804a))) (q (q (w 0x9bc11840678ff6 0x15403386070072 0x26b41c4865d0d8a 0x6f42078325004a) (w 0x4b401581250212 0x2b5a01cc033025e 0x2b0c31985bb0f7a 0x156263812d1592)) (q (w 0x1fc43fc81390fe9 0x1540a681f30666 0x191a02ac125098e 0x9450f8c2b0c3a) (w 0xac2078125011b 0xd2431a40958066 0x25406ac7fb0f6e 0xa4207803900aa)))))) (q (q (q (q (q (w 0xb5201cc0330056 0x234362806703ce 0x13b420781250712 0xe4019802b0052) (w 0x191c09980ba8057 0x197450f8c2b0c0e 0xe601289ad0e02 0xac02c802503ae)) (q (w 0xa601981250052 0xa401f86030191 0xae1c388e08053 0x424192833d09a9) (w 0x1fc40f787e68067 0xae4023831680ab 0x16609482ad0abe 0x17cc0128d4507b5))) (q (q (w 0x3cc2638157076a 0x26b4584865d0c3a 0x80c0ff89f9080a 0x2563918059019e) (w 0xe2c1338d5b11b1 0x1184051814b1a32 0x5cc2f98025127e 0x124c04a86391856)) (q (w 0x286473d865d133e 0xed40ab84b7107e 0x3cc0678203098e 0x26b458489f9080a) (w 0xa4391805903fe 0x80c07984c701a6 0x7fc3918059019e 0x138202cc029092e)))) (q (q (q (w 0x157c61c84a9060e 0x6f40e040958252 0x16404a81250406 0x7c2051c0290e46) (w 0x16404a831f069e 0x25605180290e46 0x19c09285f30119 0xa41c486c5012a)) (q (w 0x1474164409580b2 0x27744e4850d04de 0x1fec3db8d771252 0xb0460187f11d36) (w 0x25406085f3004a 0x164092812f025a 0x16639180290c0a 0x2faa04ac333077d))) (q (q (w 0x9432081530872 0x1641d880290be6 0xac46c40a3863e 0xae16883b517b2) (w 0xa64199868f04c9 0x80c1c48155029e 0x1bfc05d80eb0056 0x17cc01289ad1612)) (q (w 0xec441f80290146 0x28c2f9805500b2 0x28e02c83b10052 0x17cc01280391055) (w 0xec441f86ff0052 0x28e051812500b2 0x145c18386130095 0x30605180290097))))) (q (q (q (q (w 0x26c2f3830500d9 0xa342ce825d0a02 0x33e14c83688137 0x1a40d6809b09d2) (w 0xe418880bb02da 0x26b458486ff0512 0x17cc01283890d8a 0xec441f80290182)) (q (w 0x11ac05182d500b2 0xc4401c816d00ee 0x17cc01283b100aa 0x49401480590182) (w 0xec42f980550072 0x16601480590182 0x15ca04dc203029d 0x7aa02cc02900b2))) (q (q (w 0xd740fd40a386f6 0x3a0c090811d0e7a 0x2c2c27084b707da 0xa402c80a30762) (w 0x123c32380768183 0xa406080a308d6 0x15cc02c803f0956 0x363c40540298052)) (q (w 0xf4c01440598e12 0x24c187880a8147 0x1af40bf8cab00d2 0x102c3d940c18262) (w 0x17241ef85c901be 0x3ce3088749004a 0x28c098802f0181 0xbe0148247004a)))) (q (q (q (w 0x5f40bf80930215 0x1e8c0a64113848e 0x24c137821b19ea 0x84c0a481a70fd2) (w 0xa4094822507b2 0x5fa017c02f0146 0x6fc3c1868306a6 0x2abc27886aa822f)) (q (w 0x44c723819f017e 0x1b9c123820b02fa 0x4861ef885c8227 0x3cc09080cf05cd) (w 0x1b143568749022e 0x91c01283890c22 0x2412067c0290dce 0x190419482910126))) (q (q (w 0x33e01480a3019e 0x1c2440587510da1 0x91c0128783039e 0x3ce0148149027a) (w 0x1a8c672841b0da1 0x228c1a0887a8273 0x183c09c83890d8a 0x18443a480f30242)) (q (w 0x4f40178247004a 0x48601480cf0292 0x18c209cc1391015 0x9bc0fa85e10e72) (w 0x241400680f90e8e 0x18d419981390126 0x4f42768247004a 0x3cc0b082890292))))))) (q (q (q (q (q (q (w 0x28c01780cf0242 0x45c012400d8052 0x44a017c029048e 0x1be41588087008a) (w 0xab44d68b09005e 0x334044809317f2 0x94341817d02fe 0x3402b8029048e)) (q (w 0x69c18d88a2808b 0x52407980878426 0xa40228131027a 0x27443a88e9e8113) (w 0x32c413786f116b6 0x2a9c43d81bd0066 0x183c32d82bb0e96 0x57c04986110e92))) (q (q (w 0x15c09c88a3019a 0x52404389ad1612 0x114098800d027a 0xa412380250112) (w 0x36044800d0236 0xab4154804717e9 0x2a8c2b983e5055e 0x34014874d0abe)) (q (w 0x4c41d540338252 0xa43a68033008b 0x3040124033801a 0x11e0198029048e) (w 0x27e449f80c506dd 0x342b9824703fe 0x3d2043c0290066 0x24c0c18635012a)))) (q (q (q (w 0xc0410183250702 0xcc0438c030e3e 0x190417e40898052 0xa640c589ae8147) (w 0x224051806906de 0x214439d89ad12d2 0xa41238033010e 0x53a043c00d0ae6)) (q (w 0x1adc31a408986b6 0x12dc5e381ce8147 0x49424784e10f06 0xeec2b280648183) (w 0x22e445b888d0f02 0x8e45e3825310fe 0x18d42708747096e 0x1b4235847308de))) (q (q (w 0x1240c080cd00ee 0x185c4d68b09107e 0x7942d7819d053a 0x7845f584d50b8a) (w 0x1c0441c8203037a 0x1cec4588125135a 0xcc060813110a2 0x91c012800d010e)) (q (w 0xc94049831f0052 0xcc0a4831f0186 0x1c2032c029010e 0x1b65e38e95077a) (w 0x1b445f8adb0f91 0x1b144d687010146 0x12c03240718712 0x4c4092802500e2))))) (q (q (q (q (w 0x91c0068033010e 0x12e00685730052 0x266c1da83330135 0x138425b89310316) (w 0x25a4012807708d6 0x3343088755135a 0x5f40bf80690ae6 0x12c0148247005e)) (q (w 0xce0068033008e 0x12dc066863f09c1 0x196c15d8bc710fa 0x49412380250182) (w 0x12c019857300cb 0x3402389ad1612 0xbc15d40338052 0xcc2b9840100ca))) (q (q (w 0x12c02389ad1612 0x28fa006c029001a 0xab4152832f0e46 0x4a40068037066a) (w 0x9bc75a87028053 0x4b412086b90f0a 0x4a40068037025e 0xeaa017c029024a)) (q (w 0xa4006802f0eca 0xbe320827c8053 0x552019c6010019 0x17d400640378452) (w 0xf3c017800c808f 0x2c49f85fa805f 0xcc0068199005e 0x8bc49f402f8052)))) (q (q (q (w 0xa940aa81a9142a 0x340148033005e 0x3b41108196805f 0x27cc09984ac8097) (w 0x1c7c17b863500cb 0x54c19985fb1806 0xbc014800d0096 0x3612025c1090406)) (q (w 0x2c24255802b02d6 0x1904015c3b5135a 0x340a985fb0406 0x26e3ae877e810f) (w 0x68203ac0751b09 0x21c02a40a383b6 0xbc02580330bf6 0x26a043c029001a))) (q (q (w 0xa64114832f067a 0x214439d8075010e 0xcc2fd8055076a 0x80c08481990096) (w 0x12e017800d0052 0x3362032c0650659 0x754032876b04de 0x53c0aa83330452)) (q (w 0x196006804b0486 0x21e14582870451 0xc3466c81db065d 0x26bc03a809b010e) (w 0x180402a81550532 0xa94428873b00ca 0x34014802f0096 0xde1218036805f)))))) (q (q (q (q (q (w 0xbe00685f5005d 0x241401385990401 0xcbc17682f316ce 0x3b42e881bb0452) (w 0x340178b0b06de 0xbe2025c1990212 0x974146850103b2 0x2fc0d4835104be)) (q (w 0x17ec01989f9127e 0x1960cc8109001a 0x4240ea825d0a79 0x1a46c289ae80eb) (w 0x3b42e881f50c02 0x12c032836f0532 0x214439d8b0b0212 0xa4006802f0bf6))) (q (q (w 0x1dac1378ce68097 0x22b401b814f0666 0xbc58580290096 0xbe00685f5001a) (w 0x161c300890f0bf5 0x424014800d1a86 0x102201bc02f037a 0x101c1d0888b101a)) (q (w 0x12dc131849f0942 0x30aa025c9ad0e02 0x26b432e81710036 0x18cc025805f0037) (w 0x18041af88b11bea 0x24a438f873b05ee 0x80c0928c0310a2 0x6f40848029001a)))) (q (q (q (w 0x342fd8037005e 0x1961a0826a806f 0xf3c043c17100d2 0x494097832503b6) (w 0x80c01b80d3005e 0xe2436289ad0cba 0x239a04dc029001a 0xd241c2408f811e)) (q (w 0xac00d82110752 0xb440478033076a 0x80c09280d30136 0xa40068019005e) (w 0x6e00685fb006e 0x131c561871315ad 0xbc0de8029025e 0xb7c2f482d48057))) (q (q (w 0xbbc29f8325016a 0x1a403281d503b6 0x1b1438f82f702e2 0x26b41c48c030cba) (w 0x49401486dd0056 0x6f40a181090406 0x6c30085fb1616 0x21a015c00d005e)) (q (w 0xe2436289ad0cba 0x4941c486c500ce 0xac03a802f1616 0x6e00680290036) (w 0xbc00d834f0299 0x3b40a288aa8057 0xde01481e88067 0x1ec3fe81b705f1))))) (q (q (q (q (w 0x3ec01b84d103aa 0x26b432e8033029a 0x90c014801b005e 0xce00685fb001a) (w 0x152015c3cf0055 0x27c0b840378c02 0x19743b5826f006e 0xbc0928365135a)) (q (w 0xa4019802b0036 0x40c196402b801a 0x344a015c0330056 0x26b432e817100d2) (w 0x15639b8060806f 0x6c09282f3006d 0xac14c8055005e 0xde00680290066))) (q (q (w 0x3a542198a2119d5 0xf3c1af89af075a 0x15401b803f0956 0x24a439d802b0532) (w 0x26b460188510e02 0xcc014802f024a 0x102014c00d0bf6 0xae00d80291616)) (q (w 0x3b40d485d10fd1 0x3400d80290056 0x81200dc047005e 0x347c19282bb0c82) (w 0x6c00681050dce 0x344a015c1550053 0xcbc0b4809105e2 0x3408280290056)))) (q (q (q (w 0x228c19240298036 0xa409e81491c72 0x2572017c00d0036 0x52409e828100b2) (w 0xcc0498d128067 0x1c8c0228c031252 0xbc2fd8019048e 0xa409e81490146)) (q (w 0xcba00cc01b001a 0x41401580ed0022 0x4600c801b001a 0x660e7829712b9) (w 0x1144d6870102f2 0x44092813d0292 0x91c00685fb0e46 0x3600685f50036))) (q (q (w 0x2ae2008c1030631 0x6e02f89f3091a 0xab410183cf0021 0x2332008c36f0036) (w 0x4426f401b84de 0x12ba008c155001a 0x4241be402989fa 0x4241b881290376)) (q (w 0x2ea015c1290376 0x9449f83191602 0x1ab44d687010bfa 0x4a40cc802b0712) (w 0x3400882990406 0x2ec58080ca805f 0xbc06289f90632 0xe2438086ad0056)))))))) (q (q (q (q (q (q (w 0x80c14c800d135a 0xae09480110332 0x137a017c1190309 0xdfa015c00d0056) (w 0xe4a019c30b0646 0xde1c486c50056 0xc0471581030139 0xac0088033035a)) (q (w 0x2f40174041806e 0x56415f828b016e 0x1040da87750ffa 0xac008800d006e) (w 0x29ca008c00d09be 0x17f449f402b851a 0xbe0948199001a 0x213c4298c950f7d))) (q (q (w 0xde3f0885b10c6 0x98c020c5350731 0x38a4078832503be 0x342fe839d09aa) (w 0x4a427581090022 0x3ac033404586de 0xdc1c489bb0d8a 0x3c401785fd004a)) (q (w 0xa64022802b09aa 0x424008800d06de 0xae0088b0b0252 0xdfa017c03302a9) (w 0x241c15683230afa 0xce015800d0022 0x249201bc02b02a9 0x53c19185d10ece)))) (q (q (q (w 0x4401b8907005e 0x137c019802b001a 0x126c4304011801a 0x6c55b402b8ff2) (w 0x94015808d028e 0x3409783250bfa 0x3200dc011024a 0x1364415402b8bfa)) (q (w 0x1c0400d802b004a 0x4409289ad0cba 0x11ac4a3401b8252 0x20ac015c0eb0696) (w 0xbe255812503d2 0xbc1e781031055 0x15c4d688510e02 0x44092801b0956))) (q (q (w 0x287c06a401b8252 0x941ce84d511ee 0x77c2fe80411096 0x494006812f064a) (w 0x13ac00881bd0212 0xe2019c01b0252 0x4a400685fd024a 0x20aa01bc0330022)) (q (w 0x17f4012803711ae 0x4a40088125001a 0x137c00d8b0b0066 0x1b14142801b801a) (w 0xadc6a440338712 0x9201bca450aea 0x4b40d0403980e2 0x1a4353821b025e))))) (q (q (q (q (w 0x221427189970c32 0x27418b811d01d6 0x27cc55c81330642 0x12ac0088125001a) (w 0x1e12020c03300ae 0x1a9c4cb812f025a 0x47404e81dd01d6 0x12ac0928ab90752)) (q (w 0x21444d68701005e 0xc40a0892c805f 0x2c0ef87e91a26 0x440068041005e) (w 0x2c2c01980570036 0x17fc00684df0066 0x2e00685f1001a 0x424008c01309bd))) (q (q (w 0x364009c00b001a 0x6bc0df82ba8037 0xd400d86e70d06 0x34009810d048e) (w 0x4e00684df0016 0x34084810d035d 0x440058149027a 0x17c4005800d0026)) (q (w 0x2e00685ff001a 0x23844748d1d1c19 0x2acc4dd400d90c6 0x46428896b05ca) (w 0x2a009c07d0015 0x2ad46d2401b9a5a 0x24d43cd402f8fea 0xc613b825504ae)))) (q (q (q (w 0x15c0188a27112d 0x2c601801312f6 0x8cc0b840138406 0x4c06c40318a72) (w 0x63416b84348067 0xd602b800b031e 0xd4020c2d70fe1 0x214435d897b12d6)) (q (w 0x15c00586111806 0x1b6453a8154806b 0xae01584aa808b 0xac3f88e850ff1) (w 0x24a44b5802f006a 0x15c0228c0310a2 0x4c00580330956 0xd614c81508057))) (q (q (w 0x32022c72303f9 0xbc02280991512 0x25ac01984ab00ae 0x300c428872b1252) (w 0x2c009802b0c22 0x17cc6d28024801b 0x34009c85112d6 0x2c55a885d0fea)) (q (w 0x393c018402b8036 0xbe3fa88210a82 0xce107808111c5 0x1f3a022c20302a9) (w 0x112023c00b0396 0x11c17582550532 0x15c25580eb0312 0x21444b58c0312f6)))))) (w 0x15c2a080410016 0x25ec30886bb1d06 0x2c428896b1806 0x83))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1139543212648317067),(2,120410818691186),(3,1805962143481282566),(5,46),(6,614090803521047522105674121331),(8,8486213926214093389871),(9,1121496366464679967),(10,657604719695413264),(12,57493857431431263328589562451298508826),(13,925728),(14,16980517017),(15,517972787932028935),(18,14362787926),(20,120410617741466),(21,594280738807035950764083011616),(23,5801363428893456301727408485425184),(24,5801031621064575450479878113320974),(25,1851434224064215164070882491140424548798222277193224175648),(26,103365502779443),(27,9335137998011389788328),(28,623992510004023400876776620058),(29,2535583481010590713603295122047008),(30,65289816583988174828748935),(31,1761313),(32,594282251735206907325923090465),(33,1139532211424223265),(35,126447528501276),(36,16980582545),(37,626464460925660559847383580678),(38,132501754593296),(41,58830448975883),(43,12214255649),(51,1441290429827121182),(53,132503365402640),(54,856730678145713062355036397594),(55,1657386792527921199),(57,10551749296938616569873),(59,8486484121852985401366),(62,9150666050926557913120),(65,391843407305375775),(68,1135006073687982234),(74,10335264819),(75,648596970684858415),(80,21476384800),(82,2535578530763325079249585648762914),(89,136349106503713),(92,1117019163639832609),(99,131951261278320),(100,10604134433),(101,15503638614),(106,138549068562462),(109,2434166482744992814041768730624034),(110,1139543212648317146),(114,1058470171876868139),(116,1080963969751310368),(119,1053945678844493871),(125,16980091061),(126,166042362306595),(127,409845160357314579),(131,136355616063504),(135,6973085458485666381838),(136,563016481593196636),(138,1040431580085157911),(141,16174481441),(143,15771984011),(145,16980517037),(149,98415552807026),(152,14698143899),(153,16979796113),(154,1139539908609597473),(158,10671579275),(159,86871687438366),(164,10671579283),(166,12617924778),(167,12617859226),(168,103366039781530),(170,11946770586),(173,1053968771272802337),(174,7708172341678216737237175869120541),(175,6937198172229635205717515674771478),(178,1342130966025822218),(179,14429650968),(184,1288047087694594062),(186,856757880895007686586643243027),(187,47834259308566),(189,1378131176279400466),(195,264949393471234821048244518918),(197,100953940049995807582707726),(200,1058465768998518918),(209,94018043199622),(210,98416089710726),(213,14905419600110310195234),(215,95117554827398),(216,99515601338502),(217,1135007165279764512),(222,12684976283),(223,10671562899),(226,255045873156951779398740230154),(227,138548129792033),(232,119856431841313),(233,10847144912192706764806),(251,247603725516224686323537100806),(260,1085493960878989359),(261,12617769114),(263,8855491124144945102947),(266,1139547060938580083),(268,767592344306827003031344824336),(270,1080950775141892126),(271,132506923581613),(273,14429708435),(276,100617327837352),(277,70730241085224981237751855),(278,1053936882281431087),(283,139100369076378),(285,20605366676720917908702815054700265506),(286,8486322008206633984042),(289,16980041901),(293,8855473083357954695190),(298,1360149213027319846),(304,626472622171607635956560248947),(316,34155954825249060334985233),(317,986405975736017011),(319,76473191860486407596326959),(321,87421577379868),(327,16980304017),(330,797231153564221487),(333,1053940179675463727),(335,8633769856713981050927),(336,247615514129584102420701659150),(337,355810211233259546),(341,129204562944139),(345,100616723710103),(346,9335106444225487724591),(349,10201727009),(350,1121496366464622615),(351,819754100241612915),(357,128657558495279),(359,12617703571),(361,8670789457197181001843),(362,1974484),(365,8855504637148823732339),(378,129205234032779),(383,11807294338350325170194),(384,819748601005752435),(388,14564294809),(392,8043744286515327655950),(393,916177787546131378791088799762),(394,16322417255883433553510406),(401,12148097178),(403,8121024600),(405,11437674927875386957855),(407,100617327558790),(412,282280554353289553171869614098),(413,916146359717950851494646571027),(415,7505115550092952816780514607906870),(418,9150639029324633497699),(421,1042420474522404676952757035030),(426,9335174027361318961352),(427,9335043359741346840601),(428,517972787932479526),(432,21475328048),(433,139102919409818),(435,21475229728),(437,1441290985154633760),(438,2028471242300489109506482273075206),(448,896339319089546933522122850346),(449,1736849),(452,432),(456,203417369485362),(461,193140409412957761349448032266),(468,1135043461646278684),(471,76473708761182572614697112),(473,32702437332454480851705722888155690388986840408074),(476,139104864895009),(481,10551893420373029634070),(482,544983388365463574),(484,8670956120620299018355),(487,14698135585),(494,716157561896673387),(496,1085454381883727902),(502,139104932315169),(503,183623744045070),(504,6774572423133787505700802631188494),(508,16174973073),(519,1761394),(522,12470404365078758055954),(538,1139537156407230480),(542,50184320121860138040179832348880232454),(544,76473708761182022993109107),(552,1625818158386462726),(554,2028377149487147582856308617043978),(557,3691298838),(562,104581381609640741120475162),(574,1139547059864674419),(575,166029410197518),(581,16980312209),(591,12765664863547799822362),(594,3154452512),(595,16175030425),(597,704545),(613,126450682568735),(621,10551929453568162258958),(623,1892466),(627,194620672491619),(641,1139543212648005808),(651,16980517080),(653,2535600812170845502468571661484047),(656,3154378769),(658,113652235457531251960594505),(668,17594266599438),(669,1139547611097399374),(682,1139539912904876147),(692,1450016),(694,563013732679770189),(696,277331515939561726010775109666),(697,2039922),(699,132506923581645),(705,12765845015779298992207),(723,544998782669348889),(740,8855256894083166822423),(742,1393953121746632990587091135090559083788517382),(743,175929444237359),(745,2535600816102105216254874847871010),(747,1139547061341741171),(748,139104396075040),(763,247723820377620494),(765,1499250),(771,10551929453568162258970),(772,1693419988130267224),(773,206716307144808),(774,206716307144792),(776,413),(782,14698094737),(784,1711436585663037500),(785,131956160954512),(794,491552),(800,1548320),(802,1751918947952836614),(803,963870386419859479),(805,517963990832963606),(807,1823976541990764550),(808,1841990940500246534),(811,131951596797985),(813,119856968712225),(814,3514655),(816,156547669236452464418905822690118446866454),(818,1116979572227964958),(820,108202698242195238399959087),(827,3547423),(831,3187043),(834,3186983),(837,3186987),(840,14351814606019314769930),(842,1914056233065988110),(843,463901001343385614),(844,2914918856409968099342),(845,119852807495711),(847,3186995),(849,684627416971264024),(850,8053899350),(854,3547447),(859,16912072765),(866,3547457),(869,3318099),(871,309521583996843522005055995938),(878,1139547061341495411),(882,131946630225967),(884,1080944184179867760),(886,10551947481160811274251),(892,6715330999843625779233),(896,3514715),(900,1053922586415644778),(910,3416427),(911,3481963),(913,15436898419),(920,43435407302687),(921,139104060350578),(923,9298275992726473170974),(925,3449203),(926,68727060914224),(930,1135044011469553694),(931,393248),(935,118208171483271),(936,481941791085092943),(937,14942272545964605792262),(940,1139542662825287794),(941,517972787999858726),(946,1859767),(949,4026925088),(955,14942074387581001416719),(977,12683968544),(980,9335043393282626437235),(993,119309226369078),(1007,175925014765585),(1019,9335169523761758806131),(1041,238047421792273),(1052,856725237389530740534217719834),(1054,13651153627726985224245),(1055,416),(1056,1441220608355901472),(1057,14315123789751940145186),(1064,420),(1067,321),(1089,14228324385),(1092,11437499269896189689875),(1106,9335169523759611019379),(1112,1666451723256750181),(1134,206716307021912),(1150,14905419600110645796898),(1161,131951059394592),(1169,1139543212648112304),(1171,1135043453391888462),(1172,3481959),(1178,11142297321521979711530),(1180,175929444130848),(1183,70730241085215083955568755),(1187,139102717722657),(1194,1139543212648317130),(1202,3481935),(1204,3514703),(1205,3449143),(1210,1134987379708313724),(1211,409845160357371918),(1213,3481903),(1227,17044175241230),(1228,3547439),(1238,428),(1242,58830449360938),(1244,1139547611096924190),(1245,3691397142),(1255,63779392602162),(1256,138554169442365),(1262,8633787858466026315806),(1263,79173226307600),(1265,9150670557827942449320),(1270,56630687948814),(1273,10604445729),(1279,10670497807),(1283,1396179110094872614),(1290,8080637785666051260531),(1296,13651153631026661179442),(1298,891425031574052344718489354278),(1300,8486322008206566809616),(1302,14429388878),(1304,13208332681418425950255),(1305,1139543212647850098),(1306,68727597850712),(1307,36574175471412439111032854),(1314,1139543212648317098),(1322,26391433527334),(1324,63779392733266),(1325,116009148301459),(1346,131951059410991),(1348,1657393389933256751),(1349,3449191),(1359,87421510361227),(1362,1769677),(1363,136353804820632),(1368,517973337956999210),(1371,8120565792),(1372,10604380193),(1375,8486186851289478258712),(1389,175930249314333),(1412,3514711),(1414,563016481593065532),(1416,5234761759),(1422,13208413748962376736809),(1425,4464621029226359152672),(1433,29922832695026112912244742),(1439,9298240006267967471818),(1440,12322780866295170981919),(1453,491568),(1465,138554572144701),(1494,1441214007192444960),(1499,100615985512595),(1503,819754099772031030),(1507,517964540790104090),(1512,355810211233259542),(1513,1058470171877130378),(1521,86869807702046),(1528,1080950775276232734),(1530,138551150141612),(1531,463901001410535438),(1532,98416425255046),(1537,424),(1547,29058531360),(1554,359),(1557,17594266632214),(1558,963870386017198219),(1561,68727597850717),(1565,86871082655759),(1566,1504258906229694478),(1585,8634112154473641828406),(1591,9298244509318241452204),(1600,819741997224288271),(1615,138553096601812),(1642,16175096020),(1643,12765628834750780792858),(1645,1010267275345448851108805279782),(1646,487304290122605574901487157182466651111458),(1649,9150548930945954291766),(1652,16107872400),(1656,132501754732559),(1665,87421443252359),(1669,13208386729564038815782),(1671,995412625906122888),(1674,14631395466),(1679,100615985512601),(1686,7583686688),(1705,9150404784419448447030),(1723,1035914781552861214),(1728,98967590600782),(1729,1035927975088218151),(1739,963870386016215063),(1742,1035926881885814886),(1743,9150620988537844391975),(1746,1396163716931960863),(1750,15053083657681976754216),(1755,1441218404366417937),(1768,9335137998015349260457),(1784,9335174029561348718773),(1798,108203104088588605979025455),(1817,100615985438855),(1820,824252750724522122),(1831,1080950779504091151),(1832,21475328032),(1857,131951999451169),(1869,1139543207480066078),(1871,138553900974141),(1874,121510666264714),(1875,7505070978810781671668024774901776),(1878,11806997197535364636704),(1883,108203325476538537428508710),(1884,14315231909132372639788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x12ac0c480471b49 0x116428896b00ae 0x1143f98a890ff5 0x184439583ed0082) (w 0x340158e830016 0x15d432088a4801b 0x35c21a402b801a 0x36dc55b82510a72)) (q (w 0x184435d8d9f0396 0xa9c3bb40418016 0x231447e804785ca 0x202411d4055903a) (w 0xd643ad805989ee 0x1a5c49a808500aa 0x25ac5038c0312f6 0x13dc0c3405590a2))) (q (q (w 0xcec07382730eb6 0x197429c8bf70062 0x25ac503873b135a 0x1d1a02fc19b10a2) (w 0x17e02f8061849e 0x1ddc12d405580aa 0xa9c47e80e7030e 0xb9455b81e505d2)) (q (w 0x230446f88d91b3a 0x10450380551032 0x300c4bd86170246 0x106005885112d6) (w 0x2ac42b080a11149 0x305a032c6110d76 0xbfc2d64071849a 0x61c00385cb0d42)))) (q (q (q (w 0x14e419d8023000f 0x1cec30886bb049e 0x216c106880110a2 0x1c428785270a26) (w 0x24a4631838910aa 0x19460b88591806 0x10442c886110b6 0xd2020c00b0712)) (q (w 0x19417283330406 0x1f843f986350396 0x21444b580410fe2 0xae005800d0056) (w 0xd543a3826f1245 0xd62bb857501ba 0x2254706805906b1 0x17c0e58697010a))) (q (q (w 0x10660189290396 0x16644982bd17a1 0x3ae2020c6170082 0x26d40e683d50c8a) (w 0x300c4bd825b1562 0x28941c7845080bf 0x9c402f824d06b2 0x1d1c053805304e6)) (q (w 0x14ec1518bd1010a 0x21643e18c6310b6 0x185c2c680411002 0x3a6c60189290c0a) (w 0x2c0158605006a 0xc2015c00d0e46 0x25ec4d6865d08fe 0x25417240319806))))) (q (q (q (q (w 0x21444b581cb1ca2 0xd600586110d76 0x2adc421869105d1 0x25ac4478809140e) (w 0x10603c808510a2 0x182c032c3a70149 0x171c72881e5146a 0x230446f88e11b3a)) (q (w 0x1aec3a480351032 0x87c015858d0c22 0x183201ac723001a 0x1d24728860b00ca) (w 0x141c30540658d76 0x1440b2407190c2 0x16b4038807584b6 0x210c345869f02f6))) (q (q (w 0x5c460b80a704e2 0x215440085410a72 0x1d244d6865d0712 0x1cec601897b0c22) (w 0x1aec4208c8110a2 0x218c4308d530c22 0x2c01a88590fc2 0x115433040358056)) (q (w 0x2c7411d820d040e 0x235447484e506b2 0x281c6018929105a 0x1c6428896b0396) (w 0x193c58e84f70355 0x83410384e51c1a 0x1a5c018833b01ce 0x24a44bd853908fe)))) (q (q (q (w 0x72c503873b1806 0x336a03dc85112d6 0x39c0f6820d0ca2 0x14e45fb86970676) (w 0x72c28788510e76 0x182a040cc031252 0x1d2419d851b09ee 0x171c428873b0c22)) (q (w 0xba4172819d00f6 0x72c428896b00e2 0x204042889a80e3 0x1c4414834511ce) (w 0x9cc03240718b1a 0x237c47085c7156e 0x163403888191182 0x7da043c00b0c22))) (q (q (w 0x26d400f856b009e 0xba2027c6971562 0x13c0c3808d8046 0x28c42d68a07054e) (w 0x1fec4ee81cb163a 0x1fc439b87f90fe6 0x24a404387db0fda 0x214439d896b1806)) (q (w 0xf5c1b6404f8016 0xc541628b0d0c42 0x8c1ac40878162 0x5c40298087039a) (w 0x1d544d6865d0a72 0x1494428873b0b5a 0x18443a48c031252 0x354c42d8c81010f)))))) (q (q (q (q (q (w 0xcfc4318c6310c2 0x200442a88590fc2 0xd4428873b009e 0xd6015800d0016) (w 0x4a047ccf10015 0x224a009c00b0396 0x4c02c4091810a 0x1f9a009c0350016)) (q (w 0x80c2af83b707de 0x25a467887f10d2e 0x1c8c0068013135a 0x139404040138016) (w 0x300c4bd847f0062 0xe941d982e880b3 0x20242728e0d06b2 0x21403c8895111e))) (q (q (w 0x18142c681cb00b2 0x21444b58c031252 0x136c35240818016 0x2044d6865d0c0a) (w 0x24600580810122 0x1a5c0f6820701b5 0x20f4047809397ee 0x27747068a31074a)) (q (w 0x1fb43f887f30ff6 0x24a439d80910fb6 0x2c0098c0310a2 0xd4302802b0b1a) (w 0x14840354013801a 0x7b43288dac8057 0x1d6c12c8023074a 0x4c015403586b2)))) (q (q (q (w 0x116a009c00d0016 0x15c075800b0396 0x4c26580130956 0x2e44dc87448057) (w 0x3600680130056 0xba009c2030645 0x34b446d89ad0cba 0xae00580e90016)) (q (w 0x1f2017c3a50735 0x1ea035c0fb1be2 0x72c69688ed0082 0x232401988ee80f7) (w 0x1ec3028d2d1042 0x300c4bd81cb00d6 0xce30886bb1d5a 0xa9c17580ab0b61))) (q (q (w 0x9545fb801f030e 0x72c706852304ee 0x1fc43fa87f313ba 0x25ec16180330fda) (w 0x1cec4b58c031252 0x2c01580e910a2 0x72c52a401f801a 0xce34a8c028057)) (q (w 0x38417187530625 0x94429c84db02e2 0x26b432e86cb0392 0x2222035c8510e76) (w 0x96c03c87770d22 0x21444bd896b00d6 0x210c33f84e71806 0xb0c005874711fa))))) (q (q (q (q (w 0x230440c8541001a 0x1ae00680130fe2 0x1ac2a0808f0061 0x222203dc00b003e) (w 0x4c015409181c2 0x1aec03d80668027 0x9bc01540678c22 0x3ec52285030406)) (q (w 0x1c8c005806b00ce 0x1efa033c01f001a 0x215400581c5024e 0x5c4053807510b2) (w 0x26b432e85410a72 0x32040058c0312f6 0x6cc42182710d16 0x2154400800d0586))) (q (q (w 0x1ae00580670fc2 0x80c1378c8104ad 0x1ac07d8a450a06 0x2c0338c0312f6) (w 0x19e00f800d0e46 0x5c434881270f9d 0x20644d6865d0a72 0x1ac128804680d7)) (q (w 0xb0c3a388fd1086 0x2c428896b001a 0x11e3f888c11032 0x2c023808f17ed) (w 0x1474637406b803e 0x9cc1388b330a1e 0x24402c807f00f2 0x24a42c682c30372)))) (q (q (q (w 0x72c428896b1806 0x9c466e405984de 0x1f6c3f689dd04e6 0x13c302806b00b2) (w 0x7c2c6800d0586 0x72c0338c031252 0xb92027c00b008e 0xac10181510532)) (q (w 0x3ec0e5885112d6 0xa9c01181868057 0xd6417282e90476 0x1543ed87ed0fe6) (w 0x13c30b802b04e6 0x3416180470396 0x2c033885112d6 0x81c19d81c48057))) (q (q (w 0xcc12c8539041a 0x214439d8c0312f6 0xd413881c4808f 0x20042c682c30c0a) (w 0x354c043404f90aa 0x14c0278861067e 0x14e40b880470676 0x197416188631902)) (q (w 0x1cec601897b135a 0x216442a880110a2 0x13e42d8c630fc2 0x21541618c81008d) (w 0x11e42d87e110b2 0x193c0e280230a25 0x14e40b8833b00a6 0x300c49489ad0cba))))))) (q (q (q (q (q (q (w 0x144a02cc8510e76 0x164128824f0476 0x185c023827111fa 0x1f84631885b009e) (w 0xac400885510b2 0x7c0338c031252 0x7e00682c30016 0x132a015c0130fe1)) (q (w 0x2c015800b0026 0x36006801f00ae 0x191a009c045003d 0x25ac174802b87c2) (w 0x72c13a88510ee2 0xfc00580130fe2 0x4e006801f00ae 0x11600f80450fe1))) (q (q (w 0x25ac02b8da50955 0x72c0068bf110a2 0x4c00f8057008a 0xa8c449400d8016) (w 0x4e00681250016 0x28b200fc5c700c9 0x227444788090a36 0x30ac07580e1004a)) (q (w 0x2c15180130062 0x3542a0800d024a 0xc6151884e8027 0x49400580130fc2) (w 0x12a47524013801a 0xc4aa81bd0c66 0x1c8c001ca450aea 0x2eb411a8164808b)))) (q (q (q (w 0x20243bb868d04aa 0x5c403c8d831c9e 0x197435d897b01c2 0x26b43088c031856) (w 0x49400582a3008a 0x11e0098541001a 0x1aec49c836b0fe9 0x4c00580470c22)) (q (w 0x13e00d885c808f 0x11c0068013008a 0x28c4017850e8027 0x300c4948821041e) (w 0x146c352402f8396 0x2c40c88c111c2 0x26b432e860702e2 0x2040384045824a))) (q (q (w 0x494615833b008a 0x2c00988510e76 0x34b40174047801a 0xcec03c8045008e) (w 0x4941518c2b02e2 0x1cec4d6865d001a 0xbe005801310a2 0x2c742d682a7030d)) (q (w 0x20f434b80930b8e 0xd641d288510e76 0x300c4948e0d0396 0x1fb43ed896b011a) (w 0x1160e5835910a2 0x153c12785f30cc9 0x1f9c6bb83e9004a 0x277438f858d008a))))) (q (q (q (q (w 0x1fcc1ac8c030ff6 0x1fd2022c7f10396 0x1fcc3fd80451512 0x4c308872b005e) (w 0x8ec1ac402f8016 0x72c30b8054808b 0x30ac03980d7086a 0x2c1c48677024a)) (q (w 0x72c0308044808f 0xa9c011864e80ab 0x96447e82e505d2 0x1ab44cc8a0700aa) (w 0xd64022820d0712 0x1fb43f980558396 0x185c02387f10fb6 0x4c005800d005e))) (q (q (w 0x3409280308027 0x4e00987e10016 0xe2433b86070195 0x1041288ab6805f) (w 0xba2018c0851136 0xbc0b6836704a2 0x18441c486bb0d5a 0x32a017c0130016)) (q (w 0xbc020c53901d6 0x2c10e802f8026 0x1dc42fe802a808f 0x184435d8e9b1b6e) (w 0x11c009802f0016 0x26ec14c80ee8057 0x48c31a83330056 0x2a015c0470016)))) (q (q (q (w 0x4cc08a4059843a 0x4c29c85210ef2 0x3204005802b0fc2 0x1764015c00b0056) (w 0x104009405980b2 0x2c02c803100b2 0x1062f880128063 0x2f4400540318062)) (q (w 0x140c07d8bbe80b3 0x13c10a85691ba2 0xc402080130056 0x1994139801e8057) (w 0x1fe430887ed0fb6 0xc60c3825a803f 0x11c2c685f1003d 0x1414005802f0ff6))) (q (q (w 0x365a00fc02b0026 0x213c5e885fd094e 0x25dc3df402b8016 0x3204027802b10a6) (w 0x7c3f080130016 0x4a00fc5ff0027 0x17d4009402b8c02 0x22a461e88da805f)) (q (w 0x25a46968e4f112e 0x7c015800b135a 0x1060438a588057 0x14c02f824d0069) (w 0x266423f80a709ca 0x74c01840478712 0xc613988430d0a 0x210c32786850879)))))) (q (q (q (q (q (w 0x13e23f827311fa 0x2d0412d85470b59 0x1a7c011802102f6 0x96a018c8430062) (w 0x4010806182ca 0x29c421804f0d16 0x25a4018400184e2 0x11fc428873b135a)) (q (w 0x8604283891332 0x146c05780ad1441 0x214439d8c2b0a72 0x2a405589ce8063) (w 0x80c1378698809f 0x29140018261076e 0x19606e800b12aa 0x238430089ed115d))) (q (q (w 0x2c391808500ca 0x3604114823680cb 0x229461d810e80cf 0x9bc03381b50526) (w 0x15d406e82610406 0x19444e8a450006 0xbc0158013043e 0xe005801f0e46)) (q (w 0x237c60b8271008d 0x2141518bd111ce 0xedc1f740478712 0x62a032c441142a) (w 0x25a415a80650c02 0xa8c0928085135a 0xe3c00340658016 0x14c02f824d06b2)))) (q (q (q (w 0x305c272827104e6 0x19447088d511d2 0xa8c23f80a7008e 0x1634170808517a2) (w 0x1cec1c489990d8a 0x61a003c00b10a2 0xa6401185ad0b96 0x80c126815506b2)) (q (w 0x14c138827300be 0x5c460b8125014e 0x26b432e83890a72 0x8e27288510e76) (w 0x1d1c12782510089 0x202444d88950046 0xc0038893111e 0x2c015858d0026))) (q (q (w 0x2001c02f003e 0x230446f8c171082 0x64cc847f0d8a 0x1e0058521020d) (w 0xdcc21785710221 0x1a7c0bd8a21082a 0x9cc47e88430d96 0x266423f8c1704e2)) (q (w 0x2282011c6c51082 0xb8461e80230c02 0x214439d89ad12d2 0xa8c0538389010a) (w 0x1a2c030404597a2 0x305c1388843038a 0xc52023c99908fe 0x13d41c8850d071e))))) (q (q (q (q (w 0x114376804709ee 0x29c00080071082 0x2145e882a308fe 0x26b432e858d05c2) (w 0x2a2c1c489990d8a 0x150400588510e76 0x113c28386088003 0x96c0bd8a210b5a)) (q (w 0x4ec028869f0046 0x5c460b80471086 0x1d244cc89ad0cba 0x2104428873b0c22) (w 0xc402783890d8a 0xc4027851b000f 0x223c404889b124e 0xb842a080011126))) (q (q (w 0x630b800b0b1a 0xd40e283430c69 0xd1460b805304e2 0x11fc46888e711be) (w 0x29c1c48999010a 0x305a011cbd10546 0xe2446088d90042 0x865e882a3014e)) (q (w 0x11fc00384e50081 0x1e2e383891332 0x342c02981cd0629 0x13dc27a88c50722) (w 0x171c4208021000e 0xa8c23f80a70046 0x2664362808517a2 0x214439d8a8b0712)))) (q (q (q (w 0xc4027851a8043 0x202444d8927000e 0x40108893111e 0xbc00f80030c2e) (w 0x163400982e10016 0x9d402640018056 0x4005802b0e8e 0x13e403788c88003)) (q (w 0x38c07f400389ee 0x4e06386e8800f 0x7e000847d13e5 0x5d4042846d0541) (w 0x23d444e882d0c96 0x1c04584865d117e 0xcac5ad4021935a 0x17c400f83a88047))) (q (q (w 0x8a00fc0010312 0x12ac00588b904ee 0xfba011c3890d5a 0x5dc1d1838d0b9a) (w 0x494011840d02ea 0x25a432e80850786 0x3f44d687011612 0x1cac00183891332)) (q (w 0x21441a5800b0c22 0x174a011c4ab01d6 0x11b414e81c30d9e 0x26ec6d2856d0c16) (w 0x225c493888d1136 0x251c01080230dca 0xd2c07e800308d6 0x2664356872b0e92)))))))) (q (q (q (q (q (q (q (w 0x7c1c4861110a2 0x12ac02b80eb0be2 0xe00585050002 0xfe200fc3cf0001) (w 0x4dc45883f10856 0x21444cb89690e76 0x17dc00f869b135a 0xc55c8b11010a)) (q (w 0x15c075803f0016 0x3692001c0010956 0x265c35680851b06 0x12ac02b80eb0712) (w 0x34092800b0002 0x1cc2001c5ff0006 0xc2658b110716 0xe00084ab0016))) (q (q (w 0x44f9813f1571 0x68c18040018006 0x5f401680968007 0x6c374400d82fe) (w 0xafc0dc822c8037 0xa00fc29b0602 0x372001c00105a6 0x190416740218eca)) (q (w 0xae05e829a8047 0x3a9a017c2750f45 0x1e5c02a403184ea 0xd63d387ad0f56) (w 0x106165827b127d 0x5fa022c05b0601 0x11400f40478116 0x41118002803f)))) (q (q (q (w 0xde41c140458c02 0x40018a5b0052 0x1141e4800b001a 0x38e40be40298002) (w 0xa4026c32f02aa 0xa600080450792 0x4001802302f9 0x8f406e8a848047)) (q (w 0x2a7c02640458e46 0x1e8c17a404d8002 0x2c0108a850036 0x68c0aa401b8002) (w 0x60a027c32f0043 0x157402e80518566 0xaac17a8bf50492 0x400d804f023e))) (q (q (w 0x25c0c1401b809a 0x13400d800f0202 0x400580290046 0x8e08f82b28037) (w 0x17f41c087df0431 0x20fc36286ad0e3a 0x18c06683630712 0x7c18081830406)) (q (w 0x6c000827f051e 0x222014c1670016 0x2a7c0d781a30362 0x277c3c8404d8002) (w 0x134027c5210c6a 0x60a014c0290016 0x4014810b003e 0x5f2014c00b0036))))) (q (q (q (q (w 0x2c000800f0056 0x542014c01b0052 0xa419781a30c82 0x10411580508057) (w 0x14843bf40418486 0xa64018876a809b 0x16c0a781550666 0x1340af80cd0306)) (q (w 0x2c2439d85ff0082 0x2c2fa89ad10a2 0x2a7c0278001153e 0x6c01486010056) (w 0xa45db800b0002 0x34005401b8002 0x400d80470012 0x3dc001801e8013))) (q (q (w 0x347c0bf81bf02fa 0xe004800b0002 0x214c3d285a71179 0x4c13b80328013) (w 0x2c0aa82030802 0xb454f8bf900d2 0x36000817d02fe 0x2c04b802305a5)) (q (w 0x340be817f005a 0xacc61640138002 0xb404b805b007e 0x40bf800d02fa) (w 0x7a001c0030016 0x25c00780031a3e 0x5f40bf802d0016 0xe009800d0002)))) (q (q (q (w 0x68c0d8835b0299 0x52409e81a5035e 0x2cfa006c0010006 0x11ac55284011a2a) (w 0x60401280cd00ee 0x34719808b0e9e 0x4f42f880490e46 0x3e00080030262)) (q (w 0x4c40a4813d0321 0x22009c0010006 0x4c4245846b0c96 0x38cc3a780250006) (w 0x40458181019a 0x10045b986348037 0x4c00d801f9a5a 0x1a8a009c00f0016))) (q (q (w 0x52409e82830326 0x1b140b183608047 0xea41c48bc704ee 0x196c20084ab0cae) (w 0x3c00980230036 0xc09881250016 0xbc0a640138002 0x2c0d281a3002a)) (q (w 0xc00ac149027a 0x1c8c5e9401b8002 0xc09e81310be2 0x17d402240298002) (w 0x4c400580290406 0xa600085f10006 0x17c439180e50089 0xaec027402b8bea)))))) (q (q (q (q (q (w 0x4f4005802b005b 0x4c00080030262 0x2c2eb89128057 0xae01580130576) (w 0xb2017c2bb1225 0x4e00580130056 0x127c3e284bf1139 0xae255865b00da)) (q (w 0x1c0401585f30071 0xc60988125135a 0xce38483dd12e9 0x4f402480311c66) (w 0x4c00080030292 0x1f7c06f82188063 0x17cc0128839006a 0xc415d86170be2))) (q (q (w 0x1c041c486ad0d8a 0x40988013135a 0x13c0058003024a 0x17d401882bb0016) (w 0x52409e80328063 0x100416d87f68067 0x940048bc7096e 0x38cc00c4009954e)) (q (w 0x122c4d687010012 0x52409e8125051e 0xc400980030262 0xac00f40098002) (w 0x4c409289ad0e02 0x4001800b0012 0x12dc3d440098026 0xccc66b812301de)))) (q (q (q (w 0x18d43c4877d0f02 0x26b4380802f0a42 0x4c0988149024a 0xc00482bb0016) (w 0xaec00a40138002 0xd5a00ac0010006 0x1db43c787810096 0x214439d88b1024a)) (q (w 0x148400080030262 0x5400b8601009a 0xaec018800b0026 0x2c004802d0012) (w 0x3e00780288013 0x3dc0c080271a1d 0x3c0068c9f0027 0xc098848f09c2))) (q (q (w 0x100a007c0010012 0x2a9400d8ce9007a 0x4cc2aa81350a2e 0x400480030292) (w 0x7446198bc6802b 0x13c25580b3038e 0x3c00a800d1a06 0xc09881250016)) (q (w 0x244a006c0010012 0x123c27085170086 0x3e00481330016 0x5628b86dd0611) (w 0x13843fb83e30c45 0x4cc00589130086 0x3e004800f002a 0x52409e83dd0e11))))) (q (q (q (q (w 0x12dc38084650026 0x123c2708c9f135a 0x240018131024a 0x4e007800d0002) (w 0x7440ae806d0f89 0x13c25580b3038e 0x1c043aa80331a06 0x4c409289ad0c22)) (q (w 0x24006800f0026 0x600080030016 0x42fd40038ae6 0x36000840e8013) (w 0x1efa007c00109bd 0x213a009c86315b6 0x9432380590106 0x4064800b001a))) (q (q (w 0xce406882e8802b 0x3c3f880110396 0x1d1c31a86ad04e2 0x2c0008389094a) (w 0x1f843ca87ed0fb6 0x17ec00080150192 0x72c01d40118002 0x1e5c3da87ab068e)) (q (w 0x92a00ac6350f4e 0x5f200bcd2d0b92 0x2a00cc0470216 0x122c14a4017802e) (w 0xebc091803713c6 0x400585751466 0xba40e58e9e8037 0x37c1c486350d5a)))) (q (q (q (w 0x5c00d80150016 0x2c26f800d004a 0x28da00ac0030002 0x37c3e787c50716) (w 0xba46cf84ab0326 0x37c1c4824b0d5a 0x19a200fc00b0956 0x1eac428851f1516)) (q (w 0x7c3d087b30f5e 0x2d6a00fc00b0956 0x82419383a5014a 0x11d41e288dd11c2) (w 0xba46cf81c30396 0x26ec3a486ad033a 0x12ac06f86110712 0x9e00f858d0016))) (q (q (w 0x60415d808b0045 0x1ab417480cd02fa 0x9c3d583890396 0xfc26f801f0036) (w 0x44000800b002a 0xb5442e40158006 0x103c0028ce31646 0x218402b800b0262)) (q (w 0x6e00084df10b2 0x2c591840f19c5 0x7e43080570002 0x15d406e873319a9) (w 0x8c42b80128047 0x216400d801f10ba 0xc00a805709be 0x244a009c0110002))))))) (q (q (q (q (q (w 0xb2c09880190df2 0x103c00580110026 0x1416a40158002 0x4400a80010262) (w 0x27442c1820a800b 0x5a00ac3330d6e 0x34012800109be 0x43ac8882802f)) (q (w 0x1f6200cc0170026 0x274400a81630e7a 0x1aec13b85cf0cb6 0x2c4d687010c22) (w 0x4400b80190cae 0x2afa008c0050026 0xa644dd82e501be 0x1ab4005812301de))) (q (q (w 0x1d4442c40158712 0x54427885b10a6 0x3401286350666 0x426f80050026) (w 0x100402740058022 0x46c008800b000a 0x2a002c0090022 0x208c3bc40098106)) (q (w 0x9d400186648023 0x2400840138ee2 0x461c4800b004a 0x4c0028133001a) (w 0x4e002800b0266 0x34008861d0009 0x218c003851a8023 0x200442a886110a6)))) (q (q (q (w 0x3401283110012 0x4c00580030022 0x9d45f1876a800f 0x1c3fd813f0ee2) (w 0x324002800b0026 0x1e00085fb0002 0x340c0198a9f053d 0x2600280010016)) (q (w 0x3609e81310321 0x3454f812b0041 0x6fc68180010023 0x3dc0064013800a) (w 0x140df818102fe 0x3c00e807c801b 0x56002800b0006 0x1c0058013009d))) (q (q (w 0x240274013802a 0x54003800b0026 0x1df475b87868027 0x1f1200ac78b1452) (w 0x6543e987cf04f2 0x27fc12c40178956 0xe2c38a8999146e 0x28a43be8787002a)) (q (w 0x12ac54280170f16 0x2c00780050266 0x1c00183b900ae 0xe002801d0026) (w 0x468180110011 0x52004c005037e 0x12ac0598017184a 0x2c007857300ae))))) (q (q (w 0x4c00180090002 0x30f43be400f800e 0x46005820904ea 0x445ad8bf71d3d) (w 0x340348c0312ca 0xc00480570956 0x1c00784df0026 0x137c0ad80010016)) (w 0xc004800f094e 0x4c00280070002 0x10bf6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h55 h59 h61 h78 h80 h95 h96 h97 h103 h104 h112 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3983,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1021,(R u112 (R u104 Z2057 104) 112),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z318,Z4088,Z318,Z318⟩,(R u32 Z1200 32),(R u112 Z2255 112),Z3495⟩,⟨Z550,Z1429,(R u98 (R u82 Z2586 82) 98),Z3739⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1742 98),Z2794,Z3908⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4009,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,Z2103,(R Z3199 u61 61)⟩,⟨⟨(R Z400 u80 80),Z4116,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1245,(R Z2300 u61 61),Z3559⟩,⟨(R Z616 u80 80),Z1479,Z2653,Z3808⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,Z2912,(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z185,Z4028,Z185,Z185⟩,(R u82 Z1107 82),(R u98 Z2154 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u65 Z449 65),Z4141,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1286,Z2349,Z3617⟩,⟨Z638,(R u32 Z1512 32),Z2700,Z3847⟩,⟨Z917,Z1868,(R u123 Z2954 123),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4048,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1161,(R Z2196 u59 59),Z3341⟩,⟨⟨Z524,Z4157,Z524,Z524⟩,Z1341,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3684⟩,⟨Z678,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2753,Z3881⟩,⟨Z964,(R u104 (R u98 Z1942 98) 104),Z2998,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3993 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,Z2070,(R Z3092 u59 59)⟩,⟨⟨Z329,Z4099,Z329,Z329⟩,Z1212,(R u112 Z2262 112),Z3505⟩,⟨Z557,(R Z1441 u96 96),Z2604,Z3765⟩,⟨(R u32 Z780 32),Z1752,Z2804,Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4013,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1070,(R Z2115 u97 97),Z3222⟩,⟨⟨(R u1 Z420 1),Z4120,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1254,Z2311,Z3577⟩,⟨Z621,(R (R Z1495 u95 95) u125 125),Z2657,Z3823⟩,⟨(R u18 Z890 18),(R u104 (R u98 Z1826 98) 104),Z2932,Z3933⟩⟩,⟨⟨⟨Z194,Z4032,Z194,Z194⟩,(R u82 Z1120 82),Z2166,Z3319⟩,⟨⟨Z489,Z4145,Z489,Z489⟩,(R u18 Z1305 18),Z2361,Z3632⟩,⟨Z656,(R u32 Z1516 32),(R (R Z2721 u55 55) u61 61),Z3858⟩,⟨Z934,Z1898,Z2968,(R Z3951 u78 78)⟩⟩,⟨⟨⟨Z300,Z4055,Z300,Z300⟩,(R (R Z1179 u95 95) u119 119),(R Z2218 u111 111),Z3445⟩,⟨⟨Z530,Z4161,Z530,Z530⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2512,Z3704⟩,⟨Z726,(R u34 (R u1 Z1663 1) 34),Z2761,Z3885⟩,⟨(R u18 Z974 18),Z1971,Z3010,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3997,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1044,Z2080,(R u123 Z3099 123)⟩,⟨⟨Z340,(R Z4107 u103 103),Z340,Z340⟩,Z1224,Z2273,Z3536⟩,⟨(R Z588 u28 28),Z1453,(R (R Z2619 u55 55) u59 59),Z3787⟩,⟨Z788,Z1766,(R (R Z2880 u40 40) u55 55),Z3917⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4125,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1267,(R (R Z2326 u111 111) u125 125),Z3591⟩,⟨Z626,(R (R Z1499 u95 95) u125 125),Z2671,Z3829⟩,⟨(R u82 Z903 82),(R u104 (R u98 Z1837 98) 104),(R (R Z2938 u59 59) u61 61),Z3937⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4039,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1135,Z2175,Z3325⟩,⟨⟨Z515,Z4149,Z515,Z515⟩,(R u82 Z1323 82),(R Z2380 u78 78),Z3642⟩,⟨Z660,Z1533,Z2732,Z3866⟩,⟨Z940,(R (R Z1904 u97 97) u103 103),Z2975,(R Z3956 u78 78)⟩⟩,⟨⟨⟨Z307,Z4060,Z307,Z307⟩,(R u32 Z1184 32),Z2231,Z3463⟩,⟨⟨Z539,Z4165,Z539,Z539⟩,Z1381,(R Z2539 u97 97),Z3719⟩,⟨(R Z748 u31 31),(R u34 Z1719 34),Z2776,Z3897⟩,⟨(R u82 Z998 82),(R (R Z1983 u40 40) u55 55),(R u127 (R u123 Z3049 123) 127),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4005,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1052,Z2091,Z3194⟩,⟨⟨Z353,(R Z4111 u103 103),Z353,Z353⟩,Z1235,Z2285,Z3542⟩,⟨(R Z612 u80 80),(R (R Z1470 u31 31) u61 61),(R u123 Z2635 123),Z3800⟩,⟨(R u18 (R u1 Z833 1) 18),Z1782,(R u104 Z2897 104),Z3921⟩⟩,⟨⟨⟨Z172,Z4023,Z172,Z172⟩,(R u18 Z1087 18),(R u98 Z2145 98),(R u63 Z3265 63)⟩,⟨⟨(R u65 Z441 65),Z4129,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1280,Z2335,Z3613⟩,⟨Z632,(R u32 Z1503 32),Z2690,Z3835⟩,⟨(R u82 Z910 82),Z1854,Z2946,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4044,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1154 u31 31) u55 55),Z2185,Z3333⟩,⟨⟨Z519,Z4153,Z519,Z519⟩,(R u82 Z1331 82),(R u63 Z2399 63),Z3672⟩,⟨(R Z666 u78 78),(R (R Z1550 u78 78) u96 96),(R (R Z2748 u119 119) u125 125),Z3875⟩,⟨Z950,(R Z1929 u40 40),Z2990,(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z314,Z4064,Z314,Z314⟩,Z1192,(R Z2249 u48 48),Z3488⟩,⟨Z544,(R Z1388 u95 95),(R u34 (R u18 Z2560 18) 34),Z3725⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1736 98),Z2783,Z3901⟩,⟨(R u82 Z1008 82),(R u104 Z2053 104),(R u127 (R u123 Z3056 123) 127),Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3984,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1023,(R u104 (R Z2060 u103 103) 104),(R u123 Z3068 123)⟩,⟨⟨Z319,Z4091,Z319,Z319⟩,(R u32 Z1202 32),(R u112 Z2256 112),Z3496⟩,⟨Z551,Z1430,(R u98 (R u82 Z2587 82) 98),Z3741⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2799,Z3910⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4010,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1064,Z2109,(R Z3200 u61 61)⟩,⟨⟨Z406,Z4117,Z406,Z406⟩,Z1247,(R Z2302 u61 61),Z3572⟩,⟨(R Z617 u80 80),Z1481,Z2654,Z3810⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1801 34),Z2920,Z3929⟩⟩,⟨⟨⟨Z187,Z4029,Z187,Z187⟩,(R u82 Z1109 82),(R u98 Z2157 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,(R u112 Z2356 112),Z3618⟩,⟨Z639,(R u32 Z1513 32),Z2707,Z3848⟩,⟨Z922,Z1872,(R Z2963 u125 125),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4049,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1167,(R u123 Z2199 123),Z3428⟩,⟨⟨Z525,Z4158,Z525,Z525⟩,Z1355,Z2488,Z3686⟩,⟨Z687,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2755,Z3882⟩,⟨Z967,(R u104 (R u98 Z1943 98) 104),Z3003,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3994 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,Z2074,(R (R Z3093 u28 28) u59 59)⟩,⟨⟨Z331,(R Z4103 u103 103),Z331,Z331⟩,Z1214,(R u112 Z2266 112),Z3517⟩,⟨Z562,(R Z1442 u96 96),Z2610,Z3773⟩,⟨Z782,Z1763,Z2805,Z3914⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4014,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1071,Z2117,Z3223⟩,⟨⟨(R u1 Z421 1),Z4121,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1256,Z2320,Z3578⟩,⟨Z622,(R (R Z1496 u95 95) u125 125),Z2664,Z3826⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z3934⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4033,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,Z2170,Z3321⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4146,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,(R u82 Z1316 82),Z2363,Z3635⟩,⟨Z657,Z1519,(R (R Z2722 u55 55) u61 61),Z3860⟩,⟨Z935,(R (R Z1899 u97 97) u103 103),Z2969,(R Z3953 u78 78)⟩⟩,⟨⟨⟨Z302,Z4057,Z302,Z302⟩,(R (R Z1180 u95 95) u119 119),Z2223,Z3446⟩,⟨⟨Z531,Z4162,Z531,Z531⟩,(R (R Z1367 u31 31) u59 59),Z2513,Z3706⟩,⟨Z729,(R u34 (R u1 Z1666 1) 34),Z2762,Z3886⟩,⟨(R u18 Z982 18),Z1976,Z3015,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3998,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1046,Z2083,(R u123 Z3100 123)⟩,⟨⟨Z343,(R Z4108 u103 103),Z343,Z343⟩,Z1227,Z2276,Z3538⟩,⟨(R Z590 u28 28),Z1455,(R (R Z2620 u55 55) u59 59),Z3789⟩,⟨(R u32 Z789 32),Z1768,(R Z2881 u55 55),(R Z3918 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1077 18),(R u34 Z2128 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1268,(R Z2327 u125 125),Z3595⟩,⟨Z628,Z1500,Z2673,Z3830⟩,⟨(R u82 Z906 82),(R u104 (R u98 Z1838 98) 104),(R u123 Z2940 123),Z3938⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4040,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1141,Z2177,Z3327⟩,⟨⟨Z516,Z4150,Z516,Z516⟩,(R u82 Z1325 82),(R u63 Z2394 63),Z3644⟩,⟨Z663,Z1535,Z2736,Z3868⟩,⟨Z941,(R u34 Z1910 34),Z2977,(R Z3957 u78 78)⟩⟩,⟨⟨⟨Z308,Z4061,Z308,Z308⟩,(R u32 Z1187 32),Z2232,Z3464⟩,⟨⟨Z541,Z4166,Z541,Z541⟩,(R u123 Z1382 123),Z2541,Z3721⟩,⟨(R Z749 u31 31),(R u34 Z1723 34),Z2779,Z3898⟩,⟨(R u82 Z999 82),(R Z1984 u55 55),(R u127 (R u123 Z3050 123) 127),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4006,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1053,Z2094,Z3195⟩,⟨⟨Z361,(R Z4112 u103 103),Z361,Z361⟩,Z1236,Z2289,Z3543⟩,⟨(R Z613 u80 80),(R (R Z1471 u31 31) u61 61),(R Z2643 u119 119),Z3801⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1793 u97 97) u103 103),(R u104 Z2901 104),Z3922⟩⟩,⟨⟨⟨Z174,Z4024,Z174,Z174⟩,(R u18 Z1089 18),(R u98 Z2148 98),(R u63 Z3266 63)⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1282,Z2336,Z3614⟩,⟨Z633,(R u32 Z1504 32),Z2691,Z3837⟩,⟨(R u82 Z912 82),Z1855,Z2948,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4045,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2191 u59 59),Z3335⟩,⟨⟨Z520,Z4154,Z520,Z520⟩,(R u82 Z1332 82),(R u63 Z2401 63),Z3680⟩,⟨(R Z669 u78 78),(R (R Z1552 u78 78) u96 96),(R Z2749 u119 119),Z3877⟩,⟨Z960,(R u104 (R u98 Z1932 98) 104),Z2991,Z3961⟩⟩,⟨⟨⟨Z315,(R Z4079 u103 103),Z315,Z315⟩,(R u32 Z1196 32),(R u112 Z2250 112),Z3489⟩,⟨Z545,Z1423,(R u34 (R u18 Z2561 18) 34),Z3732⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1737 98),Z2787,Z3902⟩,⟨(R u82 Z1009 82),(R u112 (R u104 Z2054 104) 112),(R u127 (R u123 Z3057 123) 127),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3985,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1025,Z2064,Z3071⟩,⟨⟨Z320,Z4095,Z320,Z320⟩,Z1205,Z2258,Z3498⟩,⟨Z555,Z1436,Z2594,Z3756⟩,⟨Z778,Z1746,Z2800,Z3911⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4011,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1065,(R Z2112 u97 97),(R Z3201 u61 61)⟩,⟨⟨(R u1 Z411 1),Z4118,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1248,Z2307,Z3574⟩,⟨Z618,Z1490,Z2655,Z3813⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1802 34),Z2921,Z3930⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4030,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1113 82),(R u98 Z2160 98),Z3317⟩,⟨⟨(R u65 Z452 65),Z4143,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1293 18),(R u112 Z2357 112),Z3619⟩,⟨Z640,(R u32 Z1514 32),Z2710,Z3849⟩,⟨Z924,Z1874,Z2965,(R (R Z3949 u78 78) u103 103)⟩⟩,⟨⟨⟨Z262,(R Z4053 u103 103),Z262,Z262⟩,(R Z1176 u95 95),Z2200,Z3437⟩,⟨⟨Z528,Z4159,Z528,Z528⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2499,Z3688⟩,⟨Z724,(R u32 (R Z1630 u31 31) 32),Z2756,Z3883⟩,⟨Z970,(R u104 (R u98 Z1944 98) 104),Z3004,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,Z2076,(R (R Z3094 u28 28) u59 59)⟩,⟨⟨Z332,(R Z4104 u103 103),Z332,Z332⟩,Z1215,(R u112 Z2267 112),Z3524⟩,⟨Z564,Z1447,(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨(R u32 Z783 32),Z1764,Z2859,Z3915⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4015,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1072,(R u34 Z2119 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4122,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1260,(R (R Z2323 u111 111) u125 125),Z3579⟩,⟨Z624,(R (R Z1497 u95 95) u125 125),Z2665,Z3827⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z3935⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4034,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1130,Z2171,Z3323⟩,⟨⟨Z512,Z4147,Z512,Z512⟩,(R u82 Z1319 82),(R u112 Z2367 112),Z3639⟩,⟨Z658,Z1520,(R (R Z2724 u55 55) u61 61),Z3861⟩,⟨Z936,(R (R Z1900 u97 97) u103 103),Z2971,(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z304,Z4058,Z304,Z304⟩,(R (R Z1181 u95 95) u119 119),Z2226,Z3460⟩,⟨⟨Z532,Z4163,Z532,Z532⟩,(R u123 Z1371 123),(R Z2537 u97 97),Z3716⟩,⟨Z735,(R u34 (R u1 Z1668 1) 34),Z2767,Z3895⟩,⟨(R u18 Z983 18),(R (R Z1979 u40 40) u55 55),Z3017,Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4002,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1048,Z2086,(R Z3123 u128 128)⟩,⟨⟨(R Z348 u103 103),(R Z4109 u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,(R Z1229 u96 96),Z2277,Z3539⟩,⟨Z599,Z1464,Z2624,Z3792⟩,⟨(R u32 Z791 32),Z1770,(R (R Z2883 u40 40) u55 55),Z3919⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),(R u34 Z2131 34),(R u63 Z3235 63)⟩,⟨⟨(R u65 Z437 65),Z4127,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1273,(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z630,(R u32 Z1501 32),Z2679,Z3832⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),(R u123 Z2941 123),Z3939⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4042,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1151 u31 31) u55 55),Z2179,Z3328⟩,⟨⟨Z517,Z4151,Z517,Z517⟩,(R u82 Z1328 82),(R u63 Z2396 63),Z3651⟩,⟨Z664,(R (R Z1547 u78 78) u96 96),Z2745,Z3873⟩,⟨Z948,(R u34 Z1911 34),Z2978,(R Z3958 u78 78)⟩⟩,⟨⟨⟨Z309,Z4062,Z309,Z309⟩,(R u32 Z1190 32),Z2233,Z3465⟩,⟨⟨Z542,Z4167,Z542,Z542⟩,(R u123 Z1383 123),(R u34 (R u18 Z2551 18) 34),Z3722⟩,⟨(R Z750 u31 31),(R u34 (R Z1729 u2 2) 34),Z2781,Z3899⟩,⟨(R u82 Z1000 82),(R u112 (R u104 Z2051 104) 112),(R u127 (R u123 Z3051 123) 127),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1057,Z2096,Z3196⟩,⟨⟨(R u104 Z386 104),(R Z4113 u103 103),(R u104 Z386 104),(R u104 Z386 104)⟩,Z1239,(R Z2297 u61 61),Z3546⟩,⟨(R Z614 u80 80),(R (R Z1473 u31 31) u61 61),Z2647,Z3803⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1794 u97 97) u103 103),(R u104 Z2904 104),Z3923⟩⟩,⟨⟨⟨Z176,Z4026,Z176,Z176⟩,(R u18 Z1094 18),(R u98 Z2151 98),(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u65 Z446 65),Z4131,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1283,Z2337,Z3615⟩,⟨Z634,Z1507,Z2697,Z3840⟩,⟨(R u82 Z914 82),Z1866,(R u123 Z2952 123),(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4046,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1156,(R Z2193 u59 59),Z3337⟩,⟨⟨Z521,Z4155,Z521,Z521⟩,(R u82 Z1334 82),(R u63 Z2402 63),Z3682⟩,⟨Z674,(R u32 Z1620 32),(R (R Z2750 u119 119) u125 125),Z3879⟩,⟨Z961,(R u98 Z1936 98),Z2992,Z3962⟩⟩,⟨⟨⟨Z316,Z4081,Z316,Z316⟩,(R u32 Z1197 32),Z2253,Z3491⟩,⟨Z546,Z1424,(R u98 (R u82 Z2577 82) 98),Z3733⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1739 98),Z2788,(R Z3906 u103 103)⟩,⟨(R u82 Z1010 82),(R u112 (R u104 Z2055 104) 112),(R u127 (R u123 Z3061 123) 127),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3986,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1027,Z2065,Z3085⟩,⟨⟨Z328,Z4097,Z328,Z328⟩,Z1211,(R u112 Z2261 112),Z3500⟩,⟨Z556,Z1440,Z2598,Z3763⟩,⟨Z779,Z1751,Z2802,Z3912⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4012,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1069,(R Z2114 u97 97),Z3221⟩,⟨⟨(R u1 Z417 1),Z4119,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1251,Z2309,Z3575⟩,⟨Z620,(R Z1494 u95 95),Z2656,Z3817⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2922,Z3932⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4031,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1115 82),(R u98 Z2161 98),Z3318⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,(R u18 Z1297 18),(R u112 Z2358 112),Z3620⟩,⟨Z643,(R u32 Z1515 32),Z2719,Z3854⟩,⟨Z926,Z1886,Z2966,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4054,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,(R (R Z1177 u95 95) u119 119),(R u123 Z2212 123),Z3439⟩,⟨⟨Z529,Z4160,Z529,Z529⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2511,Z3697⟩,⟨Z725,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2757,Z3884⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),Z3007,(R Z3969 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3996,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,Z2077,(R (R Z3096 u28 28) u59 59)⟩,⟨⟨Z334,(R Z4106 u103 103),Z334,Z334⟩,Z1218,(R u112 Z2268 112),Z3525⟩,⟨Z565,Z1452,(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨(R u32 Z785 32),Z1765,Z2872,Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1074,(R u34 Z2122 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4123,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1262,(R (R Z2325 u111 111) u125 125),Z3589⟩,⟨Z625,(R Z1498 u125 125),Z2670,Z3828⟩,⟨(R u82 Z902 82),(R u104 (R u98 Z1836 98) 104),(R (R Z2935 u59 59) u61 61),Z3936⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4038 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1132,Z2174,Z3324⟩,⟨⟨Z513,Z4148,Z513,Z513⟩,(R u82 Z1322 82),(R u112 Z2369 112),Z3641⟩,⟨Z659,Z1525,(R (R Z2726 u55 55) u61 61),Z3864⟩,⟨Z937,(R (R Z1901 u97 97) u103 103),Z2972,(R Z3955 u78 78)⟩⟩,⟨⟨⟨Z305,Z4059,Z305,Z305⟩,Z1182,Z2227,Z3462⟩,⟨⟨Z534,Z4164,Z534,Z534⟩,(R u123 Z1376 123),(R Z2538 u97 97),Z3718⟩,⟨(R Z747 u31 31),(R u34 (R u1 Z1669 1) 34),Z2768,(R Z3896 u78 78)⟩,⟨(R u82 Z997 82),(R (R Z1982 u40 40) u55 55),(R u127 (R u123 Z3045 123) 127),Z3974⟩⟩⟩,⟨⟨⟨⟨Z88,Z4004,Z88,Z88⟩,Z1051,Z2089,Z3177⟩,⟨⟨(R Z349 u103 103),(R Z4110 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,(R Z1234 u96 96),Z2281,Z3540⟩,⟨Z600,(R (R Z1469 u31 31) u61 61),(R u123 Z2629 123),Z3793⟩,⟨(R u32 Z794 32),Z1781,(R (R Z2884 u40 40) u55 55),Z3920⟩⟩,⟨⟨⟨Z139,(R Z4022 u103 103),Z139,Z139⟩,(R u18 Z1083 18),(R u34 Z2134 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1274,Z2329,Z3602⟩,⟨Z631,(R u32 Z1502 32),Z2680,Z3833⟩,⟨(R u82 Z909 82),Z1852,(R u123 Z2942 123),(R Z3940 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4043,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1153 u31 31) u55 55),Z2183,Z3331⟩,⟨⟨Z518,Z4152,Z518,Z518⟩,(R u82 Z1329 82),(R u63 Z2398 63),Z3670⟩,⟨(R Z665 u78 78),(R (R Z1549 u78 78) u96 96),(R (R Z2747 u119 119) u125 125),Z3874⟩,⟨Z949,(R u34 Z1922 34),Z2989,(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z310,Z4063,Z310,Z310⟩,(R u32 Z1191 32),(R Z2245 u48 48),Z3467⟩,⟨Z543,(R u123 Z1387 123),(R u34 (R u18 Z2557 18) 34),Z3724⟩,⟨Z761,(R u98 Z1735 98),Z2782,Z3900⟩,⟨(R u82 Z1007 82),(R u112 (R u104 Z2052 104) 112),(R u127 (R u123 Z3055 123) 127),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4008,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1058,Z2102,(R Z3198 u61 61)⟩,⟨⟨(R u104 Z398 104),Z4114,(R u104 Z398 104),(R u104 Z398 104)⟩,Z1242,(R Z2299 u61 61),Z3553⟩,⟨Z615,Z1478,Z2652,Z3806⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1795 u97 97) u103 103),(R (R Z2907 u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨Z184,Z4027,Z184,Z184⟩,(R u82 Z1103 82),(R u98 Z2152 98),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z447 65),Z4132,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1285,Z2339,Z3616⟩,⟨Z637,Z1510,Z2699,Z3841⟩,⟨(R u82 (R Z916 u66 66) 82),Z1867,(R u123 Z2953 123),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4047,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1158,(R Z2195 u59 59),Z3339⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,Z1337,(R u112 (R u104 Z2472 104) 112),Z3683⟩,⟨Z675,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R (R Z2752 u119 119) u125 125),Z3880⟩,⟨Z962,(R u98 Z1937 98),Z2997,Z3963⟩⟩,⟨⟨⟨Z317,Z4083,Z317,Z317⟩,(R u32 Z1199 32),(R u112 Z2254 112),Z3493⟩,⟨Z547,Z1428,(R u98 (R u82 Z2583 82) 98),Z3735⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1740 98),Z2793,Z3907⟩,⟨(R u82 Z1011 82),(R u104 Z2056 104),(R u127 (R u123 Z3062 123) 127),Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
