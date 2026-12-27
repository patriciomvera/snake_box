import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 3825655833) (lf 3514795) (lf 17314168838)) (node (lf 12282224791) (lf 14027399367) (lf 3285391) (lf 12282224791)) (node (lf 160532187676712) (lf 14832803989) (lf 133054732320846) (lf 160532187676712)) (node (lf 11142112670088899641358) (lf 1630362445917470794) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 112711552966797) (lf 11584834534455803985946) (lf 3244331) (lf 112711552966797)) (node (lf 50029859676187) (lf 119860593524939) (lf 3416479) (lf 50029859676187)) (node (lf 126455515512999) (lf 12765570287955625000986) (lf 126455515512999) (lf 126455515512999)) (node (lf 97318524493969) (lf 15906717900) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 113811198828687) (lf 12685107373) (lf 3359035) (lf 113811198828687)) (node (lf 6936696433977169445004) (lf 12322848423588720590862) (lf 86871619387416) (lf 6936696433977169445004)) (node (lf 32438747504683) (lf 121510666272924) (lf 32438747504683) (lf 32438747504683)) (node (lf 16308936883) (lf 134156727763122) (lf 16308936883) (lf 16308936883))) (node (node (lf 1728663) (lf 12416589985) (lf 3490139) (lf 1728663)) (node (lf 87971601793166) (lf 1728595) (lf 128653464518686) (lf 87971601793166)) (node (lf 128655344124075) (lf 1612345848116068390) (lf 128655344124075) (lf 128655344124075)) (node (lf 30239992635415) (lf 208914994790492) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 1122313) (lf 12416639157) (lf 3473689) (lf 1122313)) (node (lf 1253401) (lf 14564335817) (lf 3482023) (lf 1253401)) (node (lf 12081004712) (lf 118761350283414) (lf 1884262) (lf 12081004712)) (node (lf 96218744414351) (lf 129207851638955) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 17043571204103) (lf 102816351084699) (lf 3440943) (lf 17043571204103)) (node (lf 50029859659787) (lf 14027432139) (lf 3408255) (lf 50029859659787)) (node (lf 3825606697) (lf 120960977617050) (lf 3825606697) (lf 3825606697)) (node (lf 797232803100295312) (lf 202317387923504) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 82209907429028706310520840) (lf 12684992669) (lf 3522875) (lf 82209907429028706310520840)) (node (lf 8117414157133615890572) (lf 936862535504150670) (lf 126454038577176) (lf 8117414157133615890572)) (node (lf 58827831894059) (lf 1859683) (lf 58827831894059) (lf 58827831894059)) (node (lf 16308986035) (lf 958579) (lf 16308986035) (lf 16308986035))) (node (node (lf 10537345173) (lf 103366442483872) (lf 3309923) (lf 10537345173)) (node (lf 18144022470681) (lf 16309248211) (lf 119858981978166) (lf 18144022470681)) (node (lf 4094042157) (lf 127558852821158) (lf 4094042157) (lf 4094042157)) (node (lf 11437260579116744491030) (lf 778303) (lf 11437260579116744491030) (lf 11437260579116744491030)))) (node (node (node (lf 109962438246537) (lf 12416524441) (lf 3522847) (lf 109962438246537)) (node (lf 119309428007049) (lf 1663051) (lf 3252619) (lf 119309428007049)) (node (lf 30239724199943) (lf 1777753) (lf 30239724199943) (lf 30239724199943)) (node (lf 96218677297294) (lf 1062978719843958954) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 43433863553039) (lf 102816283967642) (lf 3277107) (lf 43433863553039)) (node (lf 14698127515) (lf 14832771277) (lf 3539327) (lf 14698127515)) (node (lf 15637749927) (lf 6241869909) (lf 15637749927) (lf 15637749927)) (node (lf 63225878470707) (lf 64329148424243) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 6493974569610265067656) (lf 4228341791) (lf 3293509) (lf 6493974569610265067656)) (node (lf 86441664369572614550798358) (lf 1712209) (lf 119857237147676) (lf 86441664369572614550798358)) (node (lf 10994736881380184383498) (lf 194621209395299) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12416622771) (lf 958517) (lf 12416622771) (lf 12416622771))) (node (node (lf 17044108140551) (lf 1745101) (lf 3424615) (lf 17044108140551)) (node (lf 88521357631641) (lf 5973385299) (lf 113262180548666) (lf 88521357631641)) (node (lf 15906250925) (lf 860263) (lf 15906250925) (lf 15906250925)) (node (lf 101167352135830) (lf 3195139) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 2885902347) (lf 33539064422427) (lf 3260709) (lf 2885902347)) (node (lf 7969822190145161576584) (lf 120410416455883) (lf 3187075) (lf 7969822190145161576584)) (node (lf 127005338443943) (lf 14564270233) (lf 127005338443943) (lf 127005338443943)) (node (lf 3288719377) (lf 7315742765) (lf 3288719377) (lf 3288719377))) (node (node (lf 43432789794823) (lf 4094124061) (lf 3424567) (lf 43432789794823)) (node (lf 14698373275) (lf 14832738445) (lf 119856431841296) (lf 14698373275)) (node (lf 12416524425) (lf 121510733455517) (lf 12416524425) (lf 12416524425)) (node (lf 12282405043) (lf 1666395090623021106) (lf 12282405043) (lf 12282405043))) (node (node (lf 1269909) (lf 1548473) (lf 3490127) (lf 1269909)) (node (lf 88521357615255) (lf 5436448785) (lf 113260301500446) (lf 88521357615255)) (node (lf 129205167055019) (lf 16242262243) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443220149) (lf 206715971502168) (lf 16443220149) (lf 16443220149))) (node (node (lf 12282175639) (lf 15503794375) (lf 3391851) (lf 12282175639)) (node (lf 88521223381137) (lf 16443416787) (lf 119860592590926) (lf 88521223381137)) (node (lf 26941189349391) (lf 15638249672) (lf 26941189349391) (lf 26941189349391)) (node (lf 31339772813337) (lf 3326211) (lf 31339772813337) (lf 31339772813337))))) (node (node (node (node (lf 1543626759) (lf 3825639449) (lf 3547567) (lf 1543626759)) (node (lf 1302679) (lf 14564270279) (lf 3375473) (lf 1302679)) (node (lf 1417385) (lf 14564352199) (lf 1785946) (lf 1417385)) (node (lf 11142112669538808283150) (lf 1630362445917470762) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 112161729937549) (lf 11584834533905444192282) (lf 3309867) (lf 112161729937549)) (node (lf 50029725442059) (lf 128656686547147) (lf 3473789) (lf 50029725442059)) (node (lf 126456052383911) (lf 12765570287955624935450) (lf 126456052383911) (lf 126456052383911)) (node (lf 11879702673) (lf 15906472108) (lf 11879702673) (lf 11879702673))) (node (node (lf 95668115996815) (lf 12685107357) (lf 3391803) (lf 95668115996815)) (node (lf 8117288054694580748428) (lf 12322848423038629232654) (lf 113259898847256) (lf 8117288054694580748428)) (node (lf 58827026571307) (lf 6376087631) (lf 58827026571307) (lf 58827026571307)) (node (lf 12550856883) (lf 1099011914909499570) (lf 12550856883) (lf 12550856883))) (node (node (lf 1466523) (lf 1515697) (lf 3318163) (lf 1466523)) (node (lf 87971601760398) (lf 16309199059) (lf 133051511095326) (lf 87971601760398)) (node (lf 1417261) (lf 1612345298024710182) (lf 1417261) (lf 1417261)) (node (lf 11437260579666835947558) (lf 208914994790460) (lf 11437260579666835947558) (lf 11437260579666835947558)))) (node (node (node (lf 13745036271623) (lf 12416639145) (lf 3408159) (lf 13745036271623)) (node (lf 48930482233367) (lf 14027399305) (lf 3359091) (lf 48930482233367)) (node (lf 1368103) (lf 14497235094) (lf 1917034) (lf 1368103)) (node (lf 96768768688294) (lf 129758144512202) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 43431850270727) (lf 103366643826858) (lf 3457327) (lf 43431850270727)) (node (lf 50031738740763) (lf 14832738507) (lf 3441023) (lf 50031738740763)) (node (lf 11879653543) (lf 120960977551514) (lf 11879653543) (lf 11879653543)) (node (lf 1466419) (lf 202317119488048) (lf 1466419) (lf 1466419))) (node (node (lf 97316511015049) (lf 851282596235411612) (lf 3350935) (lf 97316511015049)) (node (lf 1302559) (lf 114363102478478) (lf 86871887822876) (lf 1302559)) (node (lf 58827026554891) (lf 63229100089443) (lf 58827026554891) (lf 58827026554891)) (node (lf 1482805) (lf 7852679221) (lf 1482805) (lf 1482805))) (node (node (lf 99516339658901) (lf 178126521466952) (lf 3342691) (lf 99516339658901)) (node (lf 18144022470673) (lf 1794259) (lf 1490998) (lf 18144022470673)) (node (lf 11879686315) (lf 127558852591782) (lf 11879686315) (lf 11879686315)) (node (lf 101717107957927) (lf 25636356158) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 109962438312073) (lf 833265998702641304) (lf 3277089) (lf 109962438312073)) (node (lf 6789122479188201341064) (lf 50033081294923) (lf 3375481) (lf 6789122479188201341064)) (node (lf 56628540203047) (lf 5973385241) (lf 56628540203047) (lf 56628540203047)) (node (lf 1450033) (lf 129207784521898) (lf 1450033) (lf 1450033))) (node (node (lf 25840603750411) (lf 1548349) (lf 3309875) (lf 25840603750411)) (node (lf 12550660251) (lf 15906513101) (lf 86871082516496) (lf 12550660251)) (node (lf 12416589993) (lf 6241869853) (lf 12416589993) (lf 12416589993)) (node (lf 1378133375436881971) (lf 1666395641519816786) (lf 1378133375436881971) (lf 1378133375436881971))) (node (node (lf 7674638256168252850316) (lf 4228309039) (lf 3342661) (lf 7674638256168252850316)) (node (lf 86441664369572614550798350) (lf 5436465229) (lf 1277980) (lf 86441664369572614550798350)) (node (lf 102816082665643) (lf 133606435250403) (lf 102816082665643) (lf 102816082665643)) (node (lf 12685058227) (lf 134706483601589) (lf 12685058227) (lf 12685058227))) (node (node (lf 30238650343447) (lf 14228750536) (lf 3457383) (lf 30238650343447)) (node (lf 10805829789) (lf 6241820755) (lf 119859250413626) (lf 10805829789)) (node (lf 15906349229) (lf 7047274537) (lf 15906349229) (lf 15906349229)) (node (lf 101167352037526) (lf 3227907) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 5033517067) (lf 32439015923739) (lf 3309861) (lf 5033517067)) (node (lf 7969822190145161560200) (lf 129206509478091) (lf 3219847) (lf 7969822190145161560200)) (node (lf 127005875314855) (lf 119311240331416) (lf 127005875314855) (lf 127005875314855)) (node (lf 3288670225) (lf 893005) (lf 3288670225) (lf 3288670225))) (node (node (lf 43433863667727) (lf 4094074909) (lf 3473719) (lf 43433863667727)) (node (lf 1286173) (lf 15906480269) (lf 1179664) (lf 1286173)) (node (lf 15637881001) (lf 121510733389981) (lf 15637881001) (lf 15637881001)) (node (lf 133602945179827) (lf 133605898215603) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 1466517) (lf 12685025441) (lf 3359067) (lf 1466517)) (node (lf 88521357615247) (lf 114912858316945) (lf 119857371365406) (lf 88521357615247)) (node (lf 102266259734699) (lf 1892455) (lf 102266259734699) (lf 102266259734699)) (node (lf 9002857885867424759956) (lf 206715971502136) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 1253527) (lf 15503843527) (lf 3441003) (lf 1253527)) (node (lf 10805813401) (lf 14832836821) (lf 1687630) (lf 10805813401)) (node (lf 25841409253391) (lf 15638003880) (lf 25841409253391) (lf 25841409253391)) (node (lf 3825655861) (lf 3350935) (lf 3825655861) (lf 3825655861))))) (node (node (node (node (lf 2617368583) (lf 3825541145) (lf 3383707) (lf 2617368583)) (node (lf 1499287) (lf 15638012103) (lf 3408241) (lf 1499287)) (node (lf 1482921) (lf 14564253847) (lf 126458467762266) (lf 1482921)) (node (lf 97318524510375) (lf 1630362445917274154) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 1171471) (lf 103916399648939) (lf 3359023) (lf 1171471)) (node (lf 50031738724379) (lf 128657491869899) (lf 3359103) (lf 50031738724379)) (node (lf 126456052433063) (lf 120960977617098) (lf 126456052433063) (lf 126456052433063)) (node (lf 11879686289) (lf 202317388120144) (lf 11879686289) (lf 11879686289))) (node (node (lf 113260302041231) (lf 103916399665309) (lf 3473723) (lf 113260302041231)) (node (lf 8117414157133615939732) (lf 113813078204559) (lf 119856968712216) (lf 8117414157133615939732)) (node (lf 58827831877675) (lf 6376087583) (lf 58827831877675) (lf 58827831877675)) (node (lf 133603213631667) (lf 133605831098546) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 1728667) (lf 1515681) (lf 3514795) (lf 1728667)) (node (lf 87421510402190) (lf 1745107) (lf 1425454) (lf 87421510402190)) (node (lf 3288703019) (lf 127008828350631) (lf 3288703019) (lf 3288703019)) (node (lf 11437260579666835947542) (lf 208914994659388) (lf 11437260579666835947542) (lf 11437260579666835947542)))) (node (node (node (lf 92919001391241) (lf 12416639129) (lf 3473695) (lf 92919001391241)) (node (lf 84626873552489231146975240) (lf 15638143177) (lf 3391859) (lf 84626873552489231146975240)) (node (lf 30239724216359) (lf 14497136790) (lf 1982578) (lf 30239724216359)) (node (lf 96768768688270) (lf 129758144512170) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 25840603766799) (lf 103366643826842) (lf 3506479) (lf 25840603766799)) (node (lf 10671595675) (lf 15906480331) (lf 3473791) (lf 10671595675)) (node (lf 12416524455) (lf 120410617757850) (lf 12416524455) (lf 12416524455)) (node (lf 32439284441139) (lf 1990771) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 97316510998665) (lf 4228341815) (lf 3547567) (lf 97316510998665)) (node (lf 17044242358287) (lf 114363102445710) (lf 102265050841116) (lf 17044242358287)) (node (lf 10994520702001000833034) (lf 194620672491619) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 3825639475) (lf 7852679253) (lf 3825639475) (lf 3825639475))) (node (node (lf 117110136316053) (lf 1679561) (lf 3359079) (lf 117110136316053)) (node (lf 18144022437905) (lf 1990867) (lf 126456051843126) (lf 18144022437905)) (node (lf 12684992683) (lf 127008761233574) (lf 12684992683) (lf 12684992683)) (node (lf 100617327796375) (lf 3162371) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 1812062219) (lf 1531963) (lf 3178789) (lf 1812062219)) (node (lf 7969714099905612644488) (lf 58829979639883) (lf 3424633) (lf 7969714099905612644488)) (node (lf 56628540137479) (lf 5973286937) (lf 56628540137479) (lf 56628540137479)) (node (lf 3288719405) (lf 893035) (lf 3288719405) (lf 3288719405))) (node (node (lf 43432789794827) (lf 4094124085) (lf 3359031) (lf 43432789794827)) (node (lf 14698143899) (lf 14027432077) (lf 102264245534736) (lf 14698143899)) (node (lf 11879653513) (lf 6241820701) (lf 11879653513) (lf 11879653513)) (node (lf 1378164162030895155) (lf 1666395641519816754) (lf 1378164162030895155) (lf 1378164162030895155))) (node (node (lf 7674638256168252833928) (lf 4228309023) (lf 3359055) (lf 7674638256168252833928)) (node (lf 86441664369572614550765582) (lf 5436465225) (lf 100066161770526) (lf 86441664369572614550765582)) (node (lf 129204361732267) (lf 15705358563) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443154611) (lf 16443654356) (lf 16443154611) (lf 16443154611))) (node (node (lf 30238247673863) (lf 1630279) (lf 3539303) (lf 30238247673863)) (node (lf 10805829785) (lf 14564368595) (lf 1523770) (lf 10805829785)) (node (lf 8707709976289488486540) (lf 860233) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100617260679318) (lf 3260675) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 1155085) (lf 11584834534455804051498) (lf 3326245) (lf 1155085)) (node (lf 1269787) (lf 129207314784459) (lf 3375485) (lf 1269787)) (node (lf 127005875364007) (lf 1794139) (lf 127005875364007) (lf 127005875364007)) (node (lf 11879702701) (lf 892973) (lf 11879702701) (lf 11879702701))) (node (node (lf 96217938927759) (lf 4094009373) (lf 3522871) (lf 96217938927759)) (node (lf 33537051025429) (lf 1695823) (lf 126453501706256) (lf 33537051025429)) (node (lf 8560118009301034123400) (lf 121510666338508) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12550840499) (lf 134156727894226) (lf 12550840499) (lf 12550840499))) (node (node (lf 1269911) (lf 1548465) (lf 3391835) (lf 1269911)) (node (lf 88521357582479) (lf 114912858284177) (lf 1294366) (lf 88521357582479)) (node (lf 128654538801323) (lf 1612345848116297798) (lf 128654538801323) (lf 128654538801323)) (node (lf 1499191) (lf 206715971371064) (lf 1499191) (lf 1499191))) (node (node (lf 10671562903) (lf 126457663258823) (lf 3457387) (lf 10671562903)) (node (lf 10805813393) (lf 16443449557) (lf 126457662455886) (lf 10805813393)) (node (lf 11142112670088899674150) (lf 1925227) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 31339772715033) (lf 3449251) (lf 31339772715033) (lf 31339772715033))))) (node (node (node (node (lf 4764852231) (lf 11511025036863824265240) (lf 3375377) (lf 4764852231)) (node (lf 12282224791) (lf 13490512009) (lf 3457393) (lf 12282224791)) (node (lf 1482925) (lf 14497235142) (lf 128657491050586) (lf 1482925)) (node (lf 97318524510351) (lf 1630361895557480490) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 43431850270731) (lf 103916399583387) (lf 3408175) (lf 43431850270731)) (node (lf 32437673615371) (lf 6241787981) (lf 3383707) (lf 32437673615371)) (node (lf 3825541159) (lf 990912328639266970) (lf 3825541159) (lf 3825541159)) (node (lf 11879653521) (lf 202317388120112) (lf 11879653521) (lf 11879653521))) (node (node (lf 113261375783055) (lf 12685058205) (lf 3506491) (lf 113261375783055)) (node (lf 8117414157133615939724) (lf 114363102478534) (lf 1245208) (lf 8117414157133615939724)) (node (lf 32438747488267) (lf 6375989279) (lf 32438747488267) (lf 32438747488267)) (node (lf 16308953267) (lf 2007157) (lf 16308953267) (lf 16308953267))) (node (node (lf 1728691) (lf 1450145) (lf 3162467) (lf 1728691)) (node (lf 1318945) (lf 133605361361107) (lf 113261912113206) (lf 1318945)) (node (lf 4094009387) (lf 127558852821190) (lf 4094009387) (lf 4094009387)) (node (lf 11437260579666835849238) (lf 208914457788476) (lf 11437260579666835849238) (lf 11437260579666835849238)))) (node (node (node (lf 110511187435657) (lf 12416622745) (lf 3490079) (lf 110511187435657)) (node (lf 119307817394313) (lf 14564270217) (lf 3424627) (lf 119307817394313)) (node (lf 56628540153895) (lf 14094483606) (lf 133056342933606) (lf 56628540153895)) (node (lf 96768768655502) (lf 129758144315562) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 43432789811215) (lf 103366643761306) (lf 3522863) (lf 43432789811215)) (node (lf 12550643867) (lf 13758980237) (lf 3506559) (lf 12550643867)) (node (lf 11342766217) (lf 1810525) (lf 11342766217) (lf 11342766217)) (node (lf 63225878454323) (lf 64329148555347) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 114910844559497) (lf 4228341807) (lf 3178821) (lf 114910844559497)) (node (lf 86440483642843358226989070) (lf 113813011087502) (lf 113260167282716) (lf 86440483642843358226989070)) (node (lf 10994736874783114616842) (lf 194621209362531) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 4094107701) (lf 958549) (lf 4094107701) (lf 4094107701))) (node (node (lf 1237015) (lf 1745097) (lf 3408231) (lf 1237015)) (node (lf 1297054836503805968) (lf 16309248211) (lf 128655075131446) (lf 1297054836503805968)) (node (lf 15906218155) (lf 1908841) (lf 15906218155) (lf 15906218155)) (node (lf 101167352135846) (lf 3187075) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 2885804043) (lf 33539064487979) (lf 3195173) (lf 2885804043)) (node (lf 7969822190145161576596) (lf 50033081278475) (lf 3449251) (lf 7969822190145161576596)) (node (lf 10847144907794660253702) (lf 14564368537) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 3288719401) (lf 7315742765) (lf 3288719401) (lf 3288719401))) (node (node (lf 25840603750407) (lf 4094124077) (lf 3408183) (lf 25840603750407)) (node (lf 120409073901723) (lf 15906611405) (lf 113259361976336) (lf 120409073901723)) (node (lf 15637815465) (lf 6241755165) (lf 15637815465) (lf 15637815465)) (node (lf 102816619602099) (lf 1666395641519685682) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 1237141) (lf 4228243487) (lf 3457359) (lf 1237141)) (node (lf 86441664369572064459407374) (lf 5436465169) (lf 102265185058846) (lf 86441664369572064459407374)) (node (lf 129205167038635) (lf 16242229475) (lf 129205167038635) (lf 129205167038635)) (node (lf 16443187381) (lf 16443408564) (lf 16443187381) (lf 16443187381))) (node (node (lf 30238650327047) (lf 13893181639) (lf 3359083) (lf 30238650327047)) (node (lf 10805829777) (lf 14832804051) (lf 126456320278586) (lf 10805829777)) (node (lf 1433647) (lf 860201) (lf 1433647) (lf 1433647)) (node (lf 1515577) (lf 3293443) (lf 1515577) (lf 1515577)))) (node (node (node (lf 95118293082253) (lf 11584834534455804051482) (lf 3211559) (lf 95118293082253)) (node (lf 32437673631771) (lf 129207314800843) (lf 3391869) (lf 32437673631771)) (node (lf 100067236446375) (lf 12765570287955625001034) (lf 100067236446375) (lf 100067236446375)) (node (lf 11879702697) (lf 130307900154029) (lf 11879702697) (lf 11879702697))) (node (node (lf 113810124972175) (lf 12685107381) (lf 3211577) (lf 113810124972175)) (node (lf 51131384569883) (lf 12322848423588720623630) (lf 128652524994576) (lf 51131384569883)) (node (lf 1400875) (lf 121510666338460) (lf 1400875) (lf 1400875)) (node (lf 133603213615283) (lf 134156727894194) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 1466519) (lf 1548449) (lf 3473755) (lf 1466519)) (node (lf 87971601793174) (lf 114912656949392) (lf 126454441230366) (lf 87971601793174)) (node (lf 128655344107691) (lf 1612345848116297766) (lf 128655344107691) (lf 128655344107691)) (node (lf 31339772796951) (lf 206715166064696) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 12282175639) (lf 5973352521) (lf 3539307) (lf 12282175639)) (node (lf 10805780625) (lf 16443482325) (lf 128656685744206) (lf 10805780625)) (node (lf 11142112670088899674126) (lf 59930564976683) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 3825655849) (lf 3482023) (lf 3825655849) (lf 3825655849))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144625d819909c9 0x11b2144c28904e5 0x125c214446d894e 0xdc4284451388e2) (w 0x145e02e822c8a2b 0x125228cc2db0595 0x2ac27a4495892e 0x147618c82728a37)) (q (w 0xf62212c4a70849 0x2ac27b43d986e2 0x12bc1f544f78a0a 0x103c28fc401095f) (w 0xfaa291c0d50a43 0x124c202c405094a 0x149e25384928a4b 0xf641ae846d0925))) (q (q (w 0x129c220452986e2 0x1144231841a8883 0xf72295c26b0202 0xffc239452d8a4a) (w 0x14c609681f08a5f 0xc9221ac5270869 0x4c41bd4527853e 0x14d629283da8a67)) (q (w 0xa2229bc2e90649 0x14e616682a98552 0x129429dc4a70905 0xb6c16e8272894b) (w 0x1e40e381f085b7 0x14f603183c485bb 0x642208c4030821 0x44c0be453f82b2)))) (q (q (q (w 0x150e0e281f08a83 0x1032212c4250905 0x382206c42b0912 0x7c22a2c0e300ba) (w 0x2ac069454780de 0x14e629c82ce8a93 0x152e281834509b9 0x3922a6c14902fd)) (q (w 0xbf41de454f810e 0xf5a2a8c2e30616 0x8d41f1455383ae 0xddc1d3455587a2) (w 0x9940714557832e 0x156e1ca83a88ab3 0x3822aec07d01bd 0x122422b455f8082))) (q (q (w 0x1166232845888af 0x116a1fec3fd0871 0x12842214439894e 0x1272205c40b08b7) (w 0x9ec16344398872 0x12ae25583ea8ac3 0x10aa28ec3170a39 0x10d40f3456387fe)) (q (w 0x10ac24484ac8acb 0x159e0c0842b87d6 0x127a217c403085d 0x100420745698942) (w 0x103e02080e48803 0x10722b5c0410319 0xc2a1fdc10107f6 0x116c21b441d85d6))))) (q (q (q (q (w 0x15b61a9838c886f 0x11722b7c0b501bd 0x9dc166445d8942 0x15ce1b883608ae3) (w 0x138e271834b09c1 0x14342bac34b0a15 0x134c05085028aef 0xc5c172830a8af3)) (q (w 0x8fc0db822a85cb 0x1e40e181f08af7 0x121e1ff848680f3 0x15f626983330a05) (w 0x15fe137827105bd 0x124c2c0c4a708ed 0x8e40a482208b07 0x40c08382128b0b))) (q (q (w 0x123e24b848e8427 0x122a23bc53b08ed 0x44c282448b894e 0x122c24144a789d2) (w 0x141624983de8917 0x11de1d484770709 0x161e27d83430a05 0x10542c4c49907d9)) (q (w 0x12322c5c1010002 0x42c1b1448d8942 0x163e10084c68b1b 0x22c8c28f0021) (w 0x12121f6c3ef07da 0xf241db43ef8ad2 0x79c21a83de890b 0x164e0b5815e886b)))) (q (q (q (w 0x88a2cac2010981 0x11222cbc3e90362 0x1bc07244038806 0x1106220849c8893) (w 0xffc21d4599843e 0x10ee2cc83e487ff 0x2b42be84d30472 0xfa405984f50362)) (q (w 0x131a2ccc09d0a96 0x1676100859b81ea 0xf7a2cfc29f059d 0x14ec22a45a186e2) (w 0x13ec1a384dc88ab 0x168e2a5829f0a77 0xcb22d2c1590319 0x37a2d3c0b905d6))) (q (q (w 0x1ec18445a980c2 0x2e419443098a3a 0x11f6244847c8b57 0x165c1c38445888a) (w 0x122628684f50292 0x11ca095c12b0319 0xfa41b181e307fe 0xe14222822087ff)) (q (w 0x11ce2508478888b 0x13d2212c42502fd 0xe541f344798166 0x16be174832c8b5b) (w 0x482238c49708e1 0x144c1b044978a62 0x14c613d82ce8a27 0xc2a2d8c2fb04e5)))))) (q (q (q (q (q (w 0xaac19445b38506 0x16de05a80e48b6b 0xe1221bc43703c9 0x125c0fa45b988fa) (w 0x165c0d88436892f 0x1624227443787d2 0x162a227c26b0002 0x7140fa4589835a)) (q (w 0x16ee120822e8b17 0x9c619f82710681 0xef219fc2e90615 0xb9c19482ff85fe) (w 0xd0614f82c685cf 0xcb22d9c5b3061d 0x7141e245b58b6a 0x6e60dc81f08b7b))) (q (q (w 0x12a22dfc3c90a59 0xfac18f85c188ba 0xa4c14b844e863f 0x113e1ca83808527) (w 0x4e609c82870025 0x170e055825101a1 0x1716128809f01a1 0x6422e3c27b061d)) (q (w 0x14842e1412b8256 0x172625483ea8b87 0xfac24f84a10951 0x9aa254c3e1093f) (w 0x12741f1445388a6 0x147e28f84608b97 0x12c2256c4ad07d5 0x88e1f582230806)))) (q (q (q (w 0xc2c2e6c05f0781 0xbf402f830a8b9f 0x10f22e8c3bd078a 0x794258843d889a) (w 0x8e410f444d87d6 0x175621e81e88ba7 0xf5a2ebc27d060d 0x7561de83c503aa)) (q (w 0x752292c52507b1 0x12941f545d986a6 0xd761b8835c894b 0x14ce1b3853306d9) (w 0x110e22184a10b91 0x2ac19144a18442 0x9ae228826a8bb7 0x1182228c29d0649))) (q (q (w 0xa841c5446188ca 0x110e221821e88cb 0x17061f585c10641 0xc1a2eec2430459) (w 0x42c1af45df84f6 0x178e01780d28bc3 0x2172c07b05c9 0xfe400043f787ee)) (q (w 0xfc61f8800087f3 0x21f9c3f30001 0x1054080400187ea 0x105620b810087eb) (w 0x40220bc4190201 0x12c41f541018836 0x106624c846687d7 0x10521f8c49b07e1))))) (q (q (q (q (w 0x12441f944158936 0x6240800087e7 0xfda20bc481082d 0x118c13543f788c6) (w 0xfe622583f884d7 0x174a20dc24f0b09 0x9fc295444b814a 0x8b40b6815c84ff)) (q (w 0x119e03284638462 0x10ca240c4a50751 0xbdc17f443387ee 0xefc17c83c485ff) (w 0xf9c21c832285f3 0x10e611c8333014a 0x882248c2e10781 0x2040f844998882))) (q (q (w 0xe54240449b838e 0x1296176830e8903 0x12c6257840101a1 0xc82237c56908dd) (w 0xec61f2844b0762 0xe4c225c16f0745 0x6ac2a345858716 0xf642c1844e8a8f)) (q (w 0xc2a1ecc3c90696 0x1bc071458380ba 0xe741cd852a8ba7 0x161614f85848bcb) (w 0xec22f3c2e10615 0xc821d8c333014a 0xc7a2f4c0a10666 0xe541f0431f852a)))) (q (q (q (w 0x27417083208bd7 0x17be1a9838a8bdb 0xc322f8c2eb0649 0x6c421d45f384ea) (w 0x17ae1e485ea8877 0x17d61b6828506d1 0xd4c2f782ab08c9 0x17be03181f088cb)) (q (w 0x179a233c06708cd 0x15c04d45e780de 0xce413940578132 0xadc225409b8676) (w 0xaa219dc38b0726 0xe7c0ad42a985ea 0xa221cfc38b0726 0x8ba144c2fb0562))) (q (q (w 0xeca225c22b00c6 0x2621d9c4ab091e 0x55c1154099801a 0xbbc1e245f7838a) (w 0xadc15683248bf3 0x17f615882728bf7 0x149a1d8c2390761 0x5bc0ad45ff85ea)) (q (w 0x9ec030830c82df 0xbec2ff46018bbe 0x149c032832a8bff 0xf241f24603853e) (w 0x14ce14685328c0b 0xdce1b9810f06bd 0xb2a155c2ab0b61 0x21418545b1804a))))))) (q (q (q (q (q (q (w 0xa6c28c460785da 0x1466176830a8537 0x6ca304c1c90461 0xe7c2c241b38862) (w 0x10c603085de873f 0x1616032805d0b8d 0x8b2299c53306cd 0x1ec04a460b8392)) (q (w 0x183e04080de8c1b 0x38a308c34906bd 0xabc0114613807e 0xabe0ac82308047) (w 0x63230ac1a3031d 0xddc2f24617827e 0x20c072461986ea 0x187605383f88c37))) (q (q (w 0x187e11781d30461 0x642310c159045d 0x642311c12b0246 0x8aa2c9c18f0b26) (w 0xab41504625837e 0x422150c393071a 0x18a61248627848e 0x31e06380590191)) (q (w 0x34a315c1190315 0x14a2316c0a1068a 0xf141e08349078e 0x14341e4843a8a53) (w 0x17c419782390a52 0x2741f4851d0532 0x9d42c2850900c6 0xc2c188853b061e)))) (q (q (q (w 0x2c426982eb00ba 0x10ee2a580b909ea 0x111c20085b1019d 0x33e29d83e9043e) (w 0xe3c1f2813f0931 0xf04223c355078e 0x33c0d8850d078a 0x17c419782890472)) (q (w 0x2741f482990bf6 0x1742c2830b00c6 0x134c26e853b05d6 0x152c05c84f50162) (w 0x13940858190819f 0x12240d883ff027e 0xb142868577086e 0x142c1e082010522))) (q (q (w 0xbec2ff82fd0be2 0x1cc07480cf04e6 0x134c27a843b098e 0x18c05c809d09ba) (w 0x1614284830b0162 0x174187827704ea 0x13ac29d854b05d6 0xffe02e832c819f)) (q (w 0x16b2193c05d064d 0x106e11c841b0882 0x9cc21bc2fb0651 0x110608581808877) (w 0x152a24cc47106bd 0xb1c193c289064e 0x7d4236858c8a53 0xffc185458d893a))))) (q (q (q (q (w 0xac615882de87ff 0x152a16fc42f0881 0xa24183444185d6 0x10d21a0c5270682) (w 0xd9c1b6836f0216 0x10d42e68358886b 0xc5c17e84c70402 0xc44037834107d2)) (q (w 0x9ec2ef808509d6 0x10d629d85c70a96 0x8041ee810b0ac9 0xf1c139828d06d6) (w 0xfa42d783c10532 0x214275831100de 0x1ec263805f0b0a 0x152c13d85df086a))) (q (q (w 0x15821eec53b0b8e 0xa341398299064e 0x10d41ee835906ce 0x9ec2e385df0682) (w 0xc3a193c54b0a76 0xf7629d83070a52 0x142c19383d90a11 0xf7414883110682)) (q (w 0xc1e183854b0a76 0x14321ecc4930b41 0x17c1e24307860e 0xd041878355060e) (w 0xc1e193854b0a76 0xf141e08239088d 0x134c05c806309ea 0xc9404e832f0136)))) (q (q (q (w 0xfa414c85b50bf6 0x14ec1838277064e 0x160c2d743418a96 0x9cc2a585a30bfe) (w 0x14ec18382770682 0xf741aa85d087bb 0x9dc193834104e6 0xc2a1a0c53b060e)) (q (w 0xf7602f8063086e 0x27c244862309c9 0x14242bb850b09ea 0x10d611884eb09ba) (w 0x9760c7825d0459 0x97427a809f0b2d 0xd8c085811309ca 0x11fc23d840308e2))) (q (q (w 0xb1421a813f070e 0x21419684eb0522 0xce418584d300ba 0x1374286827505f6) (w 0x14241a085770a16 0x14ec18383dd064e 0x11b41ec425d8a96 0x7d40fb810b06c6)) (q (w 0xc2c19cc31103e2 0x974194805d019e 0x15dc13a854b07ba 0xc1c19385090682) (w 0x168c2ff83fe84bb 0x97629d854b04ba 0xe1e14c833b0a4d 0x13d411c858d0b59)))))) (q (q (q (q (q (w 0x17405c8063019e 0xc94197809b09a6 0x15dc2858275065a 0x9741398299070e) (w 0x152c1ab830704ee 0xc9c28483410a76 0x52421240cf8882 0x16d421d425d8ab6)) (q (w 0xc3c18582830533 0x20c17580b5060f 0xc9606780410b0e 0x161c193c0830b6d) (w 0x3921a0c0cf064a 0x33a1c3c0cf08f2 0xc941c383d98106 0xcac17b85fc870f))) (q (q (w 0x57a140c281065a 0x164c31181230206 0x33c1ec85b685ef 0x14f21ffc32507bb) (w 0x3941aa842585da 0xce221ac325019e 0x194187830b04ea 0x10d4286834b00c6)) (q (w 0x8542c2850905ee 0x142c06780e5070e 0x7c217bc3250682 0x1614031862304c2) (w 0x63407180e50682 0xc32130c325019e 0x33a154c2cd0552 0xc6a19cc57f01ee)))) (q (q (q (w 0xce4067838781ea 0xc3c13b830b01c6 0xc9406780e500ca 0xf242cc43398682) (w 0x15640f884eb086b 0xb2c1c483c50a1a 0x98403180650672 0xd041ff82f701ca)) (q (w 0xf8a130c0cf064a 0x20c13042f78732 0xf742c34261819e 0xce6041856e864b) (w 0xa0c13e4341819e 0xbac13ec30f0616 0xf7608e81f28733 0x37a1ffc2fd07ad))) (q (q (w 0x161c06780830b0a 0xdb4098811e886f 0x18c24b436786ce 0x984067808701be) (w 0x9d4289443b886e 0x194288830f0302 0x151406f8025007e 0x44c2c383e90106)) (q (w 0x13ac28a826109ca 0x33c21b85090876 0xe4c0b7838a886f 0xe2e04180de82df) (w 0xa0616782810595 0xd9a1a0c341086d 0x9940f9443784f6 0xd8c23783e48877))))) (q (q (q (q (w 0xf141e08349078e 0x110421a850c8883 0xc3c13a83330472 0x140c1a080cf01b2) (w 0x13ac13084e50226 0x98424b850909a6 0x1941a080cf01b2 0x161423c80ad00c6)) (q (w 0x39206cc0cf016a 0x36606780d907b2 0xb3c16582770561 0xac6217817c84ef) (w 0x1392167c1b103c5 0xaa42e343d984c2 0x14e2154c27b0a62 0xdaa21ac2f50606))) (q (q (w 0xa14186444184f6 0x3641924285851a 0x33c06e839881b3 0xa362c380d90682) (w 0xe42192c33b0655 0xe4614e832b056e 0x17ca223c1730745 0xf241ed446d8622)) (q (w 0xc2c13c829888df 0xa141c34279861e 0x36c17582788533 0x36406e828d0b0e) (w 0xde2146c341019e 0xbb41ac4285850a 0xe1e0cc83d886f3 0x8041b0846d07bd)))) (q (q (q (w 0x37407a84c706e2 0x10a423884950682 0xfc25d83870302 0xf6408980cf051a) (w 0xd8606c802507d2 0xd5c18782c502dd 0x125c0e181c700ce 0x984284836109d6)) (q (w 0x33c146834101ba 0xbd414c442981b2 0x9ec2e3860106d6 0xd0406780dd0852) (w 0xdb214cc0d9051a 0xbd613d85c706f2 0x14241b0843b09d5 0xd0406e829905ea))) (q (q (w 0xa6606780d9051a 0x36401f83870975 0x8b217ac28d019e 0xee40d884f504be) (w 0x9840ee83670692 0x19c170827b01b6 0xa342e382ed0a1a 0x12341a080cf01ba)) (q (w 0x42c17a8181084e 0x941f483d90532 0x9940f841dd81b2 0x171c03381dd09d6) (w 0x364146834101ba 0x5bc28541dd819e 0x142408583630696 0x71c28683570386)))))))) (q (q (q (q (q (q (q (w 0x19c18782c504ea 0x9840ee8125092e 0xd0406780dd0532 0x6020b7c0d9051a) (w 0x5bc23a842f070e 0x941f483d90976 0xa3414c810b007e 0x1422067c0cf01b2)) (q (w 0x1841e040d98226 0x6b411a821c82df 0xe541f141dd849a 0xe34156839284c3) (w 0xc401d84b2851b 0x136401684b68533 0xb5c1d542998532 0xb1601d8522855b))) (q (q (w 0x8ba06cc0d909d5 0xbd6146838d088e 0x5341a0c3f70845 0x8c605b8230829b) (w 0xa542ad8455057d 0x154a1b0c3e905ae 0x3921b3c3bf05f2 0x104090436b8166)) (q (w 0x7d4031860e8243 0xe1e1a9836886f3 0xe4e099812d0315 0xcb42da80410545) (w 0xee604385588757 0xf66272824f08f1 0xf62090c5c70241 0x4b4090827d023a)))) (q (q (q (w 0x19403181f50772 0x99406f4121810e 0x9342758121010e 0xfec235834e8243) (w 0xf66056838a8773 0x9f2090c12109e9 0x2cc1c543e985da 0xcb42da82a28717)) (q (w 0xbac1d583268547 0x4821d5c159016e 0x13aa090c2650716 0x1402213c4e504a6) (w 0xd2c27644298792 0x137412a84ea8877 0x67c30f8108888f 0x111a22ac187033a))) (q (q (w 0x2bc11644758716 0xa860ac82a088f7 0x11da23fc3c70921 0xa8a23bc29505ae) (w 0x19c11644898b52 0x1382196c0b9065a 0xa9c13f4491872a 0xe940b48129039e)) (q (w 0x5a61d383e307c2 0x9fe081815f0725 0xc8a1c9c371074d 0x5241c143a5852a) (w 0xefc17c83d687c3 0x7be02f81ee85f3 0x934275449783e6 0xde60408378849b))))) (q (q (q (q (w 0x7c225bc0650615 0x484043830b00ce 0x93412884dd0622 0x4dc098818e8a03) (w 0xcbc194857c8263 0x144e1438010826f 0x17a2293c3450bb5 0xd1c2f14529868a)) (q (w 0x14f61a285488a77 0x14f2244c0b50911 0xd0c18f453d84a2 0x15161a5835e863f) (w 0x422140c29f0501 0x152e10585498412 0x4840f8806704f9 0x1596056860e8ab3))) (q (q (w 0xdea2b7c1210bdd 0xd621bdc3690bea 0xdec2a58155038e 0x9340f981f50416) (w 0x15de12680850316 0xd540aa854b092d 0x1841e2457f8316 0x15dc2bf81c703ea)) (q (w 0xe541c141f5849a 0xdc41ef84930b02 0x94426f84e309c2 0x55409081f70a02) (w 0x7d40c5813f0aee 0x93424b824d0a96 0x105421f820683eb 0x2042f7860e840f)))) (q (q (q (w 0x2042b780e487bf 0x1562040c24d0082 0x9340fa811d010e 0x139412884dd0102) (w 0x93c2724081849e 0x12ec16b84fa83eb 0x42410481b8849f 0x2040fa819f033a)) (q (w 0x2061268085049a 0x6e61c6828d0745 0x112a0fac3710a1d 0x8fc084424d82b2) (w 0x5742bd42518482 0x814295428d820e 0x10560e283668747 0x113a0dbc1b70211))) (q (q (w 0xdc41ed43af875e 0x99e1338474887f 0xfbe2d683ef0ab5 0x138e0d281a7036d) (w 0x112a280c08503e1 0x70c280450f8482 0x6e40b8838c8387 0x15660cc84b282e3)) (q (w 0x7c40f9811b036d 0x15be24f8604836f 0xf96190847f07c9 0x12bc2028461093a) (w 0x15ba2bbc0cf08ff 0xb44160457b819e 0x16060cf862a8aff 0x6c40f2458382b2)))))) (q (q (q (q (q (w 0x13f408984e683cb 0x134604f84d08b0f 0x111604081490889 0x163627d82950a05) (w 0xb3a268c0ab09a1 0x2ac26542cf8102 0x3b425d44cb814a 0x5fc206853c81db)) (q (w 0x153a206c02d0102 0xac41f5454f804a 0xc1e17483068563 0x110a2cbc0810959) (w 0x17c0b744438102 0x166601d84fa82df 0x13721eac2fd07a9 0xe541f045a184ae))) (q (q (w 0x8ac0f5818a87c3 0x16a616b84808b47 0x16c6055802d01a5 0x150a206c1490819) (w 0x18620a85bd00c2 0x8b220ac469069d 0xdea2a1c0af037a 0xf72098c3690262)) (q (w 0x2b42ae41ef83de 0xf7623e8382815b 0xfb22aec25f0895 0xf742cb45b7814e) (w 0xdfc19145bd872a 0x11741f2432387ce 0x9430b437f8ad2 0x1736012818e87cb)))) (q (q (q (w 0x14ea2edc07707d9 0x76413445218a42 0x7fc08681e28bbf 0x60c06681e88bc7) (w 0x17be2db83f48bd3 0x17a411b8111021a 0x10bc111821d03ba 0x2041f58403087a)) (q (w 0x44408685888be7 0xd32088c141028e 0xed22fac3f50832 0x11a4080834d0796) (w 0xdc01983f68797 0x7be08e81ee8bf7 0x7ca2fec03b0a79 0x17fe06a810b00de))) (q (q (w 0xb220dac4330369 0xec06a42c984ea 0x159e08985668867 0xfac03782df03e5) (w 0x6ac22142df8a46 0x185e08d84968c1f 0x110a316c4010c59 0xc0404a462f8362)) (q (w 0xe5427f430185f6 0x47e08f837a89ff 0x12ec127803104b9 0xec26b425d89f6) (w 0x27c29d44d789e2 0x3ec07a84d309ba 0x3ac269453b81ce 0x17fe2ff818081d7))))) (q (q (q (q (w 0x9a2318c1eb06f5 0x18d607e8633834a 0x17da030c35300c1 0x7b42fc45f78482) (w 0xd4c1bd85d90aa2 0x71c28041ed85d2 0x17e610586168aa3 0x18d230bc0850b8d)) (q (w 0xbf41e146358492 0x18de299830c8787 0xeee2e3827b0776 0x4c09c828f0619) (w 0x17dc2a585008273 0xd94252428f838a 0x18da252c0850b16 0x14cc218454b84f6))) (q (q (w 0xa7c1cf443184f6 0x90c07e8268873f 0x162e04281b68a67 0x13e2282c4050a09) (w 0x34401d84d70156 0xc6a26bc5a101aa 0x17de185830f0506 0x31231bc3710a09)) (q (w 0x18c41b3463981fa 0x185e17486168c63 0x5c231dc3110c0d 0x18a413481a902d6) (w 0x6a61e4826082d7 0x1e2130c3950951 0x145c0db4079841a 0x112a0dbc63509c6)))) (q (q (q (w 0x6dc13444e382ae 0x3ec13441b78486 0x904319463d8486 0x18fe1e485248c67) (w 0xf0a318c3530c61 0xf0e18785f706ca 0x144029828b0025 0x181c1e183788027)) (q (w 0x83404381c705da 0x14e122854280a3 0x87a056c0f10159 0x20411040f18102) (w 0x876040821c843f 0x145a110c0810a99 0x95c2d8424580be 0xde612985668517))) (q (q (w 0xb12111c0810445 0x20425042c5868e 0x1286040853a8787 0x14821d8c0810761) (w 0x20412e4347868e 0x145e12b85e884bb 0x792290c3530779 0x94c2f141e58102)) (q (w 0xd0e1a183a48a77 0xb12145c3450515 0xe5428542c584ae 0x144401685fe868b) (w 0x3fc1d2c1770976 0xf122a1c0e7041a 0x10041d2454d838e 0x137425684af0ac6))))))) (q (q (q (q (q (q (w 0xec428143a58b42 0x14342be856e8acf 0x178e07485c48b63 0xb40c0810b092d) (w 0x125e0bb84bb0a22 0xddc1ba82d90a55 0x14ae0b981b885b3 0x14222f4c11d06f5)) (q (w 0x6ca2ffc50d0c7e 0x16fc0fa40018002 0x3ac26e41b38a0a 0xb416f40eb8976) (w 0x18fe07b851083eb 0x6a628681a90a15 0x134a090c1210b41 0x122c1db464181d2))) (q (q (w 0x14540d582e1055a 0x13ec0f8827d0792 0x21c31f84bb0a1a 0x145429a42ad81ee) (w 0xbe21dbc50d0792 0x122e0e28355051a 0x134a29ac1990979 0x5a22b3c50d0ace)) (q (w 0x80c18a83130bca 0x7d426e4205840a 0x3f407985110976 0x10c42a541f581ce) (w 0x6a411d83fa8863 0x120c24e84530aae 0x101418a8313066e 0xf242df816304c2)))) (q (q (q (w 0x14342638109072a 0x6a20b1c50b09a6 0x134c27a8239093e 0x15f414885368353) (w 0xe5420d8445065e 0x13742858239013e 0x3c219bc4d309ea 0xf2a078c239013e)) (q (w 0x50410d837707ee 0x5fc06983db028e 0x12340fb80710442 0x148c21784110926) (w 0xfac20285c905be 0x185c28140718792 0x3b403842df881a 0x13d4263850d0a22))) (q (q (w 0x974285407189ca 0x1441ef43cb89ea 0xfee174854c80a3 0x15ca206c15f0315) (w 0xc340f982750216 0x131a03fc07f041a 0x121c07f8205840a 0x172425683a50ad2)) (q (w 0xedc28a83c90bfe 0x99407385a10a1a 0x127e13281c2891b 0x4860fb8121076d) (w 0x121c03fc07f0409 0x12b4188856908e2 0xedc2ff85c90956 0xf2409083df0b42))))) (q (q (q (q (w 0x816284850d0a2a 0xe921efc49f09ca 0x18cc2c5448781d6 0x3b41d24487890e) (w 0x121c03c81b7098e 0x7ac116407989ba 0xd640b18369015e 0xf6c084836f09c6)) (q (w 0x824106820b04b2 0x12ac24a807903ee 0x14341e4838b0b42 0x1e627283df093e) (w 0x58e03c828f0915 0x18414684a505f1 0x18603c81c502c6 0x159c0d4839f0559))) (q (q (w 0x48410281f5091a 0x100c257846106ae 0x2042e4856907d6 0x1e603084e509ea) (w 0x42c05a854f0301 0x3cc31f81f30ace 0x139427a8081010e 0x178c2a380f0810f)) (q (w 0x150c07e84c709a6 0x99404384dd074a 0x10042cb856301ce 0xfac20184af08c2) (w 0x13d404085c90ad2 0xce42b3408789ca 0x1402090c4f50aca 0xcd430c83db03ee)))) (q (q (q (w 0x15bc1f181ab035e 0xf24269823901e2 0x17242b483eb0806 0x20428684ab092a) (w 0xaa427d416389ea 0x42c0c080250076 0x9a40c9808503e6 0x125c31a8109048e)) (q (w 0x13d404085970ac6 0xb403841a98bf2 0x13d404084e50976 0x1542bf84fa80e3) (w 0xc3409c827504f6 0x7c0098025010a 0x14b4084831100e2 0x7dc1048263041a))) (q (q (w 0x48426e81630352 0x1e41ad85f9010e 0x115c23084030ad2 0x165c25783eb0b92) (w 0x13d4040850d0792 0x126a009c06109ca 0x9d41ae407184ca 0x7dc31d863680f3)) (q (w 0x13d404085090aa2 0x17f2043c01300c2 0x6ac27d80f10816 0x48604281f10a96) (w 0x134c1a983fb0a06 0x99407384f5066e 0x4c043807109ba 0xf2a0b1c06109ca)))))) (q (q (q (q (q (w 0x12ec27a850b05be 0x140c200828a8353 0x46c0c081ed085a 0x6a404281f30216) (w 0x3f425d8511005a 0x99403884dd02c6 0x139427a808101ce 0x1c6043801300c2)) (q (w 0x131c28180e90241 0x134c1a982dd07f6 0x14426e84f5066e 0x1394043801300e2) (w 0x3b40d440e980c2 0x144412e41218a22 0xeec0dd81090c6a 0x2140f981f10236))) (q (q (w 0x58e27a84e50a16 0x6ec084863502d5 0x2140f981f10236 0x1c4074816306a6) (w 0x3a603080870026 0x5840ba82b30741 0x7c042813900aa 0x96426383370242)) (q (w 0x83410585490c62 0x14426e80e904c6 0x1394009808700e2 0x54c084401380c2) (w 0x98c10582590b46 0x14600981c30412 0xedc1e4831100fd 0x120c28a850d0bfe)))) (q (q (q (w 0x12ac2388405093a 0x14427a85090102 0x7bc00940618aa2 0xdc4237406180c2) (w 0xf0417e85f680e3 0xbb430381c7010a 0x8340fb83b700ff 0x14427a808100c2)) (q (w 0x55403f835880a3 0x14408e85e90316 0x98c106820b0212 0x4e00980610412) (w 0x17c2028c2d10591 0x24a030c29f0676 0x30203fc06901f2 0x1644049408581f2))) (q (q (w 0xbfc19e4087812e 0x133c07884f081d3 0x20c28c40f989b2 0x33c05583208237) (w 0x131c07684dc823b 0xd0c10c85ac81db 0x11f4230849d070a 0x2042cb84af080a)) (q (w 0x11fa090c0cf072a 0x4e606780810c1e 0x586136826f0679 0x33c089842b0305) (w 0xd4c15b80e882c7 0x2ac09c40e988ca 0x48614a812082d7 0x4e611c80a50271))))) (q (q (q (q (w 0x136408e82e10b9d 0x13fc25483c70236 0x33c04085c908ba 0x46c090850a8237) (w 0x175a08dc503065e 0x46c074816105da 0x48628f85268237 0xd0a0b5c16b09b9)) (q (w 0x37c2e4809d08ba 0x3cc067831b00fa 0x5d628584fb0102 0xcbc0ba812109b9) (w 0x142c14a82fb0102 0x9c428180cf09f6 0x37a090c11b02c2 0x33c03e827d0bda))) (q (q (w 0x35c01780ee80fb 0xfd420985db0b86 0x7541a48373082e 0x8d411b829705c2) (w 0x5ac0558527023a 0x1004238807d09ba 0x172425784ab08ba 0x140c27d850909d6)) (q (w 0x33c00980890102 0x3a405d831b01f6 0xcbc13881610242 0x137203ec11b05f6) (w 0x1832044c5030bfa 0x14a426c40df80d2 0x1cc16240e9899e 0x46e0e4846281df)))) (q (q (q (w 0x13d412180af0c15 0x18f203ec27100fa 0x33c2e0411d8422 0x34606780d08243) (w 0x34a06ac0cf01a9 0x33c06b40d3819e 0x586067832081af 0xb020b5c0cf057d)) (q (w 0x33c1614175819e 0x6a606785228307 0x17120d7c0cf0b7d 0x33c22641b7819e) (w 0x70e06784048377 0xfaa0e2c0cf0a59 0x33c25541c7819e 0x7b606785c883d7))) (q (q (w 0x12b20f7c0cf095d 0x33c11141f1819e 0x7d606784b083e7 0x10e2102c0cf0761) (w 0x33c1d94209819e 0x83606785248417 0x110a10cc0cf0951 0x33c2d44223819e)) (q (w 0x97606785bc846b 0x1202131c0cf0645 0x33c1bf4265819e 0x9be06785f284db) (w 0xde2138c0cf0561 0x33c1e1427d819e 0xa36067862e8517 0x18da0d9c0cf0365))))))))) (q (q (q (q (q (q (q (q (w 0x33c130428f819e 0xab606785b084c3 0x135a158c0cf0a09 0x33c00942b3819e) (w 0xade06785c28027 0x7ba067c0cf0865 0x11840f742bf8c5a 0xb0e19785ac8583)) (q (w 0x171a164c09f01a5 0xa2402a42d185d6 0x10440e34055812a 0x7b206bc0d705bb) (w 0x56409542df8ad2 0xb0e11982c28257 0x4e217ec02d01a5 0xccc13641398666))) (q (q (w 0xbfe2dc81f084db 0x143a18dc243045d 0x70c2e5432182a6 0x48c0c54323872a) (w 0xbfe14a82fe866b 0x114a0aec15d0455 0x103a169c2d505a6 0xf2410c43378106)) (q (w 0xb3414182aa8433 0x8f41fa42838596 0xca4281423b8476 0xb362ea81c6847b) (w 0x1372194c1b103e5 0x119c151425584aa 0x18ac1ab433b8172 0x60e01d8182867b)))) (q (q (q (w 0x14221aec49903d5 0xb7c2d643738aea 0xde616e853c85bf 0x35a1bfc2d702e9) (w 0x38a06bc0cb04aa 0x176020855f00ba 0x1372071c08109e9 0x1374020836b0106)) (q (w 0x13921b5c4fb01c6 0x4c275836b04a6 0xe7e009844686d7 0x184a1b5c36b0196) (w 0xb426e43a181ee 0x69c1088268874b 0x95c06743b181fe 0x95e1298540819f))) (q (q (w 0xdaa164c0810591 0xd841b543b388ee 0xace06582b286c3 0x58a15bc081056d) (w 0x8dc17b416384a6 0x140c09c84d284a7 0xdcc1ae42f789ea 0x131a1aec5090a1a)) (q (w 0x1cc27443b78c82 0x1cc0dd43bb898a 0xf0e26e84c70402 0x13c21e5c2010389) (w 0xf6e26c84f90156 0xcd21e1c3c309d5 0x7241e2415582aa 0x1cc0fa43c585da))))) (q (q (q (q (w 0xbfa1efc4eb098e 0x140c27d850b068a 0xfee21f84de87d7 0x1fa202c24f02d5) (w 0x147406f407f80f6 0x102e2cc84dc81bf 0xc4c18a82030745 0xac618882b08407)) (q (w 0x5aa160c2c10685 0x132c2664313852a 0x28626884f30142 0xc5617183170615) (w 0x13ba171c2e30ba1 0x108c0a843a38876 0x103e0e482ae82a3 0xa2a209c23f0c49))) (q (q (w 0x113a088c2230222 0xfea1b9c50b06e6 0x5bc28c43fb8792 0xbbc17381d482df) (w 0x4ec1bd42e7884a 0x17c42be42ef86d2 0x14ac1c64369865e 0x95c2fd8414871b)) (q (w 0xd3a110c1490442 0x40420c85fb02c6 0x8840ca819707ea 0x171a080c14907c2) (w 0x9e2110c2ed0106 0x9e617480b50106 0x11a41e6834d0415 0xa5c14a83f70526)))) (q (q (q (w 0xa5e00984268527 0x182422a833d04a1 0x56406d82a10c42 0x169412d844a84a3) (w 0xe7c23a815904a2 0x13d4009836b057a 0x94614b8081063a 0x59c01580270299)) (q (w 0x12ec1f783610766 0x5dc040850b068a 0x3cc2be8251052e 0xaf407b824f063a) (w 0x4c071847506d6 0x99c0714027873e 0xf941c2402b8026 0xa5c22b847d0626))) (q (q (w 0xac15e80f7049e 0xe7c1b58395052a 0xae00980e308ea 0xfb403a800b0119) (w 0xf9c05180bd0476 0x102422f84a30686 0x13ac013819b0056 0x142c1ca84bb09a6)) (q (w 0x3dc073825106d6 0x38c23a80f30afa 0x2e18e839f0026 0x2c013c59d09d5) (w 0xe7c00980e308ea 0x38c2cd84748017 0x2e005839f0026 0xae28582c109f5)))))) (q (q (q (q (q (w 0x35406880290b6d 0xe3412640758102 0x3dc070408d82b2 0xddc1dc403f807e) (w 0x8ba051c3a70726 0xa4409f832b0586 0x2f61ca844f0706 0xc8a070c2390af5)) (q (w 0x5141c140e38792 0x8e4111414d872e 0x5260a4826e8337 0x11f40d881ad0201) (w 0x71c0f88149085e 0x6b60bb84368203 0x1432117c2f90a19 0xb74069423b877e))) (q (q (w 0xa8c033823084a3 0x96e304850c8463 0x942133c3e90a19 0xf4c290403b8076) (w 0x15b428642518bb2 0xa86174850c852b 0x14320dfc1bf0a19 0xef428641c18382)) (q (w 0xb0e1e0850c8583 0x143216ec3530a19 0xeb41ac41c98392 0xbb6176850c85d3) (w 0xd5a17cc5af0a19 0x754286431d875a 0xcae2ec850c83ab 0x143219ec60b0a19)))) (q (q (q (w 0x15dc286434386ce 0xcfe19f850c869f 0x6ca183c3070a19 0xeb415641b3875a) (w 0x1f603e850c855b 0x14321a9c5370a19 0x46c28641398272 0xd5e1d684288237)) (q (w 0xf521acc3870a19 0x9b42864361875a 0xd761d6835c84db 0x143217bc2f70a19) (w 0x104c2864367878a 0x9e613c850c870f 0x1432110c2210a19 0x103c286416f82de))) (q (q (w 0xb8e171850c872f 0x143218ac3150a19 0x94428642e785ce 0xeb602082a884a3) (w 0x101422b800b03e1 0xece27d85030b1a 0x4fc23e83af04b5 0xbfc0f884f508f2)) (q (w 0x16341048261063e 0x2c27d850b068a 0x81417b42098a06 0x117422d84f50176) (w 0x140c00581ed0ad2 0x2c28140bb89a6 0x160c18e83968017 0x2cc30f83210212))))) (q (q (q (q (w 0xab218fc08d02b2 0x97c19e42ad8016 0x142c2c68372867b 0x8c21b9c1f108fa) (w 0xdca118c31f0756 0xc7c19b82310016 0x8242694337867a 0xcdc21882310afa)) (q (w 0xc7c079833d05d2 0xa8a104c0b30716 0x98c10f42318542 0x29605283330472) (w 0xf7210fc1b10375 0x1512131c1f10696 0x8241cf431f86e2 0xcf60d582c2866f))) (q (q (w 0xcf21b9c02d04f9 0x16c062433d878e 0x2c1f54397845a 0xe7e1ca82628017) (w 0x5821b9c19906e5 0x10c2050c57d0142 0x40425f416185d2 0xc5c29c43ab896a)) (q (w 0x8c41d94305860a 0x42c01280db059e 0x3dc0c5856b031a 0x4c27581eb07fa) (w 0x2ea18bc0810a16 0x6240f38449016a 0x13d407980810216 0x97205ac01309d6)))) (q (q (q (w 0xdfc13a836d0692 0x13ec05a818f004a 0x7bc22c80f70976 0x13d404081eb07fa) (w 0x1bc1d640b5827e 0x1040c7810b03ce 0x13ac0f583fd016a 0x2d627a80810026)) (q (w 0x6260208123031d 0x9406e83990765 0x2d40c48123031e 0x142c00980f7062e) (w 0x163205ac10309ea 0xb3c202829105f2 0x42c27d802501b6 0x57c0c5856b031a))) (q (q (w 0x7ac22c83fd016a 0x13d404080f703de 0x2d6285801309d6 0xf420283390b19) (w 0x142c0f78459004a 0xf627d84f50102 0x164c08585d303cd 0x13d404081eb07fa)) (q (w 0xf206dc01309d6 0xf610480db0082 0x13d405283270a05 0x100c24e80410412) (w 0x7bc0e381c308c2 0xdac01e80f309a6 0x8d2020c50b057a 0x13d405a80810326))))))) (q (q (q (q (q (q (w 0xf407b84bb0a16 0xf6104804109f6 0x9e01e8013004d 0x122405682a506d1) (w 0x142c11982df00ba 0x1741274041804e 0x9a40c981a304ca 0x9c0fb850b0082)) (q (w 0x4c2758201098e 0x11d427a403d807a 0x4c013803d0102 0x10fc1bd8508804f) (w 0x6a201ec2e90792 0x6440d1802501da 0x4c428440418316 0x1760c981870726))) (q (q (w 0x4fc1c183490475 0x42c1a2803d0082 0x12541fe847303ce 0x131c03981eb03da) (w 0x95410781d703a2 0x142c01384dd09d6 0xb0201ec1f70026 0x1424033843f078e)) (q (w 0xe0c1a482ef0686 0x6740fb818b027e 0xe0c1a4822e816b 0xbb418740db827e) (w 0x36c19a822f06ca 0x78c0f381ab00de 0x6740fb80b50216 0x7ac1fe8495068a)))) (q (q (q (w 0xf408481ed08e6 0x4c275802704aa 0xb3c27a40b58a16 0x14241bd83210216) (w 0x2d417483c9087e 0x4240f5849507fa 0x13ac0138255007a 0x177201ec1f70026)) (q (w 0x6a406b83b7013a 0x6ac2e680b584aa 0x131c03982550786 0x9c00984eb09ba) (w 0xf409682110266 0x8ba01ec03d04fe 0xd2402e823b0bbe 0x42c020813f04ba))) (q (q (w 0x80403981ab03ce 0xff426e84c70786 0x9540e1848303d6 0x97202ec01309d6) (w 0x9a410b81930146 0xf1c0ec82530646 0x1554241823b045e 0xac2051c1c3093a)) (q (w 0x77c2c4830d06ee 0x9406b806f00ee 0x36e0c5818d06ca 0xe9c2ad82d90975) (w 0xf3c06d81930346 0x85c0a2821b0646 0x113c1c1801b027e 0x1374051834906aa))))) (q (q (q (q (w 0x15540f684730906 0x13ac12a81c3093a 0x4c01e84f5068a 0x110200dc50b004e) (w 0x21c03781e90216 0x14241b7824f00d6 0xe4c1d3855b0212 0x64c0cf81a3033a)) (q (w 0x70c24181eb07fa 0x28e00984eb04aa 0x42409f862b06a9 0x91c124821d045e) (w 0x134c05182690466 0x100c26e801b01e2 0x1742758255038e 0x4c01e84f5068a))) (q (q (w 0x8f200dc50b004e 0x19c031832f0156 0x13d411982df0446 0x704084405d8356) (w 0x174134819f033a 0x142c01e84dd0036 0x4c275802704aa 0xe0c1a4837a8037)) (q (w 0x14241c3813f030a 0x67c0ce83930212 0x2e405e405d8326 0xb7c117857d0692) (w 0x9a4119823f0486 0xd1400d81c900ba 0x11cc0e1849d0906 0x9c12a803d03da)))) (q (q (q (w 0x6e285801309d6 0x156c2848431049d 0x9a40c981a30726 0x6c17480e30466) (w 0xf41a281c30906 0x4c27582550a16 0xe7c1b3401b804e 0xd54284855d027e)) (q (w 0x9c00984eb04aa 0x2a01ec50b0036 0xa44122832d0a96 0x11cc1c183850692) (w 0x15741a2813f03da 0x4c275825504be 0xf4285801b004e 0x12ec0178404807b))) (q (q (w 0xd141c0402f89f6 0xbe417382910692 0xd2c0a6405d8a16 0x7f40fc811707ea) (w 0x1740d881e503d2 0x1d401483f1083e 0x3ec07e84c70976 0x274053850309a6)) (q (w 0x7d415b81a9036e 0x13d4073801309d6 0x7ac1fe81ef0802 0xa628581ed08e6) (w 0x17627a81b10335 0x17417380a50a05 0xb2401282a906aa 0x131c07d84d3013e)))))) (q (q (q (q (q (w 0x1274014806f00e6 0x70c20084610806 0x4c27581ef038e 0x5dc27a850b01ce) (w 0x137400984eb04aa 0x176013801b007a 0x131c07f84a10975 0x7bc014840100e6)) (q (w 0x13ec27a801309d6 0x9540bb803d00ba 0x9c26e801309d6 0x27c1ef401b8036) (w 0x4c07e80ff09a6 0x2c4062402781ce 0xc1a01ec09b0053 0xb74173405d80de))) (q (q (w 0x1804144856080eb 0xd405480d28147 0x14fc0958122814b 0xc2c17d85f68153) (w 0x36e0818154817b 0xb7417682e30655 0x48e03782a881bb 0x20427a8337052d)) (q (w 0x169a098c1ef0103 0x2040e14133853a 0x5360408180828b 0x5f20aac08102fd) (w 0x204068415f8102 0x35604080d481a3 0x79a069c08101a5 0x2040f1417d8102)))) (q (q (q (w 0x60604081e882ff 0x6ba0c2c0810351 0x2040dd41878102 0x63604081c48313) (w 0x7aa0c8c081038d 0x2040f641a98102 0x6de04081f0835f 0x82a0ddc08103e9)) (q (w 0x20410641c18102 0x716040857a8387 0x9920e3c081069d 0x2041a341d78102) (w 0x79e040827083c7 0xa3a0d9c0810365 0x20413041e98102 0x486040812083d7))) (q (q (w 0xafa0f6c0810431 0x20417f41ef8102 0x7d6040835c83e3 0xf0a0fcc0810795) (w 0x2041bc41fd8102 0x83604083de8417 0xbf2015c0810055 0x20414942178102)) (q (w 0x40604081008433 0x38a01dc0810075 0x2041cf40e38102 0x38604080e08447) (w 0x98a10fc081043d 0x20416642358102 0x8f604083aa8477 0x9a020c0810081))))) (q (q (q (q (w 0x20405240278102 0x64421e817c8103 0x63419e8188814b 0x9161db84dc831b) (w 0x12da11ec23d0965 0x11b42b940918122 0xb741a1425383d2 0x97607383d884ab)) (q (w 0x84e00982130c69 0x39c1c583390175 0xccc269425d84ba 0x22c10f4261838a) (w 0xf1c21f408b830e 0x514188849302de 0x5be06e850903d2 0x5ba126c2430499))) (q (q (w 0x13d42638201043e 0x1374039801b049a 0x131c00984eb048a 0x3640be424d84ba) (w 0x64412a843d04c7 0x13ac10084f50116 0x97426e807308f6 0x13ac263824d09ca)) (q (w 0x4240e882470026 0x40427a408b8426 0x22c285815d04ab 0x424123826903a2) (w 0x4c27580e70426 0x97426e824d09ca 0x74616e82628117 0x84e13486350c4d)))) (q (q (q (w 0x4040d5815d09e9 0x1374272801303fa 0x40e08182590a16 0x13d4285810109b9) (w 0x4c27581030a66 0x22c12684e504ba 0x10f40e8822e8207 0x64410081ab0362)) (q (w 0x1374039801303fa 0x8be06c823a83a3 0x97412681d109c9 0x41400984eb098e) (w 0x40c045853309ea 0x29606c80a483a3 0x8ee009821f06b2 0x2d406c84410815))) (q (q (w 0x7f421e81ab02fa 0x4b411d84f50322 0x40c0e881f70276 0x13ac26e80730116) (w 0x139412e84c70026 0x14c084408b849a 0x292029c1a5034e 0x142a052c4e50026)) (q (w 0x80427540b58202 0x13d2081c4c70026 0x87c05280dd016a 0x1cc02984f50206) (w 0x4c275808b09ba 0x934272825d098e 0x974076825d048a 0x34108807e80a7)))))))) (q (q (q (q (q (q (q (w 0x24402a408b80a6 0x42400f80c7010a 0x9a4107807b00d2 0x18a404580e700a6) (w 0xa0c03e401f8116 0x30403181db06c2 0x134027803d018e 0x1fc04b800f0096)) (q (w 0x76a007c06b00f6 0x83c007403d86c2 0x22c07380530212 0x22c314801f034a) (w 0xbac2948502801f 0xc44230830b05c2 0x139200fc1870262 0x6c28581c904aa))) (q (q (w 0x7c176816f0586 0x13ac172807b07ae 0x69413481f70026 0x14c07383b10212) (w 0xa840508502803f 0x7c00784d28097 0x1bc0be401f89ba 0x752026c11304a6)) (q (w 0xab2027c2e505da 0x142c02b851d0266 0x34119824b01c6 0x424029821101ce) (w 0xa3202ac00f003e 0x90426984f5013e 0x3c00984eb00aa 0x15626e801f0466)))) (q (q (q (w 0x6c12580dd01b5 0x142202bc0130346 0x13c03fc5150c22 0x6a42858471052a) (w 0x5b40b981010222 0x27c119801309d6 0x139426e84d309ea 0x3c00f805500ae)) (q (w 0x7c007824b00a6 0x15f41488352809f 0xd1420d8445065e 0xc1a02bc4d30a16) (w 0x71a042c07b0172 0x15e403d809300b6 0x3404285030afa 0x42407380530422))) (q (q (w 0x8cc007804f0482 0x3602a84dd003e 0x9b416182a10a05 0x13d404f81af051a) (w 0x4c27584dd09a6 0xb84025401f8466 0x6e4128807e8097 0x1184238813f0096)) (q (w 0x4c40d481110516 0x12e27a810700ae 0x9a40ec81d3003d 0x39c02584e50346) (w 0x34107801309d6 0x13d411c809f00a6 0xa3400784d309ba 0x137427a809f0472))))) (q (q (q (q (w 0x3c00984eb09a6 0x14ec2fa83b4801f 0x94154840a803f 0x8ac03d813f02aa) (w 0xed41a4811e8097 0x1394082804b0356 0x6a42478191085e 0x7d409f81708097)) (q (w 0x142428a80d904ae 0x644217804b063a 0x12e27281930792 0x4fc06e80d903cd) (w 0x12c0df838702ba 0x9a40c981a309ca 0x41c107800f047e 0x4c27580e7001a))) (q (q (w 0xc14300400d80a6 0x1ec043400f8552 0x39c035820f020a 0x12e00680eb00a6) (w 0xa607580e70051 0x63c20686030089 0x21c049819f025e 0x1ec029404f81ce)) (q (w 0x964121804e80ab 0x14c014824900aa 0xa2a014c00d01d6 0x137427a85030156) (w 0x9a40c58233027e 0x24c0cf812f023a 0x3ac02980e7010e 0xc2a027c055001a)))) (q (q (q (w 0x42403280210a3a 0x84412c80c50192 0x14c0738055009e 0xa4025800d01d6) (w 0x24c09a82688053 0x144c18440578422 0x15c084802101be 0x314064805500ca)) (q (w 0x34075805301ce 0x66402440218096 0xa641278145080e 0xaec1c782cb047a) (w 0x7600e8023056a 0x18c161828d09e9 0x74061809d00ca 0x84404b851d07fe))) (q (q (w 0x13ac314815b0086 0x8cc01484e50026 0x92400480550486 0x12c00680eb0042) (w 0x24a004c0e700a6 0x8402a800904b2 0xc32004c05301ce 0x15404a801d850e)) (q (w 0x14c073809b0632 0x86004800d01d6 0x1f200ec3190039 0x9da011c32f0c0a) (w 0x51424e80230086 0x25c02782330556 0x74008821100ae 0x24006805301ce)))))) (q (q (q (q (q (w 0xb0a008c0550042 0xb1c18180630366 0xa2418881f70146 0xc0418c85530556) (w 0x25428e82b90182 0x24c12c80eb0012 0x14c00680550022 0x61c03e401d81ce)) (q (w 0xc440fb8021003a 0x440498009012a 0x1a402980e700aa 0x2600680eb00a6) (w 0xe2c19c80ad0175 0x39c0298009001b 0x4603d82668013 0x761868435061d))) (q (q (w 0x860dd85e70241 0x57a011c0390c39 0x1392014c129024e 0x54c27240438642) (w 0x12e09584e48093 0x13e009819d01b5 0x35a029c51b0a05 0x107c1f88035014e)) (q (w 0x7940c081ff022e 0xd60c8843d0362 0xb4a02ac3f908d5 0xec272405787f2) (w 0x1a62ed83f480c7 0x1392035c341029d 0x1dc06a407d8292 0x61401181ba80ff)))) (q (q (q (w 0x8c03b83f88047 0xae01585028047 0x21616d857104e5 0x6ea01cc03900fd) (w 0x6c272407f80a6 0x3740658089010f 0x13d427d81310802 0xf6c00280348113)) (q (w 0x6140dd82b30302 0xff409884010196 0x6a045c1b10352 0x17f4272814f06fa) (w 0xa340b381310802 0x82c00b83f30842 0x13ec055832900ee 0x2241ad808b0a06))) (q (q (w 0x4c275408989ea 0x142a044c0890117 0x1474228801b00fa 0x134c18585b30136) (w 0x6c424280f105c2 0xd203ec4f500de 0x100c01c807d019e 0x6440fe8401091e)) (q (w 0x13d40d881310352 0x2241ad80cb0026 0x147405885b4806b 0x3e424282e10616) (w 0x6a424784f10362 0x15203ec1910806 0x9bc1da834d028e 0x123c0d883570292))))) (q (q (q (q (w 0x1f426140558352 0x224065806f00e6 0x15408b407d806a 0x7fc00283f1083e) (w 0x6ec0c48181002a 0x6a41fe807d030a 0xd6c01a84f10362 0x37400d8062800b)) (q (w 0x140448307013a 0xa8a01ac4fb00de 0x6ec04e82a100ea 0x13ac01a80050112) (w 0x14c06940058026 0xaa401281310802 0x1bc168800500de 0x15603f8035800a))) (q (q (w 0x9ec012859f02c1 0xd402a8005030a 0x1ec2c7818c806b 0x1bc30083110116) (w 0x1401a82a10b8e 0x941058502806b 0xd403f806f0552 0x1600484f5000a)) (q (w 0xd60cb81950b11 0x139428581010115 0x14284401b8036 0x614003857280ab) (w 0x6a42388077022a 0x7dc08782ce800f 0x8dc13485b707ea 0x68c07e80390466)))) (q (q (q (w 0xbc27d81dd043a 0x6e4148829f027e 0x27c269809d064a 0xc7400984eb0362) (w 0x4c422c8401009e 0x64420181a907fa 0x1ec1c48040805f 0xb9c18382f900de)) (q (w 0xd441af810b0196 0x1454003861d08d6 0x14c0d48471005e 0xdf4002801309d6) (w 0x1e02a809d0036 0xca400b816700d5 0xc3a00bc003051a 0xb9c150834900f2))) (q (q (w 0x11c403780d3002e 0x4c40d481bb0802 0x1400984eb0a12 0x1c00d817706fa) (w 0x34c00b84ea805f 0x5dc0dd81310802 0x1c00d801306fa 0x18541a885e0802f)) (q (w 0x78c01184bb08d6 0x940d484710102 0x13ac098840101a6 0x7840f940238026) (w 0x188c13a813f0ae6 0x145401184fb003a 0x9427585090a06 0x1004238806f01a6))))))) (q (q (q (q (q (q (w 0x5c09881a90376 0xdf40028013005e 0x602003c0070036 0x9a200bc2c50b0e) (w 0x3fc13e8193071a 0x3341dd813f03ee 0x60428b82cf0972 0x2ac27b84a706e6)) (q (w 0x6a41fe84e50026 0x1418e8191085e 0xd412b401d8362 0x5c27e80238436) (w 0xb1401280370502 0x274053805d030a 0x64421781a907fa 0x5fc0fd85ee802f))) (q (q (w 0x9f410d8141032e 0xff4066807702c6 0x1425384f70352 0x8a017c0ab0026) (w 0xbc0c28181006e 0x2ac05384f7094e 0x10bc0d483fd0026 0x84a011c0050322)) (q (w 0xe440c9851d0132 0x334269813f04fa 0x27404f801d0a2e 0x9c0c8842f0036) (w 0xc7428483730976 0x131c03782cf03ee 0x3640d8822f00e6 0x6a41fe801309ca)))) (q (q (q (w 0x14ec1fa401d800a 0xcc0e781410bb6 0x74069828d0652 0x10040d882cf045e) (w 0x3640d483fd0262 0x4c002800709ca 0x4c00b8022803b 0xa6c0424017800a)) (q (w 0x13ec0378025062a 0xec0dd80d3041a 0xdcc25d801d002e 0x4c09884010a12) (w 0x1400384e50036 0x13d4004801309d6 0x5f40e681b4800b 0x5408980370302))) (q (q (w 0x5941fb8150800f 0x3340b1827d0032 0x1c06a401580ee 0x1e208843d01a2) (w 0x134a00bc00509b9 0xce400b401987b2 0x118410280188037 0x12740c884030262)) (q (w 0x5c27a8503028a 0xf6417b40198036 0x6600b80190672 0x6e18886010a11) (w 0x38424282e1026d 0x6a4247819b013a 0x3cc27a84d30362 0xcfa00bc019002e))))) (q (q (q (q (w 0xc4409c85030106 0x134c27a850903d2 0x1426e859d01e6 0x4e413c8502803b) (w 0x3cc26984f5003a 0x5c00c800509ba 0x5e0bb8124800b 0x11a00cc15909c9)) (q (w 0x63c272401d82ee 0x9e0cf84e48047 0x1392017c11909c9 0x5dc28840358342) (w 0x1060bb84668073 0x46a023c62b09c9 0xabc272404f82ee 0x1560bb833a80a7))) (q (q (w 0x139202ec08d09c9 0x2a427240638412 0x1e62c084e480d7 0xc4a002c0050115) (w 0x12018c2d70062 0xd1411a407d842a 0x1203fc50b0a12 0x8fc0024081837a)) (q (w 0x2360ab80048113 0x1200cc0190009 0x2dc00240918392 0x25611480048127) (w 0x1204cc0b30009 0x2bc002409b8486 0x2861168004813f 0x12024c0490009)))) (q (q (q (w 0x89c00240a3844a 0x1060208004814b 0x12053c5ab0009 0xbd400240a984b6) (w 0x2b62dd80048157 0x12057c38b0009 0x1f40da40b18896 0x13e02780048167)) (q (w 0x12029c0530009 0x177400240b58636 0x12e0258004816f 0x1202ac0550009) (w 0xd9c00240438086 0x2ee1c380048173 0x12000c07d0001 0x187c002405d80ba))) (q (q (w 0x30e1cb80048183 0x12031c0630009 0x1ac00240c58b4e 0x5603e8014800b) (w 0x13b2003c07d000d 0x174043406b8446 0xd5405c405d863a 0x2a402e801900fb)) (q (w 0x14043405d80ba 0x64420880d3004a 0x2402e84dd013a 0xeea002c0630026) (w 0x4c420080d503de 0x136c24881f080bb 0x13ba054c4e109b2 0x2b4084406b80d6)))))) (q (q (q (q (w 0x34c00181ba815b 0x21a001c1310802 0x10c4002405380a6 0x134a063c01905d2) (w 0xec402e80bd0c72 0x9c0118025008a 0xa8c08480a9005e 0x19c02d808100be)) (q (w 0x12400c813f018e 0x24400280530146 0xbbc134402380a6 0x204084802f004e) (w 0x9e0518049000a 0x39c01382e90121 0x8e02980190046 0x1e406080430211))) (q (q (w 0x142c28023000a 0x6600c80868047 0x11c01a80450095 0x10c0448108804f) (w 0x640118005004e 0x4c04380190162 0x662bc802a800b 0xab2002c0630009)) (q (w 0xc74030809b0466 0x4241d881fc8047 0x8c05081ab011a 0x36401c81e68047) (w 0x1403f813f0046 0x102c0b14023827e 0x4fc002850909d6 0xc7405540238046)))) (q (q (q (w 0x98428340278046 0xcbc053402b81c6 0x8cc020802b038a 0x9c01180b50162) (w 0x540694023800a 0x560988401030a 0xdd417982a704d5 0xea41d381ed08d2)) (q (w 0xed40ca839d069a 0x120c1e48485003e 0x6a424783fd028a 0x22404080a0803f) (w 0x80c10340238046 0xbc40b4839b073a 0x121421f81c30052 0x79a013c3c906e2))) (q (q (w 0x158c0aa40298226 0x434034402b836e 0x5340c281430296 0xbe0db85630056) (w 0x3fc28e806d012d 0x132414d8085041e 0x1c201ac4fd097a 0xf4185404183ee)) (q (w 0x6e404a806500b2 0xd40208089020e 0x514249831d00e6 0x6ec03782170076) (w 0x4c420080d3004a 0xd60028023013a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,243222970602962950),(1,17594266632199),(2,46),(3,1072090532207275337998464704534),(4,33),(5,128657491869738),(6,10738720921),(7,127007485796494),(8,126457662873714),(9,183),(10,32040334496790677473714190),(11,126456052375599),(12,8634058124475004321823),(13,13892370521),(14,113259362508847),(15,34760528483061617249370159),(16,7969407821038171185178),(17,1035927980457803891),(19,4237653433884926967877882469685963974513123370),(20,463901001410535466),(21,26391433527310),(23,264935793055768662268142936078),(24,12322906976431190171665),(26,4766935764289017050006334690557983),(28,9664077871),(29,355810211233259546),(31,113810125045905),(32,206720602103911),(38,13209264929289131188271),(39,128653196148783),(40,932356183070220359),(42,128657558978607),(43,378346904221728774),(53,8634112154473641459754),(58,129208120205426),(62,15705358450),(69,54),(70,15772000427),(72,1466482),(73,14698143899),(76,1302683),(77,1548445),(79,1286299),(80,12617924762),(82,12684976283),(85,129207784259738),(86,98967456383130),(87,1310879),(88,1540266),(89,513438948245192710),(90,11409793178),(91,11946664090),(92,1851506),(93,12148097138),(97,990895282853224602),(98,1794250),(105,1288047087694594062),(108,126456051392551),(110,15772475506),(116,104579684166878301086433358),(119,2914833287466285522969),(145,127007485706263),(152,428),(162,413),(166,1360113478899384334),(176,128658364293235),(177,463901001343385614),(181,1504246261309063182),(186,1504246261309030414),(193,12322780866295170981919),(194,17594266599438),(195,7718240312),(200,432),(212,420),(214,1040455772629549103),(215,416),(219,424),(220,129207784276138),(221,17594266632214),(224,63779392733266),(235,7181303856),(245,7785504860),(246,7718404188),(252,63777580441625),(254,100066162573362),(268,284757040001714396291079405574),(272,127007485845618),(280,1053962723153625202),(295,13825605713),(320,1058466322848104590),(322,15638249622),(333,1058459725644046478),(336,14698569842),(371,15168397426),(372,15705333875),(398,15436898419),(399,1612351895698726950),(427,113257550340174),(454,129207784415402),(464,113810125013137),(465,8634112154473641828406),(466,86864572850191),(472,103365435662481),(509,13872987458213014601758),(510,3449143),(512,3514655),(517,113260301246479),(520,3547423),(526,14698610838),(535,3547439),(536,15503999183),(551,199018786078794),(555,3481935),(556,3514703),(560,3514715),(568,3449191),(569,3416427),(578,203417369329714),(583,3449203),(639,128656685768782),(654,14564294809),(663,3481959),(664,127007486197902),(666,1035907085977919535),(684,711647909250457630),(689,3481903),(700,119857236664347),(702,14631010397),(706,15503843483),(710,119860592730187),(714,711652307833905182),(739,127007687565462),(757,208914927673436),(781,10671571086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x6e409f8001004d 0x34c019803509da 0x8c04e831d0006 0x4c420081cb020e) (w 0x51424e84930906 0x6a424781b70ac6 0x131a000c4dd000a 0x4f4032830b011e)) (q (w 0x1041348285002e 0x23408480290326 0x51424980b1027e 0xc052838c8007) (w 0x40398509063a 0x8c04e81bb00de 0x2c2001c4eb000a 0x16541fd4017871a))) (q (q (w 0xa408485590762 0x137c09f80a5011a 0x135400b81450926 0xc7400280010006) (w 0xc7c28540018046 0x142408981b70a5e 0xd8a001c0050002 0x5e41d4829100a2)) (q (w 0x1ac1ca844f02f6 0x6a423881450906 0x13b41d181af08e6 0x34c273802509de) (w 0x104400184d50076 0x8c000809d0322 0x48c0dd4001800a 0x7ec0ef801e8007)))) (q (q (q (w 0x107400bc311030e 0xdf41ad818500de 0x140a00fc001000a 0x5d40c182d50432) (w 0x2da011c13108b2 0x13e424280e90356 0xc2c13a82e10046 0x123c0988461061a)) (q (w 0x1bc1be80170352 0x34c04e818500ee 0xd6c00f81910822 0x5e26e8001000a) (w 0x5e00b840b0009 0x15a00fc0550009 0x17ac0a5816b0662 0x142c005858d0a06))) (q (q (w 0x51424e8459003e 0x14098818500ee 0x133c07d80c28047 0xf8c19780bf0466) (w 0x13fc1ab84c303da 0x34c039809d0046 0x12740988401030a 0x1400b840b028a)) (q (w 0xf240e0401789ba 0x10c42e3834905c2 0x15e2011c18500de 0x10c42988389016a) (w 0x94001809d0502 0x58400080170046 0x13ac26e8001002e 0x186a000c0090026))))) (q (q (q (q (w 0xe0008005003a 0xc00bc0f7015d 0xe00080990002 0x171c12f80670141) (w 0x8e14f80c4803b 0xac27581630a69 0x7418e80ab027e 0x2bc07283a1004a)) (q (w 0xc00980050106 0xe40a6401d8002 0x940c8842f01b2 0x6b401f808301ca) (w 0x4002801d05d2 0x2001c0030026 0x374000c0030132 0x7604982308007))) (q (q (w 0x131a013c073098d 0x13ac27d800501de 0x7e2014c4dd0026 0xdc01980b307a2) (w 0x4c039818503fa 0xa41ad801b000a 0x13ac26e84c70002 0x9c003401b8026)) (q (w 0x400281910a12 0x11c402640078036 0x137c0d4820107fa 0x6c00280070982) (w 0x132003c01309d6 0xc28484c70402 0x140d483fd08e2 0xd5400080b88037)))) (q (q (q (w 0x5c01884ba804f 0x1c00e850309f6 0x1428581b708ae 0x400382210002) (w 0x24045801b004e 0x7c0008074800f 0x460008010802f 0x1a00bc007002e)) (q (w 0x64008c0030022 0x6626e80170afa 0x4fc04e80bb0159 0xec427d800b0076) (w 0x400280190136 0x5c00884dd000e 0xe40eb400b8012 0x14008850b049e))) (q (q (w 0x3d4006400b8016 0x2e0058007001b 0xb9c1aa807b0b8d 0x1c00082a10046) (w 0x161402740118016 0x2c0018001000a 0x9414d851c802f 0x140c2bc80150042)) (q (w 0xdf426e84eb0a12 0x15f40098017000a 0x1f4003800b0022 0x2da00ac001002e) (w 0x540008091013e 0xf440f540018012 0x13742758039005e 0x4c003800f004a)))))) (q (q (w 0x142c002857d0002 0xe00580110006 0x66406c83a50299 0x40c884bb085e) (w 0xe0098003000a 0x4fc069809d0169 0x4c4016802b0802 0x1426e84bb0072)) (w 0x3400480030002 0xe 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h48 h55 h56 h59 h61 h67 h69 h73 h95 h96 h107 h123 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u60 Z1404 60),Z3337,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨(R u73 Z550 73),(R u98 Z1826 98),Z3823,(R u73 Z550 73)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2161 98),Z4111,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1154 u55 55),(R (R Z2721 u55 55) u61 61),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨Z293,(R Z1471 u61 61),Z3521,Z293⟩,⟨Z622,(R (R Z1900 u69 69) u97 97),Z3875,Z622⟩,⟨(R (R Z966 u67 67) u81 81),(R Z2299 u61 61),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1214,(R (R (R Z2800 u114 114) u120 120) u126 126),Z1214,Z1214⟩⟩,⟨⟨Z346,(R u96 Z1528 96),Z3589,Z346⟩,⟨Z718,(R Z1983 u55 55),Z3919,Z718⟩,⟨Z1025,(R (R Z2379 u112 112) u126 126),Z1025,Z1025⟩,⟨(R u73 Z1271 73),(R (R Z2961 u123 123) u125 125),(R u73 Z1271 73),(R u73 Z1271 73)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u96 Z1649 96),Z3739,(R u73 (R u65 Z447 65) 73)⟩,⟨(R (R Z774 u95 95) u111 111),Z2064,Z3976,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2619 u55 55) u59 59),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z1355,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1355,Z1355⟩⟩⟩,⟨⟨⟨Z141,(R u96 Z1421 96),Z3436,Z141⟩,⟨Z565,(R u98 Z1836 98),Z3830,Z565⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u107 Z2218 107) u111 111),(R (R Z4135 u48 48) u112 112),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1167,Z2745,Z1167,Z1167⟩⟩,⟨⟨Z305,Z1490,Z3539,Z305⟩,⟨Z633,(R u98 Z1932 98),Z3882,Z633⟩,⟨(R u18 Z981 18),(R (R Z2325 u111 111) u125 125),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1231 u120 120),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z376,(R u96 Z1540 96),Z3596,Z376⟩,⟨Z723,(R Z2006 u111 111),Z3934,Z723⟩,⟨Z1038,Z2488,Z1038,Z1038⟩,⟨(R u73 Z1280 73),(R u62 (R u60 Z2966 60) 62),(R u73 Z1280 73),(R u73 Z1280 73)⟩⟩,⟨⟨(R u73 Z486 73),(R u96 (R Z1653 u95 95) 96),Z3773,(R u73 Z486 73)⟩,⟨Z778,(R u107 Z2102 107),Z4040,Z778⟩,⟨(R u18 Z1087 18),(R (R Z2642 u119 119) u123 123),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R Z1367 u59 59),(R u63 Z3246 63),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u96 Z1437 96),Z3467,(R (R Z190 u66 66) u67 67)⟩,⟨Z611,Z1852,Z3854,Z611⟩,⟨Z934,Z2223,Z934,Z934⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2751 u125 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z310,(R (R Z1499 u95 95) u125 125),Z3559,Z310⟩,⟨(R u73 Z651 73),(R u98 Z1942 98),Z3886,(R u73 Z651 73)⟩,⟨(R u82 Z1000 82),(R u62 Z2335 62),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1248,Z2922,Z1248,Z1248⟩⟩,⟨⟨Z400,(R u63 Z1569 63),Z3639,Z400⟩,⟨Z747,Z2011,Z3951,Z747⟩,⟨(R Z1048 u17 17),(R (R (R Z2513 u17 17) u33 33) u50 50),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u82 Z1316 82),(R u62 (R u60 Z2978 60) 62),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z517,(R u98 Z1739 98),Z3787,Z517⟩,⟨Z804,(R u34 Z2119 34),Z4053,Z804⟩,⟨(R u82 Z1115 82),(R u60 (R u56 Z2652 56) 60),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3319,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1455,Z3493,(R u1 Z211 1)⟩,⟨Z616,Z1880,Z3866,Z616⟩,⟨Z950,(R u107 Z2258 107),Z950,Z950⟩,⟨(R u56 Z1192 56),(R u62 Z2762 62),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z318,(R u62 Z1510 62),Z3575,Z318⟩,⟨(R u73 Z663 73),(R u98 Z1949 98),Z3908,(R u73 Z663 73)⟩,⟨(R u82 Z1010 82),Z2362,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u73 Z1264 73),(R (R Z2938 u59 59) u61 61),(R u73 Z1264 73),(R u73 Z1264 73)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u128 (R u96 Z1645 96) 128),Z3686,(R u73 (R u65 Z437 65) 73)⟩,⟨Z751,(R u56 Z2027 56),Z3969,Z751⟩,⟨Z1064,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1064,Z1064⟩,⟨(R u82 Z1332 82),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u73 Z541 73),(R u107 Z1780 107),Z3803,(R u73 Z541 73)⟩,⟨Z814,(R u98 Z2151 98),Z4104,Z814⟩,⟨Z1132,(R (R (R Z2694 u114 114) u120 120) u124 124),Z1132,Z1132⟩,⟨Z1397,Z3327,Z1397,Z1397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u60 Z1410 60),Z3339,(R u1 Z99 1)⟩,⟨(R u107 (R u73 Z551 73) 107),(R u98 Z1827 98),Z3826,(R u107 (R u73 Z551 73) 107)⟩,⟨(R u82 Z906 82),(R u107 Z2198 107),(R (R Z4124 u48 48) u112 112),(R u82 Z906 82)⟩,⟨(R Z1155 u55 55),(R (R Z2722 u55 55) u61 61),(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1473 u61 61),Z3524,(R (R Z296 u66 66) u69 69)⟩,⟨Z627,(R (R Z1901 u69 69) u97 97),Z3877,Z627⟩,⟨(R (R Z967 u67 67) u81 81),(R Z2300 u61 61),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u96 Z1216 96),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u96 Z1529 96),Z3591,(R (R Z347 u67 67) u69 69)⟩,⟨Z719,(R Z1984 u55 55),Z3928,Z719⟩,⟨Z1027,(R u63 Z2396 63),Z1027,Z1027⟩,⟨(R u73 Z1273 73),(R Z2962 u123 123),(R u73 Z1273 73),(R u73 Z1273 73)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u128 (R u96 Z1650 96) 128),Z3756,(R u73 (R u65 Z449 65) 73)⟩,⟨(R (R Z775 u95 95) u111 111),(R u107 Z2093 107),Z3978,(R (R Z775 u95 95) u111 111)⟩,⟨Z1076,(R (R Z2620 u55 55) u59 59),Z1076,Z1076⟩,⟨(R Z1363 u59 59),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨Z146,(R u96 Z1425 96),Z3462,Z146⟩,⟨Z572,(R u98 Z1838 98),Z3833,Z572⟩,⟨Z917,(R (R (R u107 Z2219 107) u111 111) u123 123),(R (R Z4136 u48 48) u112 112),Z917⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2747 u119 119) u125 125),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z307,(R (R Z1495 u95 95) u125 125),Z3540,Z307⟩,⟨Z634,(R u98 Z1936 98),Z3883,Z634⟩,⟨(R u82 Z997 82),(R (R Z2326 u111 111) u125 125),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1235,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z1235,Z1235⟩⟩,⟨⟨Z385,(R Z1551 u126 126),Z3613,Z385⟩,⟨Z724,(R (R Z2008 u111 111) u119 119),Z3940,Z724⟩,⟨Z1039,Z2499,Z1039,Z1039⟩,⟨Z1288,(R u60 Z2969 60),Z1288,Z1288⟩⟩,⟨⟨Z497,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3774,Z497⟩,⟨Z779,(R u107 (R u73 Z2103 73) 107),(R (R Z4041 u48 48) u112 112),Z779⟩,⟨(R u82 Z1103 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1369,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z1444 u124 124),Z3472,(R (R Z191 u66 66) u67 67)⟩,⟨Z612,Z1854,Z3858,Z612⟩,⟨Z935,(R u60 Z2239 60),Z935,Z935⟩,⟨Z1182,(R (R Z2752 u119 119) u125 125),Z1182,Z1182⟩⟩,⟨⟨Z314,Z1500,Z3560,Z314⟩,⟨(R u73 Z656 73),(R u98 Z1943 98),Z3897,(R u73 Z656 73)⟩,⟨(R u82 Z1007 82),(R u62 Z2339 62),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1256 u9 9) u17 17),(R (R Z2933 u59 59) u61 61),(R (R Z1256 u9 9) u17 17),(R (R Z1256 u9 9) u17 17)⟩⟩,⟨⟨Z403,(R u63 Z1571 63),Z3641,Z403⟩,⟨Z748,(R u56 Z2014 56),(R (R Z3952 u48 48) u112 112),Z748⟩,⟨Z1051,Z2525,Z1051,Z1051⟩,⟨(R u82 Z1319 82),Z3001,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z518,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3789,Z518⟩,⟨(R u96 Z806 96),(R u34 Z2122 34),Z4055,(R u96 Z806 96)⟩,⟨(R u82 Z1120 82),(R u60 Z2656 60),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3321,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1464,Z3495,(R u1 Z213 1)⟩,⟨Z617,Z1881,Z3868,Z617⟩,⟨Z952,(R (R Z2275 u112 112) u124 124),Z952,Z952⟩,⟨(R u56 Z1201 56),(R u62 (R u56 Z2767 56) 62),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨Z320,(R u62 Z1519 62),Z3577,Z320⟩,⟨Z671,(R u98 Z1950 98),(R (R Z3909 u48 48) u112 112),Z671⟩,⟨(R u82 Z1011 82),Z2364,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1265,Z2958,Z1265,Z1265⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u96 Z1646 96),Z3733,(R u73 (R u65 Z440 65) 73)⟩,⟨Z752,Z2041,Z3971,Z752⟩,⟨(R (R Z1070 u69 69) u81 81),Z2594,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1337,(R (R u60 (R Z3093 u59 59) 60) u64 64),Z1337,Z1337⟩⟩,⟨⟨(R u107 (R u73 Z542 73) 107),(R u107 Z1789 107),Z3805,(R u107 (R u73 Z542 73) 107)⟩,⟨(R u96 Z815 96),(R u98 Z2154 98),(R (R Z4105 u48 48) u112 112),(R u96 Z815 96)⟩,⟨Z1141,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1141,Z1141⟩,⟨(R u60 Z1398 60),Z3328,(R u60 Z1398 60),(R u60 Z1398 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u60 Z1414 60),Z3341,(R u1 Z100 1)⟩,⟨(R u107 (R u73 Z554 73) 107),(R u98 Z1828 98),Z3827,(R u107 (R u73 Z554 73) 107)⟩,⟨(R u82 Z907 82),(R u107 Z2205 107),Z4127,(R u82 Z907 82)⟩,⟨Z1156,(R (R Z2724 u55 55) u61 61),Z1156,Z1156⟩⟩,⟨⟨Z300,Z1478,Z3536,Z300⟩,⟨Z628,(R (R Z1904 u69 69) u97 97),Z3880,Z628⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2323 u111 111) u125 125),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u96 Z1222 96),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1532,Z3594,(R (R Z348 u67 67) u69 69)⟩,⟨Z720,Z1997,Z3930,Z720⟩,⟨Z1032,(R u63 Z2398 63),Z1032,Z1032⟩,⟨Z1274,(R (R Z2964 u123 123) u125 125),Z1274,Z1274⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u128 (R u96 Z1651 96) 128),Z3763,(R u73 (R u65 Z450 65) 73)⟩,⟨(R (R Z776 u95 95) u111 111),(R u107 (R u73 Z2094 73) 107),(R (R Z4025 u48 48) u112 112),(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1077 18),Z2636,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R Z1364 u59 59),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨Z184,(R u96 Z1426 96),Z3464,Z184⟩,⟨Z586,(R u98 Z1839 98),Z3835,Z586⟩,⟨Z922,(R (R (R u107 Z2221 107) u111 111) u123 123),(R (R Z4138 u48 48) u112 112),Z922⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z308,(R (R Z1496 u95 95) u125 125),Z3542,Z308⟩,⟨(R u73 Z645 73),(R u98 Z1937 98),Z3884,(R u73 Z645 73)⟩,⟨(R u82 Z998 82),(R (R Z2328 u111 111) u125 125),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1236,Z2912,Z1236,Z1236⟩⟩,⟨⟨Z391,(R u63 Z1566 63),Z3620,Z391⟩,⟨Z735,(R (R Z2009 u111 111) u119 119),Z3945,Z735⟩,⟨(R Z1044 u17 17),(R (R (R Z2511 u17 17) u33 33) u50 50),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u18 Z1290 18),(R u62 Z2971 62),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z501,(R u98 Z1735 98),Z3784,Z501⟩,⟨Z782,(R u107 (R u73 Z2106 73) 107),Z4044,Z782⟩,⟨(R u82 Z1107 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1381,Z3317,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1447,Z3488,(R u1 Z205 1)⟩,⟨Z613,Z1866,Z3860,Z613⟩,⟨Z937,(R u60 Z2243 60),Z937,Z937⟩,⟨(R u56 Z1186 56),(R u62 (R u56 Z2755 56) 62),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨Z315,(R u62 Z1507 62),Z3572,Z315⟩,⟨(R u73 Z657 73),(R u98 Z1944 98),Z3902,(R u73 Z657 73)⟩,⟨(R u82 Z1008 82),(R u62 Z2348 62),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1260 u9 9) u17 17),(R (R Z2934 u59 59) u61 61),(R (R Z1260 u9 9) u17 17),(R (R Z1260 u9 9) u17 17)⟩⟩,⟨⟨Z405,(R u63 Z1572 63),Z3680,Z405⟩,⟨Z749,(R u56 Z2017 56),Z3964,Z749⟩,⟨Z1053,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1053,Z1053⟩,⟨(R u82 Z1323 82),(R (R (R Z3012 u114 114) u124 124) u126 126),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z520,Z1746,Z3792,Z520⟩,⟨(R u96 Z809 96),(R u98 Z2145 98),(R (R Z4056 u48 48) u112 112),(R u96 Z809 96)⟩,⟨Z1126,(R u60 (R u56 Z2664 56) 60),Z1126,Z1126⟩,⟨(R (R Z1393 u95 95) u123 123),Z3323,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z247,(R Z1469 u61 61),Z3496,Z247⟩,⟨Z618,Z1886,Z3873,Z618⟩,⟨Z961,Z2276,Z961,Z961⟩,⟨(R u96 Z1210 96),(R u62 (R u56 Z2768 56) 62),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z334,(R u62 Z1520 62),Z3579,Z334⟩,⟨Z677,Z1958,Z3912,Z677⟩,⟨Z1021,(R (R Z2376 u112 112) u126 126),Z1021,Z1021⟩,⟨(R u73 Z1267 73),(R (R Z2959 u123 123) u125 125),(R u73 Z1267 73),(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u128 (R u96 Z1647 96) 128),Z3735,(R u73 (R u65 Z443 65) 73)⟩,⟨Z755,Z2044,(R (R Z3972 u48 48) u112 112),Z755⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2615 u55 55) u59 59),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1341,(R (R u60 (R Z3094 u59 59) 60) u64 64),Z1341,Z1341⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z1795 u67 67) u97 97),Z3806,(R u107 Z545 107)⟩,⟨(R u96 Z817 96),(R u98 Z2157 98),Z4108,(R u96 Z817 96)⟩,⟨(R Z1151 u55 55),Z2700,(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨Z1402,Z3333,Z1402,Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z1415 u32 32),Z3392,(R u1 Z101 1)⟩,⟨(R u107 Z557 107),(R u98 Z1829 98),Z3829,(R u107 Z557 107)⟩,⟨(R u82 Z910 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z4128,(R u82 Z910 82)⟩,⟨Z1158,(R (R Z2726 u55 55) u61 61),Z1158,Z1158⟩⟩,⟨⟨Z304,Z1481,Z3538,Z304⟩,⟨Z632,(R u34 Z1916 34),Z3881,Z632⟩,⟨(R u18 Z972 18),(R Z2324 u111 111),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u96 Z1225 96),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u96 Z1538 96),Z3595,(R (R Z349 u67 67) u69 69)⟩,⟨Z721,(R (R Z2005 u111 111) u119 119),(R (R Z3931 u48 48) u112 112),Z721⟩,⟨Z1037,(R u63 Z2402 63),Z1037,Z1037⟩,⟨(R u73 Z1277 73),Z2965,(R u73 Z1277 73),(R u73 Z1277 73)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u128 (R u96 Z1652 96) 128),Z3765,(R u73 (R u65 Z452 65) 73)⟩,⟨Z777,Z2096,Z4038,Z777⟩,⟨(R u18 Z1081 18),(R (R Z2641 u119 119) u123 123),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R Z1366 u59 59),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨Z185,(R u96 Z1432 96),Z3465,Z185⟩,⟨Z609,(R u98 Z1840 98),Z3837,Z609⟩,⟨Z926,(R (R (R u107 Z2222 107) u111 111) u123 123),Z4155,Z926⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2750 u119 119) u125 125),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z309,(R (R Z1497 u95 95) u125 125),Z3543,Z309⟩,⟨(R u73 Z650 73),(R u98 Z1938 98),Z3885,(R u73 Z650 73)⟩,⟨(R u82 Z999 82),Z2329,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1242,Z2920,Z1242,Z1242⟩⟩,⟨⟨Z398,(R u63 Z1568 63),Z3632,Z398⟩,⟨Z745,(R (R Z2010 u111 111) u119 119),Z3949,Z745⟩,⟨(R Z1046 u17 17),(R (R (R Z2512 u17 17) u33 33) u50 50),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u18 Z1299 18),(R u62 (R u60 Z2977 60) 62),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z512,(R u98 Z1736 98),Z3786,Z512⟩,⟨(R (R Z803 u32 32) u48 48),(R u73 Z2109 73),Z4045,(R (R Z803 u32 32) u48 48)⟩,⟨(R u82 Z1109 82),Z2647,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3318,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1452,Z3489,(R u1 Z206 1)⟩,⟨Z614,Z1867,Z3861,Z614⟩,⟨(R Z940 u17 17),(R u107 Z2253 107),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u56 Z1189 56),(R u56 Z2757 56),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z317,(R u62 Z1509 62),Z3574,Z317⟩,⟨Z660,(R u98 Z1948 98),Z3906,Z660⟩,⟨(R u82 Z1009 82),(R u62 Z2349 62),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1262,(R (R Z2935 u59 59) u61 61),Z1262,Z1262⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u63 Z1573 63),Z3684,(R u73 (R u65 Z434 65) 73)⟩,⟨Z750,(R u56 Z2021 56),Z3965,Z750⟩,⟨Z1058,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1058,Z1058⟩,⟨(R u82 Z1329 82),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z529,(R u107 Z1777 107),Z3801,Z529⟩,⟨(R u96 Z811 96),(R u98 Z2148 98),Z4059,(R u96 Z811 96)⟩,⟨Z1129,(R u60 (R u56 Z2665 56) 60),Z1129,Z1129⟩,⟨Z1394,Z3325,Z1394,Z1394⟩⟩⟩,⟨⟨⟨Z287,(R Z1470 u61 61),Z3500,Z287⟩,⟨Z621,Z1892,Z3874,Z621⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2297 u61 61),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u96 Z1213 96),Z2789,(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z335,(R u96 Z1527 96),Z3582,Z335⟩,⟨Z681,(R Z1982 u55 55),Z3913,Z681⟩,⟨Z1023,(R (R Z2378 u112 112) u126 126),Z1023,Z1023⟩,⟨Z1268,(R (R Z2960 u123 123) u125 125),Z1268,Z1268⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u128 (R u96 Z1648 96) 128),Z3738,(R u73 (R u65 Z446 65) 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z2063 u112 112) u120 120),Z3975,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2616 u55 55) u59 59),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1344,(R (R u60 (R Z3096 u59 59) 60) u64 64),Z1344,Z1344⟩⟩,⟨⟨(R u107 Z548 107),(R u34 Z1810 34),Z3809,(R u107 Z548 107)⟩,⟨(R u96 Z820 96),(R u98 Z2160 98),Z4109,(R u96 Z820 96)⟩,⟨(R Z1153 u55 55),Z2710,(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨(R u60 Z1403 60),Z3335,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
