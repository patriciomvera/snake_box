import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2501434 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 136351925076026) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 3288719401) (lf 8855446076609772716176) (lf 3326211)) (node (lf 116560313417877) (lf 3825655833) (lf 123709622509721) (lf 3195205)) (node (lf 86441664369572614550798358) (lf 3825606689) (lf 12986944728738600452128) (lf 3449251)) (node (lf 7046897705) (lf 15772262603) (lf 7315742797) (lf 16107405340))) (node (node (node (lf 1663117) (lf 128656685744206) (lf 1663117) (lf 1663117)) (lf 1466419) (lf 6241820755) (lf 3490077)) (node (lf 118209782161559) (lf 1531963) (lf 12765570287955624935450) (lf 3260753)) (node (lf 53328528777233) (lf 1745101) (lf 1876195) (lf 85771570872336)) (node (lf 10994520702001000833058) (lf 13758980237) (lf 1085497268139327664) (lf 16643981342))) (node (node (node (lf 43432789811215) (lf 16107913306) (lf 43432789811215) (lf 43432789811215)) (lf 3825639445) (lf 47834326425623) (lf 3244331)) (node (lf 7969822190145161560200) (lf 103366643761306) (lf 6241869853) (lf 3375457)) (node (lf 811043) (lf 127008023060679) (lf 127558852591782) (lf 136349106503696)) (node (lf 7315234859) (lf 114912858300615) (lf 66528306077785) (lf 113261375242286))) (node (node (node (lf 6493974569610265067656) (lf 128658296356966) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11437260579666835947558) (lf 53332287348809) (lf 3522871)) (node (lf 1286173) (lf 103916332482716) (lf 6510338135) (lf 3211625)) (node (lf 56628540137479) (lf 14564335817) (lf 1925227) (lf 16107372568)) (node (lf 26941189349391) (lf 132505178595533) (lf 208914994790492) (lf 12214640694)))) (node (node (node (node (lf 2617434119) (lf 15033172035) (lf 2617434119) (lf 2617434119)) (lf 11215841098488869093392) (lf 6107603027) (lf 3482023)) (node (lf 30238650343447) (lf 3825541145) (lf 123709622493337) (lf 3342661)) (node (lf 1318945) (lf 1441185969377509408) (lf 15101206689) (lf 3375485)) (node (lf 15637749927) (lf 15772377291) (lf 132507057873069) (lf 12214255646))) (node (node (node (lf 1400987) (lf 123159664394326) (lf 1400987) (lf 1400987)) (lf 32439284424723) (lf 14564368595) (lf 3473695)) (node (lf 1253401) (lf 32439015923739) (lf 120960977617098) (lf 3359063)) (node (lf 6509830169) (lf 1630279) (lf 1892455) (lf 100065222246416)) (node (lf 11745468587) (lf 15906611405) (lf 203417436569650) (lf 13825064995))) (node (node (node (lf 43433863536647) (lf 126458870415456) (lf 43433863536647) (lf 43433863536647)) (lf 12685058227) (lf 12617996332616565440534) (lf 3440943)) (node (lf 50029859676187) (lf 4094124077) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 1876137) (lf 126458200129735) (lf 66527500754985) (lf 95667712540696)) (node (lf 7315365933) (lf 114363102478478) (lf 1693419988130267224) (lf 11677769774))) (node (node (node (lf 7674638256168252850312) (lf 136355146301546) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101717107957927) (lf 66526963769429) (lf 3440955)) (node (lf 121508719730837) (lf 516143) (lf 6376087631) (lf 3457387)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 58830516477995) (lf 95667980976156)) (node (lf 11142112670088899674150) (lf 114912858284177) (lf 778303) (lf 16107618358)))) (node (node (node (node (lf 110511187435657) (lf 1966147) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849705) (lf 6107586579) (lf 3162383)) (node (lf 47830836371475) (lf 101717107974297) (lf 9150593986187843240136) (lf 3162443)) (node (lf 2214846489) (lf 680003) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 15637881001) (lf 6241787981) (lf 1080994217999302828) (lf 14362001438))) (node (node (node (lf 10537279629) (lf 128657222615126) (lf 10537279629) (lf 10537279629)) (lf 92484965266054652776169490) (lf 14832836821) (lf 3195173)) (node (lf 119307817394327) (lf 11584834534455803985946) (lf 120410617757850) (lf 3539287)) (node (lf 123705863938193) (lf 56630687948871) (lf 1612345848116297766) (lf 117657408552976)) (node (lf 12550791339) (lf 44535523139655) (lf 991349) (lf 1876003))) (node (node (node (lf 13892722831) (lf 15435874405) (lf 13892722831) (lf 13892722831)) (lf 12685058197) (lf 118211661586583) (lf 3211569)) (node (lf 50031738740763) (lf 4094124061) (lf 121510733455517) (lf 3309923)) (node (lf 125356406571176) (lf 7047028807) (lf 132506789404873) (lf 113259898847256)) (node (lf 12685025453) (lf 53331750412365) (lf 16712016089) (lf 16107552814))) (node (node (lf 5570224147) (lf 101167352135846) (lf 53332287234073) (lf 3375425)) (node (lf 8117414157133615939732) (lf 4228341791) (lf 6375989279) (lf 3482023)) (node (lf 126456052383911) (lf 58829979639883) (lf 1630361895557480490) (lf 113260167282716)) (node (lf 97318524477583) (lf 132506252353741) (lf 1974497) (lf 117660227125306)))) (node (node (node (node (lf 109962438312073) (lf 123159127523406) (lf 109962438312073) (lf 109962438312073)) (lf 1080961229026328744) (lf 14631469267) (lf 3277083)) (node (lf 47832447049751) (lf 136901614297241) (lf 1794139) (lf 3457359)) (node (lf 6509830175) (lf 827477) (lf 827491) (lf 3473791)) (node (lf 32438747504683) (lf 7315496973) (lf 16175145169) (lf 1875998))) (node (node (node (lf 112710479126669) (lf 14630559834) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 1761367) (lf 3162407)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 6510321755) (lf 3473755)) (node (lf 123156108083344) (lf 98531217785703672605851654) (lf 128108608413863) (lf 15369109520)) (node (lf 1053944579064430763) (lf 12322848423588720623686) (lf 958517) (lf 16643981347))) (node (node (node (lf 1187857) (lf 1966181) (lf 1187857) (lf 1187857)) (lf 31339772796967) (lf 118211594469526) (lf 3326259)) (node (lf 14698127515) (lf 103916399665309) (lf 1008927827197329612) (lf 3424615)) (node (lf 56628540153895) (lf 14027399367) (lf 136904835670185) (lf 10201374744)) (node (lf 15906218125) (lf 53331750363153) (lf 7852630109) (lf 113261912113206))) (node (node (lf 99516339658901) (lf 100617260679318) (lf 123709622509781) (lf 3506497)) (node (lf 18144022454295) (lf 4228358201) (lf 53332555735073) (lf 3506547)) (node (lf 3825541159) (lf 129206509478091) (lf 1062978719843958954) (lf 10469810204)) (node (lf 96768768655502) (lf 132505178546321) (lf 3195139) (lf 15369453626))))) (node (node (node (node (node (lf 1543626759) (lf 13825065027) (lf 1543626759) (lf 1543626759)) (lf 3288719377) (lf 1728595) (lf 3350935)) (node (lf 1237015) (lf 8120639543) (lf 136903762043081) (lf 3227973)) (node (lf 86441664369572614550798350) (lf 1441185969646010416) (lf 12986944728738332016672) (lf 3506553)) (node (lf 11879653543) (lf 129207314800843) (lf 7315742765) (lf 136349911810076))) (node (node (node (lf 1269903) (lf 16107814990) (lf 1269903) (lf 1269903)) (lf 32439284441139) (lf 6241853525) (lf 3359007)) (node (lf 12215058583) (lf 33539064487979) (lf 12765570287405265141786) (lf 3162451)) (node (lf 6509830173) (lf 1876173) (lf 1908965) (lf 9663922192)) (node (lf 10994736874783114616866) (lf 14832771277) (lf 7852548179) (lf 11677319203))) (node (node (node (lf 43433863553039) (lf 136354072559706) (lf 43433863553039) (lf 43433863553039)) (lf 7852204085) (lf 12617996333166656897094) (lf 3309867)) (node (lf 1269787) (lf 102816283967642) (lf 6510321749) (lf 3408225)) (node (lf 10773348927599370633250) (lf 127008023109831) (lf 127008761233574) (lf 85772107743256)) (node (lf 4094042157) (lf 113813078204559) (lf 66528306077753) (lf 117659421818926))) (node (node (node (lf 7674566190327676371080) (lf 16108011622) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11437260579666835947542) (lf 66526963769431) (lf 3211577)) (node (lf 85837127663781805736280084) (lf 103915929829532) (lf 6510338127) (lf 3309929)) (node (lf 88859811084653856798556166) (lf 15638077641) (lf 59930565173323) (lf 136349643374616)) (node (lf 26941189316623) (lf 114912858316945) (lf 208914994790460) (lf 15369420854)))) (node (node (node (node (lf 4764917767) (lf 1876035) (lf 4764917767) (lf 4764917767)) (lf 97318524526737) (lf 6107619411) (lf 3514795)) (node (lf 47830836387863) (lf 8120639529) (lf 136903762026649) (lf 3162439)) (node (lf 18144022470673) (lf 1441184869865881632) (lf 1013430876934635680) (lf 3391869)) (node (lf 12416589993) (lf 1679437) (lf 130307900154029) (lf 12482723870))) (node (node (node (lf 1663131) (lf 14362124374) (lf 1663131) (lf 1663131)) (lf 3959873587) (lf 14832804051) (lf 3490079)) (node (lf 84122774184073) (lf 94902964506261946789871642) (lf 990912328639266970) (lf 3408215)) (node (lf 6509830161) (lf 47834058006599) (lf 57731273482311) (lf 102264245534736)) (node (lf 129204361732267) (lf 15906480269) (lf 203417436438578) (lf 14362001443))) (node (node (node (lf 43433863667727) (lf 128657893703776) (lf 43433863667727) (lf 43433863667727)) (lf 12148170901) (lf 119311441748167) (lf 3457327)) (node (lf 50031738724379) (lf 4094124061) (lf 123709890978005) (lf 3539297)) (node (lf 1482925) (lf 1646665) (lf 13282128667113555558440) (lf 100065759117336)) (node (lf 11879686315) (lf 114363102445710) (lf 1693419988130267192) (lf 15369355310))) (node (node (node (lf 7674638256168252833928) (lf 16644964472) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107957911) (lf 53332287332377) (lf 3506491)) (node (lf 121508719730829) (lf 516127) (lf 6376087583) (lf 3244397)) (node (lf 127005875364007) (lf 1663051) (lf 1630362445917470794) (lf 100066027552796)) (node (lf 11142112670088899674126) (lf 132506252353743) (lf 25636356158) (lf 136351656640566)))) (node (node (node (node (lf 110512261243017) (lf 16643981379) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849681) (lf 102157552558725185994768402) (lf 3244303)) (node (lf 47832446984211) (lf 136901614297269) (lf 9150593986187843240088) (lf 3244363)) (node (lf 53328528793625) (lf 811075) (lf 15436906723) (lf 3383707)) (node (lf 15637749897) (lf 7315529805) (lf 16175177937) (lf 14630469662))) (node (node (node (lf 13758505101) (lf 16107880534) (lf 13758505101) (lf 13758505101)) (lf 102816619602099) (lf 16443482325) (lf 3227941)) (node (lf 101715094462601) (lf 11584834533905444192282) (lf 1810525) (lf 3211609)) (node (lf 123705863905425) (lf 47834057990151) (lf 1612345848116068390) (lf 119856431841296)) (node (lf 129205167055019) (lf 44535523139599) (lf 8121131093) (lf 15435874339))) (node (node (node (lf 113811198713999) (lf 15436914790) (lf 113811198713999) (lf 113811198713999)) (lf 16443220149) (lf 118761685926086) (lf 3162419)) (node (lf 10404368998033204142098) (lf 499765) (lf 121510733389981) (lf 3342691)) (node (lf 1368103) (lf 5973352521) (lf 132506789404841) (lf 117657945423896)) (node (lf 15906250925) (lf 53331750412361) (lf 16712016057) (lf 136351119769646))) (node (node (lf 3422773267) (lf 101167352135830) (lf 66526963769369) (lf 3408193)) (node (lf 8117414157133615939724) (lf 4228309039) (lf 1843297) (lf 3359091)) (node (lf 126456052433063) (lf 12175328513094859710530) (lf 129207851638955) (lf 117658213859356)) (node (lf 96218744414351) (lf 123709085556881) (lf 16644964576) (lf 119859250413626)))) (node (node (node (node (lf 1171597) (lf 13825253454) (lf 1171597) (lf 1171597)) (lf 1080961229026328720) (lf 14631485651) (lf 3293467)) (node (lf 47832446984199) (lf 136901614280857) (lf 51133398278171) (lf 3490127)) (node (lf 2214830105) (lf 11953940565911115726914) (lf 860261) (lf 3506559)) (node (lf 58827026571307) (lf 14027432139) (lf 16175145137) (lf 15435874334))) (node (node (node (lf 1171471) (lf 15369715802) (lf 1171471) (lf 1171471)) (lf 3825639475) (lf 48934106587207) (lf 3211559)) (node (lf 7969714099905612644488) (lf 846779546229620890) (lf 53332555816989) (lf 3490139)) (node (lf 319523) (lf 98531217821732469624815622) (lf 127008828350631) (lf 126453501706256)) (node (lf 1417261) (lf 12322848423588720623630) (lf 8121131061) (lf 100067235512366))) (node (node (node (lf 114908697043081) (lf 1966309) (lf 114908697043081) (lf 114908697043081)) (lf 31339772796951) (lf 1777753) (lf 3359031)) (node (lf 120409073885339) (lf 103916399599773) (lf 995415378645057692) (lf 3457383)) (node (lf 30239724199943) (lf 14564270279) (lf 8855486620552901755048) (lf 15369175064)) (node (lf 8707709976289488486540) (lf 12396576851988690042896) (lf 7852630077) (lf 117659958689846))) (node (node (lf 117108525703317) (lf 1515577) (lf 136903762043093) (lf 3522881)) (node (lf 18144022454287) (lf 4094107697) (lf 53332287299617) (lf 3252619)) (node (lf 7046766631) (lf 13893214411) (lf 129758144315562) (lf 15369207836)) (node (lf 96218677297294) (lf 132506252353681) (lf 3227907) (lf 126456320278586))))) (node (node (node (node (node (lf 2617368583) (lf 14362001475) (lf 2617368583) (lf 2617368583)) (lf 3288702993) (lf 50033618231379) (lf 3416479)) (node (lf 17044108140563) (lf 3825639449) (lf 119311441666201) (lf 3260741)) (node (lf 86441664369572614550765582) (lf 1441185969646010400) (lf 15101305049) (lf 3187075)) (node (lf 12416524455) (lf 14698537163) (lf 13429720636300764741676) (lf 286750))) (node (node (node (lf 1400975) (lf 136353267253326) (lf 1400975) (lf 1400975)) (lf 3691421747) (lf 5973385237) (lf 3408159)) (node (lf 14362542231) (lf 33539064487963) (lf 121510733439179) (lf 3277139)) (node (lf 2214797329) (lf 1876181) (lf 1941733) (lf 9663963152)) (node (lf 10994736881380184383522) (lf 15906513101) (lf 7852417075) (lf 12214255651))) (node (node (node (lf 25840603750407) (lf 15033213024) (lf 25840603750407) (lf 25840603750407)) (lf 7852236853) (lf 12617996333166656897046) (lf 3326251)) (node (lf 17044376608787) (lf 1548349) (lf 6510321741) (lf 3440993)) (node (lf 1417385) (lf 117661570236615) (lf 1908841) (lf 10200793112)) (node (lf 3288702989) (lf 114363102478534) (lf 66528305946681) (lf 119858445107246))) (node (node (node (lf 7674638247921714299016) (lf 136354877866086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11437260579666835849238) (lf 53332287348761) (lf 3359035)) (node (lf 85837127663781805736280076) (lf 516155) (lf 6510338079) (lf 3342697)) (node (lf 88859811120682653817520134) (lf 15638143177) (lf 59930565173291) (lf 10469228572)) (node (lf 25841409253391) (lf 123709085573321) (lf 208914994659388) (lf 126456051843126)))) (node (node (node (node (lf 4765048839) (lf 15435874371) (lf 4765048839) (lf 4765048839)) (lf 132503030849709) (lf 50033618214931) (lf 3547567)) (node (lf 47832447000599) (lf 8120639513) (lf 123709622395033) (lf 3211591)) (node (lf 2214846493) (lf 581699) (lf 1859683) (lf 3416479)) (node (lf 11879653513) (lf 5436448843) (lf 132507057627309) (lf 548894))) (node (node (node (lf 1663147) (lf 15369683030) (lf 1663147) (lf 1663147)) (lf 3691405331) (lf 16443416787) (lf 3522847)) (node (lf 119307280507029) (lf 11584834534455804051498) (lf 120960977617050) (lf 3424599)) (node (lf 88521223381137) (lf 56630151028807) (lf 57731273482279) (lf 9664225296)) (node (lf 12550774955) (lf 8707854109071898132620) (lf 203416228479026) (lf 14630469667))) (node (node (node (lf 9961593105863934074886) (lf 16107962464) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16443154611) (lf 119311441748119) (lf 3522863)) (node (lf 32437673615379) (lf 499771) (lf 123709890977997) (lf 3162467)) (node (lf 1876141) (lf 5436416071) (lf 13282196222757233557544) (lf 102264782405656)) (node (lf 12684992683) (lf 113813011087502) (lf 1693419988130136120) (lf 126455514972206))) (node (node (lf 1812127763) (lf 101717107859607) (lf 66526426865689) (lf 3522875)) (node (lf 6936696433977169445004) (lf 4228341815) (lf 6376054863) (lf 3309933)) (node (lf 100067236446375) (lf 50033081294923) (lf 1630362445917470762) (lf 102265050841116)) (node (lf 11142112670088899641358) (lf 123709085573265) (lf 2040049) (lf 12482797626)))) (node (node (node (node (lf 109961364504713) (lf 117661569302606) (lf 109961364504713) (lf 109961364504713)) (lf 132503030833297) (lf 120410953392339) (lf 3211543)) (node (lf 30238650327047) (lf 101717107875993) (lf 9150593986187843141784) (lf 3293515)) (node (lf 2214846481) (lf 630857) (lf 15705342179) (lf 3408255)) (node (lf 8560118009301034123400) (lf 5436448781) (lf 16175177905) (lf 15033171998))) (node (node (node (lf 13758603405) (lf 136353804124246) (lf 13758603405) (lf 13758603405)) (lf 12215287987) (lf 14832803989) (lf 3309861)) (node (lf 119307280507017) (lf 103916399648939) (lf 53332555817045) (lf 3359067)) (node (lf 123156108116120) (lf 56630151012359) (lf 1612345298024710182) (lf 123154966773776)) (node (lf 15772016811) (lf 44535523106831) (lf 8121131061) (lf 15704342563))) (node (node (node (lf 13892968591) (lf 15704342629) (lf 13892968591) (lf 13892968591)) (lf 9002857885867424759956) (lf 118761685926038) (lf 3277107)) (node (lf 10404369013426366930962) (lf 499757) (lf 123709890928797) (lf 3359079)) (node (lf 30239724216359) (lf 7047094345) (lf 136904835915977) (lf 119856968712216)) (node (lf 12684992653) (lf 53331750412305) (lf 136904835801273) (lf 102266795671606))) (node (node (lf 5570256915) (lf 828762948696850582) (lf 66526426767385) (lf 3440961)) (node (lf 8117414155484147122316) (lf 4228309023) (lf 53332555800657) (lf 3391859)) (node (lf 1384489) (lf 12175328519691929477186) (lf 129758144512202) (lf 119857237147676)) (node (lf 96768768688294) (lf 132505178579089) (lf 3162371) (lf 123157785346106)))) (node (node (node (node (lf 1269901) (lf 15369617486) (lf 1269901) (lf 1269901)) (lf 1080961229026295952) (lf 1744981) (lf 3326235)) (node (lf 84022336846697872777953286) (lf 1116994424628740264) (lf 12765570287955625001034) (lf 3539279)) (node (lf 53328528777241) (lf 1679561) (lf 893029) (lf 3539327)) (node (lf 58827831877675) (lf 14832738507) (lf 132506789224625) (lf 15704342558))) (node (node (node (lf 17043571204103) (lf 126458467762266) (lf 17043571204103) (lf 17043571204103)) (lf 4094074931) (lf 48934106587159) (lf 3309863)) (node (lf 7969822190145161576596) (lf 103366643826858) (lf 6241869909) (lf 3244381)) (node (lf 352291) (lf 118211393167559) (lf 127558852821190) (lf 128652524994576)) (node (lf 3288703019) (lf 12322848423588720590862) (lf 134705476960436) (lf 102266258800686))) (node (node (node (lf 114910844559497) (lf 16643981413) (lf 114910844559497) (lf 114910844559497)) (lf 31339772698647) (lf 53332287348821) (lf 3408183)) (node (lf 14698373275) (lf 103916332548268) (lf 1008927826794610844) (lf 3539303)) (node (lf 56628540203047) (lf 15638012103) (lf 9150634525732254580904) (lf 126454038577176)) (node (lf 1433647) (lf 12396644407632368042000) (lf 7852499005) (lf 119858981978166))) (node (node (lf 117110136316053) (lf 3825655861) (lf 119311441764505) (lf 3547567)) (node (lf 18144022421519) (lf 4094107681) (lf 12986944728738600517712) (lf 3375481)) (node (lf 3825606697) (lf 129207314784459) (lf 129207784521898) (lf 126454307012636)) (node (lf 1450033) (lf 8855446076609906966728) (lf 3260675) (lf 128655343566906))))) (node (node (node (node (node (lf 4764852231) (lf 14630469699) (lf 4764852231) (lf 4764852231)) (lf 3288670225) (lf 5839167571) (lf 3449251)) (node (lf 17044108140551) (lf 8120639541) (lf 136903762043033) (lf 3293509)) (node (lf 86441664369572064459407374) (lf 1441185969645944864) (lf 15101305041) (lf 3219847)) (node (lf 11342766217) (lf 15772278987) (lf 132507057873101) (lf 11677319198))) (node (node (node (lf 1663119) (lf 119861129461846) (lf 1663119) (lf 1663119)) (lf 3959857203) (lf 7852499029) (lf 3440927)) (node (lf 14362787991) (lf 33539064422427) (lf 121510733439131) (lf 3293523)) (node (lf 53328528744465) (lf 125358554317000) (lf 2007269) (lf 95667175669776)) (node (lf 102816082665643) (lf 14027432077) (lf 203417436569682) (lf 12482723875))) (node (node (node (lf 43432789794823) (lf 15369764960) (lf 43432789794823) (lf 43432789794823)) (lf 12416622771) (lf 12617996333166656798742) (lf 3359023)) (node (lf 32437673631771) (lf 4094124085) (lf 6510321693) (lf 3490145)) (node (lf 1482921) (lf 126457663258823) (lf 66527500755017) (lf 10200834072)) (node (lf 7315267629) (lf 936862535504150670) (lf 66527500640313) (lf 123156980039726))) (node (node (node (lf 7674638256168252850316) (lf 16108044394) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11437260579116744491030) (lf 66526426882121) (lf 3391803)) (node (lf 121508719730843) (lf 516151) (lf 6376087639) (lf 3391851)) (node (lf 100617059377319) (lf 15638012041) (lf 59930564976683) (lf 10469269532)) (node (lf 91276186993368266130636814) (lf 132505178595529) (lf 208914457788476) (lf 128655075131446)))) (node (node (node (node (lf 92919001391241) (lf 15704342595) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 5839151123) (lf 3383707)) (node (lf 30238650327059) (lf 94300641405253634983526424) (lf 136903761928345) (lf 3342663)) (node (lf 53328528793629) (lf 614467) (lf 7181492323) (lf 3539325)) (node (lf 15637815465) (lf 6241755211) (lf 1080994218402152652) (lf 13825064990))) (node (node (node (lf 909820593553129612) (lf 126458199326806) (lf 909820593553129612) (lf 909820593553129612)) (lf 3959840787) (lf 14295916693) (lf 3178789)) (node (lf 88520954929289) (lf 11584834534455804051482) (lf 120960977551514) (lf 3490135)) (node (lf 123705863938201) (lf 56630687899719) (lf 1612345848116297798) (lf 113259361976336)) (node (lf 129205167038635) (lf 1695823) (lf 2007157) (lf 15033172003))) (node (node (node (lf 11745239183) (lf 136354475212896) (lf 11745239183) (lf 11745239183)) (lf 12685090997) (lf 119311441649815) (lf 3178801)) (node (lf 50029859659795) (lf 4094124077) (lf 123709890977949) (lf 3228003)) (node (lf 1876149) (lf 5973286983) (lf 136905372803303) (lf 10201096216)) (node (lf 15906218155) (lf 1712209) (lf 1693419987324829752) (lf 128654538260526))) (node (node (lf 3422740499) (lf 100617327796375) (lf 66526963769417) (lf 3350935)) (node (lf 8117288054694580748428) (lf 4228341807) (lf 6376054815) (lf 3285391)) (node (lf 126455515512999) (lf 58829174317131) (lf 1630362445917274154) (lf 10469531676)) (node (lf 11142112669538808283150) (lf 132505178595473) (lf 2040033) (lf 113262180548666)))) (node (node (node (node (lf 109962438246537) (lf 119860592590926) (lf 109962438246537) (lf 109962438246537)) (lf 132503030800529) (lf 14363033811) (lf 3244315)) (node (lf 47830836371463) (lf 136901614297257) (lf 9150593986187708924056) (lf 3359055)) (node (lf 53328528793617) (lf 696397) (lf 1876069) (lf 3441023)) (node (lf 1400875) (lf 7315628109) (lf 132507057660081) (lf 827422))) (node (node (node (lf 95118293082253) (lf 123159932829786) (lf 95118293082253) (lf 95118293082253)) (lf 12483723443) (lf 16443416725) (lf 3326245)) (node (lf 119307280490633) (lf 103916399648923) (lf 53332555817037) (lf 3391835)) (node (lf 123156108116112) (lf 98530627489893313900199942) (lf 128108608643271) (lf 9664503824)) (node (lf 15772115115) (lf 43435743043599) (lf 958549) (lf 1966115))) (node (node (node (lf 113261375783055) (lf 15705350250) (lf 113261375783055) (lf 113261375783055)) (lf 1499191) (lf 118761685827734) (lf 3309875)) (node (lf 12550643867) (lf 499741) (lf 123709890863261) (lf 3408231)) (node (lf 56628003282983) (lf 7047159881) (lf 136904835915945) (lf 123155503644696)) (node (lf 15906349229) (lf 53331750395921) (lf 1121530463204868280) (lf 12214362166))) (node (node (lf 5570453523) (lf 101167352037526) (lf 103972048106303450790821912) (lf 3473729)) (node (lf 8117414157133615890572) (lf 4228243487) (lf 53332555800609) (lf 3424627)) (node (lf 3288670247) (lf 120410416455883) (lf 129758144512170) (lf 123155772080156)) (node (lf 96768768688270) (lf 123709085524113) (lf 3187075) (lf 12483076154)))) (node (node (node (node (lf 1400973) (lf 126457662455886) (lf 1400973) (lf 1400973)) (lf 1080961228892078224) (lf 5973385299) (lf 3391773)) (node (lf 84023517546404981246148614) (lf 1116994424494424216) (lf 12765570287955625000986) (lf 3211601)) (node (lf 2214830097) (lf 1745097) (lf 958565) (lf 83572547584016)) (node (lf 58827831894059) (lf 15906480331) (lf 16174948529) (lf 1966110))) (node (node (node (lf 25840603766799) (lf 128657491050586) (lf 25840603766799) (lf 25840603766799)) (lf 4094107701) (lf 48934106488855) (lf 3162411)) (node (lf 7969822190145161576584) (lf 103366643826842) (lf 6241869901) (lf 3318163)) (node (lf 417827) (lf 127007486189767) (lf 127558852821158) (lf 16107307024)) (node (lf 4094009387) (lf 12322848423038629232654) (lf 2039929) (lf 11677491246))) (node (node (node (lf 114910844690577) (lf 16644874360) (lf 114910844690577) (lf 114910844690577)) (lf 30239992635415) (lf 66526426882133) (lf 3424567)) (node (lf 119859250954395) (lf 103916332548252) (lf 6510338139) (lf 3178857)) (node (lf 56628003266567) (lf 13490512009) (lf 9150666052578913616040) (lf 128653061865496)) (node (lf 26941189349415) (lf 123709085573325) (lf 7315628093) (lf 123157516910646))) (node (node (lf 116560313385109) (lf 3825655849) (lf 123709622509769) (lf 3178821)) (node (lf 17044242358287) (lf 4094042145) (lf 12986944728738600517664) (lf 3424633)) (node (lf 7046832169) (lf 14698520779) (lf 1941613) (lf 128653330300956)) (node (lf 3288719405) (lf 8855378520966094717072) (lf 3293443) (lf 16107651130))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf22436c361064d 0x1b52437c3cd06b2 0x1c4c31146d58e26 0x1922439c67110e3) (w 0x11cc3ae46498e02 0x21de389867090eb 0x1d8243cc873060d 0x21ee435884d08e6)) (q (w 0x21f617580d10201 0x19ea43fc3e30791 0x21d4424467b8c1a 0x182c33c487590ca) (w 0x1bfa440c62b0612 0x221633a88838e02 0xc9a443c0d10fe9 0x1c4c3234889890a))) (q (q (w 0xba417387ba9117 0x1bfc38086c4911b 0x173437fc5030d8b 0x4642728502911f) (w 0x20f406887fa9123 0x225643886c09127 0x225e30787110bd5 0x1c4244cc7130d81)) (q (w 0x2276360889b8e26 0x2286281889f8bd6 0x1b6a451c7130cc9 0x229629a86db8c12) (w 0x17ac44dc89b0df9 0x191e43b8646914f 0x9ca454c3830951 0x6242af48ab84f6)))) (q (q (q (w 0x22be1cd886c915b 0xfa419348b18796 0xdec19343e387c6 0x22d6306862c9167) (w 0x7a245bc1b303f5 0x1c6c2f548b982ba 0x17ac306871c9177 0x1bc4314462d8c5a)) (q (w 0xca41e648bd8c96 0x23061658780917f 0x230e18282cb0ee9 0x9e2462c08304e5) (w 0x40a463c53502a6 0x22c41e648c981a2 0xf3401184ae9163 0x1e4a466c3851197))) (q (q (w 0x1e52467c4df09ca 0x233e467883709d6 0x1e2c468c19f03d5 0x45439a48d38f0e) (w 0xb943de48d58232 0x1cea46cc2e911af 0x20f246dc7310686 0x194a46ec8270686)) (q (w 0xa0c13046538e0a 0x2386166830291bf 0x238e1ac836108ad 0xd641a383e1064d) (w 0x44c044810491cb 0x228c33848e785ea 0xb3418282ad11d3 0x192c0f648eb8232))))) (q (q (q (q (w 0x41431488ed8c12 0x22be21488ae8c53 0xc6c35e86fb0d05 0x5ac29f44c98992) (w 0xc1c43981048d7b 0x1c3436148ef85d6 0x183c38448f18e16 0x23d6172830691e7)) (q (w 0x19e4363c6c90d8d 0x1a66378869891ef 0x197a34dc6c90d35 0x23cc31146078c0e) (w 0x23e644a85008c47 0x23ee385870d0ce5 0x1c4c35a48fd860e 0x199a47fc6c10d6b))) (q (q (w 0x240631286678e1a 0x240e06b80d90fe5 0x1a22482c6b50e11 0x241e31b831b0c06) (w 0xf12484c3e5064d 0x1334484490b8686 0x1c5e38b85ea9213 0x192a444c47d1111)) (q (w 0x23b433b46098c12 0x23b628d85ca8cef 0x196a486c3df064d 0x22142e6465b8e26) (w 0x196e32d8670921f 0x189c356c7010d59 0x1aa638986a89223 0x1c62489c6070c4d)))) (q (q (q (w 0x192e2f5864b0de2 0x1834326491583da 0x245e0d481f68c9b 0x24663ed82831069) (w 0x99a48dc16b04f1 0x118c3f5491d8456 0x1c2a48fc7df0fb6 0x182c31549218e1a)) (q (w 0x183c33282ae8c17 0xa0c427460f8ce2 0xbb448e462b8fbe 0x198c383863085db) (w 0x20b40a846638286 0x20b633f831a8ccb 0x180e0a186030c6d 0x90618d82410d12))) (q (q (w 0x16aa31bc05503f5 0x7ea48ec6050dea 0xaf413489238046 0x12ba492c1a70582) (w 0xb9c3c44927870a 0x13bc27087949253 0xafc01482bc89c3 0x24b623188449257)) (q (w 0xc1a497c89f0a01 0x6cc2bd493191ee 0x24d611582ae9267 0x1a5a33bc677060d) (w 0x1c3435b46978e26 0xf2a355c6ab126f 0x192432f493980aa 0x10d407480808c93)))))) (q (q (q (q (q (w 0x9c1e240e984a2 0xe14254465f8796 0x24f60b581fa9277 0xf241a4893f805a) (w 0x20f24a0c0550796 0x21dc38849438816 0xb5c43bc5eb060e 0x251e16b8768928b)) (q (w 0x252617582e90f0d 0x220617588810209 0x2174147c663051d 0x20a427287908cc7) (w 0x13943cd494b89c2 0x143c3ce494d9092 0x2546287884a929f 0x2024a9c94f09ca))) (q (q (w 0x139442340818496 0x32441b49558f32 0x6c40fb49578eee 0xbdc314495980aa) (w 0xf842c685a08c53 0x1c6e364871a8b1b 0xaf2316c62d0209 0x15ec28a495b8466)) (q (w 0x118c3e9495d8056 0x130441b495f8f86 0x75c2bd49618eee 0xe942c84963839a) (w 0xc8420049658a4a 0x67c1584967863e 0x80c184496985a2 0x25b620184b092d7)))) (q (q (q (w 0x19a437bc7010ded 0x7c01280608cd3 0x1c4e38986f292df 0x1c2c4b8c5b10bc9) (w 0x23ec18246058c0a 0x1c3432e49738bca 0x23cc379465d8dea 0x173a479c5e50de7)) (q (w 0x93c15f49758dfa 0x183c1824977848e 0x192632481ee8c1f 0x18bc4bcc7050be9) (w 0x66c4bdc1430002 0x25fe2a285ca92fb 0x1bd24c0c5b10f41 0x67c0f749838e1a))) (q (q (w 0x1bd438686d6930b 0x261e14188688deb 0x191e0f58647060d 0x17d62fb85f50001) (w 0x16aa2fbc3590691 0x17dc1e449898b62 0x10ac26e45f7879a 0x262e115826289bb)) (q (w 0x263614082830ec5 0x263e400819f0fa5 0xc9a4c8c2830f75 0x1834336499387ce) (w 0x131c16885e48c1b 0x26561c185748cdb 0x144a4cbc15d0a69 0x228c38445138a42))))) (q (q (q (q (w 0xb0c3fa48a3855e 0xa4015857c9333 0x228e45185e49337 0x15f24cec3830799) (w 0x1e3a4cfc025004e 0x1e524d0c4e309ca 0x26864d0881909e2 0x1e224d1c8cf0706)) (q (w 0x18ba4d2c7df09ca 0x269e0a186a30e0a 0x26a63e384e50f0d 0x26ae42584e50f39) (w 0x7da374c6f10dd1 0x7da378c1cd03a2 0x1c3437349ad8306 0x26be30682ac8dcf))) (q (q (w 0x19fc351c7050d45 0x1a4638286909363 0x1cfa484c4cb1211 0x26d63e889b38406) (w 0x116422a835b068d 0x11fc19e8456936f 0x1b6638086d89373 0x1c060b7818504e5)) (q (w 0xf224ddc3430799 0x133419349bd8046 0x27062188326937f 0x12b24e1c33d0789) (w 0x52c10f49c5873a 0x22be4578456938f 0x272623c847f064d 0x26fa4e5c22104f1)))) (q (q (q (w 0x51410d49cd8996 0x23cc2d5421b843a 0x23ce1e08452843b 0x7aa486c3e51219) (w 0x1c0413c49cf8c12 0x44bc867e8e03 0x8a44bd467f8636 0x241c0a142238446)) (q (w 0x241e21484168453 0x13fa4bcc35b0689 0xe0c1e249319262 0x274e01f872893a3) (w 0x7dc4da49d58f76 0x271425849d783fa 0x276629d8512938b 0x40a4edc70d0c49))) (q (q (w 0xb3408a82af1202 0x226c2e649dd85e2 0x277e2d8889b8bd6 0x1c5244fc89f09fd) (w 0x17ac24e89e1926e 0x279626f84b913c7 0x15024f3c36d0cfd 0x12a24f4c36306b2)) (q (w 0xc124f5c4ad0056 0x243c18249ed85ae 0x15c415485ac93df 0x1ade4ed86b693e3) (w 0x101620684050cfd 0x12262468489064d 0x276e1b880c90941 0x27ce27f82fd0b99))))))) (q (q (q (q (q (q (w 0xf5408188950a05 0x31c08048958082 0xd0c22c49f585e2 0x26b64d681fa93ef) (w 0x17aa4dec02b1379 0xe141e449f98e2a 0x27f6489826293f7 0x14fa4ffc031005d)) (q (w 0x140a500c1690aa6 0x60c0b74a0387a6 0x17ac38d86ae940b 0x227a503c4470e37) (w 0x12e444f4a09898e 0x1c2c38687149417 0x178438ac5eb0e17 0x1a26344831a941b))) (q (q (w 0x13f2507c2cd0f79 0x1aba388c7111132 0xbd450346af8d92 0x183438e48998132) (w 0xace2f582b3140f 0x1c74330c67d0cc1 0x178a33ec5eb04c6 0x99a385c5eb0e16)) (q (w 0xd1c2294a118cc2 0x28561a483c49427 0x9da50bc0990201 0x5a429f4a198316) (w 0x1a0e341831a9437 0x150a50ec3450a79 0x156a456c53d115a 0x3442504a1f8312)))) (q (q (q (w 0x1a1e343831a9443 0x1532511c4eb0bd5 0x5ee297853502f6 0x17aa512c1190f0d) (w 0x26c418d47118e22 0x1aee36486ba9363 0x17aa513c0dd0961 0x2641314a07940e)) (q (w 0x15dc01685749453 0x281e50382ae9457 0x1402442c8850609 0x227625c8a23113a) (w 0x27862f589e1093d 0x1722511c4cb1151 0xd0c2294a2d8a8a 0x28c60208102945f))) (q (q (w 0x156a293c5270b79 0x148c2af455b8a46 0x164629285908abf 0x15722c7c5250b1d) (w 0x4f40d1455d8a46 0x152e28d854a8347 0xdd219dc30d0675 0xc3c1b94375861e)) (q (w 0x69609e81a486e7 0x8c22a6c51b0a99 0x14742c24231827e 0x104e18884128b0b) (w 0x5920d0c13d0341 0x4ec0b141658276 0xce6186833882c7 0x144219bc30d066d))))) (q (q (q (q (w 0x139447345118282 0x21f6275887c8b7b 0x237a470c2e511c1 0xbd450b48df85ce) (w 0x198e3dc866291cf 0x23aa469c8d911a5 0x4f44be48eb85d6 0x279e18789e692fb)) (q (w 0x282a44ac4f11129 0xc442024a1789be 0x2276272889c880b 0x22ffc5ff0001) (w 0x17e400046018c02 0x17ee2fd80008bf3 0x50a000c5fd0001 0x18c40a145fd8c5e))) (q (q (w 0x18c631981428c5f 0xc6a0a1c6350285 0x1a1418d46338d02 0x18d638e85ea8637) (w 0x187a2f5c7190bd5 0x1b24310461f8e1a 0x1a0638286cc8c43 0x1842342c7050d15)) (q (w 0x1c1431c46118e0a 0x18fe382863e8c73 0x18ba2fcc7070bf1 0x1c1c319462f8e0e) (w 0x1a2e37d86ce8c67 0x18c22fdc6fb0bf5 0x1bec34146318df6 0x1a8637786a08d07)))) (q (q (q (w 0xc6a000c6ef0001 0x1afc30d431b8dde 0x1a5635f86948c37 0x17fa353c6bf0d4d) (w 0x1afc34345ff8d7e 0x1876337861c8d0f 0x1962322c66f0c89 0x19bc30046598cde)) (q (w 0x146418985108c03 0x145629085148a23 0x25a2337c4ef11cd 0xa44ae42ef85de) (w 0x1b2608b88948d7f 0xf12366c4ef1131 0x3fc1df46cf8652 0x1ab434c84a30892))) (q (q (w 0x27e438b85eb126e 0x1bee16583048ddf 0x8a2382c3530451 0x19c2383c5470a92) (w 0xddc50a470d912e 0x1c7608187868e33 0x41404b80910c01 0x226616a8602912b)) (q (w 0x239e199832b0cfd 0x1fa4aec70d0611 0x22aa128c0f304a2 0x36c3de48ab8442) (w 0x27b41828769059a 0x30c20184ac92d3 0x22ec30581009467 0x28de49085e4946b)))))) (q (q (q (q (q (w 0x127a51cc67b0609 0x15fc5154905920a 0x28f638683049477 0x178251fca3713f1) (w 0x248424e85a70ac6 0x290e34c83be9483 0x291601383490795 0x16aa523c5a50bc9)) (q (w 0x23f42f24a498442 0x23f62d884c105ae 0x1642525c1010f0d 0x15d42be8a4d839e) (w 0x29460418456949f 0x279a462c2211189 0x29561998a538656 0x295e2c286870dd9))) (q (q (w 0x1b842a54a598392 0x17c43e84a5b8c5e 0x20c51a878694bb 0x25a413d899104e6) (w 0x25a606188970ce2 0xf324c8c23704e1 0x8842d44a5f8056 0x1804347833894c3)) (q (w 0x298e06184ae8d1f 0x21da532c40308a9 0x130424f4a67859a 0xdc44f14a698192) (w 0xcee003833a93c7 0x152a535c1530a7d 0x226c2e48a6d8302 0x140407d878694df)))) (q (q (q (w 0x1a6c36384a10776 0xdc44fc88bb126e 0xee4346833a94e3 0x11bc27a86330776) (w 0x29d6094830494e7 0x283253bc9210bc1 0x10642294a798b62 0x17940e4858494f7)) (q (w 0x1bac2c24a7d8bc2 0x17941e88a5894ff 0x28942d885010bc2 0x27e449087bf0f92) (w 0x2a063e9846908de 0x2a0e1a085510a79 0xca41df80470c01 0x1e8c3df84530f0e))) (q (q (w 0x104453883d10d12 0x2a041b889e30806 0x116c4af846f08d2 0x1b1c34d87bf0f92) (w 0x1792538c7d31176 0x29c44f9c5b113e6 0x27e436388831242 0x29c63e988bb0e2e)) (q (w 0x16a2540c0a102d9 0x12e45384a858a22 0x2a1e16a814294e3 0xcee1dd833b0771) (w 0xccc2238003077d 0x2a2e05084569513 0x2a1a546c3410a81 0x6042a3823f0d0e))))) (q (q (q (q (w 0x16c44ef85c90bc6 0x1efc3e4857f098a 0x27e449088830f46 0x1c5c35684430842) (w 0xe3c1dc4a8f8662 0xc3004a918722 0x2a1c1834a93877a 0x13e42d081fd050e)) (q (w 0x1a1c3448a93079e 0x17240c085450a8e 0x2a3c54885b113be 0x110c223842100e2) (w 0x19ec35688830d36 0xcc431a87171176 0x1f4c3d187bf0f92 0x1e1a543c95f0f86))) (q (q (w 0x220c5374a8f81fa 0x29be31986e10e2e 0x140c2238a8f0779 0x16c453783d30656) (w 0x1f4c3df87c9098a 0x1ab4543895f0f86 0x22ec363869b0e2e 0x29b42e64a878986)) (q (w 0x96c1184a6d8b92 0x18cc3708a6c951f 0x2a1e54387d09527 0x88412d82730f75) (w 0x2a5613d80830b56 0x16a42d380770825 0x161c1be8574952f 0x2a6e51285029533)))) (q (q (q (w 0x2a6a54ec0d9095d 0x1f242d88a6f07a6 0x14a445d86c70f7e 0x29be26184c50fa6) (w 0xb542f181c7060d 0x1f2427c82870286 0xdd41dc44f98f46 0x13e454b852b0a1e)) (q (w 0x1a1c41686930d46 0x17242a485470d06 0x1efc3e489df0b62 0x220c37b86350cf6) (w 0x1a6c4fc89210e2e 0x1f3426184c51176 0x2a1c21c87d314de 0xdac54e44f994e2))) (q (q (w 0x10e43df87c914e6 0x2a72295c4b308d2 0x143c3e786838712 0x13143e284b30a56) (w 0x1a6c54b84c70ed2 0x1a8c38b88bb0dee 0x1f2426285b1105a 0x11a423784390f7e)) (q (w 0x1a4e0418a4a8a57 0x14bc525c32908ad 0xe5c1c7856a94df 0x29c42958a8694e7) (w 0x27ca27cc7d309f2 0x22ec44189210d8e 0x13e43e9871713f2 0x27ce54a84448a57)))))))) (q (q (q (q (q (q (q (w 0x13fa543c6030dc9 0x2a6e2f28a9591e2 0x1ef4168822b1145 0x30c06c80dd0ed2) (w 0x2841c487bb0962 0x11cc3a4845b08aa 0x1bcc54b48a38b62 0x1bb4351851114fa)) (q (w 0x1bb6343882d0da2 0x1e1c1fc81170e4d 0x4c36383690a02 0x169c050816d0df2) (w 0x154428684570a82 0xf441938a830682 0x100c20a86ed0716 0x1f243e585611146))) (q (q (w 0x118c237845b0f7e 0x11cc3a487c508d2 0x1da2009c5290b62 0xc9c2fa84d1018a) (w 0xefc25689c5008e 0x1a4c19487870186 0x1efc3e5845508a6 0x283a062c45b0f46)) (q (w 0x16ac1108969057e 0x22d42d880c50806 0x1a6c38b86f70c6a 0xcec27d82c51176) (w 0x1a343518a970ac6 0x17942c08633105a 0x1bdc490869b0bc2 0x2a0c38b89f91176)))) (q (q (q (w 0x14a400987cf0a2a 0x11bc3e287bf0f92 0x4e2d8846908c6 0x17842bf83890ae9) (w 0x26c454b40c58b62 0x1f3c28785810677 0x1bdc49085e1018a 0x1f34289871713f2)) (q (w 0x1efc3e485b10026 0x11a4231846f0f8a 0x14ac538895f09f2 0x12ba009c7d10fa6) (w 0x652062c0dd0712 0xd7429f4369801e 0x92411a44f98a86 0x40227dc2c30582))) (q (q (w 0xb4160452b91f2 0x1a4e33883088ac7 0x1a8e0db80d70581 0x4e00985f10f8d) (w 0x110a376c2cd0bc5 0x17142f246f38662 0x4e00987d08e4f 0x1da618f834114f5)) (q (w 0x2992451c5131455 0x105c4f548f98106 0x283e262868892d3 0x29c626984d1064d) (w 0x15d42be83a91499 0x18c432081a2949b 0x2a7e2ec856a94fb 0xb4428088f10bcd))))) (q (q (q (q (w 0x5b429f48f1898e 0x9dc12382369543 0x120c22b4aa384f2 0x9ec1844aa58682) (w 0x103c0488448954f 0x120c23d83269553 0x2ab62aa853c9557 0x4c557c5ed0fa1)) (q (w 0x123c24583268027 0x10c41d1886c9563 0x2ace20b84a890db 0x23d255ac2cd0609) (w 0x2a7c54b4ab7859a 0x5ee0bd83310762 0xec638b86f70b4d 0x2fa129c2530a4d))) (q (q (w 0x102c3794a9f801e 0x12a238dc71b0de7 0xc9a55cc3a9073e 0x12cc5314abb8746) (w 0x12741b586ce957b 0x1b3e35486b50886 0x1e1a55fc18f0ab5 0x1aec222849f01f2)) (q (w 0xd0c29e4ac18d5e 0xf141ad8a149587 0x2b1e21488a8958b 0x2b0645d8ac1113d) (w 0x2aca564c03b0e39 0x102c5604acb86ee 0x12c4061871c9583 0xca401d84430806)))) (q (q (q (w 0x227a38ec3c50792 0x143c2974acd944a 0x8243178650959f 0x2b4602883cc8ca3) (w 0x2b4e02883870799 0xdac1e680250af1 0x2b562298403093a 0x1ad456a83c10ae9)) (q (w 0x4c3e085010d82 0x15fc53b43c1879e 0xf3c28083c10d86 0x20b434883728783) (w 0x1a4602883c886e7 0xf2a53bc3211595 0xd0c4858acb804e 0x2b5e1e7892e95ab))) (q (q (w 0x16a256cca71095d 0xce256dc5b9044a 0x2b7622284430016 0x2b7e18f833d14f5) (w 0xe1c2be80250791 0xf062d883c095c3 0x1f02563c431158d 0x26ea571c01315aa)) (q (w 0x2b5c5714ae5870e 0xf045704ae3944a 0x2b8c289889f08b6 0x4c3e087c5144a) (w 0xf0655787d30f8e 0xc9c20a8ac7145d 0x242c3e883e107ce 0x1f041e083830f96)))))) (q (q (q (q (q (w 0x164c3e84ae38026 0x144c2c9c57515c2 0x1f041e0838315c6 0x26f425743c18026) (w 0x2a6a573c38315c7 0x29c42d88a25128e 0xe0c1e2833f15ce 0x1f043e58ac10f8a)) (q (w 0x22fa4a3c7c30026 0x100c06184431592 0x22fe1c188a9095e 0x1c464a383cf0e21) (w 0x2b043e283830b25 0x1f0c4af87110a26 0x1f1c00987c10782 0x1d221e0caaf0fa6))) (q (q (w 0x116c23984571502 0x1c461c2890a8b27 0x2b542cc83631159 0x16663e583431586) (w 0x2b323a4c6c509fd 0x4c3e0859912be 0xf0428a8aaf0f8e 0x251e20184588b33)) (q (w 0xb34110892b0f79 0x16c42f285a9058a 0x1c5c37b88970e12 0x1f3c2cc87cd0a1e) (w 0xf0655787d30782 0x5662a481590a61 0x1b3a2ccc0990209 0x11342eb46cf8816)))) (q (q (q (w 0x2a061ce89c08f7b 0x144557c3870791 0x21fe1bc887e9583 0x264a564c3790789) (w 0xf9c4e1499387c2 0xc741908490959b 0x2ba62bf85a08923 0x15c2575c6550461)) (q (w 0x118c2814aed832e 0x153e2a78ac295df 0x2bc622c83c30955 0x1bfe2e483cf0dfd) (w 0x2b0c2a185530b25 0x1aa445f45938686 0x140c36586c1116a 0x12cc57383cf0f8e))) (q (q (w 0x22fe00987c10782 0x22fc4afc5ed12bd 0xf9c19384150f86 0x1f2c57388a907c2) (w 0xf0425c87c50966 0x1f2e00987c10f8e 0x1f4c38885b10dfd 0x1bfe561854f0a8a)) (q (w 0x172454b83551361 0x140c2f687d30b62 0x27e436086fd1306 0x1bfc3e6850f112e) (w 0x131426187bf0f92 0x1f1c1e084b90f8a 0x4c3e087c30f9e 0x153c2c987d28dff))))) (q (q (q (q (w 0x16c4237833a8a9f 0x27e44c185ed0fa6 0x1bfc2a787cd0a1e 0x130c3df87c90f86) (w 0x1f1c1e084b9098a 0xcee3e780130f82 0x153e2e483551525 0x164e36086fd0a06)) (q (w 0x17344f984031275 0xf3c1c2871c8dff 0x1bfc38186c70a06 0x1f0425c87c50966) (w 0x1c4c35488710026 0x131429485b10b26 0x1efc3e383c10986 0xcec2f687d30f92))) (q (q (w 0x164e3e887cb0a2a 0x14bc2fa83551059 0x30c51a80970882 0x169c03b8403095a) (w 0xdac2b585d90b52 0x1b6428183cf0e3a 0x182c35786e71306 0x22ec4fc87170d82)) (q (w 0x164c3e6850f112e 0x12cc3d187bf0f92 0x12e43e284c50986 0x4c3e087c70782) (w 0x1f2c28a833b0f9e 0xcec21c895f0fa2 0x1f1c3e887cb0a2a 0x10a420c40138f0e)))) (q (q (q (w 0x22b21e0c9f70677 0x1be2220c53d06ca 0x1441e545938d5e 0x1bfe01183cc8df3) (w 0x5b219fc33f1559 0xe9419347038306 0x1f1c51280128e3b 0x1e1e20584448027)) (q (w 0x4a3d1c40b0885 0x16c44f7401394ba 0x127435584488f83 0xde428a46ab8816) (w 0x8841384379878a 0x8c432c86888f8f 0x1f2e30682b08f93 0x181627f86050d85))) (q (q (w 0x7da361c0cb093d 0x90245fc57b0b2a 0x5f40e28395084a 0x1e22071c0e501c6) (w 0x120422b41c58232 0xb5c26389308483 0x109614687ea872b 0x227a4afc1b30585)) (q (w 0x16c43f549b188e6 0x1441f783c893e7 0x29760668600944b 0x2a4e14382d30609) (w 0xb4c18282430bc9 0x7fc10085fc955b 0x2bce06785fe95cf 0x2bd626b84d5064d))))))) (q (q (q (q (q (q (w 0x2bde16382850609 0x2be60ff82010285 0x2bee16082490585 0x1fa257ec7e302a1) (w 0x7c43814aff8bda 0x1c0e2f887de83e3 0x7da580c2cd12e1 0x6cc1604b038426)) (q (w 0x2c1e289857c960b 0x17222cbc59703ed 0x8340fb4b098b62 0x2c3602a83cc9617) (w 0x2c3e4d6817103f5 0x7e24dfc431137d 0xc7c24a4b118426 0x1abc3c344938926))) (q (q (w 0xbac45d44959176 0xdbe1b7856e9627 0x15be06484eb0205 0x233c22880230961) (w 0x2c564d083c31296 0xc0c33887130b59 0x2ec14f85ed136a 0x4dc1718145002e)) (q (w 0x20411b82c1058a 0x9e413d82470442 0x15f44d2895304ee 0x29c4201844b02ba) (w 0x12c44d485130856 0x1440118055095e 0x233c4aa85e9004a 0x25341e1833d02a6)))) (q (q (q (w 0x2c544a589a10686 0x252c1a186fe853f 0xfbc3cf43c39342 0x1a444d046ff9342) (w 0x12c446746ff8dfe 0x7f42a285a0934b 0xc9c21884ac962b 0x233c1c286fe962f)) (q (w 0x54c0f646ff9342 0x21b401184aa9633 0x2c6e1c283c5079a 0x114c46789a112aa) (w 0x18341774b1d9296 0x7dc33689a90e1e 0x10042f6859f1302 0xa401183a30f16))) (q (q (w 0x269406189bd01ba 0x233c4aa8a710eca 0xcf44d586ff0f2a 0x24ec4a589a1163a) (w 0x233c1c288cf1342 0x1bd42d3466d9342 0x17b414f89810a6a 0xf2419489530806)) (q (w 0xc9c1bd852911ca 0x252c3368415067a 0x1bd64d08955119e 0x233c37fc3850789) (w 0x255437a89931342 0x233c33684151342 0x193458c466d9296 0x19b6336879e8deb))))) (q (q (q (q (w 0xcf419383a515c1 0x26842ba894b12aa 0x2b3419348e59346 0x23944e883a512ca) (w 0x144c2ba857d039e 0x26844a58955082a 0x2c1a472c9a3119e 0x233c4d184b10052)) (q (w 0x19b6294866d11ca 0x26964d08385119d 0xe8c1938acd0f3d 0xf0c4aa890b095e) (w 0x1e6c4a589a5119e 0x28ba1e1c9a10cda 0xf0c20a89a59636 0x2554336879b0686))) (q (q (w 0xf0e46789a11296 0x252c4aa83431349 0x1dda336c8cf1342 0x12cc26885e505a2) (w 0x2c662f6884c934b 0x1dda58fc3c309ca 0x30c06384ab09a2 0x89c2a489a69643)) (q (w 0xabc2978a97033a 0x183436a87130562 0x1ddc387870905a2 0x13842f484d1134a) (w 0x1ebc42288cf0932 0x16c420e83c309ca 0x2c8458f884f1276 0x254c1c28a270fea)))) (q (q (q (w 0x19b44a688cf1356 0x13944d08b1d0652 0xa4258441d8786 0x233c20e89a30afa) (w 0x26f220ec66d0a26 0xddc25884a90746 0x2c7419e841d064e 0x268446789551296)) (q (w 0x26841f0884c883b 0x252c20e8415064e 0xf0c2728955119e 0x138646789a115c6) (w 0x2684270833d1195 0x26841c288cf1296 0x8844cc44e1919e 0x7bc2d68197033e))) (q (q (w 0x1b7436b864d1306 0x129c20185e90a62 0x23944a989ab09c2 0x233c20e83c309ca) (w 0x168442644a7929a 0x19342a281ed03fa 0x26a41d486dd094e 0xa7c02a83270a6a)) (q (w 0xf24194833d0076 0x25344728953078a 0x26844aa85e91216 0x252c20a83c309ca) (w 0x233c20e84e1094a 0xc9c1f3884c853f 0x107420a84e10746 0xa7c4aa88cf1296)))))) (q (q (q (q (q (w 0xa7e1e184e51342 0x7441e1c24905c5 0x107601684ae87cf 0x115a253c1b10581) (w 0x10ac55d44e18676 0xd64336c4b1095e 0x1b5e0fe8ab68dab 0x9ca36ec029161d)) (q (w 0x22bc1e548cb8532 0x233e2c185e2915f 0x13ea472c1bf12f5 0x271458b493b8362) (w 0x25360b582769297 0xf241a1802d161d 0x6240b649538796 0x9824aac53d0a86))) (q (q (w 0x47c47a49998456 0xfbc39a49a18596 0x26961d485909347 0xf224d4c3430a85) (w 0xc9a36ac3cd0daa 0xd0c4aa49ab8682 0x2c5e20185ac9577 0x51c0c2823704e5)) (q (w 0x116258ecaa302de 0x55c4bd44e189c2 0x143c2d34b1f82be 0x2c8e11585aa9643) (w 0x7a2592c63f0bf9 0x2b0c4294b278c9a 0x1452594c5210a46 0x22bc4fb4b2b870e)))) (q (q (q (w 0x22c2457c3431376 0x25ea596c4290896 0x175a597c3130a32 0x2934257455b8ab6) (w 0x2cce0eb85909663 0x252a59ac5b10b95 0x252e22c84550682 0xc1a59bc5b10bc1)) (q (w 0x105a59cc203059a 0x289c59dc4af0856 0x2cee59d84b0967b 0xd224e5c1531395) (w 0x92411b434986ba 0x2d062f8829e967f 0x15f25a1c50f0b51 0x1c8a5a2c577073e))) (q (q (w 0x1cba021c0430096 0x10e021878f007e 0x18b25a3c3310779 0x31c3b84b498096) (w 0x1e025a5c7ef0f1e 0x2d363ff879f018e 0x15da5a7c0c70eed 0x2ccc1604b518b12)) (q (w 0x18d2599cb450aee 0x2d4e16689af935e 0x2d560d085ff0c85 0xaea5abc02303ed) (w 0x2d5c1604b59846a 0x1e640a881a716b7 0x24a6175892896bb 0x249617289250f15))))) (q (q (q (q (w 0x17325afc79902a1 0x13e41a247498e92 0x2d8e12782bc96c3 0x2d960c5818503e9) (w 0x2d9e0d386f10581 0x208a5b1c24716c5 0xc7c20c4b6987aa 0x2dae19d8457068e)) (q (w 0x2db63c184730e85 0x2dbe42184730ea9 0x2dc63fa84bb0ed9 0x1ae25b9c3710771) (w 0x1ae624e83291486 0x1dd2521c41908a9 0x1d225bac4b9098e 0x143c3f24b778bd2))) (q (q (w 0x2dee2a2853e96f3 0x15f25bec2e70ed5 0xc7c26d4b7f8366 0x2dd44b044db863a) (w 0x6c402781f692c3 0xfcc1fb83269703 0x8441068b5e9707 0x5140a58b5c970b)) (q (w 0x2d7a5aec1d703a6 0x2a3a5c3c215042e 0xeea547c23b00de 0x13a41b888bb0d36) (w 0x2e2e01d81f69713 0xc9a5c6c3710941 0x36c25643f987f2 0x6441b2855e971f)))) (q (q (q (w 0x12e43c943658baa 0x2e4632985fc8bab 0x2e4e1f680530791 0xb7e16f814b05c1) (w 0xb8628788a50bd5 0x1d12452c3630abd 0xc841ff4b9588e6 0x102c2514b97863e)) (q (w 0x2e6e01281f49733 0x1e425cec42d0831 0x1544a94b9f8142 0x2e6e5cd81f892a7) (w 0x2e861f583fb0085 0x102c3c385930b59 0xa42cf81f68b27 0xcc44a1459f937a))) (q (q (w 0x25825d1c445088e 0x1e525d2c4b3095a 0x235646a87230256 0x27e444d82fd146d) (w 0x30251bc4b9142e 0x12c3ec4ba780f2 0x26fe23f89be9753 0x287a129c43304a5)) (q (w 0x13ac5104a1f8a46 0x1e1e27387869443 0x1afa585c1ab1615 0x13a44ed46bf8a42) (w 0x29a62758a6893b7 0x2322518c4f11461 0x13a437948c989d6 0x2aa62778aa88de7))))))))) (q (q (q (q (q (q (q (q (w 0x166257bc2e515ed 0x1394589459989de 0x2cbe0a08b2e9627 0x1c6a1b9c30f06e5) (w 0xba459c471b89d2 0x2d5609e8b549673 0x2a221cac1230729 0xc7438c4a8989da)) (q (w 0x191e17486468e33 0x2d4a533c2e514cd 0x4ec58f4b5385ca 0x1c1e28d8706963f) (w 0x1bba44ac4ef1129 0xbc446446ef89e2 0x1e8e27387a285e3 0x278a2ccc2f50b31))) (q (q (w 0x139c35548c989d2 0x1b3e27386ce8d57 0x278e2fd86130099 0x14c25d5c4b30959) (w 0xe0c36a4bad8a1e 0x1c841ea8770975f 0x95616f82549763 0x9c216fc24904e5)) (q (w 0xa45ab4bb3967e 0x14fc27c855e976b 0x2ede0b489908abf 0x1642542c6811509) (w 0x5425a2c577168a 0x2d842a14bb990be 0x2eee1c385f696c3 0x2ef641b87871051)))) (q (q (q (w 0x2d6a5dfc3710ae1 0x6ac0fa4bc18366 0xd9e1b380188357 0x1d125e1c0a104e5) (w 0x102c2d34b9f973e 0x2f1e26b89c8978b 0x2f260a885b110bd 0x5425e5c52102a1)) (q (w 0x10b42934bcd8466 0x2f3e01582c0885b 0x12ba5e8c0870c01 0x185404e4bd381b6) (w 0x24f4289409d8bf2 0xb6c5e64bd5804e 0xaea5ebc2c30582 0x1e2a5ecc2d90466))) (q (q (w 0x2f6e4a482e50362 0x2d744998bd50aed 0x2d76172878b0366 0x7ec5eac0230581) (w 0x283e3018a0e97bb 0x115422c835b1381 0x1e2c01182c29383 0x1e2c4a481a705ca)) (q (w 0x1bc40fa826905ca 0x93c5af81a703a2 0x69e4a482e50f16 0x9a60d389251291) (w 0xb943c581b10579 0x8c49e49259292 0x9a45e6892497bf 0xb943c58799034e))))) (q (q (q (q (w 0x6145ed81f4834f 0x24a40d389490316 0x69e2f6879e830b 0x1bc2134c2330a4d) (w 0x7d2293c2c30046 0x35c5ec4925970a 0x149e29382bc97b3 0x25c2492c9250f3d)) (q (w 0x102c2f484c1120a 0xb9406b878a8bd3 0xa3408d830a920b 0x1c3c5e1867b0e8a) (w 0x7f42f489710f22 0x69c3d084c116ae 0x24143b280c3058a 0x1e2c16180dd0f26))) (q (q (w 0x614494894905ca 0xc2e0508744830b 0x24922f4c23305c5 0x1e2c49481850466) (w 0x17c43ca490585ca 0x25c4263879f124b 0x253c2d487130e12 0x2f5c3cd8b5d0eca)) (q (w 0x24140b3816b179a 0x69c3d087991302 0x61415b8221058a 0x2524172878b1252) (w 0x1e2c5c28b5a830b 0x24164a4818505ca 0x24a4172895b0f15 0x6163cf8905030a)))) (q (q (q (w 0x24165a281d30aed 0x9c20c2cbdb0309 0x100c5d5495b82d6 0x9401683c896bb) (w 0x9dc0b48bcc970b 0x1c544b84bab84e6 0x2f865ae85aa97b7 0x2f2a5f1c3310f1d)) (q (w 0xefa5b1cb6316ca 0xf125f2c8bb0d36 0x25c25f3c453094a 0x20740a84be991f6) (w 0x207c0ae87d897d7 0x235e46b801297db 0x20da5f7c0c70ee9 0xc9a5f8c81906e2))) (q (q (w 0x3445f74bf387ea 0x2fd60b88b9a97df 0x2fde0a9819703e9 0x1d4e04c80890ea5) (w 0x2fe63ea819f0fcd 0xa7c3fa89b10e99 0x48408e871e9363 0x4861728998823b)) (q (w 0x32e06580d10ec9 0x1f6a4ccc0c90ed9 0x1d4e3a9874b0116 0x5423edc84702a1) (w 0x2c9c31a4bfb90a6 0xcc402583be964f 0x2ffe04c826497fb 0x281a600c8e503d1)))))) (q (q (q (q (q (w 0x6dc5834a0785ca 0xb040cb81e8960f 0x15dc2ca89049807 0xeae1d58590920b) (w 0x147c0bc82430285 0xa6c14980a2980b 0x30260258818980f 0x3c4076803909b1)) (q (w 0x2ef63578bbc9817 0x612591c40b1645 0xbdc0c24c0d85d6 0x1f9c0ae8860981f) (w 0x862608c1ed11a2 0x304e0338063031a 0x30563ae81110f35 0x19a4aec28312b9))) (q (q (w 0x3ca60bc1d903a6 0x198446f4c198966 0x16c445385ca9837 0x28ac2bf8a0c914f) (w 0x3076418850d1682 0x13dc383870d1525 0x170460e8469098a 0x2d0441a87ab100a)) (q (w 0x29e260ec5f11052 0x14040a186870726 0x1b1c31a867b1526 0x29e623784691176) (w 0x20a460fc1190f21 0x283c53c4c218be2 0x11a42378c211526 0x20d43d5882b100a)))) (q (q (q (w 0x18d433d85f11052 0x308444f4c239682 0x30962f888291682 0x226a613c7071611) (w 0x130c61382870b76 0x220c6118c25098a 0xba410081ff0e2e 0x2d0441a87ab100a)) (q (w 0x229a2ddc5f11052 0x20d42a4828b1682 0xb345e087f0914f 0x71c2f14c23858a) (w 0x2a4c18281430b8a 0x25c426284f70d0e 0x18d44fc867b1242 0x2014453846f08d2))) (q (q (w 0x2d0441a87ab1056 0x16ec3e18c231052 0x20cc2f8883103fa 0x130c3434c25981a) (w 0x29d61468a749853 0x71c615c5b10bc5 0x130c4ef8287184e 0x24844418971098a)) (q (w 0x1eac40289f90e2e 0x17c44148b41106a 0x7f42dd87c31846 0x20cc6128c0d1062) (w 0x16c427b85e48b77 0x4ac5334c25860e 0x84c0d987310fe2 0x307c1834c27920a))))) (q (q (q (q (w 0x2d0461186350cf6 0x143461385f11052 0x17c44148b411062 0x20ca613c5bb1066) (w 0x30742e548a7914e 0x1a1c2628a7905fa 0xb4c16a85b10286 0x19ec4908883184a)) (q (w 0x201431a89f90e2e 0x16ec5a087ab1056 0x20a42378469114e 0x229e41a88330be2) (w 0xc1a44cc2d31131 0x36c6014a799842 0x28dc2e488270a5a 0xb1416687f10b62))) (q (q (w 0x229c1ca877314f2 0x1c5c304867b1106 0x309c3e185eb0c6a 0x17c44148b41106a) (w 0x14b660685bb1066 0x16ee0d9890516b5 0xb1416b86a30ee5 0x24140eb8b5a914f)) (q (w 0x28de0d98577168a 0x168253ccc1f0611 0x2d042bf85df15ae 0x14b6287852c8bbf) (w 0x2ada56bc29f0e19 0x17b44194c03983e 0x1a22296c52d183b 0x178a610c4c50986)))) (q (q (q (w 0x16c441a4a3b9476 0x309e1c4857c984b 0x20ca616c1a503d1 0x12e44134c2f8be2) (w 0x280e2378a029863 0x300a614c4c51851 0x1fc4617882915ae 0x30bc14f889695af)) (q (w 0x229c1834c338ce2 0x20a456b8c33183e 0x152a453c831185e 0x2e6a56bc5cb08de) (w 0x1c5451d4c2f82d6 0x20d441985b11682 0x20c428682cd183a 0xc140b58918986b))) (q (q (w 0x1f0c0d98c2303ea 0x20d460f8a9315ce 0x20cc2f885ed1052 0x20ac6198c350fe2) (w 0x1a04418882f0f56 0x229c0fe852d0a22 0x9ec4ad89188d03 0x1722453cc1f060a)) (q (w 0x11bc4488c2386aa 0x89c57c8c290f22 0x1f0c3d5882b100a 0x1b0437e8221114e) (w 0x17942b2889716a6 0x1a04296882f0bc6 0x20d46018c251682 0x20cc2f685f11052))))))) (q (q (q (q (q (q (w 0x1c5461987f1059a 0x140a38ac8331682 0x1794614846f1846 0x225c36086fd0e12) (w 0x246461787c315f2 0x2a4c18281fd184a 0x2d044148c1f060e 0x307441a88330be2)) (q (w 0x20bc3d5882b100a 0x30ba453cc330a5a 0x1434601c6bd0b36 0x592612c52d105e) (w 0x30d60f481eb000a 0xb0450680db1861 0x193461a81970aca 0x18e461287c30c6a))) (q (q (w 0xa0c14585b10bfa 0x2d044148a791232 0x1eac41588330be2 0xb5c3b98c1d106a) (w 0x229c16282d305aa 0x14b43408c330e2a 0x24660d88b5a8d03 0x1bf444d86e515ad)) (q (w 0x80444b85b10c06 0x2d0441489190f86 0x7f417d88330be2 0xb5460e88350d02) (w 0x1c5445382c505a6 0x14b629687ab1056 0x14b2340c00902c5 0x6c4293452d981a)))) (q (q (q (w 0x1c5601880ec8a4f 0x18da453c4030b4d 0x2e441184919836a 0x2e460da81f695af) (w 0x13c48b4c1d933e 0x3096374856c922f 0x2c1a618c05503ed 0x307c5334b078712)) (q (w 0xb5403b8ad69867 0xc1c54985a90516 0x2574338898314f2 0x20ac1d8889713f2) (w 0x29e65a0852d0f56 0x17c44148b411865 0x29e256bc7f11066 0x20a456b8c1f0542))) (q (q (w 0x17b441a85b10be2 0x9ec3e34a799066 0x71c4d347c782d6 0xc142f18a9702fa) (w 0x260c25c84c31526 0x27e45ed86710e12 0x20ac60f85b1112e 0x20a45a0852d0f56)) (q (w 0x29e42f688350be2 0x176c4bf85de8a5b 0x177e5a088970dfa 0x50a296c52d1065) (w 0x283461485cb02fe 0x225c2ef846f0dfa 0xb4c16a82fb1136 0x7f460f85b10a5a))))) (q (q (q (q (w 0x1eac415880514f2 0x20d42f888291682 0x27ea296c8330bda 0x3034296497f80a2) (w 0x269e0d882c28a5b 0x18d2318c63114fd 0x46451e47cb8f96 0x7f447049fb89ca)) (q (w 0x161c1be857a94f3 0x131c1ea892e94ff 0x30a40a14ad78ee6 0x30d604a85f49867) (w 0x1b0a61bc01115e9 0x18e42fe46c38976 0x24d617289349873 0x153261dc22b140d))) (q (q (w 0x30f6298853506a2 0x17f461fc0cd0be9 0x30d60478c349883 0x26ba621c46f09f9) (w 0xc0a4d7c2e5033e 0x16d42d44c458ce2 0x311e36881430a22 0x7a2624c0450bfd)) (q (w 0x1d4c3c841e98332 0x22f645e81ea9897 0x15f44cf80290da9 0x313e6148af8989b) (w 0x11da628c3711441 0xfe223bc6330d66 0x143c2d643f987ea 0x314e259892e8d67)))) (q (q (q (w 0x9d20c8c1911435 0x4b40794a1b82a6 0x315e162887698ab 0x143c4fc86e70ae1) (w 0x316e0b3899098b3 0x180c62ec6e51879 0x924127827098bf 0x318e02582f098c3)) (q (w 0x2be2632c2e5112d 0xa0c3b54c679892 0x31ae25c884298d3 0x2092636c0d717ad) (w 0x13fc280846307aa 0x17ec30b80d498df 0xc3418884488c2f 0x31ce103830898e3))) (q (q (w 0x27f604c89fd0cdd 0x179263ac0551359 0xfc4774c778972 0x162e2c5857a98f3) (w 0x17f263dc2d70ee1 0x11c30b4c7d84fa 0x162e0d7858a98ff 0x1d0263cc20318f1)) (q (w 0x31be63784ff08c6 0x131c3c18bb115dd 0x10cc1344aef98de 0x3206020862c98df) (w 0x140c25c83d5102d 0x12e451f4c8389fe 0x2ea65d48788947f 0x10964c684250e95)))))) (q (q (q (q (q (w 0x1d12642c7ad0c2d 0x23621c8753011a 0x412643ca17102d 0x10f424f4c898096) (w 0x57448a4c8b8d76 0xe34022867e922b 0x12842b78411083e 0x24dc1a988b5093e)) (q (w 0x27e44978635113e 0x1e0c20fc0c90976 0x3236409885d0f72 0x215440787b5083d) (w 0x322c51a4c8f8efe 0x1112645c89f1176 0x227c51a86af0936 0xa0c3944c919176))) (q (q (w 0xe242bd4c938e82 0x325e25c8732992b 0x210264cc2d70f01 0x227264dc7810192) (w 0x1bd413b489d87aa 0x327616b8bda8deb 0x28d2645c0d11915 0x20c37a4c9f81a2)) (q (w 0xbc237ac62d0c6a 0x299c3e5860b03c2 0x328606882cd1176 0x328e28f851b0b91) (w 0xc240a9827b04ed 0x8845e14ca583da 0x1e241418a3c994f 0x2643ee4a3d8f42)))) (q (q (q (w 0x33c33f4ca9904e 0x32b60cb81ee9957 0x17842f2839314b1 0x24dc1c684a094b3) (w 0x32be25b89f9125e 0x1dca658c1ad17ad 0x20ac3d58827083e 0x22646104cb3900a)) (q (w 0x32de06887d4996b 0x3ba65cc03901dd 0x32f62688cbb80f6 0x9da65fc0790171) (w 0x263c4344cc1830e 0x330e2d88a58931f 0x27a54fc295153d 0x192c0f7409f8c2a))) (q (q (w 0x192e61a8ae68c2b 0x592662c0790179 0x99a663cae70c72 0xbac65046498c92) (w 0x332601880629943 0xdc0d7858903b5 0x48c09587209997 0x310e1e98c42999b)) (q (w 0x1e0a667c3310a69 0xa0c4124c6998d2 0xa0c5dc4cd18fb2 0xba433b4afd95fa) (w 0x11841e988a08cef 0x1eb4403822899a7 0x20441144cd59072 0x5ba114c7b710b2))))) (q (q (q (q (w 0x12e441f4187830e 0xa5466080be99af 0x13f41e884049983 0x19fa202cc431192) (w 0x1c404e4c43880e 0x276a04ec4470886 0x2a2420249db8976 0x1b0423183710972)) (q (w 0x1a6438b86ad112e 0x72c0a844058bd6 0x33660ae8bac9513 0xbba398cad70e61) (w 0x20043c187a1018e 0x1ffc0cf886685df 0x2be057819495af 0x336e3f7804b0f15))) (q (q (w 0x1d12085c10b0eed 0x324266ec1190252 0x542232c4650116 0xcc44314c9190b6) (w 0x1d44239882499bf 0x338e41d815099c3 0x1c7a672c4731001 0x33841ea874108e6)) (q (w 0x1c82673c4ff0a02 0x47608e8743024e 0x1e0a093cce50e99 0x131c3b84ce5898e) (w 0x33ae263878099d3 0x13fa676c4b919cd 0x1fa43dc4f310f6 0x33be07680f3086a)))) (q (q (q (w 0x303c5a48b4b1469 0x325c5b78c829697 0x115a641cce719da 0x3443954ced8882) (w 0x414080803f0e66 0x125e190849699e3 0x12aa177c2ef10d1 0x2ca46764cf381b2)) (q (w 0x1c443b44ced8686 0x2b0c22088ad114a 0x110629483431652 0x2eda388c52919d9) (w 0x277c43548a5828e 0x33b64b2857a976f 0x15f267ac34308ad 0x225c4ba4cf7836e))) (q (q (w 0x336c068881692eb 0x303c08281010096 0x2dc65b887f299f3 0x2f6a4bcc44f12f1) (w 0x10bc0404cfb8972 0x2845e18455017a 0x219c2d88b428103 0x27d443e87749687)) (q (w 0x33fe647883e99fb 0x14fa37ac03f0de9 0x2052680c169031e 0x225c3608aef0e62) (w 0x22842638bb08e63 0x131c5b64aef913e 0x1b0408e8aef19ce 0x1b04641411d912e)))))))) (q (q (q (q (q (q (q (w 0xd9e0c983669763 0x30120ecc1d90755 0x82c48b43ab8276 0x23612b808c922f) (w 0xac2157c2e5055d 0xb9415542b185ca 0xab617282ac8557 0x2d1a468c2e511a1)) (q (w 0x13a45b94b4789da 0x1b0e26f86c296e7 0x280a276c4ed17f9 0xba44b544e389c6) (w 0x280e10a8cca92d7 0x295a16fc24f05bd 0x14743184a578a3a 0x27f617a89fc8c63))) (q (q (w 0x24525fec8071909 0x45463c491585e6 0xace17282b2980b 0x3042272c4e50a55) (w 0xb9c4ae452b85ca 0x88e09f822292bb 0x1f2a5a4c4f11691 0xbcc32447cb85ca)) (q (w 0x2fd60a28bf48c93 0x28f25f2c4e917c9 0x137c20f4a3d830a 0x167e02a859e883f) (w 0x262a5ffc2f517fd 0xbd4514498b85ca 0x280e16d8a029453 0x164a274c4e91719)))) (q (q (q (w 0xbac4fd44e789ce 0x137e26f8a3e8b27 0x107a4fdc2f71691 0xf541dd441f821e) (w 0x2d260138b3c947f 0x2d0e4358b4310c5 0x2e3618687a31009 0x29020e7c1cf02a1)) (q (w 0x1e6a520c9371306 0x143c2734be397c6 0x3046638880489cf 0x157a5a2c1d71689) (w 0x118c3fa4c7182d6 0x457547f18fe2 0x1cd4085879495d7 0x1545dd410b999a))) (q (q (w 0x1fd4504876c98f3 0x29461948a50990b 0x316a665cb6d0eed 0x6242204c5b828e) (w 0xaba0c4cac31352 0x2342220c2d1018e 0x116c5324ccd8c9a 0x1cac01f856e94cb)) (q (w 0x1e722b7c7f30eda 0x118c3ed48d391a6 0x20023edc6651772 0x20c53747f18fe2) (w 0x1d143af89f50a1e 0x14d2537c45b1996 0x100c19485ad1396 0x1e4a4e5c45508ae))))) (q (q (q (q (w 0x1e2a673c0cb17de 0x33b4557456f8ade 0x143c4e54ced870e 0x341601681f69a07) (w 0x2e42683c1671735 0xc409a4b91809e 0x17ca09ac06900ca 0xc462a4d0989e6)) (q (w 0x226457c887698ab 0x342e44f8c211852 0x340a686c2c50575 0x2a5463b4d038142) (w 0x1445dd4a958972 0x343e06c8ad89777 0x1d143a1841f0ea9 0x1d663ac87470e9e))) (q (q (w 0x1e6c3be841f1079 0x107e3d9880d10a2 0x12563c884950f25 0x1d92659ccb30f21) (w 0x327c41e4d1181ae 0x14b2689c7fb0f36 0x116c2318d1588aa 0x28140c380649a2f)) (q (w 0x34660fe8b9a940b 0x1d14093887d16dd 0x309a68dc0830142 0x28d45cf4c27836a) (w 0x4b40764b9f8106 0x48c08c87649a3b 0x92c08487151a3f 0x125211bc2370492)))) (q (q (q (w 0x1e3a124c4630232 0x4643cd44958232 0x348606b8d1e8e2b 0x184c66983d90099) (w 0x24430085fb0d12 0xdac5cc46138006 0x299424f4b998bee 0x299645d86bb113e)) (q (w 0x2992583cb0710d1 0x22aa532ca350106 0x28d42c98a070106 0x10dc07a4d2385ca) (w 0xba4386896a9a4b 0x118c2ea889e8e1b 0x26da693c1850f22 0x26042d54b6b96d6))) (q (q (w 0x1c0422a82210806 0x116c23987450142 0x61438b889f0dee 0x11cc18589ca8b57) (w 0x227c36c86f708b6 0x34a60c2894f0e2e 0x34a42bb85951839 0x1e6c68485ab0362)) (q (w 0x349c2ea85958a26 0xb045a885e88b57 0x16b22f4c1b70586 0x180460ec13f0282) (w 0x25c048832f0d12 0x349e20587870f46 0x118c2964d298d5e 0x34ac1758a169a57)))))) (q (q (q (q (q (w 0x28243ba4d2b8b56 0x209c23185ab05d6 0x1dc3e44d2d9a56 0x17242d485a70a8e) (w 0x29cc54984c30b62 0x19c437e86f70dce 0x143c38b89f9113e 0xa8412b883f112e)) (q (w 0xbac41e8839100e 0x1c2a3e4c82708c6 0x1a8c2bf82c50b62 0x34b43e481b70aee) (w 0x16ac2898d2b05d6 0x11cc68187588e17 0x1bdc5ba889f08b6 0x1c5c20f8c8f0db2))) (q (q (w 0x1dfa20fc9490026 0x3243a1877d1a06 0x227c532845b08e6 0x1c5c36c86f716ea) (w 0x342428985e905d6 0xb023acc70b0b56 0xb842b881df18ae 0xf2c1e4832906d6)) (q (w 0x1df628789f90dce 0x80c386827b0de9 0x1f264a48a168deb 0xfbc413cb850ef9) (w 0x1c7c01d8ce118af 0x20c050862d13f6 0x1bdc36c850f1396 0x323e37a845b0e2e)))) (q (q (q (w 0x203c66b8cc3125d 0x225c3848c8f10aa 0x203e237846908e6 0x10bc16d842b01e9) (w 0x115454f8bcd0832 0xc4050812d0e02 0x203c42988750e76 0x4c3e4845b0dea)) (q (w 0x16ac68484f31292 0x2c0a3e4c7590e16 0x8340a84c8f809e 0x7ec0fb81671987) (w 0x284316875b0076 0x31d46614d038106 0xc7c192834712b2 0x340c22a84570832))) (q (q (w 0xbac50b845b08e6 0x2f6438585ab1a12 0x1f263ac87c90362 0x164c681c5c509bd) (w 0x1d6435182c5142e 0x6dc48281f71292 0x16ac3e48513133e 0x272c19d89b68eb3)) (q (w 0x20f440b89fb0106 0xcec0288c568677 0x34242f48cff0a1e 0x1c5c37b86d90a26) (w 0xbac41e86f50e66 0xf3c02888268bd3 0x203c28788a10676 0x1bdc36c8d09107e))))) (q (q (q (q (w 0xbac37a87330e2e 0x16ac3858759107a 0x15fc1628c2a8677 0xcec0db85770d46) (w 0x1c2c44b87090bd2 0x1d6428985ab05d6 0x1dd44b08c9c8677 0x1a9c26184128bd3)) (q (w 0x8c4162865717b6 0xec411080770576 0x1c5c37b82a10b52 0x24140fb44138b62) (w 0x143c41f86a7933e 0x225c3388a930826 0x1f140d882eb04ae 0x10e42d585130676))) (q (q (w 0xcee3ac883d0e16 0x342a209c40b0d65 0x2a4c2e4828b0a8e 0x1c5c44185b113be) (w 0x1e3a2d5c8970ce2 0x2c72359c6f31a4e 0x1c2e23986f39a36 0x1e1c3acc0831639)) (q (w 0x14b423188bb0d5e 0x182c3858a168f93 0xcec60687c91176 0x1acc19489388e17) (w 0xbc23e4c79d05c2 0x34a445d46138c26 0x12dc25a87170dee 0x2e140fd480f913e)))) (q (q (q (w 0x1f24359815300aa 0x1bdc45d86af101e 0x227c25b84b50e2e 0x184c3fd46b3879e) (w 0x1e1c359879b0f66 0x12d425b8b8d1946 0x228430586af1106 0x77445d8717113e)) (q (w 0x1c1a309c52d08c6 0xf3c11c892f096e 0x7dc0d48b8502a2 0x164c18481fd0386) (w 0x504189894f0b8e 0x1c5c36c85350a66 0x15423488970ce2 0x1ace1458c728b8f))) (q (q (w 0xb1c3088603009a 0xc41686890592 0x3441788caf1a46 0x21443fd879b1a26) (w 0xc942e387b3101a 0xca41d7815302ce 0x115c5b58aa30832 0x11a42378d1b08aa)) (q (w 0x19c450b845b08e6 0x77445d88970c16 0x1c2c19d8c0d0c26 0x14b42318a0a809b) (w 0xf242cb85788b8f 0x165e0da838700aa 0x285c09382cd19f5 0x171c2cb8b6b0142))))))) (q (q (q (q (q (q (w 0x144c606870b009a 0x1e9a026c33b1a12 0x171e09e813f0566 0x1a9a308c2111a0d) (w 0x116c4e54613836a 0x2a5417c8b768d4f 0x1c1a17cc5b10972 0x2a4c2e485e3038e)) (q (w 0x130c2d882cd14ce 0x225c38486fd0ce2 0xb94450889f0722 0x20f43d688070e17) (w 0x1f2629684630fe6 0x203e108816703e9 0x2a4c5ed846f189d 0x19c416685ab14ce))) (q (q (w 0x3352413c2e5112e 0x11a423784c50516 0x2f6c18285e3038e 0xb34533870b1526) (w 0x19c43d688070b62 0x20f417288970e12 0x13619d804d0fe6 0x16aa19dc02d1679)) (q (w 0x1114608882f0f56 0x1eae37b89888e17 0xb416182210e2e 0x12cc25684af0806) (w 0x7f443b482f913e 0x1514574490583ee 0x134606882e9273 0xcee19d82c0905f)))) (q (q (q (w 0x88425884031311 0x1bdc16082bf005a 0xb0a505c04d0e2e 0x12bc201802d1492) (w 0x1c242f284b3095a 0x171444b87170dee 0x19c450582c5060a 0x20bc0268949112e)) (q (w 0x12cc2d8821c8b8b 0x9c25884af0806 0x6c41618221120a 0x171425382c5181a) (w 0x1d64385421d809a 0x1bf465188bb0d5e 0x171620188d7112e 0xa3453a85dd1135))) (q (q (w 0x177644b8671113e 0x1d743a78747104d 0x328c05085dd0e9a 0x171458e88970dfa) (w 0x171610e88d911ae 0x1fec55b8a93189d 0x171425645dd8f66 0x87446c889f0966)) (q (w 0x2c843fe45c5809a 0x16c42f282cd0ff6 0x12bc20184b30e17 0x1bdc44b87090962) (w 0x209c3fe47478e2e 0x4fc18985190a1e 0x17723aec9890b4e 0x169c3ae83130a32))))) (q (q (q (q (w 0x19c423785b10e16 0x1c5c37b88970e12 0x2f6c16681268bbb 0x12b468b84b30142) (w 0x118c29685dd0806 0x12cc3848b368e17 0x225c2ba84af0afe 0x144c2e2870b0712)) (q (w 0x13410e88d911ae 0xf2420a89928b8b 0x10451f470b8bee 0x299c3c587ef0e56) (w 0xe1458181f703fa 0x1d761b58027005a 0x303428986130e8d 0x303445d869b0eba))) (q (q (w 0x3424026821d0b8a 0x143c2e083b0809b 0x49c43a875f14de 0x1b6445d860b09e6) (w 0xf12093c4730e2e 0x2e7c22a421d9326 0x116c23184731966 0x25245ba8013113e)) (q (w 0x17a22e0c0c301ae 0x2dd420d8595083e 0x13cc06b85c11292 0x16ac41e441f809a) (w 0x1bf450b8ca3100e 0x1bcc29645ab912e 0x182c2d5846308e6 0x236446b85c71176)))) (q (q (q (w 0x107e02680c3083e 0x16ae2fb8c0d15dd 0x1b1c2d58b130b29 0x35c6478b7509fe) (w 0x13401580230052 0x25122d5cd09083e 0x17062318773181a 0x1d5466582eb11f9)) (q (w 0x170422a85950142 0x35c5ab8b7503fa 0x107c02684f30052 0x16ae2d5847308b6) (w 0x2dd42798a650bd1 0x35c5ba8595181a 0x13406185ab0836 0x1f2417c8a168b2b))) (q (q (w 0xbe43f945ab8b2a 0x285c3c942f985ca 0x1b2c45a82f90202 0x2dac04180a11906) (w 0x165406185ab0b3e 0x134014841f191e 0x21c45d842f99a12 0x167c5b58d1b0142)) (q (w 0xbe423184730a5a 0x107c0268029191e 0x1dfa17cc5951a12 0xb343e5819f1412) (w 0x26f220fc4f3190a 0x323c4508aef079e 0x364606841f11ae 0x107e06e80c30052)))))) (q (q (q (q (q (w 0x4dc0fe8aa70101 0x177446b8c8f16ae 0x19c468b8403024e 0x116c0618897173e) (w 0x13cc231852d08e6 0x107c06c8c0d0052 0x13468482f901ba 0x13602685131336)) (q (w 0x49e01580230bed 0xac0118029117d 0x1e74202878e826f 0x92407c87930f0a) (w 0x1e74274878e8493 0x4643c985d505f3 0x328c4fc89370492 0x92660f88970dfa))) (q (q (w 0x18c01780111489 0x9241f78b8500a2 0x337446a8d1f0062 0x307a124c10909e6) (w 0x2524124440588c6 0x92602684051a12 0x1e4c3cd871b0f1d 0xb3426f44058232)) (q (w 0x4643c9878b1302 0x118c5dd8404883f 0x13cc46a8249183e 0x2e1a124c04d1292) (w 0x101627988d50232 0x2f64148823704e9 0x1440338a05080a 0x2dac01883ef170a)))) (q (q (q (w 0x347c27988d50212 0x34241248cdd0142 0x348420f4249809a 0x92602682491292) (w 0x2b6213ac3ef1581 0x1016242888906fe 0x101454f8cb102a1 0x101605087010466)) (q (w 0x2e3c16284b317b5 0x1e6420284170676 0xc465e89490232 0x42466e84f311aa) (w 0xfbc37f44059a3e 0x16560508700883f 0xca4198841f0f1d 0xc042d185cc883f))) (q (q (w 0xc0af81ed0a6a 0x107c2238443013a 0x4643c2878d08c6 0x2742ca852c813b) (w 0x1bf435686d90c9a 0x1e2c63287170c6a 0x95c20282370232 0x2a427988d51a12)) (q (w 0x2524009871519ba 0x347c06c804d0492 0x2efa04ec04d0492 0x2efc3c742378a1e) (w 0x4643c9879d129e 0x30341f789f90dce 0x13c5c8819700ce 0x347c0848c8f0062))))) (q (q (q (q (w 0x13cc46a82130e2a 0x926684804d013a 0x2fca202c1190f31 0x25bc65e80670022) (w 0x84c6478031009e 0x16561f783ca883f 0x235468f8405083d 0x34240848cdd09e6)) (q (w 0x364026809d0492 0x13602682491a3e 0x9264008b390fa5 0x16522d1c40f1885) (w 0x1124412803b0652 0x22ec35789fb0c5a 0x18c1af8a448b57 0xfbc02885f70796))) (q (q (w 0xdb422e882c8b83 0x2094276871b19a6 0x24404b85f50b82 0x11943b1812d0b56) (w 0x204c3dc88350816 0xc445d869b10ba 0x3222232c865191a 0x16ae4128b6b0106)) (q (w 0x9d45c2877d10d1 0x11942d583ef00a2 0x210c68486f50e82 0x22ec30587a10232) (w 0x11960268c0d10ca 0x210c2328ca11001 0x1343e987a10232 0xe14276882488cb)))) (q (q (q (w 0x13b641a8b3d06d6 0x2c1a2d5c3ef12fd 0x100c11085ad0a1e 0x322404189b70e02) (w 0x1d0427685ab104a 0x22ec34d860b0dea 0x21943e987170dee 0x20943ac8c8889db)) (q (w 0x13b412487410b56 0x22ec44b860b0ce2 0x1e8408c8c0d1a12 0x926232804d0fa6) (w 0x83443b8bcd1a19 0x184442f895903fa 0x227441244658362 0x6c4647874108ca))) (q (q (w 0x20d2276c8430232 0xca417045c19732 0x2a8c596815308b2 0x1b6437b85c11396) (w 0x22ec38b80830d76 0x154434850f193e 0x144c432885f0b2e 0x21a22cbc80101a2)) (q (w 0x323c5c88197046e 0x1b9c51887410426 0x209445d89f90c16 0x13b440080d10b2e) (w 0x46460688651086 0x13468482490f42 0x2bbc05086a689db 0x2f5c647811d0e62)))))))))) (q (q (q (q (w 0x184442f81b108ca 0x1c5c37b86d90a1e 0x12aa08ecc2710d2 0xf2438583cf18a6) (w 0x1b7a232c38500aa 0xb8461e8335187e 0x7f40be8b9b02a6 0xb3453385931a46)) (q (w 0x4744008465104a 0x21a428787170db2 0x1ee428984ed184e 0x3034432885f1026) (w 0x92402687a10232 0x22ac157411d9a12 0x92633c866b060a 0x208a232c1110ea1))) (q (q (w 0x1db2276c79f09e2 0x13ac3cf44f185ae 0x13bc3cf44eb9082 0x37459e44ef9066) (w 0x170647984a88b2f 0x2b7a2e2c85b064d 0xe7c559447f88fe 0x37425745c78642)) (q (w 0xe1457145dd86fe 0xa7c2f884ee8bd3 0x1a9e20a890c8c27 0x27aa0c8c1911149) (w 0x17c427646f38806 0x19a449a44ed853e 0x1bd62f484ec8cd3 0x1bfe14f885b1391)))) (w 0x170420a885b1219 0x1bd41ef83eb0dfe 0x1efc29f09da 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(9,95663820357678),(33,113259361722383),(38,9150620989087667724382),(64,65289927187904618030137497),(70,83568722632727),(78,74961887142635312666910814),(79,118477903405421912725274630),(87,574459795310133834048288792727),(98,129207382007995),(101,85768014356507),(113,212523165492200682788326650029407069528578917757329434),(116,14832607381),(133,123155772473377),(142,9150620989089882316894),(144,1396148323836420134),(147,126458200187035),(154,67707520536671003989885064),(155,132506923163803),(161,14905419600110310195234),(172,13208413748962376736809),(177,10847144907794660253702),(178,10847144912192706764806),(189,18582440459704435528977436283599142865812866253016349180289096),(194,516126),(195,126455515504777),(196,9150666051479267893455),(200,1040455771220271273),(208,1342104577880981547),(209,1342130966160048171),(210,1342130966965354539),(211,2039838),(213,1058442681200779430),(226,100062068129825),(231,1067478468093370536),(236,16108069005),(244,91276187042908412123127846),(248,100067437764751),(269,131953275027600),(270,8892357580805170086086),(273,247607957310063223078939590662),(276,72538648572195291275821096),(280,11289668611578937106450),(283,13355924651156800397354),(288,1013428126947156118),(292,1059731987518835362877464117274),(296,544757696257672149703024877708),(297,16443482301),(298,73751338014049648795418772),(308,1103498469489172659),(314,132506923425937),(327,2434136757675242939008448914014232),(335,1835103),(341,11584825526706189451290),(342,1414163272303001642),(343,1414163272303001626),(344,1414163272302936090),(345,423370803921633306),(367,103916131229846),(368,3948067154217207840806),(374,1396148323769171990),(375,94909827478753528008081455),(376,10551947470165694996494),(380,104580717400684026562592794),(389,968374535332282392),(397,14794739153262386675778),(411,12027664488512367419398),(412,12027736546106405347334),(413,986405978756309146),(415,1121523315976560841),(420,128108541427911),(434,131957033476281),(435,15637610633),(436,70124486732194071539032209),(439,13355929156954645700650),(441,32040223946947669793529928),(442,1486246157188956235),(444,1022431478515605702),(458,3579091737047298605085),(469,1819518574713471015),(472,522471439153643582),(480,8523377666084021330070),(481,103915862720668),(495,120960977657951),(497,1026937277300465809),(499,103915862761628),(508,1085492868750647441),(514,15368724513),(521,13651072556336153288754),(526,120960977297562),(527,4888625281333112410565649596883089),(530,136351656902713),(534,16443400372),(544,1414162721943052317),(562,927825091356794911),(571,2434136767347830231678982132613144),(575,1013429777355890889),(580,1026944424662892697),(584,1117015867454570701),(585,1117015867454570648),(586,113256207859745),(587,9150593986187239162008),(595,103366643802266),(612,2028478672963555933725056765018140),(621,121510666248348),(622,1008927826727501980),(623,522470889196339260),(624,119861197455510),(625,12987052816778052313120),(626,240188175866973202366140203030),(627,32342566113846465032241174),(628,12765628834750780792858),(629,16107913311),(630,1687647),(631,16107880543),(632,102265050865722),(636,127008761258150),(637,102816552403098),(648,194620672491619),(649,1884387),(650,1917155),(659,102816284008621),(661,747786514375139103323181146126),(662,1753174),(677,1621353597059530792),(678,1621361843598065704),(679,62476170260686008290953803965177364546),(685,616567892894588971334980010152),(686,1117020816129196200),(687,9150666051479267508390),(689,111613048217754),(695,5801308944722312811832458984415264),(706,1639370194860736556),(709,1058458625931436205),(710,8892375592454766067885),(711,131957302051020),(712,131957301805228),(713,53330340937759),(714,1085481322938507406),(715,120410886193339),(716,10551929453568162258958),(719,132505044115611),(721,247614305056154502558688493574),(725,132505849684113),(733,1058470169864003759),(734,10551974489564368805902),(738,131955624083656),(739,1067474072664457421),(746,119853277749278),(750,120960977576123),(751,4888496505947908896461906078269472),(756,120960977600719),(757,28454928446),(762,1751936541212688390),(763,1035945575932575886),(764,1769950939722170374),(765,1787965338231652358),(766,14315123789751604543522),(767,1823994135250616326),(768,1842008533760098310),(769,15089887040847405711394),(770,36573585135081780601651232),(771,3449143),(772,3481903),(773,3514655),(774,3547451),(775,18740564079058765050282010),(776,132503433502889),(777,1753183),(778,3468267134875634810894),(779,222849156487367541195838472198),(781,3318043),(782,3350811),(783,3416349),(784,3514653),(785,3121439),(788,232747236229651964539936358414),(789,1117015865104793657),(790,3468267126628559273998),(791,14499591230488700059682),(792,32947139636544433371283490),(793,14499591248083033849922),(794,28991799358),(795,113811198918822),(796,3186983),(799,3186987),(802,3350827),(803,2213825487468602064910),(804,16624574905800796888285198),(805,2028404385075001414378051304939543),(806,3547439),(808,247603725700719154157431570448),(809,3186995),(812,3350835),(813,2629943),(814,3039543),(815,13960339654),(816,3547447),(817,614054529363309102598229131288),(818,963869287847886934),(819,3416379),(820,1670868451063160858),(822,8412701700842472407194),(823,10551929453568162258970),(827,2213825487468333629454),(829,3547457),(830,3468267139824309649430),(831,247613398103517356855681761286),(832,10847144907794660253719),(833,129207382007965),(834,3187015),(835,14942313105852063088706),(836,15052993570294320398402),(837,3252579),(839,252563344724350999822212415494),(840,114363102478481),(841,1855517135095595040),(842,3318091),(843,3383631),(844,3481935),(845,3514703),(848,3285329),(849,129205234262173),(851,68917073739273562312286415),(852,3383639),(853,3394610784962370650134),(854,3449175),(855,3514711),(857,11806461176816637050897),(858,3383643),(859,2842911),(860,492728548786953075409384194062),(861,3514715),(862,1044962122311065775),(863,15839551643),(865,12765583798204147130397),(866,3088737),(867,3514721),(868,29319698108430187871027217),(870,396364600662482975),(871,124829265653040831970082903),(874,8412701699742960402574),(875,175933739196448),(876,3449191),(877,3481959),(878,1035927981598662798),(883,3416427),(884,3481963),(886,208914994790459),(887,225331384312137681361747558431),(888,103915594293390),(889,14765744211),(890,120960977600607),(891,3449203),(892,114363102445713),(893,11806195462790361382941),(896,1035928531555958934),(897,132503365746742),(898,16617155289764583561958767352223170594),(899,2454431560583041301546289728946210),(902,423369154452783121),(904,74962256293718162583183510),(905,3383667),(906,126450683093025),(907,28186492990),(908,8486488679886492393677),(909,3800439155134609088574),(910,1067478470241165512),(915,14020070482157679116345),(932,299616551934922590019721297952),(937,963870386016215063),(940,1035930181158944791),(948,1040451375187288265),(963,1540281106246066198),(977,1540281106246066246),(981,231455318491186),(990,75264635327071961598066839),(992,4464508416693807546400),(995,1040432130981044275),(997,423371354281426970),(1005,74961665921321318558793817),(1016,9150593984536695742522),(1031,1085468127255675049),(1046,14315123807345938333762),(1078,125359158403281),(1079,113813011112078),(1080,3383583),(1081,2629919),(1083,423372453860212768),(1084,1292567181942718496),(1085,871584749912845576394383261728),(1086,10551947470165694996502),(1087,1058459725644046478),(1088,28411823012470417455759374),(1089,3449209),(1090,1697891148406128672),(1091,8264979067335235330075),(1092,1026940026482163865),(1093,3383599),(1094,12215238719),(1095,299616551934922587820161171488),(1096,1585320401054597151),(1097,8486484160886587252763),(1098,8296213655892576266989453028089870),(1099,27716730942),(1100,1842027227269890082),(1101,4464634535077439062072),(1103,3579091739248066805792),(1104,3579091737048506679328),(1105,15839617254),(1106,1040433780853498025),(1107,203423812059234),(1108,1058466873409683663),(1110,74962256293719262832951494),(1111,8523422700980246069390),(1112,8412692695292820635790),(1113,1026937277166215368),(1114,3547423),(1115,1058448728514674830),(1116,91277699689437103546294314),(1117,28723363902),(1118,10588710347877613125646),(1120,131951864815675),(1121,792347517355601882278124781600),(1122,101167351095319),(1123,108205613165563492789141574),(1124,3948017612972844769342),(1125,1121496924475826326),(1126,120960977592518),(1127,1711431637256339501),(1128,11142315338119512449038),(1129,91282533294896190184472590),(1130,15033565217),(1133,7637848342013284106256),(1134,8043712770668483002454),(1135,1396182408629731366),(1136,175925820325936),(1137,118211527385238),(1138,2028404386888390116774549011972102),(1139,2028456387322359838346025126608914),(1140,2629947),(1141,3578934093467349237791),(1142,1693419988130242616),(1143,28411970586423007132172302),(1144,32644576221327636767703069),(1146,1441184870067208224),(1147,2892097),(1148,118761684885527),(1149,3121473),(1150,4464521927491884154909),(1151,2892123),(1152,2580767),(1153,86322065391674),(1155,14564376787),(1156,8412728729038447321295),(1157,1040449725382910154),(1158,1026944424327389391),(1159,1445722008624758840),(1160,2810143),(1161,2547999),(1162,3800452647788931833870),(1163,11745468561),(1164,129206509232294),(1165,1040432131183337622),(1166,229255959691314),(1167,9150593984536427307062),(1168,3416445),(1169,96218677297307),(1170,16174022686),(1171,120960977592474),(1172,1491007),(1173,12617998514),(1174,1008872843763195991),(1175,3579091739247529934880),(1176,240188780772721977534689181728),(1177,1062978718233223343),(1178,1414163272303042586),(1179,3416411),(1180,1085481871217631337),(1181,102816552444058),(1182,1040432130981970062),(1183,1040443126635159694),(1184,7896143326083057901743),(1185,1035947767908458579),(1186,423372453054775325),(1187,118210788769875),(1189,69823878784448976383066262),(1190,1040432681274695830),(1191,128649773473822),(1192,1053965465020031072),(1193,968388282986971311),(1194,1040455772025569454),(1195,8265123215508995563547),(1197,1040432681274720431),(1198,544987235649716256),(1199,1058448728716075162),(1200,123159933321309),(1201,129206173802669),(1202,131957301846188),(1203,1080987070167130256),(1204,120960977649876),(1205,1441182670238515217),(1206,120410080493651),(1207,792727553399988360),(1208,208915330203708),(1209,4280058990355221512224),(1210,4464580491881910616120),(1211,102816753819802),(1212,119310837670039),(1213,247607957051759260403119570950),(1214,2170465435547780508135207559380998),(1216,16643956766),(1217,3416435),(1218,91277847263391892178780174),(1219,1117021357562339383),(1220,203417771982898),(1221,1396148323836420118),(1222,136349642858551),(1223,9150639005139001606187),(1224,837770698043064486),(1225,1085492868750647503),(1226,1062978719844098255),(1227,13208332681418425950255),(1228,6862891406993494630427),(1229,15772434587),(1230,1058466322848465038),(1231,15772434575),(1232,1441184319573041169),(1233,8892339564757392293904),(1234,131957301944492),(1235,102816284008602),(1236,1040455773166624934),(1237,8523422700980582056135),(1238,96218677321870),(1239,3948026603128125538351),(1240,554653358258817627955743113248),(1241,131951059410991),(1242,131953073455153),(1243,1035946125889749142),(1244,1013428127551529110),(1245,1040449725315760270),(1246,13960339611),(1247,8412728729038447386839),(1248,8412710711340798935190),(1249,968388282987135177),(1250,120410617782426),(1251,1080963428250878096),(1252,1026944424662982860),(1254,1026944424931451080),(1255,15680011712221449371662),(1256,1058466322915647686),(1257,6715263390866586460175),(1258,6715398548333900587023),(1259,1080957378722119729),(1260,15235342503),(1261,104576031436796394391986205),(1262,28411933701941508876410894),(1263,544987237864423480),(1264,3468402267056396288026),(1265,193138595101796551330933891078),(1266,436899197137535038),(1267,2028466290842674116885172300431366),(1268,127007620407462),(1269,14765744338),(1270,1441185969377378333),(1271,36574286084318489246892064),(1272,916185040805901156987932467227),(1273,136351656615990),(1274,86441664356061815668711446),(1275,1040449725517127830),(1276,27918057534),(1277,355810211233259542),(1278,26296202859679909463449626),(1279,7453250304037310570638),(1280,1085494518957400233),(1281,8892389092256384262289),(1283,423371354281492506),(1284,3579091737047298474013),(1286,522476936711864382),(1287,16617317571325240029249762260622311458),(1288,15975159621249294188566),(1289,8486475169637500305608),(1290,8486466158589753508040),(1291,436899197540089888),(1292,824256049930616982),(1293,828762948696719399),(1294,8560329705974331457736),(1295,1080992019110232231),(1296,12765561280205473407007),(1297,8670983144970466771151),(1298,132505044336785),(1299,120410617757883),(1300,11437373169657520209951),(1301,15839617250),(1302,1693481561117065304),(1303,1040450275608510671),(1304,86441110967250403264249873),(1305,120960976576539),(1306,3468267126628559306774),(1307,1080993118353318063),(1308,1950092727538876448),(1309,1711497066184605756),(1310,9150404767373192331294),(1311,100948885029553636389298190),(1312,126034796821387035429003346),(1313,981903480452710550),(1315,1711418441506193459),(1317,118761685434439),(1318,1080993118353596618),(1319,1080993118353457354),(1320,118761684787223),(1321,16617195862012337906097615151594356742),(1322,2028466291749552967052931537059858),(1323,32947139672586426409041964),(1324,7707602883516972952303497768403010),(1325,259998239548003133278107533346),(1326,123615100291544634567647238),(1327,113812742299790),(1328,203421664575586),(1329,120960977551387),(1331,51681006321696),(1332,1558295504352436253),(1333,127558852821031),(1334,113652309244507546731610184),(1336,1026942225773822109),(1337,1630361895557636173),(1339,990912328907743437),(1340,175933739196472),(1341,981903480452710598),(1342,262473513392659557448776220706),(1343,1085496717511073962),(1344,1026942225639629000),(1345,1085494518957662409),(1346,14353233284986947026994),(1347,13318999609771288756258),(1348,1026919682966642856),(1349,972895730301067417),(1350,1044962121573015718),(1351,1378133375638200343),(1352,12322848430735546228806),(1353,1441218405373222944),(1355,111838108835818465202454612),(1356,1085496717980950733),(1357,35062427860563494133268512),(1358,120960977551517),(1359,65288746528717261354746001),(1360,8560329705972183711912),(1361,102266863665302),(1362,1121523315238314134),(1364,1540278906014392339),(1365,1121521666105204940),(1366,14020966698481713848352),(1367,129206576603278),(1368,1121521666105114777),(1370,1441185969578901536),(1371,175925820260384),(1372,130306826453197),(1373,8523413693780991590574),(1374,120410079993883),(1375,1080992019110232241),(1377,1044962122311327951),(1378,8486479672687237652682),(1379,1058466323519676623),(1380,1058460275534569670),(1381,114363102486726),(1382,1085485721589465289),(1383,1612347497450889286),(1384,113813011087505),(1385,129206509420689),(1386,127008023118031),(1387,1080992565912002603),(1388,8412701696994047139994),(1389,203416228257845),(1390,6937391252185562137352696987500616),(1392,129207784571087),(1394,1058472920455176334),(1395,14315123789751940145186),(1397,163425616602537183590800834566),(1398,1630397080533745738),(1400,544759813907237043329574289551),(1401,122407096840658888262115334),(1402,1026944424931295389),(1403,1441184319908610073),(1404,14905419600110645796898),(1405,102816485294234),(1406,9150404814659709632569),(1407,16711598134),(1408,208915330203707),(1410,1058449279075868826),(1412,206716307046488),(1413,1085496714558021774),(1414,113813011087535),(1415,1035927981598785678),(1416,1085463728604979342),(1417,28723388447),(1418,1085497266527871025),(1419,203423811911730),(1420,16711942240),(1421,8412701705241055846598),(1422,1035930181158944918),(1423,255045873673483133110347685906),(1425,13651113082135461191735),(1426,11031603344631304355874),(1427,3468267135425726201894),(1428,125908511481958),(1429,15235408075),(1430,8412692696942356586638),(1431,3652689537967054798854),(1432,8855495625552529277082),(1433,8855495625550381531290),(1434,206716307046456),(1436,1441184319505956881),(1437,120410886193306),(1439,12685099187),(1440,1974367),(1441,13651707639209756770354),(1442,8855504637700055998634),(1443,12322888959833724805134),(1444,986405978688929935),(1445,510087516991996268718086938646),(1446,131953878859803),(1447,8264843959344266731547),(1448,1085496717980573866),(1449,51681006338090),(1450,19949416053143706691321862),(1451,96768768688283),(1452,6936818044912748806298),(1453,846779546095444138),(1454,120406858768467),(1455,98967590600734),(1456,1040455773099507878),(1457,8375664084311025746090),(1458,101716571013289),(1459,842269349196808334),(1460,1080977166776803345),(1461,1035947775492735126),(1462,9150287705671201398812),(1463,9150566928848098377817),(1464,8265123232005697019962),(1465,12322906976431257542726),(1466,119857237205085),(1468,1035927977034801206),(1469,127008760971369),(1470,100066027626524),(1471,1058470170803527855),(1472,102816149790865),(1473,1026944424327389329),(1474,13960339627),(1476,3948013103325701980174),(1477,96768768688143),(1479,990912328639144093),(1480,129204428857489),(1481,1013423729169260689),(1482,684613670324084766),(1483,1080981022584717456),(1485,11812593830),(1486,16443457747),(1488,1085491219280551951),(1489,846820508149031752095234646038),(1490,1008921775722152029),(1491,65288783476248604570755208),(1492,927841582420713487),(1493,69823878640316744065187990),(1494,1612347497450889254),(1495,8670996655768945770638),(1497,851282596503937190),(1498,11812593819),(1499,9150665976153459114040),(1500,1116991675178483832),(1501,1058472370632253585),(1502,129665559276916373820473366),(1503,13355924648408021327914),(1504,1058449279075877039),(1505,968375087236792473),(1506,1666395640378908759),(1507,8412728729038313152669),(1508,1116991675178483829),(1509,124806650757288),(1510,8412557571359201657000),(1511,111613048217770),(1512,123615100178952994213257234),(1513,990912328102273181),(1514,103366643761295),(1515,68915671624569631903293594),(1517,544987238132858940),(1518,846779546028294310),(1519,1040432130981970075),(1520,13651576987533643063346),(1521,1035941169831927838),(1522,3357663246472329019406),(1523,66801232180508277658476742),(1524,176479737184316),(1525,927840490828922958),(1526,8486430115490425069607),(1527,981870484633411611),(1528,8265123242997524987979),(1530,1035927981665935533),(1531,96768767647783),(1532,8633913996085943459883),(1533,1035926881885814886),(1534,65889777844154731103141894),(1535,11437373169657520111647),(1536,27586958531725566733702461551460960173513735553030),(1537,1085494518957400239),(1538,3468258127675641741329),(1539,136901614280855),(1540,8265069139324829949967),(1541,4543799557155107736773363735101585),(1542,63),(1543,516143),(1545,594274089419844137426158207116),(1546,126454038577185),(1547,8744693534779314937998),(1548,6936696433977169379421),(1549,1950125162796302374),(1550,24830951459),(1552,15052993577442286829634),(1553,13872496542762075299913),(1554,1914089222441812010),(1555,129207784661167),(1556,14942313113000029519938),(1558,6126025544605040431963892701560870),(1559,127005875372207),(1560,113811266068650),(1561,2028481148842970340620963707944994),(1562,14351864157160289329175),(1563,68917073748248871836983433),(1564,10884029392041627942946),(1565,423371354281533466),(1566,108816532174561988472799270),(1567,117570471193471488694116358),(1568,16616688732437931716369072554770653190),(1570,1855517135364096048),(1571,67133518578305132504567109716080394274),(1572,122406174417886809864421391),(1573,963870386016665623),(1574,8670996659618042208458),(1576,104576031414278396255363103),(1578,8117414155484147163281),(1580,3948067154217476276266),(1581,837770698043023529),(1582,123323642009937538569273382),(1583,59485386955573298366970991795922845730),(1584,103916131229862),(1585,86441553765684210439553055),(1586,27716730939),(1587,2028404384168196360188290884845583),(1588,1116992773615460380),(1589,1117012562409168989),(1590,8412557571358597644445),(1591,1103503417291497651),(1592,74962256293718160435437736),(1594,113811198918825),(1595,1711431636585504828),(1596,1058472370632253615),(1597,113260167282749),(1598,117269494108169190139822114),(1599,14955417426364607916704153666395979791),(1600,28412671625748202878320657),(1603,65894057664453205958311968),(1604,708130115142863273691581767702),(1605,1967626492090249233019706968113183),(1607,132502896590993),(1608,131953476337832),(1609,1116992772810154000),(1610,129758144454826),(1611,981863890114289680),(1612,16107405373),(1613,1080983767805583387),(1615,28413114347620815381717014),(1616,3468397745862233817119),(1617,206716307021912),(1618,6491118844266153455190125421264910),(1619,968375087236587571),(1620,8043744286519219970071),(1621,16617195854582279560451134474103775238),(1622,11142603570144864419854),(1623,29319919523410516331724826),(1626,247617327739620402908436430882),(1627,6863008500583537827867),(1628,66498483964537087903039633),(1629,66498779112442267255906444),(1630,66196547657538609962229900),(1631,55617266144289887205113992),(1632,7969817691493806317718),(1633,8892357563210970554536),(1634,65288783476248604570755222),(1635,16949685320931284633034605010952142854),(1636,7674566196924947480712),(1638,15975362285431414972430),(1639,13208332681419566997542),(1640,1117005969499996217),(1643,1053962166686457949),(1644,13208350699117684908079),(1645,927843781712404495),(1646,10201341985),(1647,1080990360245231687),(1648,9150512885652569923662),(1649,981883686357368922),(1650,1116978477548707933),(1651,119857236893723),(1652,927827291655610446),(1653,131951865110621),(1654,8855495615104014434446),(1655,56826155070416369027842188),(1656,47524322875161557932398246693529968662),(1657,990912328639266973),(1658,1040450275608486038),(1659,129207784521915),(1660,5801308950768048489361797980348438),(1662,708167594684214036332414230550),(1664,1040455771018895529),(1665,36573585121569330707267641),(1666,111612242813070),(1668,16644964449),(1671,1026941125121343645),(1672,102814739316764),(1674,118761349890134),(1675,945838393240854617),(1676,11745411121),(1678,56825306493165181198278796),(1679,10469777441),(1682,74054823978158554413744268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501434,get4 s2501434 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501434 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ba2e0c3850b2d 0x13b414f86f507d6 0x2d0427543df87be 0x312a1efc3df09d7) (w 0xcf42e2408d811a 0x13342f8850517ce 0xf7c276829f0996 0xa7c28383de8997)) (q (w 0xa7e27586130996 0x2a5a1efc15d11bd 0x89446f44cb8a22 0x1fa41ef8862899b) (w 0x13ae19e865e87bf 0x2c3a1efc3df0fa1 0x144c4cd44ed8362 0x171614f889689df))) (q (q (w 0x184e08a810d0e41 0x212a24ac4951031 0x4ac39e46f58232 0x1c2e1728ab48dff) (w 0x1e72398c1190f25 0x4343ba47478dea 0x4443a1475d8f26 0x2104628879e8e87)) (q (w 0xc7418f84d88ebf 0x1bfe37f884a8ee7 0x227c2c989210e4d 0x1852393c29f13f2) (w 0x20da30ac29f02ba 0x4343a147318e62 0x1df63848c768e87 0x1cba3afc75f10cd)))) (q (q (q (w 0x1e523e4c78f022a 0x1f4668f8777021a 0x1d923e9c2870bf9 0x46e3a187450236) (w 0x1d0e3b88a690f1d 0x209e39d815d0e51 0x115422b84030d71 0xdc443346b9853e)) (q (w 0x2d6a417c29f077e 0x21d618281fd058a 0x10c621584311425 0x136244bc04303d5) (w 0x1fa2191c323064a 0x1c8a44ec86302ba 0xc2208fc765023e 0x1a2c375487590ea))) (q (q (w 0x213c08c87a08d17 0x7160e287de8dd7 0x47a455c29f13c1 0x10c420c411f8c26) (w 0x16c441246139426 0x2bd45e38768917f 0x1d2614f874891af 0x9e413d82210c1d)) (q (w 0x402307c16b129a 0xa7c0824101853e 0x110e14f8442820b 0x13fa281c29f0a05) (w 0xa7c08144ff853e 0x41e14f81068207 0x127a250c29f0941 0xa7c24e449f853e))))) (q (q (q (q (w 0x140614f8500893b 0x111a27ec29f09f9 0xa7c2244447853e 0x111614f84448893) (w 0xeea251c29f0945 0xa7c1de43bb853e 0xee614f83b8877b 0x23ba1dfc29f077d)) (q (w 0xa7c31648d9853e 0x18a614f86288c5b 0x2512440c29f1101 0xa7c44f48ef853e) (w 0x23ce14f8930913f 0x277a482c29f13b9 0xa7c4fa4931853e 0x19f614f867c928b))) (q (q (w 0x18d244dc29f1135 0xa7c38b4635853e 0x252614f89f88e2f 0x17aa45dc29f1175) (w 0xa7c15945eb853e 0x256614f8a348567 0x23c24bfc29f1521 0xa7c63248f1853e)) (q (w 0x4e14f80129397 0x299a4eec29f15b9 0xa7c45049df853e 0x278614f8b529143) (w 0xb821cac29f0729 0xa7c1d842e1853e 0x223e14f888e8763 0x2832497c29f125d)))) (q (q (q (w 0xa7c5ed49f5853e 0x281614f8a0693f3 0x26ba4aec29f12b9 0xa7c43b49af853e) (w 0x281e14f8c5890ef 0x28f2505c29f164d 0xa7c6454a0d853e 0x245614f89149427)) (q (w 0x1f2a51ac29f195d 0xa7c60247cb853e 0x291614f8c80947b 0x328243dc29f10f5) (w 0xa7c61d4a49853e 0x299e14f8bb694cb 0x28fa534c29f1745 0xa7c67e4a3f853e))) (q (q (w 0x29d614f8cf094df 0x2d2a4bac29f12e9 0xa7c67c4a91853e 0x282614f8a08952b) (w 0x1812520c29f1481 0xa7c04e4605853e 0x13614f804c813b 0x2a6a386c29f0e19)) (q (w 0xa7c64f4a9b853e 0x2ace14f8c88954f 0x22ea08ec29f0239 0x2734309429f8d76) (w 0x2b063578446956b 0x2363a9808d0f11 0x2662488c9110891 0x30f24ccc10110fa)))))) (q (q (q (q (q (w 0x1040824add82a6 0x2b8e1bb890a95bf 0x3ba528ca510779 0x133c46b4ae98062) (w 0x11ac238868891af 0x23de47b850288e3 0x31c4d088730205 0x2bbe02583bc9343)) (q (w 0x2c0e1e884b70a01 0x9cc22a824d0859 0x2c1e0638102849b 0x2f5a590c0850c01) (w 0x62c62d4b2781b6 0x22f645e8104966f 0x2cf621080750cfd 0x1b4004817911c9))) (q (q (w 0x41408181ed03d6 0x239611f88b50c9a 0x7b403680090c01 0x21c44458ab30206) (w 0xa541b44b418096 0x25aa1b4c1690aa6 0x2394183455391ee 0x3292472c67b0612)) (q (w 0x175a47bc67b0c9a 0x287c13b424d849a 0xa6422b824d06ba 0xb1c181496b890e) (w 0x6642ff814304fa 0x7b40f5815502b6 0x2d2e173867b0c9a 0x118c45d86c709f9)))) (q (q (q (w 0x2d6e45a863496a7 0xe942bd4b77820e 0x2e360288cc8970f 0x3da5ccc9211291) (w 0x2e7e2c881d903ae 0xe407780b700d5 0x2ec628584891747 0xaca5dbc5c51889)) (q (w 0xd6c4e84bc7833e 0x12e424e435b86c2 0x150e0b5854297b3 0x22aa5edc4870499) (w 0x102c2514be78816 0x19a63348b2297e7 0x128a591c50f10d1 0x2c2c0a846b78d6e))) (q (q (w 0x301611587fe9617 0xac2608c02d0b2d 0x112260fc1c90382 0x30440dc4c2b8816) (w 0x1a4e2e286928373 0x1f52608c03f0205 0x14ae29587fb122a 0x30aa61dc40b093d)) (q (w 0x1bec3bb4c438d5a 0x255c4ac46fb8fea 0x26643f94957925e 0x494386499994de) (w 0x311637b871694df 0x2772625c32f0a5d 0x24744a449dd8816 0x128a627c40b123b))))) (q (q (q (q (w 0x24dc25f84bd1956 0x252446483330656 0xec2628c3710dde 0x15c2629c51f0a32) (w 0x314262bc13d0282 0x102c3778c53061a 0xdc44a486e718ae 0x314602581068ddf)) (q (w 0x128c08383b70891 0x28e651c863498a7 0x13fa26bc4d71971 0x21cc0804c578972) (w 0xe41fa806a98b3 0x51c0a5821887eb 0x319602581028433 0x296a639c6e90bd5))) (q (q (w 0x1a6c45d4a5b82fe 0x320e0f883ca9903 0x24ba642c07301a9 0xdc42514c898972) (w 0x1f9c646c40b1917 0x1e7264ec7dd0fb2 0x32363c78793191a 0x179a64fc64d0a55)) (q (w 0x16043824ca19732 0x24bc44f85b70b06 0x171438485e50bce 0x117423086888e0b) (w 0x32ae263892e994b 0xcc4560cac11175 0x32861668ca0995f 0x1f4a4fac5b113e9)))) (q (q (q (w 0xc1c1828205040e 0xf5c1ec882c9963 0x324412782729967 0x32e60b3885b179a) (w 0x21c4081803b0de1 0x9cc13d89ed0ce2 0xadc3cf8c0d021a 0x32e416d87810186)) (q (w 0x21345d287048de3 0x16a42f784030b72 0x9cc1108b430b5a 0x14c4182817f04f6) (w 0x23bc36c86f70cf6 0x219c28787170c6a 0x54c42c87b71022 0x1c163c082c510c6))) (q (q (w 0x2e963c0810d0f3d 0x15dc5d28c0d0e09 0x73416d86f10a26 0x7360b58cb903ae) (w 0x251c41946f1894e 0xb845f388ab0652 0x16ec3c088670982 0x54c06e80d71082)) (q (w 0x144c37880c310c6 0x73660681cd02d6 0x74464846f184ee 0x73412781f516ca) (w 0x6c45ee86f10362 0x316418241cd839a 0x43462c83068de3 0xb145ab81fd181a))))))) (q (q (q (q (q (q (w 0x35c3c080c30f3e 0x1c160e680830586 0x1cfc3cf811511b1 0x7d401d804f03fa) (w 0xb14382826f03f6 0x248a382c1cd0106 0x1c1415e82c104de 0x25220e6c1b1039a)) (q (w 0x4344774705981a 0x2ec461b80689247 0x2bd40088b8c928f 0x1e426b84890a16) (w 0x251c107820b1922 0x1d843c083ed00a6 0x454088810d0e7e 0x251e3cf885b0212))) (q (q (w 0x29a12ac2c304a9 0x2f412a826f12a6 0x254e35788ba84ab 0x26f25b2cc730ae1) (w 0x12242854bb187da 0x111c654879297bb 0xa0c4004c378f46 0xfb44de894698b3)) (q (w 0x2e4c1bd8488928f 0x32e6606869298e7 0x10cc21a825504f6 0x18c0088af5064e) (w 0x251c5c2802103f6 0xfb4285839d1762 0x84c63981511726 0x83c029820b03fa)))) (q (q (q (w 0xe7664f863484ab 0x1d943ba8a210ed9 0x1fcc3ae88c2928f 0x32425048c3981a) (w 0x24dc46189471443 0x303431a89490cf6 0x1d72461c79f04f6 0x24dc4cc89471442)) (q (w 0x20c31a8949116a 0x2f3c3cf88c3017a 0x10d46068c1303a2 0x142c57a83270966) (w 0x18c24480110be2 0x9c016802106f6 0xe141b5825507da 0x9541f6869084ab))) (q (q (w 0x1a46086878284ab 0x230e42080d10ffd 0x178c4a3c3970c61 0x284650886349443) (w 0xaca5d8c5b10b51 0x4143cf42b38456 0x24042204c73916a 0x262c32d870a993f)) (q (w 0xd861b084008cb7 0x40a4d0c2e51341 0x9f413f82c91882 0x1a4c43b88b5012a) (w 0x17f2665c6350c5a 0x3fc61a82af058e 0x19f461f8c7c99a7 0x18341118cd312b2))))) (q (q (q (q (w 0x71c4a342238c6a 0x9fc0238222928f 0xc1c1848ccb0592 0x612111c5c50ce2) (w 0xe0c62642f585ea 0x7dc0c188b6989b 0x264c02b4c7d8366 0xa446714ccb87f2)) (q (w 0x12c1df4cd3852a 0x2af61b58abc99ab 0x338e148823304e5 0x137625784dd0961) (w 0x7f425382c510ed 0x235460680231736 0x7d2253c26f009e 0x203e119880f1986))) (q (q (w 0x225a253c5ef094d 0x205244bcc0d1366 0x205c410881f0826 0x1d5c08887948827) (w 0x25444244cf199ba 0xc1c47d8c7692a3 0x33e649b870491f7 0x33ee3ca89fb1031)) (q (w 0x1ab444f8b5d0889 0xcc46154cfd8e2e 0x2e1e1cd8b869857 0x29267fc1b1101d) (w 0x9a2683caab1562 0x1f12685cc6f1a4a 0x1f0c3e787cd09ce 0x32bc4a1844489cf)))) (q (q (q (w 0x1f1617488ba8f87 0x1bdc20987c30a59 0xba43e287170d5e 0x1134513441389ce) (w 0xc1a19dc0dd0676 0xe042bd44e79932 0x1e7c4fd88228703 0x1f362ea87948f87)) (q (w 0x1f3e2f680830f85 0x3436606808312b1 0x1f4446a80d715d1 0x129c0fd4d138212) (w 0x4a253c26f0362 0x346e2538c0d0f9e 0x1ec05682690bad 0x11ec2eb4d2184d6))) (q (q (w 0x3484052807f086e 0x2132690c26b0466 0x1f1434d8b470e2a 0xff41908a7b0a5a) (w 0x63c1a3806b079e 0x2f5c2ac85570326 0x344c69085230ba2 0x17b46068013095e)) (q (w 0x6c01180270076 0x1f4408484a700ae 0x15e2f78d1b092a 0x2b6406086130149) (w 0x2f5c2ac85570326 0xb0407485230ba2 0x8c5a4841281d3 0x2d240508cf09693)))))) (q (q (q (q (q (w 0x25e42a085131666 0x94c07485d708b6 0x346c08487d100ae 0x88401380230582) (w 0x17b4137826b0106 0xba02bc4a70bde 0x344c07588471502 0x205a074c7d119ba)) (q (w 0x3a43e140eb8972 0x1f443e140e98582 0x11ec03f80e901ae 0x17bc04180a10906) (w 0x3744cd841281d3 0x10144234b498a26 0x289c54087c3080b 0x2d245998413095a))) (q (q (w 0x294245848f082e 0x25e42a0851301d2 0x4c2f7808308b6 0x10dc68940e9981a) (w 0x17bc63782690f9e 0x9a660684a70026 0xc40c9818f00c1 0x1f4446a80d717ae)) (q (w 0x21da21bc5230212 0x1f0c009448f9366 0x20c2f78437181a 0x1f0e02b84a70bda) (w 0x1f3e06189590f3d 0x15c3e180e90bad 0x9bc13582330442 0x15e13484a70bda)))) (q (q (q (w 0x540ca88bd16bd 0x235410d89b30086 0x206200acc0d0026 0x30343cf89fb190e) (w 0x42460587d081d3 0x11ec03f801501d2 0xcec20980a10906 0x20c2eb853f08b6)) (q (w 0x5628a8c0d0026 0x3a6084806111a9 0x33ec0968b75125d 0xff41908a7b014a) (w 0x25bc03283cf0cda 0xb400f80250106 0x22f43cf4065868e 0x3a403289b30086))) (q (q (w 0x15642ab8193031e 0x5429185d102a2 0x6b40db801f005a 0x65c01282b50572) (w 0x129c009826900ae 0x8cc11085ef181a 0x17b4137826b0106 0x15e497884c802b)) (q (w 0x12e446e4065981a 0x1b644268cd7159e 0x303403283290e2e 0xf3c2ab83490872) (w 0x2e1436a8151079a 0xae40d681b7005a 0x542f68233004a 0x64e29185450bde))))) (q (q (q (q (w 0x26a41b38abf0269 0x2104355852d0142 0xca41ae836b070a 0x1cfc02886f90792) (w 0xb14041879f147a 0x15c1e789bd0582 0x258202bc515181a 0x2f4a09ac0dd01ae)) (q (w 0x131c4208781070a 0x15c42684b30972 0x15e60680130bde 0x54401181d70581) (w 0x144c29b8557079a 0x15c1c3857b19ee 0x9bc11985230326 0x15e25380150bda))) (q (q (w 0x303404187cf0581 0x2bc0774193836e 0x14469083a90436 0xbc17181510b22) (w 0x2940c982b712c6 0x76428985410686 0xe1c2bd8cf70a4a 0x9bc1358233036e)) (q (w 0x15c25380150bda 0x3034028848e815f 0xd401884008327 0xd643783c9005e) (w 0x303400985ef0326 0x7540c9802e832b 0x4c00a81950786 0xb142f684a7181a)))) (q (q (q (w 0x10b43de4193856e 0x21020caca270b2e 0x2e642f2884d0972 0x216c68385d70b5e) (w 0xb140c9838506f6 0x303402b85ef04d6 0x1e7a0c9c5ed002a 0x26f409a83cf12ae)) (q (w 0x75660680dd01ae 0x175c685896100c9 0x17dc0ca83cf089e 0x7c0168b85079a) (w 0x9ac11982c1004a 0x75402b85150a7e 0x17b400a85ef015e 0x64a00fc08304de))) (q (q (w 0x175a00fc01f056a 0x344c129832310da 0xd46098d21070a 0x9ac15a82db086e) (w 0x35c08484a70bda 0x2354018801500a2 0xd62f7801f0fa2 0x28421a81b909b1)) (q (w 0x3b40d68b850746 0xb0435180f319de 0x235406b8031006a 0x129c00f81090fa2) (w 0x5600a82330bde 0x7e4d48b2b1375 0x2cca01ac9590f29 0x6cc2bb40579336)))))))) (q (q (q (q (q (q (q (w 0x64e5ad82f0815f 0x22820cac2e5154d 0xbd45bb41b9879e 0x86e0da893c83ab) (w 0x94e014893d024d 0x9a61e6839b0795 0x3ba135cc9f1289 0x231450242b58186)) (q (w 0x14e450f42b792b2 0xbd600a82768573 0x13fa191c4650f1d 0x118c281433b88c6) (w 0xbd617a82708693 0x2d420e7c525039d 0xbdc5594367835e 0xda610b83688803))) (q (q (w 0x135a209c2f31171 0xb94583442d8262 0xea61d485c6886b 0x29d212ac13304a9) (w 0xc7c218443785ee 0x119609e8a7c8863 0x2682247c2eb1245 0x146c52d44a7821a)) (q (w 0x155e1728ca089af 0x284a129c02304a5 0x303c2b7455985ca 0x165e1888b3c8adf) (w 0x30da2e3c12d1745 0xc442d145d18872 0x107e096841e8b47 0x922355cc0f18e5)))) (q (q (q (w 0xb94307424985ca 0x1ef617588e48c1f 0x1323e1c2e911ed 0x16fc04e404d8b7e) (w 0x18561798614813b 0x25aa20fc0d9083d 0xbdc5a047cf8142 0xbae175872685ef)) (q (w 0xfc10188790205 0x21e606e89a68e4f 0x135a45cc2830f11 0x1c741e448bd83fe) (w 0xb3c467471d90de 0x12740618c18859f 0xd7415c48c58946 0x8c013866c8573))) (q (q (w 0x19b64cf8c7c86bb 0x3da467c5911455 0x200206fc0df003a 0x1fba46ec74d051a) (w 0x23963c7881701a2 0x286247bc0d11915 0xf5449749238306 0x303443b4957822e)) (q (w 0x42407987d092c7 0x268645c87a092d7 0x21aa4d3cc590fa9 0x1c2a509c7e90506) (w 0x30243ca4a198506 0x1e7c0258822943f 0x16f601d85bc94b7 0x3d2278c2cd09e1))))) (q (q (q (q (w 0x3c253ac01b0046 0x84466140df81be 0x2a06198844294fb 0xdca553c03901e5) (w 0x1a1436f4373871a 0x24660b589188dbf 0x73e2ba81cf0af9 0x208a2bac3851a1d)) (q (w 0xec1df457d99be 0x26d64da88769567 0x13fc28183d31841 0xab40de8464957f) (w 0x1d1414687a0959f 0x38e1a980e2960f 0xcf44c98acb1599 0x13261cb84c89597))) (q (q (w 0x1e7a595c5f10f3d 0x1c12599cb810426 0xb5c4fc4b3d9242 0x12cc0c285ef0f42) (w 0x2d063cc8af50eca 0xeea14fc29f09d1 0x32c3b644e986e2 0x32e5f787f30192)) (q (w 0x1f2a5a4c19f1041 0x4543994b51833e 0x2e0665b87dc96ef 0xc1428080e309fd) (w 0x187c33886c111ea 0xb2c172862510e2 0x2e8e16587ca9733 0x9fc57381e90bf9)))) (q (q (q (w 0xe4c2b541e984fa 0x5e42984bef871a 0x143c3fd41818302 0x2de43f34c098ffa) (w 0x302e23188a096f3 0xd6e563835b064d 0x1532607c3e11591 0x1a6c1df4c138dca)) (q (w 0x30de32181a49833 0x104420483350cfd 0x143c1df8bef069a 0x1a641b884e91192) (w 0x26ca274c5eb0dd2 0x1e7a62cc3ed07d6 0x142a637c73f022a 0x2c32246c48d07ca))) (q (q (w 0x321e1a18c73870e 0x128a128c03104a1 0x16b2645c40b01a2 0x2d6c0814c45988a) (w 0x80c01f87bc993f 0x32de21480ba9943 0x20aa2e9c5d305e9 0x147c28c8839178a)) (q (w 0x2f1623184429057 0x1e7a5bbcb770f25 0x2ef2661c73f007e 0x1e825dec8bb1142) (w 0x213266bc7630222 0x337e3cf8cdd8232 0x33be0cb81fd1415 0x21f2650cca10c69)))))) (q (q (q (q (q (w 0x2ce2439c70b10e6 0xa4465f4cfb8cf6 0x32de2178cb6997f 0x1e82276c05509d9) (w 0x3034040829913f2 0x12043b282d70212 0x1d9426087d10236 0x1e64086877a9a0f)) (q (w 0x1aec57787429a17 0x245c00988bb0d36 0x10543ae8d0702a2 0xfb41fb83f3064e) (w 0x9041948c0d079e 0x1154201811f153e 0x42405080810522 0x342c08d87d10902))) (q (q (w 0xcc5c2802e8103 0xbe02889bd06f6 0x95403380210791 0x1f4408483ed00a2) (w 0xce685811f0236 0x1f42120c9530891 0x12bc5ba42918bde 0x303449747438966)) (q (w 0x342e2f687809a0f 0x27e2687c03b0c59 0x51c4e34d1b981a 0x18d40a98c1a828f) (w 0xb04110802303f6 0x1e0c27881b11256 0x342c5be876b058a 0x2df601284fa938f)))) (q (q (q (w 0x306e51c8d03113d 0x24ac2938c6105c5 0x1c82293c16b19fe 0x27ec51e8771144a) (w 0x20c3b28a258f02 0x4c16282e305be 0x4d42f042df981a 0x1c4c160857f0e12)) (q (w 0x14542d481b70af6 0x8845e68a010a1a 0x149c2d882df1256 0x1e0c2f88777009a) (w 0xb7e3bd87811a16 0x3452171c5890af5 0x2f9c22d84030106 0x1dd444f891d12b2))) (q (q (w 0x30c06e81351a22 0x16c449582c10442 0x342c3c185f10eee 0x1e0460682df035a) (w 0x25c409a874285bf 0x171438482df058a 0x1e0c3c085f10eee 0x319216fcc0d1a16)) (q (w 0x16ac12487710c16 0x1c9c51287210106 0x8c3b2893d0026 0x30345ba87430186) (w 0x1e0c2f88777009a 0xb7c278876d1a16 0x342c3c189f90f02 0x92616f84f1181a))))) (q (q (q (q (w 0x18342968ca70559 0x1c3c2318b6d04f6 0x1d0c2f2860512e6 0x13c412481970052) (w 0x1e0c2d882df0eda 0x1e042f887771a16 0x27e43c14249981a 0x13c216fcc0d1a16)) (q (w 0x30ca293c2c50582 0x8040ff828709c6 0x171443b8a390d82 0xb7c5ba83850ee2) (w 0x9c49e80130a4e 0x134124802b005a 0x1e0c3b787670ef2 0x1e042f887771a16))) (q (q (w 0x303451c4249981a 0x342c1248c6905bf 0x4d42b184dc8b13 0x162416284f10bba) (w 0x17c43bb84b316ea 0xdbc3b841358f02 0x2be41e485df0d0e 0x257437383cf03fa)) (q (w 0x11a42378949125e 0x6dc009877f113e 0x65c0d88025005a 0x1e0c3b787670ef2) (w 0x1dac60685f10eee 0x4d4685824918d2 0xdbe3c084f105a6 0x257433e864b0025)))) (q (q (q (w 0x1dbc3b38779138e 0x31a43b58c0d0f06 0x8841698d0b0492 0xdbc1608d111256) (w 0xc121b7c4f1058a 0x924634836f17d2 0x4d46858783181a 0x4d63c085f10fa2)) (q (w 0x1af2124c59b0a7d 0x2d142bb436f8a2a 0x26a42ce8c8289bb 0xc9a2b1c3431586) (w 0x16261a18b2904d2 0xec22cdc8ff0939 0x279c36885b70a22 0x13822f0c3710bfe))) (q (q (w 0x17b443444e193b2 0x5045df87b48c97 0xa7c40c4743827a 0xf461f47679096) (w 0x1dbe17281050202 0x1a4a3b8caf71881 0x154a3bdc2010512 0x4a6094828d08e6)) (q (w 0x33c4ac80710945 0x38a2a9c8bb0d76 0x28246558a390c42 0x10d2071c4c71176) (w 0x314a220c4411202 0x246a206c40d0122 0xb41e64247848e 0x23fe59084708c43))))))) (q (q (q (q (q (q (w 0x2264480c2831471 0x1a1c234889e938f 0xf641eb81431852 0x19c454986b3040a) (w 0x5ac02643d78b8a 0x130c65985029403 0xb3433c88f30d8e 0x60c2a048f3956e)) (q (w 0x7445b14183831e 0x28e4152867c831f 0x63c15e4a2592b2 0x63e0b581f512b6) (w 0x2b2a57bc0d1020d 0xfac56a4acb863e 0x2c866408b7295ab 0x1d825a2c2cb14c9))) (q (q (w 0x294456f4b6d8be2 0x126c48e4a518082 0x16c411589f914ca 0x4845fb82ac8937) (w 0x2dce11586610c1a 0x2dd63e582ff1415 0x12de25a84b71059 0x8ac09081df0559)) (q (w 0xbfe17f830117d3 0x8ac1598a331239 0x2fde1628a649467 0x30ce39480410fb1) (w 0x31063a080411049 0x6160c288a10f29 0x2bda629c3eb0791 0xac5864af78096)))) (q (q (q (w 0x310c3134c658686 0x1fac19480990cde 0x20d43488843079a 0x35c02a802b04a6) (w 0x30c63287a101ba 0xb845bf88688d23 0x2c340a983290a26 0x303402a802b03f6)) (q (w 0x30c2348c69110ca 0x2bec1608bb903a2 0x2e2a348c69118ea 0x176443584e914fa) (w 0x217c3dc885d1026 0x88438b86f70b52 0x1ba428783710ad6 0x2c2c51b44e98bd6))) (q (q (w 0x13a4434899f0cda 0x210c348882510be 0x21946068afb0a26 0x1c40bf897a89d3) (w 0x2eb40dd88770016 0x1e8408a8a4505c2 0x18443a0815302a2 0x16e44358c8f19fe)) (q (w 0x1b6437b85ad0b52 0x309c434850f0e2e 0xb0449d82c509d2 0x204c1108c0d15f6) (w 0x209442f87b910ba 0x13a6289869110ca 0x15ac46485d90761 0xdc460685eb0dd2))))) (q (q (q (q (w 0x13a627482c28c23 0x13fa336c5f10dd5 0x2e9443b497b9a2e 0x291a522c7ff1182) (w 0x171450288ab0e12 0x29f60258c9e948f 0x29f440b8a490fdd 0x2e0c0158cba9617)) (q (w 0x45439d4b7f8042 0x219c37788409717 0x3272621cc0d0f3e 0x71c3184c658cde) (w 0x1c8c088871e98eb 0x49408a87449907 0x4ec32441259906 0xec2324c13d027e))) (q (q (w 0x320e20587458b62 0x323e06882cd055d 0xeea206c0cf0819 0x9f45674a5594aa) (w 0x6aa567c17d0456 0x13c4ff41ab841a 0xe145388cf293ff 0x17a435384a8993b)) (q (w 0x242427545e9870a 0x2842275c5e9139a 0xbcc159822b03ca 0xbce5ca87a083cb) (w 0xb2415581bd060d 0x9fc13e825b0bfa 0x1ffa12dc60d0cf6 0x130414f42ab9182)))) (q (q (q (w 0xb9c480429f981a 0x1a9e1628a388bd3 0x2306107820b02a1 0x19f2480c4250d25) (w 0x143c6124a118456 0x118c4214b958bd6 0x12cc44f4c25906e 0x2f1e1158bc6993f)) (q (w 0x1e22653c047020d 0xc7424b4cbb821e 0x282665d8a08892f 0x17bc3b5845b0fbe) (w 0xfc42d04cbb9252 0x178c0fe857f0fd2 0x12242a282d7091e 0x1dac22d8a0887e3))) (q (q (w 0x10944984a099252 0x24a465d8cf38fd6 0x1f7c3c483f108b6 0x1fac4f985c91412) (w 0x171437e87091976 0x116c3f1876b1252 0x28262f887e887e3 0x16c44b884c90bc5)) (q (w 0x254e4a987868993 0x3c403f824b057d 0x32ee21483f101b6 0x33f2679c45b19e5) (w 0x2aaa67ec52d0ea6 0x1fc0778cf30742 0x2e3c2148cbb05b2 0x36c49487e317a6)))))) (q (q (q (q (q (w 0x44c67e8c9f07e2 0x28243ef845b0e96 0x1fe1f880db1252 0x21dc2e48b150fd1) (w 0x1bf416289f30232 0xe7c1d085c501e6 0x134c56c87eb0736 0x1f8c4448485090e)) (q (w 0x24a450487df08b6 0x1fe03f83f101b6 0x227c2598907171d 0x24a450487df08b6) (w 0x28243ef811907e2 0x17d425b407f80fe 0x25c450889f069a 0x174408c89530122))) (q (q (w 0x1f8429688bb0d5e 0x1f7c22d87d70f4a 0x44e3ee87891412 0xe7e50481190fbd) (w 0x285a1d0c0b700c5 0x28243ef845b073e 0xe7e3ee87891252 0x180a03fc78900fe)) (q (w 0x277c61085e3038e 0xa1c14585c3059a 0x1f543eb87a50fc2 0x227c2e287090fd6) (w 0xd5422d8a090fbe 0x1fac3ea870b1612 0x116c2e286fd0ce2 0x171436081191122)))) (q (q (q (w 0x24a450487df08b6 0x13f23a5c07f0f12 0x28240e244fd8d82 0x22460e882dc838b) (w 0x2f7214ec24f0539 0x4457a803900b6 0x220613d888080b7 0x2c561dc83cf0b41)) (q (w 0x2f4e5ff81210f15 0x172a5eec20118bd 0x982442c283110a 0x1aa340c2630d02) (w 0x255201bc215006e 0x7940ea42159356 0x1dd408788369357 0x13fc2358a58993f))) (q (q (w 0x11ae36087090a02 0xfc418e87e30ae9 0x2aac4448cf29977 0x229c5c74cf38fc6) (w 0x281c2b58bf90bb2 0x1b9c6798ac506d6 0x1c5c4a484b30dee 0x7143f28b79113e)) (q (w 0x28243ef83f108b6 0x1f8c65d835b0fce 0x229e3718a6c8bb3 0xe4426188830a9d) (w 0x27cc44f87171142 0x1f8429485ed0fd6 0x1f7c22d81c50fae 0x1762503c7e91412))))) (q (q (q (q (w 0x116c0e28a070372 0xec20dcca090fbe 0x312a203c407084e 0xb3c118442786aa) (w 0x172411d840f0e0e 0x24c432b83b10b52 0x101c213868713e6 0x1e943f087e516f2)) (q (w 0x228444f83910fae 0x28243ef845b038a 0x1c5c37b86d91106 0x1f9c3f589491242) (w 0x130c4f9854e8477 0x1f7c22d87d70fc2 0x101e3f583911412 0x1f8461489f3114d))) (q (q (w 0x281a213c7eb0fae 0x2bfc3a5454f981a 0x153c1ad823a8bb3 0x4b439483d50fb2) (w 0x33cc29684930bb2 0x22841cf83f10fc6 0x28243ef845b038a 0x1d2a11dc92915fe)) (q (w 0x282424b83f1025a 0x143c203435b8476 0xd5418d86a5152e 0x22843f588830b92) (w 0x1bdc3eb838b0fc2 0x27cc44f84c30e2e 0x71422d87df142e 0x282411d84910872)))) (q (q (q (w 0x1f9c54c87e8873f 0x1a9454b850d073e 0x1bdc2e483550636 0x22843ee84c31106) (w 0xba450b889f0e2e 0x1fac24889f30872 0x7143eb87e108b6 0x8ec1c58a090fbe)) (q (w 0x281c5bc43558f76 0x1f7411d850d1532 0x116c50487df142e 0x1f921cfc7e9038a) (w 0x16fc3f38a0702f6 0x1c5c37b86d906aa 0x1b8c1cf89490dce 0xf4c18d86a51852))) (q (q (w 0x1f743dd81b90fb2 0x130c3f088a1142e 0x1f7c0e2845b113e 0x1f5c11d838b1412) (w 0xdf42c383ac82f7 0xf54394803902f6 0xf3c3f481b90fb2 0x227c45087dd0966)) (q (w 0xfc40e2845b142e 0x1eec11d8a090fbe 0x2bfc24b417b911a 0x44a0dcc23b1412) (w 0x22841e7823b0e32 0x1f7c22d8929038a 0xf5c18343559412 0x121c3f586b3196a))))))))) (q (q (q (q (q (q (q (q (w 0xf541ec87d906aa 0x227c2e288a10ce2 0x1f5c3d287e108b6 0x24a450487df038a) (w 0xfc40dc812d0e52 0x220c1ec842686ab 0x116c44f87171142 0x24a450487df038a)) (q (w 0xf543ec438b8a52 0x44c26988a114ee 0x1ca41aa838b090e 0x71422d81b9025a) (w 0x8ec50487df07e2 0x171a03fc07f1252 0x1fa4394821301b2 0xf3c44f84b307aa))) (q (q (w 0x44e22d81c51142 0xf2406c844b15e1 0x1f640588377078a 0x5ec1f881130e96) (w 0x12cc11d84970922 0x2bfc45083cf113e 0x1f7c22d8929038a 0xf2461940b19412)) (q (w 0xec45083cf06b6 0x1fc3ea87890326 0x28243ef80b10fba 0x71422d892915fe) (w 0x32cc2a985f48227 0xd6c089872906d6 0x64c0ca84b50006 0x227c45080b10fba)))) (q (q (q (w 0x1e2403f87d515fe 0x1f5c3d287e108b6 0x24a450487df038a 0x3c4125823480ff) (w 0x29e45b940b1857e 0xb942e286350ce2 0x11844f340f1859a 0x5ee04187c28227)) (q (w 0x22920dccc6b109d 0xc1211dc16905ea 0x1a2c2c2424b8506 0x119c26b42e58a22) (w 0xd6e1ea850286ab 0x172a1bbc4c11875 0x29ac0f6438b8a92 0xe7e29185210096))) (q (q (w 0x2e3a1eccc0d0c69 0xf3c28543f1899e 0x112e2f8885a880f 0x124629285211329) (w 0x27e2249c04b0f31 0x12cc498889f05fa 0x215c0db8576892f 0x1c5c37b85a90a1e)) (q (w 0x53c5e485250a42 0x8846068149029a 0x27ac68b84968a93 0x14fc137891d0806) (w 0x1484110854910a6 0x217c5e488470a46 0x5340a4844b0bda 0x199224bcc0d029e))))) (q (q (q (q (w 0x1d6c04180a1088e 0x24c413d828d04e6 0x1ab40a6814f0292 0xb0a2a4cc0d0e2e) (w 0x207406e8493195a 0x18242a487db1586 0x524290814f0bd6 0x112c6068523029a)) (q (w 0x9e40a9816f10be 0x1f6c239875b0142 0x5340a4814f0a92 0x4c42f844b108e) (w 0x14f404e416f981a 0x148c290816f0652 0x125c42f844b108e 0x88443c416f8bda))) (q (q (w 0x143c38b86f70b52 0x1af40578bfb10ae 0x14842f68bc902de 0x52460685250a46) (w 0x2e520b7c14f029a 0xb540fe84d70bbe 0xc145498693032e 0x11bc2e5840510ea)) (q (w 0x171449888830ce2 0x211c60687b10e2e 0x2bc42b885f0896 0x2bf45e485250a42) (w 0x5340b78149029e 0xdac58a881c815f 0x15dc0e7849119de 0x115c19482e110ae)))) (q (q (q (w 0x116c3ed82650106 0x24c40ae86070d32 0x2a845fd87170bd6 0x217c57e80af0026) (w 0x303429285230a42 0x5240b787e30896 0x2be2f6814f029a 0x84c39c812b0d25)) (q (w 0x112c4238c0d03fa 0xf3c2028c8882df 0x3034291816f0b42 0x112c42380af1076) (w 0x17b457e416f8a4a 0x53c0a4825702de 0x13442f416f829a 0x1af422588470bda))) (q (q (w 0x148c290816f0fc6 0x135c1cf8b5e82df 0x220c59485cb103a 0x1f6c23782d505a6) (w 0x24c44fc87170c9a 0x53c0a487b10c6a 0x211c25c8c0d029a 0x4c429885f0896)) (q (w 0xe4c49741cf981a 0x220c2e58707080a 0x1c5c23482d505a6 0x73c49889f913ea) (w 0x1ec42f6885f1792 0x2bc41d84b91016 0x5340a4844b108e 0x73e606816f029e)))))) (q (q (q (q (q (w 0x25ea1cfc5290139 0xb1417e892b04de 0x14fc2e289f90d82 0x2bf420c839f10a6) (w 0xc9429085ed10be 0x5340a781490a46 0x112c423883b0972 0x2bc0b781cf181a)) (q (w 0x28cc02687e2815f 0x20ec4fc84b30a52 0x211c1668c0d09be 0x1bcc1d8416f8896) (w 0x65c2bb88570a1e 0x137c259883b02de 0x14942908bc913f2 0xb342258847181a))) (q (q (w 0x5340a480af0ff2 0x5be2f6885f029e 0x89c234846f141d 0x8040ff854913f2) (w 0x145c4d78a0b0442 0x211c606880b0f62 0x215c0cf82cd0896 0x14940098a2b1542)) (q (w 0x52405787f9181a 0x14fc0a985ed10be 0x5bc429853d0652 0x3c20e7c5210a46) (w 0x73c35e87e315fa 0x14842f6816f10a6 0x52405787f90a46 0x2be42d814f029a)))) (q (q (q (w 0x3c6050829917b5 0x273a0a4c9a91675 0x14439185eb0406 0x23520a6c03b181a) (w 0x1aac31a414f80a2 0xec6068415043a 0x2bc391812b004e 0x15bc0a985d282df)) (q (w 0x1d9436181ed0bae 0x24dc304860b04f6 0x17ac45d8a6f01de 0x2e74217842b1292) (w 0x4ac10184030832 0x4e40b787930e46 0x113422880a10616 0x6c011803b0106))) (q (q (w 0x1e842798c0d0026 0xa3a0b7c055013a 0x182411f81ed02ae 0x17ac3868877037e) (w 0x5bc052814d0152 0x95c01d879b013a 0x4c10187850f2e 0x1c8c0958c0d00aa)) (q (w 0x8c59d841a813b 0x69c3d040a9804e 0xf3c391830b0252 0x303400980271216) (w 0x27602a809d0152 0xca432f83eb0f3d 0x303438b86ad0892 0x2a604184030f22))))) (q (q (q (q (w 0xca41e680510139 0xe1438b86ad0892 0x303405487950836 0x2a63c884030106) (w 0x1d9425d859b0a01 0x8401583cf01de 0x4e41e683cb06d6 0x1e542288403013a)) (q (w 0x10bc0508b2b19e2 0x2a420a87930856 0x4a41f786f88253 0x2c32094c0a908a2) (w 0x4a43cf412b9a0a 0x2b2c459821c8253 0xe1420c414d815e 0x2741e641578252))) (q (q (w 0x11440ab8b2b0f2a 0xf8c1e3409d8152 0x55c04e816f80a2 0x2bc05484510252) (w 0x2a6606862c813b 0x2a405784eb11a9 0x2b44226808314f6 0x2a2094c03b013a)) (q (w 0x55e01d809d0106 0x69e08480ef023d 0x2b44011801b02ae 0x4a6094842b085e) (w 0x55e606803f0c59 0x1ada094c1290799 0x1cac21b81cf81a2 0xa14184423f8e66)))) (q (q (q (w 0x114338897d03c2 0x17143bd855316ca 0x1ccc39e850f0c5a 0x1c7c39d8385070e) (w 0xdac60687370e5a 0xfc314415782ae 0xb0c11f428f8406 0x7c0a9826f051e)) (q (w 0x55c1c2802d0056 0x4a4092836b0806 0x55e041809d0142 0x1cac0e7c1cf10f9) (w 0x1ccc4b182c50576 0x4e4217890c847f 0x32c25988c501ea 0x2bc20184a3093a))) (q (q (w 0xf43b840f599f2 0xc2408281010512 0xb2431a867b116a 0x1eb441c87550fe6) (w 0xb1415d80f5100e 0x258a01ec125181a 0xf2c010803d024a 0x7f40fd826f047e)) (q (w 0xe14016802b03ee 0x49460681570026 0x274094836b0142 0x4a401380830806) (w 0x1840fe8692807b 0x17c35381da81eb 0x54400c858f01ea 0x33c413d8c07052e))))))) (q (q (q (q (q (q (w 0x47442640f5815e 0xfbc1f4801f01ea 0x28460683cb07da 0xdec01e805104da) (w 0x4a40158021070e 0x230a07ac129005a 0x16b44a88d09002a 0x88438b89590dee)) (q (w 0x20c606801f04e2 0x73c3ff40158806 0x5413782c31082 0xfbc67884030106) (w 0x28404e83cb07da 0xf402880f506d6 0xac0168387070a 0x6c0d340158252))) (q (q (w 0xac077403d8046 0x4a609780f58042 0x5ba097c0150835 0x10ac4664157815e) (w 0x5600a812f082e 0x20c6068a630201 0x15d4019412f870a 0x1ac445a80af025e)) (q (w 0x105c18f842b0892 0x27420180830a5a 0x27600a84510652 0x142a097c12d15d1) (w 0x106a099c3ed0266 0x5600a8451013a 0x316401f8c930d25 0x29a04ecc0d07da)))) (q (q (q (w 0x325c280416f802a 0x343c1e641a78e6a 0x32220e7cc0d070e 0x1e4c1c383c5079e) (w 0x235460681cf0f2a 0x2b4c0b784510106 0x25920e7c16f08a2 0x15ec4f4816d028a)) (q (w 0x31cc012835d0a26 0x27444ce8383189a 0x10541c1821d015e 0x5bc2288015039e) (w 0x45c082416d815e 0x1e7c39f884d1986 0x2c3400988bb0c16 0x20c606821d02ae))) (q (q (w 0x2bc0b7841508a2 0x175c3d04117870a 0x9942a285c304f6 0x154009815d19b2) (w 0xec44f2836b079a 0x1e742018b9d129e 0x1b6431a86610f26 0x20c3cd8c0d0e2e)) (q (w 0x5b40b78451089a 0x1e5400a8789022e 0x1e7c2b18c3082af 0x145455d80550c42) (w 0x5bc228801502ae 0x154095415782da 0x4ae28a8abb0ac6 0x5cc02a8621161d))))) (q (q (q (q (w 0x32c4ac412b8256 0x24ec55d8172839f 0x5cc3e881ce82e7 0x1441e6802b025e) (w 0x28c32f812b12ce 0x55c00a8083181a 0x10ac217816d0a2a 0x5bc226845114f6)) (q (w 0x3d43e8402b822e 0x18840fd412b8212 0x4bc4cc416d80aa 0x6c1e64173886e) (w 0x2dc20e7c0ef01ea 0x327c083849f03ca 0x4240e281cf0196 0x297a0b9cc0d02e6))) (q (q (w 0x182c35d81730046 0x28c0b680131176 0x55c2018083181a 0x114453d842b085e) (w 0x5bc0158117089a 0xb427d402b802a 0xf3460689590186 0x344c606862d0076)) (q (w 0x29ec217842b0056 0x114422680150106 0xae0ab816f022e 0x4c3cf809d0c59) (w 0xf3204ec3eb181a 0x27401e811f0252 0xfb44868507085e 0x114404185ef0cbe)))) (q (q (q (w 0x54051802b02de 0x624587403d815e 0xb41f585150bde 0x31cc02a8b0d0796) (w 0x5bc228802b007a 0x2cdc10f4015802a 0x113c23e88b08057 0x54229403d815e)) (q (w 0x145410a839c813b 0xc9a08bc0af0026 0x2bc4444157815e 0x5be057890c82db) (w 0x22b20b9c0af1391 0x2bc24441cf815e 0x546057815083b7 0x21b210ac0af1555))) (q (q (w 0x2bc538421f815e 0x9be0578ab0847f 0x22ba138c0af1635 0x2bc36a428f815e) (w 0xc2e057894a8577 0x2e0a192c0af1659 0x2bc4844327815e 0xdee057899286bb)) (q (w 0x2f5a1cec0af1799 0x2bc4e0439f815e 0xfa60578baa878f 0x872202c0af15b1) (w 0x2bc20f421d815e 0x107e05789cc8837 0xfe221bc0af15e9 0x2bc55a43f9815e)))))) (q (q (q (q (q (w 0x11360578b268897 0x2a2212ac0af04a9 0x2bc1f1444f815e 0x11ce0578c4c87c7) (w 0x203a244c0af18d9 0x2bc6654491815e 0x125e057871c8927 0x2eba24fc0af0ae9)) (q (w 0x2bc46b44bb815e 0x14860578b7e8a2f 0x13aa291c0af1939 0x2bc46044eb815e) (w 0x16e057805a8a4b 0x3b2057c0af137d 0x29541de453f80f2 0x152659988d4877b))) (q (q (w 0x33d22a7c25d0d25 0x8542b1ca2f002a 0x15d6166824a8adf 0x33522c2cac70439) (w 0x163e187830d1902 0xe0c2b183430b09 0x16162c788028707 0x17b417387451025)) (q (w 0x1d12173c3110626 0x2f622c7c3110626 0x20422cdc311061e 0xc345e242e785ce) (w 0x1ad427e45a18622 0x311227ec59b0972 0x8842cdc3110626 0x9ec17a87ec8b87)))) (q (q (q (w 0x46443b8693054a 0x54c2cd88090f1a 0x303438b86d90a6a 0xc3418982e70fae) (w 0x7e43df45d9901a 0x204c2ec81fd03c6 0xec29a8153009a 0x1c5c31689590db2)) (q (w 0x4646068313061a 0x202417387d70f1a 0x231a2ecc083101a 0x166c38b82210db2) (w 0xc4c186880d0bb2 0xc4e17387d7181a 0x17662b1821f1215 0x9021e0c3c10ac5))) (q (q (w 0x201a188c311061a 0x197c13883cf09fa 0x20142b1834308b6 0x303404180150622) (w 0x204227ec3131012 0xd0c4fb8429029a 0x204a2efc3130ac6 0x8843a785a11196)) (q (w 0x22ec2cd808b0d5e 0x13f42ef88050622 0x1f5c606878d1012 0x30343c6858505ce) (w 0x2044588872c89fb 0xee41df83d50076 0x3034640830f061a 0xb9c3eb816b1012))))) (q (q (q (q (w 0xc3618984fd0f7e 0x1efc60685c31235 0xb9c3eb831309fa 0x201401d801e861f) (w 0xc3c0418311020a 0xf6445a830d1006 0x303427e87bf02d6 0xb9c3eb878d0232)) (q (w 0x163a00fc3131012 0x7c2f78813181a 0x7c0428bd0803f 0x17342da84d685cf) (w 0x133c285430d8b9e 0x7fc1008602861f 0xc4e20a81568623 0x31f45b38afb02a1))) (q (q (w 0x10ac1e341b38366 0xc4c1e343b989b2 0x13662cb8444878f 0x1ffa216c2510859) (w 0x13f63f4886b0aea 0xba61748a131471 0x4ec2a787e10f79 0x18d44fd804b03da)) (q (w 0x15d600f85eb0c12 0x12600f80490be9 0x1ffa2c2c01f1869 0x163e0cb82a3057a) (w 0x8f4573804903de 0x9844ae822100de 0x22744358a1304ca 0x208c42c87b70fd2)))) (q (q (q (w 0x17ac30487170c0e 0x163a2cdc2e9058a 0x17d22c7c221058a 0x218c2c786150006) (w 0x2274509826500de 0x181c1ef823d15ce 0x257442c82e90e2e 0x1edc43587e903ba)) (q (w 0xf8c1bc43df803e 0x33d41a1842902da 0x14b44fb87110ec2 0x18b42cc80830112) (w 0xde645d860b0fd2 0x98461a823d0bf9 0x8041bc81e304ca 0x257430381ff1366))) (q (q (w 0x1edc42c871705d2 0xf7c509886b0fd2 0x20c14742e9803e 0x313a1efc52d06f3) (w 0x1a3a2c7c23d048a 0x90423080cf000e 0x102c4a9862d12b2 0xd3c2e445a1803e)) (q (w 0x316a2a3c5470a5e 0x25fc33f45b5852e 0x119c22f89e7093a 0x30aa2e1c01f0816) (w 0x333c3d945c98d5e 0x22ea2e7c13b0282 0xa3437d45df981a 0xb443024621981a)))))))) (q (q (q (q (q (q (q (w 0x30345ad42d1898e 0x18b660688a08c53 0x40231ac01f11cd 0x199660682631226) (w 0x114c028817306c1 0x6221b0c3cd078a 0x1f1233fc563090e 0x15a343caef0d36)) (q (w 0x188c2f34057836e 0x1e7c5d28c990206 0xe6431845e7981a 0x1edc2f380e5155a) (w 0x1894490861f1932 0x139c3c089ed02fa 0x1e7c08188710ce2 0x139c2f381c7181a))) (q (q (w 0x1e7c08188710ce2 0x78421a40e5981a 0x22ec52287cb0c16 0xaac3c087ff0f3e) (w 0x152a155cc0d174a 0xe468e43998dca 0x2b041da88a08073 0x5842ff43b5981a)) (q (w 0x26451482670756 0x1e7a0b0cc0d003e 0x319c50543ab8232 0x7c2f58609130a) (w 0x2d3407245e7981a 0x188e2f7884c8c3f 0x1712345c50f10cd 0x1a6c1de45c5981a)))) (q (q (q (w 0x227a347cc0d1176 0x30345f34693981a 0x1a3e1e7868e8d4f 0x954034805b00cd) (w 0x8ac332405b87da 0x7b2034c7ff1186 0x30340f341ed981a 0x7ae60681ea83cf)) (q (w 0xc220f7cc0d03dd 0x30341834309981a 0xc0e6068302860f 0x412080cc0d0201) (w 0x30340814105981a 0x41e60681068207 0x992131cc0d04c5 0x30341824265981a))) (q (q (w 0x9866068260860b 0x23ba133cc0d04cd 0x7c4be4665981a 0x1ac660689ee8d57) (w 0x27b235acc0d13c9 0x303449846b7981a 0x1b2660686c88d87 0x19f236acc0d142d)) (q (w 0x303444d467d981a 0x1be660688fc8de7 0x17aa37dcc0d0e2d 0x303446445eb981a) (w 0x17ee00f85fa8e1b 0x17fa000c01f0001 0x7c30045ff803e 0x303400f88948c03))))) (q (q (q (q (w 0xc6e00f831a8e2f 0x1a2238ec01f1059 0x7c3194689803e 0x17d600f85f48c67) (w 0x25622fcc01f0bf1 0x3034518471f981a 0x1ce660689728e5b 0x4a38dcc0d0e35)) (q (w 0x7c5794013981a 0x1d2e6068aac8e8b 0x1f023a7cc0d1525 0x7c52e475b981a) (w 0x1e3600f8b548ef7 0x1c1a3ccc01f163d 0x30341ca4707803e 0x1ec66068b88872b))) (q (q (w 0xec2170cc0d05c1 0x303427243b1981a 0x1eee6068c2c89cb 0x30a23dfc01f14ad) (w 0x7c60047c1803e 0x30344d847d7981a 0x1f8e00f8c208fb7 0x31223f6cc0d17c9)) (q (w 0x7c61f47f9803e 0x20166068a0a9007 0x185a26fcc0d09bd 0x7c52c4617803e) (w 0x20266068a34900f 0x299a405c01f18fd 0x30344ba480d981a 0x20466068874901f)))) (q (q (q (w 0x1ef2409cc0d1155 0x30344cc47bd803e 0x20b66068ade903b 0x11c241dcc0d16a5) (w 0x7c5a54471803e 0xbde00f82f6908f 0x1aca429cc0d13e9 0x303465846b3981a)) (q (w 0x216e6068cae90af 0x88e00f8c0d0445 0x1bba23bc01f08ed 0x7c65246ef981a) (w 0x21b66068caa90bf 0x2b0201acc0d0069 0x7c4f14875981a 0xade60682b690ef))) (q (q (w 0x23ea43ccc0d1239 0x30343934889981a 0x139e60684e68e4f 0x64a446cc0d1369) (w 0x7c55f4193981a 0x226e00f8b98912b 0x32820f4cc0d03d1 0x1d9a44fcc0d003e)) (q (w 0x30344ab4767981a 0x22966068c109143 0x1dc2453cc0d1835 0x30342f04771803e) (w 0x7c57545e1803e 0x7c60680e29157 0x22b66068bbc81c7 0x154a3b7c01f0edd)))))) (q (q (q (q (q (w 0x30345854553981a 0x22c66068a46915f 0x126a459cc0d15ed 0x7c479449b981a) (w 0x30345ba48bb981a 0x7c60683d69183 0x23166068a7c87af 0x32d212dcc0d04b5)) (q (w 0x7c25b48c7803e 0x232600f88fe896f 0x2c82465cc0d1449 0x303464148cd981a) (w 0x239e6068c0a91af 0x1032477cc0d14a1 0x30344e3440d981a 0x23ee606890091e7))) (q (q (w 0x92a442cc0d1109 0x303408b424b981a 0x11ae00f846a822f 0x90200fc01f0991) (w 0x30345084241981a 0x23f660689528993 0x314247fcc0d1911 0x30346534901981a)) (q (w 0x24366068b949213 0x2eda489cc0d1309 0x3034340491b981a 0x153e606854e8d03) (w 0x13f2378cc0d0de1 0x30342ba44fd981a 0x166e606859a8aeb 0x163a174cc0d05d1)))) (q (q (q (w 0x30342d0458f981a 0x247610189de8b43 0xa9e18382a703d5 0x182c33d864d0206) (w 0x1e2a494c7c507b2 0x227c3c5492b822a 0x24ac3d387f70026 0x2e6c2ce83c89257)) (q (w 0x24be0b580550d7a 0x24bc2d5892b0e55 0x2472495c3850a2a 0x16ac1c28c5311aa) (w 0x244c0a98148923b 0x4c48e803b0046 0xe1449783d90c9a 0x140c231864a8293))) (q (q (w 0x14b459c86790d8e 0x26ec37f884b079e 0x16b2325cc530792 0x79c45d82a9087a) (w 0x17c428881531096 0x1c5c40186d31546 0x21543da852d012e 0x28f404182030e4e)) (q (w 0x1c4c4458871059a 0x79e08a8b390ce2 0xd0c4fb84150299 0x1e7451e808303ce) (w 0x524166864b0076 0x24bc00985290b56 0x52649583850a2a 0x14b429184030481))))) (q (q (q (q (w 0x13e4390800d0012 0x54c06385ff1352 0x2344489872315f2 0x16ac39b87250076) (w 0x1f02006c3d90c9a 0x341c3168af908c2 0x1cd41e788d511ea 0xf3462983c911b6)) (q (w 0x19c4113822f001a 0xb342e289af16a2 0x52439287370e7a 0x24bc00985290b56) (w 0x3649583850a2a 0x158c0a6842904e1 0x170400641498686 0x49c59d400d8292))) (q (q (w 0x234a093c3850872 0x53600987230406 0x4120f3c5f111a9 0x19340a681e70eb2) (w 0x1542ef83d90c16 0x53600685ab0076 0x140c42786210ead 0x9c622d821508fa)) (q (w 0x1e5401a8b4f0fe9 0x341c2f68ce4806b 0x11540418035009a 0xf64363867b04e2) (w 0x148c08584150bbe 0xf3c1bd83e1082a 0x2b342d58c530792 0xe1400681270a5a)))) (q (q (q (w 0x15742c64035829a 0xb0c1e183e7028a 0x8fc01283c70582 0x12bc56682bb002a) (w 0x170406e8a270bda 0x361c2800d006a 0xd639a87270f29 0x49e39588f10e41)) (q (w 0x1c9c3c588f10ec9 0x4c2bf8035024e 0x13c408f8c53079e 0x8c4de82530d7e) (w 0x170459d80c301b2 0x3423985130292 0x258a006c3850b56 0xaaa01acbb503fa))) (q (q (w 0xd400980c3001a 0x954033403589e2 0x1f4408f811b07da 0x8c00e80350212) (w 0x1e04253873e803b 0x4c4d9879f0ffe 0x3401d805100aa 0x49e1c282ba806b)) (q (w 0x2c7200ec01d006a 0x15415d4035802a 0x7406c83850293 0xc7419e8360829b) (w 0xd4129c3850a46 0xd606c83851676 0x36412ac3851675 0x2cfc0794271803a))))))) (q (q (q (q (q (w 0x19fc1b2813904e6 0x5bc00a85151586 0x14400d84290d06 0x158c2ec890b04a6) (w 0x53401a82711376 0x341c2801d01b2 0xb04162888c802b 0x13ac0288025029e)) (q (w 0xe142e0800d0576 0x3740a4801501ba 0x1b74006c385002a 0xaec02a83851376) (w 0x258a00ac055070a 0x36406e87d109e2 0x1bc200dcbb503fa 0x1e7c65b8753084a))) (q (q (w 0x5c25484f1023e 0x17bc20f816f0a12 0x26b42cf801b1726 0xe1402a83c910de) (w 0x37406c80290186 0x5600a800d014e 0x5e04c89110cdd 0xe1402a80150575)) (q (w 0x1ff450c8868802b 0x53c093401b8fce 0x95200ec25509d6 0x249c20f835d1386) (w 0xf3c0324035870a 0x12cc20a821d078a 0x7401a8385095e 0x19ec4d984e6806b)))) (q (q (q (w 0x49c028801307b2 0x346a00ec015003a 0x17b4177806589e2 0x13ec1ec860d0966) (w 0xd419e849f003a 0x12bc2ec851308e6 0x9400a8013001a 0xe142588385024e)) (q (w 0x11ca00ec3851676 0x21b43b240358a26 0xb8439d41278f2a 0x49c452873d104e) (w 0xca41e785df0c16 0xf34629810b0792 0x30c00683850b56 0xd400e802301b2))) (q (q (w 0xac2085c0150026 0x2fe43b587d50596 0xf6430680d90186 0xd4006801d01ba) (w 0x1ffa093c0150026 0x2d143bf4139978e 0x30c09381390ffa 0x42c00a801301b2)) (q (w 0x42e00e80dd006a 0x1fd2093c22d04cd 0x1db4395810f07da 0x30c0ea81e5007e) (w 0x4c06c83c901ba 0x14b40e28099002a 0x8c1c2810b1376 0x1e2a087c00d003a))))) (q (q (q (w 0x7140878765168a 0x7406e80d90186 0x260c382410f801a 0x288c47887948273) (w 0x125c09c85ad0806 0x11cc2bd850d0afe 0x4c5e3822b0f3a 0xf3c01480c3002a)) (q (w 0x343c4810f0792 0x3643b28023070a 0x4e600e80dd0f16 0x2fe43b58ba30fa9) (w 0x26438f41498026 0x30c00a8149029b 0x4e408780dd01b2 0xe1408589bb0a5a))) (q (q (w 0x526006801d0046 0x1ddc3fa822b04d5 0x22a451184b309ca 0x30c04c80170806) (w 0xf3419480dd01b2 0x4e408783c9079e 0x15ec24b89bb0a5a 0x8c1c281490052)) (q (w 0x40a00bc10b003a 0x42e1f689d50c52 0x1f5408588f10fbd 0x15ec2bf80170ed6) (w 0xf3c08781390292 0x36401180dd0792 0x5400e80c30052 0x6c385001a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220454363217926),(6,1794255),(9,1425454),(13,96723216208175473514856480),(15,7707615261103829493724513462353948),(21,72542412189929220768891024),(23,114363102503057),(25,13892812833),(26,129208053096655),(27,72845455256526777952116872),(28,61964384938171274156474513),(30,8006855315719552426126),(33,113259361722383),(36,14351922699557398528015),(38,126456119107681),(43,131957167767739),(45,68009715026031669142495374),(50,102265051357276),(52,594277112176592556479404564502),(63,14564114486),(64,968388831131959329),(70,117659959230487),(78,972895730905170071),(79,118477903405421912725274630),(84,17594266599438),(87,1013431426891849943),(88,66497856896849516015362202),(98,129207382007995),(101,981886983817388059),(111,66498963705999737239085204),(113,247617326522031693658044211226),(114,72541305038460888046321678),(116,8264934056631018258465),(117,981897974974750798),(120,1121523864993980569),(122,990903529190432916),(128,1288047087694594070),(129,1288047087694594062),(130,1288047087694561294),(131,1288046537603203086),(137,136129065503743931046839593349617379590150),(139,4746616225551979141648881107206158),(141,10470228001),(142,1117019163707261025),(143,10470162465),(144,1396148323836420134),(146,10201727009),(147,1396146123604934675),(148,8302025736698287300756),(149,1008927276434358305),(151,8117274542246364086417),(153,8302025743848468324497),(154,1277980),(155,132506923163803),(161,14905419600110310195234),(163,131953543487632),(166,391843406298734618),(167,123159195017249),(168,12081004712),(171,14228750536),(172,13208413748962376736809),(176,51509958133631061579194132508990234642),(177,10847144907794660253702),(178,10847144912192706764806),(182,119311441690777),(185,123709622509772),(189,130872971697813208642543630),(192,1612345298024603689),(193,127006882013353),(194,1008854700411584542),(195,126455515504777),(196,9150666051479267893455),(199,69823841746828046554751146),(200,1040455771220271273),(201,409860003831472142),(202,409860003831472150),(208,1342104577880981547),(209,1342130966160048171),(210,1342130966965354539),(211,106393737249296278226206736),(213,1085496714558021798),(217,1058448728514576526),(220,1117015867520909405),(226,12214255649),(230,131953946189999),(231,9150666051479267770566),(234,247715023680618510),(236,16108069005),(237,123709622419609),(243,16174415905),(244,7870322672225898957079418149060642),(245,1360113478899417102),(246,1360113478899384334),(247,1360112928808026126),(248,100067437764751),(266,136903762043084),(268,131953543487662),(269,1058472918307430542),(271,14832836817),(273,247611886318976968973818789919),(276,72538648572195291275821096),(280,11289668611578937106450),(283,13355924651156800397354),(285,1121523313157791913),(287,121510733349021),(288,47834259308566),(291,8523229028602338467990),(292,1085494518957351078),(293,1441218405239021600),(294,75264192533156596718952598),(296,544757696257672149703024877713),(301,71952335094390630085134960507564015639),(304,1396146674501828646),(305,1396146674501828630),(306,1396146674501730326),(307,1396146124410372118),(308,113813212414094),(311,136903761952921),(314,132506923425937),(327,1040449725315334286),(328,16711385121),(334,1116996623853338792),(335,481935193209544730),(339,792372901218956279758641651726),(342,1414163272303001642),(343,1414163272303001626),(345,32439284351002),(346,8117288054694178029595),(347,55617339480852335115362330),(348,131957033328807),(359,1711431637256331309),(360,4464548963384037736477),(367,4026990624),(368,58830784872486),(369,1085496716369961130),(370,4021867645710920941612),(371,1841990941372784663),(372,74962256185607570994757663),(373,4464548965583128100895),(374,1396148323769171990),(375,94909827478753528008081455),(376,10551947470165694996494),(377,1116976276981882910),(378,1121499123901980838),(379,1022662088029581465168818470943),(380,104580717400684026562592794),(383,94912114086816708009779233),(385,175925887434800),(386,175925887434784),(387,175925887369248),(388,175925618933792),(389,8523382168583801094294),(390,7626485623293390492850671692644386),(391,8302021240248908120221),(392,15089887040847741313058),(393,986406530055766216),(397,1805998431794724936),(401,113259898847265),(402,977399330801049742),(403,123709286916241),(411,12027664488512367419398),(412,12027736546106405347334),(413,12987052816778924843040),(415,1121523315976560841),(420,12987052816778589241376),(426,2454431560280994363615268649140258),(429,12986944725439192760337),(435,1085496717980688557),(436,8892371075658583056529),(439,1053969871657164975),(441,32040223946949319195189320),(442,1486246157188956235),(443,1558295504687964186),(444,1040449725315268631),(448,129758144340138),(449,8892389116448727556303),(453,13872496542763081728041),(458,53332219920413),(460,1837526379173314600),(462,842273747646120104),(463,6899906535768945041562),(464,537328847096122236276697055372),(468,130306826485965),(469,16106922017),(472,7785431122),(474,29319698144468330805903375),(476,8265136760400725508246),(477,1504246261309063182),(478,55497297290311987246705503494408912910),(479,1504245711217672206),(480,1040451375120113814),(491,299611716231585561064742584337),(492,432),(495,1040445322906222615),(497,116562259992721),(499,103915862761628),(500,8523238036351483216022),(504,1013430326775996573),(506,72845344589573134576918664),(508,132505379938449),(512,10551893420373096783894),(514,986399382491603098),(515,1013430876934242385),(518,856757880895007686586643243027),(521,11142297321521979711530),(525,8892317028064202793105),(526,120960977297562),(527,123709890977992),(531,7626800084242401993177477698617398),(534,4564086918519543738016916707672209),(536,1035949424760234190),(538,10551803340134145040398),(539,123709890822301),(544,2176940998273362272270),(545,1540279456911474758),(546,1540279456911474710),(547,1540279456911376406),(548,1540278906820018198),(549,69521536658088626178605256),(550,8080516178031825715357),(551,98967926169768),(562,32040223802814887383883816),(565,8356639990833826428392205388611609),(568,15052993577442018426905),(569,129207784661199),(571,297135835857889432578000748568),(575,1013429777355890889),(580,842273747042107549),(582,8302025738900263403673),(583,3221479453),(584,72844680538322124993282214),(585,1085484072456011919),(586,123159127375905),(589,544985586717909047),(590,1558296054712647754),(592,1558296054712582170),(593,1558295504352788506),(603,14315123814493904920648),(605,1058466322848104590),(612,32439351566358),(613,7505368117057443985594019069214804),(614,1396182408629755942),(619,31738066224962816346259490),(620,465522895184273126349768142905644115214342),(621,121510666248348),(622,1080993118353334442),(623,63778184716348),(624,1022436976610304150),(625,12987052816778052313120),(628,74961887160650264221007992),(630,1035941726299537583),(631,15772467355),(632,12483526717),(636,127008761258150),(637,102816552403098),(638,11807033231835579990048),(639,1585320401323098144),(640,1585320401323032608),(641,1585320401054597152),(648,194620672491619),(649,1884387),(650,1917155),(651,1040455223813529757),(656,557139516310153269815631093905),(658,98967926202513),(659,93468958605373),(661,747786514375157185341655736334),(662,1753174),(671,56826191963904516446953612),(673,1040455772025577647),(675,113652235457531251960594505),(676,1008909132612509726),(677,1621353597059530792),(678,1621361843598065704),(679,247724370401951767),(681,409868250168680467),(683,7248511035),(684,29319845736439718850330655),(685,616567892894588971334980010152),(687,9150666051479267508390),(689,127008090284239),(695,1121523315238363340),(698,6714970653592272502815),(702,1080990368231252039),(706,1751930493898842135),(708,69823399137573463825432678),(709,1058458625931436205),(711,50033618034741),(712,131957301805228),(713,53330340937759),(714,1085481322938507406),(715,247616118444883924500303011846),(716,10551929453568162258958),(717,74962256289203565623631904),(719,132505044115611),(720,2069045967446364228017054028128278),(721,30226355597675110175358982),(730,1121498574078992553),(733,1058470169864003759),(734,10552181678238582693913),(737,3858483556694606079812073033871099106724823046),(738,413),(739,4462667441652123926058495919726737),(740,15827770336038032629782),(743,1612415116274950179),(744,12618554831197564493894),(745,1121524412870746278),(746,119853277749278),(750,120960977576123),(751,428),(752,16949685412547915590730617876287471622),(755,17780452830676257372643791779796344850),(756,66524480462880),(757,424),(762,213857293451270),(763,1035945575932575886),(764,216056316706822),(765,218255339962374),(766,14315123789751604543522),(767,222653386473478),(768,224852409729030),(769,15089887040847405711394),(770,4464548965585007378464),(771,3449143),(772,3481903),(773,3514655),(774,3547451),(775,571983612963129055019895357466),(776,481939042305982543),(777,69521389070625237620080840),(778,463901001343385614),(779,27202970916779489044348934),(781,3318043),(782,3350811),(783,72542412068292992595918862),(785,16712073312),(789,1117015865104793657),(790,53332220182560),(791,14499591230488700059682),(792,32947139636544433371283490),(793,1769969634775760968),(794,247614305093061503704348508178),(795,113811198918822),(796,3186983),(799,3186987),(802,3350827),(803,2213825487468602064910),(804,247723820377620494),(806,3547439),(808,247603725700719154157431570448),(809,3186995),(812,3350835),(813,265743168031686678),(814,3039543),(815,13960339654),(816,3547447),(817,614054529363309102598229131288),(818,3221487645),(819,3416379),(820,35062206468091818094813210),(822,136355616063521),(823,10551929453568162258970),(827,2213825487468333629454),(829,3547457),(830,30790016974870),(831,8855477611153751400601),(832,767611684168065468537604784168),(833,129207382007965),(834,3187015),(835,360331405596942367),(836,1837523629186318408),(837,131957099651171),(839,4239271222677328702707396220436494),(840,9150517408498885935224),(841,53332488683552),(842,3318091),(843,3383631),(844,3481935),(845,3514703),(848,3285329),(849,129205234262173),(851,50583642497050),(852,3383639),(853,264949393471234821048244518918),(854,3449175),(855,3514711),(856,4464634531777025081376),(857,1441218403963764753),(858,53332421525578),(859,175925618802717),(860,534855082268526168386226962446),(861,3514715),(862,1044962122311065775),(863,15839551643),(865,8120893496),(866,3088737),(867,3514721),(868,3579064710499651502097),(870,396364600662482975),(871,124829265653040831970082903),(874,53332421574688),(875,175933739196448),(876,3449191),(877,3481959),(879,2957639),(883,3416427),(884,3481963),(885,136354475212833),(886,208914994790459),(887,481935193746825247),(889,66528238829624),(890,1053965465220816927),(891,3449203),(892,544985585912381469),(893,420),(896,1035928531555958934),(897,132503365746742),(898,416),(899,299613227610234533879222730786),(901,175925820325920),(902,481935743771099215),(904,74962256293718162583183510),(905,3383667),(906,126450683093025),(907,123623216985037856403873806),(908,8486488679886492393677),(909,463920795304517711),(910,1747451636638908488),(911,17594266632214),(918,10551893412126692425745),(920,123159932780577),(924,522468138336845856),(929,1630431714076123171),(930,14942272545964605792262),(931,128657893703713),(932,36574286124867380446691360),(933,1711543786435682336),(935,175929981050912),(941,544983937450442784),(942,119857237147681),(943,104580938887782969943646267),(947,70730425516595134570651674),(948,1040451375187288265),(951,963203790936997240536834424849),(952,435578046205519662110949182453532078579718),(953,123160135155913),(957,15089702383366206349318),(958,1855546824661360700),(963,1540281106246066198),(966,2140029502325308669958),(972,31133529438104465258635282),(977,1540281106246066246),(981,231455318491186),(984,481935193277063182),(989,747805852612901954708832616486),(990,1072086298937728802744458010638),(991,4021867635813772754988),(992,1824012831176761416),(993,130872972157180921396854798),(994,3506223),(995,1040432130981044275),(996,113259361976353),(997,32989308600346),(998,123159932805150),(999,9187559539076192723097),(1000,15033663521),(1001,117270269065076169429549090),(1003,411077715827796721407849408258558233034758),(1005,67706708771828323725033504),(1009,1837523630058872904),(1014,409871001766641678),(1016,9150593984536695742522),(1020,14942074387581001416719),(1025,14351832620417824284678),(1026,26391433527334),(1027,940869492616817987341735567432),(1028,436899196801646618),(1029,1825612476385536330874805383479311),(1030,136355548692536),(1031,66527433523256),(1032,11806758476523107713056),(1033,50583642456090),(1038,86446239720617418101612566),(1045,203424282624101),(1046,10551893412126692392977),(1047,100954161428869262558674958),(1053,544988887400505424),(1059,8782530964222715566986650928168974),(1065,8121057372),(1067,960738189015586722443776229393),(1069,463919145969901590),(1071,15052993577442018517068),(1080,3383583),(1081,3357573164581626568726),(1082,48384350666774),(1083,23575750736072334194630662),(1084,7785300018),(1085,106394622792095407274688544),(1086,10551947470165694996502),(1087,1058459725644046478),(1088,6825511497648914481166),(1089,3449209),(1090,4464634540573118095392),(1091,8264979067335235330075),(1092,4280081524296276901920),(1095,36574286124865180886564896),(1096,103916332548273),(1097,8486484160886587252763),(1098,123323420558933362301591584),(1099,11142914397690499817514),(1100,1842027227269890082),(1101,5821299173575732080023232848306202),(1102,1080990366620311591),(1103,3689560502618242146321),(1104,436899746691670033),(1105,15839617254),(1107,4464548965585208705056),(1109,17531416866987304116436998),(1110,67707889642654075285930006),(1111,65894058065251029718655002),(1112,414381197524164634),(1113,86441553765684210439544854),(1114,3547423),(1115,1058448728514674830),(1116,100063678767134),(1118,31738066224962816346284066),(1119,136353267228750),(1120,2176927492972508094490),(1121,1080983769818849307),(1122,355810211233259546),(1123,30226724577590380878692386),(1124,2028481147634191950832189986496518),(1125,2176968032515577339926),(1126,481935193277063238),(1127,1080993118353457324),(1128,11142315338119512449038),(1130,15033565217),(1131,66527030894679),(1132,2213825479221526577166),(1134,1116994972370288697),(1135,1396182408629731366),(1136,175925820325936),(1137,118211527385238),(1138,981897980947316763),(1139,544988887064903712),(1140,2629947),(1141,3578934093467349237791),(1142,1693419988130242616),(1143,6775032974612055878588697816588305),(1145,123617129618051872816644128),(1147,104576031409769848825667615),(1148,118761684885527),(1149,1116992773346951200),(1150,50033685356566),(1151,53332421509152),(1152,10551893420373029634070),(1153,86322065391674),(1154,2176940997723270815758),(1155,14564376787),(1156,10551893411576601034759),(1158,59380809392170),(1159,1445722008624758840),(1161,11142315338119445266446),(1162,463901001410535438),(1163,11745468561),(1164,1058472919918108847),(1165,4026990640),(1167,9150593984536427307062),(1168,3416445),(1169,100617193595030),(1170,16174022686),(1172,2176931999320511864846),(1174,1008872843763195991),(1177,1062978718233223343),(1178,1414163272303042586),(1179,3416411),(1180,1085481871217631337),(1181,102816552444058),(1182,1040432130981970062),(1183,1040443126635159694),(1184,7896143326083057901743),(1185,1035947767908458579),(1186,10551803340134145040406),(1187,32947139713105627372126242),(1190,1040432681274695830),(1191,128649773473822),(1192,1053968771675086944),(1194,1040455772025569454),(1197,1040432681274720431),(1198,66524144861216),(1199,1058448728716075162),(1200,123159933321309),(1201,4026925088),(1202,131957301846188),(1204,120960977649876),(1205,8265132240304329556001),(1206,120410080493651),(1207,792727553399988360),(1208,208915330203708),(1211,102816753819802),(1212,119310837670039),(1215,1504253408134668358),(1216,16643956766),(1217,3416435),(1219,1117021357562339383),(1220,203417771982898),(1221,1396148323836420118),(1222,136349642858551),(1223,9150639005139001606187),(1224,837770698043064486),(1227,13208332681418425950255),(1229,15772434587),(1231,15772434575),(1232,136351656124446),(1233,8892339564757392293904),(1234,131957301944492),(1235,1116994974383554617),(1236,1040455773166624934),(1237,2176963524517836308502),(1239,481918149437308975),(1243,1035946125889749142),(1244,1013428127551529110),(1246,13960339611),(1250,120410617782426),(1253,3383355),(1257,6715263390866586460175),(1259,1080957378722119729),(1260,15235342503),(1261,104576031436796394391986205),(1262,846849518089044367295929499720),(1263,3959816224),(1264,3959832618),(1269,14765744338),(1272,916185040805901156987932467227),(1273,136351656615990),(1275,1040449725517127830),(1277,355810211233259542),(1278,26296202859679909463449626),(1279,7453272829182474403985),(1280,824254950284402785),(1281,8892389092256384262289),(1282,32989308665882),(1284,15100985398),(1286,1116992767172804638),(1289,136355549462585),(1290,8486466158589753508040),(1292,1441218405171912736),(1293,828762948696719399),(1294,8560329705974331457736),(1295,1008919572671488015),(1296,7707602883516714553753683089489954),(1301,15839617250),(1302,1693481561117065304),(1307,1080993118353318063),(1309,1711497066184605756),(1311,12322861933837510909966),(1312,15385107033860587872338),(1313,981903480452710550),(1316,409860004838113311),(1317,118761685434439),(1318,1080993118353596618),(1319,1080993118353457354),(1321,16617195862012337906097615151594356742),(1325,131955220144143),(1327,113812742299790),(1328,203421664575586),(1330,32989308706842),(1332,103371644061157803948630038),(1334,113652309244507546731610184),(1337,1630361895557636173),(1338,990895282651824271),(1341,981903480452710598),(1343,1085496717511073962),(1344,12618036865563303231567),(1345,1085494518957662409),(1346,14353233284986947026994),(1347,13318999609771288756258),(1349,972895730301067417),(1350,1044962121573015718),(1351,1378133375638200343),(1352,62266542601536204991356950),(1354,708167596529302768272017711126),(1355,111838108835818465202454612),(1356,1085496717980950733),(1357,4280081524847911862304),(1358,120960977551517),(1359,65288746528717261354746001),(1361,102266863665302),(1362,1121523315238314134),(1363,66498484090639526938230929),(1364,1540278906014392339),(1367,129206576603278),(1369,1504280895925338182),(1371,175925820260384),(1372,130306826453197),(1373,8523413693780991590574),(1374,120402764980251),(1377,1044962122311327951),(1378,8486479672687237652682),(1380,1058460275534569670),(1383,6368939089060312379136007819632686),(1386,1085494518890553551),(1387,1080992565912002603),(1389,203416228257845),(1390,108816532386240517144068136),(1392,129207784571087),(1393,8523382168583667310797),(1394,1058472920455176334),(1395,14315123789751940145186),(1398,1630397080533745738),(1404,14905419600110645796898),(1405,102816485294234),(1407,16711598134),(1408,208915330203707),(1409,12986944727088460570656),(1410,1058449279075868826),(1411,136349642858526),(1412,206716307046488),(1416,1085463728604979342),(1417,28723388447),(1419,203423811911730),(1420,16711942240),(1425,1117021358502240355),(1426,11031603344631304355874),(1429,1843230),(1431,3652689537967054798854),(1432,8855495625552529277082),(1433,102816082436126),(1434,206716307046456),(1437,120410886193306),(1438,381),(1440,123709890822174),(1441,13651707639209756770354),(1443,12322888959833724805134),(1444,8634004010904221769771),(1446,131953878859803),(1448,481918149437284378),(1451,96768768688283),(1452,6936818044912748806298),(1454,120406858768467),(1456,1040455773099507878),(1457,8375664084311025746090),(1460,1080977166776803345),(1461,1035947775492735126),(1462,15100739608),(1463,9150566928848098377817),(1467,119856431841313),(1468,1053968768856514614),(1469,127008760971369),(1470,102816552272015),(1472,8043618185727237677083),(1474,13960339627),(1475,129206643695786),(1477,1035907085977788447),(1478,7674777867757506666632),(1480,129204428857489),(1483,1080981022584717456),(1485,11812593830),(1487,72544293924472767756083348),(1488,1085491219280551951),(1490,16107405345),(1491,65288783476248604570755208),(1492,927841582420713487),(1494,1612347497450889254),(1496,203417772113970),(1497,851282596503937190),(1498,11812593819),(1500,1116991675178483832),(1501,1058472370632253585),(1503,13355924648408021327914),(1504,1058449279075877039),(1505,968375087236792473),(1509,124806650757288),(1511,111613048217770),(1513,11437819043063127269414),(1514,103366643761295),(1518,487304289940056460222226387314046782455842),(1519,1040432130981970075),(1520,13651576987533643063346),(1521,1035941169831927838),(1524,777520038636113978410867761199),(1525,927840490828922958),(1526,8486430115490425069607),(1527,1630361895557537869),(1528,8265123242997524987979),(1529,1558295504688332826),(1530,1035927981665935533),(1531,103907808698394),(1533,1035926881885814886),(1534,65889777844154731103141894),(1535,11437373169657520111647),(1537,1085494518957400239),(1538,131953878032435),(1540,1053968769124950074),(1543,1085496716705767622),(1545,1837534625711849512),(1546,126454038577185),(1547,8744693534779314937998),(1548,1932087675817869326),(1550,24830951459),(1551,1414190210337841178),(1553,13872496542762075299913),(1554,9150593986729276547159),(1555,129207784661167),(1557,12618036867212570648598),(1559,127005875372207),(1561,7600878292668978028559),(1563,1819512527466627115),(1564,10884029392041627942946),(1565,1558296054712688666),(1566,108816532174561988472799270),(1568,9150512881256066441231),(1569,1080992568059813967),(1571,67133518578305132504567109716080394274),(1578,8117414155484147163281),(1579,1585320401255989280),(1582,123323642009937538569273382),(1583,59485386955573298366970991795922845730),(1584,103916131229862),(1585,86441553765684210439553055),(1586,57494912166266088324436131545224568858),(1588,1116992773615460380),(1589,1117012562409168989),(1591,16107307041),(1592,74962256293718160435437736),(1594,32947139636544433706827810),(1595,1711431636585504828),(1596,1058472370632253615),(1597,113260167282749),(1602,10404369013427910443035),(1603,1058472920455176367),(1605,12765556774406822780959),(1606,104580717454789893985386522),(1607,1414180314733232159),(1608,131953476337832),(1609,1116992772810154000),(1610,129758144454826),(1613,1080983767805583387),(1617,206716307021912),(1620,8043744286519219970071),(1628,3758489632),(1630,66196547657538609962229900),(1631,55315034689386229911437448),(1632,7969817691493806317718),(1633,131951059394575),(1634,65288783476248604570755222),(1635,16949685320931284633034605010952142854),(1636,7674566196924947480712),(1638,15975362285431414972430),(1640,1117005969499996217),(1641,8043613682685285965914),(1642,12322780866295170981919),(1643,136349643374625),(1644,13208350699117684908079),(1645,927843781712404495),(1646,131956427989023),(1647,16107962401),(1648,9150512885652569923662),(1649,842273747780182166),(1650,1116978477548707933),(1651,119857236893723),(1652,927827291655610446),(1653,131951865110621),(1654,8855495615104014434446),(1656,15033630753),(1659,129207784521915),(1661,1950091077398822929),(1664,1040455771018895529),(1667,53332488618016),(1668,16644964449),(1670,83015275634714),(1675,945838393240854617),(1676,11745411121),(1677,8120926268),(1679,10469777441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501434 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135a00ac0830209 0x32e41e982450386 0x239c379880f0b26 0x17d438e40178232) (w 0x15ac0e0878c803b 0x17aa085c371177e 0x1012087cbad0db6 0xe442cb413981b2)) (q (w 0x16941314149869a 0x258a0b7c2830b9a 0x14c58841c18212 0xa2c2fe41e582d6) (w 0x1d3c4b18cb905aa 0x90210ec5c50ce2 0xec0fd42458816 0x1a44fe83de84a7))) (q (q (w 0x1a646187ff0456 0x1b1c2228b5d09fd 0x95633886790d52 0x1e2a131c5f50bf9) (w 0xc4033426b8232 0x23540278d1f0212 0x13cc46a83f909e6 0xaae25986a684e3)) (q (w 0xac6319869f07b9 0x2e9c05c8481014d 0x38c4b140a780f2 0x30642ef40b985ae) (w 0x6d464a40e38662 0xb2e60287e88577 0x253216bc90f0611 0x23a41254247848e)))) (q (q (q (w 0x135c2e5435d926a 0xeec1c78d0686c3 0xd962ef869b07a2 0x17fa1bdcc2f0025) (w 0x20bc42043c3810a 0x27e2fc809e878b 0x19421e3c4b910a5 0x237c16382c902ee)) (q (w 0x4a1eec24b12ba 0x1ef41ec43e1918a 0x9c61098270884b 0x752214c5f90d19) (w 0x75221ec9ab19b6 0x56c2fe88030b0a 0x7ac0f6819902aa 0x158a0f5c3d90c9a))) (q (q (w 0x55a01ec28f007a 0xdfc20244618682 0x1fd466683d8892f 0x1c54424449f9096) (w 0x9ae13587f4894f 0x7e40fd818b089d 0x12a654e87d08317 0x90c18081eb0025)) (q (w 0x65c2f284c913fe 0x278438480fb01f2 0xb3411589cb140a 0x1f443d788450f2a) (w 0x2a320f5c8d504d6 0x7c448a84a70aa2 0x1ac009803b03fa 0x4241fc827100c6))))) (q (q (q (q (w 0x33c400887d10062 0x7ac1d5825711aa 0x342424f801283d7 0xec02781fd0af6) (w 0x1ac0e581d3006e 0x238c0a8829900c6 0x28465f8a9f017e 0x12cc08481eb038a)) (q (w 0xc4269816d09a2 0x2354678823f0022 0xde3e880d90952 0x4bc07980791121) (w 0x129422941cb8062 0x18c03083590396 0x32f40b681570022 0x424018802706fe))) (q (q (w 0x36446a87d119e2 0x45a01bc7d1006e 0x2fd44eb80130086 0x224416e853d0142) (w 0x3cc1b1835911c6 0x9c193807907fe 0x4a41cd802d0042 0x142c4f584af082a)) (q (w 0x17c406c85150902 0x3426786830212 0x10bc4f54021806e 0x49401880ef04a2) (w 0x42426780d90042 0x17c45d24021806e 0x8601b802100c3 0x6201bc45b0ac5)))) (q (q (q (w 0x660318067031a 0x1e7a08bc2cd1a35 0xfec094cb6d0222 0x74e3438820831b) (w 0x240c3f78cdb0f61 0x1e720f5c0c316a2 0x24f400981eb03a6 0x28422b8329068e)) (q (w 0x42403d80df058a 0xa720e9c02109aa 0x2ee05e80bb001e 0x7ae532843d0f15) (w 0xb7402e824f014d 0x1ec0978917176a 0x4a053c32709aa 0x2ec04180a703d6))) (q (q (w 0xa42bd81d3038a 0x2e7c16280c30046 0x1ec29080df025e 0x8408484d50bde) (w 0xc9c1fb83fb079e 0x29e0c683f302e6 0x1e2a05dcce714c9 0x71405d876d021a)) (q (w 0x8405384f10102 0x2e5c2408a428103 0x299417e84c8814f 0x34405380830177) (w 0x845bb81150e56 0x1e7c04081250be2 0x284521418d8be2 0x17c45cb818d038a)))))) (q (q (q (q (q (w 0x8404081250902 0x63619084188103 0x55c1dc807b025d 0x28446a87d1031a) (w 0x1a1c3e641d399e2 0x4c2f686eb1a36 0xa4190893d07fa 0xb340e984190046)) (q (w 0x1254010826b079e 0x2041ac83470652 0x1cc41e788cc83a7 0x20419484950042) (w 0x28ac29d8aa283d7 0x5b41d281eb0e8e 0x33c405081d308aa 0x74e1ac83470102))) (q (q (w 0x11f424383f90be5 0x126a0f5c8d519e2 0x84398826b059a 0x17b41fe41f1838a) (w 0x2ac0744251874a 0x2e1c09781cb004a 0x1afc2f683fd0746 0xc467881091456)) (q (w 0x1bac12888d50fa2 0x2041ac81d303e2 0x17b40c683fc804b 0x7c4375802508aa) (w 0x840e981eb06b2 0x23343a340258102 0x8439883cf004a 0x961948081092a)))) (q (q (q (w 0x33c40b6818d08b1 0x246c0fe80e8831b 0x3bc14182c50046 0x28405681c501be) (w 0x84084818d016a 0x121c37580250fa2 0x33c40b683a7043e 0xad405d40ad8102)) (q (w 0x115c22980830856 0x8453d40b58212 0x2d205dc025015a 0x1f4401880bb00f6) (w 0x2a2c0e2826b11aa 0x2046788025015a 0x23541f78cde804b 0xfac6374081804a))) (q (q (w 0x96040802507da 0x2064dc833d0139 0x120404ec50b086e 0x42409288d5023e) (w 0x2d60868134815b 0x142c0408b41086e 0x22c205dc0250212 0x2f0c31540e981a2)) (q (w 0x14c009418d84f6 0x178c49c85ca83a7 0x63448d81fd0b62 0x21341668c8f0442) (w 0x1c1449086670232 0x7ae37585c50dfa 0x7ac3ca85d5022d 0x84398826b004a))))) (q (q (q (q (w 0x55a05dc0bb0dd6 0x2b4242847d005e 0x27205dc0bb004a 0x33c408d802f02e6) (w 0x9408480ad0176 0x2b614686c2813b 0x142c3ff84b30ebd 0x177c35d80ad08b6)) (q (w 0xc8c01085f10212 0x274678802516da 0x15fc42940bb99ae 0x116c2858a2b0966) (w 0x335c05d8513015a 0x940848cf116da 0x233c0138c168177 0x7ae2858a2b149a))) (q (q (w 0x14ac0f8c04f0025 0xec018806b03fa 0xf6432681eb1992 0xd7c5b580a118de) (w 0x10c418e84db14f6 0x120428585f10896 0x27401280210212 0x1bb20f5c5130176)) (q (w 0x15fc451421f8b62 0x1bac2e28709043e 0x172a128c1eb04d6 0xa8c38384df031a) (w 0x16a42048221044e 0x16042c182370c22 0x1b9c3a387430a1e 0x1bac2d887051306)))) (q (q (q (w 0x1bac384821f04a2 0x125425385c50dfa 0x9ac0108731013a 0x1a2204ec0bb03d6) (w 0x245400940bb8c06 0x18c0fe85250076 0xc403c80ab00d6 0x22440118066831b)) (q (w 0x7ae01880df025e 0x424050818d0389 0x18c01181ca831b 0x115a035c03100d6) (w 0x8c1a380ef031a 0xc424384a7029e 0x33c43e8806b0022 0x9404e85ef11aa))) (q (q (w 0x8640f5418d8212 0x115c0b880ab03f6 0x26f401483471516 0x440c680670396) (w 0x121c010806b001e 0x1f4401885ed19e2 0x9404e85ef11aa 0x2cc2ad40678212)) (q (w 0x55c1dc800f0866 0x1dcc309802f171a 0x23543e8802100ce 0x942f78cf1090e) (w 0xbe04e85ed0212 0x2d02033c10d1681 0x142c3b48517016a 0xbc01280210212))))))) (q (q (q (q (q (q (w 0x27668d86ea805f 0xa6412682b91545 0x29940e280a11516 0x12cc135809d0bda) (w 0xb3439880d1005e 0x276017802104d6 0x346c37585ed0755 0x9ac166809d0f2a)) (q (w 0x7aa04ec02f0966 0x1ec05e80df049e 0x42405084550832 0x23543e880250042) (w 0x2fda059c09d005e 0x2f607780df0186 0x106422a80ab00d5 0x1f44012810900f6))) (q (q (w 0x8404e802f11aa 0x42405981c5017a 0x1f44018826b0042 0x8604e802f11aa) (w 0xe82035c2130025 0x4244b580f70046 0x45a04ec8d50fa2 0x9ac012809d0966)) (q (w 0x1f4401884870dd6 0x276010848111aa 0x171a055c4b312e1 0x1c1449080ab0396) (w 0x2ae46a87d10212 0x12140ab80250046 0x120424386eb08fa 0x2ce04e82c50042)))) (q (q (q (w 0x2f62bf8b3d043d 0x1f44018812b0759 0x39c05540df91aa 0x18c05b80bd01be) (w 0xc404e82c50166 0x235413581570dd6 0x11f424284870fa2 0x9408480210902)) (q (w 0x335c22d80ac8043 0x33c45b685ef005e 0xb6407640218042 0x12245ac402580f2) (w 0x51416d80d7035a 0xbe3e880210296 0x5b466f821707e9 0xbc0a8800f0212))) (q (q (w 0x2763e888d519e2 0x843e880d709f5 0x2ac0508a9e8157 0x33c446a802f02a2) (w 0x35c012809d0212 0x4240108cf10fa2 0x25bc10b8cde813b 0x940a8800f013a)) (q (w 0x33c4010810901ae 0xc401788d50fa2 0x346a007c7d111aa 0x10bc193402f8966) (w 0x106204ec50b01de 0x27604e84cf09aa 0x4bc285807b064d 0x445be806280f7))))) (q (q (q (q (w 0x28403d8507086e 0x35c018809d08aa 0x3c24080210212 0x18e1f68c6e8023) (w 0x1ee08484370a16 0x47c09a80670265 0x3c040807b0236 0x46c216812480cf)) (q (w 0x120423c850502e6 0x19e007810900ce 0x35c4de83ed023d 0x17c4007802100ce) (w 0x225c0094067801e 0x106420e84fa80f7 0x65c0d8807a8103 0x324c08a89a080f7))) (q (q (w 0x88403d82c2813b 0x1ee1ec867d0c9a 0xd64545808108a5 0x141c09284810042) (w 0x19c00785f1172e 0x1ec04180a68103 0x4942f781c5013a 0x2e5c04081570bba)) (q (w 0x3c28380670be2 0x28466040a78042 0x3cc16d8151014e 0x2040ab83a7004a) (w 0x19c0848507172e 0x120401080d70be2 0x1ea040c00f024a 0x20c05081c5013a)))) (q (q (q (w 0xc3c285851716d6 0x42409284810102 0x3c2f785f100ce 0x4a2010c02101ae) (w 0x3c2f880210022 0x22c2007c00f00c2 0x1162008c2cd0972 0xab2010c457064a)) (q (w 0x17f40f4819904b2 0x9f417e88470092 0x126326830104fe 0x18638f88f91025) (w 0x19e38e86850671 0xb8203dc0cf0e3d 0x4a040c005000e 0x1e1c421409d841a))) (q (q (w 0x2ae1da80a8814f 0x4a056c8110025 0x5bc22240b38366 0x2de44186070d5a) (w 0xd34003839109b1 0x1c7c05486930d5e 0x22b441b85df10ea 0x2f647e87ad1072)) (q (w 0x18b440d87a90291 0x2a400380ab0d26 0x177c35784450e3e 0x1abc40c844701bf) (w 0x2122073c5df10b6 0x39e073881f0156 0x12da076c00710ed 0x1e8c1a689dd0d0a)))))) (q (q (q (q (q (w 0x177c349862d0d5e 0x39c5f1887481df 0xf4c2d18a8081cf 0x25c356869912fe) (w 0x1bec2f586930c5a 0x18f2079c33110b6 0x46e0b180f78bfe 0x2b3a094c887106d)) (q (w 0xa6c662412b85f6 0x50c1648856825f 0x41404b85ff0bea 0x1b2c33d88b50d66) (w 0xf543648503019a 0x1e943f08c330e52 0x2dc05341458fb2 0x64463840a78d5a))) (q (q (w 0x52e04c82ec8293 0x1fcc0abc7f10da9 0x5be2318c5682c7 0x18020b8c4630da9) (w 0x202442f8091012e 0x1f620b9c0ef0b42 0x1f8404c87a501e6 0x39e07388630132)) (q (w 0x19c44ef812b0e15 0x63638286670b8a 0x116c07c82ab0a15 0x1abc08487a30482) (w 0x7ba0ccc40b0bbe 0x19a20d9c13d0276 0x2e040b941cb8b62 0x1c144c18c1d0fbe)))) (q (q (q (w 0x168409441eb8816 0x30740f580990cde 0x1c1430589831056 0x7ae296840b0bbe) (w 0x1faa106c18b1299 0x14b43ea891f028a 0x118c06f86cc828b 0x51404c85991882)) (q (w 0x37e29685df0c16 0x1d0210bc2cd1419 0x86640087a1120a 0x1d3c3f58c410b31) (w 0x19ec2ef860b01be 0x1e2a06fc52d07b2 0x1a0206fc0df042e 0x1d3c57342179872))) (q (q (w 0x7de0fb8012849b 0x2172127cad703dd 0x91c10642519946 0xecc250420d82d6) (w 0x2c4462042479a0e 0xec10642598076 0x182c38f81030106 0x28455142718bbe)) (q (w 0x20040b184b90fb6 0x9c4094816b01a2 0x277c0fe8c2e82c7 0xd820b1c1630fe6) (w 0x32e4271829b85aa 0x200412585b10e9e 0x3445c087a7134e 0x19ec2ef86c70252))))) (q (q (q (q (w 0xa762e286fd07b2 0x182c08184b9048d 0x28643ef42478bbe 0x91c3fa884f0547) (w 0x1c1449b8529053a 0xa760b183d90cf6 0xf54155c45b11dd 0x13241ee830d1952)) (q (w 0x138c115824b0386 0x210c3ee82230506 0x1eb441c88370fe6 0x182c2948163053a) (w 0x19ec2ef86c70d36 0x171437e83d90cc2 0x307c172416383ba 0x128c1b6821f11ae))) (q (q (w 0x1bac20580d111ee 0x3c296873104d6 0x24dc333852902c6 0x1a220b1c7051242) (w 0x1b54453889908d2 0x138c3de82010972 0x4a43fb88011606 0x1b1c30588c505e2)) (q (w 0x4c02581b30bbe 0xa761ec864d02c6 0x1804369851111ad 0x103445988f7012e) (w 0x14b413586eb0816 0x24dc294829d001e 0x177c357860b0e0a 0x58c009804b0366)))) (q (q (q (w 0x59214ec3d90c9a 0x152c2d982c7110a 0x1b943448ae70c76 0x2430085f50bf2) (w 0x2c66a42b58402 0x311c34a85ff06ea 0x244c154c1ef0552 0x33410081ff056a)) (q (w 0xd944628a95054e 0x1cc43f9884309c6 0x6cc14e8839106e 0x19340b180130096) (w 0x182c34d86c70cf6 0x1c142ef83d91306 0x135a0b1c3af0a52 0x1b0c2e582d508ea))) (q (q (w 0x1d3446e82df1972 0x16c42e286fd0f4e 0x346446c429d9002 0x5ac30782590106) (w 0x1fac16689348573 0x58e2f8816285bb 0x2074172c0830c1d 0x1f1c64740cb8196)) (q (w 0x21f4312866710e6 0xbc6166835c85db 0xbb2186c213185d 0xb9606882cd05ca) (w 0x1d545b7828d0eb5 0x94c46c42ed9086 0x25340fe8083036a 0x94e0b58cd3185e)))))))) (q (q (q (q (q (q (q (w 0x248400f80e10195 0x19cc23a846d10e2 0xa3438586b10ce2 0xb34129875505da) (w 0x20e40b581ab0b62 0x1cc2065c8430fe6 0xec1bc41ab8be2 0x5cc4d183c884a7)) (q (w 0x102c5f98c1d06d6 0xfc147852d1056 0x24dc4c180830076 0x14a438281950326) (w 0x22bc009432381a2 0xc960b188e504e2 0x4a436a8c870fe1 0x1efa193c27101a2))) (q (q (w 0xd4c1c984690392 0x23fc36a83c718ee 0xc8c40087f50b62 0x1c1449083270026) (w 0x17c42b0832502c6 0x3440ab81288393 0x55e0b582711352 0x12e434980370a59)) (q (w 0xc8c40087f502de 0x177c36381570026 0x72428a832502c6 0x28643ec41578be2) (w 0x1b0a0b7c7ef104a 0x64a0e4c801134e 0x116c0e4819504a6 0x17c40f542538ac6)))) (q (q (q (w 0xf6433d816f04a6 0x55e0b1852902ae 0x94e52482e50025 0x32e06585151805) (w 0x5b423e84931591 0x2b5441b82ed007a 0x2aba191c5630686 0x2ecc4c8807914ea)) (q (w 0xc944ec8ae0864b 0xb443ba82ed0cbe 0x9ec41b86050966 0xc8c2968c250eb6) (w 0xb463f982cd1086 0xd243998cfb0d95 0x20dc16883cf07de 0xc8c29680131086))) (q (q (w 0xb462f887f3059a 0x1fe440180090209 0x22d457c8ae70bce 0x277c5a8822f044e) (w 0x20fc0cf89af07b2 0x1eb4065801305a2 0x205c3f982cd1072 0x32a2065c15702c6)) (q (w 0xb3432d875b006e 0xa0c3f98163102e 0x55c42180cb0fba 0x32e2f88494806f) (w 0x1d1a0abc5f104d5 0x4c166827516a2 0x55c06885f103ca 0x58c06581e70356))))) (q (q (q (q (w 0xb340e54163806e 0x14b413586eb0252 0x6ac2f88119001e 0xde01b8163038a) (w 0x58e06882e507c1 0x86a0e5c2710025 0x58c411404f809e 0x72e46281ca82c7)) (q (w 0x21020f2c16b1545 0xdc0b1c7ff02c6 0x177c35d824685a3 0xbc43ec424781a2) (w 0x1ffc0688247104a 0xdc426803705a2 0x1ffa168c0371082 0x2822129c253006e))) (q (q (w 0x1ffc06882cd14ca 0xb4601b82d104a6 0x2102172ca190fb9 0x14b2168c03705a2) (w 0xbb622d84630ac6 0x94e01b82531081 0x284c034803b0325 0xb4401b87e90ffe)) (q (w 0x1a601b884104a6 0x235c384850d1475 0x310c16682538b8a 0x1ffc420886b0b62) (w 0x3c29680371046 0x20c50d42d180d2 0x4c50f890103da 0xc04502822112b6)))) (q (q (q (w 0x193408c827b05fa 0x662191c3d9116a 0x117c0334325879e 0x23f4083834f000e) (w 0xf6445a89010482 0x177c35d84a3071e 0x1322003c6a70816 0xdc66e40678506)) (q (w 0x14402d410780d2 0xcc0848c6f0ec2 0x1a408882d1020e 0x318429f4033806e) (w 0x14940148031014a 0x5ac0fc893d041a 0x2af451f403780a6 0x1cac0e580411142))) (q (q (w 0x177c34d87ef0fea 0x2a401d821a80a7 0xaa2034c1e50106 0x177c34d80cd056a) (w 0xf6432681b30152 0xd9446281ff0402 0x1cbc3a0873709c6 0x10c49482030e6a)) (q (w 0x260c02980690026 0x14a42e287050d82 0x14e01985610932 0x1a61e884c50a01) (w 0x180c083c4711129 0x19da154c069050a 0xa24142816515f2 0x1a4464889485a3)))))) (q (q (q (q (q (w 0xb4438586790d8e 0xb9c2fc85ff0c76 0x198a168c2cd010e 0x346a193c2270552) (w 0xcf63b684f1098e 0x2be431887c110a5 0xd9410081ff0e9e 0xc340098cdb0f7a)) (q (w 0x1fbc40087f509c6 0x19ec2b087f70f4e 0xd1e2e286c107b2 0x16e41138be10e95) (w 0x7fc38582d10cc6 0x27ec02589290402 0x30c066830d0026 0x1ee4412884f0396))) (q (q (w 0x19ec12b852910ba 0x260c2e2870907b2 0x84c5c8434d8e0a 0xd660f087ca8427) (w 0x1ea4401824d13bd 0x93602580451036 0xd7e3a78a211a35 0x8040ff82cd0b62)) (q (w 0x19ec12681b3054e 0x171438483d90c9a 0xb341ac89de854f 0x84c00982a70206) (w 0xf6445a8347069a 0x14e2b0803300a6 0x21c4490867106bd 0x81c46342138c4a)))) (q (q (q (w 0x25742c988a108de 0x20043d387f70392 0x172a1a3c9a70faa 0x231c26b85010d8a) (w 0xd36447846f05a6 0x1cac3fa83470fdd 0x16143b7434780a6 0x19ac2fe860b06b3)) (q (w 0x81c102812b04fa 0xd7e2ff86428257 0x196c47580950346 0x81410c80cd0256) (w 0x1fac3a08c410456 0xaaa095c85d0f72 0x177c31688b50d36 0x197434041a387b2))) (q (q (w 0x37a10cc63d188e 0x1a0a06fc3d50346 0xaae22b8341047e 0x51448f82870eb5) (w 0x10d4041876b0556 0x8141038213105a 0xcc3d2807f0e52 0xd1c16680530ac2)) (q (w 0x1f0410c41458b62 0x5fc1ab813d037a 0x23ac3ad87390a36 0x5141158283110a) (w 0x4ac29482cd0b62 0x1584029834713be 0xbc407f865a828b 0x4ac0a28c330506))))) (q (q (q (q (w 0x1584029834713be 0x206c0c687d88257 0xd1c02985610256 0xd5c490801e8257) (w 0x22140a2c6730846 0x2864220875b0e72 0x10416685b10456 0x206439a87df0c56)) (q (w 0x1d02020c845109e 0x81642e87b9113e 0x1cba103c2a71189 0x81c40d87a9113e) (w 0xd1c020812b040a 0x14c2b080330932 0x4ae4ae88008083 0x1bf423782d30535))) (q (q (w 0x1e9c2e281c905be 0x81640085b1134e 0x4ae3ea87f50256 0x63210cc0530a52) (w 0xa6e3f5885d0ac2 0x974326858503d1 0xa6c4fd83d905be 0x1ee441287eb059a)) (q (w 0x1a9426541e990ba 0x1f0418d84630da2 0x1a427184c3084e 0x248444186c712e2) (w 0x19cc33a86790e26 0xa6e2d887e10ce2 0x71c2f189cb0e11 0x2adc385817d0ca2)))) (q (q (q (w 0xb342d8829b0e9e 0x126429487e10f4a 0x18043f1429b8ac2 0x4f404a846f0a36) (w 0x1d6c4428739019a 0x16c417888eb0cb6 0xa6c1158283059a 0x8640f48561040e)) (q (w 0xcc029804100b2 0x11bc26285968083 0x1d6c39c80951312 0xb34178865b0e26) (w 0x334445f86710456 0x206c3d4816f0fb2 0x14c10c81e90082 0x1ce406381448083))) (q (q (w 0xbc450c875b110a 0x1f7c31582cd0b62 0x8640208845109e 0x17cc019849900a6) (w 0x14e0a480128083 0x6cc00b88030fa5 0x7fc37e864d04a2 0x17141ec80970402)) (q (w 0x12c05588c51252 0x1a442f401788c6 0x1c7c02386c10ef6 0x2ae05480ab0b8a) (w 0x106019800d0081 0x2da0a2c00d0065 0x133c03240b78132 0x30c0e540658966))))))) (q (q (q (q (q (q (w 0x1963f78065095e 0x72a0f4c5f10081 0x133c4118135018e 0xa45ef42198066) (w 0x4c46288228053 0x86425780c30052 0x1040f4886b00ca 0x20c0f240298066)) (q (w 0xcc1c4802880cb 0x86627882de8053 0x343214dc1e90ffd 0xd0409a8457018e) (w 0xcc20f84cf015e 0x31c1ae87e8815f 0xcc341813509e2 0x21ac020829b015e))) (q (q (w 0x202a057c02903d2 0x2a433e80e1045a 0x269c04c82190e3e 0x12643d387ef0faa) (w 0x282404c80668433 0x21ac057852d0432 0x104019802903d2 0x2c02014c033001a)) (q (w 0x117c31a40418966 0x12b42018241088a 0x182c48080c3019a 0xd52033c5df0d5e) (w 0x1b0c18185cb044e 0x3e419182af183e 0x346c2f1839700ce 0x183402082cd0b62)))) (q (q (q (w 0xf6433886fd0e12 0x14a418680131396 0x1bac135852d0066 0x21143d7800f11aa) (w 0x213401484950232 0x1322020c0290232 0x19e0e2862b0132 0x3c135852d0082)) (q (w 0xcc00680290232 0x4d426786828083 0x1040198029021a 0x20ec38488068053) (w 0xc5c26285b11396 0xcf43fa4041862a 0x346c17740af9002 0x18340fe8c2f0026))) (q (q (w 0x13c40f4c3d912c6 0xb7210cc4b30052 0x183463480c71a36 0x2bc27883d905be) (w 0x1fd210cc2190966 0x244a14dc8010676 0xa9e41288690096 0xcec4258a1f1225)) (q (w 0x1b04326829b054e 0x54c00985c507b2 0x154427c852d0d7a 0x72214dc5151506) (w 0x26405542a78fe2 0x21743dc87eb109e 0xaac19d82a28557 0x171433886c102de))))) (q (q (q (q (w 0x2a0c14d852d054e 0x2a2a14dc0290a2a 0xd04426887b090a 0x213419d886a8557) (w 0x171436082ab0a5a 0x171433884fc8557 0x8fc14d82ab055f 0x86625980330432)) (q (w 0x86413581170dd5 0x1de415a41178966 0x33448983650366 0x72c02584e3018e) (w 0x1b042948ce9040e 0x8661ec864d0b8a 0x212c3bb80c716a1 0x4c1778a910432))) (q (q (w 0x258c30681fd185e 0x2bc27883d903d2 0x2a0c4b440af8052 0xb1462a41e9863e) (w 0x1fd44508d1b0e56 0x86640081cb0186 0x345c2018c851311 0x1f0430e86e314da)) (q (w 0x14a405082190fc6 0x1fd43fb80e10932 0x171437e81cb0b62 0x38640086fb0dee) (w 0x3843f88a2d1439 0x1bf43a784e3053a 0x16c42e2867b0d8e 0x20043fa83d91626)))) (q (q (q (w 0x38628a85290fde 0x36425684970625 0x27e004809e8433 0x41214dc4511545) (w 0xefc34e88b500ca 0x96414d84ab06d6 0x150c0b580c30652 0xaa438540658572)) (q (w 0x27a12cc6710d82 0x12c4fd891305a2 0xb3406680650026 0x209442788690396) (w 0x1454294885d0f72 0x10e41ec864d04ae 0x30c14d84ac80cb 0x145413885431402))) (q (q (w 0x2407b8164813f 0x33446881b302ee 0x72c02589fb1226 0x193412b8529040e) (w 0x2405440f787b2 0x8bc12688030bce 0x1d3c4f087cb15ce 0x20840cf82cd13be)) (q (w 0x19c407b881b0f52 0x2acc49f40f78b8a 0xa6c40c84ab06d6 0x5ac04f80c30652) (w 0x3dc00982710a86 0xcc08b851500ca 0x19601485df0d36 0x1c5c04fc85f1129)))))) (q (q (q (q (q (w 0x2ac03480ff040f 0x1ee4412884f0396 0x182c2e286c110ba 0xd142a1422f8bbe) (w 0x14b411780f70026 0x2bc070851500ca 0x7a40198029022e 0x45c01485150066)) (q (w 0x194402c80de80cb 0x27840be827d033a 0x88c166870b135e 0x20043f5884f0456) (w 0x6c0b7885d0f72 0x19401485c50ce2 0x1f54102895c80b3 0xf540d140af8fea))) (q (q (w 0x386145865081bf 0x1d3c16787e10f4a 0x3de2d88a190e16 0x147c28c8319152d) (w 0x33400082b50d4a 0x23140d983650012 0x3dc02589fb1226 0x1b0433884e301be)) (q (w 0x1bec37b85c50e12 0x277c21c83d90c9a 0x6c02c80af0546 0xcc24c852902de) (w 0xa403285c50ce2 0x239c1ea80f6815f 0x17143848671002e 0x16415382a313be)))) (q (q (q (w 0x2bc296816f0036 0x14a403285c50ce2 0xad448940178052 0xd94066885910ce) (w 0x27ec27189290366 0x1934294804b0396 0x208c2e286c107b2 0x4c43587ff109a)) (q (w 0x5c01485150292 0x200c46286808037 0x2540bb85fd0c72 0x232c09082c9058e) (w 0x284c165895d0496 0x208c3db88590fd2 0x1bec30385c50ce2 0x5c00d886b0ffe))) (q (q (w 0x20c4a240178a52 0x31c263860f1136 0x2dec59a401b859a 0x127c489830102a6) (w 0x145418680130096 0x19342e286fd0232 0x19c296405987b2 0x2132032c00f04d6)) (q (w 0x125408c806500b2 0x9ac37588d50e8e 0x225200bc029002e 0x1a4271868908d2) (w 0x1f5c31e816480b3 0x24a44b180450ff2 0x19466385e680cb 0x1960cf828b050e))))) (q (q (q (q (w 0x5a033cc23084d 0x41200bc033001a 0x17c400b40af812a 0x414126871e818f) (w 0x177c30585c50ce2 0x194004891281ef 0x33442c88670e16 0x3dc52d81030366)) (q (w 0x524009886b0ffe 0x19c4305864d018e 0x14a42e285df07b2 0x196014851504ae) (w 0x3ec0258b491181 0xf6432687ff049e 0x54c0c8855e81ef 0x14540a4801301ee))) (q (q (w 0x19400b80290be2 0x31c1574065828a 0x54c5b040c780ca 0x14b437d860717a6) (w 0x3c0e28a130a2a 0x72422d813281ef 0x3dc264872b0e9a 0x4445098135099e)) (q (w 0x14b404c8115021a 0x17c403281c5001e 0xcc0148017018e 0xce3b38836802f) (w 0x4c032c513184d 0x138c2348806818f 0x16c425c88ff0daa 0x1fdc40087f30fde)))) (q (q (q (w 0x3de2e287090d82 0x4642180d10021 0x38208bc0f7009a 0x1c2c4ef874f183e) (w 0x2064631872d043e 0x1fd43d78845109e 0x1c2433888370252 0x18342ef860b0b8a)) (q (w 0x91c17240e187b2 0x3dc08b801102de 0x5c2e2867101c2 0x269c1c588f28023) (w 0x16c402c804d0faa 0x1e9c40087fb0fde 0x171437e86c10fee 0x31d42f140e1802e))) (q (q (w 0x1d2c5ae887881ef 0xaa433185b9044e 0x4c46281ff0186 0x1c2c4ef817d00ca) (w 0x19c442e87b9104a 0x95c2e287090d82 0x16145734065809a 0x63413e89fb022f)) (q (w 0x1ee43f5870b13be 0x4ce2e2867110ba 0x178c3d2828b18e9 0x1a4166870b0e9e) (w 0x4cc4ef85b11432 0x19c4070806502de 0x442e287090d82 0x251a008c0170ac2))))))))) (q (q (q (q (q (q (q (q (w 0x1d3c2f285e30516 0x16c4166870b13be 0x1963fa87af109e 0x171433887090022) (w 0x31ac07440118ac2 0xb3423980e19086 0x11bc40340e99002 0x12e447f86d508d2)) (q (w 0x1fca099c5c50e12 0x1fdc2d88133006a 0x1eb431840358ac2 0x137c14584c5038e) (w 0x1c2c3a782eb0bc6 0x19c42d882cd13be 0x17f20a2c5c50e12 0x11cc0a241499006))) (q (q (w 0x158428980e9006a 0x19c43848065002e 0x4600885610b8a 0x341c2c083d707b5) (w 0x1f0402c821d10a6 0x195c32c86530d42 0x2fbc68340358caa 0xb5446384690e0e)) (q (w 0x92c0ac81c90b96 0xd411882570506 0x1d3c2a385a900ee 0x1bf436c86f70dce) (w 0x1bec382867b0d8e 0x16c42ef83b10b8a 0x1ff43fd8c0907b2 0xd63fb87a71002)))) (q (q (q (w 0x217416783270b51 0x160c2b640658f72 0x16e433140e9833a 0x1ee442e80650552) (w 0x89c3cc85e680cb 0x263c5a889af019a 0x21a43dc885d0026 0x1940068824828b)) (q (w 0x5f437d86f704ae 0x1964ef82cd05be 0x9f42fe83590ca1 0x5140ee80650fd6) (w 0x1c24373817d01d2 0x38416f860b0d8e 0x272c287870513be 0x1ee443288690bbe))) (q (q (w 0x4401a82cd10ba 0xa2c07b4065802e 0xb7c38484c5050e 0xb342e289df05d6) (w 0x151c05d40e18f6a 0x2de43f287e10f4a 0xa0c143828b059e 0x1c2436c84c50986)) (q (w 0xbac16f80e10dfa 0x16c416685c50df6 0x4401a8065009a 0x108405d4035802e) (w 0x151c167817d14e6 0x1b9c16f8d1b0e9e 0x19c437e87090db2 0x1c1416689df0762))))) (q (q (q (q (w 0x21242d889cb0df6 0x1fd43d78845109e 0x4401a89511096 0x18c2008c5f1002e) (w 0xb7c143817d0f6e 0x178c0e38d1b072e 0x16c416685c50e12 0x8a201ac9df10d6)) (q (w 0x143c1d885470842 0xe5c0e3803510c6 0x1b640be82870bc6 0xb7c68d86fd0e12) (w 0x16c42e286fb13be 0x4443587ff059a 0x21c1e14011802e 0xa9401784ac806b))) (q (q (w 0x16c41d885a90806 0xbe06186fb0dee 0x140427f8353100d 0x3862f8884880cb) (w 0x3de16f827b056d 0x1820a2c2d512c5 0x18625c86d508b6 0x1fe42fa8af90439)) (q (w 0x5be2e286710e9e 0x63628f851d0bc5 0x170a0c8c89b0205 0xcc42068c2b012e) (w 0x1abc34d860b0e36 0x2eea0cec5df0d76 0x235a0d1c8d5001e 0x67424a81a312a2)))) (q (q (q (w 0x1ebc3758017094e 0x3c2968119108a 0x68e00887310022 0x71e4328c2b1085) (w 0x30ac3f982cd003d 0x71c233845f1126 0x14b407c88e514d2 0x17143848119021a)) (q (w 0x1bdc41585df0d5e 0x1a3a0e4c00f0df6 0x1c6c0cc842301fa 0xcc43538c2b081a) (w 0x1ee44328843104a 0x1aec357860b0a5a 0x1bec37b882b0bbe 0x16c412941e9801e))) (q (q (w 0x250c47b8861059a 0x1aec29687fb107a 0x7240f4800f0bbe 0x81600b80110346) (w 0x67410ec5f11081 0x1b6429685cf040a 0x3c37d86f71056 0x440d181c903d2)) (q (w 0x32c41141c9802e 0x1ffa0e4c0110392 0x34410e415782ae 0x55e00881a302ae) (w 0x4941f68ac50a15 0x2852092c00f0212 0x49424685f100c6 0x12cc1b5800f0212)))))) (q (q (q (q (q (w 0x3c29686a717e6 0x55c10e85df0d76 0x68c00880170392 0x496006849480c7) (w 0x119c22f838d0561 0x14b442d8b4701c6 0x4942ef869b001e 0x129c42280f901f6)) (q (w 0x45637581150232 0x242422484670b45 0x1d1a0abc33110b6 0x38c1b585670af2) (w 0xe5c2bf815701fa 0x144c2d88d1b0bc6 0x1714384800f0a5a 0x129c2ef86af0c16))) (q (q (w 0x46442287af032e 0x45409282cd0f96 0x5c08c87f50dd6 0x21aa08ac0630022) (w 0x218a092c1150be2 0x68e08a80170be2 0x2d1c22d83cf061d 0x3c296810910b6)) (q (w 0x3e407d81a31046 0x4d42f885df0d36 0x18c0088115021a 0x38c2b388668393) (w 0x65c0ab80fd0aee 0x178c3e583970afe 0x1ffc166818d1a36 0x1714384852d0b9e)))) (q (q (q (w 0x1b642ef86af0c16 0x4542f8800f0df6 0x16c400b85130022 0x208c0d181c9024a) (w 0x1d82092c1150be2 0xfb4187871903b6 0x4d4007810918de 0x5c08a85f1024a)) (q (w 0x18c0088111021a 0x1ef2031c5ed0023 0x2642088c64d0366 0x7f40a3803b1102) (w 0x7940418b9b0436 0x299208ac36f02d6 0x230c3ff87e9059a 0x55e0318163024b))) (q (q (w 0x182057c047015d 0x18c3ff816381a2 0x218c19787a28347 0x244300868910be) (w 0x64c40484b50006 0x1ffc0688559032a 0x1abc37b882b183a 0x14b420585df0df6)) (q (w 0x210403181570346 0xb3407b41a380c6 0x68e0d181290fea 0x24460e81130fb1) (w 0x2645f980e708ba 0xc296882b0816 0x6540c980d102c6 0x1bdc2f687ff1082))))) (q (q (q (q (w 0x442ef86fb0d76 0x1c2a068c1a302ae 0x654338858504b6 0x4a43ef85c507b2) (w 0x1fd43d78845106e 0x4a068c1a301a2 0x18c3ff40e78436 0x4a60c887808227)) (q (w 0x8fc30f4157969a 0x33ac07241638966 0x58c10c8191969a 0x39a0b1c5550ac2) (w 0x39e0b1803b0096 0x420b1c99b1661 0x16bc23540e781ce 0x9b420085d710e2))) (q (q (w 0xd0455285410106 0x1584259823f0906 0x13e02781148327 0x1a0c09c834b0325) (w 0x3c402587610322 0x21641c4804f0026 0x18c07380110ac2 0xec49f404f81a2)) (q (w 0x36411f88d90956 0x2e6c041878103fa 0x216455182cd0036 0xa6c0b585550f6e) (w 0x4428a816b0a86 0x12cc11f81568037 0x4a206cc8590f6e 0x21643db8b4d19d6)))) (q (q (q (w 0x21604282d081cf 0x155406c821901cd 0x6c009804b0022 0x3440898063009e) (w 0x100443882588037 0x191c042820103fe 0x216456b8761059a 0x12c29482570f6e)) (q (w 0x145435e801301e2 0x44c008804f0036 0x1dec04f401b80c6 0x21640558069012e) (w 0x72c2e286c10f6e 0x18c089801b0a5a 0x201a00dc0631046 0x217c079404f89ea))) (q (q (w 0x116c52582e0810b 0x8a204fc69310ce 0x169c196817f0486 0x277c38584c301d2) (w 0x219c28782e1021e 0x1bec37b85c50ce2 0x309c2018153013e 0x2a404189b71546)) (q (w 0x193a04fc51306ca 0x3dc0be82091006 0xb344ef870b01d2 0x19c43db88670a1e) (w 0x11c61380df0b8a 0x1b9c28981dd013e 0x18c3ff88630e0a 0x1dc204fc0d10036))))))) (q (q (q (q (q (q (w 0x7fc42c8761010e 0x27ec0d989290402 0x4c3e7804b118a 0xf64338864d013e) (w 0x18c3ff80110b8a 0x2164042409f8036 0x2a408180970ef6 0x3462ef860b06ca)) (q (w 0xb34034818d0109 0x2aa406880470c02 0x171438486c10662 0x173c43185df0d5e) (w 0x27c29686fb0db2 0x6e00d80630ffe 0x6e00d80631045 0x6e00d8b190021))) (q (q (w 0x264166818d0155 0x88a042c5c50e12 0x18c3f4409f90b2 0x6f40a440ab8036) (w 0x2784532827f04fa 0x216404f82cd0e16 0x2bc2e286710f6e 0x44c11585df0c16)) (q (w 0x18c41180630156 0x52c09d8084813f 0x21637d86070ffe 0x2ae0bc813b0235) (w 0x115422b841508c1 0x334055826681a3 0x1622055c22b1316 0x336294856308f6)))) (q (q (q (w 0x20f206cc16d01a1 0x10a419b40df80c2 0x39e04c8095011e 0x24540de85ff186d) (w 0x23c04a80ff0c2a 0x3de2d8813281e7 0x16b2032c46900c9 0x30c35341138a22)) (q (w 0x46e0b38012822b 0x4a094c1b50025 0x7e4009413383ea 0x52610880128273) (w 0x4a0abc1fb0025 0x5ac00941678362 0x5e60f9801282d7 0x4a02ac0550025))) (q (q (w 0x82c009417d841e 0x64e0d480128323 0x4a0cac9410025 0x77438041a39266) (w 0x6c649d80128353 0x2aea0dac1dd12a9 0x2d5c00941c983ba 0x7ce45b801283b7)) (q (w 0x4a0facb9b0025 0x24f400941f98b3e 0x81635e801283f7 0x4a104cb630025) (w 0x4dc009420b98e2 0x83e63c8012826f 0x61a108c41b0025 0x16ec009418783ba))))) (q (q (q (q (w 0x86e582801283bb 0x4a10ec95f0025 0x2f0400941cd839a 0x88e4ad8012843f) (w 0x4a113c4910025 0x246400942299666 0x90e31b8012845f 0x4a123c4ed0025)) (q (w 0x63c009424d946e 0x93e2748012831f 0x4a129c6910025 0x152400942599402) (w 0xae015801284b7 0x4a0c5c18b0025 0x794009426d8576 0x9c62da801283cb))) (q (q (w 0x4a106c20d0025 0xdc009429b861a 0xde007852c8027 0x14b214ec4630d85) (w 0x13dc36142a39876 0x1e2c1668d1b05be 0x1e543d082571342 0x119c00e42a58022)) (q (w 0xa9e1628962803b 0x17a2155c29d006d 0x2cac15242af859a 0x14642d442a58022) (w 0x4943cf42b18a3e 0x144c12b8473056b 0xae604f879e856f 0x12cc4b542b7856e)))) (q (q (q (w 0x13742bf81d90aae 0x29940cb80c30aee 0x9ac11582cd13c2 0x44a0ecc2b70a26) (w 0x17f42fa86d3081e 0x17bc0ec41138c06 0x292442041d9854a 0xaee1b986b4856f)) (q (w 0x764165c5ed0549 0x34c000861883b3 0x19f450280930136 0x24e23180ee8003) (w 0x34e0ec80290f3d 0xb1c0bb813b042d 0xb7c65c81210592 0x1bdc15883d90cc2))) (q (q (w 0x2be2090c22b0df6 0x2fa447041778bfe 0xb3433d86610c1a 0xb1e2f880d2842f) (w 0x76429482570255 0x76401487a1055e 0x12cc39c412b858e 0x26c0ad8266855f)) (q (w 0xa0c14e87948137 0x76401487a1006e 0x85c1ec40298256 0x34c2f880288257) (w 0x1fd404287ee8053 0x17b446740858f16 0xdf40b140d38052 0x25b2069c0d31532)))))) (q (q (q (q (q (w 0x8ac15985ad0186 0x1e2a0adc6fb0dee 0x14dc2294163813e 0x9ec2d784030bae) (w 0x8ac4c585a90b5a 0x1bdc1ec86610a1a 0x34404187ff0df6 0x34c0ec8029042a)) (q (w 0x2161358084842b 0x14340cb857302b5 0x1ebc024821682b7 0x103c15c84950756) (w 0x21411585ad0562 0x1bdc1ec860d0a1a 0x34c136800d0df6 0x164410a80498a5a))) (q (q (w 0x8561358162810b 0x21601485ed0109 0x124007815b02c5 0xdf4069857b001a) (w 0x8ac0b14049810a 0x100c37d86f70b5a 0x259455c800f15c6 0x14340ec80490752)) (q (w 0xa42f6808501a6 0x21612b82b48093 0x12601485ed0092 0xa42f6800d0109) (w 0x34e01485ed0572 0x413e827f08c9 0x1e143cb82cd13c2 0x48c24c80370ac2)))) (q (q (q (w 0x4f408940018232 0x9fc04d82b1055a 0x183437b82fd04fa 0xf6437d812b0cc2) (w 0x8ac01b85610002 0x6ec294826b109a 0x17b40ec80d30092 0x17b404240018052)) (q (w 0xa42f780010052 0xa6008879e8003 0x492024c00d0571 0x1263cf804904ae) (w 0x19840a5813b02c1 0x1e7c115803707b2 0x16a438286e701d2 0x1bdc28785ad081e))) (q (q (w 0x9ac01b822b0df6 0x40248747094e 0x21634588628093 0xa9204dc0111301) (w 0x2782024c0490bde 0x1405540d3833e 0x52c04c85990cde 0x3342de874c800b)) (q (w 0x14543c581630cfe 0x41ec88b50092 0x5c4d040ab8fea 0x336294812104ae) (w 0x1fca074c67f0ec1 0x14b404c85a1001a 0x8541d7833f0156 0x1e9c29485150fea))))) (q (q (q (q (w 0x1243c580110002 0x2ae3c580110bde 0x3a429680050f3d 0x198445a85150572) (w 0x484140800107b2 0x17bc02480ab0a52 0x337c02480ab019a 0x12400b879e800b)) (q (w 0x284a002c0050bde 0x34c43340178bde 0x400280ab0456 0x12406987468093) (w 0x1ffc11580050002 0x95c00b88e08003 0x43ff85c50ce2 0x183402487ff05fe))) (q (q (w 0x600283d90cc2 0x161a182690add 0x104a00bca870a99 0x2f72024c19b03fe) (w 0x19c41828cb905a6 0x2ae37d86d90b8a 0x2492066c27f18bd 0x34e4d087a10556)) (q (w 0x2074c8990731 0x1343ca40018596 0x43c487a10227 0x8bc3c441218022) (w 0x48e09080110002 0x247c077800d0fb9 0x6243f087df0a5a 0x4091851500a6)))) (q (q (q (w 0x14e0908529075e 0x177c35d89f117e5 0x1c1437386fb0dee 0x230c03040ef8816) (w 0x48e006884d1082 0x322c092c00d1081 0x177c35d85f706d6 0x154091852d0ffe)) (q (w 0x7ac3ee41238f3e 0x1fc3c48563001a 0x48c29483af0002 0x4ee091822f0257) (w 0x17402f848b0181 0xac1f1829900fa 0x64c5c280a5089e 0x9c410681fb0272))) (q (q (w 0x1540b585151352 0x14c091812b0276 0xac007820e8057 0x3bc1c2873080a7) (w 0x74c28785f706d6 0xdc00788d5094e 0xac13580530e8e 0x235400987d080a7)) (q (w 0x40e2800f0212 0xa2009c02b00a6 0x4e009802b8bde 0x400980630f11) (w 0x443d0804d00a7 0x17b40098011124a 0x17c409040558026 0x14c117805480bb)))))))) (q (q (q (q (q (q (w 0x7d42ce819480bf 0x145410289a909f2 0x1540b5801300be 0x17c4089401380a6) (w 0x17401440538f42 0x176006879280ab 0x175202fc0111655 0xbb41668605001a)) (q (w 0x1e8402a805f0f2a 0x1df202fc0110f16 0x175404d82cd0d9e 0xfbc00682ed0f26) (w 0x1e2c3d088d50f2a 0x1e7c02a805f006e 0x443cf85f10022 0x73c1f283ca80bf))) (q (q (w 0x3415b801280c7 0x1e7c66e879f0ffe 0x1682009c05f0bde 0x4a03ec17301fe) (w 0x2012009c05f0bda 0x27c3c4405f82a6 0x1e7a04fc0130002 0xac04f80130036)) (q (w 0xae14687608037 0x188a04fc1fd03e9 0xa400d80a58756 0xa63e08af88037) (w 0x277c3a782cd12e2 0x1ac0f881388183 0x443c487a104b2 0x302035c01b0002)))) (q (q (q (w 0x1b1c338870909c6 0x1e8403587c51396 0x1e3c3cb87850f16 0x442f887950026) (w 0x17c400d406b8036 0x11bc23480ba8183 0x2ee143828b0592 0x43c480a103c9)) (q (w 0x19ec36b81f481df 0x3bc29683490d96 0x1e842f8879507aa 0x1c8c009878f0f16) (w 0x1e240b5801b00d6 0x3be02a80010022 0x1e240b5809f0611 0xbcc1ad409f8002))) (q (q (w 0x48406087948243 0x2c1c04f86790d8e 0x1c8c009878f01de 0x27e008805500d6) (w 0x32e41b280bb12c5 0x1e5c3c287a1030a 0x17c43ca83d50f2a 0x10c3c7878b0036)) (q (w 0x1c8c04f82030026 0x6a021c01100d6 0x6c02a81e70536 0x10c00080110f12) (w 0x118c04d86f28003 0x2d82035c0110f42 0x1d1c28a819f00be 0xba009c00f0026))))) (q (q (q (q (w 0x15fc60f8a2b0a1a 0x1042f187cd0c62 0x4c2b0809b1a36 0x1ac18082870516) (w 0x1e5c3c2878b0f42 0x18342e28709006e 0x4e008879507b2 0x1e5400982fd0539)) (q (w 0x17c400887a1006e 0x15400080430036 0x42f6801a8003 0x4603481068003) (w 0x2009c2a10001 0x13ec000401b82ce 0x1061198000805f 0x2021c2d90001))) (q (q (w 0x6dc0004055835e 0x1ae06e800080bf 0x204dc0db0001 0xaf4000409f81ae) (w 0x30616080008177 0x206bc2bf0001 0x4c0d240db8586 0x3be009823081bb)) (q (w 0x352090c0130341 0x6b400040d58026 0x4ae16d80008247 0x2062c0c50001) (w 0x68c00041398d46 0x52e0d880008277 0x2a3a0adc0130f19 0x7cc00041618026)))) (q (q (q (w 0x59e4bb800082c7 0x20c2c39d0001 0x2f3c0004195873e 0x68600987ba833f) (w 0x20d1c3e90001 0x162c00041a58412 0x6be0098bfc835b 0x20d8c0130c2d)) (q (w 0x177400041b79406 0x2b605680008377 0x20e9ccf70001 0x86c00041d983ba) (w 0x79610e800083bb 0x20f5c44d0001 0x87c00041cd839a 0x7ce244800083e3))) (q (q (w 0x20fac2f50001 0xd9c00041fb844e 0x83667180008413 0x2107c2290001) (w 0x91c000421597aa 0x86e00988aa842f 0x210ec24d0001 0x63c000421f8ba6)) (q (w 0x89e1278000831f 0x2114cafb0001 0x2c4000422b84a6 0x8be1f880008163) (w 0x2118c25b0001 0x15c00040b38166 0x42e009810a80af 0x3ca000c0250001)))))) (q (q (q (w 0x2de42d640138026 0x96047806f00e2 0x216442680b90f01 0xbc061809b0f6e) (w 0x2e62f980a50036 0x3ce14b811b03e9 0xb7a05cc1cd0171 0x27cc2d3411b8c56)) (q (w 0x2c8c432423396f2 0x6c035802e848f 0x235410887d0849b 0x25445d8421199e2) (w 0x36c09982590442 0x1bec37b801b044e 0x35a063c0c70bda 0x2740a48185054e))) (q (q (w 0x2e410880c703fa 0x1fa205cc06b049a 0x88406b40c78496 0x84616280c08293) (w 0x1f943ee82370fb1 0x210411b8822849f 0x20c5b5425390c6 0x22d4632871f0a5a)) (w 0x9662ef86bb07b2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6678442016945235763340),(2,1121523315238363278),(3,2454424132036369528499849518071830),(6,1794255),(7,1761313),(8,123323420558933361697226777),(9,262474420197709230964178378775),(10,1288112508703596558),(11,297137347420929252496962289698),(12,62871522038249713900306572),(13,1400878),(14,2454419176951518795591074252472326),(15,7707615261103829493724513462353948),(16,968387732626915470),(18,111834272426507666664382483),(20,247617327739620395211049787426),(21,131951596871737),(23,12215206042),(25,70730425570698803507068954),(26,1823976542863302679),(27,704545),(28,61964384938171274156474513),(30,1040449725315358862),(32,12282405043),(33,12685058205),(36,11142315362309238022189),(38,126456119107681),(39,7707602883516972974824244885725256),(41,1117025214175567902),(42,15772000427),(43,16108052706),(44,123323420653510604347793440),(45,68009715026031669142495374),(46,13892272158),(47,1925291),(48,7932536850888888934426),(49,614090803558139193378997846158),(50,63145469507580541617911072489074270240),(51,511825889608658945857698848296753269710902),(52,1585320400450592800),(53,1794203),(61,409845160357314579),(62,16949685427405916440410709178099949583),(63,14564114486),(64,58830784421895),(66,131957100691555),(70,117659959230487),(73,299612320805247913508926504992),(77,14698127515),(78,132503030833198),(79,1286299),(82,16712073249),(83,127248593081333383692738582),(84,17594266599438),(85,19940509272580542821514415495455195168),(86,1441245343005392928),(87,10551893424771143294983),(88,8117414169228445196442),(89,129202952192046),(90,10469253151),(91,15532703494002704834591),(92,126458871373870),(93,12617924778),(94,554663031952622188590629380118),(96,12617859226),(98,15772385499),(99,11806997171148360744992),(101,132504976212001),(102,487304289940056460222410881779130421264418),(104,8523382169133892862102),(105,1117025210953113630),(106,1270064574820999186),(107,12617924762),(108,8523382168583398432918),(109,11946770586),(110,163834346438699),(111,569518312461003295929179299866),(112,132506587021408),(113,463918595677175822),(114,72541305038460888046321678),(115,23576710133417695477227543),(116,31738066351074601834184738),(117,981897974974750798),(118,23576673127328011427905551),(119,1378131176279400466),(120,1121523864993980569),(121,136901479964718),(122,990903529190432916),(123,4464589502380304457760),(128,1288047087694594070),(129,1288047087694594062),(130,1288047087694561294),(131,1010265461218782099026634604569),(133,896300930824261719804348612614),(135,58830852251686),(136,130869909538296972857040910),(137,1035951071879438366),(138,85218325913687),(139,247604632505777842019316785175),(141,9150593966938469662752),(142,1117019163707261025),(143,10470162465),(144,163830319906859),(145,1417387),(146,16107823194),(147,1396146123604934675),(148,15771983918),(149,12684992669),(151,75263602079690012673384598),(153,96768433111086),(154,1277980),(155,132506922999854),(156,15772123293),(157,129758144315438),(161,14905419600110310195234),(162,3221594144),(163,131953543487632),(164,12617728051),(165,12215074862),(166,391843406298734618),(167,123159195017249),(168,12081004712),(171,93469629595694),(172,13208413748962376736809),(173,207189775000682502),(176,168229104672791),(177,129203757498414),(178,10847144912192706764806),(179,12416622746),(181,127005875298350),(182,119311441690777),(183,2454419164255842100553733996929030),(184,544988887333396512),(185,16949685427405916440410709178099949594),(187,30225064172451617707278342),(188,94019452526638),(189,130872971697813208642543630),(190,97318121644078),(192,1612345298024603689),(193,127006882013353),(194,100617327837352),(195,126455045496879),(196,9150666051479267893455),(197,833264898251276334),(198,25502195772),(199,8523418179786486661166),(200,97318390079534),(201,11611234350),(202,824252201572737178),(204,68009751608732953795108895),(206,299612623036675793368895471647),(207,13624639658),(208,91284894117780385517895718),(209,1040432681274671254),(210,1022418831782789166),(211,106393737249296278226206736),(212,1035928531555762223),(213,132505781616673),(214,129206375235757),(215,8043185755498802724870),(216,3320567071050024763398),(217,166029410197518),(218,1040455772025569327),(219,1085496714423672977),(220,1117015867520909405),(221,14765744333),(224,10805018672),(226,12214255649),(227,846825948758500339641530048534),(228,8523413693780991590447),(229,8523219964218478682138),(230,16107626542),(231,9150666051479267770566),(233,15772434634),(234,247715023680618510),(236,129207784407086),(237,96768433020974),(238,129205233991726),(242,129204562903086),(243,16174415905),(244,5030607102133806601611896508637210),(245,986388935117963421),(246,1360113478899384334),(247,1360112928808026126),(248,129205234171950),(249,100616723824797),(250,136901547188390),(251,96768432914478),(252,132505043951662),(253,8892154900677513232430),(258,1044962122311065646),(259,479165094554011814328727669008486407331854),(260,132506923581613),(261,74962256293718160435380270),(262,100617461899414),(263,9731162142),(264,11409768509),(265,5821351172800296222507428781244448),(266,12617859215),(267,126457730220078),(268,990912328974794909),(269,1992482575181083197446),(270,131957167767598),(271,136904835522726),(273,1040432681274720302),(275,9150620981943056924718),(276,12148097178),(277,1117006518450847790),(279,123709756686493),(280,123148389589022),(281,111834788953382527454298166),(283,13355924651156800397354),(285,1121523313157791913),(287,121510733349021),(288,47834259308566),(289,113810863341614),(290,50033618108438),(291,1117021365884354659),(292,1085494518957351078),(293,1441218405239021600),(294,14698332206),(295,896338109720951417927853588522),(296,206724829847640),(297,109416642148227095783628842),(298,794823699591872109683300106262),(300,579425459663894067548644433946),(304,1396146674501828646),(305,30225064149929771279728646),(306,1396146674501730326),(307,1396146124410372118),(311,136903761952921),(314,132506923425937),(327,1040449725315334286),(328,16711385121),(334,66526963753016),(335,481935193209544730),(337,1558363124989124634),(340,58488060295680909584238072413102014489),(343,995359293350281248),(344,24831107122),(349,2150183035314742952417015198498888),(363,4464634531776756580384),(367,4026990624),(368,58830784872486),(369,1085496716369961130),(371,1841990941372784663),(372,74962256185607570994757663),(379,1022662088029581465168818470943),(380,104580717400684026562592794),(386,175925887434784),(387,175925887369248),(388,175925618933792),(389,8523382168583801094294),(391,8302021240248908120221),(392,15089887040847741313058),(397,1805998431794724936),(402,68005435052602008715665439),(411,12027664488512367419398),(412,12027736546106405347334),(413,12987052816778924843040),(422,11053899714388291116339600559227538488321571569696),(431,164379270201350),(434,436892599731879950),(436,8892371075658583056529),(443,1558295504687964186),(445,127005875372078),(448,129758144340138),(449,8892389116448727556303),(458,53332219920413),(472,7785431122),(477,1504246261309063182),(478,55497297290311987246705503494408912910),(480,1040451375120113814),(482,100954161428939081547038734),(492,432),(495,1040445322906222615),(499,103915862761628),(514,986399382491603098),(515,1013430876934242385),(518,856757880895007686586643243027),(530,30224916589484681816432654),(532,179772432990214),(545,1540279456911474758),(546,1540279456911474710),(548,1540278906820018198),(568,15052993577442018426905),(571,297135835857889432578000748568),(575,1013429777355890889),(583,3221479453),(586,123159127375905),(590,1558296054712647754),(593,1558295504352788506),(595,126458870415393),(605,1058466322848104590),(614,1396182408629755942),(623,63778184716348),(624,1022436976610304150),(625,12987052816778052313120),(631,15772467355),(648,194620672491619),(649,1884387),(650,1917155),(659,93468958605373),(662,1753174),(675,113652235457531251960594505),(679,247724370401951767),(681,409868250168680467),(689,127008090284239),(698,6714970653592272502815),(702,1080990368231252039),(706,1751930493898842135),(711,50033618034741),(712,131957301805228),(714,1085481322938507406),(715,247616118444883924500303011846),(716,10551929453568162258958),(717,74962256289203565623631904),(720,2069045967446364228017054028128278),(721,30226355597675110175358982),(738,413),(740,15827770336038032629782),(744,12618554831197564493894),(751,428),(752,16949685412547915590730617876287471622),(757,424),(762,213857293451270),(765,218255339962374),(767,222653386473478),(768,224852409729030),(769,15089887040847405711394),(770,4464548965585007378464),(771,3449143),(772,3481903),(773,3514655),(778,463901001343385614),(781,3318043),(785,16712073312),(789,1117015865104793657),(791,14499591230488700059682),(794,247614305093061503704348508178),(796,3186983),(799,3186987),(802,3350827),(804,247723820377620494),(806,3547439),(809,3186995),(815,13960339654),(816,3547447),(817,614054529363309102598229131288),(818,3221487645),(822,136355616063521),(823,10551929453568162258970),(829,3547457),(831,8855477611153751400601),(835,360331405596942367),(841,53332488683552),(843,3383631),(845,3514703),(851,50583642497050),(853,264949393471234821048244518918),(855,3514711),(859,175925618802717),(860,534855082268526168386226962446),(861,3514715),(863,15839551643),(865,8120893496),(867,3514721),(874,53332421574688),(876,3449191),(877,3481959),(879,2957639),(884,3481963),(885,136354475212833),(887,481935193746825247),(890,1053965465220816927),(891,3449203),(892,544985585912381469),(893,420),(897,132503365746742),(898,416),(902,481935743771099215),(904,74962256293718162583183510),(905,3383667),(906,126450683093025),(909,463920795304517711),(911,17594266632214),(920,123159932780577),(924,522468138336845856),(930,14942272545964605792262),(931,128657893703713),(932,36574286124867380446691360),(933,1711543786435682336),(935,175929981050912),(942,119857237147681),(972,31133529438104465258635282),(981,231455318491186),(990,1072086298937728802744458010638),(993,130872972157180921396854798),(994,3506223),(996,113259361976353),(998,123159932805150),(999,9187559539076192723097),(1000,15033663521),(1009,1837523630058872904),(1014,409871001766641678),(1020,14942074387581001416719),(1026,26391433527334),(1030,136355548692536),(1033,50583642456090),(1045,203424282624101),(1065,8121057372),(1080,3383583),(1084,7785300018),(1087,1058459725644046478),(1089,3449209),(1092,4280081524296276901920),(1098,123323420558933362301591584),(1100,1842027227269890082),(1102,1080990366620311591),(1103,3689560502618242146321),(1114,3547423),(1116,100063678767134),(1118,31738066224962816346284066),(1119,136353267228750),(1122,355810211233259546),(1130,15033565217),(1131,66527030894679),(1135,1396182408629731366),(1139,544988887064903712),(1142,1693419988130242616),(1145,123617129618051872816644128),(1149,1116992773346951200),(1150,50033685356566),(1151,53332421509152),(1155,14564376787),(1158,59380809392170),(1162,463901001410535438),(1167,9150593984536427307062),(1168,3416445),(1169,100617193595030),(1170,16174022686),(1174,1008872843763195991),(1179,3416411),(1191,128649773473822),(1192,1053968771675086944),(1198,66524144861216),(1200,123159933321309),(1201,4026925088),(1202,131957301846188),(1208,208915330203708),(1212,119310837670039),(1216,16643956766),(1217,3416435),(1219,1117021357562339383),(1220,203417771982898),(1222,136349642858551),(1227,13208332681418425950255),(1229,15772434587),(1231,15772434575),(1232,136351656124446),(1234,131957301944492),(1250,120410617782426),(1257,6715263390866586460175),(1260,15235342503),(1261,104576031436796394391986205),(1273,136351656615990),(1275,1040449725517127830),(1277,355810211233259542),(1284,15100985398),(1289,136355549462585),(1295,1008919572671488015),(1312,15385107033860587872338),(1319,1080993118353457354),(1321,16617195862012337906097615151594356742),(1325,131955220144143),(1327,113812742299790),(1328,203421664575586),(1341,981903480452710598),(1343,1085496717511073962),(1345,1085494518957662409),(1346,14353233284986947026994),(1356,1085496717980950733),(1357,4280081524847911862304),(1358,120960977551517),(1362,1121523315238314134),(1363,66498484090639526938230929),(1364,1540278906014392339),(1367,129206576603278),(1377,1044962122311327951),(1389,203416228257845),(1390,108816532386240517144068136),(1394,1058472920455176334),(1395,14315123789751940145186),(1398,1630397080533745738),(1404,14905419600110645796898),(1407,16711598134),(1411,136349642858526),(1412,206716307046488),(1419,203423811911730),(1426,11031603344631304355874),(1431,3652689537967054798854),(1434,206716307046456),(1437,120410886193306),(1441,13651707639209756770354),(1460,1080977166776803345),(1468,1053968768856514614),(1477,1035907085977788447),(1488,1085491219280551951),(1492,927841582420713487),(1494,1612347497450889254),(1496,203417772113970),(1500,1116991675178483832),(1509,124806650757288),(1525,927840490828922958),(1526,8486430115490425069607),(1528,8265123242997524987979),(1533,1035926881885814886),(1535,11437373169657520111647),(1543,1085496716705767622),(1545,1837534625711849512),(1546,126454038577185),(1550,24830951459),(1554,9150593986729276547159),(1557,12618036867212570648598),(1566,108816532174561988472799270),(1579,1585320401255989280),(1582,123323642009937538569273382),(1586,57494912166266088324436131545224568858),(1589,1117012562409168989),(1591,16107307041),(1595,1711431636585504828),(1597,113260167282749),(1606,104580717454789893985386522),(1608,131953476337832),(1613,1080983767805583387),(1617,206716307021912),(1620,8043744286519219970071),(1628,3758489632),(1633,131951059394575),(1640,1117005969499996217),(1642,12322780866295170981919),(1644,13208350699117684908079),(1646,131956427989023),(1647,16107962401),(1648,9150512885652569923662),(1650,1116978477548707933),(1652,927827291655610446),(1653,131951865110621),(1654,8855495615104014434446),(1656,15033630753),(1664,1040455771018895529),(1667,53332488618016),(1668,16644964449),(1677,8120926268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501434 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210212dc95d0f11 0x19bc3f442698816 0x9ae1ec88b50a5a 0x219a136c99b0295) (w 0x2bc085425384a6 0x33c042882310ce 0x22d4289821d00c2 0x9c62f586e907b2)) (q (w 0x127422483b301d9 0x102c04c8599019e 0x4f4138852d18ca 0x23fc25c8b6904a6) (w 0x1abc35d86e91082 0x177c2f587e9116a 0x144c3cf821d07b2 0x8c2076c0b9042e))) (q (q (w 0x912076c0ed0232 0x3b442642318652 0x916289826c81db 0x2262129c0c300c1) (w 0x92c287805902b2 0x1eb441c883d107e 0x19ec3ee88171086 0x1b6c2e286c107b2)) (q (w 0x6c056426d8bd6 0x2b61ec867b0506 0x1c3405784110215 0x31ac4128869048e) (w 0x1ba41ec88b5015a 0x482056c26d0bd6 0x16426f81bf0c8a 0x1fac3ec89f3049e)))) (q (q (q (w 0x9b405687e10fce 0x17ac37485c50d82 0x1640ac88f2815b 0x1e6c3d0878f129e) (w 0x2b43c487850f2e 0x17ac36d85c50d82 0x2b612282170172 0x2bc0e1815b046d)) (q (w 0x154c45a86e912ba 0x46c5f883d90bd6 0x20dc40c884b109e 0x2b43ef87951092) (w 0x17b412282170172 0x2642e440ad81da 0x235424a820f0bbe 0xdc0e284a70e62))) (q (q (w 0x2b605c8217015a 0x2ca057c04d0455 0x2ce289899b133e 0x214a057c01b015d) (w 0x195418d84bf0b02 0x151c204841101de 0x16c43a783b10b52 0x1bf41ec867b04ae)) (q (w 0x1bdc2f586db0b8a 0x20dc42288490df6 0xda076c9511096 0x213c4a880ed11ae) (w 0x2e405980af106e 0x27c11340af815a 0x8dc4ed81970f06 0x2194421882510d2))))) (q (q (q (q (w 0x1ba42ef86bb0f42 0x2b405c804d0bd6 0x1fb2076c0af0166 0x154c0858047066a) (w 0x2fc440c819d006e 0x20dc425884f12a2 0x1e5442488450f5e 0x2bc2f586e901da)) (q (w 0x732023c0b90166 0x11e05680470bda 0x5e40a8829303e9 0x542056c0f30326) (w 0x31a057c0430256 0x171433882270422 0x2e602385f10036 0x2e2063c25b0f41))) (q (q (w 0x91412c40ed80d6 0x3b410b80b90186 0x2e602385f10f3e 0x1e8445c86b70ec9) (w 0x1c7c04c8a0881db 0x47c086820e8217 0x90208dc09b026a 0x323413480990afa)) (q (w 0x52c06185f10236 0xdc02385df0d76 0x2cc10b80b9038a 0x612059c0470bde) (w 0x2ca05cc17d0322 0x11e02385f1039a 0x182c08180030e3d 0xec0ab40038bbe)))) (q (q (q (w 0x2ce2ef860b0206 0x247c20580990481 0x1abc29685d1184a 0x32414f411b8bbe) (w 0x1f9c3ec87dd0ed6 0x130439c411f8f12 0x26843c989810eca 0x1e4c26086a68243)) (q (w 0x90c4ec83cc82af 0x56e0ec8215033e 0x76c0e8802319d9 0x260c58b845882f3) (w 0x5f638f87050106 0x29ec22c84810145 0x1afc2c883210832 0x2cc4ec81db03a2))) (q (q (w 0x266c09080c30be6 0xb140a5801b013e 0x42c2f940b3849a 0xb1409080b30a5a) (w 0x52c04f824d0186 0x42c0be852c8167 0x58c4ec85f3018e 0x2ec10a81fd0442)) (q (w 0x6c06180b303e2 0x2ce0a5899b0a1a 0x4d40ab814d0fd1 0x11c0c4852d013e) (w 0x2cc28a814b0186 0x123c09a40bb849a 0xec0fb81fd013e 0x6c0a580c30206)))))) (q (q (q (q (q (w 0x1d92085c5df0c16 0x1e4c3c7829f013e 0x93405d810b0f3a 0x2ce0a580c30166) (w 0x2ee05981370295 0x42e0a5801b03b5 0x2ce05981f90295 0x210c412829f0f05)) (q (w 0x27c08f895d10d2 0x2cc126810b03fa 0x2ce0a580c30176 0x4d41bb806b0eb9) (w 0x1aec01b80c3013e 0x2ce059814b0bbe 0x2ee1058d0106f5 0x25944d281c10a15))) (q (q (w 0x25e4013813b0be6 0x7445e589230306 0x51c0fe80c1058a 0x63c12181330172) (w 0x2ec28a81630252 0x8c02380b302d6 0x2ec0b5851502c6 0x922013c0470166)) (q (w 0x7ec04e8223034a 0x9c0b5801b0266 0x28a013c0470166 0x282204ec3c10cfe) (w 0x55c3b240a38cde 0x5e40ad40a38146 0x1e4a00dc14b0036 0x14b44b086a704d6)))) (q (q (q (w 0x14b42ef860b0146 0x1ac00d8515013a 0x52c0618047013e 0x1d9426082f88037) (w 0x13840b1409d8f26 0x182c04181030076 0x28e06185df0e3e 0x28c49b82a31951)) (q (w 0x30c3cf87050e3e 0x28e2f78961043a 0x258401980611081 0x19bc29680c30bde) (w 0x177c30586bb013a 0x27c05180c3023e 0x9c0a5801b00d6 0x52c04f82908037))) (q (q (w 0x9c2f680270036 0x7740ca83e68037 0x87c102403383ca 0x3cc09980330a2a) (w 0x7d4149818b015a 0x6c023802702d6 0x7d4149818b0046 0x11c00d816b004e)) (q (w 0x22745098bfe8037 0xba42cd40238f3e 0x8c0e240278f3e 0x1bec3038027006e) (w 0x4c08140238036 0x2c940d040138152 0x89413e82608067 0x258c16a81a0808f))))) (q (q (q (q (w 0x17ec3fc864115f2 0x2104527836b0aa6 0x296c022800d10fe 0x1cfc2b080130076) (w 0x21643cf87b7113e 0x2aa030c5eb0c12 0x2144338049019a 0x181c02380610093)) (q (w 0x1bec30586090db6 0x218c44e87c50bd6 0x144c3db88590fd2 0x18601185bf0036) (w 0x18204ec5ef0e8d 0x992011c023014a 0x1864ae8047022e 0x177c30581b30025))) (q (q (w 0x5ba009c5eb0c12 0x14cc29a851b0282 0x20c04780210652 0xec0ae85eb0db6) (w 0x4c1418265008a 0x1bec303815d0ac2 0x1ea403040218036 0x1bec3038cd11036)) (q (w 0xa0c5ff40618096 0x181c03080210a5a 0x1584009815d0df6 0x2be40a240218036) (w 0x154c29a87f9165e 0xf241e5836b0652 0x5d425d83ef1086 0x2ee44128741008e)))) (q (q (q (w 0xfc010885d0f72 0x4c01d80450096 0x8242b0801b02ba 0x17ac36d80230a26) (w 0x3a2010c6fb0c0e 0x11e36185cb06ae 0x16c4141824b02ea 0x1ecc428886517f6)) (q (w 0x171433886fd0042 0x8628980230412 0x19c437e80470495 0x52446f40478506) (w 0xb7c37d82c50c0e 0x1e6c3d088b902ba 0x1e62010c01b0042 0x3740f7409f8fc2))) (q (q (w 0x2b9c31f809f0147 0x40c088806d03fe 0x1f843d285610152 0x18242ef860b07b2) (w 0xdac2a9409f8bd6 0x12ec1f787dd0792 0xec0228ba902de 0x19c4394874f013e)) (q (w 0x1e243f585c5113e 0x843d287e10fca 0x50a010c0230036 0x33642ff81590a36) (w 0x9404a819b0a1e 0x2a40d986150026 0x1bdc2f586db0c12 0x1bec303815d099a))))))) (q (q (q (q (q (q (w 0x5fc3008c5c8157 0x2a448a8025012a 0x57429886fb0dee 0x5ba056c5eb0db6) (w 0x1bf4012828311da 0x16c437d86f70b8a 0x98409f80ab008a 0x1bec303828304ca)) (q (w 0x165441240ab82ba 0x1d04194803b0096 0x91c44f8997015a 0x1b6c055885d0f72) (w 0x80402340ab8bd6 0x214443285b112ba 0x6c2e280ab0f66 0x2042c18262815b))) (q (q (w 0x992040c615121a 0x204355800b1342 0x265c2d484cd045a 0x1e744a7815d02b2) (w 0x1e5c3cd89810f42 0x17ac36d80ad0f0a 0x6c37d86f70c0e 0x178c1cb85968103)) (q (w 0x1dc10d823d1a36 0x57c00582e0815b 0x182c0548103015a 0x1bdc2d487090bbe) (w 0x17ac36d85470df6 0x346a056c5c50dfa 0x18043ef823d0fc6 0x2b402285f10436)))) (q (q (q (w 0x1f9c2d4854700ee 0x8cc5bc87eb13e6 0x1e943f087e50f12 0x1bf436d86f70102) (w 0x842e285eb0df6 0x69a010c0230036 0xf2c1e78ba107de 0x1de01d801b0976)) (q (w 0x18540bf819b002d 0x18046094017922a 0x7b4005835102fe 0x82059c2e1021e) (w 0x2452010c0230bda 0xca408d40b98602 0xfbc2f884bb0796 0x2e401d804b0196))) (q (q (w 0x181c132800f03ce 0x57401b80990df6 0x842f681c50036 0x1c5407040bb8046) (w 0x8401180bb019b 0xa0c0c08c3c8177 0x1b8c2f689870a1e 0x4fc11680b90ff2)) (q (w 0x2640ae826504ce 0x17ac36d8037038a 0x33400d86fb0c0e 0x2e601080230176) (w 0x8405c85ed01a5 0x65c11440218046 0x8402f82288047 0x2ee1a880e68173))))) (q (q (q (q (w 0x16fc3db88590091 0x182411c815d004e 0x1fa443185eb0db6 0x9e010801b0172) (w 0x9a024c15d1009 0xd7c06e40b98bda 0x2e44ae886481a7 0x8042e2804681bb)) (q (w 0x1ecc00d85b101ba 0x37605c886510a2 0x9fc16a885d0065 0x4f465c896312ba) (w 0x17ac304815d0092 0x49a019c01b0ac2 0x18441240e1811e 0x2cbc29a832900ee))) (q (q (w 0xcc10081ff01c2 0x114025803f0172 0x9c01082390026 0x177c363815d0ac2) (w 0x1bec30385eb0db6 0x122009c01b01ba 0x10c0a440238046 0x2e43d080ed11be)) (q (w 0x19c40ae80210026 0x37437d86070b8a 0x12ec3ee40138036 0x1f7c01d8ba901ee) (w 0x158411c8a09013e 0x1fac00d87890fc2 0x4c3f280210172 0x9c2f680808027)))) (q (q (q (w 0x2bb411440338026 0x274c1f783c906d6 0x17ac374803b1752 0x2b2024c7e70f12) (w 0x17b43f5823313e6 0x1e9437d86f70092 0x2de43c487e50fc2 0x9c00980330fce)) (q (w 0x332009c0210036 0x4c0e2801b0046 0xc045ff40278042 0x57437d86070067) (w 0x71401b801b019a 0x9bc09740498026 0x10c03c87a10072 0x17c43ca87d1053a))) (q (q (w 0x181c1328083011a 0x80c18086fb0e46 0x6c024879b02ba 0xdc00781090042) (w 0x9e0138013038a 0x305409a80310001 0x4243cd8b8b021a 0x712000c0210026)) (q (w 0x6c01080130046 0xcc01b40218002 0x1e7c37d8607038a 0x714000815d0042) (w 0x600d80270026 0x248425c806518ad 0x4e43886c10c4a 0x11a010c4ef0001)))))) (q (q (q (q (q (w 0x2ec29840238b62 0x1b6c3db8085132e 0x2122013c15d0bd6 0x218c2f8806b01be) (w 0x17b405540338186 0x182c337852d0066 0x6c01080c30bbe 0x14b401980270002)) (q (w 0x30c462871f0cde 0x842ef860b0002 0x8b435540278036 0x5c2d881590b52) (w 0x1bec37b8adb0c2a 0x33640ae82e106a2 0x992019c5eb0db6 0x5c01988b90016))) (q (q (w 0x2b6c3cb87850c0e 0xb841a886fb0dee 0x17ac36d8cd902ba 0x7842f680c6802f) (w 0x297c3c783b70ae2 0x253c37480170076 0x1e7417083290bd6 0x9c3cf879b02ba)) (q (w 0x5e00d80210002 0x1e940b78aff0fd5 0xc08180250fc2 0x1bdc00b87890e3e) (w 0x30c1ec86fb116a 0xe00d80010042 0x20c296828f1045 0x12c01d871f0cde)))) (q (q (q (w 0xf7a00bc3d9116a 0xf6445a871f0cde 0x1840f1895c8043 0x992012c04b104a) (w 0x72400d402783c6 0xe62a781ec8067 0x11e1c4805f0af5 0x14b4024c0990151)) (q (w 0x23ec330802680c3 0xe02013c98d07b2 0x6b406289a500be 0x2243b080d906fa) (w 0x2b6a032c0a90106 0x1d143688af90a22 0x40c42c884100f3 0x1bdc04a87b70072))) (q (q (w 0x1bec054864d116a 0x124296806507b2 0x12600d85610a52 0x1edc42c802310d5) (w 0x208c2e285750402 0x1e7c024800280cb 0x7bc0de80d28093 0x97c2d6408183da)) (q (w 0x14340cb840303de 0x193454c8a7f138a 0x23637d86f707b2 0x116c4c686c30ec5) (w 0x6c04680d101b2 0x1e4421408d8106 0x23b4011407990ba 0x1e404fc2830b62))))) (q (q (q (q (w 0x30c04682010dfa 0x1bdc08180390366 0x22404a860b0c9a 0x177c1ec85c50df6) (w 0x1584294801b0152 0x8a03cc5ed00c2 0x31ec15740238402 0xc741be8405095e)) (q (w 0x1e4001408d81b2 0x17b402440798092 0x1e1401180c68093 0x8e3d085c50f2e) (w 0x14a400d80790092 0x17b452d40498006 0x94055c0490036 0x8a024c0490036))) (q (q (w 0x14a400d80490156 0x9f435b40498006 0x16140d880ab95ce 0x115c1948cd506e2) (w 0x21644338761090e 0x23c04181b30072 0x19ec34d80950112 0x182c2cc852d0206)) (q (w 0xf6432680a90bbe 0x296c411801b0092 0x14a403240b98036 0x19600180b90036) (w 0x1e0c096823f154d 0x19ec16f86b7058a 0x1aac0f740b987b2 0x31e13e825d0177)))) (q (q (q (w 0x1d1442180b901b1 0x31c16f82d315f2 0x21a442e87630e82 0x22404780830366) (w 0x182c08180c3012a 0xe410082030bbe 0x6c1ec864d0152 0x14a401c8201013e)) (q (w 0x6cc05485c50dfa 0xe61ec864d0036 0xdc4349845b0d71 0x22642181b9109e) (w 0x14b454185ed0071 0x14542ef860b0b32 0xc03285ed004a 0x1e7c012c0490036))) (q (q (w 0x8e2f680228073 0x6c00185290072 0x97c0404025804a 0x27dc28684030b5a) (w 0x2543db852d0066 0x1bdc041808f0132 0xf6437d80a90c9a 0x18201cc5610036)) (q (w 0xe601c85150066 0x6c002803d004d 0x9e01d8003004a 0x210417485a10c45) (w 0x1edc25d80270a5a 0x6c00b80c301fe 0xe401d83af0a52 0x6d201ec003004a)))))))) (q (q (q (q (q (q (q (w 0x3fc00688410462 0x145401980170a5a 0x9400d8039007a 0x307421440178006) (w 0xd3c21d807b0672 0x1bdc05e811b184a 0x1992019c52d0df6 0x1eb40d785f50156)) (q (w 0x14b455484490816 0x12ec01383291056 0x1bdc06180ff00ee 0x8435786c70cf6) (w 0x5c2ef83d90df6 0x11401d8003004a 0x8600d8079007e 0x14b404c83af0065))) (q (q (w 0x2a400685f1008a 0x26400b85ed0a52 0x8428a81c90a5a 0x5e00d8003004a) (w 0x6c00b80230f3e 0xc4200bc0030a52 0xf6433d85750e9e 0x1fac3f087a500b2)) (q (w 0x17b42ef86c70f12 0x6c3f487030fb2 0x5c3f44021802e 0x239c033833a8047) (w 0x1fac29687df123e 0x1b0437e85f113e6 0x158c01185ed0b8a 0x14a400b807f0042)))) (q (q (q (w 0x75c4d240038006 0x1ac02f80470182 0xa5c11d4017818a 0x296c64d80e48043) (w 0x6c02f81f312c2 0x17cc01080170ac2 0x5ec4fd40178006 0x542011c04b07b2)) (q (w 0x36c0b3816900aa 0x884012c27304f2 0x1bdc04180c30b52 0x16c437d89fb0396) (w 0x208c02b850d10d6 0xc00b85ef0036 0x9e1628138802f 0x15a00bc0170f3d))) (q (q (w 0x5e00b80338a26 0xe63a7831100b1 0xa64078853903e9 0x11c422d876108ae) (w 0xf64268859112a 0x1794259821919d5 0x2a9401e86030b72 0x19c443881050106)) (q (w 0x7fc3db8859060a 0x1a4387801b0402 0x1d8201fc84d0d96 0x2254238803d0142) (w 0xf6426806910b2 0xfc2dc8c771081 0x1c3c01e88990c06 0x21343db88590d96))))) (q (q (q (q (w 0xfe00d820103fe 0x1d12024c49901a9 0x12442083c50016 0xf430d86c10d2e) (w 0xb4c44c806d15f2 0x1adc18281050206 0x216401f867b116a 0x6c10088230f6e)) (q (w 0x28429c8456807f 0x412024c48701e2 0x2be436588b5006a 0x1243b082850552) (w 0x80401f827b03ea 0x1edc42c801b03fe 0x1d8201ac84d1046 0x9ec14481f50092))) (q (q (w 0x19c418383091132 0x444365803d05ee 0x1edc42c801b006a 0x182c10340359046) (w 0x17142ef83650d82 0x296c3db88591066 0xb9c083403d9046 0xd9405487610d8e)) (q (w 0x216401a87cf0bbe 0xd642688230f6e 0x109433d86c70071 0xd443583d90bbe) (w 0x296c411884d007a 0x6c00188590f6e 0x543e14017802e 0xac4064015916a)))) (q (q (q (w 0x21ac22a845b0902 0x20cc04b85fe8057 0x3bc4c484030056 0x1d3c57c8ae70ca6) (w 0x19ec37b808300da 0x1bec21280a9118a 0x95c2f7886b07b2 0x208c3db88590036)) (q (w 0xd605683b08057 0xc00b8a5b0055 0xc1200bc79f0036 0x7fc10082a91132) (w 0x4633886c10022 0x2b9c31c81650175 0x1b7c19b402b8402 0xb845d68c3d06a2))) (q (q (w 0xe6287804503c6 0x1e6413c85b914c1 0x20c03680b302a6 0x80401c80a90206) (w 0x177c305850f03fe 0x1bdc36c83d90c9a 0x1b8456e40398df6 0x9ec0c0862f03ea)) (q (w 0x258c65c82d505a6 0xf637d86d90b7e 0xc2a01fc5ed002d 0x9411089890806) (w 0x16dc1e984768093 0x33942d48d070d26 0x2ee410481b70a1a 0xd94008876306d2)))))) (q (q (q (q (q (w 0x80c2e2884f0e82 0x6cc37d86f70562 0x2b9a02bc3d90c9a 0x15c3a785b1150a) (w 0x9411080410562 0x1bdc04180c30366 0x2314011867b0c9a 0x10e41ec86fb13f6)) (q (w 0x15e2b0804b0a52 0xdac349843f19a9 0x1540db82e319ca 0x1d8c1b4820d1772) (w 0x177c34d884f0e82 0x14b44fd808b0106 0x17e011820300ae 0x328a030c1b302ed))) (q (q (w 0x17c3a78061125a 0x193437e8091012e 0x17144fd80230cf6 0x12c02b852d07b2) (w 0x16e42f240578036 0x6ec17d86630966 0x443b180d90172 0x217442787410112)) (q (w 0x1714384825710d2 0x7fc1ec864d0366 0x4600d82010406 0xbec68d818d0051) (w 0x1b1c27188bd0b96 0x171438486fd0bbe 0x16c41ec867b0e9e 0x7bc2b485a88053)))) (q (q (q (w 0x2c00480ef19aa 0x2e573802b0ca6 0x16c401488451096 0x95c54180110e9e) (w 0x177c34d85150a52 0x20c37d86f70cf6 0x27ec462806d0186 0x12c1ec864d0366)) (q (w 0x4600d80570046 0xac3a584c70361 0x213c41a80970dde 0x6cc036886910ba) (w 0x25c015405f8096 0xa4422884b1052 0x8c008805f0e9e 0x1934384806d0366))) (q (q (w 0x17144fd88c50cf6 0xfc12b805707b2 0x12c00180170a52 0x2405140118036) (w 0x1b457380610c7e 0x14ec104402383fe 0x9ec22b81a304ee 0xb4c54d873908b6)) (q (w 0x131c06a40298b72 0x17c400840578972 0x1a6c0054011802e 0x6cc37d86f70bbe) (w 0x2e02583d90c9a 0xd342378469009d 0x248444182fb0b9a 0x13e31286270426))))) (q (q (q (q (w 0x1bec03a80730f55 0x414080804502de 0x17e0ff8201009e 0x1242e680a119c1) (w 0x19c433a87131106 0x11a032c8250612 0x1d4405080d90b0e 0x20942d88065051a)) (q (w 0x9e0138134808f 0x118c12a8395060e 0x1964128047102a 0x324013c0271111) (w 0x17c0618065102e 0x1ea441285b10ac2 0x19e00d85291036 0x4c40b806b00c9))) (q (q (w 0x6c02f80670202 0x16c43d4881b0a52 0x1584008803f104a 0x3382009c003002e) (w 0x17e41285cd011a 0x68c4b881b719d1 0x1c2402f827b05f6 0x16c402487130dfa)) (q (w 0x6c101872f104a 0x149c67486048093 0x8345f58055036e 0x22c231875106d2) (w 0xa543a8405f8106 0x6dc04381a302a2 0x32457c81350e8a 0x10407588170052)))) (q (q (q (w 0x17c29680250092 0x20943d4881b0186 0x6c101872f0106 0x1bc03889888053) (w 0x11437d816f0dee 0x80402780290206 0x206c294801b03fe 0x158441285b10f52)) (q (w 0x10603580468053 0x9ec0d1812b0271 0x118c1ca82d7026a 0x20942d88041102a) (w 0x205c37c80268083 0x4c04180290082 0x4401f88250b62 0x2622009c003002e))) (q (q (w 0x1140b7807500e6 0x1bec37b871f0152 0x7bc2b28852804f 0x3bc00485a900ae) (w 0x1bdc07f806d0056 0x194c57c861b0df6 0x1c443c400995ce 0x1fe4081402980de)) (q (w 0x9c0148af90012 0x106022816e8013 0x9c0148009084a 0x19ec32688b50e9e) (w 0x6c009882107b2 0x1ea440d852904ae 0x4401f88250b62 0x17c440c40138006))))))) (q (q (q (q (q (q (w 0x4600b80110026 0x21943de874f0045 0x19340d9867b10a2 0x17c408e884e8027) (w 0x11e00d88c50186 0x2b9c3cc863f0145 0x19340d987bd03fe 0x14bc19a821a8093)) (q (w 0x12428d85190562 0x1b400980470e9e 0x12c4fd88c50366 0xf64326867b04ae) (w 0x6c37d86f70db2 0x1d3c02440138ac2 0x9c01483d90cf6 0x9c0148041008f))) (q (q (w 0x206c3d48825117e 0x6c2b08013103e 0x16a40b082de8027 0x17fc2dc82d30cae) (w 0x7fc059815f0f32 0x21a443282470f7a 0x6cc37d86f710ba 0x1b41ec864d0096)) (q (w 0x1ef2024c9fb118a 0x6cc42888610016 0x1b41ec864d0096 0xd2005c9fb118a) (w 0x19340d980470a1e 0x86a01ac5b107b2 0x21541588bad02be 0x1d3c00580350a36)))) (q (q (q (w 0x6cc03680490b62 0x19ec02589fb118a 0x1bdc36c83d90c9a 0xa4020400b8df6) (w 0x209445f8035004e 0x2c40f881b0f52 0x6c01f80110026 0x2e00b800304ae)) (q (w 0x243413d85db05bd 0x30f40a981df03ea 0x16fc2dc862f0dc2 0x8040ff86fb0db2) (w 0x1644924011807a 0x7fc10080138c06 0x4a020c7970f0a 0x258c65c82d50516))) (q (q (w 0x1b1c33d874f0082 0x1e1400b85df07b2 0x1e8400d878f0f2e 0x2102005c00b007e) (w 0x137c675805503d6 0x16e4169874b1922 0x216442680230472 0x15840548103002a)) (q (w 0x1c2433d85df0c16 0xf6432687b70b8a 0x213403e88408027 0x14006852d002f) (w 0x14a401080130076 0x6c3db85ef075e 0x17b401985ed10b2 0x20ca009c0030016))))) (q (q (q (q (w 0x116c0158563012e 0x19ec25c86d50e96 0x14a438483d90c9a 0x40c03685c510b2) (w 0x49405485df0c16 0x5443385ef109a 0x6c1ec87b704ae 0x20cc2f780168043)) (q (w 0x8401d8005001a 0x14a41d787b710b2 0xc00580130bda 0x6a40088a60800b) (w 0x20c4338863010a 0x1edc37d86f70152 0x16042d1402190b2 0xec4170890d065e))) (q (q (w 0x440f181e10072 0x219c4318085007a 0x1edc42c8021008a 0x17b42df83af0036) (w 0x4c001800b000a 0x14341108b16800b 0x46388802513ee 0x54030874f10d5)) (q (w 0x14b404b800d1056 0x40c061806d0022 0x19ec32686f70106 0xf6437d80a90c16) (w 0xc002801b0bbe 0xfb455740118016 0x20ac3db80171986 0x14b437d800d0dee)))) (q (q (q (w 0x6c008803b15ca 0x460058529075e 0x50c143858f05bd 0x7fc10080970e8a) (w 0x109443588331082 0x2a4081800d1056 0x1bec37b85df0c16 0x5ba009c01b0f6e)) (q (w 0x20d42d880270052 0xebc00b4015808a 0x1bdc006882b002a 0x1edc29480130df6) (w 0x5e00d85150312 0xca4554816f10d5 0x20ac00a801700c6 0x4c01d8045001a))) (q (q (w 0x1bec35786f70f6e 0x4428a81890bbe 0x46002800b0036 0x4e289838703a5) (w 0x4c4018805b0031 0x8845a1401787da 0x326c38f80830352 0x11fc39f8051002e)) (q (w 0x1bdc42c889f109a 0x342400d87b70df6 0x235a00bc013001a 0x21ac4198841010a) (w 0x44009800d002e 0x46001800b000a 0x5e4278c571085 0x6c01380830781)))))) (q (q (q (q (q (w 0x5045d840198706 0x5c00c8021827e 0x158c1c1845b04a2 0x171437e85df0d8e) (w 0x662f886fb0dee 0x102c22e83530575 0x210c63580171a0e 0x8e2ef86c7109e)) (q (w 0x25c0b780610849 0x1d3c32680270122 0x84012c3d90cf6 0x14b4006882b0046) (w 0x6c37d86f70032 0x662f88561075e 0x116c2e286fd1611 0x17c400b40238ac6))) (q (q (w 0x2b0c22d85450046 0x6428a8563001a 0x109200bc5df0d8e 0x24404b80ff0056) (w 0x6e42d081730e96 0xf64326867b109e 0x210c3dc85c50e12 0x6c43488350be2)) (q (w 0x1bec37b882b0a52 0x5400484248057 0x182c01288311052 0x19ec3a7864d0bbe) (w 0x8441585b107b2 0xac2f886fb0dee 0x95c00d8017001a 0xc00c8529075e)))) (q (q (q (w 0x260058011000a 0x47200ac00b0026 0x5e427884304a6 0x114014821b0b51) (w 0xd43a785b1004e 0x1ebc4a88849108a 0x19ec12b8017009a 0x17c437d86f707b2)) (q (w 0x24008801b001a 0x54001800b000a 0x210c08a811c802f 0x6641a884f0372) (w 0x254441b88d71051 0x342f88019009a 0x440048015002e 0x16002800b0006))) (q (q (w 0x2c1c3a440098f3e 0x303c22d87cd02da 0x1e841a185630706 0x5c402e40118f2a) (w 0x26043ca80110f22 0x242f685f10f42 0x2c009800b000a 0x1e842a280228023)) (q (w 0x145400585ed1586 0x4600480050022 0x2492009c5ed0011 0x1e8400687930126) (w 0x2400887910026 0x1e5c00583af0a52 0x17b4029400b800a 0xc002800b0012))))) (q (q (q (q (w 0x2092002c0a50007 0x6d2003c817000e 0xca411a80db0ae6 0x2a7405882410086) (w 0x17cc11784cf0806 0x26408481350136 0x1400d8037038a 0x101a004c003021a)) (q (w 0x178424e83bb0966 0x1034120834f0666 0x42402588410816 0x1aec357869b0c16) (w 0x6c42c87b70bbe 0x26437d80a708b6 0x2e2f98823006e 0xc0e280050012))) (q (q (w 0xb401740098a52 0x26c2f984cf153a 0xc0868005026a 0x12543778730800b) (w 0xc01b809d0bde 0x71400480050016 0x7a002c5290006 0x117c233815501d2)) (q (w 0x18ac05b8b3517fe 0x14a442285ed0dd6 0x264324810d0232 0x32c0258037038a) (w 0x198437e87090be2 0x12641ec85c50df6 0x2600d80050006 0x294c1de83910939)))) (q (q (q (w 0x19b2005c3330c6a 0x20ac2f6800b08be 0x1aec37b80cf0482 0x75420588fd0d36) (w 0x240d585df0df6 0x14065804b0c92 0x71404c800f0036 0x3342002c003006e)) (q (w 0x287c5f68bff0bde 0xf640ea86610096 0xdc0e280990232 0x4061801b0006) (w 0x14340e74001800a 0x1f2445f83f70b4e 0x1402583ba800b 0xca422d830f079e))) (q (q (w 0x100c0848241088a 0x133c54e836b045e 0x1bdc2ef86af0d36 0x142a002c0370df6) (w 0x4241dd83cf120e 0x3f4411836b001e 0x2a742ef869b000a 0x4d42f7822f099e)) (q (w 0x6c001810d19ba 0x2614c81f4800b 0x4600185ef19b9 0x1272009c0b50005) (w 0xccc00585e10846 0x1a6c47e8241069e 0x2e20585df0d76 0x12f419583250779))))))))) (q (q (q (q (q (w 0x25c25188130bc2 0x102c206800b01f2 0x1a6c30585291082 0x1edc2ef86bb0d5e) (w 0xdc37d86f71056 0xc0028cdd001e 0x3ec00340159046 0x4400a804b01fa)) (q (w 0x1437d86f71056 0xc01b800f0036 0x48c0c240058a52 0xda405781eb01ae) (w 0x17c43e88cf10136 0x6dc1068150800f 0x1bbc00586f50106 0x14a43e88cf106d2))) (q (q (w 0x6ac065860b081a 0x20ac2ef86af0d76 0x1c01b86fb0dee 0x6cc2f8800f03ce) (w 0x32c02583d90c9a 0x4001801b000a 0x38c1b58b3a800b 0x1f4424a809b0096)) (q (w 0x2e01b800f094e 0x2cec20b842f01e9 0x4c04d822f099e 0xc00781090016) (w 0x2fa005c01b000a 0x116c14c8009030e 0x30ac38d86eb0106 0x12546788731033a)))) (q (q (q (w 0x177c3578109094e 0xdc37d86f71056 0x3e40f44009801e 0xdc2ef86af038e) (w 0x440ce88628023 0x1bdc41585ef1082 0x1edc004800f0df6 0x4002800b006e)) (q (w 0x3e411801b0006 0xf3c0d981990011 0x6ac1ec86870c9a 0x32c198804b0016) (w 0x4002800f019a 0x600180370036 0x337c0014005801a 0x664194865e8013))) (q (q (w 0x2104637803707da 0x1400180010012 0x110c04b801c8017 0x177c35782411552) (w 0xca40a783ca801b 0x290425e84bf001a 0x1c1446b81410a32 0x1bd42d880370816)) (q (w 0x1bac00281ab04ea 0x40f383ef0bda 0x2c2f880030016 0x137a002c79f0003) (w 0xbf400387931302 0x1e8423186c31172 0x2446a80370bda 0x1e00087950006))))) (q (w 0x1b0a004c5ed0011 0x1e8423181131342 0xdc3ca80070012 0x12000c0010006) (w 0x10be2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h55 h56 h57 h59 h61 h62 h69 h73 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2501434 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4063,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u32 Z1187 32),Z2063,Z3327⟩,⟨(R (R Z510 u66 66) u73 73),(R u32 Z1400 32),Z2256,Z3633⟩,⟨Z747,(R u32 Z1623 32),(R Z2459 u64 64),Z3861⟩,⟨(R u18 Z985 18),(R u69 Z1888 69),(R u62 Z2761 62),(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4109,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1235,(R u34 Z2122 34),Z3456⟩,⟨Z548,Z1447,(R Z2300 u61 61),Z3692⟩,⟨Z792,(R u98 Z1739 98),(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨(R Z1044 u5 5),(R u98 Z1938 98),(R Z2908 u119 119),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z309,(R Z4129 u56 56),Z309,Z309⟩,(R u18 Z1302 18),Z2185,Z3521⟩,⟨Z617,(R (R Z1497 u95 95) u125 125),(R u62 Z2339 62),Z3758⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,(R (R Z2645 u119 119) u123 123),Z3916⟩,⟨(R u18 Z1083 18),Z1985,Z3085,Z4022⟩⟩,⟨⟨⟨Z400,Z4153,Z400,Z400⟩,(R Z1363 u59 59),Z2228,Z3579⟩,⟨Z671,(R (R Z1550 u96 96) u126 126),(R u63 Z2388 63),Z3794⟩,⟨Z937,(R u98 Z1836 98),Z2700,(R Z3936 u56 56)⟩,⟨Z1132,Z2040,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4085,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1205 u56 56),(R u57 Z2070 57),Z3335⟩,⟨Z518,(R u32 Z1411 32),Z2262,Z3641⟩,⟨Z777,(R (R u32 Z1631 32) u64 64),(R u128 Z2481 128),Z3873⟩,⟨(R u82 Z1000 82),(R u69 Z1898 69),Z2783,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4115,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1247,(R u98 Z2145 98),Z3464⟩,⟨Z565,Z1464,(R (R Z2323 u111 111) u125 125),Z3716⟩,⟨(R u32 Z796 32),Z1746,Z2594,Z3901⟩,⟨(R u69 Z1052 69),(R u98 Z1948 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨Z319,Z4135,Z319,Z319⟩,(R u82 Z1319 82),(R Z2196 u59 59),Z3539⟩,⟨Z622,(R u32 Z1502 32),Z2351,Z3763⟩,⟨(R u82 Z909 82),(R (R Z1796 u67 67) u97 97),Z2656,Z3922⟩,⟨(R u18 Z1094 18),(R (R Z2008 u111 111) u119 119),(R (R Z3092 u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨Z404,Z4160,Z404,Z404⟩,Z1369,Z2235,Z3593⟩,⟨Z716,(R u63 (R u32 Z1562 32) 63),(R u63 Z2396 63),Z3806⟩,⟨Z952,Z1850,Z2719,Z3943⟩,⟨(R Z1151 u55 55),Z2044,(R u63 Z3246 63),(R Z4046 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4095 u56 56),Z185,Z185⟩,Z1215,(R u57 Z2083 57),Z3382⟩,⟨Z525,Z1423,Z2270,Z3661⟩,⟨(R u32 Z783 32),(R u34 (R u1 Z1668 1) 34),Z2511,Z3880⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),(R Z2805 u126 126),(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4119,(R u69 Z275 69),(R u69 Z275 69)⟩,Z1256,(R u98 Z2154 98),Z3489⟩,⟨Z598,(R Z1471 u61 61),(R (R Z2328 u111 111) u125 125),Z3724⟩,⟨Z818,Z1763,(R (R Z2616 u55 55) u59 59),Z3907⟩,⟨(R u69 Z1063 69),Z1959,(R u62 (R u57 Z2966 57) 62),Z4002⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4141,(R u69 Z330 69),(R u69 Z330 69)⟩,(R u82 Z1331 82),Z2211,Z3546⟩,⟨Z634,(R u62 Z1510 62),Z2362,Z3773⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1802 34),Z2679,Z3928⟩,⟨(R u82 Z1113 82),Z2013,(R u128 Z3114 128),(R Z4030 u56 56)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),Z2241,Z3614⟩,⟨Z720,(R u63 Z1569 63),(R u63 Z2402 63),Z3830⟩,⟨(R (R Z967 u67 67) u81 81),Z1866,(R (R Z2726 u55 55) u61 61),Z3949⟩,⟨Z1161,Z2051,(R u128 (R u127 Z3298 127) 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4105,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R Z1230 u96 96),(R (R (R Z2115 u73 73) u97 97) u121 121),Z3446⟩,⟨Z531,Z1430,Z2276,Z3684⟩,⟨(R u32 Z787 32),(R u34 Z1726 34),(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨Z1025,(R u34 Z1924 34),(R u128 Z2902 128),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z288,Z4125,Z288,Z288⟩,Z1288,Z2170,Z3498⟩,⟨Z612,Z1490,(R u62 Z2332 62),Z3738⟩,⟨(R (R Z828 u79 79) u96 96),Z1769,Z2630,Z3911⟩,⟨(R Z1071 u81 81),(R Z1979 u55 55),(R u62 (R u57 Z2972 57) 62),Z4013⟩⟩,⟨⟨⟨Z353,(R Z4145 u56 56),Z353,Z353⟩,Z1343,(R (R Z2222 u111 111) u123 123),Z3561⟩,⟨(R u69 Z653 69),Z1532,(R Z2376 u126 126),Z3787⟩,⟨Z926,(R u98 Z1826 98),Z2693,Z3932⟩,⟨(R u82 Z1121 82),Z2029,(R u62 Z3194 62),Z4038⟩⟩,⟨⟨Z497,(R (R Z1393 u95 95) u123 123),Z2250,Z3618⟩,⟨Z725,(R u32 Z1607 32),Z2450,Z3840⟩,⟨(R u18 Z972 18),Z1881,(R Z2749 u119 119),Z3953⟩,⟨(R (R Z1180 u95 95) u119 119),Z2056,Z3319,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4079,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1190 32),Z2064,Z3328⟩,⟨Z512,(R u32 Z1401 32),Z2257,Z3635⟩,⟨Z748,(R (R u32 Z1628 32) u64 64),(R Z2460 u64 64),Z3863⟩,⟨(R u82 Z997 82),Z1892,(R u62 Z2762 62),Z3959⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z4110 u56 56),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1236,(R u34 Z2128 34),Z3460⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1452,(R Z2302 u61 61),Z3697⟩,⟨(R u32 Z793 32),(R u98 Z1740 98),(R u98 (R u82 Z2583 82) 98),(R Z3897 u79 79)⟩,⟨(R Z1046 u5 5),(R u98 Z1942 98),(R u57 Z2920 57),Z3981⟩⟩,⟨⟨⟨Z310,Z4131,Z310,Z310⟩,(R u18 Z1303 18),(R Z2191 u59 59),Z3524⟩,⟨Z618,(R (R Z1499 u95 95) u125 125),(R u62 Z2341 62),Z3759⟩,⟨(R u18 (R Z900 u2 2) 18),Z1789,(R (R Z2646 u119 119) u123 123),Z3918⟩,⟨(R u18 Z1087 18),Z1997,Z3086,Z4023⟩⟩,⟨⟨⟨Z401,(R Z4154 u56 56),Z401,Z401⟩,(R Z1364 u59 59),Z2229,Z3582⟩,⟨Z694,(R (R Z1552 u96 96) u126 126),(R u63 Z2390 63),Z3799⟩,⟨Z940,(R u98 Z1837 98),Z2706,Z3938⟩,⟨Z1135,Z2041,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1211,(R u57 Z2076 57),Z3337⟩,⟨Z519,(R u32 Z1412 32),Z2265,Z3642⟩,⟨Z779,(R (R u32 Z1632 32) u64 64),(R Z2483 u111 111),Z3874⟩,⟨(R u82 Z1007 82),Z1905,Z2789,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4116,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u57 Z1248 57),(R u98 Z2148 98),Z3465⟩,⟨Z593,Z1468,(R Z2324 u111 111),Z3718⟩,⟨(R u32 Z797 32),Z1751,Z2597,Z3902⟩,⟨Z1053,(R u98 Z1950 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨Z320,Z4136,Z320,Z320⟩,(R u82 Z1322 82),Z2198,Z3540⟩,⟨Z628,(R u32 Z1503 32),Z2356,Z3764⟩,⟨(R u82 Z910 82),Z1799,(R Z2670 u56 56),Z3923⟩,⟨(R u82 Z1103 82),(R (R Z2009 u111 111) u119 119),(R (R Z3093 u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨Z405,(R Z4163 u56 56),Z405,Z405⟩,Z1370,Z2236,Z3595⟩,⟨Z717,(R u63 (R u32 Z1563 32) 63),(R u63 Z2398 63),Z3813⟩,⟨Z961,Z1852,(R (R Z2721 u55 55) u61 61),Z3944⟩,⟨(R Z1153 u55 55),Z2045,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨Z187,Z4099,Z187,Z187⟩,Z1218,Z2086,Z3385⟩,⟨Z528,Z1424,Z2272,Z3665⟩,⟨Z784,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2538 u81 81) u97 97) u121 121),Z3881⟩,⟨(R u82 Z1012 82),(R u34 Z1917 34),(R u128 Z2899 128),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u69 Z277 69),(R Z4120 u56 56),(R u69 Z277 69),(R u69 Z277 69)⟩,Z1262,(R u98 Z2160 98),Z3491⟩,⟨Z599,(R Z1473 u61 61),Z2329,Z3726⟩,⟨Z821,Z1764,(R (R Z2619 u55 55) u59 59),Z3908⟩,⟨Z1064,Z1962,(R u57 Z2968 57),Z4005⟩⟩,⟨⟨⟨Z336,Z4142,Z336,Z336⟩,(R u82 Z1332 82),(R (R Z2217 u111 111) u123 123),Z3553⟩,⟨(R Z640 u5 5),(R u62 (R u32 Z1513 32) 62),Z2364,Z3774⟩,⟨Z917,(R u34 Z1810 34),Z2680,Z3929⟩,⟨(R u82 Z1115 82),Z2016,(R u128 Z3115 128),Z4032⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),Z2242,Z3615⟩,⟨Z721,(R u63 Z1571 63),Z2435,Z3833⟩,⟨(R (R Z969 u67 67) u81 81),(R Z1875 u5 5),Z2745,Z3950⟩,⟨Z1167,Z2052,(R u128 (R (R Z3316 u96 96) u126 126) 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4106,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R Z1232 u96 96),(R (R (R Z2116 u73 73) u97 97) u121 121),Z3447⟩,⟨Z532,Z1436,Z2283,Z3686⟩,⟨(R u32 Z789 32),(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨Z1027,(R u98 Z1932 98),(R u128 Z2903 128),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z300,Z4126,Z300,Z300⟩,(R u18 Z1290 18),Z2172,Z3500⟩,⟨Z613,(R Z1494 u95 95),Z2333,Z3739⟩,⟨(R u18 (R u1 Z833 1) 18),Z1770,Z2636,Z3912⟩,⟨Z1076,(R Z1982 u55 55),(R u62 Z2978 62),Z4017⟩⟩,⟨⟨⟨Z392,(R Z4146 u56 56),Z392,Z392⟩,Z1344,Z2223,Z3572⟩,⟨Z654,Z1534,(R Z2380 u126 126),Z3789⟩,⟨Z934,(R u98 Z1827 98),Z2696,Z3933⟩,⟨Z1126,(R Z2034 u56 56),(R u62 Z3195 62),Z4039⟩⟩,⟨⟨Z498,Z1394,Z2252,Z3619⟩,⟨Z726,(R u32 Z1617 32),Z2453,Z3854⟩,⟨(R u18 Z974 18),(R u69 Z1882 69),(R (R Z2750 u119 119) u125 125),Z3954⟩,⟨(R (R Z1181 u95 95) u119 119),Z2057,Z3321,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),Z4081,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1196 32),Z2065,Z3331⟩,⟨Z513,(R u32 Z1406 32),Z2258,Z3637⟩,⟨Z749,(R (R u32 Z1629 32) u64 64),(R u128 Z2473 128),Z3866⟩,⟨(R u82 Z998 82),(R u69 Z1893 69),(R Z2776 u56 56),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4112,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u57 Z1239 57),(R u34 Z2132 34),Z3462⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z1453,Z2307,Z3703⟩,⟨(R u32 Z794 32),(R u98 Z1742 98),(R u98 (R u82 Z2586 82) 98),Z3898⟩,⟨(R Z1048 u5 5),(R u98 Z1943 98),(R u57 Z2922 57),Z3983⟩⟩,⟨⟨⟨Z317,Z4133,Z317,Z317⟩,(R u18 Z1306 18),(R Z2193 u59 59),Z3525⟩,⟨Z619,Z1500,(R u62 Z2343 62),Z3760⟩,⟨(R u82 Z906 82),(R (R Z1794 u67 67) u97 97),Z2647,(R Z3919 u79 79)⟩,⟨(R u18 Z1088 18),(R (R Z2005 u111 111) u119 119),Z3087,Z4024⟩⟩,⟨⟨⟨Z402,Z4156,Z402,Z402⟩,(R Z1366 u59 59),Z2230,Z3589⟩,⟨Z695,(R u63 (R u32 Z1557 32) 63),(R u63 Z2392 63),Z3800⟩,⟨Z941,(R u98 Z1839 98),Z2707,(R Z3940 u79 79)⟩,⟨Z1141,Z2042,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4091,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1212,Z2077,Z3339⟩,⟨Z522,(R u32 Z1413 32),Z2267,Z3644⟩,⟨(R u32 Z780 32),(R u34 (R u1 Z1663 1) 34),Z2488,Z3875⟩,⟨(R u82 Z1008 82),(R u34 Z1906 34),Z2795,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4117,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u57 Z1251 57),(R u98 Z2151 98),Z3467⟩,⟨Z595,(R Z1469 u61 61),(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨Z814,Z1752,Z2598,Z3904⟩,⟨(R u69 Z1057 69),Z1955,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z4137 u56 56),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u82 Z1323 82),Z2200,Z3543⟩,⟨Z630,(R u62 (R u32 Z1504 32) 62),Z2357,Z3765⟩,⟨(R u82 Z912 82),(R u34 Z1800 34),(R Z2673 u56 56),Z3924⟩,⟨(R u82 Z1107 82),(R (R Z2010 u111 111) u119 119),(R (R Z3094 u59 59) u64 64),Z4028⟩⟩,⟨⟨(R u1 Z417 1),Z1375,Z2239,Z3596⟩,⟨Z718,(R u63 Z1566 63),(R u63 Z2399 63),Z3816⟩,⟨(R (R Z964 u67 67) u81 81),Z1854,(R (R Z2722 u55 55) u61 61),Z3945⟩,⟨(R Z1154 u55 55),Z2046,(R u128 (R u127 Z3295 127) 128),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4103,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1224,Z2091,Z3424⟩,⟨Z529,Z1428,Z2274,Z3668⟩,⟨(R u32 Z785 32),(R u34 Z1719 34),(R (R (R Z2539 u81 81) u97 97) u121 121),Z3882⟩,⟨Z1021,(R u34 Z1918 34),(R u128 Z2900 128),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4122,(R u69 Z282 69),(R u69 Z282 69)⟩,(R (R (R Z1285 u73 73) u81 81) u121 121),(R u98 Z2161 98),Z3495⟩,⟨Z600,Z1478,Z2330,Z3733⟩,⟨(R (R Z826 u79 79) u96 96),Z1765,(R (R Z2620 u55 55) u59 59),Z3909⟩,⟨(R u69 Z1065 69),Z1965,(R u57 Z2969 57),Z4007⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4143,(R u69 Z342 69),(R u69 Z342 69)⟩,Z1337,(R (R Z2219 u111 111) u123 123),Z3559⟩,⟨(R Z643 u5 5),(R u62 (R u32 Z1515 32) 62),Z2368,Z3784⟩,⟨Z922,(R u34 Z1811 34),Z2681,Z3930⟩,⟨(R u82 Z1119 82),Z2020,Z3117,Z4034⟩⟩,⟨⟨(R u1 Z424 1),(R Z1391 u123 123),Z2243,Z3616⟩,⟨Z722,(R u63 Z1572 63),Z2446,Z3835⟩,⟨Z970,(R Z1877 u5 5),(R (R Z2747 u119 119) u125 125),Z3951⟩,⟨(R (R Z1177 u95 95) u119 119),Z2053,Z3317,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4107,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R Z1233 u96 96),Z2117,Z3449⟩,⟨Z533,(R Z1442 u96 96),(R Z2297 u61 61),Z3688⟩,⟨Z790,(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨Z1032,(R u98 Z1936 98),Z2904,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z305,Z4127,Z305,Z305⟩,(R u18 Z1293 18),Z2174,Z3505⟩,⟨Z614,(R (R Z1495 u95 95) u125 125),(R u62 Z2335 62),Z3745⟩,⟨(R u18 (R u1 Z836 1) 18),Z1777,(R (R Z2641 u119 119) u123 123),Z3913⟩,⟨(R u18 Z1077 18),(R Z1983 u55 55),(R (R Z3016 u121 121) u126 126),Z4018⟩⟩,⟨⟨⟨Z398,Z4149,Z398,Z398⟩,Z1349,Z2224,Z3574⟩,⟨(R u69 Z664 69),(R (R Z1548 u96 96) u126 126),(R Z2381 u126 126),Z3792⟩,⟨Z935,(R u98 Z1828 98),Z2697,Z3934⟩,⟨Z1129,(R Z2037 u56 56),(R u62 Z3196 62),Z4040⟩⟩,⟨⟨Z501,(R u32 Z1395 32),Z2253,Z3620⟩,⟨Z729,(R u32 Z1618 32),(R Z2456 u64 64),Z3858⟩,⟨(R u18 Z981 18),Z1886,(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨Z1182,Z2058,Z3323,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),Z4083,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1199 32),(R u57 Z2067 57),Z3333⟩,⟨Z517,(R u32 Z1407 32),Z2259,Z3639⟩,⟨Z750,(R (R u32 Z1630 32) u64 64),(R u128 Z2475 128),Z3868⟩,⟨(R u82 Z999 82),(R u69 Z1894 69),Z2782,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4114,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u57 Z1242 57),(R u34 Z2134 34),Z3463⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z1455,Z2309,Z3704⟩,⟨Z795,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨Z1051,(R u98 Z1944 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨Z318,Z4134,Z318,Z318⟩,(R u82 Z1316 82),(R Z2195 u59 59),Z3536⟩,⟨Z621,(R u32 Z1501 32),(R u62 Z2345 62),Z3762⟩,⟨(R u82 Z907 82),(R (R Z1795 u67 67) u97 97),Z2655,Z3920⟩,⟨(R u18 Z1089 18),(R Z2006 u111 111),Z3091,Z4025⟩⟩,⟨⟨⟨Z403,(R Z4158 u56 56),Z403,Z403⟩,(R Z1367 u59 59),Z2231,Z3591⟩,⟨Z707,(R u63 (R u32 Z1560 32) 63),(R u63 Z2394 63),Z3803⟩,⟨Z948,(R u98 Z1841 98),Z2710,Z3941⟩,⟨Z1150,Z2043,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨Z184,Z4093,Z184,Z184⟩,Z1214,(R u57 Z2080 57),Z3341⟩,⟨Z524,Z1418,Z2269,Z3651⟩,⟨Z781,(R u34 (R u1 Z1666 1) 34),(R u57 Z2499 57),Z3879⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),(R Z2800 u126 126),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4118,(R u69 Z244 69),(R u69 Z244 69)⟩,(R u57 Z1254 57),(R u98 Z2152 98),Z3488⟩,⟨Z596,(R Z1470 u61 61),(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨Z816,Z1754,(R (R Z2615 u55 55) u59 59),Z3906⟩,⟨Z1058,Z1958,Z2965,Z3999⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4139,(R u69 Z329 69),(R u69 Z329 69)⟩,(R u82 Z1325 82),Z2205,Z3545⟩,⟨Z631,(R u62 Z1509 62),Z2359,Z3769⟩,⟨(R u82 Z914 82),(R u34 Z1801 34),Z2678,Z3926⟩,⟨(R u82 Z1109 82),Z2011,(R (R Z3096 u59 59) u64 64),Z4029⟩⟩,⟨⟨(R u1 Z420 1),Z1381,Z2240,Z3613⟩,⟨Z719,(R u63 Z1568 63),(R u63 Z2401 63),Z3823⟩,⟨(R (R Z966 u67 67) u81 81),Z1855,(R (R Z2724 u55 55) u61 61),Z3947⟩,⟨(R Z1155 u55 55),Z2047,(R u128 (R u127 Z3296 127) 128),Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4104,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1227,(R (R (R Z2114 u73 73) u97 97) u121 121),Z3445⟩,⟨Z530,Z1429,Z2275,Z3680⟩,⟨Z786,(R u34 Z1723 34),Z2541,Z3883⟩,⟨Z1023,(R u34 Z1922 34),Z2901,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z287,Z4124,Z287,Z287⟩,(R (R (R Z1286 u73 73) u81 81) u121 121),(R u98 Z2163 98),Z3496⟩,⟨Z606,Z1479,Z2331,Z3735⟩,⟨(R (R Z827 u79 79) u96 96),Z1768,Z2623,Z3910⟩,⟨(R u69 Z1069 69),Z1971,(R u62 (R u57 Z2971 57) 62),(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u79 79),Z4144,(R (R Z351 u67 67) u79 79),(R (R Z351 u67 67) u79 79)⟩,Z1341,(R (R Z2221 u111 111) u123 123),Z3560⟩,⟨(R u69 Z652 69),(R u62 (R u32 Z1516 32) 62),Z2370,Z3786⟩,⟨Z924,(R u34 Z1813 34),Z2682,Z3931⟩,⟨(R u82 Z1120 82),Z2026,(R Z3121 u123 123),Z4036⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1392 u95 95) u123 123),Z2247,Z3617⟩,⟨Z723,(R u63 Z1573 63),Z2448,Z3837⟩,⟨(R u18 Z971 18),Z1880,(R (R Z2748 u119 119) u125 125),Z3952⟩,⟨(R (R Z1179 u95 95) u119 119),Z2055,Z3318,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4108,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R Z1234 u96 96),(R u34 Z2119 34),Z3452⟩,⟨Z536,(R Z1446 u96 96),(R Z2299 u61 61),Z3690⟩,⟨(R u32 Z791 32),(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨Z1038,(R u98 Z1937 98),(R u128 Z2905 128),(R (R Z3977 u56 56) u79 79)⟩⟩,⟨⟨⟨Z308,Z4128,Z308,Z308⟩,(R u18 Z1299 18),Z2179,Z3517⟩,⟨Z616,(R (R Z1496 u95 95) u125 125),(R u62 Z2337 62),Z3756⟩,⟨(R u18 (R u1 Z838 1) 18),Z1778,(R (R Z2642 u119 119) u123 123),(R Z3914 u56 56)⟩,⟨(R u18 Z1081 18),(R Z1984 u55 55),Z3071,Z4020⟩⟩,⟨⟨⟨Z399,Z4150,Z399,Z399⟩,Z1355,Z2226,Z3575⟩,⟨(R (R Z667 u73 73) u79 79),(R (R Z1549 u96 96) u126 126),(R u63 Z2385 63),Z3793⟩,⟨Z936,(R u98 Z1829 98),Z2699,Z3935⟩,⟨Z1130,Z2039,(R u62 Z3197 62),Z4041⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u32 Z1399 32),Z2254,Z3632⟩,⟨Z735,(R u32 Z1620 32),(R Z2458 u64 64),Z3860⟩,⟨(R u18 Z983 18),(R u69 Z1887 69),Z2753,Z3956⟩,⟨(R u32 Z1184 32),Z2060,Z3325,(R Z4061 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
