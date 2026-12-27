import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s1872382 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443220149) (lf 68727060930605) (lf 15704899690)) (node (lf 10403111059) (lf 127008023109831) (lf 1121530463204868280) (lf 16108003440)) (node (lf 88521223397517) (lf 133605092909203) (lf 3440987) (lf 88521223397517)) (node (lf 11342766217) (lf 121510733455517) (lf 131951059927056) (lf 11342766217))) (node (node (lf 13355901063) (lf 136901614182553) (lf 1695919) (lf 16912924796)) (node (lf 1252013892092182534) (lf 58829979639883) (lf 3195139) (lf 138555109113976)) (node (lf 1318945) (lf 14832803989) (lf 3457383) (lf 1318945)) (node (lf 8633913991695816810658) (lf 63229100089443) (lf 131951596797976) (lf 8633913991695816810658))) (node (node (lf 11476787339) (lf 8389107757) (lf 134156727894226) (lf 15435874371)) (node (lf 7896026202252887867526) (lf 100344827939109294114947084) (lf 3195173) (lf 7896026202252887867526)) (node (lf 417827) (lf 5973401625) (lf 3391859) (lf 417827)) (node (lf 11745419407) (lf 1612345848116068390) (lf 131951865233436) (lf 11745419407))) (node (node (lf 11745239183) (lf 811075) (lf 9298276040563618513076) (lf 126458199326806)) (node (lf 10537361547) (lf 7583965201) (lf 3440973) (lf 10537361547)) (node (lf 1026919682631073954) (lf 121510733439179) (lf 3506557) (lf 1026919682631073954)) (node (lf 102816619585683) (lf 136905372803273) (lf 15435874339) (lf 102816619585683)))) (node (node (node (lf 1204363) (lf 100617327796375) (lf 9298240007368016167084) (lf 16912859260)) (node (lf 14161240211) (lf 1035941177416278150) (lf 1711436585663037500) (lf 131956831289446)) (node (lf 121508719730837) (lf 1089988771796639890) (lf 3318163) (lf 121508719730837)) (node (lf 12416524425) (lf 139103053717661) (lf 85772107743256) (lf 12416524425))) (node (node (lf 92918464454791) (lf 1116994424628641944) (lf 1657386792527921200) (lf 14631256154)) (node (lf 12282175639) (lf 129207314784459) (lf 3326211) (lf 12282175639)) (node (lf 2214830097) (lf 1540279456911474758) (lf 3391851) (lf 2214830097)) (node (lf 12684992683) (lf 1053968771944571042) (lf 10469269532) (lf 12684992683))) (node (node (lf 13624500363) (lf 103916399665309) (lf 2007157) (lf 16912449603)) (node (lf 84628054252200188107210760) (lf 14832738445) (lf 3309863) (lf 84628054252200188107210760)) (node (lf 1466531) (lf 136903762043093) (lf 3252619) (lf 1466531)) (node (lf 7583703057) (lf 15504007367) (lf 1425443) (lf 7583703057))) (node (node (lf 11745222791) (lf 1745097) (lf 2039929) (lf 136353804124246)) (node (lf 102814874558603) (lf 50033618231379) (lf 3457359) (lf 102814874558603)) (node (lf 96218610196615) (lf 120960977551514) (lf 85771570872336) (lf 96218610196615)) (node (lf 6863008549520194945170) (lf 8855486620552901755048) (lf 16241680498) (lf 6863008549520194945170)))) (node (node (node (lf 1105927) (lf 100617260679318) (lf 1974503) (lf 14362787926)) (node (lf 29139004497941) (lf 15638012103) (lf 139104664395965) (lf 131957099724906)) (node (lf 10805797007) (lf 14564368595) (lf 3473761) (lf 10805797007)) (node (lf 1400875) (lf 1135028616763703452) (lf 12483493912) (lf 1400875))) (node (node (lf 1812062219) (lf 103916399583387) (lf 1990771) (lf 15704997994)) (node (lf 118209782161559) (lf 1053962173398221003) (lf 3547567) (lf 118209782161559)) (node (lf 270361) (lf 119311441748119) (lf 3375473) (lf 270361)) (node (lf 15906250925) (lf 958565) (lf 12483526684) (lf 15906250925))) (node (node (lf 95118293049483) (lf 139100906021021) (lf 68727597867061) (lf 126457662455886)) (node (lf 119309428007049) (lf 1504246261309063182) (lf 3350935) (lf 119309428007049)) (node (lf 1417379) (lf 136903762043033) (lf 3449251) (lf 1417379)) (node (lf 132503030800529) (lf 1908841) (lf 1523747) (lf 132503030800529))) (node (node (lf 1187857) (lf 1876181) (lf 1693419988130136120) (lf 126458467762266)) (node (lf 12550627467) (lf 50033618214931) (lf 3359063) (lf 12550627467)) (node (lf 127005875364007) (lf 6241869853) (lf 12214992912) (lf 127005875364007)) (node (lf 12416622771) (lf 15906726059) (lf 1523886) (lf 12416622771)))) (node (node (node (lf 10134610055) (lf 136901614297269) (lf 1925327) (lf 15704965226)) (node (lf 954862087519273109) (lf 15638012041) (lf 139104597278908) (lf 136355548954736)) (node (lf 10738679958) (lf 14832836821) (lf 3342691) (lf 10738679958)) (node (lf 129205167038635) (lf 193520221159456) (lf 119856968712216) (lf 129205167038635))) (node (node (lf 9597722763) (lf 103366643826842) (lf 1666395090623021106) (lf 16912957564)) (node (lf 12282159239) (lf 5436448843) (lf 3522841) (lf 12282159239)) (node (lf 10805780625) (lf 118761685827734) (lf 3482023) (lf 10805780625)) (node (lf 11879702699) (lf 2007269) (lf 119857237147676) (lf 11879702699))) (node (node (lf 1215980696489771014) (lf 1441184869865881632) (lf 139104664576213) (lf 136353267253326)) (node (lf 1269787) (lf 5436465225) (lf 3178821) (lf 1269787)) (node (lf 1876137) (lf 1558296054712647754) (lf 3375485) (lf 1876137)) (node (lf 102816619602099) (lf 108807751488355205353373736) (lf 13825761358) (lf 102816619602099))) (node (node (lf 3422740499) (lf 56630687948871) (lf 136905641107641) (lf 136354072559706)) (node (lf 120409073868939) (lf 120410953392339) (lf 3490135) (lf 120409073868939)) (node (lf 7046766631) (lf 8389369941) (lf 117657408552976) (lf 7046766631)) (node (lf 12685090997) (lf 1941613) (lf 14631157850) (lf 12685090997))))) (node (node (node (node (lf 1138823) (lf 101717107957927) (lf 139104396091627) (lf 16107552880)) (node (lf 12013723795) (lf 118211393151111) (lf 136904768684216) (lf 16242221170)) (node (lf 121506840682651) (lf 133605361344659) (lf 3473755) (lf 121506840682651)) (node (lf 15637749927) (lf 139103053766861) (lf 133050571571216) (lf 15637749927))) (node (node (lf 13356032135) (lf 833265998702641304) (lf 1080992568866095278) (lf 1523779)) (node (lf 10268893331) (lf 50033081278475) (lf 3227907) (lf 10268893331)) (node (lf 2214830105) (lf 16443416725) (lf 3506535) (lf 2214830105)) (node (lf 8633859947400709554314) (lf 106993846205060452603936802) (lf 133051108442136) (lf 8633859947400709554314))) (node (node (lf 13624270987) (lf 8389107741) (lf 134156727894194) (lf 15704342595)) (node (lf 1253401) (lf 14832738507) (lf 3309861) (lf 1253401)) (node (lf 811043) (lf 48934106505241) (lf 3424627) (lf 811043)) (node (lf 792729753094504590) (lf 1612345298024710182) (lf 133051376877596) (lf 792729753094504590))) (node (node (lf 13892722831) (lf 696397) (lf 9150688575524852891828) (lf 128657222615126)) (node (lf 12550643867) (lf 132505178595473) (lf 3359055) (lf 12550643867)) (node (lf 1368103) (lf 121510733439131) (lf 3539325) (lf 1368103)) (node (lf 133603213631667) (lf 136905372803241) (lf 15436374118) (lf 133603213631667)))) (node (node (node (lf 1335435) (lf 101167352135846) (lf 8855504637150434525356) (lf 1523894)) (node (lf 14161436819) (lf 7047028745) (lf 1711436585662906428) (lf 133056342933606)) (node (lf 6936696433977169445004) (lf 1089990970819895442) (lf 3375457) (lf 6936696433977169445004)) (node (lf 15637881001) (lf 139103053652125) (lf 10939990040) (lf 15637881001))) (node (node (lf 900812294115631238) (lf 1116994424494424216) (lf 1657386792527724592) (lf 1523813)) (node (lf 14429659287) (lf 120410282221707) (lf 3350935) (lf 14429659287)) (node (lf 270365) (lf 1540279456911474710) (lf 3457387) (lf 270365)) (node (lf 11611234445) (lf 1089997568963535010) (lf 10940022812) (lf 11611234445))) (node (node (lf 7453250302387237781643) (lf 139100906021045) (lf 68727597867123) (lf 117661569302606)) (node (lf 101715094462613) (lf 8707854109071898132620) (lf 3162419) (lf 101715094462613)) (node (lf 1859747) (lf 119311441764505) (lf 3375481) (lf 1859747)) (node (lf 97318524526737) (lf 15504007335) (lf 1425571) (lf 97318524526737))) (node (node (lf 13892706439) (lf 1876169) (lf 66528306077785) (lf 138552827412566)) (node (lf 120409073885339) (lf 63228026200147) (lf 3490127) (lf 120409073885339)) (node (lf 100616656707719) (lf 120410617757850) (lf 9663963152) (lf 100616656707719)) (node (lf 8929043885775664726162) (lf 1630362445917470794) (lf 16644333688) (lf 8929043885775664726162)))) (node (node (node (lf 1543626759) (lf 1515577) (lf 1974479) (lf 14631223386)) (node (lf 46731190542357) (lf 13490512009) (lf 139104127525053) (lf 133056611369066)) (node (lf 10805764239) (lf 14832804051) (lf 3490145) (lf 10805764239)) (node (lf 102816082665643) (lf 1135028616763637916) (lf 10201096216) (lf 102816082665643))) (node (node (lf 2885804043) (lf 102816351084699) (lf 1666395641519816786) (lf 16107651184)) (node (lf 12282159251) (lf 981897982156300426) (lf 3383707) (lf 12282159251)) (node (lf 270353) (lf 119311441649815) (lf 3408241) (lf 270353)) (node (lf 12684992653) (lf 1876195) (lf 10469531676) (lf 12684992653))) (node (node (lf 918828891648401546) (lf 1135011022027194524) (lf 139104933028083) (lf 128656685744206)) (node (lf 7969822190145161576596) (lf 1504246261309030414) (lf 3408193) (lf 7969822190145161576596)) (node (lf 1482915) (lf 977398781112287384) (lf 3506553) (lf 1482915)) (node (lf 1080961228892078224) (lf 66528037642343) (lf 1523875) (lf 1080961228892078224))) (node (node (lf 6493974569610265067656) (lf 125358554317000) (lf 1693419987324829752) (lf 128657491050586)) (node (lf 14698111115) (lf 63227757748243) (lf 3408215) (lf 14698111115)) (node (lf 127005875298439) (lf 68725718605909) (lf 12483428368) (lf 127005875298439)) (node (lf 12685058227) (lf 130307900334251) (lf 1425475) (lf 12685058227)))) (node (node (node (lf 11208351879) (lf 101717107875993) (lf 1925295) (lf 16107618416)) (node (lf 1237015) (lf 8560262142083443769480) (lf 139104060407996) (lf 138554572243056)) (node (lf 10738679950) (lf 16443449557) (lf 3359079) (lf 10738679950)) (node (lf 102816082649227) (lf 193519952724000) (lf 15369175064) (lf 102816082649227))) (node (node (lf 10403029131) (lf 103366643761306) (lf 134706483716307) (lf 13825065027)) (node (lf 14429642887) (lf 6241755211) (lf 3244315) (lf 14429642887)) (node (lf 88521156264080) (lf 118211594469526) (lf 3506545) (lf 88521156264080)) (node (lf 96218744414351) (lf 1892455) (lf 15369207836) (lf 96218744414351))) (node (node (lf 9731956875) (lf 581699) (lf 139104664576181) (lf 138552290541646)) (node (lf 50029725442067) (lf 7583965263) (lf 3195205) (lf 50029725442067)) (node (lf 1482925) (lf 1558296054712647706) (lf 3391869) (lf 1482925)) (node (lf 100617462112403) (lf 136905372803303) (lf 14362632278) (lf 100617462112403))) (node (node (lf 5570224147) (lf 56630151012359) (lf 136905574121688) (lf 138553095848026)) (node (lf 8043618171440365453450) (lf 133605092925651) (lf 3539287) (lf 8043618171440365453450)) (node (lf 7046832169) (lf 6241820701) (lf 119856431841296) (lf 7046832169)) (node (lf 12416622741) (lf 68727060930667) (lf 1425509) (lf 12416622741))))) (node (node (node (node (lf 1204359) (lf 101717107957911) (lf 139104127639757) (lf 16241770610)) (node (lf 14161207443) (lf 127008023044231) (lf 2072701) (lf 16644874360)) (node (lf 121508719730843) (lf 1089990970954121427) (lf 3490139) (lf 121508719730843)) (node (lf 12416589993) (lf 121510733389981) (lf 136349106503696) (lf 12416589993))) (node (node (lf 7305658333200028598407) (lf 1116994424628740264) (lf 1974385) (lf 13825949774)) (node (lf 100615582834835) (lf 58829174300683) (lf 3260675) (lf 100615582834835)) (node (lf 2214830105) (lf 1761367) (lf 3309929) (lf 2214830105)) (node (lf 8633913990596238000266) (lf 106994141352965631956762658) (lf 136349643374616) (lf 8633913990596238000266))) (node (node (lf 11476885643) (lf 68723570810909) (lf 134156727763122) (lf 16107044931)) (node (lf 48929945346069) (lf 15906480331) (lf 3326245) (lf 48929945346069)) (node (lf 1368227) (lf 66526426882073) (lf 3506547) (lf 1368227)) (node (lf 1450033) (lf 128108608643271) (lf 136349911810076) (lf 1450033))) (node (node (lf 11745222795) (lf 11953940565911115726914) (lf 9298262528114529304756) (lf 131955757547606)) (node (lf 14698127515) (lf 1080978823360086160) (lf 3408207) (lf 14698127515)) (node (lf 1324080283297005574) (lf 120960977617098) (lf 3383707) (lf 1324080283297005574)) (node (lf 133602945163411) (lf 136904835670185) (lf 15704809578) (lf 133602945163411)))) (node (node (node (lf 1335443) (lf 101167352135830) (lf 9298240007367613317292) (lf 1491011)) (node (lf 7748434236364146507923) (lf 14027399367) (lf 1711436585126035516) (lf 136354877866086)) (node (lf 8117414155484147122316) (lf 1089990970954113170) (lf 3408225) (lf 8117414155484147122316)) (node (lf 15637749897) (lf 1135028616763703500) (lf 11678187544) (lf 15637749897))) (node (node (lf 900812294652502150) (lf 103916399648939) (lf 1657386792259289136) (lf 1876154)) (node (lf 100615582834823) (lf 120410416439435) (lf 3449251) (lf 100615582834823)) (node (lf 2214797329) (lf 1540279456911376406) (lf 3506539) (lf 2214797329)) (node (lf 15906218155) (lf 1089999767986790562) (lf 11678220316) (lf 15906218155))) (node (node (lf 24740957888523) (lf 103916399599773) (lf 68727329415253) (lf 119860592590926)) (node (lf 101715631349911) (lf 1695823) (lf 3277107) (lf 101715631349911)) (node (lf 10773348927599370633250) (lf 136903762043081) (lf 3408249) (lf 10773348927599370633250)) (node (lf 97318524493969) (lf 127008828350631) (lf 1490979) (lf 97318524493969))) (node (node (lf 13892968591) (lf 1745101) (lf 1693419988130267224) (lf 14630559834)) (node (lf 12550627475) (lf 63227623530515) (lf 3539279) (lf 12550627475)) (node (lf 127005875314855) (lf 1810525) (lf 10939924496) (lf 127005875314855)) (node (lf 8929061900174174208146) (lf 1630361895557480490) (lf 16912769148) (lf 8929061900174174208146)))) (node (node (node (lf 11208302727) (lf 8120639513) (lf 1974447) (lf 1876150)) (node (lf 954862087250813074) (lf 14564335817) (lf 139104597410012) (lf 138554169589866)) (node (lf 10403111055) (lf 16443416787) (lf 3514795) (lf 10403111055)) (node (lf 129204361732267) (lf 193520221225040) (lf 113259898847256) (lf 129204361732267))) (node (node (lf 5033287691) (lf 846779546229620890) (lf 1666395641519816754) (lf 16241868914)) (node (lf 14429642899) (lf 1053955576194228362) (lf 3244303) (lf 14429642899)) (node (lf 10805813401) (lf 118761685926086) (lf 3441009) (lf 10805813401)) (node (lf 15906349229) (lf 1908965) (lf 113260167282716) (lf 15906349229))) (node (node (lf 1171471) (lf 499769) (lf 136905641320661) (lf 131955220676686)) (node (lf 7969822186296669536392) (lf 1504245711217672206) (lf 3522881) (lf 7969822186296669536392)) (node (lf 1417385) (lf 1117012018828214424) (lf 3187075) (lf 1417385)) (node (lf 1466419) (lf 66528037642313) (lf 1335363) (lf 1466419))) (node (node (lf 7674638247921714299016) (lf 1630279) (lf 136905641238745) (lf 131956025983066)) (node (lf 14698373275) (lf 63228026183699) (lf 3424599) (lf 14698373275)) (node (lf 8486285992611741450374) (lf 68725718605901) (lf 9664225296) (lf 8486285992611741450374)) (node (lf 12148170901) (lf 15772442795) (lf 13825851470) (lf 12148170901)))) (node (node (node (lf 13355835527) (lf 136901614297257) (lf 1892559) (lf 16241836146)) (node (lf 47830433718291) (lf 1663051) (lf 1139544861982818492) (lf 136355683172466)) (node (lf 10738647182) (lf 14564368533) (lf 3408231) (lf 10738647182)) (node (lf 129205167055019) (lf 1585317652275527712) (lf 126454038577176) (lf 129205167055019))) (node (node (lf 13624254603) (lf 102816283967642) (lf 134706483585203) (lf 14362001475)) (node (lf 14429905047) (lf 6241787981) (lf 3522845) (lf 14429905047)) (node (lf 1335331) (lf 1777753) (lf 3539313) (lf 1335331)) (node (lf 11745452199) (lf 1612345848116297798) (lf 126454307012636) (lf 11745452199))) (node (node (lf 9731956871) (lf 614467) (lf 139104933028053) (lf 119861129461846)) (node (lf 1270030489893355530) (lf 5436465169) (lf 3293509) (lf 1270030489893355530)) (node (lf 1876141) (lf 1558296054712582170) (lf 3416479) (lf 1876141)) (node (lf 133602945179827) (lf 136904835915977) (lf 14630469667) (lf 133602945179827))) (node (node (lf 5570256915) (lf 127008023060679) (lf 136905574121656) (lf 15436914790)) (node (lf 1286173) (lf 133605361377491) (lf 3359067) (lf 1286173)) (node (lf 7046766601) (lf 8389369885) (lf 126453501706256) (lf 7046766601)) (node (lf 16443187381) (lf 59930564993069) (lf 1876142) (lf 16443187381))))) (node (node (node (node (lf 1335431) (lf 101717107859607) (lf 139104127639725) (lf 16644423800)) (node (lf 12013756563) (lf 963883583378350214) (lf 1711436585663037532) (lf 128658296356966)) (node (lf 121508719763613) (lf 981902380739747986) (lf 3539291) (lf 121508719763613)) (node (lf 15637815465) (lf 139103053766813) (lf 138548129792016) (lf 15637815465))) (node (node (lf 1122313) (lf 1116994424628740248) (lf 1657386792527921232) (lf 14362820694)) (node (lf 10268893319) (lf 99740291233316286277107722) (lf 3293443) (lf 10268893319)) (node (lf 2214830097) (lf 48934106587159) (lf 3359083) (lf 2214830097)) (node (lf 1417261) (lf 133606435250403) (lf 138548666662936) (lf 1417261))) (node (node (lf 13624369291) (lf 68723570745373) (lf 133605831098546) (lf 16643981379)) (node (lf 84628054252200188107210772) (lf 15906611405) (lf 3211559) (lf 84628054252200188107210772)) (node (lf 1400995) (lf 8120901657) (lf 3539315) (lf 1400995)) (node (lf 7583703081) (lf 15638257863) (lf 138548935098396) (lf 7583703081))) (node (node (lf 13892706443) (lf 1679561) (lf 9298276040562678857908) (lf 133055269191766)) (node (lf 102814874558611) (lf 1728595) (lf 3440975) (lf 102814874558611)) (node (lf 100617059377319) (lf 120960977617050) (lf 83572547584016) (lf 100617059377319)) (node (lf 133603213598867) (lf 9150666052579048063176) (lf 16107462768) (lf 133603213598867)))) (node (node (node (lf 89070240874630) (lf 101167352037526) (lf 1974507) (lf 13825917006)) (node (lf 15944596496403) (lf 14564270279) (lf 139104664527037) (lf 138553901154406)) (node (lf 10805797015) (lf 7852433491) (lf 3440993) (lf 10805797015)) (node (lf 8560118009301034123400) (lf 995415378645057692) (lf 12215058456) (lf 8560118009301034123400))) (node (node (lf 900812294652559497) (lf 103916399648923) (lf 16175145169) (lf 15436562534)) (node (lf 118207768879239) (lf 129207314768011) (lf 3482023) (lf 118207768879239)) (node (lf 2214797329) (lf 1540278906820018198) (lf 3285391) (lf 2214797329)) (node (lf 12685025453) (lf 827491) (lf 12215091228) (lf 12685025453))) (node (node (lf 95117487743115) (lf 139100906021037) (lf 68727329415221) (lf 15369617486)) (node (lf 119309428072601) (lf 1504246261309063238) (lf 3309875) (lf 119309428072601)) (node (lf 1384611) (lf 119311441666201) (lf 3424633) (lf 1384611)) (node (lf 132503030833297) (lf 1044962122311188646) (lf 1491107) (lf 132503030833297))) (node (node (lf 7600842263877932630150) (lf 1876173) (lf 1693419988130267192) (lf 15369715802)) (node (lf 14698111123) (lf 63228026216531) (lf 3342675) (lf 14698111123)) (node (lf 100617059360903) (lf 8389369947) (lf 11678122000) (lf 100617059360903)) (node (lf 7852171315) (lf 15906726091) (lf 1491118) (lf 7852171315)))) (node (node (node (lf 13355786375) (lf 101717107974297) (lf 1925351) (lf 15436529766)) (node (lf 954862087519248530) (lf 15638143177) (lf 139104597409980) (lf 133057014022256)) (node (lf 87971266216078) (lf 14295916693) (lf 3539297) (lf 87971266216078)) (node (lf 102815948431499) (lf 193520221224992) (lf 117657945423896) (lf 102815948431499))) (node (node (lf 5033385995) (lf 103366643826858) (lf 1666395641519685682) (lf 16644522104)) (node (lf 118209782145171) (lf 1053962173398212746) (lf 3277079) (lf 118209782145171)) (node (lf 10805813393) (lf 118761685926038) (lf 3457393) (lf 10805813393)) (node (lf 15906218125) (lf 1941733) (lf 117658213859356) (lf 15906218125))) (node (node (lf 43431850270727) (lf 499761) (lf 136905641320629) (lf 133054732320846)) (node (lf 7969822190145161576584) (lf 1712209) (lf 3547567) (lf 7969822190145161576584)) (node (lf 1482921) (lf 1794139) (lf 3219847) (lf 1482921)) (node (lf 1378130076700524562) (lf 66528037642281) (lf 13825064995) (lf 1378130076700524562))) (node (node (lf 1812127763) (lf 56630151028807) (lf 136905641238713) (lf 133055537627226)) (node (lf 120409073868947) (lf 102158438020455122562727954) (lf 3473751) (lf 120409073868947)) (node (lf 8486322021408760414342) (lf 68725718605853) (lf 113259361976336) (lf 8486322021408760414342)) (node (lf 16443154611) (lf 1062978719843958954) (lf 14362722390) (lf 16443154611)))) (node (node (node (lf 11208417415) (lf 136901614297241) (lf 1892527) (lf 16644489336)) (node (lf 47830433718279) (lf 50033081294923) (lf 3162371) (lf 138554706460786)) (node (lf 10335993998) (lf 16443482325) (lf 3424615) (lf 10335993998)) (node (lf 129205167022219) (lf 1859683) (lf 128653061865496) (lf 129205167022219))) (node (node (lf 10403045515) (lf 1548349) (lf 133605898215603) (lf 14630469699)) (node (lf 118209782145159) (lf 7315529805) (lf 3178789) (lf 118209782145159)) (node (lf 319523) (lf 8120901719) (lf 3359091) (lf 319523)) (node (lf 11745452175) (lf 1612345848116297766) (lf 128653330300956) (lf 11745452175))) (node (node (lf 96216999387271) (lf 680003) (lf 139104933028021) (lf 15369683030)) (node (lf 10537361555) (lf 62127843434513) (lf 3342667) (lf 10537361555)) (node (lf 1876149) (lf 1558295504352788506) (lf 3441021) (lf 1876149)) (node (lf 133603213615283) (lf 136904835915945) (lf 14631067738) (lf 133603213615283))) (node (node (lf 12013707411) (lf 118210990497927) (lf 136905573990584) (lf 15705350250)) (node (lf 85837127663781805736280084) (lf 120410953375891) (lf 3391835) (lf 85837127663781805736280084)) (node (lf 12416524455) (lf 139103053766869) (lf 128652524994576) (lf 12416524455)) (node (lf 12685058197) (lf 68727060930637) (lf 15436464230) (lf 12685058197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3a351c1c90add 0x159428d46a585b6 0x1aa605583368d4f 0x1aae34c83470b41) (w 0x1352356c0810471 0x15442a744b18962 0x153c2a8853489ab 0x9ca358c42d0d5f)) (q (w 0x154428746b3869e 0xe6c35bc54f0d6b 0x11b235dc4710d73 0x1a9c2a546bd87a6) (w 0x137428484c28d7f 0x1482261c265029a 0x1b061e18521895e 0x16da361c17f0419))) (q (q (w 0x2a410646c5826a 0x1b262b285308d8f 0x842165c2cb04e5 0xf360f28447079a) (w 0x72417086b10d79 0x78c11b46b187a6 0x474040811a8d97 0x2be05783388d9b)) (q (w 0x1b12367c06d0be1 0xd1c32e859706e2 0x4841cd8399067e 0x5240f3800e8d8b) (w 0x132e2aa84ca8da3 0x119a369c0bd023d 0xa5419c46d583fa 0x1b2428d4295851a)))) (q (q (q (w 0xfec1e983c1084e 0x11cc35784288a37 0x7a2357c3fb07a6 0x6b424b46d783e2) (w 0x157428646d98352 0x176c00746db8ab6 0x17bc036860e8dbb 0x1b86032800e8dbf)) (q (w 0x1822371c5ef0b9e 0x144a370c5ed0dc2 0x14e427446e58a2a 0x13ae28a84ea89d3) (w 0x142c373c56509f9 0x177e2ef800e8dd3 0x3a375c6e70ab1 0x174c00745ed8bda))) (q (q (w 0xd2e1a586b28ba7 0x13c2359c55109e9 0x173c00744f18aca 0x1bb635984e68b9f) (w 0x9ca377c1710421 0xcfc30f46f18706 0x13c428546f38c22 0x156e2ae855a8deb)) (q (w 0x58237bc21f0419 0x125a2edc65f0bb6 0x131232fc3b70772 0x46a255c14d0956) (w 0x28c08c44c580ca 0x114c23f46f981da 0x1bf61dc84428df7 0x47a37fc0410479))))) (q (q (q (q (w 0x1942fa470181ea 0x524108470380ce 0x3b42ef4705828a 0x47a383c0f501e2) (w 0x1c2e078870980ca 0x1c3607880ed0b9d 0x110a387c06d023d 0x1594271471188a6)) (q (w 0xb4c38ac50b0e27 0x13fe2ae84fe8e2f 0x1c6e1ad871989e6 0x25a38ec45308f5) (w 0x4260ff83210212 0xd920ffc55109cd 0xbbc3384321855a 0x90c304471f8d16))) (q (q (w 0xf4c1e047218b5a 0x172e2e5800e8e47 0x3a382c705001d 0x7d404b45d98bb2) (w 0xecc1dc84408e4b 0x5d60a281748e4f 0x1ca61da83b908f9 0x294395c1e10419)) (q (w 0x12be25785368e5b 0x14de2fb833f0c0d 0x89a293c5650a4d 0x150a113c22902ae) (w 0x159429f42298aa2 0x2ac09a81188a7f 0xdac16182b48a87 0x37c08c456586ce)))) (q (q (q (w 0x1cc62a584728e5f 0x153c24584ad0abd 0x7c40fc8238895b 0x15362ad854c8a9f) (w 0x152a24fc555093d 0x157428e45558a7e 0x150621c83c30a82 0xd9a299c55b0a65)) (q (w 0x112c245473381ea 0x1cde04d811e8e6b 0xeae0a583b30755 0x11ca39cc06b0239) (w 0x1cc21cec39d0d6e 0x1b24271473b87a6 0x1b26170842c89c7 0xdfc378473d87a6))) (q (q (w 0x1cfe1b1823a8de3 0x14a23a0c5390a55 0xc5418445298aba 0x464031813a8abb) (w 0x1d1618f849a8e87 0xe7617083d30739 0x172a3a3c44908e1 0x174a3a4c06b00da)) (q (w 0x1a8c301474b81de 0x1d3e1fd848c8e9b 0x2340fd831d0131 0x2661478288811b) (w 0xdaa0fdc33b066e 0xfec215475185fa 0x15462a8851e8ea7 0xcea361c6c302e9)))))) (q (q (q (q (q (w 0xce23aac01f0046 0xb0c1b347578046 0x1d6e141833a8eb3 0x8aa2aac55508e1) (w 0x105c1d5475d82aa 0xd14238475f87ee 0x7c411147618896 0x11fc0c583e88ec7)) (q (w 0x5fc0ba476588f6 0x1da636182108ecf 0x12322c5c58b001d 0x1362259c4b30ab2) (w 0x127e1328001093e 0x136620f841b0751 0x1dae248820108cd 0x46a0a7c14f001d))) (q (q (w 0x78c108476d80b6 0x1dc60f1823c8edf 0x1dce248820104a5 0xa1a1d4c3b30751) (w 0x9b41c94287851e 0xb841cd43918722 0x1dd628a853a8727 0x1102057c34b015d)) (q (w 0xd3423d4777863e 0x62c23f477987ca 0x1d641b5477b88f6 0x1df60f184468eb3) (w 0x127a3bfc1db0419 0xad23c0c29f0546 0x11e1b38365008e 0x13f23c1c0f50471)))) (q (q (q (w 0xfaa259c3590966 0xa4c01644fd87f6 0xe6a00bc189002e 0x127a3c2c32d0dea) (w 0x140a174c2f105d2 0xfb41ac852b0a72 0x7dc100823685e3 0xd1c35c8472893f)) (q (w 0x4dc366452b87a6 0x1ae6140833a8a73 0x1b361ad86e9072d 0x144a3c3c1390239) (w 0x71c21447758eea 0x1e260f18442838f 0x45a0e3c3d7038d 0xb3a3c5c05b0272))) (q (q (w 0x8ea3c6c39b0e2a 0x1ad41cb478f847e 0x67c3b844f589ea 0x1e461a383968d6b) (w 0x13223c9c2dd0add 0x5e40b284a70a12 0x13261e183bd0002 0xdc430482510b59)) (q (w 0x19c08f479586de 0x13e628a84f88f2f 0xcda3ccc19f0da1 0x12323cdc3350042) (w 0xe5c28985150ac2 0x109c3ba83948a27 0x1e6c14483348f3b 0x1e8600f81748f3f))))) (q (q (q (q (w 0x1e823d1c20b041a 0x1e86105820d02ae 0x17c23d2c6e90731 0xf4c1de47a783c6) (w 0x143c359832a8f53 0x1eb6042820c8f57 0x1ebe2138533090d 0x12523d8c2010471)) (q (w 0x11e410647b388a6 0x1ede0c183e88f6b 0xd523dcc0f50be1 0x1eee19a833b0162) (w 0x119a26ec4dd04c9 0x1ef6220844703ee 0xf623dfc6b708d9 0x5e61de83c302f2))) (q (q (w 0xb441ecc7150731 0x1c5e38b839a8f83 0x17ba282c5150a09 0x3e41b545158f4e) (w 0x1f0e20786028f4f 0x147a3e2c0bd0bdd 0x147e35281ff83fe 0x4623e3c279059d)) (q (w 0xfc08e47c981b2 0x1fc39247cb8232 0xea60a583a88e4b 0x118a0f6c14903d9) (w 0xee423244638772 0xeb60a583ac88cb 0x6820f5c14903d5 0x51c0d241a1828e)))) (q (q (q (w 0x68e0a381a2834b 0x11820bbc14502ed 0x5240f444618772 0x1b561dc86d483d3) (w 0x102a233c3b908cd 0xed41f3440b876e 0xfa61da83e887cf 0x1022206c3b70819)) (q (w 0x52436b4409876e 0x1d2603387488daf 0x1daa26cc14b09b1 0x974153476b863e) (w 0x5060a081d6854f 0xbda0b2c13f02c9 0x50c1d241d784be 0xe8e0a183a285ef))) (q (q (w 0xba21d2c25d0f01 0x129c00042e984be 0x12a62548000894f 0x2250c4a10001) (w 0x129400044a38946 0x129625f814c8003 0x9920a6c4c10299 0x1384160426589b6)) (q (w 0x12e626b84b88583 0x128225ec4d70979 0x155c0a644a18aae 0x9962ab8264829b) (w 0x2251c5490945 0x142425340018a5e 0x12fe28484dc894f 0x3a254c4d10951))))))) (q (q (q (q (q (q (w 0x54c0074145828a 0x52e0a5800e82a7 0x3a09ec13d001d 0x5240074147828e) (w 0x5460a8800e8293 0x3a260c5d5001d 0x17a400744d18bc6 0x136e2f3800e89af)) (q (w 0x3a26ec5ab001d 0x179400744e18bd6 0x3e2b6800e8a13 0x582003c00702c1) (w 0x340b0400b8016 0x58613082f6801b 0x58217bc2610745 0xebc17b4161875e))) (q (q (w 0xe8e1d983ac85ef 0x1daa1d6c3b309b1 0xa843e343af8772 0x14be27f84e489b3) (w 0x84200ac01502e9 0x1c0a445498036 0x22c22145578016 0x1140d1456d860e)) (q (w 0x17560d482528b57 0x8f411c81a90345 0x179600480890bc7 0xb52253c4a7099d) (w 0xc4c3bb44cf8dda 0x110c18a84468bcf 0x17ae38c835e8bd3 0x8e23b5c1c90855)))) (q (q (q (w 0x1bac1ae477781c6 0x2e4059814a8dd7 0x1f1e04283068f03 0x172a3e6c0410345) (w 0x1f3e005800d000e 0x4723e8c2e70889 0x2cc10647d380aa 0xb9c1b347d583ca)) (q (w 0x1f66180833a8faf 0x2ec3edc2850675 0x10cc11484e68fbb 0x15c13d82d28fbf) (w 0x1f8e17a83a48fc3 0x12ca297c52f06b1 0x962259c3fb0542 0x1f9e2b187e58962))) (q (q (w 0x1fa605c80b30b95 0x11c23f5c3150931 0x17408e44ad895a 0x1fbe07a83688fdb) (w 0x130a3f8c0b90239 0x109a1ffc40107fe 0x8a4280440187f6 0x1fce00e833a8987)) (q (w 0xcd23fac4170c01 0x1fde1ac827505ce 0xea23e7c5fd0f9d 0xe2c13947f98822) (w 0xfec24347fb8712 0x1fde3fb86a48ffb 0xce419a80850615 0x1f0e3e186008fff))))) (q (q (q (q (w 0xce2400c0ab0671 0x116c22148038162 0xaf415d82ce88b7 0xd400984a88577) (w 0x75c27782d3059e 0x75e194832d00f6 0xe5a15ec0bf0fb5 0x1ff2277c48b0db6)) (q (w 0x1c9406a46db8896 0x8f412781a28e4b 0x1eae3d583968fb7 0x1e8623386d50f41) (w 0x7aa402c2850671 0x8f411d880783e6 0x202e074823a9013 0x21c106480d833e))) (q (q (w 0x204613c8328901f 0xda22f2c08b0bc9 0x78c10542b5856a 0x205612787ce9027) (w 0xe061c2838104e5 0x16321c2c27f0671 0x7b240bc5f70682 0x2066108820f03e2)) (q (w 0x206e1a6834904e5 0x84240ec0bf1009 0x804232481f83c2 0x208e10e84829043) (w 0xbac3f1482587be 0xe5c374835c85d7 0x209e17788108fc7 0x8da3dac7b50885)))) (q (q (q (w 0x1e72414c1e30332 0xe623cec2db07f6 0x1b9c3fb482b8eea 0xb141b247f78e26) (w 0xe0c3d942c5858e 0x20be372852c905b 0xb1617e82c51035 0x1002418c1e30471)) (q (w 0xb14416440185b6 0x9441c742c59036 0x20b622987b3092e 0x110240ac1f91029) (w 0x78c3d1456d8ada 0x9a422e87648f47 0xb8409483989067 0x20de2788328906b))) (q (q (w 0xcea35bc6b7072d 0x9a41c7483985ce 0x20f63a4811e9077 0x20fe18080b7066d) (w 0x115617d84550881 0x502420c301066d 0x1dd41cd44cd899a 0xc441854427884e)) (q (w 0x1efe3df839a9087 0x102a422c4f90a89 0x1dd4216484784da 0x212e17083931093) (w 0xcaa426c56f0d46 0xd2c400484f85de 0x200617783288697 0x462428c6d10471)))))) (q (q (q (q (q (w 0x1c6419748538166 0x117c23f485586b2 0x13ae275852c90af 0x144a42cc08b0611) (w 0xc6c232451386fa 0x13ba42ec47d10b7 0x2a408e485f86fa 0x10d4176814090c3)) (q (w 0x146426582f70866 0xbb61ff84ab094a 0xbb217bc44b0959 0x91c12283d707aa) (w 0x1b6c243846d0d7a 0x142c29f844b0916 0x143c26a850d0ab6 0x7c0428144848b))) (q (q (w 0xbb605d811e848f 0x173a1eac2830671 0xf5e29c811b01c2 0xf5c051805b0b9d) (w 0x4c42b885af0b1e 0xffe09081330256 0xf5a21ac19b0475 0x1cba1ebc11d014e)) (q (w 0x16c02e85cf07fe 0x15c42d7858f07ae 0x484099812b0262 0xffe10a861e87af) (w 0xdaa236c19f0479 0x7cc11e44ad81ea 0x2c2e745398476 0x15c235ec615001a)))) (q (q (q (w 0xdc436646db85ba 0x1af600386bc8e5f 0x218e18d83110881 0x1c6a432c2510475) (w 0x1f1a38dc80105de 0x13c439847c78622 0x219e16e878c8e63 0xe5c374c6e906b1)) (q (w 0x9e4267882690d3 0xbbc2f58826899f 0xd7c38c83288bd7 0x1c4c26c81d690d7) (w 0x185435e486d89e2 0x11cc35f83c08c2b 0x110a1e0c21507a6 0x121a22bc1df08ae))) (q (q (w 0x7419c446b88d6 0x18436d46bd823a 0xba35fc5ef0dbe 0xd9a017c0d10312) (w 0xc641b340d18de2 0x91c19c418984e6 0x7cc1294247866a 0x8f2437c1af0db7)) (q (w 0x210c19c48718412 0x21d6041814890e7 0x202243bc21f0275 0xa3c0c448798336) (w 0x62619d83370eb2 0xa0c3ad83110671 0x1d6605a81188507 0x126424b82c7071d))))) (q (q (q (q (w 0x21ee221822f071f 0x1aba43ec3f907ed 0xce2357c347042a 0x2082148c2970522) (w 0x7404c48218922 0xfda04cc33b066e 0xaa61548369058e 0xf9a206c1b50819)) (q (w 0x2cc36e43e78522 0x1f6c11c487f8172 0xc2418983688fb7 0x2406048818f4e) (w 0x2e443a40c18006 0x1222441c20f0416 0x1fac068454d8a9a 0x1222068c26906fe))) (q (q (w 0x23c07f437f87f6 0x114c3c4448981b6 0xfdc11681e88fd7 0x125424b82c303e6) (w 0x8b41fb4405880a 0xd8624a849706c2 0xda2249c4930e7d 0xfc42498499045e)) (q (w 0x11f436b836107de 0x9cc40d82970ada 0x110c220808b080a 0x20b2139c86308a6) (w 0x57c1db81e906c2 0x22c202886304e6 0x7a622984430882 0x155c203824f092d)))) (q (q (q (w 0x11ec36b81f1076a 0x22c0f4847f0ef6 0x7a622984430882 0x15da139c27905a5) (w 0xb7c216436185b6 0xfc616d842687df 0x8ea202c0ab0445 0x1e941ae442781ea)) (q (w 0x1c26b449386e2 0x174a39fc6830016 0x1e96316800b000e 0x472442c0f50479) (w 0x5da443c0a700d2 0x15120bbc1c3083e 0xcfc36648898dca 0x223617786cc9117))) (q (q (w 0x124a447c00d0f49 0x126c31048918542 0x8ea449c36d06ee 0x1f9c3a7489581e2) (w 0x1f9e121812706ee 0x126c24b831f08c5 0xa84375874e912f 0x15362a6846e8dd7)) (q (w 0x22660b780ad0421 0x15361fd83d30a99 0x1b5622185e90da9 0x226e05180ed023d) (w 0x227615082dd0925 0x227e032806902a5 0x472450c0870421 0x229635488a3819e)))))))) (q (q (q (q (q (q (q (w 0x5d235bc6b708e1 0x2272453c01b00da 0x6a411c41298252 0xa843e048a9847a) (w 0x114c0f548ab85ba 0x8da0f5c237092e 0x4e43f648ad83f2 0x22c61b8882a915f)) (q (w 0x222a3a3c4d50e8d 0x1b04281488b85de 0x15445586de8d83 0x1d163a284629167) (w 0x68c16384150815 0x22d636c8499092e 0x6b420584150345 0x22d4136831f0936))) (q (q (w 0x9e420f862e916f 0xe6c285871305a6 0x189416e8627067e 0x15403685730d52) (w 0x47c0908139019e 0x17c410f86370232 0x8440f0808b1173 0x8f40cc85e49177)) (q (w 0x17c445487ce917b 0x22ec101821b042e 0x8f40dd889a9153 0x72416e8654917f) (w 0x12c437282590732 0x158e24585630ac2 0x15f42bf844b0a99 0x161c2c185850b02)))) (q (q (q (w 0xcfc13c88368a9b 0xc0436286270a16 0x18c22bec2e70606 0xefc1d088378836) (w 0x72421685310d4e 0x18d420a863307a6 0x18bc31b82dd0afa 0x1b3e367811e8afb)) (q (w 0x15cc08c857d1171 0x1b3c312811f00c2 0x80c4548171117e 0x15f610f88bb02c6) (w 0x1c12367c069023d 0x15f408f806900ca 0xf3c20b83a29153 0x135423983d11173))) (q (q (w 0x201429b839b0a1e 0x9e438b48058c0e 0x17fc19c85f70a6e 0x6c00e876f100a) (w 0xda42fc480580aa 0x1b8245dc36d06e2 0x8fc40a86050e6a 0x181c11e823b03c6)) (q (w 0x17c42e58197043e 0x156c10d82170f9e 0x10c45d83990a1a 0x15bc16e88050b96) (w 0x4d409c80cf0b5a 0x17c410981190242 0x15f43a485f5043e 0x18622bec11f1152))))) (q (q (q (q (w 0x17bc1b888b30836 0x22a60df823c8dc3 0xb4414e836b0116 0x88430a48b380aa) (w 0xbfc11e86f30326 0xe6c1b683670116 0x22cc389850b0732 0x1b8c37086130a9e)) (q (w 0x1b7c35f85af0ae2 0x48409a813900d2 0x182c2f78119023e 0x1b8c08d42218afa) (w 0x2a405380a3019a 0x7c445640a38442 0x15f617386cc8443 0x227435fc4210c1d))) (q (q (w 0x48406c819d0c32 0x221c05388af0ae2 0x38c2d7870d0bde 0x28c30580f50c26) (w 0x1b84110860a8dc3 0x6140bf81c2915b 0xfe40f586209167 0x964215823f0486)) (q (w 0x145c28884b1095e 0x186c0e482e10732 0x22b44598225082a 0x4842b883710dc2) (w 0x184c2d78887115e 0x3b407180a700d2 0x17bc305870d01ea 0x11820f5c0a30426)))) (q (q (q (w 0xb7432d42258e8a 0x142c12c83990486 0x10ae28386e70962 0x118616e82e10ca9) (w 0x1a8434f888b0cd5 0x145c25882590486 0xb9c35484610732 0x1532215c42b06b6)) (q (w 0x10ae21585870486 0xfec1e982e10f5d 0x17042df85690896 0x171c2e185c50b7a) (w 0xdc42e3442b8856 0x10ae215851786de 0x90c1be844b0ac5 0x19e42dc857b0cee))) (q (q (w 0x89424b842b0cf6 0x2a406c80f50ede 0x112424e8638844b 0xe64237824306da) (w 0x12c437284d504b2 0x10b429e853b0a6a 0x15cc2d883d305c2 0x89431b86330c5e)) (q (w 0x221c0908135019e 0x7140d781b10396 0x70c20d841f0842 0x28c109816f082a) (w 0x33e0f5821f042e 0x15cc2d8889d0c51 0x3cc112c6310c4a 0x892215c0d901e2)))))) (q (q (q (q (q (w 0x89606c80ed01de 0x13742e9889d0e0d 0x89400785090bb2 0x4d409c80d90856) (w 0x106c210811d0242 0xdc4415842c844b 0x18a41e982e10266 0x18cc31785730b62)) (q (w 0x3b406f80ef0c6e 0x16c445886288857 0x4cc07080f3085a 0x15cc2e983d305c2) (w 0x10ac31b86330c5e 0x28c06782248857 0x189a067c1eb0152 0x26413d827705d2))) (q (q (w 0x5c4169835b0c5e 0x142c10887130dce 0x124c1cc829f0546 0x18a409982dd06e2) (w 0x17442b986250b62 0x21c07780890c56 0x3640a880ed01be 0x184032806900aa)) (q (w 0x33c0f580a900da 0xaf404c40cf8146 0x20142fb833d0afa 0x18141b882dd1116) (w 0x17d42b7876f024e 0x84c035805d0036 0x87c30380a901b2 0x172c3dc85f903d6)))) (q (q (q (w 0x38c2d680ed01e2 0x49e06780a30be2 0x142c45787930731 0x229213dc35b0dce) (w 0x1d1c222429f8152 0xe5c302850f03c6 0xa7c2fb853705de 0x87c303821305ce)) (q (w 0x4ac3dc85f906e2 0x17c407185ad03d6 0xf542fa42e98146 0x1b3413d833d0a6e) (w 0x49c1b8812b05d2 0x3b407185cb0b5a 0x1ee42f885f901e2 0x87c05180d9019e))) (q (q (w 0x74a067c1eb0152 0x1c140b781c3082a 0x22409c87a501e2 0x86c10b829f023a) (w 0x18b400641278152 0x1a4382427b81da 0x3c4054812707ab 0x85c10d827b0f4a)) (q (w 0xdc4095888a824f 0x1a142dd866f0d06 0x2a40b780070ede 0x176c382842d8f9e) (w 0x3c407a80e3024e 0x33c3e7827b0f4a 0x87c10b80a301b2 0x33e0f580a90436))))) (q (q (q (q (w 0x1e9407a80e30859 0x36413d85db028e 0x14dc3664127808a 0x36417483710256) (w 0x38c2d680f50bf2 0x86c06781270326 0x28c0f58217043e 0x17d4094856e84f7)) (q (w 0x180413d806b00ba 0x6640c985f90b5a 0x49c06c80f501c6 0x85c10f821b019e) (w 0x142a13dc0a303d6 0xe6c2d8837b10da 0x15cc13c839d05be 0x189419f8121026a))) (q (q (w 0x10c444388af0c5e 0x2064319841f0842 0x6540b78631082a 0x174431b85f10c4e) (w 0x84c002827b0c46 0x87c10d81270152 0x33c05181eb042e 0x17c40548224832b)) (q (w 0x896051819503d6 0x21c11281bb0421 0x11405485f10ba6 0x65406780a303d6) (w 0x3b40c985ca844b 0x85c0938195044a 0x1140f5821b043e 0x91a093c0a3019e)))) (q (q (q (w 0x844011801b1146 0x1140768233028e 0xbf407d41958152 0x1a40f68135053e) (w 0x85c0028899110e 0x8440dd829e842f 0x85c38280870112 0x11409381950be2)) (q (w 0x28c0f580a9019e 0x33e0e5813a8147 0x8440b884210511 0xcec19b828f010e) (w 0x49e05e87050112 0x7ae1c983610735 0x1ba093c1270be1 0x229a037c09902e2))) (q (q (w 0xeb422142178d72 0x72c10c87a4844b 0x4ec1a380750c6e 0x28c2c881210e5e) (w 0x5c144828d0b62 0x2406c80a30672 0xfc08e803b01c2 0x5c40fd82e702fe)) (q (w 0x3cc31480bd0be2 0xcf43974017824e 0xb9c2d88629002e 0x3cc07080d903f6) (w 0x49c01f811d0242 0x10842f88171017a 0xd1c39740178be2 0x19e41a385988077))))))) (q (q (q (q (q (q (w 0x16b401d858c84f7 0x18e201dc6070bf2 0x6c42b984970fce 0x18c431981cb035e) (w 0x10f42d886290f4a 0x105421081c503f6 0x22cc20d81c3083e 0x84440c81f10be2)) (q (w 0x11407080f3002e 0x84c0938009007e 0x28c09d4017817a 0xa3616e8716824f) (w 0xcdc19d833d04ea 0x5c4108808b053f 0x2f408c812100aa 0x1842b9806d0c4a))) (q (q (w 0x70410842e98da6 0x1b417480990116 0x5c36980650e0a 0xb842954017817a) (w 0x5e00b85f085d3 0x8ac0b781f10421 0x6921b0c0a30be2 0x17c403481c30836)) (q (w 0xc0aa818502fe 0x180c09782e8830b 0x181c2c6856f0bfe 0x61405e836085d3) (w 0xd340174361802e 0xb2a012c339004a 0xadc0ae81ad05ca 0xeb42108455034a)))) (q (q (q (w 0xbe0e184150836 0xeb422a82b70595 0xb940ae81b10836 0x40413f802f03a6) (w 0x4ec012810301ca 0x1a408e811f0006 0xcdc23c8440804b 0x3ec09b8024805f)) (q (w 0x10841d6802f05fa 0x206408f811d082a 0xd842f8816f00d2 0x5c0018005030a) (w 0x16c200bc0a3017a 0x107c0fd402586e2 0x12ac28c8160805f 0x58615082ce8203))) (q (q (w 0x1c3200bc0170c15 0x61608e811b0176 0x3b43ac41a5802e 0x184032800e835b) (w 0x2f40d241d380d2 0x5c0d681d3023a 0x7c40fc8234834b 0x66c11ac8b30446)) (q (w 0x2ec05e810f0b9e 0x74c0d280170146 0x1d540118872821f 0xb2e16d8890856f) (w 0x186430d82430dd5 0x16bc30988930c42 0x105445a84090c1e 0x7e42108221033a))))) (q (q (q (q (w 0x3d406c815b03fa 0x43c08f80f101c6 0x186a172c01703a6 0x16bc30986190596) (w 0x10840ce84150c1e 0x28c17282231166 0x38c07a80d90242 0x5c0e9810f023e)) (q (w 0x72c2ab419d834a 0x1a02172c67f0afe 0x193c33785bb0596 0x4ec09081cb0aae) (w 0x105420d842105ca 0x7c411988b30386 0x674382816f0422 0x36407880f501c6))) (q (q (w 0x28c0e9810f023e 0x8f2087c1a5002e 0x6760f082110376 0xfb2046c08d066d) (w 0xdc41508397105e 0x1840ce8570834b 0x43c07680b5023e 0x2ec367410f802e)) (q (w 0x43c0388126833b 0xb2e05e8704824f 0x173a172c16f0421 0x6fc369811f016a) (w 0x66c09380e3033a 0x1a43714127802e 0x6160d6818506c3 0xdee05e83d50239)))) (q (q (q (w 0x66c09381ad030a 0x3c408c4127802e 0x6b40c280bd06f6 0x1b4c11a437b802e) (w 0x88a11ac0f100ca 0x49c1b088b30442 0x4ea1eac0a3002e 0x2f4382819d01c6)) (q (w 0x8d4087807107aa 0x28c00b812706f6 0x15414f86de87ab 0x14037881e853f) (w 0x4840878071053e 0x1b4093837b046a 0x2d400b80ed023e 0x8f2087c0a307aa))) (q (q (w 0x3b408782358116 0x43e00b812707aa 0xcf42fc87950d99 0x47417383390242) (w 0x1c1400d87550046 0x36407880f501da 0x5c101823d046e 0x49e08785ef017a)) (q (w 0x8743e7824d0275 0xbda14fc5ef0146 0x17e430283470f2a 0x84c303858d0c12) (w 0x4ec128823f0146 0x16c14fc29f0146 0xc4419c801d0e0a 0x7c440f876f0616)))))) (q (q (q (q (q (w 0x5c117811f0232 0x43c2f780bd0422 0x16c02e870485ef 0x222421b437b817a) (w 0x112c16e839b07ab 0x15bc30486050bea 0x7419c833d0c0e 0x10c10e870500d6)) (q (w 0x93412883690f9e 0xb9c17b813b020e 0x4840f881d50ede 0x8bc08f837b0232) (w 0x28c05e881f0422 0xbde08785ef002e 0x1c1402187a7053d 0xdec17b833b003a))) (q (q (w 0x1dbc1178119023e 0x8440f88017103e 0xa7e08785ef017a 0xb6425a805905a5) (w 0xd7415182eb0946 0xe5c28587130dce 0x16b4397837105ea 0x17242fc86050bea)) (q (w 0xcf413a85fb0be6 0x4419b833b0eb6 0xe8416d87c285b3 0x8a428584390732) (w 0xdc41ad85010dce 0x17e430285f50b5a 0xc44141881d0bfe 0x1c416c82e70616)))) (q (q (q (w 0x3d407187050276 0x1b4c09080d901e2 0x5c40f876f023a 0x28c093821103aa) (w 0xb6608785ef017a 0xe408c810d0275 0xce400e870501e2 0x2f418883170626)) (q (w 0x1c12175c30b06f6 0xbac19d801d112a 0x207c14f82d9084e 0x28c00b81270ede) (w 0x49e08785ef017a 0xb66020801d0e09 0x8cc38287550421 0xcec16c86d301e2))) (q (q (w 0x4dc03742eb817a 0x23408f817f042e 0x3b40d681e1103e 0x2f417580050012) (w 0x22f42a787ce80df 0x207c0bf85ef03c2 0x49c03780bd01da 0x28c00b810f0bde)) (q (w 0x6ac1c0810c811b 0x1f3c09d834d02ba 0xf520d5c0a30456 0x182430383970896) (w 0x4341b683870c0a 0x4841aa826700a6 0x55410e813b067a 0x7540f880950356))))) (q (q (q (q (w 0x1dbc108829f0616 0x1c1419c801b0622 0x47c020837b05b2 0x1bc17380bd0232) (w 0x5c08785ef024e 0xea029c08d0146 0xea201dc1210146 0x8643da87cf0332)) (q (w 0x474188830b0076 0x5fc011801b0672 0x8cc382821102e6 0x36407880f501c6) (w 0x1bc173808d00a6 0x28c2f780bd024e 0xb5200bc10f002e 0xdf433d403b8a5e))) (q (q (w 0x160a029c5170b72 0x1fe2037c5870896 0x114c24b408d881e 0x43e27a884e812b) (w 0x102a093c1b90441 0xd842f741ab858e 0xa7e13c828c842f 0xb662f783610235)) (q (w 0x13a435242eb81c6 0x9e4150835d0a06 0x108430d86170c1e 0x106c30c8415083e) (w 0x61430880f50c26 0x184c1b885ef01b2 0xb6417585af01ea 0xb6622487d0830b)))) (q (q (q (w 0xbae0c280ed0235 0xbac0c280ed1151 0x20c08c42eb8bde 0x6160c280ed05d6) (w 0x6ae24b81ab0931 0x7340b4805f0385 0x11fc14b87b680bf 0xb6c1cc42eb88fa)) (q (w 0xbde1e9842885eb 0xca619486ed059d 0xd9a1a6c2a106b9 0x14144435d81d6) (w 0x12921b0c30b0ffe 0xdb424d43818996 0x1026177885487ab 0x1642205c0a301a5))) (q (q (w 0x1692214c637068a 0x165a216c33f0682 0x22844294437868e 0x22c0f644558166) (w 0xbbc3ef84d888df 0x10dc33444938742 0xd042cf442d885a 0x1940458704886f)) (q (w 0x1b4c0ce8337041a 0xea4223449d817a 0x82c04181ec894b 0x1540e144ab841e) (w 0x213c42284388997 0x3b438244d985de 0x13d605e86d301e2 0x1e1228bc0b30e55))))))))) (q (q (q (q (q (q (q (q (w 0x3b40a2451984f2 0x1b041af452f81e2 0x11ea29ac2a10742 0xee413883b506a6) (w 0x14bc08f453b84d6 0x8ec0cd88748a7b 0xcc43e3454d8472 0x158e18f88208663)) (q (w 0x155a2bec0bd10fd 0x29c4574557801a 0xb9605f82e4814f 0x20ca2cbc7270f79) (w 0x9c406845a584e2 0xbae39482ea81a3 0x21e2017c421005d 0xdc25345bb8012))) (q (q (w 0x1dc04f81ef0282 0x10e4219835b06b2 0xde1d082ef109e 0x110a03bc62d111d) (w 0x1fca233c5e908ce 0x5bc40c44a78032 0x183e177872e8b8f 0x17d233fc0550e6d)) (q (w 0x1054209856f05ba 0x1b06059877e8d73 0x83236fc2a1099d 0x22c0fd46e183e6) (w 0x1b8e00b820d0e0a 0x214a376c2890671 0xa7c2c2472b81be 0x1cbe03484da853f)))) (q (q (q (w 0x9e41e987310659 0x1cde16d85188e63 0x1a82360c6c10019 0x214a3a2c68f07a6) (w 0x4623a3c0b3101e 0xf2c22147598152 0x1e4e0a288828eff 0x1e96441816f0289)) (q (w 0x11f23d3c3710fc5 0xbbc43547af8402 0x1a2c1e9869c8f6f 0x1f0e059811e8f7b) (w 0x1f1e333844b0cd5 0x8323e8c2a107d9 0xa6401647df802e 0x1f8e058820c805b))) (q (q (w 0x8da36ac1e30da9 0x52a3f3c1c30406 0xecc003800b001a 0x1fe60ec85568fe7) (w 0x11923ffc00d0289 0xb7c32b4805862a 0x112c34b480f8b06 0xbf4220481d8d36)) (q (w 0x20ae17e879a9043 0x20be3fc824d0475 0x14ce3a785330ea5 0xe5a3a9c82f0479) (w 0x7c106482f848a 0x832419c1e31026 0x7e00f816b0ff2 0x213a422c0c30455))))) (q (q (q (q (w 0x211c231486b868a 0x11fa231c1ab112e 0x83a423c45d0632 0x1192436c01b0032) (w 0x225a232c1e303b2 0x83243ac4630362 0x5c41054879816e 0x83c0b687f890ff)) (q (w 0xb642454887841a 0x9e40eb42d986b6 0x86410e87f283af 0x222e12582389113) (w 0x1d423d8c7b10f11 0x1642447c0450092 0x2e42c54891830a 0x1c0a348938166))) (q (q (w 0x7e40bf8897801a 0x176244cc211041a 0x193c006800b000e 0x2276229847c8c9f) (w 0x18bc31486df0c4d 0x177a36fc6310c6a 0x13422efc4dd06e2 0x19f4005800d000e)) (q (w 0x1cfe006873e8cfb 0x116a0c4c2fd0311 0x2cc3d241df83be 0xee41da847a9143) (w 0x9e41508686914b 0x1112453c2d305a2 0x145c3d248a983c6 0x1d760ad875c915b)))) (q (q (q (w 0x176a457c0430e09 0x83a458c1cb039a 0x10c425540ad815a 0x112c2288100916b) (w 0xe5623583948203 0x502228c0e30475 0x3843b641418702 0x11ae40f86dc8703)) (q (w 0x28c36348bd8afa 0x496092885e8d8f 0x1d7245fc1bb0a79 0xf6c23e48c18146) (w 0x231606c811e9187 0x231e22385e9060d 0xb662ad84ff05b1 0x19922bcc73d0af1))) (q (q (w 0x114c24c473d882a 0x7f40fc84968933 0x125e1d0843883fb 0x227424c82970ff5) (w 0x77422d48c98df6 0x117e22f81aa88b7 0x232e0f981f90415 0x8ea255c1670955)) (q (w 0x66c40548cd90de 0x233e07487529017 0x175611c85d50479 0xcba468c2e71151) (w 0x16d2469c25b04be 0xb6c2c045b58486 0x20d2230c4610aee 0x120a2bbc37d048a)))))) (q (q (q (q (q (w 0xc7c232485d90ba 0xc6414b835291ab 0x43a14bc47f08fa 0xffc2c748d786de) (w 0x225e005889687ff 0x1bda2b6c4530ad9 0x7442ab46f78136 0x1a0c39f41cf839e)) (q (w 0x181441385fe8e7f 0xbd246cc5f90bea 0x19d2424c2db1092 0x15ea46dc69b06de) (w 0x120a2bdc58706de 0x1fe444543db87b6 0x7dc2ab48dd8016 0x237e0c0820e83ef))) (q (q (w 0x372470c0030511 0x1f406ec4a30976 0x4ac099856880fb 0xea40b9814a8977) (w 0x1c4c27881d691c7 0x239613c83c283af 0x136a473c0e10f15 0x23a60058007001a)) (q (w 0x19ca00ac1810029 0x126a475c69506de 0xe842a0449b8586 0x237c06b454184f2) (w 0x237e054820e81af 0x1c9605887250fc5 0x1962474c68111d1 0x18da476c595068e)))) (q (q (q (w 0x86442b48ef868e 0x4be097856890af 0x15a62d383470d41 0x1aaa350c8ef0b21) (w 0xe5c1cc88ed05b6 0x23b61a0859c8d57 0x177433a82450ced 0x18fc33c85b90cf6)) (q (w 0x19a43e3848a848b 0x155c38848ef8cd6 0x218c1f2835291e3 0x1a5a1f2c89d0df6) (w 0x218e34d867511ae 0xd7411c80d110b1 0x7ea068c0eb070e 0x2166107833b0046))) (q (q (w 0x23ce05b80bf0295 0x1ffa41cc2751071 0x11023ffc00b000e 0x23d622986fb0662) (w 0xcdc19d828f06a9 0xbae22982ea91ef 0xa1a012c0250c51 0xbda010c0210666)) (q (w 0x161c2bf858107f6 0x1a1c225837e8667 0xdfe344868f0d16 0x198a2bfc74f0ce9) (w 0xd043134437886e 0x5cc44145818b22 0x2e43f648838f26 0x3cc39381888fdb))))) (q (q (q (q (w 0xdc326418985fa 0x194c32b85950bae 0xcb4469871f04f2 0x63401640378f56) (w 0x63605e87de805b 0x224a2cac6bf0bdd 0x4dc1c045d78152 0x1ab604186ac8703)) (q (w 0x1b8a35fc1d90f61 0x7e437046e3817a 0x4060a181008dc3 0x3420a1c1a91131) (w 0x19b412240d184a2 0x4061d88100848b 0x22021d8c2dd05a1 0x218c332471f8086))) (q (q (w 0x2e405981468e4f 0xc4c13682b48f63 0x8f215ac5650612 0x6438f87b10292) (w 0x3d408d811910a6 0x3d415b84f48fbf 0x21ca088c0bd0222 0x135a15bc4a7003a)) (q (w 0x1c1c2ef86dd111a 0x212a253c0f101b2 0x11bc42c45df87a6 0x21b4382446f841a) (w 0x46408e803f0e8e 0x2438f4863817a 0x22361d084d890e7 0xace3af84190565)))) (q (q (q (w 0x16c2214c4290c4d 0x19c2449c62906ee 0xcb4427889984f2 0x234e469863c91f3) (w 0x14fc2ad803711dd 0x142c28684f10dce 0x7840a440378d56 0x1a3c225868a8a7f)) (q (w 0x1adc037881d073a 0x1d1422587bc873b 0x143c35d84d508e6 0x236c1c9c39305c2) (w 0x15ca1cec39d0af6 0x15ee319862f0bbe 0x15ec2efc33f0c4d 0x133600084cc8d1f))) (q (q (w 0x16342d6844b0249 0x13d2092c6050c12 0x83c3d2816f00ca 0x2f40c6801703c2) (w 0xd1c17087be8d57 0x16442b9844b07a6 0x12aa170c6350c5e 0x1f2c07d415782ae)) (q (w 0x179c2cb44ab8232 0x17641e983f08d6f 0xfc626d84d109c2 0x15e619f85790cc1) (w 0x21e22efc5df0c6d 0xdf441747bf83c2 0x1f2e00b886286fb 0xcca1f8c3fb07e1))))))) (q (q (q (q (q (q (w 0x212a199c3d30d92 0x1a6c2c385690e8a 0x18e417086328ad3 0x79443c42e18c6e) (w 0x111418d88f68b0f 0xc0441f81e5016e 0x3c41c088cc8637 0x1d1610a858a8d93)) (q (w 0xba62c6821505d1 0xba41c087210249 0x6040ba41258b96 0x145c2168124905f) (w 0x236e076885290f3 0x494477c0b3103d 0x10b42f888790ece 0x19c4357859890f3))) (q (q (w 0xdc2b4836f11d6 0x106c0e18421038a 0x8f411d8209047e 0x26c393809b085a) (w 0x66c03280f1023e 0x21e4216839d0e8a 0x156c199837e806f 0x144428681c5095e)) (q (w 0x8fc10481eb0386 0x8f408f82ad055e 0x66c0328881084e 0xe4c00741eb81ea) (w 0x21e421681eb0e8a 0xab423041eb806e 0x136c10a88810d76 0x3d40f5881d0b42)))) (q (q (q (w 0x168a01bc42d006e 0x85412a85a70e6a 0x1f1c42787bc83d7 0x13540f5847108e6) (w 0x143c12284f10ab6 0x14c1cb850b0a1a 0x47c08d809b026e 0x38c25341eb885a)) (q (w 0x7ac04d8726848b 0x7ae2168245023e 0x8f410486c90385 0x956030811f0336) (w 0x1840f580f50f4a 0x8aa199c879006e 0x3d42a78255029e 0xccc01b806103d6))) (q (q (w 0xe4c40e403790f2 0x18423086bb00de 0x3b4109811f0e1e 0x10b401b85170166) (w 0x4cc0e9403790f2 0x7ae098858a80df 0x484037811b01e2 0xdc12ac12111b6)) (q (w 0x1cac2e9403790f2 0xdf42d88381026e 0x188c2e8863505c2 0x10b431c86330c56) (w 0x4c42c842e1806e 0xde01b82e10667 0x65c1d486bf04a5 0xe043b886b50472))))) (q (q (q (q (w 0x1dba170c1e301e2 0x172c3ea80b30ece 0xb8601b82e905c2 0x119c40981bd093d) (w 0x78c1d682250daa 0xea435f8466844b 0x1dba1bec1e30d6a 0xdf21bfc1e30d86)) (q (w 0x894170439381e2 0x108431242e1806e 0x164410a852b05b6 0x17c4319839d8c5e) (w 0xabc156842288e3 0xb861708470894f 0xdfc1c981310bad 0xdc170833304aa))) (q (q (w 0x6340f08124806f 0x1aac01b858d068e 0x2dc3b44125806e 0x2f43b442e183c2) (w 0xdc09281e3044a 0xdc1998470806f 0x180c2bb8604806f 0x18242fd85c90be6)) (q (w 0x1e2c09a856f0b5a 0x172a092c0f10232 0x2a405181250a2e 0x19429e820e824b) (w 0x14221c9c0a30152 0xe4c2f6842107e2 0xfc620d80a30e5a 0x1cb41f8839309b5)))) (q (q (q (w 0x1c2c26d43f18146 0x11c605180a90a2e 0xfc601b83f10249 0x484054806f0239) (w 0x1446051872d00df 0x49601b812507e2 0x1aa436287750af1 0x1b6c18b8461084e)) (q (w 0x25c35180670082 0x3543c5811f026a 0x20bc078815501ae 0x83c2e581d902ea) (w 0xcf4051872d041a 0x1b7204bc6030152 0x28c39686ab0726 0xdc092833f012e))) (q (q (w 0x1cb43b3881e812f 0x4e437c40d7814a 0xc5e0588704824b 0xe4e0a586d50f25) (w 0x25c11280a906fd 0x8962f88097806e 0x12721f8c0610f0d 0x1ac4347842b067a)) (q (w 0xfc42b981330392 0x18bc31a844b0152 0x89405186390c66 0x15ea112c097006e) (w 0x1bc2b4c5730392 0x18cc05487d507e2 0x25c01b85f10146 0xfc42304225844a)))))) (q (q (q (q (q (w 0x18c40b184210a36 0x18cc317841b041e 0x9d42f880a30c72 0xcfc31380b10672) (w 0xdc04b8225067a 0x784361881e806f 0x47c02d85cb012f 0x3c43eb85f8844b)) (q (w 0x26c3f4886b0656 0x1ee407682448657 0x13d42fb832b023e 0x17d43c8806306da) (w 0x154c16d84f10dca 0xba4239852b0a96 0x18142c68131042a 0x1d62031c5ff07a6))) (q (q (w 0x49409c85cb01e2 0x15bc099884c824b 0x17fc1e98063024a 0x212445d85ac80c7) (w 0x10c09081350d46 0x1c140928703007e 0x35c05884f50f96 0x18c1a385370b1a)) (q (w 0xda2031c5ff07a6 0x1243c488c70922 0x1ad411c823d0752 0x2cc2e580f10163) (w 0x18c0f1837f031a 0x93c46e4063806e 0xdc408740d78476 0x193c39b867c824b)))) (q (q (q (w 0x70c21088b1039a 0x92c12782090276 0x153411e811b04a2 0x1c2c07880650136) (w 0x1762174c6ab0336 0x134429582db0842 0x4ea195c58b0e8a 0x464128846180c2)) (q (w 0x146e0768239023e 0xba419581e10166 0xf4c0e4884a8657 0x1c2c1f884d1001e) (w 0xcac05180a90a2e 0x145c38586dc801f 0xcfc21680a30152 0x144412a432b8d56))) (q (q (w 0xdc031832b001e 0x2a41f88568801f 0x18e00785f1073a 0xfc42b981c90855) (w 0x177c05180a9093a 0x16c212ac33d0d42 0x4ac3ac806f01be 0x95403181210666)) (q (w 0x70a007c00f0be2 0x944104813b039a 0x153411e811b01ae 0x136c0cd80f100ca) (w 0x146a031c6810166 0x18c38584db03c2 0x3c319860308e2 0x78c058400f806e))))) (q (q (q (q (w 0x35c0cb88dc806f 0xde004803680c7 0x16c02088650275 0x3c4058c11f0232) (w 0x8e40f0814681af 0x38c26e42558476 0x10ae078839d81da 0x11c607880ed09b5)) (q (w 0xda4173836d0f55 0x1d642c5451186d6 0x3bc2be87048a37 0x384054858881df) (w 0x111617d84448a97 0x8f218bc3170b15 0x54c422454d828e 0xc5e18b8793029e))) (q (q (w 0x7aa28dc1310a35 0x1c54139406f80de 0x154e007860683d7 0x494174837d0d39) (w 0x19a404d80a9085a 0x3c34c86ab0e16 0x1cdc32c41258aa6 0x26c216842105d3)) (q (w 0x131438581350cd2 0x4942e286990d56 0x4962a9800f0d1a 0x2a4156842d05d1) (w 0x1c2c33488810136 0x8f40f180090d56 0x1a3409286790336 0x4962a9800f0d32)))) (q (q (q (w 0x196402a8061053d 0x28c387811f085a 0x1aac28b80b30cd2 0x3c346812509c2) (w 0x19436941258aa6 0x3c0928636853f 0xba601b837c824b 0x3c31b80f10249)) (q (w 0x10b407684e0885b 0x3c31b8125001e 0x3b407884e0824b 0x1cac1c084e0885b) (w 0x4ac09985c50b0a 0x3e00781250242 0x17dc1cb86f511b1 0x16b2092c4130a6e))) (q (q (w 0xba409285f906e2 0xa844334125882a 0x17dc2fa856f04f2 0xba62ff85370c02) (w 0x1d62191c3230219 0x104c0074135826a 0x154c20a82e88aa7 0x103c00781250702)) (q (w 0x10542fc4125801e 0x1bb2092c00f024a 0xba618582690622 0x2f4033837f0132) (w 0x49400486d3053e 0x172c059809680cf 0x49617083168133 0x26224bc2ef092d)))))))) (q (q (q (q (q (q (q (w 0x1054007406780ce 0x17c2033c0670133 0xba40fd4553882a 0x105403385f085d3) (w 0x154c0074067801e 0x12400488808ad3 0x9522bbc42704aa 0xabc4404435886a)) (q (w 0x10cc10a85548af3 0xd7409a82e70b1a 0x217c27785ad06da 0x18242ff83a10896) (w 0x145a1aec6050c02 0x10541ae444b8146 0x19c0078577047e 0x1556004857889df))) (q (q (w 0x13be007840f09dd 0x4941ae80410f1d 0x13bc03386ab0da6 0x1c92092c00f081e) (w 0x1aa410782f9105e 0x14dc00b80bd026a 0x1b4a17cc33d0b1a 0xbe4033435d8082)) (q (w 0x4941958125068e 0x9c25c80c8824b 0x8540e8807509f6 0x163409d832d05ae) (w 0x26c05482790a32 0xab401e811f0bea 0x17dc00488810e3e 0x7842e540278fbe)))) (q (q (q (w 0x344013403d8fb6 0xd2a013c5fd00c6 0xda4146838304ea 0x15438180430ade) (w 0x1f1436982250162 0x17f42ff803d004e 0x3c0338125081e 0x9c1a382f8804f)) (q (w 0x9e007841500ce 0x17c201ec08b0f59 0x9e0078415004e 0x2c6147829301a9) (w 0x15a4068c37d0725 0x19c01383670606 0xc0c1d788a8824b 0x17c40f180d10472))) (q (q (w 0x2640338027024a 0x1f6c44780368133 0x17c40f18771081e 0x19c0138099001e) (w 0x3ba013c00f082a 0xc5c122406781e6 0x9c076802701e2 0x3be18b86dc8133)) (q (w 0x26419f802701e2 0x9c07a802701da 0x3cc3a540998ad2 0x19e1928066824b) (w 0x22418380f1062d 0x9c0f1877d0bd2 0x2662b483a90132 0x17c404c80f5004d))))) (q (q (q (q (w 0x3c207800f082a 0x4cc0988566804f 0x484054876d0133 0x48442981190a36) (w 0x4ac1ce41d1804e 0x4c42a5422581e2 0x48401f811d0256 0x74411285f0807f)) (q (w 0x18425d4225804e 0x1bc04080df023a 0x9c0e88121007e 0xfe3038027844a) (w 0x109a037c00f082a 0x1d6a040c57706ba 0x74600282830616 0x8f2122c005056d))) (q (q (w 0x2f40fd42838336 0xa4e22c8444851f 0xade0f28301088d 0x220216bc8b30455) (w 0xd9217cc00901f2 0xbfc45742ab8556 0x19c0fd811f06d2 0x23cc3ec4303817a)) (q (w 0x11a195c3a30296 0x3c437f40478556 0xbe2155c4f503c6 0x90c3a7434b855a) (w 0x4be091812e86bb 0x14ca1b2c0b51081 0x1d8c221437d8392 0x1ca21c1c47f0ef6)))) (q (q (q (w 0x88e0af81590446 0xdf21c9c3c70671 0x67c0a3437d8486 0x164409185b0873b) (w 0x196c1a6867a878f 0xb0c15844458d2a 0xd6c2bf867288b3 0x11162ad84ff088a)) (q (w 0x12ee00e80190671 0x2f436983390512 0x166409185b889df 0x29c06f85d28a37) (w 0x2ac2b9811911ce 0x29e09083330266 0x14ce13382690719 0x208a2a5c39f0d6d))) (q (q (w 0x40c35e456987c6 0x2f427783390512 0x15e610f87e28513 0x17c22bdc8a50ec9) (w 0x40c08e457f883e 0x19d2081c0bd0da6 0x13f22c2c64d05b6 0x9fc05745a18542)) (q (w 0x3ec4708338815f 0x20ea07dc4ef017a 0x2fc1c2426784ce 0xe4e05e8392870b) (w 0xe3c19c81f90809 0x1b5c3888293078a 0x1dec23d86fb0726 0x110a149c36508a6)))))) (q (q (q (q (q (w 0xa4c1d480fb0dae 0x3ee37d845306ca 0xa4e3c481e30f41 0xdfa1b2c5b50cb5) (w 0x1ada1c7c76f0eae 0xdf219ac3350792 0xaac382437d85be 0x19402542ab817a)) (q (w 0xf1640588508727 0xd34018805700f9 0x1c4c37382d106b2 0xa8416e83990a16) (w 0x15e36885e28063 0x1f60b980bf0edd 0x20c402280e7028d 0xa4c2f7434d8d96))) (q (q (w 0xea42f384150be2 0x10542f742938822 0x78c05e87b4880b 0x14cc20282898512) (w 0x10441d482930aa6 0xcc43da42938722 0x110e0718542880b 0x168424381c70201)) (q (w 0x1b9c25787410ab2 0x12cc1ac82410a06 0x1002080c3fb0542 0x1b942988559072a) (w 0xb6c1fd852d0a4e 0x71c2a585a0838f 0x18cc31b810105ce 0xdb431286310c72)))) (q (q (q (w 0xebc1a641018776 0x46a0e3c07d0f12 0x934083823d0f9a 0xcd421f8777020a) (w 0xe441498101083e 0xc6422183548483 0xa4c08085330482 0xe042c542418722)) (q (w 0x9040e385ee866b 0xa4c1c88101083e 0x71e07183928203 0x1b440738147046d) (w 0x17ba073c80b078a 0x107c2f887dd069a 0x10fc3bb42418722 0xe4420f85f10482))) (q (q (w 0x22240b6820a8483 0x1fcc2f7839383c6 0x17c4120824d0492 0x90620f81010722) (w 0x17c42f7807d0699 0x15c412800a869b 0xe5612684570bde 0x1c12383df079d)) (q (w 0x9341ca8003050a 0x115c137834d020a 0x10143be426f8be2 0x9bc2f7828583c6) (w 0x9042f3838d0be2 0x4061c88101083e 0x17e2120c6e505e9 0xbda080c101083e))))) (q (q (q (q (w 0xd6428184af04ae 0x18bc15083fb0966 0x18c431c86330c6e 0xbb212bc36d0c4a) (w 0x38c0ce426f81c6 0x41c068818485db 0xc0417680e7020a 0xa4c2cb82e704ae)) (q (w 0x4041d485e70722 0x34614981010846 0xf4c3ce844304f5 0x19cc33a86790ce2) (w 0x344326867b0c52 0x404149839106da 0x29c01881d281a3 0x174407e836d0206))) (q (q (w 0x17c430582b70c46 0x29e1d486250c62 0x71a0e9c19b028d 0x6b42a641c78336) (w 0x39c0e381070da2 0xb2422c80e305da 0x29c1d485e7071a 0x40421183910202)) (q (w 0x74c11e40a78526 0x14cc1448612835b 0xea406880a70c52 0x9a053c3910202) (w 0x105c305810300d2 0x17c431b80a70722 0xc4c18c879e81a3 0x40e25d826e8203)))) (q (q (q (w 0x8f412483f508cd 0x40c3cc41c78472 0x1e7c0e3843f07ee 0x404071844306aa) (w 0x4041c682c70586 0x105c29980d10722 0xc7c45440d1814e 0x10ec2bd41038626)) (q (w 0x106c2f741c78f3e 0x17c2124c0a703a7 0x9be05382578836 0x20fc05f839d07ed) (w 0x1dc20e3c38f038e 0xa141fa86cb020a 0xb1c2998391038e 0xe34207841b0586))) (q (q (w 0x34420b82490206 0x20e2053c26f014e 0x5841ac83550156 0x142c38986e70fee) (w 0x186c15082db05ea 0x107c20a81010b2a 0x184c2f781850242 0x182c1b682670c32)) (q (w 0xbb407340d183a6 0x29c06882510bde 0x118408f40d18c16 0x17409d40e78232) (w 0x4163f988f08203 0xd4443d88f501cd 0x107c37d88470752 0x114c30585ef002e))))))) (q (q (q (q (q (q (w 0x39e0e980a701a2 0x3340a480e90215 0x79c14880af0196 0xea40db87110706) (w 0xf741f088c90356 0x94432f881b08f6 0x8843f940af88a6 0x2bc0f4840707e6)) (q (w 0x114c1c588c90ef2 0x20b4128865f0ff6 0x344073838b0712 0x1eea057c0a70c16) (w 0xd6418c827505ce 0x1c4c37387f70d4a 0x154c31982f50a16 0x4ac31282a106da))) (q (q (w 0x18a405785b104ce 0x200c19940cb8c62 0x142c013839904fa 0xb6c31b87f7070a) (w 0x14ac2bf862e819b 0xd3c2c88333042a 0x154c31982db019a 0x1fec31882a10c6e)) (q (w 0x18b431486250196 0x32e05780a706da 0x68c41981950eb9 0x20c43658045062e) (w 0x23415b8789075e 0x114365408d882a 0x1f415540459062 0x3ba066c0af0196)))) (q (q (q (w 0x1e2417283af008a 0xc9406683a90846 0x2bc065808d03c6 0xcac1e481fa811b) (w 0xc6c18080a5056e 0x2bc04680050012 0xd52052c257011b 0xe3c106801b1146)) (q (w 0x78c05e876f06fe 0x33612788288197 0x99c20b841b0195 0x2bc052808d0206) (w 0x9440718830811b 0x29c05780a5011a 0x21a419e80fa811b 0x15fc1d4844105ce))) (q (q (w 0xdb42d882670256 0x18a431882a108a6 0x296053808d0c4a 0xa441d482050e21) (w 0x206c37d847b07ba 0x2bc052838b0ff6 0x18b4053808d08a6 0xe4c3f940a584ae)) (q (w 0x52c022824b049e 0x22a418087eb00fa 0xcc4106407d88a6 0xea406688890df6) (w 0x1fac0f188a900fa 0x2bc04680a508a6 0xb9c197407d814e 0xa844538662811b))))) (q (q (q (q (w 0x6600c8244814b 0xf3a039c05b00e5 0x29e1ef8825050e 0x66c07c88710385) (w 0x32e14883e8815f 0x1d4a068c1c90b05 0x4dc08c40e781d6 0x3c423640e981c6)) (q (w 0x7d403f81ec81d7 0x3ee16d871681df 0x1e92081c743023d 0x28c054872d0e16) (w 0x5862a487688217 0x15920cac8330221 0xd7a0dbc0f7010a 0x5120e3c4390986))) (q (q (w 0x83c106816f03c2 0x7a643781c283a7 0x231c129810706d1 0x20c40f183a9006e) (w 0x7d637a832c806f 0x9261d486bf006d 0x10e421981ef0281 0x1b840d487ce8283)) (q (w 0x1dc4418817102da 0x1c7c0a442578ede 0x15dc0d4823d03c2 0x8b4108426781ea) (w 0x9ee10e820c84df 0xb741cc87150761 0x95437085d484fb 0xa8401d428583c2)))) (q (q (q (w 0x3b40ca820e850f 0x1f2c0c241958176 0x21bc0aa81768513 0xb1437d41778db6) (w 0xbbc1af429191ea 0xade127823a8527 0xbe2161c4190751 0x23120d1c1a30092)) (q (w 0xb1e26785eb00aa 0xb2622e83610609 0x18a0d0c1a30341 0xbbc197406381e2) (w 0x104c20a85f48347 0xb661bb82d885ef 0x1eba052c0a505a1 0xb6c1cd42d183f2))) (q (q (w 0xc5e0ad845e860b 0xc6e461885b07b5 0x8842a784030b55 0x22418341fd83fa) (w 0x182a110c31306c6 0x1bd44274307830a 0x3a189c3410736 0x11c421a400f883e)) (q (w 0x93c474431f82de 0xc7e0b3831f0496 0x1fe447481f90419 0x11c2195c1670d02) (w 0xbbc143433182de 0x195433a827906ee 0x1c3c332805504ce 0x106c34886ab023e)))))) (q (q (q (q (q (w 0x170419887710d2e 0x5bc19581a9049a 0xc7c34d81710d12 0x99c0b7843484cf) (w 0x1cba133c16f08e2 0x6a40e18287903e 0x1c2c13388e9035e 0xa1c459431f83f2)) (q (w 0xb1a143c70b04ce 0x9bc14342c78542 0x99c1078267063e 0xa841d081c684df) (w 0x195434480d90d22 0x108420f811f0836 0x7540f084db00d2 0x109c33a82ef0e16))) (q (q (w 0x1a5c355866504de 0x99c10882670ede 0x8cc36784da838f 0x71c108870b03c2) (w 0x11c414141c784ce 0x71c05980b909b6 0x9be0e3820504cf 0xa1e0e380b9001d)) (q (w 0xc7e13788a1038d 0x99e0e3820904cd 0x158c26c80470ce9 0x120c23e833d0aba) (w 0x8ec0d788e9030e 0x76434884210742 0x82c20d81c303aa 0x107c34b868904ce)))) (q (q (q (w 0x11c403286650ee2 0x9bc0e3809b017a 0x66c0048003050e 0x17942b241c7863e) (w 0x114207bc00901ee 0x9443bb426784a2 0xa1e0cf889484df 0x192a18fc2db0a55)) (q (w 0x195c3298651092e 0x235414b432b8c9a 0xc24188847e852f 0x9e40d14309900a) (w 0xc4605c853e8347 0xc8e46a832308c9 0xd4c14b831d0219 0x2a405e824d00a2))) (q (q (w 0x155c1f0831101e2 0x1ca40f1885d07c6 0xac2086c1d9040a 0x12c0e7807505c6) (w 0x1462025c1130276 0x17dc2ff87030d72 0x1cc08d858d025e 0x1cc1b3804a80e7)) (q (w 0x9b418c8895035e 0x78418480f10136 0xc20a80a9005a 0xc440cb840f017a) (w 0x1ca442e83e30aae 0x78c10281d90636 0x17e2025c10d067a 0x17dc30085ff111a))))) (q (q (w 0x6cc11d410d8c0a 0x3c405483530096 0xc440cb80bd07c2 0x1ca442e83e30aae) (w 0x12e0f1820503b2 0x233201cc0390235 0x155c188819701e2 0x764394885d07c6)) (q (w 0x1ca089c20503c6 0x4ec01c8113102e 0x2a401680f10136 0xc4420a80bd0006) (w 0x78c0ec831b10ba 0x39840a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1117024661265571974),(10,126455515504777),(11,1761465),(12,1089990971020664967),(15,68915671629080378624761991),(16,119310837670039),(18,119859250954333),(19,1117019163707097209),(22,128103306305670),(23,968389380350853254),(24,2170445636063934524385666412019729),(27,22199165617246654666786440789149271699044072308875),(28,5111783787104465604533730805997712),(29,27808651527896491276943374),(30,116010826260627),(31,1117019163707424902),(34,1094478076094898315),(35,8634067138824709456011),(37,623997044324410696679046930583),(41,138553096110173),(43,73450877460084016599351430),(47,788223404620783751),(49,9335079424828693086347),(51,986406528176316550),(55,136354878382214),(59,102266662387880),(62,1094496220117393614),(64,599229174639565999459250823302),(70,1540347076876484630),(74,1139547611231781052),(75,69520134534379144305860742),(76,10201727009),(81,1515673),(82,827014676889547573699134742542),(83,5050891987919620723782104919621766),(86,828762947891437703),(87,542274261241364605049249054859),(88,7416487435122425118868),(96,963870386017198219),(101,8855486620552029077654),(102,9335147005211651268781),(103,6530935627146532716696),(104,1089950282312196145),(107,1139513520263708811),(110,19948530528354027813552134),(115,68916852234211894783967389),(116,102814874517649),(117,129205167079563),(119,133053390676117),(123,8634062628076712738963),(125,4169360520860974448654),(128,725165312115335303),(129,932330895108669590),(130,76473745663674068514472104),(132,121508719665298),(133,102816619552921),(134,4908922549543368172687186186354710),(135,34760011924706101771370518),(136,599227965676834873488524402834),(146,120409006760070),(147,842274847292006575),(148,3948013102772590428177),(154,100615851294873),(158,80273610948643),(160,7504776309786915115847247598993426),(161,68915745411550324989280394),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(166,14499591230488700059682),(167,92918531571846),(168,95117554827398),(169,99515601338502),(171,8929061902373466005673),(176,8486326530506415587471),(178,161630893957126),(186,1035923583082487942),(187,5111635216467800335646038409986182),(188,7302553858654636807934968194465862),(194,12550848672),(196,1094495120403906699),(198,14429905074),(202,64986662715332833068671111),(206,118209245298823),(208,73148646149317538956542123),(209,103367400792108542871592982),(210,264948790447355718859068014621),(213,9335151511563211866284),(214,6899884020518647644294),(219,70730241049204429214081162),(227,1080966727188471920),(231,8892357563211104788625),(232,8929206034605582499975),(233,6899911046515867697290),(235,562165413741641321675455296180960576946210),(239,1139544311555645621),(244,623978908149531051570102501518),(245,13023865234634687766542),(246,1089973376486105234),(250,1589819052812451862),(251,1103507265045233832),(253,8486470663288824971398),(254,76473450263543670596026540),(255,2941263),(267,12215009423),(272,121510397894811),(273,136904567079064),(274,9150620989091224797305),(275,136351858475160),(276,3449203),(282,950362337122140307),(288,1932106368723574816),(290,8929206034601757237383),(291,972895730300936330),(292,2709859084136554524754204197858163360646971531),(298,6936818045460759527558),(299,8966158054153384050838),(306,14499591248083033849922),(307,139100771664029),(311,139100771729565),(313,12322888959833724805134),(317,1121496924475957398),(318,3394556734617197617166),(321,842270998598467723),(322,5111630265009026004214617572720774),(323,129205234262155),(324,14429937824),(326,3246982779828497948686),(327,8486470663288825241734),(328,626472924476817994562208727191),(329,12765664862997775466522),(330,118211527385238),(331,5111783781060832648657714348974232),(335,968374536943911051),(339,12175328519691929477130),(340,8670987648569556943002),(341,8966085996559346057350),(345,73148720008353628869181578),(346,599233709255209296722970951818),(347,1139513521673158810),(349,1504253408134668358),(350,1040449725516931207),(352,126941195970631135958482956),(353,15436898511),(354,76473745663674071132086487),(355,371416772350995155627658633295),(356,42041886293353041494925658299154677960),(357,968374534997622918),(360,136904768463029),(363,74960226922158432969752718),(364,1032515441575152628214060523546),(368,69521167570066619963170950),(370,968374537145409671),(372,599232500292500697545736077446),(373,76473745663680668939780263),(374,968376735967191175),(376,32342381650910976496189482),(378,1585329197416046624),(379,1974350),(380,8929210537655118815371),(385,69521352181640139468365958),(386,1585329197147611168),(387,1491104),(388,623997044361290687221790572690),(392,842273747645948042),(393,34759975013199154105229334),(395,9335174029561348718773),(399,36574175471417386980343833),(400,990912328639307915),(401,5111773867565884211597695115280524),(404,26599578134329822517215302),(405,7505090787060779112545627602010162),(409,12483493921),(410,5792962266562240233496),(421,8929210537655454359691),(430,14020088508102268911645),(434,1135020366264647741),(445,968374534997680271),(446,37783101309053563033591825),(447,73450729886136376067539078),(448,10537279627),(465,16242262243),(466,2028466290842674116885172300431366),(468,15705358563),(469,16242229475),(470,1859759),(480,36574175471422335722242073),(483,102265051611169),(486,73450766883216111613165715),(490,139104060145757),(491,1490977),(492,184174372323360),(498,626472924476808980763803721880),(499,9150666052579047956630),(503,13577312602188029493265),(504,96217536315537),(511,136351656902713),(516,34760011924705551143452694),(517,972865490711134356),(518,1135039063399170237),(532,1117010367815549017),(533,102814740168732),(534,1116995522328051832),(538,6936818045462168944774),(539,1053959970750283865),(546,69291121041790809157195973726378098714),(549,102816619372691),(554,100616455323795),(557,1139544311555612853),(561,626472622208523650349258932396),(565,529894860848465752559216279638),(567,4908912641489139218137072927146134),(580,703177750965524787600633831443),(585,287236849679589296934451019855),(587,111829881547431942942285874),(588,1139547611231649980),(589,1139540461855793340),(590,7969961814929763066010),(591,134702725243050),(592,14499438098204019736582),(593,14647012050793696149510),(594,1094503367748239538),(595,8855473103705027756171),(596,15089733908562725388294),(597,8043618173639455850642),(598,120410617757883),(600,3547457),(601,309519165923766794971811274812),(604,3547417),(605,118761685377159),(606,3547421),(607,14942313105852063088706),(608,80273610948675),(610,96218006110347),(612,7261357683376656222094747609677830),(613,792729753094504463),(614,19949194714727321077628934),(616,1035908187906162790),(618,3449209),(619,1089951383434608754),(622,702641815480746012),(624,1116972981198831736),(625,3023183),(628,3481935),(629,2974031),(632,3383639),(634,968376736503939206),(636,3514711),(638,13356005721448725102666),(639,3416411),(642,3514715),(644,1053922586415644778),(648,66196141802109452939427862),(649,4612172455569682333725),(650,16308920494),(651,102816686727315),(652,31133086873890827477975062),(653,981870490875019297),(655,1616854393935183942),(656,3481959),(660,3416427),(663,102815545647238),(666,2332742054721546701969483549163546),(667,136353804566617),(668,102816485294234),(669,136904567341208),(670,842264949606695046),(671,842273747645841542),(672,284758551601733291994249576486),(673,118208037339289),(679,102816753819802),(680,3449191),(681,1974458),(682,73148683042805687247913099),(683,1026919683100868776),(685,3416445),(686,1103514963975757970),(690,8634062630277010899082),(692,1121528812863414441),(694,76473745663672971553325268),(699,599229175598801197092744413318),(700,1121514516997619865),(702,100615448510550),(703,1892538),(704,117660227666009),(706,1080983771161509969),(707,1094492919300546707),(709,684627416971264024),(714,1491022),(720,109412398870107956041179215),(722,9335174029561080512725),(733,8929066404873044705419),(739,73146875099735434166681735),(741,95667310641286),(743,100065357152390),(745,102264380407942),(746,9298001285247925452954),(747,100615448510488),(748,927821796849270862),(749,963869287847886934),(751,136353804664921),(775,34759975017706602023329818),(778,100067639132328),(807,927840490828922958),(815,16980418748),(830,1035926881885814886),(831,10334953487),(850,1504264403250921542),(851,3383655),(853,118210050842799),(854,103366643605651),(857,3449175),(858,8966176068551893532811),(864,8412544060559849750675),(867,12282380441),(869,1094478076094898346),(870,3394610785512663023642),(873,118209782169742),(876,139104596893867),(877,1135011021960085660),(878,963850593868234838),(879,4908922549543368172693783256358926),(880,103916131229846),(881,8486470661088258113670),(882,3514721),(883,3383643),(884,1589821252104241226),(885,309519165923766794971609792538),(887,1040432131183337622),(888,1139536064883155144),(889,136353804632153),(890,2892119),(891,1121496924475826199),(892,102815075868819),(893,1139547611231617208),(894,133606032556210),(896,120409073827982),(897,9597706318),(899,102814740168794),(900,96217603424395),(901,102816082477195),(902,102816552280198),(904,1139547611231699122),(905,3383631),(908,2842967),(909,34760011924706101771681818),(910,1139547611231748312),(911,599229175598796675348692066443),(912,138550143320125),(913,13208413754460270542886),(916,16711983288),(917,100616052646035),(920,299615645461891783585207615510),(921,120960977617083),(922,14020088512500852293692),(923,34155954829757059619356694),(924,113810192121991),(925,15200662114420902264888),(926,117659489140822),(927,1089970077414260850),(928,3481963),(931,101167351988371),(932,13892731023),(934,131953073455153),(935,14020088508102268911676),(936,1094495120404332698),(938,118211594215559),(940,100616052621465),(941,968389382498336903),(943,1090000867967975594),(944,113643639274792352479641625),(948,8486326530506415587462),(949,1657386792527724561),(951,1094477526070509718),(952,1094477526070542490),(953,1103503417425625244),(957,136905573990569),(958,1094498968359362743),(959,1099011915244781735),(960,124806851911818),(961,120409141239986),(962,3247018814125625311254),(964,1099011914909311159),(966,3246987288378746650656),(970,851283145587925083),(971,113809789468811),(973,118761685926023),(975,8486475169637500305608),(977,73450729886136926427529384),(978,828762948495360138),(979,3357703778866424946714),(980,13208413754460270772294),(984,100616790794378),(985,1139547611231781084),(987,34759975017706604842237978),(991,968376736571383955),(992,3394561240968422752270),(993,100615649910926),(994,14429831319),(996,10738647067),(997,14429905056),(999,98967724851368),(1000,13355924648408021327914),(1001,10738647055),(1002,133603012305043),(1008,12322888955985366491143),(1010,1950091627758747680),(1011,465521978879489530049099808910),(1012,100616992120970),(1014,100616052547719),(1015,120960977551547),(1016,100616052523143),(1017,124806650757288),(1018,15503573098),(1020,8412557571359201657000),(1022,14020088509751939129436),(1023,1026919682631073959),(1024,12618090910408166268998),(1027,1089975025887764626),(1028,8929066404872709161106),(1030,1058449279075721355),(1031,8929151952371149840465),(1032,12618036865563303231567),(1033,1094477526137757862),(1034,9334903784443359903912),(1035,117659422359641),(1036,8929061901822569136274),(1039,842273746773524627),(1040,1099011914909573335),(1041,1121523865061089449),(1043,103367400792108542938767439),(1045,1094495120471548039),(1048,1094478076094898330),(1049,1094477526137757831),(1050,1585329197415637009),(1051,12483682410),(1054,113809789468818),(1057,1089990971155439762),(1060,4169432585602442068000),(1065,100616052621459),(1066,27808651550416138681237526),(1067,1139547609419407541),(1068,69521167673662056447795350),(1070,9298280542513306992820),(1072,100616052613262),(1073,118209849516192),(1076,3394610785512663367712),(1078,101167351849095),(1080,6899906535768877908119),(1081,73148092724462484783751307),(1082,626472622208523650349258932401),(1083,9187311815254539993232),(1085,5132053817913626334644123978662043),(1086,1058470170803388525),(1087,1040432681274720431),(1089,1040432681274458250),(1090,120409074057386),(1091,69823878640316744065187990),(1092,1121521114201645228),(1093,1139513522210095258),(1096,100066296791064),(1097,981886983818158173),(1099,1026919682631098536),(1100,8486484108109022879815),(1101,102814606057614),(1102,1139547611231748280),(1103,99517547561103),(1106,16711983320),(1108,1099011913835569335),(1109,32342160285471891928522766),(1110,842274297670393994),(1113,833262149740863630),(1114,6863017558368784269427),(1115,9335106460720444039306),(1116,1089998668676251814),(1118,64684431255916228755112022),(1119,6899870507521614725254),(1120,16644513965),(1123,8966135553199758000274),(1125,103916131229862),(1127,68915671624569631903293579),(1128,1099011912292032595),(1129,188030850195478),(1131,37783175023970065347510294),(1132,846824135369770964982606528599),(1135,101167352037529),(1137,8634098644228005576842),(1138,13208332681419566997542),(1142,1035911484024758359),(1143,102816619479187),(1146,76473745663672971553079447),(1147,9150553451042148909206),(1148,846820508149126327687409426454)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872382,get4 s1872382 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872382 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14612680510645 0x16c027842f00e9 0xc054802d039e 0x14401c81d90aae) (w 0xf8c2ab804b08fe 0x1ca40ec81e310ba 0xb618880f1040a 0x22e420787330219)) (q (w 0x99c3b984130042 0xcf405e809b0476 0x10442bb810c8073 0x157401c822d033e) (w 0xf8c2b4847d067a 0x3c4016806302aa 0x7543948415017a 0x81404d81e103c6))) (q (q (w 0xb618880030412 0x78c04d84210219 0x2f440b80bd03aa 0xe620e84210152) (w 0x17e416d81310625 0x163430285f70c06 0x2a405e809b0bea 0xe60f1802d0072)) (q (w 0x73442e82670275 0x12e0d78557030e 0x19426281c3086a 0x7640f180390336) (w 0x2a40018209040a 0x120201cc31101e2 0xee413883b506a6 0x2f4102803904d6)))) (q (q (q (w 0x1e5408740398152 0x16342fb88170262 0xa1c30285f9009f 0x26c0f180390836) (w 0xe618880a9017a 0x18c18482970e65 0x78439484a7014e 0xc104820503b2)) (q (w 0x15541d180a9005a 0x2f41a582f901e2 0xb6188803903c6 0x1ca4016804b015d) (w 0x15dc116871f0236 0x2f405480f10072 0x8140ec81e103c6 0xc2a016c3110006))) (q (q (w 0x87c29d4039862a 0x7d41cb404b8e52 0x1ce16f82d280a3 0x1d60bf854f112d) (w 0x364071860f0b59 0x81441e40a78be2 0x17e2057c23903c2 0x4c405780f5014e)) (q (w 0x5c2c688170bee 0x15ba057c5f10146 0x4e42858603106a 0xd6c40b86e705ee) (w 0x6542fb82ef014e 0x16b439c812b06e2 0x38c2fc87e90b96 0x36407a80f101da))))) (q (q (q (q (w 0x1ba086c5f50be2 0x47c05c802d083a 0x43411c81e10e92 0x17d430285f1015e) (w 0x13c04d8102815f 0x47c2258748809f 0x35c0a441138152 0x63436987bf048a)) (q (w 0x44c02787c5002e 0x17c4128860506ae 0x35c0358148809f 0x5c0c686d30f7e) (w 0x1fa408140d78f8a 0x35e2f880d70696 0x1d240f0827b007d 0x2a4443811f00d6))) (q (q (w 0x13c2fc80d70146 0x93c3e782510bfa 0x29a01fc5f10496 0x63405185f7102e) (w 0x3d4117810d0bf2 0x9442d6812b007e 0x18142fa85f1015e 0x12420e8036807f)) (q (w 0x46c05987e90d6a 0x222c3b881a9023e 0x17c441881e3031a 0x1fa412b8096806f) (w 0xdc03587030e92 0xde01f85f10bea 0x1dbc027c1730585 0x3b446387e90b96)))) (q (q (q (w 0x63401b80f501e2 0x17d42f8803f03c6 0x63402788c6806f 0x50201fc1e30ede) (w 0x18041d083bf02f6 0x69c24482590832 0x181c10c87cf0e42 0x5fc0b1858d0ec2)) (q (w 0x83410882130146 0xddc2fd85ef0b92 0x13e17785ad0c12 0x10e41d084190c01) (w 0x1354114804f03aa 0x140425884bd0a42 0xbbc1ad85070a06 0x18241bb81d10bee))) (q (q (w 0x17fc302811d0242 0x1d2407185ad007e 0x17e407887e90b96 0x17bc06c80f501da) (w 0x235a01fc41d0be2 0x10c41a585f9102e 0x17dc04d86090be2 0x46c09087e9017a)) (q (w 0x13e2f780b30e92 0x6a4024841d0491 0x18143b888310d6a 0x1fa43a4811b009e) (w 0x17bc2f880b3017a 0x9c0b6881e809f 0x6a4006827b0c0e 0x9540f086e1047a)))))) (q (q (q (q (q (w 0x1e5c08f806b0e92 0x17bc2fe85f1009e 0x1ac1428748801b 0x4d40548797023e) (w 0x17d401b803f001a 0x1084006c5f10bde 0x70440f85d8806f 0xf541b2403f80d2)) (q (w 0x14140d8825906b6 0x15140e2864f0962 0xcac3f388b30a8e 0x8cc0ec822f05de) (w 0x1dbc108865703aa 0x48432685d902de 0x36407a80ed01c6 0x84c01f811f023a))) (q (q (w 0x192c20d841f03a6 0x165400686250d56 0x1894006870b006e 0xb4007403f806e) (w 0x66c0788415047a 0x2e405985d90c4a 0xdc0068595007e 0xfe016820e806f)) (q (w 0xa0418080b70675 0x15e0768056809f 0x1d4035c7f30df9 0x5fc0f187710352) (w 0x1ab40a340a783f2 0x29c41840af8d96 0x29e0f1820d0422 0x47a01fc03f0415)))) (q (q (q (w 0x35e03480b78172 0x87401f410381ea 0x225a089c16b021b 0x114c220406b80d6) (w 0x50640a85f0825f 0x2ba0a4c00505c1 0x4a401b40af808a 0xee01d80368253)) (q (w 0x25a0b5c28d006d 0xc840234097800a 0x5ee07a8554808f 0x3a004c009036d) (w 0x124c01b400f882a 0x69e4558036830f 0xda0d7c519006d 0x1cdc01b41b18e62))) (q (q (w 0x6de0ad81fc8367 0xda0d2c1a5006d 0x3c404041c18a6a 0x73623a82c88103) (w 0x83c1e780211045 0xf7c0b6841d043a 0x9e23480268043 0x218a0e7c4690449)) (q (w 0x3e44394195832a 0x446076811083a3 0x20aa0e6c4530399 0xf7c1d441f586a2) (w 0x93c12587f283fb 0x3e607c82828417 0xedc341807d0929 0x226432e42258772))))) (q (q (q (q (w 0x142c38980a505a6 0x18da052c2f505b6 0x111a122c591042a 0x155a0f3c30103ce) (w 0x1c4424c87b3036a 0x12640da87b28493 0x1f4427582d484ab 0x16c4121863884af)) (q (w 0x9b609b87ec84d7 0x7fe16981ff0e45 0x352138c1370ae5 0x1bd4408427b8532) (w 0x20cc1bf4281860a 0xc0402784a4850b 0x114c3bd404f83ca 0x1daa146c10503cb))) (q (q (w 0xafc1f5429785be 0x7e408242998572 0x126437d81e5114a 0x7960958588820b) (w 0x7e636d81b507ed 0x2b2082c2550209 0xb3401b40ad843e 0x1e603c84cc8563)) (q (w 0x142e342b983de 0x2fe05f875a857f 0x231c0448085014d 0xcea042c1e30efa) (w 0x1372044c301079a 0x9a161c0b30172 0x1e7a164c0870dde 0x9a6134834905f6)))) (q (q (q (w 0x17ba170c7350c0d 0x232c2ea42e3883e 0x2e43f480af01e2 0xbd62f881e30ede) (w 0x64410088d105e1 0x11407887710baa 0xbc601b82a103c6 0x5cc17880570b95)) (q (w 0xddc1d3860105ea 0x107c2d685f10c0a 0x15e1718485073e 0x18140f1818d0109) (w 0x15c20f82f18be2 0x180a02bc35705c6 0x105c20886010966 0x1c8401b85f705de))) (q (q (w 0x15c20f85ad06ee 0xddc0d34057890a 0x17c414481210b5a 0x1541bd856f0fea) (w 0x1efc107817309ea 0x17c402b8017017a 0x186202bc2e3083e 0x15c420d836f0062)) (q (w 0x17343068121026e 0x182c0c285ef034f 0xa2602b80fd006e 0x27404f82a301b9) (w 0xbbc08788690d9a 0x1b940988396813f 0xe7c3e8852d102e 0x1dc4178818d0322))))))) (q (q (q (q (q (q (w 0xdc1ab84310a2a 0x17c407181350b1a 0x65c46740dd8c02 0x1efc443888302aa) (w 0x27a087c017017a 0x181409082a3902e 0x3f401b80a70232 0x4d42c685c90be6)) (q (w 0xb8e2fb85f101c6 0x17242f982a3006d 0x372151c5f70b1a 0x4b415186050d6a) (w 0xb8c3f483810ade 0x38c09a858d021e 0x3f420f85fd0be2 0x174a02bc28900ae))) (q (q (w 0x37608d84c500d2 0x15a087c0690fe1 0xc441b405786de 0x15cc090836f0063) (w 0x3f401b826d023a 0x2e403486230ba2 0x9b606f80e10ba6 0x9b43e180b70ba5)) (q (w 0x4cc0f583988513 0x4ce01b836f05ba 0x1a42b986e30c4e 0xb34144805500c2) (w 0x182c02b862f006e 0x4dc018857283d7 0x188c2e880fd0242 0xccc2c080508063)))) (q (q (q (w 0xc408b809b0152 0x194313827906de 0x182c13681eb053e 0xc602b80370c5e) (w 0x1c2411e802d00dd 0x14607180030336 0x15d4037c341013d 0x4cc2c185670ad6)) (q (w 0x1cf204fc36f006e 0x3f41b7809f014a 0x15407481350d56 0x106c08c8121023e) (w 0x15c01880e3014e 0x102204fc03706ae 0x142426b82a106de 0x15f420d808504f2))) (q (q (w 0x26c05980b90f02 0x1443558037013e 0x27e1ab80570062 0xdbc098806f09ad) (w 0x15f409e84c1010a 0x2cc05c87810bae 0x8f2052c03706ae 0x69c0c240e9917e)) (q (w 0x45e01880fd006e 0x4c403780a70d15 0x198401b80a506de 0x167402b85e10c82) (w 0x1aac028809f026a 0x3f401880e3022e 0x19fc42a403180ae 0x10540e3403b8076))))) (q (q (q (q (w 0xdc12183770966 0x15442d0817880a3 0x139427385250a52 0xd0c1a282d5097e) (w 0xe8408f82c700aa 0xbbc01d837306ea 0x1be01b82a104f2 0x27e108816f0a5d)) (q (w 0x142052c2790811 0x21428484d705de 0xd5c3c0857d0836 0x14605c80b30d56) (w 0x10d411e820903d1 0x2e4032819b01e2 0x3f402882c281fb 0xd62028c031090a))) (q (q (w 0xbbc15085450a0a 0x1b7426b8509092e 0x3f60ea81e109a2 0x175411c815f0285) (w 0x29c20d80fd047a 0x27a08bc6ab006e 0x14bc3b7841b01fa 0xc402b8037022e)) (q (w 0xddc02884850d56 0x134c177844481fb 0x1bac12c86630d26 0x83c09081c70426) (w 0x70c08e81c5082a 0xd5c06c809f0466 0xddc3558037059a 0x106c0b7876f0486)))) (q (q (q (w 0x121402880fd00d2 0x14407e8069023e 0xd5c029803a81fb 0xa841778279090a) (w 0x170c20d85bf006e 0x16f435585b7014e 0xcc2278078822f 0x1f4419784330872)) (q (w 0x1d04359822905aa 0xd7c281850109d2 0x16fc17782a10742 0x5bc3b7841b0b86) (w 0x45c06c842b0022 0x16a42d985b704f2 0x14438580fd0b7a 0xc402b80370d56))) (q (q (w 0x1e620a861a80a3 0x3f63a782410ac1 0x1e41218121006e 0x16bc1bb841b0c32) (w 0x1460188051030a 0xdc20a80fd0c65 0x14413583571126 0x20dc0908031090a)) (q (w 0x1f4c07d407980a2 0xcb404d84150c66 0xf1c1cb850b09e2 0x9e41ab80311126) (w 0xdc02b862f0c4e 0x182c03c87cb0b02 0x214c06e40fd80a2 0x3fc062832e81bb)))))) (q (q (q (q (q (w 0x141c28084bd0d66 0x316177871b06b6 0x2a405187d50955 0x3bc36340ff8c16) (w 0x189c38d833d0816 0x1f2431a80a90f96 0x9e407e80a901fe 0x224c03c87cb0c4e)) (q (w 0xc4028862f0c16 0xc602b803706ae 0x2184078886d0b95 0x28c2f786f90eb2) (w 0x17da028c0310be2 0xb3417382ef10b2 0x1541694079806e 0x36c1d2811f04ee))) (q (q (w 0x1e41ad835901b2 0x156c3f0848b089a 0x142c28687130dce 0x4e42b782dd0732) (w 0xa1430280510242 0x17bc01b80a30152 0x17ec2f880570bfe 0xddc24287210b92)) (q (w 0x1802028c0310b5a 0x17dc1298541050e 0x5d42e582e902aa 0x21b40ea81d902c6) (w 0x1e4106820f012e 0xdc1668357023e 0x10c42f885ff0bde 0x67c43e848c80f3)))) (q (q (q (w 0xa8427986010ab6 0xbbc01d832f053a 0x1f143f485f704f2 0x17fc2f780370136) (w 0xddc24287210be2 0x10c41d580310b5a 0x7e414340db80ae 0x4042e540ef8082)) (q (w 0x1bc14e860101de 0x17dc13c82ef0076 0x46403c8161002e 0xeac06d8097023e) (w 0x17fc2f780370862 0x17cc2fd85f100ae 0x1442c68377090a 0x1ec201dc0310b5a))) (q (q (w 0x1dc405383a9033e 0x17c42f7860505e2 0x15c1ab803b00df 0x1474472403b8062) (w 0x63416c81630bee 0xbc428a876f073e 0x17fc01b83570c0a 0x36439085ad00ae)) (q (w 0x17c401d80f10fd2 0x1e601885ef090a 0x31601b82790189 0x3142fb80170329) (w 0x3b407885cb00f2 0x1634091803b01b2 0x16b4390837700a2 0x15c2ff85ef090a))))) (q (q (q (q (w 0x1b4a01dc0310be2 0x2f40a482e90032 0x17bc01b82cd0bee 0x6603784310be2) (w 0x3ac11f802d05c1 0xa842ad8601101a 0x1fa419780a509e6 0x17fc13c85ef0136)) (q (w 0x1bc00c82ef006e 0xc42f8803b01c6 0xb8c1b7835700ae 0x38c00c832506de) (w 0xc42f785f10076 0xfba018c35700ae 0x8fc21a403b89c6 0x13b409684b104b2))) (q (q (w 0x84c05182730b46 0x1aac28b868b0cce 0x203c076861d083e 0x18432b84d70b06) (w 0x154036806900ca 0x187405b843480a3 0x14f440f84d680af 0xd140d8406d8e16)) (q (w 0x3440284079842a 0x18743d8811f00c2 0x18d411e860501f2 0x14634f80310cee) (w 0x66c0b387b10421 0x222c44b86050c3a 0x8e411e81a900a2 0x15a028c6350d06)))) (q (q (q (w 0x181430e843500d2 0x14431a822d0c6a 0x1a403284d680af 0x1a7403c85a2814b) (w 0xfc04d80a9018b 0x29405b88b300da 0x59c333841f0d16 0x181430e86ab03c2)) (q (w 0x8ec0f9824f0e7e 0x15e028863500ae 0x2a401680c50d15 0x294036841f0136) (w 0x1aac0f081030cce 0x14431a86050c3a 0x15c34f80310cee 0x44c067800680a3))) (q (q (w 0x4740e18875015a 0x2e40b7869f0836 0x135c05281d90062 0x3c4302861d0cee) (w 0x8cc11780f501c6 0x109431a8683010e 0x2e404f405780a2 0x3b4302861d09ae)) (q (w 0x15c028863501e2 0x14420a869680a3 0xdb43e040518c0a 0x15e1b58367053a) (w 0x1fe423181670219 0x1b60d58237093e 0x21e0b78171004d 0x1f201dc03b00e5)))))))) (q (q (q (q (q (q (q (w 0x1ce21083ad1042 0x22443f6872b0669 0x266090809903ca 0x187a052c3b903ed) (w 0x35c40340ad8ee2 0x2de11d8005015a 0x2dc27081e10c3d 0x2dc00785ba818b)) (q (w 0x3e11e80ad018a 0x2212030c061023d 0xad205bc5650116 0x4c404c40c583a2) (w 0x33e01886388133 0x7b2068c2fd00a1 0x77402840db8862 0x3e61d3805081df))) (q (q (w 0x14207ec4310745 0x10c418540ff887e 0x43622980508203 0xc32089c2fb00a1) (w 0x10f402841178862 0x4ce0f18050825b 0xeaa09ac75100a1 0x145402841438862)) (q (w 0x58635a80508293 0x1420b8c76f00a1 0xb1402841798faa 0x6563d18050830b) (w 0x16ea0d3c4311031 0x21ec02841dd8862 0x796388805083c7 0x1420f4c82b00a1)))) (q (q (q (w 0x1e2402841eb9066 0x7ce409805083db 0x14204ac09500a1 0x227402841f79152) (w 0x8b621886de83f3 0x1d7a0efc1df00a1 0x1bec02842418862 0x94e22d80508487)) (q (w 0x11ba12cc43111b1 0x1dfc028426b8862 0x9de21882b284db 0x142144c8f500a1) (w 0xbac02842a387ca 0x6260c480508567 0x7420abc43102ad 0x10c408841d18862))) (q (q (w 0xb0e2c380508223 0x202162c43105d1 0x10c417c40818862 0x1f603e805085a7) (w 0x142022c04500a1 0xaac02840cd819a 0x5ee218817a8557 0x14216cc4311171)) (q (w 0x10c40d042e18ee2 0xad621882b48343 0x142171c56d00a1 0x1c74028412f825e) (w 0xa46148805085d3 0x142175c83100a1 0x29c028406b80d6 0x2be0578050814f))))) (q (q (q (q (w 0x210a178c4311011 0x7d402842f58862 0xe6218803883eb 0x14212ac25500a1) (w 0x924028428d851a 0x13e02780508493 0x1420f3c1e700a1 0x2240284285850a)) (q (w 0xafe21882be8113 0x142082c10500a1 0x214028426984d2 0x1b6218806c810b) (w 0x142039c07300a1 0x10c40624051815a 0x60409c802a815b 0x1fc00280d301aa))) (q (q (w 0x9ea015c2030106 0x120c06d802b00fe 0x8da015c21f10ae 0x89409687ff049e) (w 0x10841d681df03c6 0x184a03fc113037a 0xbb403f80530d9a 0x2ec08e812101b2)) (q (w 0xcf40b4816f00d2 0x143aa82f505ce 0x8c123819d01ea 0xc431040538006) (w 0x197c036407f8c26 0x15c4094861280db 0x106c06c86190b5e 0x67407a82ed0d56)))) (q (q (q (w 0x7c411982d68107 0x1fa062c20f05ca 0x17c0e580a50356 0x34e11782330386) (w 0x72c03f824b0c29 0x3560e1823700be 0x22dc0ef803911ed 0xc03f86150356)) (q (w 0xa40c740db800a 0x6e40c9823101b6 0x31411380d301aa 0x107c20a83ad07ce) (w 0x14c0ce80f50836 0x1a405d808307e2 0x11d40e68336818b 0x63c23c879a81a7))) (q (q (w 0x6ac0f280d30072 0xcec014827f000a 0x79418b8039000e 0x64c118807f0356) (w 0x10541d680050372 0x16210841f0836 0x72c06582d1000d 0x140e1823700be)) (q (w 0x107c20a819d01ea 0x314034822300a6 0x1605d808307e2 0x294003812708f9) (w 0x70c02f81cb0196 0x67411180050466 0xfc4029841f082a 0x31403480bb0106)))))) (q (q (q (q (q (w 0xaac30a40058d56 0x140a8814f02a6 0x1c32003c0ed01e2 0x3d421082c5017a) (w 0x107c00280ed000e 0x6fc11a802e800f 0xbe16585ce8053 0x2d408f80050051)) (q (w 0xa6002802f000e 0x41c0bb849100e5 0x19400280d10e66 0x8f414f81dd098a) (w 0x1c014819b0476 0xa414f807f000b 0xc7c30d4039800e 0xffc01b86170b1e))) (q (q (w 0x2c459829100a2 0x108420f8225075a 0x77426281210156 0x19420a80050a72) (w 0xe4127829f0e16 0x1c014819b0476 0x6743848144800b 0x182401885f8800f)) (q (w 0xe606786288053 0x2da028c2db0f19 0x7bc2664053837e 0x13541e8847280bf) (w 0x75c187881080e7 0x772041c4f105b6 0x3d42fc40a581e2 0x26c278811f1002)))) (q (q (q (w 0x3ec3c2850b00aa 0x3409882db060a 0xb641a282750157 0x8740b6818b0c0e) (w 0x17bc20886030bee 0x172a05ac0a30b1a 0x1fa4076821102e6 0x1f3c3fc80630a9e)) (q (w 0x2d62f785fd016a 0x9d4287807305b1 0x3409880ab060a 0x181c039c215068a) (w 0x1634031816d007e 0x2d444380a90fd2 0x17f42fb84110c06 0x1762055c41f0bde))) (q (q (w 0x1c1c14985090542 0x163205ac0d901da 0x2a4301860700e6 0x47c0b684110042) (w 0x221405682f10ff2 0x17f407e81a101ee 0x3d400682cd0bee 0x105c055841f0052)) (q (w 0x1a041a08280801b 0x42c20a859b0132 0xbbc20f867d006e 0x176c1d983b903da) (w 0x57c0ae862d0d56 0x1a12010c66f02b2 0x8408180270096 0x1f3c20f862d0d56))))) (q (q (q (q (w 0x5740af81590c2a 0x12e37483988043 0x1bc2039c10100f9 0x8400540ab8042) (w 0x2de01081848017 0x7a05dc0210d81 0x84443401f8042 0x32e01080e6818b)) (q (w 0x1ffa031c02100c5 0x8403a40cf8042 0x34e010828c80eb 0x18ea010c0210491) (w 0x4ac1ec40d58832 0xe1c2d986a505b6 0x36e12e825b06da 0x234c2c986f70c8d))) (q (q (w 0xca43598341067e 0x96c35282db09ce 0x18f4306825f04ba 0x1834099803701cf) (w 0xa3a07bc6450c46 0x14207ec60d01a2 0x7d419e85930262 0x3dc12e825b03d2)) (q (w 0x3f407b41018c8a 0x41207ec101059a 0x13f432480b701b6 0x98407e84170c86) (w 0x1a94272852901ee 0x2de12d864504ba 0x192406d806706cd 0x1394294864309fa)))) (q (q (q (w 0x191c3d48641057a 0x1a942738551016e 0x984322825b04ba 0x105c07b80d10c1a) (w 0x2dc32387a90c82 0x96c35284e70aa2 0x2de322826104ba 0x19c09a40d581aa)) (q (w 0x13c05f84c1055a 0x34405b863b01aa 0x622027c60d01ee 0x10542f940b7817a) (w 0x12a027c04f017f 0x1922025c25f04ba 0x12c19e836f020a 0x1f416d80990f1a))) (q (q (w 0x18fc12e825b0af2 0xb3409980bf0c8a 0x12e027860d006e 0xb6c04c83410f19) (w 0x2fc322825d04b6 0xf2c0f9821f0b26 0x12c31e80850752 0x12e3068037009e)) (q (w 0x12e025841b0be5 0x192402780310c7d 0x39c05e860c809f 0x183409980bf0c8a) (w 0x224471407d806e 0x5fc07c820b008a 0x2260b88133041a 0x1304067824f0089))))))) (q (q (q (q (q (q (w 0x5cc04481e704a6 0x4cc106817f009e 0x116306807d02e2 0x114320851f0f51) (w 0x191c130825d04b6 0x39c05f86450096 0x183409980bf0c8a 0x120a022c623006e)) (q (w 0x7241f783d1002e 0x96c16a87130a62 0x188a025c33d04ba 0x9741f6819104ce) (w 0x1914207864304c2 0x139429486470096 0x12e12e825b05aa 0xbfc260829f0be5))) (q (q (w 0x12c324836f0c7e 0x1e3419e83370976 0x4dc2ba82dd04fa 0x1b4c08c80550242) (w 0x183405e825d04b6 0x8c17a83388097 0x37c0d384c10eaa 0x11407280e301c2)) (q (w 0x1e32011c60d017a 0x96c02582dd068e 0x4842a1859304ba 0x8c08c81370aea) (w 0x8e01b860d017a 0x164a022c70b03a5 0x17cc31183410216 0x1054322404b8c1a)))) (q (q (q (w 0x12c19482db009f 0x18f4158863b0be6 0x97c12e825b0046 0x12c028804e8047) (w 0x188c2f986ab0c7a 0x183412e825b006e 0x8e01185b30256 0xfda025c1c70c65)) (q (w 0x103c154823b081a 0x47a027c19f055e 0x7f40fc405d80ba 0x12c301407d8546) (w 0x954110812e8097 0x28c19981b28113 0x160430587cb0c4e 0x266051860b0f96))) (q (q (w 0x115419381630381 0x4942e9822d0c52 0x15403480650112 0x47406c86310752) (w 0xeec2f880dd0836 0x182c3e5862704f2 0x26604c809b006e 0x26405fc4150c65)) (q (w 0xbbc0e040998be2 0x3cc45a862902c6 0x18c41d487a50112 0x37420d874701b2) (w 0x15fc31782790132 0x189c2f8803700ee 0x1eda03bc60b0f96 0x18a414482790542))))) (q (q (q (q (w 0x3cc31883a90c5e 0x106c2bf811d01b2 0x189c2f8803701ba 0x1e9444f860b0f96) (w 0x215c10c80bb067a 0x182c2f8807702b6 0x374087812480ef 0x2fa044c5f10c16)) (q (w 0x26c20f862f0362 0x218408e82450852 0x182c31b87cb0c4e 0xb242e940998be2) (w 0x2640348065022a 0x18dc30585f101ba 0x28c0f8822a8133 0x1dc04c40bb8422))) (q (q (w 0x9203bc0890072 0xe6c1cb82dd04e2 0xd5c41384f10a16 0x18bc03b8121006e) (w 0x1c4061813a804b 0x12dc07280590142 0x128c000811f096a 0x15404d8013006a)) (q (w 0x3ec0d9805105e6 0x18a42a9804b0502 0x182c01b8279004a 0x18bc03b81210ba2) (w 0x3cc00340018046 0x76c107802f058a 0x63400b82bf04d6 0x182c01b82cd017a)))) (q (q (q (w 0x22c02b40078be2 0x174c2c082dd0d8e 0x47c384857300aa 0xdc15f812500c2) (w 0x189c00081210be2 0x963058077000e 0x401280a90b01 0x9630580070c4e)) (q (w 0x87c054802b041d 0x9401c85810d8e 0x189c000833d0bbe 0x132a000c60b000e) (w 0x212413c80fb038a 0xdb431385810096 0x5c05184150db2 0x34c086810507a2))) (q (q (w 0xdc174824310ae 0xa9a003c60b0be2 0x98c1bc84df0ffa 0x20c0eb855b0952) (w 0x143401a807b0026 0xc1402881af0a16 0x9e416d80fb0502 0x237a012c023006e)) (q (w 0x1604012402b843e 0xd5c31c85d10c4e 0x19c24e40258072 0x17c4305801703d2) (w 0x15e01280be806b 0x17c40038039006a 0x17c2003c60b0056 0xeb4097403580ae)))))) (q (q (q (q (q (w 0x154c025828105ce 0x17c401b8627006a 0x1c19e860b0056 0x1dc090862f0002) (w 0x2f400b820e800f 0xe2003c60b000e 0x2dc07f80730042 0x9a401781fb01de)) (q (w 0x2f40c680170586 0x182c0008037059a 0xe4092811e8043 0x1940b784150566) (w 0x182c00081790f4a 0x103c1d4402f8be2 0x82401a81e50566 0x1dc090802f0152))) (q (q (w 0x5bc01080010c5e 0xea2017c60b0be2 0x80c01a81e50836 0x5bc010802f0146) (w 0x1dc09085f1000e 0x630580010c5e 0x18dc30580870be1 0x2e401340078002)) (q (w 0x8405d820e8043 0x182c0008637000e 0x12a000c5f1083e 0x91431384290362) (w 0x26c05480bd082a 0x182c0008167041e 0xda003c6370be2 0x4842c88637063e)))) (q (q (q (w 0x17c420f80990c5e 0x182c10e821b0426 0xbe305804b0002 0x92003c553000e) (w 0x2f420d833300fa 0x1c0158157041e 0x17c400081670c5e 0x154c017860b0096)) (q (w 0x9b2000c5f1083e 0x5b40cb806b0402 0xbac09981f305c2 0x401e888301e2) (w 0xfec29b8512800f 0x18242d6802d0242 0x107c30087010236 0x5ec021823f0baa))) (q (q (w 0x2040ad824f049a 0x1c006811705a6 0xf4441800301e2 0x8543b040078002) (w 0x157c2c6860709aa 0x1c041ae80a9005a 0x744300836d0b5a 0x18240bd80470196)) (q (w 0x220c0cb80630052 0x340aa800703c2 0xa2012c5f70002 0x1fa40cb8063110a) (w 0x340aa8025041a 0x33a012c41f0002 0x3c41008871032e 0x21fc0b685cb015e))))) (q (q (q (q (w 0x7cc0bc81eb041a 0x1c01281f70266 0x104402540078002 0x92003c007004b) (w 0xdb4120860106fa 0x1fbc2b781b50b5a 0x10c1bd80810196 0x18c36980290c12)) (q (w 0x5540cb811102e6 0x31410781491106 0x1f2c0c680050f7e 0x401b8007017a) (w 0xa54058829a800f 0x1b6c055813b069e 0x5540c18109020e 0x172c0ba83030102))) (q (q (w 0x1b4c00c801b06f6 0x83c1428111002a 0x1f2c0c680050f7e 0xdc1668325017a) (w 0x1c0200ac0070002 0x181a00cc00103a2 0xb7c247847d03fe 0x16c021856f0482)) (q (w 0xa1c0cf803700aa 0x103c025811f0002 0x17e417785410c02 0x542fb82790032) (w 0x407880370bfe 0xc003876903aa 0x6c00c80288037 0x6844424019802a)))) (q (q (q (w 0x148c27c81a30bf2 0x3ac30083a10786 0x60c00c809b0412 0x4001817502aa) (w 0x17fc00a85f704f2 0xe0b18037000e 0x90200cc7010001 0x66420382770936)) (q (w 0x93c17785410c02 0x75400c80290bf2 0x172c106886d003e 0xdc0b180030fd2) (w 0x17fc00a85f70002 0x843034003800e 0x4001803f041e 0x41c3b94003800e))) (q (q (w 0x1240f6811b06d2 0x1bc17083a90082 0x2bc0aa80f102c2 0x7ac14281950b96) (w 0xe00180070002 0x400180b3012d 0x40228003800e 0x44568002802b)) (q (w 0xc00082830037 0x1e9200fc0150412 0xc28b801f01e2 0x1e4025401f8002) (w 0x15f42eb84d1082a 0x145c00380f1085a 0x5405c809b0006 0x8600f8001007e))))))))) (q (q (q (q (q (q (w 0x6c0cd8027001d 0x400f803f0042 0x5405c8003000e 0x68c38c80b48007) (w 0x1e04383841b010a 0xdc166809b0172 0x3d40788003002e 0x27402f40078002)) (q (w 0x125c21980130066 0x8a416a87d1065e 0x140427487410d66 0xbbc15083a10a06) (w 0x4f42c58509016a 0x3b407882cd0e0e 0x8c01b82790002 0x10cc01982b8801f))) (q (q (w 0xe843e8849705aa 0xbbc01b82790542 0x5c21b40138046 0x4a00ac0030146) (w 0x140427487410452 0x704149813f0a06 0xbbc01b82790542 0x6e091860e8027)) (q (w 0x4c2cf85bf002a 0x3c00880e301b2 0xc05180010836 0xa841b885be8027) (w 0x13cc27f835f06b6 0x36417780130346 0xdc000841b01c6 0xa641fe82c08027)))) (q (q (q (w 0x53402682a50576 0x59426384a104ca 0x244049808f0516 0x31c1e183bd02fa) (w 0x13a429087410192 0x13ec27b86b30972 0xdc13c83bb11f2 0x166200ac0230742)) (q (w 0x3d400180a30682 0x1a9c264401f8002 0xe6c3c6850b054a 0xe842ee8011006e) (w 0x1612010c0230ce6 0x8401b82cd082a 0x19cc00f8015013a 0x19b42dc85990a36))) (q (q (w 0x3c00880130bba 0xc05182130836 0x9e400080e301ea 0x4cc04f400f806e) (w 0x1e0008007001e 0x181c02583450781 0x3343f98889036e 0x2140b1817f0752)) (q (w 0x9e41dd801702e2 0xc051858d006e 0x1632007c0010052 0x4600180a30036) (w 0xc0518017102d 0x16b400780110027 0x36400387e90bf2 0x407180f501e2))))) (q (q (q (q (w 0x16b4009801a800f 0xc051858d0bf2 0x407180f501b2 0xa8409187a6801f) (w 0x1a1c2ce86710b7a 0x28c01b841b083e 0x38c07a80d90006 0x107c47640118002)) (q (w 0xc051800f0022 0x5cc2ff400f800e 0x52c3c08171013e 0x1c0078133010a) (w 0x3d40788003002e 0x21da003c00101da 0x70c036822b0396 0x764119822f1166))) (q (q (w 0x19ac20a811d013e 0x5bc018841b02e2 0x1b742be865d00d2 0x3b407180070bee) (w 0x5c00080f101ea 0x35c003c0030146 0x1c2c29e846a801f 0x5c2fb800f0002)) (q (w 0x8140d640118006 0x1c00080110166 0xc00b85f7001e 0x4403288bc8023) (w 0x5c00085f7001e 0x1c11e40158006 0x400880650a7e 0xc00b85f7001e)))) (q (q (q (w 0x6c0dd80148037 0xc00b85f70022 0xdc15082568023 0x3c4778146802b) (w 0x73a00dc0010336 0x7e003811f0172 0xe7c13781a50b59 0x5c04280290bf2)) (q (w 0x407586010006 0xd1400f800d0a22 0x124005821d0c0e 0x1fa41028121032e) (w 0x47c08d854f0136 0x4400380170002 0xc051858d0322 0x1cec025400b8036))) (q (q (w 0xb3412c840f09e2 0x440018213006e 0x3ec01b401f8bfe 0x103c02540218242) (w 0x9e400381190042 0x8601b80110bfe 0x5440f80ad0bf1 0x5c16686010742)) (q (w 0x29c02a81910006 0x6c00580410fd2 0x4413c80070002 0x8743034015806e) (w 0x66401087cf068a 0x4400085ff002a 0x15400180a30b1a 0x6c00580410fd2)))))) (q (q (q (q (q (w 0x1b6423b82d8802b 0x2b40a38029003a 0x3440f88c10332 0xc00b8037059a) (w 0x2c02087e9014e 0x2e00380010036 0x4005854f0029 0x15ba005c0070006)) (q (w 0x154090805d02d6 0x5ec38081190a7e 0x8743038345003e 0x163417080170f9e) (w 0x442ff82790146 0x8f4102854f006e 0xc00080070016 0x13b43a687e4802b))) (q (q (w 0x48429f82d500ba 0xa4027829d00aa 0x93c120811f0232 0x8fc00a81b5081e) (w 0x84c11e823b040a 0x2c17081430006 0x17fc13c80070002 0xb1a00ac0370022)) (q (w 0xb3405685f90026 0xc00b8001006e 0x47c3008011000e 0x207c003800105c2) (w 0x542ff80010016 0x4e11e80008023 0xadc01484170159 0x814008800d023e)))) (q (q (q (w 0xdc166801303c2 0x1c00582e1002e 0x14fa006c0010006 0xc11e82050e16) (w 0x3c00380010016 0x3c074400b801a 0xc00582070406 0x8e2006c0070002)) (q (w 0x5fc00380010282 0x34001800b0406 0x1e0c0d48074801f 0x34009800f0052) (w 0xc003800b0406 0xd040d940038002 0x18441eb80610136 0x105430d80f5000a))) (q (q (w 0x17bc000841f0c2e 0x26c04640078006 0x15414e8019095a 0x1c4c2788273059e) (w 0x186c16f82970a62 0x107c30b8279082a 0x42f780050c22 0x163a005c0370006)) (q (w 0xc1838139000e 0xec02a889a800f 0x90c1e880a5056a 0xb3419e86f30906) (w 0x107c30b827901ea 0x72401b80050c22 0x15c400583fb0c42 0x420a861b000e))))) (q (q (q (q (w 0x28c2f7841b0c32 0x26c00c400d8006 0x3407d81b300aa 0x9e420a861b07ae) (w 0x14308841f0c2e 0xdc00180010bde 0x1c040298216801b 0x3d401b82cd0e16)) (q (w 0xc2f780010836 0x254128813a801f 0x30403c82b50c3e 0x163c007809b0012) (w 0xfe41fd8621001a 0x185c00385710016 0x105430c861b083e 0xdc16680f50836))) (q (q (w 0x17bc0028611060e 0x1bca003c0030002 0x400185ef000a 0x185c13c80508013) (w 0x186430d841f0542 0xf5c01b841b082a 0x184c2f780050c22 0x2e0018001000e)) (q (w 0x28c23f40098012 0xd040c3858f0892 0x185c2d282e305b6 0x186430d83ad083e) (w 0x184401b841b082a 0x1fc30985ef000a 0x240008003000e 0xb067a)))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h48 h55 h59 h61 h79 h95 h96 h97 h111 h112 h119 h123 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872382 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1332 82),Z2768,(R Z4029 u23 23)⟩,⟨(R u65 Z443 65),Z1789,(R Z3121 u123 123),Z4146⟩,⟨Z699,Z2106,Z3737,Z699⟩,⟨(R u82 Z999 82),Z2362,Z3914,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1440,(R u127 (R u119 Z2852 119) 127),(R Z4049 u27 27)⟩,⟨(R (R Z533 u15 15) u27 27),Z1866,Z3319,Z4167⟩,⟨Z777,(R u98 Z2161 98),Z3789,Z777⟩,⟨Z1071,Z2499,Z3936,Z1071⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1515 32),(R (R Z2959 u123 123) u125 125),Z4091⟩,⟨Z562,Z1929,Z3489,Z562⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2230 48),Z3835,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u119 Z1174 119),(R (R Z2619 u55 55) u59 59),Z3957,(R u119 Z1174 119)⟩⟩,⟨⟨(R u79 Z334 79),(R u34 (R u1 Z1669 1) 34),Z3013,Z4118⟩,⟨(R u79 Z646 79),(R u48 Z2031 48),Z3674,(R u79 Z646 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2307,Z3878,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1273,Z2690,Z4005,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1381,Z2801,(R Z4033 u23 23)⟩,⟨(R u65 Z450 65),(R Z1795 u97 97),(R (R Z3199 u61 61) u64 64),Z4154⟩,⟨Z716,(R Z2114 u97 97),Z3756,Z716⟩,⟨(R u82 Z1010 82),Z2374,Z3918,(R u82 Z1010 82)⟩⟩,⟨⟨Z173,(R Z1445 u96 96),(R (R Z2881 u55 55) u64 64),(R Z4055 u29 29)⟩,⟨(R u79 Z544 79),Z1886,Z3327,(R u79 Z544 79)⟩,⟨(R u48 Z792 48),(R (R Z2191 u47 47) u59 59),Z3803,(R u48 Z792 48)⟩,⟨(R u82 Z1107 82),(R Z2537 u97 97),Z3941,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1532,Z2965,Z4101⟩,⟨Z590,(R u98 Z1949 98),Z3505,Z590⟩,⟨(R u82 (R u65 Z864 65) 82),Z2252,Z3854,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u32 Z1202 32),(R u119 Z2632 119),(R Z3981 u23 23),(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1736 98),Z3071,Z4122⟩,⟨Z652,Z2065,Z3684,Z652⟩,⟨Z949,(R (R Z2326 u111 111) u125 125),Z3896,Z949⟩,⟨Z1282,Z2696,Z4012,Z1282⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1393 u95 95) u123 123),(R u127 (R u119 Z2837 119) 127),(R Z4039 u27 27)⟩,⟨Z471,(R u98 Z1828 98),Z3222,Z4158⟩,⟨(R u79 Z752 79),(R u98 Z2145 98),Z3761,(R u79 Z752 79)⟩,⟨Z1023,(R Z2378 u112 112),(R Z3924 u29 29),Z1023⟩⟩,⟨⟨(R u1 Z205 1),Z1481,Z2912,(R Z4060 u29 29)⟩,⟨Z548,(R Z1899 u97 97),Z3339,Z548⟩,⟨(R u48 (R u32 Z796 32) 48),Z2200,Z3826,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2561 18) 34),(R Z3945 u29 29),(R u82 Z1115 82)⟩⟩,⟨⟨Z281,Z1536,Z2978,Z4108⟩,⟨Z611,(R (R Z1982 u47 47) u55 55),Z3613,Z611⟩,⟨(R u82 Z902 82),Z2259,Z3861,(R u82 Z902 82)⟩,⟨Z1227,Z2647,(R Z3985 u29 29),Z1227⟩⟩,⟨⟨Z353,(R u98 Z1742 98),(R (R Z3094 u59 59) u64 64),Z4127⟩,⟨(R u79 Z658 79),Z2077,Z3716,(R u79 Z658 79)⟩,⟨Z961,(R u48 Z2333 48),(R Z3901 u27 27),Z961⟩,⟨(R u82 Z1316 82),(R u119 Z2730 119),(R (R Z4018 u23 23) u29 29),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1424,(R u127 (R u119 Z2846 119) 127),(R Z4045 u27 27)⟩,⟨(R Z511 u66 66),(R u98 Z1841 98),(R (R Z3226 u125 125) u128 128),Z4163⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z2154 98),Z3774,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨Z1058,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3930,Z1058⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1496 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),(R Z4064 u29 29)⟩,⟨(R u79 Z555 79),(R u34 Z1906 34),Z3439,(R u79 Z555 79)⟩,⟨(R u79 Z808 79),(R (R Z2221 u111 111) u123 123),Z3830,(R u79 Z808 79)⟩,⟨(R u119 Z1159 119),(R u98 (R u82 Z2587 82) 98),Z3951,(R u119 Z1159 119)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R (R u32 Z1632 32) u64 64),Z2997,Z4112⟩,⟨Z618,(R u48 Z2016 48),Z3632,Z618⟩,⟨(R u82 Z909 82),(R (R Z2297 u47 47) u61 61),Z3873,(R u82 Z909 82)⟩,⟨Z1262,Z2673,Z3994,Z1262⟩⟩,⟨⟨(R u1 Z420 1),Z1763,Z3113,Z4131⟩,⟨Z664,Z2091,Z3722,Z664⟩,⟨(R u18 Z974 18),(R u48 Z2341 48),Z3907,(R u18 Z974 18)⟩,⟨(R u82 Z1325 82),Z2753,(R Z4024 u23 23),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1369,Z2781,(R Z4030 u23 23)⟩,⟨(R u65 Z446 65),Z1790,(R (R Z3122 u123 123) u128 128),Z4148⟩,⟨Z701,Z2109,Z3738,Z701⟩,⟨(R u82 Z1000 82),Z2363,Z3915,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1441 u96 96),(R u119 Z2855 119),(R Z4051 u29 29)⟩,⟨(R u79 Z539 79),Z1867,Z3321,(R u79 Z539 79)⟩,⟨(R u32 Z789 32),(R u98 Z2163 98),Z3791,(R u32 Z789 32)⟩,⟨Z1072,Z2511,Z3937,Z1072⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1516 32),(R (R Z2960 u123 123) u125 125),Z4093⟩,⟨Z565,(R u98 Z1936 98),Z3495,Z565⟩,⟨(R u18 (R u1 Z840 1) 18),Z2232,Z3837,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1176 u95 95),(R (R Z2620 u55 55) u59 59),Z3958,(R Z1176 u95 95)⟩⟩,⟨⟨(R u79 Z335 79),(R u34 Z1723 34),Z3015,Z4119⟩,⟨(R u79 Z647 79),Z2047,Z3680,(R u79 Z647 79)⟩,⟨Z917,Z2309,Z3879,Z917⟩,⟨Z1274,Z2691,Z4006,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1389 u95 95) u123 123),Z2802,(R (R Z4034 u27 27) u29 29)⟩,⟨(R u65 Z452 65),(R u34 Z1815 34),(R (R Z3200 u61 61) u64 64),Z4155⟩,⟨Z718,(R Z2115 u97 97),Z3758,Z718⟩,⟨(R u82 Z1011 82),Z2375,Z3921,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1446 u96 96),(R (R Z2883 u55 55) u64 64),(R Z4057 u29 29)⟩,⟨(R u79 Z545 79),Z1887,Z3328,(R u79 Z545 79)⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z2193 u47 47) u59 59),Z3806,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u82 Z1108 82),(R Z2538 u97 97),Z3942,(R u82 Z1108 82)⟩⟩,⟨⟨Z244,Z1533,Z2966,Z4103⟩,⟨Z594,Z1955,Z3553,Z594⟩,⟨(R u82 (R u65 Z866 65) 82),Z2253,Z3858,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1211,(R u119 Z2633 119),(R Z3982 u23 23),Z1211⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1737 98),Z3085,Z4123⟩,⟨Z654,Z2070,Z3686,Z654⟩,⟨Z951,(R (R Z2328 u111 111) u125 125),Z3898,Z951⟩,⟨Z1285,(R (R Z2721 u55 55) u61 61),Z4014,Z1285⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1394,(R u127 (R u119 Z2840 119) 127),(R Z4040 u27 27)⟩,⟨Z472,(R u98 Z1829 98),Z3223,Z4159⟩,⟨(R u79 Z755 79),(R u98 Z2148 98),Z3762,(R u79 Z755 79)⟩,⟨Z1051,(R Z2379 u112 112),Z3926,Z1051⟩⟩,⟨⟨(R u1 Z206 1),Z1490,(R (R Z2933 u59 59) u61 61),(R Z4061 u29 29)⟩,⟨(R u79 Z550 79),(R Z1900 u97 97),Z3341,(R u79 Z550 79)⟩,⟨(R u48 (R u32 Z797 32) 48),Z2205,Z3827,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u82 Z1119 82),(R u98 (R u82 Z2577 82) 98),Z3947,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1552 u96 96),Z2992,Z4109⟩,⟨Z614,(R (R Z1983 u47 47) u55 55),Z3615,Z614⟩,⟨(R u82 Z903 82),(R Z2271 u112 112),Z3863,(R u82 Z903 82)⟩,⟨(R Z1234 u96 96),Z2652,(R Z3986 u29 29),(R Z1234 u96 96)⟩⟩,⟨⟨Z400,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3096 u59 59) u64 64),Z4128⟩,⟨(R u79 Z659 79),Z2080,Z3718,(R u79 Z659 79)⟩,⟨Z963,Z2335,(R Z3902 u29 29),Z963⟩,⟨(R u82 Z1319 82),Z2733,(R Z4020 u23 23),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1428,(R u127 (R u119 Z2847 119) 127),(R Z4046 u27 27)⟩,⟨Z512,Z1850,(R (R Z3227 u125 125) u128 128),Z4164⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z2157 98),Z3784,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨Z1063,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3933,Z1063⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1497 u95 95) u125 125),Z2946,Z4079⟩,⟨(R u79 Z556 79),(R u34 Z1910 34),Z3445,(R u79 Z556 79)⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2222 u111 111) u123 123),Z3831,(R (R Z829 u96 96) u112 112)⟩,⟨Z1167,Z2594,Z3954,Z1167⟩⟩,⟨⟨(R u79 Z328 79),(R u34 (R u1 Z1663 1) 34),Z2998,Z4113⟩,⟨Z625,(R u48 Z2019 48),Z3633,Z625⟩,⟨(R u82 Z910 82),(R (R Z2299 u47 47) u61 61),Z3874,(R u82 Z910 82)⟩,⟨Z1264,Z2678,Z3996,Z1264⟩⟩,⟨⟨(R u1 Z421 1),Z1765,(R (R Z3118 u123 123) u128 128),Z4132⟩,⟨Z669,Z2093,Z3724,Z669⟩,⟨(R u18 Z983 18),(R u48 Z2342 48),Z3908,(R u18 Z983 18)⟩,⟨(R u82 Z1328 82),Z2755,(R Z4026 u23 23),(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1370,Z2787,(R Z4031 u23 23)⟩,⟨(R u65 Z447 65),Z1792,Z3177,Z4150⟩,⟨Z707,(R Z2111 u97 97),Z3739,Z707⟩,⟨(R u82 Z1007 82),Z2364,Z3916,(R u82 Z1007 82)⟩⟩,⟨⟨Z139,(R Z1442 u96 96),Z2859,(R Z4053 u29 29)⟩,⟨Z541,Z1868,Z3323,Z541⟩,⟨(R u48 Z790 48),Z2170,Z3799,(R u48 Z790 48)⟩,⟨Z1074,Z2512,Z3938,Z1074⟩⟩,⟨⟨(R u65 Z237 65),Z1519,(R (R Z2961 u123 123) u125 125),Z4095⟩,⟨Z569,(R u98 Z1937 98),Z3496,Z569⟩,⟨(R u82 (R u65 Z859 65) 82),Z2233,Z3840,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,Z2623,Z3959,Z1182⟩⟩,⟨⟨(R u79 Z340 79),(R u34 (R Z1729 u2 2) 34),Z3016,Z4120⟩,⟨(R u79 Z648 79),(R Z2062 u112 112),Z3682,(R u79 Z648 79)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z2323 u111 111) u125 125),Z3881,(R (R Z938 u23 23) u27 27)⟩,⟨Z1277,Z2693,Z4008,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1390 u95 95) u123 123),Z2805,(R Z4036 u27 27)⟩,⟨Z455,(R u98 Z1826 98),(R (R Z3201 u61 61) u64 64),Z4156⟩,⟨Z722,(R Z2116 u97 97),Z3759,Z722⟩,⟨(R u82 Z1012 82),(R Z2376 u112 112),(R Z3922 u23 23),(R u82 Z1012 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1478,(R (R Z2884 u55 55) u64 64),(R Z4058 u29 29)⟩,⟨Z546,Z1893,Z3333,Z546⟩,⟨(R u32 Z794 32),(R (R Z2195 u47 47) u59 59),Z3808,(R u32 Z794 32)⟩,⟨(R u82 Z1109 82),(R Z2539 u97 97),(R Z3943 u23 23),(R u82 Z1109 82)⟩⟩,⟨⟨Z255,Z1534,Z2971,Z4104⟩,⟨Z597,Z1958,Z3559,Z597⟩,⟨(R u18 (R Z900 u2 2) 18),Z2257,Z3859,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1214,Z2636,(R Z3983 u27 27),Z1214⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1739 98),(R (R Z3092 u59 59) u64 64),Z4125⟩,⟨(R u79 Z656 79),Z2074,Z3688,(R u79 Z656 79)⟩,⟨Z952,Z2329,Z3899,Z952⟩,⟨Z1286,(R (R Z2726 u55 55) u61 61),Z4016,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1413 32),(R u127 (R u119 Z2841 119) 127),(R Z4043 u27 27)⟩,⟨(R Z509 u66 66),(R u98 Z1836 98),(R (R Z3224 u125 125) u128 128),Z4161⟩,⟨(R u79 Z761 79),(R u98 Z2151 98),Z3763,(R u79 Z761 79)⟩,⟨Z1053,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3928,Z1053⟩⟩,⟨⟨(R u1 Z207 1),(R Z1494 u95 95),(R (R Z2934 u59 59) u61 61),(R Z4062 u29 29)⟩,⟨(R u79 Z551 79),(R Z1901 u97 97),Z3385,(R u79 Z551 79)⟩,⟨(R u79 Z804 79),(R (R Z2217 u111 111) u123 123),Z3828,(R u79 Z804 79)⟩,⟨(R u82 Z1120 82),(R u98 (R u82 Z2583 82) 98),Z3949,(R u82 Z1120 82)⟩⟩,⟨⟨Z300,(R u32 (R u31 Z1607 31) 32),Z2994,Z4110⟩,⟨Z615,(R (R Z1984 u47 47) u55 55),Z3619,Z615⟩,⟨(R u82 Z906 82),(R Z2275 u112 112),Z3866,(R u82 Z906 82)⟩,⟨Z1235,Z2664,Z3991,Z1235⟩⟩,⟨⟨Z402,Z1746,Z3111,Z4129⟩,⟨(R u79 Z660 79),Z2083,Z3719,(R u79 Z660 79)⟩,⟨Z966,Z2337,Z3904,Z966⟩,⟨(R u82 Z1322 82),(R u119 Z2739 119),(R Z4022 u23 23),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1429,(R u127 (R u119 Z2849 119) 127),(R Z4047 u27 27)⟩,⟨Z516,Z1852,(R Z3229 u128 128),Z4165⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z2158 98),Z3786,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1064,(R (R u48 Z2461 48) u64 64),Z3934,Z1064⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1499 u95 95) u125 125),Z2948,Z4081⟩,⟨(R u79 Z557 79),(R u34 Z1916 34),Z3458,(R u79 Z557 79)⟩,⟨Z830,Z2223,Z3832,Z830⟩,⟨(R u119 Z1168 119),(R (R Z2615 u55 55) u59 59),Z3955,(R u119 Z1168 119)⟩⟩,⟨⟨(R u79 Z331 79),(R u34 (R u1 Z1666 1) 34),Z3003,Z4114⟩,⟨(R (R Z639 u15 15) u29 29),(R u48 Z2020 48),Z3639,(R (R Z639 u15 15) u29 29)⟩,⟨(R u82 Z912 82),(R (R Z2300 u47 47) u61 61),Z3875,(R u82 Z912 82)⟩,⟨Z1265,Z2681,Z3997,Z1265⟩⟩,⟨⟨(R u1 Z424 1),Z1780,(R (R Z3119 u123 123) u128 128),Z4142⟩,⟨Z671,Z2102,Z3733,Z671⟩,⟨(R u18 Z986 18),(R u48 Z2345 48),Z3912,(R u18 Z986 18)⟩,⟨(R u82 Z1329 82),Z2763,(R Z4027 u23 23),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1375,Z2788,(R Z4032 u23 23)⟩,⟨(R u65 Z449 65),(R Z1794 u97 97),(R (R Z3198 u61 61) u64 64),Z4153⟩,⟨Z713,(R Z2112 u97 97),Z3741,Z713⟩,⟨(R u82 Z1009 82),Z2365,Z3917,(R u82 Z1009 82)⟩⟩,⟨⟨Z141,(R Z1443 u96 96),(R (R Z2880 u55 55) u64 64),(R Z4054 u29 29)⟩,⟨(R u79 Z543 79),Z1877,Z3325,(R u79 Z543 79)⟩,⟨(R u32 Z791 32),Z2174,Z3801,(R u32 Z791 32)⟩,⟨Z1076,Z2525,Z3939,Z1076⟩⟩,⟨⟨(R u65 Z238 65),Z1520,(R (R Z2964 u123 123) u125 125),Z4099⟩,⟨Z588,(R u98 Z1948 98),Z3500,Z588⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2242 48),Z3841,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u32 Z1200 32),(R u119 Z2626 119),Z3960,(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1735 98),Z3017,Z4121⟩,⟨Z650,Z2064,Z3683,Z650⟩,⟨Z948,(R (R Z2325 u111 111) u125 125),Z3895,Z948⟩,⟨Z1280,Z2694,Z4010,Z1280⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1392 u95 95) u123 123),(R u127 (R u119 Z2834 119) 127),(R Z4038 u27 27)⟩,⟨Z460,(R u98 Z1827 98),Z3221,Z4157⟩,⟨(R u79 Z751 79),(R u34 Z2125 34),Z3760,(R u79 Z751 79)⟩,⟨Z1021,(R Z2377 u112 112),(R Z3923 u27 27),Z1021⟩⟩,⟨⟨(R Z193 u66 66),Z1479,(R u119 Z2891 119),(R Z4059 u29 29)⟩,⟨Z547,Z1898,Z3335,Z547⟩,⟨(R u48 Z795 48),(R (R Z2196 u47 47) u59 59),Z3823,(R u48 Z795 48)⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2551 18) 34),(R Z3944 u27 27),(R u82 Z1113 82)⟩⟩,⟨⟨Z276,Z1535,Z2972,Z4107⟩,⟨Z610,(R (R Z1979 u47 47) u55 55),Z3560,Z610⟩,⟨(R u82 Z901 82),Z2258,Z3860,(R u82 Z901 82)⟩,⟨Z1224,(R Z2644 u123 123),(R Z3984 u27 27),Z1224⟩⟩,⟨⟨Z349,(R u98 Z1740 98),(R (R Z3093 u59 59) u64 64),Z4126⟩,⟨(R u79 Z657 79),Z2076,Z3706,(R u79 Z657 79)⟩,⟨Z960,(R u48 Z2332 48),(R Z3900 u23 23),Z960⟩,⟨(R u18 Z1297 18),(R u119 Z2729 119),(R (R Z4017 u23 23) u27 27),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1423,(R u127 (R u119 Z2843 119) 127),(R Z4044 u27 27)⟩,⟨(R Z510 u66 66),(R u98 Z1839 98),(R (R Z3225 u125 125) u128 128),Z4162⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z2152 98),Z3764,(R (R u79 Z771 79) u95 95)⟩,⟨Z1057,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3929,Z1057⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1495 u95 95) u125 125),(R (R Z2935 u59 59) u61 61),(R Z4063 u29 29)⟩,⟨Z554,(R Z1904 u97 97),Z3427,Z554⟩,⟨(R u79 Z805 79),(R (R Z2219 u111 111) u123 123),Z3829,(R u79 Z805 79)⟩,⟨(R u82 Z1121 82),(R u98 (R u82 Z2586 82) 98),Z3950,(R u82 Z1121 82)⟩⟩,⟨⟨Z307,(R u32 (R u31 Z1608 31) 32),Z2995,Z4111⟩,⟨Z616,Z2011,Z3620,Z616⟩,⟨(R u82 Z907 82),Z2276,Z3868,(R u82 Z907 82)⟩,⟨(R (R Z1256 u27 27) u29 29),Z2665,Z3993,(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨(R u1 Z417 1),Z1752,Z3112,Z4130⟩,⟨Z663,Z2089,Z3721,Z663⟩,⟨Z967,Z2339,Z3906,Z967⟩,⟨(R u82 Z1323 82),(R Z2751 u125 125),(R Z4023 u23 23),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1430,(R u127 (R u119 Z2850 119) 127),(R Z4048 u27 27)⟩,⟨Z521,Z1854,Z3317,Z4166⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z2160 98),Z3787,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1069,Z2488,Z3935,Z1069⟩⟩,⟨⟨(R u65 Z231 65),Z1500,Z2958,Z4083⟩,⟨Z558,(R u34 Z1917 34),Z3488,Z558⟩,⟨(R u18 (R u1 Z833 1) 18),(R u48 Z2229 48),Z3833,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u119 Z1171 119),(R (R Z2616 u55 55) u59 59),Z3956,(R u119 Z1171 119)⟩⟩,⟨⟨Z332,(R u34 (R u1 Z1668 1) 34),Z3004,Z4117⟩,⟨(R u79 Z645 79),Z2021,Z3670,(R u79 Z645 79)⟩,⟨(R u82 Z914 82),(R (R Z2302 u47 47) u61 61),Z3876,(R u82 Z914 82)⟩,⟨Z1268,Z2682,Z3998,Z1268⟩⟩,⟨⟨(R u65 Z440 65),Z1781,(R (R Z3120 u123 123) u128 128),Z4144⟩,⟨Z694,Z2103,Z3735,Z694⟩,⟨(R u82 Z998 82),Z2361,Z3913,(R u82 Z998 82)⟩,⟨(R u82 Z1331 82),Z2767,(R Z4028 u23 23),(R u82 Z1331 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
