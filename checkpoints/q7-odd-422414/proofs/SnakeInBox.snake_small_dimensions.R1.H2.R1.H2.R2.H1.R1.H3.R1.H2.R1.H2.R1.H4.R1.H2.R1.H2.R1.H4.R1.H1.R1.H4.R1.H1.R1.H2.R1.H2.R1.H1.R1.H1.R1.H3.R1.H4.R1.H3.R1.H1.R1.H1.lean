import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 15704342629) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 1360112928808026126) (lf 16443449557) (lf 3359023)) (node (lf 7674638256168252850312) (lf 101717107957927) (lf 778319) (lf 3408225)) (node (lf 102815008792731) (lf 1876169) (lf 13355992207901063725098) (lf 9664225296)) (node (lf 56628540203047) (lf 14832771277) (lf 8255135803) (lf 113261375242286))) (node (node (lf 11342651529) (lf 4362477615) (lf 118761685926038) (lf 3359035)) (node (lf 117108525703317) (lf 33539064487963) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 121506840682651) (lf 14430052551) (lf 15906480301) (lf 117657945423896)) (node (lf 7046832169) (lf 114363102445710) (lf 3219847) (lf 126456051843126))) (node (node (lf 112161730035853) (lf 63225878470707) (lf 50033349713947) (lf 3227973)) (node (lf 118208171548823) (lf 103366643826858) (lf 1612345848116297798) (lf 3473779)) (node (lf 88521357615255) (lf 14564335817) (lf 67627683438643) (lf 15369207836)) (node (lf 58827026554891) (lf 114912791199944) (lf 3522833) (lf 14630469696))) (node (node (lf 113811198713999) (lf 7852171285) (lf 6241869909) (lf 3162451)) (node (lf 7969822190145161576596) (lf 12685058205) (lf 860201) (lf 3342715)) (node (lf 319523) (lf 129206509478091) (lf 7852679221) (lf 128653464518686)) (node (lf 7315365933) (lf 1089990970954121427) (lf 3490079) (lf 126457662455886)))) (node (node (node (node (lf 1630345) (lf 128658296356966) (lf 1630345) (lf 1630345)) (lf 792729753094504590) (lf 9003002018649834406036) (lf 3506479)) (node (lf 5570207763) (lf 101167352135846) (lf 6376087583) (lf 3514795)) (node (lf 102265185861787) (lf 125358554317000) (lf 130307900137643) (lf 9664503824)) (node (lf 11745435815) (lf 8707854109071898132620) (lf 2007229) (lf 15369355310))) (node (node (lf 1812062219) (lf 4362477609) (lf 119311441666201) (lf 3522875)) (node (lf 1237015) (lf 32439015923739) (lf 133056612303075) (lf 3178861)) (node (lf 103914386186381) (lf 15503843527) (lf 7315529777) (lf 128653061865496)) (node (lf 15637749927) (lf 5436465229) (lf 3293443) (lf 12482797626))) (node (node (lf 43432789811215) (lf 102816619602099) (lf 104576584825608357357961242) (lf 3162439)) (node (lf 12282224791) (lf 102816283967642) (lf 127008828350631) (lf 3342709)) (node (lf 720663361889681550) (lf 15638012041) (lf 13651140117479000129586) (lf 10603487262)) (node (lf 129204361732267) (lf 63227757764691) (lf 3326229) (lf 15704342592))) (node (node (lf 113811198828687) (lf 16443154611) (lf 6241755165) (lf 3408215)) (node (lf 1269787) (lf 21475369020) (lf 128108407095464) (lf 3408255)) (node (lf 434221) (lf 128656686547147) (lf 16443416757) (lf 12482723875)) (node (lf 15906218155) (lf 133055538446547) (lf 3227941) (lf 14362124374)))) (node (node (node (lf 1368215) (lf 96768768655502) (lf 1540282755446259734) (lf 3309875)) (node (lf 3422773267) (lf 100617260679318) (lf 193520355475536) (lf 3228003)) (node (lf 33537051025429) (lf 56630687948871) (lf 129758144315562) (lf 133050571571216)) (node (lf 15503532199) (lf 12322848423588720623686) (lf 16443613405) (lf 102266795671606))) (node (node (lf 5033385995) (lf 97318457409704) (lf 119311240331416) (lf 3408193)) (node (lf 47830836387863) (lf 11585104750433446281258) (lf 958565) (lf 3441009)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 202317387923504) (lf 100066027552796)) (node (lf 12416524425) (lf 5436465169) (lf 3482023) (lf 12483076154))) (node (node (lf 43433863667727) (lf 102266796671155) (lf 121510733439131) (lf 3293515)) (node (lf 963870386419859607) (lf 35738222026781) (lf 1044962122311188646) (lf 3449251)) (node (lf 87421510402190) (lf 43435877294091) (lf 134706483585203) (lf 10603724830)) (node (lf 128654538801323) (lf 50033618214931) (lf 3522841) (lf 14630469699))) (node (node (lf 97317584773261) (lf 16443220149) (lf 14832853197) (lf 3539287)) (node (lf 50029859676187) (lf 614467) (lf 67627280851019) (lf 3539327)) (node (lf 1876137) (lf 7315497035) (lf 3080308) (lf 14630469667)) (node (lf 15906349229) (lf 7852499029) (lf 3162407) (lf 133055269191766)))) (node (node (node (lf 1188989886728896521) (lf 3288719405) (lf 119311441649815) (lf 3424567)) (node (lf 46731190542357) (lf 101717040857240) (lf 1859683) (lf 3424615)) (node (lf 51131384569883) (lf 118211393167559) (lf 13429720636300764741676) (lf 100065759117336)) (node (lf 15503646887) (lf 114912858300615) (lf 25636585566) (lf 117659958689846))) (node (node (lf 42333143932939) (lf 1466419) (lf 51133398278171) (lf 3522881)) (node (lf 47832446984211) (lf 103916399648939) (lf 2007269) (lf 3539313)) (node (lf 1288081172555055126) (lf 14027399367) (lf 67627817787475) (lf 113260167282716)) (node (lf 1400875) (lf 5436416017) (lf 3211529) (lf 133053390143546))) (node (node (lf 11745239183) (lf 4094074931) (lf 120960977617050) (lf 3440975)) (node (lf 119307817394313) (lf 12685107381) (lf 860263) (lf 3162491)) (node (lf 88521223381137) (lf 99739700883462732043010058) (lf 134156727763122) (lf 119857371365406)) (node (lf 4094009387) (lf 120410953392339) (lf 3359007) (lf 117661569302606))) (node (node (lf 6493974569610265067656) (lf 170427993702438) (lf 14832738461) (lf 3490139)) (node (lf 50031738740763) (lf 696397) (lf 67627146567723) (lf 95667175669776)) (node (lf 125356406571176) (lf 14027432139) (lf 8255332443) (lf 100067235512366)) (node (lf 25841409253391) (lf 14832804051) (lf 3162411) (lf 128657491050586))))) (node (node (node (node (node (lf 1171593) (lf 15705350250) (lf 1171593) (lf 1171593)) (lf 97318524510375) (lf 14564368533) (lf 3408175)) (node (lf 7674638256168252833928) (lf 101717107859607) (lf 778271) (lf 3440993)) (node (lf 120407194837147) (lf 1745101) (lf 13355992207350703931434) (lf 113259361976336)) (node (lf 10847144907794660253730) (lf 15906513101) (lf 13946292525157864652858) (lf 117659421818926))) (node (node (lf 13490135177) (lf 3288719377) (lf 118761685827734) (lf 3391803)) (node (lf 117110136348821) (lf 67624059232307) (lf 133606435250403) (lf 3391851)) (node (lf 86322065875085) (lf 15503794375) (lf 1067481769849749676) (lf 119856968712216)) (node (lf 7046766601) (lf 113813011087502) (lf 3227907) (lf 128655075131446))) (node (node (lf 1171471) (lf 63225610002451) (lf 67626072694811) (lf 3260741)) (node (lf 12282175639) (lf 103366643826842) (lf 1612345848116297766) (lf 3506547)) (node (lf 88521357615247) (lf 15638077641) (lf 67627683307571) (lf 126454307012636)) (node (lf 90067113590792198824411146) (lf 114912656949392) (lf 3178773) (lf 827456))) (node (node (lf 11745353871) (lf 12416622771) (lf 6241869901) (lf 3293523)) (node (lf 7969822186296669536392) (lf 12684992669) (lf 128108608430249) (lf 3416479)) (node (lf 352291) (lf 129207314784459) (lf 13724904574675183108148) (lf 133051511095326)) (node (lf 11879686315) (lf 119861130461395) (lf 3522847) (lf 128656685744206)))) (node (node (node (node (lf 1237135) (lf 133056342933606) (lf 1237135) (lf 1237135)) (lf 96768768688294) (lf 1761367) (lf 3522863)) (node (lf 1812127763) (lf 101167352135830) (lf 6376054863) (lf 3539297)) (node (lf 119857371906203) (lf 1630279) (lf 129207851638955) (lf 15369109520)) (node (lf 127005338443943) (lf 1695823) (lf 1941725) (lf 126455514972206))) (node (node (lf 2885804043) (lf 4362477585) (lf 119311374647496) (lf 3277117)) (node (lf 17044108140563) (lf 67623924949035) (lf 827491) (lf 3244397)) (node (lf 121506572230797) (lf 15503909063) (lf 7047094321) (lf 133051108442136)) (node (lf 12416589993) (lf 5436465225) (lf 3326211) (lf 113262180548666))) (node (node (lf 43433863553039) (lf 133602945179827) (lf 104576584825608357357895706) (lf 3211591)) (node (lf 14429708439) (lf 1548349) (lf 127558852821190) (lf 3252619)) (node (lf 87971601793174) (lf 8560262142083443769480) (lf 13651140116928103333938) (lf 95668115193886)) (node (lf 129205167038635) (lf 47834460741651) (lf 3375385) (lf 16241279040))) (node (node (lf 927837191354318991) (lf 12685090997) (lf 12839352759550854397980) (lf 3424599)) (node (lf 17044376608787) (lf 175926223011888) (lf 1925227) (lf 3441023)) (node (lf 10773348927599370633250) (lf 128657491853515) (lf 1103514964915290292) (lf 524323)) (node (lf 12685025453) (lf 1744981) (lf 3260709) (lf 15369683030)))) (node (node (node (lf 1630359) (lf 96218677297294) (lf 12617996332616565440534) (lf 3326259)) (node (lf 5570256915) (lf 101717107974297) (lf 23623090268) (lf 3309923)) (node (lf 51129237069845) (lf 12027664488512367419458) (lf 129207784521898) (lf 85772107743256)) (node (lf 12282355879) (lf 12322848423588720623630) (lf 16443613373) (lf 12214337590))) (node (node (lf 5033517067) (lf 97318457409680) (lf 1794139) (lf 3440961)) (node (lf 47832447000599) (lf 11585104750433446281242) (lf 1876195) (lf 3457393)) (node (lf 8117414157133615890572) (lf 7047094345) (lf 202317119488048) (lf 102265050841116)) (node (lf 15637881001) (lf 5436465169) (lf 3514795) (lf 15369453626))) (node (node (lf 9961593097067841052682) (lf 133053122248883) (lf 121510733373595) (lf 3342667)) (node (lf 1253401) (lf 35738221977629) (lf 127558852591782) (lf 3473785)) (node (lf 88521357631641) (lf 58829979639883) (lf 133605898215603) (lf 10603749406)) (node (lf 128655344107691) (lf 63227757748243) (lf 3244315) (lf 15435874371))) (node (node (lf 114909770817677) (lf 16443154581) (lf 121510733389981) (lf 3359067)) (node (lf 50031738724379) (lf 680003) (lf 67627280850987) (lf 85771570872336)) (node (lf 1482925) (lf 6241787981) (lf 3080296) (lf 15435874339)) (node (lf 8707709976289488486540) (lf 6241820693) (lf 3211559) (lf 14630559834)))) (node (node (node (lf 10268844169) (lf 35737416622121) (lf 118211661586583) (lf 3473719)) (node (lf 10182981059645284720658) (lf 101717040758936) (lf 63229100089443) (lf 3457383)) (node (lf 51131384569877) (lf 127007486189767) (lf 15906726093) (lf 102264782405656)) (node (lf 1384489) (lf 114363102478534) (lf 3162371) (lf 119858981978166))) (node (node (lf 95118293082253) (lf 32439284441139) (lf 67626206978123) (lf 3547567)) (node (lf 47832447049751) (lf 103916399648923) (lf 1892455) (lf 3359091)) (node (lf 1288081172555055118) (lf 14564270279) (lf 67627817787443) (lf 117658213859356)) (node (lf 58827026571307) (lf 663569) (lf 3211535) (lf 548928))) (node (node (lf 13892722831) (lf 7852171315) (lf 120960977551514) (lf 3457359)) (node (lf 119309428072601) (lf 103916399599773) (lf 7047274569) (lf 3187075)) (node (lf 88521290514584) (lf 99740291179273090748661770) (lf 133605831098546) (lf 10604027934)) (node (lf 7315234859) (lf 133605092925651) (lf 3408159) (lf 119860592590926))) (node (node (lf 7674566190327676371080) (lf 170427993702422) (lf 995415378645057692) (lf 3244381)) (node (lf 50031738707987) (lf 11953940565911115726914) (lf 67627146371115) (lf 100065222246416)) (node (lf 1368103) (lf 14832738507) (lf 8255332411) (lf 102266258800686)) (node (lf 1360113478899417126) (lf 16443416787) (lf 3244331) (lf 133055537627226))))) (node (node (node (node (node (lf 1237129) (lf 16241279077) (lf 1237129) (lf 1237129)) (lf 97318524510351) (lf 16443482325) (lf 3440943)) (node (lf 1812111379) (lf 100617327796375) (lf 6376087639) (lf 3473761)) (node (lf 120409073885339) (lf 1876173) (lf 130307900334283) (lf 117657408552976)) (node (lf 10847144912192706764834) (lf 14027432077) (lf 2007277) (lf 119858445107246))) (node (node (lf 13490266249) (lf 4362477613) (lf 118211594469526) (lf 3440955)) (node (lf 116560313385109) (lf 67624059232299) (lf 128658297356515) (lf 3441003)) (node (lf 103914386186389) (lf 127008023109831) (lf 7315726417) (lf 15369175064)) (node (lf 11879653543) (lf 1712209) (lf 3260675) (lf 133053121708086))) (node (node (lf 17043571204107) (lf 92484965266054652776169490) (lf 67626072629275) (lf 3293509)) (node (lf 14429659287) (lf 103366643761306) (lf 1612345848116068390) (lf 3277173)) (node (lf 88521357582479) (lf 15638143177) (lf 63228563054643) (lf 128653330300956)) (node (lf 90068884532266470469812234) (lf 1728595) (lf 3277077) (lf 1876032))) (node (node (lf 13892837519) (lf 12685058227) (lf 6241869853) (lf 3342675)) (node (lf 7969822190145161576584) (lf 851282596235411612) (lf 128108541542600) (lf 3359103)) (node (lf 417827) (lf 129207314800843) (lf 16443662549) (lf 11677319203)) (node (lf 12684992683) (lf 133055269994707) (lf 3178789) (lf 133054732320846)))) (node (node (node (node (lf 1368207) (lf 133056611369066) (lf 1368207) (lf 1368207)) (lf 792729753094504590) (lf 1540282755446358086) (lf 3162419)) (node (lf 3422740499) (lf 828762948696850582) (lf 6376054815) (lf 3162467)) (node (lf 119859250954395) (lf 47834058006599) (lf 129758144512202) (lf 126453501706256)) (node (lf 12282306727) (lf 44535523106831) (lf 1941693) (lf 128654538260526))) (node (node (lf 5033287691) (lf 97318524526737) (lf 119311374647448) (lf 3350935)) (node (lf 47830433718291) (lf 67623924949019) (lf 860261) (lf 3285391)) (node (lf 8117414157133615939732) (lf 1646665) (lf 202317388120144) (lf 86871887822876)) (node (lf 11879653513) (lf 5436465225) (lf 3350935) (lf 117660227125306))) (node (node (lf 25840603750411) (lf 133603213615283) (lf 104576584825607806998102042) (lf 3342663)) (node (lf 118209782210711) (lf 35738222026805) (lf 127558852821158) (lf 3375481)) (node (lf 87971601793166) (lf 1663051) (lf 134706483716307) (lf 100066161770526)) (node (lf 129205167055019) (lf 63228026200147) (lf 3424537) (lf 13825065027))) (node (node (lf 10035389090457605750796) (lf 12416622741) (lf 14832853205) (lf 3473751)) (node (lf 17044376608779) (lf 21475369008) (lf 67627280851043) (lf 3473791)) (node (lf 1417385) (lf 1679437) (lf 25233883240) (lf 13825064995)) (node (lf 11879686285) (lf 6241820755) (lf 3309861) (lf 126458199326806)))) (node (node (node (lf 1630375) (lf 1450033) (lf 119311441748167) (lf 3359031)) (node (lf 5570453523) (lf 101717107875993) (lf 193520355475536) (lf 3342691)) (node (lf 33537051025421) (lf 12027736546106405347394) (lf 1941613) (lf 86871619387416)) (node (lf 127005875364007) (lf 12322848423588720590862) (lf 134156258083004) (lf 12214362166))) (node (node (lf 1155085) (lf 97318457376912) (lf 51133398278219) (lf 3473729)) (node (lf 30238650327059) (lf 11585104750433446215706) (lf 1908965) (lf 3482023)) (node (lf 1302559) (lf 5436416009) (lf 1990771) (lf 10469507100)) (node (lf 15637749897) (lf 663629) (lf 3547567) (lf 126456320278586))) (node (node (lf 9961593105863934074890) (lf 133053390684339) (lf 120410684874907) (lf 3391821)) (node (lf 153933305790484) (lf 35738221912093) (lf 127008761233574) (lf 3506553)) (node (lf 88521357631633) (lf 50033081278475) (lf 134156727894226) (lf 113260301500446)) (node (lf 1417261) (lf 63228026183699) (lf 3326235) (lf 15704342595))) (node (node (lf 114909770817673) (lf 1499191) (lf 14832853149) (lf 3391835)) (node (lf 50029859659795) (lf 811075) (lf 59930564976683) (lf 86871082516496)) (node (lf 1876141) (lf 7315628109) (lf 25233883240) (lf 15704342563)) (node (lf 1433647) (lf 7852433429) (lf 3309863) (lf 15369715802)))) (node (node (node (lf 11342585993) (lf 3288719401) (lf 118761685926086) (lf 3506487)) (node (lf 10182981059645553156114) (lf 101716906541208) (lf 106993846205060452603936802) (lf 3506535)) (node (lf 10478020865789331144716) (lf 13893181639) (lf 15906726061) (lf 10201071640)) (node (lf 3288670247) (lf 936862535504150670) (lf 3187075) (lf 12214640694))) (node (node (lf 112710479126669) (lf 63225610018867) (lf 51133398212635) (lf 3178821)) (node (lf 10671562903) (lf 103916399583387) (lf 57731273482279) (lf 3391859)) (node (lf 1288081172555022350) (lf 15638012103) (lf 64329148555347) (lf 119857237147676)) (node (lf 32438747488267) (lf 114912858316945) (lf 3244303) (lf 13825065024))) (node (node (lf 96217938927759) (lf 4094074901) (lf 120410617757850) (lf 3490127)) (node (lf 6789122479188201341064) (lf 12685107373) (lf 7047274537) (lf 3219847)) (node (lf 88521290514576) (lf 99740291233316286277107722) (lf 2007157) (lf 15369224222)) (node (lf 4094042157) (lf 133605361361107) (lf 3440927) (lf 13825253454))) (node (node (lf 7674638247921714299016) (lf 170427993604118) (lf 778331) (lf 3318163)) (node (lf 50031738707979) (lf 1679561) (lf 13355992207901063921738) (lf 102264245534736)) (node (lf 30239724216359) (lf 15906480331) (lf 8255266907) (lf 11677466670)) (node (lf 1360113478899417102) (lf 14295916693) (lf 3309867) (lf 15435874405))))) (node (node (node (node (node (lf 1368201) (lf 16242221170) (lf 1368201) (lf 1368201)) (lf 97318524477583) (lf 16443416725) (lf 3457327)) (node (lf 3422724115) (lf 828762948696850582) (lf 6376087631) (lf 3490145)) (node (lf 120409073901723) (lf 1876181) (lf 130307900334251) (lf 119856431841296)) (node (lf 100617059377319) (lf 15906611405) (lf 2007261) (lf 11677769774))) (node (node (lf 92919001391241) (lf 35737416572945) (lf 119311441764505) (lf 3473723)) (node (lf 116560313417877) (lf 67624059232283) (lf 133056343867619) (lf 3457387)) (node (lf 121506572230805) (lf 14430101703) (lf 7315726385) (lf 126454038577176)) (node (lf 12416524455) (lf 5436465229) (lf 3285391) (lf 12482773050))) (node (node (lf 25840603766799) (lf 92487031319405306755432466) (lf 104576584825608357357961290) (lf 3342661)) (node (lf 118209782161559) (lf 846779546229620890) (lf 1612345298024710182) (lf 3309941)) (node (lf 87421577519247) (lf 14564270217) (lf 13651140117479000129618) (lf 133051376877596)) (node (lf 102816082665643) (lf 50033618231379) (lf 3293461) (lf 15435874368))) (node (node (lf 13892968591) (lf 12148170901) (lf 6241820701) (lf 3359063)) (node (lf 7969822190145161560200) (lf 175926223011888) (lf 128108541542568) (lf 3383707)) (node (lf 811043) (lf 119860593524939) (lf 16443662517) (lf 12214255651)) (node (lf 11611234445) (lf 133055538430163) (lf 3195173) (lf 119861129461846)))) (node (node (node (lf 1630351) (lf 96768768688270) (lf 1540282755446358038) (lf 3277107)) (node (lf 5570224147) (lf 101167352037526) (lf 6375989279) (lf 3195235)) (node (lf 1286173) (lf 56630151028807) (lf 129758144512170) (lf 128652524994576)) (node (lf 127005875314855) (lf 43435743043599) (lf 1810621) (lf 133052584837166))) (node (node (lf 2885902347) (lf 97318524493969) (lf 119311374549144) (lf 3375425)) (node (lf 30238650343447) (lf 67623924883483) (lf 893029) (lf 3375473)) (node (lf 8117414157133615939724) (lf 5436416071) (lf 202317388120112) (lf 95667980976156)) (node (lf 15637815465) (lf 663631) (lf 3449251) (lf 119859250413626))) (node (node (lf 43432789794827) (lf 133603213631667) (lf 121510733439179) (lf 3244363)) (node (lf 14429905047) (lf 35738222026797) (lf 1044962122311188646) (lf 3424633)) (node (lf 87971601760398) (lf 50033081294923) (lf 134706483716275) (lf 102265185058846)) (node (lf 102266259734699) (lf 63228026216531) (lf 3490073) (lf 14362001475))) (node (node (lf 88520417992845) (lf 16443187381) (lf 121510733455517) (lf 3490135)) (node (lf 32437673631771) (lf 581699) (lf 59930565173323) (lf 3506559)) (node (lf 1482921) (lf 6241755211) (lf 25233883240) (lf 14362001443)) (node (lf 15906250925) (lf 7852433491) (lf 3326245) (lf 128657222615126)))) (node (node (node (lf 891803995751956616) (lf 35737416622125) (lf 119311441748119) (lf 3408183)) (node (lf 29139004497941) (lf 101717040857256) (lf 23623090256) (lf 3359079)) (node (lf 51129237069837) (lf 12027736550504451858498) (lf 7315742765) (lf 95667712540696)) (node (lf 15503581351) (lf 12322848423038629232654) (lf 1007711) (lf 113261912113206))) (node (node (lf 24740957888523) (lf 97318323159184) (lf 67626206978131) (lf 3506497)) (node (lf 47830836371475) (lf 11585104749883086422042) (lf 1941733) (lf 3506545)) (node (lf 17044242358287) (lf 7047028745) (lf 67627817787491) (lf 10469531676)) (node (lf 8560118009301034123400) (lf 663625) (lf 3383707) (lf 128655343566906))) (node (node (lf 10671497359) (lf 1482805) (lf 120960977617098) (lf 3359055)) (node (lf 153933305790472) (lf 11658617006051033448476) (lf 1908841) (lf 3539321)) (node (lf 88521357598865) (lf 58829979607051) (lf 134156727894194) (lf 117658348077086)) (node (lf 3288703019) (lf 102158438020455122562727954) (lf 3391773) (lf 16241279043))) (node (node (lf 114910844690577) (lf 30239992635415) (lf 14832803997) (lf 3473755)) (node (lf 50029859659787) (lf 630857) (lf 67627146567755) (lf 9663963152)) (node (lf 1876149) (lf 100344827939109294114947084) (lf 8255332459) (lf 16241279011)) (node (lf 26941189316623) (lf 14564368595) (lf 3326247) (lf 126458467762266)))) (node (node (node (lf 13490069641) (lf 35737416622097) (lf 972895731106496662) (lf 3522871)) (node (lf 99516339658901) (lf 1531963) (lf 106994141352965631956762658) (lf 3539303)) (node (lf 103914654638235) (lf 127008023060679) (lf 130307900154029) (lf 113259898847256)) (node (lf 3288670217) (lf 114363102478478) (lf 3195139) (lf 15369420854))) (node (node (lf 112161729937549) (lf 32439284424723) (lf 67626206978075) (lf 3195205)) (node (lf 100615985504407) (lf 102816351084699) (lf 57731273252903) (lf 3424627)) (node (lf 10551960965571011592206) (lf 13490512009) (lf 64329148424243) (lf 10469810204)) (node (lf 58827831894059) (lf 114912858284177) (lf 3490065) (lf 14362001472))) (node (node (lf 113810124972175) (lf 7852236853) (lf 1810525) (lf 3539279)) (node (lf 7969714099905612644488) (lf 12685107357) (lf 860233) (lf 3244411)) (node (lf 88521156264080) (lf 120410416455883) (lf 7852679253) (lf 126454441230366)) (node (lf 7315267629) (lf 133605361377491) (lf 3473695) (lf 15369617486))) (node (node (lf 7674638256168252850316) (lf 1396146124410372118) (lf 778327) (lf 3375457)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 13355992207901063921706) (lf 9664200720)) (node (lf 56628003282983) (lf 13758980237) (lf 8255266875) (lf 11677491246)) (node (lf 1360113478899384334) (lf 14832836821) (lf 3326251) (lf 15436914790))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1462407c3df0839 0x8ac3be4811895e 0x88437f48138446 0xe4240ac8130df2) (w 0x20661d788178902 0xd8440dc3410611 0xe7a40ec3a30742 0x130240fc3a30672)) (q (w 0x31421148218616 0xd8418483191047 0x209e40a8532904b 0x1a5a414c04703f9) (w 0x1b9c2ec482b8dce 0x4e4417c62f105b 0x1a6436886049063 0x20d6373862e9067))) (q (q (w 0x18441bc3bd073d 0x18e62da86389073 0x16cc31b483b85da 0xb0a41ec5e105da) (w 0x1b44367483f81d2 0x15bc421c6331083 0x1b3c36886b0908b 0xbb2424c533108f)) (q (w 0xd04218484b8456 0xe6c2a6841d109b 0x213e2b285850a1a 0x108a428c4a30995) (w 0x21561d088538016 0x109242bc343068a 0x10a41844859818a 0x14341b0882510b7)))) (q (q (q (w 0x161425c88590a9a 0x1b9c30048258aca 0x15d426c878a90bb 0x16bc30086cf03fa) (w 0xbb431786330b6e 0x20b4366485f902a 0x19c02d885e90c3 0x157425c881d0086)) (q (w 0x1b3c368868290bf 0x15c4432c49710c7 0x21a6241849690cf 0x1bd426c822b0a65) (w 0x1a0c35888690ebe 0x15d626c857490d7 0x3e43da486d8ebe 0x3a416185750fee))) (q (q (w 0x19fc2db85d90272 0x1b3c436848310d2 0xe941df886b0b5e 0x2a400280cb0696) (w 0x15742a8885f0846 0x215c26583650b12 0x12e42b283610612 0x143c0dc8825109e)) (q (w 0x2c40e434b8b0a 0xd2c40ec41d084a 0x19fa1a5c5650972 0x21a409e8825905a) (w 0x215e2c08598909f 0x217e2db86e50b31 0x2072436c6e70d99 0x159425c834b0a9a))))) (q (q (q (q (w 0x21ac42085748697 0x21ae373867e903b 0x166433f86e70dc9 0x1b32438c49710df) (w 0x15d426088739056 0x1b9c310487589b2 0x21de1dd870c8c43 0x5ac322867d0bd9)) (q (w 0x217c366487985f6 0x1a6a43ec57110f7 0xc9c1a5487f8b62 0x6040e687828697) (w 0x1eb2440c79904a2 0x2204127888390ae 0x1a5c26c84c51103 0x15d436685b70dca))) (q (q (w 0x128444084c2910b 0xc4c32585a10d1e 0x16dc34b86e5110a 0x14d426c85750d9a) (w 0x16863f487cf0ede 0xd0c325c00d0741 0xc6c347c4d50996 0x15742d087ed1103)) (q (w 0x11f428785670716 0xcb41a583650fce 0x161428683610612 0x156a2d0c4b90aca) (w 0xd942b285a107c6 0x16862c2834b0a1a 0xf8a442c8350c01 0x21b430a48878aca)))) (q (q (q (w 0x222e00583a29113 0xb04441488d8a16 0xc2c0bd8291111a 0x1a5c37284c10986) (w 0x12642ba86cd0b6e 0xd9422b488389b2 0x1eb40e682c0911b 0x16640c085810f06)) (q (w 0x16dc34b86e50986 0x1e62447c56f0d9a 0x1f9c23e888f1106 0x153c3f684d9111a) (w 0x168424c84a30a9a 0x16242c3855d0696 0x16861d288688697 0xd0c441c1a909d1))) (q (q (w 0xc9426a84cb0736 0x19c1d28826911f 0xc9c1d1839b00b6 0x15bc36785af0d62) (w 0x223c40484d90aba 0x223e1a584b90fde 0x206a448c3df08ad 0x22561d0889386f2)) (q (w 0x225e20e84250016 0x1fbc2b284b9064e 0x202244cc88f0696 0x1c3c26a83bb103a) (w 0xe8402d8065001a 0x1b9c357481d86f2 0xc9c40e836a9137 0x1574447889907be)))))) (q (q (q (q (q (w 0x1d8240ec34b0fde 0x11f421880c1109e 0x1fe402183a50682 0x225c22b83a30736) (w 0xc9420e84250152 0x1fbc40e84a50a9a 0x15942c384b90696 0x20761df83088697)) (q (w 0xe94433484f877a 0x225e2ae839b111f 0x226623f855d111d 0xe7a44ec4430b31) (w 0x11fc44b8899001e 0xca440448978696 0x1b3444fc5751133 0x21d444c48a18aba))) (q (q (w 0x18f42ce868d0942 0x15741db83b505f6 0x20043ea87750a6a 0x1b3c44f48998616) (w 0x226424b86830b5e 0x16dc333840d078e 0xd2c23f855d1142 0xc7418448998616)) (q (w 0x22643fc489f86be 0x225c2b284b9113e 0x1c3c1dd8866912f 0x223c1d0489980b6) (w 0x11fc44b855d1132 0x11fc43348978696 0xc241b0839f074a 0x157425c831d001e)))) (q (q (q (w 0x16d42f148998aca 0xe841b0881c913f 0x1aaa40ec05b0746 0xbec28c86410d96) (w 0x16fe34485be9143 0x64c451c1cd0425 0x229e0c081fa914b 0x8ac1dd88490ae9)) (q (w 0x64c147484989b2 0x21262ae88489153 0x1574424887710cd 0x1534286484988fe) (w 0x16141b288ab88ae 0x19c45248ad8b0e 0x226440e8848914b 0x1aba424c4b90aca))) (q (q (w 0x3a416248af90ba 0x7f437a81b90276 0xe941d0804300ca 0x22c640a86f90a66) (w 0x734287854f0581 0x16642c086fd1162 0x22b438385890b0a 0x22ce12782c09163)) (q (w 0x180437286b11161 0x1b3c2db85af0bb2 0x11fc26c856d0d9a 0x20742ae88490e1a) (w 0x159444b834b1132 0x220427445d98972 0x128c26584d50352 0x225c25c88990bb2))))) (q (q (q (q (w 0x884176434b8696 0x180637785988bb3 0x178c2cc85b50de1 0x181c35a85de9093) (w 0x226618583a2912f 0xa42458c30b0741 0x125a45ac4c702f6 0x22e637f88b78776)) (q (w 0x16bc341831d103a 0x15743e385750d9e 0xc2445687c108fa 0x1f242c2850d06c2) (w 0x22041a584b90aca 0x161428683610612 0x12e42b2834b0f92 0xb0442b87a6903b))) (q (q (w 0x213c1cd48578a16 0x1b9434188b910ae 0x1b3c18585b70b5e 0x12e42ba88750d9a) (w 0x1f1c24c847d0aba 0x1f0440e84a30a9e 0x16241a587c9115a 0x15fc3d7434b8aca)) (q (w 0x11fc3f3481d8afa 0x3e409d485788fa 0x225644a83a29103 0x63c26981b30511) (w 0x209e26c8826915b 0x22e623e84830eb1 0x125a45dc1bf03f9 0x65c26948bd8cfe)))) (q (q (q (w 0x1f9c19287f6917f 0x183636d860c9183 0x108a461c0cd02a1 0x1a5a462c3390682) (w 0x14ba463c52d1136 0x4ea464c573108e 0xb2c41f48cb912e 0x233e057813c919b)) (q (w 0x1d12468c6210c5d 0x234e39e873906ca 0x133246ac3f71125 0xb7c3d348d7832a) (w 0x236e034814c91b3 0x18dc46ec6890d0d 0x196a470c49511bf 0x1a2432e465b8d6a))) (q (q (w 0x1862471c6090cbb 0x209424a45af8b5e 0x19ce37386728c33 0x1b8c31148e58cfe) (w 0x238647082ea91cf 0x1662474c3250735 0xd7c22d48eb8dd6 0x109c42d48ed88e2)) (q (w 0x23be2d8860690b7 0x1efa478c63503fe 0x11fc3c148f388fe 0x23de23e87f491eb) (w 0x15c247cc6e70c29 0x23e431748fb9086 0x23fe2d9861c91fb 0x19aa480c5e104fa))))))) (q (q (q (q (q (q (w 0x240e2ee866b8da2 0x1b9c33349058822 0x1772484c6cd120f 0x16d435c490b8b5e) (w 0x23fc13f490d8a66 0x1ad4376490f8bc2 0x7fc303c5990c0e 0x244e2da860a9223)) (q (w 0xa4248ac66b0cb1 0x11c41844917832a 0x246e483867e9233 0x12522f0c5b30bc1) (w 0x83a2d9c5b30d0e 0x169c307491d80d2 0x5e22d3c5eb048e 0x18f417d491f8fd6))) (q (q (w 0x5ac2d685ee9243 0x17be25c85568b5b 0x237c17549238966 0x249e0838150924b) (w 0x82a494c47f0f59 0x734288492b839a 0x24be0348150925b 0x143a30bc8e70c2d)) (q (w 0x1b9c32b49318946 0xe5449ac67f1267 0x24e63718674926f 0xe82334c4490cd2) (w 0x196c2ef493b8632 0x19b249fc395127b 0x241409e494190fe 0x1edc2c087f89287)))) (q (q (q (w 0x1b4432c481d903a 0x1e04247874a928b 0x25260ca84d2928f 0x1b924a5c1950425) (w 0x20d62cc82eb106a 0x25363a382d10f71 0x4f24a7c4d90989 0x120c3ab4951907a)) (q (w 0x120c3af495388fe 0x255e24d876092ab 0x1d724acc267014d 0x12e42aa495b8906) (w 0x225c09e495d8966 0x3bc3a1495f83fe 0x1bba4b0c7b50ebe 0x212409e49638d12))) (q (q (w 0x259e2d886b292cb 0x7c60f281f10a21 0x25a617f83030785 0x15ca350c6e70d41) (w 0x25b6296896b908e 0xa624b7c3290741 0xbb214cc29b02de 0x1b4435f429b843e)) (q (w 0x1aee37386ba8d7f 0x52a4b8c3270741 0xdec1b4497382a6 0x5a4bac45908ba) (w 0x6043fb4977864e 0x8e416049798f36 0xc9c1d1497b8372 0x25fe366857292fb))))) (q (q (q (q (w 0xb0a4c0c3a50741 0xaca4c1c26304d6 0x261e174898591a2 0x17944c4c6db0b35) (w 0x7044c5c16b0002 0x135c2b741bb8376 0x26362af85708383 0x29a35ec6e30d79)) (q (w 0x18bc175498f8806 0x7f444282ea9323 0x16742cd80009327 0x16dc30a827a8b37) (w 0x16de36682390b3b 0x15ca4cac0130741 0x265e13e88899112 0x180a4ccc1e303a5))) (q (q (w 0xba2311c6230dc6 0x234415a499b8596 0x1f924cec2e911a3 0x12043cb499f8902) (w 0x268e08384589343 0x269623e84810fb5 0x269e0828067039d 0x26a62cb8241056d)) (q (w 0x131a2dac5b50c51 0x12cc25346298302 0x26ae032814e894f 0x143a30dc5b10c35) (w 0xe8a4d6c1b90a2a 0x11fc3ec49af86ca 0x120442b83651363 0x26d647e82789367)))) (q (q (q (w 0x88c29949b785da 0x13642b949b98776 0x226e44d86569377 0x16c431a49bd8a66) (w 0x120424187548b63 0x270645c8365137f 0x261a4e1c0150421 0x83a4c3c59705a2)) (q (w 0x16c435949c5839a 0x14ca4e3c2ed0b63 0x9044c349c98776 0x2736241874c9397) (w 0x24624e7c2410a95 0x274622b891988da 0x15aa4d8c4811361 0x23f413d49d38802))) (q (q (w 0x1d2a4ebc2e913ab 0x120c3b049d98906 0x1a9e35a86a693b7 0x189e4d485030c4e) (w 0x27760f281eb041d 0x1a6a4efc1a5041d 0x131c13c861b8c36 0x1a8e37186a28d37)) (q (w 0x57a4f0c3fb07c9 0x16d415849e3877e 0x279e45781fc93cb 0x26824f4c2231372) (w 0x41c16449eb80ca 0x27be03289a493db 0x1ef24f8c4810fc1 0x1b6c33049f38902)))))) (q (q (q (q (q (w 0x27d62ae85708cc3 0x15ca4fbc36508b9 0x266c16149f989ae 0x133e19484ce93f7) (w 0x5424fec9070d5d 0x108a4ffc0650022 0x11540a84a018632 0x28161ef845c9407)) (q (w 0xe8a503c6d10d31 0x11f43e04a09864a 0x4400a84249417 0x283e1ff8308941b) (w 0x28461c088c50842 0x1ef2509c069073d 0x541d14a1580ca 0x120450a87bd142f))) (q (q (w 0x195a50cc4830ea2 0x5cc11b486d90da 0x235646a84229437 0x286447987c5141a) (w 0x541d08011002a 0x189a50cc9f3001a 0xc9c21246278936 0x282c22a88f3143b)) (q (w 0x5443a84a1f93e6 0xa4250fca1f0906 0x28543a84a218472 0x287e50f838b0906) (w 0x27ca511c16d0539 0x3640af49f3943e 0xc240818977077a 0xe74462845b029e)))) (q (q (q (w 0xf643de8751142a 0x109421184810906 0x27cc50c87c511e6 0xfe418440d99416) (w 0xe0421288c512ef 0x1ef41cd80d90f8a 0x366479848113e6 0x8ce11a816d0465)) (q (w 0x23cc24083270f79 0x32c3a840d981b2 0xb2206cc0d90906 0x126c3e442358472) (w 0x185c13d49f38f8e 0x131430d827c8c2f 0x282e35385008c37 0x14c206cc0d911e5))) (q (q (w 0x1a41d148f393ce 0x182e486860a93cf 0x185e4d482410c2d 0x18f2358c6b10a65) (w 0x18f617d80011312 0xa42486c4990aad 0x188c4d44989849e 0x286612782c88c47)) (q (w 0x287e3c184850f09 0x1f8a252c4b30949 0x12043c04a258902 0x24964928492944f) (w 0x1082514c6890d6d 0xd8c22d4a2b87be 0x216c4114a2d88e2 0x116420285549047))))) (q (q (q (q (w 0x26141754a2f87ba 0xd941cd498585a2 0x28ce2cb84929463 0x28d6212833b0841) (w 0x28de13d88fd05d9 0x14ec2d3c5a702d5 0x240c2074a3984b6 0x124a51dc5970272)) (q (w 0xdec22c4a3d904a 0x2c409c4a3f88ba 0x93c2ad4a41891a 0x291637185da9487) (w 0x1ba2437c86f0925 0x291e2cc84471272 0x29261a1833909a5 0x4f2525c36908ad))) (q (q (w 0x15aa526c27b1216 0xba2527c2690aa2 0x41c1614a5191f6 0x140c154854a94a7) (w 0x135c2ae856c8553 0xe4c49a849094ab 0x246c24b4a57875e 0x3e409c4a598822)) (q (w 0x19d6522867494b7 0xf1e1e883c70c79 0x9c613482710581 0x4ec522c825092d) (w 0x15ca52ec0490762 0x298626c8a5f90ca 0x298e18483d906cd 0x1562532c3250849)))) (q (q (q (w 0x277c1094a678696 0x1124472849293bf 0x16ac316865291cb 0x1dea1adc00106b6) (w 0x15f42c08a67049e 0x29a628d850c94cf 0x17c1d04a6b86c2 0x21ee43d857294db)) (q (w 0x55c0a74a6f89b2 0x28a6514868694e3 0x1be41dd88b7104e 0x29ce1af8836904f) (w 0x53253ac24f0aad 0x8e42ac4a778206 0x125c49a839094f3 0x23fe47f866e94f7))) (q (q (w 0x15c413d855d14f1 0x29f616582c494f3 0x103a53fc90b04f5 0x178c3338139113a) (w 0x1a2431d86e70dde 0x2ec343868b0cfe 0x1bbe52281388bc7 0x4e244ec3af0a59)) (q (w 0x1302482c0bb120a 0x15942aa4a8189b2 0x125a542c4a31507 0x12842604a878756) (w 0x14145414a898d26 0x16644b1866e9517 0x212452d49638822 0x1ba42cc4a8d8b02)))))))) (q (q (q (q (q (q (q (w 0x119416f872e8dd3 0x63414a828e951f 0x178e2f184929523 0xbea549ca290a59) (w 0x3a409c46478c8e 0x2a5e4398572952b 0x2a663c584d90982 0x130230ac86b0c29)) (q (w 0x2a6e26c88c7918e 0x13644b6c3af12d9 0x2a7e0598a58953b 0x21ae372886b0921) (w 0x231e26c83af118d 0x231a337c6890cdd 0x258a550c5150622 0x16d437849638176))) (q (q (w 0x2a962cc82b71547 0x13642ba88470a59 0x18ec30f48478f16 0x166413d86f10c3f) (w 0x10740098420954f 0x2aae1d2839a9553 0x3c1cd4aad8616 0xc9c4454aaf873e)) (q (w 0x2a743c0488b943a 0xc2c54d4a9d9116 0xe941e1805b0746 0x1e2c1818515155e) (w 0x2a6c55087809537 0x126454e87830f16 0x14543c585650aaa 0xebc4234a8b9516)))) (q (q (q (w 0x14b45148490908f 0x2a7615f81ce9537 0xebc40c889b0a59 0x2a2e5428a8a9543) (w 0xa2a558c3af0a61 0x2a92559c2890022 0x146c1844ab581f2 0x2a2e3c48a8b156f)) (q (w 0xc4429689fd0819 0x1a1424b49fd875e 0x14b455cc6b30d6a 0x1e0455783a51577) (w 0xc241ed878313fa 0x14543c484d90a36 0x11f43c58a8b078a 0xc2c2508a98957b))) (q (q (w 0x16c33e83a10d26 0xed417d86f90c8a 0x1dfc1d283b70776 0x1e0455d87870eca) (w 0x13ac29a84d913fa 0xfac23e83c50a2a 0xdf418483db0f06 0x2af43c58a8b0f12)) (q (w 0x2aee05d81389533 0x2a643c283dd156d 0x1b1a54cc7891516 0xbec2b186450cfa) (w 0x2afe0d5828e957b 0x2b06341866b081d 0x1332561c0130521 0x2a7422d4ac5831e))))) (q (q (q (q (w 0xdf41c3851f0a26 0x147e25183dd0612 0x2ada320c64105f5 0x542664a9d8f12) (w 0x132a564c4cb158f 0x2b362748acb8652 0x1352567c4a31595 0x2b3c0d48ad18652)) (q (w 0x135c5644acd959a 0x2b362518acc959f 0xc2c35a866d0819 0x6a429684d50d66) (w 0xebc56484d709d2 0xf6c3c18acd0f02 0xf1428a8789153a 0x11f454c84a31516))) (q (q (w 0x132c44184d48d67 0x220e567856c8d6b 0x128c28f85570aba 0x103433386e70d9a) (w 0x1e141ef878308fe 0xc2c54583c50d66 0x1e2454c84a30d6a 0x1ace2c0886e8a3f)) (q (w 0xada545c36313a1 0x19f45444a9981f2 0x41e385a909b6 0x2064206835507a2) (w 0x1b9c34e86570cce 0x1244343867f0d12 0xd561d7831108fe 0x15521e3c64505f5)))) (q (q (q (w 0x13041e8c55d0932 0x1b4436686990aea 0x136437286eb0dce 0xc241b0888a89b7) (w 0x10ec40c46458f12 0x19fc32c86678922 0x1a5c34c86e70da2 0x1ac2343c3af08fa)) (q (w 0x1b3c28c86d103be 0x1b6c2b688470d52 0x12842aa868d0aba 0x1e1c3b2877f0932) (w 0x1e2c26c84eb0a6a 0x1a1c2cc4519875e 0x1e2c26c84db0982 0xc2c42c44db88fa))) (q (q (w 0x2aa4218851909b6 0xc241b686450f02 0xef441346458f12 0x1a1e3c58361155e) (w 0x1e04188851909b5 0x1e141b6878b0d0e 0x1e245458a1f0f06 0xc2454587850c8a)) (q (w 0x77c450436d8f12 0x1916431856c8a33 0x53a343c86b0b31 0x1b3e06586b180ae) (w 0x19e2372c937092d 0x2a8c2cc46798d12 0x211e05d827a8dd7 0x21ae40c886d0ae9)))))) (q (q (q (q (q (w 0x124a436c0a10811 0x1a5c37389378cfe 0x1a5e3c584d90982 0x136e3c5831109b5) (w 0x178c4378a670ef1 0xe841d28a608bc7 0x1d2c34b805f0616 0x1e2c41387830bc6)) (q (w 0x1dec2c08a6e8bc7 0x178c22f8595151e 0x155424c84db0f02 0x136e3c1878b0a3e) (w 0x136a2f1c3670a19 0xaca26dc36d0aca 0x2a043c542b38dd6 0x136e55484da8d2f))) (q (q (w 0x1bae2b9884305d1 0x136c1ff85950596 0x147c2b2877d09b2 0x29ea26dc78b06da) (w 0xd343c08311075e 0x1e2c2368457111a 0xdb426d87850f06 0x1a664a28698904f)) (q (w 0x287e34b89459032 0x2a406586ef0e95 0x3a450f830b084a 0xffc22b8459069a) (w 0x209c3c08aa9075e 0x12641b684db0f0a 0x11b44464a678aaa 0x136c3c2836d14ce)))) (q (q (q (w 0x136c2008aa889b7 0x222a1b6c36d104e 0x23d423e878506ca 0x20621b6c36d144e) (w 0xc9420e44db8622 0x299e542836c904f 0x195c37386cd1105 0x1e2435a830b1032)) (q (w 0xd842aa855d0f02 0xd343c48a670612 0x147c1b684a30a1a 0x147e484840c86db) (w 0x4ea32bc0490275 0x15aa373c049127e 0x12dc291456b8972 0x139e25a84e68a47))) (q (q (w 0x13a2272c4b509c9 0x27bc45c44e9896a 0x24fe25c89d29107 0x158a4e9c4b9149d) (w 0xbbc18b45638962 0xd76178835c862f 0x7121acc2f106b1 0x59412341c582c6)) (q (w 0x9160b28244848f 0x70a1ebc2f307ad 0x5840c241c382c6 0x60e0b08182830b) (w 0xc4a18ac2ef0629 0x59c24f431385de 0x12760b3849c893f 0x233a250c1670941))))) (q (q (q (q (w 0x27ac4e648cf8906 0x27be2448a5a93d7 0x28e2527c0c31521 0xbc41ad4a398962) (w 0x296e42b849686b7 0x29620ddc1630375 0x120453d4a5988fe 0x29762478a5c94cf)) (q (w 0x2392377c4830ddd 0x123c37348e588fa 0x29ee2418a948dcf 0x22d4c5a90001) (w 0x167c00045ab8b56 0x168e2d180008b3f 0x5aa000c5a50001 0x179c0b545a58bca))) (q (q (w 0x179e2f4816a8bcb 0x5aa2f4c5eb02d5 0x18fc17d416b8bda 0xbee32182fa8bd7) (w 0x160a1bbc65506ed 0x1b842c145ed8dbe 0x160e36c85828c7f 0x1662321c6f10b31)) (q (w 0x1b8c2eb45998dda 0xdde37183768baf 0x173a2e6c6d10b99 0x18ec2e045cf8d12) (w 0x174631d85d08b83 0x192231dc6db0d19 0x1b6c2f846498db6 0x17e636d85f88be3)))) (q (q (q (w 0x167a2c1c6db0b05 0x1b742f2459f8dba 0x17ae36e85ea8bcb 0x168a32ac6cb0d21) (w 0x1b2c2f345a38d96 0x190636586408bcf 0x17a2000c6ad0001 0x1ab417d45e98d5a)) (q (w 0x171e33e85c685f7 0x198a328c67d0ca1 0x19f42d446638cfa 0xf1e33e83c68b53) (w 0x17522e4c62d0b91 0x18b42fb45d58c5a 0x17fe31685fe8bef 0x16aa309c62d0c25))) (q (q (w 0xbd424f45ab8c5a 0x127617a849c893f 0x127a250c2f50941 0x12ac24e449f8956) (w 0x128625584a0893b 0x274a254c4b30951 0x123455d462d87f6 0x1a262408a568cfb)) (q (w 0x258a346c1651471 0x122c4fe4691891a 0x1b2e49488708d5b 0xe6a368c2670149) (w 0x147c2ba46d98616 0x1b6e00682908a3f 0x74236ec2d105d1 0xb2416186df83ca))))))) (q (q (q (q (q (q (w 0x1b8e42f862e8dc3 0x1842376c5b10a61 0x242420746118b52 0x187c13d46f18ae2) (w 0x258e078867c9213 0x274e2ab83fb0ab5 0xe5c4fec93d0275 0x295e09d874a9473)) (q (w 0xb0a542c36b0735 0xc2c35a4a898202 0x2a460cc828e9517 0x1a5254ac1b309d1) (w 0x1bb41754a9d8b56 0x2a8e37182ec8ddb 0xbb455dc8430ae5 0x2b4e0bd84d2959b))) (q (q (w 0x2b5e1858ad589ae 0x1241d989fd0725 0x243611c890c93fb 0x2c45208a3b1091) (w 0x2b6619584249093 0x178409c4adb8196 0x2cc3784add8c02 0x2b7e33c869c8de3)) (q (w 0x1d2a371c6e305d1 0x1ad43c54ae1819a 0x2b96059840e95c7 0x1d2c573c10708b5) (w 0xc2c1888ae295d3 0x11545574ae38f12 0x2bb6064814e95d7 0x116a577c0e908b1)))) (q (q (q (w 0x16c42994af181d2 0x3c21245b185da 0x2bd63c4817895e7 0x1e24251832b0d69) (w 0x291e1a98a4695ef 0x133218bc3171031 0x1a1a57cc4d702f6 0x11e41844afb875e)) (q (w 0x12642a54afd88ee 0x2c0631c865e95ff 0x21b62b283db10d9 0x1072581c5790c01) (w 0x3042114b0587ce 0x2c260cc84d4960f 0x2062585c4a30a19 0x178c1a682fd1516))) (q (q (w 0x2a2e1c584a30a1a 0x21c2586c8dd092d 0xf6c2aa4b0f875e 0x31c2114b118aca) (w 0x2c5618f84d29627 0x92c58bc5670aad 0x266e4cd877c9633 0x2c6e1b9836f0721)) (q (w 0xe541c8802d0b55 0x104404783d6963b 0x2c743324b1f881a 0x1034208808f07ae) (w 0x2c8e1be83689643 0x1e2418483dd06d9 0x2c9e0cc84d2964b 0x11ae320867b08d5))))) (q (q (q (q (w 0x115c1b1885b1551 0x216619588588cf7 0xe541c8802d06b9 0x2cae0678ad89653) (w 0x1462596c32b0845 0x1364296853306ea 0x2cbe18584228a33 0x124a598c3df1551)) (q (w 0x16aa599c2e911be 0x227c323813b009e 0x299c34580b7061a 0x119c23484970dde) (w 0x414083872f0e96 0x115c22c834d01d2 0x1d943bf878708be 0x6c0cc8016966b))) (q (q (w 0x19f437c80a90ef2 0x1d2c021804914f6 0xd3407481070d12 0x2c9a344c45708b2) (w 0x2c22593c56d09ae 0x2c2622982c50a16 0xafc59bc1990521 0x163c584845d0a22)) (q (w 0x2a42074b098b16 0x1dec5938b090a72 0x2c262bb878d0af6 0x14ec26b8ad304f1) (w 0x2b4e3bc85710ae6 0x187c44f86891612 0x210433f89070d16 0x1dec59a84910d06)))) (q (q (q (w 0x2462344c3af0af6 0x20641a684570646 0x19fc49986890616 0x1dec3c48b350922) (w 0x134a344c3af0af6 0xbfc0cc8a4f09d2 0x2c263c78ad307ca 0x21a41a6845f15d1)) (q (w 0x196c34188190922 0xc2c206866d0cd6 0x2194586861d1612 0x1e0c1d78689078a) (w 0x2c3c3c7857b0ef6 0xd4401c83768d13 0x2b416b859b08d2 0x5ac207862b078e))) (q (q (w 0x14e426f85a50bd2 0x97c0ee82290a4e 0xbb42b88573131a 0x18e4483884105d2) (w 0x1a2c33f86810d06 0x1df43448717092e 0x1d943bf8787075e 0x2c3c3c7857b0f06)) (q (w 0x2b629c85748073 0x1a0c4838841081a 0x21fc34b43518cfe 0x103428f866d0a6e) (w 0xd442488b35078a 0xe43c58311075e 0x1e3c2bd877b0f06 0x9a42b54039961e)))))) (q (q (q (q (q (w 0x10c1a6839286a3 0x1d2c083815108b6 0x1d2a1bbc0a90176 0xf1422c810714f6) (w 0x24cc4838377081e 0xdde345867f113e 0x2142340c32309a9 0x1034296830b09ae)) (q (w 0x19fc342890712ce 0xa3c1918a948d13 0x324574c4d5099a 0x2b3c2b94b098332) (w 0x128c1d78865161b 0x161c2aa4b278072 0x27e42694b358946 0x6644c480131673))) (q (q (w 0x1de41bb84969677 0x1e0c1d788651676 0x2c9c3c6857f0ef6 0x19f21bbc039161e) (w 0x3a4083874b147a 0x28f41b4845c947b 0x161c2ac824f0ef2 0x1dec01c87830716)) (q (w 0xddc238845f0afe 0x28f65878b270f1a 0x93c59dc58f0585 0x2b065608492967b) (w 0x1df459fc81505d9 0x1c5c3a5814b02ae 0x103c05480b30176 0x1a2c33f8639120e)))) (q (q (q (w 0x2cf43bc83af0922 0x117c51e83c508a2 0x1e342bf877b06ee 0xe43c18b0f164e) (w 0x287c1e8886a86ef 0xc443c58457069a 0x1e0c01c83770f16 0x10341f7857487a3)) (q (w 0x24cc48388411642 0xebc248867f0d06 0x414161486b8622 0x28f622f886a943f) (w 0x10cc3b2877f07a2 0xddc3c580390a6a 0xd3426d43d18f06 0x19445944b2788b6))) (q (q (w 0x21ac2508b1b0d26 0x1d943bf8697075e 0x21fc32d85350866 0xc441e2840d0cda) (w 0x196c59346518f16 0x13c31e486b8cda 0x4ec58d84670756 0x29ec05b8493092e)) (q (w 0x414083872f0e96 0x15fc3bd886b01d2 0x1d943bf87870ca2 0x19b432d8671113e) (w 0xf14206866b0d06 0xf4401c878b0622 0x28f43c18377161e 0xe429a83770f16))))) (q (q (q (q (w 0x1e0c3b2877f0866 0x15542c285e28073 0xdde1b682fd0946 0x12441e8c8630ae5) (w 0x1242435c4370ca3 0x14543418595151e 0x147c356866b0aba 0xc4426c886b081a)) (q (w 0xe2c1d783770f16 0x15e43c785810ef6 0xdde3c2857d0f1a 0x19ac32d86830ccd) (w 0xf8a28fc40d0cda 0x1e3c2518ae305fe 0x147c2be878d0af2 0x1e141bb83c5075e))) (q (q (w 0x199e58787830072 0x147c33383110f15 0x2c3c1bb83c5075e 0xdde01c87850f06) (w 0x128c54585910aa9 0xd541a784da8b23 0x19fc49985910f16 0x1e1c3c483af0922)) (q (w 0x1e3c3c187650efe 0x1e142be878d0af2 0xddc22f8b0f0072 0x2c2c1bd85e2869f) (w 0x145434443558946 0x147c188878b06aa 0xd3c1e283af0922 0x15e43c787830716)))) (q (q (q (w 0xe43c2857d0f1a 0xe61bb845f161e 0xd3e18580a90849 0xd343a58a670dde) (w 0x116422b80e9020e 0x2b4c0cc8b3886ef 0x1a2c341861f1082 0x15ca28fc32b092e)) (q (w 0x29843c545919082 0xe43c783af0a3e 0x9941294667961e 0x1ab616482c50d13) (w 0x1d2a435c3210845 0x2a41d780cb0dde 0x1e341b6833b084a 0xdda1b6c0e90afe))) (q (q (w 0xdb43bd83df075e 0x199c1ef8b3108b2 0x19421b6c039161e 0x186409c437789b2) (w 0x1e2c1d783768ca3 0x1e3c3c683df166a 0x199e22f857b0afe 0x1e2c3778ae115a5)) (q (w 0xba406a8a610222 0x1df421480a90e2e 0x1c5e1d7841d084a 0x1a5c3c585370ae9) (w 0x210438b830b063e 0x18e42e8861f1056 0x1244345867f0d06 0x147c2534697875e))))))))) (q (q (q (q (q (q (q (q (w 0x15dc3c6858b0a1a 0x9ea28fc3af0f1e 0x113c28f47178472 0x246423a872f0d2e) (w 0xdb422f87890f1e 0x1de228fcb0f0072 0x1a5e11c824f04f6 0x1a5c51ec5870ab1)) (q (w 0x2a4248868b0c3e 0xc841d7845f084a 0x1dec28f83df1232 0x2c3c3c4836d0cce) (w 0x25ac28c436d8072 0x146626c837708c2 0x146421d830f14cd 0x15f43bf878706ee))) (q (q (w 0xe457b878b075e 0x15e43c7857d0f1a 0xdde587836d0f0a 0x147e2b3824d0aad) (w 0x178c271851d15ea 0xbf4251831f10a2 0x199c28c878a8ccf 0x1e1c1d78377065a)) (q (w 0x1dec01c838b0efe 0x1e342bc878f0b02 0x2c3c1b687850afa 0xdb631782ec8073) (w 0xdde26b830b0995 0x2c1228cc19d0b59 0x116a333c2ff0672 0xf94525469786d2)))) (q (q (q (w 0x2a2e2bd885e94f7 0x39a547c24f0511 0x11bc1844ad3814e 0x32c596446f88e6) (w 0x2b8644d853088e7 0xa44147826304a9 0x32457ac19915c7 0x2c6e0678b2c95ef)) (q (w 0xf14577caef0cf9 0xffc1c0881a964f 0x2cd61f284569037 0xb02534c36314d1) (w 0x2c452c4b3d84a6 0x23ac35f85469683 0x2d0e05781388a8f 0x2bc25a2c3810611))) (q (q (w 0x93c1614af188be 0x2d2608382c4968f 0x2aca5a5c3e30aa9 0xd3436c4b4d849e) (w 0x17c0aa814c8db3 0x103436c8446969f 0x132a36cc9070ce6 0xfdc4464b51864a)) (q (w 0x10c0328a5696a7 0x2d561af8b3494af 0xc225abc57910dd 0xbdc18a4b5986c2) (w 0x22c2d5835b0c9a 0x103422384490062 0x7a40e742f7881e 0x1126193885486b7))))) (q (q (q (q (w 0x215620283fb1119 0xe8a5aac30316a9 0x3a452b4b5b8652 0x2d7e514853096bb) (w 0x10325b0c46f08b5 0xf3c17b4b63862a 0x2d4e1ff8b5285ef 0x1e125b2c62d0b29)) (q (w 0x116a5b3c78f16ae 0x23125b4c36516ba 0x2da448c8b6b8016 0x1e2424a868b113e) (w 0xd9447483a51412 0x2db65b380390f02 0x2a6a5b7c365155d 0x14543c58a9b89b2))) (q (q (w 0x129c2868b6f074a 0x1e045b3836516da 0x1b6449b4b678072 0xe43c08579079e) (w 0x2234575845a8db3 0xc6c48c893786ca 0x1b643c283650736 0xe43c0878f0f12)) (q (w 0x15e417b46d98f06 0x103452b889885ef 0x223422d83c501d2 0xefc59f4b6d86ca) (w 0x1df45b6891916e3 0x1a2c44f86390f12 0x241c33982f70f0a 0x12ec1d284910cfe)))) (q (q (q (w 0x1e043bf876509d6 0x1e0c3c786d90072 0x14342c5893685ef 0xe9454d46d986ca) (w 0xd9428685150db2 0x1e2c2538b570f0a 0xe43c08b6705ee 0xc9432542f78f1e)) (q (w 0x1d961cc84568db3 0x21ba54dc3450d69 0x124a5abc78d0aee 0xbdc5ab486390c6) (w 0x29bc3c542f78f1e 0xbfc23d4a6f8aee 0x89411485ac96af 0x2dce29f827a96cf))) (q (q (w 0xe7a5bac0bb0279 0x1940a84b77869a 0x103c221813896f3 0x2df61bd8a0e96f7) (w 0x11225bfc57d10dd 0x214435a8343068a 0x2e0619287890946 0x1a0c30f884114f1)) (q (w 0x33c24987790d16 0x1e141ef8a650152 0xbdc5c0878d16fe 0x1ad253cc0390f02) (w 0x128c3c482ff0652 0x2e0c1a58b4a9707 0x1e045c1c4eb0946 0x1e325c2c4330072)))))) (q (q (q (q (q (w 0xe6a5c2cb8516fe 0x2c9418d88510686 0x2c96251836514d2 0x205426984d71391) (w 0xe8402d800d0df2 0xe43c0868512ce 0x2e2626b84d2970f 0x1de413c8ad50ae5)) (q (w 0x156256ac239049e 0x4543974b8b93ea 0x205423a806d124a 0x16c52b845b0df2) (w 0x1df41d1804316ba 0x295e5b88308822b 0x2e2c1ee811506f2 0x1e245c383a515aa))) (q (q (w 0x187c2e0889f0c72 0x1df434188410d16 0x19fc42f857f0ef6 0xe43c08b250f1a) (w 0x45601c87810652 0x1be42e0c05b12dd 0x45424883a50776 0x1e0453c8b850f0a)) (q (w 0x124a08ac2f70072 0x1e2c17bc4d907a2 0x29e602d86f88923 0xe8208ac1150921) (w 0x2dc61df8491863a 0xd8441b4b8580b6 0x2e3641d868a906f 0x2e3e17e83030855)))) (q (q (q (w 0xe8a5c8c26504a1 0x15742ac4b93869a 0x9163078244972b 0x2db2307c30b1301) (w 0x1a2c33f889f120e 0x117c49b83a5092e 0x2db601c8781022a 0x134a5cbc19915a1)) (q (w 0x2e6e0cc8b998652 0x25c25cec3f707cd 0xe9437c897180b6 0x217c33f8497116e) (w 0xe43c087830af2 0x132a5cfc7850f1e 0x191424b4a9b9536 0x24843248b628c8b))) (q (q (w 0xc2c02d83a09743 0x22dc20683a50df2 0x180433f866f092e 0x15e401c878110be) (w 0x1e143c78b9f079e 0x125c1db8ba0973f 0x217c300867f0cde 0x2e8601c877f0f0e)) (q (w 0xe941d18a4516d1 0x45422f893706ca 0x2da601c8781064a 0xd7c4768b5d0745) (w 0x1e2450683d90612 0x442114ba3864a 0xd0c5228ba2974b 0x2d4426a86d9074a))))) (q (q (q (q (w 0x2e7c1928b690952 0x2e7a36cc0390f02 0x291636c878316da 0x2d745b4c3a512dd) (w 0x180433f85e1092e 0x117c1e2845910be 0xe43c08b9f022a 0x1e3c522878d0aee)) (q (w 0x132c2af81c096bb 0x10341b9830b1742 0x19fc366866f092e 0x4545ae885f0c02) (w 0x12a436c87830976 0x1e3c522878d0aee 0x125c28a8a928db3 0x24dc1b283a50a1a))) (q (q (w 0x24dc537878c926f 0x117c01c878109b2 0x1e2c2538b9f022a 0xc2236cc78f0db2) (w 0x14ac17649378706 0x210431784970ae6 0x1804475885f11ba 0x1e342be877d148b)) (q (w 0xe43c086d91702 0x149427e4a6f8f0a 0x248431d849f0ae6 0x21043518497076e) (w 0x23ac374843511ba 0x1e342be8ba10c02 0x12ec53787831706 0xe43c0877f0f0e)))) (q (q (q (w 0x118423186d90a6a 0x208221ac1150f0a 0x16c2be83a10942 0x15cc366882b10be) (w 0xedc37c89210c76 0xf4424b88b7074a 0xe43c0877f0f0e 0x118423186d90a6a)) (q (w 0x1e2c26c81150f0a 0xe943774435886a 0x2c3a583a10f0f 0xc9453280a90196) (w 0x21842b84a6f81d2 0x2a43a5813910c3 0x157418c84250196 0x129458885550862))) (q (q (w 0xd7c074885b14de 0xf7c22b8459111a 0x45422f87891662 0xe43c084350db2) (w 0x23b4575845694df 0x22dc53c4a9386be 0xc6c53cc3a1170e 0x117c3c48a930612)) (q (w 0xe43c08435022a 0x1e041948a789527 0x266c2ca4a798072 0xe6456a499b8706) (w 0x295a56ac4570ab2 0x1dec4cd8ad507ba 0x187c42f88410afe 0x1a2c33f86830c72))))))) (q (q (q (q (q (q (w 0x1e2453c83a5092e 0x1df43c6811508be 0x1e0421a86d9164a 0x223c549477b8072) (w 0x1b643bd855d0aca 0x1e3651485328ef7 0x2054447c3bb116e 0x2dc418446f98df2)) (q (w 0x1e241ee805b14e6 0x15945c283089337 0x266c22b855506be 0x2db425284d90df2) (w 0x1b6408a845f0f12 0x1e2c01c8781086a 0xe653787830ef6 0x2c1a08ac3cf081d))) (q (q (w 0xf3c206443590b6 0x1be626c85328db3 0x1dee1ef83190839 0x22da3c4c0af1499) (w 0x53a3c5c3bb16be 0xdfc01f499b817e 0x295e25186b49453 0x73410881970949)) (q (w 0x544065879894df 0x2d6a53cc9cd08fe 0xc9c2114a9386ca 0x14f42aa87a495ab) (w 0x13042ae83c50932 0x11fc26c8575081a 0xca419387a10f32 0x20ac48383a10616)))) (q (q (q (w 0x130631988410c5e 0x65c29ec9bb0f41 0x85411087790422 0x1a0c31c884105da) (w 0x1de2583c4970d16 0x2c9610a82210422 0x135c26c84d30f41 0x125c34289670a66)) (q (w 0x1e8a5aec79908fe 0x2e3424b4b5f8afa 0x2dc61d7879696db 0x1e4c11183b116d9) (w 0x1943cb80570df6 0xc2c37249eb93d6 0xb22372c481084a 0x18c3bc4b81839a))) (q (q (w 0x4410849eb93d6 0x85411187791707 0x2e1e2518512970b 0xdcc2f585b90031) (w 0x124c19983ef0346 0x15cc2b880d7092e 0x21042e688dd081e 0x18bc3198637120e)) (q (w 0x11fc3ce879505da 0x1c6406580a90f32 0xe8c3cb4019817a 0x6600c87928347) (w 0x68e1a683530345 0xe841d183bd06d5 0x1e4c4f58b248b73 0x6600c80110bd7))))) (q (q (q (q (w 0xb445cfc63905d1 0x55439887911743 0x27ac00c814f0f26 0x13043cb4ba38df6) (w 0xe9417484c1875e 0x1cc43c882d1092e 0x640a7879302aa 0x2e8c34586fb13d6)) (q (w 0x11541d14ba3820e 0x1e645d3ca1d064e 0x645d189a108fe 0xfdc44a4ba393d6) (w 0x2ea650e83270846 0x16e411089c50ef1 0x5459245b9842a 0x16e64f587930b72))) (q (q (w 0x1e8c2be81a30895 0x83c33f81cd0ce6 0x8841d78779092e 0x4342dc8797002a) (w 0x119410a879301d2 0x11f42f581550e62 0x640a78ba30f36 0x124a0d1c6fb13d6)) (q (w 0x5543988465171a 0x53c37d87930346 0x13022dcc9eb0032 0x18dc46e8497074a) (w 0x41c3c882d105d6 0x55439885b90f36 0x53c37d87930346 0x1e620d1c9eb0032)))) (q (q (q (w 0x13064d0847f1752 0x27ac3cf80190346 0x27ac3cf84c08033 0x27ac1dd8b068347) (w 0x68e0a081a30032 0x645c28b8d116d 0x53c065879908fe 0x663c989eb0346)) (q (w 0x4c1d283a116e1 0x2d744f5801902a2 0x32c00980110bd6 0x664f5801902a2) (w 0x16920d1c88503f9 0x84a260c2170436 0x65c26a85b98a16 0x3d407b85a88bd7))) (q (q (w 0x85c10d816a8ef3 0x86e1b08838842f 0x99616282650591 0x155241cc1050589) (w 0x8424f5c40107ee 0x7341624b0780b2 0x2d7625189ea964b 0x19a636c83cf0cd1)) (q (w 0x84a5c2c91b10d1 0x26641094ba3802a 0x2c44a149998422 0x2eae0c584cc9287) (w 0x25fa5d6c0690741 0xde41b54baf920e 0x143c1be83669763 0xe4a5dac5131767)))))) (q (q (q (q (q (w 0xbfc2174bb7926a 0x1e7c0bc442d885a 0x2ee60308210885f 0x884566c4d91599) (w 0x15cc43984c49777 0x62c10544c589b2 0x3c4244813a90e7 0x2efe18d8308977b)) (q (w 0x2f0612d86c70ac5 0x6fc5e1c21313b1 0x2a400586170372 0x11540748a0d143a) (w 0x276c4a988b9137e 0xaf45e146179382 0x36420085951776 0x2f0e4df895b112a))) (q (q (w 0x1a945e2c8411375 0x2c5e1851509fa 0x1d3c5068327143a 0xd342cb849b0c2e) (w 0x27044ed845508a6 0x120c4a988b9137e 0x1b5c054890888a7 0x8e42ae8571143a)) (q (w 0x114c3b1855b0aaa 0x11544e084bb094a 0x120c4a988b9137e 0x15cc2db855888a7) (w 0x225425484d70802 0x283400584d509a6 0x1d7c53283250152 0x256c4e0845508a6)))) (q (q (q (w 0x120c45c89bf12a6 0x14440dc89e888a7 0xc2425484d70706 0x135426986f513b2) (w 0x19c1ef83d9118a 0x222c005800d00b6 0x23a419283a30086 0x22e44df895312b6)) (q (w 0x2eec06c45b78906 0xe8c03389d90c2f 0x26fc19385b712aa 0x28443b246a592a6) (w 0xf644e84765884a 0x256c4a988b90612 0x114c06789cc9117 0xe6420e881b08b2))) (q (q (w 0xf644df87651116 0x22e44a9895b0612 0xef64df83bd077e 0x254a3b2c91908b1) (w 0x254a445c9cd019e 0xef64df83bd12e2 0x107421284531115 0x114e22c832712a6)) (q (w 0x115a445c26904a5 0x22e44df895308a6 0x255631c884a88a7 0x273611585330d72) (w 0x3641dd89d989b2 0x22521dec3bd0dea 0x209c229846d0016 0x1d7c192895b14ca))))) (q (q (q (q (w 0x22e44a989bf077a 0x27042548a9a88a7 0xef43af832512b6 0x22e44a983df137e) (w 0x114c1de875f0b6e 0xc2400886808b6f 0x1a944e0835f0952 0xf7c1ec85b70846)) (q (w 0xc9445c895b08a6 0x254c4df83bd0ebe 0x148c2ca43bd8906 0x16de1ff845888a7) (w 0xe8a305c60b03fd 0x16dc18446a580ce 0x108419d87648b6f 0x234417548b9884a))) (q (q (w 0x6e406c82d111a3 0x165c1088213042a 0x8544c280d892a7 0x16bc13c495b8b2e) (w 0x83c0dc89a90c4a 0x1d92312c24112b6 0x32c1de498587b2 0x26fe5ce84229353)) (q (w 0x117422d83f91689 0x266219cc3391383 0x4c00889e71366 0x74a4edc3bd0196) (w 0x9a412849e982da 0xe82508c55b0aaa 0x2ec64f38b459762 0x279c46ac8d50741)))) (q (q (q (w 0x53a5e1c327143a 0x18c4d883bd0196 0xf7c2ad4bc7877a 0x1554134855a9793) (w 0x7644c5426987be 0x9a4128855a9797 0x18944cf426987be 0x254c0bd8a0d07be)) (q (w 0x1ce408387ab01d2 0x1f6406581510206 0xef44d2806308fe 0x28fc2db46258902) (w 0x1ce40c989528b6f 0x41c08181430f56 0x269424083bd01d2 0x28fe31289a1178e))) (q (q (w 0x268451f80631185 0x12043ec83bd0c4a 0x654147462588fe 0x2f1e0648150947f) (w 0x2f361de862500d2 0x9f428184bd0a65 0x1fb447c86a112ce 0x212c524862f0c6a)) (q (w 0x1fbc38283c301b2 0xe9410a80770372 0x84c1a6836506be 0x29e44f383a10422) (w 0x2f3406580130022 0x165c0a681510152 0x18941de806908fe 0x156c31387f094f3)))))))) (q (q (q (q (q (q (q (w 0x6e40e9817304a2 0x189e3f787990b2e 0x8e4120855b0fe1 0x1294313820f12b6) (w 0x1fb41a6836508aa 0x540cb879913ce 0x24a439d89530326 0x41c08180e908fe)) (q (w 0xef4312806914f2 0x287422a89e68c4f 0x41c4ed8627064e 0xef4312806914f2) (w 0x1a40658bc28c4f 0x256e06d815e92a7 0x189c3fa89530fcd 0xef423f847d0c4a))) (q (q (w 0x32c441814e8c4b 0x1282313c857077a 0x6f40468241153a 0x9f413c84c7037e) (w 0x217447c882b03f6 0x220e0c082ed0c5e 0x108a4edc2d105d5 0x29e61938a1d07ee)) (q (w 0x2bb2441c21f1105 0x1944b74a9d80ca 0x85c0de85a895db 0x18e42da82e7056a) (w 0x1a6c34f823f0476 0x6f60c08597098e 0x8e412082911341 0x8fe31181fc842f)))) (q (q (q (w 0xd6e289835b0a19 0x1b0426b89671371 0x1264253854b09a6 0x6e40df8a250a26) (w 0x120431287810b2e 0x87c06c4623933e 0x2b8c00c8623047e 0x11541ef899f042e)) (q (w 0x3c3818425078a 0x51c3d58057001a 0x189c1de80e9020e 0x1e0423f87d90086) (w 0xef210bc4810c4a 0x85e00582170296 0x85a11fc32509a9 0x1cea10bc3bd00ca))) (q (q (w 0x6fc4c982d108ea 0x117422c83650fde 0x6f44f84623843e 0x109424c830b0656) (w 0x272c4cf83df04d2 0xef20dec2d11342 0x26723c0c217029e 0x41c49481bf05a2)) (q (w 0x5341de859701d2 0x1fbc3128783077a 0x26c431383a306ca 0x267610b80d908fe) (w 0x4c4ce8a770e75 0x11fc10b8627077a 0xe8c19c839e842f 0x85e10b87808673))))) (q (q (q (q (w 0x85a313c31f0611 0x85e1de87810196 0x152a3c0c3650a25 0x261c06c499d878a) (w 0x262a4c3c2910472 0x23dc5d4417f82fe 0x23de10b83bd0282 0x23da4cfc2230df9)) (q (w 0x85c1de8141174e 0x23de28a85108283 0x169211ac1b90469 0xe041e145f98bf2) (w 0x272e48981fa9343 0x5425d3c24104f1 0x5060a083bd1352 0x12cc25a8b510ffd))) (q (q (w 0x282446a8a649353 0x105444a48d5864a 0x22140fd4bc387ee 0xbd4255898a979b) (w 0x2f4619284d2979f 0x108a5e9c4810fbd 0x23425eac345067a 0x6fc06c82d10442)) (q (w 0x18945138597144a 0x28341ef84a706b6 0x12043d589870332 0x283422a8625134a) (w 0x41c3d580e9130e 0x54408184810e72 0x261e1de8141134a 0x189451381bd01b1)))) (q (q (q (w 0x1ce43b687cd0fba 0x12043d580e90206 0x26941de8151020e 0xef40658141130e) (w 0x189430b8a268283 0x3c26a41bd93e2 0xf7c2544617801a 0x261e0078617084a)) (q (w 0x1094210831f0b6d 0x27c618f84228b6f 0xc22512c43502bd 0x261c51684d317aa) (w 0x16dc1ec800d001e 0x50c4d28bd3037a 0x85c1de8141028a 0x6f65ea84e4828b))) (q (q (w 0xef40a080650289 0x50431288f48283 0xfec13980a4828b 0xd431185950262) (w 0x40c0a984750a2a 0x16fc39d850100da 0x182416582d10d46 0x6fc0fe89930c06)) (q (w 0x165c1a683650fde 0x40c23a845a806b 0x1fbc47b8530814b 0x18d40dc81bf12ce) (w 0x1cec16889db1326 0x24a406c8035014a 0x215c4d88217077a 0x514111847f0282)))))) (q (q (q (q (q (w 0x8d413d40358776 0x18bc42e88f903fa 0x3243cc823585da 0x2a40a2822301b2) (w 0x215c1de810702a2 0x4c26a45b78282 0x11fc2db80348c07 0x16de0dc88f6806b)) (q (w 0x26c41de80650069 0xe9429840358282 0xe7c311c5150c13 0x259c3f789b30a22) (w 0x264c31a81b9037e 0x5044d882d105d6 0xce247ac1450442 0x1fac4c3c9b11366))) (q (q (w 0x50442b83bd020e 0x8d61108234934b 0x8d44edc0c90f31 0x1eb408381510152) (w 0x55406c873b11ea 0xef401a870500be 0x50442b89b1042e 0x2f1a01ac47f028a)) (q (w 0x8e451b4235820e 0x8d43cc86df0586 0x8d608381510152 0x54447ac0a9146d) (w 0xb2411c89db020e 0x3640838151046a 0x10c23f89a50c4a 0x50442b83bd006a)))) (q (q (q (w 0x189611080d8846b 0x26cc2888623155d 0xad40dc81bf0fde 0x18bc31a862112ce) (w 0x40c39d82d105d6 0x215c4d8859701d2 0x11fc31282351252 0x3640a083bd028a)) (q (w 0x5044c388568c47 0x135c26887ec930f 0x14cc0bd8499097a 0x1a844b381fb0a06) (w 0xbb4317863510ba 0x3642cb83a50732 0x188c4c387ef037e 0x24a43f580350086))) (q (q (w 0x51423f8625046a 0x12f60a089b1069a 0x1c14441896f0fd9 0x1dbc168873b02aa) (w 0x2f1c3cc830b0f9e 0x8ec28b8bce9107 0x140c0be80290122 0x7ec15a82b10a02)) (q (w 0x18bc42e86210d42 0x2f1c3cc888305d6 0xce41a684bd0742 0x1dbc42b89b10b2e) (w 0x261c3f781bf01b2 0x1fac01a80430c46 0x11fc31282351252 0x5041de8217028a))))) (q (q (q (q (w 0x366064828e806b 0xb220a0c3f907c9 0xf743b241458dbe 0xdf428942178612) (w 0xecc37342358a1e 0xac63d586fd0e9e 0xef602580510de9 0xef43aa80470e05)) (q (w 0x12f64a38038877b 0x25922cbc3b30a65 0x2edc24b462180a2 0x2ec2074623875e) (w 0x1d5407787388c4b 0x2ec52646a18f56 0x1b9e1d783928dbf 0x190a42bc2210f79))) (q (q (w 0x1443a8488393ca 0x2b8440c49298f7a 0x144c287834d0a2a 0x16a42fe4947875e) (w 0x201c0bc49878386 0x26c63d98178934b 0x26ce05e8063029d 0x276e107800d0415)) (q (w 0x1d740bc49e5838e 0x2b860e38178944f 0x1f140bc4bb78f8a 0x64c061829097a7) (w 0x2f66031815097af 0xa5a431c8630ae1 0xa060d382630502 0x13525edc329002d)))) (q (q (q (w 0xc443df4bdd8946 0x128c2664bdf8f8e 0x2f8e13582c097c3 0x2f960d581a70415) (w 0x1ac25f3c56b0b29 0x18c1094be982ae 0x2fb641584c297d7 0xa5a5f7c2dd1679)) (q (w 0xfe41f14bf1834e 0x2fd6131825297e7 0x7244cc4bf78586 0x14742874bf98426) (w 0xb125fec1c917f7 0x2f8a5ffc1c713ba 0x64c1094be384c6 0x300e1dd8a609803))) (q (q (w 0x1cca602c3210861 0x1a5424f4c0788ca 0xa4415f8212893f 0x2f660658bd89813) (w 0x64c1484c0b820e 0x303e0808bd8981b 0xb0a608c3af0929 0xc443cb4c1384a6)) (q (w 0x305e24d87a0982b 0x1e404083850081 0x3944c780dc870b 0xb024c7c0bd0042) (w 0x7345da4c1985b2 0x306e0e68512976b 0x2b2260ec0111145 0x11445f94c1f896a))))))) (q (q (q (q (q (q (w 0x30860cb821097e7 0x6245834c238c2e 0x62402c8208984b 0xb9a613c22f0413) (w 0x2c5c14c29936a 0x30ae16e82c09707 0x884616c4d90a5d 0x103448a8390985f)) (q (w 0x20e616f88388723 0x24563b185790eb1 0xd4c581865d0725 0xd44374b03890e) (w 0x30ce2bb885e9863 0x20ea61ac3530895 0x41422c4c37842a 0x6cc1a284e89873))) (q (q (w 0x30f60df84fe9877 0x30fe1a2833b10a1 0x94427481b3051d 0xd9c1818b4b0ace) (w 0xcac5648013002a 0x2d2e25183290646 0xc24541c3dd1505 0xc8c5a583631883)) (q (w 0xc225a5c4a30eba 0x128c3ae8363145e 0x31161dd8a669887 0xde41bf807d0dea) (w 0x2b240d78c4306ce 0xc8c30b8009144e 0x2d2c12682bf0396 0xca43aa830b0946)))) (q (q (q (w 0xd8c1f14b4b869a 0x274c19583230612 0x128c3ae8b4b0ab6 0x310e47181fe9697) (w 0x2d2c11a83231881 0x8d41b384a30eba 0x8d619484a31696 0x1d7455b84a31621)) (q (w 0x10325a5c2351616 0x15942aa83c5175e 0x1d5c56484d7156e 0x1d743ac84871696) (w 0xca43aa830b0946 0x2ada5a5c2351616 0x8d4585875d1506 0x8d61918b4b0946))) (q (q (w 0x155c1268197039d 0x2d2e17e84e89507 0x13540b985671505 0x2722541c2350946) (w 0x88c0fd885d0d5e 0xd2430b807d0dea 0x7243a584e90686 0x2a0c51381e303ce)) (q (w 0x6a40bd84d70372 0x8d442884a309aa 0x5ec44482788e97 0x8e4125874d09aa) (w 0x147451385670aae 0x214426a81a909ae 0x128c3a5850f046a 0x1d2e1b2839e846b))))) (q (q (q (q (w 0xa22444c34309d1 0x8d43b149c984aa 0x6bc0d48210846b 0x31061888a589507) (w 0x311e0a6800b0295 0x10c2624c0510f2d 0x2382625c403013e 0x14ec5e048e185a2)) (q (w 0x189624686249783 0x2fa208ac4850229 0x33c6064be9817a 0x21b6213886c981b) (w 0x199a32bc48f0cad 0x122444046678682 0x2dd62468b749103 0x2f3a626c4830c01))) (q (q (w 0x15fc61e4bcf82ce 0x2a7e23f8a9e987b 0x263a4c3c163130d 0x15f4523498f82de) (w 0x27f624789fc948f 0x5fa334c5790cd1 0x12344a1417f82c2 0xe4624583909287)) (q (w 0x2122154c57b0551 0x11dc4364849891a 0x11fe23f8ae490db 0x1b9a36cc4850db1) (w 0x120460846e78902 0x188e240862295cb 0x291a57dc48115f5 0x12143344a47890e)))) (q (q (q (w 0x19a60348bb0890b 0x1525d8c1e90a45 0x2bca02ac5a30b7a 0x64c57145bd8016) (w 0x304622f845895e7 0x2b1e42884a3158d 0xce2627c49b0985 0xec439c433986ca)) (q (w 0x7a40e94c518de6 0x5ec1084c538416 0x64c1084c558086 0x133434084e898af) (w 0x135c185894898b3 0x3660c980d898b7 0x202a62ec0671329 0x13644044c5f89b2))) (q (q (w 0x318e1a9850298c3 0x1082632c1cd13b5 0x31c1454c6787f6 0x31ae259817898d3) (w 0x18aa636c24902f1 0x42c16245e98bd2 0x2d6e0338b5a8c57 0x16aa637c3df0aa9)) (q (w 0x116a638c0ed01d6 0x252c2534c73820a 0xb1416d8c6c98eb 0x1641094c778592) (w 0x31ee009828e98f3 0x440c68c6d0515 0x31fe5b3864698fb 0x1084212833b141d)))))) (q (q (q (q (q (w 0x320e19584d29903 0x2c1474c85894a 0x32264ef8c87801a 0xa22645c34d08b9) (w 0xf146084c8d832a 0xa3c0c78c6c9823 0x33c1474c8f8516 0x324e18887549923)) (q (w 0x265a590c3111641 0x90413d49978166 0x2f8c5f28c6a992b 0x6cc0098c8e992f) (w 0x32660c784cd09aa 0x5e264dc2d90585 0x1f7c0bc4c9d9006 0x1f840c08796993f))) (q (q (w 0x20ce41984c29943 0x124a651c0ef0e79 0x126c3fb4ca5806a 0xad62bf82b4994f) (w 0x2aa2651c0f91945 0x15dc3db497792ee 0x2bc39047b78af6 0x60430d47218176)) (q (w 0x3cc07c872c8c37 0x1d3c05887ac9953 0x2c43cc4cab8e36 0x1c9a390c7210e32) (w 0x32be0c08cad815e 0x257a3ffc7ff02f1 0x1d3c05780470302 0x32c638d86fd0f6a)))) (q (q (q (w 0x238e0fe88e30725 0x190a659c34d0a01 0xf7c45c4cb59396 0xcf41a2880e9173) (w 0xcf45be8b30867b 0x28161ef8459140a 0x9f251cc48f1471 0xac5e54cb78176)) (q (w 0x10925e5c1ff03f6 0x271c6174c05980a 0x14dc2614cb98442 0x157448645378ade) (w 0x281c2b782790986 0x2fea486c8410b5e 0x72c4594bfb8396 0x16f450688a29977))) (q (q (w 0x8841754cbd87be 0x31f663e828e997f 0x330610f804712a1 0x8c2661c6130d91) (w 0x6b41184cc58356 0x1562663c07f00f6 0x141c4594cc9849e 0x27542ec4ccb94ea)) (q (w 0x3336188839493ab 0x21e2511c1731445 0x117c09748798336 0xc5e18b87d8999f) (w 0x8425b6c03516d9 0x30bc3df4cd18312 0x13bc28687ee99a7 0x13be1a684990a2a))))) (q (q (q (q (w 0x9f266ac3650fb1 0x18bc12388f9011a 0xb9a614c2e71852 0x2aea421c5731086) (w 0xf342504cd789b2 0x18ec3208461088e 0xd9435486ab0fce 0x7843ec850d1022)) (q (w 0xed41d7851509de 0x19e4299852f076e 0x1f3c2cc860112ce 0xd43f784990fd2) (w 0x18ee0e6883889df 0x18bc320c03510bd 0x40462346ab85d6 0x1b8e01a86e299b3))) (q (q (w 0x136443dc03510f5 0x337626c86ea99b7 0x128434a85ad059a 0x336c63287ad0af6) (w 0x88411282290f06 0x1dbc3f48acd042a 0xe8266fc7bf0fde 0x32ca4e1c05b1386)) (q (w 0x184107839f0372 0xd455187be9967 0xebc65987d899c3 0x1c1443883a50a52) (w 0x854110822b0f06 0x337c2cc86a719c2 0x14ba659c7bf006a 0x270c3ec4ce1938e)))) (q (q (w 0x25ac296889d074a 0x8ac3c1870512d7 0x13b467082150442 0x337c26c87bf1966) (w 0xb0c08383e29967 0x338e01581c499bf 0x3396116822f123d 0x338e0fd8ce303fd)) (q (w 0x82a568c19715a1 0x32624f4cc5913d2 0x32660ca8c5902da 0x6bc0d98b83147d) (w 0x339e46b819518b2 0x33a665987ed0932 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134346),(12,12215115830),(26,95),(28,11677712430),(42,193138595101796551330933891082),(82,120410080534685),(86,1693421087574777939),(108,101167352111263),(138,1540294300586926102),(160,133055739773139),(162,8633927509641927180442),(181,14905419600110310195234),(191,2089335797133173826439968242941962),(193,1324114368627277863),(194,1324114369164148775),(209,1445681871819456526),(221,264949393987766175309473579026),(222,128108541436054),(224,25234841716),(225,10994520702001000833034),(226,10994736881380184383498),(248,129206173802669),(260,792729753094529169),(267,8966144560948097646746),(269,1058459725644292241),(281,11879694480),(282,1058472916629209118),(287,1040455773166624934),(290,14757656497436332810258),(291,11289920815357093109778),(306,102816485294234),(308,8966135553749580988598),(312,134702725243050),(320,12416606375),(332,12416630936),(333,175926222905361),(340,7505387856700126030729720984199195),(344,62266542610596733110403098),(345,4501428925339412086810),(346,11585037196439035658266),(379,6912983132),(381,14794739153262386675778),(393,1468220762757857351),(394,1468229558850879559),(395,827042481593066877062144933960),(412,8670996655768945770638),(414,1094502817254269129),(421,134706483552362),(423,118211593429015),(424,134706416484531),(426,73450951463264434129682638),(428,12175256455500821782538),(429,1058470170803519662),(430,12175328519691929477130),(438,27649384496),(443,127008760471623),(450,53199082463666751791022216),(456,3210102807980673679430),(478,927828394320977935),(483,14942313105852063088706),(488,2891880),(491,12470512453668838203410),(534,14564376728),(535,819754099772031030),(538,8412683683694915084441),(548,118761685909711),(553,9003065071243036688556),(565,247616118703174372530829410332),(567,1026942225773822109),(569,127008090284191),(575,1540278906819895321),(578,4243165518152533065754),(584,114363102470286),(590,194620672491619),(591,224308023312483),(592,194621209395299),(594,15705358563),(595,16242229475),(596,16242262243),(606,113261375897646),(608,117269494144196338226946082),(610,6912786470),(615,1044962122311262374),(621,1504258906229694538),(626,15638249672),(627,15638249640),(628,15638003880),(631,529875212962819176265922617392),(652,123616354638624696635285538),(655,133605830910133),(657,130307833036972),(667,113652235466537901526671398),(670,206723622551606),(675,4501528034770401607762),(689,1675403390463148084),(693,134706416484532),(698,25233883239),(705,14352120894779474788410),(712,3448936),(715,1657381842778980369),(716,28455157854),(717,1751936541212688394),(718,227052842532886),(719,1769950939722170378),(720,23624032287),(721,1787965338231652362),(722,14315123789751604543522),(723,2312442300355490579888528234397714),(724,1823994135250616330),(725,1842008533760098314),(726,15089887040847405711394),(727,3449143),(728,57179973886000),(729,235851553144912),(730,3547451),(731,129206173147179),(732,8670992143371077992590),(734,14430126223),(735,3514641),(736,127007553347729),(739,3318037),(740,3350805),(742,3449113),(743,3514649),(744,3547417),(746,3350811),(747,3416349),(748,21475369007),(752,3514655),(753,8707921672962785788108),(754,14499591230488700059682),(755,14647165183078376472610),(756,11695686131284848214050),(757,8671010157771131052174),(758,14610375311811408511034),(759,133606032556210),(760,3186983),(763,3350823),(764,11031603344631304355874),(767,3350827),(768,28723593310),(769,127008760971415),(771,20334985310),(772,202324166148144),(773,3837283081693209870350),(774,3186995),(775,113808983597127),(776,1382641371768307722),(777,3350835),(778,2892087),(779,15503999119),(780,157786227572816),(781,3837386676579804241942),(783,3547447),(784,4501428935783967088662),(785,5302206478),(786,1540278906819895327),(787,8523422700980582056135),(788,13208332681418425950255),(789,8043627195683057156252),(790,16443400371),(796,3547457),(797,1058466321506099357),(798,247613398103517356855681761290),(799,15053097169580437749818),(800,3383418),(801,28992028766),(802,63778654502992),(803,15052993570294320398402),(804,3187015),(805,114363102445735),(808,3468402261005659488278),(810,3252579),(811,1288072926217846801),(813,3481935),(814,3514703),(816,3187027),(817,3318099),(819,1089990971021205705),(820,8634058125027579388063),(821,3449175),(823,3514711),(825,3383643),(826,2842911),(828,3514715),(829,71032804608569404544401561),(830,1288077325875011610),(832,127008761258150),(835,67076518281296),(836,133053592027315),(838,37178785752499914044407826),(839,1040455772629704902),(840,549486987993079839),(843,8634067138824441004186),(844,2941263),(845,3800470670434248310822),(848,7600896314770914394139),(849,3416427),(850,113813011087535),(851,3481963),(853,67074571862064),(854,1089973926376063130),(856,87971601760401),(857,51683221266491),(858,1040456873416392902),(861,3383667),(862,3416435),(863,3449203),(869,963872583026606138),(871,118208238706833),(872,116560246276245),(876,1540294300586926150),(877,100617260548239),(878,175926223003677),(879,3468379729264902397966),(880,1053945129088696474),(881,8187813948),(882,7933045790085596438542),(883,183623744045070),(884,27918286942),(885,6979854396),(886,486432744583692336),(887,43982545698838),(888,4280068011299847987225),(892,202317052379184),(907,170436315242518),(912,963870386016215063),(933,1058466322915647630),(946,1026941125658214554),(956,14942272563556993196059),(957,8966104026902922125513),(960,1058470171944542378),(963,114901045690390),(964,3468235611326772355086),(965,59379936526353),(966,194070782279728),(987,128655343706227),(1023,1035926881885814886),(1031,1094495120471548102),(1032,1639370194860736556),(1033,11677343761),(1034,11678122033),(1035,1504246261309063238),(1036,183623744045126),(1037,125359158403281),(1038,128657491705979),(1039,113813011112078),(1040,1612398074985767010),(1041,1026938926232289433),(1042,2892063),(1043,1040450275608510671),(1044,11142049619144025038865),(1045,3383655),(1046,3383583),(1047,2629919),(1048,1445707159513022486),(1049,1364647868610920486),(1050,549490835948273712),(1051,1058459725644046478),(1052,120409073991837),(1053,29058670640),(1054,19260776496),(1055,103366643826715),(1056,3449209),(1057,57178967212080),(1058,21542895720),(1059,1396163716932059167),(1060,391858249638559769),(1061,21475368977),(1062,119311240405144),(1063,1026937277300465809),(1064,1094503917638443206),(1065,118761685827727),(1066,1103511116020621519),(1067,113254932553775),(1068,127008023134361),(1069,1026940026482163865),(1070,3383599),(1071,27716960350),(1072,2351220),(1073,7785398364),(1074,25300811856),(1075,7785398352),(1076,23622975519),(1077,118761685852310),(1078,1094492921246490777),(1079,8188051548),(1080,8188051536),(1081,1040428282691272873),(1082,63778587426886),(1083,126453501706321),(1084,3427974836415235819003942357270562),(1085,999528),(1086,8188231774),(1087,3481959),(1088,1288079525166702606),(1089,4501428925339412086826),(1090,2629935),(1091,1103515514000031955),(1092,15638077608),(1093,134706416238771),(1094,1058466873409683663),(1095,57180913270801),(1096,1094495670428688586),(1097,1026940026280878283),(1098,8412692695292820635790),(1099,2482463),(1100,113813010628679),(1101,3023183),(1102,202317388120143),(1103,3547423),(1104,269902968788159846498022473772),(1105,1058448728514674830),(1106,1058459724436398255),(1107,11142297321521979711530),(1108,101167352111254),(1109,74055672631994579234283722),(1110,1040440377856114857),(1111,3023151),(1112,114363101986887),(1113,1094478076094898346),(1114,108205613165563492789141574),(1115,23623090193),(1116,8966144560948835467414),(1117,11142315338119512449038),(1118,27649622096),(1119,127558852591791),(1120,8043712770668483002454),(1121,968374535870169230),(1122,118211527385238),(1123,486445391182159942),(1124,7248609328),(1125,1364642366220353550),(1126,102816283074587),(1127,1288059732078305294),(1128,36874635845224188527067162),(1129,7490080713748104462364),(1130,8523422700980246069390),(1131,1044962122311065775),(1132,103914385440826),(1133,932341340871843994),(1134,3514721),(1135,2892097),(1136,28413151322177056440451101),(1137,232756908816962640674497576974),(1138,549489738181656602),(1139,3416379),(1140,1040449725382910154),(1141,28186722398),(1142,120410416455834),(1143,3481903),(1144,1445681871819423758),(1145,3984857034282886316046),(1146,680079281552244784),(1147,129206173646957),(1148,3383607),(1149,2629748),(1150,2629943),(1151,2810167),(1152,157783609884694),(1153,2810143),(1154,3468379737511575150618),(1155,3383639),(1156,238047958810646),(1157,2547999),(1158,15533252941954410799142),(1159,1292563332980850710),(1160,4501428918741536915470),(1161,3547439),(1162,1089990967195295774),(1163,1040432131183337622),(1164,125359158419656),(1165,2892119),(1166,932341891634380959),(1167,963869287847886934),(1168,14315123807345938333762),(1169,16309330098),(1170,423388946870272048),(1171,986391133402873998),(1172,927828388952268815),(1173,1058448728581857446),(1174,1062978718233223343),(1175,932341340804694166),(1176,1094504467595583658),(1177,3383631),(1178,2892111),(1179,1067478470241165512),(1180,3416411),(1181,968388282987126926),(1182,2744607),(1183,134706416525492),(1184,2941271),(1185,391851652568784910),(1186,197367639392326),(1187,8670987621623065526320),(1188,1044962120432017583),(1189,1040432130981970062),(1190,8929061886975671803965),(1191,196819494158374),(1192,3468280646223534407694),(1193,1026938926433427615),(1194,29058670609),(1195,8633787858466026315806),(1196,116560246309013),(1197,977382834770772112),(1198,16309330130),(1199,28411527860064937010446350),(1200,8486340030308973068315),(1201,10551947485560401289245),(1202,549490833666261006),(1203,3481969),(1204,14295900304),(1205,64684025391506263240409174),(1206,7248609359),(1207,127007553347726),(1208,118211460325521),(1209,716158662750707862),(1210,1053962723422486682),(1211,8412710711890890293448),(1212,8486484158686758821927),(1213,103366642786347),(1214,118211393175694),(1215,3375208),(1216,113812742193233),(1217,102816753819802),(1218,8412701704141745488026),(1219,19949416053143706691321866),(1220,1094477526070509718),(1221,247607957051759260403119570954),(1222,25233875029),(1223,6789163015433742418073),(1224,226503757889584),(1225,2398346971951317467150),(1226,114363102060686),(1227,468422193693638681),(1228,1053944579131490446),(1229,824246703410585742),(1230,13651540941144370987058),(1231,837748699420827695),(1232,121510062260368),(1233,990912328639144095),(1234,1089970077414260850),(1235,66196326350660617758793871),(1236,125908511481958),(1237,113810192195734),(1238,129207783759915),(1239,1058466322848465038),(1240,837768498281513018),(1241,96218006151321),(1242,176475307655206),(1243,292764215704682534),(1244,202317119217681),(1245,3080295),(1246,184175177629744),(1247,8929206034605851328662),(1248,8412701700842472407194),(1249,936862533759131793),(1250,1058448728581857422),(1251,24763703344),(1252,8929061902373466046630),(1253,1950085030084952102),(1254,57179973885969),(1255,111830139837875022511693879),(1256,1026941125658230984),(1257,133605831123122),(1258,292764215704674326),(1259,292766964819312662),(1260,56630218072081),(1261,11812593834),(1262,103915594293390),(1263,96218677321870),(1264,134706416500947),(1265,7711671378445182664856),(1266,102816149790893),(1267,932356186829086879),(1268,70730683861133642712866982),(1269,133605831155925),(1270,986391134678106271),(1271,1288079525166702614),(1272,1040450275608436886),(1273,1053968764360220736),(1274,3080437),(1275,1058466323049865370),(1276,3080425),(1277,1441254697042395201),(1278,355825054573084689),(1279,113810661957786),(1280,972895730905194646),(1281,8080624275417260540046),(1282,8966167083895043580058),(1283,3449191),(1284,1040449725315760270),(1285,15680281961188467228714),(1286,14430126247),(1287,1026942225639637192),(1288,1094498968359354550),(1289,936862535503962271),(1290,87420771614784),(1291,113813010833550),(1292,1094477526070542490),(1293,99517681959056),(1294,118211594543254),(1295,986391685037965469),(1296,100616455241779),(1297,12416557208),(1298,564565645204101074993215144080),(1299,810742502202261534),(1300,111611974123661),(1301,1094495120471548054),(1302,129207314784410),(1303,1094498968963555482),(1304,1058466322915647686),(1305,23623327836),(1306,118211594494102),(1307,292764215704682518),(1308,2914918868503522131982),(1309,4538290900382188257302),(1310,133605495554226),(1311,1040432681274695830),(1312,1288077324264357913),(1313,1094498968359362743),(1314,8188051521),(1315,481935743771099215),(1316,127007620407462),(1317,8634067138824709456076),(1318,3468235611326772330510),(1319,12282306713),(1320,7785160764),(1321,986391685037965471),(1322,25234940137),(1323,8966176092744169619654),(1324,47834125090838),(1325,193528677974096),(1326,43432789884945),(1327,6980091984),(1328,6912983120),(1329,68916704768358342830153928),(1330,1040449725517127830),(1331,43985767317574),(1332,129207784661197),(1333,129207784562893),(1334,936862535235395729),(1335,8375664079363223412878),(1336,716156463458951310),(1337,986402131606118542),(1338,1099011914909311159),(1339,986376289995956366),(1340,118211795869846),(1341,599233709292125307270466224332),(1342,102815746965565),(1343,157783609982998),(1344,196819494387782),(1345,128104850071694),(1346,8634058125577939419334),(1347,193520355369033),(1348,846779546229530781),(1349,227056869425211),(1350,423388396711567382),(1351,1094477526137757862),(1352,127005942538390),(1353,1058472920723611790),(1354,15638003897),(1355,2941032),(1356,94905178255162380384550943),(1357,1040456873416532166),(1358,113811735707807),(1359,391857152744415257),(1360,486445939662864454),(1361,67076518060080),(1362,4501428924789052227610),(1363,549490835277103126),(1364,14497276114),(1365,113813011087441),(1366,113813010128967),(1367,13960339658),(1368,202317387915312),(1369,12349530290),(1370,36875705895992052263763999),(1371,1067482319605629128),(1372,24763940944),(1373,2629736),(1374,289712427268365160154757873716),(1375,824256049930616982),(1376,423388948346847254),(1377,109413689344166),(1378,1044962122311065769),(1379,133606435258599),(1380,15571149026),(1381,127558852821199),(1382,6912745520),(1383,15503999081),(1384,127008761307311),(1385,534854176828936409132123234440),(1386,118761685901462),(1387,127000640020519),(1388,127008023134358),(1389,127008023134367),(1390,549490833666293782),(1391,2941275),(1392,8412557569709665771688),(1393,1089973376687325334),(1394,23623073871),(1395,990912328102273183),(1396,1040455771018805398),(1397,986404330831208603),(1398,127007553347743),(1399,86446313656242191148179487),(1400,120410079993883),(1401,1089973376687399062),(1402,1089998115900416150),(1403,1089998115900416159),(1404,127008760471591),(1405,8188035151),(1406,125359158263965),(1407,13651612998738408783922),(1408,2744641),(1409,4243233072146473934862),(1410,8929206035155875692742),(1411,96768768655505),(1412,127008761110687),(1413,1094504467595583690),(1414,25234825442),(1415,8188051535),(1416,133605831139541),(1417,972895730301067417),(1418,1044962121573015718),(1419,133605830860978),(1420,133605830877365),(1421,127008090284215),(1422,8296332500252484433236495423520786),(1423,846853145309238580850876645446),(1424,3813882065134531191873953630735951853125124130),(1425,130307833053387),(1426,1058449279075868826),(1427,86446313656174570914635807),(1428,6775141880085588885621298107613254),(1429,127008023134391),(1430,127008090284182),(1431,118761685434439),(1432,133605361385687),(1433,51683221053500),(1434,8929215044004330766538),(1435,127005875388566),(1436,206723689791654),(1437,121508585685146),(1438,8929070911221921120426),(1439,175933538566209),(1440,391857152744218649),(1441,10551960978765486702617),(1442,8634058125027915120782),(1443,1094478076094898330),(1444,986391685037899935),(1445,15638044840),(1446,133603213639863),(1447,932332544577454225),(1448,1044962122311327951),(1449,1058466323519676623),(1450,8929215044004330725581),(1451,995415378108162204),(1452,8670996651920655474888),(1453,127007486197935),(1454,1094503917571219669),(1455,1053942376617959478),(1456,8412701696994047139994),(1457,846849518089057877544720253000),(1458,1062970472500002995),(1459,15089887047994768236578),(1460,127007485706321),(1461,118211527385231),(1462,5369241648),(1463,129207314809039),(1464,113261912137782),(1465,11437508310083813433366),(1466,1288077325875011598),(1467,114363101986891),(1468,113810125045910),(1469,846837429605624984548132773910),(1470,1026942225639629000),(1471,58830181072987),(1472,1058448728716075162),(1473,11812593815),(1474,23018995743),(1475,1094503917571096746),(1476,127006881923177),(1477,206724495196338),(1478,23689961520),(1479,14564376781),(1480,103916332564659),(1481,113812742193227),(1482,133604757094517),(1483,127008761307319),(1484,127558852665510),(1485,127558852665527),(1486,133055538471123),(1487,29058670652),(1488,238048629973021),(1489,109413152407694),(1490,118761685827751),(1491,1396179110363324454),(1492,1026938926433222798),(1493,1044962122311000233),(1494,936862535235526815),(1495,2809960),(1496,130307833036971),(1497,8670987648019868508330),(1498,8670987648019868377263),(1499,6899893027719043416128),(1500,932341891634348177),(1501,6912745519),(1502,1288079523287638030),(1503,8523422699330979070151),(1504,1819521877275213875),(1505,8412692696942356586638),(1506,3448935),(1507,100615985512590),(1508,1094498968963571890),(1509,411077715929231053555777641852316439298066),(1510,1445681871819456550),(1511,3652689537967054798858),(1512,1044962121573064870),(1513,98967590600768),(1514,128107534688406),(1515,100617260753049),(1516,118209245339802),(1517,8523328098446211137672),(1518,1094503917571063974),(1519,1035945567341568064),(1520,1094503917638443174),(1521,102816753819818),(1522,101716571013289),(1523,8929287102147990094004),(1524,10671562897),(1525,96218677297311),(1526,1860043827621675046),(1527,8929066404873380405418),(1528,101717040857255),(1529,121510397894811),(1530,133053323591859),(1531,8929070911222122463386),(1532,837765749569536142),(1533,129207784399021),(1534,129207784300717),(1535,842269349196808334),(1536,100617059385486),(1537,6912983057),(1538,8006855318472156709014),(1539,837755298839748666),(1540,56524034363536096271450254),(1541,986406528444915871),(1542,118209782366383),(1543,968376735967207581),(1544,120406858768467),(1545,8929070911221921120410),(1546,7600878270131204579382),(1547,8486321992267675230262),(1548,102816485359786),(1549,1058470170803527855),(1550,1058448728514551950),(1551,15504023778),(1552,127005405601934),(1553,127008761053359),(1554,96768768680081),(1555,96218677321873),(1556,6206699608693626655696123576320038),(1557,102816283992234),(1558,202317388111920),(1559,1657384043412987951),(1560,999516),(1561,227056869531742),(1562,856691383371008017142481805338),(1563,29059588161),(1564,990912328639144093),(1565,15638143161),(1566,13355929156955920621615),(1567,1094503917571219657),(1568,463918595744325654),(1569,1508732266602610702),(1570,43435675926545),(1571,10738720922),(1572,7600878243190485016591),(1573,977391082450165909),(1574,28723593247),(1575,13208386729564038815782),(1576,927827294809628700),(1577,8744810635517526139046),(1578,96768767614991),(1579,100617126535310),(1580,127008760987814),(1581,1040432130981437511),(1582,114363102257303),(1583,133056342933609),(1584,128658296356969),(1585,109412288162616967747461162),(1586,129205167063215),(1587,1103500670391722134),(1588,968375087236792473),(1589,124806650757288),(1590,8412557571359201657000),(1591,1099011914909573335),(1592,15089733908563597959195),(1593,990912328102273181),(1594,8929246549407895470222),(1595,68915671624569631903293594),(1596,96218677297297),(1597,109413756493990),(1598,8412557571909225906326),(1599,2028448957264014187378789700739106),(1600,8412710711340798935190),(1601,127558852731046),(1602,1053969871388991654),(1603,12349530255),(1604,828762948495556777),(1605,120410617364555),(1606,1040432681274720431),(1607,69823878640316744065187990),(1608,118209849516198),(1609,7600770183740147687454),(1610,1396179110363324438),(1611,8375664084311025746090),(1612,8523422707026218115247),(1613,102816485359770),(1614,1053941280395296874),(1615,927840490828922958),(1616,8486430115490425069607),(1617,981870484633411611),(1618,2883676),(1619,8486484121854260568154),(1620,711654509138894875),(1621,7896044219949998620695),(1622,8486186877128538316823),(1623,69518842685763405895426071),(1624,38219077798237607465094493431413473327),(1625,117654657196118),(1626,4501428918741536948262),(1627,1396163716931960863),(1628,59380540645423),(1629,8966176069101918019757),(1630,8966176086146227331247),(1631,175926223011887),(1632,3468280645673778593809),(1633,3055923),(1634,101716705263788),(1635,62870562861605474578579596),(1636,1099011913835569335),(1637,73753441181594519420231863),(1638,100949106390486919353589774),(1639,6936696433977169379421),(1640,96768768680078),(1641,13577767467951028092975),(1642,8670956120623251374158),(1643,2629735),(1644,102815075917981),(1645,999527),(1646,6912745532),(1647,64685353719232801715667103),(1648,59380607754288),(1649,747805852612901954708832616486),(1650,7896017208799139078230),(1651,127008761110703),(1652,963870937316089942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c5c2d681d5123d 0x62c13c82390476 0x135c27084cd02f6 0x19042bd88430fe2) (w 0x1fb424c876f0fd2 0x32cc24e86950f32 0x33a4176862f11f2 0x16b4270857283ab)) (q (w 0x21040ea82cf059a 0x1dbc3f482ed0c66 0x756659849d0d2a 0x23e4675c18304f1) (w 0xb3411d82e90c5e 0x17dc0ea822916ce 0x1dbc3f4849d0d2a 0x33a43cc81f51966))) (q (q (w 0x2d9c5d3849e83ab 0xba44f482cd02f6 0x2a8c2d7862f042a 0x13ac2bf88eb10be) (w 0x1fa4674879903aa 0x32cc3f684990ede 0x33520eac7ad006a 0x7ec0dc8513128e)) (q (w 0x1334265817b0616 0x8ee65987ed0932 0x1f9c11d84d71085 0xd442e885f0b02) (w 0x7543c182210f5a 0x1e0c11089910fde 0x1644302449f83aa 0x13bc0bd82a503f6)))) (q (q (q (w 0x16b40cd84e118b2 0x1a5424f82cf059a 0x12643b787e9093a 0x8843d68cb30fda) (w 0x1f6224fc1d50f06 0x135c29983af0652 0x7ec0bd84d5099a 0x217c32186af1226)) (q (w 0x88424f857f037e 0x12643d681d50f06 0x75601a8cb30fda 0x9e40bd86171145) (w 0x18bc16088f90472 0x1e6428782ed0b1a 0x12643f58c99039a 0x332a24fccb30fda))) (q (q (w 0x143c3cc858d0b0a 0x5a40dc87f11852 0x1f9c67181fb0af2 0x135c266823b02f6) (w 0xa7c3f684991086 0x127434a86130bfe 0x1e0c42f885d1966 0xd40ea87ef093e)) (q (w 0x5ec0cd8c5882d3 0x8ee2ff8ce30b5a 0x5ec12f81c10999 0x7062ff8ce30476) (w 0x8ee6708af903f5 0x5a40e081e103b2 0x1fa417686331082 0xa7c3f684990ede))))) (q (q (q (q (w 0x1e0c659849d0d2a 0x21740ea87ef093e 0x31943c1416986da 0x1fbc0b482150442) (w 0x65c266416983aa 0x33840eac4d70383 0x1fb424c8aa309da 0x7860b480351966)) (q (w 0x217c27684f90475 0x32cc3f6849910ba 0x7843c18169006a 0x12640ea41e186da) (w 0x13b44b58cb30fda 0x8540b4803510be 0x8843c1822b0e0a 0x17c40c1416983c2))) (q (q (w 0x1b340ea85728477 0x784110878302d2 0x5a665987ed0932 0x7562668a8318b1) (w 0x31640d98c7b09a9 0x5a43df41e1899a 0x127e55c853282d3 0x1f9c1b287d9075e)) (q (w 0x14340e687ad0b02 0xd426c85150a1e 0x2a8c26c8ce109db 0x13be67387ed006a) (w 0x29d4176855d1089 0x15fc2bb87ad0fe2 0xd455184ef0fde 0x1efc67387ed09b2)))) (q (q (q (w 0x20641bb853289df 0x1f9c1b287d9075e 0x2a8c27685810fda 0x14340e6834d0f5a) (w 0x24cc01a85150a1e 0xbb431a89670c5e 0x274c3f843778fde 0xc243f382390af2)) (q (w 0x5ec18d874b04f2 0x13342658a6b00c2 0xeec3f687d90e0a 0x135c26c83a5075e) (w 0xddc551852f0a62 0x23e401a87eb0fde 0xbb431a89670c5e 0x1c1467289c286ef))) (q (q (w 0xe941d783bb0fb2 0x13640e087ec89db 0x147c276853309ae 0x15fc2bb87ad0fe2) (w 0x18d44b383771546 0x13bc3cc803505da 0x12fc3f641c18f7e 0xebc40c81e10a66)) (q (w 0xd940fd87d902f6 0x143c28681b9069a 0x247a1bbc93310ba 0x1fb412581e1031e) (w 0x14742c28cd30aae 0x1f9c3f883770a2a 0x290a276c5810af6 0x1fc4277ca75110e)))))) (q (q (q (q (q (w 0x1eb41bb87e70af2 0x1fb21bbc78309da 0x27e426644ed959e 0x7ec0bd81810fda) (w 0x13e642e850f0372 0xdda2c8c6390bb1 0x6640f04377938e 0x271c66987ed03c3)) (q (w 0xdde3c183770a2a 0x14546708cb909d9 0xbb4319884109f2 0x1efc42f83770f32) (w 0xdde01a81c10f06 0xddc276c62f0bb1 0x1fbc0e087830f7e 0x5ec054898886ef))) (q (q (w 0x6e43ab81fb0272 0xb0c1608cdf01d2 0x290c12783dd0b12 0x1eb43f887e714ea) (w 0xd42bf85770afa 0x1e0c42f885d105a 0xf7418444f9806a 0x1f642aa870514e6)) (q (w 0x14cc40c855d0776 0x135426b830b0ade 0x5ec02184cd0d02 0x13c427981fb03fa) (w 0x1f9c2bb87f10fd6 0x2b3c67045f78afa 0x18cc42087830bee 0x17de176863512ce)))) (q (q (q (w 0x1fb426c81810985 0x13e43cc885f0bee 0x5a442e89331056 0xd40e087830f7e) (w 0x7043c184ed06ee 0x142c1cf41c18f7e 0xeec38280611296 0x1843a54377874a)) (q (w 0xeec3ec870509f3 0x1fb22fbc3a5075e 0x17dc251853309b2 0x16042bd87e70fe2) (w 0xd341b283168c27 0x1454490892d0c92 0x1254234846709be 0x17dc39d85330a62))) (q (q (w 0x15e425d87e70c76 0x1fa43e787f1094e 0xc5e30987ad006a 0xc5c25189bb0fd9) (w 0x18dc420896711ba 0x217c17686330c6a 0x7043df8783006a 0x1d2a18bc7ef1266)) (q (w 0xeec3ec870500b6 0x1f9c5b683a5075e 0x184e3f787f10af2 0x184c2518bbb0fd9) (w 0xc5c01a885f0fde 0x1f6218bc1c10f7e 0x125a1bbc3af06ee 0x17043824613806a))))) (q (q (q (q (w 0xe941d783bb0fb2 0xbb431b88dd0c26 0xc5c27584a50f7e 0x10c5bb41c18382) (w 0x7041b687be862f 0xdb602e814c8383 0xc3c0bd8bb90fb1 0x13640b48a810986)) (q (w 0x8ee11d85a4861f 0x187c1748ba7059a 0x18ee2bd86430c72 0x1e0a1bac3751141) (w 0x8543df82211846 0x5ec58346958382 0x5a42cc887f0986 0x1e0c1158705042a))) (q (q (w 0x13643df81c10442 0x1f9c2fb8a5e8fd7 0x1fb426c87eb0b02 0x1e0c01a87ef0d2a) (w 0x17de3df81c10442 0x18ec3cc837710e1 0x8a4112876f0fd2 0x1efc0e082210f06)) (q (w 0x128c3f8857b0976 0xddc66b87ec86ef 0x18ee3f780350bee 0xc3c24b83af0625) (w 0x20ac46e864d1502 0xb3436686d516ce 0x1fa431d82e90ae6 0x1c1410a81690ede)))) (q (q (q (w 0x70411087830456 0xddc3f684d90f7e 0xc3e3f780350bee 0x8541878c650f59) (w 0x1efc0e082210f06 0x1194343430f8fde 0x5ec54b84c28627 0x1a543f684d9160e)) (q (w 0x8843c1821502d2 0x1efc0e0822b0e0a 0xdde0cb8b0682d3 0x1e0c10a8169094a) (w 0x70411587050442 0x5a618784eb0f7e 0x1b9a0e0c6a709fd 0x19c4cc430f869a))) (q (q (w 0x17de0338c56892f 0x144231dc3610a21 0x8ac2cb469586c6 0x156c4e983e28edf) (w 0x1e6602182108f07 0x1fa6416867f15c9 0x217a3f5c3b518fd 0x210e4168139055a)) (q (w 0x1ba22f8c5f10b49 0xd4321485f806a 0x22862bf87ee910f 0x251e40f89a1073d) (w 0xc4a4b5c57b0fe1 0x2d42cd43138b02 0x220e0df88829343 0x5ac24e85610a91))))))) (q (q (q (q (q (q (w 0x1b142b149c38d26 0x271e02685a88d8b 0x7f24e9c7210ead 0x7bc28849e9912e) (w 0x126c2a54a5f83c6 0x2a5e0d98ac494e7 0x140a55cc4a31631 0x1ba624d86e90d46)) (q (w 0x91a18bc3170a01 0x174c07f46118c22 0x225c10045d38b46 0x19c1084897827a) (w 0x3fc2ea8664958b 0x104a07fc09307ae 0xe22eac2ef05e6 0x10c0bd81f70422))) (q (q (w 0x2443084acf842a 0x19c610461182ca 0x89e11382ec95f3 0x2db605d8a7f0cf9) (w 0x28ea16bc5e905ad 0x9c07145e9886e 0x2ee60e68c7896ef 0x2962610c17b1145)) (q (w 0x2592186c30d0756 0x30a63a880391252 0x1c0a62bc0670425 0x9ea63cc3bb075e) (w 0x1244b24c7f8c2a 0x32ce05989d69933 0x71c65cc22d041d 0x3126624874c9997)))) (q (q (q (w 0x1c52669c7710ba5 0x1c5620587210166 0x84266ac0510279 0x20d266bc22f030e) (w 0x146c31d48358442 0x15e42be880c8c77 0x2d665ac850c99bf 0x2d62670c51b0a21)) (q (w 0x6044884ab7956e 0x2d662bc86429223 0x33962bc846510dd 0x18425f6cbed0cfd) (w 0xc2c5c44ce984b6 0x19bc21c840e99db 0x21be300886f15ba 0x1f92677c95d100d))) (q (q (w 0xb02678c7e30aee 0x15f43f14cf383a2 0x14245914cf58fb6 0x2ac61108ab09647) (w 0x24a267bc5771005 0x1e345724cf98442 0x237c2ec4cfb875e 0x1aa267fcae519fb)) (q (w 0x119c32346a98b36 0x340e2d58d0188d2 0x310e0c08c431999 0x272204ac0950d19) (w 0x12b42b649c9831e 0x2ec3cd456d8962 0x23f465b4d058fce 0x17a621f85e89a0f))))) (q (q (q (q (w 0xbb2684c2d50b49 0x241c5bd4d079a0e 0x2dee345867f113e 0x124e5bd85e90925) (w 0x337c3fc85770ff5 0x16c0cc8bda8bd3 0x4ba3fcc01b0186 0x8844e5403b8076)) (q (w 0xee171803a9397 0x2dee04f82e10259 0xb5a5edc2dd1975 0x181c1004cbb84be) (w 0xa4c1258c688c0f 0x34361108aa29a17 0xaca687c2590c21 0x15dc3b142b38482))) (q (q (w 0x344e27d83929a23 0x9e268ac1990949 0x241c590497b92f6 0xc442634b219266) (w 0xb8c17089b09a2f 0x346e46c87349a33 0x2ad21e4c3c90c79 0x8e412787a7037e)) (q (w 0x6fc54c4ab58afa 0x347623287349533 0x15f407b83570899 0x34862bd87a69a3f) (w 0x313a691c1e302f1 0x15fc64e4d258302 0x15fc4064d279362 0x1fba694c7b70f72)))) (q (q (q (w 0x1f8a695c7f10aee 0x2022696c7ab0afe 0x15d43da4d2f8aea 0x119430c8bbc9a63) (w 0x1d842bf874e9a67 0x34de2be87f69a6b 0x344c0fe4d399012 0x1a2c33f89131266)) (q (w 0x1e442bf87a29a27 0x1eac028874e9a77 0xace2bd82b29a7b 0x1d6269fc57b0ec5) (w 0x23ca6a0c74f0b02 0xb0a479c1b90a2a 0x16043dc4d438216 0x15ec3fd4d458af2))) (q (q (w 0x1caa6a3cd450f5e 0x1e426a4c7230af2 0x21ba6a5c79b0b02 0x1d82249c0b10926) (w 0x15f461a486f9a22 0x34463fa8178986b 0x1f1a385c70b02f1 0x12c3834d4d89b2)) (q (w 0xc444a14d4f8fb6 0x354600589889287 0x20224a1c0511285 0x10926a9c7b50afe) (w 0x2a6c21144c98992 0xc944d485531aab 0x2ea26abc4bb14ca 0xc0c2184d5980b6)))))) (q (q (q (q (q (w 0x1f941d887109ab7 0x357e02886229abb 0x26a619289a91aa9 0x31626aac8890741) (w 0x12ec4d44d618022 0x27260b789c89353 0x108a6b1c4b50995 0x22843d64d65864a)) (q (w 0x1eac2c087da9143 0x301660284209acf 0x1eba6b4c3251129 0x319c2b54c07980e) (w 0x3c43d7493f927e 0x26e626c89b898cf 0x1eb26b5c223111d 0x6bc26647ad92d6))) (q (q (w 0x232c0fe496b831e 0x35b61dd86f29197 0x35be1d283a118f1 0x2052358c0c90d61) (w 0x12d45024d7183ea 0x1c5613a8714940b 0x333268cc2df1a31 0x122468f4ccd8916)) (q (w 0x12062408a869a3f 0x220a36fc48d0dbd 0x12bc1ba48838afe 0x1236246890486eb) (w 0x2a62482c7d119a5 0x120c3284a878afa 0x123e24786208907 0x2c82310c47d1a65)))) (q (q (q (w 0x11f4672448b8916 0x1946251855488fb 0x1ba2243c4871869 0x122455a46e98aee) (w 0x2a661d883928913 0xf941fc83030d2d 0x3c4df469792ea 0x119437949bf8b7a)) (q (w 0x7a40bc4ab58e0e 0x30d626c888e9643 0x26ba649cc930ebd 0x15e43834cd38616) (w 0x15ec37e4ce58e22 0x1c6a6b9c7111a67 0x35de3958d758af6 0x35e6394857f0e35))) (q (q (w 0x35ee37e85810e0d 0x1f3a6bec65b1999 0x61c49545d58baa 0x600082449257) (w 0x8fc4d481a91ac1 0x17cc0c241a996a2 0x30f2122c1650bca 0x67412284ab095e)) (q (w 0xad410081dd04b2 0x23bc0df88bb150e 0x176c2ef88e70d46 0x16043fb424581f2) (w 0x74c10542b58f6a 0x22ee69f874e8bb7 0x239e4d8857b1349 0x202c4d8c57b0f69))))) (q (q (q (q (w 0x2d4661a86f4950f 0x30d60fd8cf90401 0x2082538c05d14e1 0x15f43e048219056) (w 0x2dde14a8b7699f3 0x264269fc5150b29 0x2ec42ca49918596 0xc6447683089ac3)) (q (w 0x6e416589929aff 0x360e16482c31b03 0x36163f285790fb5 0xbaa67bccf7100d) (w 0x117c5604bcd979a 0x2b0622e845b078a 0x15626c3c36506b5 0x15dc3e54d8987b6))) (q (q (w 0x16043e04d8b8f92 0x15ec3d54d8d8f4e 0x347668e87c09b1f 0x8da6c8c47508b1) (w 0x4c26c9c9df14be 0x59c2a54d9584ce 0xf3c5394d9782ca 0x3666021807a94e7)) (q (w 0x38a555c34d1555 0x1ef219fc33b067e 0x15dc3954bdf97be 0x15dc4044d9b8e52) (w 0xf4c1e44d9d9016 0xd944e08a308793 0xd6c19484a687a7 0x125a4e0c365135e)))) (q (q (q (w 0x6ac57044978326 0x230a6cfc2110426 0x18c5718da1820e 0x108a6d1c0cf0326) (w 0x323c12a4da5802a 0x30ec0b7816d051a 0x2872146c4b509d2 0x362261dca7907ce)) (q (w 0xdf459a4c8f8aca 0x8844784d898606 0x358c54d48f18bb2 0x272654b89c89537) (w 0x311a38ac71513a5 0x7b402049d3820e 0x1dba0f6c07b0102 0x189c4074d6392ce))) (q (q (w 0x1dbe3b7870e8c4f 0x2de26d3c2150b61 0x12dc2864da98196 0x3c4294dab8966) (w 0xba4057883090a7 0xf145234831806a 0xd40c086069b5b 0xec430c86568c0f)) (q (w 0xebc3ed4619806a 0x36c619088229b5f 0x36ce01a8aa70f25 0x30c26dac4b3183d) (w 0x36e640e8db788be 0x23746524dbb853e 0xd448081389b7b 0x37062c583549b7f)))))))) (q (q (q (q (q (q (q (w 0x128c1c38b1108f5 0xbf45ab4dc386aa 0x37161d787bc96af 0x359c6e3c3af14c1) (w 0xa7c6e08db7056a 0x1aca6ddc0351b76 0xebc3aa46b3806a 0x21ae067886a9b93)) (q (w 0x128c18f8ba50d01 0x25746d688029b97 0x36944c4495d8fbe 0x1c340c086fa9b4b) (w 0x1f1c30387929b5b 0x9345704dcd9252 0x373e5c18b2c95c3 0x2b861628ae10585))) (q (q (w 0x37460cc80cf1311 0x13526e9c32b117d 0xe526eac32b032e 0xd6a6ebc035075e) (w 0x8544ed4dd98932 0x377601a8aa31bb7 0xe1e1c3837b1259 0x377e1fc83ff1551)) (q (w 0x3322419c4991065 0xbda1fcc3f9080a 0x36ec6e187b508be 0x34c217bcdb9006a) (w 0x18e442082e91976 0x1a0c1128229080b 0x13645728cfb0d16 0x1da422f8dc10f6a)))) (q (q (q (w 0x1e9c6dc87b10f56 0xbde17b810f1b76 0x1fd265dcc3f1b95 0x240466a495d92ba) (w 0x2a438b4dbb806a 0x190c640855b0c3e 0x117c523857d078a 0x17343194643806a)) (q (w 0x370667a8c309903 0x12646ee81b918c5 0xf142cc85550d4e 0x372e01a8a470afa) (w 0x85411583770e1d 0x2b94345863905da 0x33fc01c85871b96 0x1c1a6e5c03508be))) (q (q (w 0xbb410a822b06ee 0x33fc34587850c72 0x117c6e583af092a 0x15f457d4785806a) (w 0x117c3c287c10f92 0x2dfa3c2c45f1b82 0x371c4044afb806a 0x2b9257dc03515f6)) (q (w 0x2bec3fb84d907a2 0xf4622f87851b82 0x32842ec890d0c65 0x1e163f084d90f2e) (w 0x35c41d9804b0c15 0x117c67f4afb8dfe 0x376c17647858f0a 0x1e163c280389b8f))))) (q (q (q (q (w 0x370c6ef847b070e 0x372e01a82f707a2 0xebc26185b30d39 0x1f1c3c9818109b2) (w 0xe424c8dcb0f7a 0x11ec1bd83870a1a 0xbdc22f858b1bbe 0xf4601a83d11b86)) (q (w 0x16ce01a8a611011 0x16cc3218a610fed 0x370e01a84a5075e 0x484095807b046d) (w 0x373c570821303c6 0xd14271834910a6 0x138e0cb8dd31492 0xd467f8cf51a19))) (q (q (w 0x257457e84e30072 0x162c1aa82df08be 0xd561e882f7006a 0xd544ae8dc31b81) (w 0x138e22f83d108f2 0x138c3cd8a470f45 0x12942aa83c51b82 0x138e1aa858708be)) (q (w 0x138c1b3892d0f09 0xf4417b847906aa 0x1f221aac0350b16 0x1f0465d803516fe) (w 0x129432187c889c7 0x24b2321c7bd0f8a 0x1e1623c858b06ce 0x13644aec49917d9)))) (q (q (q (w 0x6042c585e315ca 0x1f1c32187850072 0xbdc23c845f09c6 0x2bf43c987bd0f82) (w 0xd41e883550f8a 0xf461d785b286ab 0x11e6394857d0e45 0x57a271cb5f0f35)) (q (w 0x25443aa45e380ae 0x1292321c0350f7a 0x36e42c38a751ba2 0x135c4b64a4786aa) (w 0x2dfe4178cbe96bf 0x2fb621880cf1b49 0x342c634829502f1 0x2d5c23d830517da))) (q (q (w 0x291c5ed83f9049e 0x1d7a1fcc35505ee 0xef46b888cb16a2 0x3314003800d00f2) (w 0x2d340dc84bd1312 0x404090812b019e 0x37445a388b301d2 0x2f6c1fc82df0f0a)) (q (w 0xd41aa8a4705ee 0xd5601a886285ef 0x4f209cc0350271 0xd4206413d806a) (w 0x4ee01a813a87f3 0x22da09fc035027d 0xd4225440d806a 0x111e01a84468897)))))) (q (q (q (q (q (w 0x104223dc0350929 0xd42094411806a 0x103e01a840e8827 0x22f2226c0350899) (w 0xd41c94495806a 0xe5601a83948727 0x25921cbc035072d 0xd44af44bd806a)) (q (w 0x218e01a89508f0b 0x249245bc0351499 0xd453048bd806a 0x254601a8aa6924b) (w 0x23aa43ec03510f9 0xd430048eb806a 0x166601a85988c03 0x1bc24afc0351651))) (q (q (w 0xd458e46f1806a 0x291e01a8aa492cb 0x2b72526c035163d 0xd45454a61806a) (w 0x2a9601a8b329517 0x1e2a01cc0350071 0xd45b1478b806a 0x21c601a8870954f)) (q (w 0x19122a3c0350a8d 0xd44334645806a 0x2b7601a8c0290cf 0x238258ec0351865) (w 0xd434348e1806a 0x2c7e01a8b428d0f 0x32c2471c03511c5 0xd44474b29806a)))) (q (q (q (w 0x2a8e01a8aa2911f 0xc4a441c0351105 0xd44214313806a 0x1ba601a86e89087) (w 0x2d62599c0351969 0xd44884b43806a 0x2d4601a8c429223 0x30a2567c035159d)) (q (w 0xd46604b59806a 0x2fb601a8c9896c7 0x3432249c0350925 0xd43c44c03806a) (w 0x20d601a88348f13 0x344a159c0350565 0xd44654c29806a 0x30ce01a8d6a9197))) (q (q (w 0x2a6244bc035112d 0xd44324a99806a 0x175601a85d490cb 0x2c3a24fc035093d) (w 0xd45224b0f806a 0x2a3601a8a8c948b 0x2b02621c03519a9 0x2c1094035806a)) (q (w 0x2c6004285850a 0x300633c86009583 0x1042634c20f0071 0x1c543a64c998cde) (w 0x2ca43c847158e42 0x2ca600a8c7a8e43 0x104a63dc2110071 0x1b7c3d049039206))))) (q (q (q (q (w 0x4f23f6c7ed0ebe 0x2c4df4cb18092 0x33061858394996b 0x4ea662c8df0c25) (w 0x33c56a4cd5905e 0x343602883949a17 0xe9e1d3846308f5 0x18da689c45f0b29)) (q (w 0x3bc09d4d6b9b7a 0x31de0828c769b4b 0x12524f4c9e90279 0x37061d78db9905a) (w 0x21431e4dc39886 0x320406a43f387e6 0xbc2d5463d8bb2 0x310c09d81fd0116))) (q (q (w 0x3206028882d10ba 0x4e26e5c93508f5 0x374605580d5010a 0x221a6edc68b0c25) (w 0x377e09f8ddd913e 0x2a452084250fe1 0x136c0cb880a9bc3 0x216c00d87f1002e)) (q (w 0x227c4998de10e56 0x1a2c33f80a90616 0xe430986ef14ce 0x188c6af83af0086) (w 0xd943f289fd0e22 0x3a40818d290ec6 0x27446c88c39069a 0xfdc18182ff100e)))) (q (q (q (w 0x31f414989a489b7 0x19f405487a5149e 0x317a6f0c8070272 0xebc3f285730b82) (w 0x10343098711074a 0x177441688410cfe 0x102c6f0842c9bc7 0x379e62f896c9bcb)) (q (w 0x2ea421287e50656 0x10c0548de50fe2 0x3a46f1813b0272 0x2a43724de5900e) (w 0x1f941d78dc300a2 0x5643c7839f085a 0x1cc03781cd0a12 0x4c409682c5007e))) (q (q (w 0x145420183031bca 0xb7c2f485950a3a 0xfdc20084db1a8e 0x37960aa803e80e7) (w 0x1d8c0808cd90262 0xb7c2ca851d00e6 0x100426d8d470bd2 0x1e2a039c3030806)) (q (w 0xd442ca44038a2a 0x1e3c10f840306a3 0xb140aa81cd0e22 0x1f2c0808cd90586) (w 0x302c1f2440385be 0x17a46c8883903a2 0x100e08080730806 0xb0c16281e906a1))))))) (q (q (q (q (q (q (w 0x1cc080840305b6 0x5cc28e8be685b7 0x136e1d788668807 0x37ae2ca8de98aba) (w 0x37960988de50259 0x145428284cb1bcd 0xc241a2833b1bd6 0xebc6624de7900e)) (q (w 0x1f2c6f6c2e91bd7 0xd8c3f28de70596 0x351c69480a506ca 0x189216dc07305b6) (w 0x202c4a487a5164e 0x19fc188889f120e 0xe43098a670d16 0xcec1a28d5f075e))) (q (q (w 0xd941b187e50612 0xd344038d471a52 0xb142848350964f 0x378c09d4de78586) (w 0xe840218de701d2 0xb7c44985e906ce 0xcec16d8763164e 0x37be40380730612)) (q (w 0x37ba6f8c3e51871 0x1cc5938df1171e 0x2c9e3f882db0ec6 0x19c46f7c89f0279) (w 0xd946f687e49be7 0xb2c16f8d471a52 0x16542828a9a9beb 0x219c492855d1016)))) (q (q (q (w 0x34a41b287e5075e 0x2ec41a84df79a8e 0x41441c8de70586 0xf9c0058a1c9bcf) (w 0x37dc6f383670742 0x201c44983090676 0x2c9c3e58df500e6 0x1c441dd88669127)) (q (w 0x15ac625813302b2 0xdfc21885950aba 0x37d444982fd06fa 0x1f92449c0730f96) (w 0x23744748613075e 0x17645dd86371016 0x2c9e40383090682 0x312e28d83510585))) (q (q (w 0x1f9441d86b91561 0xb0c1a885150736 0x884184833b0682 0x312c592878f0f96) (w 0x20f409d4de7900e 0x37d61108051107b 0xe45da88bf094d 0xd1455787e51bea)) (q (w 0x201c18483410676 0x379e2f48de701d2 0x129c5c788590861 0x379c17e851b0a1a) (w 0x1d8c16f85e907ce 0x1cc4498c7305b6 0xb8c20142db8f96 0x73c6708b2690b3))))) (q (q (q (q (w 0x202a593cd290f1e 0x1f941d789251ba6 0xc241a083451462 0x5bc2744ce1900e) (w 0x146c17e85950ad6 0x6d406e884c9bcf 0x4a44d283890366 0x379c170811f024a)) (q (w 0x29a4253819709a6 0x21645938ce10a36 0x116c20b84150f96 0x351c6948457166a) (w 0x1ce039889305b6 0x184a16dc1bf148d 0x202c31b88dd16d2 0xe2602f8bbb0bb2))) (q (q (w 0xfc413083b51579 0x15c43098ca509be 0x18dc42088dd0ae6 0x9862ec863d0c66) (w 0x184a1c4c3890f1d 0x1f94449c3af19fa 0xc221c4c78f0712 0x115c1ec8b2794d2)) (q (w 0x1d8a670c8071232 0x379e07481011bea 0x191c2ca8c811321 0x14c4198851506e2) (w 0xebc68683930a66 0x1ae432f83eb07f6 0x1ddc11080511076 0x1fea4c8c8050fae)))) (q (q (q (w 0x232c074844508b6 0x13c440685110372 0x20426fbc515069a 0x76c27a808b0d52) (w 0x17840fe813b0066 0x123c2cc860111de 0x1ddc3eb83711bee 0x1114157863e89eb)) (q (w 0x32040fe813b09f6 0x1abc489889f0c82 0x1f5c27a85310d72 0xe5227ac3930eee) (w 0x13ee1d78613126a 0xbac55882cb1a7d 0x1a2c342863912ce 0x1aa61d782210c26))) (q (q (w 0x20462b18cc3048d 0x202c53280a904c1 0x1f5c402842d1776 0x33f4652493581a6) (w 0x1cc3a384651987 0x317c55d4d3f87fe 0x1c443fc85d91bef 0x1fc405d80470f4a)) (q (w 0x216c6f181390276 0x268c074872b0ec6 0x2d4c6948765126a 0xbfc4038d3f0ff6) (w 0x1aa43f283f70606 0x884551840107fe 0x34fe2c18920926b 0x32de2ee85af196d)))))) (q (q (q (q (q (w 0x37e61a0833b1461 0x1242414c2231051 0x73464444918086 0x26946368c189913) (w 0xb646794dfb900e 0xf14483840e9bfb 0x4543e04dff8d9a 0x380e1e28cc89c03)) (q (w 0x1a5a5a2cb450745 0x241c2084e05857e 0x38261d786129c0f 0x226c1c94e0b8cfe) (w 0x380e2ae8e029137 0xf3c4724e0d881e 0xa4c1454e0f8af2 0x384e481813e9c23))) (q (q (w 0x346a70ac66f0db1 0x113268dc0f901e2 0x19d42264e17879e 0xdee1bd83668ceb) (w 0x4ea70cc1ff0071 0x1e4a70dc65f113e 0xe4a70ec71d0166 0x3a409d4e1b9c36)) (q (w 0x220270fc45b113e 0x4ea33ac0f90cea 0x1afc4754e21808e 0x11ea712c5491c47) (w 0x8842d84e2788be 0x38ae4b385989c53 0x2a9a716c0b1081d 0x72465c4e2f8c9a)))) (q (q (q (w 0x38c633784129973 0x197a719c30b09a5 0x282c2cc4e358b22 0x38de1a98a989417) (w 0x204091800b01bd 0x4e271cc01b0106 0x14ac3094e3b905e 0x18bc33f857305da)) (q (w 0x38f62ee882d1082 0x38fe0ee819d05ad 0x68a720c6a70b31 0x68e11085d900a2) (w 0x134a721c82d0cad 0x6bc0218cc19982 0x39160c588730426 0x1032723cacf04f9))) (q (q (w 0xd7c5df4e4991ba 0x2efe427839f0742 0x371a725c3bb08f5 0x11942254e4d839a) (w 0x15162a2844c9c9f 0x8da728c19718ad 0x391c09e4e539772 0x395632e86009c8f)) (q (w 0x9345708bf30ab1 0xd4c5054e5782de 0x31c409d4a0b8afa 0xf3c1a9844c9cb3) (w 0x1e943cd87970f46 0x3976021813a9cb7 0x1f0272fca810f8d 0x158a730c7cb0af2))))) (q (q (q (q (w 0x1b241fc83ef0a72 0xeb41d486469cc7 0x184c48d8114875b 0x393e0798e4e9ccb) (w 0x194a64ccc990c01 0xbe41e5895f12ca 0x24cc483848b07f2 0x21c433f85810afe)) (q (w 0x262a1e5c3110c26 0x3540cf81dd04ba 0x67e06b82ed1ba2 0x151a12ec10908b1) (w 0x185c4a5495f8936 0x67e0cf82e89ccf 0xba2734c1ab1705 0x39042814e3b9c76))) (q (q (w 0x104468287588a07 0x2a8c3a84e418db2 0x39b605d87929cd7 0x291a737c5d90f95) (w 0x8840fd4e718482 0x39d61a083c29ce7 0x39de6a3874b1a51 0x5aa73cc8d50fe1)) (q (w 0x2ec73c4e7b859a 0x264a73cc8070152 0xbaa73ec8cb054e 0x39f415282af19aa) (w 0x1040414e7f80a2 0x88473f4027804e 0x4ec1528b7e9cff 0x4e273ec2211cfa)))) (q (q (q (w 0x226c2984e818152 0x28b46f88d289137 0x37c6403846f0612 0x3a0e207891b0c25) (w 0x202a1f0cdf107c1 0xc440218df18bd6 0xe443118e858616 0x1f2c4c88e878f1e)) (q (w 0xf141b287e5075e 0x2ec441c4e89869a 0x3a2469482df0b2a 0x2bf41fd830316c2) (w 0x1fc41f083e9100e 0x202c54b8a9096c3 0x2eec28382530152 0x269416282c304c2))) (q (q (w 0x28c3e5851d0e56 0x1f5c20485950142 0xb7c592878f100a 0x564249872a8147) (w 0x72c6f2803f0ec6 0xb7c0968131058a 0x28e18180a3080e 0xb7c0518c4b0611)) (q (w 0x11643fd8d470bd2 0x28e4038afd00e6 0x20e42ca81e91bc9 0x14746f2450785be) (w 0x3a143c74a918b2a 0x1f2c3548e86952f 0x34a41b287e5075e 0xc0c1fe83c50a0e))))))))) (q (q (q (q (q (q (q (q (w 0x2d843b180a5069a 0x28c1f083fb07d2 0x28e4038afd0fe2 0x28ea1f0c47518e5) (w 0x6643f88ae30152 0x2ec51d43e99636 0x39fc3c745078fe2 0x28245d287e50426)) (q (w 0x1e9428388530656 0x144c3e584a707d2 0xf1422d80e90f72 0x2d866948d4708ae) (w 0x2d82625c5070f49 0x11d4052876300e6 0xfa46254b619a8e 0x3a46a3847500e6))) (q (q (w 0x1e940548af287d3 0x129c1ad85071476 0x1d8c69487f107d2 0xf1422d80e9014a) (w 0xfa66a3847508ae 0x317c10882151191 0x141e1908853174a 0x141a4d3c9a70745)) (q (w 0x129c670850d0a2a 0xf6442c81cf00e6 0x351c23a845707d2 0x16c2283cd2916c2) (w 0x8543f28c4b875e 0x373c4d387cb09ae 0x73c283832b1ba6 0x2d841f483d910b2)))) (q (q (q (w 0x1cc694845b08ae 0x2aa21f4cd4708ea 0x141e23a807308aa 0x39fc4928df10f1d) (w 0x32c1d787630f96 0x298c19088530846 0x1ee440385071b22 0x1f941b1847500e6)) (q (w 0x351c69483e906ca 0x28c17f83e48a0f 0x28e6a38d910a0e 0x386c73f8a9714cd) (w 0xd343dc83af0f96 0x351c69483650fca 0x3a408187630fe2 0x351c1f485070146))) (q (q (w 0xfa611780788147 0x21a2283cdf50071 0xebc29886b711ba 0x351c23a888d0f56) (w 0x1ade6948515042a 0x32ac0ac801b01bd 0x1e2c51d8d730152 0xfdc1ec83fd0f5a)) (q (w 0x40c45d86b7078a 0x145410a8d4701d2 0x4b4038803e8d6f 0x1adc6c883fd0262) (w 0x351c23a8d290a3a 0x1c618180a30af6 0xe418588bf0f69 0x357c53384d709b2))))) (q (q (q (q (w 0xd341d788bb0c8a 0x11644e887ab0206 0x16542ae83fb10aa 0x11d469480710d6f) (w 0x28c2bd87b31a8e 0x129c2748dd280e3 0x15ac0e78a6902de 0xd8c2ca8b350a22)) (q (w 0x11d442c83090a36 0x1adc6944a978f66 0x1ade3d98d4708ea 0xe2106c1890419) (w 0x29746b982091abe 0x40c1a685091176 0x27443d588e701d2 0xfec42a856908b2))) (q (q (w 0x14743d98d4708ea 0x276c28342099a52 0x3a41b285090f56 0x664253835a90ab) (w 0x2ec3c88ae30326 0xf643d68a3b0152 0x22ec42a8457078a 0x351c69480e90206)) (q (w 0x22ec6af8c6886b7 0x2a443d5803f00de 0xd942848131025a 0x364422d83fd069a) (w 0x147410487a706b6 0x2a5c18180710d6e 0x15ec6a384751a52 0x8406f403f8146)))) (q (q (q (w 0x212451d8d770152 0xf141fb83d90f5a 0x3664311406f9a8e 0x29746b9801d0782) (w 0x351c44687ab0606 0x1ecc4e8834d1a52 0x4a445d806f1a8e 0x3a40818125023e)) (q (w 0x766a384751a32 0xe44b382210a65 0x6bc2b9820b0da6 0x1ad4269850b09ae) (w 0xc2c18887b50322 0x1eb43d583af0722 0xf141ec834d06ca 0x34a400e8d9108b6))) (q (q (w 0x23643d98d4708ea 0x28c2bd803f1a32 0x6cc06280dc803b 0xcac2698d77036a) (w 0x29a43c884a71062 0x9540e78c0d0312 0x47c59a85111176 0xd8c0748103024a)) (q (w 0x74184851b145a 0xb8417188d91a32 0x11d4694803f0596 0x28c2bd87b31a8e) (w 0x73c22a8510803b 0x1e440678c0d084a 0x36c41908d771062 0xbf43d98d291a8e)))))) (q (q (q (q (q (w 0x10c1f4403f81d2 0x27f431180391ae6 0xd341b287ab1bea 0x34a46a3803f166a) (w 0x22ec01280e905fe 0x40c08f812904aa 0x34a400e82ff10b2 0xb841658d4708ea)) (q (w 0x28c2bd8d1911b2 0xba446f8868807f 0xd946f687aa80df 0xb2c46c803f08b6) (w 0x15ec6a384751a52 0x136c3d5403f8146 0x34a422d836500e3 0xebc3d541259a8e))) (q (q (w 0xc844d380708253 0x34a422a83e50a22 0x1c2096cd4705fe 0x1574092812d111a) (w 0x28c2bd803f0b2a 0x34a400e82ff10b2 0x207a01fcd4708ea 0x161401f407186ca)) (q (w 0x4b61b9846a824b 0x3514552806f131a 0x21042bd87a90f62 0xbb2037c2e90c66) (w 0x1a2c16b8639044a 0x219c30984e10ac2 0x1da43d883af12da 0x2dac55741318af6)))) (q (q (q (w 0x1eac1b2881f166a 0x43c3d3806f0262 0xcb417f8d4708ea 0x34a401f8515003a) (w 0x1ed201fc0a30af6 0xc8402180390bd6 0xf9431186a9124a 0xbfc23a87a7075e)) (q (w 0x40c6c88125003a 0x2941b287ab069a 0x351c694803f1176 0x339200ec0a30af6) (w 0x10c025814d02aa 0x2ac435c891303fa 0x142401c80a50442 0xb7c16281b9164a))) (q (q (w 0xf8201fc5150202 0x1be6c58e610a12 0x2c8c052803f0bd1 0xb7c162806f0716) (w 0x1c1a01fc01d0202 0x2c9440a85150f16 0x1be08082df0bd2 0x1bc2bc878b0e21)) (q (w 0x2c946c28b4f102a 0x40416f85150bd2 0x1b4201fc03f003a 0x311c6f2815307fa) (w 0x11d46398c3906fa 0xb0c16281e9007e 0xfe00e82df0202 0x30e41a883fb0b29))))) (q (q (q (q (w 0x3792037c2df08ea 0xd442ca8303080e 0x4966b582ec8147 0x398440a813188be) (w 0x72c0518c4702aa 0xfc03785e9164a 0xb7c08082c50586 0x15e4688403f803a)) (q (w 0x10ec1c940a3934a 0x6e4471420988f6 0x37d4162844504ab 0x36141d780511bce) (w 0xb7c24987f11876 0xb5e05485790442 0x13d2170c0af10c5 0xb8e028883b0cbe))) (q (q (w 0x73410781a51145 0x351c63285e886b7 0xb7c6448b3c87d3 0x1c441dd86210e8e) (w 0x1fec4d28be5045e 0xfee6a385e9039a 0x252c181806706cd 0x297c16084a706a2)) (q (w 0xb745fe8bef03de 0x17a40e683e907f6 0x85441e43e99a8e 0xb1463280e907f7) (w 0x17a40e683e905b2 0x8e44db43e99a8e 0x37ec16087a5080f 0x8541ad817305b2)))) (q (q (q (w 0x228c0bd81cd041e 0x351c2f483e90086 0x2ff463a8bee841f 0x10c1ad820f02f2) (w 0x17a40e6880707d2 0x18c4a5420f9a8e 0x7345fe8bef094e 0x17a4031835a87d3)) (q (w 0xfa405144f59a8e 0x23221f4c5e91a8e 0x14545dc819718be 0x31942ca8215046e) (w 0xfa40b982d904e2 0x734107876309ea 0xa6a107c5e91a8e 0x392c138c68b0c72))) (q (q (w 0x1c4401f874708ca 0xe43fd83890ec6 0x22f21f4c763041e 0xb2c31544f588ca) (w 0x1fec6a3810f09ea 0x4d410780390442 0x330c01c44f587d2 0x2842014585841e)) (q (w 0x6c0ac8de101be 0x1c4461d872b0fe2 0x4e402380a905ae 0x12546c2882d0276) (w 0x17a403982c51bce 0xfa410780390ff6 0x351c27a874705be 0x2dc026859a85af))))))) (q (q (q (q (q (q (w 0x24843f8813b0272 0xedc6c284491bc6 0xb5c1d28073075e 0x1ddc21f846308c2) (w 0xe43fd88050fae 0x13d43a383e9041e 0x21d440540738b0a 0xc2c2ca855d0b82)) (q (w 0xe7c1d084a10a12 0x1d1c021869305be 0x118423288cb078e 0x20143eb84eb087e) (w 0x83c01c82210ff6 0x351c03981b907d2 0xedc1da83a50bd2 0xebc6c283bb0e22))) (q (q (w 0x88441d868b194a 0x317a16bc20f0072 0x1ae429984d71732 0x21740fd817b1076) (w 0x8841718d85092a 0x6e41f4820f0072 0x1ce73082d700e6 0x319401c82211cc1)) (q (w 0x83e2f48d47042a 0xb5e03e801b02b5 0x4c21f4cc5f0a65 0x1ce7308073041e) (w 0x319472282071ca5 0x24b4289851d094e 0x125449986e7069a 0x351c2f481cd075e)))) (q (q (q (w 0x19c6c241318086 0xb7405141318262 0x22a2107cd4705b2 0xa044db879b050a) (w 0x5ec10782c10472 0x734098835b1146 0x15e46a385e91cc2 0x854632413180e6)) (q (w 0x4c62f48d470262 0xdec1b3830306a1 0x72c28e851100ca 0x98c2f4820f0146) (w 0x13642d842859a8e 0x134c1d987f70807 0x19400787071b0a 0x884039857900ae))) (q (q (w 0x6cc09880391cc2 0x30ba142c00d050a 0x17f40c281c503b6 0x7f401785a90bea) (w 0x2ac416885d0276 0x20ec431862f0d72 0x66c11085d911e2 0x9d43b887d109d6)) (q (w 0xa7c2f48d49053a 0x4c401c80730af2 0x351c1318e610086 0x616142891517ea) (w 0xb140748cd50bb1 0xa5410780a30396 0x2fd41428915030a 0xe42f48d4704c6))))) (q (q (q (q (w 0x28e73080430262 0x10343834185990e 0x1a2c06e862b02b2 0x351c170883b1a92) (w 0x15e43cd80a30086 0x99c344891500e6 0xc005818504a6 0x4c401c8e610442)) (q (w 0x3841a38a0e841f 0x2cc4ea40e181ba 0x3743f38d49050b 0x50c0a38003137e) (w 0x1a2412982c504ce 0x4c401c8d47041e 0x1e6c05182391cc2 0x28e0398579030a))) (q (q (w 0x8840fe885d09d9 0x4c401c80a30372 0x232a051ce610086 0x360c16080e90372) (w 0x28c0218d47028f 0xe47308221122a 0xea41ae41858262 0x4ec0748d82841f)) (q (w 0xb2c65f862f105a 0xe46a38221030a 0x28c73080430262 0x2dfc09d40a3922a) (w 0x360c0a380e90596 0xec466241478442 0x1946c282ed030b 0xe402b8707043e)))) (q (q (q (w 0x15e40518e610262 0xb7c54440a380e6 0x1616724863689eb 0x15c22fac0bd02a1) (w 0x14e420746218a76 0x1b46138840c8d6f 0x184c6a78b690fed 0x217446e81fd114e)) (q (w 0x34423d6c62f0c6e 0x17623f3c2950526 0x2bb46c2480b936a 0x17644428e729093) (w 0x21661d7892490ab 0xe941d788490fed 0x18dc46e86131776 0x4c401c8e610bb2))) (q (q (w 0xe5a424c0730af2 0xcc1ae487580a2 0x21d41d481a30ca6 0x11c3c243a99902) (w 0x22f62ec8038910b 0x4c4464cbbb0071 0x188442348df9cc2 0xebc1d08d84934f)) (q (w 0x21a4051c0a3074a 0x24542ec863711ba 0x4c401c8e611092 0x15e446f87f6937f) (w 0xebc68648df80e6 0x21044d388c11b0a 0x18bc31988f91266 0x1e6c424891505da)))))) (q (q (q (q (q (w 0x15e411089bf0616 0x4c401c8e6100e6 0x343246fc8df0976 0xbb431789330752) (w 0x2b41fc43a98442 0x28ca056c6710dae 0x21448288dd0226 0x18f409c8637009a)) (q (w 0x88471e82ed10c6 0x2b43fc87f6810b 0x1c1c6a48d850616 0x103405883af0146) (w 0x20ec345886310d2 0x398411088df122a 0x15e442481310072 0x1fe446f40ad80e6))) (q (q (w 0x1cc2bc80470e0e 0x4c401c80511b0a 0x31f2089c849122a 0x44c2538bfb0fce) (w 0x237c3fa85e91a8e 0x237c06180730af2 0x2c404240ad815a 0x351c14f80ad1a92)) (q (w 0x212448a81310072 0x21603985791cc2 0xebc05188c11b09 0xbb431b88dd10d2) (w 0x398411089151776 0x15e442481310072 0x2bc2039c08500e6 0x1b9c572813b069a)))) (q (q (q (w 0x125432f868b105a 0x88402883af1076 0xb7428e8594810b 0x2462051ca4f18da) (w 0x28c056c4711b62 0x1cc0a38249127e 0x129a089c169018e 0x105453480170332)) (q (w 0x29a2098c0c710b6 0x21ac5968309094e 0x4c606383d90262 0x44c1de801b0cf6) (w 0x1f94678857b0f56 0x1cc0b480ad010a 0x7bc59089da8227 0x24fc0bc89dd0b2a))) (q (q (w 0x31c45482950526 0xa4431680a28c7b 0x1b943d38131000e 0x1f2c49483af0af6) (w 0x31c0398d8b0f7a 0x4c60b4863d0072 0x19ee0b9829318f9 0x5e405181cb1855)) (q (w 0x22ec527867b127e 0xe4098811310de 0x31c03980ad0c7a 0x73401c411382d2) (w 0x143c47380850263 0x33dc3e287df0eba 0x12cc0b88175096e 0x1b6a31ec07302ee))))) (q (q (q (q (w 0x28e0b480c70146 0x5e426c8da713c9 0x22a467382951b3a 0x33c41d780850072) (w 0x24fc05184a91b16 0x1cc0b480ad018e 0xa4c124828a8cf7 0x19ec051886e8db7)) (q (w 0x1cc05686db127e 0x5a4063863d0226 0x143c57a84a68147 0x239c28e859503ca) (w 0x34a40b480c7127e 0x28c64382950526 0x1cc31e80ad0226 0x146c2ca40a382d2))) (q (q (w 0x7408440ad88e2 0xd8c0568511057a 0x2b6039851b145a 0x24fc056885b10a5) (w 0x105400684d2815b 0x29a42748457094e 0x216c214847106c6 0x1cc056816f10a6)) (q (w 0xd3470f868a815b 0x216c311861308e2 0x21bc42980c7875e 0x1cc02180ad19e2) (w 0x8541108c7a815b 0x546ce84030227 0x100e1d78423165a 0x375431ec9bb1b39)))) (q (q (q (w 0x14434180391082 0xebc20180c70c26 0x12a46c58cf110de 0x269a056c0ad00e6) (w 0x19c4483861f0d9a 0x116422f8354818f 0x18941e285390807 0x38f433e80e9018e)) (q (w 0x12e425b8594818f 0x1a7c36b85368cf7 0x2ec4818b748a6f 0x1b9624d8e248db7) (w 0x19ac6188c11081d 0xdfc02047e791d6 0x1fe670087be86ff 0x14ca424c2210ea1))) (q (q (w 0x24f443a48c19ae2 0x1443af48df9886 0x24560748a7c920b 0x220249ec1cd0a1d) (w 0x20b474049a79bba 0x27761d98394937f 0x27960d3898302f1 0x2f1a507c0b30821)) (q (w 0xafc1484a7d80ca 0x5e40c385da9513 0xe8c1bc83a08bb7 0x2a4633588ea86f3) (w 0xfe254bc0150c95 0x2ac61858aa9878a 0x2bc600a80131311 0x22b42698a4909d1)))))))) (q (q (q (q (q (q (q (w 0x11542c48b4695eb 0xdac2528a430aae 0xb7c0854a43849e 0x1e0c28588b30592) (w 0xe8c57a8a43135e 0x32400583a106f2 0x2bc41278011019e 0x2f8c5ed8c6a95eb)) (q (w 0xa440c68b4d0a16 0xd2c2ab4b21849e 0xe8c52184eb1642 0xa44006819906f2) (w 0x290e578824f15ea 0x33ca57ac00d1aa1 0x159c2c48a231b3e 0x28ea590c24f0aae))) (q (q (w 0x21ec66480e9078a 0x135c14e826f1306 0x2c8425288ad09a6 0x262405487df049e) (w 0x2eec3f04b218fb2 0x79464f88ad16c3 0x3a450c8b471306 0x1764317882d1482)) (q (w 0x1d5459088a30072 0x33c064871f0fb2 0x2bc412789890186 0x22b63de8af5169a) (w 0x6e453a88331ce5 0x327a419cbe304de 0x1f8426c883317b6 0x6340bd8b4d0f7a)))) (q (q (q (w 0x22b40cc81930072 0x272c36b48339486 0x22cc26c856f0372 0x12942ab855d0b12) (w 0x66401c87e11066 0x1ef4456817b0326 0x17ba419c24f1486 0x7944f285ef98d6)) (q (w 0x9ac0d3824f1432 0x22b62c4855684d7 0xa2c148826b168d 0x380c716426b849e) (w 0x164409c87509397 0x29cc3e04591913e 0x1f243e387bf0f96 0xd3437449e580e6))) (q (q (w 0x1f2c6c586e494e7 0x2d52372c7c90f8e 0x21142ec4b2188e2 0x2da60b98bee908b) (w 0x5a25b5c45f1949 0x2bc05d872b1b62 0x18bc7374b7f85fa 0x2dfc09e8b99905a)) (q (w 0x213c1d04b7f99ee 0x11c6788711063a 0x33dc5bf804300a2 0xe846784b7f85fe) (w 0x10c49283a5075e 0x4f471e8d8a924b 0x36c46cd80af124a 0x249619082fd19ee))))) (q (q (q (q (w 0x148a2c9c5930581 0x5a25b4cbb116d2 0x37546ce4925924a 0xe42548169124a) (w 0x65c340492596fe 0x187c72382ec978f 0x15cc71e86d70c72 0x2f8e05d8d8b18be)) (q (w 0x2dfc01c84a9178e 0x3a42414925924a 0x17a41c583af0d2e 0x367427b8a808907) (w 0x5c185832314ce 0x1cac0c980430046 0x2a405880390276 0xebc2418cff01d2))) (q (q (w 0x117c6c58cf10d2e 0x19fc415868b113e 0x24943d28d2b16d6 0xfa2191c5e9101a) (w 0xe8426a8215074a 0xfa60c980670422 0x259c191831d117a 0x2dac34586850c72)) (q (w 0x24943d28d8b0952 0x36742798c2e8647 0x20340bd81991ce6 0x5a241c8ef12ce) (w 0x1cac05480430046 0x20b452081390276 0x176227bc5d90c5e 0x120e27b84830c6a)))) (q (q (q (w 0xfa41088c370d71 0x120c01c819300ce 0x29ec22c831d01d2 0x34ac1f28d8b0646) (w 0xbfc17e85e90952 0x1c42191c9250f4a 0x5c6ce805915ba 0x33c25481931baa)) (q (w 0x36740cc84d087d3 0x362c1f480391776 0x33c4358bd5068e 0x24943d283230642) (w 0x29451243238952 0x15c00783690d2e 0x3240a5815100ca 0x5cc12943e9820e))) (q (q (w 0x278a241c6e103a2 0x1a5c05e8c5d1b22 0x302c0a8814d07ca 0xfa4356848300c6) (w 0xbfc1918763020e 0x34a467b85e905fa 0x2b446fb82e88647 0x1a5c4f085950596)) (q (w 0x24646c584a90eca 0xfa62f48cf70646 0x8541158b070e21 0x20b40bd862f05da) (w 0x21bc05d867d1b7e 0x362c1f480e9020e 0x34ac3d285e916d2 0x8541bb43e99a52)))))) (q (q (q (q (q (w 0x13de6c582ed17c6 0xb7415e8c271349 0x20b431784f68e57 0x21bc4fe867d0e22) (w 0x1a5c4d1834d01d2 0x2d541f28b3519e2 0x246469483e90606 0x1e942f48cf70646)) (q (w 0x120c35643e99a56 0x19f227bc1070907 0x21bc24180e91732 0x34ac1f4803909ee) (w 0xfa63d285e91a52 0x24d431789bf083d 0x292c6c58e6f064e 0xc8c48c830907b2))) (q (q (w 0x21bc01c83e919ee 0x107e2f48d2909ee 0x213c193835f0739 0x1440238cf10e22) (w 0xc0c67b85e90086 0xe745cc813a873b 0x21bc01c83e9083e 0x3a42f48d2909ee)) (q (w 0x8841d782e2873b 0xc244768cf11b16 0x21bc1ce876507b2 0x2464694803909ee) (w 0xfa42f48cf70646 0x107e3958be6873b 0x33c46e988591b39 0x120c6ea84e48907)))) (q (q (q (w 0xe741f483230952 0xc9c1af83a28907 0x17a4241872b80ce 0x1c42241c39d07d2) (w 0x8541158b831ab2 0xe8462f83a50b62 0x362c03383270352 0x120c18483d91496)) (q (w 0x246425483e9073a 0xe762f48cf70646 0x348c16c85690b29 0x317c447871119ae) (w 0x12a4184852319ce 0x71c2f48cf71232 0x64c108821518ae 0x2d521f4cd2900ce))) (q (q (w 0xc8c48c83e90e56 0xfa61ce85e919ee 0x367c051843110a5 0x3034124840b0326) (w 0x33c4548da30606 0xe742f48cf70646 0xa22051c3e91a52 0xb64124859504de)) (q (w 0x21bc4fe8711083e 0x2cd40748107069a 0xc0c05186971b12 0x17a467b83231232) (w 0x33c41ce81931a52 0x13c453340a387d2 0x367462f831112da 0xf6469583af19ce))))) (q (q (q (q (w 0x203425483091496 0x17a467b83231232 0x28c1f48cf1073a 0xfa602881468147) (w 0x2abc62f83a5093d 0x107e5aa835f0352 0x1a5c429895b190d 0x544623803f0712)) (q (w 0xb8c3b181070192 0x88420f8cf1075e 0xc8c48c84a91b16 0x34a41ce85e919ee) (w 0x21ba01fc0a30072 0xda45258ae71322 0x28c01c8d2919e2 0x246401f8d8b0612))) (q (q (w 0xfe67b85e90646 0x1704171cbbb1b39 0xe941dd87110647 0xfc6c580a30072) (w 0x135c5658c5e8713 0x88401f8389093e 0x12a405180391b16 0x60462c8d9c807f)) (q (w 0x94c4db816f02f6 0x3672051c4a90472 0xc446ce4389914e 0x294448386b6873b) (w 0x33c1748d2b0c5e 0xb2c0c6828f0152 0xb6416e8c9d1b16 0x107e694803f0aee)))) (q (q (q (w 0x2a92241c2ff1309 0x2de434b456988be 0x103c43780a9020e 0x34ac2b885391c5a) (w 0x366c01f8d290bd2 0x5442f1814a8d6f 0x33c402886e68bc7 0x8fc171480d869a)) (q (w 0x116c2f1886f101a 0x1adc06782910576 0x24cc48388410ad2 0x69c174862f0c66) (w 0x12a401c841f052a 0x32746c582cb0bd2 0x34a416f82d905ba 0x33c2171c03f0aee))) (q (q (w 0x315c61384d90ede 0x30346ea82b91b3a 0xb8c0c38d8b0952 0xfc2bb82dd193a) (w 0x18d44b38d2905b2 0x107e6c582cb05d2 0x15dc16e8a4f1939 0x178e69482d9007e)) (q (w 0x24bc46b839d19e1 0x2a443784d7020e 0xfe42078e2d0ae6 0x18bc31989071082) (w 0x366c52882e90a72 0x12a420f8d2b0bc6 0x34a46c582cb0bd2 0x103a171c2e3007e))))))) (w 0x34ac65980b30a86 0x1e8c174862f120e 0xb2c01f857705c6 0x39d9b16))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425616602537183590800834570),(12,12215115830),(14,133053390495867),(19,4219246330294658387534535309074577),(26,986399379404021782),(28,1425454),(29,8117346603139205382289),(31,133056611442802),(42,193138595101796551330933891082),(55,8929287101596556484765),(56,1058466322848489614),(57,16242131067),(66,986331753465896991),(74,37178785865093753489162280),(81,4908922535034819081386395055816751),(82,120410080534685),(86,4908922548938794546377840592601211),(99,66193227040904870130802719),(108,101167352111263),(112,564567458592767445992035500180),(127,282277532887434866873424109578),(137,91268995096625),(138,1540294300586926102),(146,6174548016),(148,113262180573242),(150,247616118703174375279608479772),(152,129205167022126),(156,157232243359766),(157,157232243359758),(158,157232243326990),(159,1288046537603203086),(160,133055739773139),(162,8633927509641927180442),(163,6899883960038326525966),(180,1753174),(181,14905419600110310195234),(191,2089335797133173826439968242941962),(193,1324114368627277863),(194,21542592529),(207,435608955238972840955574856885673581002762),(209,355820107844632607),(212,127008761372879),(221,264949393987766175309473579026),(222,128108541436054),(224,15680281961188467425322),(225,10994520702001000833034),(226,10994736881380184383498),(234,1040455770481934478),(240,15503999159),(246,62871669612204502599975048),(248,129206173802669),(260,106397795105121392669614094),(262,792729753094529166),(263,99740291233319035324686346),(267,8966144560948097646746),(269,1058459725644292241),(275,175926222856209),(281,11879694480),(282,1058472916629209118),(285,252569993078376515249381892130),(287,1040455773166624934),(290,5821316506247402456388216608251918),(291,11289920815357093109778),(298,51684530623402246461054990),(302,8117553796211801309340),(304,34458075505104986078126102),(306,102816485294234),(308,8966135553749580988598),(309,1094477526070411414),(312,194068164763665),(320,12416606375),(322,3210026233041166655513),(326,599233407466489758337000063126),(332,12416630936),(333,175926222905361),(340,7505387856700126030729720984199195),(344,62266542610596733110403098),(345,517946946456313882),(346,1035947773545898086),(363,515036255019344484288961822860),(365,4501487471584208085018),(368,2398324453952106733582),(369,1089999765369184379),(379,1094496220117393614),(381,14794739153262386675778),(390,47834058006550),(391,183632065585166),(393,50033148256285),(394,1468229558850879559),(395,896331460222736824795153121295),(401,599233708849349368366783537199),(412,8670996655768945770638),(414,1094502817254269129),(415,7416487435122425118868),(421,134706483552362),(423,118211593429015),(424,8929287102147990094003),(426,950364),(428,12175256455500821782538),(429,1058448728514699406),(430,12175328519691929477130),(438,788217906391629969),(442,32947139713123221101887532),(443,127005405601937),(444,113813212414094),(445,121510666289355),(447,111611974221965),(450,53199082463666751791022216),(451,1058467422225785007),(452,6125886934012465095787828136501290),(456,3210102807980673679430),(457,1504246261309063182),(458,1504246261309030414),(459,1504245711217672206),(462,8929278091648656433177),(467,193520154042445),(468,2150158271073016212220448705101855),(470,15052993570294656000066),(478,927828394320977935),(483,14942313105852063088706),(484,2332724718724998253256492586385418),(485,282281462007015579609039593506),(488,128658296356943),(489,71032804604059206840533146),(491,12470512453668838203410),(496,120410080764061),(500,6899883967736116011039),(505,2028471240184721324206693776793610),(508,188022327492678),(509,797172870253068302),(513,120410617364596),(514,589439014795758352676418570216782002667548),(515,806180071118602278),(518,2883601),(519,188022327492630),(520,188022327394326),(521,1540278906820018198),(534,14564376728),(535,819754099772031030),(538,8412683683694915084441),(547,12765696388745191374922),(548,118761685909711),(549,12765696388745191309338),(550,12765696388194831515674),(553,9003065071243036688556),(565,247616118703174372530829410332),(567,1026942225773822109),(569,127008090284191),(572,1053962169773678616),(573,23623073872),(574,7718264861),(575,1540278906819895321),(576,23622967369),(577,1026941125993865370),(578,4243165518152533065754),(579,12765628834750780792858),(580,601694174053358496465939718175),(581,68623707732133950362928850439198228514),(582,391851654179446810),(583,549482588402868246),(584,114363102470159),(585,50033617788953),(586,3375184),(587,1053956124741918895),(590,194620672491619),(591,6979977264),(592,194621209395299),(594,15705358563),(595,16242229475),(596,16242262243),(606,67072289849358),(608,117269494144196338226946082),(610,6912786470),(612,8523418197380820164758),(615,1044962122311262374),(621,950351),(625,1053962171786944566),(626,15638249672),(627,15638249640),(628,15638003880),(630,27649384495),(631,8966135553199758074039),(634,102816283877533),(635,73148646149302696086454431),(636,8670956117324985655441),(637,5302173710),(641,549497984988561450),(643,783669770234093594),(652,123616354638624696635285538),(655,133605830910133),(657,130307833036972),(667,15938540885668117930022),(670,206723622551606),(674,856691383666178439769074589722),(675,549502933931933778),(689,1675403390463148084),(692,14831591484),(693,134706416484532),(694,3080293),(698,25233883239),(705,14352120894779474788410),(706,2629649),(712,1950145503224348694),(713,1103512213384478890),(715,1657381842778980369),(716,3473530),(717,1751936541212688394),(718,227052842532886),(719,1769950939722170378),(720,23624032287),(721,1787965338231652362),(722,14315123789751604543522),(723,2312442300355490579888528234397714),(724,1823994135250616330),(725,1842008533760098314),(726,15089887040847405711394),(727,3449143),(728,57179973886000),(729,128658296356944),(730,3547451),(731,129206173147179),(732,8670992143371077992590),(734,14430126223),(735,3514641),(736,127007553347729),(739,3318037),(740,3350805),(742,3449113),(743,3514649),(744,3547417),(745,222849156487367541195838472202),(746,188030850195478),(747,3416349),(748,21475369007),(749,579424854020289055635369484460),(752,3514655),(754,14499591230488700059682),(755,14647165183078376472610),(756,133056612221051),(757,8671010157771131052174),(758,14610375311811408511034),(759,8966149043105503215784),(760,10884029392041627942946),(762,87421510426766),(763,113811735838895),(764,11031603344631304355874),(767,3350827),(768,3506298),(769,127008760971415),(771,4501469454986473979918),(772,202324166148144),(773,3837283081693209870350),(774,3186995),(775,113808983597127),(776,34456821090472030252523530),(777,2883664),(778,2892087),(779,15503999119),(780,414374598507970577),(781,3837386676579804241942),(783,3547447),(784,206716441354291),(785,5302206478),(786,1540278906819895327),(787,601708682971479263127449272524),(788,13208332681418425950255),(789,8043627195683057156252),(790,16443400371),(796,3547457),(797,129206509478058),(798,1693486516503625851),(799,15053097169580437749818),(800,3383418),(801,7600770169993634693134),(802,7785480272),(803,15052993570294320398402),(804,3187015),(805,114363102445735),(808,1099011915513651410),(810,3252579),(811,1288072926217846801),(813,3481935),(814,3514703),(816,3187027),(817,3318099),(819,1089990971021205705),(820,8634058125027579388063),(821,3449175),(823,3514711),(825,3383643),(826,36875595175003460301217806),(828,3514715),(829,15369732284),(830,1288077325875011610),(832,127008761258150),(835,8188035152),(836,133053592027315),(838,37178785752499914044407826),(839,1040455772629704902),(840,549486987993079839),(842,1062978719374221482),(843,8929278094399113904282),(844,2941263),(845,3800470670434248310822),(848,7600896314770914394139),(849,3416427),(850,113813011087535),(851,3481963),(852,1098999260659589167),(853,67074571862064),(854,1089973926376063130),(856,100616052662417),(857,6174761019),(858,1040456873416392902),(861,3383667),(862,3416435),(863,3449203),(866,1801504180029521972),(869,963872583026606138),(871,118208238706833),(872,4362461201),(876,1540294300586926150),(877,3210102802481504575502),(878,175926223003677),(879,391843407506694158),(880,1053945129088696474),(881,8187813948),(882,8929278100439850025010),(883,183623744045070),(884,517972787932512298),(885,6979854396),(886,486432744583692336),(887,43982545698838),(888,522465391034163225),(892,202317052379184),(901,810742502202146832),(906,963870386419859479),(907,170436315242518),(912,4665414777546453007189362027659311),(917,986406529787338927),(933,1058466322915647630),(946,1026941125658214554),(956,14942272563556993196059),(957,8966104026902922125513),(960,1058470171944542378),(961,1094498968896454834),(962,1771099121151404851214),(963,114901045690390),(964,247725469376651278),(965,7248150545),(966,194070782279728),(972,96768768655375),(982,6511193268155883418684713737773098),(987,128655343706227),(1011,986372988977471510),(1012,19260997711),(1013,2028448958775171461897076169121826),(1014,69521130654046725679235086),(1020,12618554848791562289174),(1023,1035926881885814886),(1029,292764215704674342),(1031,1094495120471548102),(1032,35365286459710967164330002),(1033,11677343761),(1034,11678122033),(1035,1504246261309063238),(1036,183623744045126),(1037,125359158403281),(1038,128657491705979),(1039,113813011112078),(1040,1860096054491144290),(1041,1026938926232289433),(1042,2892063),(1043,1040450275608510671),(1044,1360112928807968785),(1045,3383655),(1046,3383583),(1047,2629919),(1048,2398346975798534291481),(1049,133603213631566),(1050,67074571862063),(1051,1058459725644046478),(1052,120409073991837),(1053,29058670640),(1054,292760366138736654),(1055,103366643826715),(1056,3449209),(1057,1860019085119840278),(1058,63778654265391),(1059,1396163716932059167),(1060,86864707313694),(1061,21475368977),(1062,119311240405144),(1063,1026937277300465809),(1064,1094503917638443206),(1065,14497276047),(1066,35737282363430),(1067,113254932553775),(1068,843855),(1069,1026940026482163865),(1070,3383599),(1071,3407994),(1072,2351220),(1073,292760366138703886),(1074,3088464),(1075,950352),(1076,23622975519),(1078,1094492921246490777),(1079,1089999763288317982),(1080,999504),(1081,1040428282691272873),(1082,12322780866295170981919),(1083,126453501706321),(1084,3427974836415235819003942357270562),(1085,999528),(1086,999540),(1087,3481959),(1088,1288079525166702606),(1089,481918149437308975),(1090,1771099121151404851217),(1091,3539066),(1092,15638077608),(1093,134706416238771),(1094,1058466873409683663),(1095,6979715089),(1096,1094495670428688586),(1097,5302132783),(1098,8412692695292820635790),(1099,1734183115005848895502),(1100,113813010628679),(1101,3984857051327128535054),(1102,202317388120143),(1103,3547423),(1104,1053959973032124502),(1105,1058448728514674830),(1106,1058459724436398255),(1107,11142297321521979711530),(1108,101167352111254),(1109,74055672631994579234283722),(1110,133605830926514),(1111,3023151),(1112,114363101986887),(1113,1094478076094898346),(1114,108205613165563492789141574),(1115,247725469376626702),(1116,8966144560948835467414),(1117,1089973375009251358),(1118,21476261953),(1119,127558852591791),(1120,1657403834689519663),(1121,968374535870169230),(1122,118211527385238),(1123,486445391182159942),(1124,11677786177),(1125,1771099123350428139534),(1126,102816283074587),(1127,1288059732078305294),(1128,36874635845224188527067162),(1129,7490080713748104462364),(1130,8523422700980246069390),(1131,1044962122311065775),(1132,103914385440826),(1133,932341340871843994),(1134,3514721),(1135,2914918868504595914774),(1136,3394561233270834855965),(1137,24181431311148993462222862),(1138,549489738181656602),(1139,8929061900173704495227),(1140,1040449725382910154),(1141,3440762),(1142,120410416455834),(1143,3481903),(1144,35737282330638),(1145,8744526850458294542350),(1146,680079281552244784),(1147,129206173646957),(1148,3383607),(1149,2629748),(1150,2629943),(1151,2810167),(1152,157783609884694),(1153,1292580927314640918),(1154,8486213898727913283599),(1155,3383639),(1156,238047958810646),(1157,2547999),(1158,15533252941954410799142),(1159,1292563332980850710),(1160,4501469454986541129742),(1161,3547439),(1162,102815746203675),(1163,1040432131183337622),(1164,125359158419656),(1165,2892119),(1166,932341891634380959),(1167,963869287847886934),(1168,14315123807345938333762),(1169,16309330098),(1171,986391133402873998),(1172,927828388952268815),(1173,8670811988390934077609),(1174,1062978718233223343),(1175,932341340804694166),(1176,1094504467595583658),(1177,3383631),(1179,1067478470241165512),(1180,3416411),(1181,968388282987126926),(1182,1062978719843836079),(1183,1103514964042612886),(1184,2941271),(1185,3800421135785612533785),(1186,197367639392326),(1187,995409330659524750),(1188,1044962120432017583),(1189,1040432130981970062),(1190,8929061886975671803965),(1191,196819494158374),(1192,67073900691478),(1193,1026938926433427615),(1194,29058670609),(1195,8633787858466026315806),(1196,116560246309013),(1197,977382834770772112),(1198,1589895470011703334),(1199,4501528034771005661266),(1200,8486340030308973068315),(1201,10551947485560401289245),(1202,1012735900393213761054998544402),(1203,3481969),(1204,14295900304),(1205,1040455771018895529),(1206,7248609359),(1207,127007553347726),(1208,118211460325521),(1209,716158662750707862),(1210,1053962723422486682),(1211,8412710711890890293448),(1212,8486484158686758821927),(1213,11437828105237896192038),(1214,118211393175694),(1215,3375208),(1216,113812742193233),(1217,102816753819802),(1219,19949416053143706691321866),(1220,1094477526070509718),(1221,247607957051759260403119570954),(1222,25233875029),(1223,6789163015433742418073),(1225,2398346971951317467150),(1226,114363102060686),(1227,468422193693638681),(1228,1053944579131490446),(1229,824246703410585742),(1230,13651540941144370987058),(1231,837748699420827695),(1232,117570471175457090184601610),(1233,990912328639144095),(1234,1089970077414260850),(1235,549489186277941262),(1236,1040455773166624918),(1237,113810192195734),(1238,129207783759915),(1239,1058466322848465038),(1240,1035930177131929702),(1241,96218006151321),(1242,176475307655206),(1243,292764215704682534),(1244,202317052108817),(1245,3080295),(1246,184175177629744),(1248,73148683042801838890270862),(1249,549957784213780339210772401837230210220066),(1250,1058448728581857422),(1251,122406174417886809864421391),(1252,8929264587446643253417),(1253,846824436014648203379814424601),(1254,57179973885969),(1255,111830139837875022511693879),(1256,1026941125658230984),(1257,120409073909919),(1258,292764215704674326),(1259,292766964819312662),(1260,56630218072081),(1261,11812593834),(1262,1504245710948802574),(1263,96218677321870),(1264,134706416500947),(1266,916148777717380262761916268594),(1267,932356186829086879),(1268,1771099123350428106766),(1269,133605831155925),(1270,986391134678106271),(1271,1288079525166702614),(1272,1040450275608436886),(1273,1053968764360220736),(1274,3080437),(1275,1058466323049865370),(1276,3080425),(1277,1441254697042395201),(1279,113810661957786),(1280,972895730905194646),(1281,8080624275417260540046),(1282,1094502817254269082),(1283,3449191),(1284,1040449725315760270),(1285,486447589735653418),(1286,14430126247),(1287,1540278906014588953),(1288,1094498968359354550),(1289,936862535503962271),(1290,87420771614784),(1291,113813010833550),(1292,1094477526070542490),(1293,99517681959056),(1294,118211594543254),(1295,986391685037965469),(1296,100616455241779),(1297,12416557208),(1299,810742502202261534),(1300,111611974123661),(1301,1094495120471548054),(1302,129207314784410),(1303,1094498968963555482),(1304,1058466322915647686),(1305,23623327836),(1306,118211594494102),(1307,292764215704682518),(1308,2914918868503522131982),(1309,4538290900382188257302),(1310,133605495554226),(1311,1040432681274695830),(1312,1288077324264357913),(1313,133604555841719),(1314,999489),(1315,549471593488007194),(1316,127007620407462),(1317,8634067138824709456076),(1318,103375628089504463476916294),(1319,12282306713),(1320,7785160764),(1321,986391685037965471),(1322,25234940137),(1323,8966176092744169619654),(1324,47834125090838),(1325,193528677974096),(1326,43432789884945),(1327,129206173704365),(1328,67072289882134),(1329,68916704768358342830153928),(1330,1040449725517127830),(1331,43985767317574),(1332,129207784661197),(1333,129207784562893),(1334,936862535235395729),(1335,8375664079363223412878),(1336,788217356233130129),(1337,914293953456300074),(1338,1099011914909311159),(1339,986376289995956366),(1340,118211795869846),(1342,113811735699610),(1343,157783609982998),(1344,196819494387782),(1345,128104850071694),(1346,8634058125577939419334),(1347,1089997566144110694),(1348,6899906536318566621334),(1349,27716902971),(1350,50031738740758),(1351,1094477526137757862),(1352,2809978),(1353,1058472920723611790),(1354,15638003897),(1355,13960339623),(1356,1504245711217238030),(1357,127008761389254),(1358,113811735707807),(1359,391857152744415257),(1360,486445939662864454),(1361,8187813936),(1362,6174548028),(1363,103375185313601849316196424),(1364,188030649032774),(1365,113812741693515),(1366,113813010128967),(1367,13960339658),(1368,188030649950295),(1369,12349530290),(1370,981870490338172944),(1371,8670996659617572446408),(1372,1094503917570941109),(1373,2629736),(1374,289712427268365160154757873716),(1375,824256049930616982),(1376,100617059385495),(1377,109413689344166),(1378,113811266068646),(1379,133606435258599),(1380,15571149026),(1382,6912745520),(1383,3288653839),(1384,127008761307311),(1385,534854176828936409132123234440),(1386,118761685901462),(1387,127000640020519),(1388,127008023134358),(1389,127008023134367),(1390,843793),(1391,2941275),(1392,73450656103665879947215002),(1393,1089973376687325334),(1394,23623073871),(1395,990912328102273183),(1396,1040455771018805398),(1397,986404330831208603),(1398,127007553347743),(1399,86446313656242191148179487),(1400,133604018970807),(1401,1089973376687399062),(1402,133603213631631),(1403,1089998115900416159),(1404,127007485984943),(1405,5313130711024602046502),(1406,125359158263965),(1407,13651612998738408783922),(1408,2744641),(1409,4243233072146473934862),(1410,8929206035155875692742),(1412,127008761110687),(1413,1094504467595583690),(1414,25234825442),(1415,999503),(1416,133605831139541),(1417,972895730301067417),(1418,1044962121573015718),(1419,133605830860978),(1420,133605830877365),(1421,127008090284215),(1422,27716903019),(1423,1288059732078313497),(1424,1089991520709894349),(1425,130305953980587),(1426,1058449279075868826),(1427,8670996659618042249416),(1428,13356171447),(1429,127008023134391),(1430,127008090284182),(1431,118761685434439),(1432,133605361385687),(1433,549465545972727846),(1435,127005875388566),(1436,206723689791654),(1437,121508585685146),(1438,8929070911221921120426),(1439,175933538566209),(1440,391857152744218649),(1441,28991971419),(1442,1053962173465280654),(1443,1094478076094898330),(1444,986391685037899935),(1445,15638044840),(1446,133603213639863),(1447,932332544577454225),(1448,255041945181199821217651351566),(1449,1058466323519676623),(1450,8929215044004330725581),(1451,121510666248348),(1452,7600842271573104132118),(1453,127007486197935),(1454,1094503917571219669),(1455,15637250127),(1456,1035941169227898927),(1457,292759816382890001),(1458,1062970472500002995),(1459,15089887047994768236578),(1460,8929291613443661979830),(1461,2883805),(1462,391843407506694170),(1463,129207314809039),(1464,113261912137782),(1465,11437508310083813433366),(1466,1288077325875011598),(1467,65288746528713412862705809),(1468,113810125045910),(1469,8117382631936224346265),(1470,1026942225639629000),(1472,1058448728716075162),(1473,11812593815),(1474,23018995743),(1475,1094503917571096746),(1476,127006881923177),(1477,206724495196338),(1478,23689961520),(1479,14564376781),(1480,103916332564659),(1481,113812742193227),(1482,133604757094517),(1483,127008761307319),(1485,127558852665527),(1486,133055538471123),(1487,29058670652),(1488,238048629973021),(1489,109413152407694),(1490,118761685827751),(1491,1396179110363324454),(1492,1026938926433222798),(1493,1044962122311000233),(1494,936862535235526815),(1495,2809960),(1496,130307833036971),(1497,8670987648019868508330),(1498,8670987648019868377263),(1499,6899893027719043416128),(1500,1058448728514674833),(1501,6912745519),(1502,1288079523287638030),(1503,69823878784447326914224270),(1504,1819521877275213875),(1505,8412692696942356586638),(1506,3448935),(1508,1094498968963571890),(1509,411077715929231053555777641852316439298066),(1510,2398346971951317467174),(1511,3652689537967054798858),(1512,1044962121573064870),(1513,98967590600768),(1514,128107534688406),(1515,100617260753049),(1516,118209245339802),(1517,1094503914618151085),(1518,1094503917571063974),(1519,1035945575864393792),(1520,1094503917638443174),(1524,10671562897),(1525,96218677297311),(1526,549482587329052689),(1528,101717040857255),(1529,121510397894811),(1531,8929070911222122463386),(1532,837765749569536142),(1533,129207784399021),(1534,129207784300717),(1535,842269349196808334),(1536,2842746),(1537,8187813935),(1538,968390482211307670),(1539,981886983817895994),(1540,56524034363536096271450254),(1541,986406528444915871),(1542,118209782366383),(1543,968376735967207581),(1544,120406858768467),(1545,8929070911221921120410),(1546,7600878270131204579382),(1547,8486321992267675230262),(1548,102816485359786),(1549,1058470170803527855),(1550,1058448728514551950),(1551,15504023778),(1552,1058448728514478119),(1553,127008761053359),(1554,96768768680081),(1555,96218677321873),(1556,874022846152395187103868510222),(1558,202317388111920),(1560,999516),(1561,6979706897),(1562,11142761248908380553254),(1563,29059588161),(1565,1089990971021189270),(1566,13355929156955920621615),(1567,1094503917571219657),(1568,463918595744325654),(1569,1288072927291629590),(1570,43435675926545),(1571,10738720922),(1572,7600878300365559554063),(1573,57179906777136),(1574,28723593247),(1575,13208386729564038815782),(1576,927827294809628700),(1577,8744810635517526139046),(1578,96768767614991),(1579,113811198918822),(1580,127008760987814),(1581,1040432130981437511),(1582,114363102257303),(1584,128658296356969),(1585,109412288162616967747461162),(1586,129205167063215),(1587,8043618117555973234715),(1588,96768432914478),(1589,124806650757288),(1590,8412557571359201657000),(1591,1099011914909573335),(1592,15089733908563597959195),(1595,68916852234211894783967389),(1596,13825605713),(1597,96768164479022),(1598,8412557571909225906326),(1599,194067493699606),(1600,1022662088029662530512739385375),(1601,127558852731046),(1602,1053969871388991654),(1603,12349530255),(1605,120410617364555),(1606,1040432681274720431),(1607,133605092925618),(1608,118209849516198),(1609,8486430102296889712670),(1610,1396179110363324438),(1611,8375664084311025746090),(1612,67076048338966),(1613,102816485359770),(1614,1053941280395296874),(1616,8486430115490425069607),(1617,981870484633411611),(1618,2883676),(1619,8486484121854260568154),(1620,711654509138894875),(1622,8486186877128538316823),(1623,69518842685763405895426071),(1624,1288072926217814033),(1625,3210026235790281293849),(1626,133055538454671),(1627,1292580925502439455),(1628,1058442131310518414),(1629,1094503917571203273),(1630,8966176086146227331247),(1631,175926223011887),(1632,100953866267494516076961806),(1634,2629712),(1635,62870562861605474578579596),(1637,842269349196734606),(1638,12322888959833724805134),(1639,6936696433977169379421),(1640,96768768680078),(1641,1058466322848006215),(1644,102815075917981),(1645,999527),(1646,6912745532),(1647,133056611442779),(1649,747805852612901954708832616486),(1651,127008761110703),(1652,35365286378646173804355594),(1653,93702598165046504173453352),(1654,127004733939783),(1655,15369650290),(1656,1089999766509543502),(1657,8633923006042299809964),(1658,1053962173397557326),(1659,133056612311163),(1660,119855022694464),(1661,57180779307056),(1662,23689961519),(1663,50582837010479),(1664,15052993575241854238749),(1665,247616118039010497991362625546),(1666,8043744286519219970071),(1667,3210026233041032364063),(1668,960671696029296936800586317853),(1669,118761685901495),(1670,12322785372643577421855),(1671,34456821103986127669518346),(1672,981883686357368922),(1673,134156257820765),(1674,128658095661223),(1675,13208332681419566997542),(1677,851230361647308827),(1678,119857237172288),(1679,12765628834200420605963),(1680,102262836715584),(1681,1026919682966642856),(1682,108203104088588605979025455),(1683,8633913994994351669371),(1684,133056611958907),(1685,1089999767046414422),(1686,1053955574985613390),(1687,1693482118187745386),(1688,1693479916211699770),(1689,837748703783444496),(1690,1053944577990287390),(1691,1035947769317908582),(1692,1053968771272630374),(1693,1053944579600900150),(1694,7600896314764337471503),(1695,20439192892361412631107624969131540538),(1696,981886983952359454),(1697,8043627195683594027164),(1701,981886985562972214),(1702,15435898944),(1705,1053968769125146726),(1706,1049452525919731854),(1707,8966158069548157657238),(1709,119310770569368),(1710,1089984369185931345),(1711,43435675738143),(1712,9003065071243036688555),(1713,1914087021539237905),(1714,1040450275608486038),(1715,981897980947685454),(1716,69823878775441777262977166),(1718,85771571306524),(1719,108861315989585),(1720,9664077871),(1722,837753101829955608),(1724,1053944577587634200),(1725,981886983012835344),(1726,15680196381248863199246),(1727,68916852360328629752225946),(1728,6973639411135840378894),(1729,56523849801464234482458638),(1731,8670987648569691291822),(1733,133056611442752),(1734,119859250683968),(1735,927843786075037774),(1736,120410617389210),(1737,71031845184198595394535566),(1738,66497856869826268782346380),(1739,1666398940054568995),(1741,1089999762885664792),(1742,1089999768120156262),(1743,68915671633582329186009230),(1744,8080642281021287686286),(1746,1288061931101593614),(1748,118211392823450),(1749,15772459210),(1750,8486322008206566809616),(1751,119860592590929),(1752,1026938926232314009),(1753,819722206686101526),(1754,1892581),(1755,1810554),(1756,2351184),(1757,2914833287466688176150),(1758,3514460),(1759,247718872306892822),(1760,2351183),(1761,43433863667734),(1762,13825089600),(1763,175933605888065),(1764,113260301525022),(1765,22482223184),(1766,569514684466311558502000484394),(1768,1288183427136430099),(1769,127558852731055),(1770,127008761372847),(1771,183623744012302),(1772,1058456975590146147),(1773,3539024),(1774,2351226),(1775,549456198714441742),(1780,2007119),(1781,2629711),(1782,5302132796),(1783,238046347968526),(1785,188568324718606),(1788,1058466323519627465),(1790,8633918499144137556140),(1791,207272102518806),(1794,599233709255209296725185814699),(1795,227054990180374),(1796,2883663),(1797,3375183),(1798,103372123536944360764137494),(1799,517964540790104090),(1800,824258249557745814),(1801,26297162157915291007500302),(1802,1932107468168159302),(1803,104576584920183399508426778),(1804,1360182748199043086),(1805,2951834876848101343246),(1806,819738700904136727),(1808,1288055334031802385),(1809,3039354),(1811,23624130640),(1812,57179973885999),(1813,3022970),(1815,123323051633053589404500040),(1816,1932092074401251350),(1817,127558852329543),(1818,22482001967),(1819,12322906976431189925902),(1820,534852967607878815681713741969),(1821,292766963208503318),(1822,2351169),(1823,247606446115881704746322771996),(1824,846816881224395310870028804166),(1825,1860030078893899793),(1829,23623073809),(1830,1441281085925613633),(1831,12765696388194294521885),(1832,127007485976746),(1834,2744442),(1835,4949509651067026421044859769364655),(1836,123623216890462264161968142),(1837,57494019740243527650937497111312646170),(1838,157239759593498),(1839,1612415117013073984),(1841,123323051727645674589175860),(1842,517963990765797398),(1843,1040455771018879146),(1844,101716571005079),(1845,86869606268958),(1846,819702965232459799),(1848,4501523500381562552346),(1849,1360122824748253222),(1850,119311039037584),(1851,8929160994209852932219),(1852,599232802117798418224710410263),(1853,1000285777286429109445917474850),(1854,37176867295617647982624782),(1855,4538254862241199677471),(1856,157240296464410),(1857,47834259390486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc057862113ad 0x21042f4839d1816 0xb8c3d182e90c66 0x362c165803f0aee) (w 0x13346ce439d9a52 0x135c13c817b0302 0xe452885730a76 0x18cc47c8841073a)) (q (w 0xb2c25482e90c5e 0x15dc17187a31b16 0xc2c1d4439d807e 0x367411f84d319e2) (w 0x5a40bd818109ae 0x210405d82790ae6 0x18bc31989d711f2 0x12a452882e90a76))) (q (q (w 0xb2c3ea877519be 0xfc2bb82e30f46 0xb2c2b443a99b16 0x13dc437441f9b16) (w 0xb8c2f480390752 0x2a6467843a99a52 0x29c449780430e1e 0x275c49980a902a2)) (q (w 0x2944174853b0c5e 0xea41ce87290596 0x17a4573834d020e 0x15dc17187a3083e) (w 0xea66948d8b007e 0x16ac04d80370239 0x34042e485ad18e2 0x15cc4348ca50666)))) (q (q (q (w 0x175c42088dd016a 0x18cc31b886f13ae 0x14ec2b0855f0c62 0x200452882e90752) (w 0x362c16587d50eea 0x32740cd82df0e8a 0x1e8c69482d905ba 0xfc2bb839d05c6)) (q (w 0x26e03185f4806f 0x1f8c42e81a90711 0x17640d181690c5e 0x13dc0dc886f018e) (w 0x17a425487a3167a 0xe411080371a52 0x47601f85771b16 0x13646ce8199099d))) (q (q (w 0xc8a171c4a909ae 0x30cc24f870f074a 0x17a404287e305c6 0xfc2bb8d8b0442) (w 0x7440f48594810b 0x2d244d182c30c5a 0x474042886f020e 0xdc69485e90072)) (q (w 0x16541be8522823b 0x116422d81c70c5a 0xa420f4c2c50586 0xafc64e82891cd2) (w 0x33c2171c193038e 0x276c62b82151896 0x367426c819305c6 0x15dc6c584a919ce))))) (q (q (q (q (w 0xdc08e81e9007e 0x33c2171c5e91a52 0x16545b4872b07a2 0x31c0b48dd5127e) (w 0x362c08387a310de 0x4740f484a905c6 0x15dc2f48d29006e 0x8bc6b74323807e)) (q (w 0x4c0058b830b66 0x32740b48dd50646 0x2cf443781c7018e 0x7a417181070f46) (w 0x34a42f484a9023a 0xfc2bb8d8b006e 0xb8e71e8138823b 0x366c16180af01d2))) (q (q (w 0xdc6948db104a6 0x5a467b891908e2 0x17a408e87a3018e 0xc8e01f85771b16) (w 0xc8c43781071825 0xc8e01b8d290bd2 0x33c4387822b19f5 0x15dc22f806700b2)) (q (w 0x1c3a1c4cd8b007e 0x854691822f111e 0x64c1c482110426 0xc8c6738d9d09b2) (w 0x15dc08e8cf70952 0x10d414e4323807e 0x5b4643800f1c0a 0x3240e8815116f2)))) (q (q (q (w 0x41c5a482c3020e 0x34a467b808510de 0x17a408e8471006e 0x3672042c3230072) (w 0x7ec453817b0d02 0x6e42ec862f10ba 0x88404287a3167a 0x47448c83230072)) (q (w 0x34a467b85e90952 0xfc2bb8d8b006e 0x8840518cf2810b 0x5cc01b8d2903ea) (w 0x28e01f85770f46 0x26dc0bd8c590c79 0xbb431988410952 0x34bc0cb8c58823b))) (q (q (w 0x18cc420811d0a76 0x1e8c0b784a905da 0x28c01c803f0aee 0x2bc6cd411d9b16) (w 0x5ec5d48dbf015a 0x164063821102d2 0x3a4083886f1706 0x1c3c3d18cf70bd2)) (q (w 0x15dc08e82150456 0x28c01c8d29007e 0x56a056cd8b010a 0x1f403c881b01c6) (w 0x164020801f02a2 0x11c448c84751706 0xb0c0f4898304ce 0x854115870f015a)))))) (q (q (q (q (q (w 0x17a40518039023a 0x362c01b8d2919ee 0x2140b9803f0aee 0x366c71e8a40807f) (w 0x21bc6068bd71a56 0xb0c67980e9020e 0x2140b9803f0492 0xdc69485e91b16)) (q (w 0x63414a8286806f 0x46c174403f8186 0xb5c03f407d81aa 0x21620787ee80ff) (w 0x1f02051cb4d006d 0x2182056c7591c76 0xba438e87bf1396 0x1774416866b0c5e))) (q (q (w 0x38342b840c78272 0x18bc31989071082 0x31c3ab875105d2 0x30c06480370596) (w 0x22cc50c80e9019e 0x148a063c0a9006e 0x395c4a485951696 0x159c58b81d1094a)) (q (w 0x2bc40b7817302ee 0x17bc6cf411d806e 0x7440fdc2110356 0xdc57a80a30506) (w 0x31c06782bd023a 0x47606180a31446 0x260c37081e503f5 0xdc57a811d168e)))) (q (q (q (w 0x28e06380a30506 0x20ca063c5ef02f1 0x34542ab855d09b6 0x28e01b80a31312) (w 0x4763d3857f0f91 0x15742ad8dff0ae1 0x1ea43d8826083f7 0x20043ea82608507)) (q (w 0x65401c82830afe 0x35e408e80a90a6a 0xdc144828b017e 0x7ec2ab42838146) (w 0x5a414184a503f7 0xdc14580a9019a 0xa7468a8b168507 0x34c1418037034e))) (q (q (w 0x34c064829081a7 0xf7c26484a481a7 0x34542ad42839792 0x34542ab4289806e) (w 0x241c36685710aba 0x34c6bc80bf0522 0x2cda14ec0370146 0x64c59f42d7817e)) (q (w 0x26ac36b81570c72 0xc442ae8d2d0ae2 0xb5c2528d530aae 0xa241e2829d07f2) (w 0x2fc148828302d2 0x207408e80d31af2 0x174a069c0a3006e 0xa408887690f52))))) (q (q (q (q (w 0x4f46e880d5054e 0x18e444f85d105d2 0x2c451d840f0ce2 0x4443b485d28507) (w 0x374406a82a70052 0x227c2e88139027a 0x15742b88a510dae 0xa0c1e282f30ab2)) (q (w 0x207421980370162 0x44605180d31a6a 0xf7c64780cf1809 0xdc08e811102d2) (w 0x4460518d79103a 0xa262b283dd0ab1 0xa7637e857f0e1d 0x3a418d8e5d0741))) (q (q (w 0xa4216bc4591496 0xc6e08880c31a2a 0x357a088cbd70221 0x4ec074845b069a) (w 0x14440e8e0b105a 0xdc18d85570b0e 0xe405180d31a6a 0x2a5c14840d38222)) (q (w 0x34b42ae8867074a 0xc6c2ab80a901a6 0x2282069c0a3006e 0x207418d8bc903f6) (w 0x28e06980a3006e 0xda069ce831141 0x1d12088c81d0512 0xda20fdc7330afe)))) (q (q (q (w 0x287a18dc03d169e 0x1604727432385be 0xe762be8c628713 0x19d21d4c2fd1b61) (w 0xc1c24143d18b02 0x10d60ac8e38883f 0x3902241c0731cb5 0xbcc1e444c98816)) (q (w 0xea618083a88793 0x1292146c3450519 0xf7c5e484250656 0x19f409c81690152) (w 0xf7c5c54345806e 0x103c04a8570899f 0x2141e28b8a812b 0x15c226dc40b006e))) (q (q (w 0x13de014884719d2 0x6da291c06719a1 0x8bc0af4569800a 0x19c431c82e9176e) (w 0xb2464d8211081e 0x15641e282c30596 0xb0c27a80370b12 0x54400880a9029a)) (q (w 0x172667c87c88b67 0x20422d9c0630b65 0x9ec12d83f5010e 0x1744059857101aa) (w 0x241c36686710c3e 0x8440d780c68ba7 0x18c0cb84d30ace 0x175e01b88090ab2))))))) (q (q (q (q (q (q (w 0x29bc0d7856702f1 0x135426980630ab2 0x15f43fa87f7032e 0x19a467a83110bae) (w 0x1044207830b078a 0xa7c29a81c70ba6 0x41c27180b3006e 0x5ec5f545d78146)) (q (w 0xba431788f904fa 0x175c16085c90596 0x41c23c84e30166 0x28ca2d9c0a30b66) (w 0x136c21b86d511ba 0x14d42be85d3010a 0x2cc14f840b006e 0x21623c80a309c6))) (q (q (w 0x174446e807d1465 0x15c436b86d50c72 0x17241e285590aba 0xdc29a85d3081e) (w 0x28c27180b3053e 0x21427a873d08f2 0x41c0a28a52810b 0x2162d98085028b)) (q (w 0x214083809b0289 0x237463c8a5a828b 0xb2c2e482e90c6e 0x51420582c3125e) (w 0x1a2a26dc08514e2 0x175e65285b392aa 0x15f43a2870f08ca 0x2fcc18184528bc7)))) (q (q (q (w 0xf8e01b855907c6 0x119c23483b910f1 0x219c0bc82d505a6 0x15742b38a5106aa) (w 0x1fcc39e870707c6 0x178c3fa87710fa2 0x29c426d82bd0b92 0x71c04284f50816)) (q (w 0x21405e8145006e 0x32742be8d108773 0xb7416c806313be 0xee60a283b90582) (w 0x1eb40c2806519e9 0x178c383821f0536 0xe405184e309ea 0x51404283b917d2))) (q (q (w 0x6160dc81450b92 0x37f21f1c57d1011 0x6cc269445382e6 0x50c007898f09b7) (w 0x12940c8808509ea 0x5e420581450f06 0xee422980371246 0x61416482c105ba)) (q (w 0x16242c786a88287 0x50c00b832919ea 0x5e425280210322 0x102c01b89230f06) (w 0x17241dc84530072 0x2f416082dd028a 0x25ca010c085030a 0x103414e40858206))))) (q (q (q (q (w 0x28a20a1c98f02ae 0x54c052812f0636 0x50c097c10308ea 0xda20a1c16d103a) (w 0x5240728065171e 0xb940818153014a 0xbb431b88dd0286 0x2f440e82150356)) (q (w 0xec4309414382da 0x15c696829d028b 0x18dc0a488dd00ca 0xb94174810302a6) (w 0x5b405e881d0596 0x4be0b6812e8293 0x18dc69688dd0289 0xa7400b829b00ca))) (q (q (w 0x2e3c21580270676 0x26cc01c816d017a 0x10aa013c98f034e 0x2f406f80270682) (w 0x18c10640278222 0x5143688038828b 0x29c0138157053a 0x74c0a18149025e)) (q (w 0x9e088881d02da 0x4be0ab86d10539 0x3740538103188d 0x37605e881d025e) (w 0x354c097c3110989 0x2eb40bd81971a5a 0x10ac19f8341002e 0x18c04280a701c6)))) (q (q (q (w 0x21605e881d0816 0xa5c04280dd0071 0x84088840b004e 0x161442540278146) (w 0x84013801b053a 0xa742c282e8804f 0x159c2ca8be90596 0x5dc40e8919006e)) (q (w 0x354c5768d2c810b 0x276a06ecbbb0d52 0x37401c8a71046e 0x246418480850706) (w 0x5dc0b780bd103a 0x5cc0e980370ace 0xe453886fc810b 0x176436e822b01bb))) (q (q (w 0x3824345863905da 0x34b41b480a503f6 0x247401c4143903a 0xbb42ec8215028b) (w 0xdcc1e38bc08293 0x329430982ef07e2 0x9e41fc856d0ae2 0x23e4483884111ba)) (q (w 0x52431786330c6e 0x19418e801702f6 0xbf419680230286 0x74c2ac83c5010a) (w 0x44401381730ace 0x840518d3b006e 0x40c0fd4023817a 0x18e42e8845900fa)))))) (q (q (q (q (q (w 0xd5436b83c508be 0x2cc40e85710de2 0xba4151827a804f 0x19c42e986390c3e) (w 0x15742ac83c5081e 0x8c6bc80b3004e 0x8469d80370a6a 0x1ea41e340238146)) (q (w 0xdcc1f8833302d6 0x5840ce82a304b2 0x32942b685710ae6 0x19fc366827d04f6) (w 0x103c33889070c3e 0x9e0ee840b01a6 0x1f6400857f0f61 0x18e4174802705d9))) (q (q (w 0x1ea2013c40f0ce2 0x2af2042c7d50afe 0x184c197837307e2 0x23741fc8571194a) (w 0x18cc31b89071082 0x8c08e40d38c5e 0xf1401340218042 0x34ec0108d350176)) (q (w 0x262a011c11d0146 0x24c014816104b2 0x9ec31281dd033a 0xbb433e8b7504fa) (w 0x18e444f861f120e 0x29442b886d70d9a 0xdc01185590aba 0x2ec08e808500fa)))) (q (q (q (w 0x28c69d80211a6a 0xb7416c8c6a8047 0x6bc0338d54804f 0x44619488bf15f2) (w 0x28ec31c80e913f5 0x50e31280bb0ce2 0x5260a183e90f2d 0x5ae31280bb1be5)) (q (w 0x5260a487931252 0x616028822110c5 0x83601b8de90ab1 0x102c5f98b3b0045) (w 0x65c676431b841a 0x21041fc85730a7a 0xe433f8683120e 0x8405181491c12))) (q (q (w 0x8341e2838b0046 0x13dc0a187ba8293 0x227c30f86cd16ea 0x189451d8671120e) (w 0xdc29a81490176 0x8341e28023053e 0xe426b88be8293 0x157442086a90ae6)) (q (w 0xebc70488670d06 0x241c1fc830b1926 0x1d441e2838b1c16 0xc6c10680210292) (w 0x3a4430867c8293 0xf142ac84590aba 0xdc0518793041b 0xcee33f840c8637))))) (q (q (q (q (w 0x1e4c18d8625120e 0x28f219fc6ff0146 0x19fc4838625078a 0xdc19f845f194a) (w 0x22c219fc0a30f26 0x241c5ba84110086 0x213c345867f113e 0x1f1422f846d194a)) (q (w 0x1ef405187930176 0xc6e18d833f0292 0x85c5ba83bf0921 0x19c4074889f11da) (w 0x2ec3e286251476 0x1ef419f80a30f26 0xc6e18d80370292 0x50c1e28e3d15dd))) (q (q (w 0x52401180a30f2e 0x8340a1433f8636 0x50e18d8023006e 0x219c18483a505ad) (w 0x156c2ae835f094a 0x248c19f855908ae 0xc6c71e80370512 0xb0c1d28aea841b)) (q (w 0xa262ae858910ce 0xeec16bc5c10df5 0x137c7174369874a 0xbb42b982d316ce) (w 0x18e4483884105d2 0x21a4345867f0d06 0x155c25284bb06d2 0x1cc410683c50512)))) (q (q (q (w 0x28c0a187670f3a 0xdc19f831b0292 0x34220a1c0230646 0x89c2cd82e905a6) (w 0x4ec37d80b701da 0x207c021805b027a 0x8363ce87670f2a 0x227c106844f1479)) (q (w 0x2464652868b0c72 0xdc3cf87970e62 0x117c18d81490146 0xd2106c14308ea) (w 0x15742ac8bf3089e 0x50c20580370ae2 0x343a0a1c20d0176 0x19f442385d50052))) (q (q (w 0x187c48382e916ea 0x1b5c3668639113e 0x102c01b85350286 0x83405d8023053e) (w 0xa430841438636 0x2dd433e884705a6 0x18e444f861f05d2 0x12fc4da82e8841b)) (q (w 0x158c55382d304b6 0x198436383c5149a 0xf1c23585590c92 0xfc4199855d1242) (w 0x184c2b9857106e6 0x19c434586d7194a 0x52421980370a6a 0x1d6c3a987510e9a)))))))) (q (q (q (q (q (q (q (w 0xa2605180210286 0x184c1db8b671a01 0x1d6c3a98749194a 0x12fc34682788637) (w 0xcc42078aa70172 0x15643268e63078a 0x15c40d0855d0b5a 0x1a0c48388410ae6)) (q (w 0xdc169831b0cfe 0x1d243a68023053e 0x77430f81490eb6 0xa2431c82e905da) (w 0x28c01081430ea2 0x840a183230e5a 0x15f43ac40b98046 0x67404a41438ec2))) (q (q (w 0xba417682d50293 0x20b433886d70c5e 0x258c1068b6d1b7e 0x38fa0eec0bb01e2) (w 0xba412cc2ed04b2 0x36fc33e882d0c5e 0xb7c41f80bb16da 0x14d40ee87450513)) (q (w 0x138c011829f006e 0x2e40a185c90146 0x1f5440087750042 0x8a42e441dd8afa) (w 0x23e427b431b8172 0xa2439e43318c5e 0x50c2e48023053e 0x1dc405184e30042)))) (q (q (q (w 0xa2605c81dd0fe6 0xb0c165833105d1 0x1f44144820d0dae 0x172405184e303ba) (w 0xa7c01080b90286 0x3a401b85350046 0xba416a80948663 0x1b7c416831b0c5e)) (q (w 0x2ec1988b7510c6 0xa2410686d70ce2 0x28c27181dd0fa2 0x8405c81430b92) (w 0xdc29a8023053e 0x18bc0a482ec812b 0x36fc33e82d5105a 0x1b5c04a80ad16da))) (q (q (w 0x1f44144820d0ce2 0x17240a180bb03ba 0x8c14f80b909c6 0xdc29a80a30042) (w 0x158c1f88ca48043 0x15c40d085ad0d92 0x14d433f86cd0ae6 0x2072011c2ed006e)) (q (w 0x12ec2528bc91a86 0x17cc13c81f70306 0x5a429a85e50b4e 0x34da04ac0370042) (w 0xdc25288091792 0x252056c02102d2 0x4e409d80b50452 0xb54011882d11f2))))) (q (q (q (q (w 0xba417682cb05a6 0x340a011c135021e 0x329424084650fa2 0x129446a8cf5009e) (w 0x15742ac855707be 0x15c405480b50086 0x210446e81390276 0x18bc3198637105a)) (q (w 0x840b489230046 0x227c1a24023806e 0x15b42be86d70fe6 0x2e52011c0231002) (w 0xb4440e8a5107be 0xdc0108169053e 0x2e60548ad8812b 0x15c436b889f0272))) (q (q (w 0x2f242ac84a50aba 0x25401184e307be 0xdc051802102d2 0x52610a87988047) (w 0x18743b885e10689 0x1d9c3ba82790afa 0x28c011816502c2 0x5961ef8ad88047)) (q (w 0x17942f985910305 0x1d2430f827d033a 0x2a40b241838eb6 0x12ec529874d0306) (w 0x35404385a68307 0x9f413d8d79033a 0x1da40b280a90182 0x60c69d807d1a6a)))) (q (q (q (w 0x18e42e8861f05da 0x1b5c16582d305aa 0x157404a857114a2 0xf7c5e48559094a) (w 0x28c01081690a6a 0x374a03ec023006e 0x2abc6798cf516be 0x2ec41be85210706)) (q (w 0xb0401081690a2a 0x206c4744095903a 0x165417b8b5716fa 0x15344918473012a) (w 0x840b484a515b6 0x64459c40c1806e 0x18cc420832b094a 0x304165802705d2))) (q (q (w 0x20740108169094a 0x11cc1958a9a8183 0x5e410a8cd08307 0x18e40e3806305da) (w 0x15bc42286d70072 0xb040c180ad09b2 0x2c5c40e89230b12 0x5a401b85570aba)) (q (w 0x1f40a180c10042 0x1cf2011c10f0046 0x13d403ec7450afa 0x36440fd40c1903a) (w 0x129406581648343 0x840b480c11792 0xd1469a40c1806e 0x1cc20eec0a31a76)))))) (q (q (q (q (q (w 0x774191872d068a 0x15742b886d7113e 0x840b483df0ab2 0x8c06080370146) (w 0x87c02388ca83bb 0xc6e2ae88668513 0x155c2ca80950949 0xebc67a4095806e)) (q (w 0xdc04a834b0636 0x1f42be881d05be 0x25c204ac1dd0046 0x2bc171431b909e) (w 0x25457e83a908f2 0xdc01081691246 0x3040a180a309c6 0x25601181dd00fa))) (q (q (w 0x16bc317825904f5 0x4e46df85dd105a 0x2ea212cc0af1062 0x248c71e813b0086) (w 0x96423c80c5006e 0xa7c04a87710fe6 0x138c0608143103a 0x840b481dd0046)) (q (w 0x27c69143318146 0x56403c8133045e 0xf442d80de80f3 0xb0416180790246) (w 0x1c1c01c81590036 0x4ec32b804300a2 0x15d40564079818a 0x29bc2ab8dd50aba)))) (q (q (q (w 0x207401b802102d2 0x16452e8706813f 0x177442082c1013e 0x20b431782ed042a) (w 0xcc467a82f700f2 0x1dc43f9825908f2 0xb7c04a84e3053e 0x8c060814300fa)) (q (w 0xdc49181dd103a 0x141c051802102d2 0x3040a1833119ea 0x1724011c1dd0046) (w 0x177442084ce80f3 0x5a45298751068a 0x1e43c980370042 0x15642c480230146))) (q (q (w 0xdc010816907be 0x8e011811d00f2 0x185c1928d691749 0x24dc1cf4079847e) (w 0x20fc0114095903e 0x3a437040ad903a 0x1292060c81d0046 0x15642ab8415117e)) (q (w 0x29442b9855d09ae 0x18cc420802102d2 0xb2c01b80c105d2 0x22b2091c0ad0b92) (w 0x62404f81af190a 0x210416c80c710a6 0x3a416482e90c66 0xb2c16e80c10046))))) (q (q (q (q (w 0x48c40e80ad0b92 0x27e0108169006e 0x157401180e90805 0x5a404f83df0ab2) (w 0x2072011c0370042 0x333a04fc0a3049e 0x28e226844701d2 0x1e6a056cca318cd)) (q (w 0x19fa060c723015e 0x6bc43941238c82 0x3e43d541339756 0x276a0eec7550fb6) (w 0x69455f42598392 0xcfe2c089a68663 0xd163de88590f8d 0xda63af8add0de9))) (q (q (w 0x1d7a1bec5e10275 0x35c446543b99776 0x8ac37a43c7877a 0x100e6dc813a87d3) (w 0x1bfc3d38049067d 0x2a3a229c7c10f7a 0x61e0c3892b0356 0xfe2239c0af1b75)) (q (w 0x8fc69c44918622 0x200a11fc17b0302 0x25e2262c7f50afa 0x2d121f1c18107c6) (w 0x1672267c067064e 0x1764532862f0152 0xe411f84a50aa6 0x93c2718239099e)))) (q (q (q (w 0x1cc40e80230b92 0x97c26c823a847f 0xba42b9819d044a 0x210425885d905da) (w 0x1a2c34188670c72 0x8fc67a83af1c12 0x138a11dc1610b92 0x1cc011824f07c6)) (q (w 0x14ac2b9423f903a 0x23e446e86cd0c26 0x172413c89b70c3a 0x8e412784e30476) (w 0x8ee011881d00e6 0x11721f1c1550d61 0x253a0a0c45b0282 0x280a267c3950d32))) (q (q (w 0x13d6034839f18ba 0x113c0af82df03d1 0x2e0c4cc89e700ee 0x13d449789ff0026) (w 0x285c4cc41e980d2 0x1a40f4810708aa 0x13de6c8815e83d3 0x26c62e8b8300ee)) (q (w 0x21c2283c92f11b6 0x541d08521874a 0x1a408e89990ac7 0x2742283c507020e) (w 0x1f142838365103e 0x26bc4cc450780d2 0x7a22b3c0110026 0x24bc04d8013135e))))))) (q (q (q (q (q (q (w 0x16520f4c50700d2 0x5bc28682e50a9a 0xf0c11b8b550706 0x8444cc8bf900ee) (w 0x207c1d18327002a 0x141c22a845109ea 0x7a403481070206 0x53c083856683d3)) (q (w 0x53603481e9029a 0x7a613f88ff0825 0x364a1c1c0151145 0xcc411b445180d2) (w 0x1dc22881c909eb 0x1d7a228c069029e 0x1e92283c7a10176 0x239a2a6c7910af6))) (q (q (w 0x159e0bb817102ea 0x16163d3857b0f95 0x16463fa85810f65 0x103c3d080b30e4d) (w 0x34c174459d8922 0x189460a850681a7 0xfe4649840f07f2 0xebc61687e08b4f)) (q (w 0x246c24845ad8a62 0x19c03845e39c12 0x17a60a98a768bcb 0x25422f7c8150d55) (w 0x26f466645f38152 0x2ec30d45f589b2 0x88c5a8461b8622 0xbb43e446218096)))) (q (q (q (w 0x18f637c87c68c63 0x1986188849b1501 0x37e072826d01bd 0x1ebc0788ca90e65) (w 0x8e401140f19946 0x1ce416887bc84db 0x1a3666d87c68ceb 0x136c54746999b1a)) (q (w 0x88429844db831e 0x1ade01b88708d63 0x20b4363c67f1949 0x23e45b9840e8d93) (w 0x93401146d1920e 0x45c03646f1806e 0xeec2df88dd1c96 0xf6c213842080db))) (q (q (w 0x16fe60b87a2822f 0xec40248d7d0bbd 0x545a246f99962 0x1ca603482130e47) (w 0x2c9a395c1bf114d 0x37e418447619bf2 0x30843d3476f96a6 0x27bc13e87758086)) (q (w 0x221c44f861f119e 0x1c743c980af0af2 0x9f464a87748f33 0x2bc44f861f119e) (w 0x1eb602d86fe8eeb 0xe946e2840d0e96 0x1f043ba868b0c26 0x1dd638e87930f32))))) (q (q (q (q (w 0x14ec3a580430f11 0x37145a188870f82 0x1e661d286d70ae2 0x1343d9c33507e5) (w 0x233c09c80d701aa 0xdcc3cc889f0ba2 0x1eec3e18613194a 0x48a3ccc0af0ed6)) (q (w 0x15c44c689c71782 0x21044678dd104f6 0x1a0c44f85d10c3e 0x1dd401c87990d16) (w 0x1c743b587bb015e 0x14d465a41238f26 0x1e660a884330eeb 0x2c0a3f7c00d1185))) (q (q (w 0x1f2c02187c10766 0x15c37f8a150f92 0x31b414a815e8feb 0xa7c3e288d905ba) (w 0xa3c02b87f51692 0x52c46187ef0522 0x214a3f7c0cd04d6 0x31b40e58c7712b6)) (q (w 0x145403747f58f8a 0xa546b8878b02be 0xa44135814b0fea 0x1bfc0318039051e) (w 0x32d446180cd00ae 0x34066826b1186 0x36c511478b9186 0x302c0e88853190e)))) (q (q (q (w 0x1e2c3f787990f82 0x230c135814b0f96 0x30a423d478b819a 0x1bfa3ccc1f51026) (w 0x371422f879900ae 0xd341c5804315ce 0x13ac08e83530f82 0x1940b587508f33)) (q (w 0xf7c2de416b8086 0x35c41d985f48fdf 0x13543fac7c70dfe 0xe4006800f00ae) (w 0x28543df804300c6 0x200425187f49003 0x18c01c8a150086 0x1fd63f787bf00ae))) (q (q (w 0x6041d984d90c15 0x363457a87931ae2 0x345ee87c70086 0x1bfc0318039142a) (w 0x182e00787f500ae 0x1f1c0218d711221 0x18c01c800d17ba 0x182e305800f00ae)) (q (w 0x182c3c989890d31 0x340078bdd0016 0x17f40e2460b8fea 0x75c07b877901f2) (w 0x1fd630389111bbe 0x8e40f4816b17bd 0x3a42218d1b058e 0x1efc57a87930176)))))) (q (q (q (q (q (w 0x7a62d7827c82d7 0x6e40b58901027d 0x182c3a880bb0086 0x2bd43c981810f7e) (w 0x340078bdd0f8e 0x8040f4860482d7 0x1e4c05d816b0302 0x1d440218d8d15ea)) (q (w 0x1f1c3df87c10c16 0x5ae006800f17ba 0x1e4c07c89890f4d 0x1dac3dd87f5027e) (w 0x1e9a0f4c887113e 0x2ec3c98989067e 0x10c01c816b03d2 0x182c3a8800b09d6))) (q (q (w 0x2f743e387bf0f82 0x39b20b5c00d001e 0x1bfc22986f915ea 0x5ac02c80670f7a) (w 0x3c5ee87c70f7e 0x5ae3058751001a 0x1e9c5da85531701 0x1ef452e80e901f2)) (q (w 0x1d4402c80670dfe 0x5ac2de87c10c16 0x3c5ee834483d3 0x2aac20142c7801a) (w 0x712229c0f907a2 0x244c10081ff03ae 0x3dc3bc868b0bfa 0x6041dd84030c26)))) (q (q (q (w 0x114c3d38af50f26 0xe4163805b0dfe 0x5ac2de83c503d2 0x1eec27580430f82) (w 0x182c3a887c70ed6 0x5ae006800f17ba 0x35c434289670c79 0xd9422d845f08f6)) (q (w 0x100a0f4ca31074a 0xe940f4820181d2 0x19c02d8a310072 0x2f7430587510086) (w 0xb1c0b5800d001e 0xb1e1498bd283d3 0x114e28688f30a25 0xc22305c3390f81))) (q (q (w 0x5e237ccb5d187e 0x271466586f1184a 0xce458e87c88feb 0x184c3e080e90cfe) (w 0x1f140548e650dde 0x200e2bb88709003 0x56401d8c6d0585 0x117c68e818d0f4e)) (q (w 0x5c07480f91a36 0x19e400d844d088e 0xf3c24986010e3a 0x1f241b287c100e6) (w 0x20041a687c51006 0xe841d2805b0f96 0x180200dc05b0746 0x111e3e080731c2a))))) (q (q (q (q (w 0x20063e5805b0e96 0x14740718b77058d 0x1dbc4e8850d07fa 0x1c7422387c50612) (w 0x20041d283991682 0x129c3e587bf106e 0xc74004801300b6 0x2a02004c30b0652)) (q (w 0x126c163c59910fe 0x1f1c00487c9006e 0x1efc00d830b0652 0x29cc55740098f96) (w 0x21c43e483a5037e 0xe43d385851b0e 0x6e3e5814d020e 0x6c3e08d1d0909))) (q (q (w 0xc2c19487c7094e 0xe663df80e90f96 0x6c1fec07310e1 0x5c0cc87c7094e) (w 0xe641d083a500ea 0x32454e83e316f2 0x2602d80090ea2 0x6e3a883e30e69)) (q (w 0x20cc3d3857f10e1 0x274203ac3a50716 0x2de4086836507ba 0x20cc3e280c907c6) (w 0xc4c3e043998716 0x1f1439a81090672 0x1902189c7a700b6 0x11bc44644479b1a)))) (q (q (q (w 0xc4c22383dd08df 0x1f24309867f0732 0xe941df884f00ea 0x1d61c588330f8a) (w 0x25bc4198b6f0d31 0x2402d80750716 0xe407482da8627 0x12941b58999145e)) (q (w 0xc0c18987c9023a 0x25bc1c588330f4e 0x541488239155e 0x2403a83a10026) (w 0xe2400d430380b6 0x180401c86790912 0x1f2408e89990f82 0xc0c184836106be))) (q (q (w 0xc7400a80130522 0x1d455783a1069a 0xe2c00488330f4e 0x422004c05b0f8a) (w 0xbfc19c83dd08de 0x1d607c844c8037 0x18f2181ca95190d 0x125c01c43139ae2)) (q (w 0x3a451082da86bf 0x20a43a880c916f2 0x1f240df859911de 0x2cca1c4c11d0f4e) (w 0x6fc1c4817b1ae2 0x4743e487a70dfe 0x29f43a8438986be 0x16521ccc0e901f2))))))))) (q (q (q (q (q (q (q (q (w 0x11341e787cb0696 0x111c339833a888f 0x24bc086811f0242 0x13ac37f80c9153a) (w 0x64c62b8509069a 0xd943e083991b1a 0xa4c691411f8f4e 0x8e4061803f050e)) (q (w 0x16d452082b70e3a 0x221c0dc87c5113e 0xe6408f8751007f 0x1e9c1b287c11b1a) (w 0x64c62b80670422 0xfc3d3411f8712 0x64c62b80670422 0x3242288a12807f))) (q (q (w 0xade03381930422 0xe2415b803f0ea1 0xe64305403f823e 0x13d208fc7c501d2) (w 0xfc6c689af0026 0x315c10881c9023e 0xe243d380670326 0x136441086ae807f)) (q (w 0x128c31e89af0f8e 0x47e24c858503d2 0x14cc26b8b9b0c79 0x35c408f86410d5e) (w 0x361c1b28aaf074a 0xeec189411f8072 0xca45ee41c98dfe 0x18f20e4c1c90332)))) (q (q (q (w 0x2abc1d183a50652 0x1f2c1e7844d069a 0x180435786790392 0xe646c68d710c82) (w 0x72601c87a70f82 0x2c00681e915c5 0xe2401f811f0392 0x20a44d68c2c807f)) (q (w 0x1abc01c86ff1ae2 0x129c320859911de 0x47e1c588330f8e 0x8e40e4ce230a95) (w 0x47c30b82910932 0x2854005800d0ea2 0xfc41987cb079e 0x38ac299411f8716))) (q (q (w 0x135c1d28d71056f 0x18f2189cb9b12de 0x190435786ff0776 0x20cc0398d710713) (w 0x1cc08f83130716 0xfc1c580391066 0x47e3e087bf0012 0x144c0dc8d7103f9)) (q (w 0x135c4604313894e 0x259c47783131736 0x1d44023813b0bbe 0x5041d280e9020e) (w 0x47c1b28833155e 0x1bfc1c588a50072 0x47e3df8009007e 0x3a40838e210ea1))))) (q (q (q (q (w 0x2c7436343138dfe 0x152c1e2845908be 0x178418986e10472 0xdc42f86bd0c02) (w 0x12a45cb87c70936 0xfc01c88330f96 0x1f241c587bf0012 0x34747074313823e)) (q (w 0x29f407481010733 0x1f040238751088f 0xe2c41987cb0f7e 0x1f2c22387c0808f) (w 0x4fa223c38b1066 0x347c0008091016e 0x96c02384470ea2 0x27943e083cf0a8e))) (q (q (w 0x2e5c3e3849b0626 0x217c2f086790d7a 0x1f2c25480370c02 0x9d41c580391066) (w 0xa7c37f876b0f76 0x1f243df8009007e 0x22642094047823e 0xd5c3378001011a)) (q (w 0x1f1c3748601069a 0x9d43e584a9172e 0xa7c3df876b0f76 0x96c2e487c10f92) (w 0x6e4033838b1066 0x2792000c19318ae 0x290c2548b971c46 0x1f1a000c5c90002)))) (q (q (q (w 0x1f2c2548b9712be 0x1f2c1e780010f92 0x1efc3e085c91486 0x1c741498d9e8003) (w 0xafc0098a41050e 0x17840a083a301d2 0x1f1c3748601069a 0x1f2c2548037172e)) (q (w 0x40a688330ea2 0x19c0c98c570372 0xfc08f87c9008e 0xe2c3e287bf0012) (w 0x2610a8aa28003 0x229401b80670422 0xfe0c9838b1066 0x4023c0371545))) (q (q (w 0xe4110838b1066 0x29f2048c001007e 0x2dc0bf411f820e 0x244c44f8e730272) (w 0x1ae402682d305aa 0x205429881470dda 0x1c0438286f30e1a 0xa2428a80390e12)) (q (w 0x143428981b9057e 0xa1e0748039094e 0x2e6c5248303135d 0xd9455781990652) (w 0x2abc1d282868513 0xa1e1b28141020a 0x10c181c0710785 0xa1c37a821f08a6)))))) (q (q (q (q (q (w 0xe9414484a714d2 0xe40488365155e 0xe2c4198001007e 0x2a24289403f823e) (w 0x50425380150026 0x20cc1b28289135e 0x1482048c05b0716 0x2441c58833006e)) (q (w 0x7b60ad81ec850f 0x1040f38c571179 0x47c551821500fe 0x2c84000828700b6) (w 0x24401b88870c72 0x1ba08fc38b1066 0x47c19188391762 0xe2c4198b210122))) (q (q (w 0xfe01f8287152e 0xb140f9812b06a1 0x13a401382ff0c56 0x142c14881b318da) (w 0x2bb4557800b190e 0x2e6c25a819912de 0xe2c4198b970952 0x6cc643837880df)) (q (w 0x66452488890786 0x1ba048cb9b0652 0x8cc0488aaf0a0a 0x20cc5cb84a9114a) (w 0x139a037c03f0716 0x1392048c06f0366 0x321c59483a10686 0x31b2048c06f0122)))) (q (q (q (w 0x2acc5fd83c30602 0xe2c419806f094e 0xfc1bc836b0742 0x1be6438b290746) (w 0x5c40c6856918f9 0x244119806f02da 0xfc1bc836b114a 0x1be6438b290746)) (q (w 0x367c5a282491585 0x2460338193114a 0x8da08fcd711545 0x24410881c702e2) (w 0x246033819318ae 0x1bc048811f0071 0xe2c41980730002 0x27c039406f807e))) (q (q (w 0xa440d98c6c8123 0x204fc4b5051e 0x290c01f8073148a 0x4ae10a82ec807f) (w 0x79e0ba83050081 0x2ea20f9c00b1329 0x1bfa143c7c503d2 0x1fbc5d44313881a)) (q (w 0x5c40ba8d2686af 0xf0e55d85d886d7 0x93c08e844789ae 0x472228c0370046) (w 0xdc011824f1776 0xe42288b9b1aa6 0x11be4ef803888a3 0x8c127849708a1))))) (q (q (q (q (w 0xa1c0004451806e 0x2d4c1ab842a890b 0x10ae2fb803886af 0x259c2998e29042a) (w 0x2872244c6130d0a 0x10b41fb84e5819e 0x2e6c15a43f7909a 0x1224216c4d709b2)) (q (w 0x30c242835709cf 0xe94228834107ee 0xd0627380008187 0xe40e788f70d61) (w 0xe8c55889d0839f 0x259c0e780670bca 0x184c33f8685120e 0xd041b281690002))) (q (q (w 0x11441d280c31a16 0xd5e4558594839f 0x24641df88150249 0x14742fb835708be) (w 0xd940e78a5f03e2 0x41d284510682 0x2a1a061c0c31a16 0x122408484d915ee)) (q (w 0x11441b285850282 0x422092c073003a 0x2ea446283d300ca 0x7409280cf064e) (w 0x11441d280c300e6 0x10b42448d8c8187 0x49622880c316de 0xe436b8c371589)))) (q (q (q (w 0xe8400a83c30ae6 0x4941dd8d7b00b6 0x30c5b7842d1b1a 0x129c3b040c388a2) (w 0x29e441983e70512 0xfc68580cf143a 0x30e228838b0186 0x4960398a750b21)) (q (w 0x12cc25c8dab06ca 0xfe2061c4510186 0x32408441cf920e 0xa261d0873883e3) (w 0xebc6b685c10e71 0x5ec0894341874a 0xf0e0b78a1a86af 0xf9e18580430db5))) (q (q (w 0x1bca1fbc0110c05 0x84c691822f15ba 0x10b60c987410422 0x11463798d6d1399) (w 0x136458c842d00b2 0x2762216cce70e86 0x1643a186f31ada 0x382439c44858c2e)) (q (w 0x7ec2c0873d135e 0x1a0c47587f50e66 0x44c0bd8015121a 0x13642288acd042a) (w 0x10b424287310e82 0x7560cb81d4885b 0x10b6242842d0e86 0x23220eac61703a9))))))) (q (q (q (q (q (q (w 0x6645744485885a 0x13340d98c588913 0xa0458b829689cf 0x155a14bc4e70322) (w 0x38c053895904e6 0x135c39d89970e26 0x2a6c26582ff165a 0x5ec00380150d6a)) (q (w 0x122414b87310e82 0x29e242874307ee 0x1d0c05384470999 0x29e2168039090a) (w 0x9ce1d283af0511 0x13a2053c0a70e69 0x1ce20dac349036a 0x2374704845100b6))) (q (q (w 0x1cd426c85730daa 0x135c02b84508513 0x1cec36f84d30e5a 0x16f4398800d001e) (w 0x7ec11c8553049e 0xa243a184a30046 0xa5e0218735014e 0xa5c32083410929)) (q (w 0xa5c1448742852f 0x9cc08985328513 0x2a04261830b02f6 0x1b34369882b12ce) (w 0x29c24c84d90ae6 0x9e2139c2890e6a 0x1cc414bc2ed06ae 0x8e412786390c3e)))) (q (q (q (w 0x184c01181fb0d16 0xd041448735148a 0x1d0a053c0a70946 0x542053c0a704e6) (w 0x32403181931812 0x87e10f8aa284e7 0x184c65283330259 0x210446e898d0ae6)) (q (w 0xbb42bc86330c6e 0x1cdc39f82211806 0x1cd4096c0a70e8e 0x31442d986128513) (w 0xd0602e80690de6 0x1ccc0838c1d02a1 0x1d1c03980370af6 0x1cd41a08a45014e))) (q (q (w 0x2912144c2890e5e 0x1d1c39983418af6 0x1d2c39c4349814e 0x23743098e09074a) (w 0x1cc01b8e4d0c6e 0x1cd40538349148a 0xd5c096872e86af 0x234c22d43578e6a)) (q (w 0x2c9446e858f1c12 0x4ec72680e90c6e 0x1cc01b85790aee 0x1cbc1a48a451c7a) (w 0x1cd40538747025a 0xd5c02182890e5a 0x9445c88d94814f 0xcc41318d22825b))))) (q (q (q (q (w 0xa2610180d90522 0xd2602182071981 0xf5a1abc78d08f5 0x1ca216cbc10cc6) (w 0x2c7a223c03713ee 0x221a228c0af14fe 0x1a9c18b4485806e 0x1f9218bc599097a)) (q (w 0x184c70483a516de 0x18dc01b848991ba 0x1f2c3c785d91806 0x14260578c42899b) (w 0x1cc3e58c030f1d 0xeac32344cd899a 0xe9c618887108c2 0x11321d3c60111ba))) (q (q (w 0x19e407a8a61011e 0x372c1c945478c02 0x117422c834d08be 0x19fc713845688bb) (w 0x4ec70d882d069a 0x34fa22bc45d01d2 0x13ac40287d708ce 0x15a60398433006e)) (q (w 0xcea2d9c01d1299 0x16f601b85b58c82 0x1f2a2e0c22b1545 0x2c943dc45e5948a) (w 0x15cc27085a48bef 0x18cc16982d51082 0x20e472685830e8e 0x1f2c2d9829f039a)))) (q (q (q (w 0x1ddc2f280730866 0x138627584cd100a 0x228a2c1c2eb0f95 0x1fea301c0110016) (w 0x201c07480f30672 0x1a409d876281e7 0x4e2305c4cd0086 0x39da315c60b1cf2)) (q (w 0xe941d787e50c16 0x11d43a386c911c2 0x1cc3e5829f08be 0x198e0308e768c17) (w 0x744a68deb05d5 0x1f94339c29f0f96 0x198e14f84cd0cc6 0xf141ec80d30fe1))) (q (q (w 0x1f94427888d09c2 0x1cc30586630ce6 0x1f2c40388050fae 0x138446840d384ae) (w 0x11c3e580d30cc7 0x1f2c10a8237134a 0x8b42de8710808f 0x85433140d3899a)) (q (w 0x17aa339c0d30f96 0x13a440b83490616 0x15ac24a82ff1266 0xd942ca87e518f2) (w 0xd3433980730c16 0x34c5fe8511094e 0x78c0f5822d03de 0x854266804702e6)))))) (q (q (q (q (q (w 0x16542ae8a50808f 0x7437682e50a2a 0x1f2c0b6816f09c2 0x8bc38882150776) (w 0x854305829f099a 0x1f2c10a8663008e 0x11c11787110b7a 0xa9c2fb4047899a)) (q (w 0xb2c07484cd006e 0x3fe01480fe81a7 0x1334116822f1349 0xb96131891682db) (w 0x18da1a4c0c304a5 0x1cc2d982e90912 0x31943e585e5006e 0x122626685e5006e))) (q (q (w 0x138624482d902d9 0x5be0f5816f046d 0x1454499830f1259 0x1f2c02186ed092a) (w 0x13340b789a506b6 0xb2c10a85e5006e 0x12241d784e103d6 0x306c72884a682df)) (q (w 0x1cc0b787e506ca 0x13342f28037039a 0x1f94721849482df 0x2cf4388806f0776) (w 0x2c94074848902da 0x7340b78b490ec6 0x179403984cd006e 0xc341b7856880df)))) (q (q (q (w 0x1f946ae83930c32 0x2ee462b80430e22 0x196c13f817b1146 0x19f42ee85df0b5e) (w 0x1bc12487a50176 0x8e4074829f0816 0x7345a487630582 0x5bc59281050e8e)) (q (w 0x179403984cd006e 0x1d8c0748a5c80df 0x5bc59281cd1692 0x179403984cd006e) (w 0x2ee40bd89b6861b 0xdc26687110f96 0xc9c352430f842a 0xc3c3d244e186ca))) (q (q (w 0xc34388816d0492 0x1bc3f884e10fca 0x7340b782c10472 0x17940398037099a) (w 0x8542c1406f8912 0x34c662816d8912 0x11a069c3af0bca 0x1794069816d054a)) (q (w 0x37ac03787b90912 0x20b4317858281a7 0xa9428984a70c56 0x85407780470372) (w 0x743a387b90912 0x1cc01b836500de 0x34c3f280c30f4a 0x5462b416d8bca))))) (q (q (q (q (w 0x279c07980470372 0xd940b6876300d2 0x743a380d30fca 0x1cc244806f0f72) (w 0x11e26685e5006e 0x19fc208860f0c25 0x1be2ee882d0cd6 0x34e0d781a509a5)) (q (w 0x2542079c1eb192d 0x5b653086e30542 0x82c64680f30581 0x135c4de40f3832a) (w 0x3c1d984d30726 0x297c116834d0dfe 0x10c3e281ab18da 0x1ef410582151146))) (q (q (w 0x321c0e6819518ae 0x245a0b7c1951146 0x5be0e6816f1582 0x16140d2c4d710f5) (w 0x245c0098bdd09a6 0x134a124c16f032a 0x2b8c00981a5834a 0x5be0b78585032a)) (q (w 0x1df2150ce5513b9 0x7bc498416f82de 0x308c0d78d2317a6 0x1f145f084a30496) (w 0x1df40b78249032a 0x6544e48c5882df 0x9263be816f0952 0x31b404f896b1705)))) (q (q (q (w 0x6543e28249038e 0x1df40b784a911ae 0x9242738c8c8493 0x1df40ca816f0952) (w 0x5bc2548e668493 0x1df2124c77d0492 0x316c208430d80ce 0x165422f8686861f)) (q (w 0x314c2ed854f03ca 0x308c57a8917023a 0x6543e2820b1706 0x796124816f0efa) (w 0x1bfc26b8e2b0b2d 0x252418582a08913 0x7ac459811d0912 0x85410281ab046e))) (q (q (w 0x1ef43be824902de 0x74a0f5c6ff061a 0x82c0f2817315ea 0x654124816f03d6) (w 0xc343de83b30efa 0x4745f641d38dfe 0x74c51f8a8f0152 0xc343de80630ea2)) (q (w 0x9240b7877d032a 0x16d437f41d38dfe 0x8dc0d58a8f023a 0x252c0f1824902de) (w 0x1df40ca81d30422 0x79602487bc83a7 0x262406487510002 0x9240b780431332)))))))) (q (q (q (q (q (w 0x1df40ca81d30dfe 0x1d4419281e483d7 0xcc40d780cd1292 0x7960ca80430422) (w 0x2f4c150c24b1819 0x8440f181eb03ca 0x1bfc0e980431296 0x74e124877d032a)) (q (w 0x8bc5e982a10491 0x78e0e9877d045a 0x180443d866f061d 0x8c05481e30f7e) (w 0x8bc5e9824b122e 0x9240b7877d045a 0x1df40e9837703a6 0x74e1a682a882df))) (q (q (w 0x21fc62785271665 0x2f7402341e38b32 0x1184231892083cb 0x9265e4804683d7) (w 0xa8637d80490f2d 0xaa62068ab51949 0x1c82186c55b008d 0xd3412a430f933e)) (q (w 0x188212ac50d0a1e 0x261c28144898766 0xdf430044cd86a6 0x1d441f48e6a86fb) (w 0x13a40d980e687d3 0x1441be40e7836a 0xdf649880468367 0x11a1efc3df008d)))) (q (q (q (w 0x934023424b8496 0x155e2ab8046849b 0x11a2aac555008d 0x128c02345598ab2) (w 0x12a629a84a88947 0x11a2a7c54f008d 0x14d412945538aa6 0x156e2b2804684a7)) (q (w 0x11a1a5c34b008d 0xf7402343db87b6 0xf9629a83e487bb 0x11a2a8c551008d) (w 0x14d44f0424f849e 0x129e29a84a68acb 0x2c122b4c989008d 0x2c44023456b8a6a))) (q (q (w 0x161642880468b07 0x11a2cbc86d008d 0x203c02345b39616 0x16f629a86668b6b) (w 0x11a2edca57008d 0x1dec02345e593d6 0x9a613480468bd7 0x11a2fbc53515c5)) (q (w 0x14d45fb4217842e 0x183e56380468c17 0x11a30ccb31008d 0x2d34023462198de) (w 0x198e53a80468c57 0x11a333c8b3008d 0x28440234673951e 0x1a9665e80468d33))))) (q (q (q (q (w 0x11a35aca05008d 0x147c02346bd9172 0xcf619e80468a3f 0x11a363cab9008d) (w 0x2e1c02346c98f06 0x1b7e6ab80468da7 0x11a328c651008d 0x14d461d46e1991e)) (q (w 0xa3629a828c8ddb 0x2702379c5351175 0xbdc02347058a6a 0x1c46448804685ef) (w 0x11a389cae1008d 0x14d4344472197b6 0x189e31380468d13 0x1a5a396c90d008d))) (q (q (w 0x14d41a846978a6a 0x1cbe29a888a86a3 0x11a241c5350905 0x14d45b4473b97c2) (w 0x1d0641980468e7f 0x11a372c5350dc9 0x9ac02340c7818e 0x1ab629a86ac84d7)) (q (w 0x1ca3a3c5351739 0x14d401b40738a6a 0x5960b28046806f 0x11a3b0caf5008d) (w 0x2bc402347639246 0x50629a81408eef 0x153226dc4db008d 0x14d435b454d8a6a)))) (q (q (w 0x7629a801c8d6f 0x11a2b3c5350acd 0x32ec0234187830e 0x1be637c80468ef7) (w 0x11a0f4c1e9008d 0x14d4579416b82d6 0x1e3651580468f07 0x11a08bc117008d)) (w 0x14d42234287850e 0x88f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,117661637206080),(4,11879268417),(12,12215115830),(13,4929207434422672393067064959680654),(14,102265118482547),(16,128654806835287),(17,15704932475),(19,124807254859944),(26,986399379404021782),(27,15704481907),(28,1425454),(29,8117346603139205382289),(31,117661637238967),(35,1982578),(42,193138595101796551330933891082),(54,15827522603969639751694),(55,1292646902038978582),(56,1058466322848489614),(57,14630740083),(58,104576584812092059776671775),(60,8523422707028097401039),(62,1053962170042114076),(63,62870636585529175610343564),(66,128655343706179),(72,128657491681403),(74,8744783628215493673102),(77,96217939001497),(79,8597025012095827361942),(81,7018179236681074962464446951866442),(82,120410080534685),(83,1277980),(86,8043618171432042995739),(92,127008023134231),(96,8043600154838469697559),(97,13893034107),(99,810745801005662322),(105,127006882013353),(108,101167352111263),(110,56220917365828906513711120),(111,7969808679346279465096),(112,564567458592767445992035500180),(115,8597155625830064529556),(120,8043618172539943247899),(121,69823841746828046554751146),(127,282277532887434866873424109583),(136,15503843503),(137,91268995096625),(138,1540294300586926102),(139,968391028141899890),(142,128655343706176),(143,79173025013807),(145,8670789453346272444447),(146,9003042556544374202491),(148,113262180573242),(149,21476286529),(150,66497783087353573571510412),(151,56630687948838),(152,129205167022126),(153,1040455770481967273),(156,157232243359766),(157,157232243359758),(158,157232243326990),(159,1288046537603203086),(160,986405979695562867),(161,1053962170176331806),(162,932341891298746414),(163,6899883960038326525966),(164,96218407903247),(166,986402129592967232),(178,1040451924875460722),(180,1753174),(181,1058465768796995648),(182,4501298320400193937430),(183,127005874454574),(191,2089335797133173826439968242941962),(193,127008761372831),(194,355820107844542486),(195,8670811988390866919538),(207,435608955238972840955574856885673581002762),(208,70730241067218278168879132),(209,355820107844632607),(210,127006881923194),(212,127008761372879),(217,549482588402868250),(218,1908873),(221,264949393987766175309473579026),(222,128108541436054),(224,15680281961188467425322),(225,10994520702001000833034),(226,10994736881380184383498),(228,549502383035138098),(231,227054990278726),(233,7505387883296789250697935456788507),(234,15503999151),(238,8043708259925788049435),(240,15503999159),(241,302092130224818857520973299750),(242,1058472919313989746),(243,15369207949),(244,129202213765184),(245,14315123812294747291714),(246,515044717389392312852649459848),(248,837770146475106455),(249,13960339607),(253,1053944577856069660),(256,85217520115726),(260,106397795105121392669614094),(262,8782565635006702199873616325369885),(263,99740291233319035324686346),(267,8412701698093558743154),(269,1058459725644292241),(271,67074571755537),(275,175926222856209),(281,11879694480),(282,1058472916629209118),(285,128657491943547),(287,8634112174265387573287),(290,5821316506247402456388216608251918),(291,11289920815357093109778),(292,1017933926738837618),(293,100617462112370),(294,102816485367922),(295,102816619585650),(297,100067639189619),(298,584378731272890501937238499342),(300,129204428857517),(302,8117553796211801309340),(304,34458075505104986078126102),(306,102816485294234),(308,8338914727845095194738),(309,842273745968218226),(310,15704481843),(312,194068164763665),(313,102816619552927),(320,12416606375),(321,460550872403920403629236019225),(322,3210026233041166655513),(323,8670938102372894654528),(324,68915524023598193443070102),(326,70428452365695938834120819),(331,11807312401128285986866),(332,12416630936),(333,175926222905361),(334,1053944577050763280),(336,7600878292668978028559),(340,193528677499024),(344,62266542610596733110403098),(345,517946946456313882),(346,1035947773545898086),(347,67077189271600),(355,67077122310214),(363,8523332624587973640208),(365,4501487471584208085018),(368,2398324453952106733582),(369,35736208490518),(370,8523229028602338467990),(379,995415378846400626),(381,14794739153262386675778),(385,71032472517629884062892174),(390,124258908258418),(391,569508639837213501854170169391),(393,23623499840),(394,1468229558850879559),(395,515045622755375252989404241942),(397,1026938926769234065),(401,120409074057373),(408,100617193595030),(412,8670996655768945770638),(413,3375121),(414,1049459124130619506),(415,50031738740750),(416,7718051899),(418,15436726336),(420,1089984921358196859),(421,134704066871402),(423,118211593429015),(424,8707854111269780349043),(426,950364),(427,57180779315248),(428,12175256455500821782538),(429,1058448728514699406),(430,12175328519691929477130),(431,1053956124741918766),(436,126454441574430),(437,1053968219369799803),(438,788217906391629969),(442,32947139713123221101887532),(443,127005405601937),(444,113813212414094),(445,121510666289355),(446,1062978720179241074),(447,111611974221965),(449,1058455326389821582),(450,53199082463666751791022216),(451,1058467422225785007),(452,1035907087320219696),(456,3210102807980673679430),(457,1504246261309063182),(458,1504246261309030414),(459,1504245711217672206),(460,65892213071112278167257114),(462,13355924648408021327914),(467,15053092658283222261826),(468,14430052505),(470,15052993570294656000066),(476,1035914780076269598),(478,927828394320977935),(481,12148154512),(483,62265509529824882399109146),(484,284756435391235138336973930506),(485,282281462007015579609039593506),(488,3357676757270472679438),(489,71032804604059206840533146),(491,12470512453668838203410),(493,118211795902578),(494,120410819158130),(495,120410953375858),(496,120410080764061),(497,100615985537169),(498,117661972979827),(499,7342448203917374709791),(500,86871083270174),(505,2028471240184721324206693776793610),(507,15503999127),(508,188022327492678),(509,797172870253068302),(510,16242131024),(513,43982545698830),(514,589439014795758352676418570216782002667548),(515,806180071118602278),(518,2883601),(519,188022327492630),(520,188022327394326),(521,1540278906820018198),(527,120410953392282),(533,113811735838766),(534,304568614950690294485844647954),(535,819754099772031030),(538,65289668897444495090720913),(547,945869731537051763),(548,118761685909711),(549,12765696388745191309338),(550,12765696388194831515674),(552,247725469376659481),(553,71032730740451889146880014),(555,8080619704192298377230),(558,8080619744874296107022),(565,247616118703174372530829410332),(567,93469830922286),(569,2914833287466688176153),(572,1053962169773678616),(573,23623073872),(574,7718264861),(575,1540278906819895321),(576,23622967369),(577,7018293144695921571928420030791706),(578,28993011946),(579,12765628834750780792858),(580,3800421135786149535761),(581,68623707732133950362928850439198228514),(582,391851654179446810),(583,549482588402868246),(584,1540287703248683087),(585,50033617788953),(586,3375184),(587,1053956124741918895),(590,194620672491619),(591,6979977264),(592,194621209395299),(593,129208120270962),(594,15705358563),(595,15436898419),(596,15705333875),(606,67072289849358),(608,117269494144196338226946082),(610,128658230165627),(612,103371201177208933120139334),(614,166075575469763063543660706443722372562954),(615,3800389610589764501518),(621,8523287577596651708530),(624,1058466323385409711),(625,1053962171786944566),(626,118211594543287),(627,127008761127078),(628,15638003880),(630,27649384495),(631,8966135553199758074039),(634,824256050131812496),(635,8080619748727553458320),(636,8670956117324985655441),(637,5302173710),(641,549497984988561450),(643,8486322015906839584791),(644,10551893424772149927961),(652,123616354638624696635285538),(655,124257364779122),(656,1712250),(657,113811266068649),(667,15938540885668117930022),(670,206723622551606),(674,856691383666178439769074589722),(675,549489187284574227),(678,837769594504372278),(679,134705409581170),(680,134704335839346),(681,124808731189362),(682,134155586912370),(683,134155586650226),(684,134154512908402),(685,16443416690),(689,113810661818490),(690,134704537428083),(691,125906564636787),(692,842273746773524594),(693,8043753311868605218931),(694,3080293),(698,25233883239),(705,124259244089458),(706,1058473471284658290),(712,125908712636539),(713,1103512213384478890),(715,968391028410359922),(716,3473530),(717,1751936541212688394),(718,103371643899063401735405647),(719,1769950939722170378),(720,23624032287),(721,1787965338231652362),(722,14315123789751604543522),(723,103371644007166290231484498),(724,1823994135250616330),(725,1842008533760098314),(726,1657451120534847536),(727,3449143),(728,57179973886000),(729,1062978720179503218),(730,986407080079966322),(731,129206173147179),(732,8670992143371077992590),(734,981902930294153331),(735,8634112154473641828406),(736,8187813905),(739,3318037),(740,128657491189824),(742,3449113),(743,3514649),(744,3547417),(745,12654979892754921218073),(746,188030850195478),(747,6174547985),(748,21475369007),(749,8671010171515160805490),(752,3514655),(753,56630687973455),(754,124259378307186),(755,14647165183078376472610),(756,986375740105891982),(757,8080646800015688802418),(758,14610375311811408511034),(759,783705508187480124),(760,10884029392041627942946),(761,83021315629106),(762,3800421136337515970574),(763,837770147146154099),(764,11031603344631304355874),(767,3350827),(768,3506298),(769,129205167054999),(771,4501469454986473979918),(772,202324166148144),(773,6936818046562150334579),(774,3186995),(775,129208187412594),(776,34456821090472030252523530),(777,2883664),(778,2892087),(779,15503999119),(780,120411020517490),(781,31435871731116144691896351),(783,3547447),(784,1099002568590942322),(785,5302206478),(786,1540278906819895327),(787,571997215002210520882378014834),(788,13208332681418425950255),(789,102816686727282),(790,16443400371),(792,175937564786736),(796,3547457),(797,129206509478058),(798,1657451112078770224),(799,15053097169580437749818),(800,3383418),(801,7600770169993634693134),(802,7785480272),(803,15052993570294320398402),(804,3187015),(805,114363102445735),(808,1099007517198532722),(810,3252579),(811,1288072926217846801),(813,3481935),(814,3514703),(816,13208386729563971575887),(817,1099002566443196530),(819,846779546565165170),(820,8634058125027579388063),(821,3449175),(823,3514711),(825,842274297670320242),(826,927827290380279867),(828,3514715),(829,15369732284),(830,1288077325875011610),(832,127008761258150),(835,8188035152),(836,103916064104563),(838,15436038208),(839,1040455772629704902),(840,549486987993079839),(842,1062978719374221482),(843,8634062632476034154611),(844,1017928976990388338),(845,3800470670434248310822),(848,7600896314770914394139),(849,3416427),(850,8670956121171934175346),(851,3481963),(852,1098999260659589167),(853,67074571862064),(854,842273197286178931),(856,1657384041869484079),(857,6174761019),(858,1049459124130234482),(859,15704416336),(861,3383667),(862,8412701704137785655410),(863,3449203),(866,1801504180029521972),(867,1058472918307479666),(868,1017933376915914866),(869,963872583026606138),(871,118208238706833),(872,15237537589268249501718),(873,1058472919582457970),(876,1540294300586926150),(877,3210102802481504575502),(878,175926223003677),(879,8523364149785164693618),(880,118211795632242),(881,8187813948),(882,8634112118189757825074),(883,183623744045070),(884,517972787932512298),(885,6979854396),(886,981902930159517811),(887,43982545698838),(888,128655411290235),(889,837756400364838942),(892,8671010171516301705330),(898,71032472508611137922777203),(901,810742502202146832),(904,990912328974811250),(905,68915708536074926610923634),(906,963870386419859479),(907,170436315242518),(912,1058448729051603058),(913,1053962173465026702),(916,8634058125026035843231),(917,91277847448039477437923375),(918,15532671977602480005158),(919,134702389682291),(925,1058473471284396146),(927,8744810645413869043827),(928,102816619053134),(931,119861331779699),(933,1058466322915647630),(944,102816619290738),(945,15369388146),(946,1026941125658214554),(951,8670996655769617293516),(954,119861197004915),(955,109413957820530),(956,14942272563556993196059),(957,1058472920455127154),(960,1058470171944542378),(961,837770147750133875),(962,1771099121151404851214),(963,114901045690390),(964,247725469376651278),(965,7932942225441410990144),(966,986407080079573106),(972,393708156129183121139338575919),(982,113809050566672),(985,16617236411973846406574652797659201545),(987,128655343706227),(1011,986372988977471510),(1012,19260997711),(1013,2028448958775171461897076169121826),(1014,69521130654046725679235086),(1015,133605361377423),(1020,12618554848791562289174),(1023,1035926881885814886),(1029,292764215704674342),(1034,11678122033),(1036,183623744045126),(1037,125359158403281),(1038,128657491705979),(1041,1026938926232289433),(1042,2892063),(1043,1040450275608510671),(1044,1360112928807968785),(1045,3383655),(1046,3383583),(1047,2629919),(1048,2398346975798534291481),(1050,67074571862063),(1051,1058459725644046478),(1052,120409073991837),(1053,29058670640),(1054,292760366138736654),(1056,3449209),(1057,1860019085119840278),(1059,1396163716932059167),(1060,86864707313694),(1062,119311240405144),(1063,1026937277300465809),(1065,14497276047),(1066,35737282363430),(1067,113254932553775),(1068,843855),(1069,1026940026482163865),(1070,3383599),(1071,3407994),(1073,292760366138703886),(1074,3088464),(1075,950352),(1080,999504),(1081,1040428282691272873),(1082,12322780866295170981919),(1083,126453501706321),(1086,999540),(1087,3481959),(1088,1288079525166702606),(1089,481918149437308975),(1090,1771099121151404851217),(1091,3539066),(1094,1058466873409683663),(1097,5302132783),(1098,8412692695292820635790),(1099,1734183115005848895502),(1101,3984857051327128535054),(1102,202317388120143),(1103,3547423),(1105,1058448728514674830),(1107,11142297321521979711530),(1108,101167352111254),(1111,3023151),(1114,108205613165563492789141574),(1115,247725469376626702),(1118,21476261953),(1119,127558852591791),(1121,968374535870169230),(1122,118211527385238),(1123,486445391182159942),(1124,11677786177),(1125,1771099123350428139534),(1126,102816283074587),(1130,8523422700980246069390),(1133,932341340871843994),(1134,3514721),(1135,2914918868504595914774),(1137,24181431311148993462222862),(1138,549489738181656602),(1140,1040449725382910154),(1141,3440762),(1142,120410416455834),(1143,3481903),(1144,35737282330638),(1146,680079281552244784),(1148,3383607),(1149,2629748),(1150,2629943),(1153,1292580927314640918),(1154,8486213898727913283599),(1155,3383639),(1156,238047958810646),(1157,2547999),(1159,1292563332980850710),(1160,4501469454986541129742),(1161,3547439),(1162,102815746203675),(1163,1040432131183337622),(1164,125359158419656),(1167,963869287847886934),(1168,14315123807345938333762),(1171,986391133402873998),(1172,927828388952268815),(1174,1062978718233223343),(1175,932341340804694166),(1177,3383631),(1180,3416411),(1181,968388282987126926),(1182,1062978719843836079),(1184,2941271),(1185,3800421135785612533785),(1186,197367639392326),(1187,995409330659524750),(1191,196819494158374),(1192,67073900691478),(1193,1026938926433427615),(1195,8633787858466026315806),(1196,116560246309013),(1198,1589895470011703334),(1200,8486340030308973068315),(1202,1012735900393213761054998544402),(1203,3481969),(1204,14295900304),(1205,1040455771018895529),(1206,7248609359),(1207,127007553347726),(1208,118211460325521),(1210,1053962723422486682),(1211,8412710711890890293448),(1212,8486484158686758821927),(1213,11437828105237896192038),(1214,118211393175694),(1215,3375208),(1216,113812742193233),(1217,102816753819802),(1219,19949416053143706691321866),(1222,25233875029),(1225,2398346971951317467150),(1227,468422193693638681),(1228,1053944579131490446),(1229,824246703410585742),(1230,13651540941144370987058),(1232,117570471175457090184601610),(1233,990912328639144095),(1236,1040455773166624918),(1239,1058466322848465038),(1240,1035930177131929702),(1241,96218006151321),(1243,292764215704682534),(1244,202317052108817),(1245,3080295),(1249,549957784213780339210772401837230210220066),(1250,1058448728581857422),(1251,122406174417886809864421391),(1254,57179973885969),(1255,111830139837875022511693879),(1256,1026941125658230984),(1257,120409073909919),(1258,292764215704674326),(1259,292766964819312662),(1261,11812593834),(1262,1504245710948802574),(1267,932356186829086879),(1268,1771099123350428106766),(1270,986391134678106271),(1272,1040450275608436886),(1273,1053968764360220736),(1274,3080437),(1275,1058466323049865370),(1276,3080425),(1280,972895730905194646),(1283,3449191),(1284,1040449725315760270),(1285,486447589735653418),(1286,14430126247),(1287,1540278906014588953),(1289,936862535503962271),(1290,87420771614784),(1294,118211594543254),(1299,810742502202261534),(1300,111611974123661),(1302,129207314784410),(1304,1058466322915647686),(1306,118211594494102),(1307,292764215704682518),(1308,2914918868503522131982),(1309,4538290900382188257302),(1311,1040432681274695830),(1312,1288077324264357913),(1314,999489),(1315,549471593488007194),(1316,127007620407462),(1317,8634067138824709456076),(1319,12282306713),(1320,7785160764),(1321,986391685037965471),(1322,25234940137),(1324,47834125090838),(1325,193528677974096),(1326,43432789884945),(1327,129206173704365),(1328,67072289882134),(1329,68916704768358342830153928),(1330,1040449725517127830),(1331,43985767317574),(1332,129207784661197),(1333,129207784562893),(1334,936862535235395729),(1335,8375664079363223412878),(1336,788217356233130129),(1344,196819494387782),(1345,128104850071694),(1346,8634058125577939419334),(1349,27716902971),(1350,50031738740758),(1352,2809978),(1353,1058472920723611790),(1357,127008761389254),(1359,391857152744415257),(1360,486445939662864454),(1361,8187813936),(1362,6174548028),(1363,103375185313601849316196424),(1364,188030649032774),(1366,113813010128967),(1367,13960339658),(1368,188030649950295),(1370,981870490338172944),(1371,8670996659617572446408),(1374,289712427268365160154757873716),(1378,113811266068646),(1380,15571149026),(1383,3288653839),(1384,127008761307311),(1385,534854176828936409132123234440),(1386,118761685901462),(1387,127000640020519),(1391,2941275),(1394,23623073871),(1395,990912328102273183),(1398,127007553347743),(1405,5313130711024602046502),(1407,13651612998738408783922),(1408,2744641),(1412,127008761110687),(1414,25234825442),(1415,999503),(1417,972895730301067417),(1418,1044962121573015718),(1421,127008090284215),(1423,1288059732078313497),(1425,130305953980587),(1426,1058449279075868826),(1429,127008023134391),(1430,127008090284182),(1431,118761685434439),(1436,206723689791654),(1437,121508585685146),(1442,1053962173465280654),(1444,986391685037899935),(1448,255041945181199821217651351566),(1451,121510666248348),(1452,7600842271573104132118),(1453,127007486197935),(1456,1035941169227898927),(1457,292759816382890001),(1458,1062970472500002995),(1459,15089887047994768236578),(1461,2883805),(1462,391843407506694170),(1463,129207314809039),(1464,113261912137782),(1465,11437508310083813433366),(1466,1288077325875011598),(1468,113810125045910),(1469,8117382631936224346265),(1472,1058448728716075162),(1473,11812593815),(1474,23018995743),(1476,127006881923177),(1478,23689961520),(1479,14564376781),(1480,103916332564659),(1481,113812742193227),(1483,127008761307319),(1487,29058670652),(1488,238048629973021),(1489,109413152407694),(1490,118761685827751),(1491,1396179110363324454),(1492,1026938926433222798),(1494,936862535235526815),(1495,2809960),(1496,130307833036971),(1497,8670987648019868508330),(1498,8670987648019868377263),(1500,1058448728514674833),(1501,6912745519),(1502,1288079523287638030),(1503,69823878784447326914224270),(1504,1819521877275213875),(1505,8412692696942356586638),(1506,3448935),(1509,411077715929231053555777641852316439298066),(1510,2398346971951317467174),(1511,3652689537967054798858),(1512,1044962121573064870),(1513,98967590600768),(1514,128107534688406),(1516,118209245339802),(1519,1035945575864393792),(1524,10671562897),(1528,101717040857255),(1529,121510397894811),(1533,129207784399021),(1534,129207784300717),(1535,842269349196808334),(1536,2842746),(1537,8187813935),(1538,968390482211307670),(1539,981886983817895994),(1542,118209782366383),(1543,968376735967207581),(1544,120406858768467),(1548,102816485359786),(1549,1058470170803527855),(1551,15504023778),(1554,96768768680081),(1555,96218677321873),(1558,202317388111920),(1560,999516),(1561,6979706897),(1562,11142761248908380553254),(1566,13355929156955920621615),(1568,463918595744325654),(1569,1288072927291629590),(1570,43435675926545),(1572,7600878300365559554063),(1574,28723593247),(1575,13208386729564038815782),(1578,96768767614991),(1579,113811198918822),(1580,127008760987814),(1584,128658296356969),(1586,129205167063215),(1588,96768432914478),(1589,124806650757288),(1590,8412557571359201657000),(1592,15089733908563597959195),(1596,13825605713),(1597,96768164479022),(1599,194067493699606),(1600,1022662088029662530512739385375),(1601,127558852731046),(1602,1053969871388991654),(1605,120410617364555),(1608,118209849516198),(1609,8486430102296889712670),(1612,67076048338966),(1613,102816485359770),(1616,8486430115490425069607),(1618,2883676),(1619,8486484121854260568154),(1622,8486186877128538316823),(1623,69518842685763405895426071),(1625,3210026235790281293849),(1627,1292580925502439455),(1628,1058442131310518414),(1631,175926223011887),(1634,2629712),(1635,62870562861605474578579596),(1637,842269349196734606),(1641,1058466322848006215),(1644,102815075917981),(1645,999527),(1646,6912745532),(1649,747805852612901954708832616486),(1651,127008761110703),(1653,93702598165046504173453352),(1655,15369650290),(1658,1053962173397557326),(1661,57180779307056),(1662,23689961519),(1663,50582837010479),(1664,15052993575241854238749),(1666,8043744286519219970071),(1667,3210026233041032364063),(1669,118761685901495),(1670,12322785372643577421855),(1673,134156257820765),(1675,13208332681419566997542),(1677,851230361647308827),(1678,119857237172288),(1680,102262836715584),(1681,1026919682966642856),(1682,108203104088588605979025455),(1686,1053955574985613390),(1688,1693479916211699770),(1689,837748703783444496),(1690,1053944577990287390),(1692,1053968771272630374),(1693,1053944579600900150),(1694,7600896314764337471503),(1696,981886983952359454),(1701,981886985562972214),(1702,15435898944),(1705,1053968769125146726),(1709,119310770569368),(1711,43435675738143),(1712,9003065071243036688555),(1713,1914087021539237905),(1714,1040450275608486038),(1715,981897980947685454),(1716,69823878775441777262977166),(1720,9664077871),(1722,837753101829955608),(1724,1053944577587634200),(1725,981886983012835344),(1727,68916852360328629752225946),(1728,6973639411135840378894),(1729,56523849801464234482458638),(1731,8670987648569691291822),(1734,119859250683968),(1735,927843786075037774),(1736,120410617389210),(1739,1666398940054568995),(1744,8080642281021287686286),(1746,1288061931101593614),(1748,118211392823450),(1750,8486322008206566809616),(1751,119860592590929),(1753,819722206686101526),(1754,1892581),(1755,1810554),(1757,2914833287466688176150),(1758,3514460),(1759,247718872306892822),(1760,2351183),(1761,43433863667734),(1762,13825089600),(1763,175933605888065),(1764,113260301525022),(1766,569514684466311558502000484394),(1768,1288183427136430099),(1769,127558852731055),(1770,127008761372847),(1771,183623744012302),(1772,1058456975590146147),(1773,3539024),(1774,2351226),(1781,2629711),(1782,5302132796),(1783,238046347968526),(1788,1058466323519627465),(1795,227054990180374),(1796,2883663),(1797,3375183),(1800,824258249557745814),(1801,26297162157915291007500302),(1802,1932107468168159302),(1803,104576584920183399508426778),(1804,1360182748199043086),(1805,2951834876848101343246),(1806,819738700904136727),(1809,3039354),(1812,57179973885999),(1816,1932092074401251350),(1817,127558852329543),(1818,22482001967),(1819,12322906976431189925902),(1821,292766963208503318),(1822,2351169),(1829,23623073809),(1830,1441281085925613633),(1832,127007485976746),(1836,123623216890462264161968142),(1839,1612415117013073984),(1841,123323051727645674589175860),(1845,86869606268958),(1848,4501523500381562552346),(1849,1360122824748253222),(1850,119311039037584),(1853,1000285777286429109445917474850),(1854,37176867295617647982624782),(1855,4538254862241199677471),(1856,157240296464410),(1857,47834259390486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a277c4ef008d 0x14d41fe401b8036 0x11e3f7804687fb 0x12121a4c5350691) (w 0x205470c44858a6a 0x1e3e03488d48a6b 0x10c420a8347002d 0x147c0634347980a)) (q (w 0x276c25281c7057e 0x16242ab40c7938a 0x10c61608415804e 0x329434586391c99) (w 0xa1c6e2863c8b13 0x1a1410a89670b12 0x30c411d8ca5138a 0x1d1c03180cb032e))) (q (q (w 0x2e945ec8107141a 0x7bc2ca4287802a 0x934316867b02f2 0x31c10184310576) (w 0x28343a3828708be 0x65c00a8189174a 0x31e0318bd9020e 0x8ec6188aa31a39)) (q (w 0x31c10888a3042a 0x18c5ec8107181e 0x80e24d839c818f 0xa1e3e387c10f7a) (w 0x70215dc3df12e9 0x1f8c0e0c5990936 0x329c27f439d8fc2 0x10c62cc86a71416)))) (q (q (q (w 0x313a09fc90f027d 0x10c4c0458989b2 0x1e961db87ea8c5b 0x1f1c3e48d250f25) (w 0x1f2e1d78a668f73 0xb6a3ebcb0f0f55 0x146c34a42db8482 0x1f962ec87928d2b)) (q (w 0x29123f5c2fd1ab5 0x137c1ba47ef806e 0xbac299853105aa 0x137e726803886eb) (w 0x385a08aca910229 0x166c07b813b005a 0x21c4618832f03d6 0x19e42f08115016e))) (q (q (w 0x29143c941158c02 0x1fd611087928fe3 0x17223fdc67f08f5 0x1f1a400c07302d6) (w 0x14d44ee84bf09a6 0xadc489865d09ae 0x1df46b888870c02 0x18f225fc6ff0766)) (q (w 0x1abc16e809f09a6 0xe4c0dc89331692 0x1e2c0a0834d11c6 0x15a425f8073020e) (w 0x34007800b0086 0xecc031877d1ae2 0x27e50a80570dfe 0x2940a0882302bd))))) (q (q (q (q (w 0x6e451688e3069a 0x52c3e280370d5a 0x13cc44d44bf820e 0x7a43e4879911c6) (w 0x2c0218801097e 0x18c3be8d71001e 0x285402b86ff0766 0x1f1c5c482b6897f)) (q (w 0x10c3c984bf1222 0x1df46b8800d001e 0x15c37f83b300c6 0x1882006c09f142a) (w 0x2a042ba84990aba 0x16d4313830b0f42 0x1be429e409f8f3e 0x1e7c2368471013e))) (q (q (w 0x1a0c420867f1056 0x1e4a04fc45f194a 0x3a4054874d05c6 0x109413484591346) (w 0x15d43d042b787be 0xcf4190884109a2 0x283465289190d06 0x18842ae879f07be)) (q (w 0x1f2c3cb43b388be 0xd34185832708e3 0xade1d98711056e 0x128c525878712dd) (w 0x11c21d9c45901d2 0xf7c2128a1d0616 0x1e5a238c711069a 0x1c441b284bf9c12)))) (q (q (q (w 0x1d3409c882d0cfe 0x3a423880a90196 0xeca268c3df08b2 0x1d3426884a50fd6) (w 0x11c405480c50196 0xf7c15b80470c32 0x11c63cf89190767 0xadc04f8a0d1909)) (q (w 0xf7c1d98471067a 0x2b940e7867e813f 0xd7417c836f07ae 0x259401686530cca) (w 0x1e543b38819072a 0x13ac04f81690866 0x24cc70541cf875e 0x27c0b480b7039e))) (q (q (w 0x113c5c88594839f 0x15742d986510aae 0xebc4b686450a2a 0x1e842c284d70946) (w 0xc2c04f81690622 0xf3c55341cf839e 0xbe65878796856f 0xcf603181970425)) (q (w 0x12a40ea435d839a 0x294a1aec03906ba 0x76c0e2436f8596 0x12e425981248767) (w 0x12cc1b2850c824b 0x60409743cf896e 0x247c307879f0ffe 0x12d425c86210cc6)))))) (q (q (q (q (q (w 0xe40ba817702e2 0x1f7c25b84b3127a 0x33640f3412f879e 0x1c943ae8157198e) (w 0x1c2c54f804300a2 0x1ffc244831116a2 0x24f401c82211b6a 0xf045e984b70966)) (q (w 0x1f7c1d78301060a 0x5dc0ba891f079e 0x10c22e41e782e2 0x41c064815107ca) (w 0xc061e787df060e 0x289c41d865f1a19 0x5d40bb817117a6 0xe43ff83110602))) (q (q (w 0x1f7c25b84b3127a 0x5dc0ba891f079e 0x79c3cf8c1f02e2 0x12cc49e80390442) (w 0x5dc0b88bd3096e 0xf3c3ef83af02ea 0x36843ae41e7825e 0x88412a804300a2)) (q (w 0x12dc259893d0072 0x5d40bb817117a6 0x9561e787df075e 0x136445389130a6d) (w 0x1ffc0c0850f0372 0x79c12a879f1b6a 0x24f401c8221025e 0x5c45e984b70966)))) (q (q (q (w 0x1ffa097c17502ee 0x30c3ef860f0bc6 0x33bc48f83c504a2 0x4bc2b386210ec6) (w 0x5c425a84b90966 0x26da097c17502ee 0x1ffc0f3c2210302 0x1e7c6da82390072)) (q (w 0x16440928763127a 0x12dc259812f00e6 0x5d40bb817117a6 0xe4083892e824b) (w 0x2a40c0875d0fbe 0x9ec13c88470922 0x1b5c366861f120e 0x5d448f84d90ae6))) (q (q (w 0x1ffc3cf817102ee 0x131431080230472 0x33bc1e2817102ea 0x12cc25c80370cc6) (w 0x36d40bb812506d6 0x4be06786ec824b 0x1b8a12ac1251861 0x117c33d83018596)) (q (w 0x5dc0b88bd304aa 0x103a092c12502ea 0x2ebc20741719522 0x5de20b8d0a82eb) (w 0xf14054817102d1 0x18020b8c1770186 0x1abc29941779c62 0xf140548e8284ab))))) (q (q (q (q (w 0xc160f983a502d2 0x103a111c2231109 0xf6c18d4307970a 0x88a1b5c125060a) (w 0x88e3ac870712f2 0xc121e7c34b0aad 0x2a3411143d7818a 0x5e2111c369061e)) (q (w 0x8cc14c81b717f6 0xc3e09282230a3e 0xa640db80270581 0x88c28585530466) (w 0xdac0548039061e 0xe8c00881e5000a 0x2c1bc83090686 0xf5c22483db0836))) (q (q (w 0x494182841702e2 0xc3e2858c568447 0x13ac1e18251079d 0x441b5830f158a) (w 0xc1420d800b0746 0x5c60b882230c06 0x5c42b589690891 0x88e18284170836)) (q (w 0xff2091c1230ea1 0xc140b88971074a 0x2c4d741718446 0x5c6182841b02e2) (w 0x2c1d083a50d6d 0xc141ef81710836 0x106c0058b448447 0x2e0b883050446)))) (q (q (q (w 0x2a0b8cc030ea1 0x2252005c3050196 0x88e0928419084e 0xc22182c3df1b21) (w 0x49442d4309824a 0xd0e0928918861f 0x298a1b5c1251045 0x49444a43c3824a)) (q (w 0x5e60928178879f 0x176a1ebc1251035 0x4945d443fd824a 0x10660928952882f) (w 0x85a20dc12511a9 0x4944e84217824a 0x11260928764884f 0x31b2227c1251785))) (q (q (w 0x49435e445d824a 0x1226092897688e3 0xf4a248c1251ad1 0x4946bf43d3824a) (w 0x12d609287128967 0x38225bc1251a45 0x49442740e1824a 0x13160928ab68973)) (q (w 0x1e218dc1250635 0x49404a4079824a 0x13460928bbe812b 0x1be219cc1250671) (w 0x49414444f3824a 0x6e092801a8513 0x1e3a29ac1250edd 0x2cc13e4125824a))))))) (q (q (q (q (q (q (w 0x3543d980d68a6f 0x2ec2ea456786e6 0x6fc281456b8f9e 0x21417a82f10072) (w 0x35922c2c7a909d6 0x1f3a2c8c8270016 0x15ec4e745b387f2 0x1d22dac2f305ea)) (q (w 0x1d62c082f305e2 0x16ca2eac5d90f75 0xbbc40c87cd0dbe 0x9ec05482f305e2) (w 0x8e447c8933120e 0x16cc31785d48b67 0x1a6a2eac023006e 0xbbc2ea87d30302))) (q (q (w 0x13ac011823905ea 0xbd417786288bab 0x183e60187ba8bb7 0xce43e645d58baa) (w 0x24cc0fe88190086 0x6e4176862f10ba 0xbc41778b49020e 0x168447446278442)) (q (w 0x176c3e687d306ca 0x20ac46e88750ad6 0x18bc31b8933120e 0x1cc313875305da) (w 0x88417882ef1806 0x360c1a487cc8b43 0x41c0a88043072e 0xd2603982f105de)))) (q (q (q (w 0x1f341cbc9f917a1 0xd243a988750ad6 0x9e413d817b0152 0x176c3e985710a76) (w 0x24cc483882b1082 0xb9c317863311f2 0x168416582d90d56 0x1eec11082f105de)) (q (w 0xb9e3bf85d50faa 0x32fc45382cb12f5 0x1a7c31c89130c3e 0xbd417781811502) (w 0x16cc2ab43498442 0x1686251856f0aba 0x8e41be85930aad 0x5ec73982790372))) (q (q (w 0x21042d084d70e76 0x18bc319885d11f2 0xd243e984a305da 0x17543ea87bb0442) (w 0x792173c2e70efe 0x25142ed43498322 0x168632d88188b27 0xbbc40c45b38b32)) (q (w 0x16042d945d585e2 0x16ce17882ef0fa2 0x9a425185930fa5 0x9d417882ef0b66) (w 0x16143ea87a90efe 0x15ec711459385ce 0x1ea42c985b38b6a 0x16cc3d4459385ce))))) (q (q (q (q (w 0xfe22dac2e70b67 0x1f3c313c2f305de 0x198c2d0866c8cc7 0x164e17882ef0b26) (w 0x1f4c3e884a31b0d 0x18042ed87d50b02 0x1ea43bf85850b6a 0x19bc2c987cd05ce)) (q (w 0x60a2d0c66d10fe 0x1c421341838946 0x17c1ef83650ccb 0x26e42c087010fa2) (w 0x20ac43f86af0b32 0x1f3c0c187d30bb6 0x16d42d087d50c4e 0xb9c3d4877f0b0a))) (q (q (w 0x1e20c1c5930f9a 0x1e625185910bca 0xd942138df90bd5 0x1d43e8867b87be) (w 0x1f4c2ed869d0cf2 0x16843ea856b00f2 0x60c3a985850b6a 0xb9c3d485930f9a)) (q (w 0x17ac21341838efe 0x1d2173c3df06ca 0x1f442b5c5811802 0x2b52173c7a905ce) (w 0xb9e0c182e70c06 0x214c19386191689 0xc9c1e742e785ce 0x12942f2858580ce)))) (q (q (q (w 0x105a173c2e70306 0x60c301859380ce 0x15ac27087d08b43 0x60c17385a10f52) (w 0xb9c20c875285cf 0x250433142e78306 0x1f4c17a82ef1502 0xd9460d42e785ce)) (q (w 0xbbc163803700e6 0x129c2d9818305ea 0x2a02163c7d305ce 0xbc417782e7928a) (w 0xb1c3e687d305ea 0x20645808e4c858f 0xdc17882ef0f76 0x15ae0c1857b0f52))) (q (q (w 0x15ac2d0ce510f99 0x15ec01b87a9039a 0x5e22b5c2c70306 0x73428f8bfb0266) (w 0x2b443e641338946 0x198c336865b0baa 0x1ea42c087d104d2 0x60c13a84a30266)) (q (w 0x84c0218a388267 0x3a408382bf0ea6 0x65c0ea855312ea 0x4443e682f105de) (w 0x8c2be87d10306 0x15ac09987d5010a 0x20642d04085858e 0x15ae04286008267)))))) (q (q (q (q (q (w 0x39422bec1cd1ca1 0x15f43ea85030372 0x21416382f505e2 0x1f322bec5b30306) (w 0xbbc2be85a19032 0x15f62b5865d05e2 0x15f42518ad10305 0xbc417785a1058e)) (q (w 0x4ca2bec56b0cba 0x15f43ea85030372 0xb1c042856b0cba 0x60c17a82f105de) (w 0x4ce1d78390810b 0x60e17982f105de 0x19ac31342c78f9e 0x2143ca80c311d6))) (q (q (w 0x60e0c187cd0723 0x2cac3e9456b8f9e 0x206432c8a071502 0x1e5417a82f105de) (w 0x15f62b583df010a 0xf7c2be84e50f99 0x15f604287950ad6 0x168617882ef0f95)) (q (w 0xb1c04280cf0f29 0x2143a08794858f 0x6642b442c7858e 0xb1e0428795058e) (w 0xbbc16382e70fa5 0x1e543a082f505e2 0xbc41e842c7810a 0x1ea42be87d105e6)))) (q (q (q (w 0x1943a942e7858e 0xb9e3e6804305ce 0x1f4c2268adf1501 0x334461841b01d2) (w 0xbcc17a82f105de 0x1ea42c080850f2a 0x1f342be87d1058e 0x106a1e8c2e70ad6)) (q (w 0x2a043e9844d819e 0x1d4c03a867710fe 0x1f342b582e707a2 0x2143ca82f505de) (w 0xb1c3d4857d0fa2 0x1d1c21140758b42 0x4042fb8a0d002a 0x1e5406680750206))) (q (q (w 0xbbc62242c7810a 0x52c0aa870105e2 0x2143ca80cd058e 0x1a410f877e85cf) (w 0x1eec17387cd0186 0x52c0aa87011186 0x2143ca80cd058e 0x87c1c887ce843f)) (q (w 0xb1c09987cc858f 0xbc4177821f0f9e 0xbd40e4413385e6 0x20620e4c07505e6) (w 0x1ea4063877f1c6a 0xbbc061857b0f9a 0x1e5403a87bb05e2 0x7240c187cf010a))))) (q (q (q (q (w 0xdbc3d4421f8472 0x166436e82e900e6 0x131c34f887f0c72 0x1d43dd82f505de) (w 0x326c16e8178858f 0x1cc3d4810714a6 0x1dfc30780750af6 0x5ec16387d3122e)) (q (w 0x87c1458291034e 0x1cdc0c187cf019a 0x33604287950266 0xbbc0bb80cf0f9d) (w 0x2a4042879505e6 0x237c301877e8267 0x15ec01b87cd0f52 0xbbc05481330186))) (q (q (w 0x1e54066875305e2 0x231a099c075010a 0xbd4177893d0a2a 0x1e5406187cd006e) (w 0x1d42bd87a9010a 0x1dfc71a88748307 0x30c3e68183034f 0x3343a982f105de)) (q (w 0x129c04287950f76 0x22d20c1c0750fa6 0x7244758239140e 0xbbc3e981330306) (w 0x4ce042879505ea 0x60e2c883d711d1 0x17543e68195072d 0x196c33786cd0cc6)))) (q (q (q (w 0x152c36086c30d76 0x1d417982f50472 0x1e54099860f0efe 0x52409e41c9810a) (w 0x52631c889f05da 0x5243388c0d0cc5 0x1d4c0e489170152 0x1e540ca87bb019a)) (q (w 0x4cc307877f010a 0x28e448a82ea8393 0x197c02182150c72 0x7342ea88a30416) (w 0x1d4c17882ef032a 0x30c3e687bb019a 0x15ec3d48133006e 0x2143ca80750392))) (q (q (w 0x72406187cd034e 0xbc417780cd0ea6 0x1d604287950f76 0x2162f185390c89) (w 0x1cc0a0834d0f95 0x212066c1690622 0x4ea042c3af09b2 0x16aa099c04f01ee)) (q (w 0x140a055c0750156 0x16520d3c4eb13e6 0x5e20e4c40108ee 0x82a10fca4f0526) (w 0xdc0e68bfd09ea 0x10c1fd4293894e 0x5bc0e688a30416 0x358a163c19503ea)))))))) (q (q (q (q (q (q (q (w 0x195c26985df09ae 0xac46c78d330616 0x4d40b78195058e 0xdc0fa80c30af6) (w 0x363c52e8d328563 0x180c14942e78186 0xdc15882e70326 0xa4e01b81931772)) (q (w 0x1e0c06781090199 0x26c40618d8f003a 0xa4e09a8293019b 0x44e31c811305d9) (w 0x3824201868b0086 0xebc0ca81f502de 0xa4c1638d8f0563 0xdd2149c0c3006e))) (q (q (w 0x33fc1d7822108ce 0x15ec2bb801d0e66 0x20b44b3862f00ea 0x363c69e813b0bbe) (w 0x30c2bd81351a42 0xf0a149c2930072 0x14ec63f42c78752 0xb9e0578355194a)) (q (w 0x32c02bc05702a1 0x363c4498d2085d7 0x249c01b80390e0a 0x26c2177c04300e6) (w 0x854108819710b2 0x363c6f58d2105da 0x249c039803709c2 0xbbe02182ef00e6)))) (q (q (q (w 0x22fa178c10908b5 0x2f5428684a70642 0x1cc17883430b16 0x1f2a179c037003a) (w 0x1ea17ac4250616 0x231400f83a902b6 0x32e41bf82f50786 0x10c6c780490dfa)) (q (w 0xd3400e857b0e9e 0x1cc17782f306c6 0x1cc1798365006e 0x129a024c2ef006e) (w 0x34f41b28d871412 0x15ec01b80730072 0x12617780490086 0x328203dc4550d59))) (q (q (w 0x1441dc42f3920a 0x142c35642f596c2 0x115417a81990996 0xc8400f8c05002e) (w 0x10c17f8bd50752 0x1cc1b28929077a 0xbd200fc2ef006e 0x7c1e184250656)) (q (w 0xd9402483631252 0x7e177803700e6 0x228c0c9807b1419 0x1cc00f8039039a) (w 0x7e0248043006e 0x228c60d8197094d 0xbd617a892880f7 0x1ec01c82ef12fa))))) (q (q (q (q (w 0xdc0218049003e 0xdac42681ec8643 0xdbe449875486d7 0x146c28881b910a9) (w 0x283449483d906d6 0x540038321165a 0x25f41de83e102f6 0x1cc03d803905de)) (q (w 0xdc0218049003e 0x134c0da80168643 0x25f419082f50656 0x7c03d803905de) (w 0x7e01b80430092 0xdbc524805116c1 0xe4024c3c11252 0x10c00989af0c06))) (q (q (w 0xdc00f80cb0022 0xef408281ed00e6 0x4c4d786030072 0x32c00280c50086) (w 0x1ee0398037003e 0x1ec01b869500e5 0x12602481ec85df 0xef40628011000a)) (q (w 0x26bc06586030072 0x7b6021801f0026 0x29a425380d30461 0x72c0ad807b070a) (w 0x314002810505de 0x32c3018039077a 0xdc00f8013135e 0xb0a03dc04300e6)))) (q (q (q (w 0x28b40f6423186a2 0xb7c039803700f6 0x8c459186ac83db 0x26bc067845b03da) (w 0x10c01b801f0026 0x7b6039807b083e 0x28b40f684750091 0x180c01c83bd00f6)) (q (w 0x31400880050196 0xdc00f8013135e 0x1142002c04300e6 0x1d463885ab0486) (w 0x1d468082e68093 0x13c184832d0092 0x363c399841f145a 0x4242a6874f1aea))) (q (q (w 0x143b487b1003a 0x32c00980c5135e 0xdc039801f019e 0x5e2002c0430af6) (w 0x7341ad8bff04ca 0x1260328416803f 0x1d423184611579 0xc94348816880f7)) (q (w 0x29542ab41cd8616 0x5ec01184a30e76 0x210413d827d0472 0x59411d41ed8b5e) (w 0xc2427989f082cb 0xbf419583fc8463 0x59425185830462 0xcac3bd83fc82cb)))))) (q (q (q (q (q (w 0x21c42328dae8463 0x154c21242e79862 0xbbe596832b1536 0xb1217ac43f1949) (w 0x345c3b9432185ba 0x7aa0b3c16102ce 0x17841d581331342 0x1d430088711862)) (q (w 0x10c074801e86a3 0x4e21b5cb750cfa 0x30621bac27b1216 0x2c521bfc17908ba) (w 0xd8c213438597aa 0x32641c688708723 0xce41f38a30871b 0xdb60aa836c872f))) (q (q (w 0x14da1d4c3c515fd 0x96c03d43ab8302 0x210433f8571194a 0x2db42ee882d065e) (w 0x2ec33e848d0dde 0x96c199807a877b 0x19fc2b88573194a 0xdd42ee882d1082)) (q (w 0x6ea03dc1390dde 0x1d42d141bb80ea 0xf4603a85a88787 0x11aa1ebc0750b55) (w 0x1d417d43e780ea 0xfee03a892085f7 0x166a1fec0750c8d 0x1d42cf440180ea)))) (q (q (q (w 0x115603a877888a3 0x5fa230c075130d 0x1d4638417f80ea 0x11de03a8bca88d7) (w 0x2682263c075138d 0x1d468044cb80ea 0x13d603a861089c3 0xfca245c0750915)) (q (w 0x1d413043f380ea 0x144603a8c8084c3 0x67a28dc0751cb1 0x1d41d6419f80ea) (w 0xf2e03a83ca875b 0x83202ac07500a9 0x1d43d2420d80ea 0xe9e03a83a68a73))) (q (q (w 0x7aa266c0750999 0x1d408a41eb80ea 0x1d603a8566822b 0x19fc06a811b1949) (w 0x2c7c2ee882d0b9a 0x84208dc0af1062 0xe229dc039042a 0x233437145678b0a)) (q (w 0x2b608780ac8ad7 0x17da078c13501e1 0x4d41e3410f83e2 0x2ec481867c83e3) (w 0xe9441687fa878f 0x9fa1cbc39716ea 0xf14213457d8486 0x162e1ee84268b0b))))) (q (q (q (q (w 0x11622c2c585078d 0x10041fd459b87be 0xfee13d898d0486 0x105a2cfcb730ae1) (w 0x106c0b445a1819e 0x16a66088ca48b47 0x184c19a846307e5 0x237406b80d5194a)) (q (w 0xdd4014861d0b9e 0xa6057878904f6 0x329430980f700e9 0x173c2f088dd0272) (w 0x14fc4724075815e 0x2f0412380f708c6 0x171c306840105f6 0xfd404e85c30b8a))) (q (q (w 0x35c06a8337010e 0xfec27a408784b6 0x184c07b84630666 0x20b43458139194a) (w 0x96c04385cb0ba2 0x1b5430e85710ae6 0xa6057802900ea 0x1a6203ac4010b49)) (q (w 0xebc22b40878946 0x3de0f181c0813b 0x14d20bbc44102ed 0xbb20e0c5910fd6) (w 0xb9451f41e391f6 0x96e0bd8278848f 0x4ea172c02d00a9 0x17845518acf0ad6)))) (q (q (q (w 0xedc0f543338c02 0x298407a83d6866b 0x1d9c3ce83a70156 0x2ae30085e10266) (w 0x3d63e080f90f4d 0x123a1d3c1b30071 0x28418443f3815e 0x9bc13185588143)) (q (w 0xfd6088803884c7 0x16421fdc17b04fd 0xc22111c41b0446 0x38dc3e4431f863e) (w 0x10c3e086ff02d6 0x108c3a3842482d7 0x118e4cc80388883 0x84410981ab096d))) (q (q (w 0x12de25c839e8423 0x107227aca350611 0x18401c441d8016 0x14fe0aa86ce8a6b) (w 0xbda2accb0f0f79 0xe0425c83090b7a 0x108c22784248703 0x1a4005814e889f)) (q (w 0x16ae0628a1c8ad7 0x5922d9c3511519 0x1b4433f45b58152 0xdcc17d86c48b7b) (w 0x15cc04c8097066e 0x35c3098ca50ae2 0x173c46e86cd01aa 0x8e413d861d11f2))))))) (q (q (q (q (q (q (w 0x140a04bc023006e 0x9fa04cc02f0062 0x71c01c40d78482 0xbee5ff8038838f) (w 0xe219bc35b0071 0xe3425e435b9886 0x7560ea8038871b 0x4f4153811901fd)) (q (w 0x1b5c1f6889f1482 0x15742b88a5106aa 0x2c414183c50ca2 0x3fe0f686828163) (w 0x9ea141c9090ce1 0x1b5c366861f1086 0x170e1b5803887db 0xdaa2e2cdc70071))) (q (q (w 0x171e01c8e4d105e 0xd6a00fc01f0071 0x167c207435b86d6 0xdae42085af0cd6) (w 0x45662681151c29 0x173c2f0862f033d 0xadc32481ea833f 0x21c433786d9065e)) (q (w 0x35a15bc6011862 0x29143a840d78176 0x172e58787e08b3f 0x120a2e7c3b710e1) (w 0x84451f44838cfa 0x176e66d87a08bab 0x38212cc22d04b1 0x2982070c1270242)))) (q (q (q (w 0x73c3cb41218176 0x241c2d341278176 0x17962f88cea839f 0x17522f5ccb716e9) (w 0x10c123c195048e 0x1784530813b0152 0x8c40b445d58c02 0xb3c73d45f78176)) (q (w 0x89e1e882e9044e 0x1752122c2451101 0xe9e07c83a701f2 0xe21e8c0a9122d) (w 0x300c01c460d8baa 0x18360d9860c8c1f 0x1692308cb0f0fb5 0x1cc52246278996))) (q (q (w 0x106c15b81688c8b 0x100a323c0a90086 0x191c54646578086 0x191e1c584bb067e) (w 0x175432cc6391179 0x16cc3c94663910e 0x1cc3de860d0b67 0x3d43e087c30ed6)) (q (w 0x195c111466d8f4e 0x1f0c03986468cef 0x191433687a70f82 0x19b612380388c8f) (w 0x386a34ac4a319cd 0x34f467f843f0876 0x2c3c40e86950072 0xe9a34cc135075e))))) (q (q (q (q (w 0xe21d3c6990b02 0x359c33146998d2a 0x77609a83a703ba 0x184440e8e7f0d31) (w 0x7760ee87db0f5e 0x17dc0f686831c11 0x191c3c88b0f103a 0xe9c2c08b0e874f)) (q (w 0x29121d3c64703ba 0x4e21d3c3a71ace 0x18cc2ee82e9054e 0x20742fb866383da) (w 0x1f6c3d7879b161e 0x77632381dd074e 0x29121d3c6950c1d 0x1a760ee869b8186))) (q (q (w 0xbd224bc4970c1d 0x17dc0f6807b0d06 0x1a743d88791148a 0x1604522407b8c8e) (w 0x2074522407b80f6 0x2ec2d1407b80f6 0xcfc54680430152 0x198e3318a448b47)) (q (w 0x1af63d786bb8bee 0x341438380610835 0x5b42e080390152 0x1e6c35e881d1806) (w 0x77434e807b0f5e 0x3d4306407b8c8e 0x1dac3de85b31b1a 0x1e9c6c687c10f86)))) (q (q (q (w 0x2a43c341dd80f6 0x914021841b0742 0xc940d484a30f92 0x9160b782750976) (w 0x1f0c43883350d65 0x2a3402680b70802 0x5bc1228169067e 0x3d43e0876b0c8e)) (q (w 0x77403d87a71b1a 0x9142d18792848b 0x1ec3e087a703ba 0x7765d986d280f7) (w 0x9160ca80431331 0x39a19ac1951331 0x128c39d86810142 0x14741be40a189e6))) (q (q (w 0x63c73981790372 0x1c72073c6c702f6 0x8a403a437d941e 0x2b94345863905da) (w 0x3b416a82d30232 0xa4c00e873301d6 0x1f5c6f687b10ed2 0x3ac20040758f56)) (q (w 0x13c201429381da 0x169414986ef0996 0xbb416a82d30452 0x1ccc6f5829385d2) (w 0x1d43c88a45003a 0x1eac1d787690f62 0x197c37340758682 0x884229883b069a)))))) (q (q (q (q (q (w 0x10061d781351a7a 0x17dc229c0ff0c25 0xe434a879110e2 0x1d425183af0802) (w 0xe473f8b0e8b47 0x16ce2d180750d2a 0x1bbc34582a7173d 0x5a41c683af1c12)) (q (w 0x49c03d84a304d2 0x1ec2d9826902d2 0xe362d180750946 0x7c40ac81990141) (w 0xe415382a50cea 0x2862518a690d2a 0x85c4b584350211 0x1a0462c83a518f2))) (q (q (w 0x217446e80e70c26 0x284174862f0c6e 0x13cc34a8039026a 0x128c3d583a714d2) (w 0x28603a838d00f6 0xe9c05080b10e3d 0x1ec219823102d2 0x1e5a050c075071a)) (q (w 0xe343d580a10d76 0xe9410040a180ea 0xf4c073c0430163 0xc9422688e90852) (w 0x4261b281c10b22 0x5045b780e70e09 0x284088810906ca 0x2ec1b540e780f6)))) (q (q (q (w 0xd0c02180708223 0x1e4423a87311b4a 0x1a2c341889f0222 0x117c0c18169194a) (w 0x74438418386ca 0x60c5b782f1074a 0x2840738365026a 0x2b446c340e780f6)) (q (w 0x1ec05080e70946 0x1ef46908b0e8143 0x30d20c1c0a101cf 0xabc48981e502f6) (w 0x13ec201868b0616 0x5bc49488710c26 0x1ef46e287a7026a 0x7920f8c1830142))) (q (q (w 0xc2c156861f07f6 0x184c52c86ef0d16 0x9a42fb816910e2 0x60c25181f10f26) (w 0x2843d3807b1b8a 0x60c08480008307 0x19da084c0a100f6 0x10a41e983a501d2)) (q (w 0xd942c8832511d2 0x1bbc556848c83e3 0x5a405d803501d2 0x4243c9812303e2) (w 0x60c1b280a1026a 0x2d6c6c340a180f6 0x60c1b280a10946 0xf7404340a180f6))))) (q (q (q (q (w 0x4260f68632810f 0x2d9a0c1c2e90dc6 0xe2100c4e105a6 0x12bc44e42a59baa) (w 0x1d42ac42af895a 0xf9a03ac0a1006e 0x1fba1b5c4d107d6 0x6a4000438d8142)) (q (w 0x5ec26a43a78952 0xe9c3c981cd01ae 0x6a40b484850c3e 0xdc03a838d0f4e) (w 0x2caa03ac0a10952 0x33c53240d787be 0x3a42cd438d87be 0xe9e6188a6108be))) (q (q (w 0x34f419ac3350071 0x4d41ef84570086 0x91401c43d38f56 0x115a09ecdc3027a) (w 0x91c02186170aa6 0x227c09e80a90cb2 0x1b2c30980230d16 0x2843d583af07a6)) (q (w 0xf4209ec07b00ea 0x3a422c87e70aa6 0x91661885d508be 0xac407480ef0341) (w 0x91469680230aa6 0x35e67380d702d2 0xe46018e7f1a59 0x1d4050807b01ae)))) (q (q (q (w 0x2ec33140d7827a 0x6862388168827b 0x59434180a903d9 0x1e4452282459c12) (w 0xac605d8452848f 0xebc12381690d96 0x35c03a87ab0f22 0xf7c05c816c848f)) (q (w 0xdd415381828173 0x8c0b282390152 0xbe205cc09f0172 0x2e40b4813d1a76) (w 0x35c03a807b048e 0x3a43f340b98142 0x58473940d794c2 0x5b634d80b8827b))) (q (q (w 0x91e204826704a1 0x3a437783a503e5 0x185413e41f38152 0x2f4422f817b194a) (w 0x2a40f986b50b36 0x99e04f83df14ca 0xcec16bc3a505ad 0x28469d864110e2)) (q (w 0x25fa1e8c0b902da 0xbb430988f90a56 0x8e43198683108e 0x2ec06b802303da) (w 0x284133816907a2 0x1ec03a816d0172 0x28408e85588173 0xe34000416d8172))))))))) (q (q (q (q (q (q (q (q (w 0x2e403d807502da 0x109405483a684cf 0x35a1c6c32507be 0xf460b483a78176) (w 0x28408e8075071a 0x5b405c82670f26 0x1e0c01c407580f6 0x2e6218839c80f7)) (q (w 0xe20b6c3c503a5 0x129c09a80cd0802 0xa4c3c840cd8f56 0x743998deb019a) (w 0x1ec43d583af0fae 0x13e2066c0750ed2 0xcec29686fd074a 0x175c37e41d38d5e))) (q (q (w 0x117c236809500c2 0x74c320801d05e2 0x361c1b2850d0a2a 0x129c3da84d9019a) (w 0xd0403a8645026a 0x2561d28b6e803b 0x3d200ec01d0fdd 0x1f02066c0e908b6)) (q (w 0xe845188043067e 0x397c185852103a7 0x99e3de88eb140e 0x3d419c80611b0d) (w 0x1514523429381d2 0xd940dc87c101ea 0x1e9c286850f069a 0xbc669086010cf2)))) (q (q (q (w 0xa4c4a78acf0275 0xeec0e986ff0616 0x1454616852d074a 0x2c3c3de826705e2) (w 0x1f1c26c87a7094e 0x18042f086410d5e 0x1d469088eb140e 0x5b406641d3803a)) (q (w 0x3bc39a84751b22 0x1afc3d380e901ea 0x348442f86a311d6 0x10c5c981a6819b) (w 0x3d40df846281eb 0x397c18587a701ce 0x1f1c26c84c302f6 0x4ec02188eb140e))) (q (q (w 0x17844f987c9019a 0x740e98d210c02 0x336c3da401d80ea 0x1fda07ac075019b) (w 0x1d407a80f919b6 0x5b66db859a81f3 0xcbc1f383f110f9 0xdcc22c83c507f2)) (q (w 0x21c4652856d08be 0x3bc219816d02d2 0x19bc32086cd0cfe 0x3e407480f50c02) (w 0x21643d540f9803a 0x74e15a816d8186 0x165c17b838112e1 0x1a0c112840484cf))))) (q (q (q (q (w 0x1ec45728cfb0d16 0xc6c3d542938ed2 0xec0bc819b0526 0x165c0ac826716f6) (w 0xa42eb871b1af6 0x3a400e81d30f22 0x13643b487b1015a 0xad407887af087e)) (q (w 0x1e4201dc07501f2 0x1eac48380c30c4a 0x5a465285e30cfe 0x110c03a82b50076) (w 0xee07c87af087e 0xa9c03a8cdd0569 0x3c66d783ca815b 0xee07c80ad0075))) (q (q (w 0x129427583c30bd9 0x3b407580cf04d2 0xf7c2388d910e66 0x2b63b480e90866) (w 0xebc27d813714b1 0x1eac0cdc31101d7 0x2b40b487b50186 0x1d400e80f90076)) (q (w 0x8346c8873283a7 0x15cc0ba86d7078a 0x74c3c884d90176 0x1d43da80ad02d2) (w 0x3e4074803b003a 0x5d60678470815b 0x4d44b0819b0d41 0xebc09b83068337)))) (q (q (q (w 0x33743f041d38c46 0x116c1e2834d03a6 0x5a40cd84751b22 0x30c15380e902ea) (w 0xec07c801d00ea 0x2ec0d04175815a 0x66e39889d70152 0x6862d38b9f0ce1)) (q (w 0x6841b28c610dd5 0x116c2cd83c502d2 0x5d40cd84751b22 0x15fc07782ad054e) (w 0x3a407c803b015a 0xee00e8075026a 0x5a2056c16d0f69 0x21643da40f9877a))) (q (q (w 0x46c014416d8f56 0xa63b487b10e36 0x122208dc3bb1399 0x5d6187826716ae) (w 0x66e25c893b0611 0xf6c2ad82470dc1 0x18418781750336 0x18ca0bac81d0436)) (q (w 0x74e2ec819b8e5a 0x35ec0ba80390302 0x3e40bac4d90236 0x1e443d787b10052) (w 0xec3da80ad02da 0xa603a80f5003a 0x3034147824b0421 0x89a056c0cf0326)))))) (q (q (q (q (q (w 0x64c1084045808a 0x92c14840f59152 0x1f8207ac19301ea 0x384207ccb0f19b6) (w 0x164c01c420d8496 0x5a433e85da8437 0xebc32b80f4844f 0x359c73f8039019e)) (q (w 0x3c40b442478186 0xad40618d67048e 0x1772078c5810ee2 0xdd2123c13b178a) (w 0xb3416782290c4e 0x36bc66e85b10546 0x13642c087f30ee2 0x352c1238d67009e))) (q (q (w 0x291403a82b501e2 0x91e00e803b0052 0x5d406083ed0ae5 0x30626c8d4b0b02) (w 0x5d671d82a306e9 0x341407880c10569 0x3c46a5824702ea 0x1d40148a450b02)) (q (w 0x1392014c03b003a 0x2b430740c187be 0x18042f0813b0086 0x26bc558842681e3) (w 0x1804337836500e2 0x3e424b81690086 0x18042f0813b01e2 0xa401d801d00ea)))) (q (q (q (w 0x14140e484f481e3 0x109c165825d06c6 0x28d417484a50686 0x3e61ef82690f1a) (w 0x3e40b48cdb0a0d 0x18bc00e8029026a 0x3c453080a90c82 0x1f2a078c03b00ea)) (q (w 0x2b207cc96d09e2 0x370409d40ad808e 0x91e71e813a8393 0xe46e08e8101e9) (w 0xb8a12ec04300a2 0x1f8446480f50152 0x30c123804304ba 0x74078803b00ea))) (q (q (w 0x91e1ef809c81eb 0x16e212ec391061d 0x28d42128427002a 0x382c41681390152) (w 0x91c02180510072 0x4e2123c3df04d2 0x91c0b481271b82 0xa407a803b0716)) (q (w 0x334c7094247803a 0xf1473e803900ce 0x10c6694267911a 0x22341e282670826) (w 0x28d412e871e84cf 0x5d405480af0f1a 0xf7c04f867b0f56 0x1eac093817484bb))))) (q (q (q (q (w 0x2d9a093c01d0f2e 0x34c417482ed04be 0x21043d887690c7e 0x5d6416862f0bba) (w 0x17743358b6b04cd 0x5d409c882d0cfe 0x10cc00e80750272 0x254309417589d6)) (q (w 0x1bec00d84b8812b 0x4ec02180450e96 0x2543458639113e 0x2dc3c8879d0ece) (w 0x5a409381750176 0x3c401d824704ba 0x4d400e802901ea 0x8e45b68168808b))) (q (q (w 0x8c69d8269024f 0x3c407a8045094a 0x7403a803b0052 0xee02c80388053) (w 0xc22022c0670b41 0xce202cc30f1402 0x3a401a40f18086 0x1d434640f58272)) (q (w 0x3aa0bac0291b1a 0xc143de816917be 0x1e9c07480ef0e6a 0x12641858e5e81d7) (w 0x2b40548269084a 0x227c41580390272 0x274345867f1252 0x3ac09a83df1c12)))) (q (q (q (w 0x1d43de801d02ea 0x37141e581690052 0x1e9c3b5801d0f7a 0x3ae01480750f8e) (w 0x1e4a00dc1e90035 0x5a400083c5078e 0x12e44a38711111a 0x1d2c074830b0036)) (q (w 0x4d41b28339135e 0xa400e80eb03d2 0x474346401b82ea 0x6e03a80290036) (w 0xc2c54080611bb1 0xbb200ec39b073e 0x66464140298452 0x108c1ec831e80c3))) (q (q (w 0x18b443840eb8842 0x4d60e680ef897a 0x37ba07ac82501e9 0x3294248868b0086) (w 0x7cc2cd845f07fe 0xf7c53280a90b22 0x7360bd81a482eb 0x2520f9c3c5154d)) (q (w 0x3aa07ac36501ea 0x2e3c27940eb861e 0x91e5d183a28453 0x162a12ec45f1b79) (w 0x20ac00e84b9077e 0x761b280950cfe 0x16bc25e8c5504fd 0x117c1cb426791d6))))))) (q (q (q (q (q (q (w 0x8f40dd428f878a 0x23ac2d7827f0486 0xa4e0c0827c8487 0x13c09d80310dcd) (w 0xc3c20e80588063 0x160c027c3090632 0x187c149405994d6 0xab64dd87e0854f)) (q (w 0x14e02984510b75 0xd942b580690cc9 0xbc61d28aec85c7 0x9a6704895d04d1) (w 0x35413d80890859 0x187c1d5408987de 0xc0c50940d58ce2 0xe217bc36500d2))) (q (q (w 0x1b442b843039426 0x15c2182c71f0166 0x167439380b30112 0x210415681670796) (w 0x174430f89071056 0x184c345867f0d06 0x3724438408982d2 0xf146458502855b)) (q (w 0xc1e47586bf0a96 0xc7e23f859d0e3d 0xe2197c4d9132d 0x19c01c41938326) (w 0x65e0cb803880cf 0xe20c4c1890071 0x18c01c433f917e 0x82e105803880c7)))) (q (q (q (w 0xe20e8c1f503a1 0x65401c42138426 0x17602e8038832b 0xe2103c2070071) (w 0x81401c406980d2 0x62e0c58038840b 0xe2117c22f0071 0x7d4119422d845a)) (q (w 0xd064f380388467 0xe21b1c92d0071 0x106401c437594de 0xe5e33480388703) (w 0xe21cec8730071 0x276c01c43ab9366 0xefe6138038877b 0xe21e3cbb50071))) (q (q (w 0x303401c43d39146 0xf6e497803887b3 0x1aa06cc0d90071 0x2e0c01c406b83ea) (w 0xfae5d6803887bb 0xe21f6ca830071 0x339c01c43f18d4a 0xfee62b803887f3)) (q (w 0xe21ffc1f516b1 0x7d46c344019996 0x102625a8038880b 0xe21c3c3870071) (w 0x374c01c437786ee 0x106659280388827 0xe220ecb810071 0x24f401c442191b6))))) (q (q (q (q (w 0x10b66328038884b 0xe2218ce510071 0x26c01c443594e2 0x110e29180388137) (w 0x17ba0a6c14d0071 0x309401c41f583ea 0xe0e1c1803888a3 0xe20c3c1870071)) (q (w 0xa2401c44538e52 0x9ce13980388513 0xe222bcac50071 0x3cc01c44718c06) (w 0x496092803881e7 0xe219ec33d0071 0x52401c40c7818e 0xdb61b680388293))) (q (q (w 0xe2108c2110071 0xb8c01c40ad815a 0x99e133803885c7 0xe2123c2470071) (w 0x11401c425984b2 0xe617b8038808b 0xbde20283a91119 0x15cc5078ad70a6d)) (q (w 0xc2c0e643a98e36 0x1b5446e8094839b 0x11fe3af84d90ae6 0x1d7c23f8d4119b5) (w 0x21643aa447f8036 0x11fe00d875f08fe 0xb8c03b801508ad 0x101401c83030682)))) (q (q (q (w 0xe62538a6b06ca 0x604171c30b129d 0x85437f814514da 0x14b429783a50776) (w 0xc0e26c850f0a2a 0xd061ed80a91b65 0xd044dc80530c0d 0x39c407480fd01f6)) (q (w 0x1abc50383030372 0x1f041208a8b11d6 0x9d43d3876b0f8e 0xe2c253847f0036) (w 0x11fc01c864500e6 0x14e0bd853a8073 0x221c30f8ba71546 0x15ec601806301f7))) (q (q (w 0xe423f80e702da 0x55400380808073 0x85460383a518f6 0x23741768ca50c26) (w 0x15cc36b86d50c72 0xe408d86fd003a 0x1a43da84d90f4e 0x74c3d3408188fe)) (q (w 0x20407ec18109b2 0x336a040c0390f6a 0x74e3e3814d1b1a 0x363400e8c330dfd) (w 0x1f1c0e984d919b6 0x2aa20e9c47f0072 0x19fc213830b120e 0xd9404a8071135e)))))) (q (q (q (q (q (w 0x9ec054814e8607 0x1b5c39e861f02aa 0x15cc16882a31af6 0x160426c86eb0236) (w 0xe040b48303056a 0x1a40e98081148a 0x2eec15a408188fe 0x176431b88dd012a)) (q (w 0x20604081d31806 0x29a0aac8590f79 0x14c17641d385a2 0xa8c31c861f04f2) (w 0x18c2b986eb0dae 0x44c345405389b2 0x44e1ef8e09141a 0x17a43458ba10e85))) (q (q (w 0xe408980890c26 0xebc2c0847f04ea 0x14c03180810fc2 0x2041a2816d148a) (w 0x216415a405388fe 0xd1452280531ace 0xf2c3df40538102 0x6045878d8d04d2)) (q (w 0x1f1c6e287bd09b2 0x22613a87a70ed6 0x3f445382ab1015 0x18bc42e82210302) (w 0x38243f041138bb2 0x176431b88dd0226 0x14c0408c030072 0x14c04080390112)))) (q (q (q (w 0x14e16586aa8073 0x18a2040c117009d 0x23e4415827d069e 0x2f7c1be40898302) (w 0x12c4255854882db 0x116c021828e84d3 0xa3e1b2833913ee 0x211a15ac67d01d2)) (q (w 0x1d421a0c2e911fa 0x32c092434f829a 0xadc3e041258ea2 0x109e1fa80388703) (w 0x34ca23fca450f4d 0xbb410a822b06ee 0x1e9c3d5847f1bd6 0xeae0a983aa8457))) (q (q (w 0x109c115857b10e1 0x12162138c790072 0x167c242805d01f5 0x109c115857b0ab2) (w 0x179207dc0390142 0xb3c166819d02c2 0x187c3718aa3174e 0x23ac35f8269110e)) (q (w 0x300a0cec57b0482 0x1eaa115c7510de6 0x18dc46e8deb012a 0x1e9c60185d900e6) (w 0x14fc18942cd81f6 0x2c3c04a8380859f 0x30c2213c7c30ab2 0xbdc2ac44859a3a))))) (q (q (q (q (w 0x2a40bd83850686 0x187c1208951174e 0x121447586bf110e 0x15ec545867f059e) (w 0x19fc21381690072 0x3ec11584bb1516 0xb342bd80390142 0x15ec60180fa8143)) (q (w 0x752050c0a1059a 0x28401c80fb8946 0x18cc4208b0c8457 0x128c11587a70bb2) (w 0x1942166c0390142 0x19bc2ae864903e6 0x173c618887d03d6 0x10146c687c10c02))) (q (q (w 0x1f0c25184bb0716 0x1a0411c825a83d7 0x157430f83090aae 0x219c345808714d2) (w 0x15646e28e091b1a 0x5a425181eb0f7a 0xe4050822b0462 0xaac5e6408784ea)) (q (w 0x7ae110880b0546 0x5ec42089f90e75 0x300c2ec81eb0c66 0xe4050822b010e) (w 0x224c3d54039859a 0x128c0da8ac8810f 0x39406f8bf08143 0x7ae0bd8e3281bf)))) (q (q (q (w 0x1edc0f9c01b0b3d 0x1edc066422b8072 0x74c15940cd8072 0x2a41ed80e90206) (w 0x534231817b04fe 0xe43db88870c3e 0xf6a0a6c0690482 0x2d1473880e90026)) (q (w 0x1a40a684530372 0x1ada0a6c0390f6e 0x2c3c3f141d39b8a 0x9fe522855884b7) (w 0x8ac01c87b7029a 0x14c2ca414d819a 0x121c1c9845f0a52 0x157426680990056))) (q (q (w 0x19742a5854907aa 0x23ac35f86010cf2 0x13f428b85150406 0xae42f86a306a6) (w 0x58c3b882030ed9 0x1cac2938c3c80a7 0x1f1c3e489f30f72 0x5340668c0304ea)) (q (w 0x23ac503885f0d46 0xe43db88871226 0x6a41c081688133 0x1f0c25d838b069e) (w 0x26425480750ab2 0x11fa03ac0390f6e 0x672066c0390f6e 0x26403a80cd0976)))))))) (q (q (q (q (q (q (w 0xe0402f836a80eb 0xc4c15b83730232 0x6a4618816910e2 0x190433f84bb0716) (w 0x26425485590b9e 0x23ac35f82690456 0x1f2444187b705b6 0x1d406682410072)) (q (w 0x33611086308133 0x1edc03a8c030131 0x187c14b40758072 0x15cc02e86d70c72) (w 0x354c26c811b0dfa 0xe401182390f4e 0x37202ec01b0e9e 0x23740b483a9081a))) (q (q (w 0x59447c89071082 0x2a431786330c6e 0x1d3c3d3818305d2 0x32c0b240998036) (w 0x17c208cc07501bb 0xa41768ceb044a 0x1a2c12f86390c3e 0x1eac0948e0910ce)) (q (w 0x17425d809907ea 0x1da423f80230472 0x1d43d380390f62 0x184c178808680bb) (w 0x17643da863711ba 0x17400d80fd0e9e 0x1a3202ec0750f4e 0x40c1b64087948a)))) (q (q (q (w 0x1c3c37582d103f6 0x34d463081130236 0x4742bf881d1aa6 0x1d402e8039010e) (w 0x4942ac40998036 0xdf207ec01b0132 0xfac242830b0756 0x21c42ac83a5069e)) (q (w 0x180433780fd02d2 0x3f60f98a450036 0xd3428085250ae5 0xc4c1d2805f073e) (w 0x1f240df88710ab2 0x180446e81f300ba 0x217c35186410d9a 0x3f4601803901fa))) (q (q (w 0x9440b98a2880bf 0x40c052836d025a 0x10d414e40a588ea 0x23740548d79081a) (w 0xb4431b81831966 0x15fc05287450dba 0x5a4011823900ba 0xe408e881d0232)) (q (w 0x184a03ac27500ea 0x34b4052c8dd05e2 0x1d406688930c6e 0x17c08e857f1a6a) (w 0x17401c801b0132 0x14dc0e68a0e8073 0x180433788870c3e 0x17e064807a80bb))))) (q (q (q (q (w 0x336a03ac35f0e99 0xe43a6875f0186 0xa241fd407b8036 0x6406481930856) (w 0x6204cc03900f6 0x1bcc52240fd8072 0x19b2089c01b0ea2 0x44c03480fd0192)) (q (w 0x6411a41198132 0x46403a81258d32 0x1d601c801b0132 0x1d4034833501fa) (w 0x6c04c8119024a 0x153460140758072 0x1bea04cc0390f26 0x136403a801d1866))) (q (q (w 0x2646018d4b0072 0x1d401c87930f42 0x26600d8170803b 0x32402b83e30219) (w 0x4663e389b90dfe 0x5a2092c12f0001 0x32402481298606 0x1d400e80c30132)) (q (w 0x4341f1811e825b 0x1245bc8001025a 0x30c03a80990192 0x1d404c8065003a) (w 0x176a00ec01d0186 0x12600e80391a76 0x1624081817b021d 0x743e487c7024a)))) (q (q (q (w 0x2de406188eb140e 0x300a00ec0490192 0x12403a80998186 0x46200ec07b003a) (w 0x190435780010182 0x12403d80c300ea 0x30c03a8c03003a 0x2643a640018092)) (q (w 0x6c3a8803900ea 0x21c2024c0fd003b 0x7402480c305e2 0x32c20b40018002) (w 0xf2c0b4401d80ca 0x1d7c5878d41015a 0x1d243aa8235075e 0xe400d874d0e9e))) (q (q (w 0x1d42024c1130002 0x7ac1ca40658036 0x136424f407583fe 0x1d7c0008755075e) (w 0x19400d82350442 0x2c3a024c0490226 0x402487551a6a 0x4073401b8036)) (q (w 0xe42a682f88093 0x17e00d805f0002 0x19602f8c030091 0x363c41d868b1c11) (w 0x17c024822100ca 0x3f400d40498002 0xa44125821080bf 0x64c064806301b2)))))) (q (q (q (q (q (w 0x196024805f0036 0x1ee3e3800102a9 0x38a2056c89316c1 0x2b403d40c189b2) (w 0x2c2203dc00100ca 0x21c408e80d98946 0x46e2804900f6 0xe600d80390f26)) (q (w 0x3640008d2d1805 0x17c449801b0092 0x6032807b0072 0x200dc3990f81) (w 0x25b43de4039853e 0x144c28a83651a9a 0x409884a7084a 0x20ac6e282548093))) (q (q (w 0x5410a84c3135e 0x84c63484a102f6 0x1f1c0f4865509b2 0x4c427584330bda) (w 0x12434680390002 0x190431784de8093 0x157c29c405f8002 0x15d42d6852d0ac2)) (q (w 0x18cc31a884112ce 0x1db43ee84df09b2 0x425384250a2a 0x5a400286e680cb) (w 0x2a8435783111266 0x17c03284d9113a 0x1454289834d06ca 0x12409884a7084a)))) (q (q (q (w 0x37ac26f405f8002 0xd9402f87e100cb 0x12409884a70a26 0x19c123405f8002) (w 0x1ee000813106ca 0x1d542e383f10fb1 0x194000807b0f2e 0x17e000805f0092)) (q (w 0x30b435c863909bd 0x425384250a2a 0x1f841d7889a80cb 0xd94021821500ca) (w 0x14541e9820b069a 0x129c21281930a26 0x402f80490262 0x61c12784148093))) (q (q (w 0x4c402f80490cce 0x14841cd40498002 0x69c72f834d0616 0x166443f87c913e6) (w 0x854221405f806e 0xb2c16c86ab02f2 0x1652032c001038e 0x4161872f16d6)) (q (w 0x19fc476873f00ca 0x19600080370c82 0x19c20b800907b9 0xcec17286e88013) (w 0x1d9c3d087a3016e 0x167c33e813b14c2 0x194074800902d2 0x6e402f838b0c82))))) (q (q (q (w 0x12401b8887113e 0xe3c28d84e08013 0x1cd472f848115ca 0x1d444f981a70f7a) (w 0x190433f876b0f86 0x166443f8887113e 0x8045724065806e 0x1f8455182e90902)) (q (w 0x1941a683e080f7 0x401b825b034e 0x36445918b6481b3 0xb7c1f0832308ea) (w 0x116a073c001020a 0xc1c1a682391676 0x1ea07ec0010a06 0x365c07e84ab0936))) (q (q (w 0x19fc3178975078a 0xdc47586bf0c82 0x4199875481fb 0x166443f8589161e) (w 0x1dcc3fe807a8207 0x18bc07e82bf0206 0x6e401b86410cfe 0x36400080e7014e)) (q (w 0x12401b800904b6 0x1b437f40098372 0x10c29a82150276 0x16240bd82130416) (w 0x17143e487510f8e 0x19043178601014e 0x221c44f859910fe 0x6d806e))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,186),(2,118205755318287),(4,69521315121494613358960686),(5,14161666199),(6,102815008677952),(12,12215115830),(13,8043483040906991894554),(14,14430101663),(15,1058448727105191982),(16,128654806835287),(17,15704932475),(19,124807254859944),(20,21475369001),(21,166076904880330251196661568152118025928750),(24,1504359511006371851),(26,986399379404021782),(27,15704481907),(28,59),(29,9731956782),(31,117661637238967),(34,118211393019950),(35,120410952818802),(36,1058472370967396398),(39,968390482010407065),(41,109415830383344830013825059),(42,23575750736072334194630666),(43,87421510402193),(44,8670987646370667765874),(46,1040398589970800665),(47,8634112168217536888874),(48,127558852731063),(49,10671480878),(50,4746653361938071738035576083316778),(51,13892706350),(52,113810124955694),(53,927828394321764399),(54,579425459257903555154631614510),(55,1292646902038978582),(56,1058466322848489614),(57,14630740083),(58,6775072593529606585026371066912782),(60,1058472920455176306),(62,1053962170042114076),(63,62870636585529175610343564),(64,7933032308978427805810),(66,554005982998093903),(67,1884282),(68,124829523920974710569361455),(72,128657491681403),(74,193529818865871),(75,70726698796888140523184150),(76,113811734929455),(77,87421510426670),(78,986403772416909326),(79,986406528108871734),(80,129208119533682),(81,7018179236681074962464446951866442),(82,235860748001439),(83,1277980),(85,55010626207890613003870233),(86,126457662152751),(88,114909367230478),(92,4746653365566619931188152461254698),(96,56630218072111),(97,13893034107),(99,118210050646062),(102,1441280530733080623),(105,127006882013353),(106,12654930353158818750489),(107,986355394442158102),(110,1040449722093887602),(111,65288709626221914680901768),(112,66800678634038988901654678),(115,120410349068445),(117,8523382168583398432918),(119,932353982704377878),(120,1058466322848104463),(121,69823841746828046554710062),(122,8670956116767175598102),(123,36876480731324931157344294),(124,554001585018626118),(125,129208119345198),(127,13024441715180481994774),(132,11843850094463070691350),(136,1896078670880497695),(138,36876480699793139380273183),(139,968391028141899890),(141,6979854353),(143,79173025013807),(144,549486986986250266),(145,8670789456647290773568),(147,963868730239213594),(148,1058466323318300814),(149,21476286529),(151,981902930159788147),(152,129205167022126),(153,1288079526508879883),(154,8523328074250579075094),(156,157232243359766),(157,157232243359758),(158,1360122824748253219),(159,16624574865262352122691598),(160,986405979695562867),(161,1053962170176331806),(162,932341891298746414),(163,6899883960038326525966),(164,15975628001107830366230),(178,1040449721489907826),(179,1612415116274950179),(180,1753174),(181,100953349366834642526265408),(182,846820508001962237848195694647),(183,127005874454574),(184,86869606260766),(186,8523382168583599439903),(187,36875595197522008932048918),(188,12081004712),(191,255045873156951779398740230154),(194,355820107844542486),(195,8670811988390463815726),(196,11342766126),(197,127004935774254),(201,12282290222),(202,127005875298350),(203,15503515694),(205,11843323162860569681958),(207,8702173812784481485454630728155146),(208,569514684466311539261755105340),(209,355820107844632607),(210,127006881923194),(212,127008761372879),(217,549482588402868250),(218,1908873),(221,32342455257719094366240786),(222,128108541436054),(224,8671010166568365187224),(225,10994520702001000833034),(226,10994736881380184383498),(227,102815948431406),(228,43432789884942),(231,124830077305325958082519122),(232,128654404575279),(233,128656685817920),(234,15503999022),(238,71032915316054894205812850),(240,15503999159),(241,7785160752),(242,1058472919313989746),(243,463906499438460975),(244,129202213765184),(246,15533198909204981014550),(248,71032915284528047613747231),(250,648585420913213487),(257,109412029908202684592807978),(258,97318255845422),(259,97317987409966),(260,106397795105121392669614094),(261,96768433111086),(262,824258247879999602),(263,99740291233319035324686346),(264,833264898251276334),(265,93469629595694),(267,986400482003206258),(269,118211392749614),(271,101717107900569),(273,1040449725315358862),(275,86446682568590276388184090),(276,1058472920589451378),(278,97318390079534),(279,97318121644078),(280,129208120172658),(281,11879448623),(282,1058472916629209118),(285,128657491943547),(287,8634112174265387573287),(289,20273059677773780585797097093675139094),(290,8523364103601313669175),(292,1017933926738837618),(294,102816485367922),(295,102816619585650),(297,100067639189619),(300,129204227285038),(301,128656685875306),(302,3514589),(304,4206308044505797042198),(305,115461137539186),(306,102816485294234),(307,53197237316323139200999446),(309,842273745968218226),(310,15704481843),(312,194068164763665),(313,102816619421742),(319,1687674),(320,12416606375),(321,188569935560726),(322,3210026233041166655513),(323,896338109720951381094214139946),(326,70428452365695938834120819),(327,71032472508593539897548831),(329,1396172513025056790),(332,12416630936),(333,175926222905361),(336,7600878292668978028559),(338,127008761372718),(339,1950115267191627798),(340,193528677499024),(342,113260301860894),(343,24696889423),(344,69820004495245159034183711),(346,86446867058562753167286303),(349,8634062633025789968498),(355,7933050324479871901849),(363,8523328107237672927248),(368,2398324453952106733582),(369,196825936879654),(371,119860592853021),(373,118208171557009),(375,1040449723436286066),(376,127007485845585),(377,569514684466311547505743290383),(378,193522301624347),(380,113261912473654),(381,842268248410013742),(384,12684574785),(386,1022652119077511050948552278071),(390,124258908258418),(391,119311441690777),(393,23623499840),(394,1468229558850879559),(395,515045622755375252989404241942),(397,118211728760977),(399,846820507706706246277786124343),(400,102815948423322),(401,120409074057373),(407,463918594066268185),(408,100617193595030),(411,1058448728111824942),(412,1058466322848104590),(413,3375121),(414,127005002817582),(415,127558852591662),(416,3210026235790281293855),(418,15436726336),(419,65592158768899718504431758),(420,1058472919314014322),(421,134704066871402),(424,302087596088786388829306347543),(426,950364),(427,57180779315248),(428,12175256455500821782538),(429,708172733762614016875667120150),(430,1040434328931033134),(433,1062978718233223214),(436,126454441574430),(439,927828389019377694),(442,8375664079362954739758),(443,127005405356078),(444,113813212414094),(445,121510666289355),(447,842273747176341672),(448,539778733609134605142455861312),(449,1058455326389551150),(451,1058467422225784878),(452,1035907087320219696),(454,69823546725036847149236255),(456,1058466323049849032),(458,1504246261309030414),(459,8634058125027579256878),(462,1040428282355720238),(467,986355394442354719),(470,1837523629186359375),(473,10994750418568285085706),(476,1035914780076269598),(478,11812552750),(479,93469830946862),(481,218255339962378),(483,8670987648019868377134),(484,284756435391235138336973930506),(487,977397681265098894),(488,986405974326042655),(489,1058448727910498350),(491,224852409729034),(492,118209782366254),(493,932332544376094766),(494,11812397102),(495,120410953375858),(496,120410080764061),(498,117661972979827),(499,30226576990133590396829724),(500,86871083270174),(501,936862535235395630),(502,128104447197230),(505,4501361368595416997913),(506,15503843374),(507,15503999127),(508,127008761110574),(509,113810863341614),(510,1837523629186318408),(511,7600770194183964450838),(512,842268247806033966),(513,43982545698830),(515,806180071118602278),(516,6936818037214422122542),(518,2883601),(519,188022327492630),(520,188022327394326),(521,127558852730926),(524,1058449279075696686),(525,1040449725315334286),(526,1058448728715903022),(527,120410953392282),(528,932333094467485742),(530,1062978719843835950),(534,129205167063086),(535,819754099772031030),(536,127007485935662),(544,981902929555538035),(545,113811266019374),(547,945869731537051763),(548,120410617741466),(549,12765696388745191309338),(550,1040449725315604622),(551,968387732626915470),(552,96768365830190),(553,8634058125025700208686),(554,1824007879146070043),(555,113811265994798),(558,842273747646120104),(560,2140029502325308669962),(565,1841990941372817435),(567,93469830922286),(568,129205166858286),(569,2914833287466688176153),(571,50180385232885341968731617219062284306),(572,1053962169773678616),(573,23623073872),(574,7718264861),(577,57494912166266088324436146942078345242),(581,8376917447770257612662213188378658),(583,549482588402868246),(585,50033617788953),(586,3375184),(590,194620672491619),(591,6979977264),(593,129208120270962),(594,15705358563),(595,15436898419),(596,15705333875),(601,8080642294766793973914),(603,954876934013198478),(604,116562259992721),(606,67072289849358),(607,193527872405558),(608,117269494144196338226946082),(610,1058470171474780360),(611,14942074387581001416719),(612,103371201177208933120139334),(613,14351814606019314769930),(615,3800389610589764501518),(621,8523287577596651708530),(623,1441281085924712494),(624,1837523629790265373),(625,1053962171786944566),(627,127008761127078),(628,15638003880),(630,27649384495),(631,8338910223695779127410),(635,8080619748727553458320),(641,549497984988561450),(644,10551893424772149927961),(648,124836680667673518697365535),(652,123616354638624696635285538),(655,124257364779122),(666,113809185431598),(669,91268994965550),(670,206723622551606),(675,549489187284574227),(679,134705409581170),(680,134704335839346),(681,124808731189362),(682,134155586912370),(683,134155586650226),(684,13825425472),(689,113810661818490),(690,134704537428083),(691,977399330868158510),(692,842273746773524594),(698,25233883239),(702,11437499269896189689875),(705,124259244089458),(706,542278795339976580317139165210),(712,127008090284239),(716,3473530),(717,990912328974418034),(719,10604199966),(722,14315123789751604543522),(723,103371644007166290231484498),(724,193528744591443),(725,118211594543257),(726,1657451120534847536),(727,3449143),(728,57179973886000),(730,1040449719677894679),(731,129206173147179),(734,13023928300423103307798),(735,8634112154473641828406),(737,86446866914381592246206495),(738,175933269483566),(740,128657491189824),(741,126457662619750),(742,3449113),(743,999497),(745,12654979892754921218073),(748,21475369007),(749,126456052006966),(752,3514655),(753,56630687973455),(755,14647165183078376472610),(757,391843406701387790),(761,83021315629106),(762,3800421136337515970574),(764,11031603344631304355874),(767,3350827),(768,3506298),(771,4501469454986473979918),(772,202324166148144),(773,6936818046562150334579),(776,119860592853082),(777,2883664),(779,15503999119),(780,120411020517490),(781,31435871731116144691896351),(783,3547447),(784,1099002568590942322),(786,1540278906819895327),(788,13208332681418425950255),(789,102816686727282),(796,3547457),(797,129206509478058),(798,1657451112078770224),(800,3383418),(801,7600770169993634693134),(805,114363102445735),(813,3481935),(814,3514703),(816,13208386729563971575887),(819,846779546565165170),(823,3514711),(825,842274297670320242),(828,3514715),(829,1058466323385409650),(830,1288077325875011610),(832,127008761258150),(835,8188035152),(836,103916064104563),(838,15436038208),(839,1040455772629704902),(840,549486987993079839),(843,8634062632476034154611),(845,13893034049),(849,3416427),(851,3481963),(852,1098999260659589167),(853,67074571862064),(854,842273197286178931),(856,1657384041869484079),(859,15704416336),(863,3449203),(868,1017933376915914866),(877,3210102802481504575502),(880,118211795632242),(881,8187813948),(882,8634112118189757825074),(883,183623744045070),(886,981902930159517811),(887,43982545698838),(888,128655411290235),(906,963870386419859479),(907,170436315242518),(912,1058448729051603058),(913,1053962173465026702),(925,1058473471284396146),(928,102816619053134),(931,119861331779699),(944,102816619290738),(954,119861197004915),(955,109413957820530),(960,1058470171944542378),(962,1771099121151404851214),(982,113809050566672),(988,886435798775101724901966872623),(1010,175934074699823),(1011,986372988977471510),(1012,19260997711),(1013,14564303000),(1014,69521130654046725679235086),(1016,12214812726),(1018,100059182407727),(1020,12618554848791562289174),(1029,292764215704674342),(1044,1360112928807968785),(1045,3383655),(1046,3383583),(1050,67074571862063),(1051,1058459725644046478),(1052,120409073991837),(1053,29058670640),(1054,292760366138736654),(1056,3449209),(1059,1396163716932059167),(1060,86864707313694),(1062,119311240405144),(1067,113254932553775),(1068,843855),(1070,3383599),(1071,3407994),(1073,292760366138703886),(1074,3088464),(1075,950352),(1080,999504),(1082,12322780866295170981919),(1083,126453501706321),(1087,3481959),(1091,3539066),(1094,1058466873409683663),(1097,5302132783),(1099,1734183115005848895502),(1103,3547423),(1107,11142297321521979711530),(1111,3023151),(1115,247725469376626702),(1122,118211527385238),(1125,1771099123350428139534),(1134,3514721),(1137,24181431311148993462222862),(1141,3440762),(1142,120410416455834),(1143,3481903),(1144,35737282330638),(1146,680079281552244784),(1148,3383607),(1155,3383639),(1161,3547439),(1171,986391133402873998),(1172,927828388952268815),(1177,3383631),(1180,3416411),(1185,3800421135785612533785),(1191,196819494158374),(1192,67073900691478),(1195,8633787858466026315806),(1196,116560246309013),(1203,3481969),(1210,1053962723422486682),(1214,118211393175694),(1217,102816753819802),(1222,25233875029),(1225,2398346971951317467150),(1229,824246703410585742),(1230,13651540941144370987058),(1233,990912328639144095),(1236,1040455773166624918),(1239,1058466322848465038),(1244,202317052108817),(1245,3080295),(1249,549957784213780339210772401837230210220066),(1257,120409073909919),(1258,292764215704674326),(1259,292766964819312662),(1268,1771099123350428106766),(1270,986391134678106271),(1273,1053968764360220736),(1274,3080437),(1283,3449191),(1286,14430126247),(1287,1540278906014588953),(1302,129207314784410),(1304,1058466322915647686),(1307,292764215704682518),(1309,4538290900382188257302),(1314,999489),(1319,12282306713),(1325,193528677974096),(1327,129206173704365),(1328,67072289882134),(1330,1040449725517127830),(1331,43985767317574),(1332,129207784661197),(1344,196819494387782),(1346,8634058125577939419334),(1353,1058472920723611790),(1361,8187813936),(1362,6174548028),(1367,13960339658),(1370,981870490338172944),(1385,534854176828936409132123234440),(1394,23623073871),(1395,990912328102273183),(1405,5313130711024602046502),(1415,999503),(1417,972895730301067417),(1421,127008090284215),(1431,118761685434439),(1436,206723689791654),(1442,1053962173465280654),(1444,986391685037899935),(1456,1035941169227898927),(1457,292759816382890001),(1462,391843407506694170),(1463,129207314809039),(1464,113261912137782),(1466,1288077325875011598),(1468,113810125045910),(1478,23689961520),(1483,127008761307319),(1490,118761685827751),(1495,2809960),(1496,130307833036971),(1501,6912745519),(1502,1288079523287638030),(1504,1819521877275213875),(1511,3652689537967054798858),(1519,1035945575864393792),(1524,10671562897),(1529,121510397894811),(1533,129207784399021),(1537,8187813935),(1538,968390482211307670),(1560,999516),(1562,11142761248908380553254),(1568,463918595744325654),(1569,1288072927291629590),(1572,7600878300365559554063),(1589,124806650757288),(1596,13825605713),(1597,96768164479022),(1608,118209849516198),(1609,8486430102296889712670),(1613,102816485359770),(1616,8486430115490425069607),(1618,2883676),(1622,8486186877128538316823),(1623,69518842685763405895426071),(1631,175926223011887),(1634,2629712),(1644,102815075917981),(1645,999527),(1649,747805852612901954708832616486),(1658,1053962173397557326),(1662,23689961519),(1663,50582837010479),(1667,3210026233041032364063),(1673,134156257820765),(1677,851230361647308827),(1678,119857237172288),(1692,1053968771272630374),(1711,43435675738143),(1712,9003065071243036688555),(1720,9664077871),(1728,6973639411135840378894),(1736,120410617389210),(1748,118211392823450),(1750,8486322008206566809616),(1757,2914833287466688176150),(1759,247718872306892822),(1761,43433863667734),(1762,13825089600),(1764,113260301525022),(1766,569514684466311558502000484394),(1768,1288183427136430099),(1771,183623744012302),(1773,3539024),(1774,2351226),(1781,2629711),(1795,227054990180374),(1805,2951834876848101343246),(1806,819738700904136727),(1812,57179973885999),(1822,2351169),(1829,23623073809),(1841,123323051727645674589175860),(1845,86869606268958),(1849,1360122824748253222),(1850,119311039037584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13840ef85ff0385 0x1364572863d0a5a 0x19439a80310b9e 0x1d443e387bd1b8a) (w 0x1904357867f0f86 0x166432d8887113e 0x96c2e28039006e 0x18bc004883900da)) (q (w 0x402480370c82 0x19612680008013 0x203dc1cb0001 0x41400040d98262) (w 0x40e083800081fb 0x2082c2bf0001 0xb0400041018202 0x4361628000820f))) (q (q (w 0x2087c2c30001 0xb24000411385be 0x47601c81c48233 0x2092c24f0001) (w 0xae4000412d838e 0x53616e80008263 0x20aac2bd0001 0xd8c00041738ad2)) (q (w 0x6761ba80008307 0x20d3c03908c1 0x182c00041bf9692 0x7161e380008387) (w 0x20e3c3d30001 0x20e400041cb85f6 0x77e4c18000839b 0x20f5c45d0001)))) (q (q (q (w 0x19cc00041f38cce 0x80601c8ce283f7 0x2112cc9b0001 0x1004000422b8a3e) (w 0x91e20480008483 0x2125c3870001 0x1074000424d8832 0x9464d18000849f)) (q (w 0x212acae70001 0x1094000425f93a6 0x9d6216800084d3 0x2144c3370001) (w 0x1d04000429789be 0xa7e1918000853b 0x2013c0270001 0x9ac00042a397f6))) (q (q (w 0xaae356800084d7 0x174a0a3c1470001 0x1d8400042b38072 0xae63bb8000856f) (w 0x215ec4db0001 0x18ac00042bf8de2 0xb0e1c180008583 0x20c3c1870001)) (q (w 0x13bc000427384e6 0xfe01f8000858b 0x2164c4710001 0x99400040f381e6) (w 0xb36390800084cb 0x2167ccd90001 0xe41d942d193da 0x31e063800085b3))))) (q (q (q (q (w 0x216dc35d0001 0x249c000400d801a 0xb7e1f0800085bb 0x200fc01f0001) (w 0x170c00042e58642 0xbee1bf800085ef 0xaa000c35b0001 0x11bc0bc402b8072)) (q (w 0x14c43558dc48073 0x1abc28b81d703b2 0x16fc2a541d78c82 0xdc05a808d011e) (w 0x23e0eb81a6811b 0x69e13281cb0071 0x19f45ba80e90086 0x2ec42a8859483af))) (q (q (w 0xa7c23a88ed1b22 0x166a14fc0fd0226 0x176a181c6210b0e 0xc1e1818169074e) (w 0x3a40828249044d 0x221c44f84a5060e 0x89e02480090b3e 0x5c1e78ad301a1)) (q (w 0x85c0ae82ff063a 0xc0c11781ab035a 0x19c221818911da 0xafc0118179020a) (w 0x124252829f044e 0xaea068c12d0012 0x167a0d5c249020a 0x6b60b482f9074e)))) (q (q (q (w 0x73e30981cf0cfd 0x73a113c22f08a1 0x25d41e2822718f2 0xafc0118179020a) (w 0x6ac0b4812d035a 0x124252800901a2 0x160c2b3861881a3 0x167c0eb85da8357)) (q (w 0xda20e7c887113e 0x57406f87150dde 0x9041d28e7501d2 0xe41bc83a10396) (w 0x19c00380150022 0x5a40e782bf07f6 0x12425281cd0356 0x1f82003c0d10012))) (q (q (w 0x19043668b0f0aea 0x6b425286210aba 0x4600380090092 0xf7c0238a0d0425) (w 0x3e2004c0d10012 0x1e5c3d184d90622 0x1d7a06fc1690f42 0x299a07cc75510b2)) (q (w 0xd343de8dc517be 0x434165803513ae 0x3e45b680bb01d2 0x5a4011823901be) (w 0x34402480110012 0xa7c0e64007800e 0x46022803e8013 0x8e42a5849b0b95)))))) (q (q (q (q (q (w 0x1a5c4ba83d9078a 0xab201ac8eb0d7e 0x41414880a914c2 0x64c12d803501d2) (w 0x116587829c806b 0x1c0248011006a 0xdc0928022806b 0xefc63c86b681a3)) (q (w 0x3e40a682fa81f3 0x1b8c4f940f9820e 0x25d416583c50a96 0x34447586bf021a) (w 0xec09d83e88357 0x84c443889f0086 0x3e411c81ab01d2 0x4402280d10326))) (q (q (w 0x12400380d1006a 0xd62d38168800f 0x9a2022c0bb04cd 0x129c024c24d0b1a) (w 0x19c391845681f3 0x5a20c9c00701f2 0x180433783270992 0x8145a2830b00e6)) (q (w 0x64e00380f90326 0x64c086811300d9 0xc04143406d81f2 0x1cc2cc86a704b6) (w 0xbe4022859e81f3 0x1d1c506404582d2 0x31ec0c9c015174a 0x43c11c80450eea)))) (q (q (q (w 0x71403981b901f2 0x4ac003806d094e 0x1a9c31c825b050e 0x71403988870b32) (w 0x6e400384a700da 0x1cc05c40458556 0xb405a805480db 0x392c5de844b14c2)) (q (w 0x1d4468e87351a36 0x227c3c987c10ed6 0x19e4320867f110e 0xb2c08982e90c02) (w 0x176a016c8870c72 0xc2c19381690d22 0x19c1138b4507d2 0x1561c5802d048e))) (q (q (w 0x2ec2b981490dad 0x5e40b484d90312 0x17240a1823b1a72 0x4b402a82bf09c6) (w 0x156022800701b2 0xfec0a6818902f1 0x15602a8265021a 0xb457282e91a39)) (q (w 0x221c31c82cb0226 0x522016c6410cfe 0x1c1c384870306a2 0x89c1f486f70df6) (w 0x1a3419d8189110e 0x1c320802d048e 0x310205cc055008a 0x34e41d781690176))))) (q (q (q (q (w 0x138c0a18cf50476 0x36402a80070172 0x31e466282e88173 0xb2c00f803b03d2) (w 0x8ec1a0816881f3 0x3e427185c90286 0x8e41658055005a 0x2e408680070232)) (q (w 0xabc3ee402d808a 0x5a405d85da808b 0x167c53080a90436 0xb4082802301d2) (w 0x81c391405581b2 0x158a05cc3bd07f6 0x3e602a83fb00ce 0x86c2ca80e10e29))) (q (q (w 0x5e4151851d0a9e 0x44c08380650502 0x2a40e382890216 0x3a409d81390086) (w 0x44c08540e18c76 0xe9424a410b820e 0xfec03380150742 0x19401c4015905a)) (q (w 0x1bd429a82590216 0x1d7c3a884d90236 0x1cc02a801501c2 0x2e4003802d01f2) (w 0x344a00ac055000e 0x14a42b786870aba 0x145432086cd0a4e 0x96c03682871546)))) (q (q (q (w 0xb40dc80d902aa 0x1c03985990d4e 0x64c1094039802a 0x120c09d81690086) (w 0x180433c8887113e 0xef410a8e6b00e6 0x71401c80e900e6 0x1c0168015094e)) (q (w 0x18e414b868c8073 0x154c0834055910e 0x71c1448a0d004e 0x4ec17b804302d2) (w 0x2b943de406781b2 0x44c174806d9a3a 0x92c1b340b98596 0x16b428a81830b2a))) (q (q (w 0x9d408382150a9e 0x259c317867f0172 0x3a403385df105a 0x41a033c1c501b2) (w 0x964013842f00ca 0x36402182a10512 0x4ec21d87e88173 0x1e6c3cb80b91c36)) (q (w 0x714074806716e2 0x16c410a827480cf 0x1d7c6e4875109b2 0xb4003805500ce) (w 0x49a00ac039002a 0x8c27181430476 0xb40748015010e 0x11ac1f34015800e))))))) (q (q (q (q (q (q (w 0x2ac3cb402d87fa 0x2c3c39c4039815e 0x129c0e2405585ce 0x46008801480cf) (w 0x21e00384a7038a 0x7cc1c580270389 0x364043829d030e 0x1842043c015000e)) (q (w 0x33c22040ab8122 0x38608a87d88173 0x80c0188547011d 0xc2c05c80e106a6) (w 0x227c24d80531502 0x21fc300865d110e 0x1abc02285990d4e 0x2ac04885cb0c82))) (q (q (w 0x1d5c11c83d88063 0x255c3a886610056 0x2ac018875f0eaa 0x2442cc887f04b6) (w 0x440438015000e 0x4941ec82c48023 0x1c04384a50022 0x40c0244007802a)) (q (w 0xf6c05487e68023 0x4401b810302d2 0x1a5c00384a7018e 0x129c06380110206) (w 0x1dc0a74011800e 0xa241f582c9046e 0x51403481ef0586 0x129c06c826900ce)))) (q (q (q (w 0x1cc522805e802b 0x4400a84530372 0x1cc13f4015800e 0x7a008c011002a) (w 0x8bc27b401580c6 0x1940bc83dd0136 0xf6c0e5800b061a 0x5425280690842)) (q (w 0x7e00380110206 0x2a4141402b84fe 0x18c04d82dd063e 0x31c0b48975078a) (w 0x37c11c8103002a 0x540158023003e 0x5600380c70206 0xb0c1f583a50c79))) (q (q (w 0x18e44b3829700d2 0x31c52d868b0d0a 0x3641de8215002a 0x1a416183eb074a) (w 0xdec2ca401f800e 0x153c635851d14be 0xa24013810700ca 0xef400f81c500c6)) (q (w 0x54008800701b2 0x129408286c8803f 0xe5c063801307b6 0x4400a801f08a6) (w 0xc040874027800e 0x17cc208823917be 0x5a403181510152 0xbe406386010cde))))) (q (q (q (q (w 0x3472015c007004e 0x190433f8ca5148a 0x1c00a802b0202 0xc61598a0e8057) (w 0x9e473181670a31 0x187c483882b05da 0xb5416984b10c72 0x2a941aa868b0cfe)) (q (w 0x17240118239194a 0x296a022cd390622 0xec43b8848b0cfe 0x11455a846508ce) (w 0x26c080807d17d2 0x34e4188803108f2 0x5a401584e319ea 0x9c00a8011018e))) (q (q (w 0x1a008c007003e 0x892003c01104e6 0x89c0bc401180ca 0x6e40864015825a) (w 0x8bc11681ea803f 0xae1fa8006804f 0x2dd435580430a75 0x18042f0859f0ab2)) (q (w 0x8c015803185f2 0xb2c1528169032e 0x1c12784a9021e 0xc60188168808b) (w 0x1b8c1f6816b0f79 0xaec00a832b067e 0x8c30080310cba 0x62c08782cb049e)))) (q (q (q (w 0x114015822502f2 0xdda018c007025a 0xc408c4045842a 0x12a40ea80068063) (w 0x34c1ee404981b2 0x21c2029c2ef0656 0xac4271405f98f2 0x5a463c805f0286)) (q (w 0x154c4ba8053000e 0x91c1fa81d5002a 0x364098804900ca 0xaac00ac031000e) (w 0x14e00a82e48093 0x69c1ce800f01a5 0xc4032805302f2 0x5600a80070092))) (q (q (w 0xc61f480451cd5 0x2a409d8043002d 0xc43008a610bc2 0x65c209832b036a) (w 0x54082802301d2 0x167a00bc00701b2 0x5c0b482f90242 0x54082802301d2)) (q (w 0x1a00ac02b01b2 0x15ca00bc0150862 0x134c26b8c7910ca 0x65c109803b001e) (w 0x560038015002e 0x31e426984d70b61 0x85401383fb001e 0x3640e3820b01e6)))))) (q (q (q (q (q (w 0xfe40ca816f0952 0x842007c007002a 0x6540fd81df056e 0x2fcc17e8d60802f) (w 0x134c131826f09d2 0xadc15c8211057a 0x3cc1ec801702aa 0x3c251812503f6)) (q (w 0x1c00a819507f2 0x67400980d2801f 0x5e403181d502a2 0xcf40078007025a) (w 0x42009c00f000e 0x3c003801305b6 0x85417685588023 0x41401186410c5e))) (q (q (w 0x18c0ce80fb07ea 0x1c16d833d03aa 0x181a003c00f0022 0x1f1c3c98dcd01e2) (w 0x3e0038835000e 0x24a2008c2211325 0x32fc3a88b750342 0xd43388639113e)) (q (w 0x178c3cb401382d2 0x4e0b480130f42 0x1416380110245 0x11641b283c50026) (w 0x129c2c6858f0a1a 0x3c0dc82cb145a 0x3e00381b90596 0x3c008c253021d)))) (q (q (q (w 0x1d4436d8792801f 0x4e0b4892917be 0x20d43e0847d0e69 0x1c03982cb0226) (w 0x742007c00f0022 0x1c0078011029a 0x7f445382f2801f 0x253a008c2211ce6)) (q (w 0x281c00ac30f165e 0x2ec302871d02d2 0x225c61a80a9015e 0x1f1c3c989290302) (w 0x133a00bc0070ea2 0xc3c211830b075e 0x36ec38e81690152 0x1e4c0c084730c36))) (q (q (w 0x386a013c4d9000e 0x462015c033005e 0x3282007c00f04a6 0x1c2ec88f11bd6) (w 0xce5b885328063 0xd60ec85f90401 0xc2c1ca820f10e9 0xbc28884230ca6)) (q (w 0x218c41e862f0152 0x18a2017c2210bb2 0x202c31785411056 0x9e201dc1810bb2) (w 0x15843724045847a 0x90c04681bb047a 0x1ee40c084dd01ee 0x1f1c3c987c30f92))))) (q (q (q (q (w 0x1afc2cc887f0ea2 0x132c13e404991d6 0x1db40228aa30982 0x23ac2d789290fba) (w 0x9e2029c04d00a2 0x16bc00782250472 0x17e003818111d6 0x1c02f8c030f8d)) (q (w 0x1c320862f0fca 0x126601804880bf 0x7f2031c5d90f8d 0x15f2033c59911de) (w 0x1e040184069816a 0x18bc42e81fd0372 0x1de00387c70bb2 0x10c02883390fc1))) (q (q (w 0x1de3af8077000e 0x1c03b82210f8d 0xbb400a871c80ef 0x2ec503862f02d2) (w 0x181442e80a9015e 0x60451681ff0f0a 0x5601b8073000e 0xce40b48d070f79)) (q (w 0x54021800500a2 0x1c0c0803700e6 0x6044788750802b 0xec3a8407d800e) (w 0x1419c81691926 0x1c00a807d0086 0x17c039803700ee 0x12cc0b44015894e)))) (q (q (q (w 0x11b414784b91462 0xaa03bc36508b6 0x1ef400b811d1b8a 0x8642f385fb00ee) (w 0x95c3b587c3043a 0x8840038d71145a 0xce442b4017800e 0x15dc00b804300a2)) (q (w 0x3c02f8073006e 0x544248015000e 0xb540bf4015800e 0x27a4398808b01da) (w 0x6e416f88cb1326 0x5e3ce878106ca 0x23c2015c4d90065 0x20ec35c802b002e))) (q (q (w 0xce4624401784ae 0x1e4a015c0070086 0xdc0398007002e 0x1e843a6802b0fea) (w 0x17c0398037002a 0x3e003800f094e 0x18c0c082e3089d 0x166443f86410c5e)) (q (w 0x298405d81690152 0x18042f0813b0086 0x5600780e9000e 0x30d465f81d90239) (w 0x1db426385fd1252 0x4ec02680151942 0x178431788ef016a 0x1804320859914c2)))))))) (q (q (q (q (q (q (q (w 0x3c07480070366 0x2c45b7401589d6 0x5a418585848057 0x10c00289af00e2) (w 0x1cc07483650056 0xce01887c68057 0x7fc2a182210025 0x1c0198181027e)) (q (w 0x23bc05d80150056 0x3a40b4867d0bbe 0x1a423b405f801e 0x32fc1108029008a) (w 0x24a465087dd0eda 0x23bc317805f00a2 0x17742ef882d0b5e 0x3a400381690cfa))) (q (q (w 0x17e00780150056 0x7fc42b8221004d 0x177c47780330302 0x29a402f80050276) (w 0x1cc01580e9000e 0x3e253800f002a 0xa47398035197d 0x23bc2d780450442)) (q (w 0x19042cc88eb0c5e 0x563ad874909d6 0x145445388af0a61 0x2dbc28681b9074a) (w 0xea013c3650f02 0x1f400281691926 0x540398221004e 0x3c3af81810ea2)))) (q (q (q (w 0x1fc4007c4a7000e 0x5c1298146802b 0x88403987a1094e 0x4a46244017800e) (w 0x1e4c00b8043000a 0x3c3a6801500e6 0x4f43b5400f800e 0x124003401582c6)) (q (w 0x1ef2007c00f006e 0x2a40b4841b0bb2 0x1440218a610cfa 0x221c44f86410c5e) (w 0x221c30f827c802f 0xd641858176804f 0x13fc1a683710746 0xa642f86a30a06))) (q (q (w 0x19043578609062d 0x2f3c11e89508057 0x10c1e1864f0052 0x7e409b8051009a) (w 0x103a014c00702fa 0xac28b80290126 0x19bc01381f703f2 0x221c48980150c02)) (q (w 0x6a40b48137000e 0x3c01b80170952 0x300c3de4017800e 0x1f22013c03700a2) (w 0x1c0138017019a 0x5e01b86410c5e 0x1ef402981f71545 0x2c3c42b402780a2))))) (q (q (q (q (w 0x1c443891303fe 0x6941858dd68053 0x5ec2ac883b10ae 0x221c300865d0052) (w 0x12f405d81690352 0x5c2548037000e 0xdc0038171001e 0x5c01b87f0802f)) (q (w 0x23746e48612802f 0xae1b787508053 0x24cc03a4033800e 0x38a431784d710ba) (w 0x1ac201ac2210bb2 0x21744b381fd0b6e 0xa6c110862f0c6a 0x26bc1d2805b0dea))) (q (q (w 0xcc1b2832916de 0x1d440038c0300e6 0x5c201dc00f002e 0x10c0198a9300e6) (w 0x3c00b80070076 0x11651680ea8077 0xd600383af0069 0x1c7c07480a90089)) (q (w 0x215c170883d0c86 0x29140398007006a 0xd600780170076 0x1265ba882d09d9) (w 0x1c01d803502d2 0x270c11e85a4806b 0xeb2029c21d0432 0x9dc298854b079a)))) (q (q (q (w 0x14c03381ff05b2 0xf5c34985fd093a 0x1f0409984550996 0x1afc074871d008a) (w 0x244c44f80a9016a 0x23ac0d983f30d5e 0x1c3208887097a 0x1f0c3b584eb0976)) (q (w 0x11407481c880a7 0x11605480af0e3a 0x1cc0228dc3000d 0xd43de803b00a6) (w 0x184a022c00f002e 0x20b433f80539b8a 0xd4022816916ea 0x44431940358076))) (q (q (w 0x215c00282ed02d2 0xd40288929004e 0x1dd2013c0070076 0xec091822303e2) (w 0xd6013800f002e 0x300a022c1f10381 0xd4022805b80e6 0xec0078017000e)) (q (w 0x3d40394035804e 0xe02022c0bb097a 0x1140218a9300e6 0x5c3e1838b0976) (w 0xd40b48027001e 0xec02480458076 0xd6003803502d2 0xd40218a9300b5)))))) (q (q (q (q (q (w 0x9c0078017000e 0x1a2c25f400f808a 0x1e4c013c2211076 0x25201ac00f000e) (w 0x300c41d80730d16 0x5c3c980070442 0x472007c00f006a 0xa3403040178bfa)) (q (w 0x5a40cc80cf1636 0xd340748140806b 0xebc0288d5f0806 0x20f201dc40b000e) (w 0xed41db898d005a 0x1a2c36b8ca50c26 0x1ef43b687dd1076 0x732016c00710ae))) (q (q (w 0x2dc51d404581ce 0xff41e4846b07ae 0x184c2348467076e 0xb40268cfd194a) (w 0xec3ee876d0f7a 0x1140538433000e 0xb613f800f006a 0xb4039805b0ab1)) (q (w 0x1ec0bc402d800e 0xa4408c81df031e 0xb401540358516 0x20c035402b800e) (w 0xbc20f884d068e 0x23c40d180e902c2 0x56c32f81b1107a 0x293c41d83311922)))) (q (q (q (w 0x11402080cf031a 0x7ac5b080070442 0x29a41518345028e 0x13ac2bc8073000a) (w 0x3c003802b094e 0xbe6018558805b 0x1efa016c007005a 0xee3e387bd010a)) (q (w 0x15941f2846d0d51 0x1c0398051013a 0xac01d800716c2 0xcc003802f005a) (w 0x1c60181d28057 0x2672015c02b006e 0xd453284990472 0x3a401f80c31352))) (q (q (w 0x178435f80a90276 0x30c30088eb097a 0xfa016c02b001e 0x3c0168043089a) (w 0x12a45cb402d8056 0xb6007802b005a 0x1c01680990d19 0xb6007802b0186)) (q (w 0xb43a8869b0055 0x3604087400f801e 0x32c376402b85a2 0x1e5c4208304805b) (w 0xbb4449862f0c66 0x16f4433402f8442 0x2a406581690c26 0x1e4c6e2800d02a2))))) (q (q (q (q (w 0x25640e180e28067 0xc0af830f0d12 0x114516841f0056 0xbac00281510296) (w 0xdc00780070196 0x217419d87028007 0x54402181fd11c6 0xbc5f480bd18f2)) (q (w 0x5041a680330442 0x300c110800302d2 0xaac0dc8033000e 0x1c019805b001e) (w 0x1f9c3fc4003801e 0x111c60186010cde 0x36a4054800b02d2 0x3c003800316f2))) (q (q (w 0x2374601806c8007 0x5a2002c0730c02 0x14601801b005a 0x3a4081810100e6) (w 0xe00780070006 0x7f416581b9037d 0x1631c8913197e 0x10c039801b9bb6)) (q (w 0x7a015c0c902a2 0xac0fa80670596 0x15c63c8d710086 0x3240a8800d16f2) (w 0x7e001800f000e 0x40c080807300a9 0xfa015c00f003e 0x7c081802b025e)))) (q (q (q (w 0x9f2001c00f0006 0x250c38c400f9942 0xd1200fc8b70fda 0x1c118802b815a) (w 0x2ebc208402d8006 0x1cec0f284d70616 0x8ac15181790322 0x5a438a802b0946)) (q (w 0xae0018007005a 0x23e46248051001d 0x1764110862f10c6 0xc25181e0805f) (w 0xc449829c8067 0x9aa01ac345000e 0x310c09d80a901d2 0x144001829d000e))) (q (q (w 0xde001829d000e 0xae01580330069 0xffc00081ed0bb9 0x8d400387930f7a) (w 0x61400340018006 0x300c08485d8806b 0x1c00080350f2e 0x5b2000c003046a)) (q (w 0xee38e87c701aa 0x1c24787170045 0x17742d780af0056 0x1ef43c987510a12) (w 0x300a01fc0070e3a 0xc00380350b6a 0x15613689d48093 0x1e5c05780579806))))))) (q (q (q (q (q (q (w 0x12600380490e3e 0x1c5401a80570f2d 0xfc003802b0092 0xbc65788f0806b) (w 0xfc0038051006a 0x1e6c01c84bc805f 0xbc38c809f0476 0x1c015800300a2)) (q (w 0x221c15d823a805f 0x2bc6df82a701d2 0x1c7c3cb8ca10fc2 0x1c0158003005e) (w 0x8e400f402f806a 0x1c028848f0042 0x67a00fc71502d2 0x17ac30e88f9009a))) (q (q (w 0x1c7c3cb8ca1001e 0x1c5400f87dd0eda 0x1c01a802f02d2 0x1a00fc03f0056) (w 0xfc017c7551126 0xdc014401f803e 0xac06886010bc2 0x38f401b401f803e)) (q (w 0xc11883448053 0xd141228b0e8057 0xd63c980030f7a 0xec02980ff0ab1) (w 0xc01a81691c3a 0x9aa01ac793000e 0xe600181030192 0xd1201dc45f04a9)))) (q (q (q (w 0xe401582c50946 0xae0018035003e 0xd401580d10ab1 0xd600182308057) (w 0x544364810503b9 0x128c30b83f705ba 0x2b400340398006 0xb4015801f0072)) (q (w 0xb60598056803f 0x1e5c60185b500ad 0x7c003802b1126 0x1c01580ad0006) (w 0x1c7c0168796807f 0x7c01f81691126 0x37201fc02b000e 0x8e414240498006))) (q (q (w 0x300a010c02108f2 0xac003801f01a2 0x1b5c4dd401f807e 0x1e4c3e380af054e) (w 0x1e4015c7510e3a 0x1c001838b053a 0xc6c154403f803e 0xc4fa855680a7)) (q (w 0x7f4021897c80b7 0x1c08381b90a16 0x17c089805280bf 0xc33d86e100b6) (w 0x9ec656875e80a7 0x12642a9853d0112 0xc11c88f9000e 0x192c11981b680b7))))) (q (q (q (q (w 0x2314012831b037a 0x13140bc800b0632 0x16c2c182a30aaa 0x23741a5805300ca) (w 0x18cc31b885d1082 0xfc11082ed0c5e 0xa64003807909d6 0xc00f838b053a)) (q (w 0x7a403782b4804b 0x1c743c984930f82 0xa7438a81690ea2 0xfe001801f0716) (w 0x10dc0c0888d0fed 0x32941e2827d08be 0x210446e840f0a7a 0x18cc31b88f9120e))) (q (q (w 0x14e2ec81690c5e 0xd2202dc7151806 0x8ac15181790652 0xfa02fc0030946) (w 0xe2c14e800700b6 0x9400f805f0006 0x1f1c0c0832e804b 0x2f0201fc71d0f26)) (q (w 0xfbc4318dd1098e 0x78c3af8727081e 0x14f413d827d0302 0x241c42085cd002a) (w 0x18cc416885d11f2 0x1c5411085d90c5e 0x16e0b4803f1806 0x2bc07781750475)))) (q (q (q (w 0xa743a8871d0f26 0xe82030c3250716 0x184c1d28a85008e 0x1842ec863711ba) (w 0x164419280070fd6 0x11e0128003003e 0xe2c14e802b000d 0x9ea015c003003e)) (q (w 0xf7c47c8c050152 0x8ec3178239013e 0xac60185d90046 0x7c1c5829d000e) (w 0x11c25285830006 0x3642015c003004a 0x189439a83c501fa 0x4d43e082b3012e))) (q (q (w 0x1f0c38e87930926 0x11e1c5829d0ea2 0x1c3ce82610e31 0x5a402380570006) (w 0xac01280070e2a 0xc00f838b053a 0xa74015800700b6 0x96001801f0716)) (q (w 0x92015c1e90671 0x1cd2023c01f003a 0x17404b85c90012 0x17c02381691c3a) (w 0xe2c14e80250032 0x1c743e18003003e 0x1c0248c028013 0x5a401680068093)))))) (q (q (q (q (q (w 0x6402f80090092 0x7c1c5829d004a 0x2a45bc402d8006 0x11e4319810303da) (w 0x1c0168a450bb2 0xc1c5829d0032 0x2400f802500be 0xc081802a8013)) (q (w 0xb60818b788057 0x1c01f801d02d1 0xc1c5829d004a 0x36a200ec01f0012) (w 0x2cc029403f8206 0x5a40038009003a 0x7c1c5829d008e 0x2eec39340478006))) (q (q (w 0x740048007008e 0x6400e80071806 0x7c1c5829d004a 0xfc11d40098006) (w 0x187201fc0071806 0x2c13d825104ba 0x8411c802d0152 0xfc0b48c030046)) (q (w 0x7400f8025000e 0xa7401280190012 0x26001801f0716 0x100a005c0510139) (w 0x328200ccd5f088a 0x76683886300a2 0x1ef400983c50139 0x1862009c0071252)))) (q (q (q (w 0x10a41c8401f8006 0xc1ef801f061e 0x88400e401f8012 0x5a400380bb0026) (w 0x76001867a8027 0x740b480bb01e9 0x861dc8750803b 0x2ec00388f90525)) (q (w 0x39403f815c804b 0x1a0427381af0782 0xfdc30b81910e76 0x29a4115804102f2) (w 0xd405082290546 0x11400480030946 0x8845b885f4807f 0x1e4c3cb87a11892))) (q (q (w 0x10400980208083 0x1c01f801f02d2 0x1e841d280c08027 0x8400e8aaf0f26) (w 0x1c009836500be 0xb3410f82c08027 0x4e00980090006 0xd40b480bb1b85)) (q (w 0xc11a80070f7a 0x200ec05f0f26 0x17c00182350176 0x1c013803502d2) (w 0x62000c05f003a 0x6649487bd1b8a 0x26e404088370dfd 0x20ac15386af0152))))) (q (q (q (q (w 0x7a424c84c30d3e 0x1364004801900b2 0xc3e3818119b6 0x10dc6524019800e) (w 0xa9c338868b0c4a 0x336c00c81690176 0x4c3c987c70f82 0x3a00cc001000e)) (q (w 0x218c317805111f2 0x13a007c2210bb2 0x36b411c88370dc2 0x10c47c827d04f6) (w 0x17645b188630c5e 0x1c1108009001e 0x144018400f8006 0x33fa00ec0070fb6))) (q (q (w 0x23c441e8ca1087e 0x131c00b401f8442 0x76c00e801f009a 0x259c00a80110b5a) (w 0x1764317863510ba 0x4600382211806 0x20a402184b71b59 0x18bc42e8e7303fa)) (q (w 0x18ec1b081b90bb2 0x2d408b80110102 0x24001800f0152 0x884000801309d6) (w 0x1fda007c0070032 0x9446e867d05ea 0x17643178637105a 0x4c00781691806)))) (q (q (q (w 0x3e00380190002 0x463d08bbb000d 0x3e0008019001e 0x17640c084d90335) (w 0x3c3a8874d0ebe 0x600380010006 0x1f046e28209161d 0x1c028838b0052)) (q (w 0x177c32d8003053a 0x3e01b882d0cfe 0x1d443af8dc90181 0xe2c0098033001e) (w 0x1c0018001053a 0x3e26c8afa8003 0x592005c00b000d 0x4e0048003018a))) (q (q (w 0x1bbc03783bb0f59 0x381a00ac0bb0cfa 0x3294326867f062a 0x1cd4196845f08d6) (w 0x1dac6c8844908b2 0x154c347401781d2 0x3a44768017042e 0x370c3de8329002a)) (q (w 0x8c00981690176 0x5600380030976 0xf44001838d0ab1 0x2ec02a4015802a) (w 0x540098169000e 0x28a009c015148a 0x10f401e8d1b02b2 0xc4c09d8d1d0872))))))))) (q (q (q (q (q (w 0x88c18780431862 0x2458787bd0b22 0x1784320867f0f82 0x2ec09a40158c02) (w 0x24e400a81690ab2 0x5600085c910be 0x5a411c80bb146d 0x291411d80230442)) (q (w 0x1c0098015002f 0x103416b40138002 0x9c1108b8d0c26 0x4e0098793000e) (w 0x5600183df0015 0x2400a85ab0f79 0x202a00ac00307be 0xf7c003800b1942))) (q (q (w 0xc12480150472 0x16ac0098001094a 0x2e004800307be 0x19bc46e85a90c49) (w 0x211c5b6861d01d2 0x2ec06b80230472 0x2e000800b02d2 0x2c3c980130021)) (q (w 0x1f1c2e48cda8017 0x4600580130002 0x40088017000d 0x138c2ed40118016) (w 0x2c00980010022 0x5ec4208b388017 0xca42ec880b0c66 0x8e43a68007005e)))) (q (q (q (w 0x440f3875e8023 0x1d3400380230472 0x1d44003800102e2 0x377401b400b8016) (w 0x46000800b01a2 0xc14e838b0559 0x400580d10022 0x11ec1a6803a8003)) (q (w 0x1432f868b0dce 0xd401c40058442 0xb72005c00100be 0x242e4800d017a) (w 0x23d437d400d8002 0x14021804b05ba 0x1611080230472 0x1438182710c25))) (q (q (w 0x1c12f815718f2 0x4005800d0012 0x4605e802c800b 0x160008009000a) (w 0x224c31b80a519e9 0x3400280070bb2 0x1562002c00b0002 0x4601887105e2)) (q (w 0x22002c007000a 0x22005c00117d2 0x604007400d8022 0x3e3c987c70f7a) (w 0x460078cfd0551 0x2f416e80430035 0x40088009000e 0x1c0078c791ae2))))) (q (q (q (w 0xb3a007c0050016 0x3c008c00902a6 0x34741ab400f8002 0x1bfc01584d90776) (w 0x1c6b880010f8e 0x18e414d870c8027 0x184c24f868b09b2 0x545dd8876802b)) (q (w 0x2c00880131ae2 0x40078005000e 0x35c42e483888023 0x8fc20384e28027) (w 0x34009811f0046 0x440058d71001e 0x1600280070002 0x2c4c16282cd0949))) (q (w 0xae40cc899b01b6 0x40c14a8179056e 0x5cc135828b041a 0x40028125017e) (w 0x90006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h16 h28 h31 h44 h48 h55 h56 h59 h60 h67 h95 h97 h112 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4143,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3536⟩,⟨Z404,Z1369,(R u63 (R u48 Z2390 48) 63),Z3759⟩,⟨Z647,(R u98 Z1737 98),(R Z2724 u55 55),Z3904⟩,⟨Z935,(R u98 Z1942 98),(R u63 Z3140 63),Z4022⟩⟩,⟨⟨(R u67 Z175 67),(R u56 Z1191 56),(R (R Z2219 u111 111) u123 123),Z3589⟩,⟨Z498,Z1453,Z2513,Z3801⟩,⟨Z701,(R u67 Z1781 67),(R u126 Z2799 126),Z3929⟩,⟨(R u18 Z983 18),(R (R Z2009 u111 111) u119 119),Z3320,Z4044⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1248,Z2294,Z3635⟩,⟨Z545,(R (R Z1495 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3839⟩,⟨Z751,(R u98 Z1836 98),Z2930,Z3954⟩,⟨Z1039,(R (R Z2058 u112 112) u120 120),Z3399,(R Z4069 u96 96)⟩⟩,⟨⟨Z336,(R u18 Z1308 18),(R u48 Z2330 48),Z3697⟩,⟨Z614,(R u126 Z1545 126),(R u60 (R u56 Z2665 56) 60),Z3872⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,(R u60 Z2969 60),Z3976⟩,⟨(R u18 Z1094 18),(R Z2111 u97 97),Z3465,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4153,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,(R Z1176 u95 95),Z2166,Z3542⟩,⟨(R u1 Z415 1),(R (R Z1389 u95 95) u123 123),(R u63 Z2398 63),Z3763⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2736,Z3910⟩,⟨(R u67 Z949 67),Z1955,(R u128 (R u126 Z3216 126) 128),Z4027⟩⟩,⟨⟨(R u1 Z205 1),(R u56 Z1200 56),Z2258,Z3596⟩,⟨Z512,Z1464,(R (R Z2539 u81 81) u97 97),Z3810⟩,⟨Z705,(R u67 Z1791 67),(R u56 Z2875 56),Z3935⟩,⟨(R u82 Z1000 82),(R u56 Z2014 56),Z3325,Z4051⟩⟩,⟨⟨Z309,Z1262,Z2299,Z3642⟩,⟨(R u67 Z555 67),(R (R Z1499 u95 95) u125 125),Z2636,Z3849⟩,⟨(R Z772 u111 111),(R u98 Z1841 98),(R Z2934 u59 59),Z3961⟩,⟨Z1053,Z2067,Z3420,(R Z4074 u96 96)⟩⟩,⟨⟨Z346,(R u82 Z1323 82),(R u48 Z2344 48),Z3718⟩,⟨Z618,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R Z2699 u120 120) u124 124),Z3882⟩,⟨(R u18 Z894 18),(R (R Z1901 u69 69) u97 97),(R u126 Z3010 126),Z3985⟩,⟨(R u82 Z1109 82),(R (R Z2116 u73 73) u97 97),Z3491,Z4116⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z1180 u95 95) u119 119),(R (R Z2195 u44 44) u59 59),Z3560⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3769⟩,⟨Z677,Z1763,(R (R Z2750 u119 119) u125 125),Z3915⟩,⟨(R u67 Z953 67),(R Z1979 u55 55),(R u126 Z3220 126),Z4034⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1230 u96 96) u120 120),(R (R Z2275 u112 112) u124 124),Z3615⟩,⟨Z519,(R Z1469 u31 31),(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨Z722,(R u34 Z1802 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3944⟩,⟨(R u82 Z1010 82),(R u48 Z2020 48),Z3335,Z4057⟩⟩,⟨⟨Z320,(R (R Z1282 u73 73) u81 81),Z2309,Z3668⟩,⟨(R Z561 u73 73),Z1503,(R Z2644 u123 123),Z3861⟩,⟨(R (R Z776 u95 95) u111 111),Z1856,Z2948,(R Z3966 u96 96)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2077,Z3439,Z4083⟩⟩,⟨⟨Z393,(R u82 Z1332 82),(R u126 Z2363 126),Z3724⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),Z2708,Z3886⟩,⟨(R u82 Z909 82),(R u34 Z1911 34),(R (R u60 (R (R (R Z3094 u28 28) u44 44) u59 59) 60) u64 64),Z3997⟩,⟨(R u82 Z1120 82),(R u34 Z2134 34),Z3498,Z4121⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u56 Z1186 56),Z2205,Z3575⟩,⟨Z472,(R (R Z1443 u96 96) u124 124),Z2488,Z3787⟩,⟨Z681,Z1777,(R Z2778 u62 62),Z3923⟩,⟨(R u67 Z963 67),Z1985,(R (R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63) u64 64),Z4039⟩⟩,⟨⟨Z256,Z1235,Z2283,Z3619⟩,⟨Z528,Z1478,(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1826 98),Z2918,Z3949⟩,⟨Z1023,(R u48 Z2029 48),Z3352,Z4062⟩⟩,⟨⟨(R u67 Z332 67),(R u18 Z1293 18),(R (R Z2325 u111 111) u125 125),Z3683⟩,⟨Z609,(R u126 Z1533 126),(R u60 (R u56 Z2652 56) 60),Z3865⟩,⟨Z814,Z1874,(R (R Z2961 u123 123) u125 125),Z3971⟩,⟨(R u18 Z1081 18),Z2091,Z3460,Z4103⟩⟩,⟨⟨Z400,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u126 Z2375 126),Z3739⟩,⟨Z634,(R u34 Z1723 34),Z2718,Z3900⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1932 98),(R u63 Z3136 63),Z4017⟩,⟨Z1141,(R u98 Z2148 98),Z3517,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4144,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1156,(R u98 Z2158 98),Z3538⟩,⟨Z405,Z1375,(R u63 (R u48 Z2392 48) 63),Z3760⟩,⟨Z648,(R u98 Z1739 98),(R Z2726 u55 55),Z3906⟩,⟨(R Z940 u3 3),(R u98 Z1943 98),(R Z3149 u62 62),Z4023⟩⟩,⟨⟨(R u67 Z176 67),(R u56 Z1192 56),(R (R Z2221 u111 111) u123 123),Z3591⟩,⟨Z504,Z1454,Z2525,Z3803⟩,⟨Z702,(R u67 Z1782 67),(R Z2802 u120 120),Z3930⟩,⟨(R u18 Z986 18),(R (R Z2010 u111 111) u119 119),Z3321,Z4045⟩⟩,⟨⟨Z300,Z1251,Z2295,Z3637⟩,⟨(R u67 Z546 67),(R (R Z1496 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3840⟩,⟨Z752,(R u98 Z1837 98),Z2931,Z3955⟩,⟨Z1044,(R (R Z2063 u112 112) u120 120),Z3412,(R Z4071 u96 96)⟩⟩,⟨⟨(R u67 Z343 67),(R u82 Z1316 82),(R u48 Z2331 48),Z3704⟩,⟨Z615,(R u126 Z1546 126),Z2683,Z3875⟩,⟨(R u18 (R u1 Z836 1) 18),Z1886,(R Z2990 u62 62),Z3978⟩,⟨(R u82 Z1103 82),(R (R Z2112 u73 73) u97 97),Z3467,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4155,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,(R (R Z1177 u95 95) u119 119),Z2170,Z3543⟩,⟨(R u1 Z417 1),(R (R Z1390 u95 95) u123 123),(R u63 Z2399 63),Z3764⟩,⟨(R (R Z666 u69 69) u73 73),Z1746,Z2745,Z3911⟩,⟨Z950,Z1958,(R u128 (R u126 Z3217 126) 128),Z4028⟩⟩,⟨⟨(R u1 Z206 1),(R u56 Z1202 56),(R (R Z2270 u112 112) u124 124),Z3602⟩,⟨Z513,Z1465,(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨Z706,(R u67 Z1792 67),(R u56 Z2878 56),Z3937⟩,⟨(R u82 Z1007 82),(R u48 Z2016 48),Z3327,Z4053⟩⟩,⟨⟨Z310,Z1265,Z2300,Z3644⟩,⟨(R u67 Z556 67),Z1500,(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨(R (R Z773 u95 95) u111 111),Z1850,(R Z2938 u59 59),Z3963⟩,⟨Z1058,Z2068,Z3432,(R Z4076 u96 96)⟩⟩,⟨⟨(R Z350 u69 69),(R u82 Z1325 82),(R Z2354 u62 62),Z3719⟩,⟨Z619,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2700,Z3883⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1903 u69 69) u97 97),(R Z3015 u124 124),(R Z3987 u96 96)⟩,⟨(R u82 Z1113 82),Z2117,Z3493,Z4117⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1181 u95 95) u119 119),(R Z2196 u59 59),Z3561⟩,⟨(R u1 Z424 1),Z1423,(R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64),Z3773⟩,⟨Z678,(R Z1768 u3 3),(R (R Z2752 u119 119) u125 125),Z3918⟩,⟨(R u67 Z960 67),(R Z1982 u55 55),(R u126 Z3221 126),(R Z4035 u96 96)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1232 u96 96) u120 120),Z2276,Z3616⟩,⟨Z522,(R Z1470 u31 31),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨Z723,(R u34 Z1811 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3945⟩,⟨(R u82 Z1011 82),(R u56 Z2021 56),Z3337,Z4058⟩⟩,⟨⟨(R Z322 u3 3),(R (R Z1285 u73 73) u81 81),Z2311,Z3670⟩,⟨Z565,Z1512,(R (R Z2645 u119 119) u123 123),Z3862⟩,⟨Z804,Z1866,Z2958,Z3967⟩,⟨(R (R Z1074 u69 69) u81 81),Z2080,Z3445,Z4091⟩⟩,⟨⟨Z394,(R u82 Z1334 82),Z2364,Z3733⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),Z2709,Z3896⟩,⟨(R u82 Z910 82),(R u34 Z1916 34),(R (R u60 (R (R (R Z3096 u28 28) u44 44) u59 59) 60) u64 64),Z4005⟩,⟨Z1126,(R u34 Z2135 34),Z3500,Z4125⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1187,Z2211,Z3577⟩,⟨(R Z483 u2 2),(R (R Z1445 u96 96) u124 124),Z2499,Z3789⟩,⟨Z690,Z1778,(R u126 Z2787 126),Z3924⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),Z3317,Z4040⟩⟩,⟨⟨Z287,Z1236,Z2284,Z3620⟩,⟨Z531,Z1479,Z2594,Z3833⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1827 98),Z2919,Z3950⟩,⟨Z1027,(R u56 (R u48 Z2031 48) 56),Z3384,(R Z4065 u96 96)⟩⟩,⟨⟨(R u67 Z333 67),(R u18 Z1297 18),(R (R Z2326 u111 111) u125 125),Z3684⟩,⟨Z610,Z1534,(R u56 Z2653 56),Z3866⟩,⟨(R (R Z826 u96 96) u112 112),Z1875,(R (R Z2964 u123 123) u125 125),Z3973⟩,⟨(R u18 Z1083 18),Z2093,Z3462,Z4104⟩⟩,⟨⟨Z401,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2377 u112 112),Z3745⟩,⟨Z637,(R u34 (R Z1729 u2 2) 34),Z2720,Z3901⟩,⟨Z917,(R u98 Z1936 98),(R u63 Z3137 63),Z4018⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3521,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4147,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1158,(R u98 Z2160 98),Z3539⟩,⟨(R u1 Z411 1),Z1381,(R u63 Z2394 63),Z3761⟩,⟨Z654,(R u98 Z1740 98),Z2732,Z3907⟩,⟨(R Z941 u3 3),(R u98 Z1944 98),(R u128 (R u126 Z3214 126) 128),Z4024⟩⟩,⟨⟨(R u67 Z177 67),(R u56 Z1197 56),(R (R Z2222 u111 111) u123 123),Z3593⟩,⟨(R (R Z509 u66 66) u73 73),Z1456,(R (R Z2537 u81 81) u97 97),Z3805⟩,⟨Z703,Z1789,(R u56 Z2871 56),Z3933⟩,⟨(R u82 Z997 82),Z2011,Z3323,Z4047⟩⟩,⟨⟨Z302,Z1256,Z2296,Z3639⟩,⟨(R u67 Z547 67),(R (R Z1497 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨Z755,(R u98 Z1839 98),Z2932,Z3956⟩,⟨Z1048,Z2064,Z3417,(R Z4072 u96 96)⟩⟩,⟨⟨(R u67 Z344 67),(R u82 Z1319 82),(R u48 Z2333 48),Z3706⟩,⟨Z616,(R Z1547 u96 96),(R (R Z2694 u120 120) u124 124),Z3880⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,(R u126 Z2997 126),Z3981⟩,⟨(R u82 Z1107 82),(R (R Z2114 u73 73) u97 97),Z3488,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4159,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R Z1178 u119 119),(R (R Z2191 u44 44) u59 59),Z3553⟩,⟨(R u1 Z420 1),(R Z1391 u123 123),(R u63 Z2401 63),Z3765⟩,⟨(R (R Z669 u69 69) u73 73),Z1751,(R (R Z2747 u119 119) u125 125),Z3912⟩,⟨(R u67 Z951 67),Z1965,(R u128 (R u126 Z3218 126) 128),Z4029⟩⟩,⟨⟨(R u1 Z207 1),Z1211,(R (R Z2272 u112 112) u124 124),Z3613⟩,⟨Z516,Z1466,(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨Z720,Z1799,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3940⟩,⟨(R u82 Z1008 82),(R u56 Z2017 56),Z3328,Z4054⟩⟩,⟨⟨Z314,Z1268,Z2302,Z3651⟩,⟨Z557,Z1501,(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨(R (R Z774 u95 95) u111 111),Z1852,Z2946,Z3964⟩,⟨Z1064,Z2070,Z3434,Z4079⟩⟩,⟨⟨(R Z377 u16 16),(R u82 Z1328 82),(R u126 Z2361 126),Z3721⟩,⟨Z620,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z2705,Z3884⟩,⟨(R u82 Z906 82),Z1905,(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64),Z3993⟩,⟨(R u82 Z1114 82),(R u34 Z2122 34),Z3495,Z4118⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1182,Z2198,Z3572⟩,⟨(R u1 Z426 1),Z1428,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3774⟩,⟨Z679,(R Z1769 u3 3),Z2753,Z3919⟩,⟨Z961,(R Z1983 u55 55),(R u126 (R Z3228 u125 125) 126),Z4036⟩⟩,⟨⟨Z247,(R (R Z1233 u96 96) u120 120),Z2281,Z3617⟩,⟨Z524,(R Z1471 u31 31),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨Z724,(R u34 Z1812 34),Z2912,(R Z3946 u96 96)⟩,⟨(R u82 Z1012 82),(R u56 (R u48 Z2025 48) 56),Z3339,Z4059⟩⟩,⟨⟨(R Z323 u3 3),(R (R Z1286 u73 73) u81 81),Z2320,Z3672⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1514,(R (R Z2646 u119 119) u123 123),Z3863⟩,⟨Z805,Z1867,(R (R Z2959 u123 123) u125 125),Z3969⟩,⟨Z1076,Z2083,Z3449,Z4093⟩⟩,⟨⟨Z397,Z1341,(R u126 Z2365 126),Z3735⟩,⟨Z631,(R u34 (R u1 Z1669 1) 34),Z2710,Z3897⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),(R (R u60 (R (R Z3097 u28 28) u44 44) 60) u64 64),Z4007⟩,⟨Z1129,(R u34 Z2137 34),Z3505,Z4126⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R u56 Z1189 56),(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨(R Z484 u2 2),(R (R Z1446 u96 96) u124 124),Z2511,Z3791⟩,⟨(R Z692 u16 16),(R u67 Z1779 67),(R u126 Z2788 126),(R Z3925 u96 96)⟩,⟨(R u18 Z971 18),(R Z2006 u111 111),Z3318,Z4042⟩⟩,⟨⟨Z288,Z1239,Z2285,Z3632⟩,⟨(R u67 Z543 67),Z1481,Z2598,Z3835⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 Z1828 98),Z2920,Z3951⟩,⟨Z1037,Z2041,Z3385,(R Z4067 u96 96)⟩⟩,⟨⟨Z334,(R u18 Z1305 18),(R (R Z2328 u111 111) u125 125),Z3686⟩,⟨Z612,(R u126 Z1535 126),(R u60 Z2656 60),Z3868⟩,⟨(R (R Z827 u96 96) u112 112),Z1877,Z2965,Z3974⟩,⟨(R u18 Z1087 18),Z2096,Z3463,Z4106⟩⟩,⟨⟨Z402,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 (R u48 Z2385 48) 63),Z3756⟩,⟨Z638,(R u98 Z1735 98),(R Z2721 u55 55),Z3902⟩,⟨Z922,(R u98 Z1937 98),(R u63 Z3138 63),(R Z4019 u96 96)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3524,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4148,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1161,(R u98 Z2163 98),Z3540⟩,⟨(R u1 Z414 1),(R Z1388 u95 95),(R u63 Z2396 63),Z3762⟩,⟨Z660,(R u98 Z1742 98),Z2733,Z3908⟩,⟨Z948,(R u98 Z1948 98),(R u128 (R u126 Z3215 126) 128),Z4026⟩⟩,⟨⟨Z184,Z1199,Z2253,Z3594⟩,⟨(R (R Z510 u66 66) u73 73),Z1457,(R (R Z2538 u81 81) u97 97),Z3806⟩,⟨Z704,(R u67 Z1790 67),(R u56 Z2872 56),Z3934⟩,⟨(R u82 Z998 82),(R u48 Z2013 48),Z3324,(R Z4050 u96 96)⟩⟩,⟨⟨Z308,Z1260,Z2297,Z3641⟩,⟨Z548,(R Z1498 u125 125),(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨Z761,(R u98 Z1840 98),(R Z2933 u59 59),Z3958⟩,⟨Z1051,Z2065,Z3418,(R Z4073 u96 96)⟩⟩,⟨⟨(R u67 Z345 67),(R u82 Z1322 82),(R u48 Z2342 48),Z3716⟩,⟨Z617,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2695 u120 120) u124 124),Z3881⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1900 u69 69) u97 97),(R u126 Z2998 126),Z3983⟩,⟨(R u82 Z1108 82),(R (R Z2115 u73 73) u97 97),Z3489,Z4114⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z1179 u95 95) u119 119),(R (R Z2193 u44 44) u59 59),Z3559⟩,⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),(R u63 Z2402 63),Z3767⟩,⟨Z671,Z1752,(R (R Z2748 u119 119) u125 125),Z3913⟩,⟨Z952,Z1971,(R u128 (R u126 Z3219 126) 128),Z4031⟩⟩,⟨⟨(R u1 Z211 1),Z1214,(R (R Z2274 u112 112) u124 124),Z3614⟩,⟨Z518,Z1467,(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨Z721,(R u34 Z1800 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3943⟩,⟨(R u82 Z1009 82),(R u56 (R u48 Z2019 48) 56),Z3333,Z4055⟩⟩,⟨⟨Z315,Z1274,Z2307,Z3665⟩,⟨(R u67 Z558 67),Z1502,(R Z2643 u119 119),Z3860⟩,⟨(R (R Z775 u95 95) u111 111),Z1854,Z2947,Z3965⟩,⟨(R (R Z1070 u69 69) u81 81),Z2076,Z3437,Z4081⟩⟩,⟨⟨Z381,(R u82 Z1329 82),Z2362,Z3722⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),Z2706,Z3885⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z3995⟩,⟨(R u82 Z1115 82),(R u34 Z2125 34),Z3496,Z4119⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1184,Z2200,Z3574⟩,⟨Z471,(R (R Z1442 u96 96) u124 124),(R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64),Z3784⟩,⟨Z680,(R Z1770 u3 3),(R u56 Z2757 56),Z3922⟩,⟨(R u67 Z962 67),(R Z1984 u55 55),(R u63 Z3239 63),Z4038⟩⟩,⟨⟨Z255,(R (R Z1234 u96 96) u120 120),Z2282,Z3618⟩,⟨Z525,(R Z1473 u31 31),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨Z735,(R u34 Z1815 34),Z2917,Z3947⟩,⟨Z1021,(R u56 (R u48 Z2028 48) 56),Z3341,Z4060⟩⟩,⟨⟨(R u67 Z331 67),Z1288,(R (R Z2323 u111 111) u125 125),Z3680⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1525 u62 62),Z2647,Z3864⟩,⟨Z808,Z1872,(R (R Z2960 u123 123) u125 125),Z3970⟩,⟨(R u18 Z1077 18),Z2089,Z3452,Z4097⟩⟩,⟨⟨Z399,Z1355,(R u126 Z2374 126),Z3738⟩,⟨Z633,(R u34 Z1719 34),Z2717,Z3898⟩,⟨(R u82 Z914 82),Z1929,(R u63 Z3135 63),Z4011⟩,⟨Z1135,(R u98 Z2145 98),Z3506,Z4127⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z1190,(R Z2218 u111 111),Z3579⟩,⟨Z497,Z1447,Z2512,Z3792⟩,⟨Z700,Z1780,Z2789,Z3928⟩,⟨(R u18 Z982 18),(R (R Z2008 u111 111) u119 119),Z3319,Z4043⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1247,Z2286,Z3633⟩,⟨Z544,Z1490,Z2604,Z3837⟩,⟨(R Z750 u31 31),(R u98 Z1829 98),Z2922,Z3953⟩,⟨Z1038,Z2044,Z3397,(R Z4068 u96 96)⟩⟩,⟨⟨Z335,(R u18 Z1306 18),Z2329,Z3688⟩,⟨Z613,(R u126 Z1536 126),(R u60 (R u56 Z2664 56) 60),Z3869⟩,⟨(R (R Z829 u96 96) u112 112),Z1880,(R u60 Z2968 60),Z3975⟩,⟨(R u18 Z1089 18),Z2102,Z3464,Z4107⟩⟩,⟨⟨Z403,(R (R Z1367 u31 31) u59 59),(R u63 (R u48 Z2388 48) 63),Z3758⟩,⟨Z643,(R u98 Z1736 98),(R Z2722 u55 55),(R Z3903 u96 96)⟩,⟨Z924,(R u98 Z1938 98),(R u63 Z3139 63),Z4020⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3525,Z4142⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
