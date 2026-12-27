import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 100065222246416) (lf 90119) (lf 90119)) (lf 58827831877675) (lf 5436448843) (lf 1941613)) (node (node (lf 43433863553039) (lf 133053390143546) (lf 43433863553039) (lf 43433863553039)) (lf 3288670225) (lf 8855446076609906966728) (lf 2039929)) (node (lf 47832446984211) (lf 101167352135846) (lf 53332287234073) (lf 3211559)) (node (lf 6509830173) (lf 175925887434784) (lf 1859683) (lf 3440993))) (node (node (node (lf 11208302727) (lf 123155503644696) (lf 11208302727) (lf 11208302727)) (lf 129205167022219) (lf 15906480269) (lf 62129722695729)) (node (node (lf 82209907429036952849055752) (lf 123159932829786) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 32439284441139) (lf 120410819158163) (lf 1990875)) (node (lf 1253401) (lf 8120639529) (lf 990912328639266970) (lf 3408183)) (node (lf 434221) (lf 12027664488512367419398) (lf 128108608643271) (lf 3391851))) (node (node (node (lf 900812294115631238) (lf 133051376877596) (lf 900812294115631238) (lf 900812294115631238)) (lf 12685025453) (lf 114363102445710) (lf 1085497268139327664)) (node (node (lf 1204243) (lf 133056611369066) (lf 1204243) (lf 1204243)) (lf 133602945163411) (lf 16443416787) (lf 3187075)) (node (lf 50031738724379) (lf 1414163272303001642) (lf 123709890978005) (lf 3522881)) (node (lf 96218610196615) (lf 5436416071) (lf 66528037642281) (lf 3424627))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (lf 97318524477583) (lf 123709085573325) (lf 1099011914909499570)) (node (lf 7748434236364146507923) (lf 16443187381) (lf 118211661586583) (lf 3293463)) (node (lf 1286173) (lf 4094124085) (lf 53332690018385) (lf 3490127)) (node (lf 7046832169) (lf 58829979639883) (lf 1117020816129196200) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (lf 58827831861259) (lf 7315529805) (lf 7315742765)) (node (node (lf 96216999387275) (lf 123159127523406) (lf 96216999387275) (lf 96216999387275)) (lf 97318524526737) (lf 1728595) (lf 66527500640313)) (node (lf 100615582834835) (lf 100617260679318) (lf 1794139) (lf 3309867)) (node (lf 6509830161) (lf 178126521466952) (lf 194621209395299) (lf 3162467))) (node (node (node (lf 13355835527) (lf 133051108442136) (lf 13355835527) (lf 13355835527)) (lf 1053944578930204810) (lf 44535523106831) (lf 1657386792527921200)) (node (node (lf 97317584773263) (lf 133055537627226) (lf 97317584773263) (lf 97317584773263)) (lf 63225878470707) (lf 133605092909203) (lf 1794235)) (node (lf 101715094462601) (lf 136901614297269) (lf 6510321755) (lf 3211577)) (node (lf 1482925) (lf 127007486189767) (lf 127558852821158) (lf 3244397))) (node (node (node (lf 2885804043) (lf 1523770) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 62127843434573) (lf 64329148424243)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 1089973376620322962) (lf 16443416725) (lf 3293443)) (node (lf 10404368996933625331722) (lf 12685107379) (lf 121510733389981) (lf 3227973)) (node (lf 100617059360903) (lf 7047094345) (lf 136905372803303) (lf 3342709))) (node (node (node (lf 86321394720907) (lf 123157516910646) (lf 86321394720907) (lf 86321394720907)) (lf 792729753094504590) (lf 132505178595529) (lf 66528306159669)) (node (lf 117108257235091) (lf 1499191) (lf 14430027926) (lf 3293467)) (node (lf 6936696433977169445004) (lf 499741) (lf 53332287299617) (lf 3359063)) (node (lf 11342766217) (lf 12175328513094859710474) (lf 59930564976683) (lf 3539325)))) (node (node (node (node (lf 1543626759) (lf 136349106503696) (lf 1543626759) (lf 1543626759)) (lf 102816082665643) (lf 14832738507) (lf 132507057873101)) (node (node (lf 113811198713999) (lf 136353267253326) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849681) (lf 63228026216531) (lf 1693419987324829752)) (node (lf 118209782161559) (lf 3825655849) (lf 12765570287955624935450) (lf 3457327)) (node (lf 123705863938193) (lf 14228750536) (lf 16242262243) (lf 3408231))) (node (node (node (lf 7305658333200028598407) (lf 102265050841116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009387) (lf 12322848423588720590862) (lf 132507057856689)) (node (node (lf 114910844559497) (lf 131956428636256) (lf 114910844559497) (lf 114910844559497)) (lf 11289920813158069854226) (lf 1089988771796639890) (lf 7852499005)) (node (lf 720660063086346376) (lf 136901614280857) (lf 6241869853) (lf 3506491)) (node (lf 56628540153895) (lf 127008023109831) (lf 127008761233574) (lf 3408241))) (node (node (node (lf 5033517067) (lf 1835104) (lf 5033517067) (lf 5033517067)) (lf 26941189349415) (lf 53331750412305) (lf 1666395090623021106)) (node (lf 10403094675) (lf 4094107701) (lf 48934106587159) (lf 3482023)) (node (lf 120407060603019) (lf 12550824091) (lf 995415378645057692) (lf 3162439)) (node (lf 819750800968704134) (lf 13490512009) (lf 136904835915945) (lf 3424633))) (node (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 132505178595473) (lf 8121131061)) (node (lf 117108525703317) (lf 1396146674501828630) (lf 53332287348809) (lf 3293473)) (node (lf 8117414155484147122316) (lf 103916332548252) (lf 12986944728738332016672) (lf 3539287)) (node (lf 15637815465) (lf 113813212455051) (lf 1630361895557480490) (lf 3441023)))) (node (node (node (node (lf 4764917767) (lf 102264782405656) (lf 4764917767) (lf 4764917767)) (lf 129204227498123) (lf 15906513101) (lf 131957302050988)) (node (node (lf 927820697673220230) (lf 128657222615126) (lf 927820697673220230) (lf 927820697673220230)) (lf 1080961229026328720) (lf 12470512453668838203410) (lf 16712106168)) (node (lf 963853893275631750) (lf 66524279136281) (lf 14832853195) (lf 3277107)) (node (lf 123156108116112) (lf 56630687948871) (lf 1612345848116297798) (lf 3211625))) (node (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 113813078204559) (lf 132506990739632)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133602945179827) (lf 6241853525) (lf 208914994659388)) (node (lf 828750302635262088) (lf 1116994424494424216) (lf 53332555702301) (lf 3408193)) (node (lf 56628540137479) (lf 963883583378350214) (lf 62129454243881) (lf 3506545))) (node (node (node (lf 13624254603) (lf 1982578) (lf 13624254603) (lf 13624254603)) (lf 1360113478899384334) (lf 62128917192777) (lf 134706483585203)) (node (lf 14161207443) (lf 12148170901) (lf 12617996333166656897094) (lf 3211535)) (node (lf 981870491076804746) (lf 4094124085) (lf 6376087639) (lf 3342667)) (node (lf 3288670247) (lf 1044949476249747592) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 918828891648401546) (lf 123157785346106) (lf 918828891648401546) (lf 918828891648401546)) (lf 7583703087) (lf 132506252353737) (lf 134706483601589)) (node (lf 954862087519248530) (lf 101717107957911) (lf 66526426882073) (lf 3227941)) (node (lf 2214830105) (lf 4094107681) (lf 123709823778976) (lf 3490139)) (node (lf 8560118009301034123400) (lf 129206509461643) (lf 15772442795) (lf 83572547584016))))) (node (node (node (node (node (lf 155659) (lf 102264245534736) (lf 155659) (lf 155659)) (lf 32438747488267) (lf 6241755211) (lf 7584194667)) (node (node (lf 43433863536651) (lf 136351925076026) (lf 43433863536651) (lf 43433863536651)) (lf 7583703081) (lf 8265082710607389065360) (lf 66528306077785)) (node (lf 47832446984199) (lf 101167352135830) (lf 66526963769369) (lf 3309863)) (node (lf 2214797329) (lf 175925887369248) (lf 63229100089443) (lf 3490145))) (node (node (node (lf 13355786375) (lf 126454038577176) (lf 13355786375) (lf 13355786375)) (lf 837765199746654346) (lf 8707854109071898132620) (lf 62129722499121)) (node (node (lf 114908697059469) (lf 126458467762266) (lf 114908697059469) (lf 114908697059469)) (lf 63225610018867) (lf 133604958691475) (lf 1990843)) (node (lf 48932092846089) (lf 8120639513) (lf 1810525) (lf 3424567)) (node (lf 160532187676712) (lf 12027736546106405347334) (lf 128108608643239) (lf 3441003))) (node (node (node (lf 900812294652502150) (lf 136349911810076) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686285) (lf 113813011087502) (lf 1990771)) (node (node (lf 1812127763) (lf 136355146301546) (lf 1812127763) (lf 1812127763)) (lf 837769598330101906) (lf 14295916693) (lf 3195139)) (node (lf 50031738707987) (lf 1414163272303001626) (lf 123709890977997) (lf 3547567)) (node (lf 127005338443943) (lf 5973286983) (lf 13282160193960348811304) (lf 3473779))) (node (node (node (lf 13624369291) (lf 113261912113206) (lf 13624369291) (lf 13624369291)) (lf 96218744414351) (lf 132505178595533) (lf 2007157)) (node (lf 1220629) (lf 12685058197) (lf 14430126278) (lf 3162395)) (node (lf 85837127663781805736280084) (lf 4094124061) (lf 53332555800657) (lf 3244369)) (node (lf 7046897705) (lf 50033081278475) (lf 1117024664621220008) (lf 3441021)))) (node (node (node (node (lf 1204363) (lf 126453501706256) (lf 1204363) (lf 1204363)) (lf 10994520702001000833034) (lf 7315628109) (lf 7584194637)) (node (node (lf 113809185431691) (lf 126457662455886) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849709) (lf 50033618231379) (lf 1693419988130267224)) (node (lf 118207768879251) (lf 1515577) (lf 51133398278171) (lf 3359023)) (node (lf 10625756950164750401552) (lf 1679561) (lf 133606435250403) (lf 3309923))) (node (node (node (lf 11208417415) (lf 136349643374616) (lf 11208417415) (lf 11208417415)) (lf 1053944579064422538) (lf 43435743043599) (lf 1657386792527724592)) (node (node (lf 97316510998665) (lf 136354072559706) (lf 97316510998665) (lf 97316510998665)) (lf 63225610002451) (lf 133605361344659) (lf 133056612221114)) (node (lf 101715094446217) (lf 101717107875993) (lf 53332555816989) (lf 3359035)) (node (lf 12081004712) (lf 113812943986823) (lf 1044962122311188646) (lf 3309933))) (node (node (node (lf 5033287691) (lf 1687630) (lf 5033287691) (lf 5033287691)) (lf 15906218125) (lf 53331750412361) (lf 1666395641519816786)) (node (lf 5570256915) (lf 1482805) (lf 1098999269653364884) (lf 3326211)) (node (lf 102814874558611) (lf 12685107371) (lf 123709890928797) (lf 3260741)) (node (lf 127005875364007) (lf 7047159881) (lf 132506789404873) (lf 3252619))) (node (node (node (lf 95117487743115) (lf 126456051843126) (lf 95117487743115) (lf 95117487743115)) (lf 96768768688270) (lf 114912858284177) (lf 7852679253)) (node (lf 99516339626131) (lf 31339772796967) (lf 118211594469526) (lf 3490077)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 12986944728738600517712) (lf 3408215)) (node (lf 15637749927) (lf 12175328519691929477130) (lf 1630362445917470794) (lf 3359103)))) (node (node (node (node (lf 2617368583) (lf 85772107743256) (lf 2617368583) (lf 2617368583)) (lf 96218878664843) (lf 15906480331) (lf 132507057873069)) (node (node (lf 113811198697611) (lf 119861129461846) (lf 113811198697611) (lf 113811198697611)) (lf 132503030833297) (lf 50033618214931) (lf 136905641238713)) (node (lf 118209782145171) (lf 3825655833) (lf 12765570287405265141786) (lf 3522863)) (node (lf 123705863905425) (lf 1630279) (lf 1892455) (lf 3424615))) (node (node (node (lf 84122371432583) (lf 113260167282716) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 12322848423038629232654) (lf 132507057660081)) (node (node (lf 114910844690577) (lf 133055940280416) (lf 114910844690577) (lf 114910844690577)) (lf 11289920815357093109778) (lf 1089990970819895442) (lf 7315628093)) (node (lf 828750302635278484) (lf 136901614182553) (lf 6510321749) (lf 3522875)) (node (lf 30239724199943) (lf 118211393151111) (lf 1908841) (lf 3441009))) (node (node (node (lf 9597722763) (lf 1884262) (lf 9597722763) (lf 9597722763)) (lf 26941189349391) (lf 62127843434513) (lf 16443662563)) (node (lf 12013707411) (lf 7852204085) (lf 52232775721031) (lf 3514795)) (node (lf 120409073885339) (lf 12550758555) (lf 6510338139) (lf 3211591)) (node (lf 1035923583082487942) (lf 15638077641) (lf 136905372803273) (lf 3449251))) (node (node (node (lf 112710479126669) (lf 113262180548666) (lf 112710479126669) (lf 112710479126669)) (lf 3288719405) (lf 132506252353741) (lf 13724918087124272185396)) (node (lf 117110136316053) (lf 1396146674501730326) (lf 66526963769431) (lf 3326241)) (node (lf 8117414157133615890572) (lf 103916332482716) (lf 12986944727638820388896) (lf 3211609)) (node (lf 12416524425) (lf 120410282221707) (lf 15906726059) (lf 3473791)))) (node (node (node (node (lf 4765048839) (lf 113259898847256) (lf 4765048839) (lf 4765048839)) (lf 102816082649227) (lf 14027432077) (lf 130307833036972)) (node (node (lf 927837190347636870) (lf 131955757547606) (lf 927837190347636870) (lf 927837190347636870)) (lf 1080961229026295952) (lf 120410953392339) (lf 136905574121656)) (node (lf 963870386017198226) (lf 3825639449) (lf 14698569931) (lf 3309875)) (node (lf 123156108083344) (lf 47834057990151) (lf 1612345848116297766) (lf 3309929))) (node (node (node (lf 110511187435657) (lf 126454307012636) (lf 110511187435657) (lf 110511187435657)) (lf 11879686315) (lf 114363102478534) (lf 1085497268139327664)) (node (node (lf 7674638256168252850316) (lf 133056342933606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 102816485367955) (lf 7852466261) (lf 208914457788476)) (node (lf 1269787) (lf 1531963) (lf 6510321693) (lf 3440961)) (node (lf 10847144907794660253702) (lf 1035941177416278150) (lf 66527500755017) (lf 3539313))) (node (node (node (lf 10403045515) (lf 2031736) (lf 10403045515) (lf 10403045515)) (lf 1360112928808026126) (lf 53331750363153) (lf 16309313715)) (node (lf 12013756563) (lf 16443154611) (lf 12617996333166656897046) (lf 3490065)) (node (lf 981886983818403986) (lf 4094124077) (lf 6376087631) (lf 3359055)) (node (lf 3825541159) (lf 1663051) (lf 1117024664621465800) (lf 3219847))) (node (node (node (lf 918828892453707914) (lf 126456320278586) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688721) (lf 123709085524113) (lf 136905641074869)) (node (lf 1237015) (lf 101717107859607) (lf 66526963769429) (lf 3309861)) (node (lf 53328528777241) (lf 4094042145) (lf 15101296800) (lf 3318163)) (node (lf 1400875) (lf 1053955576194228362) (lf 129207851638955) (lf 85771570872336))))) (node (node (node (node (node (lf 141838208024582) (lf 117657408552976) (lf 141838208024582) (lf 141838208024582)) (lf 58827831894059) (lf 7315497035) (lf 62129722712109)) (node (node (lf 43433863536647) (lf 117661569302606) (lf 43433863536647) (lf 43433863536647)) (lf 7583703057) (lf 8855378520966094717072) (lf 66528306077753)) (node (lf 10256632912558071889926) (lf 828762948696850582) (lf 66526426767385) (lf 3162411)) (node (lf 53328528744465) (lf 175925618933792) (lf 194620672491619) (lf 3514795))) (node (node (node (lf 10134610055) (lf 128653061865496) (lf 10134610055) (lf 10134610055)) (lf 1053944579064430763) (lf 1695823) (lf 62129454063665)) (node (node (lf 88520417992841) (lf 128657491050586) (lf 88520417992841) (lf 88520417992841)) (lf 63225878454323) (lf 133605361377491) (lf 1925339)) (node (lf 84122774184073) (lf 94300641405253634983526424) (lf 53332555817045) (lf 3473719)) (node (lf 1417385) (lf 12027736550504451858438) (lf 128108608413863) (lf 3457387))) (node (node (node (lf 1138699) (lf 1425454) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 1712209) (lf 64329148555347)) (node (node (lf 3422740499) (lf 133057014022256) (lf 3422740499) (lf 3422740499)) (lf 1089971177462849682) (lf 16443482325) (lf 3227907)) (node (lf 50031738707979) (lf 1414163272302936090) (lf 123709890977949) (lf 3178821)) (node (lf 100616656707719) (lf 7047028807) (lf 13282196222757367775272) (lf 3539315))) (node (node (node (lf 13624500363) (lf 117659958689846) (lf 13624500363) (lf 13624500363)) (lf 792729753094504590) (lf 114912858316945) (lf 8121131123)) (node (lf 86321931657363) (lf 16443220149) (lf 118211594469526) (lf 3244315)) (node (lf 121506572181645) (lf 499765) (lf 53332555800609) (lf 3162451)) (node (lf 11879653543) (lf 58829174300683) (lf 1925227) (lf 3473789)))) (node (node (node (node (lf 9799024774) (lf 128652524994576) (lf 9799024774) (lf 9799024774)) (lf 10994736874783114616842) (lf 6241755149) (lf 7584194605)) (node (node (lf 96216999387271) (lf 128656685744206) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 63227757764691) (lf 1693419988130267192)) (node (lf 100615582834823) (lf 3825655861) (lf 12765570287955625001034) (lf 3408175)) (node (lf 88521223381137) (lf 1745097) (lf 15705358563) (lf 3342691))) (node (node (node (lf 13355901063) (lf 1277980) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 12322848423588720623686) (lf 1657386792259289136)) (node (node (lf 114910844559501) (lf 126458870415456) (lf 114910844559501) (lf 114910844559501)) (lf 63225878437907) (lf 1089990970954121427) (lf 7852630109)) (node (lf 101715631349897) (lf 136901614297257) (lf 6241869909) (lf 3391803)) (node (lf 1368103) (lf 127008023060679) (lf 1044962122311188646) (lf 3285391))) (node (node (node (lf 2885902347) (lf 1753174) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 62127843434569) (lf 1666395641519816754)) (node (lf 5570453523) (lf 3825639475) (lf 1761367) (lf 3350935)) (node (lf 120407060603027) (lf 12685107355) (lf 123709890863261) (lf 3293509)) (node (lf 127005338427527) (lf 14027399367) (lf 132506789404841) (lf 3375481))) (node (node (node (lf 112709673787531) (lf 128655075131446) (lf 112709673787531) (lf 112709673787531)) (lf 96768768655502) (lf 132506252353743) (lf 7852679221)) (node (lf 117108525670547) (lf 31339772796951) (lf 53332287348821) (lf 3178785)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 12986944728738600517664) (lf 3424599)) (node (lf 12416589993) (lf 120410416455883) (lf 1630362445917470762) (lf 3383707)))) (node (node (node (node (lf 4764852231) (lf 1245208) (lf 4764852231) (lf 4764852231)) (lf 129204361732267) (lf 13758980237) (lf 132507057627309)) (node (node (lf 113811198697607) (lf 123159664394326) (lf 113811198697607) (lf 113811198697607)) (lf 132503030800529) (lf 63227757748243) (lf 16712106216)) (node (lf 118209782145159) (lf 8120639543) (lf 121510733439179) (lf 3211569)) (node (lf 88521156264080) (lf 47834058006599) (lf 57731273482279) (lf 3457383))) (node (node (node (lf 110510650499207) (lf 117658213859356) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 114912858300615) (lf 132506789224625)) (node (node (lf 6493974569610265067656) (lf 136354475212896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 102816619602099) (lf 1089990970954113170) (lf 208914994790492)) (node (lf 828746454143238280) (lf 833265998702641304) (lf 53332555767837) (lf 3350935)) (node (lf 56628540203047) (lf 127007486173319) (lf 66528037642343) (lf 3457393))) (node (node (node (lf 10403029131) (lf 1917034) (lf 10403029131) (lf 10403029131)) (lf 1360113478899417126) (lf 62128917192781) (lf 16443662515)) (node (lf 10403111059) (lf 12416622771) (lf 48934106488855) (lf 3547567)) (node (lf 120409073868947) (lf 846779546229620890) (lf 6510338135) (lf 3342663)) (node (lf 1035927981128999046) (lf 14027399305) (lf 136905372803241) (lf 3473785))) (node (node (node (lf 112711552868493) (lf 117660227125306) (lf 112711552868493) (lf 112711552868493)) (lf 3288719401) (lf 123709085556881) (lf 136905641320661)) (node (lf 117110136348821) (lf 1396146124410372118) (lf 53332287348761) (lf 3178789)) (node (lf 1318945) (lf 103915929829532) (lf 123709890896033) (lf 3359067)) (node (lf 15637881001) (lf 129207314800843) (lf 130307900137643) (lf 3506559)))) (node (node (node (node (lf 9597689991) (lf 117657945423896) (lf 9597689991) (lf 9597689991)) (lf 129205167055019) (lf 15906611405) (lf 131957301805228)) (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 1080961228892078224) (lf 133605092925651) (lf 16712007864)) (node (lf 963870386017198214) (lf 8120639541) (lf 14698569883) (lf 3326259)) (node (lf 368681) (lf 56630151012359) (lf 1612345848116068390) (lf 3342697))) (node (node (node (lf 110512261177481) (lf 128653330300956) (lf 110512261177481) (lf 110512261177481)) (lf 12684992683) (lf 936862535504150670) (lf 132506990543024)) (node (node (lf 7674638256168252850312) (lf 136354877866086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 102816619585683) (lf 7852499029) (lf 3129438)) (node (lf 32437539397651) (lf 33539064487979) (lf 6241820701) (lf 3473729)) (node (lf 10847144912192706764806) (lf 1035945575462789254) (lf 66527500754985) (lf 3359091))) (node (node (node (lf 11476787339) (lf 131953073193006) (lf 11476787339) (lf 11476787339)) (lf 97318524510375) (lf 62128917192721) (lf 16309182643)) (node (lf 14161240211) (lf 12685090997) (lf 12617996333166656798742) (lf 3211543)) (node (lf 981886983818403978) (lf 4094124061) (lf 6376054863) (lf 3408207)) (node (lf 7046766631) (lf 50033081294923) (lf 1117024664621465768) (lf 3375485))) (node (node (node (lf 918828892453732493) (lf 128655343566906) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288702993) (lf 132505178546321) (lf 136355885498580)) (node (lf 47830433718279) (lf 100617327796375) (lf 53332287332377) (lf 3326245)) (node (lf 2214830097) (lf 3825606689) (lf 123709823778976) (lf 3375457)) (node (lf 32438747504683) (lf 1053962173263995018) (lf 15772246187) (lf 1179664))))) (node (node (node (node (node (lf 1138823) (lf 119856431841296) (lf 1138823) (lf 1138823)) (lf 58827026554891) (lf 6241787981) (lf 7315742797)) (node (node (lf 9961593089371192508422) (lf 119860592590926) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 91882494582086001678942224) (lf 8855446076609772716176) (lf 66528305946681)) (node (lf 10256777027746147745798) (lf 101167352037526) (lf 103972048106303450790821912) (lf 3244331)) (node (lf 6509830169) (lf 630857) (lf 194621209362531) (lf 3539297))) (node (node (node (lf 11208351879) (lf 131951596797976) (lf 11208351879) (lf 11208351879)) (lf 1053937981860438154) (lf 44535523139655) (lf 1657386792527921232)) (node (node (lf 97316511015049) (lf 131956025983066) (lf 97316511015049) (lf 97316511015049)) (lf 32439284424723) (lf 120410953375891) (lf 1925307)) (node (lf 101715631349911) (lf 101717107974297) (lf 53332555817037) (lf 3522871)) (node (lf 1482921) (lf 118211393167559) (lf 127558852821190) (lf 3539307))) (node (node (node (lf 1812062219) (lf 1490998) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 53331750412365) (lf 64329148555315)) (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 1089973376486105234) (lf 14832803989) (lf 3260675)) (node (lf 10404224881745549475850) (lf 1414162721943142426) (lf 121510733455517) (lf 3195205)) (node (lf 127005875314855) (lf 5973352521) (lf 13282196226605859799080) (lf 3309941))) (node (node (node (lf 7453250302387237781643) (lf 119858981978166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96768768688294) (lf 123709085573321) (lf 66528306159701)) (node (lf 99516071190675) (lf 9002857885867424759956) (lf 14430126230) (lf 3277083)) (node (lf 121508719730837) (lf 499757) (lf 53332555735073) (lf 3293523)) (node (lf 12416524455) (lf 58829979607051) (lf 59930565173323) (lf 3506557)))) (node (node (node (node (lf 1105927) (lf 131951059927056) (lf 1105927) (lf 1105927)) (lf 10994736881380184383498) (lf 14027432139) (lf 13429734148749316948012)) (node (node (lf 113809185431687) (lf 133054732320846) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849705) (lf 63228026200147) (lf 1693419988130136120)) (node (lf 118207768879239) (lf 66524279136309) (lf 12765570287955625000986) (lf 3440943)) (node (lf 123705863938201) (lf 1745101) (lf 16242229475) (lf 3359079))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 12322848423588720623630) (lf 132507057856721)) (node (node (lf 114909770817673) (lf 128657893703776) (lf 114909770817673) (lf 114909770817673)) (lf 11289668611578937106450) (lf 981902380739747986) (lf 7852630077)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 6241869901) (lf 3473723)) (node (lf 56628003282983) (lf 118210990497927) (lf 127558852591782) (lf 3375473))) (node (node (node (lf 5033385995) (lf 1785946) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 62128917192783) (lf 1666395641519685682)) (node (lf 10134659219) (lf 7852171315) (lf 52232775721043) (lf 3449251)) (node (lf 102814874558603) (lf 12550824107) (lf 1008927827197329612) (lf 3342661)) (node (lf 127005875298439) (lf 15638012103) (lf 136904835915977) (lf 3408249))) (node (node (node (lf 95118293049483) (lf 131953610063926) (lf 95118293049483) (lf 95118293049483)) (lf 96218677297294) (lf 123709085573265) (lf 8121131093)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 66526426882133) (lf 3244321)) (node (lf 8117414157133615939724) (lf 103916332548268) (lf 12986944728738600452128) (lf 3490135)) (node (lf 11879653513) (lf 129206509478091) (lf 1630362445917274154) (lf 3408255)))) (node (node (node (node (lf 2617434119) (lf 100065759117336) (lf 2617434119) (lf 2617434119)) (lf 102815948431499) (lf 14832771277) (lf 131957302051020)) (node (node (lf 783705509597364358) (lf 126458199326806) (lf 783705509597364358) (lf 783705509597364358)) (lf 1080961229026328744) (lf 63228026183699) (lf 136905574121656)) (node (lf 819738705199775878) (lf 66524279136297) (lf 14832853203) (lf 3162419)) (node (lf 123156108116120) (lf 56630687899719) (lf 57731273252903) (lf 3539303))) (node (node (node (lf 110511187370119) (lf 119857237147676) (lf 110511187370119) (lf 110511187370119)) (lf 7315267629) (lf 114912858267791) (lf 132506990739664)) (node (node (lf 7674566190327676371080) (lf 128658296356966) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 100617462112403) (lf 6241820755) (lf 208914994790460)) (node (lf 828750302635278472) (lf 1116994424628740264) (lf 6510321741) (lf 3375425)) (node (lf 56628003266567) (lf 127008023044231) (lf 62129454243913) (lf 3482023))) (node (node (node (lf 11476770955) (lf 1966192) (lf 11476770955) (lf 11476770955)) (lf 1360113478899417102) (lf 53331750395921) (lf 134706483716307)) (node (lf 12013723795) (lf 12685058227) (lf 52232641470535) (lf 3383707)) (node (lf 120409073868939) (lf 1548349) (lf 6510338127) (lf 3162443)) (node (lf 1035927981531652230) (lf 15638012041) (lf 132506789159081) (lf 3539321))) (node (node (node (lf 918820095555379338) (lf 119859250413626) (lf 918820095555379338) (lf 918820095555379338)) (lf 3288719377) (lf 132505178579089) (lf 136905641320629)) (node (lf 954862087250813074) (lf 101717107957927) (lf 66526426882121) (lf 3195173)) (node (lf 18143888220177) (lf 4094107697) (lf 15101296848) (lf 3391835)) (node (lf 15637749897) (lf 120410416439435) (lf 15772442827) (lf 3539327)))) (node (node (node (node (lf 10134560903) (lf 119856968712216) (lf 10134560903) (lf 10134560903)) (lf 129204361715851) (lf 14832738445) (lf 1974385)) (node (node (lf 44533509398543) (lf 136353804124246) (lf 44533509398543) (lf 44533509398543)) (lf 1466419) (lf 118211795902611) (lf 1990891)) (node (lf 963870385950048390) (lf 3825541145) (lf 14698504347) (lf 3359031)) (node (lf 434217) (lf 56630687883271) (lf 1612345298024710182) (lf 3359083))) (node (node (node (lf 756688309946753158) (lf 131951865233436) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906218155) (lf 114363102478478) (lf 132506722107568)) (node (node (lf 7674638256168252833928) (lf 131957099724906) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 133603213631667) (lf 14832804051) (lf 3162371)) (node (lf 32437539397643) (lf 32439015923739) (lf 6241755165) (lf 3506497)) (node (lf 100617059377319) (lf 1646665) (lf 66528037642313) (lf 3391859))) (node (node (node (lf 13624270987) (lf 136351119769646) (lf 13624270987) (lf 13624270987)) (lf 97318524510351) (lf 101553310987325458780586000) (lf 133605898215603)) (node (lf 14161436819) (lf 12416622741) (lf 12617996332616565440534) (lf 3277079)) (node (lf 981886983751221386) (lf 499771) (lf 1843297) (lf 3457359)) (node (lf 3825606697) (lf 58829174317131) (lf 1080992019110232232) (lf 3391869))) (node (node (node (lf 1171471) (lf 131953878499386) (lf 1171471) (lf 1171471)) (lf 7583703085) (lf 132506252353681) (lf 134706416484532)) (node (lf 47832447000599) (lf 828762948696850582) (lf 66526963769417) (lf 3162407)) (node (lf 53328528777233) (lf 175925887434800) (lf 15101198496) (lf 3408225)) (node (lf 58827026571307) (lf 1679437) (lf 1062978719843958954) (lf 95667175669776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ffa465c4a509c5 0x10b23ffc28504f2 0x10fa466c44f0aae 0x1662467c443079a) (w 0x1fb43c748d18726 0x1c3e3e9870e91a7 0x16d445a48d58f26 0x140c41148d7915a)) (q (w 0x1cda46dc5b511b3 0x140c41348dd8fda 0x25a46fc8c71162 0x119421f48e180ba) (w 0x1b543a048e38122 0x22b2472c3850e83 0x1f4246cc8bd11b2 0x23a639d88e78fa6))) (q (q (w 0x169a475c3850d1a 0x1fb438548ed8b16 0x1e063e9878091df 0x16d434547d18fa2) (w 0x23ce3fa86bc91e3 0x1fac35e48f58da6 0x23e63e688f78dae 0x1faa47dc7ed0f99)) (q (w 0x23f635e877d0fda 0x234c3e648ff8ae2 0x24062da88f10b32 0x1ff2395c7ed0e55) (w 0x1bea481c85708ba 0xe240d1874d0ef6 0x241e47c868e920b 0x167c484c6d10f29)))) (q (q (q (w 0x24360f383029217 0x1a32487c8f911e1 0x237438549118f9a 0x23ee47d871e8e17) (w 0x1102489c1eb0bc5 0x1fb43d74915804a 0x18b448cc7eb122f 0xff248dc5b50d7a)) (q (w 0x11ac1c8491d8716 0xb04181491f88ca 0xfc41c849218212 0x1b6e3c286da9247) (w 0x952492c21d04dd 0x9e41c24927836a 0x1af436a87f69253 0x211410e88489257))) (q (q (w 0x24be08784e8925b 0x24c64288553109d 0x2124499c20504ad 0x18b249bc845126b) (w 0x1f6438b49398d12 0x68c15886f50e2f 0x24f618a82ee9277 0x24fe1e785a50bc1)) (q (w 0x250623183f10875 0x13a24a1c35f06fd 0x245c3c74945879a 0xe424a3c6270f1f) (w 0x25261e683bb08c6 0x1cda161c2d50585 0x1f2c3a4494b8e56 0x253e0e585a8929b))))) (q (q (q (q (w 0x15fa4a8c5c90d39 0x1b5c3ee495388da 0x255e3c2878292ab 0x256e2b789598e7e) (w 0x15fa4aec7b70ebd 0x1e143b0495f88f2 0x1b3e36787228ec3 0x25863ef87e10e71)) (q (w 0x156442749638706 0x5340a8800c92cb 0x1dd63f6877492cf 0x1b4c39849698efa) (w 0x25ae3f0872c8da7 0x21da369c6d30ef1 0x53c006496d92ce 0x25b64b6896f8296))) (q (q (w 0xe424b8c7750fb9 0xec421d497388ce 0x25ce2a1897292eb 0x1c9a3f8c7f10d79) (w 0x1b44388492b9256 0x574005815a92ef 0x576230839082b7 0x25e6425855d1099)) (q (w 0x1a3a38fc7ed0e3d 0x1c7c39b497b91d2 0x25fe3e9876c92fb 0x1f343b4c7ed0ed1) (w 0x18b436a87ba9303 0x1c443db87f29307 0x261612c87118d7a 0xc224c3c6d50e25)))) (q (q (q (w 0x13cc43849898396 0x1df2432c86910ca 0x1f843ef498b8ed2 0x21a418a88b4931b) (w 0x1ca43ed86f690d3 0xcbc181498f8346 0x264e3a283889323 0x1b360d186cd0df9)) (q (w 0xe0a37ec55510a1 0x129c273499592b2 0x1d6e3f6875a932f 0x1dac3bbc7e10eed) (w 0x2164248884e8ed7 0x266e04984409333 0x3e2387c70f0e45 0x59e17184c702ce))) (q (q (w 0x110421d805f012d 0x150c0ad806685c7 0x259442647238822 0x26760e585ae92cb) (w 0x1944cfc1cb04dd 0x24c220843f077a 0xe0c46e87ea9343 0x23761b487eb8d7a)) (q (w 0x266635486a31331 0x99a4d1c3691079 0x11b4145863d047e 0x269e2da859c934b) (w 0x21324c7c98f0649 0x160c42a46fd8dfa 0x22ba4d5c8591353 0xb6407c49ad8b06)))))) (q (q (q (q (q (w 0x26c610d826a935f 0x252431f49b38126 0x26de24f84e6936b 0x18f431c83d30bc1) (w 0xb6c32a82c69373 0x1fd63c287f48cab 0x26ee08482bd0605 0x22824dec6d10f69)) (q (w 0x18724dfc8390a62 0xe3c24349c18832 0x1fb43cf49c3871a 0x11024e3c7cd138b) (w 0x8141a249c9876a 0x9dc1c249cb86c6 0x1f063e987c0939b 0x1104221840f07f9))) (q (q (w 0x15c02e80b4939f 0x18a448b879e93a3 0x1fb63f687bc8f3f 0x25841c049178e6e) (w 0xda44eac6b913a7 0x27660c0853b13af 0x17ac4edc9c50fb9 0x277e3f687ae93bb)) (q (w 0x1c863df87e10e41 0x1ae44aac9550f79 0x278615483630c9a 0x1a424f1c1f507b1) (w 0x26343e749e58f9a 0x1afa4f3c68d0d6a 0x1437a89e98fb2 0x7fc10389eb8346)))) (q (q (q (w 0x27be332885a93db 0x18f24f8c7e10f7d 0x81412d49f384e2 0x1efc3f0879093eb) (w 0x27de18a88c28f7f 0xd7c12b870b0705 0x1afc00249f984ee 0xf341de46bf8d82)) (q (w 0x15ce28185728d83 0x11024fdc98d0f61 0x199432749fd805a 0x110c360843e93ff) (w 0x280611d82288d83 0x280e18983151055 0x217e441820510bd 0x1cca502c4690721))) (q (q (w 0x199435c46d58daa 0x14ec1b186b88e67 0x28260da859e940f 0x1c92505c72b0fb9) (w 0xfd42214a0d8da2 0x284618a8384941f 0x18b24f2c5b513c9 0x1cf2509c45d04f6)) (q (w 0x155c42546d18da2 0x24c41fa8a1590a2 0x1b4636887b4942f 0x25f417847b5870a) (w 0x16cc1ec4a198702 0x1e963db87a49437 0x9041354a1d8e5e 0x7941354a1f847a))))) (q (q (q (q (w 0x1e5650687949443 0x17ba506c2a90685 0x28741a24a23840a 0x1e82512c2050bde) (w 0x28742f647a18fc2 0x13042584a1d868a 0x28a62348440944f 0x1d92515c6d50681)) (q (w 0x16623b2c7450fb2 0x1f643ab4a2d8b66 0x25ce2a089728eaf 0x15da517c57b0afe) (w 0x9dc4074a3188da 0x93c13c880f90ba 0x203e3ff880e90bb 0xc0a519c6030d75))) (q (q (w 0xe9c2744a35853e 0x15dc21a84e8946f 0x28dc2738391097e 0x28ee01384409473) (w 0x1e4a51ec6030c55 0x24340e947938fa6 0x24361d884428fa7 0xe4251fc05b087d)) (q (w 0xbc21e4a418a86 0xe9c21d4a43804e 0x291e0d4829c948b 0x18dc31e81f10bc1) (w 0x292e1d984ea9493 0x1c3e179870f04a9 0xc22526c60113e5 0x69419c4a4f853e)))) (q (q (q (w 0x1b5c3de864a94a3 0x12fc1c846d78b06 0x1a74170867e8f7b 0x15045204a538d2a) (w 0xa6c0d282989483 0x16743ca82f28533 0x16cc33186948537 0x1a640fa85de94ab)) (q (w 0x1e3c2ce4a578d2a 0x277435d478f8c5a 0x29663d285ee93bb 0x95a0aec46702b9) (w 0x11b421d4a5b92ee 0x1c4e4c1871294bb 0xc224c1c1e703a5 0x27a43a247d38fa6))) (q (q (w 0x27aa3a2c389000a 0x15ea4f4c2a1054e 0xe4252fc4e7097e 0x81450e4a6188f2) (w 0x15fc20b857a94c7 0xf601e839094cb 0x1ee24cac9950ad9 0xfd421d47b98f0a)) (q (w 0x1a540fa869894cf 0x9c4135880e94d3 0x29b615b830294d7 0x15b2537c665120d) (w 0x1ddc3f74a7191fa 0x29d635e850d14e7 0x1d1253bc5530a52 0x16ba1eec3dd07c6))))))) (q (q (q (q (q (q (w 0xe021f1c3d3079a 0x25ec1c04a7986d2 0x15ec0c8848492f7 0x29ee1c7838d0aee) (w 0x194253ec41d0c35 0x132a53fc5f1067e 0x180c2f544cb89c2 0x8c1e880429503)) (q (w 0x18fa542c1f31507 0x25343b14a878b92 0x1d1222fc45f0712 0x18fa249c4930916) (w 0x1a443b1c2710b66 0x29824a6c323070a 0x91453e4a6188e6 0x6aa544c63f0c6e))) (q (q (w 0x70c0068a8b8426 0x1a7c2594a8d839a 0xec42754a8f8d4a 0x2a4e29485109523) (w 0x28fa510ca2104dd 0x1fbc35e4a3f80c6 0x143c4b4856c8fdf 0x23d647a8778952b)) (q (w 0xfa436587350eb1 0x1ee43c14759800a 0x16dc22c86268f07 0x24ae49582f08f73) (w 0x1edc3f9c7f30d79 0x1ede219875f8ebe 0x1db63b687810ad9 0x16a23c0c06900cd)))) (q (q (q (w 0x15c254bc1c70b9a 0x7940e94a998896 0x1af43fa876e9537 0x2a7629d8a708feb) (w 0x1f7c3f0c7e10fdd 0xc1a54fc6b50fbf 0x29c2550c1c50656 0x1d3c1c44aa38a52)) (q (w 0x2a964b086ba8e9f 0x1dba4a3c9470b31 0x1b543fb476f8f0a 0x1c9a1a3c6bd068e) (w 0xb427347278e86 0xa421d474389c6 0xc2c3464aa7887e 0xecc01284429553))) (q (q (w 0xd8c1a14a4b9496 0x2ab601684429557 0xbd2557c46d154d 0xeec2714ab18e4e) (w 0x2a9c1de4ab38e86 0x113c3154ab58876 0xc0c01581d2956f 0x10642bb4ab98602)) (q (w 0x246435e4abb883a 0x2af62da85989233 0x17442d481e70d39 0x2b060e385a8957f) (w 0x1ad23a4c7490711 0xee2561c62713f6 0x169c562c5a9005e 0x2b261da85b0958f))))) (q (q (q (q (w 0x244e2d389130b61 0xd14396c7e10e59 0x2b2e2e486948fc3 0x2ad2566c033016d) (w 0x2b3e1c8815d07de 0x15aa568c1eb0bbd 0xe224c5c4dd1316 0x1d941c4474d8e9a)) (q (w 0x1de63c287788ecb 0xe02396c72d0685 0x23f42b74ad391d2 0x2b563af842c91fb) (w 0x29ce35e8a730a1d 0x233256bc3990859 0xec427148cd8732 0x2b6e2e4863695b3))) (q (q (w 0x2b76181802b0601 0x26da4d7c0d3135d 0x4345504adf8216 0x2a4e2a98a929543) (w 0x1c8a53dc54b14f5 0x154c55147238a9a 0x262e2aa898a95c3 0x1254ac5531529)) (q (w 0x1b2c00246c98d92 0x1b0e36180048d97 0x12362c6c50009 0x1bd40d140058d8e) (w 0x1bd637b81a28d8f 0x68a37bc6f90345 0x1d1c1c441a38df6 0xe263a583888df3)))) (q (q (q (w 0x1baa35ec7f70d79 0x1f643c446eb8f0a 0x1d1e3ec87508df7 0x1bfa371c7d90dc5) (w 0x1f6438246ff8fb2 0x1b0e3ed86c28e0b 0x1be237ac7db0de9 0x1f2c36246f98fb6)) (q (w 0x1bde3e586f68d8b 0x123a4c7cb0e91 0x1eb41c440058f5a 0x1b863bd86e08713) (w 0x1bc2374c77b0dd1 0x1dec3b346f18ef6 0x1b263bd86c88e97 0x1bca3a6c77b0e99))) (q (q (w 0x1cd438e46f38e6a 0x1b2e39a86ca8e3b 0x1c8a39ac1eb127d 0x1c4d04723883e) (w 0x13dc277874c8ea3 0x1dee1c9843a8ecf 0x18fa3c2c3e115ad 0x186c12281a50bc2)) (q (w 0x2aaa3d6ca490f13 0xddc34647cb8282 0x26343e686290d6e 0x1fcc3f788f7137a) (w 0x1f6e01081d28fb3 0x18f23fbc35d0701 0xf1c482493f883a 0x16ec2de89049343)))))) (q (q (q (q (q (w 0x2b5e4c183089557 0x2b8e00480d90fa5 0x18aa572c8f70e6d 0x1b443154ae79232) (w 0x2bae1f68ab495d3 0x18aa576c72705e1 0x17c1fe4aef850a 0x2bce220843b15e3)) (q (w 0x18dc31f82450c35 0x2bde1b386cc95eb 0xe0a57cc6751595 0x189a57dc35f0da2) (w 0xda435d4afd9232 0x2c06572838495ff 0x1e32552caa50705 0x1d7c2174b038d96))) (q (q (w 0x2c160c8857c8ebf 0xe0a583c05d044d 0x27ec35b4ae995d2 0xe1447486909613) (w 0x2c360d685ae9617 0x2c461c98b0f8b66 0x2a22589c2011209 0x9c45524b158b92)) (q (w 0x172431b863f0c02 0x2b9e3018ae6954b 0x143a58bc3b709d5 0x1f7c35c497192e2) (w 0x2c6e57283809633 0x9c435d86010c79 0x5044b886b8963b 0xc64346497186c6)))) (q (q (q (w 0x192c2f386b48633 0x110258fc98d0a1a 0x2c8602f8007077a 0x19242874b2387fa) (w 0x1ae2324c6b90f96 0x1994298836912c6 0x258e07f84da8f97 0x192a592c0270019)) (q (w 0x1d343cd4b278cc6 0x183c3a687aa8f37 0x1bd43cc85c28f57 0x2c0e58185849653) (w 0x2a02595c05f0019 0x19942c188f1138e 0x2cb624d8ab2938f 0x17fa56ac3e115a9))) (q (q (w 0x14c44b84b2f8c02 0x1834305890492e3 0x1a641858a789663 0x2cd62e48ac69667) (w 0x1a6259bc48909cd 0x1ae41858b398cc6 0x2cf61af87ea9677 0x192629881410c91)) (q (w 0x2cfe1c286d10c59 0x18da571c0df15c5 0xf8453a4b418b66 0xe9600a83a494eb) (w 0x1ad25a1c1870701 0x77c3464b45931a 0x1ad25a3c5c10c5a 0x12242714b498c06))))) (q (q (q (q (w 0x2d362868b4b8726 0x13a427180d90965 0x183e3d4860e969f 0xeb43d4c5cb0b4d) (w 0x2d4e1d685a696a3 0x2d561e783cd0c6d 0x10b25abc2710709 0x10ca1d2c42f074a)) (q (w 0xe6e1cd84dd0022 0x10b25acc11109d1 0x12625adc4070806 0x126626c84dd018e) (w 0xfaa176c2ed055d 0xfae218842d0096 0x2c5a5aec415016d 0xd7c35b4b17822a))) (q (q (w 0x13a25b0c5e716bf 0x100c2f54b638726 0x1b343ce4b658816 0xe044ac856c96cf) (w 0x2d263328b4896d3 0x4d20fcc03903f1 0xf3c2d44b6b935e 0x2d042cc4b6d8b62)) (q (w 0x2dbe1db84e89683 0x325b8c7370709 0x3825b9c10f0216 0xc844a14b7581ca) (w 0x18043204b778506 0x2dee1cc84d896f3 0xdfa5bec6870d71 0x19bc59883210506)))) (q (q (q (w 0x2dfe35d86b90ce2 0x2d3a5c0c60b0c4d 0x2d3a5c1c38d079a 0x2de25c2c38d075a) (w 0x172c57a4b798b66 0x3ec59b4b878716 0x2e2e244864e9713 0xe025c6c2bf0601)) (q (w 0x151c1c84b8f8616 0x198c34b4b918a92 0xe0435c830b1727 0x1e1c3bf8741131a) (w 0x2a9655284450ade 0x2e5637b87070419 0x1712552c5c91549 0xbc0e84b978f36))) (q (q (w 0xb1a5ccc5a90b4e 0x2e6e184830705aa 0xe125abcb570c81 0xc2c34b4b9d8616) (w 0x2e862e98390973f 0x2d4a5d1c5cf0b4d 0x4545b74b538b9e 0x14cc276856a96df)) (q (w 0x2e9e2628a52974b 0x294a5d4c5c91596 0x6aa5d5c38d0ba6 0xd7c1c04bad83da) (w 0x13a42d28306975f 0x2ece1af83829763 0x294a5dac07b0171 0x82a5dbc38d07a6)))))))) (q (q (q (q (q (q (q (w 0x192a5dcc6c70e0a 0x160c5ddc7f10f82 0x2efe15e8308977b 0x19fa5e0c3290d31) (w 0xcb434e4bc385ca 0x2f1e01c8136978b 0x2f2620784110aed 0x19fa57dcafb0c59)) (q (w 0x26525e5c5df034e 0x12445bd4bcd86be 0x2f023fac7f516f7 0x2afc5cc4bc18cee) (w 0x2f461af8aa4979f 0x2d25e9c32f0d31 0x162c5a94bd580e2 0x162437d86c696a7))) (q (q (w 0x1bee1ed877a8b13 0x1432324c3630c91 0x1da43ba84d90df6 0x2f5e1d885a68ef7) (w 0x1d643aa83870745 0x6402780c30d96 0x136c26c850d0a1e 0x1b2e33d8698870f)) (q (w 0xa1e14386f50e29 0x1c561d9891509d1 0xe423aac08b0885 0x22c00647598982) (w 0xfa25ecc08f122b 0x74a1f4c9930eae 0x258a5edc5d50b92 0xcbc5e7496389ea)))) (q (q (q (w 0xa0c3664bcf8d3a 0x1c54595844097bb 0x1932595c3b112ea 0xe8a5efc66d0546) (w 0x2f8626d84d90032 0xec459580d909d1 0x12441c34b2b95b2 0x19941af86b8870f)) (q (w 0xe341d38b4e97c7 0x2f9e02e843e97cb 0x3825f4c7150019 0x1f442b64beb81d2) (w 0x1d4e37c87528fa3 0x166a5eec27f17b9 0x1a320d8c5bd0362 0x12443bd45bd85d6))) (q (q (w 0x2fb6166893a8ef7 0x19ca5f7c3db087d 0x16ba3e3c74d0f8e 0xf3c21d4bf18b66) (w 0x2fd61fc843e97e7 0x2fde254811309cd 0x10ea5fcc4130c6d 0x118c5024bfb87de)) (q (w 0x11a42e98af4940b 0x29125ffc39117fb 0x35c1614c0188d2 0x139c34c86610d46) (w 0x300e0f6863e8587 0xec44ba8af10881 0xe2c1d38af295e3 0x1e262098788980b))))) (q (q (q (q (w 0x29225fccbf915e9 0xf3c57a47898f12 0xe2c350869f15e6 0x10443de4c0788d2) (w 0x23e647c86908f7b 0x1df43b48775070d 0x17245eb43878ada 0x16642d98af49813)) (q (w 0x110421f839307da 0x30361e485989817 0x17c250cc2a91431 0x73c56442098412) (w 0x73c1da85ae981f 0x13a406c8ad89823 0xccc34e4c138762 0x2e8a60bc5d1182b))) (q (q (w 0x7940e84ba38752 0x306e11886cc9833 0x15c434886250709 0x23dc4ab88e70e6e) (w 0x1102312c8f30fe2 0x124426d4c1d8756 0x308624884d8983f 0x138a4bdc66512f5)) (q (w 0x2792611c3a70952 0x1dac26f49e591ee 0x146421d476b8a1a 0xc02613c3a9184b) (w 0x1c743a74c29853e 0x1c5c1594c2b855e 0xbc43ca85988567 0x19c43378b30985b)))) (q (q (q (w 0x30c620a8078985f 0x1a32619c1410a1d 0x3640064c3590d2 0x13a261cc02b186f) (w 0x1c141074c3b8766 0x14a45e6420f8d8e 0xda429d89948e0b 0x30f61918870979b)) (q (w 0x8e419082d10345 0x30fe2818ae08473 0x256e294895b1765 0x3106221846507f9) (w 0x2cc2621c3630d75 0x28f2622c5bf0b82 0x24c21f46d18da2 0x140c1918b68988f))) (q (q (w 0xc741b2838096d3 0xe0416986b89893 0x9d43634c4b86ca 0x152c1c84c4d84e6) (w 0x313e2bb854d8a9a 0x31461ac831b0701 0x314e13982750345 0x306262ac3ef11c5)) (q (w 0x9b2130c02704c2 0x18cc1354c19811a 0x315e145826a8c67 0x9ba62cc0930885) (w 0x9ba62dca2103aa 0x16a262ec26d1402 0x52c0b64c5f8386 0x16d45854c6181d6)))))) (q (q (q (q (q (w 0x3440b94b0b84f2 0x7ac0ea4c6382de 0x319e0e1826698cb 0x5ac0b6824700f1) (w 0x31ae0a089ca98d3 0x2112636ca0104d9 0x9c41344c6f84de 0x285421a84e298e3)) (q (w 0x24c437e83910936 0x5444ec882c98e7 0xc2c29080d5001a 0x295c34e8663098a) (w 0x251c2d985b510b6 0x2b641c988531356 0x31cc52584e309ce 0x1a9435088550c06))) (q (q (w 0x11c41c888570936 0x1bf4222846508d6 0x11964288931142a 0x14844ecc0d50019) (w 0x10fc262808b18e7 0x28544ba893114ae 0x31d637e84e70e86 0x27bc4808561128d)) (q (w 0x158642d85b50b06 0x158463bc6a110b1 0x1a9442a45618c06 0x2144498856118f3) (w 0x119450a897510a6 0x31d41c988570dfa 0xe4423286fd09c6 0x31d61b1882c8ac3)))) (q (q (q (w 0x8140068a1d029a 0x28fc42489ab0c06 0x1a8442a813b154e 0x24c435285210d52) (w 0x1bf450a897510a6 0x28cc4ed85ec943b 0x26ac1b18603040a 0x1a94350884910aa)) (q (w 0x298a4edc9310d52 0x282c5194a6386c6 0x20b2505c3631396 0x28742918b9113b6) (w 0x24c42b088e3108a 0x119442b897510a6 0x1bf452286fd142a 0x10fa2b0c465142a))) (q (q (w 0x28762328a150116 0x29161d9808f0879 0x1e8412b8a4d0bd9 0x16643cb8791130e) (w 0x21544d585b3040a 0x1aa43528a891092 0x25d442986a10a42 0x10ec21f807f0726)) (q (w 0x293649886fd142a 0x1cbc30089091681 0x21544d589cb14c6 0x20b449886a50d42) (w 0x4ec0aa814d1092 0xe4c0488845149a 0x129c2b0843b087e 0x28544ba88531262))))) (q (q (q (q (w 0x322b0c6fd08ca 0x1bf45228561143a 0x11022b0c465142a 0x31ba397c3b3011e) (w 0x17c463281fb040a 0x1e4427387a10226 0x1aa457a8c0b1092 0xec442986a11356)) (q (w 0x21541f683db0882 0x1cbc00684a7142e 0x28542b083f708ca 0x138a50ec6fd1262) (w 0x342538a1d0872 0xfdc37e84650e5e 0x287650a89310ac2 0x32522c1ad04b1))) (q (q (w 0x1bf4526c113022a 0x2d061b4882c94c7 0x21143548c6d18b5 0x167c42381ad036a) (w 0x1e8c273879314c6 0x129c35089ab1502 0xecc21c8853001a 0xf6c37e83930762)) (q (w 0x215c50a893107ee 0x158450b8855143a 0x31b625384e2943b 0x1bf4636872f0019) (w 0x285449883f708ca 0x32232ca1d0ac2 0x292c63945619826 0x1cbe4988a150dfa)))) (q (q (q (w 0x28ca50ec4e30df9 0x30b2525c77f131a 0x1a5434c85b30616 0xaa44f0866313de) (w 0x21644d586a91092 0x148c5c886a1105a 0x3ec531872f108e 0xe9c1c9893109ce)) (q (w 0x1cbe37e8a15143a 0x198c4f78b8f0d31 0x1e443a0898d140e 0x1a52531c3630f2e) (w 0x15cc40a4b8f974e 0x2a240888957088a 0x281c42b88470fce 0x216c4f785b513c2))) (q (q (w 0x298c2cc85b3171e 0x20b40bf85230726 0x1bf450a83a71722 0x11943fe88511262) (w 0x212427389ab10b2 0x1bf450e86a10d52 0x198c26545739262 0x58c50380e30fcf)) (q (w 0x1cac4a486eb0fba 0x276c4e588570e62 0x167c0d6826f108a 0xecc1c9859314c6) (w 0x1a8442c8a150dfa 0x24c4354884906c6 0x14ec23287fd02fe 0x26ac41684e710a2))))))) (q (q (q (q (q (q (w 0x54451f806100b6 0x15cc29086a10276 0x24c450a86fd0e5e 0x281a071ca1d10aa) (w 0x139c4c680cf0fce 0x180c42b8c0b0f22 0xf6c29d836313ba 0xfb41c88439086a)) (q (w 0xaa43264163874e 0x3b40cd8c6882ff 0x21244d58163105a 0x1aa4350851f0a32) (w 0xfdc1c8800d15be 0xecc1d380e307da 0x24c450a86fd143a 0x38e42a846510a2))) (q (q (w 0x58e5298bcb14ad 0x192c21cc9df0c4d 0x15ce42d89ef0b6a 0x1bae04980950019) (w 0x164c0b1472f908a 0x215430185730936 0x214423287fd08ba 0x129442c89ab10ae)) (q (w 0x38c24486fd1262 0xe9c5db843a8e63 0x117430185730e62 0x1ff44288a1510ae) (w 0x2164244885508ca 0x146c37e84a51356 0x10ea2b9c0e31262 0x1d8c2cc473188d2)))) (q (q (q (w 0x1e8c4c38793126e 0x18042f647a38f4e 0x211421182050f46 0x1fc006809300a6) (w 0x10ec21f8aa70726 0x15cc600839108c6 0x1aa428b851b1092 0x126c2538855142a)) (q (w 0x24c407184a51356 0x1efc32540e38dfa 0x24c435280e28ae7 0x1e8e16d82c481c7) (w 0xbca3d3c6010c55 0x198c185864b0e42 0x13a2390c6950d3a 0x16c43dfc4e31872))) (q (q (w 0x38c42983b10b22 0x24c41fb8a170dfa 0x1f9e49886a1142a 0x285437e83b10f7d) (w 0x16424a4c0e310a6 0x276e2d889cb8d4a 0x1a8450a83b11292 0x1bf449880e310a6)) (q (w 0x24c435089da9293 0x38c42986fd0762 0x284c42b49db942a 0x23bc1c887af1282) (w 0x169c12d85b307a6 0x212442a8591040a 0x11943fe86a90d4a 0x2144350807f12ea))))) (q (q (q (q (w 0x252404988451262 0x1bf41d887e70886 0x6b450a80e310a6 0x126c56c446593b6) (w 0x1bf4071885308ca 0x167a071c931142a 0x9aa232c2f30f2a 0x1f7451946fd8c6a)) (q (w 0x166c12885ec8f2b 0x26f448487a50c52 0x1c4e38982588fcf 0x27aa498c0d70019) (w 0x1b445d949418462 0xfec29046d1850a 0x25260e5830687f7 0x316a4edc1a91769))) (q (q (w 0x110421f83b100ca 0x16c40f581d093bb 0x39409949df8b4e 0x22c4238880893c3) (w 0x17c2503c27904ee 0xec42d84a158b02 0x28761e88130942f 0xc0a531c3b113bd)) (q (w 0x74c0d381e7058e 0x6bc4f54ba79736 0x160c3254bb5836e 0x302e13d88029797) (w 0x58a616c2a90c9d 0x2c243144c6d874e 0x1a7434c85b30cc6 0x1d4e3a983a09613)))) (q (q (q (w 0x193a243c417090d 0x261c12a4c7393e2 0x31f615482ee98f7 0x10fa385c70b04a9) (w 0xf3c2744c7f87e2 0x2e9c0138b9a9903 0x8ae02e822a9907 0x321601380290b61)) (q (w 0x27e2643c6650d19 0x9dc5d949f9840a 0x322e222862a9913 0x30a2646c44517dd) (w 0x1b5412a8341035a 0xeac5144c29930e 0x2bd41e784409453 0x17242d44c8f88d2))) (q (q (w 0xa841b083409923 0x15fc2a5815c8543 0x5742bf4c938af6 0x325e2bd80e2992b) (w 0xff2527c1ad149d 0x28b434a4c998822 0x32761e783bc9937 0x15da64fc24d0355)) (q (w 0x1932650c699098a 0x174c31b4ca38b06 0x212c04087fc994b 0x32a6229862c994f) (w 0x15b2655c71104b5 0x113c2174cad8a76 0x28ae51586bc995f 0x1b243844cb186be)))))) (q (q (q (q (q (w 0x16c5924cb38416 0xb12592c26b04ce 0x12ca65ac3550d46 0x106430d4cb7897e) (w 0x32ee31c863f1973 0x1a3a65ec35304dd 0xed401847d18fa2 0x33065b683b8997f)) (q (w 0x99a661c58b0b61 0x16c2662c1ed03ce 0x12fc2574cc78726 0xde01b81309993) (w 0x3172665c4e9095d 0x9ba666c26f042a 0x140c4094ccf8392 0x140c40f48139086))) (q (q (w 0x298431f4cd19156 0x335616a830899a7 0x139a216c3e10859 0x79c1364cd78952) (w 0x7241844cd983da 0x14a429d883699b7 0x337e332888e99bb 0x1542670c6651181)) (q (w 0x32d2671c57b14ca 0x307a672c35501ae 0x160c435476d8eda 0x107e20f807899cf) (w 0x33a61c5838d0aa1 0x15ea4dfccdd137d 0x180c42a4ceb99d2 0x99c10e8cba99db)))) (q (q (q (w 0x139c3a1811699df 0x32140e6826c99e3 0x6ac0e08c1899e7 0x706108821b001a) (w 0x33d604680890019 0x16a20e0c1c104d6 0x33de35386a30b22 0x11d623a847b0721)) (q (w 0x33e6012802b04d9 0xa3c67dc28b0355 0x17fc34f858e99fb 0xe34568869c99ff) (w 0x2682680c6990cfe 0x8d40ef82d1080e 0x18a435b86b50c4e 0x120e1c784829343))) (q (q (w 0x15ba681c25d0601 0x1741144d05889e 0x79c0d28cc504da 0x16d43144d0783da) (w 0x6aa685c2791a13 0x4c2686c293052a 0x3141764d0f8076 0x29845c340c5859a)) (q (w 0x1d1c36342ed871a 0x34462e48638970f 0x1d7e2ad83e10ebd 0x213a689ca610aed) (w 0xf842884d1587c2 0x346623e83909a2f 0x346e2bd84c519c5 0x166268ec603128d))))) (q (q (q (q (w 0x241dd45738ae6 0x2bf268fc4b3169e 0x38c3824afd8c06 0x67c15847058abe) (w 0x1b24381871b037a 0xd041a280130192 0x23bc395825504ae 0x67e102837f0e6e)) (q (w 0x1cac12b80470689 0xdfc0cf873711de 0x8142f6419f840a 0x3486294884e8e37) (w 0x57a691c5d10b51 0x24421f4d2580c6 0x6a41b94d2788de 0x1044579437186e2))) (q (q (w 0x1fca1b9cab5077a 0x1daa485c5831216 0xf4c2f1476b8922 0x34ae12489b89a53) (w 0x34b627984f91041 0x34b441584f51169 0x2254281881c9a5b 0x34c628188149a5f)) (q (w 0xb6c32c80df058d 0x34ce17e826e8cb3 0x1bf61e986fd0bbd 0x15dc1c6838f0909) (w 0x34b4697889e9a6b 0x34de16d83009a5f 0x34e627183cf1565 0xb1a69dc05d04cd)))) (q (q (q (w 0x34f6183830101ae 0x213269fc4f31099 0x24c4ee4d418222 0x34ee69d826c93bb) (w 0x350e236847f194d 0x9b26a2c69f10b1 0x11026a3c1f103d6 0x323a37ecc9d0dfa)) (q (w 0xff44674c8f8716 0x175465d4d498716 0x138c1e7869c9a97 0xe561ca8b969a9b) (w 0x2e5e3fe818910a1 0x4e26a7c05900f5 0x13145e14d5181de 0x30c602c8c309aa7))) (q (q (w 0x3292630c36b18c1 0x156460f446988d2 0x329610a8c56983f 0x1e1266dc11519b5) (w 0x15545d247858ab6 0x2dee2ad8b7a974b 0x27723fac55b0fe9 0x6045e649dd800e)) (q (w 0x352e0d28d4a979b 0xe6a1cac3990729 0xe2c575439b8aba 0x256e2a9895a95d7) (w 0x4721c3c553070d 0x258a08dc11b0012 0x1564610411d8aaa 0x258e2ab8cae8aab))))))))) (q (q (q (q (q (q (q (q (w 0x29d2610c5571a09 0x61c5b44a758ab6 0x1dae2ac876a96d3 0x1dea37eca210df9) (w 0x7245cd477b8ab2 0x23b42c58ac4995f 0x2b162c1859a91db 0x341601785a518c9)) (q (w 0x35563fd84511065 0x1946abc23f0451 0x34ec6ab45f58bea 0x327421d4d5784ce) (w 0x356e1c5861a9ab3 0x32ea6aec5fd04d5 0x240e94d5f8b66 0x10dc2d84d61858e))) (q (q (w 0x35961dd84e89ac7 0x359e0e581bf1371 0xef26adcd5b0bc1 0x1943604d699a92) (w 0x35b60308b249ad7 0x178a2fcc5f90b21 0x15da2f1c5a916da 0xe341c784bf090a)) (q (w 0x17165b385c49adf 0x326b8c2e50d2d 0x2544fe4d738126 0x1a5c16d83029aeb) (w 0x35e615c85909aef 0x232645d85b51191 0x35ee45b85b51185 0x1b02660ccc10b61)))) (q (q (q (w 0x1e9a6bec00707f2 0x307c44a47a7937a 0x22726bfc8b31142 0xf842f84d818cca) (w 0x19e633c86609b07 0x10a6c2c6630cc1 0x14645184d8787ae 0xc0a6c5c43b1b13)) (q (w 0x350440a4d8d8222 0x363e28a84e29a83 0x1de30b80770499 0x36462bb84e706e5) (w 0x19fa6c9c2b50355 0x19944624d958982 0x36661188bb89b2f 0x2fca6cdc4c502c5))) (q (q (w 0x1a325f9c5df07a6 0x12943a14d9d8b6a 0x292e5258c209b3f 0x412610c3691465) (w 0x28f236ec6c30dba 0x9aa4fdca3313f6 0xad41aa4da18522 0xb41834da386d6)) (q (w 0x2e3401583029b4b 0x364c1814da7857e 0x21226d4c02b038a 0x2f743a74dab8d4e) (w 0x36be35385909b5b 0x3541aa4db18b62 0x36d602d800c9b67 0x213a6dbc6a31091))))) (q (q (q (q (w 0x15dc4284db98d52 0x9c01283069b77 0x36fe1e9869c9b7b 0x370615f82b50cfd) (w 0xc0a6d1c14f1b45 0x370e15e835501aa 0x20526dac0251b69 0x356c65d4dc58222)) (q (w 0x371e08983029ab7 0x1cca6e4c1cb0601 0x1f7c3994dcb92aa 0x37360aa8b248fbf) (w 0x21526e7c3991095 0x374e42c8dd18d3e 0x2cc462284f70d15 0x375615482f0988b))) (q (q (w 0x375e194832d0355 0x15042a18c270721 0x138c28a843a984f 0x376604581948a2b) (w 0xc0246ac8d504b1 0x17245cc4ddb856e 0x1e6e3cd85c69733 0x22826eec5831145)) (q (w 0xe42444c88907c2 0x6d414d4ddf88ee 0x37860a0882c8537 0x1af26f1c55b1095) (w 0x11c431f4c7b98f6 0x232e1e688ca9bcb 0x96412a80491281 0x9e43da8d0a9283)))) (q (q (q (w 0x379e13c83828f6b 0x8326f4c2a705e9 0x8361a08343009a 0x37ae0ed82d30345) (w 0x45a6f6c10f0019 0x2c00383310652 0x5a4039854e9bdf 0x1dbc6bf4df182da)) (q (w 0x30b62488c2c9aff 0xac4339871d0f91 0x14c64f42b1859e 0xf8445b4c9f80ba) (w 0x37ce218842f0732 0x24cc43681b5116d 0x180c38d493384b2 0x2c0618a8b009beb))) (q (q (w 0x2b9a528c1a914a1 0x91405d4df788a6 0x14cc3a6424b8496 0x2d0e1918b429bf3) (w 0x2bda6fdc5650d71 0x11545c04af786ca 0x37f65ee87c89703 0x1d3a6ffc5371555)) (q (w 0x19ca700c5370a66 0x1ada6fec2d31bfa 0x13fc54c4e0395ee 0x37e629b8df89533) (w 0x73c702c10d060d 0x38263218d3c9c0f 0x1d3a564c1cd1591 0x4c0de4e0b8b7e)))))) (q (q (q (q (q (w 0x6ea0dec25504ae 0x351c2f14e0d802e 0x52c0064e0f8b52 0x18a434286b69c23) (w 0x385603481689c27 0x385e36386ff0379 0x9aa70cc08f1391 0x2244d84e1b843e)) (q (w 0x38763d285ec9363 0x9aa70fc5290add 0x7241364e218126 0x29c2712c0951c47) (w 0x380447b87dd16fa 0x31241c08a990d9a 0x23dc39b88f70efa 0x389e1fb8c3896fb))) (q (q (w 0x38a604583f7087d 0x2aba715c2711679 0x172434b4e2d87ea 0x348e0e18d229c5f) (w 0x32ea307c6f70c1d 0x18f237bcd11047e 0x11bc2bf4e3188fe 0x15ec2a584749c67)) (q (w 0x148c5184e358afe 0x38e61428ca89c6f 0x144635d85e90a21 0x2baa71dcaf914c1) (w 0x117470f4e3d88c2 0x38fe23a857e9c3f 0x3192720c4551b59 0x5742bb4e43804e)))) (q (q (q (w 0x1bfe37f86c69c8b 0x334a5c5c6631715 0xaa43964e478ba6 0x1cdc3958a0c9c93) (w 0x233c243843e9c97 0x393613c8b3c890f 0x15fa727c6a112c9 0xf142e34e518326)) (q (w 0x15aa729c59b0b3e 0x8145154e5589fe 0x395e0fe82549457 0x1f7a72cc46d0c7d) (w 0x37e46294e5b8a52 0x1be43b985069cbb 0x2ed413a82548a0f 0x18545d046f99276))) (q (q (w 0x34623b9c63d0c7e 0x397e3b98d1988ee 0x1eac730c2050681 0x12ec3e381a1059e) (w 0x263435d86b90812 0x1cdc39c83c70e56 0xd7c1c1895b0e0a 0x3245f641a18a52)) (q (w 0x2ea5f6c3450682 0x33e44984e6380e2 0x72c4a483011a76 0x1a6416d8d009ccb) (w 0x39a62c186509ccf 0x39ae69d822904cd 0x2b02736c1090019 0xec09a4ac183ea))))) (q (q (q (q (w 0x172c23e863e9cdf 0x39ce13c87ea9ce3 0x17c273ac3db0879 0x39de2c187ef0f42) (w 0x39e6366879d1ca5 0x39ee16b82dd0601 0x39f62cc83c30d15 0x1ada582c5451609)) (q (w 0xf845114a5594aa 0x39fe0df8d3c9447 0x15fa740c1930af5 0xc544174e8394c2) (w 0x3a1624889fe905f 0x3a1e1b5836d0355 0x1aea744c3930b5d 0xc34629874d0812))) (q (q (w 0x3a3613688449d17 0xc44747c2810709 0x3a4e02b81709d23 0x20ca74ac5290d71) (w 0xe645044e9786d2 0x9241208d109d33 0x3a7604a826e9d37 0x16ba1ebc3d70081)) (q (w 0x13146e04e9f8ba2 0x23dc39b89cc9d43 0x14a422888869d47 0x2c62752c56d0ae2) (w 0xa5431f4b198a52 0x9aa753c4710baa 0x3aae1088ea98512 0x205e5018c3d102d)))) (q (q (q (w 0x2052501c1ad1d11 0x6fc1364c3d81fe 0x6d44c24e89851a 0x3ab61c98554930b) (w 0x3abe0da83991215 0x2002758c44f11fd 0x9dc759c811062a 0x2c6a75ac3830702)) (q (w 0x9e455b4eb7862a 0x3ae62948806956f 0x1d3a75dc4c9135d 0x216a29ac5390a6a) (w 0x2bda29cc8471d6e 0xda43ef4eb78642 0x6d446a859c9d7b 0xc96394832491ab))) (q (q (w 0x1262394c1c71a79 0xa7c6c64ebf8782 0xa4c7314ec18616 0x23c0e78cbe9cc7) (w 0x2fa65fc033021a 0x2bdc7004ec3888a 0x1c004815e9d8b 0x3b262388e629d8f)) (q (w 0x5aa126c3570499 0x318c6924ecb80e6 0x3c40b54ecd8846 0x3bc0974ecf8a8e) (w 0x217e42f88c29da3 0x2f1a769c5d50d39 0xae46c64bc78656 0x3bc0994ed5864e))))))) (q (q (q (q (q (q (w 0x1f1e1e487c69daf 0x2da76cc2791601 0x370434c4edb80d2 0x3b36766816e9dbb) (w 0x51e36286e5028d 0x1b160c081890ff5 0x1a62372c44b1ca9 0x1a4272ac3310cee)) (q (w 0x6aa76fc31509e6 0x28b434e4ee18662 0x20be4178842945b 0x1942771c0f10265) (w 0x1f6a772c2a90922 0x14a445247db83d2 0xdbc123816a9dcf 0x3ba6034800c848f))) (q (q (w 0x5143644eeb816a 0x111c2494eed8286 0x124e3728a750ad6 0x331a777c07f0879) (w 0x12343a24cc7835a 0x136406386dc9de3 0x81c24946dd89ba 0xf84294839b0be2)) (q (w 0x25fc47b877d09e6 0x25743f787a10fe2 0x8ec0d542078fe6 0x124e0da8ac48737) (w 0x230a779c4f3120d 0x3bd645b88bf1b3a 0x21ec43f8d9d1105 0x2c405584229def)))) (q (q (q (w 0x21fc10288be8157 0x4445b58d8c9df3 0x302e605887e96d7 0x224277dc1871029) (w 0x220a77ec81b0a06 0x140c3fc4eff8a06 0x15bc77e84511022 0x3bfc40c4efd8ada)) (q (w 0x3c0629d88429dff 0x3bf241fc53b107d 0x61440a4f038a52 0x39ec69e41858ffa) (w 0x227c6c086b89e0b 0x5bc26380f69e0f 0x334475240f782d2 0x3bf677e8f031d72))) (q (q (w 0x3c0e17d84e10b61 0x2e2784c4170a9d 0x5442904f0b80d6 0x3c3e53788c49e1b) (w 0x1d52788c3b109d1 0x389c4ba475587f2 0x244c6948ad9170a 0x244e2f183b117ae)) (q (w 0x231a394c1a70e51 0x13045a74e279e1e 0xb1a787c3b115b2 0x173465d4f1385b6) (w 0x29b60848a6c9e2b 0x4446c6865d09cd 0x4cc26189ae9e2f 0x26be0888d8d09ce))))) (q (q (q (q (w 0x246613d89191951 0x284a78ccd011a79 0xbc0e94a138b6a 0x2ae46b08d3c9e37) (w 0x22fc6cb8ca29ac3 0x180c6704f1d918a 0x3c7e22e8a3c99c3 0x3c860888bb10d39)) (q (w 0x16a2791c603153d 0x32792c1c703e2 0x14ec6aa4f2787ee 0x226a6aaca7111fe) (w 0x21d2794c82709ea 0x92a795c81909ea 0x185e30c86170832 0x10a796c665121d))) (q (q (w 0x3cbe05a80bb07aa 0x10b26c3c1f71b0d 0xca46bb442d8ab6 0x2a662ab8a989aef) (w 0x391a70fc5531c3d 0x63471a4e47871a 0x15662ac8df29e63 0x3aba3b6c5530ed9)) (q (w 0x156c3db455d8aba 0x36d606a8db48f6f 0x345a2abc5570dc9 0xa4c72f455b8ab6) (w 0x154e2a98b188dcb 0x22e2241c38d0905 0x6aa58cc8c71e3a 0x180c4574d17847e)))) (q (q (q (w 0x397e11983409be7 0x2c7e3bb89f1163d 0x182424682a51555 0x1c6c5dd864d0c0e) (w 0x1fcc3d286650b06 0x214a757c7f10f82 0x36f44e44dcf9b9e 0x3be413d880c9e3b)) (q (w 0x148c740427b840a 0x3cd61cc88a29e67 0x32505c1411415 0x72c2f14f37857a) (w 0x21d427988789e73 0x23e453788c890eb 0x356e6ad89b89e77 0x214279ecc9d0c7d))) (q (q (w 0x24c6be46c58d8a 0x389e79d8e269e7f 0x3cee43c8a9d1061 0x39aa695cd2b1ab5) (w 0x3d0665d8d5b03d6 0x1d4e2cd801b0ea5 0x10fa409c8131071 0x39fa7a1ccff04be)) (q (w 0x7ac4894e7f834e 0x7ae5eb8a171e22 0x20b442785311415 0x11d2489c84910aa) (w 0x24dc42a4a0b94be 0x20b40bb87fc926f 0x13cc4584177902a 0x220a44dc8c71136)))))) (q (q (q (q (q (w 0x19a4555487590ea 0x1944527859e94bf 0x139c27484890726 0x3d166f0884e949f) (w 0x34ea7a3c2110355 0x22470d4f49837e 0x20a42da8c869c37 0x140c46c88df0f9a)) (q (w 0x265a713ce2711ee 0xc8c58549978226 0x3d364df8a709e97 0x9527a7c1e903a5) (w 0x157c7a64f5184f2 0x20a433288f09e9b 0xc8c3e688271046 0x20627a9ce2711ee))) (q (q (w 0x1a8443b4f55830e 0x209c1af8b429eaf 0x157c7a94f5990fe 0xaf408987d29ea7) (w 0x209430189a09eb7 0x1a1c28184fb11be 0x3d4c3d787dd0d12 0x26862af88f71c4e)) (q (w 0x2702713c6a30d4e 0x9ac67f843f048a 0x270610f83f90126 0x20a41af86650aa5) (w 0x3d4c2818eff19a2 0x27924d0c9a10d4a 0x14a4451881f0646 0x29c439b8f590d42)))) (q (q (q (w 0x389c4d08efb11ee 0x2cf46248bdc9343 0x2e045bf874f0aca 0x23dc4de87370fba) (w 0x237c46d87f306be 0x268427d84ff1dfe 0x2efa46dc55f1c4e 0x237e08489bb1306)) (q (w 0x215c4298f2d10b1 0x2bdc62987ea9307 0x26865388e011bf2 0x3422668c0e70269) (w 0x33845c088bb1b5a 0x13fc27d86830cca 0x1f6630187d899c3 0x36b644b88990b6a))) (q (q (w 0x1f6646487d91181 0x3bd45ee8e011691 0xa7c6c6830b070a 0x139c24487d90c9e) (w 0x31246708dad0222 0x1ebc39b84ff09e6 0x27c447b87dd0f9a 0x33823ecc6a70fde)) (q (w 0xb4459848c98ce2 0x1ad45a386b91dea 0x13fc27d88c91e46 0x23dc3ee87cd0f5e) (w 0x1f6435385690aca 0x22fc2448bbc8fb3 0x226c353811109ce 0x1f6445c8d97118a))))) (q (q (q (q (w 0x1a8c46d855f1306 0xe041af88808fb3 0x193a464c6870cca 0x2d1e4408ef71d82) (w 0x9fc35c85371209 0x2d1c59e8b7706be 0x13fc27d8c491192 0x213408884e70912)) (q (w 0x1f743e6873709e6 0x2d1e3f789f111ee 0x2ef618480df1735 0x2d1c1af86651bf5) (w 0x1e4c4d3887b1176 0xe4c47b87f10fba 0x139c5de81ad09d2 0x236c279884d0222))) (q (q (w 0x229a45dc7d91306 0x242c45f86a50aa6 0x21fc6cb88c506be 0x2ef40d688bb1172) (w 0x44427384e90726 0x236c4c184f3109a 0x116461748bb8fb2 0x16d44878d090c5a)) (q (w 0x279419088f70f5e 0x2d1e0458d7c9307 0x2412670cae11ead 0x1164141827f1892) (w 0x2cf439b85370a66 0x338447b8a7111fe 0x27941be898299c3 0x1f6445d8ce110a6)))) (q (q (q (w 0x22403480ba9307 0x260c42b4ce1831a 0xc1c5ee8b9c9307 0x269c5c081ad0e9e) (w 0x28ca684cc490b6a 0x228c45b835f0a52 0x2bf442a4d9790f6 0x365c2da8d090ad2)) (q (w 0x1cdc3d787dd0f26 0x13fc27d88f70fe2 0x213408884e90726 0x139c252869f09e6) (w 0x260c279884d0222 0x342646d87d91176 0x1a0c35d85e70b31 0x1fc42a987dd0f26))) (q (q (w 0x1a7c45f8a7711ee 0x21fc453835f0a52 0x12941c98d091172 0x44427384e90912) (w 0x22ec4c184f3109a 0xe0a2f3c8db0fb2 0x190c5d346838e16 0x1f660458bf48e17)) (q (w 0x229e072818d025d 0x13cc45dc4e71099 0x2a6c7a780b891b7 0x2fd60c681689307) (w 0x3854684c1811059 0xb1c16b82d902ea 0x36b67088d089b2f 0x314447c835b1555)))))))) (q (q (q (q (q (q (q (w 0x23dc39b83231686 0x179e2f3885a9bf7 0x143a0cbc1971e5d 0x23cc3bc8b37966e) (w 0x385626481709c23 0x21342798d2114e1 0x12cc1c68d649c4f 0x140c6e28a4e9acb)) (q (w 0x1fc453887930f82 0x214c35388591356 0x1a8c7138d21149f 0x125c2048c2a9c4f) (w 0xd9458f8a9f0c9a 0x1f043f78f071b02 0x227447b87dd0fe2 0x1f6231807c9857))) (q (q (w 0x36825f3c06517cd 0x26fc75e4d818112 0x160c6154ebd906e 0x13ec27f88971132) (w 0x26fc53888fd09e6 0x3d6c0064ec18abe 0x160c61588fc9deb 0x225c44e88990a52)) (q (w 0x2b8427984fb09fe 0x39a62488e689857 0x2b941c282711369 0xc842dd89a0936b) (w 0x19945378c490d16 0x23dc39b87f111ce 0x3bde2798ae095cb 0x2dec4254f07909a)))) (q (q (q (w 0x239c4a68d4096f7 0x133447b87370fe2 0x179c5d388ff088a 0x37145d34f2d8016) (w 0x3c1c796cf2d0a06 0x139a7a9ce270016 0x2c7964d659aca 0x2dec1c9899a9e5b)) (q (w 0x266e42a88591216 0x6b40498be704dd 0x1dbc42c899b16f6 0x23fc429844511e6) (w 0x20524cdc84d09e6 0x44442988491bf6 0x2dee53885270a4a 0x20f4420890b1075))) (q (q (w 0xc0c16382d902e2 0x1fac1c283570616 0x9ac02c839304e2 0x2f9c0d6843f0882) (w 0x2dec6b28b9b0126 0x23fc291852b088a 0x1cdc4cd800b14e2 0x26ac2cf484191ee)) (q (w 0x3a3a5bdc7f10f26 0x2dec4294dfb8642 0x13a45cd8393035a 0x2c42085031b8a) (w 0x21067a98e271336 0x266e42684f31545 0x24c21f86330bfd 0x396a319c21f07f2))))) (q (q (q (q (w 0x3bfc281882906be 0x18cc6b2811115c2 0x163c7a988411336 0x21060058e270bce) (w 0x266e4258a7510a9 0x371446d865d0fa5 0x2b844208f070a06 0x266c1ed8c469547)) (q (w 0x371446d848914ee 0x14a428188fd088a 0x2a8c77b884d15c2 0x3d22420c8410d3e) (w 0x2fdc0064aa3851e 0x2dee57084f3109a 0x10ec1c584131491 0xc2c4da4e5b95e6))) (q (q (w 0x37c5de8dc70e6a 0x2b8446d84e9093e 0x389c783800d0226 0x21045bd85e71082) (w 0x1adc11b8aaa9083 0xd7c59e8c490d16 0x1f3439b85330cca 0x29c420388f70fba)) (q (w 0x6fc13349b591fe 0x13fc72e4b7b851e 0x2b9459e8c490fbe 0x389e47b873706be) (w 0x13fc29b83211209 0xe0435b823709f6 0x2cf44da8c490fbe 0x1f7439b866506be)))) (q (q (q (w 0x26d645488a311ee 0x314c4d0874b1d7d 0x2cf42998c4904ea 0x1cdc27988ff14e2) (w 0x21dc479876f11ee 0xf042ce474b8c86 0x201a747caab120a 0x6b4747827d19c2)) (q (w 0x338613884451a76 0x207c67089210019 0xe045a1830b0642 0x26fc29b85331892) (w 0x23fc59e87370f26 0x157c47b87f114e2 0x13cc3a5884506be 0x1d2e43b88a3109a))) (q (q (w 0x9d45f682511d1d 0x3124299838104e6 0x23dc39b835f167a 0x1af436a87f10f26) (w 0xba453888ff080e 0x1ae2490c8a30c86 0xe0462986871bf2 0x1cdc1af8b3d1892)) (q (w 0x338627f88f70fba 0x248643b88451242 0x2272420c841109d 0x225e26d889715ca) (w 0x1ada5becb7d19bd 0x21025bcc68b16f2 0x1ac44834cdf8d52 0x1cdc53883231686)))))) (q (q (q (q (q (w 0x389c4144e8f91ee 0x3a3c40c88231d7f 0x312472e4e8f8222 0x21f277bc87b1766) (w 0xd7c43d88811796 0x21f2783c8c90d72 0x389e32585831c4e 0x3bda670cce11101)) (q (w 0x23247838ce11c4e 0x23dc3ee873709fe 0x225a670c7f10f82 0x2b8c5d380fb1d1e) (w 0x1dbc42285210912 0x225e538852311e6 0x1e2419083bf1341 0x31245fc85b311f2))) (q (q (w 0x179c47f8445112e 0x210435288f70e6e 0x236244bccdf108a 0x2e9c0888eff1d7e) (w 0x13cc281884d132e 0x21042af8845112e 0x1804701489799be 0x16cc1e486371c02)) (q (w 0x1994537868b0642 0x23dc3e684450fba 0x1cd421d8b7c91b3 0x18fc5bc822d1aae) (w 0x9c41908f410c7a 0x22041af8b3d0702 0x29c43ee873711b2 0x23dc3e688ff088a)))) (q (q (q (w 0x17bc10086cc91b3 0xefc44088c11c02 0x1e2419086ad0cca 0x2fe42d988f90d16) (w 0x111462488d907b6 0x23fc39b87cd0f42 0x230647b87ef14e2 0x1b0421f849b1409)) (q (w 0x225c35288c091b3 0x23062f3884119be 0x9ac1388b3d1091 0x3bfa4d0c05f00ca) (w 0x12241af88db0222 0x13cc4268f070d72 0x24c46c4b7d9192 0xfac0888b6291b3))) (q (q (w 0xe921f5c825111a 0x160c43d888b16c2 0x264c3a3875707d6 0x1d8447b87dd1776) (w 0x18044dc43a591e6 0xd7c59e86b704e2 0x122446c83a51102 0x148c2b185370a42)) (q (w 0x23244d086a516fa 0x13fc27d85030a12 0x23dc3ee87371546 0x265c00687f10f82) (w 0x225c46084f3109a 0xe962f3884119be 0x4d21f5cae3174d 0x1a841d2456387a2))))) (q (q (q (q (w 0xf41ec43a59082 0x281421d403d8bae 0x21346a084e68baf 0x29c43abc4f30a06) (w 0x3d32412c14f19ba 0x2272420c00d0296 0x13cc4b788931d82 0xe941748ef51082)) (q (w 0x293c25a48818676 0x2c0a7882519ba 0x22a2412c3a51102 0x220657088a315ca) (w 0x1d5c4268dc507d5 0x211444084f30a06 0x1b046aa4757904a 0x53c6c08cdd149e))) (q (q (w 0xe94031805b00c2 0x3af2412c5e70eae 0x157c61588a912da 0x209442048818676) (w 0x237441a4825874a 0x1f2c409483589e6 0x139c088881f1052 0x53c5928271106a)) (q (w 0xe942af800b00c2 0x1d5e41285030eae 0x1d5c44089d909cd 0x293a3abc3a505d2) (w 0x12d4006814f19ba 0x1d5e1d2875701ba 0x1aaa3e5cdc51ac9 0x55c00647578eae)))) (q (q (q (w 0x2a7441e481382aa 0x3cec1af87e1040a 0x111451f48258abe 0x21146c088ff1aaa) (w 0x4ec0308151104a 0x24ec3328b78904b 0xb3413881df045e 0x1cb43f587e10702)) (q (w 0x1f343ee844506be 0x23dc79d88ff0e6e 0x34060814d0abe 0x204c09d82e9104a) (w 0x9c45ce89ae904b 0x21146c08b250332 0x236c2448d3119c2 0x140c47b8d410e6e))) (q (q (w 0x1842af84f3109a 0x13cc426899702a2 0x13cc4268997001a 0x179c3ab8813104a) (w 0x204e3538757874a 0x56c57089b512d9 0x2132412c3a51026 0x204c41284f31e5a)) (q (w 0x204c31987ca9027 0x20942798503109a 0x179c3ab858f0016 0x236c06e800c8c67) (w 0xe94319882513b2 0x1b02319c7570d4a 0xef23abc06300b6 0x1a8c31945638ac6))))))) (q (q (q (q (q (q (w 0x13cc570874a8f97 0x1d2e3e58633109a 0x18cc3e58ae11241 0x20962948e109027) (w 0x1d2c1d2813b1b8a 0x140c3e586331242 0x28fc75248139026 0x29c43be84451d72)) (q (w 0x21da414c8f711fe 0x140c6e28825167a 0x360413582711052 0x4ec006805b00c2) (w 0x179c409874b074a 0x18cc3a58bf70f96 0x212a1d2c6330d42 0x214c4d58855040e))) (q (q (w 0x156c4254207909e 0x81c426463390aa 0x19c01d8b20840f 0x11c45f3808b016e) (w 0x2e5c6848069040e 0x21140ba855f1df6 0x81e1d285e7001a 0x214c42c87f51095)) (q (w 0x27bc5dd474b909e 0x396c50e83bc8f97 0x394279874b08e2 0x2e5c684884d0212) (w 0x179c2af82071df6 0x154a103c3a502ea 0x216442489ef06be 0x81c353874b909e)))) (q (q (q (w 0x157c6868b96840f 0xc9c6cb83049027 0x2ec4c188131b46 0x1a42388be70116) (w 0x2e5c0ba800d1aca 0x3bec0888d090abe 0x204c7ad874a9027 0x81e1d285e7040e)) (q (w 0x204e684814f1b59 0x81e1d282070e96 0x2aac49d832111f1 0x28ac30487e10192) (w 0x395a412c35f040a 0x1b743d581b704e6 0x2d1c42583990aae 0x19bc204882510aa))) (q (q (w 0xd7c2a986bb0ce2 0x1f743be8d210ad6 0x261c3f8897f11ee 0x213c27980450d7a) (w 0x187c174884d1092 0x4842af8b970c86 0x2cda2abc8531df6 0x11c43ec48258a52)) (q (w 0x28ac30486f89053 0x19c46e8835f040a 0x20942a986bb0286 0x1f743218d2106be) (w 0x1ddc35e898711ee 0x212442780450fde 0xba400685570222 0x155e4298efb0bce))))) (q (q (q (q (w 0x51428946f9874a 0x11c421d800507b6 0x2124082884b0dbe 0xe4c1cf8399109e) (w 0x213427984d909b6 0x39407084890952 0x1be406082c10212 0x1fc43f7897f0eee)) (q (w 0x342442981210d46 0xba44228efb172e 0x81c1d285e70abe 0xe944098556873f) (w 0xc147a7812e8aaf 0x36c06a80d115ae 0xe7c77d88450aae 0x3461d28175040e))) (q (q (w 0x11c4103c3f70875 0x155e08887d2873f 0xe4c1cc839f1095 0xdf4322868e873f) (w 0x440db82590b3e 0xe7c26e84d90dba 0x21320dbc04509e6 0x1e4c4c381b70aae)) (q (w 0x1fc435e87cd12fe 0x1aa46cb885911ee 0x2e5c2f382e9001a 0x214c77d81210abe) (w 0x6de1d280d1108a 0x31e21cfc8df1df5 0x1f344f7868b1d5e 0x13cc424884511ee)))) (q (q (q (w 0x155c4cb884c8aaf 0x214c0db839f10b2 0x34435083a501a2 0xe940688d0912ce) (w 0x6de2c18d8281a3 0x84c01d85e11975 0x2a8c6c08e1b13a2 0x2e5c1488efb02ea)) (q (w 0x26ac3e5439f8abe 0xaf4070848910b2 0x39408488530d4e 0x155e6848efb001a) (w 0xe94068839f0e96 0x178431d46458bce 0x5ac2a7838b082e 0x37c41b780710492))) (q (q (w 0xc0c25181bf064e 0x1a8c16080e10612 0x3408480e50c8a 0x2e5c6848291073e) (w 0xe940ba855f1df6 0x321cfc5e701a2 0x1004555463b9ada 0x19c4337856b1526)) (q (w 0x241c47c877d0eee 0x8b429488f70fde 0xc2c193884f0356 0x236c1848303037e) (w 0x18ec06d80d501ba 0x3bec5cb88530522 0xe942af839f0276 0x377a1cfc5e701a2)))))) (q (q (q (q (q (w 0x274476780bb0076 0xa446c080690112 0x18ec35185568c77 0x3bec2af8b971a12) (w 0xe940ba80d1073e 0x11c422045578bce 0x8cc6ff46458122 0xc7424687df0d6e)) (q (w 0x1a2c327835f1962 0x1f743e689ef1de6 0x22ec3f887c111ee 0x39408480e1053e) (w 0x18ec006884910b2 0x157c5cb8d0902ea 0x155c2f380d11df6 0x155e1d2839f10a6))) (q (q (w 0xe4c1cc86451095 0x1224253884d09b2 0x343f8897f0aae 0x342442981750c76) (w 0x34477d855f172e 0x155e1d2839f0bce 0x342ab89971a7d 0x157c5cb8d090c76)) (q (w 0xe7c2f381751df6 0x3822abc3a501a2 0x3942ab84ab0582 0x179c31d800d0212) (w 0x2e5c77d80d102ea 0xe941cf8d090abe 0xe941cf8d0912ce 0xe9624a8ef0873f)))) (q (q (q (w 0x38a22abc39f10b5 0x9462e464588e2 0x1a8435486a51736 0x193e0e48009000e) (w 0x1f9a03bc37100ed 0x1ce439e898d14aa 0x9e41b486030706 0x20b442a88571356)) (q (w 0x28bc07146dd90a6 0x1d2e3508b9a8df3 0x1e7e6fa86030f3d 0x1f2e3fe84450da1) (w 0x64442488570aee 0x215442286dd0a8a 0x38c4bc86f902ea 0x1b746c48aae8dbb))) (q (q (w 0x1a8407189790c9e 0x1a942c88c0f0d4a 0x1b7635489790d42 0xe442a18d1302c5) (w 0x367c274849b075e 0x1b7408a8b6f09ce 0x1be64b286dd81c6 0xecc3f3cde3109d)) (q (w 0x1b7437c811509d2 0x1b760f6829c8767 0x2abc2368a290f11 0x16d43cf46f981c6) (w 0x160c37c885704f2 0xecc42d897910a6 0x1644607885510b2 0x25e442486a10d4a))))) (q (q (q (q (w 0x943a543b3908a 0x193c00483b3004e 0x133c26985728767 0xece35483b2899f) (w 0x134e0e4809518b9 0x245cd802f09d1 0xece35083b3022a 0x9b413781ed1e8d)) (q (w 0xece35483b28c9f 0x45461d46f992ca 0xecc3f386f90e97 0x1be60ae843a8767) (w 0x1be23cfc05f0881 0x1be6071849d09c2 0x20962da8323167d 0x1be6270879f0df1))) (q (q (w 0x1be241acc4f0329 0x1be6071849d02ba 0x2112420cdd90fcd 0x198417e826f1226) (w 0x21043918551098a 0x15dc2bf83a7189e 0x4440718be709c6 0x3437c869f0d46)) (q (w 0x1c8e3f383b30226 0x295a33cc2b90cf1 0x6fc54548418cea 0x9c43ff8d3b04d6) (w 0x1ffa440c175104a 0xbf441282711a76 0x152c26281770cc2 0x210442d88810af6)))) (q (q (q (w 0x57427184370cf2 0x1c8c222846f08ce 0x205434f858d0df2 0x214c3f3800d10ae) (w 0xecc07181130222 0x139a0bbc6a112ca 0x1be60ae8679893a 0xe443e983f1188d)) (q (w 0x34273849d0cba 0x28dc1d986f917ee 0x1a844b280e302ee 0x215a0bbc6a10fce) (w 0x1c8e4298859138e 0x1b5a3dac6030f69 0x23c448087cd09ae 0x21644d589ef099e))) (q (q (w 0x133e42a885b0b6a 0x1fb455e8b4b1795 0x135e2c187dd11a6 0x12245e546d79692) (w 0x225e59681629103 0x2f2a36bc6650dad 0x342a454c6b512aa 0x1f9635a87e5137a)) (q (w 0x4c2440c88109c5 0x133c42648bb8986 0x1a940bb885310ae 0x1bee37d8900899f) (w 0x2202460c26b1089 0x251c3d783930fda 0x148c2bb84450c4e 0x160c33286d70c06)))))))))) (q (q (q (q (q (w 0x215442c885b0b6a 0x38c267885310ae 0x1ff2267c6a502ee 0x11bc42488818da2) (w 0x325c0ba8577088a 0x1aa4071885710aa 0x356452948c98d4a 0x138a46cc0e302ba)) (q (w 0x145c28c88d918da 0xecc07188c90a82 0x34e2464c4cf02ee 0x294c2bb88d98a2e) (w 0x25e444b838d176e 0x5dc07184cf1192 0x225e089800c899f 0x1ecc6b088e71551))) (q (q (w 0x187431381a9034a 0x110c4708cff0c02 0xecc35583f91382 0x11bc22288530b6a) (w 0x1f9c42b857708c2 0x133c42c866501c6 0x10e45e5461d82ee 0x13845d344398c06)) (q (w 0x215435389c10c3a 0x122424f800d0872 0x111442985b512ca 0x1f9c42b857702ba) (w 0x216433283b301c6 0x209221cc177099e 0x1aac4e0884510ba 0x15dc237844510a6)))) (q (q (q (w 0x38c2bd81750fce 0x20541d98113001a 0x215c21c84e70222 0x1876267896502ee) (w 0x1a9c42a85831a39 0x10e427183930c3a 0x25940718577088a 0x215c2da817710b2)) (q (w 0x33fa21cc4cf10a6 0x2b8c55d8bbd04c6 0x2a3c21f83910226 0x1a9c07187bd097e) (w 0x211430087e48c3b 0x2f9c1fc89c119fe 0x18742738113001a 0x148c36b88550cca))) (q (q (w 0x21645f283b30872 0x259442987e710ae 0x1cca3f2c177099e 0x1ec44c6884918ea) (w 0x2704422885d0c5a 0x152c2738113001a 0x1114237815d097e 0x1b5c42a86a70fca)) (q (w 0x214c2da84390a46 0x25943f3885910ae 0xecc26780e302ee 0x1e9e3d38cfe8873) (w 0x6ac49482190e7a 0xc2c19688450ffe 0x215c3558f191382 0x5d423784450cf6))))) (q (q (q (w 0x15dc2718435192e 0x139c089800d098a 0x2f9452b81630982 0x10e442d81770fce) (w 0xecc267896501c6 0x1bc0a780668433 0x2f140d58195042e 0x160c30189470b66)) (q (w 0x3410c86a710aa 0x4441c98435086e 0x138c222846f0226 0x19ec2bb8c9709ce) (w 0x295c0b184c50982 0x21645f2843910b6 0x259442987e710ae 0x5dc1d980e3099e))) (q (w 0x8665db848482ef 0x1a9457a8c9d1b15 0x11b41d9896515d6 0x1eb221cc17701c6) (w 0x396c1d38a49083a 0x18f405488e0899f 0xf63 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(27,7416311777694326096007),(30,596751179678757247349001887889),(59,39881586462530488251073778030933573770),(62,72845492303143909704466573),(85,71334740848004539675189385),(98,1378133375638200343),(104,614087779472468488515769606238),(113,1835103),(123,465519862336850895076083253388),(141,117659959230615),(142,12618009843415447429145),(163,2139948428184489377798),(173,119859250954395),(174,123709286916303),(177,9187568551774012473544),(179,121508719665298),(187,131956831871071),(191,13651113095330338922551),(194,83572548182049),(203,4543695556892443121413238981492870),(207,2312459644814519774913872125100079),(208,2434171436620659544996268604776480),(209,222104838832168),(216,13208413748962376736809),(219,109412029908202684592807978),(222,747804643539490373091471999016),(224,6899893028269067485329),(245,74962330121229603585056975),(252,70124486732194071539032209),(259,986402681496584331),(260,13355924648406880313355),(262,777516413555760094553181634604),(263,32038674276311596202786826),(268,75264561576121164908560528),(277,1053944579064422543),(284,1819520777226526777),(291,544750745893543643508466991252),(293,8744693534779314937998),(294,8707655931444491026493),(304,100067437764751),(317,594281947880267333963476230187),(323,33851841631294956146851856),(332,131953275027600),(333,31435871654542306642878486),(336,1414162722278776874),(344,36272091640008663909163026),(345,14352080331592878678034),(353,75264635376617605081743542),(369,7674777888649368436870),(374,1085496168560730313),(396,13872496542763148828697),(402,118479157797546218477649944),(419,423370803921633306),(440,12685099164),(441,4746653366473757432139193024839814),(451,19109802627395240610011181250073182240),(452,220457719136328),(458,297137346941367964621597106216),(461,98967926169768),(463,74961887142613322434355294),(466,34759827421229969580310534),(473,12282028127),(491,1049431081818857606),(494,27506161805062804009533446),(497,127007620407462),(500,32039633624114613744893962),(501,599232500034115663481835536518),(509,579422437386256546727319519370),(527,995390085313699978),(534,12322906976431257542726),(540,1035945575932420191),(559,29017319088589939268976656),(562,31133455732197912253612054),(564,1121528814205788361),(570,123709286916241),(577,1008923428546789520),(579,72543814313632103021019278),(585,108203104088588605979025455),(588,6937420966373282454330931436748870),(613,73752592532275843088703636),(615,5030634339535196763576511657279695),(617,70729798237272470224715911),(619,943375294162898602415262359655),(643,36271058496239748084465688),(648,7708172336237054321208571025776666),(650,8154447287109476278470),(666,1837521980522823709),(668,1116992769454735392),(678,123709890822301),(681,63778184716348),(682,12618090910408166268998),(683,9150620989088540139614),(684,827014676888993628745944915982),(685,12765628834750780792858),(686,34760565381070958293868591),(688,1040449725315235974),(689,569517102945257196904988704902),(697,35063091988392191936053318),(708,4206335084795594637352),(734,113643491678315715204898855),(738,36271648864101102147436584),(747,1085484072322023622),(753,9150666051479267508390),(755,9150666050926625431646),(762,130305752514731),(764,16242204843),(775,33853944816841031007174696),(779,8855504637145870639246),(782,329432381917346057861109772063679513550943),(786,36574175444404037701009440),(793,12766200854575686836250),(797,4888602985113667842125120987603083),(802,1085487920612253835),(804,940939013525358918276846411805),(807,6899915548466227757198),(810,134702658117778),(812,134704335896755),(828,133605092925590),(833,2213825487468602114080),(862,3539038),(863,213856219643910),(864,8486466158039661658246),(865,216055242899462),(866,123155772473377),(867,213308745809960),(868,222652312666118),(869,136903493353653),(870,224853617901608),(871,3449143),(872,4169446089802912104465),(873,2842939),(874,3547451),(875,64984227434328242588016732),(877,3514641),(878,1080965627274166416),(880,3318039),(881,3186971),(882,1121528812594897041),(884,3318043),(885,113811198722191),(888,3318049),(889,3350817),(890,216057524879400),(891,75264524655624065786445995),(892,8966131047950527881366),(893,4219253741310097792545858974842955),(894,576949579437753854169768378502),(895,162181455118376),(898,3579078226248215167008),(901,569508639874179046496250413171),(903,16926990832651539952484374),(904,2482270),(905,34155991687194967395319822),(906,118211460325511),(907,3186995),(909,13355929156955920621615),(910,3350835),(911,3383607),(912,616564261504849560192244039702),(913,73148867559734887584563274),(915,3547447),(916,8929264565456276480169),(917,3383611),(918,423371354281492506),(919,113809252540462),(920,1085481323207401670),(921,1711434386572542012),(922,136355079839911),(928,3547457),(929,14430126215),(930,3099395317538511470598),(931,3187015),(932,218258695880776),(933,118211393020039),(934,222656742391880),(935,224306009833544),(936,64685206127272410331078795),(937,59485062437019035034756677438475403335),(938,1058459725174284427),(939,8486466158036507517062),(940,134704336044232),(941,3383631),(943,481935193277063182),(944,3514703),(945,132505110650929),(946,186372858675272),(947,1824024375511933004),(948,3383639),(949,34760011924705551143452694),(950,284755528881373903497283764246),(951,3514711),(953,9187564032779745624237),(954,3383643),(955,3416411),(956,3514715),(957,1022601344229814078840305811543),(960,61057026490673648194666635),(961,3023201),(962,100949254004974105169363023),(964,74962293200719307437859016),(967,34155991790795352554471462),(969,3449191),(970,1855545176065015868),(973,36271907132035531643879464),(975,936862535571259531),(976,3416427),(977,1103514961828012178),(978,3481963),(979,1052320066270887687625464479792),(980,1085494518957547718),(981,33853944816845430664527916),(982,74962293200719307437867208),(984,596758433233539810640071352454),(986,36574175489444979629482016),(987,409871001766641678),(988,13577312604388663763017),(990,121510196502728),(991,118210788909194),(992,3449203),(995,297140974715045566830726447156),(997,7711387603286522028064),(1000,299616551934922590019721297952),(1001,8486326530506415587462),(1004,1058460275534078091),(1005,126455515504777),(1007,544998783139414076),(1008,423371354281426970),(1011,14631419999),(1013,51681073430560),(1014,3383667),(1015,3407966),(1016,3440734),(1017,3473502),(1018,4243215057748501389391),(1019,1441184320109936669),(1023,95667176218673),(1031,131953073455153),(1033,842258351462817825),(1035,136351656902713),(1044,1085496716705276043),(1047,1116992773615460380),(1050,8301971691853759840400),(1055,1080949679992873053),(1056,9187573055373639852232),(1070,131951059410991),(1071,9150639005139001606187),(1074,9150593984536427307062),(1076,1117015865104793657),(1082,9150593984536695742522),(1088,5313171258815485009952),(1092,8265123242997524987979),(1099,968374535333167238),(1101,9150666047630171045977),(1107,55616380669045303061651592),(1108,35063092006408789804417106),(1117,7859263322892843270280),(1120,96768432914478),(1125,1094495120404390089),(1126,100949475365906288218857546),(1127,113813011112078),(1128,1612398074985767010),(1129,3383655),(1130,31435871654541756417302542),(1131,9150621011627119288416),(1132,8597218687773679739086),(1134,51680267993117),(1136,783720353071489158),(1137,932357836364963985),(1138,238048025903136),(1139,3449209),(1140,3088705),(1141,4464634540572849602592),(1142,73450914556265487358607560),(1143,3383599),(1144,13872496542763753201752),(1145,3506270),(1146,2842718),(1147,3383390),(1148,544992735825428536),(1149,3088695),(1150,436900847076114464),(1151,436900846807679008),(1153,131951059804241),(1154,3099395317540793450536),(1155,544999332895195192),(1156,3481959),(1157,4243233078744483151910),(1158,1040449725315760270),(1159,4464634545523806421080),(1160,1855549574715605048),(1162,932325396946477190),(1163,3039553),(1164,4169432586701953687569),(1165,4464621029226762076208),(1166,1053962173196869770),(1167,116562259992721),(1169,954876934080757899),(1170,1058448728514674830),(1171,11142297321521979711530),(1172,1441214006924009504),(1173,423369154989801494),(1174,129204092354606),(1175,118210788794503),(1176,98416425255046),(1177,747786514375139103323181146126),(1178,11142671148878353784846),(1179,11142887365099632590862),(1180,111225640025567413313937456),(1181,34456378341592113233592338),(1182,1396182408629731366),(1183,1085489020191482032),(1184,6125438744705404038538038238920710),(1185,175925820325936),(1186,118211527385238),(1187,34156139369264188121284678),(1188,1040432681274695830),(1189,2629947),(1190,931027632500442595834974175257),(1191,1044962122311065775),(1192,136905372786872),(1193,132506252337312),(1195,3514721),(1196,2892097),(1197,3579078221850168655904),(1198,3481935),(1199,132506252288160),(1200,3121473),(1201,12322934001327489499150),(1202,14631485535),(1203,120407060603014),(1204,2892123),(1205,3416379),(1206,707150362641645626),(1207,102814874558598),(1208,4280068013498871275549),(1209,1013431426891784399),(1210,1040449725382910154),(1211,3481903),(1212,14362984543),(1213,4464630028177397710880),(1214,2629943),(1215,3449175),(1216,3088727),(1218,3800452647788931833870),(1219,3547439),(1220,1040432131183337622),(1221,29319845722928921377816598),(1222,3416445),(1223,36269877760486248263516184),(1224,1121496924475826326),(1225,213310893555784),(1226,29319919527920163138961440),(1227,120410953146515),(1228,12550070355),(1229,1053955568677118034),(1230,1044962120432017583),(1231,1040432130981970062),(1233,128653330300989),(1234,8892344067255361183910),(1235,13208413754460270542886),(1236,128650578813027),(1237,133056611278947),(1238,8634085096041432768608),(1240,842269899086766219),(1241,932347939015483531),(1243,118211795402899),(1244,9150670557827942449320),(1245,842274297670213779),(1246,3481969),(1247,123159933321309),(1248,8855495627750747005067),(1249,1080987070167130256),(1250,3383659),(1252,1040445877024571527),(1253,16242204891),(1254,1441182670238515217),(1255,8634058125027579117706),(1256,6494024117452704669832),(1257,209460992081952),(1258,522468138336845856),(1259,522468138068213789),(1261,4219246331805963177450369021198472),(1262,7933036814229268979851),(1263,8523413684433464967302),(1264,6789122481387425939603),(1265,7674750867052342616200),(1266,4464621029226762141752),(1267,4464634542775094444088),(1268,17833685210871661313736710),(1269,1918659564040838266886),(1270,32340684347767820887670790),(1271,16643956851),(1272,3416435),(1273,132506990542897),(1274,11142315338119445266446),(1275,1117021357562339383),(1276,3947868969992529780750),(1277,4169446096401391386672),(1278,936862532081139847),(1279,1666398390298755122),(1280,1053944579265749130),(1281,127558851551271),(1282,132505379938511),(1283,8265082711149895884847),(1284,13208332681418425950255),(1285,8302003221998886633617),(1286,11585073225236054728730),(1287,1058466322848465038),(1288,1441218404903419936),(1289,111225640025575111036100625),(1290,1630427866859126826),(1291,1040455773166624934),(1292,34758831188952601950683158),(1293,936859236700323945),(1295,103915594293390),(1296,96218677321870),(1297,109411771653779054783848495),(1298,32644945066126123295170586),(1299,1103514963975757970),(1300,1085481323139809415),(1301,3948026603128125538351),(1302,13208990254245236981830),(1304,132506252443855),(1305,1711429987989159996),(1306,101167351906355),(1307,118211393167510),(1308,8302003220902328230038),(1309,936862535235461255),(1310,1657386792460615728),(1311,114363102093451),(1312,123709890977992),(1313,936862535503896711),(1314,1360178899908419598),(1315,1080963428250878096),(1316,9150670557827942711496),(1317,34156102444244794721402912),(1318,118209782145162),(1320,136351858401432),(1321,136905439903956),(1323,1121530463741853896),(1324,1914089222441615402),(1325,1914056233065988110),(1326,1085491219147604166),(1327,299616854830509825973505589292),(1328,132506252378321),(1329,69823804979453883109982342),(1330,15101173920),(1331,1058466322915647686),(1332,16712106153),(1333,1080957378722119729),(1334,828762948898070675),(1335,544998783139381304),(1336,436900847076180000),(1337,423388948615282714),(1338,481935743771099215),(1339,53332421525578),(1340,175925618802717),(1341,1080987619922919581),(1342,130307833176236),(1343,7505387856700126030729720984199195),(1344,1630365194696540234),(1345,109412682498185),(1346,109413823348873),(1347,1121528813870252208),(1348,1085496168627806416),(1350,8523206506205483950226),(1351,129206845071506),(1352,1040449725517127830),(1354,29319845736440270149648410),(1355,1085494518957400233),(1356,12987052816778052313120),(1357,1035925232752582790),(1358,436900846807285789),(1359,63778922938460),(1360,100616656593031),(1361,1085468127255666827),(1362,616566985867583821208428707872),(1363,114363102478471),(1366,932356183674699911),(1367,1085491219147604103),(1368,1950088878576943126),(1369,1035946125889749192),(1370,8486466158589753508040),(1371,13577312604388260962351),(1372,8486331036855090659496),(1373,15906644173),(1374,13208413754460270772294),(1375,136904701657257),(1376,1040455771153162409),(1377,4280153591239116816464),(1378,13208386729564038815782),(1379,8560329705974331457736),(1380,1040455772629491847),(1381,136905574195431),(1382,62870046267194771252543623),(1383,71032878418060948539039944),(1384,1080992019110232231),(1385,207261968826400),(1386,3948026620171965292614),(1388,127008023134415),(1389,1121528814205984976),(1390,101167352135815),(1391,118211795427475),(1392,53332421574688),(1395,508965588073840688),(1396,4169450593402606714912),(1397,8486488679886492393677),(1398,1950089428668399638),(1399,1657386792527724561),(1400,70730683825120790760251596),(1401,8634058125577939419334),(1402,1085496168627699916),(1403,27448025128),(1404,1121529914053157077),(1405,4169432579004030124064),(1406,508965588745044048),(1407,208914457788445),(1408,544987235649716256),(1409,3911169165215450349574),(1410,1013430326641533073),(1411,1053937981860438159),(1412,9187307273168448094256),(1413,36574175471422334782791712),(1414,127558852591655),(1415,127006881423399),(1416,127000640020519),(1417,264944558653512676857186967592),(1418,9187564044875917402320),(1419,1040449725516931207),(1420,916150591401302634678472015922),(1421,51681073496096),(1422,14020610977884839313457),(1423,1032477055856009047308482863186),(1425,4746653365566915466453483746058440),(1426,792729753094414482),(1427,1666466560019808338),(1428,33853797224871843798024232),(1429,127008023118031),(1430,8486488680436583743688),(1431,1058470170803388525),(1432,4169455099202062680104),(1433,1441288786331041821),(1434,75264524642109967228846280),(1436,16711614581),(1437,1711504753772953657),(1438,51681006321696),(1439,4169432579003828797472),(1440,1278013),(1441,1441218407722090521),(1442,229255959904348),(1443,8671005660219421368459),(1444,14020070494803673833564),(1446,104580015920006067334496327),(1447,1089990971021230278),(1448,1085494518957662409),(1449,9187573052624927908041),(1450,132506990485703),(1451,96722957962790931347734560),(1452,118210789040281),(1453,12322848430735546228806),(1454,62871706699349633019265160),(1455,208914994790459),(1457,14429634631),(1458,1630361895557636173),(1459,198465338834984),(1460,4464548966684787441689),(1461,64987585052536518210691208),(1462,127008761258150),(1463,127008022913159),(1464,226503153811488),(1465,118207768879242),(1466,63475173277808086433841299),(1467,1441218408795824169),(1469,1085468127255675049),(1471,114859759324594629203525692),(1472,1657386792259428429),(1473,1089990971021205705),(1474,1089998118048161993),(1475,179773641162792),(1476,14429085719),(1477,1666466566462398514),(1478,1094477526137757862),(1479,136905439903965),(1480,121510733349021),(1481,136904768422005),(1482,32038452888361113923944458),(1483,15033565217),(1484,75264524642109965081100456),(1485,8929061901822569136274),(1487,136905574121529),(1488,1121528814004502732),(1489,1121523315976560841),(1490,1585320400987529296),(1492,1121529364297343197),(1493,136905439977673),(1494,101716906614956),(1495,175925820325920),(1496,8597223188072423153814),(1497,175925820260384),(1498,31131758528153741401669642),(1499,136905439715529),(1500,17531343052985563827470346),(1501,522480785271013458),(1502,8929174493463661822102),(1503,842273746773524627),(1504,136905506611381),(1505,134706416484541),(1506,136904768413865),(1507,6752269527285920612497),(1508,15101173963),(1509,13651113095330943262802),(1510,436900846807416861),(1511,9187523510829667696793),(1512,616566985867583821208428699680),(1513,136905573720217),(1514,53199119357155448965939336),(1515,1044962122311327951),(1516,113809252556943),(1517,9187564044322335940742),(1518,224857711607857),(1519,1666395090622799925),(1520,6937391252185562137352696987500616),(1521,1711434386572542011),(1522,1089990971021189321),(1523,114363102224523),(1524,968388282986676362),(1525,64383048328715367900954771),(1526,6368958884011645846577117779017768),(1527,114363101986891),(1528,127006881923177),(1529,8855486620551492485288),(1530,56825306493165181198278796),(1531,133605092679827),(1532,1085496168627699915),(1533,1058460275534569670),(1534,9187564044874306650313),(1535,9187564044874642219212),(1536,1085485721589465289),(1537,1085495067505270953),(1538,8634058129426297249993),(1539,133606837706953),(1540,9187564043226314367183),(1541,8855274904080005603375),(1542,13208332681419164295238),(1543,1040455772629557383),(1544,1044962121035997319),(1545,127008023109779),(1546,136904768299161),(1547,136904701190297),(1548,792729752825897095),(1549,1842005786189193256),(1550,936862535436583047),(1551,12618090910408166268950),(1552,1711429987989159965),(1553,1094492920844198035),(1554,995415928132460742),(1555,8523409193480704622799),(1556,1072111691360620170398830813226),(1558,111829918476942290041921591),(1559,4464639049123836264488),(1560,111611974123661),(1561,104575551798932480008347677),(1562,931005871208383140415272714336),(1563,116008611299462),(1564,116009685147786),(1566,83568722632727),(1567,544988887332945945),(1568,579421832554398342737652990090),(1569,1711427238203187229),(1570,7626485627525553365355790273511464),(1572,175929981050912),(1573,1711543786435682336),(1574,213308745850927),(1575,123709018407069),(1576,1441184319908610073),(1577,222104838873135),(1578,1058459725644292241),(1579,1085463729074946190),(1580,932356186829086859),(1581,8486322025257252274310),(1582,8633913992245169733770),(1583,1044962122311000233),(1584,8117409665079062012051),(1585,8117414157133615882380),(1586,1049465169229701254),(1587,1040428282691272873),(1588,544755278406032920444406988938),(1589,11585037213481465929757),(1591,93469629595694),(1592,788223404419432497),(1593,1878064824006098994),(1595,1794162),(1597,423364756406353958),(1598,11437499272096421175334),(1599,936862535705018507),(1600,128107534688406),(1601,599232499111764944048062873743),(1602,127008760782983),(1603,1693419988063158328),(1604,1441184319505956881),(1605,1657439569421631536),(1606,113808983597131),(1607,1085496166949920910),(1608,1121528813870399654),(1609,123708950970525),(1610,123709286899872),(1612,1053963823470960778),(1613,13208990287230585815110),(1614,1049465171377447046),(1615,71333560143779537324466315),(1616,1121520016569270456),(1617,13651113095330943262770),(1618,1085496714558021774),(1619,113259361722383),(1620,13577312602188029493265),(1621,423364206314962958),(1622,12986944728738331623453),(1623,73146875099735434166681735),(1624,51681006338090),(1625,17531121683048928624328710),(1626,56826413423925238221193362),(1627,1089992620489990290),(1628,130307833077932),(1629,1085496168627437740),(1630,842269348727054478),(1631,8523328107792261324935),(1632,8523413693231168536710),(1633,1094503917571063974),(1634,101716571013289),(1635,127008760193063),(1636,995415378779332754),(1637,8043735295270132564114),(1638,6862977020473640075402),(1639,824254950485901447),(1640,6789217054780376113288),(1641,1085495068646342832),(1642,833266548525547670),(1643,133605092409491),(1644,101716571005070),(1645,968374537145409671),(1649,1013429777154179228),(1650,56826413423925238221193367),(1651,8486321992267675230262),(1652,121510666248348),(1653,1013429776415981724),(1654,15704399981),(1655,72846340763301508094984358),(1656,968389380820631698),(1657,1040455770549117063),(1658,96217066512527),(1659,127558852501670),(1660,96768768532615),(1661,1085466478122492072),(1662,132503232192687),(1663,1062978720112394410),(1664,75264561576132708304060583),(1665,6789226075725338370219),(1666,128106460790951),(1667,1053944579802652841),(1668,10469777441),(1669,13577348635934797389871),(1670,132503232192657),(1671,7416311777694326096017),(1672,1121528814205984944),(1673,132506252443860),(1674,119853948723275),(1675,130304208887976),(1676,132505379938449),(1677,1103505618394939548),(1679,599232500292500700848365093064),(1680,14630527069),(1681,1121523315976298665),(1682,981896331680506002),(1683,1013423729169260689),(1684,1117024664621293736),(1685,74962293200719306162569384),(1686,1117015863091470423),(1687,1117015867252736089),(1689,6752314571529672384654),(1690,8855450586257318068368),(1691,1103483076057931942),(1692,1049465171444646094),(1693,96768768655499),(1694,8929061902373466046630),(1695,117655865139289),(1697,1085491219280551951),(1698,1925234),(1699,128104850071694),(1700,8634058125027780444298),(1701,1121528814071316649),(1702,1121514518809747640),(1703,918845935957803149),(1704,6789217058629136621704),(1705,134706416558269),(1707,8744810635517526139046),(1709,74962293200719305290121384),(1710,1058457524674879630),(1711,1085496164869308521),(1712,599232499111769452597506064552),(1713,8523413690482456576143),(1714,599232500292500697545736077446),(1715,74962293209700666021634215),(1716,4746653365566915461945481910894726),(1717,69521130766643865874161798),(1718,792729752087707787),(1719,8855450582408893153424),(1720,1121523863249158325),(1721,932341339932188806),(1722,936862533691826311),(1723,1121523862846480534),(1724,1053967119656853683),(1725,9150639029324163661929),(1726,8671005660219421343883),(1727,1062225701984066208323351543830),(1729,13355924648408021327914),(1730,1094498968359288949),(1731,128103306305670),(1734,968375087236792473),(1735,995415928602190022),(1736,38884584388056541050793358869004468358),(1737,842273747646120104),(1738,134706416476340),(1740,18438258805648117498970122),(1741,75264672265609850461593800),(1742,13872496542763753201720),(1744,1085463728873414798),(1746,896317493198766215),(1747,1094477526137757831),(1748,6899911046515666509959),(1749,1925178),(1751,16242204859),(1752,1089998116705755302),(1753,6936818042713054306451),(1754,10403111055),(1755,1990714),(1756,1531994),(1757,14765654112),(1758,101167351849095),(1759,136903225057464),(1760,1103498469489172659),(1761,6936818046012461760659),(1762,118209782145048),(1763,968375087236792467),(1764,1040432681274720431),(1765,1670901989926207548),(1766,8080516174183870578843),(1767,126457662332999),(1768,1990762),(1769,933994),(1770,11437499272096421175318),(1771,136901614297260),(1773,828762948898177171),(1774,8486484121854260568154),(1776,85768014356507),(1778,1085495067438088337),(1779,1441214007192444960),(1780,11437247068317056942099),(1781,1819518574713471015),(1782,968358042658816138),(1783,1121498024188764299),(1784,4543799557155107736773363735101585),(1785,1053965465691201632),(1787,4169446097500835807249),(1788,222657614946376),(1789,1441218403963764753),(1790,36272091640024608841080881),(1792,224306882388040),(1794,828762947891437703),(1795,1040432681274515591),(1796,6863017558368784269427),(1797,15053088161831360036940),(1798,10847144907794660253719),(1799,74962256293718159898493070),(1801,940945655496914586780666634288),(1802,74054823978158554413744268),(1803,6125540256393235927987932551790632),(1804,1040445877024596103),(1805,1058442681200550027),(1806,1914089222441812010),(1807,12987016787981838319633),(1808,932341891634380939),(1809,824255500577259655),(1810,932345739992227975),(1813,97313087774752),(1814,8892389113150192607367),(1815,1121530463808970936),(1816,1085497267669303441),(1817,123708950970513),(1818,123705796829329),(1819,132506252337245),(1820,1657386792259280913),(1821,9187573055923462873297),(1822,8486515704233438339277),(1823,123709286514833),(1824,34155733450810477590773809),(1825,1049465169229701263),(1826,123709823811791),(1827,1121528813467541680),(1828,4243174508307478405146),(1829,11843327642267988451354),(1830,508958438899179552),(1831,16309207135),(1832,123709018022033),(1833,891425031574052344718489354278),(1834,136905506594969),(1835,11142099159290017587238),(1836,1085495068646301872),(1837,614091105900292572028834799814),(1838,3579087224650907131951),(1839,11585046203638290464813),(1840,11585037196439035723823),(1841,72845455256526777952116878),(1842,1040432681274704047),(1843,75264561576132708304052391),(1844,111829881547431942942285874),(1845,8633913992795529773222),(1846,824242854582894726),(1847,7416419864085382987921),(1848,1085494517279621265),(1849,508958438966288416),(1850,936862535235256395),(1851,4243233078744483184682),(1852,7261399777570449922909246547361830),(1853,103916131229862),(1854,931039112868096016611281748041),(1855,8929061902373466005673),(1856,123709823328401),(1857,132506252378272),(1858,13651135613328006242354),(1859,103916399558813),(1860,824254950418817166),(1861,63140195989465449921002314865865793583),(1862,96768164479022),(1864,1441182120080048145),(1865,66497856824778177679360139),(1866,1711431636585504828),(1867,113260167282749),(1868,108202661326189092844003375),(1869,1121528813870096557),(1870,932341341542989959),(1871,1121523314097201318),(1872,1103503417291497651),(1873,423369154452783121),(1875,1121528812259319953),(1876,788225053955334286),(1877,842269349196734606),(1878,12618469225971206258775),(1880,4169401061505166336032),(1881,1116992772810154000),(1882,96723215973965194959642656),(1883,224858248552505),(1885,134702188167317),(1889,6493974569610130817105),(1890,436900295977967656),(1891,119859250946183),(1892,72845418363038630533013646),(1893,66498483964537087903039633),(1894,39216688545572550453213186462837874828),(1895,66196547657538609962229900),(1896,55617266144289887205113992),(1897,136905372401833),(1898,1094492919233421465),(1899,6789217058629136621718),(1900,4464621024276342235168),(1901,62870046285209169762017416),(1902,9187433414645045977267),(1903,13872496536165609562167),(1904,1121498023584923801),(1905,7859141725703172726934),(1906,111829881506892948957519927),(1907,1053962166686457949),(1908,707145415577936006),(1909,435803256654173686345998860422),(1910,1824007880823758854),(1911,936862535504150543),(1916,8855491099955487432747),(1917,10201341985),(1918,7140022264638931450027755482890272),(1920,1116978477548707933),(1921,69823804979456082334638231),(1922,8929075414271926919334),(1924,1008927827197329617),(1925,62870636653077122505597064),(1926,8117553796212875042955),(1927,9039994594235728453839),(1928,127008023109782),(1929,1103514962096447634),(1930,8892384612846214152361),(1931,1094492919300546713),(1932,616567288431679147526644490420),(1933,1035937327380496551),(1934,8523332624588108914823),(1935,13577312603838504894481),(1936,9187518998431128805529),(1937,522479686363365468),(1938,1040455771018895529),(1939,986402131471908998),(1940,8855401009271242760281),(1941,7896044216647773003834),(1943,435805674616520401644369838214),(1944,123705595469969),(1945,123705326968925),(1946,8486484108109022879815),(1947,842273747645841542),(1948,74962256293718160435437736),(1950,72846267097939996992471174),(1951,8671005660219421614219),(1952,614091105900292554434501009580),(1953,584378731421040985658298343599),(1954,119857236893723),(1957,36574175471422334178689049),(1960,1360149213027319846),(1962,837753100084658209),(1965,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150428c8c010721 0x5dc0718a310a86 0xa4c78547e58872 0x654006808b0356) (w 0x44c0888a850652 0x12fc26284e70d32 0x17544a98af30aa2 0x28c454485d3189e)) (q (w 0x1546071846d0766 0x1040ca832f16d5 0x2aec21f863d0152 0x313c2a8838f1792) (w 0x133c54485d50ba6 0x1f941d9843908da 0x38c0bb8a3112a6 0x3441481948153))) (q (q (w 0x187427381130222 0x2a434f8be5189e 0x10e43f289531462 0x5dc071846d0766) (w 0x38a21cc9790153 0x34e454445518aee 0x1f9c2a886a50a2e 0x187621c80a902ee)) (q (w 0x29823f2c3cf0775 0x10e405487e7165a 0x38c0bb861d08f2 0x38c61385508153) (w 0x5de054897912ca 0x10e6220805f0ac1 0x2a41d989750762 0x145c271461d82ee)))) (q (q (q (w 0x15041c883ad104b 0x38c2a888298a86 0x18743f381770152 0x15ec23f819482ef) (w 0x126c27381110a82 0x25e423984790722 0x5dc071846d0fce 0x21146a189f88c3b)) (q (w 0x148402f8065133e 0x1a940a8884910aa 0x126c054861d0d52 0x15ec0ba8997001a) (w 0x11e41c8854112f2 0x1ff43f383b308e6 0x5dc071846d08fe 0x18743e588568c3b))) (q (q (w 0x1a9442a86a91092 0x1f2e3f3817702ea 0x211413c82050d05 0x215c05481ad0396) (w 0x215435488490c3a 0x2bea341c7e70d4a 0x34ec2d9884504f2 0x2cc1af86830b52)) (q (w 0x187442b84450152 0x340ba86a91092 0x1f9c4bc8177132e 0x1a942c887cb0766) (w 0x1a84071857b0fce 0x25e43f388290fce 0x572341c0a901c6 0x38c56c87cb8936))))) (q (q (q (q (w 0x20a634180a902ee 0x2b640f58f030d31 0x964587862c9193 0x1f143e18987137a) (w 0x1f0e0bb84450152 0x1a642d9830b167d 0x192c332885b0d2a 0x1fc422885d0f86)) (q (w 0x16442fb890d18b2 0x12240ba88c90b02 0x3c3c2b0857b09d2 0x20a442b885915b2) (w 0x187422283b30762 0x5dc341846f0152 0x2ecc42445f781c6 0x217451e87bb0e82))) (q (q (w 0x38c341846f088a 0x5d430e885702ee 0x317403085208f87 0x16c421b8435133e) (w 0x5dc3e188450396 0x21544b280a90d06 0x1a6479c48298b22 0x2ef46a38119024e)) (q (w 0x21140e5894f0126 0x1284260800d0f86 0x21542c8857b1052 0x259435486a502ba) (w 0x5dc1d980e30bee 0xece05486830c3a 0x304c56c8973196d 0x17de0bb80e30152)))) (q (q (q (w 0x38c2fb897312c9 0xece1d9868302ee 0x2a40ae849d15b1 0xecc07181770d06) (w 0x1ca2054c3b31c9e 0x2a442341779582 0x2c06a83fa8767 0xc544a8885a87f7)) (q (w 0x45c093835f1432 0x1d0c27380fb07f6 0x2a40ba8d130936 0x38c23983b312f2) (w 0x11e42bd8a61165a 0x148223cc97901c6 0x33c406a83fb081e 0x126c4bc80a909ce))) (q (q (w 0x1b443fe84751d02 0x21544bc80e302ea 0x154423c8857088a 0x216435286a91092) (w 0x16b21fdc0e30af6 0x1ada23cc5b3035a 0x245c32545ad93a6 0x187618a83b28bef)) (q (w 0x212442a888110ad 0x28c4222846f02ea 0x1aa435285770af6 0x21621fdc3fb01c6) (w 0x28c407146838cca 0x1c8a3e1c3fb0fce 0x215c33287e70df6 0x1bee42c88530b06)))))) (q (q (q (q (q (w 0x6c45b283c31209 0x1f3446989c50b32 0xc541b283670d1a 0x1b5c26b84b90d6e) (w 0x214c2da85830df6 0x1f0c42b81eb0c06 0x19941d987e712ca 0xfec42a885910b6)) (q (w 0x16f465143c38b22 0x234c3f688e70b36 0x160c31387af0f66 0x7ac30188530b6a) (w 0xf0c222846d10ae 0x259407188550b22 0x216c33283b30fce 0x15821e1c3fb10b2))) (q (q (w 0x135e4ba83f90e2a 0x1d041c0835f1b55 0x5d418a868d0fae 0x135c42985b50af2) (w 0x25940718a3110ae 0x216c33283b30fce 0x16f61fd83c310b2 0x158404987ff1421)) (q (w 0xec427483b3004a 0x1bee0ba89650fce 0x16bc40a85b30631 0xecc00687bf125e) (w 0x25943f38c130762 0x243437d857a8633 0x1d043e6831907f2 0x122432587c50fda)))) (q (q (q (w 0x38c0f58ad90b02 0x1f9c42d885912ca 0x1ff218cc3fb10ae 0x26f431686fb850a) (w 0x16d418a868d0faa 0x11bc42b831910a6 0xf0c2de844508da 0x1f9c071885b0cca)) (q (w 0xc661fd83b310b2 0x1a640158127022d 0x3c3c6098a1709d2 0x25943f380a90762) (w 0x6d432788448787 0x119435583b3035a 0x251c2d9869d0616 0x138c07d8393086e))) (q (q (w 0x160c260867b09ce 0x180c1e1885314ae 0xecc42c88550b22 0x57442b8445176e) (w 0x11963f380e312ca 0x17ec59f8c71101d 0x168c08b8025121a 0x1a5418581270b66)) (q (w 0x304c1e184e90d32 0x259405483b11e1e 0xf0e3f3885702ea 0x21140da885d0f1d) (w 0x1f9c2d98bf31a8e 0x16f642988570766 0x1c3c39281fb0f4d 0xecc0da885d05e6))))) (q (q (q (q (w 0x6aa327c85310ae 0x211462d821519b2 0x16f434e830b0c9e 0xe4c21b84350152) (w 0x139c271874301f6 0xf0c52b84c10cf6 0x1114237815d08ca 0x15dc5db857b1462)) (q (w 0x1f9c4b280e30632 0xf0e350831987f6 0x15821fdcc3d1099 0x11964ba8af107e2) (w 0xbc4346829f1b09 0x1ecc39388e7062a 0x216c2da86270f76 0x214c2c688410c06))) (q (q (w 0x215c24e80fb15b2 0x11b4233815d0df2 0x38c42a8551088a 0xf0c4b283b30fce) (w 0x1a7c18c43c38632 0x22a442943198786 0x122433185cf0c06 0x353434c869d10ae)) (q (w 0x148c30e885b1756 0xf0e18588590632 0x239c17984790d19 0x3ec3f487e30e4e) (w 0xeb442b84e91692 0xc6429180e305da 0x11e633288550766 0xc642a18d3915e9)))) (q (q (q (w 0x16cc5ab455181c6 0x18043a087cd0d1a 0x2f2c45487c50fda 0x1b5c42b85510912) (w 0x19942bf81750a46 0x2154429831901c6 0x150c2a0839108f2 0x236223cc0e30632)) (q (w 0x11e442d8a530b9e 0x21541e1859110b2 0x38c2a185410722 0x14521e1c6a50632) (w 0x15042a18391074e 0x1a8407183190786 0xe441e688248787 0x38c18c85410a86))) (q (q (w 0x151441643c38786 0x275a23cc31901c6 0x148c4a981750c3a 0x38c341847912f2) (w 0x2d1223cc3c30632 0x1a3442a87cf0c06 0x148c42985b50d4a 0x145642b83190d06)) (q (w 0x169c30185b313cd 0xea4533859110aa 0x11e442b861d0a2a 0x25e44b985230d06) (w 0xc642a085430722 0x2fca23cc3c301c6 0x173c5d585d90a32 0xe4423c885b14a6))))))) (q (q (q (q (q (q (w 0x25e418c85410a86 0xf0e35083c301c6 0x133c4ba841115e1 0x259418c80e308da) (w 0x214a23cc3c30fce 0x11e442b81eb0dae 0x216c29188550b22 0xc644b287e710b2)) (q (w 0x25d452444cf8786 0x36aa28ac411083a 0x1ad43f487271baa 0x187452480fb0c02) (w 0xe4425f84d709ce 0x2594291846d0a2a 0x38c18c86650766 0x14561e187e710b6))) (q (q (w 0x1fb41788b8913fd 0x1a343eb87cd0e4e 0x1a9c42482a90c3a 0x16d433283b312ca) (w 0x135c1e1885710a6 0x2f94267851510b6 0xf0c42c89650fce 0x1a3447d8dd48a87)) (q (w 0x1a9c2da88490c3a 0x139c56c80fb10a6 0x215c2a1815d097e 0x2f9433284cf0a2a) (w 0x1f9c4b2831901c6 0xf0c42c885b0766 0x21543da8844899f 0x198228ac61d02ea)))) (q (q (q (w 0x342548d911262 0x1634054851513ba 0x16d430e89e70cc6 0x1f9c267846510a6) (w 0x215c42a860312ca 0xf0c42d80e308f2 0x1f9c38a83190a46 0x38c2bf83c312ca)) (q (w 0xf0c3f38965180a 0x1eec30e8aec88f3 0x16d43308627053e 0x2b6430188530b1a) (w 0x215c24e84c501f6 0x1114236815d0df2 0xc64071885508f2 0x133c42d83b30fce))) (q (q (w 0x133c34f83c312ca 0x97c6d9800c88f3 0x212412c88450126 0x139c65182a905d6) (w 0x1fc138898713e2 0x18f43cb87910912 0xb6c2cc8573087e 0x19fc1c98411083a)) (q (w 0x354c2628b4f0722 0xecc18586990cc6 0x21642c187e70e2a 0x259423c8b8f0b66) (w 0x962267c3190786 0xe4403f841d13e6 0x139c3de84bf087e 0x261c39382f301f6))))) (q (q (q (q (w 0xc640da859b0f2e 0xf0c4b283b30fce 0x42c1988cd08a2b 0x6ac1488041032a) (w 0x277453e800d0c7a 0xc642bf80a9134a 0x11e43f38715189e 0x21141e1896501c6)) (q (w 0x175426785150a87 0x215442988590b06 0xc645c78c650b66 0x1f9c23c871508ca) (w 0x133e05483c312ca 0x133c28acd9b14ad 0x11e438a84650632 0x133e1e189650fce))) (q (q (w 0x1fc13888d50a85 0x297421f863d0726 0x214c1d98411083a 0x2a2463285b30baa) (w 0x38c38a84650632 0xf0c4b287e708f2 0x131416145438152 0x11e418c80a9093a)) (q (w 0x962161c3c312ca 0x215c1d981b504f2 0x139c08581948aa3 0x238c049800d0952) (w 0x1fa44c38551108a 0x1fc30186630d6a 0x150c21f885714ae 0x133c16183910822)))) (q (q (q (w 0x1c5423288530b1a 0x313c2bf87e70a46 0x38c18c896508f2 0x88a161c3c310aa) (w 0x107435385ff17ce 0x19fc1c881a90822 0x1ec42ff4223898a 0x1196208841d087e)) (q (w 0x138c07d83930535 0x11941c884bf09ce 0x211411186990616 0x214c38a857f0766) (w 0x1f9c16184d70b1e 0x259423c8b8f0b66 0x88e07183190786 0x104420e8f430c79))) (q (q (w 0x24414889da8537 0x361c0058195066a 0x139c34c8127022e 0xa6c1c884bf098a) (w 0x2a45c785d50446 0x135c62783190afe 0x11e43f382c30e2a 0x1a7c1e1896501c6)) (q (w 0x1a7c0b142238586 0x135c1118a57098a 0x25943f383190586 0x33a2111c4790786) (w 0x1c5408b429b831e 0x2f946118a370536 0xc64054857f0446 0xf0c4b280e30fce)))))) (q (q (q (q (q (w 0x131456c8a568153 0x11b4233815d097e 0x25943f384790152 0x2a607183190786) (w 0x24f2071c4530da1 0x1a9c57942238546 0xb0e14289fa8537 0x1ea18cc3af09c9)) (q (w 0x1ee05b80bd0486 0x16a41d9c1e51a95 0x1a721e1cb990b92 0x2afc2e4867b066a) (w 0x86c62d44659596 0x133e1fe844288f3 0xb0a26bc3cd09c5 0xb7c07c42c386d2))) (q (q (w 0x23da07cc131026e 0x23d42ad44e58152 0x15460548b3c8a87 0x16f613885739092) (w 0x2a429cc35f0a71 0x13a2327c8490c3b 0xc22341c029004a 0x139c274865d0e6a)) (q (w 0x21546f085428cbb 0x2a434f884f1096 0x150e35188490a46 0x213c4258ad510a9) (w 0x14e236bc0a90d3e 0x15d4544854d0ba6 0x2a42a1869f02ea 0x14e62a1854b1d06)))) (q (q (q (w 0x215442b80e30ff9 0x1be60c880e39096 0x1a7c29c81750a86 0x1c3e4cd884e8a73) (w 0x1c9627187238912 0x15fc2a6869f079a 0x21242a185230a72 0xf3c39245398d46)) (q (w 0x148c2ba8a890a9a 0x1c962a58a610afe 0x150c39281750df1 0x60c40a46f98d3e) (w 0x1ff408880e30e6b 0x1a7c2a68475128a 0x14e437c857f0a96 0x212434f85430e4a))) (q (q (w 0xd7c5b440e38d46 0x14e62418f0888eb 0x1cdc3ee8b1d1285 0x2d34216454386be) (w 0x2a41f0875b0eea 0x3c5c197865c8df3 0x38ac31e465d8222 0x34e425f854f083a)) (q (w 0x14e4544861d162a 0x2052392c0a9172e 0x2a4428885b08ea 0x21423adc65d08eb) (w 0x9c4422884f0342 0x6ac25f87730516 0x2c542ea8bc11a72 0x2e5c392875b0d02))))) (q (q (q (q (w 0x2a2430f86430a46 0x68634f80e30a72 0x1b5a0c2c18510a1 0x153c25f84e30726) (w 0x150a29cc445082e 0x211c42d88f7062a 0x1c8c69c45438152 0x148c5448543162a)) (q (w 0x14e607185390d3e 0x34e40d584bf0dc9 0x11d458a85d51782 0x1a7c544865d0a46) (w 0x150e29c81a101c6 0x2acc0888acb08e9 0x153c25f84c509ce 0x14e42a1841708fa))) (q (q (w 0x6860d080e30a46 0x215a23ac6f90f29 0x113c23a4539889e 0x213c42a835f10ae) (w 0x1a7c29188511096 0x1a8c42480e30342 0x156c05488f481c7 0x11d60548a708343)) (q (w 0x2b2a2a1c2710aa1 0x6d4655465d8cee 0x105c49f46d78152 0x1c8e2ea8bc48df3) (w 0x215a392c32f1b19 0x1a0c566475b99da 0x1e463ee8e948f1f 0x288a3cacdf31161)))) (q (q (q (w 0xf8454047978c06 0x1ec623d8e508f4f 0x21423d9c3af125d 0xa4413647b59a12) (w 0x1f3e1488e708f87 0x1f56072810b0261 0xdfa29cc5391095 0x205c1c247d784f2)) (q (w 0x1fae05487ea8fcf 0x2c6a412c3691085 0x5e441648298152 0x114c1614841902a) (w 0x210e0d28f148587 0x3062388c0a90e21 0x70c74f4881839a 0xedc0e685b09153))) (q (q (w 0x232610d800c876f 0x21ba469c4bf1565 0x295a46ac8b9036a 0x2a43f848d9898a) (w 0x236e0548b008fe3 0x237e416817d0ff9 0x215247ac0a914e5 0x11fc46f48f79a2a)) (q (w 0x347a47dc1750afe 0x24060718ab311a6 0x225a3e8c0a90fa1 0x136244bc30919b6) (w 0x2a42b844d98152 0x15b6054856c8ae3 0x1432287c0a90a1d 0x2a42b7450d8152)))))))) (q (q (q (q (q (q (q (w 0x15ae054856a8adf 0x137a26ec0a909b9 0x2a426d44df8152 0x144e054851289b7) (w 0x10c2217c0a9085d 0x2a421944318152 0x237605488dc8867 0x29ba489c0a91329)) (q (w 0x2a449549178152 0x24ae05489709243 0x1af2483c0a9120d 0x2a43f746bd8152) (w 0x23ce05488f28fdf 0xd1a3f9c0a90fe5 0x2a424c43478152 0x192605486488933))) (q (q (w 0x2f42497c0a916b5 0x2a4552493f8152 0x251e0548be0928b 0x32c247fc0a911fd) (w 0x2a45e649558152 0x25c60548c3292cb 0x242a4bcc0a915f9 0x2a45dd490b8152)) (q (w 0x23f605488fc9307 0x2a7a487c0a9121d 0x2a43ef49958152 0x1cb6054872c8fbf) (w 0x14424cdc0a91bed 0x2a451545118152 0x26960548ae69343 0x39da4d7c0a91c99)))) (q (q (q (w 0x2a463d49b58152 0x26160548984938b 0x3b623f0c0a90fc1 0x2a473949c78152) (w 0x275e0548e4893a7 0x3c8a4ecc0a913c9 0x2a448c49db8152 0x27760548cac9233)) (q (w 0x23e24f2c0a91df9 0x2a454e48f98152 0x27ce0548b1e93cf 0xe7a068c0a901a1) (w 0x2a4751439f8152 0x179e05485e693f3 0x18924fdc0a91d61 0x2a448d46258152))) (q (q (w 0x2a605485569237 0x2c8a2abc025199d 0x11b431e8ab50826 0x287652089009433) (w 0x211a511c76f09b9 0xbc6d243fb87f6 0x249a517c4411457 0x1c64c4a4f840a)) (q (w 0xf6252ac373156a 0x752014c029003a 0x29042bb4a67804e 0x34ec04c826c94df) (w 0x390c1354a7183aa 0x156444c4a7384ce 0x6b4729455987c2 0x158634185609133))))) (q (q (q (q (w 0x2b2c4a882e11b29 0x2a2e034816a950b 0x13f627e85010e9d 0x10c2280c2e10669) (w 0xecc67b4a938726 0x15c21d9c5c90d4e 0x39944224a9d92b2 0x2a961858271153f)) (q (w 0x2aa61c18de70702 0xca4555cd370d31 0x330410a85909577 0x2afe144888104ce) (w 0x8ec2ab8daf1981 0x72c4a48e651a7a 0x73c1da8db08aaf 0x2b3604584409583))) (q (q (w 0x26da15bc2b71b8d 0x174c3ac49b78226 0x15ba3acc69d0d32 0xa7256ac4470a4e) (w 0x32042ef4ad7815a 0x2b960f68e7e95c7 0x2b9e1948d371c5d 0x2bb6003800b0231)) (q (w 0x12de25b80cb0e89 0x7e212ac1db04a9 0x7e60e385cd0656 0x2bc656d8245150d) (w 0x34424e6ca9d1399 0x78c2e24a9d8c26 0x95612a8e168b8b 0x13cc2b584e50ef9)))) (q (q (q (w 0x1bc637881a295f7 0x13943a087dd16fd 0x3b6a57ec35f0d7a 0x139439b4b018116) (w 0x1fba58ac37f161f 0x2c6b64b1b931a 0x2c8613887ea963f 0x379a1a3c205068d)) (q (w 0x7244924b2386d2 0x2cf674e8d72966f 0x19a59fc263139d 0x16c203ec43f00fa) (w 0x124447a4b458396 0x2d3624885129697 0x6aa5abc2591089 0x8f40d54b5b994a))) (q (q (w 0x2d8634c82dd14d2 0x89c58380071ad5 0x2d961998ee0960f 0x39d25b4c2671089) (w 0x34e434a4b6b80fe 0x2df668f84ac96f3 0x2dc25bfc5d51829 0x2e260ba8b7189ca)) (q (w 0x24cc43d898510c1 0x2e76248850e9267 0x2dc25d3c49109bd 0x1fdc41c4bbb8616) (w 0xd5c4144bc990f2 0xbc00384ce9797 0x1f043f844cf97b6 0x25240888556979b)))))) (q (q (q (q (q (w 0x18b427287ae8aaf 0x2b1c1e685a697a3 0x30163b788f297c3 0x1fcc5b889bd1271) (w 0x304e15489209273 0x137a60ac2151d51 0x2c6c35b4c198ede 0x309e13c8b709847)) (q (w 0x1fba2acc559085d 0x25244224c2b98e6 0x30ee4ae87f29867 0x1faa61ec4710c79) (w 0xc2c4144c4784ee 0x23401980bc98cb 0x296652c87f298db 0x31c64af854d0af5))) (q (q (w 0x2fa639c5290ad9 0x5aa63ac07308ee 0xb746b84c7981ca 0x1a54280869c98f7) (w 0x32063d287f28a03 0x16ba64bc6031845 0x299c1334a939526 0x24243f94a6784d6)) (q (w 0x329606f82c49933 0x3a72655c45d0add 0xa1478f4cad839a 0x18fc21b85aa9963) (w 0x78459445ab84da 0x32de0c78c709653 0x23aa488c4e51221 0x18f431b82710b66)))) (q (q (q (w 0x333e18a882891d7 0x2962668c2610881 0xf842894a5987c2 0x213c42a88590922) (w 0x2c6c35d4cd99096 0x337e520857a99bb 0x302a670c4110875 0x9ee12c825b04f6)) (q (w 0x302e27684f10e9d 0x25323c2cc3b0f09 0x1d3a4a6c7370f9a 0x23f2224c44d0892) (w 0xa143f5453b8a76 0x5f41ae87ea99db 0x24ae332892a82fb 0xe64511ca2311e5))) (q (q (w 0x3456142855099e3 0x265268ec35f19b9 0x28742bb4d1f8cca 0x74096803e9a63) (w 0x16bc22081e7014a 0xea42bf869d07b2 0x9c45b8401d8b9e 0x296642899e807f)) (q (w 0x34ec13780890539 0x28b21ecc21b025b 0xe642c187f10f26 0x2f365e6864c945b) (w 0x17c241ec5311079 0x155442745f19902 0x34de18a88829903 0x1faa388c71104b1))))) (q (q (q (q (w 0x2ac435e4d3d9682 0x35060fd89549563 0x35364c3885d04ad 0x2eba6aac28f18cd) (w 0x19ca4becdd512fa 0xd7c68e86b7097a 0x2d72339c4e50fba 0x6346874b5d881e)) (q (w 0x356653d84809a1f 0x34ea6b5c14b02d1 0xbf417c869d03e2 0x212c16187fc9adb) (w 0x3dc4df882d10aa 0x155c353819b0d52 0x25441ec824110ae 0x24c029805b1cca))) (q (q (w 0xe3476e42c38112 0xf6617c869d0bbe 0xf642abccfb04cd 0xaf415f8d6d0586) (w 0x86c17e82f9056a 0xad45bd85568587 0x3a8469a8dc087b3 0x86c17c83d90d32)) (q (w 0x22404982c305fa 0x155e22789a48587 0x215267dc34f04dd 0x21644268853145a) (w 0x215c65487fc945b 0x222c73488849953 0x2216443888f111a 0x22b2443cefb10a1)))) (q (q (q (w 0x258474a488f935a 0x28b442549618706 0x34d613c8a3c935b 0x1fc43e089cf1109) (w 0x1a9c2c885b1145a 0x4546de82fd053e 0x3cdc15f86a9005a 0x1d6c5614a2d85f2)) (q (w 0x213c42b882d0a62 0x15340c8857a9587 0x215c3ad86289adb 0x35ce1cc8ba69ae3) (w 0x2ed26a7c4151a9d 0x19442cd866d092e 0x1aa44d5884f0c9a 0x27c448488590d4e))) (q (q (w 0xf6442287ef0fe6 0x214c0d5822d042e 0x1a744a885b30baa 0x11417e82b5053e) (w 0x360615f82f9145a 0x36167508e151b81 0x22c26c3c36d00de 0x86c6994d899e52)) (q (w 0xb0e51682c3145a 0x2112699c4c10965 0x3a842bd4d8b8586 0x364617c81750d32) (w 0x1a40b480f11db9 0x221c3da8b97029e 0xbe451681751b22 0x36166c286989b23))))))) (q (q (q (q (q (q (w 0x1a646ca84e31359 0x1c2e885d90776 0xad417c869d145a 0x14e456149ad857e) (w 0x1a64354866310a2 0x3612561c69d0b66 0x6ac561814f00de 0x360451682b5135a)) (q (w 0x1d6a037c6a705f2 0xda413c8b090d4e 0x36046c58857105a 0x1a646e08a7b05f2) (w 0x1be0378d8105f2 0x215a4d6cd330d31 0xd240374ac393a6 0x2c26690885080df))) (q (q (w 0x2144427827912c1 0x2586416836910ae 0x1ed45cb814f1515 0x2d45cb4d8582ea) (w 0x2c2447e4d8b82ea 0x366e58d8a329b2f 0x367e045885d0fd5 0x16426c8c3491b21)) (q (w 0x368e50b890d07f2 0x216442989ab1799 0x369620d843c979b 0x36b627287af1ae1) (w 0x28b40458db190ba 0x211417c869d0b66 0x3604161806f0d4e 0x1a643318bcc9b67)))) (q (q (q (w 0x1a9c15f82f9053e 0x361c74089609b83 0xe4434c84c50cc6 0x36c4035806707e2) (w 0x6ac08c834f06a2 0x17442e78da30d52 0xaf43538db31b82 0x3604516800705fa)) (q (w 0x1a742d98d9100de 0x211415a82f9057e 0x239c3f8406b8586 0xafe13c862c80df) (w 0xb0e3a0892910ad 0x2bc217ccaf90dc9 0xf242e249619c76 0xca433b8e2e8b8b))) (q (q (w 0x3606197869c945b 0x2b3e0ae8c1d159d 0x1d5a521ca43060d 0x267c3ab4c1d800e) (w 0x6fc735475780c2 0x103c2204d878356 0x4ec0b5440f8886 0x2b4448e8bf29b23)) (q (w 0x74c78d8a3a923b 0x2b4603583069477 0x1274502879f0bad 0x13aa5f9c3b115b2) (w 0x12a61d884a90226 0x1fe43fd84f512c9 0x13cc2b644eb9012 0x2b4656883008ff7))))) (q (q (q (q (w 0xbfa6d8c5d50c7d 0x36ce08681c50656 0x37060e2832d15a1 0x3be2171cacd05c5) (w 0x71451d4dc784f2 0x377e0868e6c9bb3 0x29b200ec4670039 0x247ad4a6d864e)) (q (w 0x7e614a81f89bc7 0x234a6f3c1931c65 0x37c27348d3871a 0x1d5e02d87569be7) (w 0xf2171c00705c5 0xe346ac403d871a 0x18ee0c6863a9ab3 0xe7a6fac3771d15))) (q (q (w 0x1a04068439f8d02 0x37ce06b8df281a3 0xf23abc0070ead 0xe3c6ac403d88fa) (w 0x18ee0a8863a88fb 0x32e26acc39309bd 0xbe66888a8705f2 0x1f4265cc41307f9)) (q (w 0x211a3e8c85109e6 0x9cc5944df7862a 0x195e32b84e29653 0x15642188f351125) (w 0x214c6e789a68ab3 0x37fe426885b10ae 0x380e4278e8510b5 0x207a708cb1b0d71)))) (q (q (q (w 0x15c42b784f50a52 0x389e7aa88789c2b 0x20a261fcc3f10b5 0x30fc4284e298626) (w 0x5ca61fc815109e 0x1560af815b00aa 0x210a0adc24702d9 0x319a0e8c1d103ca)) (q (w 0x2122123cc5f03e2 0x1a724adc84f12b6 0x16c0af4c5f8b4a 0x2400580989c57) (w 0x5d40b787b48133 0x390e14289389c77 0x22c445a88d71869 0x30d66fb885a91af))) (q (q (w 0x216a69bcd3710c1 0x2eba724c8531b3a 0x1bec42b4e4d862a 0x21424adc95b0df7) (w 0x42c0704e4f9b2e 0xd7c1b488309ca3 0x15602a816c9063 0x9ba735c39909b1)) (q (w 0x24c410f8b3d967a 0x25246e481cb0212 0x2e40c68a829263 0xa7c4c44a838176) (w 0x190c2c0858f0ca2 0x39c6227887e9cdb 0x2e5a6d8c28f1b61 0x87c0964e738512)))))) (q (q (q (q (q (w 0x15c42258e00825b 0x8bc5ca456d8ada 0x8be1a18341009a 0x39d640a832310b5) (w 0x300273bc30b1b1a 0x1e7e1d38a050f3e 0x600180010209 0xe144828d0355)) (q (w 0x15945ee8e0b11f1 0x1cdc519837f0a6e 0x1394338866f131a 0x215c42a8c970fde) (w 0x382c49682669c17 0x79c0fa885b19de 0x694127830b0666 0x214401c81390676))) (q (q (w 0x24b60ba87b501ca 0x33be00183570382 0x18f442b85391349 0x2154428892d06f6) (w 0x234044800d0122 0x5b40b48a7d0146 0x224409800d01ca 0x1ed442881a5011a)) (q (w 0x4e2051c6a702ea 0x70413680e503ce 0x33bc05180030072 0x28e0ba80030f6a) (w 0xccc67184c70271 0x148c52087df10b6 0xe442c8e810f62 0x3cc441683690d46)))) (q (q (q (w 0x221a051c1750146 0x5a2496c1751c6a 0x86c034835505b2 0x24b44204ce3829e) (w 0x38c43008cdc925b 0xda42988d9b10ae 0x1aa4353884f10aa 0x28a66ec7b5105a)) (q (w 0x15f2051c92d034e 0x366a677c7b11482 0x215c42a8db90a62 0x337414886a706d2) (w 0xcc6a84cdd905a 0x5d415d82d5001a 0x35ae0728d6a9b73 0xc0d581c100e2))) (q (q (w 0x276c42b41c19d0e 0xcc438789ef187a 0x131442682e71332 0xaec6f88a7d15be) (w 0x216442a814b18c2 0x1aa47988b090d46 0x4c2705c0ef0352 0x382c006803319f2)) (q (w 0x33e667180ef0d4e 0xb9c705c66313b5 0x36e468f885b0662 0x33e414888570eb6) (w 0x2c240e080ef19c6 0x1a8c3548f3110b2 0x5d449686a710aa 0x28e0518cdd1d0e))))) (q (q (q (q (w 0x7061b185110689 0x313c291882d1bc2 0x2c7446e43458aee 0x313c416853106d2) (w 0x213c0ba87ef131a 0x2ff2288ca6f12a6 0x15da288c5110716 0x2b6c5788b1d94fa)) (q (w 0x1a8c1a2884895b7 0x166452089ab109e 0x214c42a85b30ba6 0x13943ee884d1b9e) (w 0x1fbc3bb86bd0daa 0x2b6c2bb87f31212 0x2a242e98d310a22 0xd162888adb0aee))) (q (q (w 0x1faa288c0e30d55 0x2c6c61049ab8df6 0x20b4291885715b7 0x2f140d54bfd8a9a) (w 0x2ff451685c912c2 0x2f4c42049619ba2 0x1cdc35c8aa90cc6 0xda43f784e5131a)) (q (w 0xcbc5d84a2d905a 0x28b442b4bb18222 0x153429189611752 0x28b61b487de92c3) (w 0x33f25e2c85b105a 0x33767328dc90572 0x1fbc4b58c6b1b6d 0x213c1858cdd108a)))) (q (q (q (w 0x21646e88bfd105a 0x29042a68961178a 0x38c446f4c6b8a46 0xdfc1c0860104e2) (w 0x13944c687370d76 0x20b41b48ce38fde 0x2f1442c8dd117fa 0x31ac291854d12c2)) (q (w 0x1ae43318e2e92c3 0x338c4c6830b186a 0x148c1b48bfd0fde 0x37444b0854d105a) (w 0x148c56d885492c3 0x2b6e42b854d105a 0x37844b886d31419 0x38cc46f46d386c6))) (q (q (w 0x36aa5e2c17512e3 0x213c3f787770c92 0x20b435e86d51482 0x13943ee88590a9a) (w 0x31ae4b08bfd95b6 0x216c29187df10b1 0xda463589611752 0x28b24b0c54d105a)) (q (w 0x216c2a6882d0a46 0x198c7084a2d90b2 0x153441683690a46 0x2104632869898d7) (w 0xda45168c6b17a6 0x2872632c54d105a 0x36ac3874ce392a6 0x254c42684910da6))))))))) (q (q (q (q (q (q (q (q (w 0x2904427852319c6 0x3194423896110b2 0x1b4e2a6882d17fa 0x5d435e87411665) (w 0x20b45168c6b0da6 0x28b634f86d38a9a 0x2cce2ba8345868a 0x212c5fec7851ba1)) (q (w 0x21341a2844508da 0x29044278b3319c6 0xd16369896110a6 0x2bfa599c44517f9) (w 0x2ccc4168a490c02 0x38c42684e50fba 0x214c36983451096 0x1534520884f12c2))) (q (q (w 0x2bfa599c9530a46 0x18042a6882d0a46 0x15d44b083451492 0x2b6a1a2cb331636) (w 0x215a2bac345145a 0x1a724b0c7fd1c72 0x28444614a2d9776 0xf842174a1190da)) (q (w 0xe642c18abc95b7 0x4dc16f8130957b 0x2cce27c894c95ff 0x207a5fec2050fc1) (w 0x30ec2ac4c658626 0x31ae02f84228ab3 0x213c42c8dcf174d 0x2e340fa85ae974f)))) (q (q (q (w 0x114c5774b8d838e 0x90c05b829899c7 0x216c27c881499f3 0x1c5421c89749b57) (w 0x1c563a985988873 0x38a3a9c32f1c0d 0x190c5d54db78d42 0x313472b86c69757)) (q (w 0x37a26dcc30d0622 0x10242f54de18202 0x76c2cd44018802 0x10645434de983c6) (w 0xbac4a14e079a22 0x13944d089c50e6e 0x21ea175c35f040a 0x21b2708c87d0b06))) (q (q (w 0x13cc47f4ce799ce 0x38ce3b084329c63 0x2ac272bc7b11481 0xe743a24ab1835a) (w 0x125c2478d83009a 0x156c21984010782 0xf8456d8a750b06 0x1de43f987a512ba)) (q (w 0x11b442e443391e6 0x364c184455b88de 0x7de0fb83d69b07 0x30b21ebc32f1c09) (w 0x14a457d4c2d8cca 0x23462d988d09c0b 0xce259bc095166d 0xc1c01981f3056a))))) (q (q (q (q (w 0x23fa018c0310612 0x20ea19cc8b11136 0xb4521483b86d2 0x1a8c560489b887a) (w 0x2e5c64988de9583 0xf4c5794e8382ea 0x3a162ef838b0756 0x11b42e98a551461)) (q (w 0x7d435486a71d0a 0x1a9c1fe4e8b9582 0x1784557838b1d1f 0x1aa40038e8b0bba) (w 0x1cc22eec1f51582 0x1c1c583ab1d1e 0x18f430a83fc8e63 0x2012745c007154e))) (q (q (w 0x27e44ab8a071c2a 0x201622288f316e2 0x3a2c4028e251089 0xca435381ab007e) (w 0x1aa439885e1065e 0x2b0474181f50616 0x1a9c742403f8bba 0x2b040fa86a9007e)) (q (w 0x2b44353891c807f 0xa6a2eec0071b82 0x176c1c583ab07a6 0x103c267429b8bba) (w 0x1a9c6de81c9005e 0x61461f43ab95a2 0x17840f88a191542 0x2b0414d83ab1a92)))) (q (q (q (w 0x36f4354803f000e 0x392201fc6a7007e 0x5d4649429b93de 0x3a0c5b843ab91be) (w 0x1b72267c30b10ba 0x72474e826d0422 0x133e2678845012a 0x176e44d80251485)) (q (w 0x214c4278e6910a9 0x27c436ec84d0bbb 0x21643548ac10fde 0xa7c56e47318d46) (w 0x133e35384cf0e62 0x1cc647988ff1afd 0xb42078e8f0885 0x226e3548007004a))) (q (q (w 0x111448ec8ff10a1 0x290e267846d172e 0x1a1c1858a351855 0x22cc45a89f90922) (w 0x216a343c8091142 0x226c521868709e6 0x1a8c267846d172e 0x2012343c84d0d52)) (q (w 0x1a1c34e830b065e 0xfc354846d172e 0x104c7474687899e 0x1a1c5538637100b) (w 0xfc3548007108a 0x33ec184403f899e 0x72459b89cf005a 0x1aa4003803f012a)))))) (q (q (q (q (q (w 0xc240fa8d92807f 0x2c2c45844cf860e 0x3d2c4104687916a 0x23fc19c88ad116a) (w 0x11c423788871a5e 0xce6422803f088a 0x22d441083230d0d 0x8d425e8a5e8d0f)) (q (w 0x2d0c5b8868f118a 0x1d0419186911e96 0x101c27287cd0d7a 0x202642d88ff08ea) (w 0x189422c874d0471 0x209c29289d31a16 0x101c404881f1056 0x1ebc34388ff08ea))) (q (q (w 0x34bc44386a909ca 0x208c19186248473 0x8e445e88b9115a 0x117a11cc8871a5e) (w 0x23c41cb84090cce 0x155413c891b1a16 0x342c204845e872f 0x13dc27782791236)) (q (w 0x215a22fc81d104e 0x199e27c832313b2 0x207c413845f072d 0x2164429885b0cce) (w 0x1f3411c855f109a 0x23cc272876f0f5e 0x1094422803f013a 0x253211cc6a90d46)))) (q (q (q (w 0x20544438d2f09ca 0x28a44028a48872f 0x23c3548007155e 0xe5c42d445f807e) (w 0x8e619c823908be 0x2144279855510b1 0xe4c42d88f30ede 0xfc04784710882)) (q (w 0x347a19cc6a9109e 0x292430083978a52 0xce444e8893112a 0x23c3548a2910b6) (w 0xce601f84710d46 0x2abc65b8b5d00f5 0x1c23883390326 0xfc11c8033011e))) (q (q (w 0x33e45e3829680f7 0x23c019810d017a 0xff4515840e852f 0xc2c2ed80070d4e) (w 0x1af43a08271070a 0xa5c0ba808f0d52 0xce611c803f00f6 0x2a9a22fcd4f154d)) (q (w 0x117c03a86a707fa 0xa5c0c683390172 0xcc03d86a9000e 0x1d611c803f011e) (w 0x216c13c891b10a5 0x1ec03a844510ae 0x2e343984075908a 0x11bc69488871a5e))))) (q (q (q (q (w 0x3044354844508e2 0x73c01880fb197e 0xfc03a83b5011e 0xfc04780751392) (w 0xc2c6c983008063 0x9c4755888716e2 0xc40e48e8904da 0x360a03ac03f011e)) (q (w 0x724744846f1aea 0x1d403dc08f1d56 0xbfa03ac031007e 0x4341cd8d93064e) (w 0x3a241368eab00ea 0x23c01881c91d3a 0x3aec34c4031807e 0xcc09b8135031a))) (q (q (w 0xcbc0868303007e 0x343474540758062 0xad473384710d4e 0x369c5688ab91b52) (w 0xc46e0803f0d52 0x30f43098e8a8473 0x1af214bc4710526 0x6ac14b82c38586)) (q (w 0x1aa411c830b0652 0x1d449688451b82 0x36ba11cc03f0062 0x2b0411c42978d46) (w 0x9c44438bba8473 0x724136807b15a2 0x23c01880750472 0x33340d54031807e)))) (q (q (q (w 0x2540e480070062 0x20c44898850807f 0x33b46c44075937e 0x2134275883100ea) (w 0x30c46d2807880eb 0xdbc763807501ee 0x3a24515819b141e 0x2401f81ed051e)) (q (w 0x1c0188c5d199a 0x2540e4826d04e2 0x2b40b4403f910e 0x72455540758166) (w 0x205201fc03f0652 0xf5c01f407b89ea 0x1044553403f8392 0x34345cb8572815b))) (q (q (w 0x2b211cc63d04e2 0x13241c840ad882e 0x103c09a8dbf0d32 0xfc197810d1476) (w 0xbc0e281cf004e 0x2112010c3d70042 0x111451741c58586 0x213403d8dbd11fe)) (q (w 0x71203dc8510042 0x1ee01f807b0616 0x2122161c5c91821 0x1d0418582ff975e) (w 0x212219cc0310d7a 0x1a844e543d78062 0x2ecc1eb445f981e 0x18b43dd83d78e82))))))) (q (q (q (q (q (q (w 0x211460885b304f2 0x2dbc0108887007e 0x2722275c2c310ae 0x24da2b9c4eb088a) (w 0x1cdc477857300fe 0x111478e830b1252 0x330c018827909d6 0xfc42283b5039e)) (q (w 0x215c5b78021110e 0x2b457944eb8586 0x2e242bd45738aee 0xa6440780770a96) (w 0x110c18580950456 0x118433a83fd0d32 0x6ac2b9846f02ba 0x73c66184eb1782))) (q (q (w 0x1c60885d1076a 0xb0c22f8b6f0062 0x8ae5e8885680ef 0x6aa14cc5b3101e) (w 0x3a7410a845f9576 0x164460885d1039e 0x11bc14c8c0f00ee 0xa6622282c31822)) (q (w 0x211442b827917a1 0x16cc2228299007e 0xa661618b6f1822 0x211413c83d70d79) (w 0x2dbc0108887007e 0x652161c2c310ae 0x313c1ebc4c517a6 0x38641c8857f0aee)))) (q (q (q (w 0x164414c82c317f6 0x304460785cf00ee 0x4341814077876a 0xcbc34c8655065e) (w 0x2432a42998012 0x13ae0ae8a2e8587 0x13ac01280270609 0x20d2013c6750586)) (q (w 0xa62bf808f0052 0xb0e0038d4914a9 0x1a4c2bb8029159e 0x1dc33a815d004e) (w 0xb0c2bb40278532 0xa60ae8077159e 0xc2c2a685d30389 0x15dc34c8175032a))) (q (q (w 0x23c04a86950afe 0x9c14c815d0052 0x2abc34f83fc8053 0xa41c6838f14ae) (w 0x9e0138077000e 0x2ab2014c009195d 0x3a740148c5d0bfa 0x71600380950392)) (q (w 0x18f43008e371a39 0x2ecc56182710ab6 0x211435e874106be 0x9e4248027038a) (w 0x9c0ba8c931081 0x203a013c74b0532 0x21020e2c2711c46 0x20c41c1817519de))))) (q (q (q (q (w 0xa662378b0508de 0x19ec5b8830b1e31 0x15ec52b81750cea 0x25cc23084670722) (w 0x20c446f83828587 0xa6416185770a8a 0x1dc01386bd0e82 0x176a14cc74b0062)) (q (w 0x5d4414830b0a32 0x9c2a288310afe 0xb0e2bb874b0062 0x11bc0e28095101d) (w 0x2ffa04ac2990586 0x38b45188e3d0a82 0x1d2c0188027012a 0x944fe402780ee))) (q (q (w 0x175451d8307012b 0x1dc55383f517f2 0x221c19c8027007e 0x8e20e2c0270042) (w 0x28ec5cd869f1972 0x2403b8329065a 0x9c01f8031000e 0x71604a8aa7038a)) (q (w 0x2540e28dd9060d 0x1d2c013803f00ee 0x7161af8c4680ef 0x213479584f50ff2) (w 0x21e450385508473 0x8e623882390533 0x221c11c88ff0531 0xc401f8021108a)))) (q (q (q (w 0x9c03b84450e96 0x9c3a5807a807f 0x9c4126403f807e 0x8203bc3850702) (w 0x9c01f88870e96 0x9e1938ed08043 0x2dc48f80f10261 0x2f1c0d5403f80e2)) (q (w 0xcc3da8027007e 0x4340ba8b97011e 0x1ee5028e5a807f 0x221a11cc00709a5) (w 0x24c23c403f807e 0x3c6c274424d800e 0x84414582668533 0x282c2bf42c38392))) (q (q (w 0xce63da88df02ea 0x15fa1fac8410222 0x2f9c033446182ea 0x22c51f83f100da) (w 0x11e63d88cde80db 0x154447e86231a39 0x13ae0d38a4689a7 0x7d62d481f50bc5)) (q (w 0x152e1bf86210d6d 0x215a2b9c10d0051 0x1b4442b45db92f2 0x188e4ac8bae8c43) (w 0x2d4232ac2851019 0x2bd41c883cd0cae 0x2be4565839116a6 0x334232bc5c91c0e)))))) (q (q (q (q (q (w 0xec45eb8a170c6a 0x1a1e20783908ccf 0x17562ea8c030d39 0x1a1a26bc4d71565) (w 0x25a428646878762 0x2b6424e86868d27 0x21644f789f28d3f 0x1a8635188551332)) (q (w 0x1cc650b83b1167d 0x2f7432387c90ce5 0x180c15085ed12aa 0x1af436a87f30f4a) (w 0x18a2339c35f192e 0x255433986470f8e 0x1e944de82a10bda 0x12f435e86d50fe6))) (q (q (w 0x3474203835f192e 0xf2458946738c06 0x18a418884070ce6 0x1fcc4de8943134a) (w 0x325c25e86bd0e82 0xf263018d1d06be 0x29d20c8c1911c69 0x2772245c52d0916)) (q (w 0x257c520467389e6 0x2b4416347c78af6 0x1a640e98df305b6 0x1d3a0e9c9511572) (w 0x11d447f85250896 0x23cc4ab8ad509fa 0x9d418f8b708f93 0x13f420680a0863f)))) (q (q (q (w 0x1b6c47e88ff0246 0x140c4e640a191e6 0x27e2091c1870646 0x1a243cd41878306) (w 0x1892206c1e30796 0xa3c2d545038a06 0x32ea2d5c5cd0386 0xcc4173468984ba)) (q (w 0x1e6e16a89888db7 0x1fe62218065139d 0xef436080651a91 0x202629488fc900b) (w 0x2bdc64b82d31051 0xf2c70082d397ba 0x1bde2e486f6901f 0x2efa40ecaf7199d))) (q (q (w 0x72c1cf48238396 0x341422048278392 0x169a415c63f04da 0x20d654385c9086e) (w 0x7960f881e50b5d 0x2aa20f8cc3b0859 0x39645f0489386be 0x18f244ac5c9150e)) (q (w 0x1a1441445438a86 0x340848a509137 0xd8c3ef489d8452 0x22ce3328c969163) (w 0x135a351c6a310b1 0x28c42bb8d13093a 0x1e7e1c6879e918b 0x2a22477c46d1655))))) (q (q (q (q (w 0x232c52048f1879e 0xd7c59d8bae9197 0x1e9a494c5231227 0x226c31447a78b06) (w 0x2c6c39e86b7137a 0x232c071489b8706 0x86620b82189197 0x1f7c4eb850b1855)) (q (w 0x37924a6c6650552 0x140469649598522 0x1594268850e92d3 0x149429389929393) (w 0x31f412883408a4b 0xaa44aa45278552 0x207c27c88aa9327 0x13e626e84df0922))) (q (q (w 0x272e03f8441194d 0x10fa32cc65909cd 0xf3c03d49cd88da 0xd0203dc5e1071a) (w 0x1ab44c149dd93d2 0x1fcc3d285eb14ea 0x30340f849fd87c2 0x32cc383839d0e92)) (q (w 0x1e4c1f085f10416 0x335c42c420b8fe2 0x5a420f8c60873b 0x6a40a5836b01d6) (w 0x2dc220fc17511be 0x281e61a87078df6 0x1976578865d0355 0x13943ee8c211ba1)))) (q (q (q (w 0x210441688571e66 0x23e2505c7b511be 0x1136226862d06fa 0x1132515c5751d01) (w 0x113627287af0b7e 0xc741908b311c25 0x1d3c5ee8a2f86fe 0x257e4af8a2a946b)) (q (w 0x282a521c8df02ea 0xa47dc7b511f6 0x282e6e48e650572 0x1882523c9431091) (w 0x20543fe88490306 0x294637d85508307 0x22fa39ac7350ff9 0x19944c14a559af6))) (q (q (w 0x182c4ca4a5f8922 0xc341174aa98a5e 0x1e02117c1df0552 0x2e4478647818112) (w 0x129442c4aab87ee 0xb1e32182c6894b 0x216215cc2b910b1 0x198442c46778cee)) (q (w 0x162e2c588588cc3 0x19fa33ec6430cf9 0x190c2c8467f8c86 0x197e32f88588b23) (w 0x216232dc65b10b1 0x190c16246538ca6 0x12ce32184b2858b 0x216224ec49d10b1)))))))) (q (q (q (q (q (q (q (w 0x190c25644a38946 0x12c632184b0895b 0x216225ac6430969 0x190c35544ab8956) (w 0xb2632182c88d57 0x216233ac67510b1 0x190c51342c18582 0x163e321858e944f)) (q (w 0x2d3a529c64314a5 0x2be442c4aad8c86 0x2ae63218ba8955f 0x2eda560c6431709) (w 0x190c5c14acf8c86 0x2bd63218be495bb 0x2e6a57ccc0710b1 0x190c0b14b058c86))) (q (q (w 0x2c2e3218bc282c7 0x2e3a589c6431905 0x190c6a94b1b8c86 0x2cde3218d009663) (w 0x17e2476c8ed10b1 0x190c73345f98c86 0x2cfe76a88589677 0x35820f5c64303d5)) (q (w 0x190c7824b438c86 0x2c663218b18969f 0x39fa394c6430e51 0x190c1f54b518c86) (w 0x2d4e3218bbc87d7 0x5da5aec6431ac9 0x38c42c41778c86 0x1456321851481c7)))) (q (q (q (w 0x2b92542c6431509 0x190c5be4ae58c86 0x2afe3218abe96df 0x36523d1c6430f45) (w 0x190c66c4b7d8c86 0xbe617c88589707 0x22124d6c6431359 0x2fcc42c48858c86)) (q (w 0x2e263218bcc970b 0x34ca5c6c6431b45 0x2f0442c4b8f8c86 0x12a625488589737) (w 0x1b4a5d4cdb710b1 0x2fdc42c46d38c86 0x2e9e3218ba6976f 0x15ca014c6430051))) (q (q (w 0x1a7c42c45738c86 0x74e32181d28d3f 0x3c4a33cc67910b1 0x190c6524bbd8c86) (w 0x195e32b8858977f 0x21625e0ccdd10b1 0x232c42c48c5918a 0x86632182189197)) (q (w 0x2162321c65d10b1 0x23ec42c465d9caa 0x2166505885891f7 0x3a023ffc7ff16ad) (w 0x44432c4a0b9cae 0x196619786990e4a 0x6825abcd6f0965 0x357c34641a18a62))))) (q (q (q (q (w 0x2f3624f8a529787 0x14c40e04bdd89ce 0x11142b741418282 0x1cdc38f8dd48383) (w 0x2fce0308e9297cb 0x3872431ca5910c5 0x22345fbc7f30b06 0x37742f6488d9116)) (q (w 0x300e3f987a514b2 0x301e45084f31155 0x300e0fd86011805 0x25541af86470d6d) (w 0x1f743d285ed1c22 0x300c35484e50fe6 0x22342f981fb0c02 0x191e30081fb0be6))) (q (q (w 0x2d7a446cb6f1565 0x191c42a4b5f8cca 0x2aec79c46478be6 0x5dc1368d170c62) (w 0x1742c881cb129e 0x2aee2f9823f044a 0x5c2601c5f310a9 0x97437b4c0d81d6)) (q (w 0x264c4384c0f9922 0xd7c61149939106 0x1a242d44c219a6e 0x199461089108d13) (w 0x303c34485b31326 0x7ec30086191576 0x8fc11286470b22 0x18c42d449118be6)))) (q (q (q (w 0x296443b49939aae 0x209435d4abb90e6 0x26fc27287dd1a3e 0x2222610c577104b) (w 0x2a0c0ba89e50aee 0x30840b7817101de 0x17bc47989570d52 0x18c468b87f30f4a)) (q (w 0x7444ef85a90b9a 0x16440fd86010786 0x1840038c030c8e 0x86c1a5805d00ae) (w 0x186430d841914fa 0x222611f85f31222 0x2c724f2c1ad1389 0x8fc2f9861b0832))) (q (q (w 0x1aa430088249507 0x2cd419481d2904b 0x2a0c4124b1d952e 0x222454b8d17163a) (w 0x8fc30c861b0716 0x191c00389110436 0x272a412c5f30b22 0x32ec05c825b0b4a)) (q (w 0x271435e8271130e 0x10c1808845035a 0x20940b880ef05be 0x10644448a971a2e) (w 0x29f430d86190716 0x24441a5834f0436 0x1c030805700ba 0x17cc2c8823f03f6)))))) (q (q (q (q (q (w 0x27bc4ca40b98c8e 0x1aa43008c208717 0x346068c0f0832 0x173468b863119e6) (w 0x191c2c882270d12 0x29f430d84210c32 0x2e411483530696 0x21f205cc23f0be6)) (q (w 0x296441945cd9576 0xe02323c531107a 0x1aec3f4874111f6 0xb7c5f988310c8e) (w 0x341c68b82dd14fa 0x1a8c11f8229044a 0x18040fd85f30172 0xd8c7a287e08c8f))) (q (q (w 0x2fcc3238877106e 0x341c68b82dd05be 0x8a453e822503f6 0x1a8c63b823f0be6) (w 0xae468143638172 0x2a8c5e08d171ab6 0x186435182250452 0x3d02323c23f0be6)) (q (w 0x21dc4a1882584e2 0x3ec274884c9067 0x1e2c34882f30ece 0x161c2d981ad1a0a) (w 0x20cc2c986891326 0x1c9c3d285ed0b02 0x1af43f987370f9a 0x1804452886709ca)))) (q (q (q (w 0xffc30c822503f6 0x31dc2f9823f0c36 0x2e41b186470d46 0x1e2e431886c8ecf) (w 0xa7c07d8ccb0cc1 0x198c3c582ef05e6 0x31dc35e868d0e4e 0x6b468285a30016)) (q (w 0x18042d986311a76 0x8a430c822503f6 0x8fc30d838f0d46 0x2e41b186470be6) (w 0x17321b1c7cd0ece 0x32ec13885a39286 0x7ec300873706c6 0x17cc30c86a318ee))) (q (q (w 0xd8e27280b9047e 0x1af43a088250b45 0x8940fd860106c6 0x31dc11f85f30c32) (w 0x1e2a1b1c0b90d46 0x17cc0fd8601062a 0x2e41b1830b0c8e 0x173418a88668b9b)) (q (w 0x31dc1b1830b0c8e 0x296445543638172 0x18041b188911186 0x2e463b85f303f6) (w 0xc2c58785a286c7 0x19dc37b8e2f04e2 0x10641128db11a2e 0x8fc30c83630c36))))) (q (q (q (q (w 0x17cc05c86a318ee 0x168a2e6c60103f6 0x1d041388631173e 0x17340ea86bd1aae) (w 0x8a400381fb0c02 0x36c468b8b9b0cee 0x186c20c86a3044a 0x31dc11f861906c6)) (q (w 0x166205cc5f30172 0x1fcc48488531352 0x97c65d85b30726 0x8a43518227087e) (w 0x104c2eb846317ce 0x2e411f861b071e 0x19cc6dd42258be6 0x213429886a10efe))) (q (q (w 0x303420f884f105a 0x303c421885b1a2e 0xd2c2c882250e62 0x341a986a90d46) (w 0x8a4113809104be 0x10845f3843f154e 0x29f430d84630826 0x2e605c823f0be6)) (q (w 0x89643e890b10f5 0x17cc11f80b90c31 0x21544d4871a8173 0x57c0b7422790a6) (w 0x16d4562422998c6 0x18ac2e28628847f 0x21ec249886086c7 0x1164720442190fa)))) (q (q (q (w 0xd1e15483468b47 0xdba0bdc17b13cd 0xd7c41445c58482 0x17ce0c78c928b9b) (w 0x341430d84130879 0x9b42388de5187a 0x2d5455644138122 0x191e56e888c8c33)) (q (w 0x694688828b1731 0x1a865aa87a88ce7 0x22f237bc4911855 0x2122398c883149e) (w 0x331c179476798fa 0x1e2e1098e208eff 0x39e23d4c1b51389 0x844533482584ea))) (q (q (w 0x21a45e441a5834a 0x210e569868c9067 0xe1439f89570add 0x38341774863916a) (w 0x1c405f42f185e2 0x2fc45e848838526 0x22ae1858bae9113 0x22f624684bd1305)) (q (w 0x6aa488c491128d 0x372c61649479a8e 0x265625f84ac9327 0x254456582e10355) (w 0xe024e5c28f0516 0x30644794a7d862a 0x2aee5d58b349507 0xe7a569c60317ed))))))) (q (q (q (q (q (w 0x4540144b1d8472 0x2bbe22e8aee822b 0x1ff43f9827714b5 0x2e5a52dc07f17b2) (w 0x306c6a64915922a 0xc7c481831b0142 0x175c0c386bd1b3e 0x9dc02f807f0936)) (q (w 0x26b2050c7fd0312 0x61e3fe81870616 0x175c5aac90312b5 0x2840c386a3093a) (w 0x3402f84e11b8a 0x216c3fe8189108a 0x9406c86eb01a2 0x9640d7898e8143))) (q (q (w 0x1fac118897705a2 0x296c09087f313f2 0x214c06880a10232 0x9dc01282e900fe) (w 0x62406c86eb108a 0x76c5c340a18ffa 0x13c400d83a30462 0x136c26f825704b2)) (q (w 0x1fac4bf897705a2 0x9dc3f887f313f2 0x164c3fe84890312 0x211403f80fb109a) (w 0x2a144e18a8e8037 0x3714091885b0abe 0x17c4ba84450ffa 0x9400d8845001a)))) (q (q (q (w 0x36437580a1084a 0x215c2d9871281a3 0x285c6048bd7035a 0x61c0688590830f) (w 0x11146e2812310b6 0x6c006805f12ea 0x1ff413b80a1004a 0x109406c86eb108a)) (q (w 0x2e144ad40d180fe 0x111406884a50d46 0x624050801b12ea 0x1094006805f0ffa) (w 0x6e06c80250dd6 0x33fc2cb86010c51 0x215426f825910ae 0x1ebc4bf8977196e))) (q (q (w 0x1fc43f9882d040a 0x9dc0be8a5b09ca 0x1ff442288e100be 0x2f64375800d0232) (w 0x122407d807f004a 0x286426885301b2 0x346ef80211b55 0x215c37d89a481a3)) (q (w 0x2154220844508da 0x1a8c35484b48247 0x137c1c9812282fb 0x21346be87f112fe) (w 0x377c6f380fb0912 0x1a6c2d985da8247 0x1114238891f0982 0x25fc26f8393159a))))) (w 0x12245a388550fe2 0x187909a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252030384833749003),(1,98967926202513),(2,220453289410566),(13,63778474760959959321665633),(14,1121523315909451977),(16,136903090692231),(19,55315034689386229911437448),(20,6863013050369096867955),(24,963884132261617799),(27,7416311777694326096007),(30,8892249488366194991249),(31,1008920128266493985),(42,544759510679549847462585991314),(53,1121499123834839191),(54,936862535705043083),(55,377),(58,63173310847859545213141137),(59,96722773211589328304013344),(61,614091105900306089425457766568),(62,40047192331988312521137636160897663115),(74,114363102060679),(76,113259563843727),(80,569520428044785086223325716539),(81,102816082436129),(82,8523413676186657964167),(84,1117019163707097185),(85,71334740848004539675189385),(86,121509928083591),(92,1941675),(98,1378133375638200343),(104,62568663353511854830461015),(113,995415378846400626),(123,465519862336850895076083253388),(124,64078972100324597892792456),(138,7932937721842857205875),(141,117659959230615),(142,12618009843415447429145),(145,4665511346542879426359077127774350),(150,72544219934816898037104779),(160,114860719424477891580616733),(163,2139948428184489377798),(173,66497783078335928956305556),(174,123709286916303),(177,9187559539075991535731),(179,121508719665298),(187,8523413677836462268531),(189,53332219764761),(190,117661905674386),(191,13651113095330338922551),(193,8855274908483823951952),(194,123155504037921),(195,5050889508412654018217373112295446),(200,15100780689),(203,4543695556892443121413238981492870),(207,2312459644814519774913872125100079),(208,481935193209544730),(209,222104838832168),(210,8486344547104082747565),(216,13208413748962376736809),(219,109412029908202684592807978),(222,747804643539490373091471999016),(224,1585381974309830688),(226,32438747398161),(232,72846414748439485005226118),(233,5050916743394753519215210799349875),(242,127006882013353),(245,74962256293718162583183475),(248,481935193277063238),(250,9150666051479267647654),(251,128102769434758),(252,8892371075658583056529),(259,986402681496584331),(260,13355924648406880313355),(261,1193230080741448620356065272052773300587347978),(262,777516413555760094553181634604),(263,32038674276311596202786826),(268,75264487703576477149823091),(273,11437526324480443850790),(274,70730646787462470421659686),(275,109416420787241579843117103),(276,544759510679549847462585925770),(277,131948375310384),(279,6368961373794408245402899765927982),(284,8634008573885799587975),(287,108203325485551235583762470),(291,1040455770481967273),(293,8744693534779314937998),(294,8486434621845811880075),(298,6125540257300004097690147737665578),(304,100067437764751),(317,747788327911460538984306098190),(323,33851841631294956146851856),(331,1859771),(332,8486470643495065673878),(333,13873068562588726337592),(336,1414162722278776874),(344,36272091640008663909163026),(345,14352080331592878678034),(347,968375087236817043),(348,100617462112370),(351,1657386792259289135),(352,100617327632498),(353,8892172917275381571719),(354,819754100241612915),(355,837768498751094899),(356,837769598262722675),(361,15089945617879466836000),(369,936862535235518603),(373,481917599413043247),(374,1085496168560730313),(376,767611684168065468537604784168),(380,75264524655623512339390578),(383,175934343151648),(396,968389382095683719),(399,25841274978329),(402,118479157797546218477649944),(412,118207970197537),(418,132506252452040),(419,4243233054552609906714),(433,7464223873909382567510261274902572),(440,12685099164),(441,4746653366473757432139193024839814),(451,19109802627395240610011181250073182240),(452,220457719136328),(453,136347160248412),(458,297137346941367964621597106216),(459,544998784078979163),(461,98967926169768),(462,118207567519858),(463,1035928528602734689),(466,34759827421229969580310534),(469,123708950839329),(473,1121528813870080169),(475,1040455773166362759),(481,75264524655623515695136942),(484,36271944034517133012926512),(491,75263786691258582496936080),(492,72844680538322124993282214),(494,27506161805062804009533446),(497,127007620407462),(500,32039633624114613744893962),(501,569516195771272647961903939699),(506,118209782186017),(509,117659959230487),(512,1630361895557537869),(518,4132543599405718667321),(519,113813212414094),(521,596757828733772546724802691217),(527,6899897515923695812641),(528,7261682063565781206096727329161263),(534,12322906976431257542726),(535,1504246261309063182),(536,1504246261309030414),(537,34760565381073707878440974),(540,1040449725382910150),(548,1837530776011939919),(550,4464621020979418177569),(559,1121496924073296038),(560,15101198369),(562,75264524642109967161540760),(564,1121528814205788361),(570,53332488683552),(572,1013430323420274833),(574,1080981022584717469),(577,1008923428546789520),(579,72543814313632103021019278),(581,481935193746874447),(585,108203104088588605979025455),(588,846853145309220565352855535686),(590,118211795902578),(593,117112149532786),(594,120410953375858),(596,8523364149785433104498),(597,120410684416114),(598,981902380739747955),(600,963886882650996851),(601,981901281160478835),(602,981902380672106611),(603,28110587807869520008265734),(613,73752592532275843088703636),(615,8597025012095827361942),(617,508960090381312032),(619,1035946125889773774),(620,1540279456911474758),(621,1540279456911474710),(622,1540279456911376406),(623,1540278906820018198),(626,413),(629,131953543487632),(636,846825948315481241548315213846),(638,1837521980254421017),(640,1121523862779265176),(641,4464621025925676662809),(643,36271058496239748084465688),(646,1558296054712647754),(647,1558296054712647706),(648,8634071641874916556986),(649,1558295504352788506),(650,9187559539076595515507),(658,1747449987975569480),(659,6369444173129812637842476311650351),(666,1837521980522823709),(668,131955220553809),(669,53331682918429),(673,1085497266527494176),(677,114859759302076631938990136),(678,123709890822301),(680,3959816224),(681,63778184716348),(682,12618090910408166268998),(683,508965588275159088),(684,70730646931632084994351118),(685,1013424829015400495),(686,34760565381070958293868591),(688,1040449725315276938),(689,569517102945257196904988704902),(693,1585320401323098192),(694,15054128484548048707616),(695,1585320401323032608),(696,1585320401054597152),(697,6863013050369298194547),(698,15101305032),(708,4206335084795594637352),(709,129208120270962),(711,15436898419),(712,15705333875),(721,4169401056007138213937),(725,8892371099300633370793),(726,522476934429868064),(734,12483698720),(738,103916332548273),(742,3959881760),(746,136905372598441),(747,1085484072322023622),(749,131948576833616),(750,111834272426527463511351346),(753,9150666051479267508390),(755,1117024664419754081),(760,58830449360938),(761,123708950945945),(762,130305752514731),(763,1445719259778662482),(764,15235113075),(775,33853944816841031007174696),(779,8855504637145870639246),(780,72846488476887129179889779),(782,136351656140832),(784,8854919084525138214929),(785,194067762184224),(786,4464621025927824343072),(793,12766200854575686836250),(797,72845861093901949281116299),(801,9187564043225106022514),(802,1085487920612253835),(803,69521278376647797054750835),(804,114860719424482289627127837),(807,136351925583904),(809,16443531378),(810,1053921485226065969),(811,9187564043225575850098),(812,1121514517198987417),(813,15235178610),(814,136901345615986),(815,124808731189362),(816,1099002567986659442),(819,72846304045475188767637681),(825,75264524664630714949877933),(826,136905641074802),(827,136905640812658),(828,118211795402866),(830,136355885252723),(831,134704402956403),(833,14429577351),(835,8523364152535823220878),(836,596757829656330454279812120747),(841,1589821252104241226),(847,8523364149786573914226),(848,1085497268072366281),(849,1532018),(853,128657491705971),(862,432),(863,213856219643910),(864,8486466158039661658246),(865,216055242899462),(866,123155772473377),(867,213308745809960),(868,222652312666118),(869,136903493353653),(870,224853617901608),(871,3449143),(872,4169446089802912104465),(873,123709890822259),(874,3547451),(875,463901001343385614),(877,75264635128894884081246356),(878,111834272426527470155358258),(880,3318039),(881,3186971),(882,1121528812594897041),(884,3318043),(885,113811198722191),(888,158882920235048),(889,3350817),(890,216057524879400),(891,522480784801194034),(892,132505983885488),(893,16107307057),(894,576949579437753854169768378502),(895,162181455118376),(898,3579078226248215167008),(899,131951059468320),(901,569508639874179046496250413171),(903,1053962173397303378),(904,26391433494542),(906,7261360160768925175141195976376392),(907,3186995),(909,13355929156955920621615),(910,3350835),(911,3383607),(912,616564261504849560192244039702),(913,136905372393641),(914,1121514516997619865),(915,3547447),(916,8523233532751855820915),(917,3383611),(918,32989308665882),(919,113809252540462),(920,6125901788082387373775800200724527),(921,1711434386572542012),(922,10201727009),(928,3547457),(929,14430126215),(930,3099395317538511470598),(931,3187015),(932,218258695880776),(933,118211393020039),(934,222656742391880),(935,224306009833544),(936,64685206127272410331078795),(937,1121523313090437255),(938,1058459725174284427),(939,7896138809287613046923),(940,1121528812528042168),(941,16108044397),(943,481935193277063182),(944,3514703),(945,132505110650929),(946,186372858675272),(947,11437819058456290058278),(948,3383639),(949,34760011924705551143452694),(950,284755528881373903497283764246),(951,3514711),(953,9187564032779745624237),(954,3383643),(955,3416411),(956,3514715),(957,1022601344229814078840305811543),(959,93700274433748367059640342),(960,61057211016662830317445259),(961,3023201),(962,3948067152569081397327),(964,74962293200719307437859016),(965,932341891634405515),(967,64987437370481044064665735),(968,1855546824661360700),(969,3449191),(970,1080992568462647392),(971,109411956121219791879364655),(973,8523229028602338467990),(975,1085485721589457035),(976,3416427),(977,1103481976277581939),(978,3481963),(979,109412029935226482185691215),(980,463901001410535466),(981,33853944816845430664527916),(982,74962293200719307437867208),(984,123708548259985),(985,118210990121095),(986,15033663521),(987,409871001766641678),(988,13577312604388663763017),(990,121510196502728),(991,118210788909194),(992,3449203),(993,1085463728604979342),(995,132506252435616),(996,15052980063343929983001),(997,8302021239699354034383),(999,1085494517279613073),(1000,67704310532953211643822112),(1001,8486326530506415587462),(1002,7932820613957418115208),(1003,1441214007192518703),(1004,1058460275534078091),(1005,126455515504777),(1007,66528171753532),(1008,32989308600346),(1010,1049465170840576134),(1011,11807033199947459985440),(1013,4026925088),(1014,3383667),(1015,416),(1016,420),(1017,424),(1018,4243215057748501389391),(1019,1441184320109936669),(1020,8634058125027579355278),(1021,12987052816778924843040),(1023,11142617126028152455182),(1026,4746653365566915461945483857084550),(1028,53332421509152),(1031,2292177236118927681402880198508576),(1033,842258351462817825),(1035,136351656902713),(1038,1842038771739328544),(1041,8523238035801190350995),(1042,59485386977857125768472550465236992038),(1043,824254950284402785),(1044,4026990624),(1045,72845455409661261185933454),(1047,1116992773615460380),(1048,12483526717),(1049,792356586808438597562869219360),(1050,75264524642109966758838415),(1053,126454307012669),(1054,1053928081825964123),(1055,1080949679992873053),(1056,10470228001),(1057,4464634540573118103584),(1068,8523224525002308198514),(1070,131951059410991),(1071,9150639005139001606187),(1073,614085963759079988423983235104),(1074,9150593984536427307062),(1076,1117015865104793657),(1082,9150593984536695742522),(1088,1040428282691068039),(1089,72845455256526777952116872),(1090,7505070978810781986970028349177906),(1091,15033630753),(1092,8523287566047081267248),(1094,69521278376647796853375091),(1095,8634112177563386011744),(1097,11806956639300933345312),(1098,75264524642109967967109296),(1099,7932924208295196278922),(1100,891425033308082321392344514600),(1101,4464621031973259182112),(1102,5030616993865876554747850454548614),(1107,55616380669045303061651592),(1108,1121523314097250473),(1109,175934276067360),(1112,544998783004925981),(1113,544998784414605372),(1117,7859263322892843270280),(1118,517967839459205205),(1120,96768432914478),(1122,8892366595152122929266),(1124,842269349062525062),(1125,8302030246898474532978),(1126,100949475365906288218857546),(1127,113813011112078),(1128,1612416773058781282),(1129,1035949424760234190),(1130,8855473083357954695207),(1131,931005871798895180185370263648),(1132,9187559539076595622088),(1133,66524144861216),(1134,3221487645),(1135,10470162465),(1137,932357836364963985),(1138,238048025903136),(1139,3449209),(1140,3088705),(1141,72846488431799449416040480),(1142,71032952232058840738758770),(1143,1085494518890553551),(1144,8892384607350803734727),(1145,428),(1146,50583642456090),(1147,128657490829387),(1148,66527433523256),(1149,10469916705),(1150,53332488618016),(1151,53332220182560),(1152,8486497689285240144072),(1153,131951059804241),(1154,3099395317540793450536),(1155,66528238829624),(1156,3481959),(1157,517972787932479526),(1158,1040449725315760270),(1159,544999334170386520),(1160,6937391256114866212516770131591240),(1161,14020966784795389943840),(1162,8265073670418691309601),(1163,66528171720760),(1164,508963937799495697),(1165,544997684231667760),(1166,123151208546336),(1167,116562259992721),(1168,30790016974870),(1169,954876934080757899),(1170,1058448728514674830),(1171,11142297321521979711530),(1172,14020966784804046987296),(1173,4464630029828141572125),(1174,10201735201),(1175,1504253408134668358),(1176,581901641567992283501677453446),(1177,747786514375157185341655736334),(1178,11142671148878353784846),(1179,11142887365099632590862),(1180,4464621021529240895520),(1181,34456378341592113233592338),(1182,1396182408629731366),(1183,75264524642039040540368928),(1184,6125438744705404038538038238920710),(1185,175925820325936),(1186,75264524642039040540377120),(1187,1049437680969285774),(1188,1040432681274695830),(1189,2629947),(1190,4464630029826665177143),(1191,1044962122311065775),(1192,136905372786872),(1193,132506252337312),(1194,3959832618),(1195,3514721),(1196,1085495067438080145),(1198,3481935),(1199,1085491215993086097),(1200,1657456613932204111),(1201,12322934001327489499150),(1202,53332219920413),(1203,120407060603014),(1204,70125962498741015371522135),(1205,3416379),(1206,707150362641645626),(1207,102814874558598),(1208,1013423726350532641),(1209,1013431426891784399),(1210,1040449725382910154),(1211,3481903),(1212,62129588469840),(1213,4464630028177397710880),(1214,4243016880121228558358),(1215,3449175),(1216,3088727),(1217,63779392733266),(1218,463901001410535438),(1219,3547439),(1220,1040432131183337622),(1221,29319845722928921377816598),(1222,3416445),(1224,1121496924475826326),(1225,299616249518986732075791900727),(1226,995415378779332723),(1227,120410953146515),(1228,12550070355),(1229,508965587066945553),(1230,1044962120432017583),(1231,1040432130981970062),(1232,481918149437308975),(1233,128653330300989),(1234,62129588273200),(1235,13208413754460270542886),(1236,128650578813027),(1237,131951059501088),(1238,9187460449436949430387),(1239,62126366777376),(1240,842269899086766219),(1241,932347939015483531),(1242,517972787932512298),(1243,118211795673235),(1244,9150670557827942449320),(1245,842274297670213779),(1246,3481969),(1247,123159933321309),(1248,8855495627750747005067),(1249,1080987070167130256),(1250,26391433527334),(1251,544997681010171936),(1252,856683826994317094600625569815),(1253,1121528813869998255),(1254,1085491219147604110),(1255,8634058125027579117706),(1256,6494024117452704669832),(1257,62126433886240),(1258,522468138336845856),(1259,517946946456313882),(1260,544997684231733304),(1261,63779258589276),(1262,6368825186185023938097789209231366),(1263,8523413684433464967302),(1264,6789122481387425939603),(1265,7674750867052342616200),(1266,91812442529834),(1267,53332219789341),(1268,17833685210871661313736710),(1269,1918659564040838266886),(1270,32340684347767820887670790),(1271,16643956851),(1272,3416435),(1273,126034796857422979273547858),(1274,11142315338119445266446),(1275,1117021357562339383),(1276,30789479956497),(1277,508960090113040416),(1278,4243233075995502854223),(1279,1666398390298755122),(1280,1053944579265749130),(1281,127558851551271),(1282,132505379938511),(1283,1117024661198209056),(1284,13208332681418425950255),(1285,123709756219537),(1286,11585073225236054728730),(1287,1058466322848465038),(1288,96723216208173269390852128),(1289,111225640025575111036100625),(1290,1630427866859126826),(1291,1040455773166624934),(1292,4888640139939974774716667598012592),(1293,936859236700323945),(1294,8486515705333017067720),(1295,103915594293390),(1296,96218677321870),(1297,48384350666774),(1298,32644945066126123295170586),(1299,1103499570611110003),(1300,1085481323139809415),(1301,123708481151121),(1302,136904767307808),(1303,7708226869975078991171395145662512),(1304,132506252443855),(1305,1711429987989159996),(1306,63145794518835847095676071233095958580),(1307,118211393167510),(1308,8302003220902328230038),(1309,8486439136440018600103),(1310,1657386792460615728),(1311,114363102093451),(1312,123709890977992),(1313,1085491215724650529),(1314,1360178899908419598),(1315,175934343151664),(1316,9150670557827942711496),(1317,34156102444244794721402912),(1318,118209782145162),(1319,91277847448039477437923375),(1320,131951059492896),(1321,136904768651379),(1322,9150666053128802877545),(1323,1121530463741853896),(1324,486447589735653418),(1326,1085491219147604166),(1327,544998783407841367),(1328,132506252378321),(1329,69823804979453883109982342),(1330,15101173920),(1331,8486322025807343861928),(1332,16712106153),(1333,1080957378722119729),(1334,100617461899411),(1335,123709756670152),(1336,569514684466392652439331405958),(1337,8597218666330316988586),(1338,481935743771099215),(1339,53332421525578),(1340,175925618802717),(1341,1080987619922919581),(1342,1441218405239021600),(1343,7505387856700126030729720984199195),(1344,1630365194696540234),(1345,47834259308566),(1346,1121528813870276723),(1347,1121528813870252208),(1348,1085496168627806416),(1349,66496823744058005491163275),(1350,8523206506205483950226),(1352,1040449725517127830),(1353,100953866267494516076961806),(1354,29319845736440270149648410),(1355,1085494518957400233),(1356,12987052816778052313120),(1357,1035925232752582790),(1358,9187564045425672847533),(1359,1040432681274703918),(1360,100616656593031),(1361,1085468127255666827),(1362,1040432123062132782),(1363,114363102478471),(1364,63779258458189),(1365,8080619774019407945867),(1366,981902930495455347),(1367,1121528813870293106),(1368,91812912316438),(1369,1035946125889749192),(1370,8486466158589753508040),(1371,13577312604388260962351),(1372,1121528813870358643),(1373,75264524642109967228846195),(1374,886401642377635721902182555727),(1375,571992983282041853086264336499),(1376,1040451375120064627),(1377,131945422250016),(1378,13208386729564038815782),(1379,8560329705974331457736),(1380,1040455772629491847),(1381,136905574195431),(1382,936862535235281035),(1383,136903225057395),(1384,1121499123901980838),(1385,517976086736068650),(1386,12986944727088460570656),(1387,8855378505021028368525),(1388,127008023134415),(1389,12322906976431257542670),(1390,981902930294153331),(1391,118211795427475),(1392,53332421574688),(1393,8855486620552029077654),(1394,6863013051470286495859),(1395,9187564043223428407462),(1396,4169450593402606714912),(1397,8486488679886492393677),(1398,117657945956491),(1399,1657386792527863825),(1400,1121528813870252205),(1401,8634058125577939419334),(1402,981902930159935603),(1403,27448025128),(1404,132505044328562),(1405,544988887400505424),(1406,544997683493404731),(1407,815239503753166984),(1408,62871780292669494613074056),(1409,3911169165215450349574),(1410,6863013045421294633075),(1411,70730646913613844503167147),(1412,15034171485),(1413,134704403030131),(1414,127558852591655),(1415,321),(1416,127000640020519),(1417,569508639874179046496250486899),(1418,4026990640),(1419,1040449725516931207),(1420,916150591327488634579128811570),(1421,136904768725107),(1422,579425459257975626493840007265),(1423,96768768565387),(1424,11878760480),(1425,1441214006319906845),(1426,792729753094414482),(1427,1666466560019808338),(1428,33853797224871843798065199),(1429,127008023118031),(1430,8486488680436583743688),(1431,1058470170803388525),(1432,134705007009907),(1433,124528251687765581783891993),(1434,75264524642109967228846280),(1435,75264487744095128156168307),(1436,16711614581),(1437,75264487744095128089059443),(1438,932341341542989970),(1439,968374537346556018),(1440,1278013),(1441,569508639911113083534869594227),(1442,1040455772025577647),(1443,8671005660219421368459),(1444,14020070494803673833564),(1445,517964540790104090),(1446,12765664862997775466522),(1447,6973707030560253460595),(1448,6863017558368448749683),(1449,7785363769252576936051),(1450,8855419042363597398048),(1451,594279228978066643760893263987),(1452,118210789040281),(1453,8892389088408227872910),(1454,569518312461471699435135221875),(1455,1711434386572673083),(1456,136905573769387),(1457,14429634631),(1458,136901614207129),(1459,198465338834984),(1460,96768433111086),(1461,936862535234707471),(1462,127008761258150),(1463,69521278363136448215449715),(1464,3758489632),(1465,118207768879242),(1466,63475173277808086433841299),(1467,1441218408795824169),(1468,9187577553474702426318),(1469,1085468127255675049),(1470,134704335847539),(1471,136905372278937),(1472,1657386792259428429),(1473,104580717454789895864901658),(1475,179773641162792),(1476,1053968764427460658),(1477,1666466566462398514),(1478,69823399115032921807872115),(1479,1103501769634365555),(1480,121510733349021),(1481,136904768422005),(1482,32038452888361113923944458),(1483,15033565217),(1485,136901480063090),(1486,12765664863547799822362),(1487,136905574121529),(1488,1121528814004502732),(1489,1121523315976560841),(1490,1585320400987529296),(1491,103371644061222677013782550),(1492,121510464962674),(1493,136905372541043),(1494,101716906614956),(1495,175925820325920),(1496,9187528014428556943513),(1497,175925820260384),(1498,31131758528153741401669642),(1499,118209782112370),(1500,17531343052985563827470346),(1501,12415533088),(1502,1103484175300837491),(1503,950359589014364275),(1504,8892371076209278574706),(1505,931003755957106702728525938744),(1506,123708950937633),(1507,6752269527285920612497),(1509,12684034080),(1510,9187523502032567820403),(1511,9187523510829667696793),(1512,62129386946608),(1513,136905573720217),(1514,53199119357155448965939336),(1515,1044962122311327951),(1516,113809252556943),(1517,9187564044322335940742),(1518,9187523502028474179699),(1519,1666395090622799925),(1520,8560329705974331482318),(1521,1711434386572542011),(1522,11843327641718031310870),(1523,114363102224523),(1524,968388282986676362),(1525,64383048328715367900954771),(1526,6368958884011645846577117779017768),(1527,114363101986891),(1530,56825306493165181198278796),(1531,517973337956999210),(1532,1085496168627699915),(1533,1058460275534569670),(1534,481918149437284378),(1535,9187564044874642219212),(1536,1085485721589465289),(1538,343),(1539,9150593986729276547159),(1541,1837521980254511180),(1542,66497856869814173953056908),(1543,75264524655623515695079595),(1544,1044962121035997319),(1545,517946396499173398),(1546,1058442131310518414),(1547,136904701190297),(1550,1035945575932190859),(1551,12618090910408166268950),(1554,995415928132460742),(1555,62126165450784),(1556,1072111691360620170398830813226),(1557,63779392602162),(1559,4464639049123836264488),(1561,1040432681274490926),(1562,16644489273),(1563,116008611299462),(1564,116009685147786),(1566,1085497266461343889),(1568,579421832554398342737652990090),(1569,1711427238203187229),(1570,7626485627525553365355790273511464),(1572,175929981050912),(1573,1711543786435682336),(1574,213308745850927),(1575,123709018407069),(1576,1441184319908610073),(1577,222104838873135),(1578,1058459725644292241),(1579,1085463729074946190),(1580,932356186829086859),(1581,8486322025257252274310),(1582,8633913992245169733770),(1583,1121523314164433063),(1586,981868287690743863),(1587,1040428282691272873),(1588,544755278406032920444406988938),(1589,71334740861516985543000203),(1590,62870636662092568835793031),(1591,93469629595694),(1592,132506251952285),(1593,1585320401255989280),(1594,72845344589573134576918664),(1595,1794162),(1596,66496823744058005826723980),(1597,136904768463029),(1598,11437499272096421175334),(1599,936862535705018507),(1600,12618554794363924963398),(1602,127008760782983),(1603,1693419988063158328),(1604,1441184319505956881),(1605,1657439569421631536),(1606,113808983597131),(1607,1085496166949920910),(1608,1121528813870399654),(1609,123708950970525),(1610,123709286899872),(1611,63779258589244),(1612,359),(1613,13208990287230585815110),(1614,1049465171377447046),(1615,71333560143779537324466315),(1616,1121520016569270456),(1617,13651113095330943262770),(1619,113259361722383),(1620,13577884581332616077360),(1621,12987016787981905428497),(1622,1040445325121503367),(1624,1657386792460754961),(1625,17531121683048928624328710),(1626,56826413423925238221193362),(1627,132506251927705),(1629,1085496168627437740),(1630,842269348727054478),(1632,8523413693231168536710),(1634,101716571013289),(1636,995415378779332754),(1638,6862977020473640075402),(1641,1085495068646342832),(1642,833266548525547670),(1645,968374537145409671),(1647,123709756604576),(1648,995409880751382726),(1649,1657386792527716369),(1650,56826413423925238221193367),(1651,8634112154473641828406),(1652,121510666248348),(1653,1013429776415981724),(1656,463919145969901590),(1658,96217066512527),(1659,127558852501670),(1662,132503232192687),(1666,128106460790951),(1668,10469777441),(1670,132503232192657),(1671,7416298266895443984529),(1672,1121528814205984944),(1673,132506252443860),(1674,62126366654481),(1676,132505379938449),(1677,1103505618394939548),(1678,7248511035),(1679,66528171884636),(1680,14630527069),(1681,1121523315976298665),(1682,981896331680506002),(1683,1013423729169260689),(1684,1117024664621293736),(1685,74962293200719306162569384),(1686,1117015863091470423),(1688,8486515702034012422344),(1690,1657386792460615727),(1692,1049465171444646094),(1693,96768768655499),(1694,10469376032),(1695,117655865139289),(1696,11476099122),(1697,1085491219280551951),(1698,1925234),(1701,1121528814071316649),(1704,6789217058629136621704),(1706,1085494515534741673),(1707,8744810635517526139046),(1708,1540340479806816278),(1709,74962293200719305290121384),(1710,1058457524674879630),(1713,8523413690482456576143),(1715,74962293209700666021634215),(1716,4746653365566915461945481910894726),(1717,56826413324833400894414988),(1718,123708481183889),(1720,1657456619972001840),(1721,103367400792108542871592982),(1723,1121523862846480534),(1724,1053967119656853683),(1726,8671005660219421343883),(1728,136904768413849),(1730,8265132239754171080737),(1731,70729023460508926341406892),(1733,8264934056631018258465),(1734,968375087236792473),(1735,995415928602190022),(1736,8117288054694178029595),(1737,842273747646120104),(1739,1008926169808633888),(1740,18438258805648117498970122),(1741,62129588371516),(1742,13872496542763753201720),(1744,1085463728873414798),(1748,6899911046515666509959),(1749,136349643120727),(1750,131957099659312),(1752,1121528812326477993),(1753,824256599686324359),(1754,10403111055),(1756,117276946601783268303298598),(1759,136903225057464),(1760,1121499123834757255),(1761,6936818046012461760659),(1762,118209782145048),(1763,8855491099951259574315),(1764,1040432681274720431),(1766,8080516174183870578843),(1767,126457662332999),(1769,933994),(1770,11437499272096421175318),(1771,136901614297260),(1773,828762948898177171),(1775,100615582834826),(1776,11437373171306787553299),(1777,8486470650642897944723),(1779,123708950913169),(1780,1612345298024603689),(1781,1819518574713471015),(1782,968358042658816138),(1783,1121498024188764299),(1784,4543799557155107736773363735101585),(1785,14429872275),(1786,7707543455745294179808203487191087),(1787,12214804537),(1788,222657614946376),(1789,1441218403963764753),(1790,36272091640024608841080881),(1791,108208011521560239842902054),(1792,224306882388040),(1793,13651707627107141738546),(1794,544988887333396560),(1795,1121528813870227632),(1796,6863017558368784269427),(1797,134697758580828),(1799,74962256293718159898493070),(1800,8634112156672665083962),(1801,940945655496914586780666634288),(1803,6125540256393235927987932551790632),(1804,1040445877024596103),(1805,1058442681200550027),(1807,12987016787981838319633),(1808,932341891634380939),(1811,1008908581313396769),(1812,32989040082969),(1813,981886983751221391),(1815,1121530463808970936),(1816,544988887064903712),(1817,1932087675817869326),(1818,123705796829329),(1820,1657386792259280913),(1821,8265132240304329556001),(1823,123709286514833),(1825,4464621021529240764433),(1826,123709823811791),(1827,1121528813467541680),(1828,13873068562588793446456),(1829,11843327642267988451354),(1830,1441218405171912736),(1831,123159932698656),(1832,64987511238522682488291475),(1833,891425031574052344718489354278),(1836,1085495068646301872),(1837,614091105900292572028834799814),(1838,3579087224650907131951),(1839,11585046203638290464813),(1840,11585037196439035723823),(1841,72845455256526777952116878),(1842,1040432681274704047),(1844,111829881547431942942285874),(1845,12618036865563303231567),(1846,111834013960417611940257874),(1847,7416419864085382987921),(1848,8855274878243026100282),(1849,1008903635055517729),(1850,16644243513),(1851,1117010917370249273),(1852,7261399777570449922909246547361830),(1853,103916131229862),(1854,931039112868096016611281748041),(1856,123709823328401),(1857,13892714529),(1859,103916399558813),(1860,824254950418817166),(1862,96768164479022),(1864,1441182120080048145),(1866,1711431636585504828),(1867,113260167282749),(1868,108202661326189092844003375),(1869,1121528813870096557),(1875,1121528812259319953),(1877,842269349196734606),(1878,12618469225971206258775),(1881,1116992772810154000),(1882,96723215973965194959642656),(1883,224858248552505),(1889,6493974569610130817105),(1890,436900295977967656),(1892,72845418363038630533013646),(1893,66498483964537087903039633),(1894,39216688545572550453213186462837874828),(1895,66196547657538609962229900),(1897,136905372401833),(1899,6789217058629136621718),(1903,13872496536165609562167),(1904,1121498023584923801),(1905,7859141725703172726934),(1906,111829881506892948957519927),(1907,1053962166686457949),(1908,707145415577936006),(1909,435803256654173686345998860422),(1910,1824007880823758854),(1911,936862535504150543),(1917,10201341985),(1920,1116978477548707933),(1925,62870636653077122505597064),(1928,127008023109782),(1936,9187518998431128805529),(1938,1040455771018895529),(1939,986402131471908998),(1941,7896044216647773003834),(1943,435805674616520401644369838214),(1944,123705595469969),(1945,123705326968925),(1947,842273747645841542),(1948,74962256293718160435437736),(1950,72846267097939996992471174),(1951,8671005660219421614219),(1953,584378731421040985658298343599),(1954,119857236893723),(1960,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6be1c787591385 0x11140d78a050c41 0xe4c2208b970ffa 0x21543f8897f09be) (w 0xcbc0c3801b1afa 0x3ec428839f10b6 0x2124086884d0912 0x61e06c8ddf02fa)) (q (w 0x21240c380a10245 0x136a050c0d902fa 0x2bb40688123980a 0x36424480fb0142) (w 0x13cc09140a1909a 0x6ba091c84d10b6 0x262a0c3c32f10b2 0x61c42d84f31612))) (q (q (w 0x267c22287f90726 0x377c42680fb0ea2 0x3514257838d10a2 0x61e05080d9096a) (w 0x9e43148c290f75 0x215c2d9860306be 0x48c1978aaf0d36 0x48e6e98845040a)) (q (w 0x13040918093030d 0x122407d84af096a 0x377c0be88490142 0x1a42091c85101b2) (w 0x39d42d984db1302 0x3440108c1110b6 0x122407d8aed0232 0x346050884d01b2)))) (q (q (q (w 0x1114236855b0455 0x5f642282e30233 0x1fc4221897f1ab1 0x196375899f00ca) (w 0x390c02081750271 0x1ff442d81c705f6 0x36042d784c310ae 0x119c0ae846d08de)) (q (w 0x5f417185b3088a 0x25fc26d84df0726 0x377c032810d0fe2 0x36442680a101a2) (w 0x6a032c0fb0912 0x137c1c9844317b2 0x48c1fb87f112fe 0x122407d806510a2))) (q (q (w 0x3446ef884d01b2 0x1cdc3ee891280cb 0x148c2bf817509ca 0x148c57e40a18aee) (w 0x215c4ec85050aee 0x1e7c1a28d1281a3 0x216c73a80d08247 0x44435188490142)) (q (w 0x57459588531b8a 0x3643a5800d0246 0x81c55640a180ca 0x34270815d0142) (w 0x28606c80650e96 0x2dc418586991ce9 0x15dc23787350df6 0x28426084bf1462))))) (q (q (q (q (w 0x2e32050c0650222 0x34652b869905f6 0x39d428141238116 0x6c068417d90b6) (w 0x371442b817d0246 0x1304088888710a2 0x34050838d093a 0x34603280d90e96)) (q (w 0x14ac091c6930add 0x18c222816b105a 0x110c22083db00b2 0x1384244801b0336) (w 0x214406c874b001a 0x130c08880a1110e 0x19424d884f097e 0x5f42388acc82fb))) (q (q (w 0x1943a5800d09c2 0x2b32068c0d101b2 0x248c2eb417d923e 0x240c0c141878f3e) (w 0x12cc42a86a302fa 0x28442883f707f2 0x3406881870222 0x19427080d90e96)) (q (w 0x214400d844282fb 0x194270817d0142 0x22c48f843c8037 0x3440be801b0143) (w 0x1943a584e1001a 0x32545cb401b81b2 0x5ac46f406582ea 0xf8c34f40d182ea)))) (q (q (q (w 0x309c43f417d971a 0x6be2d982be8307 0x3420e3c5450af5 0x5aa029c05b00a6) (w 0x63c02cc05900c6 0x76e0c68a8a81a3 0x94016851b0885 0x81e00d80d9023e)) (q (w 0x200440584931019 0x139439b8eb48457 0x117442842bf908a 0x21543fe88570bb6) (w 0x110c6a283fc8747 0x47c012802d000e 0x12bc1c784b50036 0x48a103c0d9040e))) (q (q (w 0x254221844507b6 0x213c6908025005a 0x45c0c2809590a2 0x48e06c801b0912) (w 0xfe421d84451011 0x2e5c428884f001a 0x138406c8123021e 0x3646f64123840e)) (q (w 0x122404a4185840e 0x36400d8185022e 0x2540c28886812b 0x81c27081230eaa) (w 0x9400640958d4a 0x1384221812381b2 0x16cc3904185840e 0x2f442c181b510b6)))))) (q (q (q (q (q (w 0x240c42e88531426 0x21543fe885110ae 0x298c27287af108e 0x1c0508c59108a) (w 0x122407d85d7030a 0x164424d84e10036 0x146c04a8207094a 0x61669089da8143)) (q (w 0x3640068025139d 0x25410380a109c2 0x14341ed844287f3 0x214427084891a42) (w 0x2844798779109e 0x21744c244b5840e 0x1fc0498bd9108a 0xc2c34d885a8a07))) (q (q (w 0xfe428184b48a57 0x6c423885301b2 0x16cc342852a87f3 0x21140da849305e6) (w 0x29dc1ed84430dd6 0x12245c789a91306 0x1af4393884f10aa 0x2fa225ac7f10f26)) (q (w 0x12d424e8187140a 0x36407d885307f2 0x28404a820709c2 0x61e428801b108e) (w 0x30e42b083e30d0d 0xaca1f1c4e10872 0x32429282cd067e 0x144c28682f305ea)))) (q (q (q (w 0x1af42f887790e4e 0xf4c5eb858111e6 0x1a1c0d683db077e 0x2144244817d121a) (w 0x1c420bec49d109e 0x21744448845035a 0x5f403f86eb108a 0x281448f885707c6)) (q (w 0x28406c80fb093a 0x25442a801b108e 0x61c2708439088a 0x176c42a417d840e) (w 0x199c71042b3888a 0x298c37587f90566 0x169c3df802b0b66 0x10e40be8591142e))) (q (q (w 0x138400d80d9030e 0xae0508095040e 0x1660ba80590f69 0x1baa04ac7f904dd) (w 0x1f2c22040a181b2 0x1384050817d939e 0x25a050c02b040e 0x5f401281171bce)) (q (w 0x138400d80d90142 0x5c2050c02b040e 0x5d40ca88171796 0x9bc10a80790af6) (w 0x1ef4236846f14ae 0x57426084c308ce 0xcd434c8d2880f3 0x17ec13484eb03ca))))) (q (q (q (q (w 0x57c03c85af142e 0x103c2218a0f124a 0x574260846d08de 0x16cc08c40798882) (w 0x1cd43f341198b5e 0x139439b846f0ab6 0x1e4422811914ae 0x11b42608c37021e)) (q (w 0x48c220846702ba 0x6c06c8c390142 0x1e6015820709c2 0x5d4236846f140d) (w 0xb8c0ae84bf0af6 0xac00d807909c2 0x138417140a1840e 0x15ea08cc20700f2))) (q (q (w 0x127425f89ad024e 0x28408c815d0936 0x1c08b802b040e 0x28606c801b00f2) (w 0x14c46f80d10885 0x49c34c8a0680a7 0x130c26080530af6 0x11bc0ae846d0f7a)) (q (w 0x24c62c844108ce 0x1e400381170142 0x6c10384e10056 0x12c463b401b81b2) (w 0x1e0c70f402b895e 0xaa44ff4053947a 0x14e22e805280f3 0x2866a2858d0cc1)))) (q (q (q (w 0x1524068c4b301c5 0x18446ad40d9871e 0x45e4dc86151372 0x37f208cc0ef02d1) (w 0x366c41487eb097a 0x1bec1c14123992e 0x5f60518b9682bf 0x2b420c3c0a311bd)) (q (w 0x7960d483291b52 0x81e56c801b1e21 0x9a65c8814d02d9 0xd7c5d7822f1765) (w 0x83e118820e845f 0x6aa118c28f04d9 0x8c20f2c1e51b82 0x346431e42318386))) (q (q (w 0xb3619381aa8567 0x1cd219ac67b0721 0xf8e420833f8322 0x127c5f543f9910e) (w 0x153c25f84e6881f 0x5e60bc87f68873 0x21bc4638e4d10fd 0x21404186be88bb)) (q (w 0x1f2418f86cc88cf 0x127e2dd8e7c863f 0x144c023892f0e89 0x13bc1ee87b70a1a) (w 0x38221eec49109ee 0x7cc09944af9bb6 0x63e072818f0faa 0xe0c1c081df17d9))))))) (q (q (q (q (q (q (w 0x170a0efc7410daa 0x1cc5fa41f38f3a 0x12f62c188be896b 0x15fa270cbe50fed) (w 0x1f540c7804107aa 0xf560768c68831f 0x75a068c0d11991 0x2c20f41d183a2)) (q (w 0x1ff40e2884883af 0xb8e1d482e2883f 0x253c69d8635087d 0x712281c1cb0126) (w 0x19141fb89cd172e 0x1fc13b8256838b 0x261c4228205038a 0x21541fb85030d7a))) (q (q (w 0x7164248c770b22 0x1aa40e286450ff9 0x140e47e8850838b 0x297421d8915088a) (w 0x10dc47883bc8a57 0x6c29085230a56 0x307436080930e16 0xfdc0058007099a)) (q (w 0x9dc49b452b98ee 0x261c2a4c8450ffa 0x191403f80930d7a 0xc2c58f81d28a9f) (w 0x1fac1c0872304e2 0x23f42918f010a42 0x1af43a08007073e 0x1b14418849b10a2)))) (q (q (q (w 0x1114502849b1556 0x191463b89cd087e 0x714295884d1802 0x1a94354854f07ee) (w 0x74e5908b1e838b 0x74c42281c51585 0x2f143da41d39062 0x216a0e9c1d30a57)) (q (w 0x11e4420454f9166 0x11e60ba87b511be 0x21142adc8311585 0x158623c81c50126) (w 0x1a722cbcae50539 0x7144d545c38652 0x2b0a2ebc83108f2 0x714422883108f2))) (q (q (w 0xfdc00386c08c43 0x199e2f388508cc3 0x198424d852111b2 0x34ea343c39107ee) (w 0x233c34381cb1642 0x175c31088e31a4e 0x20c40e984790ac2 0x199a0e9c1c507ee)) (q (w 0x198424d8e4502c6 0x2e4400d8b530396 0xfdc04988cf1556 0x11e60e981c518ee) (w 0x158655583a709c5 0x1c2b0801b07d5 0x217449b43eb98ee 0x1af403f808b130e))))) (q (q (q (q (w 0x211435283eb0cc2 0x10ec69485a687d7 0x9ea2b0c3a91746 0x217a13dc07f0116) (w 0x27142f987351272 0x1114422885d1386 0x6440ed8d2c8baf 0x169426c86950bae)) (q (w 0x9ec221843f0726 0x289c5a984c3035a 0x2e44244801b0962 0x1dbc4c385611556) (w 0x5dc42b88f30d7a 0x2c42686a50b22 0x21140a88c7707ee 0x7140e9847907d6))) (q (q (w 0x74c23c83eb040e 0x316a0e2c6a9038a 0xfdc486800700c2 0x218a0e9c1c50126) (w 0x2c6c173830b0fbe 0xdc429184c5098e 0x6ac55585211062 0xa3c31a8b970936)) (q (w 0x11144678645140a 0x31dc00582c9087e 0x74c62d8213049a 0x1c1fb890d038a) (w 0x1faa164c2710126 0xfae29583719062 0x9c41fb88cf1722 0x11e60e2824d0126)))) (q (q (q (w 0x19422e8a3d1421 0x148424d891f02c6 0x13943a087af08f2 0x111446782c90d7a) (w 0x93463b86a5087e 0xfdc0e981c5121a 0x1482032c2710126 0x233c520815d0936)) (q (w 0xb261fb8093087e 0x148c0ba88fd1065 0x270c5558521016a 0x10fc22288cf0936) (w 0x79c59b81e900ae 0x1af43a081d5034e 0x316469d8d051976 0x1940038c5b0426))) (q (q (w 0x74c63b86a50592 0x24c1fb890d049a 0xa147594479838a 0x1af43a087eb0702) (w 0x1d04112845d06be 0x11e448f8b970d7a 0x79c0d38cbb166e 0x34ec0d681d51a0a)) (q (w 0x316c10982c900ca 0x1c0e98c770d4a 0x93421f8c590726 0x71404983f7121a) (w 0x2184368880080cb 0xfaa0e9c86f10da 0x2c7c138815702a2 0xfdc4678cde83ab)))))) (q (q (q (q (q (w 0xac29041e78126 0x10fc00589c3090e 0x1941fb80930057 0x341465d422583aa) (w 0x27fc42d42859a76 0x136443288750552 0xb2642687710f8a 0x23941858135102d)) (q (w 0x122400d8a850592 0x1a2403e8aab01ea 0x6ac14282710c6a 0x1aa40e28c590726) (w 0x28143528c770b22 0x1b041188041087e 0x2e5c00388cf00ca 0xfdc0ea8645139a))) (q (q (w 0xa2c3c5407d8126 0x90c033407d80fa 0x288456b42318426 0xa16049823100ce) (w 0xb7c0b4884106e1 0x47c5b0869915fe 0x247c05980b10cf6 0x383c2e88947053a)) (q (w 0xa1402b825d0b52 0x10fc00582710462 0x19435480070d82 0xfdc63b8591038a) (w 0x1f404981d50d4a 0x3cbc76787b4850b 0x25a4511429d82ea 0x2e4407a81db07f6)))) (q (q (q (w 0x2bc09940f5909a 0x47c0cb80f3026a 0x3d441888290616 0x233c693891f053a) (w 0x3414354843f0726 0x2a340e18c59038a 0x194360800b1a76 0xa141358057000e)) (q (w 0x15e04983f703aa 0x5d45138695140d 0x89452081e70a42 0xa1469d8d0500ae) (w 0x1940ea8c7700fa 0x2c0498c59119e 0x156a02bc1c507ee 0xe4c54183fb0be6))) (q (q (w 0x21342bd844302ea 0x1484244849b0d52 0x273442281c50a82 0x20b2032c05707ee) (w 0x57421f407d9646 0xaa032c3f700ca 0xae03284cd07ee 0x236c0b187311421)) (q (w 0x11144e186a903a6 0x1d044c388cf087e 0x21344868c770d7a 0x2e5c0e283f70056) (w 0x211442e86a500ca 0x148c281402b80ae 0x10fc2228065172e 0x321c40840af87ee))))) (q (q (q (q (w 0xc2c27287cd13f2 0x20c40b6819b026a 0x16cc0fb82bf06ae 0x126c33085a9150a) (w 0x2bc290801b0986 0x1aa463b81d10b22 0x2e5c015843f140a 0x21140e283f7000e)) (q (w 0xae03286a500ae 0x1e5441c8c4310f1 0x2bc3da88fc815f 0x10fc22284e50fba) (w 0x148455585231482 0xac32283f70d52 0x3d628b80af8d4a 0x137c1fd81db0f69))) (q (q (w 0x247c261849b109a 0x3d4221843f0726 0x7141fb88f30ede 0x3d605784890056) (w 0x20fc78081af179d 0x164442288fd1c62 0x76c42884e50f5e 0x213433084df07f6)) (q (w 0x23cc261849b0ede 0x10fc1c98445123e 0x19140e283f70886 0x122435280570056) (w 0x2bc07a8517015e 0x31dc1fb88cf00ca 0x2c00389148057 0x5d40e340658056)))) (q (q (q (w 0x22c46f8065015f 0x25cc17140658056 0x24ca07ac0571482 0x1af44c3819790ba) (w 0x1c21b846d13be 0x1fc02b8845038a 0x1644354802b0116 0x6be2bb8c770d4a)) (q (w 0xf3c4c38a89032d 0x1aa43528c250d7a 0x22c03f8057108a 0x3d40e289731482) (w 0x108207ac02b035e 0x1e843f88793044e 0x22c42e41978fde 0x18042d98196835f))) (q (q (w 0x6bc502863d0c7e 0x1af44c3893304e2 0x1a94354859114c6 0x21140e280070936) (w 0x31dc015807f00ae 0x18041138848832f 0x6bc27184370c7a 0x261c3d0893304e2)) (q (w 0x1a9410386bd0fde 0x71463b81970d52 0xac03f8057108a 0x71e21b8f3c832f) (w 0x14842918b1b0715 0x71c21d862f0c02 0x6bc1fb800704e2 0x1af44c3807f1266)))))))) (q (q (q (q (q (q (q (w 0x1a94354819718ee 0x71402b88450056 0x38c4447864a83a7 0x289c34a885b0cca) (w 0x2c31781d30912 0x1fc43e080f500ca 0x6bc0e3843b088a 0x1af44c3893304e2)) (q (w 0x1fc0e2884d18ee 0x1a943548057108a 0xfdc003802b032e 0x16cc13b822a80cb) (w 0x9c40d780650c72 0x1fc44c387931266 0x1fc02b88450d7a 0x1aa4352802b0116))) (q (q (w 0xe8a032c1c518ee 0x9ec0d685a90b66 0x22c42286bd130e 0x216c279868a835f) (w 0x13943e6885113de 0x7441e185a90b66 0x31dc2c88065035e 0x15c00386a50d52)) (q (w 0x65c42680f50056 0x14ec416402b838a 0xd1c63b406590a2 0x1a9442388551092) (w 0x4ec02b8845038a 0x2b12015c02b02ae 0x1a7425785b3035a 0x3d614f80e080af)))) (q (q (q (w 0x2c5a0cbcb63134d 0x95a0d7c58d0cbe 0x2b9a0e2c2770102 0x326456241c78396) (w 0x72c04887c283a3 0x75637d8a4683a7 0x39d447c87631285 0x139439b885b1b56)) (q (w 0xd9c19086c683cf 0x1cdc62487eb16e2 0x2e9c426422589ca 0x8ae04687c2844f) (w 0x351401286a70051 0x9b45d68306804b 0x7240038ccd19aa 0x7240128925060e))) (q (q (w 0x24942de826c8053 0x4341f181c9004a 0xf9410440258052 0xd0402683428053) (w 0x9ae72583828413 0x9ee00180ef17e9 0x3ba2142c3330271 0x3bec0ba80bb18da)) (q (w 0x157c5cb8cf51a12 0x2dfc33d81aa853b 0x148c68f42bf9596 0x2e5c68c829c8593) (w 0x14a43b6429d8abe 0xb8e07d8d7285bf 0x242a1a3c5651695 0x38cc4794371835a))))) (q (q (q (q (w 0x44473a438b8732 0xf961e585068747 0x2b2a1f5c5950c99 0x25221fbc95105c2) (w 0x252c53e445d8f36 0x100c47e4479941a 0x23cc3b08447085e 0x121e4ce88448807)) (q (w 0x12c6087803315fd 0xa72261c7df10b5 0x3bc0d5429d8522 0x2c7c6c5816b0072) (w 0x2e5c034808902ea 0x16cc54944c78f6a 0x140e4798bd10ec2 0x139a29dc56b10a1))) (q (q (w 0xbca07cc0f91176 0x15060da819701f6 0xe4201bc10f006d 0x37e40d1455b875a) (w 0x1436f81068ac3 0x2f420d80b4820f 0x163662e8844817b 0xe440d583af13c5)) (q (w 0x2da1d7c07300e2 0x5d43c745958d06 0x15e43d9854c8b7b 0x16f60ba85bd172e) (w 0x15e42a680350b29 0x5d42de88870e6a 0x5d42bf8886806b 0x15340b280368b2b)))) (q (q (q (w 0x3c41d740378af2 0xcc25881370262 0x16540878037172e 0x3e201ac175006a) (w 0x210446f810f0066 0xd60048175006a 0x7e011801f09d1 0xe6a011c29b10ad)) (q (w 0xde136826f03da 0x15142a680d10631 0x24078815d0af6 0xf8c0878131006a) (w 0x43c07c801f02ea 0x7c004817507c6 0x12cc351822881f3 0x240038e3b0a3a))) (q (q (w 0x6ac120841b0e86 0x2f4258813703da 0x3c434187b30722 0x221c00f810f0262) (w 0x5d45cb80350f6a 0x1d0c1c880d901f2 0x3c448f80090f66 0x7c0ba810f0262)) (q (w 0x3e45cb87b5110e 0xd5c459401f806a 0x1a940a8885502de 0x2e5c3da817500d2) (w 0x129c0a68520806b 0x4ac7618978817b 0x216c52986990b66 0x9241598857006a)))))) (q (q (q (q (q (w 0x3bc58585c506de 0x21540ed8ecf02de 0x3403486a502a2 0x7c0ba8c77017a) (w 0x2f65cb87b5110e 0x214c2e583ad0b5d 0x1fc1388261130a 0xa7405b80bf108a)) (q (w 0x3403481751a32 0x221c01d87b5003e 0x286a06cc2e9172e 0x9c4218862d0726) (w 0x3e605b80bf00fe 0x261412c8b0d10a5 0x19a087c6bd130e 0x9e4087807f1a82))) (q (q (w 0x19e5cb87b500d2 0x27441a0835704f5 0x19c422878103f6 0x113c07c83d3079a) (w 0x1d8436a80d910ae 0x139447986bd0f5e 0x21240ba82a910a2 0x1ed400f800d00d2)) (q (w 0x212c5cb88870076 0x44428b84e680cf 0x2e442a38067108e 0x2f40158ba9110e) (w 0x1ed400f800d02a2 0x3946878b9080cf 0x221c05e80670216 0x1712033cb970f6a)))) (q (q (q (w 0x1a40ed816f01de 0x2d41e68d8f017b 0x3b3c1c8803b016e 0x5d4034805f07e6) (w 0x17e5cb87b5110e 0x3665c8803b0fa9 0x3640b682d702b5 0x3407284a71ca2)) (q (w 0x221c00f817500be 0x19c4b38b970f6a 0x2bc02fc01f0f6a 0x210450588de80cf) (w 0x153202fc05f00ce 0x324c2bd80e315ba 0x3cc40c8884080cf 0x3667a289d6815f))) (q (q (w 0x20c41fa88471092 0x2be02f80af11f6 0x304a087ca650909 0x216a095c9d706f2) (w 0x38c10c83bf15fa 0x29942bd84850a46 0x215c02f81751092 0x2bc39a88df196e)) (q (w 0x1ddc584850c815f 0x57621683e10eba 0x105c20d8c790965 0x76c0064165871e) (w 0xe4421c89b701e2 0x1ed400f817502ca 0x5be4438111172e 0x2a1442d8b090fbd))))) (q (q (q (q (w 0x374259838f0902 0x57442a8d4502de 0x213c424844506be 0xeec1c9884b00be) (w 0x122405783cd003e 0x2bc443811109ce 0x35141af894c82bb 0x211c02f884f1092)) (q (w 0x120430982be82df 0x344210cc4190722 0x11f417080550b8a 0x1a7458d869501e2) (w 0x221c02f817514a6 0x304a114c0af0f6a 0x172442b8bd106fa 0x42c6a282290b66))) (q (q (w 0x216c10c844501f6 0x21240ae884702de 0x221c1e6801f0776 0x3742594219815e) (w 0x2a14240838f02ca 0x216c10c84e71a8a 0x1ed4443817502de 0x5741e6801f0776)) (q (w 0x21520aec0af00be 0x213c222815d03e2 0x5761c9884b00be 0x4aa0b2c49d09c5) (w 0x138c07d84bf1b22 0x3c40b2817509d2 0x2d644238d1902df 0x2e5c3da8069110e)))) (q (q (q (w 0x9c4132884483e3 0x38ac0308b150fae 0x1cdc02a816b06ae 0x6cc4f4421989ca) (w 0xdfc42281dd06b6 0x114138800317a2 0x1fc56d8dd28453 0x3bc0928229016a)) (q (w 0x221c0ba88570432 0x1ed4034884f1092 0x1d842728737172e 0xbcc0d6892111e6) (w 0x211c07d885b062a 0x212c22286bd0e4e 0x2c46f78d508433 0xf846e942298006))) (q (q (w 0x4940b5813b0a26 0x5d40448229016a 0x1ed4034884b110e 0x12ec1f240b5972e) (w 0x9e45e8853b0c16 0x215c5848ab70aa6 0xd7c05a884510a2 0x1ebc3bc82190d02)) (q (w 0x133427288f30efa 0x484425884f088a 0x340f8888716b2 0x12242748849003e) (w 0x2bc27180d1155a 0x1a40b7805f02ba 0x2e5c3da801f001a 0x5745ac88471092))))))) (q (q (q (q (q (q (w 0x13a205ac0af110e 0x221c0ae80b50216 0x13fc57e40af815e 0x30d42da88f90aca) (w 0x214c42b885b0bce 0x154c3318a56816b 0x81c42780b506be 0x28633a80a0816b)) (q (w 0x11c423580b510a1 0x2bc02f8b971092 0x2d423783aa816b 0x6c27140af815e) (w 0x153400dca37074e 0x5d45cb88df0af2 0x6e00d8574816b 0x34605781750af2))) (q (q (w 0x5761858d8d10d1 0x36820b7c0911089 0x7c60488a490bea 0x9bc5f385fd1401) (w 0x2d4048843f04da 0x215c4d381ad015e 0x10fc220839303e2 0x2d43f887930122)) (q (w 0x7c6429885b015e 0x211a10ccdf30fa5 0x18fc42b82190a82 0xe4053830b0bc2) (w 0x42c07287d50266 0x1ed400f8175122a 0x1fc43c986bd0e4e 0x2114429885b016a)))) (q (q (q (w 0x6d463e839c814f 0x86409988470616 0x7c0ba810b01ca 0xe7c4284219908a) (w 0x9c452788470453 0x1a43ec80bb10aa 0x21140538219001a 0x1af44c3872703e2)) (q (w 0x2bc05a801f02ea 0x214c42d88490f6a 0x1f5400640a781a2 0x1ed4053803b1602) (w 0x2d400f817501a2 0x2bc05a892d015e 0x2d60578460814f 0x346524838d0c31))) (q (q (w 0x1a40ae856901f1 0x1f546a8800d058e 0x2bc00f81750076 0x3e61858b970f6a) (w 0x2d642448079108d 0x367407c83bb1566 0x7c0688857121e 0x1f343d783f9015e)) (q (w 0x1fbc4f888f30ec2 0x1f745af86010cca 0x29c425885309ca 0x2d4424805f10b6) (w 0x346085839c80f3 0x2fc05b8e2b0179 0x13a41dd83d101f3 0x38c057817502bb))))) (q (q (q (q (w 0x344006806900be 0x23ec00f80a707f2 0x21120f8cb9700f2 0x9c4001807f130a) (w 0x3bc09280bf016e 0x2c2447a421980d2 0xec559884f0912 0x5ac09d8e2b016e)) (q (w 0x7c408888470432 0x2e5c429800d00d2 0x23ec057801f02ea 0x1e4068805f01c6) (w 0x38c2bc80a707f2 0x17c0ba80a700f2 0x382c42b4079815e 0xec0d58ec914ae))) (q (q (w 0x1f6458088550072 0x1ed444381750116 0x32045c523172e 0x38c32e808b01a2) (w 0x5d42bf8887003e 0x4cc3728ee0814f 0x7c608580e515be 0x2ffc33d83310d31)) (q (w 0x343ec808b00da 0x2bd428a8ea703e2 0x221c5cb87b5003e 0x1b605381750afe) (w 0x4441858c13108d 0x1f945ae869d01f6 0x234c01d8aad0faa 0x7c053806d1202)))) (q (q (q (w 0x15fc4438b970f6a 0x34e434e406d82ea 0x211c609830b135a 0x7c5ae80fb0222) (w 0x139c6878b6e8117 0x22c08580e515be 0x22e4438b970f6a 0x139c1c880dd1d95)) (q (w 0x29e08580e515be 0x13a45c783931935 0xb942e241f189ce 0x4a4092869900aa) (w 0x160c3f8879303e2 0x1f6458080bb10aa 0x29c006891500d2 0x1ed400f808b15ea))) (q (q (w 0x1b44438853172e 0x1e40ba857f1092 0xe42045c05f015e 0x349412280f10156) (w 0x171405e81ab02e6 0x2c0405d80390076 0x5d4006891500d2 0x2ae5cb87b5110e)) (q (w 0x76c2e28e2b0175 0x211a05ec06900aa 0x5740ba81110432 0x340558069017a) (w 0x1b4045865d01a2 0x2e5c3da805f003e 0x15fc44388531092 0x1b603c8175015e)))))) (q (q (q (q (q (w 0x2f7203cc06901f1 0x29d442a85ff0b42 0x2ec04d8989066e 0xb740d585c5047a) (w 0x122406e80df02d2 0x139c27481330072 0x2bc00f81750faa 0x394085800b00da)) (q (w 0x38c425805f109e 0x1cc20e8411040e 0x1b456f805f0722 0x5d468780a70a46) (w 0x2e5a045c0e50216 0x7c0ba808b031e 0x22e08583390216 0x19b413c82831729))) (q (q (w 0x366c5e889550466 0x211c1548d1d0aa6 0x148c58d85b31762 0x2ae442b853906be) (w 0xd7c42887df10b6 0x34022884f1092 0x38c291801f0116 0x2d4036805f040e)) (q (w 0x2ae1978f20814f 0x5cc27380f10965 0x275c095835701f6 0x49427340d182ea) (w 0x76c07884b300f2 0x2ac42380d10276 0x2124057805f02ea 0x7c045800d00d2)))) (q (q (q (w 0x2d40538b970f6a 0x5c08340ab80da 0x34449e8dd50286 0x133442382a9062a) (w 0x1a402288490242 0x1ed400f808b001a 0x1af439380a7172e 0x34605a805f109e)) (q (w 0x4cc02a82dd0179 0x44427384b301e2 0x1ed4057805f02ea 0x22c05a800d172e) (w 0x216a05ec0a7003e 0x2ae05e80ab01a2 0x211205ec4cb02c9 0x185c51280d18522))) (q (q (w 0x2f41c884230c02 0xf8417282dd0266 0xec12088550356 0x2dc05d8d450072) (w 0x15409d8e2b06ae 0x2bc0ba816b00b2 0x212c02f884f1092 0x34034806d040e)) (q (w 0x2e5c3da801f0116 0x15605580a7016a 0x2bc0ba812500f1 0x7c045800d00be) (w 0x1ed402a80a7172e 0x7b409b4059816a 0x2ea03cc039017e 0x6ac2e2824918d6))))) (q (q (q (q (w 0x13a41d6839100f2 0x1b4057817500b2 0x7c045800d00d2 0x3c407780a7172e) (w 0x16605a87b500aa 0x6ac1c882451d99 0x2dc05d80390076 0x3c402c8e3b1c56)) (q (w 0x1a4053805501de 0x2d43da8b97001a 0x2bc02f801f02ea 0x1a8c02ac3f90116) (w 0x3bc1b5816880b3 0x44425984e680bf 0x5a40788cb50d52 0x35ac006814f042e))) (q (q (w 0x5d40d4807106da 0x1ed44438055003e 0x2f1a036c059172e 0x17c65a808b8222) (w 0x31d2053c17500aa 0x1a9c42a40ab852a 0x29a442d40af9166 0x2ac42b8059015e)) (q (w 0x1b40d588870072 0x1540ba87b5172e 0x2ae02c838f0cfe 0x2cc433f80f11b09) (w 0x130a057c7b5110e 0x5d46c282850a46 0x2d65cb88870072 0xeb403c821910a5)))) (q (q (q (w 0x3c41c88847079a 0xd5c055808b016a 0x2c03681ab014e 0x53c02f8b9700b2) (w 0x5d402a88870f6a 0x2b0429488d680f3 0x199401a87df109e 0xd642b80590d02)) (q (w 0x216c19985d90d35 0xf427287cd006a 0x3c40b3839100f2 0x22c05580af016a) (w 0x1645cb80a706ae 0x53c02f81ab0016 0x5d402a88870f6a 0x269442b403580da))) (q (q (w 0x2dc1388295088a 0x88402e89d110aa 0x17c0d58039006a 0x221c02a8175029e) (w 0xd60368b970f6a 0x17c0d580390261 0x340a5810b01ca 0x15400f8175006a)) (q (w 0x1b45cb87b5110e 0x6ac15d840e806b 0x39468780390722 0x343ea814b0216) (w 0x1b401a806900e6 0x5d444387b5172e 0x1a3200fc055003e 0x1aa403340358a96))))))))) (q (q (q (q (q (q (q (q (w 0xfe42f989708073 0x16600f803d82ea 0x232c46f87b10da5 0x5d41fc857f0af6) (w 0x15fc01c8059003e 0x7e00f805502ea 0x68c2b382350d75 0x30bc3a686270c52)) (q (w 0x189a01cc66f1702 0xe422c8afb0d5a 0x1f3418b830f0d16 0x139447c898d0f5e) (w 0x310201cc4f30fde 0x1560038e19076a 0x302c26e83c10ae1 0x211202cc5371c02))) (q (q (w 0x54485405d9aae 0x13c2f840138026 0x25944504015809a 0xa2c4224067906e) (w 0x1e6108884480db 0x2112045c2c31089 0xd7c71440a79152 0x2be1af897a8157)) (q (w 0x31ca05ac35b04a9 0x1ac441440b78c46 0x2f61918475120e 0x149205fc2df10ed) (w 0x15541e089110e8e 0x23cc23a88ff0ede 0x212c3fa884e81bf 0x2a1a07cc84d10a6)))) (q (q (q (w 0x1262083c44504e2 0x24bc299844b0eca 0x11d447f897f12ba 0x21e2085c7f10fe6) (w 0x315c42240bf817e 0x4a66d88844824b 0x3ce2095c3311dad 0x17244ac413182ee)) (q (w 0x30d43128856826f 0x2c24269414390b6 0x59614581a482bb 0x27f20b3cc4d0449) (w 0x26a442788550922 0x1cdc1174173909a 0x5de3f7896b09ca 0xdc4a4418f935e))) (q (q (w 0x48e1af8122834b 0x366a01cc5b50071 0x240c71841db86be 0x76e58481da83db) (w 0x7c644e82c11311 0x21ba108c32f1cc9 0x85e430886d0246 0xb04084814d16e9)) (q (w 0x1bfc17842198956 0x77e13981de8443 0xd7c2a882050d7a 0x96c6e38258844b) (w 0x72c22e81a4845f 0x5e61918178834b 0x2c1211ac4fb0e9d 0x2afc16642458132))))) (q (q (q (q (w 0xa440e581f91cca 0x35140f8800c8493 0x2f0469d888104ce 0x21320f8c2910396) (w 0x3ab421d4255840e 0x9866708af284b7 0x3404987f9133d 0x98451842658472)) (q (w 0x1fc4fa426188da 0x99e2d88441035a 0x16cc5d988e90d15 0x199431e863704e2) (w 0x2ecc3b1868a84df 0x1fa43f1874111ce 0xd7c13786010d6e 0x12a4132426f8cca))) (q (q (w 0x77c2a842658762 0x398c20941df8d7a 0x9ee23880910522 0x2442c885fb133d) (w 0x952142cd270262 0xa56312828b89e6 0xa7635e87411125 0x462159c1a51089)) (q (w 0x1840348aed1cf6 0x31744cf81a50006 0x244001c1cb04da 0x72c12281a480c3) (w 0x111c29b856e8233 0x1b3427e856c834b 0x2112122c1a50636 0x148c5f141318262)))) (q (q (q (w 0x22f41528c4484db 0x13943e686650c9a 0x2112161c7f10f82 0x13ec2b642cd968a) (w 0xb5e0d28a990e9e 0xb7e0e584af0019 0xe444d084a101e9 0x5ac1d4835700e6)) (q (w 0x261c136826702da 0x211427286bd0fba 0x5d42c880610212 0x39442a8849003e) (w 0x3864006814d110e 0x1ed40158b9708e2 0x12945268a9081eb 0x7c4422416b8056))) (q (q (w 0x7c610c800c82db 0x213210cc31510b5 0x3c40b8426d9c62 0xb863a5839e81e3) (w 0x139c5a981ad032d 0xc3e1568bb4832f 0xe8204ac0951089 0x18242f64317970e)) (q (w 0x2c7442242018402 0xcce3dc8e008633 0x2fda19bc583093d 0x16cc30081d104a2) (w 0xce61388e59187a 0x211211cc2391089 0x1e244e6408d811a 0x189a1b7c46d191e)))))) (q (q (q (q (q (w 0x13dc226437f880e 0xd21cec01f109a 0x190a01ac31d0ce2 0xcc434b43a18baa) (w 0xa0c1c243a78cee 0xeae40488768753 0xea21d6ce7110e5 0xca415b43a98622)) (q (w 0xebe37281aa856f 0x3a240d543b59b62 0x2e431e43bf982a 0xeb61d683aa8783) (w 0xf365658b7d09cd 0x2ebc1e8c30b12a1 0x2d421f1c4e50e6e 0x8144aa43e5865a))) (q (q (w 0x1bd427e832487e7 0x295c2448b26864b 0xb4c19943f59566 0x1f3c47682f885a7) (w 0x156a148c5c90522 0xcce27384e90936 0x1a621fcc41502e1 0xe442644078cea)) (q (w 0x2444154039803e 0xd844d0409188e2 0x1b0c36c42a5854a 0x460088087810e) (w 0xd860818b031dc9 0x104e02380c30021 0x23cc4ab87fb04a9 0xe4c5fc843a84ab)))) (q (q (q (w 0x108443d8a090b66 0x387c42b44199c22 0x365a20dc84f0ffa 0x1994651441d8a72) (w 0x42a210c88b1122 0x1614328410b95c2 0x31f41f5868c8847 0x26121f5c2a90cca)) (q (w 0x5fa216c85d194e 0x212442989a913de 0x1f1c675857482ff 0x2a2221ccc710af6) (w 0x11b453785770ba6 0x6fe0df88448877 0x211210fc21f1089 0x8744224215842a))) (q (q (w 0x7260e48844843b 0x25a0e6c1cd1089 0xa3c4224097849e 0x86e10d8844851f) (w 0x21120e5c1cb1089 0x93c04d426384c6 0x24e04988448137 0x211212fc25f1089)) (q (w 0x70c42240898112 0xa3614688448387 0x2112144c2891089 0x84c422425d84ba) (w 0x11364d988448427 0x2112235c7511089 0x2884422446f943e 0x120662a884488fb))))) (q (q (q (q (w 0x1c2a242cc5b1089 0x93c4ef4499849e 0x12761278b128937 0x2112250cc671089) (w 0x33f442244a5997a 0x12a65928844894f 0x2112258ccc51089 0x34ec42244b399b6)) (q (w 0x12fe6b388448977 0x2112261c24f17b5 0x1bf442244cb933e 0x145e4a7884489fb) (w 0x211228ecdcd1089 0x3aac42245259d12 0x14de79c88448a67 0x211229dc24f1685))) (q (q (w 0x93c6f145419e86 0x151e62c88448a8b 0x21122a5cb7b1089 0x3574422455b9382) (w 0x15b679f88448acf 0x21122b8caa31089 0x386c42245798c76 0x16561278a9a8b0b)) (q (w 0xf0a2d0c24f0fb5 0x348c42243c3849e 0xede1db88448b5f 0x21122dec8971089) (w 0x29cc42245cb96b6 0x174e1278b068ba3 0x21122ebca711089 0x262442245d9957e)))) (q (q (q (w 0x29605288448bc3 0x21122f6ca671089 0x32b442245f59aaa 0x185e3ab88448bf7) (w 0x211230ccd871089 0xf6442246219b92 0x188e1278a3a87b3 0x2112312c9b11089)) (q (w 0x24c442240a38146 0x18a659e88448c4f 0x2112316ce6d1089 0x4b4422463799ea) (w 0x91e1238844825b 0x21122d5c5ab1089 0x93c14c45738ae6 0x93612688448533))) (q (q (w 0x211231dc8231089 0x216442246439782 0x197612787fe8c8b 0x211232fc8271089) (w 0x272c42246619192 0x19de56488448ceb 0x21120b2c1651089 0x303c42246878f16)) (q (w 0x5f60be88448d13 0x21120c3c1871089 0x93c2a445978b2e 0x74e0e98844849f) (w 0x21120e3c1c71089 0x4dc42242318462 0xde01b8844826f 0x21122a4ce731089))))))) (q (q (q (q (q (q (w 0x1174422422b8456 0x96012884488bb 0x2112263c4c71089 0x24442242118422) (w 0x46608c88448123 0x21121dfc3bf1089 0xf9442243b5876a 0xb7e16f884487cb)) (q (w 0x2112124c2491089 0xa1442242918522 0x9961328844850b 0x211208ac1151089) (w 0x184422427b84f6 0xe001884480c3 0x162a345c01f1099 0x68a2c5c5811dca))) (q (q (w 0xe441441a39dda 0x1a2a01cc84906be 0x213c58489d51326 0x10243d5469186be) (w 0x347411b866f0b76 0x2c542a98e0511f2 0x187434584f306be 0x1794352884f1612)) (q (w 0x30d4429885b10a2 0x214c61a80391092 0xe6174885110b6 0x193a11bc4ab16e9) (w 0xdfc51a440985d2 0x2bf47248035185e 0x263439b87cd0506 0x2c5427784f7137a)))) (q (q (q (w 0x27643f987ef09ca 0xdfe1af88530b6a 0x23ec23f8cb70e69 0x1c9c1f584ab8afe) (w 0x139435e89f10f9a 0xdfc42b81750fde 0x1a2c1748c3510a6 0x216c42480390812)) (q (w 0x1a645c58d388073 0x40c4a0437f8d3a 0xcf40da82f51bc2 0x249c024820e867b) (w 0x1afa107c87b130a 0x83a1f5cde10206 0x9e44e983a9061a 0x139439b887f0306))) (q (q (w 0x2e4a0c1c6bd130e 0x12242ce8c2b0b66 0x3ec27484e70726 0x1e4c35e872705ea) (w 0x17940bb420f8fe2 0x215a2ddc84909ef 0x17940c1861d935e 0xf6c59741838b76)) (q (w 0x255453b8d1d03f6 0x213c24888511612 0x1a94327c2a90d16 0x60c2c7c58f1092) (w 0x1e3424a84228cdf 0x108e36686c70d7e 0x75433183d3173d 0x213c37b857b0aea))))) (q (q (q (q (w 0x139439b8e350afe 0x1a940eac35f01b2 0xe433788490552 0x1afa1e9c68b02ea) (w 0xbd46f081030412 0xf4c0c1466f9b72 0xf4e20e88508307 0x37d20c1c1831a89)) (q (w 0x2b842a983c70cd6 0x5244288d211c9e 0x1b1c06181610dc6 0x275c06c820905ea) (w 0x6d41398275061a 0x214c2a88baf06be 0x212415484f70d4a 0x1c9c27287dd0e6e))) (q (q (w 0x244a061c6bd0daa 0x13943ee87370a52 0x30e0618d44878f 0x249c16883110679) (w 0x1c9c4c387eb16e2 0x150431e433d8d7a 0xfbe308846307de 0x15063d5872b1cbd)) (q (w 0x2fa308c4f107d1 0x213440c8f2b01fe 0x2e8434e40bf90f2 0x3440484693880e) (w 0x35142c780c28123 0x28c45d583448187 0x351401c81830186 0x1a5e0ba89528b1f)))) (q (q (q (w 0x1a7e5d58b2d0721 0x3fe18980ff12f9 0x1b9a356c3c7109d 0x4040818149000a) (w 0x1b54490872d0412 0xfac17a46b18d7a 0x3a6443943eb9b72 0x22ac1bf46bb90f6)) (q (w 0x1fc43e084e50e6e 0x82412883ea86ff 0xd7c2a88955175e 0x2124154837f109a) (w 0x1cdc4c387270daa 0xe42dd84e50d7a 0x32dc40a40398b1e 0xe601c8d4486ff))) (q (q (w 0x1f1c424883101b1 0x60c061803902ea 0x30c01c817518e2 0x50a01ccd450306) (w 0x30e42d885109e6 0x212206cc4f301bd 0x37e2f28857031e 0xd6c1ac81d90441)) (q (w 0x1c9c4148b7118fa 0x8220a1c2a90d7a 0x1c0436186f506b6 0x170433487670376) (w 0x25ac39381030202 0x1af449088f9120e 0x1a420c1c2a90fde 0x27fa0c7c85b13de)))))) (q (q (q (q (q (w 0x24840c189f109a2 0xba46fb868b0fde 0x216c42b88490552 0x60e06f80390b26) (w 0x216c6fb86a5031d 0x13cc48b418f85d2 0x141420585408377 0x16b44ea87370972)) (q (w 0x27bc726835f015e 0x187c2f28cb7102a 0x832057c2a910b6 0x1c0c38482f1033a) (w 0x1cac49e80170d92 0x1cdc09f813d0e3e 0xd743fb84e108f2 0x164c2f280af105a))) (q (q (w 0x15fa057c2a910b6 0x5d409ec73508fe 0x32dc4af88de827f 0x7660ba819d827e) (w 0x37dc424818f015e 0x60c01c82e910b6 0x1b542938942815f 0x60e1af87410e4e)) (q (w 0x1f14395820906c1 0x25f40c187370202 0x63e1af82a9175e 0xbd2106cdf50add) (w 0x108a110c1030366 0x60c35e42f183fa 0x2bc1748c3506c3 0x8341c140af9092)))) (q (q (q (w 0x83639b877d0fba 0xd041a181fd0345 0x7f638f872b0442 0xcd2057c0af1a89) (w 0x162c42743358b9e 0xe427b83438c9e 0x1a621f5c7f10f82 0x6ac198869d066a)) (q (w 0x124408e8819182e 0x21e443b8207109a 0x1dbc3528039015e 0x213435288f307d6) (w 0x21e208ec039040e 0x1a9419ac4f7075a 0xd0c345411d823a 0xd0e01c87f10f82))) (q (q (w 0x47608e88490d4a 0x16ea1d6cb5510a1 0x47608e8481172e 0xcd41a1c3431091) (w 0x212208ec6a5023a 0x7f410643358c3a 0x63c278830d0622 0xd7c154838709da)) (q (w 0x824178418f8a52 0xde418683110682 0x1b543e0822106c2 0x1a2c35e87f10e4e) (w 0xd0c19a41fd8552 0x476352811d041b 0xbc64a88c171dc1 0x47410386a5017e))))) (q (q (q (q (w 0x2a1a05fc039015e 0xd061d584450cea 0xafe2e482bf14a5 0x221a1c3c529127d) (w 0xe408e85bb057e 0x63c41042bf815e 0x213417880ff103e 0x17942128207017e)) (q (w 0x2bc08e86a50b26 0x206205fc2bf0072 0xc7c2ea89511dc2 0x23f41b28367088a) (w 0x21dc4398529128a 0xe405f83e310f2 0xafc08e86a5015e 0x63e1788e26817f))) (q (q (w 0x63c2c985e503f9 0xe408e82bf017e 0x1a9410640bf815e 0x1d0403b411d8b76) (w 0x15bc4a887870616 0x1a9443c88770a52 0x90c57884450c26 0x2bc08e8a9d0476)) (q (w 0x26fa03bc0bf0072 0x24fc1c3881f01e2 0x3c477288a081e3 0x9ac39b813b0fda) (w 0x1dc1af80ff1766 0x90c4268ab90b02 0x81c502867304e2 0x2bc43098a9d1d36)))) (q (q (q (w 0x2bc174811d0d4a 0x38ba03bc0bf0072 0xa4c241867f1776 0x4745788a9d04e2) (w 0x6a401c80af00ee 0x1de3528343017e 0x2fe12c8b110861 0x37c05783e31091)) (q (w 0x5d40ea40df8072 0x1dc42486a50552 0x3c606f868b015e 0x3fe2e48b1b0af5) (w 0x1dc06f817501e2 0xe66a28039015e 0x19b410087b90ac1 0x26a45c4875b09a6))) (q (q (w 0x1cdc1d4885310a2 0x1fbc3d084e50f5e 0x212442b81770552 0x5bc64640778072) (w 0xdf435840af9502 0x19b442b835f0792 0x160c3268ee50cca 0x1a2c15487f10f82)) (q (w 0x214c42487b502c2 0x1de01c807710aa 0x2ee206fc3651b31 0x20a43f5830d04fe) (w 0x2b4c540805101be 0x384443e887f0752 0x1e84272873710f6 0x22e2028c0390fde)))))))) (q (q (q (q (q (q (w 0x2ac40a40f1897a 0x4762c188528157 0x282c0afc35f02bd 0x1dc27287370156) (w 0x345440540ab80a2 0x213457a8a56831f 0x213c3268e690cc6 0x214c2c1864d13de)) (q (w 0xaa40bb87f10f82 0x1b720eac0510156 0x7f63f887c10552 0x12243318b7913dd) (w 0x4740fe86510c9a 0x5dc15487f10f82 0x14401c80ab03aa 0x1fc43e0817e80a3))) (q (q (w 0x16dc25b40ab8072 0x275c51983df0372 0xd7c540890b0b32 0x19444258dcf0052) (w 0x1e4c27287dd0b06 0xaa434587ef0f42 0x214c42b87f10f82 0x212403b803d10aa)) (q (w 0x21ca028c03900a2 0x10ac222807f087a 0x34d4117839307b6 0x21fc0da8a091502) (w 0x1ebc43d8e1110fa 0x1e4c35e898709ca 0xe43f787a10fe2 0x26bc45f407780a2)))) (q (q (q (w 0x47603b80510072 0x1a2a0bfc2a907e5 0x60c1af81b50cde 0xaa40bf88b7023a) (w 0x1c9c36a805100ee 0x14601c86bd130e 0x1de2c982190285 0xd7c3018b390d6d)) (q (w 0x5dc27287dd10ae 0x1dc2c981430616 0x215a028c0511092 0xd7c01c88550a9e) (w 0x14240ed40779092 0x19b41e4837d0d62 0x1ed40b0868b192e 0x1a0442b82a906be))) (q (q (w 0x212401c885500ee 0x148c2bd407780a2 0x215442b835f1466 0x5d44248077023b) (w 0xe427287dd00a2 0x180c1b3836280a3 0xe41f9885480ef 0x14642482a900a2)) (q (w 0xc341b387af06c5 0x9e461389d309ca 0x17a42174143938e 0x714671808108a6) (w 0x5de63b88f68103 0x2eba0dcc07f12c6 0x71627287370432 0x212442a8c7703b5))))) (q (q (q (q (w 0x75642b803900a2 0x21520d9c1b305e5 0x1a04091c8570246 0xe402888490812) (w 0x43e6df810e80a3 0x21243f7898d0239 0xe4028817503aa 0x47608181b280a3)) (q (w 0x249a0d9cb670b8d 0x2dc20eac1ff04e6 0x822083c8ff020e 0x378419e86bf06ee) (w 0x36e4107884d0206 0x1c9c4c381b505ea 0xc2c15486bd0daa 0x1acc0e0863c83fb))) (q (q (w 0x17b40fd8bf70c02 0xe045b882711a96 0x706272877d0e6e 0x9c40fd8d4b0bd9) (w 0x2124154855112aa 0x2ac01c805105d2 0x2dc41b28824841b 0x1e4c27287370702)) (q (w 0xc4473c420f8fe2 0x754107830d045f 0x21f4708887b036a 0x1af44c380510c3e) (w 0x8ee01c87f10f26 0x5fc45b81fd0305 0x2ac340820d0476 0x522055c0390d7a)))) (q (q (q (w 0x242c4eb8deb0dd2 0xa41cc835f0d62 0x1934328884b092a 0x39a40b0827b0402) (w 0x214c3da8b970b06 0x1a2c0ba805105d2 0x1fc43e080ab10aa 0xaa401c87ef0f42)) (q (w 0x2154424817f1092 0x10e402841fd8072 0x836106817503fa 0x384435d846d0831) (w 0x1e4c02881fd05d2 0x1a2c10680390fe2 0x378435f41fd8156 0xd7c0da8db90412))) (q (q (w 0x8840bf88b70306 0x2ac34581fd0552 0x261c39386d5041a 0x1dca055c0390d7a) (w 0xf042f6417f80da 0x31dc42741838252 0x2144104c3c703fb 0x83642480ab038a)) (q (w 0x1a4c20386f91a25 0x15445d782710616 0x1cdc055820d038a 0x716028884909ca) (w 0x8365028aeb17fd 0x92c05d80730c35 0x11141c5863d00fe 0x31dc427878507c2)))))) (q (q (q (q (w 0x214c13d80d11096 0x1a2c0ba88fb172e 0x2ac02882e910aa 0x42039c1c50072) (w 0x313402382f308ce 0x1b5c5fe837d054e 0xbac4aa82a1036a 0x2e5c429809d06be)) (q (w 0x81435e86d50e4e 0xe442a884900e6 0x2ac2554011838a 0x14400881c502ea) (w 0xa1c1168cba8023 0x16cc0f0868f0ce2 0x187c0c48edf09e6 0x9c434584e50f9a))) (q (q (w 0x1ce65b88de808f 0x67442840ab827e 0x30d442d8a47008e 0x144272873705d2) (w 0x11e20481750072 0x277209fcaf703e5 0x1e342c38015023a 0x9cc13a8bfd0d9a)) (q (w 0xd84175835f0542 0x164c18a8849040a 0x1af436a87270022 0xe442a80470d16) (w 0xa4200ac85b0812 0x10d45f04047826e 0x2a1c70383330a42 0x3ec5428ab912da)))) (q (w 0x2dc4179883104e2 0x1c9c2e485a71052 0x164464881ad0d7a 0x5400880510072) (w 0x21e41a083d10a12 0xe42c88c91039a 0x476008801500a2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1252030384833749003),(1,38884604643221791435288119481166053422),(2,220453289410566),(8,15436562487),(9,517972787932028935),(10,16644522039),(13,123709890945231),(14,1121523315909451977),(15,1761313),(16,136903090692231),(17,13873068568094002012216),(18,1058469619772219438),(19,55315034689386229911437448),(20,13355924648407215857675),(21,14698537099),(24,963884132261617799),(26,114861826256151609975734325),(27,833264898251276334),(28,15772106807),(30,15101190177),(31,1008920128266493985),(35,75264524642103365527814190),(40,16107651127),(41,34156102444244242884984849),(42,70730683825116388485349511),(43,7261719188468701969288951094927463),(44,1010265470147006238399377178646),(46,8744810635517526065198),(47,56523960509000859153277068),(48,38884604643228138406625145168092864558),(50,123155771949088),(51,8265123215508593377328),(53,1121499123834839191),(54,132503030833198),(55,377),(57,1085491215523250209),(58,63173310847859545213141137),(59,7464223873909345674024313214631984),(60,102815948431406),(61,614091105900306089425457766568),(62,1441237650249211936),(64,911224825362320089969479507985),(67,2877773149089082458118),(68,79724190720046),(69,8892172917275247042606),(70,79724190687278),(72,1085481321864765486),(73,113809051181102),(74,70730204160225929742893102),(75,648596970684858415),(76,113259563843727),(77,927820147581829167),(80,9187514493733734596722),(81,102814068359201),(82,8523413676186322133038),(83,1121523314097201198),(84,1117019163707097185),(85,132506251821089),(86,121509928083591),(87,896331155703845123050869235758),(90,50180425797706665224329715836525076522),(91,3579078226248215232544),(92,1941675),(94,544988887131619353),(95,6775072593222726550616138966229006),(97,9150666047628023357472),(98,1378133375638200343),(104,132503030603822),(108,299616249887948637348582506528),(111,2250764011062606233610),(113,995415378846400626),(120,8855491124144945102947),(122,328071086316452669345437689933314806145057),(123,465519862336850895076083253388),(124,8486484176286730051672),(127,9187564043226246807667),(131,75264524642039040271908896),(133,34457964923731832398725152),(135,616566683415272453403711897744),(138,7932937721840172687406),(139,9150670554527729844392),(140,571990564692568877030691463214),(141,117659959230615),(142,67706708605160500412923936),(145,8855491063671738032160),(146,1085462629361762350),(148,1121528812326428718),(149,9187293788211378331798),(150,72544219921303899997298734),(152,614090803558139171936909811758),(155,9187564043225038725166),(158,1085491215993077793),(159,4132543606551738818600),(160,114860719424477891580616733),(161,4169450605496899067936),(163,2139948428184489377798),(173,66497783078335928956305556),(174,8265123191869562904608),(175,1441283831818051616),(177,9187559539075991535731),(178,8892366574258851520558),(179,1747463179363278880),(181,8523382168583600005234),(182,614091105789413929957291081774),(183,113809185431598),(185,8634058128870299459663),(187,128650511507531),(188,1441218405171699737),(189,53332219764761),(190,123157852045345),(191,9187564032779745599534),(193,75264524637596469849096238),(194,981848498025357409),(195,102814806556705),(199,8486150854381987651616),(200,15100780689),(203,7261635008545993521309029181038695),(206,132506251952161),(207,2312459644814519774913872125100079),(208,481935193209544730),(209,27505239346244884015308806),(210,1585320400450592800),(215,70730536237639808068935794),(216,13208413748962376736809),(217,36271907132028932963270696),(219,109412029908202684592807978),(220,100953939658125458618982479),(221,544998783340699704),(222,747804643539490373091471999016),(223,100616656707630),(224,2776770848303358647362539649959646130635915296),(225,127004935774254),(227,9187564043223428407342),(228,100616522227758),(229,127005875298350),(230,127004801294382),(232,517972787999858726),(233,8892371088853662048302),(234,11142315362309238022189),(235,842272645986779169),(236,16175079457),(237,1008926170882596923),(239,34456599734047844608589856),(242,1121499123834781831),(243,9150670542429544439867),(245,74962256293718162583183475),(246,8855085740253889880096),(248,66195440839381188409868402),(250,9150666051479267647654),(251,128102769434758),(252,8892371075658583056529),(254,933978),(256,1630361895557357613),(259,15503909071),(260,1121458985888079904),(261,1193230080741448620356065272052773300587347978),(262,616566985978863333128791556303),(263,2434166482140456045197816488050720),(264,9187518980838405644334),(265,95119232557102),(266,129204227498030),(267,594281947880438504288783089696),(268,16643465271),(269,102815813951534),(270,129205167022126),(271,129204093018158),(273,11437526324480443850790),(274,4206339566405123694624),(275,103371644061227081167429654),(276,1035951071879544953),(277,1085458779393286190),(279,59485386977857125768495071762244272166),(280,61057284817148273964965934),(282,15053088153034193207368),(283,542271540198940689014212157554),(284,8634008573885799260206),(287,108203325485551235583762470),(290,871539107022875661303279779865),(291,1040455770146414638),(292,4888632707463334650042174317420590),(294,8486434621845811585070),(295,11142887365097619316750),(298,8523328073703642333216),(301,846813858651681905616595124311),(302,97318256042030),(303,97318255845422),(304,8892384609550498128070),(305,94019452526638),(306,4746655841447030926187035053932590),(307,6125859696912937899834266526113839),(308,66196068168295132548989075),(310,963836847220981792),(311,72845455022314853686009888),(322,41210936219633576325908592764962889774),(324,97318390079534),(325,1040445321497026649),(326,97318121644078),(327,132503030800430),(330,69823103579789034422468640),(331,1859771),(332,8486470640196463542319),(333,13873068562588726337592),(334,1040432126820311072),(338,517972784979550255),(344,36272091640008663909163026),(345,1040432129304018990),(347,1121514516997644435),(348,100617462112370),(352,100617327632498),(353,2454456322407063994486083683835944),(354,819754100241612915),(355,837768498751094899),(356,121504155983980),(358,1040455772025577518),(361,61146779985818733844116040999527317536),(363,15054128497742792220704),(367,571984519989683820992238870574),(368,8486470661638013788257),(369,103368729011731642826022991),(373,481917599413043247),(374,1085496168560730313),(376,1121528813869957273),(380,75264524655623512339390578),(383,175934343151648),(391,2332732137901609417499431710023690),(395,212949263467218823329530314758),(396,579425459257975626490215931950),(402,67793061914370416743557066646935142440),(410,131953877966880),(411,931039112868096022658864177225),(412,4888617850064992232106215659151407),(415,123705595461665),(418,132506252452040),(419,34760196392147388622708762),(433,7464223873909382567510261274902572),(439,74962293200719308578742414),(440,752164366870962246),(441,4746653366473757432139193024839814),(447,132506251927576),(452,220457719136328),(453,463918595677175822),(458,297137346941367964621597106216),(459,544998784078979163),(461,98967926169768),(462,544997682620997665),(463,1035928528602734689),(464,1121528813870252146),(465,1117010917370028089),(466,34759827421229969580310534),(467,1121523862712033394),(468,1441214006856851488),(470,8855446081556366622752),(471,9187564032777866510481),(473,1121528813870080169),(474,75264524556531676421955630),(475,1040455773166034990),(479,8670793972341076508718),(480,132505111232683),(481,75264524655623515695136815),(483,1121449639636590624),(486,75264524642103917632733299),(488,136905372786745),(489,1080987070502649888),(490,4462657536921223530864991035064458),(491,75263786691258582496936080),(492,72844680538322124657705006),(494,471006293541859169428238257925715126272006),(497,1121528813869031456),(498,9187316318854703898670),(500,32039633624114613744893962),(503,8892389115898166353966),(506,7505108120034717823776222620835938),(507,136905372786869),(508,66498484158208914511577236),(509,117659959230487),(512,1630361895557537869),(513,436892599731879950),(515,136903493353586),(518,4132543599405718667321),(519,64987621918987124745617555),(521,351295615885508623),(525,12987588811658525155360),(526,8855446081557708415008),(527,102264245444640),(528,916150590958427589092915658802),(534,8855364976075572961327),(536,1504246261309030414),(537,34760565381073707878440974),(540,16175079584),(541,9187564044875514732751),(548,1837530776011939919),(550,932347939015188526),(558,1040432131384459310),(559,1121496924073296038),(560,15101198369),(562,75264524642109967161540760),(564,1121528814205788361),(565,64685206127272410330783790),(567,103915459821614),(570,53332488683552),(574,93469830922286),(578,8486322022506594091054),(579,1044962120432017454),(581,481935193746874447),(585,108203104088588605979025455),(588,569508639874070957905364803631),(589,8523413684433464639535),(590,569508639874070957905968783407),(591,113652235457531251960594505),(592,1040428282355720238),(593,117112149532786),(594,842264400186425390),(595,132503232192558),(596,792727003308638254),(598,981902380739747955),(599,6863017558367844589683),(600,101716235460654),(601,968374537145081902),(602,61964384938171274156474513),(605,96768164454446),(607,74962293209700666021568558),(609,9187564044321865908271),(611,554663635013957784963054420001),(613,1040432130646196270),(615,8597025012095827361942),(617,508960090381312032),(619,1035946125889773774),(620,1540279456911474758),(621,1540279456911474710),(622,1540279456911376406),(623,1540278906820018198),(626,413),(629,131953543487632),(636,846825948315481241548315213846),(638,576949579437753851419110195246),(640,1121523862779265176),(641,69821590910728050070388750),(643,36271058496239748084465688),(646,1558296054712647754),(647,1558296054712647706),(648,8634071641874916556986),(649,1558295504352788506),(650,9187559539076595515507),(651,1044962122311065646),(654,8080516174183534911534),(658,824251650273296430),(661,13892812833),(665,842268247806033966),(666,1837521980522823709),(667,74962256293718160435380270),(668,131955220553809),(669,569508639911113083534466506799),(673,1085497266527494176),(674,8486470650642897723439),(675,932356186828791854),(676,1008903634920259617),(677,1085468126920122414),(678,123709890822301),(680,3959816224),(681,63778184716348),(682,12618090910408166268998),(683,508965588275159088),(684,70730646931632084994351118),(685,8855495627750746710062),(686,34760565381070958293868591),(689,569517102945257196904988704902),(691,1058457524674609198),(693,1585320401323098192),(694,8671005660219421319214),(695,1585320401323032608),(696,1085468126852767790),(697,6863013038273462165550),(698,15101305032),(700,72845861012834956428271662),(706,1058442679187234862),(708,4206335084795594637352),(710,8633913987295756763182),(712,15705333875),(714,1035925232282550319),(715,594267440659900174887608541230),(720,126455045496879),(721,4169401056007138213937),(725,8892371099300633321518),(727,1121523315976249390),(734,7932924208294592069678),(737,136904768413877),(738,103916332548273),(741,8892389088407757897774),(742,3959881760),(744,8597218666330316947502),(745,70730646913613844368941103),(747,569514684466392648589430013998),(748,571992983282032842037309366318),(749,131948576833616),(750,111834272426527463511351346),(752,1040432131183132718),(753,9150666051479267508390),(755,1117024664419754081),(760,58830449360938),(761,123708950945945),(762,1085494515199189038),(763,1445719259778662482),(764,15235113075),(765,1040445324785672238),(775,33853944816841031007174696),(776,2150175605256508026951318419103754),(779,7896138809286270738478),(780,70729023460508926341382190),(784,1040432681274720302),(785,8486439136439615938607),(786,842269897073451054),(787,581901641567992283500200902702),(788,932338592495321134),(790,111834013960403865695830062),(793,12766200854575686836250),(795,80274080784430),(797,8523238035799512604718),(801,8892371076209278074926),(802,8523224525000294678574),(803,69521278376647797054750835),(804,114860719424482289627127837),(809,16443531378),(810,1053921485226065969),(811,9187564043225575850098),(812,1121514517198987417),(813,15235178610),(814,11142482000992471924750),(815,824250549150687278),(816,842267148361449518),(819,1117024664420090039),(826,1121528813869998126),(827,1040455772629164078),(828,118211795402866),(830,136355885252723),(831,134704402956403),(833,14429577351),(835,932341891499909166),(836,75264524655623515695046702),(837,704545),(841,1121528812058116210),(843,132506252337185),(847,616566985831239838743653875827),(848,1085497268072366281),(849,1532018),(853,128657491705971),(854,1121516160492724256),(862,432),(864,8486466158039661658246),(868,222652312666118),(869,136903493353653),(870,224853617901608),(871,3449143),(873,123709890822259),(874,3547451),(875,463901001343385614),(877,75264635128894884081246356),(880,3318039),(884,3318043),(888,158882920235048),(889,3350817),(890,216057524879400),(893,16107307057),(898,3579078226248215167008),(899,131951059468320),(903,1053962173397303378),(906,7261360160768925175141195976376392),(907,3186995),(909,13355929156955920621615),(910,3350835),(914,1121514516997619865),(915,3547447),(916,8523233532751855820915),(917,3383611),(919,113809252540462),(921,1711434386572542012),(922,10201727009),(928,3547457),(932,218258695880776),(933,118211393020039),(935,224306009833544),(937,1121523313090437255),(940,1121528812528042168),(941,16108044397),(943,481935193277063182),(944,3514703),(948,3383639),(949,34760011924705551143452694),(950,284755528881373903497283764246),(951,3514711),(954,3383643),(955,3416411),(956,3514715),(957,1022601344229814078840305811543),(959,93700274433748367059640342),(962,3948067152569081397327),(968,1855546824661360700),(969,3449191),(971,109411956121219791879364655),(976,3416427),(977,1103481976277581939),(978,3481963),(979,109412029935226482185691215),(980,463901001410535466),(982,74962293200719307437867208),(984,123708548259985),(986,15033663521),(991,118210788909194),(992,3449203),(1000,67704310532953211643822112),(1007,66528171753532),(1008,32989308600346),(1011,11807033199947459985440),(1013,4026925088),(1014,3383667),(1015,416),(1016,420),(1017,424),(1020,8634058125027579355278),(1026,4746653365566915461945483857084550),(1028,53332421509152),(1031,2292177236118927681402880198508576),(1033,842258351462817825),(1035,136351656902713),(1038,1842038771739328544),(1044,4026990624),(1047,1116992773615460380),(1050,75264524642109966758838415),(1053,126454307012669),(1054,1053928081825964123),(1056,10470228001),(1057,4464634540573118103584),(1089,72845455256526777952116872),(1090,7505070978810781986970028349177906),(1091,15033630753),(1094,69521278376647796853375091),(1095,8634112177563386011744),(1098,75264524642109967967109296),(1100,891425033308082321392344514600),(1101,4464621031973259182112),(1107,55616380669045303061651592),(1109,175934276067360),(1112,544998783004925981),(1113,544998784414605372),(1120,96768432914478),(1122,8892366595152122929266),(1126,100949475365906288218857546),(1128,1612416773058781282),(1130,8855473083357954695207),(1133,66524144861216),(1134,3221487645),(1135,10470162465),(1139,3449209),(1141,72846488431799449416040480),(1143,1085494518890553551),(1145,428),(1147,128657490829387),(1148,66527433523256),(1149,10469916705),(1150,53332488618016),(1151,53332220182560),(1153,131951059804241),(1154,3099395317540793450536),(1155,66528238829624),(1156,3481959),(1157,517972787932479526),(1162,8265073670418691309601),(1163,66528171720760),(1164,508963937799495697),(1165,544997684231667760),(1166,123151208546336),(1167,116562259992721),(1172,14020966784804046987296),(1173,4464630029828141572125),(1178,11142671148878353784846),(1181,34456378341592113233592338),(1182,1396182408629731366),(1185,175925820325936),(1192,136905372786872),(1193,132506252337312),(1194,3959832618),(1195,3514721),(1198,3481935),(1199,1085491215993086097),(1200,1657456613932204111),(1205,3416379),(1207,102814874558598),(1210,1040449725382910154),(1211,3481903),(1217,63779392733266),(1218,463901001410535438),(1219,3547439),(1222,3416445),(1224,1121496924475826326),(1226,995415378779332723),(1227,120410953146515),(1228,12550070355),(1229,508965587066945553),(1232,481918149437308975),(1233,128653330300989),(1234,62129588273200),(1235,13208413754460270542886),(1236,128650578813027),(1237,131951059501088),(1238,9187460449436949430387),(1239,62126366777376),(1242,517972787932512298),(1243,118211795673235),(1245,842274297670213779),(1246,3481969),(1247,123159933321309),(1250,26391433527334),(1252,856683826994317094600625569815),(1255,8634058125027579117706),(1257,62126433886240),(1258,522468138336845856),(1260,544997684231733304),(1264,6789122481387425939603),(1266,91812442529834),(1267,53332219789341),(1269,1918659564040838266886),(1270,32340684347767820887670790),(1271,16643956851),(1272,3416435),(1273,126034796857422979273547858),(1275,1117021357562339383),(1276,30789479956497),(1277,508960090113040416),(1281,127558851551271),(1282,132505379938511),(1283,1117024661198209056),(1284,13208332681418425950255),(1290,1630427866859126826),(1291,1040455773166624934),(1292,4888640139939974774716667598012592),(1294,8486515705333017067720),(1297,48384350666774),(1300,1085481323139809415),(1301,123708481151121),(1302,136904767307808),(1303,7708226869975078991171395145662512),(1304,132506252443855),(1308,8302003220902328230038),(1311,114363102093451),(1313,1085491215724650529),(1314,1360178899908419598),(1315,175934343151664),(1316,9150670557827942711496),(1317,34156102444244794721402912),(1320,131951059492896),(1321,136904768651379),(1322,9150666053128802877545),(1323,1121530463741853896),(1324,486447589735653418),(1327,544998783407841367),(1328,132506252378321),(1332,16712106153),(1333,1080957378722119729),(1334,100617461899411),(1335,123709756670152),(1338,481935743771099215),(1339,53332421525578),(1340,175925618802717),(1341,1080987619922919581),(1342,1441218405239021600),(1343,7505387856700126030729720984199195),(1344,1630365194696540234),(1345,47834259308566),(1348,1085496168627806416),(1352,1040449725517127830),(1354,29319845736440270149648410),(1355,1085494518957400233),(1356,12987052816778052313120),(1358,9187564045425672847533),(1359,1040432681274703918),(1360,100616656593031),(1362,1040432123062132782),(1363,114363102478471),(1364,63779258458189),(1366,981902930495455347),(1367,1121528813870293106),(1368,91812912316438),(1369,1035946125889749192),(1370,8486466158589753508040),(1371,13577312604388260962351),(1372,1121528813870358643),(1373,75264524642109967228846195),(1374,886401642377635721902182555727),(1378,13208386729564038815782),(1379,8560329705974331457736),(1381,136905574195431),(1383,136903225057395),(1384,1121499123901980838),(1385,517976086736068650),(1386,12986944727088460570656),(1390,981902930294153331),(1392,53332421574688),(1393,8855486620552029077654),(1396,4169450593402606714912),(1398,117657945956491),(1399,1657386792527863825),(1400,1121528813870252205),(1402,981902930159935603),(1403,27448025128),(1404,132505044328562),(1405,544988887400505424),(1406,544997683493404731),(1407,815239503753166984),(1410,6863013045421294633075),(1412,15034171485),(1415,321),(1418,4026990640),(1420,916150591327488634579128811570),(1421,136904768725107),(1428,33853797224871843798065199),(1433,124528251687765581783891993),(1434,75264524642109967228846280),(1435,75264487744095128156168307),(1436,16711614581),(1437,75264487744095128089059443),(1439,968374537346556018),(1440,1278013),(1443,8671005660219421368459),(1444,14020070494803673833564),(1445,517964540790104090),(1446,12765664862997775466522),(1447,6973707030560253460595),(1451,594279228978066643760893263987),(1454,569518312461471699435135221875),(1458,136901614207129),(1460,96768433111086),(1461,936862535234707471),(1462,127008761258150),(1464,3758489632),(1465,118207768879242),(1467,1441218408795824169),(1473,104580717454789895864901658),(1476,1053968764427460658),(1479,1103501769634365555),(1480,121510733349021),(1483,15033565217),(1485,136901480063090),(1486,12765664863547799822362),(1489,1121523315976560841),(1490,1585320400987529296),(1493,136905372541043),(1495,175925820325920),(1497,175925820260384),(1499,118209782112370),(1500,17531343052985563827470346),(1502,1103484175300837491),(1503,950359589014364275),(1505,931003755957106702728525938744),(1510,9187523502032567820403),(1512,62129386946608),(1513,136905573720217),(1514,53199119357155448965939336),(1516,113809252556943),(1519,1666395090622799925),(1523,114363102224523),(1527,114363101986891),(1530,56825306493165181198278796),(1531,517973337956999210),(1532,1085496168627699915),(1533,1058460275534569670),(1534,481918149437284378),(1535,9187564044874642219212),(1539,9150593986729276547159),(1541,1837521980254511180),(1542,66497856869814173953056908),(1551,12618090910408166268950),(1555,62126165450784),(1557,63779392602162),(1561,1040432681274490926),(1562,16644489273),(1570,7626485627525553365355790273511464),(1572,175929981050912),(1573,1711543786435682336),(1575,123709018407069),(1576,1441184319908610073),(1577,222104838873135),(1583,1121523314164433063),(1586,981868287690743863),(1591,93469629595694),(1592,132506251952285),(1593,1585320401255989280),(1595,1794162),(1597,136904768463029),(1599,936862535705018507),(1600,12618554794363924963398),(1602,127008760782983),(1603,1693419988063158328),(1604,1441184319505956881),(1605,1657439569421631536),(1607,1085496166949920910),(1608,1121528813870399654),(1611,63779258589244),(1614,1049465171377447046),(1615,71333560143779537324466315),(1616,1121520016569270456),(1619,113259361722383),(1620,13577884581332616077360),(1621,12987016787981905428497),(1624,1657386792460754961),(1625,17531121683048928624328710),(1626,56826413423925238221193362),(1627,132506251927705),(1629,1085496168627437740),(1632,8523413693231168536710),(1641,1085495068646342832),(1650,56826413423925238221193367),(1651,8634112154473641828406),(1652,121510666248348),(1656,463919145969901590),(1659,127558852501670),(1670,132503232192657),(1672,1121528814205984944),(1673,132506252443860),(1676,132505379938449),(1677,1103505618394939548),(1678,7248511035),(1679,66528171884636),(1680,14630527069),(1685,74962293200719306162569384),(1688,8486515702034012422344),(1690,1657386792460615727),(1692,1049465171444646094),(1694,10469376032),(1695,117655865139289),(1697,1085491219280551951),(1698,1925234),(1713,8523413690482456576143),(1716,4746653365566915461945481910894726),(1718,123708481183889),(1720,1657456619972001840),(1721,103367400792108542871592982),(1723,1121523862846480534),(1724,1053967119656853683),(1734,968375087236792473),(1737,842273747646120104),(1741,62129588371516),(1749,136349643120727),(1750,131957099659312),(1753,824256599686324359),(1754,10403111055),(1761,6936818046012461760659),(1762,118209782145048),(1767,126457662332999),(1769,933994),(1771,136901614297260),(1775,100615582834826),(1779,123708950913169),(1780,1612345298024603689),(1784,4543799557155107736773363735101585),(1787,12214804537),(1789,1441218403963764753),(1791,108208011521560239842902054),(1793,13651707627107141738546),(1796,6863017558368784269427),(1800,8634112156672665083962),(1801,940945655496914586780666634288),(1803,6125540256393235927987932551790632),(1811,1008908581313396769),(1812,32989040082969),(1815,1121530463808970936),(1816,544988887064903712),(1818,123705796829329),(1820,1657386792259280913),(1823,123709286514833),(1826,123709823811791),(1827,1121528813467541680),(1831,123159932698656),(1833,891425031574052344718489354278),(1837,614091105900292572028834799814),(1838,3579087224650907131951),(1840,11585037196439035723823),(1844,111829881547431942942285874),(1845,12618036865563303231567),(1847,7416419864085382987921),(1850,16644243513),(1851,1117010917370249273),(1852,7261399777570449922909246547361830),(1856,123709823328401),(1857,13892714529),(1859,103916399558813),(1862,96768164479022),(1864,1441182120080048145),(1866,1711431636585504828),(1867,113260167282749),(1869,1121528813870096557),(1875,1121528812259319953),(1883,224858248552505),(1890,436900295977967656),(1897,136905372401833),(1905,7859141725703172726934),(1907,1053962166686457949),(1909,435803256654173686345998860422),(1911,936862535504150543),(1925,62870636653077122505597064),(1938,1040455771018895529),(1939,986402131471908998),(1945,123705326968925),(1947,842273747645841542),(1960,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4720e2c3ed087d 0x54008805107c6 0x2aec09b8b96823b 0xe42c8811d003e) (w 0x47602880150022 0x1ad42788e911d89 0x198c42688030c02 0x2b2c32b82f91a22)) (q (w 0x41c4148b7104e2 0x1cdc00a801100a2 0x41e01c84e50fba 0x4400a887907a2) (w 0xf442e6811d00a2 0x4de0088051002a 0x4dc00f8047172d 0x540288011023a))) (q (q (w 0xc2c3298e2e808f 0xf0c2c88879020e 0xba40088051008e 0x1441f18039002a) (w 0xbe2083c0150022 0x6241d388031a1a 0x16442e488791c4e 0x4402880470786)) (q (w 0x41c01c801505d2 0x344413882ea820f 0x1e84083871b0c02 0xf0c2c088550fde) (w 0xe402882e9008e 0xf32023c0150022 0x334c1fb8465024e 0x19d42e4889512a2)))) (q (q (q (w 0x164455c83c30af6 0x44023801505d2 0xe8201cc0510072 0x5401c8aaf14c2) (w 0x4602380510022 0x215c424815d10a1 0x214201cc6a5002b 0x44423885b0632)) (q (w 0x189a028c039008f 0xc2c73a8c33021a 0x216c4288295020f 0x144008884710ae) (w 0x16440988846823b 0x4760288011023a 0x1634426816f03d9 0x211c0e5802b02d6))) (q (q (w 0xc2c32241278022 0x213471882951206 0x216c428812704ca 0x4746a2884710ae) (w 0x2dc2028c01100a2 0x6ac185821514d6 0x44c6bb869d077e 0x2bd42ef8021001a)) (q (w 0xb4a08ec55b0d4a 0x180c2a884d31bd2 0x1de453f8b4c824f 0x1e843f887c111e6) (w 0x1c1a09bc4910fde 0x9c4645415d8616 0x200c0b788c1087e 0x2a0465881fb07b6))))) (q (q (q (q (w 0x21e4708860315a6 0x1ebc43e887f10f6 0x5ae3f787a109ca 0x17320f6c6550aa1) (w 0x214442a89a9024e 0x1e4c0b5885710a6 0xe427287f10f5e 0x5ae3438618824f)) (q (w 0x7ce4528cb1100d 0x560938c770029 0xb7a093c011108d 0x3a3410f839b0652) (w 0x8860e583e50996 0x8840b786a50759 0x14400a81270042 0x2c405981388477))) (q (q (w 0x165c48f832f01e6 0x84c5f38aed0736 0xacc265858d1d1a 0x72c2c88a1707ca) (w 0xb7c18585cc8163 0x8ec05880931092 0x14400a81270042 0x351434082168167)) (q (w 0x3ce00880510166 0xae40d5865b0b5d 0x84c576832f0c42 0x99415984cb0b1a) (w 0x3cc0e58d4518ee 0x5602880b3002a 0x31dc00a816f0759 0x199c42340158166)))) (q (q (q (w 0x29b41df40518022 0x2e5c443800d02de 0x7c059c56d007e 0x3ce0088015108e) (w 0x230453685490355 0x26d442781fb1e4e 0x160c36083db026e 0x2e5c443885302de)) (q (w 0x4de345803f003e 0x1a1c4608805139d 0x31dc5cd81ab0a92 0x2e5c0b78525026e) (w 0x7c079885500a2 0x54423803f1092 0xc9c31340f38022 0x2e5c443816f077e))) (q (q (w 0x1843da4139807e 0x4e400f8175172e 0x3cc030c011108e 0x29b473a4015802a) (w 0x57c14d800d077e 0x1d0442b80250ab6 0x5427287cd0d7a 0x57a079c1271092)) (q (w 0x1af43a080f302de 0x13f451640f39092 0x1b042b385fd04e2 0x541f28025023a) (w 0x26dc0b1411d824e 0x474079421395ea 0x5bc528884881e7 0x5401e8d4501e6)))))) (q (q (q (q (q (w 0x1634015809481e7 0x39d42f9882c812b 0x5bc4d5870706ba 0x16640d68393012a) (w 0x16d42c18793158a 0x215442988570fe2 0x3cc00a885b1092 0xbdc17d80e0812b)) (q (w 0x177c52b869d0992 0x14642bb8e45159e 0x265c360851f0a36 0x1aac015858d001a) (w 0x541f280f30472 0x7b44558056823b 0x1d043c98849031e 0x215c39786bd0fe2))) (q (q (w 0x49c04a811d02de 0x3ccc4d5405781e6 0x17341af8d9b1cea 0x3cc424885510ae) (w 0x35a44e74095802a 0x63e5db800c823b 0x1a04091c1231091 0x15c079809503db)) (q (w 0x16d437d8d7080af 0xf402b409590ae 0x12442fb4057802a 0xa142c0884f02be) (w 0x4c435289ef1092 0x54103884d1a8a 0x18b2079c057024e 0x3b42d881711b6a)))) (q (q (q (w 0x72c6278e45086e 0x2da42e282430e5e 0x12443248215105a 0x26342ba884f0356) (w 0x1ce439587750fda 0xca44248baf0e6e 0xf9404982df0616 0x743528d450442)) (q (w 0x81c426802501e6 0x15c09381cb002a 0x3ce2c8813081db 0x9c437d816f1d19) (w 0x215c3ad835f1136 0x49c0e5885b1092 0x15fa10ac0ed00ae 0xb7c1978c4f032a))) (q (q (w 0xb340b78093086e 0x3b411c85910162 0x5410a801d024e 0x854340812300ae) (w 0xf400a401d81da 0x1a944274015803a 0x13cc02bcae1003b 0x216c09382e1109a)) (q (w 0x1a9465b8ce88163 0x148c1a289d51cea 0x11b44f7835f0aee 0x5442480b110a2) (w 0x2eac365839081db 0x2eac4db83908247 0x172c1948122842b 0x854397421787de))))) (q (q (q (q (w 0x4d2110c127002a 0x1a7433f81f701d2 0xcbc5e98a6d0212 0x3f418d81a281d3) (w 0x2dc54a828104fa 0x205427a87050eda 0x1ff4397849101d2 0x884426884f1612)) (q (w 0x5bc35283ef0042 0x49c07683e5042e 0x2de4288849002a 0x28c462783d70721) (w 0x2dc236857f1756 0xfbc1f2821702de 0x2de093801501da 0xd7c3ef85230aed))) (q (q (w 0x216c023884908da 0x192076c0b7002a 0x11c4074819b07aa 0x146428f8441088a) (w 0x2ffc10a86c1077a 0x1aac015800d191e 0x2dc11c801501da 0x118c0e24065824e)) (q (w 0x5405b86ab00ca 0x5345c883d480cb 0x13d40bd40fd871a 0x3f44288815105a) (w 0x3a410a819b109a 0x6aa074c02b17fe 0x118c106817f056e 0x5bc39780e9071e)))) (q (q (q (w 0x1aac1f2823900ca 0x49c00a80ed016e 0x2dc07686ab0876 0x2edc50c4065802a) (w 0x9c43978af918ee 0x351402387eb06de 0x54032884906be 0x1b40b54047824e)) (q (w 0x2de00a85710356 0x282074c18f0239 0x4a40d540a18946 0xb040508a0502fe) (w 0x3a439780a19736 0x351463b8b9b016e 0x5403280470042 0x28c45844047824e))) (q (q (w 0x1961af89d50a46 0x21244f786a5020e 0x3a60938047002a 0xb7c1af830b1085) (w 0x16cc11c802b13de 0x49c07485910a2e 0x3b6424885b008e 0xb7c18589ef00c9)) (q (w 0x49c0748239002a 0x1960768849008e 0x3b625d863508d5 0x145c50b8b6d00ca) (w 0x72c00a80e90b22 0x2a72032c127008e 0x32440d5859100da 0x1940e383e501d3))))))) (q (q (q (q (q (q (w 0x49c02381cb002a 0x21441c9826080cb 0x377c6d58c7309ba 0x3416085e101f6) (w 0x2bb207ec84f1a8a 0x24c05b82b3064e 0x1cfc3b4895701fa 0xc2c4248baf0e6e)) (q (w 0x99442682390c86 0x540328d4518ee 0x2bc207ec047024e 0x375c2438037086e) (w 0x190c07e85c9038e 0x49c02381cb00ca 0xfc1144047802a 0x3f642d895300cb))) (q (q (w 0x11c423801502ea 0x2ac09c41078022 0xd142be40ab83a6 0x163421b8061026b) (w 0xb3428b8b6d01da 0x41c0e580ab0b22 0x211c00f8175002a 0x2ca055c011008e)) (q (w 0x2152059c01f0d2e 0x2cc424803d026e 0x211c05583e5002a 0x3a2059c011008e) (w 0xf9405981cb038e 0x4442380150156 0x11b417681348157 0x35140ba80610167)))) (q (q (q (w 0x5402381070156 0x184050800c81d3 0x35145cd80b7007a 0x211c05580e90042) (w 0x560088015008e 0x11142304047866a 0x214c13c80651236 0x54023885710b6)) (q (w 0x6443fe4061824e 0x32dc73a89f90143 0x9dc6f387fc8157 0xd740bc8383102a) (w 0x216c00a80ab105a 0x2ae27287371092 0x18405580b110a1 0x17bc3008a488163))) (q (q (w 0x38c42228aa707b6 0x1e841708a29109a 0x2ac428839f0fde 0x44423885b00c2) (w 0x540588855040a 0x23c12740b79092 0xe7c05880b700fe 0x1af44c380ab10a2)) (q (w 0x54008884710b6 0x3f403040b180c2 0x44058884702ea 0x2144145805680c3) (w 0x20b202bc06110b6 0x9bc4958dab196e 0x1a94426884f0922 0x26bc42b846d11de))))) (q (q (q (q (w 0x18442d88491a8a 0x2d202bc057002a 0x274c613898706b2 0x164c42b82790d7a) (w 0x2852058c855040a 0xec44ba826707b6 0x40a440b5840a 0x1b3437086e900b2)) (q (w 0x9cc13a8c530192 0x31cc4f38c4917fa 0xd7c2a880bd12aa 0x1e8422280b5109a) (w 0x1dbc4ab8737130e 0x1af43f7825511fe 0x215410288f309ca 0x4400a884900ae))) (q (q (w 0x642d80610516 0x2c400080ab10a1 0x44030801500ae 0x14b462240019092) (w 0xd45bb86b70fbe 0x1a9442789ef06be 0x139439b87cd0fba 0x4345884910b6)) (q (w 0x1dec3c840579a8a 0x213c69089ef06be 0x214423886a50516 0x1a2c424885b172e) (w 0x215c0308d450002 0x15c42b895300ae 0x325a02bc00102ea 0x35c4523835f0d0a)))) (q (q (q (w 0x212442d885704f2 0x215427287af0e6e 0x99a02cc01500ae 0x213c2c885550726) (w 0x1dbc345884901ea 0x215435e898711e6 0x44423801500ae 0x1640008b9708e2)) (q (w 0x216c03088510516 0x346ef82368157 0x9d452340b18056 0xb3c304893b0642) (w 0x213c69085531a3a 0x4ec06480ab0162 0xd7c4aa8bfd053e 0x221c3da803f10a2))) (q (q (w 0x1cdc424820510b6 0x5402b885509ca 0x2cc00888470002 0x40ba805700b2) (w 0x2fec1c8400180c2 0x3b8c01d8563123e 0x3408488a701ca 0x7c0ba8021168e)) (q (w 0x221c1978b970f6a 0x1164278856a8077 0x10144ab814507d2 0x34744798b4b0cd6) (w 0x2144690855314ee 0x1094248835f10ae 0x213c424868b0bca 0xf46a280470d4a)))))) (q (q (q (q (q (w 0xb4403b4057808e 0x814569885680b3 0x5402b884910aa 0x221c01581f080c3) (w 0x186030885280ef 0x1842d485b31ae1 0x13944e287af035a 0x81442b82790b22)) (q (w 0x212400a805710aa 0x21540ed885680c3 0x18401087b500ee 0x15c0238001024e) (w 0x11e023803d1092 0x118c04b82150d81 0x202a02bc02108e2 0x15c1ed89b51912))) (q (q (w 0x8140108471001a 0x1865fc843e80af 0x212400086a50d59 0x15c2a1407790a2) (w 0x1ab427287370056 0x11c0938bf70c02 0x81442988510002 0x212400a807710aa)) (q (w 0x214442480010412 0x11c000884907c6 0x11b45d58a6e8057 0x1de494857680af) (w 0x1ff44168e471ad9 0x32243bb864904e2 0x1f743f786d51766 0x139435e884f0e6e)))) (q (q (q (w 0xd7c0ef405780ae 0x6e00d8576812f 0x15c6a2822510a9 0x11c42480150022) (w 0x2ad2015c0010056 0x26d430083db08d2 0x2e6c1d7405797ee 0x21541028057080e)) (q (w 0xcbc00f88530076 0x2e5c7538471110e 0x221c424832f12a2 0x40238015024e) (w 0x6015803d0056 0x46422e85d90355 0x10c200ac1cb0002 0x176a015c2591406))) (q (q (w 0xa0c22789fb101e 0xd7c5258ae910ae 0x113c42a88490eb6 0xe442b88511096) (w 0x265c58240398002 0x2af40e8884d035a 0x16d442586a510aa 0x242442b885310b6)) (q (w 0xee00081270fe6 0xe641ee82ad1c05 0x21346ff80f9002e 0xec4278197044e) (w 0x25743f789f10eee 0x23cc3b787f31212 0x214c425885b024e 0x5e42b80011092))))) (q (q (q (q (w 0x21346e283230045 0x216c3528855157a 0x13943e688571096 0x49c3f9890910a6) (w 0x20b201dc0170002 0x89c6e281790322 0x1ff400b80fb0076 0x1cdc3d7876f1c72)) (q (w 0x215c27288f30b6a 0x214c42d88491096 0x5e09380010072 0x1da01dc0011095) (w 0x21542c183f508f6 0x13943ee86bd0e82 0x21240af87f10f82 0x435286bd0e82))) (q (q (w 0x11e42980170072 0x139c5718bcd16b9 0x5c093811507ca 0x213a02bc0470002) (w 0x1de424882d0c92 0x29ec5ab8d3914a5 0x401c80770322 0x1b543bc80570226)) (q (w 0x139435e88f30fba 0x11e0238017024e 0x16642d988ab0d39 0x21542c1803b0732) (w 0x1af43a087f31212 0x11c42688490d4a 0x20b200bc853002e 0xe442781910c92)))) (q (q (q (w 0x13943ee86bd0daa 0x57c00b88f30ef2 0x5e35e87411092 0x5e440a403b98ee) (w 0x38c0c88e81105a 0x1af43a088490002 0x39d46d589d8808f 0x1ec4515405790b6)) (q (w 0x2134055c05700ef 0x26f471c87fd008e 0x212c42b87f30b6a 0x5c000803910b6) (w 0x35140f640398076 0xcd442980170072 0x215c14e8848802f 0x5e00b8011108e))) (q (q (w 0x5c42980ab0d15 0x1ebc4b0403980a2 0x442584e50072 0xe642d88530b6a) (w 0x377c16f832b0029 0x444238573003e 0x131c146812c802b 0x40e585d9002a)) (q (w 0x221c0088847003e 0xb0a00acd45002e 0x13641c985a70b02 0xac0418085074a) (w 0x2f4420585b30b82 0x148c00a8279156e 0x1ebc4bb895d0ede 0x1fcc479839d15f6)))))))) (q (q (q (q (q (q (q (w 0x212c4248d4509ca 0x214427980010a72 0x6e200ac0170d16 0x212c0ba800301e6) (w 0x1fcc4ae8011108e 0xe00b8001003e 0x385c18e83591629 0x8145e886050b82)) (q (w 0x25dc0018279156e 0x5442a87f3137a 0x4442887b50a72 0x212c424801710b6) (w 0xe01c85930002 0x72c13885f916d1 0x28ba00ac011108e 0x27bc325835f091a))) (q (q (w 0x1a2c0988581002a 0x216c1ce8011108e 0x1f743d787371096 0x1fc43e0884909ca) (w 0x5c00080391a8a 0x62c30686f0802b 0x28bc1918e130a7a 0xd7c57e8b77006a)) (q (w 0x1f7400a8279148e 0xe7439b87af0f9a 0x212400b885b09ca 0x157c04e80011096) (w 0x5dc2f540038006 0x19140fa875b0b02 0x211c42581cb01e6 0x1fcc3d288550022)))) (q (q (q (w 0xd7c709402b8002 0xac13c8a470eb6 0x13944de898d0e6e 0x216c00187f30fde) (w 0x2912001c0391092 0x329c3f9850312ee 0x114c37d8039002a 0x442580030ffa)) (q (w 0x544cd8854802b 0x212c00186fb0ffa 0x2642001c8570002 0x31bc59d884f05c6) (w 0xcbc044821f0d4a 0x563458853110e 0x342578a6d166d 0x1dbc197884b002a))) (q (q (w 0xc2b9800111e6 0x5c4438011108e 0x16cc5de869a802b 0x6b42cc8301095e) (w 0x5442a890b0b06 0x212c1cc8887065e 0x1a2c42987f31212 0x5c42380030002)) (q (w 0x72418340158022 0x2ce464b402b821a 0x221c197884906be 0x444238d4510aa) (w 0x560018015002e 0x126407d8d730039 0x44258011108e 0x1a2c42988f30ede))))) (q (q (q (q (w 0x2a84013853a803b 0x211c0ba810d0066 0x81456940358022 0x214c424801d10aa) (w 0x4242d088a6803b 0x1ed401a801d095e 0x444238887065e 0x7600a8003002e)) (q (w 0x374a01ac8cd10a1 0xc0414f835f1cc2 0x1fbc4b58887065e 0x17fc3008ab68073) (w 0x8142c0885110aa 0x21247a8859f03f6 0x1a2c000884b0732 0xec0d680388077))) (q (q (w 0x5400e803507b6 0x26f44bb895d1212 0x212c42488530fe6 0x4400b88470d16) (w 0x38fa00ac0010006 0x21045e98e81098a 0x5d400a801d9c6a 0x4400b88470006)) (q (w 0x15fc197810e802b 0x5d40008b970e6a 0x4400b88470006 0x6ac0968d78806b) (w 0x15241468109001a 0x30cc310802b1982 0x7c00081cb0422 0xcbc01a8857002a)))) (q (q (q (w 0x4400b8847110e 0x54442740398006 0x194403481690922 0x160400680ef053e) (w 0x2d3c7048301095e 0x7c0ba80011982 0x1d4c345832f0f6a 0xee0088847110e)) (q (w 0x5d4181812b058d 0x4400b8847065e 0x13c41d240478006 0x78c1ca8a831446) (w 0x2adc5d28bd10c16 0x96442880850a72 0x11c07d82791286 0x1df439b87b50d02))) (q (q (w 0x80c44384e50f5e 0x1f0401d81ad1ea2 0x25dc01a80150fe2 0x215c425868b0fe6) (w 0x212401c80010006 0x171405d403b802e 0x1c45fa815b082e 0x39bc0d580db0722)) (q (w 0x29b404d8ee30606 0xec005810901ca 0xe43da81750002 0x215c00a87290ea6) (w 0x211c443832f006a 0xee0018011002e 0xcc1828027058d 0x5d400481cf021a)))))) (q (q (q (q (q (w 0x3512023c011108e 0x196c66040518076 0xcbc000801f0602 0x215c00a803b0ea6) (w 0x444238887006a 0x7f200ac0170006 0x3d4438687a10f2e 0x21541028015035a)) (q (w 0x4425884900a2 0x7442b803b0072 0x211c0018175006a 0x8aa001c011002e) (w 0x12745ea40158cbe 0xc6868db30356 0x4340138009058e 0x2600888470066))) (q (q (w 0x31241af8e5d0e65 0x2400a40178aa2 0x21440088847073e 0x2642d8003196e) (w 0x346471886791099 0x6aa00ec003088a 0x2400e88831542 0xe7c019810d004e)) (q (w 0x216c0018cb710a2 0x5a2004c011108e 0x18dc03880db01a6 0xc9c0d5823d0b7a) (w 0x2da41248e8d0976 0x432f80d1153e 0x4442381f910b6 0x2a6400b401d8006)))) (q (q (q (w 0x13944ab87370fba 0x212442d801d11e6 0x32dc42880011096 0x25a00bc0030012) (w 0x5b410288490022 0x2442480171ba6 0x260018011108e 0x2400bce750b99)) (q (w 0x63400b40099092 0xda004c8490012 0xac2b98b3f0d06 0x197c1cf8e31109a) (w 0x216c008884710a2 0xc65b885108a2 0x243fe80011096 0x5c73a8bae802f))) (q (q (w 0x5e42484e50e6e 0xd6c27f84fb1209 0x247400ec31d0642 0x216c4fc84030fd6) (w 0x212c428845104ee 0x212400087fd194e 0xce73a89f8804f 0xc00b8027196e)) (q (w 0xeda00bc0090ffa 0x351425d800d035e 0x178408c84a70132 0x4088845d0566) (w 0x4442381cb0006 0x32dc428845104da 0x1ff4000884b10b6 0x5e00b80030012))))) (q (q (q (q (w 0x5c73a8b0f05fd 0x100c00e87ea802f 0x214442d891d16e2 0xc65b885108a2) (w 0x4653884b1092 0x243fe801704ee 0x243fe80170066 0x5600a839e8013)) (q (w 0x214400bc19312bd 0xcdc3a74015802a 0x1adc29f853d0c1e 0x214c30f89ef1162) (w 0x1fcc48487ef131a 0x9f436687f111ce 0x211c73a80150ffa 0xc743f580030022))) (q (q (w 0x21241ae88290642 0x504427401d90b6 0x746a2885518ee 0x1fbc4b58777131a) (w 0x2a943f5401d9092 0x74424835d1052 0x444238009105a 0x11d42238234803b)) (q (w 0x214454c853511fa 0x9cc3fe86cd002e 0x255c18e832104ee 0xc47988290fd6) (w 0x212c424835d10b6 0xd744148e750002 0x744248009105a 0x760398b968013)))) (q (q (q (w 0x211c42d8003002a 0x221a00ac0090022 0x9e0ba8003027a 0xc000824902d9) (w 0xc0138015003a 0x2400f8011108e 0xdec02787e0802b 0x80c04182570716)) (q (w 0x31c08286df000a 0x33c43b789871cd6 0x1a2c00888f30d7a 0x21441cf84f3001e) (w 0x2124008884710b6 0x2434580011096 0x160908853002a 0x1400eccb71485))) (q (q (w 0x79a002c0090006 0xce443873508fe 0x1a2c4248003000a 0x6ec42d40058012) (w 0x8144f28cc0806b 0x7c00088550b22 0x1f7c3528b088073 0xc2c1be80470072)) (q (w 0x1a2c424885b006a 0xd65cb88510f6a 0x214401a83790375 0x24ea01ac85b0d16) (w 0xb3c064827304ea 0xe64d08bfd033e 0xdec70b81dd1389 0x23e401c835b06b2))))))) (q (q (q (q (q (q (w 0x81435e8987120e 0x1c0c06486c88073 0x26845fe8083010a 0xde41908935037a) (w 0x374c102803906fa 0x4442884f3006a 0x164c345884910b6 0x442586bd130e)) (q (w 0x540048003003a 0x243458033000a 0xc1a002c0031092 0x261978ed30532) (w 0x2ebc1008de90489 0x1cdc35288551352 0x1fcc48484e50efa 0x1fbc3d082090d5a))) (q (q (w 0x214c000884b1092 0x444238659102a 0x11cc3ac4015800a 0x2ebc6988ab30616) (w 0x214442480031756 0x42728737002a 0x1444462401d800a 0xc0008d4518ee)) (q (w 0x5600a8851003a 0x2640a8dc50011 0x6b42d9805d0c71 0x21544d4890b0b32) (w 0x154442782710d4a 0x1fcc4848849078e 0x7642482090006 0x242c014c029061d)))) (q (q (q (w 0x26a415280339342 0x213c13986a510aa 0x21241e3835f0aa2 0x373c00e87ef0f42) (w 0x214c000884b000a 0x167201ac015109a 0x69412884ed081a 0x154404b810b175e)) (q (w 0x187c008801d006a 0x214c42588490006 0x1df439b884d1b9e 0x543f9890909ca) (w 0x3200ec001000a 0x6b401284af0976 0x16cc2cc859d1352 0x2ebc138830b0d3a))) (q (q (w 0x373c42988490aa2 0x24242728737109a 0x214400080150fe6 0x140088847003a) (w 0x27c050882c804b 0x1e140a0838b0aa2 0x31dc42a88f7109e 0x212c42480251a8a)) (q (w 0x13943ee884d10a6 0x1fbc3bb86bd0daa 0x744288001002a 0x21544d48032804b) (w 0x1924628884f0d4a 0x64400b882d102a 0x154464482730ffa 0x212c424800306be))))) (q (q (q (q (w 0x1cdc4268dcf10a6 0x1af436a84e50fba 0x543f787a10eee 0x9400e88510002) (w 0x31442c4859e8067 0x9cc13a820504a2 0x5c2a88097102a 0x21440128033083e)) (q (w 0x1fcc39b8909003a 0x544268dcf09ca 0x4008884910a6 0xf8c00140158006) (w 0x564248005002a 0x16140068ddf13c1 0x211c2b9832f02ea 0x7600180d10022))) (q (q (w 0x15e40d68ddf060d 0x7442a81731216 0xcbc21c87b5172e 0x7c0ba8003004e) (w 0x212c0028011108e 0x543458dcf10a6 0x2ce474a401d8002 0x214427287dd109e)) (q (w 0x444238887065e 0x2682012c84906be 0x242c15282010052 0x9435288551352) (w 0x214c425884906be 0x43f787a11b9e 0x7400280150d16 0x540ba80030872)))) (q (q (q (w 0x221c1978950803b 0x740088015108e 0x5d407f80050006 0xc00e8005002a) (w 0xc21c8b96803b 0x2e6c1da402582ea 0xa600e8d44804f 0x213c74a848b0561)) (q (w 0x2ff44d080c918ee 0xd7c3ee802910aa 0x11dc013885109ca 0x21241978693080e) (w 0x23ec638884b110e 0x1a2c4238025003a 0x14340801502ea 0x600180010022))) (q (q (w 0x1a9c00040038676 0x463548000800b 0x230c52a89f7190d 0x5627287cd10da) (w 0x1fac65586b315dd 0x1ebc3be8655101a 0xad4000401d89ca 0x9e15d8000804b)) (q (w 0x2014c36b0001 0xd440004033843a 0xe60ab8000806b 0x201dc1550001) (w 0xd34000404782a6 0x1760a7800080a3 0x2038c3530001 0xd5400040738296)))))) (q (q (q (q (q (w 0x21600182ae8107 0x204bc6a30001 0x1e4000409b8696 0x27610d800080f3) (w 0x204fc34f0001 0xd2400040a1857a 0x2c61b680008157 0x2059c9bb0001)) (q (w 0x266400040b5889a 0x2ee0018cb2816f 0x205ec4a50001 0x32d400040c799ca) (w 0x31600180c48193 0x206dccf70001 0xc5dc40e39b26 0x3a66e1800081cb))) (q (q (w 0x2076c2970001 0x14cc00040ef8a3a 0x3d6001814681e7 0x207ece870001) (w 0x204c00040ff8a8a 0x41e4b78000820b 0x2085c3b30001 0x1ac000410d95a2)) (q (w 0x43e1ec800080d7 0x2089c6250001 0x133c00040a38146 0x4661268000822b) (w 0x2018c0310001 0x18ec000408b8116 0x4ae001820a824f 0x2096c1d70001)))) (q (q (q (w 0x59400041318cc2 0x4de0be8000826b 0x209cc1870001 0x794000413d9e6e) (w 0x602f80008283 0x6aa001c00301bd 0x1d2c018405f88fa 0x23604687068063)) (q (w 0x37e19681bf0219 0x1a0c746802f0f7d 0x22cc53e886e828b 0x8fc49e886a828f) (w 0x52e46d88468293 0x11142f5816f17dd 0x21543ad841b1352 0x13943be88531c9e))) (q (q (w 0x4400287f30f4a 0x4dc008841d012e 0x16cc643414d90a2 0xc5446d82711976) (w 0x216c09a84e50f9a 0x4d42e88cba829f 0x140a7814c82a3 0x31246fd86cc829f)) (q (w 0x13fc27d874f0e82 0x202422b86bd0c12 0x219c400839715c2 0x2440a7886d10e2) (w 0x25c0088005029a 0x12442478506829f 0xff453b83ff02a7 0x1cc041415587b6))))) (q (q (q (q (w 0x97c013882d06ae 0x10fc00688dd0fd6 0x5540d58271154e 0x111418981290306) (w 0x393c0e0847508b6 0x214c42a8d210ffa 0x440488119109e 0x4d4002814f0d02)) (q (w 0x2bdc1924129829a 0x60c13887eb06ce 0x115c6f48c4b088a 0x70457085291012) (w 0x21b44338ce71002 0x1f74484812910d6 0x1af427287f30e82 0x53c34080110122))) (q (q (w 0x214404b814d000a 0x4a60a68091172e 0x26a416b81b11039 0x211c429885b1096) (w 0x1fcc48484e50efa 0x214404b80050252 0x112c1898152826b 0x7043878475034a)) (q (w 0x213c690884b1c9e 0x1a04423885310aa 0x214404b84e50efa 0x4a40a68011026a) (w 0x2a2094c137000a 0xe4c1b840a98062 0x14bc3038d1e826b 0x125c04287190712)))) (q (q (q (w 0x260c326849f091e 0x1d0417486651892 0x242427287cd0d7a 0x22b43f887c10fe6) (w 0x53644788af1142 0x223c0a68a5f0d15 0x1405488a1116a 0x216a054c1290022)) (q (w 0x2154429884b157a 0x242442b841d0d16 0xa3c071414d8fe6 0x22c00384b3028a) (w 0x1c69f80f8800f 0x440a6885b073e 0x214405480050252 0x4d46374007812e))) (q (q (w 0x5bc1ed81fb0886 0x160c0f98a8115a6 0x1faa045c8a3114a 0x1d3c2d185b915ee) (w 0x29dc0d6848f0b3a 0xca41ed8393021a 0x11640d5843f0882 0x5bc079844508aa)) (q (w 0x3b9c00e88fd1896 0x1af43a080df116e 0x1e9404589090fba 0x215c27287af0fe6) (w 0x13f463d401d800a 0x38c04e86170106 0x5bc07981ab023a 0x3ca045c02101be))))))))) (q (q (q (q (q (q (q (q (w 0x2bc2b740a982de 0x214c4d4841b1a42 0x1fcc00e877d0f4a 0x76002885709ca) (w 0x2be00f808b172d 0x3ce1c7846302fd 0xca4091846318fd 0x24c06f81250356)) (q (w 0x98c22f41238262 0x215209ac0df00f2 0x2344220414d800a 0x48c006406180c2) (w 0x3cc0d541238042 0x37c09182b7042a 0x1862c1806081e7 0x212079c0f30039))) (q (q (w 0x312c7348c0b0e3a 0x304690884d08ea 0x10040308093001a 0x160c4278809088a) (w 0x74010800505d2 0x13943ee86bd0e82 0x1f043f987a51212 0x53442980f30fe2)) (q (w 0x4a40038005015e 0x4c2003c8510022 0x4aa00ec0790282 0x8cc065804d091e) (w 0x2b542f5863314ea 0x26a447b8d21036e 0x214c42a884f1096 0x23cc3bc84e50efa)))) (q (q (q (w 0x4400287f30f4a 0x25c09b8851000e 0x8e6fb8022800f 0x215c4298ad310a9) (w 0x14065c1fb015f 0x21341fd84f881e7 0xdbc12f83c08247 0x1c00280f308da)) (q (w 0xb9c207867c8253 0x39c1858357004e 0xe143f581ab16e6 0x1e4138828f0fce) (w 0x39e2728737013a 0x215442581b7109d 0x2374417414190a6 0x1fcc3d28140829f))) (q (q (w 0x4400281fb0252 0xe142f9814e8253 0x6b45b482710fce 0x20c14f8b190292) (w 0x1c00a814706ae 0x1c9c272873710b6 0x1f043f989090d7a 0x53e00281290fe2)) (q (w 0x236c43587a710cd 0x5240d68b6904e2 0x20c14f8b190842 0x53c00a814706ae) (w 0x1c9c48487a50f82 0x1af43f987f10e6e 0x216c008800509ca 0x9c40a540158252))))) (q (q (q (q (w 0x540a4c151028f 0x56002812910b6 0x2962094c14b10b5 0x2154425884f0eb6) (w 0x5600a80968297 0x22cc437414f80e2 0x216a0a8c87110da 0xbc63740238046)) (q (w 0xbe08c8485139e 0x127c52f852d0e29 0x26a42da8b491552 0x21544f78857109e) (w 0x1f343ee890910a6 0x216c21284e50fe6 0x53c42d80050292 0x2d5c27341498022))) (q (q (w 0x13943e68022829f 0x15dc222875e8047 0x8cc095804902a7 0x148c205848f092e) (w 0x18cc4d485130bd6 0x212c42788f70282 0x1de43d2885310aa 0x52400288f30fe6)) (q (w 0x5409d80070022 0x7bc0f48b68802b 0x37dc53c882c8257 0x5404b414990b6) (w 0x540ec8022802b 0x28c04a4015800e 0x25a04ac85310b6 0x5cc4254015802a)))) (q (q (q (w 0x2d044d5415590a6 0xc1f38a8082af 0x215c4d589a90752 0x211c42a884f015e) (w 0x3cc017816f10a6 0x1af43a087ef0f42 0x295a001c011000a 0x2b7426b86470982)) (q (w 0x2c6c1e78aac805f 0xbc6988577071a 0x1c001802f82aa 0xe0088005002a) (w 0x6e003846d0035 0x2b41fe40af8006 0x2eac5188373156a 0x464056c01108da))) (q (q (w 0x2bc0018007002a 0x2740a240af800a 0x29a431a85d10bae 0x223423f84c10d2a) (w 0x3ce5d58d311566 0xc079800502a9 0x2bc00380150022 0xdec6cd4003812e)) (q (w 0x111442b8855134a 0x5d42bd85230afe 0x1c001800503b2 0x3a5c714881a8007) (w 0x2d341f0883c802b 0x319453c40af9696 0x1de400a80af106e 0x5635e874111e6)))))) (q (q (q (q (q (w 0x2d40df813d0601 0x1fac18582710356 0xd5c01480b11052 0x32c04b40f38062) (w 0xc8c40a40cb800a 0x4f405a8271070a 0x17cc065885b0106 0x1d04018800701e6)) (q (w 0x2052079c0030d7a 0x20a418583231b1a 0x28e208cc08306ae 0xbf402f823107e2) (w 0x4f431480b50126 0x1c08c80250142 0x51642d80030062 0x2d400681091ce9))) (q (q (w 0x1fac18582710606 0xc404183571052 0xc8407289b482b7 0xf6c16889a31076) (w 0x1b043f58385045a 0x2d4049827100be 0x56c012813d008a 0x3cc065885b028a)) (q (w 0x25c01886bd0e82 0x472022c0050006 0x27409881350426 0x39600180970062) (w 0x138c17d8437006d 0x15dc34e867b09ce 0x14542ef8163171e 0x25c1098af514ae)))) (q (q (q (w 0xd5c4d540f381be 0x3cc04580e50106 0x1140028011000e 0xbdc59d41458006) (w 0x3940a280a10c52 0xc04b8005008a 0x116003803d0022 0x1c2de826306dd)) (q (w 0xc018809d027a 0x327412f863e81cb 0xc404e80e5023a 0x1c2368e5b0006) (w 0x1ec5448a3081cb 0xc00880e50a96 0x1a03dc00708da 0x11aa056c097015a))) (q (q (w 0x6c0568093191e 0x1c022846d00f6 0x2d72022c0050006 0xc8c40a802b0222) (w 0xbf45ae402b8616 0x2dc41388b690392 0x7c08c80a10056 0x38a015c09710b6)) (q (w 0x4f203dc28d0512 0x1ec0898b690392 0x25c015815480f7 0x1402280110196) (w 0x44017402b8006 0x1c0158097005f 0x502015c005008a 0x1e940fd80cb8022))))) (q (q (q (q (w 0x1402280970fe6 0x1fac1388d2a81cb 0xb24689411386ae 0x156422287ad071a) (w 0x2d74300807f110a 0xbf425f81171182 0x28408784a70392 0x44c041829f004a)) (q (w 0x39442d854b0022 0x1402287f10f82 0x1c015809703b2 0x19ec53040e58006) (w 0x974067863d05ce 0x26c194810d0606 0x740d580b9013e 0xc06f800700f2))) (q (q (w 0x11fc07e8194803b 0x1c9450e8d310af6 0x37c04b80451756 0x740418003000e) (w 0x1140aa802b01ca 0x1160088097000a 0x18543178ca10721 0x230434e800d193e)) (q (w 0x2ac0e482f71c8e 0x28408784a701c6 0x37c00e8045004a 0xc003802b01ca) (w 0x26aa015c071003b 0x1fac13888c102de 0xc246da80bc808b 0xe4c4d3883a813f)))) (q (q (q (w 0x34031805d0a8e 0x216c001803110ae 0xc2c14d405d835a 0xd5c04f805d01d2) (w 0x1f3442b801d008a 0xc3f9890909ca 0x13943d780950056 0x39d45b84045800a)) (q (w 0x12a45ae82710222 0x176015801d0006 0x18e06a80dd09cd 0x55402ec01d00ba) (w 0x11400e809f0392 0x25400180050022 0x11600284e50f5e 0xa7c04ac9ef1711))) (q (q (w 0x11604b8005008a 0x21341c9826100b9 0x21544d48a5f1216 0x724429884f10b6) (w 0x7404f8011035a 0x1402281d9012e 0x12a202ec0070006 0x17401280a1094e)) (q (w 0x74001802b008a 0x340ae80e8804b 0x3cc028808b0c2e 0x7400380310022) (w 0xc002802b004a 0x1c0028025005e 0xf400881548057 0x14003802b003e))))))) (q (q (q (q (q (q (w 0x28fc056402b812e 0x14003846d0036 0x1e0158025003a 0x3744d682fb09d1) (w 0x5545d58ab30776 0x4404b809f0392 0x940158007006a 0xe0018005003a)) (q (w 0x16440f580c31099 0x1e0018137000a 0xfec40b877f0245 0x1c9c0a488470be6) (w 0x23cc35e876f0e82 0x142c8800303d6 0x1c01e80070022 0x52a00dc097000f))) (q (q (w 0x960fd801d8022 0x20a200dc0050036 0x3f409c402b8432 0xd5c12381510056) (w 0x6c04180ed012e 0x1cd2015c003000a 0x51c05a402f825e 0x2a45034031801a)) (q (w 0x91c01880270356 0xac00185fb10b6 0xc600285910036 0x6b44238c3505dd) (w 0xac14f80030bc6 0x1435e87270b22 0x31bc1468098806b 0x69c0e184a1058a)))) (q (q (q (w 0xac0018031006a 0x35c01740318036 0x4ac162828d01a6 0xd40d384a10962) (w 0xac001803102ea 0x1fe200dc0970036 0xcc1d88a1704c6 0x3a342d287f88057)) (q (w 0x98c6b1402f8066 0xcc65d863d005e 0x301c033403180f2 0x3ec57f83fa806b) (w 0x6644df80350ed6 0x10446068d13109a 0xf6c1fe8415071e 0x36c1c98635087e))) (q (q (w 0x9c412f825d0ff2 0x1a8401580410062 0x27400880b90136 0x1e42d581ab0122) (w 0xcc2c886770262 0x2f0a015c0030036 0x1e427280e70f9a 0x164400183b70262)) (q (w 0x6c18a86650066 0x321a01ac84710b6 0x216c423831500de 0x1a8401a8ac70b66) (w 0x164400d80030172 0x4da015c02b0066 0x6c015803583b2 0x20b429889d48057))))) (q (q (q (q (w 0x10661a884f13de 0x20c008835701fa 0xac001801b0bea 0xbbc0d68b68808b) (w 0x1af446d872704e2 0xa7c423885b062a 0x102015c02b008a 0xaa020c82d06d2)) (q (w 0x6e04b801b006a 0xae42785311695 0x1f4201ac0710035 0x216c3328c351612) (w 0xedc083882c808b 0x212c5c1884d0342 0x23cc3bc8855109e 0x142c88011000e))) (q (q (w 0x1e00d813b0006 0x17ec01d80390019 0x41c02040398006 0xd401c80030bf6) (w 0x9c409440398036 0xd400d80ef0077 0x14603184a88083 0x213402280170029)) (q (w 0x1cc04c884700a2 0x6c09d88c10952 0xe40028007006a 0x2e5a00ac03b0082) (w 0x1cc254401783b2 0x76400b87b501a2 0xd400d8015000e 0x3c9454f4007812e)))) (q (q (q (w 0x3b40e5853703ea 0x227a00ac003000e 0x1da447384f9190e 0x9c41c287370e76) (w 0x4405c80170062 0x3304084830b03a6 0x3431085bd01f6 0x16cc08a8393005a)) (q (w 0x2a5c2d482cd01c6 0xcc03c809d0b22 0xc00380150396 0x18d431888ea8037) (w 0xc2c07685a913de 0x216c0688621002e 0x72c00d8b69021e 0x25c0018007002a))) (q (q (w 0x1a745b28500800f 0x4403c85af005e 0xcc2c88003000e 0x38433d84ac802b) (w 0x36b200bc02705ce 0x5bc2d485b30df6 0xcc2c8801504c6 0x7ec0a540158006)) (q (w 0xcc00a80248037 0x44019801a802b 0xe4425a84ea8037 0x5c173811b0cf6) (w 0xff200bc0eb004e 0x38421f899507f2 0x2d94275811b00ea 0x4401380eb002e)))))) (q (q (q (q (q (w 0x4c404e8d3d0136 0x9c403c85af0356 0xcc2c8825d16da 0x5412f8007040e) (w 0x7200ac01b0006 0x16440fd80030cee 0x19ec36d40178066 0x3ac01482691be2)) (q (w 0x2e8c3da8887172e 0x9c0018007007a 0x28c096401b82ea 0x6ac00b8131002a) (w 0x1c01985910b5e 0x213200ac0790006 0x1c400a40178056 0x11bc049800c802b))) (q (q (w 0x3b412380c90356 0x1a6200ec003002a 0x20c3d1802585aa 0x34f4076824701fa) (w 0x7400680b504e2 0x7600a8003000e 0x20c0638bbf1521 0xec405381ab0162)) (q (w 0x213c02987fc8057 0x215c37d885110aa 0x2da2016c0050152 0xfec0b882431562) (w 0xb42f988470a9a 0x3f4041829f01a6 0x16441238ba30356 0xc003802b000a)))) (q (q (q (w 0xae00e8011002a 0x91c0d580a902ad 0xc01580050b22 0xb9434c402b802a) (w 0x9c041802d85ba 0x54003801d0056 0xae07e80c8803b 0xbd4026810301e9)) (q (w 0x1c9c423814b1706 0x6b447986bd0ef2 0x2efc273884d1982 0x2c404180c7053e) (w 0x91c01580c10356 0xc0b080050b22 0xae00e8011002a 0x11bc3f580890df5))) (q (q (w 0xbe1ab8375001a 0xe043df830b18bd 0x2c0d5824116d2 0x16441238357005e) (w 0x1c35e87410006 0x31c5df84e68017 0xac00a800b0106 0x1dc40a400b800a)) (q (w 0xd5c1e981571c52 0x4401588470106 0x2ea015c015003a 0x40c0a58b83009a) (w 0xa7c16282f50182 0x6b40d5822d0056 0x1de4393884d1982 0x211c47986bd0016))))) (q (q (q (q (w 0xc0028591048e 0x2e00e8011002a 0xb404182db0049 0x2e00a80070016) (w 0x5c416401d820e 0xc008801d040e 0x18ca00bc00b0276 0x76427882d0a62)) (q (w 0x1408388f30ef2 0x2c00880170276 0x31bc0768c848017 0x5bc02f4017839a) (w 0xd8a012ce830152 0x28c3ad86fb061a 0x20c14f82ef10ae 0x1c9c0d6884701fa))) (q (q (w 0x8b427287af0d7a 0x9466081ab0272 0x164c0028591048e 0x5c005801f0d02) (w 0xae0018007002a 0x41c42580af109d 0x1401288f30ef2 0x1a2c015813b0022)) (q (w 0xc00a80170016 0x2e5c0348000804b 0xf4295800d110e 0xfea000c1750036) (w 0xb5417a811f0266 0x20c14f802705b2 0x6b442381750052 0x164400f80011982)))) (q (q (q (w 0x1af439381390006 0x5400b800b004a 0x1a62000c0050006 0x1ed442083311a36) (w 0x940008011020e 0x5400b800b02ea 0x604b8003000e 0xf3406380d50951)) (q (w 0x4945678835166a 0x6ac5788e9b00da 0x25c2c886890216 0x32ea005c003000a) (w 0x1400581a90cea 0xc00380010b92 0xee40a7819a8003 0x2ac314824301ee))) (q (q (w 0x49c184811500f6 0x2db416680a5065e 0x142c885170022 0xdc09a809716d2) (w 0x1c0e5810d0652 0x20a005c0010006 0x37c005806b01fa 0x4341948037026a)) (q (w 0x400180070396 0x1cf44de8d708017 0x16cc0058841070a 0x25c00285910a2e) (w 0x2da4138832f0616 0x4341948037026a 0x400181cb000e 0x56046800c8017)))))))) (q (q (q (w 0x1cc00a833f110d 0x2c02d832f0616 0x1c0868329006e 0x5600180010396) (w 0x36d4093801102b1 0xdc005805b002a 0x72c003810d0652 0x6aa005c0030002)) (q (w 0x4d45b4800b00da 0x37c0868329006e 0xc00380010396 0xf6c777884a8003) (w 0xe4c222842704b2 0x242c69a82791502 0x211c42a81b51352 0x1e843d7897710a6))) (q (w 0x143f784e50fe6 0xa8c18682ee8007 0x754117820e800f 0x1c00280f1117e) (w 0x1fc44bb89090d9e 0x21bc45c88d50fe6 0x8c34080010006 0x7)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,1080990366620868640),(2,235),(3,1396179110094872614),(4,75264524637600318205845528),(8,219),(9,517972787932028935),(14,12766200861180407545882),(15,1761313),(16,136903090692231),(30,15101190177),(31,1008920128266493985),(35,14698127515),(42,70730683825116388485349511),(43,1116976278055739479),(44,911160140858074423098671046704),(48,7261699395936068790379283141714023),(50,8486511194034660122657),(57,10537361555),(59,15100747921),(62,1441237650249211936),(64,911224825362320089969479507985),(65,103366039781530),(66,1378131176279400466),(67,2877773149089082458118),(74,1117021365884313650),(75,114),(89,101167351931027),(91,712787),(95,6775072593222726550616138966229006),(98,168229104672791),(101,13356496678136182628394),(108,299616249887948637348582506528),(118,227),(122,126115634181390342),(124,8486484176286730051672),(127,1035946124077326383),(130,85221144535073),(134,136901547188390),(148,136351656050720),(159,4132543606551738818600),(161,4169450605496899067936),(166,106),(169,8302025683917299376142),(170,8634112174271495782515),(179,1747463179363278880),(194,981848498025357409),(200,15100780689),(206,132506251952161),(216,13208413748962376736809),(217,36271907132028932963270696),(259,15503909071),(273,11437526324480443850790),(301,846813858651681905616595124311),(363,15054128497742792220704),(368,8486470661638013788257),(374,1085496168560730313),(376,1121528813869957273),(395,212949263467218823329530314758),(412,4888617850064992232106215659151407),(419,34760196392147388622708762),(447,132506251927576),(462,544997682620997665),(465,1117010917370028089),(481,75264524655623515695136815),(486,75264524642103917632733299),(521,351295615885508623),(534,8855364976075572961327),(537,34760565381073707878440974),(548,1837530776011939919),(585,108203104088588605979025455),(589,8523413684433464639535),(609,9187564044321865908271),(621,1540279456911474710),(623,1540278906820018198),(626,413),(646,1558296054712647754),(647,1558296054712647706),(681,63778184716348),(683,508965588275159088),(686,34760565381070958293868591),(693,1585320401323098192),(712,15705333875),(714,1035925232282550319),(720,126455045496879),(737,136904768413877),(745,70730646913613844368941103),(750,111834272426527463511351346),(755,1117024664419754081),(760,58830449360938),(776,2150175605256508026951318419103754),(785,8486439136439615938607),(814,11142482000992471924750),(837,704545),(847,616566985831239838743653875827),(862,432),(871,3449143),(873,123709890822259),(875,463901001343385614),(889,3350817),(890,216057524879400),(907,3186995),(922,10201727009),(928,3547457),(932,218258695880776),(935,224306009833544),(941,16108044397),(944,3514703),(951,3514711),(956,3514715),(969,3449191),(976,3416427),(978,3481963),(980,463901001410535466),(986,15033663521),(992,3449203),(1007,66528171753532),(1013,4026925088),(1015,416),(1016,420),(1017,424),(1044,4026990624),(1056,10470228001),(1091,15033630753),(1100,891425033308082321392344514600),(1135,10470162465),(1145,428),(1156,3481959),(1157,517972787932479526),(1162,8265073670418691309601),(1163,66528171720760),(1164,508963937799495697),(1193,132506252337312),(1195,3514721),(1211,3481903),(1217,63779392733266),(1218,463901001410535438),(1219,3547439),(1234,62129588273200),(1236,128650578813027),(1252,856683826994317094600625569815),(1257,62126433886240),(1269,1918659564040838266886),(1270,32340684347767820887670790),(1271,16643956851),(1273,126034796857422979273547858),(1276,30789479956497),(1284,13208332681418425950255),(1302,136904767307808),(1303,7708226869975078991171395145662512),(1304,132506252443855),(1339,53332421525578),(1342,1441218405239021600),(1344,1630365194696540234),(1356,12987052816778052313120),(1364,63779258458189),(1371,13577312604388260962351),(1372,1121528813870358643),(1373,75264524642109967228846195),(1381,136905574195431),(1400,1121528813870252205),(1403,27448025128),(1412,15034171485),(1428,33853797224871843798065199),(1433,124528251687765581783891993),(1444,14020070494803673833564),(1461,936862535234707471),(1464,3758489632),(1483,15033565217),(1486,12765664863547799822362),(1490,1585320400987529296),(1493,136905372541043),(1516,113809252556943),(1519,1666395090622799925),(1531,517973337956999210),(1551,12618090910408166268950),(1555,62126165450784),(1557,63779392602162),(1562,16644489273),(1572,175929981050912),(1597,136904768463029),(1600,12618554794363924963398),(1619,113259361722383),(1620,13577884581332616077360),(1670,132503232192657),(1690,1657386792460615727),(1697,1085491219280551951),(1720,1657456619972001840),(1767,126457662332999),(1780,1612345298024603689),(1787,12214804537),(1831,123159932698656),(1833,891425031574052344718489354278),(1838,3579087224650907131951),(1851,1117010917370249273),(1852,7261399777570449922909246547361830),(1875,1121528812259319953),(1883,224858248552505),(1909,435803256654173686345998860422),(1925,62870636653077122505597064),(1960,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xe4c6e7844516d5 0x34d413c8a8104b2 0x21544d481b51216 0x1ebc4bb800510a6) (w 0x1fbc27287f30f42 0x215c423868b0002 0xf2c09f40038006 0x1f3453e868d0d1e)) (q (w 0x27aa005c3150e6e 0x17c400986090096 0xbca00ac6d717ee 0x544f68019186a) (w 0x282432682230556 0x21544d481b50362 0x242442989ef10b6 0x1fc43e086cf0fe6))) (q (q (w 0x1442380158002 0x7840ff81b2802f 0x393a00cc9850dae 0x1842228d430022) (w 0x215400087f31212 0x393a00dc07f10a6 0x190423b8d430d3e 0x10a442685eb0c02)) (q (w 0x212c6e78d0d0856 0x2f7c00c801b194e 0x124c50485b3078a 0x1f0442988551352) (w 0x1fcc3f889090f4a 0x1a0430f8001000a 0x5e4238003002e 0x37dc17984d5122d)))) (q (q (q (w 0x6d448587f10d9e 0x11042388b968037 0x1c00c807f12a6 0xf1442583930036) (w 0x2154249855d1216 0x1fc448486cf000a 0x211c42981b50fe6 0x400b81750d16)) (q (w 0x28b2003c0030c3e 0x242442a84930b66 0x5400088530fe6 0x9cc73c4017800a) (w 0x1a0400b89a904ea 0x187c00382cb002a 0x143f989090006 0x211c0008853036a))) (q (q (w 0x216c63d80828007 0x6c2e9829f0b66 0x21540aa85dd0926 0x24243e0801110a6) (w 0x400287f30fe2 0x1a2c00f80070352 0x2a003c003108e 0x139409482750cca)) (q (w 0x1d6c0a1400b90b6 0x2a00ac59310ae 0xa005c61f0786 0x2c0008005002a) (w 0x164c00080050b22 0x1972001c8470006 0x4340c881ad194e 0x1ebc02c400b8002))))) (q (q (q (q (w 0x1a042728c2713a6 0x155c0c88850802b 0x1ff4000827900fa 0x1d044c387af0102) (w 0x23cc35e84e50ec2 0x14425885710aa 0x1e6444c40178002 0xc2c6f486f5021a)) (q (w 0x1fac5b8836706ca 0x663f887930d02 0x1a341bb8e5d0fbd 0x23cc4ab8a991652) (w 0x1d0462484e50f9a 0xf3200dc6650d7a 0x2aec2e1869d05f6 0x5c2e480ed0b52))) (q (q (w 0x3adc5b840238006 0x255c16b801b0fd6 0x350c2bb401b91e6 0x2154369884f02a6) (w 0x214400282ed0022 0x164c011885b0036 0x442580170c3e 0x213c28584328037)) (q (w 0x8e42a884b0022 0x7421981911611 0x260c0118011109e 0x1ff4479877910aa) (w 0x214c4d4801904ee 0x187c002884b0036 0x760018001002e 0x2fdc18586af1051)))) (q (q (q (w 0x394c0d68251021a 0x1a0433686f50f32 0x9d413987f10f26 0x94c06540238032) (w 0x1e8400c8023003a 0x1442a89a90fde 0x400180170c3e 0x59a00bc01b10a6)) (q (w 0x260c06680850e2e 0x1d043328c49012a 0x216c00286bd1352 0x400d8853002e) (w 0x1a7200bc00305d2 0x5200dc10d0986 0x14b43a7401584f2 0x2d2457b8aa90b7e))) (q (q (w 0x216c19089ef1ae2 0x1f74008884f002a 0x139461389d30f5e 0x442a885704f2) (w 0x5a00ac0050b26 0x2c244f9401d840e 0x213c5658a310cc6 0x5400880b71572)) (q (w 0x215400e87ef109a 0xdfa012c017000a 0x14c4236882d1666 0x124406c89f310a2) (w 0x216c4f78011109e 0x213427287ef004a 0x10942c98015003a 0x560028855002e)))))) (q (q (q (q (q (w 0x16dc0ff8013062d 0x166c2cf8f5104b2 0xe8c183401384f2 0x133400981ad021a) (w 0x27ba009cde90616 0x124432586630d32 0x4c4268011109e 0x309c4e9830b05a2)) (q (w 0x261c4d4842510ae 0x1fc43e087930d7a 0x1442a801510a6 0x4e00180170002) (w 0x6ac2388bd91e15 0xcb419487fd0086 0x3413882770242 0x645d580090036))) (q (q (w 0x3fc30f88530042 0x2dc419c87fc8013 0xb8473b885113f2 0x2442d8095053e) (w 0x2642a88531352 0x1244325802313dd 0x244268011109e 0x1fc43e080130c3e)) (q (w 0x215400a88531352 0x40018017000a 0x26197810c8007 0x644005832f0e69) (w 0x23c02a400b90ae 0x11c457882f0801b 0x3a9c31180088027 0x143ad401588e2)))) (q (q (q (w 0x427287af156e 0x5e42b88511096 0x9e400289a510a9 0xd1c07c40198002) (w 0x7c09d8047109e 0x242c0a6401b8d16 0x184200ec009035a 0x18ac5d2856b0c16)) (q (w 0x11142b4825a8043 0x143c1ed804f0042 0x21442f28b0914ee 0x255c3bc876f04f2) (w 0x427287af11e6 0x444278491084a 0x1432010c0030d16 0x15944e480f507ce))) (q (q (w 0x137c64081010206 0x2154006849b0726 0x2e5c42380210b22 0x1de43b788510302) (w 0x213c248800111e6 0x36001868b0022 0x143c60f841304b1 0x245848569035a)) (q (w 0x213c248800d0032 0x21440c488870022 0x23cc3bc876f04f2 0x1a2c00086bd130e) (w 0x612006c4250006 0x144f788550022 0x215c4288017001a 0x15940808c1e801b))))) (q (q (q (q (w 0x213c0078b9d010e 0x4ec02381050092 0x211c00389850f52 0x9e442881890f6a) (w 0x215c47987790ede 0x214c001868b0002 0x3e00b8425001a 0x16842ca89151dd5)) (q (w 0x5d419780090166 0xfc44387b5172e 0x3400b800f0bce 0x2642880030002) (w 0x154a006c0ed1575 0xde4008884f13de 0x3e42d84f3122e 0x36345801f001a))) (q (q (w 0x3a00bcc35122d 0x2144345800d0026 0x240018887172e 0x13cc00880f8801b) (w 0x6c003801d10b6 0x1ed4428801f1b9e 0x1a2c0068853110e 0x2f64030400f8006)) (q (w 0x1c002807310aa 0x1e4c44387b5002a 0x400688530fe2 0x2e5c004800f08e2) (w 0x19400b40058006 0x3c002885b09e6 0xc3458851001a 0x210403b88de800b)))) (q (q (q (w 0x32a422280be800f 0x1c0c8857f194e 0x1d8413c800502ea 0x1ebc35e898711e6) (w 0xc000885709ca 0x14f451740099096 0x20b44f783690d72 0x1ebc35e874104f2)) (q (w 0x216c00084e50fba 0x1124305862a801b 0x3e37986ef0e92 0x245c61580c509b5) (w 0x1c5c00784ef091a 0x1ebc479876f0dda 0xf4004400f89ca 0x211a004c003000a))) (q (q (w 0x1c0c8800b085a 0x3c0c540078002 0x2464006816113de 0x15c2da839d0242) (w 0x157c425800710b6 0x1af44c38279000a 0xc345800110ae 0xc01e800910a6)) (w 0x5d4002819d000a 0x970006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h108 h123 h125 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3901,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1032,(R u34 Z1906 34),Z2753⟩,⟨⟨Z310,Z4062,Z310,Z310⟩,(R u32 Z1199 32),Z2058,Z3071⟩,⟨Z528,(R (R Z1389 u95 95) u123 123),Z2241,Z3500⟩,⟨(R u32 Z793 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2488,Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3931,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1069,(R u98 Z1950 98),Z2872⟩,⟨⟨Z379,Z4124,Z379,Z379⟩,Z1236,Z2097,(R u127 (R u125 Z3162 125) 127)⟩,⟨Z565,(R u32 Z1412 32),(R Z2324 u111 111),Z3574⟩,⟨(R u18 Z894 18),(R Z1768 u33 33),Z2623,Z3803⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3958,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),(R Z2911 u128 128)⟩,⟨⟨Z406,Z4159,Z406,Z406⟩,Z1277,(R u98 Z2151 98),Z3318⟩,⟨Z628,(R (R Z1469 u31 31) u61 61),Z2356,Z3619⟩,⟨Z949,(R u34 Z1800 34),Z2665,Z3837⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4034,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1161,Z2039,(R Z2962 u123 123)⟩,⟨Z455,(R u82 Z1329 82),Z2211,Z3428⟩,⟨Z671,(R u62 Z1507 62),Z2440,Z3686⟩,⟨(R u18 Z983 18),Z1866,(R Z2697 u114 114),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,(R u34 Z1917 34),(R u62 Z2762 62)⟩,⟨⟨Z329,Z4105,Z329,Z329⟩,Z1211,Z2064,Z3091⟩,⟨Z541,(R (R Z1393 u95 95) u123 123),Z2276,Z3524⟩,⟨(R u32 Z797 32),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3937,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1074 u81 81),Z1965,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z387,Z4130,Z387,Z387⟩,Z1248,Z2106,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z599,Z1424,(R u62 Z2332 62),Z3582⟩,⟨(R u82 Z910 82),Z1778,(R (R Z2642 u119 119) u123 123),Z3813⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3965 u15 15) u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),Z2014,Z2922⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1287 u81 81),(R u98 Z2163 98),Z3325⟩,⟨(R Z640 u15 15),(R u125 Z1480 125),Z2364,Z3635⟩,⟨Z960,(R u34 Z1811 34),Z2678,Z3849⟩⟩,⟨⟨⟨Z275,Z4041,Z275,Z275⟩,(R Z1178 u119 119),Z2043,Z2969⟩,⟨Z489,Z1341,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3447⟩,⟨Z718,(R u62 (R u32 Z1516 32) 62),Z2453,Z3716⟩,⟨(R u82 Z999 82),(R Z1875 u33 33),Z2710,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3916,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1051,(R u98 Z1936 98),Z2782⟩,⟨⟨Z336,Z4112,Z336,Z336⟩,Z1218,Z2076,(R (R Z3096 u59 59) u64 64)⟩,⟨Z548,(R u32 Z1399 32),(R Z2300 u61 61),Z3540⟩,⟨Z818,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3786⟩⟩,⟨⟨⟨Z139,Z3945,Z139,Z139⟩,(R u18 Z1081 18),(R Z1983 u55 55),Z2898⟩,⟨⟨Z398,Z4137,Z398,Z398⟩,(R Z1259 u17 17),(R Z2114 u97 97),(R u62 Z3196 62)⟩,⟨(R Z613 u108 108),Z1436,(R u62 Z2339 62),Z3595⟩,⟨Z926,Z1789,(R (R Z2646 u119 119) u123 123),Z3827⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3972 u15 15) u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1130,Z2020,(R (R Z2938 u59 59) u61 61)⟩,⟨(R u65 Z437 65),(R u18 Z1299 18),Z2174,Z3335⟩,⟨Z653,(R u125 Z1492 125),(R Z2380 u126 126),Z3642⟩,⟨(R Z964 u81 81),(R u98 Z1829 98),Z2682,Z3860⟩⟩,⟨⟨⟨Z287,Z4048,Z287,Z287⟩,Z1182,Z2047,(R u62 Z2978 62)⟩,⟨Z498,(R (R Z1364 u31 31) u59 59),Z2228,Z3473⟩,⟨Z722,(R (R Z1549 u96 96) u126 126),(R Z2460 u64 64),Z3724⟩,⟨(R u82 Z1009 82),Z1882,(R (R Z2726 u55 55) u61 61),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3924,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1059,(R u98 Z1943 98),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R Z348 u79 79),Z4119,(R Z348 u79 79),(R Z348 u79 79)⟩,(R Z1232 u96 96),(R Z2089 u33 33),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R Z560 u79 79),Z1404,(R u125 Z2310 125),Z3559⟩,⟨(R (R Z827 u79 79) u96 96),Z1763,(R (R Z2615 u55 55) u59 59),Z3794⟩⟩,⟨⟨⟨Z184,Z3952,Z184,Z184⟩,(R u18 Z1094 18),Z1997,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z402,Z4154,Z402,Z402⟩,Z1265,(R u34 Z2128 34),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R Z617 u108 108),(R Z1446 u96 96),Z2344,Z3615⟩,⟨Z937,(R Z1794 u97 97),Z2654,Z3831⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3978 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1154 u31 31) u55 55),Z2028,Z2948⟩,⟨(R u65 Z447 65),(R u82 Z1322 82),(R Z2191 u59 59),Z3384⟩,⟨(R Z666 u79 79),(R u32 Z1501 32),(R u63 Z2394 63),Z3670⟩,⟨(R u18 Z971 18),(R Z1850 u108 108),Z2693,Z3866⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4056,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1191 32),Z2054,Z3001⟩,⟨(R Z510 u66 66),Z1370,Z2233,Z3491⟩,⟨(R u32 Z789 32),(R u32 Z1618 32),(R (R Z2483 u108 108) u111 111),Z3739⟩,⟨Z1021,Z1894,(R u125 Z2744 125),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3902,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1037,(R u34 Z1910 34),(R u62 Z2755 62)⟩,⟨⟨Z316,Z4063,Z316,Z316⟩,(R u32 Z1200 32),Z2059,Z3085⟩,⟨Z532,(R (R Z1390 u95 95) u123 123),Z2242,Z3505⟩,⟨(R u32 Z794 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2499,Z3762⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3934,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1070 u81 81),Z1955,Z2875⟩,⟨⟨Z383,Z4127,Z383,Z383⟩,Z1239,Z2100,(R u127 (R u125 Z3163 125) 127)⟩,⟨Z585,(R u32 Z1413 32),Z2329,Z3575⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1769 u33 33),Z2624,Z3805⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3959,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),Z2912⟩,⟨⟨(R u1 Z417 1),Z4160,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1282 u81 81),(R u98 Z2152 98),Z3319⟩,⟨Z637,(R (R Z1470 u31 31) u61 61),Z2357,Z3620⟩,⟨Z950,(R u34 Z1801 34),(R Z2670 u50 50),Z3839⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4038,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1167,Z2040,Z2965⟩,⟨Z459,(R u82 Z1331 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3441⟩,⟨Z694,(R u62 Z1510 62),Z2446,Z3691⟩,⟨(R u18 Z985 18),Z1867,(R Z2699 u114 114),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3912,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1044 u17 17),(R u34 Z1922 34),(R u62 Z2767 62)⟩,⟨⟨Z330,Z4108,Z330,Z330⟩,Z1212,Z2065,(R (R Z3092 u59 59) u64 64)⟩,⟨Z542,Z1394,Z2283,Z3536⟩,⟨(R Z799 u15 15),(R u98 Z1735 98),Z2525,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3938,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1075 u81 81),Z1971,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z391,Z4131,Z391,Z391⟩,Z1251,Z2109,(R (R u125 Z3175 125) u126 126)⟩,⟨Z605,Z1428,Z2333,Z3589⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1779,(R Z2643 u119 119),Z3816⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z3969 u15 15) u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1121 82),Z2016,(R (R Z2933 u59 59) u61 61)⟩,⟨(R u1 Z424 1),Z1288,(R Z2166 u108 108),Z3327⟩,⟨Z650,(R u125 Z1482 125),Z2368,Z3637⟩,⟨Z961,(R u34 Z1813 34),Z2679,Z3854⟩⟩,⟨⟨⟨Z276,Z4044,Z276,Z276⟩,(R (R Z1179 u95 95) u119 119),Z2044,(R u62 Z2971 62)⟩,⟨Z491,Z1343,(R (R Z2222 u111 111) u123 123),Z3456⟩,⟨Z719,Z1532,(R Z2456 u64 64),Z3718⟩,⟨(R u82 Z1000 82),(R Z1877 u33 33),(R (R Z2721 u55 55) u61 61),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3918,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1052,(R u98 Z1937 98),Z2783⟩,⟨⟨Z342,Z4114,Z342,Z342⟩,Z1224,Z2077,Z3112⟩,⟨Z554,(R u32 Z1400 32),(R Z2302 u61 61),Z3543⟩,⟨Z821,Z1746,Z2594,Z3787⟩⟩,⟨⟨⟨Z172,Z3949,Z172,Z172⟩,(R u18 Z1083 18),(R Z1984 u55 55),Z2901⟩,⟨⟨Z399,Z4138,Z399,Z399⟩,(R Z1260 u17 17),(R Z2115 u97 97),(R u62 Z3197 62)⟩,⟨(R Z614 u108 108),Z1440,(R u62 Z2341 62),Z3596⟩,⟨Z934,Z1790,Z2647,Z3828⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z3975 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1132,Z2021,(R u125 Z2943 125)⟩,⟨(R u65 Z440 65),(R u18 Z1303 18),Z2175,Z3337⟩,⟨Z654,(R u125 Z1493 125),(R u63 Z2385 63),Z3644⟩,⟨(R Z966 u81 81),(R u98 Z1837 98),Z2690,Z3861⟩⟩,⟨⟨⟨Z288,Z4053,Z288,Z288⟩,(R u32 Z1184 32),Z2051,(R Z2989 u50 50)⟩,⟨Z501,(R (R Z1366 u31 31) u59 59),Z2229,Z3475⟩,⟨Z723,(R (R Z1550 u96 96) u126 126),(R Z2461 u64 64),Z3726⟩,⟨(R u82 Z1010 82),Z1887,(R u125 Z2735 125),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3928,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1063,(R u98 Z1944 98),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R Z352 u79 79),Z4120,(R Z352 u79 79),(R Z352 u79 79)⟩,(R Z1233 u96 96),Z2091,(R (R Z3121 u108 108) u123 123)⟩,⟨(R Z561 u79 79),(R u32 Z1406 32),(R u125 Z2319 125),Z3560⟩,⟨(R (R Z828 u79 79) u96 96),Z1764,(R (R Z2616 u55 55) u59 59),Z3799⟩⟩,⟨⟨⟨Z185,Z3955,Z185,Z185⟩,(R u82 Z1103 82),(R (R Z2005 u111 111) u119 119),(R Z2908 u119 119)⟩,⟨⟨Z403,Z4155,Z403,Z403⟩,Z1267,(R u34 Z2131 34),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨Z618,Z1447,(R u62 Z2345 62),Z3616⟩,⟨(R Z940 u17 17),(R Z1795 u97 97),Z2655,Z3832⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z3979 u15 15) u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1155 u31 31) u55 55),Z2029,(R u125 Z2956 125)⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),(R Z2193 u59 59),Z3397⟩,⟨(R Z667 u79 79),(R u32 Z1502 32),(R u63 Z2396 63),Z3680⟩,⟨(R u18 Z972 18),Z1852,(R Z2694 u114 114),Z3868⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4059,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1192,Z2055,Z3007⟩,⟨Z512,Z1375,Z2235,Z3495⟩,⟨Z790,(R u32 Z1620 32),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3756⟩,⟨Z1023,(R Z1901 u97 97),Z2745,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3907,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1038,(R u34 Z1911 34),Z2757⟩,⟨⟨Z319,Z4103,Z319,Z319⟩,(R u32 Z1202 32),Z2060,Z3086⟩,⟨(R Z533 u15 15),(R Z1391 u123 123),Z2243,Z3517⟩,⟨Z795,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3935,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1071 u81 81),Z1958,Z2878⟩,⟨⟨Z384,Z4128,Z384,Z384⟩,Z1242,Z2102,(R u127 (R u125 Z3164 125) 127)⟩,⟨Z593,Z1418,Z2330,Z3577⟩,⟨(R u82 Z906 82),(R Z1770 u33 33),Z2630,Z3806⟩⟩,⟨⟨⟨Z194,(R (R Z3963 u15 15) u79 79),Z194,Z194⟩,(R u82 Z1115 82),Z2011,Z2920⟩,⟨⟨(R u1 Z420 1),Z4162,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1285 u81 81),(R u98 Z2160 98),Z3321⟩,⟨Z638,(R (R Z1471 u31 31) u61 61),Z2359,Z3632⟩,⟨Z951,(R u34 Z1802 34),(R Z2671 u50 50),Z3841⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4039,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1176 u95 95),Z2041,(R u62 Z2966 62)⟩,⟨Z486,(R u82 Z1332 82),(R (R Z2218 u108 108) u111 111),Z3445⟩,⟨Z715,(R u62 (R u32 Z1513 32) 62),Z2448,Z3697⟩,⟨(R u82 Z997 82),Z1868,Z2700,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3913,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1046 u17 17),(R u34 Z1923 34),(R u62 Z2768 62)⟩,⟨⟨Z332,Z4109,Z332,Z332⟩,Z1214,Z2067,(R (R Z3093 u59 59) u64 64)⟩,⟨Z546,(R u32 Z1395 32),(R Z2297 u61 61),Z3538⟩,⟨Z814,(R u98 Z1736 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3940 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R Z1979 u55 55),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z395,Z4135,Z395,Z395⟩,Z1254,(R Z2111 u97 97),(R u62 Z3194 62)⟩,⟨Z608,Z1429,(R u62 Z2335 62),Z3591⟩,⟨Z917,Z1780,(R Z2644 u123 123),Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z3970 u15 15) u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,Z2017,(R (R Z2934 u59 59) u61 61)⟩,⟨(R u1 Z426 1),(R u18 Z1290 18),Z2170,Z3328⟩,⟨Z651,(R u125 Z1483 125),Z2370,Z3639⟩,⟨Z962,(R u98 Z1826 98),Z2680,Z3858⟩⟩,⟨⟨⟨Z277,Z4045,Z277,Z277⟩,(R (R Z1180 u95 95) u119 119),Z2045,(R u62 Z2972 62)⟩,⟨Z492,Z1344,Z2224,Z3469⟩,⟨Z720,Z1534,(R Z2458 u64 64),Z3719⟩,⟨(R u82 Z1007 82),Z1880,(R (R Z2722 u55 55) u61 61),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3919 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1053,(R u98 Z1938 98),Z2795⟩,⟨⟨Z345,Z4115,Z345,Z345⟩,Z1227,Z2080,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z558,(R u32 Z1401 32),Z2307,Z3546⟩,⟨(R (R Z824 u79 79) u96 96),Z1751,Z2598,Z3789⟩⟩,⟨⟨⟨Z174,Z3950,Z174,Z174⟩,(R u18 Z1087 18),Z1985,Z2904⟩,⟨⟨Z400,Z4139,Z400,Z400⟩,Z1262,(R Z2116 u97 97),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R Z615 u108 108),(R Z1441 u96 96),Z2342,Z3613⟩,⟨Z935,Z1791,Z2652,Z3829⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z3976 u15 15) u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1151 u31 31) u55 55),Z2025,(R u125 Z2945 125)⟩,⟨(R u65 Z443 65),(R u82 Z1316 82),Z2179,Z3339⟩,⟨Z663,(R Z1494 u95 95),(R u63 Z2388 63),Z3651⟩,⟨(R Z967 u81 81),(R u98 Z1838 98),Z2691,Z3862⟩⟩,⟨⟨⟨Z289,Z4054,Z289,Z289⟩,(R u32 Z1187 32),Z2052,Z2994⟩,⟨Z504,(R (R Z1367 u31 31) u59 59),Z2230,Z3488⟩,⟨Z777,(R (R Z1552 u96 96) u126 126),Z2476,Z3733⟩,⟨(R u82 Z1011 82),Z1892,Z2736,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3929,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1064,(R u98 Z1948 98),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,(R Z1234 u96 96),Z2093,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R Z563 u79 79),(R u32 Z1407 32),(R u125 Z2321 125),Z3561⟩,⟨(R u18 Z890 18),Z1765,(R (R Z2619 u55 55) u59 59),Z3800⟩⟩,⟨⟨⟨Z186,Z3956,Z186,Z186⟩,(R u82 Z1107 82),(R Z2006 u111 111),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z404,Z4156,Z404,Z404⟩,Z1273,(R u34 Z2134 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z624,Z1452,(R u62 Z2348 62),Z3617⟩,⟨(R Z941 u17 17),(R Z1796 u97 97),Z2656,Z3833⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4030,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1156,Z2031,(R u125 Z2957 125)⟩,⟨(R u65 Z450 65),(R u82 Z1325 82),(R Z2195 u59 59),Z3424⟩,⟨(R Z668 u79 79),(R u32 Z1503 32),(R u63 Z2399 63),Z3682⟩,⟨(R u18 Z974 18),Z1854,(R Z2695 u114 114),Z3873⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4060,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1196 32),Z2056,(R (R Z3012 u114 114) u126 126)⟩,⟨Z521,Z1381,Z2236,Z3496⟩,⟨(R u32 Z791 32),(R u32 Z1623 32),(R (R Z2485 u111 111) u128 128),Z3758⟩,⟨Z1025,(R Z1903 u97 97),(R u125 Z2746 125),(R (R Z3897 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3908,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1039,(R u34 Z1916 34),(R u62 Z2761 62)⟩,⟨⟨(R Z322 u15 15),Z4104,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1205,Z2063,Z3087⟩,⟨(R Z534 u15 15),(R (R Z1392 u95 95) u123 123),Z2247,Z3521⟩,⟨(R u32 Z796 32),(R u34 Z1719 34),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3936,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1072 u81 81),Z1959,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z385,Z4129,Z385,Z385⟩,Z1247,Z2103,(R u127 (R u125 Z3165 125) 127)⟩,⟨Z597,Z1423,Z2331,Z3579⟩,⟨(R u82 Z907 82),Z1777,(R (R Z2641 u119 119) u123 123),Z3809⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z3964 u15 15) u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),Z2013,Z2921⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1286 u81 81),(R u98 Z2161 98),Z3323⟩,⟨(R Z639 u15 15),(R (R Z1473 u31 31) u61 61),Z2362,Z3633⟩,⟨Z952,(R u34 Z1810 34),(R Z2673 u50 50),Z3848⟩⟩,⟨⟨⟨Z244,Z4040,Z244,Z244⟩,(R (R Z1177 u95 95) u119 119),Z2042,Z2968⟩,⟨Z488,Z1337,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3446⟩,⟨Z716,(R u62 (R u32 Z1515 32) 62),Z2450,Z3704⟩,⟨(R u82 Z998 82),Z1872,Z2706,Z3878⟩⟩⟩,⟨⟨⟨⟨Z88,Z3914,Z88,Z88⟩,(R Z1048 u17 17),(R u98 Z1932 98),(R Z2776 u50 50)⟩,⟨⟨Z333,Z4111,Z333,Z333⟩,Z1215,Z2070,(R (R Z3094 u59 59) u64 64)⟩,⟨Z547,Z1398,(R Z2299 u61 61),Z3539⟩,⟨Z816,(R u98 Z1739 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3784⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3944,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),(R Z1982 u55 55),Z2897⟩,⟨⟨Z397,Z4136,Z397,Z397⟩,(R Z1256 u17 17),(R Z2112 u97 97),(R u62 Z3195 62)⟩,⟨Z612,Z1430,(R u62 Z2337 62),Z3594⟩,⟨Z924,Z1781,(R (R Z2645 u119 119) u123 123),Z3826⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z3971 u15 15) u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,Z2019,(R (R Z2935 u59 59) u61 61)⟩,⟨(R u65 Z434 65),(R u18 Z1297 18),Z2171,Z3333⟩,⟨Z652,(R u125 Z1491 125),(R Z2376 u126 126),Z3641⟩,⟨Z963,(R u98 Z1828 98),Z2681,Z3859⟩⟩,⟨⟨⟨Z281,Z4046,Z281,Z281⟩,(R (R Z1181 u95 95) u119 119),Z2046,(R u62 Z2977 62)⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),Z2226,Z3471⟩,⟨Z721,(R (R Z1548 u96 96) u126 126),(R Z2459 u64 64),Z3722⟩,⟨(R u82 Z1008 82),Z1881,(R (R Z2724 u55 55) u61 61),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3923,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1057,(R u98 Z1942 98),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R Z347 u79 79),Z4118,(R Z347 u79 79),(R Z347 u79 79)⟩,(R Z1230 u96 96),Z2083,(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z559 u79 79),Z1403,(R u125 Z2308 125),Z3553⟩,⟨(R (R Z826 u79 79) u96 96),Z1754,Z2604,Z3792⟩⟩,⟨⟨⟨Z176,Z3951,Z176,Z176⟩,(R u18 Z1089 18),Z1991,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z401,Z4153,Z401,Z401⟩,Z1264,(R u34 Z2122 34),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R Z616 u108 108),(R Z1442 u96 96),(R u62 Z2343 62),Z3614⟩,⟨Z936,Z1792,Z2653,Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3977 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1153 u31 31) u55 55),Z2026,Z2946⟩,⟨(R u65 Z446 65),(R u82 Z1319 82),Z2181,Z3341⟩,⟨Z664,Z1500,(R u63 Z2390 63),Z3661⟩,⟨(R Z969 u81 81),(R u98 Z1841 98),Z2692,Z3864⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4055,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u32 Z1190 32),Z2053,Z2995⟩,⟨(R Z509 u66 66),Z1369,Z2231,Z3489⟩,⟨Z788,(R u32 Z1617 32),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3735⟩,⟨(R u82 Z1012 82),Z1893,(R u125 Z2743 125),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3930,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1065,(R u98 Z1949 98),Z2859⟩,⟨⟨Z363,Z4122,Z363,Z363⟩,Z1235,Z2094,(R u127 (R u125 Z3161 125) 127)⟩,⟨(R Z564 u79 79),(R u32 Z1411 32),(R u125 Z2322 125),Z3572⟩,⟨(R u18 Z891 18),Z1766,(R (R Z2620 u55 55) u59 59),Z3801⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3957,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z405,Z4158,Z405,Z405⟩,Z1274,(R u98 Z2148 98),Z3317⟩,⟨Z626,Z1464,(R u62 Z2349 62),Z3618⟩,⟨Z948,Z1799,Z2664,Z3835⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4032,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1158,Z2033,Z2958⟩,⟨(R u65 Z452 65),(R u82 Z1328 82),(R Z2196 u59 59),Z3427⟩,⟨(R Z670 u79 79),(R u62 (R u32 Z1504 32) 62),Z2435,Z3684⟩,⟨(R u18 Z981 18),Z1855,(R Z2696 u114 114),Z3874⟩⟩,⟨⟨⟨Z300,Z4061,Z300,Z300⟩,(R u32 Z1197 32),Z2057,(R (R Z3016 u114 114) u126 126)⟩,⟨Z522,(R Z1388 u95 95),Z2240,Z3498⟩,⟨Z792,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3759⟩,⟨Z1027,Z1905,(R Z2749 u119 119),Z3900⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
